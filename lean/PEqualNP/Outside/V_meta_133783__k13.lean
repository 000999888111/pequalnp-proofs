import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_133783__k13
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


def y0:=0xff00ff00ff00ff00
def y1:=0xffff0000ffff0000
def y2:=0xcccccccccccccccc
def y3:=0xaaaaaaaaaaaaaaaa
def y4:=0xffffffff00000000
def y5:=0xf0f0f0f0f0f0f0f0
def y6:=0xa0a0a0a0a0a0a0a0
def y7:=0xee00ee00ee00ee00
def y8:=0xffffffffcccccccc
def y9:=0xffccffccffccffcc
def ya:=0xff00ff00
def yb:=0x3300330033003300
def yc:=0xffffffffff00ff00
def yd:=0xeeeeeeeeeeeeeeee
def ye:=0xf0f00000f0f00000
def yf:=0x5500550055005500
def yg:=0xffff000000ff0000
def yh:=0xffffffffffccffcc
def yi:=0xffff000000000000
def yj:=0xccccccccffccffcc
def yk:=0x5f5f00005f5f0000
def yl:=0xffffffff33003300
def ym:=0x3333333333003300
def yn:=0xa0a0a0a0ffa0ffa0
def yo:=0xffccffcc
def yp:=0xaaaa0000aaaa0000
def yq:=0xa0a00000a0a00000
def yr:=0xff000000ff0000
def yt:=0xff000000ff000000
def yu:=0xff00ff00ff00
def yv:=0xeecceecceecceecc
def yw:=0x33003300
def yx:=0xffff0000
def yy:=0xaa00aa00aa00aa00
def yz:=0xf0f00000f0f0000
def yA:=0xccffccffcccccccc
def yB:=0xffaaffaaffaaffaa
def yC:=0xddccddccddccddcc
def yD:=0x5f005f005f005f00
def yE:=0xfffff0f0fffff0f0
def yF:=0x5555000055550000
def yG:=0xfff0fff0fff0fff0
def yH:=0xafafaaaaafafaaaa
def yI:=0xff00ff0000000000
def yJ:=0xffa0ffa0ffa0ffa0
def yK:=0xfafafafafafafafa
def yL:=0x5f5f5f5f00000000
def yM:=0xf0f0f0f000f000f0
def yN:=0xffff0000ffffff00
def yO:=0xff00ff00000000
def yP:=0x1100110011001100
def yQ:=0xffffcccccccccccc
def yR:=0xecececececececec
def yS:=0xffffaaaaffffaaaa
def yT:=0x5544554455445544
def yU:=0xff00ff00cc00cc
def yV:=0xffffffffa0a0a0a0
def yW:=0xffff0000a0a00000
def yX:=0x5555555555005500
def yY:=0xffff000000330000
def yZ:=0xffff0000ccff0000
def y10:=0xfff00000fff00000
def y11:=0xffffff00ffffff00
def y12:=0xeeeecccceeeecccc
def y13:=0xf0000000f0000
def y14:=0xffccffccffcc
def y15:=0xffcc0000ffcc0000
def y16:=0xf0f0000000f00000
def y17:=0xaaaaaaaaffaaffaa
def y18:=0xeeeeeeeeeeee
def y19:=0xa0a0a0a0ffecffec
def y1a:=0xccffccccccffcccc
def y1b:=0xff00ffff00ff00
def y1c:=0xccff0000ccff0000
def y1d:=0xccffccff00000000
def y1e:=0x330033003300
def y1f:=0xffff0000aaaa0000
def y1g:=0xffccccccffcccccc
def y1h:=0x3322332233223322
def y1i:=0xeeeeee00eeee
def y1j:=0xeeeeeeeeeecceecc
def y1k:=0xbbaabbaabbaabbaa
def y1l:=0xc0c0ccccc0c0cccc
def y1m:=0xffaa0000ffaa0000
def y1n:=0xffa00000ffa00000
def y1o:=0xffffccccccffcccc
def y1p:=0xa0f0a0f0a0f0a0f0
def y1q:=0xff000000ffff0000
def y1r:=0xa0a0a0a0b3a0b3a0
def y1s:=0x2222222222222222
def y1t:=0xcc00cc00cc00cc
def y1u:=0xeecceecc
def y1v:=0x3333333300000000
def y1w:=0x5050505050505050
def y1x:=0xccc0ccc0ccc0ccc0
def y1y:=0xeeeeeeeeee00ee00
def y1z:=0xcc88cc88cc88cc88
def y1A:=0xfffffafafffffafa
def y1B:=0x8888cccc8888cccc
def y1C:=0xfff00000fff0
def y1D:=0xcccc0000cccc0000
def y1E:=0xfffffff0fffffff0
def y1F:=0xffecffecffecffec
def y1G:=0xa0aaaaa0a0aaaaa
def y1H:=0x3333000033330000
def y1I:=0xa0a0f0f0a0a0f0f0
def y1J:=0xf0f0f000f0f0f00
def y1K:=0xaaafaaaaaaafaaaa
def y1L:=0xdfccdfccdfccdfcc
def y1M:=0xffffffffee00ee00
def y1N:=0xee00ee00
def y1O:=0xffffffffeecceecc
def y1P:=0x5f4c5f4c5f4c5f4c
def y1Q:=0xaaaaaaaa00aa00aa
def y1R:=0xeeeeeeee00ee00ee
def y1S:=0x3320332033203320
def y1T:=0xaa88aa88aa88aa88
def y1U:=0x2200220022002200
def y1V:=0xff50ff50ff50ff50
def y1W:=0xff0fff00ff0fff00
def y1X:=0xffccffcc00000000
def y1Y:=0xffffffccffccffcc
def y1Z:=0xffffff00ff00
def y20:=0xb3a0b3a0b3a0b3a0
def y21:=0xff55ff00ff55ff00
def y22:=0xf0f00000f0f0
def y23:=0xffa0ffa0
def y24:=0x33000000330000
def y25:=0xffccffcccccccccc
def y26:=0xaaaaaaaaaa00aa00
def y27:=0xffffffff55005500
def y28:=0x3300000033000000
def y29:=0xffaaffaa
def y2a:=0xcccccccceeeeeeee
def y2b:=0xffffffffaaaaaaaa
def y2c:=0xaaaaaaaa
def y2d:=0xff00f000ff00f0
def y2e:=0xaaaafafaaaaafafa
def y2f:=0xaa00aa00aa00aa
def y2g:=0x5f005f00
def y2h:=0xa000a000ff00ff00
def y2i:=0xa0a0a0a000a000a0
def y2j:=0xccccffccffccffcc
def y2k:=0xffffffffffa0ffa0
def y2l:=0xffffff00ff00ff00
def y2m:=0xee00ee00ee00ee
def y2n:=0x1100110033003300
def y2o:=0xf0f0a0a0f0f0a0a
def y2p:=0xcccccc00cccccc00
def y2q:=0xa0a0ff00ffa0ff00
def y2r:=0xee00ee0000000000
def y2s:=0x33003300000000
def y2t:=0x5f5f5f5f5f005f00
def y2u:=0x1300130013001300
def y2v:=0xff33ff33ff00ff00
def y2w:=0xeeeeeeeecccccccc
def y2x:=0xf0f0f0f0c0f0c0f0
def y2y:=0xeeee0000eeee0000
def y2z:=0x88aa88aa88aa88aa
def y2A:=0xf5f5f0f0f5f5f0f0
def y2B:=0xa0a00000ffa0ff00
def y2C:=0xee00ee00ee00
def y2D:=0xff00110011001100
def y2E:=0xffff000011ff0000
def y2F:=0xee000000ee000000
def y2G:=0x11ff11ff11cc11cc
def y2H:=0xffffffff5f005f00
def y2I:=0xffff330033003300
def y2J:=0xffffffff11001100
def y2K:=0x5500ff005500ff00
def y2L:=0x3300330000000000
def y2M:=0xffff0000ff000000
def y2N:=0xaaffaaaaaaffaaaa
def y2O:=0x3330333033303330
def y2P:=0x5555505055555050
def y2Q:=0xcfcfcccccfcfcccc
def y2R:=0xf0fff0f0f0fff0f0
def y2S:=0xcc00cc00cc00cc00
def y2T:=0xffff0000ffffffcc
def y2U:=0xa0ffa0ffa0a0a0a0
def y2V:=0x11ff11ff00000000
def y2W:=0x55ff55ff55005500
def y2X:=0xeea0eea0eea0eea0
def y2Y:=0xff00ff00cc00cc00
def y2Z:=0x3333333311001100
def y30:=0x55005500ff00ff00
def y31:=0xcc00cc00ff00ff00
def y32:=0xcceecceecceeccee
def y33:=0x3300330011001100
def y34:=0xff00aa00ff00aa
def y35:=0x55000000550000
def y36:=0x505000005050000
def y37:=0xffcc0000ffff0000
def y38:=0xff00ff0011001100
def y39:=0xa0a0ffa0ffa0ffa0
def y3a:=0xffa00000ffa0
def y3b:=0xdd00dd00dd00dd00
def y3c:=0xf0a0f0a0f0a0f0a0
def y3d:=0xcc00cc00ee00ee00
def y3e:=0xf0f0f0f0a0a0a0a0
def y3f:=0xeeff0000eeff0000
def y3g:=0xf0f0000ff0f0000
def y3h:=0xaaaaaaaa00000000
def y3i:=0xff00ff00ffaaffaa
def y3j:=0x55005500
def y3k:=0xf000f000f000f000
def y3l:=0xf0ff0f00f0ff0f0
def y3m:=0xff00fff0ff00fff0
def y3n:=0xfff0ff00fff0ff00
def y3o:=0x550055005500
def y3p:=0xa0a0a0a0eeeceeec
def y3q:=0xf5a0f5a0f5a0f5a0
def y3r:=0xccffccff33003300
def y3s:=0xbbaa3300bbaa3300
def y3t:=0xeeeeeeee
def y3u:=0xa0a0a0aaa0aaa0a
def y3v:=0xff000000
def y3w:=0x5550555055505550
def y3x:=0x5555550055555500
def y3y:=0xffffffaaffffffaa
def y3z:=0xcccc0000cccc
def y3A:=0x4444444444444444
def y3B:=0xa0a0a0a0eea0eea0
def y3C:=0xeeeeeecceeee
def y3D:=0x11ff000011ff0000
def y3E:=0xffec0000ffec0000
def y3F:=0xddffddffddccddcc
def y3G:=0xeeffeeffeeeeeeee
def y3H:=0x11ff11ff11001100
def y3I:=0xffff0000ffff3300
def y3J:=0x33333333ff00ff00
def y3K:=0xffff000000aa0000
def y3L:=0xffff000033000000
def y3M:=0xf0f00000fff0ff00
def y3N:=0xccffccffffccffcc
def y3O:=0xffffffffecececec
def y3P:=0x55445544ffccffcc
def y3Q:=0x3300330033223322
def y3R:=0xffffffff00aa00aa
def y3S:=0xff00ff0055005500
def y3T:=0xff0000
def y3U:=0xaa00aa00ff00ff00
def y3V:=0xffaaff00ffaaff00
def y3W:=0xff0f0000ff0f0000
def y3X:=0xa0a0aaaaa0a0aaaa
def y3Y:=0xa0ffa0ffa0eca0ec
def y3Z:=0xdfdfdfdfcccccccc
def y40:=0xff5fff5fff00ff00
def y41:=0xec00ec00ec00ec00
def y42:=0xaaccaaccaaccaacc
def y43:=0xeeff0000ccff0000
def y44:=0xf0f0000000300000
def y45:=0x55ff000055ff0000
def y46:=0xddccddccffccffcc
def y47:=0xcccccccceecceecc
def y48:=0xff000000ffaa0000
def y49:=0x1100330011003300
def y4a:=0xffff000055550000
def y4b:=0xb0a0b0a0b0a0b0a0
def y4c:=0xe0f0e0f0e0f0e0f0
def y4d:=0xa0a0a0a0f0a0f0a0
def y4e:=0xf0f000f000f000f0
def y4f:=0xffffffff00ff0000
def y4g:=0x5555555500000000
def y4h:=0xf000f000f000f0
def y4i:=0xffff5050ffff5050
def y4j:=0xfcfcf0f0fcfcf0f0
def y4k:=0xccc0ccccccc0cccc
def y4l:=0xfffafffafffafffa
def y4m:=0xc0c00000c0c0000
def y4n:=0x3333330033333300
def y4o:=0x5f0f00005f0f0000
def y4p:=0xaaff0000aaff0000
def y4q:=0xaa00ff00aa00ff00
def y4r:=0x8888888888888888
def y4s:=0xeea00000eea00000
def y4t:=0xa080a080ffccffcc
def y4u:=0xee000000ffff0000
def y4v:=0xa0b3a0b3a0a0a0a0
def y4w:=0xff00ffffccffcc
def y4x:=0x11ff11ff00cc00cc
def y4y:=0xddffddffcccccccc
def y4z:=0xff00ee00ee00ee00
def y4A:=0x4e004e004e004e00
def y4B:=0xee00eeeeee00eeee
def y4C:=0xee00ee00eeeeeeee
def y4D:=0xf0f0f0f000300030
def y4E:=0x1133113311001100
def y4F:=0xffffddccddccddcc
def y4G:=0xddddddddddccddcc
def y4H:=0xffffeeeeeeeeeeee
def y4I:=0xffaaffaaffaa
def y4J:=0xffffffffddccddcc
def y4K:=0xf0f00000c0f00000
def y4L:=0xff003300ff00
def y4M:=0xff00000000ff0000
def y4N:=0xe0e0e0e0e0e0e0e0
def y4O:=0x1100ff001100ff00
def y4P:=0xec00ec00ec00ec
def y4Q:=0x1111111111001100
def y4R:=0x55aa55aa55aa55aa
def y4S:=0xccccccccffeeffee
def y4T:=0xffeeffeeffccffcc
def y4U:=0xbbaabbaa33003300
def y4V:=0xffffcccceeeecccc
def y4W:=0xf0f00000a0a00000
def y4X:=0xff005500ff00
def y4Y:=0x2200220033003300
def y4Z:=0xeecceeccffccffcc
def y50:=0xa0a0a0a0f0f0f0f0
def y51:=0xa0b0a0b0a0b0a0b0
def y52:=0xeeeeeeeecceeccee
def y53:=0xa0a0a0a0a0f0a0f0
def y54:=0x2222222233223322
def y55:=0xccccccccddccddcc
def y56:=0x88888c8c88888c8c
def y57:=0xc8c8ccccc8c8cccc
def y58:=0xff0f0000ff0f0
def y59:=0xfaaafafafaaafafa
def y5a:=0xccccccc0ccccccc0
def y5b:=0xffafaaaaffafaaaa
def y5c:=0xafaf0000afaf0000
def y5d:=0xddddccccddddcccc
def y5e:=0xf000f0f0f000f0f0
def y5f:=0x88cc88cc88cc88cc
def y5g:=0xf00ff000f00ff00
def y5h:=0xa0a0ffccffecffcc
def y5i:=0xa0a00000ffecffcc
def y5j:=0xffffffffdfccdfcc
def y5k:=0xdfccdfcc
def y5l:=0xccccccccdfccdfcc
def y5m:=0xffdfffdfffccffcc
def y5n:=0xecccecccffccffcc
def y5o:=0xcc00ccffccffcc
def y5p:=0xa0a0a0a000200020
def y5q:=0xffccffccddccddcc
def y5r:=0xdfdfdfdfdfccdfcc
def y5s:=0x55ff55ff55cc55cc
def y5t:=0xaaffaaffaaccaacc
def y5u:=0xaaaaaaaa00220022
def y5v:=0xff00ff00ec00ec
def y5w:=0xececececffecffec
def y5x:=0xf0f0c0f0c0f0c0f0
def y5y:=0x5544ffcc5544ffcc
def y5z:=0xeeeeee00eeeeee
def y5A:=0xaaaaaaaaaa88aa88
def y5B:=0xffffffff00ee00ee
def y5C:=0x88888888aa88aa88
def y5D:=0xecececec
def y5E:=0x5f5f5f5f4c4c4c4c
def y5F:=0x2222222222002200
def y5G:=0x3333330033003300
def y5H:=0x33003300bbaabbaa
def y5I:=0xee00cc00ee00cc00
def y5J:=0x3322330033223300
def y5K:=0xf0f00005f5f0000
def y5L:=0xffffffff5500ff00
def y5M:=0xffccffccffeeffee
def y5N:=0xcc00cc00ee00ee
def y5O:=0xaa88aa88ffccffcc
def y5P:=0xccccccccffcccccc
def y5Q:=0xaaaaaaaabbaabbaa
def y5R:=0xbbbbbbbbbbaabbaa
def y5S:=0xccccccccccffcccc
def y5T:=0xffffffffaa00aa00
def y5U:=0xff550000ff550000
def y5V:=0xffffffffaaaa0000
def y5W:=0xffaaffaaff00ff00
def y5X:=0xff55ff55ff00ff00
def y5Y:=0xaaffaaffaaaaaaaa
def y5Z:=0xaa00aa00aaaaaaaa
def y60:=0xf000f000f0f0f0f0
def y61:=0xffffffffff000000
def y62:=0xffffffffffaaffaa
def y63:=0xaa00aa
def y64:=0xaa00aa00
def y65:=0xcf8fcc88cf8fcc88
def y66:=0xfffa0000fffa
def y67:=0xfffaaaaafffaaaaa
def y68:=0x50ff505050ff5050
def y69:=0x5f5f50505f5f5050
def y6a:=0xc0c0c4c4c0c0c4c4
def y6b:=0xcccfcccccccfcccc
def y6c:=0xc0cccc00c0cccc
def y6d:=0xafaffafaafaffafa
def y6e:=0xaaaaaafaaaaaaafa
def y6f:=0x8c8c8c8c8c8c8c8c
def y6g:=0xff500000ff500000
def y6h:=0xffffff50ffffff50
def y6i:=0xff500000ff50
def y6j:=0xaf000000af0000
def y6k:=0xffafffaaffafffaa
def y6l:=0x3f3f00003f3f0000
def y6m:=0xbfbfaaaabfbfaaaa
def y6n:=0xf0f0fcfcf0f0fcfc
def y6o:=0xaf00aa00af00aa
def y6p:=0xf0f0f000f0f0f000
def y6q:=0xf0000000f0
def y6r:=0xf0000000f00000
def y6s:=0xc0c00000c0c00000
def y6t:=0x11ff11ffffccffcc
def y6u:=0xa0a0eeeeeea0eeee
def y6v:=0x11cc11ccffccffcc
def y6w:=0xffccffcc11cc11cc
def y6x:=0xb1ffb1ffa0a0a0a0
def y6y:=0xee33ee33ee00ee00
def y6z:=0x11001100ff00ff00
def y6A:=0x11ff11ffff00ff00
def y6B:=0xffffffffffa0ff00
def y6C:=0x33ff33ff33cc33cc
def y6D:=0xa0a0aa00aaa0aa00
def y6E:=0xb100b100b100b100
def y6F:=0xffffee00ee00ee00
def y6G:=0xeeeeee00ee00ee00
def y6H:=0xffff00ee00ee00ee
def y6I:=0xeeee00ee00ee00ee
def y6J:=0xe0e0e0eee0eee0e
def y6K:=0xeeee0000eeeeee00
def y6L:=0xff00ff00ec00ec00
def y6M:=0xeecceecc00cc00cc
def y6N:=0x55ff55ff11001100
def y6O:=0x3120312031203120
def y6P:=0x3333110011001100
def y6Q:=0x5577557755445544
def y6R:=0x330033ffccffcc
def y6S:=0xddffddff11001100
def y6T:=0xa0a0b3a0b3a0b3a0
def y6U:=0xa0ffa0ffffa0ffa0
def y6V:=0xee00ee00cc00cc
def y6W:=0xaaaaaaaaaaccaacc
def y6X:=0xffff33003300
def y6Y:=0x33ff33ff33003300
def y6Z:=0xffffffff3300ff00
def y70:=0xf0f0ff00fff0ff00
def y71:=0x4e4e4e4e4e4e4e4e
def y72:=0x5577000055770000
def y73:=0xe0e0e0e0ffe0ffe0
def y74:=0xffffffff1100ff00
def y75:=0xe0e00000e0e00000
def y76:=0xeeee0000ffeeff00
def y77:=0xdddddddddd00dd00
def y78:=0xfdecfdecfdecfdec
def y79:=0xffff550055005500
def y7a:=0x5555555555445544
def y7b:=0xaaaaaaaa22002200
def y7c:=0x5555555511001100
def y7d:=0x5511551155005500
def y7e:=0x2020202033203320
def y7f:=0x5555550055005500
def y7g:=0xccaaccaaccaaccaa
def y7h:=0xf5f00000f5f0000
def y7i:=0xf0a00000f0a00000
def y7j:=0x33223322
def y7k:=0x332233223322
def y7l:=0xeeffcccceeffcccc
def y7m:=0x7733773355005500
def y7n:=0xffffffff11003300
def y7o:=0xddccffccddccffcc
def y7p:=0xeeccffcceeccffcc
def y7q:=0xff000000ffaa
def y7r:=0xeeffeeff00000000
def y7s:=0xf0f0000ffcf0000
def y7t:=0xaaaaaaaaffeeffee
def y7u:=0x99aa99aa99aa99aa
def y7v:=0xbbaabbaa
def y7w:=0x7755000077550000
def y7x:=0xffffccccffcccccc
def y7y:=0xf0f00003f0f0000
def y7z:=0xaaaaaaaa88aa88aa
def y7A:=0xa0aaaaaff0affaa
def y7B:=0xaaaaffaaffaaffaa
def y7C:=0x3333333333223322
def y7D:=0xf0f0f0f0f0a0f0a0
def y7E:=0xffff0000ffaa0000
def y7F:=0xcccccccccceeccee
def y7G:=0x8888888888aa88aa
def y7H:=0xcccc0000ccff0000
def y7I:=0xf0f0f0f050f050f0
def y7J:=0xffff000055ff0000
def y7K:=0xf0f0f0f0a0f0a0f0
def y7L:=0xffff0000aaff0000
def y7M:=0xfcfcfcfcccfcccfc
def y7N:=0xf0f0f0f000f0f0f0
def y7O:=0xeeeeeeeeffeeffee
def y7P:=0x2222222200220022
def y7Q:=0x4444444455445544
def y7R:=0xffeeff00ffeeff00
def y7S:=0xffeeccccffeecccc
def y7T:=0xffffffffcceeccee
def y7U:=0xcceeccee
def y7V:=0x5555ffff5500ff00
def y7W:=0xaaaa0000ffaaff00
def y7X:=0xffffffff55550000
def y7Y:=0x3322332233003300
def y7Z:=0xff00ff00aa00aa00
def y80:=0xff00ff00aa00aa
def y81:=0xffffff00ffaaff00
def y82:=0xddddddddcccccccc
def y83:=0x3311331133003300
def y84:=0x7755775533003300
def y85:=0xffeeffeeffeeffee
def y86:=0x22002200220022
def y87:=0xffff0000cccc0000
def y88:=0xffffffffccffcccc
def y89:=0xaafaaafaaafaaafa
def y8a:=0xcf8fce8acf8fce8a
def y8b:=0xaaaffafaaaaffafa
def y8c:=0x333f3330333f3330
def y8d:=0xcccfccc0cccfccc0
def y8e:=0xcfcfccc0cfcfccc0
def y8f:=0xffff0000ffff0
def y8g:=0xc0c00c0cc0c00c0c
def y8h:=0xfcfcf8f8fcfcf8f8
def y8i:=0xcc8ccc88cc8ccc88
def y8j:=0xf0f0ff00f0f0ff0
def y8k:=0xf00ff0f0f00ff0f0
def y8l:=0xfffa0000fffa0000
def y8m:=0xfffffffafffffffa
def y8n:=0x5000000050000
def y8o:=0xff00fa00ff00fa
def y8p:=0xff05ff00ff05ff00
def y8q:=0x505050005050500
def y8r:=0xfafffafafafffafa
def y8s:=0xff005000ff0050
def y8t:=0xffafff00ffafff00
def y8u:=0xafafaf00afafaf00
def y8v:=0x55005000550050
def y8w:=0xf0f0f0a0f0f0f0a
def y8x:=0xf0f5f0f0f0f5f0f0
def y8y:=0xfff0aaa0fff0aaa0
def y8z:=0x555000005550
def y8A:=0xf000a000f000a
def y8B:=0xff0fff0aff0fff0a
def y8C:=0xf0fff0faf0fff0fa
def y8D:=0xfff5fff0fff5fff0
def y8E:=0xf500f000f500f0
def y8F:=0xf050f000f050f00
def y8G:=0x5550000055500000
def y8H:=0xaaa0fff0aaa0fff0
def y8I:=0xffff5550ffff5550
def y8J:=0xaaaf0000aaaf0000
def y8K:=0x5555555055555550
def y8L:=0x3333333033333330
def y8M:=0xaaaafffaaaaafffa
def y8N:=0xaaa0aaaaaaa0aaaa
def y8O:=0xff0ff000ff0ff000
def y8P:=0xccc0cc00ccc0cc00
def y8Q:=0xff55ff50ff55ff50
def y8R:=0xaaffaafaaaffaafa
def y8S:=0x8c8c88888c8c8888
def y8T:=0x4040444440404444
def y8U:=0xaeaeaaaaaeaeaaaa
def y8V:=0x5505550055055500
def y8W:=0xf5f5f5f0f5f5f5f0
def y8X:=0xafafafaaafafafaa
def y8Y:=0xa0f0a0a0a0f0a0a
def y8Z:=0x5055505050555050
def y90:=0xffffc0c0ffffc0c0
def y91:=0xffff00f0ffff00f0
def y92:=0xccccc0c0ccccc0c0
def y93:=0xc0c00000c0c
def y94:=0xcccc0c0ccccc0c0c
def y95:=0xc0c0c0c0c0c0c0c0
def y96:=0xc0c0c0c0c0c0c0c
def y97:=0xeeaaeeaaeeaaeeaa
def y98:=0xf000f000f000f00
def y99:=0x7733000077330000
def y9a:=0xf5f05500f5f05500
def y9b:=0xf3330000f3330000
def y9c:=0x5500000055000000
def y9d:=0xfaaafaaafaaafaaa
def y9e:=0xccc0ccc0ccc0ccc
def y9f:=0xfff00000fff0000
def y9g:=0xfafaaaaafafaaaaa
def y9h:=0xffaaaaaaffaaaaaa
def y9i:=0xf8f8f8f8f8f8f8f8
def y9j:=0xfafa0000fafa
def y9k:=0xf0faf0faf0faf0fa
def y9l:=0xfafaf0f0fafaf0f0
def y9m:=0xcccc4444cccc4444
def y9n:=0xf0f0fafaf0f0fafa
def y9o:=0xff00ffaaff00ffaa
def y9p:=0xaaaa0000aaaa
def y9q:=0xffffffffb1ccb1cc
def y9r:=0x11ec11ec11ec11ec
def y9s:=0xb1ccb1ccb1ccb1cc
def y9t:=0xa0a0ffffffa0ff00
def y9u:=0xb1b3b1b3b1a0b1a0
def y9v:=0xa0a0aaaaaaa0aa00
def y9w:=0xb180b180b180b180
def y9x:=0xee4eee4eee00ee00
def y9y:=0x11ff11ffee00ee00
def y9z:=0x5f005f00ffecffec
def y9A:=0x5fff5fff00ec00ec
def y9B:=0x55005500fdecfdec
def y9C:=0x13cc13cc13cc13cc
def y9D:=0xa0a00000b3a03300
def y9E:=0xf5fff5fff5a0f5a0
def y9F:=0xa0a0ffecffecffec
def y9G:=0xa0a0ffffffa0ffa0
def y9H:=0xa0a0a0a033a033a0
def y9I:=0x33cc33cc11ee11ee
def y9J:=0xa0affaaff0affaa
def y9K:=0xf0f0fffffff0ff00
def y9L:=0x9999999999aa99aa
def y9M:=0x6666666655665566
def y9N:=0xeeffeeff00ee00ee
def y9O:=0xe0e0e0e000e000e0
def y9P:=0xeeee000000ee0000
def y9Q:=0xeeee000000ee
def y9R:=0xffffffffec00ec00
def y9S:=0xffec0000ffec
def y9T:=0xffffffffffecffec
def y9U:=0xffecffec
def y9V:=0xffffffff00ec00ec
def y9W:=0xffffffff13001300
def y9X:=0x13001300
def y9Y:=0xff00ff00ffecffec
def y9Z:=0xff00ff0013001300
def ya0:=0x1313131313001300
def ya1:=0xffffffff33203320
def ya2:=0x33203320
def ya3:=0x3333333333203320
def ya4:=0xccccccccffecffec
def ya5:=0x3333333313001300
def ya6:=0x5f4c5f4c
def ya7:=0xffffffffb3a0b3a0
def ya8:=0x2000200033003300
def ya9:=0x3313331333003300
def yaa:=0x7f5f7f5f33003300
def yab:=0xa0a0a0a0ff00ff00
def yac:=0xffffffff5f4c5f4c
def yad:=0xf5e4f5e4f5e4f5e4
def yae:=0x5f5f5f5f5f4c5f4c
def yaf:=0xb3a0b3a0
def yag:=0xb1a0b1a0b1a0b1a0
def yah:=0x5f5f5f5f13001300
def yai:=0xa0a0a0a080a080a0
def yaj:=0xff5fff5fff4cff4c
def yak:=0xa000a000b300b300
def yal:=0xffa0ffa0eca0eca0
def yam:=0xf5f5f5f5f5a0f5a0
def yan:=0xb3b3b3b3b3a0b3a0
def yao:=0x4c4c4c4c5f4c5f4c
def yap:=0xaaaaaaaaeeeeeeee
def yaq:=0xddeeddeeddeeddee
def yar:=0x1122112211221122
def yas:=0xcceecceeffeeffee
def yat:=0xcc88cc88ccaaccaa
def yau:=0xccccffeeffeeffee
def yav:=0x88cc88ccaaccaacc
def yaw:=0xccccccccffeeffcc
def yax:=0xff00ffaaff00
def yay:=0x3333333311003300
def yaz:=0xaaaaff00ffaaff00
def yaA:=0x5555555533003300
def yaB:=0xf0f0f0f0ffa0ffa0
def yaC:=0xffff0000ffaaff00
def yaD:=0xccccccccee00ee00
def yaE:=0xcccccccc00ee00ee
def yaF:=0xcc00cc00ccaaccaa
def yaG:=0x5566556655665566
def yaH:=0x5f4f00005f4f0000
def yaI:=0xa0a0a0a0a0b0a0b0
def yaJ:=0xa0a0a0a0f0e0f0e0
def yaK:=0xa0a0a0aaa8aaa8a
def yaL:=0xf0f0003000300030
def yaM:=0x88aa88aabbaabbaa
def yaN:=0x4f5f00004f5f0000
def yaO:=0x1f0f00001f0f0000
def yaP:=0xe0f00000e0f00000
def yaQ:=0xffff000088aa0000
def yaR:=0xa0a0a0a0e0f0e0f0
def yaS:=0xa0a0a0a0b0a0b0a0
def yaT:=0xa0a0a0a2a0a2a0a
def yaU:=0x3333333355005500
def yaV:=0xaaffaaffffaaffaa
def yaW:=0xf000f00000f000f0
def yaX:=0x5555555555aa55aa
def yaY:=0xccccccccccaaccaa
def yaZ:=0xb0b0b0b0b0a0b0a0
def yb0:=0xe0e0e0e0e0f0e0f0
def yb1:=0xeeee0000eeff0000
def yb2:=0xf0f0000000f000f0
def yb3:=0xaaaaaaaa55aa55aa
def yb4:=0xaaaaaaaaccaaccaa
def yb5:=0xccccccccaaccaacc
def yb6:=0xe0e0e0e0f0e0f0e0
def yb7:=0xeeee0000ffee0000
def yb8:=0xb0b0b0b0a0b0a0b0
def yb9:=0xff00ee00ee00ee
def yba:=0x1f1f00001f1f0000
def ybb:=0xee00ee
def ybc:=0xff00ff00ffeeffee
def ybd:=0xee00eeeeeeeeee
def ybe:=0xff220000ff220000
def ybf:=0xff22ff22
def ybg:=0xffffffffdd00dd00
def ybh:=0xffff000022220000
def ybi:=0x22222222ff22ff22
def ybj:=0xcc88cc88ffaaffaa
def ybk:=0xaa00aaffaaffaa
def ybl:=0xffeeffccffeeffcc
def ybm:=0xee00cc00ee00cc
def ybn:=0xffffffffeeeecccc
def ybo:=0xeeeecccc
def ybp:=0xffffffffffaaff00
def ybq:=0xffaaff00
def ybr:=0x5500ff00
def ybs:=0x3311330033113300
def ybt:=0xaa88ffccaa88ffcc
def ybu:=0x7755330077553300
def ybv:=0x2200330022003300
def ybw:=0x3300330022002200
def ybx:=0xccffccff88aa88aa
def yby:=0xffccffcceecceecc
def ybz:=0xccffccffcceeccee
def ybA:=0xffccffcc55445544
def ybB:=0xffddffddffccffcc
def ybC:=0xf0e0f0e0f0e0f0e0
def ybD:=0xffee0000ffee0000
def ybE:=0xaabb0000aabb0000
def ybF:=0xaabbaabbaaaaaaaa
def ybG:=0xaa88aa88aaaaaaaa
def ybH:=0xf0c0f0c0f0f0f0f0
def ybI:=0xddff0000ddff0000
def ybJ:=0xffffffff22002200
def ybK:=0xbbaa0000bbaa0000
def ybL:=0xffffffff88aa88aa
def ybM:=0xffffffff33000000
def ybN:=0x33000000
def ybO:=0xffffffffccff0000
def ybP:=0xccff0000
def ybQ:=0xf0f0f0f0e0e0e0e0
def ybR:=0xffff0000eeee0000
def ybS:=0xffffffffffcccccc
def ybT:=0xff000000ff330000
def ybU:=0xffffff00ffccff00
def ybV:=0xeeaaeeaaffaaffaa
def ybW:=0x4400440055005500
def ybX:=0xffcccccc
def ybY:=0xeeffeeeeeeffeeee
def ybZ:=0xccffcccc
def yc0:=0x3333000033000000
def yc1:=0xcccc0000ffcc0000
def yc2:=0x3333000000330000
def yc3:=0xff22ff22ff22ff22
def yc4:=0xdddd0000dddd0000
def yc5:=0xffffffff22222222
def yc6:=0x3333333322222222
def yc7:=0x33330000
def yc8:=0xffffffffeeeeeeee
def yc9:=0x22222222
def s0_T:=0x6666666666666666
def s0_R:List Nat:=[0,1]
def s0_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s0_B:bOK s0_T s0_R s0_E=true:=by decide +kernel
def s0_Z:List SD:=[]
theorem s0_Z_ok:∀ s∈s0_Z,SP true s0_R s0_T s:=zN
def s0_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s0_t:Tb:=(s0_C.map (mC true s0_Z),[],[[],[0]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s0_tp:TP true s0_R s0_T s0_t:=mTP (cG s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM:List Nat:=[2,4]
def s0_QM:List Nat:=[1,8]
def s0_C16:=t16 s0_t.cuts
def s0_K16:=t16 (s0_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg:DC true s0_R s0_T s0_E s0_t 0 0 3 2 2 4 5 15 s0_PM s0_QM s0_C16 s0_K16:=mDC s0_B s0_tp (by decide +kernel)
def s0_P:List (List Nat):=[]
def s0_d_2:List (List Nat):=[[y3,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2:LN true s0_T 2 s0_d_2:=lSF (nl:=0) (nx:=[]) (dH s0_P 0 0 []) s0_cfg (LN0 true s0_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L:Lw true s0_R s0_T 3:=lSr s0_B s0_l_2 (by decide +kernel)

def s1_T:=0x1a1a1a1a1a1a1a1a
def s1_R:List Nat:=[0,1,2]
def s1_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B:bOK s1_T s1_R s1_E=true:=by decide +kernel
def s1_Z:List SD:=[(0x3333333333333333,3,[0,2],false)]
set_option maxHeartbeats 0 in
theorem s1_Z_ok:∀ s∈s1_Z,SP true s1_R s1_T s:=zC (mS (w:=0) s1_B s0_B s0_L (by decide +kernel)) zN
def s1_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s1_t:Tb:=(s1_C.map (mC true s1_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp:TP true s1_R s1_T s1_t:=mTP (cG s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM:List Nat:=[2,8,16]
def s1_QM:List Nat:=[1,4,32,64,128]
def s1_C16:=t16 s1_t.cuts
def s1_K16:=t16 (s1_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg:DC true s1_R s1_T s1_E s1_t 1 1 31 3 5 32 1057 32767 s1_PM s1_QM s1_C16 s1_K16:=mDC s1_B s1_tp (by decide +kernel)
def s1_P:List (List Nat):=[[0]]
def s1_d_3:List (List Nat):=[[y3,y2,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3:LN true s1_T 3 s1_d_3:=lSF (nl:=0) (nx:=[]) (dH s1_P 2 3 [0xe1]) s1_cfg (LN0 true s1_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L:Lw true s1_R s1_T 4:=lSr s1_B s1_l_3 (by decide +kernel)

def s2_T:=0x1e1e1e1e1e1e1e1e
def s2_R:List Nat:=[0,1,2]
def s2_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B:bOK s2_T s2_R s2_E=true:=by decide +kernel
def s2_Z:List SD:=[(0x5555555555555555,3,[1,2],false)]
set_option maxHeartbeats 0 in
theorem s2_Z_ok:∀ s∈s2_Z,SP true s2_R s2_T s:=zC (mS (w:=0) s2_B s0_B s0_L (by decide +kernel)) zN
def s2_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s2_t:Tb:=(s2_C.map (mC true s2_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp:TP true s2_R s2_T s2_t:=mTP (cG s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM:List Nat:=[2,4,8,16]
def s2_QM:List Nat:=[1,32,64,128]
def s2_C16:=t16 s2_t.cuts
def s2_K16:=t16 (s2_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg:DC true s2_R s2_T s2_E s2_t 1 1 15 4 4 16 4369 65535 s2_PM s2_QM s2_C16 s2_K16:=mDC s2_B s2_tp (by decide +kernel)
def s2_P:List (List Nat):=[[0]]
def s2_d_3:List (List Nat):=[[y3,y2,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3:LN true s2_T 3 s2_d_3:=lSF (nl:=0) (nx:=[]) (dH s2_P 2 3 [0xe2]) s2_cfg (LN0 true s2_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L:Lw true s2_R s2_T 4:=lSr s2_B s2_l_3 (by decide +kernel)

def s3_T:=0x2c2c2c2c2c2c2c2c
def s3_R:List Nat:=[0,1,2]
def s3_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B:bOK s3_T s3_R s3_E=true:=by decide +kernel
def s3_Z:List SD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
set_option maxHeartbeats 0 in
theorem s3_Z_ok:∀ s∈s3_Z,SP true s3_R s3_T s:=zC (mS (w:=1) s3_B s0_B s0_L (by decide +kernel)) zN
def s3_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s3_t:Tb:=(s3_C.map (mC true s3_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp:TP true s3_R s3_T s3_t:=mTP (cG s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM:List Nat:=[4,8,32]
def s3_QM:List Nat:=[1,2,16,64,128]
def s3_C16:=t16 s3_t.cuts
def s3_K16:=t16 (s3_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg:DC true s3_R s3_T s3_E s3_t 1 1 31 3 5 32 1057 32767 s3_PM s3_QM s3_C16 s3_K16:=mDC s3_B s3_tp (by decide +kernel)
def s3_P:List (List Nat):=[[0]]
def s3_d_3:List (List Nat):=[[y3,y2,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3:LN true s3_T 3 s3_d_3:=lSF (nl:=0) (nx:=[]) (dH s3_P 2 3 [0xe1]) s3_cfg (LN0 true s3_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L:Lw true s3_R s3_T 4:=lSr s3_B s3_l_3 (by decide +kernel)

def s4_T:=0x3ec03ec03ec03ec
def s4_R:List Nat:=[0,1,2,3]
def s4_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s4_B:bOK s4_T s4_R s4_E=true:=by decide +kernel
def s4_Z:List SD:=[(0x5555555555555555,4,[1,2,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0x3333333333333333,4,[0,3,2],false),(0x505050505050505,3,[1,3],false)]
set_option maxHeartbeats 0 in
theorem s4_Z_ok:∀ s∈s4_Z,SP true s4_R s4_T s:=zC (mS (w:=0) s4_B s1_B s1_L (by decide +kernel)) (zC (mS (w:=1) s4_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=0) s4_B s3_B s3_L (by decide +kernel)) (zC (mS (w:=0) s4_B s0_B s0_L (by decide +kernel)) zN)))
def s4_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s4_t:Tb:=(s4_C.map (mC true s4_Z),[],[[]],[2,3,5,6,7,8,9],[0,1,4,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s4_tp:TP true s4_R s4_T s4_t:=mTP (cG s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM:List Nat:=[4,8,32,64,128,256,512]
def s4_QM:List Nat:=[1,2,16,1024,2048,4096,8192,16384,32768]
def s4_C16:=t16 s4_t.cuts
def s4_K16:=t16 (s4_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg:DC true s4_R s4_T s4_E s4_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff s4_PM s4_QM s4_C16 s4_K16:=mDC s4_B s4_tp (by decide +kernel)
def s4_P:List (List Nat):=[[0,1,2,3]]
def s4_d_5:List (List Nat):=[[y3,y2,y5,y0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_5:LN true s4_T 5 s4_d_5:=lSF (nl:=0) (nx:=[]) (dH s4_P 14 18 [0x110e41e2002e73e1]) s4_cfg (LN0 true s4_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L:Lw true s4_R s4_T 6:=lSr s4_B s4_l_5 (by decide +kernel)

def s5_T:=0x3e3e3e3e3e3e3e3e
def s5_R:List Nat:=[0,1,2]
def s5_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B:bOK s5_T s5_R s5_E=true:=by decide +kernel
def s5_Z:List SD:=[(0x5555555555555555,3,[1,2],false)]
set_option maxHeartbeats 0 in
theorem s5_Z_ok:∀ s∈s5_Z,SP true s5_R s5_T s:=zC (mS (w:=0) s5_B s0_B s0_L (by decide +kernel)) zN
def s5_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s5_t:Tb:=(s5_C.map (mC true s5_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp:TP true s5_R s5_T s5_t:=mTP (cG s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM:List Nat:=[2,4,8,16,32]
def s5_QM:List Nat:=[1,64,128]
def s5_C16:=t16 s5_t.cuts
def s5_K16:=t16 (s5_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg:DC true s5_R s5_T s5_E s5_t 1 1 7 5 3 8 4681 32767 s5_PM s5_QM s5_C16 s5_K16:=mDC s5_B s5_tp (by decide +kernel)
def s5_P:List (List Nat):=[[0]]
def s5_d_3:List (List Nat):=[[y3,y2,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3:LN true s5_T 3 s5_d_3:=lSF (nl:=0) (nx:=[]) (dH s5_P 2 3 [0xe1]) s5_cfg (LN0 true s5_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L:Lw true s5_R s5_T 4:=lSr s5_B s5_l_3 (by decide +kernel)

def s6_T:=0xbebebebebebebebe
def s6_R:List Nat:=[0,1,2]
def s6_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B:bOK s6_T s6_R s6_E=true:=by decide +kernel
def s6_Z:List SD:=[(0x5555555555555555,3,[1,2],false)]
set_option maxHeartbeats 0 in
theorem s6_Z_ok:∀ s∈s6_Z,SP true s6_R s6_T s:=zC (mS (w:=0) s6_B s0_B s0_L (by decide +kernel)) zN
def s6_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s6_t:Tb:=(s6_C.map (mC true s6_Z),[],[[],[1]],[1,2,3,4,5,7],[0,6])
set_option maxHeartbeats 0 in
theorem s6_tp:TP true s6_R s6_T s6_t:=mTP (cG s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM:List Nat:=[2,4,8,16,32,128]
def s6_QM:List Nat:=[1,64]
def s6_C16:=t16 s6_t.cuts
def s6_K16:=t16 (s6_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg:DC true s6_R s6_T s6_E s6_t 1 1 3 6 2 4 1365 4095 s6_PM s6_QM s6_C16 s6_K16:=mDC s6_B s6_tp (by decide +kernel)
def s6_P:List (List Nat):=[[0]]
def s6_d_3:List (List Nat):=[[y3,y2,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3:LN true s6_T 3 s6_d_3:=lSF (nl:=0) (nx:=[]) (dH s6_P 2 3 [0xe1]) s6_cfg (LN0 true s6_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L:Lw true s6_R s6_T 4:=lSr s6_B s6_l_3 (by decide +kernel)

def s7_T:=0xbfe0bfe0bfe0bfe
def s7_R:List Nat:=[0,1,2,3]
def s7_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B:bOK s7_T s7_R s7_E=true:=by decide +kernel
def s7_Z:List SD:=[(0x5555555555555555,4,[1,2,3],false),(0x3333333333333333,4,[0,2,3],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem s7_Z_ok:∀ s∈s7_Z,SP true s7_R s7_T s:=zC (mS (w:=0) s7_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=0) s7_B s5_B s5_L (by decide +kernel)) (zC (mS (w:=0) s7_B s6_B s6_L (by decide +kernel)) zN))
def s7_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(2,[]),(1,[])]
def s7_t:Tb:=(s7_C.map (mC true s7_Z),[],[[]],[1,2,3,4,5,6,7,8,9,11],[0,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp:TP true s7_R s7_T s7_t:=mTP (cG s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM:List Nat:=[2,4,8,16,32,64,128,256,512,2048]
def s7_QM:List Nat:=[1,1024,4096,8192,16384,32768]
def s7_C16:=t16 s7_t.cuts
def s7_K16:=t16 (s7_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg:DC true s7_R s7_T s7_E s7_t 3 3 63 10 6 64 0x41041041041041 0xfffffffffffffff s7_PM s7_QM s7_C16 s7_K16:=mDC s7_B s7_tp (by decide +kernel)
def s7_P:List (List Nat):=[[1,0,2]]
def s7_d_5:List (List Nat):=[[y3,y2,y5,y0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5:LN true s7_T 5 s7_d_5:=lSF (nl:=0) (nx:=[]) (dH s7_P 12 18 [0x1e50e11e10e32e10e1]) s7_cfg (LN0 true s7_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L:Lw true s7_R s7_T 6:=lSr s7_B s7_l_5 (by decide +kernel)

def s8_T:=0x8ffa8ffa8ffa8ffa
def s8_R:List Nat:=[0,1,2,3]
def s8_E:List (Nat×Nat×Nat):=[(0,0,1),(1,13,15),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s8_B:bOK s8_T s8_R s8_E=true:=by decide +kernel
def s8_Z:List SD:=[(0x3333333333333333,4,[0,2,3],false),(0xcccccccccccccccc,4,[0,2,3],false),(0x1111111111111111,3,[2,3],false)]
set_option maxHeartbeats 0 in
theorem s8_Z_ok:∀ s∈s8_Z,SP true s8_R s8_T s:=zC (mS (w:=0) s8_B s5_B s5_L (by decide +kernel)) (zC (mS (w:=2) s8_B s6_B s6_L (by decide +kernel)) (zC (mS (w:=0) s8_B s0_B s0_L (by decide +kernel)) zN))
def s8_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s8_t:Tb:=(s8_C.map (mC true s8_Z),[],[[],[2]],[1,3,4,5,6,7,8,9,10,11,15],[0,2,12,13,14])
set_option maxHeartbeats 0 in
theorem s8_tp:TP true s8_R s8_T s8_t:=mTP (cG s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM:List Nat:=[2,8,16,32,64,128,256,512,1024,2048,32768]
def s8_QM:List Nat:=[1,4,4096,8192,16384]
def s8_C16:=t16 s8_t.cuts
def s8_K16:=t16 (s8_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg:DC true s8_R s8_T s8_E s8_t 3 3 31 11 5 32 0x4210842108421 0x7fffffffffffff s8_PM s8_QM s8_C16 s8_K16:=mDC s8_B s8_tp (by decide +kernel)
def s8_P:List (List Nat):=[[1,0,3,4,2,5,8]]
def s8_d_3:List (List Nat):=[[y3,y2,y3k,yG],[y89,y2,y5,y0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3:LN true s8_T 3 s8_d_3:=lSF (nl:=0) (nx:=[]) (dH s8_P 0 0 []) s8_cfg (LN0 true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3:=t16 s8_d_3
theorem s8_n_3:2=s8_d_3.length:=rfl
def s8_d_4:List (List Nat):=[[y3,y2,y3k,y5,y0],[y3,y2,y5,y0,yG],[y4h,y3,y2,y5,y0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4:LN true s8_T 4 s8_d_4:=lSF (nl:=2) (nx:=s8_x_3) (dH s8_P 10 10 [0x1021023401]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4:=t16 s8_d_4
theorem s8_n_4:3=s8_d_4.length:=rfl
def s8_d_5:List (List Nat):=[[y3,y2,y5,y0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5:LN true s8_T 5 s8_d_5:=lSF (nl:=3) (nx:=s8_x_4) (dH s8_P 15 18 [0x1e1004ea001e102356]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L:Lw true s8_R s8_T 6:=lSr s8_B s8_l_5 (by decide +kernel)

def s9_T:=0x3ee03ee03ee03ee
def s9_R:List Nat:=[0,1,2,3]
def s9_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s9_B:bOK s9_T s9_R s9_E=true:=by decide +kernel
def s9_Z:List SD:=[(0x5555555555555555,4,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s9_Z_ok:∀ s∈s9_Z,SP true s9_R s9_T s:=zC (mS (w:=0) s9_B s1_B s1_L (by decide +kernel)) zN
def s9_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s9_t:Tb:=(s9_C.map (mC true s9_Z),[],[[]],[1,2,3,5,6,7,8,9],[0,4,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp:TP true s9_R s9_T s9_t:=mTP (cG s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM:List Nat:=[2,4,8,32,64,128,256,512]
def s9_QM:List Nat:=[1,16,1024,2048,4096,8192,16384,32768]
def s9_C16:=t16 s9_t.cuts
def s9_K16:=t16 (s9_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg:DC true s9_R s9_T s9_E s9_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff s9_PM s9_QM s9_C16 s9_K16:=mDC s9_B s9_tp (by decide +kernel)
def s9_P:List (List Nat):=[[0]]
def s9_d_4:List (List Nat):=[[y3,y2,y5,y0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4:LN true s9_T 4 s9_d_4:=lSF (nl:=0) (nx:=[]) (dH s9_P 2 3 [0xe5]) s9_cfg (LN0 true s9_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L:Lw true s9_R s9_T 5:=lSr s9_B s9_l_4 (by decide +kernel)

def s10_T:=0x2e2e2e2e2e2e2e2e
def s10_R:List Nat:=[0,1,2]
def s10_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s10_B:bOK s10_T s10_R s10_E=true:=by decide +kernel
def s10_Z:List SD:=[]
theorem s10_Z_ok:∀ s∈s10_Z,SP true s10_R s10_T s:=zN
def s10_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s10_t:Tb:=(s10_C.map (mC true s10_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s10_tp:TP true s10_R s10_T s10_t:=mTP (cG s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM:List Nat:=[2,4,8,32]
def s10_QM:List Nat:=[1,16,64,128]
def s10_C16:=t16 s10_t.cuts
def s10_K16:=t16 (s10_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg:DC true s10_R s10_T s10_E s10_t 0 0 15 4 4 16 4369 65535 s10_PM s10_QM s10_C16 s10_K16:=mDC s10_B s10_tp (by decide +kernel)
def s10_P:List (List Nat):=[]
def s10_d_2:List (List Nat):=[[y3,y2,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_2:LN true s10_T 2 s10_d_2:=lSF (nl:=0) (nx:=[]) (dH s10_P 0 0 []) s10_cfg (LN0 true s10_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L:Lw true s10_R s10_T 3:=lSr s10_B s10_l_2 (by decide +kernel)

def s11_T:=0x8ffefa008ffefa
def s11_R:List Nat:=[0,1,2,3,4]
def s11_E:List (Nat×Nat×Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s11_B:bOK s11_T s11_R s11_E=true:=by decide +kernel
def s11_Z:List SD:=[(0x5555555555555555,6,[1,2,3,4],false),(0xcccccccccccccccc,6,[0,2,3,4],false),(0xff00ff00ff00ff,6,[0,1,2,4],false),(0x3333333333333333,5,[0,2,3,4],false),(0x4444444444444444,4,[2,3,4],false),(0x33003300330033,4,[0,2,4],false),(0xcc00cc00cc00cc,4,[0,2,4],false),(0x55005500550055,3,[2,4],false),(0x303030303030303,3,[0,4,3],false),(0x404040404040404,3,[3,4],false),(0x11001100110011,3,[2,4],false),(0x44004400440044,3,[2,4],false)]
set_option maxHeartbeats 0 in
theorem s11_Z_ok:∀ s∈s11_Z,SP true s11_R s11_T s:=zC (mS (w:=0) s11_B s4_B s4_L (by decide +kernel)) (zC (mS (w:=2) s11_B s7_B s7_L (by decide +kernel)) (zC (mS (w:=0) s11_B s8_B s8_L (by decide +kernel)) (zC (mS (w:=0) s11_B s9_B s9_L (by decide +kernel)) (zC (mS (w:=2) s11_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=0) s11_B s5_B s5_L (by decide +kernel)) (zC (mS (w:=2) s11_B s6_B s6_L (by decide +kernel)) (zC (mS (w:=0) s11_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=0) s11_B s10_B s10_L (by decide +kernel)) (zC (mS (w:=2) s11_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=0) s11_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=2) s11_B s0_B s0_L (by decide +kernel)) zN)))))))))))
def s11_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(9,[]),(2,[(3,0,1)]),(5,[]),(2,[(1,0,2)]),(2,[(3,0,2)]),(1,[(1,0,2)]),(7,[]),(10,[]),(6,[]),(2,[(0,2,3)]),(2,[(1,2,3)]),(2,[(2,2,3)]),(2,[(3,2,3)]),(11,[]),(2,[(0,2,3),(1,2,3)]),(8,[]),(2,[(2,2,3),(1,4,0)]),(2,[(3,2,3),(1,4,0)])]
def s11_t:Tb:=(s11_C.map (mC true s11_Z),[],[[]],[1,3,4,5,6,7,9,10,11,12,13,14,15,16,17,18,19,23],[0,2,8,20,21,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s11_tp:TP true s11_R s11_T s11_t:=mTP (cG s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM:List Nat:=[2,8,16,32,64,128,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,0x800000]
def s11_QM:List Nat:=[1,4,256,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s11_C16:=t16 s11_t.cuts
def s11_K16:=t16 (s11_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg:DC true s11_R s11_T s11_E s11_t 23 23 16383 18 14 16384 (oL [0x100040010004001,0x10004001000400,0x1000400100040,0x400100040010004]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) s11_PM s11_QM s11_C16 s11_K16:=mDC s11_B s11_tp (by decide +kernel)
def s11_P:List (List Nat):=[[5,12,13,15,17,2,0,1,22,16,31,27,20,3,49,14],[24,25,47,23,42,50,7,26,28,29,30,39,53,54,81,85],[100,109,18,33,36,40,44,45,51,56,19,32,34,35,41,61],[69,74,75,79,83,87,89,94,98,102,106,120,194,205,37,38],[43,57,58,59,60,67,72,76,78,80,82,84,88,90,95,96],[97,105,107,112,113,121,162,241,4,46,48,55,62,63,64,66],[73,86,91,93,101,103,104,110,115,133,134,149,157,206,52,65],[68,70,71,77,92,99,116,117,118,119,122,123,126,127,128,129],[141,142,144,147,148,155,161,163,198,211,213,217,218,229,230,239],[240,21,108,111,114,124,130,131,132,136,137,138,139,140,145,150],[151,152,156,158,159,160,164,167,168,169,170,184,186,188,196,197],[200,201,234,238,246,249,250,251,252,253,254,255,257,258,264,300],[303,305,309,310,313,317,125,135,143,146,153,154,165,166,171,172],[173,174,175,176,177,178,179,180,181,182,183,185,187,189,190,191],[192,193,195,199,202,203,204,207,208,209,210,219,221,237,243,244],[256,261,262,263,267,268,269,270,271,272,273,274,275,276,277,278],[279,287,288,290,291,292,293,295,296,297,298]]
def s11_d_3:List (List Nat):=[[y65,yK,y0,y1],[y8a,y5,y0,y1],[y8b,y2,y0,y10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3:LN true s11_T 3 s11_d_3:=lSF (nl:=0) (nx:=[]) (dH s11_P 0 0 []) s11_cfg (LN0 true s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3:=t16 s11_d_3
theorem s11_n_3:3=s11_d_3.length:=rfl
def s11_d_4_0:List (List Nat):=[[yz,y1z,yK,y0,y1],[y1z,y5,y0,y1,y1A],[yr,y1z,y5,yK,y1],[y1B,y2A,yK,y0,y1],[y1B,y5,y0,y1,y1A],[yz,y1B,yK,y0,y1],[y2,yK,y21,yG,y1],[yF,y2,yK,y0,y10],[y3,y2,y0,y10,y1A],[y66,yr,y3,y2,y5],[y56,y5,y0,y1,y1A],[yH,y57,y5,y0,y1],[y1J,y3,y2,y1V,y1],[y2N,y2,y5,y1V,y1],[y2,y5,y1V,y67,y1],[y1K,y2,y5,y1V,y1],[y3,y2,y0,y10,y4i],[y1w,y2,y0,y10,yS],[y68,y3,y2,yG,y1],[y69,yH,y2,y0,y1],[y2o,y1z,y5,y0,y1],[yr,y1z,y5,y1,yS],[y34,y1z,y5,y1,yS],[y2d,y3,y1z,y5,y1],[yH,y1z,y5,y0,y1],[y3,y65,y5,y0,y1],[yr,y2N,y1z,y5,y1],[y2o,y1B,y5,y0,y1],[y1C,y34,y3,y2,y5],[yH,y6a,y5,y0,y1],[y1B,yH,y5,y0,y1],[y3,y2,y2A,y0,y10],[y1t,y3,y2,y10,yE],[yH,y2,y4j,y0,y1],[y3,y1x,y0,y10,yE],[y2e,y1x,y0,yG,y1],[yr,y3,y1x,y5,y10],[y8c,y3,y5,y0,y1],[y2d,y3,y1x,y5,y1],[y1K,y1x,y5,y0,y1],[y3,y8d,y5,y0,y1],[yH,y1x,y5,y0,y1],[y3,y8e,y5,y0,y1],[y2O,y3,y0,y10,yE],[y2O,y1K,y5,y0,y1],[y2P,y3,y2,y0,y10],[y58,y3,y2,y0,y1],[y58,y3,y2,y0,y10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4_0:LN true s11_T 4 s11_d_4_0:=lSF (nl:=3) (nx:=s11_x_3) (dH s11_P 7 12 [0xb80e0b51b8b6]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_d_4_1:List (List Nat):=[[y58,y3,y2,y0,yE],[yr,y2e,y2,yG,y1],[y2e,y2,y0,y10,y1],[y13,y2e,y2,y0,y1],[yH,y2,y5,y0,y10],[y1C,yH,y2,y5,y0],[yr,y2,y59,yG,y1],[y8f,y3,y2,y5,y0],[y1K,y2,y5,y0,y10],[y2d,y3,y5a,y5,y1],[y1C,y1K,y2,y5,y0],[y1K,y6b,y5,y0,y1],[y1K,y4k,y5,y0,y1],[y6c,y5,y0,y5b,y1],[yH,y1l,y5,y0,y1],[y3l,y6d,y2,y0,y1],[y3l,y3,y8g,y0,y1],[yH,y2Q,y0,y1,yE],[y2d,y3,y2p,y5,y1],[yz,y6d,y2,y0,y1],[yz,y2e,y1l,y0,y1],[y2e,y2,y0,y1W,y1],[y1J,y2e,y2,y0,y1],[y1J,y3,y2,y3m,y1],[y3l,yH,y2,y0,y1],[y3l,y3,y1l,y0,y1],[yH,y2Q,y0,y1,y1A],[yH,y4k,y5,y0,y1],[yH,y2,y8h,y0,y1],[yH,y8i,y5,y0,y1],[yH,y2p,y5,y0,y1],[y1K,y2Q,y5,y0,y1],[y1K,y1l,y5,y0,y1],[y8j,y3,y2,y0,y1],[y1J,y6e,y2,y0,y1],[y3,y2,y8k,y0,y1],[y13,y2,y59,y0,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4_1:LN true s11_T 4 s11_d_4_1:=lSF (nl:=3) (nx:=s11_x_3) (dH s11_P 2 2 [0x0]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_d_4:List (List Nat):=(s11_d_4_0 ++ s11_d_4_1)
theorem s11_l_4:LN true s11_T 4 s11_d_4:=(LNa s11_l_4_0 s11_l_4_1)
def s11_x_4:=t16 s11_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_4:85=s11_d_4.length:=by decide +kernel
def s11_d_5_0:List (List Nat):=[[y1z,y5,yK,y0,y1],[yz,y2,yK,y0,yB,y1],[y2,y5,y0,yB,y1,y1A],[yr,y2,y5,yK,yB,y1],[y35,y2,y5,yK,y0,y1],[yF,y1B,y5,yK,y0,y1],[y1B,y5,yK,y0,y1],[yF,y2,y2A,yK,y0,y1],[yF,y2,y5,y0,y1,y1A],[y2,y5,yK,y0,y21,y1],[yF,y2,yK,y0,yG,y1],[yz,yF,y2,yK,y0,y1],[y3w,y2,yK,y0,yG,y1],[y3,y2,y0,yG,y1,y1A],[yr,y3,y2,yK,yG,y1],[y3,y2,yK,y0,y10,y1],[y13,y3,y2,yK,y0,y1],[yz,yH,y2,yK,y0,y1],[yz,y3,y1l,yK,y0,y1],[yz,y3,y2,y0,y1,y1A],[y3,y2,yK,y0,y1W,y1],[y3w,y2,y5,y0,y4l,y1],[yr,y3,y2,y5,y4l,y1],[y3,y2,y5,y0,y8l,y1],[y3,y2,y5,y0,y1,y8m],[y66,y3,y2,y5,y0,y1],[y8n,y3,y2,y5,y0,y1],[y2P,y2,y5,y0,y1,y1A],[y2o,y3,y2,y0,y1,y1A],[y8o,y3,y2,y5,y0,y1],[y36,yH,y2,y5,y0,y1],[yH,y2,y5,y0,y1],[y36,y3,y57,y5,y0,y1],[y36,y3,y2,y2A,y0,y1],[y3,y2,y5,y0,y8p,y1],[y3x,y2,y5,yK,y0,y1],[y1J,y3,y2,yK,y0,y1],[y8q,y3,y2,y5,y0,y1],[y3,y2,y5,y8r,y0,y1],[y6f,y5,y0,y1,yS],[y2,y5,y0,y1V,y1,yS],[y3,y2,y5,y1V,y1,y11],[yr,y3,y2,y5,y1V,y1],[y3,y2,y5,y0,y6g,y1],[y3,y2,y5,y0,y1,y6h],[y6i,y3,y2,y5,y0,y1],[y6j,y3,y2,y5,y0,y1],[y2,y5,y1V,y1,yS]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_0:LN true s11_T 5 s11_d_5_0:=lSF (nl:=85) (nx:=s11_x_4) (dH s11_P 80 113 [0x1e50b8b501b600b8b51b610bcb001e30bdb00bcb00be10be0bf00bd0e1a110bfa0e61d0100d0801c81e00d1d10e710d20c90e111010e080e3]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_1:List (List Nat):=[[y3,y2,y5,y6g,y1V,y1],[y3,y2,y5,y1V,y1,y6h],[y6i,y3,y2,y5,y1V,y1],[y6j,y3,y2,y5,y1V,y1],[y3,y2,y0,yG,y1,y4i],[yz,y3,y2,y0,y1,y4i],[y8s,y3,y2,y5,y0,y1],[y5c,yH,y2,y5,y0,y1],[y5c,y2,y5,y0,y1,yS],[y3,y2,y5,y0,y8t,y1],[yH,y2,y5,y0,y1,yS],[y1w,y2,y0,yG,y1,yS],[yz,y1w,y2,y0,y1,yS],[y2o,y1w,y2,y0,y1,yS],[yr,y1w,y3,y2,yG,y1],[y1w,y3,y2,y0,y10,y1],[y13,y1w,y3,y2,y0,y1],[yz,y69,y3,y2,y0,y1],[yz,y1w,yH,y2,y0,y1],[yz,y1w,y3,y1l,y0,y1],[y1w,y3,y2,y0,y1W,y1],[y3,y8u,y2,y5,y0,y1],[y1J,y1w,y3,y2,y0,y1],[y68,y3,y2,y5,y0,y1],[y1w,y2N,y2,y5,y0,y1],[y1z,y5,y0,y1,yS],[y2o,y2,y5,y0,yB,y1],[yr,y2,y5,yB,y1,yS],[y34,y2,y5,yB,y1,yS],[y35,y2,y5,y0,y1,yS],[y3,y1z,y5,y0,y1,yE],[yz,y3,y1z,y5,y0,y1],[yr,y3,y1z,y5,y1],[y2d,y3,y2,y5,yB,y1],[y8v,y3,y2,y5,y0,y1],[yH,y2,y5,y0,yB,y1],[y3,y2,y5,y0,y6k,y1],[yr,y2N,y2,y5,yB,y1],[yr,y3,y2,y5,y1,y3y],[y3x,y2,y5,y0,y1,y3y],[y8w,y3,y2,y5,y0,y1],[y34,y3,y2,y5,y1,y3y],[y35,y2N,y2,y5,y0,y1],[y3,y2,y5,y8x,y0,y1],[y35,y3,y2,y5,y21,y1],[yF,y5d,y5,y0,y1,yS],[yF,y1B,y5,y0,y1,yS],[y1B,y5,y0,y1,yS]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_1:LN true s11_T 5 s11_d_5_1:=lSF (nl:=85) (nx:=s11_x_4) (dH s11_P 93 11 [0xf0300110100d2f040c0110100ca0e0d321c0ca10b9b90e1100d200d381c91e1b5f051cb1cc110f051cbcc11b511f1eb71f1f1b8b31e2b61cb1e1f1e011b7010b,0x301e7b0ba11]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_2:List (List Nat):=[[y2,y5,y0,y21,y1,yS],[y2o,yF,y2,y5,y0,y1],[y3w,y2,y5,y0,y1,yS],[y34,y3,y2,y5,yG,y1],[y3,y2,y5,y0,y10,yS],[y1C,y3,y2,y5,y0,yS],[y3,y2,y5,y0,y8y,y1],[y8z,y3,y2,y5,y0,y1],[y8A,y3,y2,y5,y0,y1],[y2P,y2,y5,y0,y1,yS],[y2o,y3,y2,y0,y1,yE],[y2o,yH,y2,y5,y0,y1],[y2o,y3,y6a,y5,y0,y1],[y3,y2,y5,y0,y8B,y1],[y3x,y2,y5,y0,y1,yS],[y34,y3,y2,y5,y1,y11],[y3,y2,y5,y8C,y0,y1],[y1B,y3,y5,y2A,y0,y1],[y36,y1B,y3,y5,y0,y1],[y1B,y3,y5,y0,y1,yE],[yz,y1B,y3,y5,y0,y1],[y3,y2,y2A,y0,yG,y1],[yz,y3,y2,y2A,y0,y1],[y3,y2,y5,y0,y8D,y1],[y8E,y3,y2,y5,y0,y1],[yF,yH,y2,y5,y0,y1],[y3,y2,y5,y21,yG,y1],[y8F,y3,y2,y5,y0,y1],[yr,y3,y2,y5,y21,y1],[yF,y2N,y2,y5,y0,y1],[y8G,y3,y2,y5,y0,y1],[y8H,y3,y2,y5,y0,y1],[yF,y3,y2,y5,y0,y10],[y1C,yF,y3,y2,y5,y0],[y6l,y6m,y2,y5,y0,y1],[y6m,y2,y5,y0,y1],[y1t,y3,y2,yG,y1,yE],[y1t,y3,y2,y5,y10,y1],[y13,y1t,y3,y2,y5,y1],[y1t,y2d,y3,y2,y5,y1],[y1t,yH,y2,y5,y0,y1],[y1t,y3,y2,y5,y2R,y1],[yz,y3,y2,y4j,y0,y1],[yH,y1D,y2,y5,y0,y1],[y3,y2,y6n,y0,y1,yE],[y3z,yH,y2,y5,y0,y1],[y3,y2,y5,y0,y1,y8I],[y3,y8J,y2,y5,y0,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_2:LN true s11_T 5 s11_d_5_2:=lSF (nl:=85) (nx:=s11_x_4) (dH s11_P 75 107 [0x1ba00801cdcaa1cd10801e20f33f330e01bcb010c1b00e0c10bd1c2110e1c10be0e01011010c20bf0122f202e0f2022ce2ce0010e08]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_3:List (List Nat):=[[yr,y3w,y3,y2,y5,y1],[y3,y1x,y0,yG,y1,yE],[y22,y3,y1x,y0,yG,y1],[yr,y3,y1x,y5,yG,y1],[y3,y1x,y5,y0,y10,y1],[y3,y1x,y5,y0,y1,y1E],[y1C,y3,y1x,y5,y0,y1],[y13,y3,y1x,y5,y0,y1],[y3,y1x,y5,y0,y1,yE],[yz,y3,y1x,y5,y0,y1],[yr,y3,y1x,y5,y1],[y2O,y3,y0,yG,y1,yE],[yr,y2O,y3,y5,yG,y1],[y2O,y3,y5,y0,y10,y1],[y2O,y3,y5,y0,y1,y1E],[y1C,y2O,y3,y5,y0,y1],[y13,y2O,y3,y5,y0,y1],[y2d,y3,y2,y5,yG,y1],[y3,y2,y5,y0,y10,yE],[y1C,y3,y2,y5,y0,yE],[y2P,y3,y2,y0,yG,y1],[yr,y3,y2,yG,y1,yE],[y2d,y3,y2,yG,y1,yE],[y3,y2,y0,y10,yG,yE],[y3,y2,y0,y10,y1,yE],[y3,y2,y0,y10,yE],[y1C,y3,y2,y0,yG,yE],[y13,y3,y2,y0,y1,yE],[y2e,y2,y0,yG,y1],[y22,yr,y3,y2,yG,y1],[y22,y3,y2,y0,y10,y1],[y22,y13,y3,y2,y0,y1],[yH,y2,y5,y0,yG,y1],[y3,y2,y5,y1W,yG,y1],[yz,y3,y2,y5,y0,y10],[y1C,yz,y3,y2,y5,y0],[yr,y3,y2,y2R,yG,y1],[yr,y3,y2,y5e,yG,y1],[yr,y3,y2,y5,y1,y1E],[yr,y3,y2,y5,y3m,y1],[yr,y3,y2,y5,y10,yG],[y1C,yr,y3,y2,y5,yG],[y1C,yr,y3,y2,y5,y1],[y3,y2,y5,y0,y10,y1E],[y13,y3,y2,y5,y0,y10],[y3,y2,y5,y0,y67,y1],[y1C,y3,y2,y5,y0,y1E],[y8K,y3,y2,y5,y0,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_3:LN true s11_T 5 s11_d_5_3:=lSF (nl:=85) (nx:=s11_x_4) (dH s11_P 91 52 [0xf061f07220f081f061f08f09d401f211f221d4f231f341e2f241011f24f220f09f0a00d4001f359f06f24d5af35cff20f36f37cfe00e1f070e0f56f0bf25d63,0xf0b2f252cfd5d6f230d7f0c0d7cfcff0cf38201f083f0dd8cfe0]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_4:List (List Nat):=[[y3,y5a,y5,y0,y1,y1E],[y8L,y3,y5,y0,y1,y1E],[y1J,y3,y2,y0,y1,y1E],[y2d,y3,y2,y5,y1,y1E],[y1C,y13,y3,y2,y5,y0],[y3,y8M,y2,y5,y0,y1],[y1C,y3,y2,y5,y3m,y1],[y1K,y2,y5,y0,yG,y1],[y13,y1K,y2,y5,y0,y1],[y3,y1K,y2,y5,y0,y1],[y1K,y2,y5,y0,y1],[y13,y8N,y2,y5,y0,y1],[y13,y3,y6b,y5,y0,y1],[y13,y3,y4k,y5,y0,y1],[y13,y3,y2,y2R,y0,y1],[y13,y3,y2,y5,y1W,y1],[y2,y5,y0,y3W,y5b,y1],[y2,y5,y0,y5b,y1],[y6c,y3,y5,y0,y3W,y1],[y3,y2,y0,y3W,y1,yE],[y3,y2,y0,y8O,y1,yE],[y3,y8P,y5,y0,y3n,y1],[y3,y2,y0,y3n,y1,yE],[yr,y3,y2,y5,y3n,y1],[yz,yH,y2,y5,y0,y1],[yz,y3,y1l,y5,y0,y1],[yz,y3,y2,y0,y1,yE],[y3l,y3,y2,y0,y1,yE],[y3l,y3,y2,y0,y1],[y3,y2,ye,y2R,y0,y1],[y56,y3,y5,y0,y1,yE],[yz,y2P,y3,y2,y0,y1],[y2P,y56,y3,y5,y0,y1],[y3,y2,y5,y0,y8Q,y1],[yH,y2,y5,y0,y1,yE],[y3,y1l,y5,y0,y1,yE],[yz,yH,y2,y0,y1,yE],[yz,y3X,y2,y0,y1,yE],[yz,y3,y2Q,y0,y1,yE],[yz,y3,y1l,y0,y1,yE],[y3,y2,y0,y1W,y1,yE],[y3,y2p,y5,y0,y1,yE],[y1J,y3,y2,y0,y1,yE],[y2d,y3,y2,y5,y1,y11],[y3,y5a,y5,y0,y1,yE],[y3,y8R,y2,y5,y0,y1],[yz,y2e,y2,y0,y1],[y2e,y2,y5,y0,y1,y11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_4:LN true s11_T 5 s11_d_5_4:=lSF (nl:=85) (nx:=s11_x_4) (dH s11_P 79 9 [0xf0e1e0f0ef0dc310f21f0ad8c30f0fd9d8801f0f01d9100cfcf0f100e0f100e1cfcf110c4c40e0f2600dad5c800c8f1100f11001db11db1f0ef1200f27f39d6,0xb100f28]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_5:List (List Nat):=[[yr,y2e,y2,y5,y0,y1],[y3,y2,y5,y3m,y1,y11],[y3,y2,y5,y3m,y1,y1E],[yz,y3l,y3,y2,y0,y1],[y22,yz,yH,y2,y0,y1],[y22,yz,y3,y1l,y0,y1],[y22,y3,y2,y0,y1W,y1],[y22,y1J,y3,y2,y0,y1],[y3,yH,y1l,y5,y0,y1],[y4m,yH,y2,y5,y0,y1],[yz,yH,y2Q,y5,y0,y1],[yH,y2Q,y5,y0,y1],[yz,yH,y1l,y5,y0,y1],[yH,y1l,y2,y5,y0,y1],[yH,y1l,y5,y0,y1],[yH,y2,y5,y0,y1W,y1],[y13,yH,y2,y5,y0,y1],[yz,yH,y2,y0,y1,y1A],[y6o,y3,y2,y5,y0,y1],[y8S,yH,y2,y5,y0,y1],[y8T,yH,y2,y5,y0,y1],[yH,y2,y5,y0,y1,y1A],[yH,y2,y5,y0,y6k,y1],[y6o,yH,y2,y5,y0,y1],[yH,y2,y5,y0,y1,y11],[yr,yH,y2,y5,y0,y1],[yz,y3,y57,y5,y0,y1],[y36,y3,y1l,y5,y0,y1],[yz,y3X,y1l,y5,y0,y1],[y3X,y2,y5,y0,y1W,y1],[y13,y3X,y2,y5,y0,y1],[yz,y8U,y2,y5,y0,y1],[y3,y2Q,y5,y0,y1W,y1],[y13,y3,y2Q,y5,y0,y1],[y3,y1l,y5,y0,y1W,y1],[y13,y3,y1l,y5,y0,y1],[y8V,y3,y2,y5,y0,y1],[yr,y3,y2,y5,y1W,y1],[yz,y1K,y2,y5,y0,y1],[yz,y3,y4k,y5,y0,y1],[yz,y3,y2,y2R,y0,y1],[yz,y3,y2p,y5,y0,y1],[yr,y3x,y3,y2,y5,y1],[y3,y2,y5,y8W,y0,y1],[y3,y2p,y5,y0,y1,y1E],[y1J,y3,y2p,y5,y0,y1],[yr,y3,y2p,y5,y1,y11],[yr,y3,y2p,y5,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_5:LN true s11_T 5 s11_d_5_5:=lSF (nl:=85) (nx:=s11_x_4) (dH s11_P 87 22 [0xd6f0bb10dc0b10dcf1300f14f12f13f120f14f27f39f28dc0c4ce0c4f11f150e0f110e010ddd7f1508f3a00c50f290d10e0c40c408010e01de01f2a12200def,0x2add10e0f29121100db1e0]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_6:List (List Nat):=[[y4n,y3,y5,y0,y1,y1E],[y1J,y4n,y3,y5,y0,y1],[yr,y4n,y3,y5,y1,y11],[y3,y2,y6p,y0,y1,y1E],[y6e,y2,y5,y0,y1,y11],[y6q,y1J,y3,y2,y0,y1],[yr,y1J,y3,y2,y5,y1],[y3,y8X,y2,y5,y0,y1],[y8Y,y3,y2,y5,y0,y1],[y6r,y3,y2,y2R,y0,y1],[y8Z,y3,y2,y5,y0,y1],[yr,y1K,y2,y5,y0,y1],[y13,y3,y2,y5e,y0,y1],[yr,y2,y5,y59,y0,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_6:LN true s11_T 5 s11_d_5_6:=lSF (nl:=85) (nx:=s11_x_4) (dH s11_P 26 45 [0xb101f2bb100f16f2bf16dc100801df011dff170f17f38]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5:List (List Nat):=((s11_d_5_0 ++ (s11_d_5_1 ++ s11_d_5_2)) ++ ((s11_d_5_3 ++ s11_d_5_4) ++ (s11_d_5_5 ++ s11_d_5_6)))
theorem s11_l_5:LN true s11_T 5 s11_d_5:=(LNa (LNa s11_l_5_0 (LNa s11_l_5_1 s11_l_5_2)) (LNa (LNa s11_l_5_3 s11_l_5_4) (LNa s11_l_5_5 s11_l_5_6)))
def s11_x_5:=t16 s11_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_5:302=s11_d_5.length:=by decide +kernel
def s11_d_6_0:List (List Nat):=[[y3A,y2,y5,y0,y1,yS],[y2,y5,yK,y0,yB,y1],[yF,y2,y5,yK,y0,y1],[y3,y2,yK,y0,yG,y1],[yz,y3,y2,yK,y0,y1],[y3,y2,y5,y0,y4l,y1],[y3,y2,y5,y0,y1,y1A],[y36,y3,y2,y5,y0,y1],[y3,y2,y5,yK,y0,y1,y11],[yr,y3,y2,y5,yK,y0,y1],[y6f,y3,y5,y0,y1],[y3,y2,y5,y0,y1V,y1],[y3,y2,y5,y1V,y1],[y3,y2,y5,y0,y1,y4i],[y3,y5c,y2,y5,y0,y1],[y1w,y2,y5,y0,y1,yS],[y1w,y3,y2,y0,yG,y1],[yz,y1w,y3,y2,y0,y1],[y1w,y3,y2,y5,y0,y1,y11],[yr,y1w,y3,y2,y5,y0,y1],[y2,y5,y0,yB,y1,yS],[y3,y1z,y5,y0,y1],[y3,y2,y5,y0,yB,y1,yE],[yz,y3,y2,y5,y0,yB,y1],[yr,y3,y2,y5,yB,y1],[y3,y2,y5,y0,y1,y3y],[y35,y3,y2,y5,y0,y1],[yF,y2,y5,y0,y1,yS],[y3,y2,y5,y0,yG,y1,yS],[y3,y2,y5,y0,y1,yS,yE],[yz,y3,y2,y5,y0,y1,yS],[y3,y2,y5,y0,y1,yS,y1A],[y2o,y3,y2,y5,y0,y1,yS],[y2o,y3,y2,y5,y0,y1],[y3,y2,y5,y0,y1,yS,y11],[yr,y3,y2,y5,y0,y1,yS],[y3,y2,y5,y0,y1,yS,y3y],[y34,y3,y2,y5,y0,y1,yS],[y34,y3,y2,y5,y0,y1],[yF,y3,y5d,y5,y0,y1],[yF,y1B,y3,y5,y0,y1],[y1B,y3,y5,y0,y1],[yF,y3,y2,y5,y2A,y0,y1],[y3,y2,y5,y2A,y0,y1],[y36,yF,y3,y2,y5,y0,y1],[yF,y3,y2,y5,y0,y21,y1],[y3,y2,y5,y0,y21,y1],[y35,yF,y3,y2,y5,y0,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_0:LN true s11_T 6 s11_d_6_0:=lSF (nl:=302) (nx:=s11_x_5) (dH s11_P 657 113 [0xe21e101e00e21101e00e71b81e5010b50e01e101b60e01bc1b010bd0be0bf0e0a0e0d0b00e3c800d10a0e41e00e1d20c80e11e00e21e3c90e01f03f04c01ca0,0xe3d30b90e0f05c00e3b500d10b90e2cb0e01e20e01101ccf1eb7f1fb30e1b600a0ba0e1c900b90cd1b71f3300c10c20e2f2001ce01f06b310e0f07100f080b70,0xf090b00c00d4b30bcf03cc1ef300e7f210e81e10e7f220ef301f231f34f24f0af35d51e20e8f360ef70f37f0bf25d60e7d70e1f0c0e3f0c1f0a1f380e1f0dc20,0xe3d80e71f0ed510e5f210e0f22f360e2d80e0c3c200f0f00d90e0f100e3220e11e1d70e2f0f0e01e00e11c4f26daf1100db0e4f12f27da0e5f0c0d9021f2310f,0xa0f39100f280dcd50f1300da21f341c411f141e20b6f15001dd1e0f3a1e0c51e1c51e7b81e6f141ef300f290de1e2f2ab61f2901f2b1b71f16df1011f17b31b,0x5de00f571e0c61e4bc1e0dd1e0f2a11cc11c61e0f2c1e3c7c70b70f581c61f1811f1911c7e11e00f59b30f2d1e0b01c511f3bf3c1f3d00f3ec50e2af0000f0f0,0xf1a10c901f3ff40f5af8bb7f41f421f430f440e1c30010d9b90af430cd00c30010f10f00cd00f5b0c20e5f5c01cd01f5df4210e7f1500f00f4400f2e101f2f1,0xe2c51ddc61f2e101f181e0c51f3af181e60f8cf420f181e6f3f1f2f1f3b01e00e11c7e20e0f3b0e2f3c1f3d0f5ef5f01e3bd11f3c1ef20be1e6f3d1e40f600f6,0x11e10f5e0ce0bfa0e9cef6200f451f46f8d110e1f470100f5fce0f3ec711f2d1d01e4f3e1e2f6310f460f8e1f2d1f481e2f49011c5c71f2d1]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_1:List (List Nat):=[[yF,y3,y2,y5,y0,yG,y1],[yF,y3,y2,y5,y0,y1,yE],[yz,yF,y3,y2,y5,y0,y1],[yF,y3,y2,y5,y0,y1,y11],[yr,yF,y3,y2,y5,y0,y1],[y3,y2,y5,y0,y1,y90],[y6l,y3,y2,y5,y0,y1],[y1t,y3,y2,y5,yG,y1],[y1t,y3,y2,y5,y0,y1,yE],[y1t,yz,y3,y2,y5,y0,y1],[y1t,yr,y3,y2,y5,y1],[y3,y2,y5,y4j,y0,y1],[y3,y1D,y2,y5,y0,y1,yE],[yz,y3,y1D,y2,y5,y0,y1],[y3,y2,y5,y6n,y0,y1],[y3z,y3,y2,y5,y0,y1,yE],[y3z,yz,y3,y2,y5,y0,y1],[y3,y2,y5,y0,yG,y4l,y1],[y3w,y3,y2,y5,y0,yG,y1],[y3w,y3,y2,y5,y0,y1],[y3,y1x,y5,y0,yG,y1],[y3,y1x,y5,y0,y1],[y2O,y3,y5,y0,yG,y1],[y3,y2,y5,y0,yG,y1,yE],[y3,y2,y0,yG,y1,yE],[y22,y3,y2,y0,yG,y1],[yz,y3,y2,y5,y0,yG,y1],[yr,y3,y2,y5,yG,y1],[y3,y2,y5,y0,y10,yG,y1],[y3,y2,y5,y0,y10,y1],[y3,y2,y5,y0,yG,y1,y1E],[y3,y2,y5,y0,y1,y1E],[y1C,y3,y2,y5,y0,yG,y1],[y1C,y3,y2,y5,y0,y1],[y13,y3,y2,y5,y0,yG,y1],[y13,y3,y2,y5,y0,y1],[y3,y2,y5,y0,y1,y91],[y3,y2,y5,y0,y3W,y1],[y4h,y3,y2,y0,y1,yE],[y3,y2,y5,y0,y3n,y1],[yz,y3,y2,y5,y0,y1],[y3,y2,ye,y0,y1,yE],[y3,y2,ye,y5,y0,y1,y11],[yr,y3,y2,ye,y5,y0,y1],[y3,y2,y5,y0,y1,yE,y1A],[y2P,y3,y2,y5,y0,y1,yE],[y2P,y3,y2,y5,y0,y1],[y3,y92,y2,y5,y0,y1,yE]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_1:LN true s11_T 6 s11_d_6_1:=lSF (nl:=302) (nx:=s11_x_5) (dH s11_P 633 11 [0x1f620f631f30f46b3f64c810f65f660f600a0e2f470010f61f450d121e001e1f49121f481e80e31e4f8f1f901e20e01e00e11e5001e00010e11e20e31220e22,0x1e0001e0f4a0f67f31121221f4a1f681212f690011f311221e32112112e01f6af311e12121ee0f4b1e10e31f1b110e11f4b0eb1e20011001e0f4c01e10e1f4,0xc0e2100f6b0011cb101010e010e0d20cb010cb0edf30f91f41f920e01e0f1a1e1f6c1ea0e0101e0f6df6e101f6ff93f94f95f961ef010f970f981e2f990e2110,0xe81e0f9a0e02f9bf9cf9df9ef9ff970e01f70fa0f71133400c9fa13f4af6df9a0e13f723e0fa2fa3fa4fa5fa6f013e1f010e1fa70e1220e1110b4030e1f6e0e0,0x9f73f74f4dfa80013f753e044f980f76fa900110faafab00f02f320011f03c4ccf6c221f6ff991f9b11f72f73facf02fadfaef93f9c10fa310fac9faff4ef04f,0x260fd0d40f30f40f65b4f67101001b4b40f741fa0fa4fa5f74f761010b4b4f4e4f94f9d104f70faff4f40b70fd0d61fd0d71010fd0d804f503f023f519f4f990,0x1b4f95f9efa6fadf4ffb00fd0dcf410100101101fb10e099f4f3f5af66f71fa99e0faefd0de0013f753f96f9ff4efb00fd0dffd0e0fd0e1b3fd0e2001fd0e30e,0xfd0e411f523f534f4eb4c0da4f31f01f4d0eb3e30e3fd0e7fd0e80e6fd0e910e2f770e2f770014e20e030f770fd0eb0e1110eafd0ec10e8fb20e0b4f78b4e04,0xf540c20e6f5501f1c014e00e2f1c0e1fb200f1c0fd0f2fb3cfcf00b1040144fb40f7810bab9f440e0fd0f50ba0f79ba0e3fd0f70110e01fd0f8f16110e2f430,0xfa100f79001]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_2:List (List Nat):=[[y93,y3,y2,y5,y0,y1,yE],[yz,y3,y2,y5,y0,y1,yE],[yz,y3,y2,y0,y1,yE],[y3,y2,y5,y0,y1,yE,y11],[yr,y3,y2,y5,y0,y1,yE],[y3,y2,y5,y0,y1,yE,y1E],[y2d,y3,y2,y5,y0,y1,yE],[y2d,y3,y2,y5,y0,y1],[y2e,y2,y5,y0,y1],[y3,y94,y5,y0,y1],[y3,y2,y5,y0,y3m,y1],[y3,y2,y5,y3m,y1],[y3,y2,y5,y0,y1,yE],[y22,yz,y3,y2,y0,y1],[y22,y3,y2,y5,y0,y1,y11],[y22,yr,y3,y2,y5,y0,y1],[yz,y3,yH,y2,y5,y0,y1],[yz,yH,y2,y5,y0,y1],[y3,yH,y2,y5,y0,y1],[yH,y2,y5,y0,y1],[y36,yz,y3,y2,y5,y0,y1],[yz,y3X,y2,y5,y0,y1],[y4m,yz,y3,y2,y5,y0,y1],[yz,y3,y2Q,y5,y0,y1],[yz,y3,y1l,y2,y5,y0,y1],[yz,y3,y1l,y5,y0,y1],[y3,y1l,y5,y0,y1],[yz,y3,y2,y5,y0,y1W,y1],[y3,y2,y5,y0,y1W,y1],[y13,yz,y3,y2,y5,y0,y1],[yz,y3,y2,y5,y0,y1,y11],[yr,yz,y3,y2,y5,y0,y1],[y3,y2,y5,y0,y1,y11,y3y],[y3x,y3,y2,y5,y0,y1,y11],[y3x,y3,y2,y5,y0,y1],[y3,y2p,y5,y0,y1,y11],[y3,y2p,y5,y0,y1],[y4n,y3,y5,y0,y1,y11],[y3,y2,y6p,y5,y0,y1,y11],[y3,y2,y5,y0,y1,y11,y1E],[y6q,y3,y2,y5,y0,y1,y11],[y1J,y3,y2,y5,y0,y1,y11],[y1J,y3,y2,y5,y0,y1],[yr,y3,y2,y5,y1,y11],[yr,y3,y2N,y2,y5,y0,y1],[y3,y2N,y2,y5,y0,y1],[y35,yr,y3,y2,y5,y0,y1],[y6r,yr,y3,y2,y5,y0,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_2:LN true s11_T 6 s11_d_6_2:=lSF (nl:=302) (nx:=s11_x_5) (dH s11_P 581 21 [0xf4c0010f7a00f7b0e1f7cf7df7ef7ff80f010e2b9f7900fb500f811f8213010f019f72f029fd1030f813f51f7133f013fa2f5130fd104f16010011344f513e00,0x1f2b33f68f703f8230efc0fa70e5fb6f56fb7f56fb80ef211e10ef809f839f3293990ef219fd109fb1f320e5330e0f1c0f1c13e00e0fd10afb300fb60e4f1cfb,0x900fbafbbf4d00fb7121f8311301b100fbc3fb8121f3210f4df730c10e0fbdcadbb90e1fbefbf0fc00fc1fc2fc3f7cf7a8fc4fc5800fd118db0f7c0fb90c10e6,0xdf080c30f470e51f17fd11910e1fd11a00fd11b0fd11cf5b08fd11dfd11e8f0dc30e380f690f1b0f6b00fa8080f7a0f548fc68fc70f540fd121f450c100fc8f5,0x40c20e2fc901f7d01fcafcb10e2f7d0e0fd1260f55f4b0fbe0010fbf0fc00e1f5501f7e02fccfcd20e4f7e00fc20010e0fc1fbdfc3fc8fc9010e0f7ff7b1fcef,0xcf100d3f120f7f0fba01efd00f7b0f551e1fc4fcafccfcef804f534f05f270f170fd12b1010f7544334f80fbb4f534f844e001fd12d00fd12ef85f76fc5fcbfc,0xdfcff01f534fc6121b4fd13004401f850fc7121f8411f2c1c712c6f2f1e0f2c11c7f86f2cc7e20fd132f09001e4f071e0f2e11f861e222b1fd133b1fd1341e0f,0x871f87f881ef01b1fb5b1fd1301e2f881e1c7e00fd1370fd138122f892f8922b104fd13a0fd133fd13712fd13af50f02f8299fd13b121f8333b100fd13c0fd13,0x4fd138f50fd13cf8a0fd13ef0901001f50334e30f08f2844f81fbc4f8a4e2c6f861f87f881f89f02f8a1e0f191f57c611f191e0f131e0f491e10d4fd13f001e5,0x21f481f1914f784fd1400]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_3:List (List Nat):=[[yr,y3,y2,y5,y2R,y0,y1],[y3,y2,y5,y2R,y0,y1],[y13,yr,y3,y2,y5,y0,y1],[yr,y3,y2,y5e,y5,y0,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_3:LN true s11_T 6 s11_d_6_3:=lSF (nl:=302) (nx:=s11_x_5) (dH s11_P 45 94 [0xfd140f520faaf0211d41fd14110103f6a4f5233fb4f853e3010fd142121f84b4f52fd14330fd143fd144121f321fab]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6:List (List Nat):=((s11_d_6_0 ++ s11_d_6_1) ++ (s11_d_6_2 ++ s11_d_6_3))
theorem s11_l_6:LN true s11_T 6 s11_d_6:=(LNa (LNa s11_l_6_0 s11_l_6_1) (LNa s11_l_6_2 s11_l_6_3))
def s11_x_6:=t16 s11_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_6:148=s11_d_6.length:=by decide +kernel
def s11_d_7:List (List Nat):=[[y3A,y3,y2,y5,y0,y1],[y3,y2,y5,yK,y0,y1],[y1w,y3,y2,y5,y0,y1],[y3,y2,y5,y0,yB,y1],[y3,y2,y5,y0,y1,yS],[yF,y3,y2,y5,y0,y1],[y3,y95,y2,y5,y0,y1],[y96,y3,y2,y5,y0,y1],[y1t,y3,y2,y5,y0,y1],[y3,y1D,y2,y5,y0,y1],[y3z,y3,y2,y5,y0,y1],[y3,y2,y5,y0,yG,y1],[y4h,y3,y2,y5,y0,y1],[y3,y2,ye,y5,y0,y1],[y3,y2,y5,y0,y1,yE],[y22,y3,y2,y5,y0,y1],[yz,y3,y2,y5,y0,y1],[y3,y2,y5,y0,y1,y11],[yr,y3,y2,y5,y0,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7:LN true s11_T 7 s11_d_7:=lSF (nl:=148) (nx:=s11_x_6) (dH s11_P 826 28 [0x67e066b2e0f1df1db2b2f1df1d5b2f1df1db2b25b2e0f1df1db2b2f1de70e7b80eab2e4f1d0e5fd006bbe00ef00b50e5b60ef90bc0e5b00e0bd0e050e0be0e0b,0xffd008afd008d00e570e2c80e4d1d20e1550e0c90e0f030eef040ef10c00e5cafd009d3fd009b900fd00ae00e0b506e55e106f056e00e15e1bbbbfd00bcb00bb,0xbb00fd00b7bb0bb005e0001bd10110cc0f1e0e05e2b71e0f1f1e0b316e1b86e2f0466f056e6ba66ba0e11e20101100110e0cd010f330c100c2be00f20ce1f061,0xf0711f08f1f11f09d41e06ba6110f2107001f221f2300f34f24f0abf0011f35d5f36b31e70b606e6ba6e00e11e20100f37010f0b0f251d61d71efd00e1bbe5f0,0xcbbe0f38bbbb0e3b2e10e2b2b20e5bbe40e950e0b2b200b2b200b2b20efc0b2e40e6bbe41e822110e11e022112e31ec771e8771e1f0d1e00d80f0e1e2c31efe0,0xf0f1e001e70e0771e7771e40d90f101ef00c41e001e7001ef407e21e5701e00f260da1e60bc00c0001101e0f11bd11dbf121cd1f3710200225e0f0d511f27f39,0x1100f2871010e01001e20dcf130f14f150e015e1ddf3ac5f29def2af2bf16df0ef3050e0f170e0f570ef41100c60e015e00ef22f2c0e0100f580e3f180e1b4,0xf19b4f590e6cc030f330f0b00f2dbe00f3bf3c0e130d80d90f260f3d100f3e10e0dcf130c6300f1800f00f1af00f58f1a3f3f3f4033f5ade33f8bf410e5f420e,0x260e270e2f430e4f44f5b0e11500f5c0efc0f140e6f5d9f2e9f2f00f8cf5ef5ff60f61bf0f6206f4510f460700f8df471f63f00f1af5c44f8ef48f49df440e6b,0xca0f1e040c10f250e140f0e0f100da00f150400f00f1a00f5d4f304f641e2a1d31e2f061d611f65f1f11f66f8f1212e2121211f90f4a221122f67715e0f19,0xf3ff2ef30f310f68def690f6af4b115e1f1b55f1b5e011f4cf6bf91b31e12e111f920f6cf6df6edff6f05f1b5e11e2d01b911b71151f071d7121225e0c351212,0x25dd5e0f59f40f2ff645e0f1b5e0]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_x_7:=t16 s11_d_7
theorem s11_n_7:19=s11_d_7.length:=rfl
def s11_d_8:List (List Nat):=[[y3,y2,y5,y0,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_8:LN true s11_T 8 s11_d_8:=lSF (nl:=19) (nx:=s11_x_7) (dH s11_P 40 60 [0x677b86b56b66bc656b06bdbe7bf757a7d07c875d1d25c9f03f04c05ca5d3]) s11_cfg s11_l_7 s11_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L:Lw true s11_R s11_T 9:=lSr s11_B s11_l_8 (by decide +kernel)

def s12_T:=0x2efa2efa2efa2efa
def s12_R:List Nat:=[0,1,2,3]
def s12_E:List (Nat×Nat×Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s12_B:bOK s12_T s12_R s12_E=true:=by decide +kernel
def s12_Z:List SD:=[(0x5555555555555555,4,[1,2,3],false),(0xcccccccccccccccc,4,[0,2,3],false),(0xff00ff00ff00ff00,3,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem s12_Z_ok:∀ s∈s12_Z,SP true s12_R s12_T s:=zC (mS (w:=0) s12_B s3_B s3_L (by decide +kernel)) (zC (mS (w:=2) s12_B s5_B s5_L (by decide +kernel)) (zC (mS (w:=8) s12_B s10_B s10_L (by decide +kernel)) zN))
def s12_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(0,[(0,0,2)])]
def s12_t:Tb:=(s12_C.map (mC true s12_Z),[],[[]],[1,3,4,5,6,7,9,10,11,13],[0,2,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp:TP true s12_R s12_T s12_t:=mTP (cG s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM:List Nat:=[2,8,16,32,64,128,512,1024,2048,8192]
def s12_QM:List Nat:=[1,4,256,4096,16384,32768]
def s12_C16:=t16 s12_t.cuts
def s12_K16:=t16 (s12_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg:DC true s12_R s12_T s12_E s12_t 4 4 63 10 6 64 0x41041041041041 0xfffffffffffffff s12_PM s12_QM s12_C16 s12_K16:=mDC s12_B s12_tp (by decide +kernel)
def s12_P:List (List Nat):=[[1,5,4,2,3,0,6]]
def s12_d_3:List (List Nat):=[[y2S,y97,y5,y0],[y3,y2S,y3k,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3:LN true s12_T 3 s12_d_3:=lSF (nl:=0) (nx:=[]) (dH s12_P 0 0 []) s12_cfg (LN0 true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3:=t16 s12_d_3
theorem s12_n_3:2=s12_d_3.length:=rfl
def s12_d_4:List (List Nat):=[[y3,y2S,y5,y0],[y3,y2,y3k,y5,y0],[y98,y3,y2,y5,y0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4:LN true s12_T 4 s12_d_4:=lSF (nl:=2) (nx:=s12_x_3) (dH s12_P 8 9 [0x24e000131]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_x_4:=t16 s12_d_4
theorem s12_n_4:3=s12_d_4.length:=rfl
def s12_d_5:List (List Nat):=[[y3,y2,y5,y0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5:LN true s12_T 5 s12_d_5:=lSF (nl:=3) (nx:=s12_x_4) (dH s12_P 11 14 [0x5e90e220e11336]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L:Lw true s12_R s12_T 6:=lSr s12_B s12_l_5 (by decide +kernel)

def s13_T:=0x8f008f008f008f0
def s13_R:List Nat:=[0,1,2,3]
def s13_E:List (Nat×Nat×Nat):=[(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s13_B:bOK s13_T s13_R s13_E=true:=by decide +kernel
def s13_Z:List SD:=[(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s13_Z_ok:∀ s∈s13_Z,SP true s13_R s13_T s:=zC (mS (w:=1) s13_B s3_B s3_L (by decide +kernel)) zN
def s13_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s13_t:Tb:=(s13_C.map (mC true s13_Z),[],[[],[0]],[4,5,6,7,11],[0,1,2,3,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp:TP true s13_R s13_T s13_t:=mTP (cG s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM:List Nat:=[16,32,64,128,2048]
def s13_QM:List Nat:=[1,2,4,8,256,512,1024,4096,8192,16384,32768]
def s13_C16:=t16 s13_t.cuts
def s13_K16:=t16 (s13_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg:DC true s13_R s13_T s13_E s13_t 1 1 2047 5 11 2048 0x100200400801 0x7fffffffffffff s13_PM s13_QM s13_C16 s13_K16:=mDC s13_B s13_tp (by decide +kernel)
def s13_P:List (List Nat):=[[0]]
def s13_d_4:List (List Nat):=[[y3,y2,y5,y0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4:LN true s13_T 4 s13_d_4:=lSF (nl:=0) (nx:=[]) (dH s13_P 2 3 [0xea]) s13_cfg (LN0 true s13_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L:Lw true s13_R s13_T 5:=lSr s13_B s13_l_4 (by decide +kernel)

def s14_T:=0xefa0efa0efa0efa
def s14_R:List Nat:=[0,1,2,3]
def s14_E:List (Nat×Nat×Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s14_B:bOK s14_T s14_R s14_E=true:=by decide +kernel
def s14_Z:List SD:=[(0x5555555555555555,4,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s14_Z_ok:∀ s∈s14_Z,SP true s14_R s14_T s:=zC (mS (w:=0) s14_B s3_B s3_L (by decide +kernel)) zN
def s14_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s14_t:Tb:=(s14_C.map (mC true s14_Z),[],[[]],[1,3,4,5,6,7,9,10,11],[0,2,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp:TP true s14_R s14_T s14_t:=mTP (cG s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM:List Nat:=[2,8,16,32,64,128,512,1024,2048]
def s14_QM:List Nat:=[1,4,256,4096,8192,16384,32768]
def s14_C16:=t16 s14_t.cuts
def s14_K16:=t16 (s14_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg:DC true s14_R s14_T s14_E s14_t 1 1 127 9 7 128 0x102040810204081 0x7fffffffffffffff s14_PM s14_QM s14_C16 s14_K16:=mDC s14_B s14_tp (by decide +kernel)
def s14_P:List (List Nat):=[[0]]
def s14_d_4:List (List Nat):=[[y3,y2,y5,y0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4:LN true s14_T 4 s14_d_4:=lSF (nl:=0) (nx:=[]) (dH s14_P 2 3 [0xe5]) s14_cfg (LN0 true s14_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L:Lw true s14_R s14_T 5:=lSr s14_B s14_l_4 (by decide +kernel)

def s15_T:=0x8ea08ea08ea08ea
def s15_R:List Nat:=[0,1,2,3]
def s15_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s15_B:bOK s15_T s15_R s15_E=true:=by decide +kernel
def s15_Z:List SD:=[(0xcccccccccccccccc,3,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem s15_Z_ok:∀ s∈s15_Z,SP true s15_R s15_T s:=zC (mS (w:=2) s15_B s10_B s10_L (by decide +kernel)) zN
def s15_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s15_t:Tb:=(s15_C.map (mC true s15_Z),[],[[]],[1,3,5,6,7,11],[0,2,4,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp:TP true s15_R s15_T s15_t:=mTP (cG s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM:List Nat:=[2,8,32,64,128,2048]
def s15_QM:List Nat:=[1,4,16,256,512,1024,4096,8192,16384,32768]
def s15_C16:=t16 s15_t.cuts
def s15_K16:=t16 (s15_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg:DC true s15_R s15_T s15_E s15_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s15_PM s15_QM s15_C16 s15_K16:=mDC s15_B s15_tp (by decide +kernel)
def s15_P:List (List Nat):=[[0]]
def s15_d_4:List (List Nat):=[[y3,y2,y5,y0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4:LN true s15_T 4 s15_d_4:=lSF (nl:=0) (nx:=[]) (dH s15_P 2 2 [0x0]) s15_cfg (LN0 true s15_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L:Lw true s15_R s15_T 5:=lSr s15_B s15_l_4 (by decide +kernel)

def s16_T:=0x8eaffaa08eaffaa
def s16_R:List Nat:=[0,1,2,3,4]
def s16_E:List (Nat×Nat×Nat):=[(0,0,1),(1,20,22),(2,18,22),(3,0,8),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s16_B:bOK s16_T s16_R s16_E=true:=by decide +kernel
def s16_Z:List SD:=[(0xcccccccccccccccc,6,[0,2,3,4],false),(0x5555555555555555,5,[1,2,3,4],false),(0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],false),(0xffff0000ffff0000,5,[0,1,2,3],false),(0x5050505050505050,4,[1,3,4],false),(0x303030303030303,3,[0,3,4],false),(0xcccc0000cccc0000,3,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem s16_Z_ok:∀ s∈s16_Z,SP true s16_R s16_T s:=zC (mS (w:=2) s16_B s12_B s12_L (by decide +kernel)) (zC (mS (w:=0) s16_B s13_B s13_L (by decide +kernel)) (zC (mS (w:=4) s16_B s14_B s14_L (by decide +kernel)) (zC (mS (w:=16) s16_B s15_B s15_L (by decide +kernel)) (zC (mS (w:=4) s16_B s3_B s3_L (by decide +kernel)) (zC (mS (w:=0) s16_B s10_B s10_L (by decide +kernel)) (zC (mS (w:=18) s16_B s10_B s10_L (by decide +kernel)) zN))))))
def s16_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(4,[]),(3,[]),(0,[(1,0,2)]),(0,[(3,0,2)]),(0,[(3,0,3)]),(1,[(0,0,3)]),(6,[]),(5,[]),(2,[(0,1,3)]),(0,[(0,1,2)]),(0,[(2,1,2)]),(0,[(0,1,3)]),(0,[(3,1,3)]),(0,[(0,2,3)]),(0,[(3,2,3)]),(4,[(3,1,0)]),(0,[(3,0,2),(3,4,1)]),(0,[(0,1,2),(1,0,4)]),(0,[(0,1,3),(0,2,3)])]
def s16_t:Tb:=(s16_C.map (mC true s16_Z),[],[[]],[1,3,5,7,8,9,10,11,12,13,14,15,17,19,21,22,23,27],[0,2,4,6,16,18,20,24,25,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s16_tp:TP true s16_R s16_T s16_t:=mTP (cG s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM:List Nat:=[2,8,32,128,256,512,1024,2048,4096,8192,16384,32768,131072,524288,0x200000,0x400000,0x800000,0x8000000]
def s16_QM:List Nat:=[1,4,16,64,65536,262144,0x100000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s16_C16:=t16 s16_t.cuts
def s16_K16:=t16 (s16_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg:DC true s16_R s16_T s16_E s16_t 22 22 16383 18 14 16384 (oL [0x100040010004001,0x10004001000400,0x1000400100040,0x400100040010004]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) s16_PM s16_QM s16_C16 s16_K16:=mDC s16_B s16_tp (by decide +kernel)
def s16_P:List (List Nat):=[[10,3,4,9,0,22,23,24,26,25,27,18,29,30,32,34],[11,36,37,6,8,58,28,14,31,15,33,5,19,35,38,39],[7,42,45,52,56,20,21,40,41,43,44,46,47,12,48,49],[13,50,51,53,54,55,57,16,59,17,1,2]]
def s16_d_4:List (List Nat):=[[y5f,y5,y0,yB,y1],[yF,y2,y5,yt,yB],[y3,y1D,y5,yt,yB],[y3,y1D,y5,y0,y1m],[y3,y2,ye,yt,yB],[y3,y2,ye,y0,y1m],[y99,y3,y5,y0,y1],[y4o,y3,y2,y0,y1],[yf,y3,y1D,y5,yt],[y3,y2,y9a,y0,y1],[yf,y3,y2,ye,yt],[y3,y6s,y1D,yt,y0],[y4m,y3,y1D,yt,y0],[y3,y5,y9b,y0,y1],[y3,y2,ye,yt,y3n],[y5g,y3,y2,ye,yt]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4:LN true s16_T 4 s16_d_4:=lSF (nl:=0) (nx:=[]) (dH s16_P 3 4 [0x3e0]) s16_cfg (LN0 true s16_T 3) rfl rfl (by decide +kernel)
def s16_x_4:=t16 s16_d_4
theorem s16_n_4:16=s16_d_4.length:=rfl
def s16_d_5:List (List Nat):=[[yf,y2,y5,y0,yB,y1],[yF,y2,y5,y0,yB,y1],[y3,y1D,y5,y0,yB,y1],[y3,y2,ye,y0,yB,y1],[y3,y2,y5,yt,yB,y1],[yr,y3,y2,y5,yB,y1],[y3,y2,y5,y0,y1m,y1],[y35,y3,y2,y5,y0,y1],[yf,y5f,y3,y5,y0,y1],[y5f,y3,y5,y0,y1],[yf,y1p,y3,y2,y0,y1],[y1p,y3,y2,y0,y1],[y9c,y3,y2,y5,y0,y1],[y3,y4p,y2,y5,y0,y1],[yf,y3,y1D,y5,y0,y1],[yf,y3,y2,ye,y0,y1],[yf,y3,y2,y5,yt,y1],[yr,yf,y3,y2,y5,y1],[y3,y2,y5,y0,y21,y1],[y4q,y3,y2,y5,y0,y1],[yF,y3,y2,y5,yt,y0],[y3,y6s,y1D,y0,y1],[y4m,y3,y1D,y0,y1],[y3,y1D,y5,yt,y0],[y2,y5,y9d,y0,y1],[y9e,y3,y5,y0,y1],[y9f,y3,y2,y5,y0,y1],[y3,y2,y5,y0,y3W,y1],[y3,y2,y5,y0,y3n,y1],[y5g,y3,y2,y5,y0,y1],[y3,y2,ye,y5,yt,y0],[y3,y2,ye,y9g,y0,y1],[y3,y2,ye,y0,y3n,y1],[y5g,y3,y2,ye,y0,y1],[y3,y2,ye,yt,y0],[y3,y2,y5,y0,y9h,y1],[yr,y3,y2,y5,yt,y0],[y3,y2N,y2,y5,y0,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5:LN true s16_T 5 s16_d_5:=lSF (nl:=16) (nx:=s16_x_4) (dH s16_P 145 63 [0x511267928a2678229a45b00e1bb5b00b0b0c10e1b10c1c1010040130b50b2bc0bd0b31b2b3040112160e030e03be03e0bf30e2bcbc303003b437b2bfb43e30e0,0xca010e0c2b0e000b0041001004010110303b61212b78b3cbcb11b6b72e00401]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_x_5:=t16 s16_d_5
theorem s16_n_5:38=s16_d_5.length:=rfl
def s16_d_6:List (List Nat):=[[y3,y2,y5,y0,yB,y1],[yf,y3,y2,y5,y0,y1],[yF,y3,y2,y5,y0,y1],[y3,y1D,y5,y0,y1],[y3,y2,y3k,y5,y0,y1],[y4h,y3,y2,y5,y0,y1],[y3,y2,ye,y5,y0,y1],[y3,y2,ye,y0,y1],[yz,y3,y2,y0,y1],[y3,y2,y5,yt,y0,y1],[yr,y3,y2,y5,y0,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6:LN true s16_T 6 s16_d_6:=lSF (nl:=38) (nx:=s16_x_5) (dH s16_P 275 6 [0x1c01e251516c0e37c01e191e08abb22b151b8e2b2b8bd1e2b31bf11b422c21511b8b8b6b8b71c3c422c5e11e1b4ccb1cd116112e0c5c52e1c62b93300b5b50b9,0x7b9b6b92e00ce00cf003033440b50b52e4c72e1110d01e30e0400d10e1d20e01022d3110e01e20e41022d4110e0d50e0101e60e62e00d60d7010101e00011c82,0x13300d810191b712e00bce72e20d90da1e02c92e11e6be1e321e9bee22e61db1b48c32c6dce42c7220101c82c92e1ba2e1ba1ddb110440011022ba2ac4dede2e,0x1ba2e0]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_x_6:=t16 s16_d_6
theorem s16_n_6:11=s16_d_6.length:=rfl
def s16_d_7:List (List Nat):=[[y3,y2,y5,y0,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7:LN true s16_T 7 s16_d_7:=lSF (nl:=11) (nx:=s16_x_6) (dH s16_P 33 46 [0x4e1dff00f001151612274e894e181a1bbb1121b2bd22b3]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L:Lw true s16_R s16_T 8:=lSr s16_B s16_l_7 (by decide +kernel)

def s17_T:=0xafe0afe0afe0afe
def s17_R:List Nat:=[0,1,2,3]
def s17_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s17_B:bOK s17_T s17_R s17_E=true:=by decide +kernel
def s17_Z:List SD:=[]
theorem s17_Z_ok:∀ s∈s17_Z,SP true s17_R s17_T s:=zN
def s17_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s17_t:Tb:=(s17_C.map (mC true s17_Z),[],[[]],[1,2,3,4,5,6,7,9,11],[0,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp:TP true s17_R s17_T s17_t:=mTP (cG s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM:List Nat:=[2,4,8,16,32,64,128,512,2048]
def s17_QM:List Nat:=[1,256,1024,4096,8192,16384,32768]
def s17_C16:=t16 s17_t.cuts
def s17_K16:=t16 (s17_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg:DC true s17_R s17_T s17_E s17_t 0 0 127 9 7 128 0x102040810204081 0x7fffffffffffffff s17_PM s17_QM s17_C16 s17_K16:=mDC s17_B s17_tp (by decide +kernel)
def s17_P:List (List Nat):=[]
def s17_d_3:List (List Nat):=[[y3,y2,y5,y0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_3:LN true s17_T 3 s17_d_3:=lSF (nl:=0) (nx:=[]) (dH s17_P 0 0 []) s17_cfg (LN0 true s17_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L:Lw true s17_R s17_T 4:=lSr s17_B s17_l_3 (by decide +kernel)

def s18_T:=0xabbfeee0abbfeee
def s18_R:List Nat:=[0,1,2,3,4]
def s18_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s18_B:bOK s18_T s18_R s18_E=true:=by decide +kernel
def s18_Z:List SD:=[(0x5555555555555555,6,[2,1,3,4],false),(0x3333333333333333,6,[0,2,4,3],false),(0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],false),(0xff00ff00ff00ff00,4,[0,1,2,4],false),(0xf000f000f000f,4,[0,1,4],false)]
set_option maxHeartbeats 0 in
theorem s18_Z_ok:∀ s∈s18_Z,SP true s18_R s18_T s:=zC (mS (w:=0) s18_B s4_B s4_L (by decide +kernel)) (zC (mS (w:=0) s18_B s12_B s12_L (by decide +kernel)) (zC (mS (w:=4) s18_B s7_B s7_L (by decide +kernel)) (zC (mS (w:=8) s18_B s17_B s17_L (by decide +kernel)) (zC (mS (w:=0) s18_B s6_B s6_L (by decide +kernel)) zN))))
def s18_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(4,[]),(0,[(0,0,2)]),(1,[(0,1,3)]),(0,[(1,2,3)]),(1,[(1,3,2)]),(2,[(1,2,3)]),(3,[]),(0,[(3,2,3)]),(1,[(3,3,2)]),(0,[(0,0,2),(3,2,3)]),(1,[(0,1,3),(3,3,2)])]
def s18_t:Tb:=(s18_C.map (mC true s18_Z),[],[[]],[1,2,3,5,6,7,9,10,11,12,13,14,15,16,17,19,20,21,23,25,27],[0,4,8,18,22,24,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s18_tp:TP true s18_R s18_T s18_t:=mTP (cG s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM:List Nat:=[2,4,8,32,64,128,512,1024,2048,4096,8192,16384,32768,65536,131072,524288,0x100000,0x200000,0x800000,0x2000000,0x8000000]
def s18_QM:List Nat:=[1,16,256,262144,0x400000,0x1000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s18_C16:=t16 s18_t.cuts
def s18_K16:=t16 (s18_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg:DC true s18_R s18_T s18_E s18_t 14 14 2047 21 11 2048 (oL [0x80100200400801,0x4008010020040,0x100200400801002,0x10020040080]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffffff]) s18_PM s18_QM s18_C16 s18_K16:=mDC s18_B s18_tp (by decide +kernel)
def s18_P:List (List Nat):=[[3,9,14,1,2,12,4,0,10,13,5,6,7,8,11,15],[16]]
def s18_d_5:List (List Nat):=[[yr,y3,y2,y3k,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5:LN true s18_T 5 s18_d_5:=lSF (nl:=0) (nx:=[]) (dH s18_P 11 13 [0x559910e0550e1]) s18_cfg (LN0 true s18_T 4) rfl rfl (by decide +kernel)
def s18_x_5:=t16 s18_d_5
theorem s18_n_5:1=s18_d_5.length:=rfl
def s18_d_6:List (List Nat):=[[y3,y2,y3k,y0,y1],[y3,y2,y5,y0,y1,y11],[yr,y3,y2,y5,y0,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6:LN true s18_T 6 s18_d_6:=lSF (nl:=1) (nx:=s18_x_5) (dH s18_P 55 78 [0x6e50e36e50e5ae50e92b0e33b1e00e5b2b20e01e00078e03b3e0010440e01e008e110e020e0110]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_x_6:=t16 s18_d_6
theorem s18_n_6:3=s18_d_6.length:=rfl
def s18_d_7:List (List Nat):=[[y3,y2,y5,y0,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7:LN true s18_T 7 s18_d_7:=lSF (nl:=3) (nx:=s18_x_6) (dH s18_P 12 19 [0x7ef003e9424e50b40b5]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L:Lw true s18_R s18_T 8:=lSr s18_B s18_l_7 (by decide +kernel)

def s19_T:=0x88fa88fa88fa88fa
def s19_R:List Nat:=[0,1,2,3]
def s19_E:List (Nat×Nat×Nat):=[(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s19_B:bOK s19_T s19_R s19_E=true:=by decide +kernel
def s19_Z:List SD:=[]
theorem s19_Z_ok:∀ s∈s19_Z,SP true s19_R s19_T s:=zN
def s19_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s19_t:Tb:=(s19_C.map (mC true s19_Z),[],[[]],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s19_tp:TP true s19_R s19_T s19_t:=mTP (cG s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM:List Nat:=[2,8,16,32,64,128,2048,32768]
def s19_QM:List Nat:=[1,4,256,512,1024,4096,8192,16384]
def s19_C16:=t16 s19_t.cuts
def s19_K16:=t16 (s19_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg:DC true s19_R s19_T s19_E s19_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff s19_PM s19_QM s19_C16 s19_K16:=mDC s19_B s19_tp (by decide +kernel)
def s19_P:List (List Nat):=[]
def s19_d_3:List (List Nat):=[[y3,y2,y5,y0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_3:LN true s19_T 3 s19_d_3:=lSF (nl:=0) (nx:=[]) (dH s19_P 0 0 []) s19_cfg (LN0 true s19_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L:Lw true s19_R s19_T 4:=lSr s19_B s19_l_3 (by decide +kernel)

def s20_T:=0x88fefa0088fefa
def s20_R:List Nat:=[0,1,2,3,4]
def s20_E:List (Nat×Nat×Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s20_B:bOK s20_T s20_R s20_E=true:=by decide +kernel
def s20_Z:List SD:=[(0xf0f0f0f0f0f0f0f,5,[0,1,3,4],false),(0xcccccccccccccccc,4,[0,2,3,4],false),(0xff00ff00ff00ff,4,[0,1,2,4],false)]
set_option maxHeartbeats 0 in
theorem s20_Z_ok:∀ s∈s20_Z,SP true s20_R s20_T s:=zC (mS (w:=0) s20_B s15_B s15_L (by decide +kernel)) (zC (mS (w:=2) s20_B s17_B s17_L (by decide +kernel)) (zC (mS (w:=0) s20_B s19_B s19_L (by decide +kernel)) zN))
def s20_C:List (Nat×List (Nat×Nat×Nat)):=[(1,[]),(0,[]),(2,[]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def s20_t:Tb:=(s20_C.map (mC true s20_Z),[],[[]],[1,3,4,5,6,7,9,10,11,12,13,14,15,19,23],[0,2,8,16,17,18,20,21,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s20_tp:TP true s20_R s20_T s20_t:=mTP (cG s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM:List Nat:=[2,8,16,32,64,128,512,1024,2048,4096,8192,16384,32768,524288,0x800000]
def s20_QM:List Nat:=[1,4,256,65536,131072,262144,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s20_C16:=t16 s20_t.cuts
def s20_K16:=t16 (s20_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg:DC true s20_R s20_T s20_E s20_t 5 5 131071 15 17 131072 (oL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) s20_PM s20_QM s20_C16 s20_K16:=mDC s20_B s20_tp (by decide +kernel)
def s20_P:List (List Nat):=[[1,0,2,6,7,8,9,5,16,4,10,11,12,13,14,15],[17,18,19,20,21,3,27,28,29,30,22,23,24,25,26,31],[32,33,34]]
def s20_d_3:List (List Nat):=[[y4r,y2S,yK,y1],[y1t,y3A,yK,y1],[y1z,yK,y0,y1],[y1B,yK,y0,y1],[y2,yK,y21,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_3:LN true s20_T 3 s20_d_3:=lSF (nl:=0) (nx:=[]) (dH s20_P 0 0 []) s20_cfg (LN0 true s20_T 2) rfl rfl (by decide +kernel)
def s20_x_3:=t16 s20_d_3
theorem s20_n_3:5=s20_d_3.length:=rfl
def s20_d_4:List (List Nat):=[[y3,y2,y9i,y0,y1],[y4r,y2,yK,y0,y1],[y4r,y3,y2S,y5,y1],[y3A,y2,yK,y0,y1],[y1t,y3A,y3,y5,y1],[y2,yK,y0,yB,y1],[y2f,y2,yK,y0,y1],[yp,y2,yK,y0,y1],[yF,y2,yK,y0,y1],[y3,y2S,y2,yK,y1],[y1t,y3,y2,yK,y1],[y3,y2,y0,y1,y1A],[y9j,y3,y2,y0,y1],[y3,y1z,y5,y0,y1],[y3,y2,y9k,y0,y1],[y3,y2,y9l,y0,y1],[y3,y9m,y5,y0,y1],[y3,y2,y9n,y0,y1],[y3,y2,y5,y9o,y1],[y1B,y3,y5,y0,y1],[y3,y2,y2A,y0,y1],[y3,y2,y5,y21,y1],[y3,y2S,y1D,y5,y1],[y3,y2S,y2,y1,yE],[y3z,y1t,y3,y5,y1],[y1t,y3,y2,y1,yE],[y3,y2,y4j,y0,y1],[y2P,y3,y2,y0,y1],[y3,y2p,y5,y0,y1],[y3,y2,y2R,y0,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_4:LN true s20_T 4 s20_d_4:=lSF (nl:=5) (nx:=s20_x_3) (dH s20_P 14 14 [0x77334506730456]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
def s20_x_4:=t16 s20_d_4
theorem s20_n_4:30=s20_d_4.length:=rfl
def s20_d_5:List (List Nat):=[[y4r,y3,y2,y5,y0,y1],[y3A,y3,y2,y5,y0,y1],[y3,y2,yK,y0,y1],[y3,y2,y5,y0,yB,y1],[y2f,y3,y2,y5,y0,y1],[yp,y3,y2,y5,y0,y1],[y3,y2,y5,y0,y1,yS],[y9p,y3,y2,y5,y0,y1],[yF,y3,y2,y5,y0,y1],[y3,y2S,y2,y5,y1],[y1t,y3,y2,y5,y0,y1],[y1t,y3,y2,y5,y1],[y3,y1D,y2,y5,y0,y1],[y3z,y3,y2,y5,y0,y1],[y3,y2,y0,y1,yE],[y3,y2,y5,y0,y1,y11],[yr,y3,y2,y5,y0,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_5:LN true s20_T 5 s20_d_5:=lSF (nl:=30) (nx:=s20_x_4) (dH s20_P 81 117 [0x7034563500ab0b1b2b3b48b5ab61b70b0b80b1801b9bf0c021c1c20c32b22241b3ba2122bb1bcba2e016b49e01bdbe9c49bbbd8c5bcbe99c61c70]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_x_5:=t16 s20_d_5
theorem s20_n_5:17=s20_d_5.length:=rfl
def s20_d_6:List (List Nat):=[[y3,y2,y5,y0,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_6:LN true s20_T 6 s20_d_6:=lSF (nl:=17) (nx:=s20_x_5) (dH s20_P 38 52 [0x71130040e02562ab0b1b20e12b31b481b51b610e3b70e02b82b9]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L:Lw true s20_R s20_T 7:=lSr s20_B s20_l_6 (by decide +kernel)

def s21_T:=0x888ffafa888ffafa
def s21_R:List Nat:=[0,1,2,3,4]
def s21_E:List (Nat×Nat×Nat):=[(0,0,1),(1,21,23),(2,0,4),(3,16,24),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s21_B:bOK s21_T s21_R s21_E=true:=by decide +kernel
def s21_Z:List SD:=[(0xff00ff00ff00ff,6,[0,1,2,4],false)]
set_option maxHeartbeats 0 in
theorem s21_Z_ok:∀ s∈s21_Z,SP true s21_R s21_T s:=zC (mS (w:=0) s21_B s8_B s8_L (by decide +kernel)) zN
def s21_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,0,3)]),(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[(3,0,3)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)]),(0,[(0,1,3)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(0,[(3,1,3)]),(0,[])]
def s21_t:Tb:=(s21_C.map (mC true s21_Z),[],[[]],[1,3,4,5,6,7,9,11,12,13,14,15,16,17,18,19,23,27,31],[0,2,8,10,20,21,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s21_tp:TP true s21_R s21_T s21_t:=mTP (cG s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM:List Nat:=[2,8,16,32,64,128,512,2048,4096,8192,16384,32768,65536,131072,262144,524288,0x800000,0x8000000,0x80000000]
def s21_QM:List Nat:=[1,4,256,1024,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def s21_C16:=t16 s21_t.cuts
def s21_K16:=t16 (s21_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg:DC true s21_R s21_T s21_E s21_t 21 21 8191 19 13 8192 (oL [0x10008004002001,0x200100080040020,0x2001000800400,0x40020010008004]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,127]) s21_PM s21_QM s21_C16 s21_K16:=mDC s21_B s21_tp (by decide +kernel)
def s21_P:List (List Nat):=[[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],[16,17,18,19,20]]
def s21_d_6:List (List Nat):=[[y3,y2,y5,y0,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_6:LN true s21_T 6 s21_d_6:=lSF (nl:=0) (nx:=[]) (dH s21_P 28 43 [0x12234567e289ab0b1b2b3b4e2b5b5b6b7b8e1b9eb]) s21_cfg (LN0 true s21_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L:Lw true s21_R s21_T 7:=lSr s21_B s21_l_6 (by decide +kernel)

def s22_T:=0xff8f0000ff8f0
def s22_R:List Nat:=[0,1,2,3,4]
def s22_E:List (Nat×Nat×Nat):=[(0,10,11),(1,9,11),(2,0,4),(3,3,11),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s22_B:bOK s22_T s22_R s22_E=true:=by decide +kernel
def s22_Z:List SD:=[(0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false)]
set_option maxHeartbeats 0 in
theorem s22_Z_ok:∀ s∈s22_Z,SP true s22_R s22_T s:=zC (mS (w:=1) s22_B s4_B s4_L (by decide +kernel)) zN
def s22_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s22_t:Tb:=(s22_C.map (mC true s22_Z),[],[[],[0]],[4,5,6,7,11,12,13,14,15,16,17,18,19],[0,1,2,3,8,9,10,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s22_tp:TP true s22_R s22_T s22_t:=mTP (cG s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM:List Nat:=[16,32,64,128,2048,4096,8192,16384,32768,65536,131072,262144,524288]
def s22_QM:List Nat:=[1,2,4,8,256,512,1024,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s22_C16:=t16 s22_t.cuts
def s22_K16:=t16 (s22_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg:DC true s22_R s22_T s22_E s22_t 1 1 524287 13 19 524288 (oL [0x200004000080001,0x40000800010000,0x8000100002000,0x1000020000400]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,127]) s22_PM s22_QM s22_C16 s22_K16:=mDC s22_B s22_tp (by decide +kernel)
def s22_P:List (List Nat):=[[0]]
def s22_d_6:List (List Nat):=[[y3,y2,y5,y0,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6:LN true s22_T 6 s22_d_6:=lSF (nl:=0) (nx:=[]) (dH s22_P 2 5 [0xef92]) s22_cfg (LN0 true s22_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L:Lw true s22_R s22_T 7:=lSr s22_B s22_l_6 (by decide +kernel)

def s23_T:=0x88fafafa88fafafa
def s23_R:List Nat:=[0,1,2,3,4]
def s23_E:List (Nat×Nat×Nat):=[(0,0,1),(1,25,27),(2,0,4),(3,17,25),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s23_B:bOK s23_T s23_R s23_E=true:=by decide +kernel
def s23_Z:List SD:=[(0xff00ff00ff00ff00,4,[0,1,2,4],false)]
set_option maxHeartbeats 0 in
theorem s23_Z_ok:∀ s∈s23_Z,SP true s23_R s23_T s:=zC (mS (w:=8) s23_B s19_B s19_L (by decide +kernel)) zN
def s23_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s23_t:Tb:=(s23_C.map (mC true s23_Z),[],[[],[3]],[1,3,4,5,6,7,9,11,12,13,14,15,17,19,20,21,22,23,27,31],[0,2,8,10,16,18,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s23_tp:TP true s23_R s23_T s23_t:=mTP (cG s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM:List Nat:=[2,8,16,32,64,128,512,2048,4096,8192,16384,32768,131072,524288,0x100000,0x200000,0x400000,0x800000,0x8000000,0x80000000]
def s23_QM:List Nat:=[1,4,256,1024,65536,262144,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def s23_C16:=t16 s23_t.cuts
def s23_K16:=t16 (s23_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg:DC true s23_R s23_T s23_E s23_t 1 1 4095 20 12 4096 (oL [0x1001001001001,0x1001001001001,0x1001001001001,0x1001001001001]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s23_PM s23_QM s23_C16 s23_K16:=mDC s23_B s23_tp (by decide +kernel)
def s23_P:List (List Nat):=[[0]]
def s23_d_4:List (List Nat):=[[y3,y2,y5,y0,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_4:LN true s23_T 4 s23_d_4:=lSF (nl:=0) (nx:=[]) (dH s23_P 1 1 [0x0]) s23_cfg (LN0 true s23_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L:Lw true s23_R s23_T 5:=lSr s23_B s23_l_4 (by decide +kernel)

def s24_T:=0x8afa8afa8afa8afa
def s24_R:List Nat:=[0,1,2,3]
def s24_E:List (Nat×Nat×Nat):=[(0,0,1),(1,13,15),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s24_B:bOK s24_T s24_R s24_E=true:=by decide +kernel
def s24_Z:List SD:=[]
theorem s24_Z_ok:∀ s∈s24_Z,SP true s24_R s24_T s:=zN
def s24_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s24_t:Tb:=(s24_C.map (mC true s24_Z),[],[[]],[1,3,4,5,6,7,9,11,15],[0,2,8,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s24_tp:TP true s24_R s24_T s24_t:=mTP (cG s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM:List Nat:=[2,8,16,32,64,128,512,2048,32768]
def s24_QM:List Nat:=[1,4,256,1024,4096,8192,16384]
def s24_C16:=t16 s24_t.cuts
def s24_K16:=t16 (s24_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_cfg:DC true s24_R s24_T s24_E s24_t 0 0 127 9 7 128 0x102040810204081 0x7fffffffffffffff s24_PM s24_QM s24_C16 s24_K16:=mDC s24_B s24_tp (by decide +kernel)
def s24_P:List (List Nat):=[]
def s24_d_3:List (List Nat):=[[y3,y2,y5,y0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_3:LN true s24_T 3 s24_d_3:=lSF (nl:=0) (nx:=[]) (dH s24_P 0 0 []) s24_cfg (LN0 true s24_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L:Lw true s24_R s24_T 4:=lSr s24_B s24_l_3 (by decide +kernel)

def stop_T:=0x5fff11ff11ec11cc
def stop_R:List Nat:=[0,1,2,3,4,5]
def stop_E:List (Nat×Nat×Nat):=[(0,8,9),(1,0,2),(2,17,21),(3,0,8),(4,5,21),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B:bOK stop_T stop_R stop_E=true:=by decide +kernel
def stop_Z:List SD:=[(0xf0f0f0f0f0f0f0f0,9,[5,4,1,0,3],false),(0x3333333333333333,8,[5,4,2,3,0],false),(0xffff0000ffff0000,8,[5,1,2,0,3],false),(0xaaaaaaaaaaaaaaaa,7,[5,4,1,2,3],false),(0xf0f0f0f0f0f0f0f,7,[5,4,1,0,3],false),(0xffffffff,7,[2,4,1,0,3],false),(0x5555555555555555,6,[5,4,1,3],false),(0x505050505050505,6,[5,4,1,3],false),(0x5050505050505050,6,[5,4,1,3],false),(0x3333000033330000,6,[5,2,3,0],false),(0xf0f00000f0f00000,6,[5,1,0,3],false),(0xf0f0f0f0,6,[4,1,0,3],false),(0xffff0000,6,[2,1,0,3],false),(0xff00ff00ff00ff00,5,[0,2,1,4,5],true),(0x2222222222222222,5,[5,4,2,3],false),(0x3030303030303030,5,[5,4,3,0],false),(0x33333333,5,[2,4,3,0],false),(0xf0f00000f0f0,5,[5,1,0,3],false),(0xa0a0a0a0a0a0a0a,4,[5,4,1,3],false),(0xaaaa0000aaaa0000,4,[5,1,2,3],false),(0x303030303030303,4,[5,4,3,0],false),(0xff000000ff000000,4,[0,2,1,5],true),(0xff00ff0000000000,4,[0,2,1,4],true),(0x50500000505,4,[5,1,3],false),(0x505000005050000,4,[5,1,3],false),(0x30303030,4,[4,3,0],false),(0x33330000,4,[2,3,0],false),(61680,4,[1,0,3],false),(0x333300003333,3,[5,3,0],false),(0x2222000022220000,3,[5,2,3],false),(0x30300000303,3,[5,3,0],false),(1285,3,[1,3],false),(0x5050000,3,[1,3],false),(0x50500000,3,[1,3],false),(0x30300000,3,[0,3],false)]
set_option maxHeartbeats 0 in
theorem stop_Z_ok:∀ s∈stop_Z,SP true stop_R stop_T s:=zC (mS (w:=4) stop_B s11_B s11_L (by decide +kernel)) (zC (mS (w:=0) stop_B s16_B s16_L (by decide +kernel)) (zC (mS (w:=16) stop_B s18_B s18_L (by decide +kernel)) (zC (mS (w:=1) stop_B s20_B s20_L (by decide +kernel)) (zC (mS (w:=0) stop_B s21_B s21_L (by decide +kernel)) (zC (mS (w:=0) stop_B s22_B s22_L (by decide +kernel)) (zC (mS (w:=0) stop_B s8_B s8_L (by decide +kernel)) (zC (mS (w:=0) stop_B s8_B s8_L (by decide +kernel)) (zC (mS (w:=4) stop_B s8_B s8_L (by decide +kernel)) (zC (mS (w:=16) stop_B s12_B s12_L (by decide +kernel)) (zC (mS (w:=20) stop_B s7_B s7_L (by decide +kernel)) (zC (mS (w:=4) stop_B s4_B s4_L (by decide +kernel)) (zC (mS (w:=16) stop_B s4_B s4_L (by decide +kernel)) (zC (mS (w:=8) stop_B s23_B s23_L (by decide +kernel)) (zC (mS (w:=1) stop_B s15_B s15_L (by decide +kernel)) (zC (mS (w:=4) stop_B s14_B s14_L (by decide +kernel)) (zC (mS (w:=0) stop_B s13_B s13_L (by decide +kernel)) (zC (mS (w:=4) stop_B s9_B s9_L (by decide +kernel)) (zC (mS (w:=1) stop_B s19_B s19_L (by decide +kernel)) (zC (mS (w:=17) stop_B s17_B s17_L (by decide +kernel)) (zC (mS (w:=0) stop_B s24_B s24_L (by decide +kernel)) (zC (mS (w:=24) stop_B s19_B s19_L (by decide +kernel)) (zC (mS (w:=40) stop_B s19_B s19_L (by decide +kernel)) (zC (mS (w:=0) stop_B s5_B s5_L (by decide +kernel)) (zC (mS (w:=16) stop_B s6_B s6_L (by decide +kernel)) (zC (mS (w:=4) stop_B s3_B s3_L (by decide +kernel)) (zC (mS (w:=16) stop_B s3_B s3_L (by decide +kernel)) (zC (mS (w:=4) stop_B s1_B s1_L (by decide +kernel)) (zC (mS (w:=0) stop_B s10_B s10_L (by decide +kernel)) (zC (mS (w:=17) stop_B s10_B s10_L (by decide +kernel)) (zC (mS (w:=0) stop_B s10_B s10_L (by decide +kernel)) (zC (mS (w:=0) stop_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=16) stop_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=20) stop_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=20) stop_B s0_B s0_L (by decide +kernel)) zN))))))))))))))))))))))))))))))))))
def stop_C:List (Nat×List (Nat×Nat×Nat)):=[(1,[]),(0,[]),(2,[]),(3,[]),(0,[(1,3,2)]),(5,[]),(2,[(1,3,1)]),(0,[(2,3,2)]),(7,[]),(23,[]),(2,[(2,3,1)]),(31,[]),(1,[(0,4,2)]),(2,[(0,3,2)]),(1,[(0,4,3)]),(2,[(0,3,4)]),(0,[(0,3,4)]),(0,[(1,3,4)]),(1,[(1,4,3)]),(2,[(1,3,4)]),(1,[(2,4,3)]),(2,[(2,3,4)]),(0,[(2,3,4)]),(0,[(3,3,4)]),(1,[(3,4,3)]),(2,[(3,3,4)]),(1,[(0,4,1)]),(0,[(3,3,1)]),(1,[(3,4,1)]),(12,[]),(1,[(0,4,0)]),(0,[(1,3,0)]),(1,[(1,4,0)]),(1,[(2,4,0)]),(0,[(2,3,0)]),(0,[(3,3,0)]),(1,[(3,4,0)]),(0,[(1,2,4)]),(2,[(1,1,4)]),(0,[(3,2,4)]),(2,[(3,1,4)]),(9,[]),(0,[(3,2,1)]),(0,[(1,2,0)]),(16,[]),(26,[]),(0,[(3,2,0)]),(10,[]),(0,[(0,4,1)]),(0,[(3,4,1)]),(0,[(0,4,0)]),(1,[(1,3,0)]),(0,[(1,4,0)]),(1,[(2,3,0)]),(0,[(2,4,0)]),(0,[(3,4,0)]),(0,[(0,1,0)]),(0,[(2,1,0)]),(2,[(1,3,1),(0,3,2)]),(0,[(1,3,2),(0,3,4)]),(2,[(1,3,1),(0,3,4)]),(12,[(1,2,1)]),(0,[(1,3,2),(0,3,0)]),(2,[(1,3,1),(0,3,0)]),(0,[(1,3,2),(1,2,4)]),(3,[(1,2,4)]),(3,[(1,2,0)]),(0,[(1,3,2),(1,2,0)]),(2,[(1,3,1),(0,5,2)]),(0,[(1,3,2),(0,5,4)]),(2,[(1,3,1),(0,5,4)]),(0,[(1,3,2),(2,5,4)]),(13,[]),(2,[(1,3,1),(2,5,4)]),(21,[]),(22,[]),(0,[(1,3,2),(0,5,1)]),(0,[(1,3,2),(2,5,0)]),(2,[(1,3,1),(2,5,0)]),(3,[(0,3,1)]),(3,[(0,4,1)]),(0,[(1,3,2),(0,4,1)]),(3,[(3,4,1)]),(0,[(1,3,2),(3,4,1)]),(3,[(0,4,0)]),(0,[(1,3,2),(0,4,0)]),(3,[(1,4,0)]),(0,[(1,3,2),(1,4,0)]),(3,[(2,4,0)]),(0,[(1,3,2),(2,4,0)]),(3,[(3,4,0)]),(0,[(1,3,2),(3,4,0)]),(3,[(0,1,0)]),(0,[(1,3,2),(0,1,0)]),(3,[(2,1,0)]),(0,[(1,3,2),(2,1,0)]),(14,[]),(0,[(2,3,2),(1,5,4)]),(2,[(2,3,1),(1,5,4)]),(0,[(2,3,2),(3,5,4)]),(2,[(2,3,1),(3,5,4)]),(24,[]),(2,[(2,3,1),(0,3,2)]),(0,[(2,3,2),(3,3,4)]),(2,[(2,3,1),(3,3,4)]),(0,[(2,3,2),(2,4,0)]),(32,[]),(20,[]),(1,[(0,4,2),(1,5,3)]),(1,[(0,4,2),(3,5,3)]),(1,[(0,4,2),(0,5,1)]),(1,[(0,4,2),(3,5,1)]),(3,[(3,3,1)]),(1,[(0,4,2),(1,5,0)]),(1,[(0,4,2),(3,5,0)]),(1,[(0,4,2),(0,4,3)]),(2,[(0,3,2),(3,3,4)]),(4,[(1,2,4)]),(2,[(0,3,2),(1,1,4)]),(6,[(1,2,3)]),(4,[(3,2,4)]),(6,[(3,2,3)]),(2,[(0,3,2),(3,1,4)]),(9,[(0,3,1)]),(16,[(0,3,0)]),(2,[(0,3,2),(1,1,0)]),(1,[(0,4,2),(0,3,1)]),(1,[(0,4,2),(3,3,1)]),(1,[(0,4,2),(0,3,0)]),(1,[(0,4,2),(1,3,0)]),(2,[(0,3,2),(1,4,0)]),(1,[(0,4,2),(2,3,0)]),(2,[(0,3,2),(2,4,0)]),(1,[(0,4,2),(3,3,0)]),(1,[(0,4,2),(0,1,0)]),(12,[(0,2,0)]),(1,[(0,4,2),(2,1,0)]),(0,[(0,3,4),(1,5,2)]),(1,[(0,4,3),(3,5,1)]),(0,[(0,3,4),(3,5,1)]),(1,[(0,4,3),(1,5,0)]),(0,[(0,3,4),(1,3,4)]),(7,[(1,2,3)]),(0,[(0,3,4),(1,2,4)]),(7,[(3,2,3)]),(0,[(0,3,4),(3,2,4)]),(1,[(0,4,3),(1,3,0)]),(0,[(0,3,4),(2,4,0)]),(1,[(0,4,3),(2,3,0)]),(0,[(1,3,4),(1,2,4)]),(0,[(1,3,4),(3,2,4)]),(0,[(1,3,4),(3,2,5)]),(2,[(1,3,4),(3,1,5)]),(9,[(1,3,2)]),(2,[(1,3,4),(1,1,0)]),(0,[(1,3,4),(1,2,0)]),(1,[(1,4,3),(0,2,1)]),(0,[(1,3,4),(2,4,0)]),(0,[(1,3,4),(0,5,1)]),(0,[(1,3,4),(2,5,0)]),(2,[(1,3,4),(2,5,0)]),(12,[(1,2,3)]),(0,[(2,3,4),(1,5,2)]),(1,[(2,4,3),(3,5,1)]),(1,[(2,4,3),(1,5,0)]),(0,[(2,3,4),(3,3,4)]),(0,[(2,3,4),(1,2,4)]),(0,[(2,3,4),(3,2,4)]),(1,[(2,4,3),(1,3,0)]),(1,[(2,4,3),(2,3,0)]),(0,[(3,3,4),(1,5,2)]),(2,[(3,3,4),(1,5,1)]),(0,[(3,3,4),(1,5,0)]),(2,[(3,3,4),(1,5,0)]),(0,[(3,3,4),(0,3,1)]),(0,[(3,3,4),(2,3,0)]),(0,[(3,3,4),(1,2,4)]),(0,[(3,3,4),(3,2,4)]),(9,[(3,3,2)]),(0,[(3,3,4),(1,2,0)]),(2,[(3,3,4),(1,1,0)]),(1,[(3,4,3),(0,2,1)]),(0,[(3,3,4),(0,4,1)]),(0,[(3,3,4),(3,4,1)]),(0,[(3,3,4),(0,4,0)]),(0,[(3,3,4),(1,4,0)]),(0,[(3,3,4),(2,4,0)]),(0,[(3,3,4),(3,4,0)]),(12,[(3,2,3)]),(0,[(3,3,4),(2,1,0)]),(0,[(0,3,1),(1,5,2)]),(30,[]),(19,[]),(1,[(0,4,1),(1,5,3)]),(29,[]),(0,[(0,3,1),(1,5,4)]),(1,[(0,4,1),(3,5,3)]),(0,[(0,3,1),(3,5,4)]),(1,[(0,4,1),(1,5,0)]),(0,[(0,3,1),(1,2,4)]),(0,[(0,3,1),(2,4,0)]),(0,[(3,3,1),(1,2,4)]),(0,[(3,3,1),(2,4,0)]),(0,[(0,3,0),(3,5,4)]),(0,[(0,3,0),(1,2,4)]),(0,[(1,3,0),(1,2,4)]),(0,[(1,3,0),(3,2,4)]),(0,[(1,3,0),(0,1,5)]),(0,[(2,3,0),(1,5,2)]),(1,[(2,4,0),(1,5,3)]),(0,[(2,3,0),(1,5,4)]),(1,[(2,4,0),(3,5,3)]),(0,[(2,3,0),(3,5,4)]),(0,[(2,3,0),(1,2,4)]),(0,[(2,3,0),(3,2,4)]),(0,[(3,3,0),(1,5,2)]),(0,[(3,3,0),(1,5,4)]),(0,[(3,3,0),(3,5,4)]),(0,[(3,3,0),(1,2,4)]),(0,[(1,2,4),(0,3,5)]),(0,[(1,2,4),(1,3,5)]),(0,[(1,2,4),(3,3,5)]),(2,[(1,1,4),(3,3,5)]),(0,[(1,2,4),(3,2,4)]),(10,[(1,1,3)]),(0,[(1,2,4),(0,4,1)]),(0,[(1,2,4),(3,4,1)]),(0,[(1,2,4),(0,4,0)]),(0,[(1,2,4),(1,4,0)]),(0,[(1,2,4),(2,4,0)]),(0,[(1,2,4),(3,4,0)]),(0,[(1,2,4),(0,5,1)]),(0,[(1,2,4),(3,5,1)]),(0,[(1,2,4),(0,5,0)]),(0,[(1,2,4),(1,5,0)]),(0,[(1,2,4),(2,5,0)]),(0,[(1,2,4),(3,5,0)]),(0,[(1,2,4),(0,1,0)]),(0,[(1,2,4),(2,1,0)]),(0,[(3,2,4),(0,5,3)]),(0,[(3,2,4),(1,5,3)]),(2,[(3,1,4),(1,5,3)]),(0,[(3,2,4),(2,5,3)]),(2,[(3,1,4),(2,5,3)]),(0,[(3,2,4),(3,5,3)]),(0,[(3,2,4),(0,5,1)]),(0,[(3,2,4),(3,5,1)]),(0,[(3,2,4),(0,5,0)]),(0,[(3,2,4),(1,5,0)]),(0,[(3,2,4),(2,5,0)]),(0,[(3,2,4),(3,5,0)]),(0,[(3,2,4),(1,2,0)]),(10,[(3,1,3)]),(0,[(3,2,4),(0,4,1)]),(0,[(3,2,4),(3,4,1)]),(0,[(3,2,4),(0,4,0)]),(0,[(3,2,4),(1,4,0)]),(0,[(3,2,4),(2,4,0)]),(0,[(3,2,4),(3,4,0)]),(0,[(3,2,4),(0,1,0)]),(0,[(3,2,4),(2,1,0)]),(0,[(3,2,1),(2,4,0)]),(34,[]),(10,[(1,1,0)]),(0,[(1,2,0),(0,4,0)]),(0,[(1,2,0),(1,4,0)]),(0,[(1,2,0),(2,4,0)]),(0,[(1,2,0),(0,4,5)]),(0,[(1,2,0),(1,4,5)]),(0,[(1,2,0),(2,4,5)]),(0,[(1,2,0),(3,4,5)]),(0,[(1,2,0),(0,1,0)]),(0,[(1,2,0),(2,1,0)]),(0,[(3,2,0),(1,5,4)]),(0,[(3,2,0),(3,5,4)]),(0,[(3,2,0),(2,4,0)]),(1,[(0,2,1),(2,4,5)]),(10,[(1,3,0)]),(10,[(2,3,0)]),(0,[(0,4,1),(1,2,5)]),(0,[(0,4,1),(2,4,0)]),(0,[(3,4,1),(1,5,2)]),(0,[(0,4,0),(1,2,5)]),(0,[(0,4,0),(1,4,0)]),(1,[(1,3,0),(0,4,5)]),(0,[(1,4,0),(1,3,5)]),(1,[(1,3,0),(2,4,5)]),(0,[(1,4,0),(3,3,5)]),(0,[(1,4,0),(1,2,5)]),(0,[(1,4,0),(3,2,5)]),(0,[(1,4,0),(2,4,0)]),(1,[(1,3,0),(2,3,0)]),(0,[(1,4,0),(0,1,0)]),(0,[(1,4,0),(2,1,0)]),(1,[(2,3,0),(0,5,4)]),(0,[(2,4,0),(0,5,3)]),(0,[(2,4,0),(1,5,3)]),(0,[(2,4,0),(2,5,3)]),(1,[(2,3,0),(3,5,4)]),(0,[(2,4,0),(3,5,3)]),(0,[(2,4,0),(1,5,2)]),(0,[(2,4,0),(2,5,2)]),(1,[(2,3,0),(3,5,2)]),(0,[(2,4,0),(0,5,1)]),(0,[(2,4,0),(1,5,1)]),(0,[(2,4,0),(3,5,1)]),(1,[(2,3,0),(3,5,1)]),(0,[(2,4,0),(3,4,0)]),(0,[(3,4,0),(1,5,3)]),(0,[(3,4,0),(1,5,2)]),(0,[(3,4,0),(3,5,1)]),(0,[(0,1,0),(1,2,5)]),(0,[(0,1,0),(1,4,5)]),(0,[(0,1,0),(2,4,5)]),(15,[]),(1,[(0,4,2),(3,5,4)]),(25,[]),(3,[(1,3,4)]),(3,[(3,3,4)]),(0,[(1,3,2),(3,3,4)]),(0,[(1,3,2),(3,3,1)]),(3,[(1,3,0)]),(3,[(3,3,0)]),(0,[(1,3,2),(3,3,0)]),(2,[(1,3,1),(0,3,2),(1,1,4)]),(4,[(1,3,2),(0,5,4)]),(2,[(1,3,1),(0,3,2),(0,5,4)]),(0,[(1,3,2),(0,3,4),(3,6,1)]),(0,[(1,3,2),(0,3,4),(1,2,4)]),(7,[(2,2,3)]),(1,[(0,4,3),(2,4,3)]),(1,[(0,4,3),(0,4,1)]),(0,[(1,3,2),(0,3,1),(3,6,4)]),(3,[(3,1,4)]),(6,[(0,2,3)]),(0,[(1,3,2),(0,3,1),(0,5,4)]),(7,[(0,2,3)]),(0,[(1,3,2),(0,3,1),(0,4,1)]),(0,[(1,3,2),(0,3,0),(3,6,4)]),(0,[(1,3,2),(1,2,4),(0,3,6)]),(0,[(1,3,2),(1,2,4),(0,5,4)]),(2,[(1,3,1),(1,1,4),(0,5,4)]),(0,[(1,3,2),(1,2,4),(0,5,6)]),(3,[(1,2,4),(0,3,1)]),(3,[(1,2,4),(1,5,0)]),(0,[(1,3,2),(1,2,4),(1,6,0)]),(3,[(1,2,4),(2,5,0)]),(0,[(1,3,2),(1,2,4),(2,6,0)]),(0,[(1,3,2),(1,2,0),(0,5,4)]),(3,[(1,2,0),(0,3,1)]),(3,[(1,2,0),(0,4,0)]),(0,[(1,3,2),(1,2,0),(0,4,0)]),(3,[(1,2,0),(2,4,0)]),(0,[(1,3,2),(1,2,0),(2,4,0)]),(3,[(1,2,0),(3,4,5)]),(0,[(1,3,2),(1,2,0),(3,4,6)]),(3,[(1,2,0),(0,1,0)]),(0,[(1,3,2),(1,2,0),(0,1,0)]),(3,[(1,2,0),(2,1,0)]),(0,[(1,3,2),(1,2,0),(2,1,0)]),(0,[(1,3,2),(0,5,4),(1,2,6)]),(0,[(1,3,2),(0,5,4),(1,6,0)]),(0,[(1,3,2),(0,5,4),(2,6,0)]),(1,[(0,4,3),(0,2,1)]),(0,[(1,3,2),(0,5,4),(1,4,0)]),(0,[(1,3,2),(0,5,4),(2,4,0)]),(0,[(1,3,2),(2,5,4),(1,6,0)]),(1,[(2,4,3),(0,2,1)]),(0,[(1,3,2),(2,5,4),(2,4,0)]),(0,[(1,3,2),(0,5,1),(3,6,4)]),(1,[(0,4,1),(0,5,2)]),(3,[(1,1,4)]),(0,[(1,3,2),(0,5,1),(1,6,4)]),(1,[(0,4,1),(1,3,0)]),(1,[(0,4,1),(2,3,0)]),(0,[(1,3,2),(0,5,1),(2,4,0)]),(0,[(1,3,2),(2,5,0),(3,6,4)]),(1,[(2,4,0),(1,3,0)]),(0,[(1,3,2),(2,5,0),(1,4,0)]),(3,[(0,3,1),(0,4,1)]),(10,[(1,2,1)]),(3,[(0,3,1),(0,1,0)]),(3,[(0,4,1),(1,2,5)]),(0,[(1,3,2),(0,4,1),(1,2,6)]),(1,[(3,3,1),(3,5,4)]),(3,[(0,4,0),(1,2,5)]),(0,[(1,3,2),(0,4,0),(1,2,6)]),(0,[(1,3,2),(1,4,0),(0,5,6)]),(0,[(1,3,2),(2,4,0),(3,6,3)]),(3,[(2,4,0),(1,5,2)]),(0,[(1,3,2),(2,4,0),(1,6,2)]),(0,[(1,3,2),(2,4,0),(3,6,5)]),(3,[(2,4,0),(3,5,3)]),(3,[(2,4,0),(1,5,1)]),(0,[(1,3,2),(2,4,0),(1,6,1)]),(3,[(2,4,0),(3,5,1)]),(0,[(1,3,2),(2,4,0),(3,6,1)]),(3,[(3,4,0),(1,5,2)]),(0,[(1,3,2),(3,4,0),(1,6,2)]),(0,[(1,3,2),(3,4,0),(3,6,5)]),(3,[(3,4,0),(3,5,1)]),(0,[(1,3,2),(3,4,0),(3,6,1)]),(3,[(0,1,0),(1,2,5)]),(0,[(1,3,2),(0,1,0),(1,2,6)]),(0,[(2,3,2),(2,4,0),(1,6,5)]),(0,[(2,3,2),(2,4,0),(1,6,3)]),(4,[(0,2,4)]),(1,[(0,4,2),(0,5,3)]),(0,[(1,3,2),(1,5,4)]),(1,[(0,4,2),(2,5,3)]),(4,[(2,2,4)]),(6,[(2,2,3)]),(0,[(1,3,2),(3,5,4)]),(0,[(1,3,2),(1,5,0)]),(1,[(0,4,2),(2,5,0)]),(0,[(1,3,4),(3,3,4)]),(1,[(0,4,2),(1,5,3),(0,6,1)]),(1,[(0,4,2),(1,5,3),(2,6,1)]),(0,[(3,3,4),(2,5,2)]),(0,[(3,3,4),(2,5,0)]),(0,[(3,3,4),(3,3,1)]),(0,[(3,3,4),(1,3,0)]),(1,[(0,4,2),(0,5,1),(3,4,3)]),(26,[(0,2,0)]),(1,[(0,4,2),(0,5,1),(0,3,1)]),(1,[(0,4,2),(0,5,1),(0,1,0)]),(1,[(0,4,2),(3,5,1),(3,4,3)]),(1,[(0,4,2),(3,5,1),(0,4,3)]),(3,[(3,3,1),(1,2,4)]),(1,[(0,4,2),(3,5,1),(3,3,1)]),(1,[(0,4,2),(3,5,1),(2,1,0)]),(1,[(0,4,2),(1,5,0),(0,1,6)]),(1,[(0,4,2),(0,4,3),(1,3,0)]),(1,[(0,4,2),(0,4,3),(2,3,0)]),(2,[(0,3,2),(3,3,4),(1,6,1)]),(9,[(0,3,1),(3,3,2)]),(2,[(0,3,2),(1,1,4),(3,3,6)]),(2,[(0,3,2),(3,1,4),(2,6,3)]),(6,[(3,2,3),(1,4,0)]),(1,[(0,4,2),(1,3,0),(0,4,6)]),(3,[(2,4,0),(1,5,3)]),(1,[(0,4,2),(2,3,0),(1,6,5)]),(1,[(0,4,2),(2,3,0),(1,6,1)]),(1,[(0,4,2),(2,3,0),(3,6,1)]),(0,[(0,3,4),(1,5,2),(3,2,4)]),(0,[(0,3,4),(1,5,2),(2,6,0)]),(0,[(0,3,4),(1,5,2),(2,4,0)]),(0,[(0,3,4),(3,5,1),(1,2,4)]),(0,[(0,3,4),(3,5,1),(3,2,4)]),(0,[(0,3,4),(1,5,0)]),(0,[(0,3,4),(1,3,4),(3,5,6)]),(0,[(0,3,4),(1,3,4),(3,2,6)]),(0,[(0,3,4),(1,4,0),(3,5,6)]),(0,[(0,3,4),(2,4,0),(1,6,3)]),(0,[(1,3,4),(3,2,4),(0,5,1)]),(0,[(1,3,4),(3,2,5),(2,6,0)]),(0,[(1,3,4),(3,2,5),(1,2,0)]),(14,[(0,2,1)]),(0,[(1,3,4),(1,2,0),(2,5,0)]),(1,[(1,4,3),(0,2,5),(3,6,1)]),(10,[(1,2,3)]),(1,[(1,4,3),(0,2,1),(0,5,1)]),(1,[(1,4,3),(0,5,1),(0,2,6)]),(0,[(1,3,4),(2,5,0),(1,6,2)]),(0,[(1,3,4),(0,1,0),(1,2,6)]),(0,[(2,3,4),(1,5,2),(3,3,4)]),(0,[(2,3,4),(3,5,1),(3,3,4)]),(1,[(2,4,3),(1,5,0),(0,1,6)]),(0,[(3,3,4),(1,5,2),(0,3,1)]),(0,[(3,3,4),(1,5,2),(3,2,4)]),(0,[(3,3,4),(1,5,2),(1,6,0)]),(1,[(3,4,3),(3,5,2),(3,6,1)]),(11,[]),(0,[(3,3,4),(3,5,1),(1,6,2)]),(0,[(3,3,4),(1,5,0),(3,2,6)]),(1,[(3,4,3),(1,5,0),(0,2,1)]),(0,[(3,3,4),(1,5,0),(2,4,0)]),(0,[(3,3,4),(0,3,1),(1,6,2)]),(2,[(3,3,4),(1,3,1)]),(0,[(3,3,4),(0,3,1),(1,6,4)]),(0,[(3,3,4),(0,3,1),(1,6,0)]),(0,[(3,3,4),(2,3,0),(1,6,2)]),(0,[(3,3,4),(2,3,0),(1,6,4)]),(10,[(3,2,3)]),(0,[(3,3,4),(2,4,0),(3,6,3)]),(8,[(2,3,0)]),(0,[(3,3,4),(2,4,0),(1,6,1)]),(0,[(3,3,4),(2,4,0),(3,6,1)]),(0,[(3,3,4),(3,4,0),(1,6,2)]),(0,[(3,3,4),(3,4,0),(3,6,1)]),(0,[(0,3,1),(1,5,2),(1,2,4)]),(0,[(0,3,1),(1,5,2),(1,2,0)]),(1,[(0,4,1),(0,5,3)]),(1,[(0,4,1),(2,5,3)]),(0,[(0,3,1),(1,5,2),(3,6,4)]),(0,[(0,3,1),(1,5,2),(0,4,1)]),(0,[(0,3,1),(1,5,2),(0,1,0)]),(0,[(0,3,1),(1,5,4),(3,2,6)]),(0,[(0,3,1),(3,5,4),(1,6,2)]),(0,[(0,3,1),(3,5,4),(1,6,0)]),(0,[(0,3,1),(1,2,4),(3,5,6)]),(0,[(0,3,1),(2,4,0),(1,6,5)]),(0,[(0,3,1),(0,1,0),(2,4,6)]),(27,[]),(0,[(0,3,0),(1,5,2),(3,6,4)]),(0,[(0,3,0),(3,5,4),(1,6,2)]),(0,[(0,3,0),(1,2,4),(3,5,6)]),(0,[(1,3,0),(1,2,4),(0,1,5)]),(0,[(1,3,0),(3,2,4),(0,1,5)]),(1,[(1,4,0),(0,2,5),(3,6,1)]),(1,[(1,4,0),(0,1,5),(0,2,6)]),(0,[(2,3,0),(1,5,2),(1,2,4)]),(0,[(2,3,0),(1,5,2),(0,6,4)]),(0,[(2,3,0),(1,5,2),(3,6,4)]),(0,[(2,3,0),(1,5,4),(3,2,6)]),(1,[(2,4,0),(1,5,3),(0,6,1)]),(0,[(2,3,0),(1,5,4),(0,6,1)]),(0,[(2,3,0),(3,5,4),(1,2,6)]),(0,[(2,3,0),(1,2,4),(3,5,6)]),(0,[(2,3,0),(3,2,4),(1,5,6)]),(7,[(3,2,3),(1,4,0)]),(0,[(2,3,0),(3,2,4),(1,6,0)]),(0,[(1,2,4),(0,3,5),(3,6,1)]),(0,[(1,2,4),(1,3,5),(0,6,1)]),(0,[(1,2,4),(3,2,4),(3,6,1)]),(0,[(1,2,4),(3,2,4),(1,5,0)]),(0,[(1,2,4),(3,2,4),(2,5,0)]),(2,[(1,1,4),(2,3,2)]),(0,[(1,2,4),(3,4,1),(1,6,2)]),(0,[(1,2,4),(0,4,0),(1,5,0)]),(0,[(1,2,4),(1,4,0),(3,2,6)]),(0,[(1,2,4),(1,4,0),(2,5,0)]),(0,[(1,2,4),(2,4,0),(3,6,1)]),(0,[(1,2,4),(2,4,0),(1,5,0)]),(0,[(1,2,4),(3,4,0),(1,6,2)]),(0,[(1,2,4),(3,4,0),(3,6,1)]),(0,[(1,2,4),(3,4,0),(2,5,0)]),(0,[(1,2,4),(0,5,0),(1,5,0)]),(0,[(1,2,4),(1,5,0),(2,5,0)]),(0,[(1,2,4),(1,5,0),(3,2,6)]),(0,[(1,2,4),(1,5,0),(0,1,0)]),(0,[(1,2,4),(1,5,0),(2,1,0)]),(0,[(1,2,4),(2,5,0),(3,6,1)]),(0,[(1,2,4),(2,5,0),(3,5,0)]),(0,[(1,2,4),(2,5,0),(1,6,3)]),(18,[]),(0,[(1,2,4),(2,5,0),(3,6,3)]),(0,[(1,2,4),(2,5,0),(1,6,1)]),(0,[(1,2,4),(3,5,0),(1,6,3)]),(0,[(1,2,4),(3,5,0),(3,6,1)]),(0,[(1,2,4),(0,1,0),(1,2,6)]),(0,[(1,2,4),(0,1,0),(1,5,6)]),(0,[(1,2,4),(0,1,0),(2,5,6)]),(0,[(3,2,4),(0,5,3),(3,6,1)]),(0,[(3,2,4),(0,5,3),(1,5,3)]),(0,[(3,2,4),(1,5,3),(3,5,1)]),(0,[(3,2,4),(2,5,3),(3,6,1)]),(0,[(3,2,4),(2,5,3),(1,6,0)]),(0,[(3,2,4),(2,5,3),(3,6,0)]),(0,[(3,2,4),(2,5,3),(3,5,3)]),(0,[(3,2,4),(2,5,3),(3,5,1)]),(0,[(3,2,4),(0,5,1),(1,6,2)]),(0,[(3,2,4),(3,5,1),(1,5,0)]),(0,[(3,2,4),(3,5,1),(2,5,0)]),(0,[(3,2,4),(3,5,1),(1,2,0)]),(0,[(3,2,4),(0,5,0),(1,6,2)]),(0,[(3,2,4),(0,5,0),(1,5,0)]),(0,[(3,2,4),(1,5,0),(2,5,0)]),(0,[(3,2,4),(1,5,0),(1,2,0)]),(10,[(3,1,3),(1,4,0)]),(0,[(3,2,4),(1,5,0),(0,4,0)]),(0,[(3,2,4),(1,5,0),(2,4,0)]),(0,[(3,2,4),(1,5,0),(0,1,0)]),(0,[(3,2,4),(1,5,0),(2,1,0)]),(0,[(3,2,4),(2,5,0),(1,6,2)]),(16,[(3,2,0)]),(0,[(3,2,4),(2,5,0),(1,6,1)]),(0,[(3,2,4),(2,5,0),(3,6,1)]),(0,[(3,2,4),(2,5,0),(3,5,0)]),(0,[(3,2,4),(2,5,0),(1,6,3)]),(0,[(3,2,4),(2,5,0),(3,6,3)]),(0,[(3,2,4),(3,5,0),(1,2,6)]),(0,[(3,2,4),(3,5,0),(1,2,0)]),(0,[(3,2,4),(1,2,0),(0,4,0)]),(0,[(3,2,4),(1,2,0),(2,4,0)]),(0,[(3,2,4),(1,2,0),(3,4,6)]),(0,[(3,2,4),(1,2,0),(0,1,0)]),(0,[(3,2,4),(1,2,0),(2,1,0)]),(0,[(3,2,4),(2,4,0),(3,6,1)]),(0,[(1,2,0),(2,4,0),(1,6,3)]),(0,[(1,2,0),(2,4,0),(1,6,2)]),(0,[(1,2,0),(2,4,0),(3,6,1)]),(0,[(3,2,0),(1,5,4),(2,4,0)]),(0,[(3,2,0),(2,4,0),(1,6,5)]),(0,[(3,2,0),(2,4,0),(1,6,3)]),(0,[(3,2,0),(2,4,0),(2,6,3)]),(0,[(3,2,0),(2,4,0),(3,6,1)]),(33,[]),(0,[(3,4,1),(0,1,0),(2,4,6)]),(0,[(0,4,0),(1,4,0),(3,5,6)]),(0,[(1,4,0),(3,2,5),(3,0,5)]),(0,[(1,4,0),(3,2,5),(3,6,1)]),(0,[(1,4,0),(2,4,0),(1,6,3)]),(0,[(1,4,0),(2,4,0),(1,6,1)]),(0,[(1,4,0),(2,4,0),(3,6,1)]),(1,[(1,3,0),(2,3,0),(3,6,1)]),(0,[(1,4,0),(0,1,0),(2,4,6)]),(0,[(1,4,0),(0,1,0),(3,6,5)]),(0,[(2,4,0),(0,5,3),(1,6,2)]),(1,[(2,3,0),(0,5,4),(3,6,1)]),(0,[(2,4,0),(0,5,3),(3,6,1)]),(0,[(2,4,0),(1,5,3),(1,5,1)]),(0,[(2,4,0),(1,5,3),(3,5,1)]),(0,[(2,4,0),(1,5,3),(2,6,2)]),(0,[(2,4,0),(1,5,3),(3,4,0)]),(0,[(2,4,0),(2,5,3),(1,6,2)]),(0,[(2,4,0),(2,5,3),(3,6,1)]),(0,[(2,4,0),(3,5,3),(1,6,2)]),(0,[(2,4,0),(1,5,2),(3,5,1)]),(0,[(2,4,0),(2,5,2),(3,5,1)]),(1,[(2,3,0),(3,5,2),(3,5,1)]),(1,[(2,3,0),(3,5,2),(2,4,6)]),(0,[(2,4,0),(3,5,1),(1,2,6)]),(1,[(2,3,0),(3,5,1),(0,2,6)]),(0,[(2,4,0),(3,5,1),(2,4,6)]),(0,[(2,4,0),(3,5,1),(3,4,0)]),(0,[(2,4,0),(3,4,0),(1,5,6)]),(0,[(2,4,0),(3,4,0),(1,6,2)]),(0,[(0,1,0),(2,4,5),(1,6,3)]),(0,[(0,1,0),(2,4,5),(2,6,3)]),(1,[(0,4,2),(1,5,3),(0,4,3)]),(3,[(1,3,4),(0,5,1)]),(3,[(3,3,4),(1,5,2)]),(1,[(0,4,2),(3,5,3),(0,4,3)]),(0,[(1,3,2),(3,3,4),(0,5,4)]),(1,[(0,4,2),(0,5,1),(0,4,3)]),(3,[(3,3,1),(1,2,0)]),(3,[(3,3,1),(3,4,1)]),(3,[(3,3,1),(2,1,0)]),(3,[(1,3,0),(1,2,0)]),(3,[(1,3,0),(0,1,5)]),(3,[(3,3,0),(1,5,2)]),(3,[(3,3,0),(1,2,0)]),(4,[(1,3,2),(1,2,4),(0,5,4)]),(2,[(1,3,1),(0,3,2),(1,1,4),(0,5,4)]),(1,[(0,4,2),(3,3,1),(3,6,4)]),(3,[(3,4,0),(1,5,3)]),(0,[(1,3,2),(0,3,4),(3,6,1),(1,2,4)]),(6,[(1,2,3),(0,2,3)]),(0,[(1,3,2),(0,3,1),(1,2,4),(0,5,4)]),(0,[(1,3,2),(1,2,4),(0,3,6),(3,7,1)]),(7,[(1,2,3),(0,2,3)]),(0,[(1,3,2),(1,2,4),(0,5,4),(1,6,0)]),(0,[(1,3,2),(1,2,4),(0,5,4),(2,6,0)]),(0,[(1,3,2),(1,2,4),(2,6,0),(3,7,3)]),(0,[(1,3,2),(1,2,0),(0,5,4),(2,4,0)]),(3,[(1,2,0),(0,3,1),(0,1,0)]),(3,[(1,2,0),(2,4,0),(3,6,1)]),(0,[(1,3,2),(1,2,0),(2,4,0),(3,7,1)]),(0,[(1,3,2),(0,5,4),(2,4,0),(1,7,2)]),(0,[(1,3,2),(0,5,1),(2,4,0),(1,7,6)]),(0,[(1,3,2),(2,4,0),(3,6,5),(0,7,1)]),(1,[(2,3,0),(3,5,1),(2,4,6)]),(0,[(1,3,2),(2,4,0),(3,6,1),(2,5,7)]),(0,[(1,3,2),(3,3,4),(1,6,2)]),(0,[(1,3,2),(3,5,4),(1,6,2)]),(0,[(1,3,2),(2,4,0),(1,6,3)]),(0,[(1,3,4),(3,3,4),(0,5,1)]),(0,[(3,3,4),(2,5,0),(1,6,3)]),(0,[(3,3,4),(1,3,0),(0,1,6)]),(28,[]),(3,[(1,2,0),(2,4,0),(1,6,3)]),(0,[(0,3,4),(1,5,2),(2,6,0),(1,7,3)]),(0,[(0,3,4),(1,5,2),(2,4,0),(1,7,3)]),(0,[(2,3,4),(1,5,0),(3,3,4),(0,1,6)]),(0,[(3,3,4),(2,3,0),(1,6,4),(0,7,1)]),(0,[(0,3,1),(0,1,0),(2,4,6),(1,7,5)]),(17,[]),(17,[(1,1,0)]),(17,[(1,3,0)]),(0,[(1,2,4),(2,4,0),(3,6,1),(1,5,0)]),(0,[(1,2,4),(1,5,0),(2,5,0),(3,7,1)]),(0,[(1,2,4),(2,5,0),(3,6,1),(1,2,7)]),(0,[(3,2,4),(0,5,3),(1,5,3),(3,6,7)]),(0,[(3,2,4),(2,5,3),(1,6,0),(3,5,1)]),(0,[(3,2,4),(1,5,0),(2,5,0),(3,7,1)]),(0,[(3,2,4),(1,5,0),(2,4,0),(3,7,1)]),(0,[(3,2,4),(1,2,0),(2,4,0),(3,7,1)]),(0,[(1,2,0),(2,4,0),(1,6,2),(3,6,1)]),(0,[(1,2,0),(2,4,0),(3,6,1),(1,2,7)]),(0,[(3,2,0),(2,4,0),(1,6,5),(3,6,1)]),(0,[(3,2,0),(2,4,0),(2,6,3),(1,7,5)]),(0,[(1,4,0),(3,2,5),(3,0,5),(3,7,1)]),(0,[(2,4,0),(0,5,3),(1,6,2),(1,5,3)]),(0,[(2,4,0),(0,5,3),(1,5,3),(3,6,7)]),(0,[(2,4,0),(1,5,3),(3,4,0),(1,7,2)]),(0,[(2,4,0),(3,5,1),(3,4,0),(1,7,2)]),(3,[(3,3,1),(1,2,0),(2,1,0)]),(3,[(1,3,0),(1,2,0),(0,1,5)]),(1,[(0,4,2),(2,3,0),(3,6,1),(2,4,7)]),(0,[(1,3,2),(1,2,0),(2,4,0),(3,7,1),(2,5,8)]),(0,[(1,3,2),(1,2,0),(2,4,0),(1,7,3)]),(9,[(0,3,1),(1,4,0)])]
def stop_t:Tb:=(stop_C.map (mC true stop_Z),[],[[]],[2,3,6,7,8,12,18,19,21,22,23,24,28,32,33,34,35,36,37,38,39,40,44,48,49,50,51,52,53,54,55,56,57,58,59,60,62],[0,1,4,5,9,10,11,13,14,15,16,17,20,25,26,27,29,30,31,41,42,43,45,46,47,61,63])
set_option maxHeartbeats 0 in
theorem stop_tp:TP true stop_R stop_T stop_t:=mTP (cG stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM:List Nat:=[4,8,64,128,256,4096,262144,524288,0x200000,0x400000,0x800000,0x1000000,0x10000000,0x100000000,0x200000000,0x400000000,0x800000000,0x1000000000,0x2000000000,0x4000000000,0x8000000000,0x10000000000,0x100000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x8000000000000,0x10000000000000,0x20000000000000,0x40000000000000,0x80000000000000,0x100000000000000,0x200000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x4000000000000000]
def stop_QM:List Nat:=[1,2,16,32,512,1024,2048,8192,16384,32768,65536,131072,0x100000,0x2000000,0x4000000,0x8000000,0x20000000,0x40000000,0x80000000,0x20000000000,0x40000000000,0x80000000000,0x200000000000,0x400000000000,0x800000000000,0x2000000000000000,0x8000000000000000]
def stop_C16:=t16 stop_t.cuts
def stop_K16:=t16 (stop_t.kws.map mK)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg:DC true stop_R stop_T stop_E stop_t 703 703 0x7ffffff 37 27 0x8000000 (oL [0x40000008000001,0x1000000200000,0x40000008000,0x1000000200,0x200000040000008,0x8000001000000,0x200000040000,0x8000001000,0x200000040,0x40000008000001,0x1000000200000,0x40000008000,0x1000000200,0x200000040000008,0x8000001000000,0x200000040000,4096]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fffffffff]) stop_PM stop_QM stop_C16 stop_K16:=mDC stop_B stop_tp (by decide +kernel)
def stop_P:List (List Nat):=[[11,75,96,29,44,41,262,8,45,101,144,3,142,74,106,192],[86,53,88,344,124,79,65,54,47,51,131,0,107,194,14,306],[37,111,129,39,115,12,2,4,191,92,346,112,441,66,402,52],[352,20,305,644,381,340,109,718,395,717,325,302,248,13,706,731],[118,707,722,726,643,343,389,249,704,711,724,764,90,291,25,705],[725,768,326,341,80,70,116,122,708,716,720,727,730,734,744,745],[433,324,397,23,19,43,710,712,719,721,723,742,743,746,765,828],[834,875,108,110,114,84,336,290,235,728,729,733,735,736,747,748],[749,767,807,842,58,604,1102,709,713,737,750,752,755,762,787,801],[818,829,837,851,862,863,871,877,915,440,148,94,714,732,754,756],[760,766,770,780,782,805,808,809,812,814,817,823,839,840,846,847],[850,853,855,857,865,868,886,910,379,922,146,300,703,715,740,751],[753,763,769,775,783,791,803,810,825,833,836,841,869,874,882,892],[903,907,334,354,923,1225,605,82,196,33,739,741,758,771,773,784],[785,792,804,811,824,826,827,830,831,832,657,835,844,848,849,856],[860,864,866,867,870,876,878,883,884,894,908,909,317,432,919,920],[961,962,982,992,392,1099,1100,1108,1196,1226,1245]]
def stop_d_2:List (List Nat):=[[y5h,y7,y4],[y2q,y7,y8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_2:LN true stop_T 2 stop_d_2:=lSF (nl:=0) (nx:=[]) (dH stop_P 0 0 []) stop_cfg (LN0 true stop_T 1) rfl rfl (by decide +kernel)
def stop_x_2:=t16 stop_d_2
theorem stop_n_2:2=stop_d_2.length:=rfl
def stop_d_3:List (List Nat):=[[yD,y7,yW,y8],[yq,y7,yi,yh],[y5i,y7,y1,y4],[y14,yq,y7,y4],[y18,yq,y0,yh],[y5h,yd,y0,y4],[y2B,y7,y1,y8],[y2C,yq,y0,y8],[yu,yq,y7,y8],[yq,y2D,y0,y8],[y2q,yd,y0,y8],[y2q,y2,y7,y4],[yx,yk,y7,yh],[y6,y7,yW,yh],[yn,y7,y1,yh],[y6,y7,yg,yh],[y6,y7,y1,y9q],[y6t,y6,y7,y1],[y3B,y7,y1,yh],[y6,y7,y2E,yh],[y19,y7,y1,yh],[y6,y7,yY,yh],[y19,y7,y2T,y4],[y1i,y6,y0,yh],[y3C,y6,y0,yh],[yn,y7,yN,y8],[y1i,yn,y0,y8],[y1i,y6u,y0,y8],[y1i,yU,y6,y0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_3:LN true stop_T 3 stop_d_3:=lSF (nl:=2) (nx:=stop_x_2) (dH stop_P 8 18 [0xf810f816f0d6f0df0d]) stop_cfg stop_l_2 stop_n_2 rfl (by decide +kernel)
def stop_x_3:=t16 stop_d_3
theorem stop_n_3:29=stop_d_3.length:=rfl
def stop_d_4_0:List (List Nat):=[[yD,y2,y7,y1n,y4],[yn,yd,y0,y1,y8],[y6,y7,y1n,y9,y4],[y23,y6,y7,y1,y8],[yk,y1L,y7,y1,y4],[y6,y7,y1,y4,y5j],[y5k,y6,y7,y1,y4],[y6,y5l,y7,y1,y4],[y2g,y6,y7,y1,y8],[yD,y7,y1,yV,y8],[yD,yd,y0,yW,y8],[yD,y2,y7,yW,y4],[yD,y2,y7,y4s,y4],[yq,y7,yt,y9,y4],[yq,y2F,y7,y9,y4],[yq,y7,y15,y9,y4],[yq,y7,y1,y4,yh],[yo,yq,y7,y1,y4],[yq,y7,y9,yi,y4],[yq,yd,y0,yi,yh],[y5i,yd,y0,y1,y4],[y18,yq,y0,y9,y4],[y14,yq,yd,y0,y4],[ya,yq,y7,y1,y8],[yq,y7,y0,yi,y8],[y2B,yd,y0,y1,y8],[y18,yq,y0,y8],[yu,yq,yd,y0,y8],[yq,y2,y7,yi,yc],[y2B,y2,y7,y1,y4],[yq,yj,y7,y1,y4],[y2C,yq,y2,y0,y4],[yu,yq,y2,y7,y4],[y18,yq,y2,y0,yc],[yq,y2,y2D,y0,y4],[y2q,y2,yd,y0,y4],[yr,yk,y7,y9,y4],[y3D,yk,y7,y9,y4],[y24,yk,y7,y9,y4],[yk,y7,y1,y4,yh],[yo,yk,y7,y1,y4],[yx,yk,y7,y9,y4],[yx,yk,yd,y0,yh],[ya,yk,y7,y1,y8],[yx,yk,y7,y0,y8],[yx,yk,y2,y7,yc],[yk,yj,y7,y1,y4],[y6,y7,y1,yV,yh]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_0:LN true stop_T 4 stop_d_4_0:=lSF (nl:=29) (nx:=stop_x_3) (dH stop_P 47 117 [0xf81e0c2f0df14f03f0df0df06f140f06f1d0f03f4cf2bf0ef0df4c00f2bf2c00f066f4df2b6f0ef0df4c6f2bf61f0ef06f2c6f4df61c2f82e2f1e]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_1:List (List Nat):=[[y6,y7,y9,yW,y4],[y6,yd,y0,yW,yh],[y6,y7,y0,yW,y8],[yU,y6,yd,y0,yW],[y6,y2,y7,yW,yc],[y6,y7,y5m,y1,y4],[y6,y5n,y7,y1,y4],[y2h,y6,y7,y1,y8],[y4t,y6,y7,y1,y4],[yL,y6,y7,y1,yh],[y9r,y6,y9,y1,y4],[y6,y7,y9,y3E,y4],[y5o,y6,y7,y1,y4],[y6,y7,yI,y1,yh],[yo,y6,y7,y1,yc],[yn,y7,y9,y1,y4],[y6,y7,y9,yg,y4],[ya,y6,y7,y1,yh],[y2U,y7,y9,y1,y4],[y6,y7,y1q,y9,y4],[y2G,y6,y0,y1,y4],[y6,y7,y4s,y9,y4],[y6,y9s,y7,y1,y4],[y6v,y6,y7,y1,y4],[y6,y2r,y7,y1,yh],[yo,y6,y7,y1,y1M],[y3B,y7,y9,y1,y4],[y6,y7,y6w,y1,y4],[y6,y7,y9,y2E,y4],[y1N,y6,y7,y1,yh],[y6x,y7,y9,y1,y4],[y6,y4u,y7,y9,y4],[yo,y2V,y6,y7,y1],[yo,y6,y7,y1,y4],[y6,y7,y1X,y1,yh],[y2G,y6,y9,y1,y4],[yo,y6,y7,y1,yh],[y2G,y6,y7,y1,y4],[y2G,y6,y1,y4,yh],[y6,y7,yi,y1,yh],[yx,y6,y7,y1,yh],[y19,y7,y9,y1,y4],[y6,y7,y9,yY,y4],[yo,y19,y7,y1,y4],[yo,y5p,y7,y1,y4],[yo,y6,y7,y2T,y4],[yo,y6,y7,yY,y4],[y4v,y7,y9,y1,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_1:LN true stop_T 4 stop_d_4_1:=lSF (nl:=29) (nx:=stop_x_3) (dH stop_P 32 84 [0xf1ef1e6f81f1efd2be6f1ededcdedcf2df1ff2e2f07f2ef072f1ff2ff0f2f0df82f2ff0ff15f2ff15f0f]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_2:List (List Nat):=[[y6,y6y,y9,y1,y4],[y6,y7,y37,y9,y4],[y6,y7,y1,y1Y,y4],[y14,y6,y7,y1,y4],[y19,yv,y0,y1,y4],[y4w,y6,yd,y0,y1],[yn,yd,y0,y1,yh],[y1i,y6,y0,y9,y4],[y6,yd,y0,yg,yh],[y19,yd,y0,y1,yh],[y6,yd,y0,yY,yh],[y18,y6,y0,y1,yh],[y3C,y6,y0,y9,y4],[y19,yd,y0,y2T,y4],[yo,y3C,y6,y0,y4],[y6z,y6,y7,y1,y8],[y3B,y7,y0,y1,y8],[y6,y7,y38,y1,y8],[y6,y7,y0,y2E,y8],[ya,y6,y7,y1,y1O],[ya,y4x,y6,y7,y1],[ya,y6,y7,y1,y8],[yn,y7,y0,y1,y8],[y6,y7,y0,yg,y8],[ya,yn,y7,y1,y8],[y6,yn,y7,y1,y8],[ya,y2i,y7,y1,y8],[ya,y6,y7,yN,y8],[ya,y6,y7,yg,y8],[y6,y7,y1,yl,y8],[y2C,y6,y0,y1,y8],[yu,y6,y7,y1,y8],[yn,yd,y0,yN,y8],[yn,yd,y0,yg,y8],[yU,yn,yd,y0,y1],[ya,y1i,y6,y0,y8],[y1i,y6,y0,y8],[yU,y6,yd,y0,yg],[y6,y2D,y0,y1,y8],[y39,yd,y0,y1,y8],[y3B,yv,y0,y1,y4],[y1u,y6,y7,y1,yc],[y6A,y6,y2,y7,y1],[y3B,y2,y7,y1,yc],[y6,y7,y5q,y1,y4],[y6,y2,y7,y2E,yc],[ya,y6,y4y,y7,y1],[yn,y2,y7,y1,yc]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_2:LN true stop_T 4 stop_d_4_2:=lSF (nl:=29) (nx:=stop_x_3) (dH stop_P 40 107 [0xf03def08dcf08f2ff0ff20f06f20f15f20f2ef07f1fdedcf3edef3edc6f2bf0ef3ef3ff3f0f08fd2bbf210f08f04f04f2c6f2ef07de]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_3:List (List Nat):=[[y6,y2,y7,yg,yc],[y6,y5r,y7,y1,y4],[y2G,y6,y1,y4,yc],[y6,y3F,y7,y1,y4],[yn,yj,y7,y1,y4],[yn,y2,y7,yN,y4],[y2i,yj,y7,y1,y4],[y6,yj,y7,yN,y4],[y6,yj,y7,yg,y4],[y6,y2j,y7,y1,y4],[y1i,y6,y2,y0,yc],[y1i,yn,y2,y0,y4],[yn,yA,yd,y0,y1],[y1i,y6,yj,y0,y4],[y1i,y6u,y2,y0,y4],[yp,y7,y5,yi,yh],[y14,yp,y7,y5,y4],[y18,yp,y5,y0,yh],[y2C,yp,y5,y0,y8],[yu,yp,y7,y5,y8],[yp,y5,y2D,y0,y8],[y3,y7,y5,yg,yh],[y6t,y3,y7,y5,y1],[y3,y7,y5,y2E,yh],[y3,y7,ye,yi,yh],[y14,y3,y7,ye,y4],[y3,y7,y5,yY,yh],[y18,y3,ye,y0,yh],[y1i,y3,y5,y0,yh],[y3C,y3,y5,y0,yh],[y2C,y3,ye,y0,y8],[yu,y3,y7,ye,y8],[yo,y6,y7,y1,y8],[y3,ye,y2D,y0,y8],[y1i,yU,y3,y5,y0],[yf,y2q,y2,y0,y4],[y5h,y3,y2,y0,y4],[yq,y7,y9,y1,y4],[y2q,y3,y2,y0,y8],[y2q,y3,y2,y0,yc],[y9t,y3,y2,y0,yc],[y3o,y2q,y2,y0,y4],[y2q,y3,y2,y0,y6B],[yk,y1a,yC,y0,y4],[yk,y7,y9,y1,y4],[y1r,yv,y0,y1,y4],[y3p,yv,y0,y1,y8],[yn,yv,y0,y1,y8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_3:LN true stop_T 4 stop_d_4_3:=lSF (nl:=29) (nx:=stop_x_3) (dH stop_P 30 84 [0xdcdef3edcf08f3ff08f21f0df03f06f2bf0ef2cdcf1ff07f0df03f0ff06f08f20f2bf0ef2cf04f1df4d0]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_4:List (List Nat):=[[y3Y,yv,y0,y1,y4],[y3p,yv,y0,y1,y1O],[yn,yv,y0,y1,y1O],[y3p,yv,y0,y1,yc],[y9u,yv,y0,y1,y4],[yn,yv,y0,y1,yc],[y6C,y6,yy,y1,y4],[y2W,yn,y2,y0,y1],[yf,yn,yA,y0,y1],[y19,y3,yA,y0,y1],[y6,yj,y7,y1,y4],[y3p,y1j,y0,y1,yc],[yn,y1j,y0,y1,yc],[yn,yA,y3G,y0,y1],[y6,y4z,y1,y1Y,y4],[yu,y6D,y2,y0,yc],[y1Z,y9v,y2,y0,yc]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_4:LN true stop_T 4 stop_d_4_4:=lSF (nl:=29) (nx:=stop_x_3) (dH stop_P 1 1 [0x0]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4:List (List Nat):=((stop_d_4_0 ++ stop_d_4_1) ++ (stop_d_4_2 ++ (stop_d_4_3 ++ stop_d_4_4)))
theorem stop_l_4:LN true stop_T 4 stop_d_4:=(LNa (LNa stop_l_4_0 stop_l_4_1) (LNa stop_l_4_2 (LNa stop_l_4_3 stop_l_4_4)))
def stop_x_4:=t16 stop_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_4:209=stop_d_4.length:=by decide +kernel
def stop_d_5_0:List (List Nat):=[[y6,y6E,y0,y9,y1,y4],[y6,y9w,y0,y9,y1,y4],[yD,y2,y7,yJ,y1,y4],[yD,y2,y2X,y0,y1,y4],[yD,y2,yd,y0,y1n,y4],[yn,y2,yd,y0,y1,y4],[yL,yd,y0,yJ,y1,y8],[y6,y7,yJ,y9,y1,y4],[y6,y2X,y0,y9,y1,y4],[y6,yd,y0,y1n,y9,y4],[y6,y7,yJ,y1,y4,y8],[y23,y6,yd,y0,y1,y8],[y6,y2,y7,y0,y1n,y4],[y6,y2,y7,y1n,yJ,y4],[y3a,y6,y2,y7,yJ,y4],[y6,y2,y7,y1,y4,y2k],[y23,y6,y2,y7,y1,y4],[y6,y2,y2X,y0,y1n,y4],[y6,y2,y4s,y2X,y0,y4],[y4A,y6,y1L,y0,y1,y4],[yD,y6,y1L,y7,y1,y4],[yk,y1L,yd,y0,y1,y4],[y6,yd,y0,y1,y4,y5j],[y5k,y6,yd,y0,y1,y4],[y6,y1L,y7,y0,y1,y4],[y6,y1L,y7,y1,y4],[y6,y2,y7,y1,y4,y2H],[y6,y5l,yd,y0,y1,y4],[y2g,y6,yd,y0,y1,y8],[y2g,y6,y2,y7,y1,y4],[yD,yk,y2,y7,y1,y4],[yD,yd,y0,y1,yV,y8],[yD,y2,y7,y1,y4,yV],[yD,y2,yd,y0,yW,y4],[yD,y6,y7,y9,y1,y4],[yD,y6,y7,y1,y4,y8],[yD,y2,y7,y2X,y1,y4],[yq,y7,y0,y9,y1,y4],[yq,y7,y9,y1,y4],[yq,yd,yt,y0,y9,y4],[yq,yd,y0,y15,y9,y4],[yq,yd,y0,y1,y4,yh],[yo,yq,yd,y0,y1,y4],[yq,yd,y0,y9,yi,y4],[yq,y7,y0,y1,y4,y8],[ya,yq,yd,y0,y1,y8],[yq,yd,y0,yi,y8],[yq,y2,y2F,y7,y0,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0:LN true stop_T 5 stop_d_5_0:=lSF (nl:=209) (nx:=stop_x_4) (dH stop_P 109 2 [0xf81f81f0df0d60f14d8d8f140f03f0df03f810f14f81f032f06f1d0f4c22f09f06f092f1df4cf1df2bf0d02f0ef2bf0ef06f2cf4df2cf61f4df61f0ef1df2cf,0x82c2f1ed8f09e0d8f09f09c2c2ded8dcd8f2df1ff2ed8f1e06dc0f2d0f07f2ff1ff2e0f0ff15f07f08f2df20f3e06f08660e1f20fd290e10f3f0f21f076e00de,0xb4]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1:List (List Nat):=[[yq,y2,y7,yt,y0,y4],[yq,y2,y7,y1,y4,yc],[ya,yq,y2,y7,y1,y4],[yq,y2,y7,y0,yi,y4],[yq,y2,y1y,y0,y1,y4],[yq,y2,yd,y0,yi,yc],[y2B,y2,yd,y0,y1,y4],[yq,yj,yd,y0,y1,y4],[y18,yq,y2,y0,y4],[yu,yq,y2,yd,y0,y4],[yk,y6,y7,y9,y1,y4],[yk,y7,y0,y9,y1,y4],[yk,y7,y9,y1,y4],[yk,yv,y0,y9,y1,y4],[yr,yk,yd,y0,y9,y4],[y24,yk,yd,y0,y9,y4],[yk,yd,y0,y1,y4,yh],[yo,yk,yd,y0,y1,y4],[yx,yk,yd,y0,y9,y4],[yk,y7,y0,y1,y4,y8],[ya,yk,yd,y0,y1,y8],[yx,yk,yd,y0,y8],[yk,y7,yv,y0,y1,y4],[y3D,yk,y2,y7,y0,y4],[yr,yk,y2,y7,y0,y4],[yk,y2,y7,y1,y4,yc],[ya,yk,y2,y7,y1,y4],[yx,yk,y2,y7,y0,y4],[yk,y2,y1y,y0,y1,y4],[yx,yk,y2,yd,y0,yc],[yk,yj,yd,y0,y1,y4],[y6,y7,y9,y1,y4,yV],[y6,yd,y0,y1,yV,yh],[y6,yd,y0,y9,yW,y4],[y6,y7,y0,y1,yV,y8],[yU,y6,yd,y0,y1,yV],[y6,yd,y0,yW,y8],[y6,y2,y7,y1,yV,yc],[y6,y2,y7,y0,yW,y4],[y6,y2,y1y,y0,y1,yV],[y6,y2,yd,y0,yW,yc],[y6,yd,y0,y5m,y1,y4],[y6,y3Z,y7,y0,y1,y4],[y6,y2,y7,y40,y1,y4],[y6,y2,y9x,y0,y1,y4],[y6,y5n,yd,y0,y1,y4],[y2h,y6,yd,y0,y1,y8],[y2h,y6,y2,y7,y1,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1:LN true stop_T 5 stop_d_5_1:=lSF (nl:=209) (nx:=stop_x_4) (dH stop_P 158 118 [0xf1ef2df04f62f40f080f2ef20f22f41f040f07f04f42f3ef62f400e1f22f4e0e1f0f6e0f3f66f426fd2e2f226f21f41f09c2d8f9ff09f09c2c2d8f83d8fa0f3,0xf31d8f23d890f9f06fa00f300f24f31f230f24f32f30f43006f3206e0f43fd2b9f24690fd1ab0f83b40f9ff30f44f45f320f23f43f440f24f44f45f4ff84d8f,0x4f0f50f8406f50f2cf0ef4ff85f63660f4d0e06f85fd2bae106f50f6300f4ff51f610f84f85f510f50f516f640f64f640fd2f5f0d06fa1fd2f5fa1]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2:List (List Nat):=[[y4t,y6,yd,y0,y1,y4],[yL,y6,y7,y9,y1,y4],[yL,y6,yd,y0,y1,yh],[yL,y6,y7,y0,y1,y8],[yL,y6,y2,y7,y1,yc],[yL,y6,y2,y1y,y0,y1],[y6,y7,y9,y1F,y1,y4],[y6,yd,y0,y9,y3E,y4],[y1P,y6,y7,y9,y1,y4],[y6,y7,yt,y9,y1,y4],[yr,y6,y7,y9,y1,y4],[y6,y7,yI,y9,y1,y4],[y6,y7,y9,y1,y4,yc],[ya,y6,y7,y9,y1,y4],[yO,y6,y7,y9,y1,y4],[y6,y7,y0,y1,y4,yh],[yo,y6,y7,y0,y1,y4],[y6,y7,y2X,y9,y1,y4],[y4A,y6,y7,y9,y1,y4],[y6,y2F,y7,y9,y1,y4],[y3D,y6,y7,y9,y1,y4],[y6,y2r,y7,y9,y1,y4],[y6,y7,y9,y1,y4,y1M],[y1N,y6,y7,y9,y1,y4],[y2V,y6,y7,y9,y1,y4],[y6,y7,y15,y9,y1,y4],[y24,y6,y7,y9,y1,y4],[y6,y7,y1X,y9,y1,y4],[y6,y7,y9,y1,y4,yh],[y6,y7,y1,y4,yh],[yo,y6,y7,y9,y1,y4],[yo,y6,y7,y1,y4],[y2s,y6,y7,y9,y1,y4],[y6,y7,y9,yi,y1,y4],[yx,y6,y7,y9,y1,y4],[y6,yv,y0,y1,y4,yh],[yo,y6,yv,y0,y1,y4],[y6,y4B,y0,y9,y1,y4],[y6,yd,yI,y0,y1,yh],[y6,y1y,y0,y9,y1,y4],[yo,y6,yd,y0,y1,yc],[yn,yd,y0,y9,y1,y4],[y6,yd,y0,y9,yg,y4],[ya,y6,yd,y0,y1,yh],[y2U,yd,y0,y9,y1,y4],[y6,y4C,y0,y9,y1,y4],[y6,yd,y1q,y0,y9,y4],[yo,yO,y6,yd,y0,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2:LN true stop_T 5 stop_d_5_2:=lSF (nl:=209) (nx:=stop_x_4) (dH stop_P 141 30 [0xfd2f7f64fd2f7f65f650fa16f65f650fd2f9f52d8f520f1ef9ff86f10f33b8f66f09d8f46f16f87f09b82d8f67fa2f10f162f33fd304d8fa3dec2f83fd306f88,0xfd308b82fd309f09fd30ad8fd30bf68fd30df09b82d8f69f89dcc2fa0fa4fa5fd312fa5f53f2df30f4ff65f88f68fd314fd315fd316f8afa4f53fa6f09d8fd31,0x9f53fd31afd31b22fd31cfd31df53b8f1ff31fd308f89fd31ef09fd31fb8d8fd320f2ef54fd322fd316f23f8ab8f8b090f25f25f10fa7f252f33f660f6af460f,0xd326f47f6af472f16f87022f670fa7]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3:List (List Nat):=[[y6,yd,y0,y1X,y1,yh],[yo,y6,yd,y0,y1,yh],[y6,y1j,y0,y1,y4,yh],[y6,yd,y0,yi,y1,yh],[yx,y6,yd,y0,y1,yh],[y19,yd,y0,y9,y1,y4],[y6,yd,y0,y9,yY,y4],[yo,y19,yd,y0,y1,y4],[yo,y5p,yd,y0,y1,y4],[yo,y6,yd,y0,y2T,y4],[yo,y6,yd,y0,yY,y4],[y4v,yd,y0,y9,y1,y4],[y6,yd,y0,y37,y9,y4],[y18,y6,y0,y9,y1,y4],[y6,yd,y0,y1,y1Y,y4],[y14,y6,yd,y0,y1,y4],[y6,y2r,y7,y0,y1,y8],[y1N,y6,y7,y0,y1,y8],[y6,y7,y0,y1,y4,y1O],[y4x,y6,y7,y0,y1,y4],[y6,y7,yI,y0,y1,y8],[y6,y7,y1,y4,y8,yc],[ya,y6,y7,y0,y1,y8],[ya,y6,y7,y1,y4,y8],[ya,y6,y7,y1,y8],[y6,y7,y1,y4,y8,yh],[yw,y6,y7,y1,y4,y8],[yU,y6,y7,y0,y1,y4],[y6,y7,y0,yi,y1,y8],[yx,y6,y7,y0,y1,y8],[y6,y1y,y0,y1,y4,y8],[yn,yd,y0,y1,y4,y8],[ya,yn,yd,y0,y1,y8],[y6,yn,yd,y0,y1,y8],[yn,yd,y0,y1,y8],[ya,y2i,yd,y0,y1,y8],[ya,y6,yd,y0,yN,y8],[ya,y6,yd,y0,yg,y8],[y6,yd,y0,yg,y8],[ya,yU,y6,yd,y0,y1],[y1r,yd,y0,y1,y4,y8],[y18,y6,y0,y1,y8],[yu,y6,yd,y0,y1,y8],[y6,y2,y7,y4s,y0,y4],[y6,yv,y0,y1,y4,y1M],[y1N,y6,yv,y0,y1,y4],[y1u,y6,y7,y0,y1,y4],[y6,y7,yv,y1,y4,yc]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3:LN true stop_T 5 stop_d_5_3:=lSF (nl:=209) (nx:=stop_x_4) (dH stop_P 160 53 [0xfa5f6bf6cf53b8f07fd316f8cf24f8afa6f8bf6bfd3190fa8f6cf6df6bfd31afd31bf6dfd31cf6cfd31dfd32dfd31e0fd32000f0ff8cf5400f15fd322f6ef88f,0xd32ffd330f6f2f68f55b8b82fd333fd334f10fd334b8fd335fd3362f16b8f70fa9f0ef8dfaafabf16f25f08f32f55fd333f25f34b8e02f20f56facfd316f43f8,0xafadfaef6ad1f70fa96600fd29ffd335fd29fe1f6af8efd29f0c1f8dfad06faafae0f47fd1bbfabf350600fd336fafe10fb0f47f8ffa7f8ef8f00f56f570600f,0x3f0060f8c6e0fd346f5606f21facf820fd304f7109002f72f72b8]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4:List (List Nat):=[[ya,y6,y7,yv,y1,y4],[y6,y2,y2r,y7,y1,yc],[ya,y6,y2,y7,y1,y1M],[y3B,y2,y7,y0,y1,y4],[y6,y2,y7,y38,y1,y4],[y6,y2,y7,y0,y2E,y4],[y1N,y6,y2,y7,y1,yc],[y6x,y2,y7,y0,y1,y4],[y6,y4y,y7,y0,y1,y4],[y6,y2,y4u,y7,y0,y4],[ya,y2V,y6,y2,y7,y1],[y6,y7,y0,y1g,y1,y4],[y6,y7,y0,y25,y1,y4],[y6,y2,y7,yI,y1,yc],[y3H,y6,y2,y0,y1,y4],[ya,y6,y2,y7,y1,yc],[y2t,y6,y2,y7,y1,y4],[y6,y7,y1,y4,yc,yh],[y3H,y6,y2,y7,y1,y4],[y3H,y6,y2,y1,y4,yc],[y6,y2,y7,yi,y1,yc],[yx,y6,y2,y7,y1,yc],[yn,y2,y7,y0,y1,y4],[y6,yj,y7,y0,y1,y4],[y6,y2,y7,y0,yg,y4],[ya,yn,y2,y7,y1,y4],[y6,yn,y2,y7,y1,y4],[ya,y2i,y2,y7,y1,y4],[ya,y6,yj,y7,y1,y4],[y6,yj,y7,y1,y4],[ya,y6,y2,y7,yN,y4],[ya,y6,y2,y7,yg,y4],[y2U,y2,y7,y0,y1,y4],[y6,yA,y7,y0,y1,y4],[y6,y2,y7,y1q,y0,y4],[y6,y7,y0,y1,yQ,y4],[y6,y2,y0,y1,y6F,y4],[y2C,y6,y2,y0,y1,y4],[y6,y2,y7,y1,y2l,y4],[yu,y6,y2,y7,y1,y4],[y1b,y6,y2,yd,y0,y1],[y6,y5r,yd,y0,y1,y4],[y6,y1y,y0,y1,y4,yh],[y6,y1y,y1j,y0,y1,y4],[yn,y2,yd,y0,y1,yc],[y6,y2,yd,y0,yg,yc],[y18,y6,y2,y0,y1,yc],[yn,yj,yd,y0,y1,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4:LN true stop_T 5 stop_d_5_4:=lSF (nl:=209) (nx:=stop_x_4) (dH stop_P 108 49 [0xb8b8f55f88f90f55f71fd309fd32ff48fd34bfd330b80fd30bf6ffb1f48fb12f680fd30db8fd34d0f69f90fd34d22f10f73f74f16fb2fb3f16f33f752f04fd31,0x6f44f8a0f66fd335f7320f46fd336f74f58fd354f73f70fa9f76f8df58f76fd356f77f16f40f4522b8f25fd354fd356faaf77f74fab0f870b80f670f54060f22,0xf56f54fb4f41fac0fb2b82f6af73f47f74f78f42f8cf6af58]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_5:List (List Nat):=[[yn,y2,yd,y0,yN,y4],[yn,y2,yd,y0,yg,y4],[yO,yn,y2,yd,y0,y1],[y2i,yj,yd,y0,y1,y4],[y6,yj,yd,y0,yN,y4],[y6,yj,yd,y0,yg,y4],[ya,y1i,y6,y2,y0,y4],[y1i,y6,y2,y0,y4],[ya,y6,yA,yd,y0,y1],[y6,y2,y2D,y0,y1,y4],[y6,y2,y6G,y0,y1,y4],[y39,y2,yd,y0,y1,y4],[y6,y2j,yd,y0,y1,y4],[y5s,yd,y5,y0,y1,y4],[y5t,yd,y5,y0,y1,y4],[yp,y7,y5,yt,y9,y4],[yp,y2F,y7,y5,y9,y4],[yp,y7,y5,y15,y9,y4],[yp,y7,y5,y1,y4,yh],[yo,yp,y7,y5,y1,y4],[yp,y7,y5,y9,yi,y4],[yp,yd,y5,y0,yi,yh],[y18,yp,y5,y0,y9,y4],[y14,yp,yd,y5,y0,y4],[ya,yp,y7,y5,y1,y8],[yp,y7,y5,y0,yi,y8],[y18,yp,y5,y0,y8],[yu,yp,yd,y5,y0,y8],[yp,y2,y7,y5,yi,yc],[yp,yj,y7,y5,y1,y4],[y2C,yp,y2,y5,y0,y4],[yu,yp,y2,y7,y5,y4],[y18,yp,y2,y5,y0,yc],[yp,y2,y5,y2D,y0,y4],[y3,y7,ye,yt,y9,y4],[y5o,y3,y7,y5,y1,y4],[y3,y7,y5,yI,y1,yh],[yo,y3,y7,y5,y1,yc],[y3,y7,y5,y9,yg,y4],[ya,y3,y7,y5,y1,yh],[y3,y7,y5,y1,y4,yh],[y3,y7,y5,y1q,y9,y4],[y2G,y3,y5,y0,y1,y4],[y3,y2F,y7,ye,y9,y4],[y6v,y3,y7,y5,y1,y4],[y3,y2r,y7,y5,y1,yh],[yo,y3,y7,y5,y1,y1M],[y3,y7,y5,y6w,y1,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_5:LN true stop_T 5 stop_d_5_5:=lSF (nl:=209) (nx:=stop_x_4) (dH stop_P 103 40 [0xfadfd354faefd35afd35bf76fd356f47f77fb5fd35a0fb5fd2bbf78f35fd35d0fd326fd2bbfd2bb0fb000f780fd35b0f4ef5706fd3460fb4f1edec2dcf2df59f,0x1ff2ef5af59f07f59fb60f0ffb60f15f5af08f20f79fb7f59f79fb800f3f00fb68f798f21fb7f04f59f40f22f79f41fb7f42fb6f4efb8f1ef86f10f33f46f7af,0x7af16b8f67fa2dec2fd306f88f91fd308fd30ac2]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_6:List (List Nat):=[[y3,y7,y5,y9,y2E,y4],[y1N,y3,y7,y5,y1,yh],[y3,y4u,y7,y5,y9,y4],[yo,y2V,y3,y7,y5,y1],[y3,y7,ye,y15,y9,y4],[y3,y7,ye,y1,y4,yh],[yo,y3,y7,ye,y1,y4],[y3,y7,ye,y9,yi,y4],[yo,y3,y7,y5,y1,y4],[y3,y7,y5,y1X,y1,yh],[y2G,y3,y5,y9,y1,y4],[yo,y3,y7,y5,y1,yh],[y2G,y3,y7,y5,y1,y4],[y2G,y3,y5,y1,y4,yh],[y3,y7,y5,yi,y1,yh],[yx,y3,y7,y5,y1,yh],[y3,y7,y5,y9,yY,y4],[yo,y5u,y7,y5,y1,y4],[yo,y3,y7,y4D,y1,y4],[yo,y3,y7,y5,y2T,y4],[yo,y3,y7,y5,yY,y4],[y3,y6y,y5,y9,y1,y4],[y3,y7,y5,y37,y9,y4],[y3,y7,y5,y1,y1Y,y4],[y14,y3,y7,y5,y1,y4],[y3,yd,ye,y0,yi,yh],[y18,y3,ye,y0,y9,y4],[y14,y3,yd,ye,y0,y4],[y4w,y3,yd,y5,y0,y1],[y1i,y3,y5,y0,y9,y4],[y3,yd,y5,y0,yg,yh],[y3,yd,y5,y0,yY,yh],[y18,y3,y5,y0,y1,yh],[y3C,y3,y5,y0,y9,y4],[yo,y3C,y3,y5,y0,y4],[y6z,y3,y7,y5,y1,y8],[y3,y7,y5,y38,y1,y8],[y3,y7,y5,y0,y2E,y8],[ya,y3,y7,y5,y1,y1O],[ya,y4x,y3,y7,y5,y1],[ya,y3,y7,ye,y1,y8],[y3,y7,ye,y0,yi,y8],[ya,y3,y7,y5,y1,y8],[y3,y7,y5,y0,yg,y8],[ya,y1Q,y7,y5,y1,y8],[ya,y3,y7,yM,y1,y8],[ya,y3,y7,y5,yN,y8],[ya,y3,y7,y5,yg,y8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_6:LN true stop_T 5 stop_d_5_6:=lSF (nl:=209) (nx:=stop_x_4) (dH stop_P 87 46 [0xfd30bfb9fb9c2f68f69f91f89dcf2df5bf1ff2efd368f5bfa4fa5fd312fd369f53c2fd314fd315fd316f59f5bf8afd319fd369fd31bfd31bfd31cfd369fd31df,0xd31ffd320f54fd322f5afd368f07f5bf920f0ff920f15fd368fa7fd326f36f47f7af36f6cfd369fbaf8cfb6f92fa8fba0fbafd32df6efd330f6ffb9f55f91fd3,0x33f08f20f5cfbbf5bfd334fd336f7af8df8dfaa0f7afab]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_7:List (List Nat):=[[yo,y3,y7,y5,y1,y8],[y3,y7,y5,y1,yl,y8],[y2C,y3,y5,y0,y1,y8],[yu,y3,y7,y5,y1,y8],[y18,y3,ye,y0,y8],[yu,y3,yd,ye,y0,y8],[ya,y1i,y3,y5,y0,y8],[y1i,y3,y5,y0,y8],[yU,y3,yd,y5,y0,yg],[y3,y5,y2D,y0,y1,y8],[y1u,y3,y7,y5,y1,yc],[y9y,y3,y2,y5,y0,y1],[y6A,y3,y2,y7,y5,y1],[y3,y2,ye,y0,yi,y1M],[y3,y7,y5,y5q,y1,y4],[y3,y2,y7,y5,y2E,yc],[ya,y3,y4y,y7,y5,y1],[y3,y2,y7,ye,yi,yc],[y3,yj,y7,ye,y1,y4],[y2C,y3,y2,ye,y0,y4],[yu,y3,y2,y7,ye,y4],[y3,y2,y7,y5,yg,yc],[y2G,y3,y5,y1,y4,yc],[y3,y3F,y7,y5,y1,y4],[y1Q,yj,y7,y5,y1,y4],[y3,yj,y7,yM,y1,y4],[y3,yj,y7,y5,yN,y4],[y3,yj,y7,y5,yg,y4],[y3,y2j,y7,y5,y1,y4],[y3,y2,ye,y0,y6H,y4],[yu,y2m,y3,y2,ye,y4],[y18,y3,y2,ye,y0,yc],[y3,y2,ye,y2D,y0,y4],[y3,y2,y6I,ye,y0,y4],[y1i,y3,y2,y5,y0,yc],[y6J,y3,yj,y0,y1,y4],[y3,yj,y6K,y5,y0,y4],[y1i,y3,yj,y5,y0,y4],[y3,yA,y1R,y5,y0,y1],[yn,y2,y3b,y0,y1,y4],[y1s,yn,y2,y0,y1,yc],[y5v,yD,y3,y2,y1,y4],[y9z,y3,y2,y0,y1,y4],[yk,yC,yR,y0,y1,y4],[y2h,y3,yR,y0,y1,y8],[yL,yC,yR,y0,y1,y4],[yf,yL,yR,y0,y1,y8],[y4t,y3,yR,y0,y1,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_7:LN true stop_T 5 stop_d_5_7:=lSF (nl:=209) (nx:=stop_x_4) (dH stop_P 87 114 [0xfd36ff34f56f79f5cfacfb7fbb88f5cfd3708800f3f0e0fd29008f928f5c8f210fbb3faf0fd2bc0f36fd296f35fd2960fd2bc0e0fb000f36fd371f8ffd371f57,0xfb8fd370f72f90fd34bfb1fb9fd34df04f5bf400f22f5cf41fbbf74f7afb3f75f76f76fd356f77f7afb4f42f92f4efd370f78f36fb5f360e06]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_8:List (List Nat):=[[yL,y3,yR,y0,y1,yh],[y19,y3,y2,y0,y1,y4],[y9A,y3,y2,y0,y1,y4],[y6,yC,y41,y0,y1,y4],[y2u,y6,yC,y0,y1,y4],[yf,y6,y2,y6L,y1,y4],[y5v,yf,y6,y2,y1,y4],[y9B,y6,y2,y0,y1,y4],[y9C,y6,y3,y0,y1,y4],[yn,y3,yR,y0,y1,y8],[y1P,y3,y2,y0,y3E,y4],[yT,y6,y2,y0,y3E,y4],[y1r,y3,y2,y0,y1,y4],[yf,yn,y2,y0,y1,y4],[yn,y3,y2,y0,y1,y8],[yn,y3,y2,y0,y1,yc],[y1S,yL,y3,y0,y1,y8],[y1S,y6,yC,y0,y1,y4],[y6,y2,yC,y0,y1n,y4],[y1P,y3,y2,y0,y1n,y4],[y1S,y6,y2,y7,y1,y4],[yn,y3,y2,y0,y1,y2H],[yD,y3,y2,y0,yW,y2H],[yD,y3,y2,y0,yW,y8],[yD,y3,y2,y0,yW,yc],[yb,yq,yC,y0,y1,y4],[yq,y2,yC,yt,y0,y4],[yq,y2,yC,y0,yi,y4],[yq,y42,y2,y0,y1,y4],[yf,yq,y2,y0,yi,y8],[yf,yq,y2,y0,yi,yc],[yf,y2B,y2,y0,y1,y4],[yu,yf,yq,y2,y0,y4],[yT,yq,y2,y0,y15,y4],[yq,y3,y2,y0,yi,yh],[y5i,y3,y2,y0,y1,y4],[y14,yq,y3,y2,y0,y4],[yb,yq,y2,y7,y1,y4],[yP,yq,y0,y9,y1,y4],[yq,y3,y2,y0,yi,yl],[y9D,y3,y2,y0,y1,y4],[yb,yq,y3,y0,yi,y8],[y2B,y3,y2,y0,y1,y8],[yu,yq,y3,y2,y0,y8],[yX,yq,y2,y0,yi,yc],[ym,yq,y3,y2,y0,yi],[y2B,y3,y2,y0,y1,yc],[yu,yq,y3,y2,y0,yc]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_8:LN true stop_T 5 stop_d_5_8:=lSF (nl:=209) (nx:=stop_x_4) (dH stop_P 31 74 [0x2fd2bdfd2bd0f4d0e1fd2900f9300f07f2ffbc0f15fbdfbd0fd2900f3efd3756f210f7b00]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_9:List (List Nat):=[[y1Z,yq,y3,y2,y0,yc],[y2B,y3,y2,y0,y1,y6B],[yu,y2q,y3,y2,y0,y4],[y2q,y3,y2,y0,y4],[y3o,yu,yq,y2,y0,y4],[yb,yk,yv,y0,y1,y4],[yb,yk,yC,y0,y1,y4],[yr,yk,y2,yC,y0,y4],[yx,yk,y2,yC,y0,y4],[yk,y42,y2,y0,y1,y4],[yx,yf,yk,y2,y0,y8],[yf,yk,y2,y1a,y0,y4],[yx,yf,yk,y2,y0,yc],[y24,yT,yk,y2,y0,y4],[yk,y3,y1a,y0,y9,y4],[yx,yk,y3,y2,y0,yh],[yb,yk,y2,y7,y1,y4],[yP,yk,y0,y9,y1,y4],[yP,yk,y2,y1c,y0,y4],[yx,yk,y3,y2,y0,yl],[yx,yb,yk,y3,y0,y8],[yx,yX,yk,y2,y0,yc],[yx,ym,yk,y3,y2,y0],[y6,y2,yC,y0,yW,y4],[yf,y6,y2,y0,yW,y8],[yf,y6,y2,y0,yW,yc],[y1P,y3,y2,y0,yW,y4],[y6,y3,y2,y0,yW,yh],[y6,y3,y2,y0,yW,yl],[yb,y6,y3,y0,yW,y8],[yU,y6,y3,y2,y0,yW],[y2t,y3,y2,y0,yW,yc],[yX,y6,y2,y0,yW,yc],[ym,y6,y3,y2,y0,yW],[yL,y3,y20,y0,y1,y8],[y6,yv,y0,y1,y4,yl],[yw,y6,yv,y0,y1,y4],[y1u,y6,yv,y0,y1,y8],[ya,y6,yv,y0,y1,y8],[y6,yv,y2Y,y0,y1,y4],[yU,y6,yv,y0,y1,y4],[y3p,y2,yv,y0,y1,y4],[ym,y6,yv,y0,y1,y4],[y4E,y6,y2,y0,y1,y4],[yn,y2,yv,y0,y1,y4],[y6,yj,yv,y0,y1,y4],[y1u,y6,yv,y0,y1,y1O],[ya,y6,yv,y0,y1,y1O]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_9:LN true stop_T 5 stop_d_5_9:=lSF (nl:=209) (nx:=stop_x_4) (dH stop_P 78 60 [0xfd3770fd378f7b0e1fd37800fd3790fd2e20e1f93fd3750f7b00fd378090fd37a99fd2b9fd37a909f24fd37bfd37b99fd2b90fd2ba0f50fd2ba00fd2bef630f9,0x4090fd37d00fbe02f25fd37f00902fd37d00fbe0f25fd38000fd38102f55]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_10:List (List Nat):=[[y1u,y3p,yv,y0,y1,y4],[y3p,yv,y0,y1,y4],[y6,yv,y38,y0,y1,y4],[y1u,y6,yv,y0,y1,yc],[y4E,y6,yv,y0,y1,y4],[ya,y6,yv,y0,y1,yc],[ya,yn,yv,y0,y1,y4],[yn,yv,y0,y1,y4],[y6,y6M,yv,y0,y1,y4],[y5s,y6,y2,y0,y1,y4],[y19,yy,y2,y0,y1,y4],[y6N,y6,y2,y0,y1,y4],[y1r,yy,y2,y0,y1,y4],[yU,yb,y6,yy,y1,y4],[yn,yy,y2,y0,y1,y8],[y3Y,yy,y2,y0,y1,y4],[y6,y5t,y2,y0,y1,y4],[ya,y2W,y6,y2,y0,y1],[y2W,y2,y9E,y0,y1,y4],[y6,y2,y3F,y0,y1,y4],[yn,yy,y2,y0,y1,yc],[y6,y20,yC,y0,y1,y4],[y6,y1a,yC,y0,y1,y4],[ym,y6,yC,y0,y1,y4],[yn,y2,yC,y0,y1,y4],[y6,y2,yC,y0,yg,y4],[y2U,y2,yC,y0,y1,y4],[y6,yA,yC,y0,y1,y4],[y6,y2,yC,y1q,y0,y4],[y6,yC,y0,y1,yQ,y4],[y6,y2,y0,y1,y4F,y4],[y1P,y2,y3q,y0,y1,y4],[y6O,y6,y0,y9,y1,y4],[yf,y19,y2,y0,y1,y4],[yf,y1r,y2,y0,y1,y4],[y6O,y6,y0,y1,y4,y8],[yf,yn,y2,y0,y1,y8],[yf,y6,y2,y0,yg,y8],[yf,y3Y,y2,y0,y1,y4],[y1v,yf,yn,y2,y0,y1],[y1b,yf,y6,y2,y0,y1],[y2t,y2,y3q,y0,y1,y4],[yf,yn,y2,y0,y1,yc],[yf,y6,y2,y0,yg,yc],[yf,yn,y2,y0,yN,y4],[yf,yn,y2,y0,yg,y4],[yO,yf,yn,y2,y0,y1],[ya,yf,y6,yA,y0,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_10:LN true stop_T 5 stop_d_5_10:=lSF (nl:=209) (nx:=stop_x_4) (dH stop_P 54 12 [0xb30fd3800e1fd3800fd38202fd38202f72fd38300902fd3840e0b30fd38400fd3810fd38402f8bf94fd385fbefd37f0fd3860fd384fd386fd37a0fd29ffaf00,0xfd386f95f950]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_11:List (List Nat):=[[y6,yA,y3F,y0,y1,y4],[y6P,y6,y2,y0,y1,y4],[y6,y0,y1,yQ,y4F,y4],[yf,y39,y2,y0,y1,y4],[y6Q,y6,y2,y0,y1,y4],[y19,y1T,y2,y0,y1,y4],[yT,y19,y2,y0,y1,y4],[yT,y6,y2,y0,yY,y4],[yT,y4v,y2,y0,y1,y4],[yT,y6,yA,y0,y1,y4],[yT,y6,y2,y0,y37,y4],[y4w,y6,y3,y2,y0,y1],[y19,y3,y2,y0,y1,yc],[yn,y3,y2,y0,y1,yh],[y6,y3,y2,y0,yg,yh],[yo,y6,y3,yA,y0,y1],[yO,y19,y3,y2,y0,y1],[y6R,y6,y3,y2,y0,y1],[y19,y3,y2,y0,y1,yh],[y6,y3,y2,y0,yY,yh],[y2s,y19,y3,y2,y0,y1],[y19,y3,y2,y0,y2T,y4],[y19,y3,y2,y0,yY,y4],[y9F,y3,y2,y0,y1,y4],[y6,y20,y2,y7,y1,y4],[y6,y2,y6S,y0,y1,y4],[y1U,y1r,y2,y0,y1,y4],[yP,y6,y0,y1g,y1,y4],[yP,y6,y0,y25,y1,y4],[y6,y2,y7,y1,y4,yl],[yP,y6,y0,y1,yl,y8],[yP,y1r,y2,y0,y1,y4],[yP,y6,yj,y0,y1,y4],[yP,y6,y2,y0,yZ,y4],[yw,y6,y2,y7,y1,y4],[yP,y6,yA,y0,y1,y4],[y6,y3,y2,y3r,y0,y1],[y1r,y3,y2,y0,y1,yl],[y6,y3,y2,y0,yZ,yl],[y6,y1j,y0,y1,y4,yl],[yn,y3,y2,y0,y1,yl],[y6,y3,y2,y0,yg,yl],[y6,y3,y0,y1,yQ,yl],[y1r,y3,y2,y1d,y0,y1],[y1r,y3,yj,y0,y1,y4],[y1r,y3,y2,y0,y3I,y4],[y1r,y3,y2,y0,yZ,y4],[yb,yn,y3,y0,y1,y8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_11:LN true stop_T 5 stop_d_5_11:=lSF (nl:=209) (nx:=stop_x_4) (dH stop_P 22 67 [0xf8bfa7f6af47fd3880fd388f6bf6cfd388f6d0f94f34b8f34fd3899fd389fd29f0]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_12:List (List Nat):=[[yb,y6,y3,y0,yg,y8],[y6,y3,y0,y1,y2I,y8],[y6T,y3,y2,y0,y1,y4],[yn,y3,yj,y0,y1,y8],[yn,y3,y2,y0,yN,y8],[yn,y3,y2,y0,yg,y8],[yn,y3,y5w,y0,y1,y8],[yU,yn,y3,y2,y0,y1],[y6,y3,yj,y0,yg,y8],[yU,y6,y3,y2,y0,yg],[y39,y3,y2,y0,y1,y8],[yn,y3,y2,y0,y2v,y1],[y3J,yn,y3,y2,y0,y1],[y1b,yX,y6,y2,y0,y1],[y6U,y3,y2,y0,y1,yc],[y1b,y6U,y3,y2,y0,y1],[ym,y6,y1j,y0,y1,y4],[y6,y7,y1j,y1,y4,yc],[y6V,y6,y1j,y1,y4,yc],[y1u,y6,y1j,y0,y1,yc],[ya,y6,y1j,y0,y1,yc],[yn,y26,y2,y0,y1,yc],[ym,y6,y4G,y0,y1,y4],[y6,y6W,y2,y0,y1,y4],[yX,yn,y2,y0,y1,yc],[yX,y6,y2,y0,yg,yc],[ym,yn,y3,y2,y0,y1],[ym,y6,y3,y2,y0,yg],[ym,y6,y2,y7,y1,y4],[yn,y3,y2,y0,yN,yc],[yn,y3,y2,y0,yg,yc],[y39,y3,y2,y0,y1,yc],[y9G,y3,y2,y0,y1,yc],[y1b,yn,y3,y2,y0,y1],[ya,yn,y3,yA,y0,y1],[yn,y3,y2,yA,y0,y1],[yn,y3,yA,y0,y1],[y9H,y3,y2,y0,y1,y4],[y1r,y3,y2,y0,yN,y4],[y1r,y3,y2,y0,yg,y4],[ya,y6,yA,y3G,y0,y1],[y6,y0,y1,y4H,y1Y,y4],[y6,y4z,y0,y1,yQ,y4],[y6T,y3,y0,y1,yQ,y4],[y3o,y39,y2,y0,y1,y4],[y6C,yy,y3,y5,y1,y4],[y1h,y3,ye,y0,yi,y8],[y4I,y3,y2,ye,y0,y8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_12:LN true stop_T 5 stop_d_5_12:=lSF (nl:=209) (nx:=stop_x_4) (dH stop_P 43 95 [0xfaf00fadfae0f8e0f8ffd346b3e0f72b8b8fd38a0b8f72f9600f960b8b30fd35b0e0fbf00f95fbf0fc000fc000fd385]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_13:List (List Nat):=[[ym,y3,y2,y5,y0,y3K],[y3,y2,ye,y0,yi,y4J],[y2Z,y3,y2,ye,y0,yi],[y2Z,y3,y2,y5,y0,yg],[yu,y3,y2,ye,y0,y27],[y42,y12,y5,y0,y1,y4],[yf,y12,y5,y0,yi,y8],[y3,y12,y5,y0,yi,yh],[y14,y3,y12,y5,y0,y4],[yu,y3,y12,y5,y0,y8],[y3,y3s,y5,y0,yi,y8],[yp,y3,y5,y0,y2I,y8],[y3,y2,y43,y5,y0,yl],[y3,y2w,y43,y5,y0,yl],[y9I,y3,y2,y5,y1,y4],[y14,yb,y3,ye,y0,y4],[y1e,y14,y3,ye,y0,y4],[y14,y3,y2,y44,y0,y4],[y3,y5,y0,yg,y1o,yh],[y3,y2,y16,y0,yg,yh],[y3,y5,y0,yY,y1o,yh],[y3,y2,y44,y0,yY,yh],[y14,y3,y5,y0,y1o,y4],[y3,y5,y0,y1g,y1,y2J],[y3,yj,y7,y5,y1,y4],[y3,y7,ye,y9,y1,y4],[y3,y2,ye,y0,yZ,yl],[y3,y2,y4K,y0,yZ,yl],[yb,y3,ye,y0,y3L,y8],[y3,y2,ye,y0,yg,yl],[yu,y3,y2,ye,y0,yl],[y6X,y3,y2,ye,y0,yl],[y3,y2,y16,y0,yg,yl],[y3,y2,y3r,y2x,y0,y1],[y3,y2,y3r,y5,y0,yZ],[yb,y3,yA,y5,y0,yg],[yb,y3,ye,y0,yg,y8],[yu,yb,y3,ye,y0,y8],[y1e,y3,y5,y0,yg,y8],[yb,y3,y16,y0,yg,y8],[y6Y,y3,y2,y5,y0,yg],[y3,yj,ye,y0,yg,y8],[y1e,yu,y3,ye,y0,y8],[yu,y3,y2,y16,y0,y8],[y4L,y3,y2,ye,y0,y6Z],[y3,yj,y16,y0,yg,y8],[yu,y3,y5,y0,y1o,y8],[yU,y3,y5,y0,yg,y1o]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_13:LN true stop_T 5 stop_d_5_13:=lSF (nl:=209) (nx:=stop_x_4) (dH stop_P 15 24 [0x500fd389fbd0050e08e06e0]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_14:List (List Nat):=[[yU,y3,y2,y16,y0,yg],[yu,y1G,y3,y2,y0,yc],[y1Z,y1G,y3,y2,y0,yc],[yu,y9J,y3,y2,y0,y4],[y1Z,ym,y3,y2,ye,y0],[ym,y3,y2,ye,y0,yg],[yu,ym,y3,y2,ye,y0],[y3,y2,y3M,y0,yg,yc],[yu,y3,y2,y70,y0,yc],[yu,y3,y2,y16,y0,yc],[y1Z,y3,y2,y9K,y0,yc],[y1Z,y3,y2,y16,y0,yc],[yu,y6D,y2,y0,y4],[ym,y3,y2,y5,y0,yg],[ym,y3,y2,y5,y4M,y0],[y3,y2,y3N,y5,y4M,y0],[ym,y3,yj,y5,y0,yg],[ym,y3,y2,yM,y0,yg],[ym,y3,y2,y16,y0,yg],[y9L,y2,y5,y0,y1,y4],[y3,yj,yA,y5,y0,yg],[y3,y2,y3N,y5,y0,yg],[y9M,y2,y5,y0,y1,y4],[y3,yA,y3N,y5,y0,yg],[y3,yA,y9N,y5,y0,y1],[y3,y5,y4z,y1,y1Y,y4],[y3,y5x,y0,y1,yQ,yl],[y3,y5,y0,yZ,yQ,yl]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_14:LN true stop_T 5 stop_d_5_14:=lSF (nl:=209) (nx:=stop_x_4) (dH stop_P 21 38 [0xe1f7c0fd38f006e2f7c6e00e36e0f7c660fc0]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5:List (List Nat):=(((stop_d_5_0 ++ (stop_d_5_1 ++ stop_d_5_2)) ++ ((stop_d_5_3 ++ stop_d_5_4) ++ (stop_d_5_5 ++ stop_d_5_6))) ++ (((stop_d_5_7 ++ stop_d_5_8) ++ (stop_d_5_9 ++ stop_d_5_10)) ++ ((stop_d_5_11 ++ stop_d_5_12) ++ (stop_d_5_13 ++ stop_d_5_14))))
theorem stop_l_5:LN true stop_T 5 stop_d_5:=(LNa (LNa (LNa stop_l_5_0 (LNa stop_l_5_1 stop_l_5_2)) (LNa (LNa stop_l_5_3 stop_l_5_4) (LNa stop_l_5_5 stop_l_5_6))) (LNa (LNa (LNa stop_l_5_7 stop_l_5_8) (LNa stop_l_5_9 stop_l_5_10)) (LNa (LNa stop_l_5_11 stop_l_5_12) (LNa stop_l_5_13 stop_l_5_14))))
def stop_x_5:=t16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5:700=stop_d_5.length:=by decide +kernel
def stop_d_6_0:List (List Nat):=[[y6,y6E,y2,y0,y1,y4],[y71,y6,y0,y9,y1,y4],[yD,y2,yd,y0,yJ,y1,y4],[yk,y2,yd,y0,yJ,y1,y4],[yL,y2,yd,y0,yJ,y1,y4],[y6,yd,y0,yJ,y9,y1,y4],[y6,yd,y0,yJ,y1,y4,y8],[y6,y2,y7,y0,yJ,y1,y4],[y6,y2,y7,yJ,y1,y4],[y6,y2,y2X,y0,yJ,y1,y4],[y6,y2,y2X,y0,y1,y4],[y6,y2,yd,y0,y1n,yJ,y4],[y6,y2,yd,y0,y1n,y4],[y3a,y6,y2,yd,y0,yJ,y4],[y6,y2,yd,y0,y1,y4,y2k],[y23,y6,y2,yd,y0,y1,y4],[yD,y6,y1L,yd,y0,y1,y4],[y6,y1L,yd,y0,y1,y4],[y4A,yD,y6,y2,y0,y1,y4],[y6,y2,yd,y0,y1,y4,y2H],[y2g,y6,y2,yd,y0,y1,y4],[yD,yk,y2,yd,y0,y1,y4],[yD,y2,yd,y0,y1,y4,yV],[yD,y6,yd,y0,y9,y1,y4],[yD,y6,yd,y0,y1,y4,y8],[yD,y6,y2,y7,y0,y1,y4],[yD,y6,y2,y7,y1,y4],[yq,yd,y0,y9,y1,y4],[yq,yd,y0,y1,y4,y8],[yq,y2,y7,y0,y1,y4],[yq,y2,yd,yt,y0,y4],[yq,y2,yd,y0,y1,y4,yc],[ya,yq,y2,yd,y0,y1,y4],[yq,y2,yd,y0,yi,y4],[yk,y6,yd,y0,y9,y1,y4],[yk,y6,y2,y7,y0,y1,y4],[yk,yd,y0,y9,y1,y4],[yk,yd,y0,y1,y4,y8],[yk,y2,y7,y0,y1,y4],[yr,yk,y2,yd,y0,y4],[yk,y2,yd,y0,y1,y4,yc],[ya,yk,y2,yd,y0,y1,y4],[yx,yk,y2,yd,y0,y4],[y6,yd,y0,y9,y1,y4,yV],[y6,yd,y0,y1,yV,y8],[y6,y2,y7,y0,y1,y4,yV],[y6,y2,yd,y0,y1,yV,yc],[y6,y2,yd,y0,yW,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0:LN true stop_T 6 stop_d_6_0:=lSF (nl:=700) (nx:=stop_x_5) (dH stop_P 522 97 [0x2266aafd2216e3fd221e0f816e126f816f0d6e2f14f03f0666b40f1df4c60f2bf0e20f2cf26f4cf4d62066f61f140f2bfd276af82f17dff14f97fd276e0f4dfd,0x276fd221fd221f1ededcf2df03fc1fc1f1f6e0dff03df6e2f0e6e022f2e6f06f1ef1ffd27790fd2770f060e3f2cfd1a00e1f82fd277e1de6b4dc6209f1df61f2,0xd2f07fd2780f2fb1fd278b1f0fb1e0fd278fd27822f15f08fd278f20f3efd278e2f030af076f156f3f62f1df21290f04f629f0f6b4b40f400f22f41f4262c1f4,0xe0620f04f156f22fd2e2f20262f03f14df0f4efd279f14dff2ffd279f3efd279e02f3ff62fd27afd279f9fdfdff40f41dff97fd279fd2e2fd27966b1e0c6b1b1,0xf0af83fa0f0ae0b1e0f0ae066f30f26f31f26f23f24f32f26060e3f43fd15de4066f44f236e0f456e3dfe4d0dfdf0f97f97fd27be0f83fa0fd27bfd27bf43fd2,0x7bbabaf4ff17f84f17f50f85f63f170e060e7f30fd1a80e0f7df84f7d0900f236f50f51baf6409fd2f59fa1660f44f850e060e3f326e2f4566f63d9e10fd2f70,0xf65f640e0b1fd2f9b16f40df0fd2f96f26b1b1fd1acf52f86fd1ace0f1000fd1ace066f26f33f26f66f46f16f26f87060e1f67fd27ce4600fa2f466e2fd3046e,0x1dfdf0fa30fd1abe0f52f86fd1abe1f67fd1abb4b4f17fd306f17f88fd308fd309f17fd30a00fd1adfd1ad0e0fd27d090e0f490e1f33fd1ad00f88fd27df466f,0xd308fd30bb4f68b4090fd30d660fa2fd30900660660e160e1f876e0fd30466fd30afd27ef680f690f89fa4f26060f220e26fa5fd27fe40f04f89fd31200f530e,0x2f410f69fa5fd314dcf62fd315f17f89fd314fd316f8a0060f420e3fa4fd1af00fd1af0f5300fd315fd280e106f8a0e0]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1:List (List Nat):=[[y6,y3Z,yd,y0,y1,y4],[y6,y2,yd,y0,y40,y1,y4],[y2h,y6,y2,yd,y0,y1,y4],[yL,y6,yd,y0,y9,y1,y4],[yL,y6,yd,y0,y1,y8],[yL,y6,y2,y7,y0,y1,y4],[yL,y6,y2,yd,y0,y1,yc],[y6,yd,y0,y9,y1F,y1,y4],[y1P,y6,yd,y0,y9,y1,y4],[y6,y7,y0,y9,y1,y4],[y6,y7,y9,y1,y4],[y6,yv,y0,y9,y1,y4],[y6,yd,yt,y0,y9,y1,y4],[yr,y6,yd,y0,y9,y1,y4],[y6,yd,yI,y0,y9,y1,y4],[y6,yd,y0,y9,y1,y4,yc],[ya,y6,yd,y0,y9,y1,y4],[yO,y6,yd,y0,y9,y1,y4],[y6,yd,y0,y15,y9,y1,y4],[y24,y6,yd,y0,y9,y1,y4],[y6,yd,y0,y1X,y9,y1,y4],[y6,yd,y0,y9,y1,y4,yh],[y6,yd,y0,y1,y4,yh],[yo,y6,yd,y0,y9,y1,y4],[yo,y6,yd,y0,y1,y4],[y2s,y6,yd,y0,y9,y1,y4],[y6,yd,y0,y9,yi,y1,y4],[yx,y6,yd,y0,y9,y1,y4],[y6,yd,y0,y1,y4,y8,y3O],[y6,y7,y0,y1,y4,y8],[y6,yd,yI,y0,y1,y8],[y6,yd,y0,y1,y4,y8,yc],[ya,y6,yd,y0,y1,y4,y8],[ya,y6,yd,y0,y1,y8],[y6,yd,y0,y1,y4,y8,yh],[yw,y6,yd,y0,y1,y4,y8],[yU,y6,yd,y0,y1,y4],[y6,yd,y0,yi,y1,y8],[yx,y6,yd,y0,y1,y8],[y6,y2,y7,y2X,y0,y1,y4],[y4A,y6,y2,y7,y0,y1,y4],[y6,y7,yv,y0,y1,y4],[y6,y2,y2F,y7,y0,y1,y4],[y3D,y6,y2,y7,y0,y1,y4],[y6,y2,y2r,y7,y0,y1,y4],[y6,y2,y7,y0,y1,y4,y1M],[y1N,y6,y2,y7,y0,y1,y4],[y2V,y6,y2,y7,y0,y1,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1:LN true stop_T 6 stop_d_6_1:=lSF (nl:=700) (nx:=stop_x_5) (dH stop_P 527 40 [0x6e10fa66e0fd319fd281e2fa62fd31afd31b2f1dfd31c2900fd31dfd31efa6fd31ffd3200f540e0fd2820fd31d0e06e0f4c0e066fd322fd282e2f546fd3192f,0xd31afd31e60fd320fd322f8bf54f8bfa7f6ab1b12c1fd326f2662f47b1f0e6f09f2bf09f4ef83f522e4f6bd8d8f6cf8cfa8f6dfd32df6efd32ff09fd330f09f6,0xff09f6af09f47f09fa0d8d8fd2f9f86f09f69f09fd3202e0f55d8d8fd333fd334fd335fd336f70fa9d8d8f8dfaafabf34f56facfadfaed8f8ed8b1e4f10bbe02,0xe309900f35fb00f30f6b062f8ff33f6c0f8c0bff57fa80fd3462f71c7c7f72b16f26f90f6d0f48fd34bb12fb1c7c7f26fd34dfd32d0f73f31fa902b16f66f8d0,0xfaa0bff74fabf35b8b126f74fb266f23f46f89f54b8f6ef34b8e4fb300b8f57f4866f75f58bffb2fd354b1f26f76f56fb0cffb2fd356f77cfcf22fb4f78fb2c7,0x66f24f16cffd32ffaccfe1f71f73fd35ab12b1c7c7f26fd35bfad0f32fae02fb5fd35df59f75f87f8e0f58606c166f4dfd2e2f43f67fa5fd32222f5afb6f79fb,0x7fb8f7af91fb9f5bf6efd368f34fd369f92f36fba22060e2fd15efb8fd15ee00bf0e06f576f7af5c26bfc7c7fbb060c7c7fb906fd36ffd370fd371f04f93d5d5,0xe0fbcfbd0fd3752f48bfe066f44fa2d5f91f5bd5e16f48f7b6fd368026bffd377060c7c7fd3696e2f986c76e1226e2fd3126f92f98e266f7b6e20e1f4500f36,0xfd164e10fd378066fd37960f756e500606e600fd304fbafd166e006f586e0df6f9ff976fd330fc1fc1fd37af17fd0452fd2216f976f6f0f97e3fa32e109900fd,0x37bf940bbe022f79fd37dfbefd37ff4ff9720f55b4fd3060fd333f9720fd334f5ab7fd380fd37bfd335f792fd381b5b5fd382dff972fd383f17fd384f94fd336,0xfb6fd385fd386dff952b5b5f17fd3880f70fd389]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2:List (List Nat):=[[y6,y2,y7,yt,y0,y1,y4],[yr,y6,y2,y7,y0,y1,y4],[y6,y2,y7,yI,y0,y1,y4],[y6,y2,y7,y0,y1,y4,yc],[y6,y2,y7,y1,y4,yc],[ya,y6,y2,y7,y0,y1,y4],[ya,y6,y2,y7,y1,y4],[yO,y6,y2,y7,y0,y1,y4],[y6,y2,y7,y0,yi,y1,y4],[yx,y6,y2,y7,y0,y1,y4],[y6,yd,y0,y1g,y1,y4],[y6,y2,y4B,y0,y1,y4],[y6,yd,y0,y25,y1,y4],[y6,y2,yd,yI,y0,y1,yc],[y2t,y6,y2,yd,y0,y1,y4],[y6,yd,y0,y1,y4,yc,yh],[y6,y2,y1y,y0,y1,y4,yc],[y6,y2,y1y,y0,y1,y4],[ya,y6,y2,yd,y0,y1,yc],[y6,y2,yd,y0,yi,y1,yc],[yx,y6,y2,yd,y0,y1,yc],[ya,yn,y2,yd,y0,y1,y4],[y6,yn,y2,yd,y0,y1,y4],[yn,y2,yd,y0,y1,y4],[ya,y2i,y2,yd,y0,y1,y4],[ya,y6,yj,yd,y0,y1,y4],[y6,yj,yd,y0,y1,y4],[ya,y6,y2,yd,y0,yN,y4],[ya,y6,y2,yd,y0,yg,y4],[y6,y2,yd,y0,yg,y4],[ya,yO,y6,y2,yd,y0,y1],[y2U,y2,yd,y0,y1,y4],[y6,yA,yd,y0,y1,y4],[y6,y2,y4C,y0,y1,y4],[y6,y2,yd,y1q,y0,y4],[y6,yd,y0,y1,yQ,y4],[y18,y6,y2,y0,y1,y4],[y6,y2,yd,y0,y1,y2l,y4],[yu,y6,y2,yd,y0,y1,y4],[y45,yd,y5,y0,y9,y1,y4],[yy,yd,y5,y0,y1,y4,yh],[yo,yy,yd,y5,y0,y1,y4],[ya,yy,yd,y5,y0,y1,y8],[yU,yy,yd,y5,y0,y1,y4],[y2W,y2,yd,y5,y0,y1,y4],[yy,yj,yd,y5,y0,y1,y4],[yy,y2,y1R,y5,y0,y1,y4],[y2K,yd,y5,y0,y9,y1,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2:LN true stop_T 6 stop_d_6_2:=lSF (nl:=700) (nx:=stop_x_5) (dH stop_P 398 82 [0xf840fd38a2f6bb4f880f6c0f962f8cfb8b7fbf0fa8fc2f6efc2fc0fbff7cf50fd308fd314f8bdcfd38ffbefc2f7afc2fc2fd390f34fc2fc2fd380fd385fd391f,0xd392f5dfd394b7f7cfd395dffd3962f17fc30f6df25f91f7cfc4fd399f62f7ef99f25fd39cf25f2522fd39dfd39ef7cb5f85fd309fd37ff25f25fb9f5bf25f25,0xfd381fd389fd39fdffd3a02b5b5f17fd3a10fd32df630faefd3a22f36fd3a3fd3a4fd3a5fd3a6f5dfd30a0f8efbafd3940600fd38afd17ee2220e7f8ffd28500,0x220f170f170e06e0f96fd181e22e1f57fbffd3a7fd3a8262fd38ffd390fd3a9b806f48f7160fd3a9fd1b7b5b566f51fd30bfd316fa70fd3aa0fd1b7fd1b7fd34,0x6fd1b7f5cfd1b722fd3abfd3ac2f48f7cf64f75f5dfd3ad6f68f58fd3940fd3aed1fd3affd3b0fd3abfd36ffc4fd370fd399660e1f72d1d1fbbfd371d1d1f5ef,0xd395f5ee1fd3abfd3b1f5efd3b2c190f93f7efd3aefd3b22fd3b3fd3b4f48f9966fa1fd30d0022c7bff0bfd396fd39cf0be1fd3af9fd3b360fbcfd39dfd3b00f,0xd3b4fd1bb6fd3acfbdfd39efd3b5660e1f90fd1bbfd1bb0fd37500fc3dde10fd3b6fd3ac0fd3a7fd3b10fd3b70e06e10fd34b6e0fd39ffd286e206e00e3c76e0,0xfd3a0f27e20fd3b70e26e00e3fb16e02206e50fd34d6e006fd3a1fd19006e0fd3a2d3e30fd35d6e400fd3a4fd3b80600fd2f700fb56e2fd3786e00fd3ad0e0fd,0x35d2fd3a5fd3b92fd3ba0fd3bb2fd3a4200f65fd379fd3a6fd287fd3bc24024fd3bd2100101200b1cd]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3:List (List Nat):=[[y2K,yd,y5,y0,y1,y4,y8],[y5y,yd,y5,y0,y9,y1,y4],[yp,y7,y5,y0,y9,y1,y4],[yp,y7,y5,y9,y1,y4],[yp,yd,y5,yt,y0,y9,y4],[yp,yd,y5,y0,y15,y9,y4],[yp,yd,y5,y0,y1,y4,yh],[yo,yp,yd,y5,y0,y1,y4],[yp,yd,y5,y0,y9,yi,y4],[yp,y7,y5,y0,y1,y4,y8],[ya,yp,yd,y5,y0,y1,y8],[yp,yd,y5,y0,yi,y8],[yp,y2,y2F,y7,y5,y0,y4],[yp,y2,y7,y5,yt,y0,y4],[yp,y2,y7,y5,y1,y4,yc],[ya,yp,y2,y7,y5,y1,y4],[yp,y2,y7,y5,y0,yi,y4],[y5z,yp,y2,y5,y0,y4],[yp,y2,y1y,y5,y0,y1,y4],[yp,y2,yd,y5,y0,yi,yc],[yp,yj,yd,y5,y0,y1,y4],[y18,yp,y2,y5,y0,y4],[yu,yp,y2,yd,y5,y0,y4],[y30,y46,yd,y5,y0,y1,y4],[y30,yd,y5,y0,y9,y1,y4],[y3P,yd,y5,y0,y9,y1,y4],[y3P,yd,y5,y0,y1,y4],[y72,yd,y5,y0,y9,y1,y4],[y1T,yd,y5,y0,y1,y4,yh],[yo,y1T,yd,y5,y0,y1,y4],[y3,y7,ye,y0,y9,y1,y4],[y3,y7,y5,yt,y9,y1,y4],[yr,y3,y7,y5,y9,y1,y4],[y3,y7,y5,yI,y9,y1,y4],[y3,y7,y5,y9,y1,y4,yc],[ya,y3,y7,y5,y9,y1,y4],[yO,y3,y7,y5,y9,y1,y4],[y3,y7,y5,y0,y1,y4,yh],[yo,y3,y7,y5,y0,y1,y4],[y3,y2F,y7,y5,y9,y1,y4],[y3D,y3,y7,y5,y9,y1,y4],[y3,y2r,y7,y5,y9,y1,y4],[y3,y7,y5,y9,y1,y4,y1M],[y1N,y3,y7,y5,y9,y1,y4],[y2V,y3,y7,y5,y9,y1,y4],[y3,y7,ye,y9,y1,y4],[y3,y7,y5,y15,y9,y1,y4],[y24,y3,y7,y5,y9,y1,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3:LN true stop_T 6 stop_d_6_3:=lSF (nl:=700) (nx:=stop_x_5) (dH stop_P 238 111 [0x4b1f832fd3bef18fd288fd289fa0fd289fd2892e1fd3bff18e0fd3c0f18fc5fc6fd3c3f18f30fd3be05f31fd3c00f23fc50fd3c4f24fc6f32fd3c30fd3c5fd3,0xc6fd3c4f433fd3c7fc5fd3c802f44fd3c730500f450e06fd3c8fd164e10fd3c90fd3cafd3c48e0f4f0fd3bf3b4f840fd3be3f50fc5fd3cbfd3ccf85fd3c7f630,0xfd3c3fd3c8fd3cdfd3cefd3cb00330e3f5103f64fd3c4fd3cbfd3cffa1fd3cc0e1fd3cdfd3d000fd2f70e1fd3c58e0fd3c988fd3cf88fd3cd8f65fd3cafd3ceb,0x1b14b1e06b1b16cfe188fd28a2f83c2fd3d1f18f6bfd3befd3d1f6cf8cfd3d2fd3d3fa8fd3d4f7f2fd28bdafd28bf18fd3d5f6dfc72fd28bdafd28bfd3d72f18,0xfd3d8fd32df6efd3d9fd3d3fc72fd32ffd3d4f55fd3bfc2fd3dafd333fd334fd3dbfd3dcfd335fd3ddfd3d7c22fd28bdafd28bfd3def18fd3dffd336fc82fd28,0xbdafd28bfd3d72f18fd3e1f70fd3e2f0af09fa0f0af0af18f18c2c2fd3daf18dadafd3e3f18fd3e4fd3e5fd3e6f18fa9fd3c0fd3e3c2f8d]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4:List (List Nat):=[[y3,y7,y5,y1X,y9,y1,y4],[y3,y7,y5,y9,y1,y4,yh],[y3,y7,y5,y1,y4,yh],[yo,y3,y7,y5,y9,y1,y4],[yo,y3,y7,y5,y1,y4],[y2s,y3,y7,y5,y9,y1,y4],[y3,y7,y5,y9,yi,y1,y4],[yx,y3,y7,y5,y9,y1,y4],[y3,yv,y5,y0,y1,y4,yh],[yo,y3,yv,y5,y0,y1,y4],[y3,yd,ye,yt,y0,y9,y4],[y3,yd,ye,y0,y15,y9,y4],[y3,yd,ye,y0,y1,y4,yh],[yo,y3,yd,ye,y0,y1,y4],[y3,yd,ye,y0,y9,yi,y4],[y3,y4B,y5,y0,y9,y1,y4],[y3,yd,y5,yI,y0,y1,yh],[y3,y1y,y5,y0,y9,y1,y4],[yo,y3,yd,y5,y0,y1,yc],[y3,yd,y5,y0,y9,yg,y4],[ya,y3,yd,y5,y0,y1,yh],[y3,y4C,y5,y0,y9,y1,y4],[y3,yd,y5,y1q,y0,y9,y4],[yo,yO,y3,yd,y5,y0,y1],[y3,yd,y5,y0,y1X,y1,yh],[yo,y3,yd,y5,y0,y1,yh],[y5A,yd,y5,y0,y1,y4,yh],[y3,y1j,y5,y0,y1,y4,yh],[y3,yd,y5,y0,yi,y1,yh],[yx,y3,yd,y5,y0,y1,yh],[y3,yd,y5,y0,y9,yY,y4],[yo,y5u,yd,y5,y0,y1,y4],[yo,y3,yd,y4D,y0,y1,y4],[yo,y3,yd,y5,y0,y2T,y4],[yo,y3,yd,y5,y0,yY,y4],[y3,yd,y5,y0,y37,y9,y4],[y18,y3,y5,y0,y9,y1,y4],[y3,yd,y5,y0,y1,y1Y,y4],[y14,y3,yd,y5,y0,y1,y4],[y3,y2r,y7,y5,y0,y1,y8],[y1N,y3,y7,y5,y0,y1,y8],[y3,y7,y5,y0,y1,y4,y1O],[y4x,y3,y7,y5,y0,y1,y4],[y3,y7,ye,y0,y1,y4,y8],[y3,y7,y5,yI,y0,y1,y8],[y3,y7,y5,y1,y4,y8,yc],[ya,y3,y7,y5,y0,y1,y8],[ya,y3,y7,y5,y1,y4,y8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4:LN true stop_T 6 stop_d_6_4:=lSF (nl:=700) (nx:=stop_x_5) (dH stop_P 216 127 [0xfaafd3e7fd3e8fabfd3e9fd3e8fd3eab8fd28cf34fd28cfd28cfc5b8fd3dcfc8fd3ebfd3ecfd3e4fd28cfd3edfd3eefd3e7fd3ea2fd28bdafd28bf18fd3eff56,0xfd3eacffd3f022fd28dfd3f1fd3f2fd3f3fd3eafd3d7cffd28dfacfd28dfd28dfc6cffd3ddfd3e2fd3e5fd28d2fd28bfd3f4dafd28bfd3d7f18fd3f5fadfaefd,0x3c3fd3e6fd3f6fd3f7fd3edf8efd3eef35f7f20fd156090fb0f5ff30fd3d105f31fd3e30f23fd3e40fd3f806f24fd3e5f32fd3e60fd3f9fd3fafd3f8f8f2f57f,0xd3d3fd3fbfd34622f71fd3d4f90fd3d50fd3fcfd3fdfd3fd2f48fc7fb122fd34dfd3d80fd3fbf73f74fd3e8fd3fefb2fd3eafb3b8f75fd3c4fd3edfd3fffd3f8,0xf58fd3eef76fd3ef0fd400fd3fefd28e090f77fd3f00f77fd3f196fb4fd3f20fd3fef78fd3f3fd401fd35bfd3f5020fb5fd3c5fd3f9fd3fffd35dfd3f60e0f59,0xfd3c6fd3f7fd3faf5afd402fd3dcfd403fd4042fb6fc8f79fd405b8b82fb7fd406f433fd407fd3e4fd408fb8fd409fd3d3f7afd409b8fd40a2f91fc72b8fb90]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5:List (List Nat):=[[ya,y3,y7,y5,y1,y8],[y3,y7,y5,y1,y4,y8,yh],[yw,y3,y7,y5,y1,y4,y8],[yU,y3,y7,y5,y0,y1,y4],[y3,y7,y5,y0,yi,y1,y8],[yx,y3,y7,y5,y0,y1,y8],[ya,y3,yd,ye,y0,y1,y8],[y3,yd,ye,y0,yi,y8],[y3,y1y,y5,y0,y1,y4,y8],[y3,y1R,y5,y0,y1,y4,y8],[ya,y1Q,yd,y5,y0,y1,y8],[ya,y3,y1R,y5,y0,y1,y8],[ya,y3,yd,yM,y0,y1,y8],[ya,y3,yd,y5,y0,yN,y8],[ya,y3,yd,y5,y0,yg,y8],[y3,yd,y5,y0,yg,y8],[ya,yU,y3,yd,y5,y0,y1],[y18,y3,y5,y0,y1,y8],[yu,y3,yd,y5,y0,y1,y8],[ya,y3,y2,y4N,y0,y1,yc],[ya,y3,y2,y73,y0,y1,y4],[y3,y2,y73,y0,y1,y4],[y3,yv,y5,y0,y1,y4,y1M],[y1N,y3,yv,y5,y0,y1,y4],[y1u,y3,y7,y5,y0,y1,y4],[y3,y7,yv,y5,y1,y4,yc],[ya,y3,y7,yv,y5,y1,y4],[y3,y2,y2F,y7,ye,y0,y4],[y3,y2,y2r,y5,y0,y1,y1M],[y3,y2,y2r,y7,y5,y1,yc],[ya,y3,y2,y7,y5,y1,y1M],[y3,y2,ye,y0,y1,y4,y1M],[y3,y2,y5,y0,yi,y1,y1M],[y3,y2,y7,y5,y38,y1,y4],[y3,y2,y7,y5,y0,y2E,y4],[y1N,y2V,y3,y2,y5,y0,y1],[y1N,y3,y2,y7,y5,y1,yc],[y1N,y3,y2,ye,y0,y1,y4],[y3,y4y,y7,y5,y0,y1,y4],[y3,y2,y4u,y7,y5,y0,y4],[ya,y2V,y3,y2,y7,y5,y1],[y3,y2,y7,ye,yt,y0,y4],[y3,y2,y7,ye,y1,y4,yc],[ya,y3,y2,y7,ye,y1,y4],[y3,y2,y7,ye,y0,yi,y4],[y3,y7,y5,y0,y1g,y1,y4],[y3,y7,y5,y0,y25,y1,y4],[y3,y2,y7,y5,yI,y1,yc]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5:LN true stop_T 6 stop_d_6_5:=lSF (nl:=700) (nx:=stop_x_5) (dH stop_P 266 8 [0xd5fd40bd50fd28ffd40cfd40dfd40efc7f5fd5fd28ff5bfd28ffd28ffd3c7d54fd405fd4064fd407fd28ffd368fd40f0fd410b8fd369b8b82f92f36fd3c8fd41,0x13fd408fd412fd3edfba3fd3ee05f446fd4076e000f450e0fd2900e080066fd408fd290e10fd4130e2fd414fd3f88e0f5c80fd12af93fd40b030f00f93fd40cb,0x305fbcfd40d3faf0faffd2920fd3fdc4fbdfd40efd415c4c400fd3750e0faf0e080fd292fd40afafe10fd4160e1fd3fdfd417fd3fbfd417f7b44fd411fd41808,0xe000fd3780e0fd164fd1640fd3c90e0400fd4130080fd3ff4e0fd41105fd3790fd3cafd412fd4140e0b30e1f5e00fd37b20fd168090f9402fd37dfd419fbefd4,0x19b8e0fd37ffd405f4f0fd3da3b4fd41afd380fd3dcfd41bfd381fd405fd41c03fd41cfd383fd41dfd40332fd3840fd3dffd40410fd41efd41a0fd41e2fd385f,0xc8506030f95b8fd41ffd3880fd3e1fd41bfd41ffd389f840fd3d103f50fd3e4fd420fd4213f85fd407f630fd3e6fd4080fd422fd41c0fd423fd420fd38a2f962,0xfbffd3d3]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6:List (List Nat):=[[y3H,y3,y2,y5,y0,y1,y4],[ya,y3,y2,y7,y5,y1,yc],[y3,y7,y5,y1,y4,yc,yh],[y3H,y3,y2,y7,y5,y1,y4],[y3H,y3,y2,y5,y1,y4,yc],[y3,y2,y7,y5,yi,y1,yc],[yx,y3,y2,y7,y5,y1,yc],[y3,yj,y7,y5,y0,y1,y4],[y3,y2,y7,y5,y0,yg,y4],[ya,y1Q,y2,y7,y5,y1,y4],[ya,y3,yj,y7,y5,y1,y4],[y3,yj,y7,y5,y1,y4],[ya,y3,y2,y7,yM,y1,y4],[ya,y3,y2,y7,y5,yN,y4],[ya,y3,y2,y7,y5,yg,y4],[y3,yA,y7,y5,y0,y1,y4],[y3,y2,y7,y5,y1q,y0,y4],[y3,y7,y5,y0,y1,yQ,y4],[y3,y2,y5,y0,y1,y6F,y4],[y2C,y3,y2,y5,y0,y1,y4],[y3,y2,y7,y5,y1,y2l,y4],[yu,y3,y2,y7,y5,y1,y4],[y3,y2,ye,y0,y1,y4,y5B],[ya,y2m,y3,y2,ye,y1,y4],[y2m,y3,y2,ye,y0,yi,y4],[y3,y2,y5,y0,y1,y6H,y4],[y2m,y3,y5,y0,y1,yQ,y4],[yu,y2m,y3,y2,y5,y1,y4],[y3,y2,y5,y0,y1,y74],[y4O,y3,y2,ye,y0,y4],[y4O,y3,y2,y75,y0,y4],[y3,y2,y2y,y5,y0,y74],[ya,y3,y2,y2y,y5,y0,yc],[ya,y3,y2,y76,y5,y0,y4],[y3,y2,y76,y5,y0,y4],[y3,y2,ye,y38,y0,y1,y4],[y3t,y3,y2,ye,y0,y1,yc],[y3t,y3,yA,y5,y0,y1],[y5z,y3,y2,ye,y0,y4],[y3,y2,y1y,ye,y0,y1,y4],[y3,y2,yd,ye,y0,yi,yc],[y3,yj,yd,ye,y0,y1,y4],[y3,y2,y1R,ye,y0,y1,y4],[y18,y3,y2,ye,y0,y4],[yu,y3,y2,yd,ye,y0,y4],[y1b,y3,y2,yd,y5,y0,y1],[y26,yd,y5,y0,y1,y4,yh],[y3,y1y,y5,y0,y1,y4,yh]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6:LN true stop_T 6 stop_d_6_6:=lSF (nl:=700) (nx:=stop_x_5) (dH stop_P 229 107 [0x60301fc0fd424f7cfc7fd390fd425fc7fd3d4fd4262fd391fd392f5dfd3cbfd3edfd420fd394fd3eefd3962fc30fd3d5fd40a10fd424fd427f7efd40bf0bfd,0x427fd293fd428fd429fd42af99fc7f0bfd293fd39cfd293fd293fd3ccf0b22b8f5ffd421fd293fd4280f7efd40cfd4290fd39dfd40dfd42a0fd424fd39efd40e,0xfd3a00b801fd3a10fd3d8fd3a20fd3f6fd3a302060e0fd3a4fd3cdfd411fd422fd3a5fd3f6fd42b0fd3a6fd3cefd412fd42306035fd42c0fd42db2fd42c0605f,0xd42d0e1b40e3b4b40e1b40e1b4b40e2b40e2b40b4e00e0fd2940e1b4e003ba0ba1e20e1100b2b2003e10e0b200f51003f64fd3f806fd420b20fd42efa10fd421,0x6038e00e0fd422fd42f0e3fd2f70e0d90e1fd3f98e0fd41388fd42e8fd422fd4308f650fd41406fd423fd42dfd3a706032fd3a9b82]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7:List (List Nat):=[[y3,y1y,y1j,y5,y0,y1,y4],[y3,y2,y1R,y5,y0,y1,yc],[y3,y2,yd,y5,y0,yg,yc],[y18,y3,y2,y5,y0,y1,yc],[y1Q,yj,yd,y5,y0,y1,y4],[y3,yj,yd,yM,y0,y1,y4],[y3,yj,yd,y5,y0,yN,y4],[y3,yj,yd,y5,y0,yg,y4],[y5C,yj,yd,y5,y0,y1,y4],[y3,y47,yj,y5,y0,y1,y4],[y3,y2,y1R,yM,y0,y1,y4],[y3,y2,y1R,y5,y0,yN,y4],[y3,y2,y1R,y5,y0,yg,y4],[y3,y2,y9O,y1R,y0,y1,y4],[y3,y2,y9P,y1R,y5,y0,y4],[y9Q,y3,y2,y1R,y5,y0,y4],[yO,y3,y2,y1R,y5,y0,y1],[ya,y6J,y3,y2,y0,y1,y4],[ya,y3,y2,y6K,y5,y0,y4],[ya,y1i,y3,y2,y5,y0,y4],[y1i,y3,y2,y5,y0,y4],[ya,y3,yA,yd,y5,y0,y1],[y3,y2,y5,y2D,y0,y1,y4],[y3,y2,y6G,y5,y0,y1,y4],[y3,y2j,yd,y5,y0,y1,y4],[y3,y2,y6I,y5,y0,y1,y4],[yk,y2,y3b,y0,y1,y4],[y6,y2,y3b,y0,y1,y4,yc],[ya,y6,y2,y3b,y0,y1,y4],[y6,y2,y77,y0,y1,y4,yc],[ya,y1s,y6,y2,y0,y1,yc],[ya,y1s,yn,y2,y0,y1,y4],[y1s,yn,y2,y0,y1,y4],[yD,y3,y1L,yR,y0,y1,y4],[yD,y3,y2,y0,y1F,y1,y4],[yD,y3,yR,y0,y9,y1,y4],[yD,y3,yR,y0,y1,y4,y8],[y4P,yD,y3,y2,y0,y1,y4],[yD,y3,y2,y0,y1,y4,y3O],[y5D,yD,y3,y2,y0,y1,y4],[yf,yk,y2,yR,y0,y1,y4],[yk,y3,yR,y0,y9,y1,y4],[yk,y3,y2,y0,y1F,y1,y4],[y2u,yk,y3,y2,y0,y1,y4],[y2h,y3,y2,yR,y0,y1,y4],[yf,yL,y2,yR,y0,y1,y4],[yL,y3,yR,y0,y9,y1,y4],[yL,y3,yR,y0,y1,y8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7:LN true stop_T 6 stop_d_6_7:=lSF (nl:=700) (nx:=stop_x_5) (dH stop_P 212 8 [0xfd3aa0fd3acfd3fd0f4afd42410fd431fd3adfd3cffd3fffd42efd3b20fd427fd3b20fd432fd428fd3b30fd429fd433fd3b40fd3fdfd42afd434060606030603,0x60990fd295fd29596fd435066fc90fd432fd26d90b49fd4335006933dd0fd434fd296fd2970fd431fd3b5fd415fd2960fd2970e0fd3b600fd3fcfd296fd2960f,0xd41600fd43101fd4350fd3b70603fd3b8fd3d03fd418fd42f31fd3b90fd3bb0fd42b060fd4300e1d0d0c2e209090e1fd4360900fd4370e0b30fd4370d10fd436,0xd1d1fd4370b12b1b10c1b1060b1fd19b60fd4380fd4390fd43ab4b4909c609e0b406b4b4020e0fd43bfd43c2fd43dfd43efd43f220fd43b0e06e00fd43d0e1,0xfd43f6e0]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8:List (List Nat):=[[yL,y3,y2,y0,y1F,y1,y4],[y4P,yL,y3,y2,y0,y1,y4],[yL,y3,y2,yR,y0,y1,yc],[y6,yC,yR,y0,y1,y4],[y6,y2,yR,y78,y0,y1,y4],[y6,y2,y78,y0,y1,y4],[yf,y6,yR,y0,y9,y1,y4],[yf,y6,yR,y0,y1,y4,y8],[yf,y6,y2,y41,y0,y1,y4],[yf,y6,y2,y0,y1F,y1,y4],[y4P,yf,y6,y2,y0,y1,y4],[y2u,yf,y6,y2,y0,y1,y4],[yf,y6,y2,y0,y1,y4,y3O],[y5D,yf,y6,y2,y0,y1,y4],[y1P,y3,yR,y0,y9,y1,y4],[yT,y6,yR,y0,y9,y1,y4],[y6,y3,y41,y0,y9,y1,y4],[y2u,y6,y3,y0,y9,y1,y4],[y6,y3,yR,y0,y1,y4,yh],[yo,y6,y3,yR,y0,y1,y4],[y6,y3,y41,y0,y1,y4,y8],[y2u,y6,y3,y0,y1,y4,y8],[ya,y6,y3,yR,y0,y1,y8],[yU,y6,y3,yR,y0,y1,y4],[y6,y3,y2,y0,y1,y4,y9R],[y1P,y3,y2,yR,y0,y1,y4],[y1P,y3,y2,y0,y1F,y1,y4],[yT,y6,y2,y0,y1F,y1,y4],[y1S,y6,y3,y0,y1F,y1,y4],[y6,y3,y2,y0,y3E,y1F,y4],[y9S,y6,y3,y2,y0,y1F,y4],[y6,y3,y2,y0,y1,y4,y9T],[y9U,y6,y3,y2,y0,y1,y4],[y6,y3,y2,y0,y1,y4,y9V],[y3,y20,y2,yR,y0,y1,y4],[y2u,y3,y20,y2,y0,y1,y4],[y2u,y6,y3,y1L,y0,y1,y4],[y6,y3,y2,y0,y1,y4,y9W],[y9X,y6,y3,y2,y0,y1,y4],[y6,y3,y2,y6L,y0,y1,y4],[y5v,y6,y3,y2,y0,y1,y4],[y6,y3,y2,y0,y9Y,y1,y4],[y6,y3,y2,y9Z,y0,y1,y4],[y2t,y3,y2,yR,y0,y1,y4],[ya0,y6,y3,y2,y0,y1,y4],[yn,y3,y2,yR,y0,y1,y4],[y6,y3,yj,yR,y0,y1,y4],[y6,y3,y2,y5w,y0,y1,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8:LN true stop_T 6 stop_d_6_8:=lSF (nl:=700) (nx:=stop_x_5) (dH stop_P 136 31 [0xfd44060fd44100fd43f2e1b1fd298b1fd43ab1fd43cb12fd442fd4432aa22b1fd0dce22c902fd43d0fd442020609b1220fd443fd444fd44509fd44622b120b12,0xfd288fd44720fd43fc70e09bfbf20fd44802bf00926e0b1e0fd449b1fd44ab4b4fd4490fd44a606b40206fd4400066ae1fd299fd29902fca60fd444660fd438f,0xd44500220662200220fd29afd448bf0]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9:List (List Nat):=[[y1S,yD,y3,y2,y0,y1,y4],[yD,y3,y2,y0,y1n,yJ,y4],[yD,y3,y2,y0,y1n,y4],[y3a,yD,y3,y2,y0,yJ,y4],[yD,y3,y2,y0,y1,y4,y2k],[y23,yD,y3,y2,y0,y1,y4],[yf,yk,y2,y0,yJ,y1,y4],[y1S,yk,y3,y2,y0,y1,y4],[y2h,y3,y2,y0,yJ,y1,y4],[yn,y3,y2,y0,yJ,y1,y4],[yn,y3,y2,y0,y1,y4],[yf,yL,y2,y0,yJ,y1,y4],[y1S,yL,y3,y2,y0,y1,y4],[yL,y3,y2,y0,yJ,y1,y8],[yL,y3,y2,y0,yJ,y1,yc],[y23,yL,y3,y2,y0,yJ,y1],[y6,y2,yC,y0,yJ,y1,y4],[y1S,yf,y6,y2,y0,y1,y4],[yf,y6,y2,y0,y1n,yJ,y4],[yf,y6,y2,y0,y1n,y4],[y3a,yf,y6,y2,y0,yJ,y4],[yf,y6,y2,y0,y1,y4,y2k],[y23,yf,y6,y2,y0,y1,y4],[y1P,y3,y2,y0,yJ,y1,y4],[y1S,y6,y3,y0,y9,y1,y4],[y6,y3,y2,y0,y1n,y9,y4],[yb,y6,y3,y2,y0,y1n,y4],[y6,y3,y2,y0,y1n,y1F,y4],[y3a,y6,y3,y2,y0,y1F,y4],[y1S,y6,y3,y2,y0,y1n,y4],[y3a,y1S,y6,y3,y2,y0,y4],[yP,y1S,y6,y2,y0,y1,y4],[y6,y3,y2,y0,y1,y4,ya1],[ya2,y6,y3,y2,y0,y1,y4],[y1S,y6,y3,y0,y1,y4,y8],[y5E,y3,y2,y0,yJ,y1,y4],[y23,y6,y3,y2,y0,y1,y8],[y2t,y3,y2,y0,yJ,y1,y4],[y23,y6,y3,y2,y0,y1,yc],[y3a,yf,y6,y2,y0,y4],[y23,y6,y3,y2,y0,y1,y2k],[y2t,y3,y2,y0,y1,y4,y2k],[yX,y6,y2,y0,y1,y4,y2k],[ya3,y6,y3,y2,y0,y1,y4],[y23,yn,y3,y2,y0,y1,y4],[y6,y3,y2,ya4,y0,y1,y4],[yk,y3,y2,y1L,y0,y1,y4],[yT,y6,y2,y1L,y0,y1,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9:LN true stop_T 6 stop_d_6_9:=lSF (nl:=700) (nx:=stop_x_5) (dH stop_P 138 60 [0xa0e0fd29be20e3f060e2fd29bfd29b0990e5900b40e4fcb0b3e2f1db3b3fcbfd44db3f4bb3b3fcb00fd44ffd44df4c0fd44f0f4b0e12fd45020fd451c2c20fd,0x45000fd29b9fd29bfd29bfd451fd277fd27700fd29b0e69fcb9b1b1fd452220fd452f2c0fd2770fd277fd4520fd2776cd0b40fd2770b40fd450fd45300206fca,0x20fd44ffca00fd44d2f6120e0f4b099b49c2e00e4b3b32f0fb4b40fd2780]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10:List (List Nat):=[[yb,y6,y3,y1L,y0,y1,y4],[y6,y3,y2,y0,y1,y4,y5j],[y5k,y6,y3,y2,y0,y1,y4],[yD,y3,y20,y2,y0,y1,y4],[y2g,y6,y3,y2,y0,y1,y2H],[yD,y3,y2,y0,y1,y2H,yV],[yX,y6,y2,y0,y1,y4,y2H],[ya5,y6,y3,y2,y0,y1,y4],[ya,y6,y3,y2,y0,y1,y2H],[yD,yn,y3,y2,y0,y1,y4],[y2g,yn,y3,y2,y0,y1,y4],[y6,y3,y2,y5l,y0,y1,y4],[y2g,y6,y3,y2,y0,y1,y8],[y2g,y6,y3,y2,y0,y1,yc],[yD,y3,y2,y0,y1,yV,y8],[yD,y3,y2,y0,y1,yV,yc],[yD,y3,y2,y0,yW,y4],[yq,y2,yC,y0,y1,y4],[yf,yq,y2,y0,y9,y1,y4],[yb,yf,yq,y2,y0,y1,y4],[yf,yq,y2,y0,y1,y4,y8],[yf,yq,y2,yt,y0,y4],[yf,yq,y2,y0,y1,y4,yc],[ya,yf,yq,y2,y0,y1,y4],[yf,yq,y2,y0,yi,y4],[yT,yq,y2,y0,y9,y1,y4],[yb,yq,y3,y0,y9,y1,y4],[yq,y3,y2,yt,y0,y9,y4],[yq,y3,y2,y0,y15,y9,y4],[yq,y3,y2,y0,y1,y4,yh],[yo,yq,y3,y2,y0,y1,y4],[yq,y3,y2,y0,y9,yi,y4],[yP,yb,yq,y2,y0,y1,y4],[yq,y3,y2,y0,y1,y4,yl],[yw,yq,y3,y2,y0,y1,y4],[yb,yq,y3,y0,y1,y4,y8],[yb,yq,y3,y2,yt,y0,y4],[yb,yq,y3,y2,y0,yi,y4],[ya,yq,y3,y2,y0,y1,y8],[yq,y3,y2,y0,yi,y8],[yX,yq,y2,y0,y1,y4,yc],[ym,yq,y3,y2,y0,y1,y4],[ya,yq,y3,y2,y0,y1,yc],[yq,y3,y2,y0,yi,yc],[ya,y2B,y3,y2,y0,y1,y4],[y2B,y3,y2,y0,y1,y4],[yq,y3,y2,yj,y0,y1,y4],[yu,yq,y3,y2,y0,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10:LN true stop_T 6 stop_d_6_10:=lSF (nl:=700) (nx:=stop_x_5) (dH stop_P 274 35 [0xfd278fd278f1502fd440260f0800afcc0e0fd455002fcc0e0fd29cfcc0e0b30fccf21fd44d02f04f4b00f220fd45600fd45700fd29dfd29d0e2fd45500f420e2,0xfd29d0e1fd4560fd4570e0b1e2d0b1b1abac2fd458c20fd459c2fd45ac2f0afd45b09aafd458fd15dfd45c09f7d0fd459f7df7d0e790e0fd45d09fd45e990d90,0xfd45ad9d90e0d9d90e5fd45c00fd45ffd45d0e0f0a0fd460b4f0af0af300f7d6f310fd4606f230bafd46106fd462060f24f320d90fd463fd46100fd458fd464f,0xd4650bafd46606fd467060fd15d0fd4680f7d0d9fd4660fd468fd46906f44660e46f45660fd45c006fd4686e2fd46afd4616e00fd46b0b3b3bafd46cfd46d0e7,0xf6400fd45d0e0fd46b00fd461fd46c0fd46e0e0fd46f0b30fd46d0e0b300fd4700fd2f500fd45efd46900b3fd46db3e0fa1fd471b3fd472b3e0fd473b3e0fd46,0xeb3e8f65b3e2fd45ffd46ab3b3fd46eb3b3]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_11:List (List Nat):=[[yk,y6,y2,yC,y0,y1,y4],[y1P,yk,y3,y2,y0,y1,y4],[yk,y3,y20,y2,y0,y1,y4],[yk,y2,yv,y0,y1,y4],[yk,yv,y0,y1,y4],[yk,yy,y2,y0,y9,y1,y4],[yb,yk,yy,y2,y0,y1,y4],[yk,y2,yC,y0,y1,y4],[yf,yk,y2,y0,y9,y1,y4],[yb,yf,yk,y2,y0,y1,y4],[y1H,yf,yk,y2,y0,y4],[yf,yk,y2,y0,y1,y4,y8],[yr,yf,yk,y2,y0,y4],[yf,yk,y2,y0,y1,y4,yc],[ya,yf,yk,y2,y0,y1,y4],[yx,yf,yk,y2,y0,y4],[yk,y1T,y2,y0,y9,y1,y4],[yT,yk,y2,y0,y9,y1,y4],[yb,yk,y3,y0,y9,y1,y4],[yr,yk,y3,y2,y0,y9,y4],[y24,yk,y3,y2,y0,y9,y4],[yk,y3,y2,y0,y1,y4,yh],[yo,yk,y3,y2,y0,y1,y4],[yx,yk,y3,y2,y0,y9,y4],[y1U,yb,yk,y2,y0,y1,y4],[yP,yb,yk,y2,y0,y1,y4],[yb,yk,y3,y2,y1c,y0,y4],[yk,y3,y2,y0,y1,y4,yl],[yw,yk,y3,y2,y0,y1,y4],[yb,yk,y3,y0,y1,y4,y8],[yr,yb,yk,y3,y2,y0,y4],[yx,yb,yk,y3,y2,y0,y4],[ya,yk,y3,y2,y0,y1,y8],[yx,yk,y3,y2,y0,y8],[yk,y3,y2,y1a,y0,y4],[yX,yk,y2,y0,y1,y4,yc],[ym,yk,y3,y2,y0,y1,y4],[ya,yk,y3,y2,y0,y1,yc],[yx,yk,y3,y2,y0,yc],[yk,y3,y2,yj,y0,y1,y4],[y6,y2,yC,y0,y1,y4,yV],[yf,y6,y2,y0,y1,yV,y8],[yf,y6,y2,y0,y1,yV,yc],[y2g,yf,y6,y2,y0,y1,y4],[yf,y6,y2,y0,yW,y4],[y1P,y3,y2,y0,y1,y4,yV],[y6,y3,y2,y0,y1,yV,yh],[ya6,y6,y3,y2,y0,y1,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11:LN true stop_T 6 stop_d_6_11:=lSF (nl:=700) (nx:=stop_x_5) (dH stop_P 309 112 [0xfd43ac2b16b4b4066b40e6fd1abf10fd1abfd474fd1abfd1ab0990e4d0d09090ef00fa3f10fd1abfd1ac009e00e49e00e8f10c2fd1ab900b490fd474b1b1b4b4,0xc2fd475c2e00c2e0fd476c2fd477fd1acfd47890b4090fd475c2e0009c20e0c2e00e0fd27cb3fd479b3009e1fd47a00900fd476fd27dfd27d0e1fd47b909090b,0x30e0b30b30e0fd477fd27efd27e0fd27efd27e00fd4790fd47b0f10b490fd1ac0b4fd47cfd1acfd1acfd47d60f330fd27dfd47d66f660fd47cf460b4fd47eb40,0x9060f1660f870fd27efd47e0b4fd474c2900fd475fd47ffd480b4fd4810fd48160b4fd482b409060fd27c66fd48360fd27d600fd27efd4820fd483006fa2b3e7,0x6fd304660fd4796fd48366fd47e60e1fd1adfd1ad0fd29e0e0fd47a00fd47dfd1ad00690e0fd484b300b4b40fd4850e8f6800fd47b0fd484fd47efd48500fd30,0xd60fd486c2fd27ffd48700fd4880fcb90fd2800fd486fd280fd2800e0fd280fd2800fd29d0e3fd4870fd4880e1fd489f890fd48a0fd44060]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_12:List (List Nat):=[[y6,y3,y2,y0,y9,yW,y4],[y6,y3,y2,y0,y1,yl,yV],[y6,y3,y2,y0,y1,y4,ya7],[yb,y6,y3,y0,y1,yV,y8],[yb,y6,y3,y2,y0,yW,y4],[yU,y6,y3,y2,y0,y1,yV],[y6,y3,y2,y0,yW,y8],[y2t,y3,y2,y0,y1,yV,yc],[yX,y6,y2,y0,y1,yV,yc],[ym,y6,y3,y2,y0,y1,yV],[y6,y3,y2,y0,yW,yc],[yf,y6,y2,y3Z,y0,y1,y4],[yb,y6,y3,y3Z,y0,y1,y4],[y6,y3,y2,y0,y5m,y1,y4],[ya8,y6,y3,y2,y0,y1,y4],[yf,y6,y2,y0,y40,y1,y4],[yX,y6,y2,y0,y40,y1,y4],[ya9,y6,y3,y2,y0,y1,y4],[y2h,yn,y3,y2,y0,y1,y4],[y6,y3,y2,y5n,y0,y1,y4],[y2h,y6,y3,y2,y0,y1,yc],[yf,y2h,y6,y2,y0,y1,y4],[y2h,y6,y3,y2,y0,y1,y8],[yL,y6,y2,yC,y0,y1,y4],[yf,yL,y6,y2,y0,y1,y8],[yf,yL,y6,y2,y0,y1,yc],[y4t,y6,y3,y2,y0,y1,y4],[yL,y6,y3,y2,y0,y1,yh],[yaa,y6,y3,y2,y0,y1,y4],[yL,y3,y20,y2,y0,y1,y4],[yL,y6,y3,y2,y0,y1,yl],[yb,yL,y6,y3,y0,y1,y8],[y6,yab,y3,y2,y0,y1,yc],[yL,y3,y2,y0,y1,yc,y2k],[yX,yL,y6,y2,y0,y1,yc],[ym,yL,y6,y3,y2,y0,y1],[yb,y6,yv,y0,y1,y4],[y6,yv,y0,y1,y4,y8],[y6,y2,yv,y0,y1,y4,y1O],[y1u,y6,y2,yv,y0,y1,y4],[y6,y2,yv,y0,y1,y4,yc],[ya,y6,y2,yv,y0,y1,y4],[y6,yv,y0,y1,y4,y1O],[y1u,y6,yv,y0,y1,y4],[y6,yv,y0,y1,y4,yc],[ya,y6,yv,y0,y1,y4],[yb,y6,yy,y0,y9,y1,y4],[y6,yy,y2,y0,y1,y4,yh]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_12:LN true stop_T 6 stop_d_6_12:=lSF (nl:=700) (nx:=stop_x_5) (dH stop_P 282 91 [0xfd489fa40fd280fd48a00fd48b00206fd27f0fd48c0fd280fd48b0fd48c0e09fd312fd48d0e2fd4560e060fd1aff53fd1affd1af0fd48700fd1affd48c0e1fd,0x48afd48d0e0fd48e0fd48f00fd4900e0fd4570e0fd48ef8a00fd4880e0fd48f00fd48afd4900e1fd281fd2810fa602fca60e22b30f4b0fd31cf4b00fcb900fd4,0x4d06fd43bfd31dfd43cfd282fd43d0fd440600fd43efd31ffd43ff54002fca0fd4910fd491fd2820f4b0f4b0e4ae1b12e109900fd492fd4930afd474c9c90e7d,0x2d20fd4940e2fd495fd496f35fd493fd4970e420fd4980e290fd4940fc2fc2f35fc2fd499fc2fc2fd49afd49b02fd49cfd493290f25fd4950b70e7f79b80e1fd,0x49d0e1fd49ebbf35bbfd4970e4fd49d0fd49f0fd4a00e3f94c9c9fd4a10b3e10e0fd49d0e2fd37dcf0e0fd49d00fd4a20e6fbefc20fd4a2c9f35c9fd4a300fd4,0xa40e7fd4a40fd4a50fd4a60e1f94bbbbfd4a70e0b3e10e0fd4a40e0fd37ff25fd49e00fd4a4002e1f35fd4a8fc2]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_13:List (List Nat):=[[yo,y6,yy,y2,y0,y1,y4],[y6,yy,y2,y0,y1,y4,yl],[yw,y6,yy,y2,y0,y1,y4],[yb,y6,yy,y0,y1,y4,y8],[ya,y6,yy,y2,y0,y1,y8],[y6,yy,y2,y2Y,y0,y1,y4],[yU,y6,yy,y2,y0,y1,y4],[y2W,y6,y2,y0,y1,y4,yc],[y2W,y6,y2,y0,y1,y4],[ym,y6,yy,y2,y0,y1,y4],[ya,y6,yy,y2,y0,y1,yc],[ya,yn,yy,y2,y0,y1,y4],[yn,yy,y2,y0,y1,y4],[y6,yy,y2,yj,y0,y1,y4],[yb,y6,yC,y0,y1,y4],[y6,y2,yC,yt,y0,y1,y4],[yr,y6,y2,yC,y0,y1,y4],[y6,y2,yC,yI,y0,y1,y4],[y6,y2,yC,y0,y1,y4,yc],[ya,y6,y2,yC,y0,y1,y4],[yO,y6,y2,yC,y0,y1,y4],[y6,y2,yC,y0,yi,y1,y4],[yx,y6,y2,yC,y0,y1,y4],[y6,y2,y3q,y0,y9,y1,y4],[yf,y1P,y6,y2,y0,y1,y4],[yb,yf,y6,y0,y9,y1,y4],[yf,y6,y2,y0,y1,y4,yh],[yo,yf,y6,y2,y0,y1,y4],[yf,y6,y20,y2,y0,y1,y4],[yf,y6,y2,y0,y1,y4,yl],[yw,yf,y6,y2,y0,y1,y4],[yb,y6,y2,y3q,y0,y1,y4],[yb,yf,y6,y0,y1,y4,y8],[y6,y2,y3q,y0,y1,y4,y8],[yf,y5E,y6,y2,y0,y1,y4],[yf,y6,y2,yI,y0,y1,y8],[ya,yf,y6,y2,y0,y1,y8],[yf,y6,y2,y2Y,y0,y1,y4],[yU,yf,y6,y2,y0,y1,y4],[yf,y6,y2,y0,yi,y1,y8],[yx,yf,y6,y2,y0,y1,y8],[yf,y6,y2,y0,y2v,y1,y4],[yf,y6,y31,y2,y0,y1,y4],[ya,y1v,yf,y6,y2,y0,y1],[yf,y6,y2,y0,y1g,y1,y4],[yf,y6,y2,y1a,y0,y1,y4],[yf,y6,y2,y0,y25,y1,y4],[yf,y6,y2,yI,y0,y1,yc]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_13:LN true stop_T 6 stop_d_6_13:=lSF (nl:=700) (nx:=stop_x_5) (dH stop_P 173 108 [0xfd4a9090fb0f25fd492f25fd4aafd4ab090fd49320fcdfd4ad02fd495f25fd496fd4ae0fd4af0902fd497fcd2fd4b0fd4b10e0fd4b2fd49a0e4fd4b00e0fd49a,0xfd499fc2fd4b300fd4a4fd4b00b30fd4b3fd4a50e0fd49bfd4a60e0f5e00fd4ad0fd4b30fd49cf25f25fd4b4fd4432e1fd458fd47522fd459fd4b5299fd4762,0xfd4b620fd4b7b1c2fd4b8fd4b9b1fd4ba2fd4b22c2fd4bbfd45afd4bcc2fd4bdc2fd4770fd4befd4bf066fd4be22c9b8fd4affd4c0090cfcf0fd4b420fd4c109,0x6620fd4c2fd15efd4c3fd4c42d5fd4a8fd4c500902f98fd164fd45c2b3b3fd166fd4790e1fd4c60fd17efd4b592fd47afd1810fd4c7]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_14:List (List Nat):=[[y6,y2,y3q,y0,y1,y4,yc],[yf,y2t,y6,y2,y0,y1,y4],[ym,yf,y6,y2,y0,y1,y4],[ya,yf,y6,y2,y0,y1,yc],[yf,y6,y2,y0,yi,y1,yc],[yx,yf,y6,y2,y0,y1,yc],[ya,yf,yn,y2,y0,y1,y4],[yf,y6,yn,y2,y0,y1,y4],[yf,yn,y2,y0,y1,y4],[ya,yf,y2i,y2,y0,y1,y4],[yf,y6,y2,yj,y0,y1,y4],[ya,yf,y6,y2,y0,yN,y4],[ya,yf,y6,y2,y0,yg,y4],[yf,y6,y2,y0,yg,y4],[ya,y6,y2,y3q,y0,y1,y4],[ya,yO,yf,y6,y2,y0,y1],[yf,y2U,y2,y0,y1,y4],[yf,y6,y2,yA,y0,y1,y4],[yf,y6,yA,y0,y1,y4],[yf,y6,y2,y1q,y0,y4],[y6,y2,y0,y1,y79,y4],[yf,y6,y2,y0,y1,yQ,y4],[yf,y6,y0,y1,yQ,y4],[yf,y6,y2,y0,y1,y2l,y4],[yu,yf,y6,y2,y0,y1,y4],[y6,y3,y2,y0,y9,y3E,y4],[y6,y3,y2,y0,y1,y4,yac],[yb,y6,y1T,y0,y9,y1,y4],[y6,y1T,y2,y0,y1,y4,yh],[yo,y6,y1T,y2,y0,y1,y4],[y6,y2,yad,y0,y9,y1,y4],[yb,yT,y6,y0,y9,y1,y4],[yT,y6,y2,y0,y15,y1,y4],[y24,yT,y6,y2,y0,y1,y4],[yT,y6,y2,y0,y1X,y1,y4],[yT,y6,y2,y0,y1,y4,yh],[yo,yT,y6,y2,y0,y1,y4],[y2s,yT,y6,y2,y0,y1,y4],[y6,y3,y20,y0,y9,y1,y4],[y1U,yb,y6,y0,y9,y1,y4],[yP,yb,y6,y0,y9,y1,y4],[yb,y6,y3,y0,y1,y4,yh],[yo,yb,y6,y3,y0,y1,y4],[y6,y3,y1a,y0,y9,y1,y4],[y5o,y6,y3,y2,y0,y1,y4],[y6,y3,y2,yI,y0,y1,yh],[ym,y6,y3,y0,y9,y1,y4],[yo,y6,y3,y2,y0,y1,yc]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_14:LN true stop_T 6 stop_d_6_14:=lSF (nl:=700) (nx:=stop_x_5) (dH stop_P 171 85 [0xfd4c80e0fd4c820fd4b6f9afce0e0fd45d90fd47b0fd4cbfd4ccf9a77fd4b7f5ef5e0f5ef5e00fd4c3fd4c6f9afd4cdfcb90f0bfd4cb90fd4cc09fcedd0fd4b,0x8dddd0e0dddd00fd4c40fce090fd4c7fd4cd0fd4b0fd4cefd2860fd4b9fd286fd2860e0fd4baf27fd4b2f27f270fd4cff27f270e3fd4ce00fd1900fd4bbfd190,0xfd1900e4fd4bdfd4d000fd4bcd3fd4bdd3d30e0fd4d1d30e3fd4d20e1fd45f0fd449fd3260fd44a02e0f35fd4d3fd4d4090fb0b1fd0dce122fd4609fd47cb80f,0xd4d5b1b4fd4d6cffd4d3fd4d7b1fd4d8b4fd4d92e3c9c92b80cffd47dcfcfbfe3f57fd4da22fd4db00f71]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_15:List (List Nat):=[[yn,y3,y2,y0,y9,y1,y4],[y6,y3,y2,y0,y9,yg,y4],[ya,y6,y3,y2,y0,y1,yh],[y2U,y3,y2,y0,y9,y1,y4],[y6,y3,yA,y0,y9,y1,y4],[y6,y3,y2,y0,y1,y4,yh],[y6,y3,y2,y1q,y0,y9,y4],[yo,yO,y6,y3,y2,y0,y1],[yo,y6,y3,y2,y0,y1,y4],[y6,y3,y2,y0,y1X,y1,yh],[yo,y6,y3,y2,y0,y1,yh],[yae,y6,y3,y2,y0,y1,y4],[y6,y5A,y2,y0,y1,y4,yh],[y7a,y6,y2,y0,y1,y4,yh],[ym,y6,y3,y0,y1,y4,yh],[y6,y3,y2,y0,yi,y1,yh],[yx,y6,y3,y2,y0,y1,yh],[y19,y3,y2,y0,y9,y1,y4],[y6,y3,y2,y0,y9,yY,y4],[yo,y2s,y6,y3,y2,y0,y1],[yo,y19,y3,y2,y0,y1,y4],[y6,y19,y3,y2,y0,y1,y4],[y19,y3,y2,y0,y1,y4],[yo,y5p,y3,y2,y0,y1,y4],[yo,y6,y3,y2,y0,y2T,y4],[yo,y6,y3,y2,y0,yY,y4],[y4v,y3,y2,y0,y9,y1,y4],[y6,y3,y2,y2v,y9,y1,y4],[y6,y3,y2,y0,y37,y9,y4],[y6,y3,y0,y9,y1,yQ,y4],[y6,y3,y2,y0,y1,y1Y,y4],[y14,y6,y3,y2,y0,y1,y4],[yP,y6,y20,y2,y0,y1,y4],[yaf,y6,y3,y2,y0,y1,y4],[y6,y3,y20,y0,y1,y4,y8],[y1U,y6,y2,y0,y1,y4,yl],[yw,y1U,y6,y2,y0,y1,y4],[y1U,yb,y6,y0,y1,y4,y8],[yb,y6,yag,y2,y0,y1,y4],[yP,y28,y6,y2,y0,y1,y4],[yP,y6,y2,y1c,y0,y1,y4],[yP,y2L,y6,y2,y0,y1,y4],[yP,y6,y2,y0,y1,y4,yl],[yw,yP,y6,y2,y0,y1,y4],[yP,y6,y2,y1d,y0,y1,y4],[yP,yb,y6,y0,y1,y4,y8],[yb,y6,y3,y0,y1g,y1,y4],[yb,y6,y3,y0,y25,y1,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_15:LN true stop_T 6 stop_d_6_15:=lSF (nl:=700) (nx:=stop_x_5) (dH stop_P 165 110 [0xf720f5efd4dc0f900ddfcf0fd4dcfcf2f48fd34b0fd28620f27f270fd4dec7e0fd34d0fd190fd4dafd4df0fd4def73bfe2f74fd4e0fd4e1fd4e2bffb202fb32b,0x80b8b8fd461f756fd47ef58fd354fd4d4fd4d5fd4e1fd4e3f760fd4d6fd4e20fd4e0fd4e30fd4de0fd4e4fd4e5fd4e1fd3560e1d1d1fd4a9fd4c0d1d1fd4dbfd,0x4dfd190f77fd4e490fb4fd4e506fd4e2f78fd35a0fd4d7c7e0fd35b0fd4d90d320fd35d02fd4e6002200fd463f590fd4b4fd4e7fcafd4912fd492fd4e8fd4e90,0x90fd493220afd0f0e1fd4ea9fd481fd4ebfd4ec0fd4edb82fd4eeafd4efb4fd4f0fd4f1fd4e8fd4f22c9fd4edb8fd4f2fd4eab8fd4ebb8]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_16:List (List Nat):=[[y2L,y6,y3,y2,y0,y1,yl],[yw,y6,y3,y2,y0,y1,yl],[yb,y6,y3,y0,y1,yl,y8],[yah,y6,y3,y2,y0,y1,y4],[y6,y7b,y2,y0,y1,y4,yl],[y7c,y6,y2,y0,y1,y4,yl],[y6,y3,y2,yI,y0,y1,yl],[ya,y6,y3,y2,y0,y1,yl],[y6,y3,y2,y0,yi,y1,yl],[yx,y6,y3,y2,y0,y1,yl],[yb,y1r,y3,y2,y0,y1,y4],[yb,y6,y3,yj,y0,y1,y4],[yb,y6,y3,y2,y0,yZ,y4],[yw,y6,y3,y2,y1d,y0,y1],[yw,y1r,y3,y2,y0,y1,y4],[y6,y1r,y3,y2,y0,y1,y4],[y1r,y3,y2,y0,y1,y4],[yw,yai,y3,y2,y0,y1,y4],[yw,y6,y3,yj,y0,y1,y4],[yw,y6,y3,y2,y0,y3I,y4],[yw,y6,y3,y2,y0,yZ,y4],[yb,y6,y3,yA,y0,y1,y4],[yb,y6,y3,y1d,y0,y1,y8],[yb,y6,y3,yI,y0,y1,y8],[ya,yb,y6,y3,y0,y1,y8],[yU,yb,y6,y3,y0,y1,y4],[yb,y6,y3,y0,yi,y1,y8],[yx,yb,y6,y3,y0,y1,y8],[yb,yn,y3,y2,y0,y1,y4],[yb,y6,y3,y2,y0,yg,y4],[yb,y2U,y3,y2,y0,y1,y4],[yb,y6,y3,y2,y1q,y0,y4],[y6,y3,y2,y0,y1,y2I,y4],[y1e,y6,y3,y2,y0,y1,y4],[yb,y6,y3,y0,y1,yQ,y4],[y6,y3,y2,y0,yaj,y1,y4],[yak,y6,y3,y2,y0,y1,y4],[ym,y6,y3,y0,y1,y4,y8],[yn,y3,y2,y0,y1,y4,y8],[y6,y3,yj,y0,y1,y4,y8],[ya,yn,y3,y2,y0,y1,y8],[y6,yn,y3,y2,y0,y1,y8],[yn,y3,y2,y0,y1,y8],[ya,y2i,y3,y2,y0,y1,y8],[ya,y6,y3,yj,y0,y1,y8],[ya,y6,y3,y2,y0,yN,y8],[ya,y6,y3,y2,y0,yg,y8],[y6,y3,y2,y0,yg,y8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_16:LN true stop_T 6 stop_d_6_16:=lSF (nl:=700) (nx:=stop_x_5) (dH stop_P 173 18 [0xfd4f3fd4f4fd4f5b8fd4ed02fd4f620fd4f7fd4f80fd466fd1b6fd4f96fd482fd4e9fd4eefd4f4fd4fafd4ef60fd4f0fd4f50fd4fafd4f300fd4fbfd4fcfd4fd,0xfd4f40e1d1d1fd4abfd4c1d190fd4fb0fd4fc90fd4fd06fd4f50fd4f2fd15e0fd4fefd4ff2d50c7c7f98fcdfd164fd5000fd468fd1660fd4830f5efd4f70fd4f,0xe0ddfd4f80fd4ff0fd2860fd190022fd500fd5010020e0d366fd4f902fca260022fbb0e0fd502d1fd503fd504fd4dcd1fd36ffd448d1fd370fd505d100fd29fd,0x1fd371d1d1fd4adfd4c3d1fd4feb3e1fd4dcfd506fd44d0c1f93fd502fd507fd50306fbcfd5040fd507fcffd1bbfbd0e4fd1bbfd375fd1bbfd1bb0fd4c400fd1,0xbbfd4ff0e1fcffd508]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_17:List (List Nat):=[[ya,yU,y6,y3,y2,y0,y1],[y6,y3,y2,y0,yal,y1,y4],[y1r,y3,y2,y0,y1,y4,y8],[y6,y3Y,y3,y2,y0,y1,y4],[y3Y,y3,y2,y0,y1,y4],[yu,y6,y3,y2,y0,y1,y8],[y7d,y6,y2,y0,y2v,y1,y4],[ya,y6,y3,y2,y0,y2v,y1],[ya,y3J,y6,y3,y2,y0,y1],[ya,y1v,yn,y3,y2,y0,y1],[y1v,yn,y3,y2,y0,y1],[yX,y6,y2,yI,y0,y1,yc],[ym,y6,y3,y2,yI,y0,y1],[ya,y6,y3,y2,y0,y1,yc],[y1b,y6,y3,y2,y0,y1,yc],[y1b,y6,y3,y2,y0,y1],[y6,y3,y2,y5r,y0,y1,y4],[y6,y2,y1j,y0,y1,y4,yc],[y6,y1j,y0,y1,y4,yc],[y6,y26,y2,y0,y1,y4,yh],[ym,y6,y26,y2,y0,y1,y4],[ya,y6,y26,y2,y0,y1,yc],[y6,y2,yam,y0,y1,y4,yc],[y6,y2,y4G,y0,y1,y4,yc],[yX,y6,y2,y0,y1,y4,yh],[ym,yX,y6,y2,y0,y1,y4],[ya,yX,y6,y2,y0,y1,yc],[yX,y6,y2,y0,yi,y1,yc],[yx,yX,y6,y2,y0,y1,yc],[ya,ym,y6,y3,y2,y0,y1],[y6,y3,yan,y2,y0,y1,y4],[y5F,ym,y6,y2,y0,y1,y4],[y4Q,ym,y6,y2,y0,y1,y4],[ym,y6,y3,y2,y0,yi,y1],[yx,ym,y6,y3,y2,y0,y1],[yn,y3,y2,y0,y1,y4,yc],[ya,yn,y3,y2,y0,y1,yc],[y6,yn,y3,y2,y0,y1,yc],[yn,y3,y2,y0,y1,yc],[ya,y2i,y3,y2,y0,y1,yc],[ya,y6,y3,y2,y0,yN,yc],[ya,y6,y3,y2,y0,yg,yc],[y6,y3,y2,y0,yg,yc],[yu,y6,y3,y2,y0,y1,yc],[y1Z,y6,y3,y2,y0,y1,yc],[yn,y3,y2,yj,y0,y1,y4],[yw,yn,y3,y2,y0,y1,y4],[ya,yn,y3,y2,y0,yN,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_17:LN true stop_T 6 stop_d_6_17:=lSF (nl:=700) (nx:=stop_x_5) (dH stop_P 176 127 [0xfd4dafd506fd5080f7b06fd3776e8fd4aefd4c5fd509606fd46afd3790b3e1fd50ab300fd50b0fd50bb300d1fd50a0e0d1d10fd4c6fd50cf4b00fd50d00fd50c,0xfd50e0b30e2fd3a700fd4c7fd3a802fd1b7fb3fd1b7fd50fb5e00e5fd510fd5110fd512fd3aafb3fd1b7b800fd5130e7fd513fb3202fd50ffd51400fd5130fd1,0x1de02fd51520b8fd516b80fd515fd517fd5180fd46bb3fd484fd519fd51ab322fd50f0fd515fd51bb8fd46cfd4850f5e0fd51cfd51d0e0fd3abfd437fd4b3f9a,0xfd514fd517fd4dcfd51900f4b00fd51c00fd51d0e3fd3ac00fce0e0fd518fcffd51a00fd51e00fd46e0fd51f0fd46ffd3aefd502fd4dc0c1b30fd4f700fd51c]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_18:List (List Nat):=[[yn,y3,y2,y0,yN,y4],[ya,yn,y3,y2,y0,yg,y4],[yn,y3,y2,y0,yg,y4],[ya,yO,yn,y3,y2,y0,y1],[y7e,y6,y3,y2,y0,y1,y4],[yn,y3,y2,y5w,y0,y1,y4],[y7e,yn,y3,y2,y0,y1,y4],[yn,y3,y2,y0,y1,y4,y2k],[yO,yn,y3,y2,y0,y1],[ya,yn,y3,y2,y0,y1,y4],[y2i,y3,y2,yj,y0,y1,y4],[yw,y2i,y3,y2,y0,y1,y4],[y6,y3,y2,yj,y0,yN,y4],[y6,y3,y2,yj,y0,yg,y4],[yao,y6,y3,y2,y0,y1,y4],[ya,y1r,y3,y2,y0,y1,y4],[yw,y6,y3,y2,y0,yN,y4],[yw,y6,y3,y2,y0,yg,y4],[ya,y1b,y6,y3,y2,y0,y1],[ya,y6,y3,y2,yA,y0,y1],[ya,y6,y3,yA,y0,y1],[y6,yA,y3G,y0,y1,y4],[y6,y3,yA,y0,y1,y4,yh],[y6,y0,y1,yQ,y4H,y4],[y6,y3,y0,y1,yQ,y1Y,y4],[y1e,y6,y3,y0,y1,yQ,y4],[y7f,y6,y2,y0,y1,y2l,y4],[y5G,y6,y3,y2,y0,y1,y4],[yu,y39,y3,y2,y0,y1,y4],[y39,y3,y2,y0,y1,y4],[y3o,yu,y6,y2,y0,y1,y4],[y6,y3,y2,y2j,y0,y1,y4],[yb,yF,yv,y5,y0,y1,y4],[yb,y1k,yv,y5,y0,y1,y4],[y3,yv,y5,y0,y1,y4,yl],[yw,y3,yv,y5,y0,y1,y4],[y1u,y3,yv,y5,y0,y1,y8],[ya,y3,yv,y5,y0,y1,y8],[y3,yv,y5,y2Y,y0,y1,y4],[yU,y3,yv,y5,y0,y1,y4],[ym,y3,yv,y5,y0,y1,y4],[y4E,y3,y2,y5,y0,y1,y4],[y3,yj,yv,y5,y0,y1,y4],[y1u,y3,yv,y5,y0,y1,y1O],[ya,y3,yv,y5,y0,y1,y1O],[y1u,yap,yv,y5,y0,y1,y4],[y3,yv,y5,y38,y0,y1,y4],[y1u,y3,yv,y5,y0,y1,yc]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_18:LN true stop_T 6 stop_d_6_18:=lSF (nl:=700) (nx:=stop_x_5) (dH stop_P 233 72 [0xb3b3fd3afb3b3fd4cbfd503b3fd51cb3e0fd51db3e00fd3b000fd4cc00fd5040fd51d0fd520b30fd521d1fd5050f5e00b3e3fd522fd523b3e0f4bb3e1fd3b1,0xb3b3fd4cdb3b30f4bfd3b2fd52490fd3b3fd3b4fd507fcf0e0fd4fbd1fd525fd526fd5250cdfd526cd6fd4f8fd5200b30fd5220fd3b70fd5210fd5230e2b30e4,0xfd52700fd4ce06e00e1b86e0fd3a0f27e20fd52700b80f27fd4de0e06fd5286fd529d3e00e1fd5280d3fd52a00d360fd4f90e1200fd52bb30fd51e0e4fd52b0e,0x2b3b3fd3bab3e1fd4d2b3e00fd5090b30fd51e0e2fd52b0e0fd473fd3bb022aafd492200fd089090fd49300fd49402fd495f5ffd496200fd0890902fd497220f,0xd499060301fd49afd49c1f5f00fd49d02fd49efd4050fd2a00b300fd4a1202fd4a2fd419]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_19:List (List Nat):=[[y4E,y3,yv,y5,y0,y1,y4],[ya,y3,yv,y5,y0,y1,yc],[ya,y17,yv,y5,y0,y1,y4],[y3,y6M,yv,y5,y0,y1,y4],[y4R,y2,yaq,y5,y0,y1,y4],[yar,y4R,y2,y5,y0,y1,y4],[yb,y4R,y2,y5,y0,y1,y4],[yy,y7g,y2,y5,y0,y1,y4],[yb,yy,y2,y5,y0,y1m,y4],[yy,y2,y4S,y5,y0,y1,y4],[yb,yy,y2,y5,y0,y1f,y4],[y5s,y3,y2,y5,y0,y1,y4],[y6N,y3,y2,y5,y0,y1,y4],[yU,yb,yy,y3,y5,y1,y4],[y3,y5t,y2,y5,y0,y1,y4],[ya,y2W,y3,y2,y5,y0,y1],[y3,y2,y3F,y5,y0,y1,y4],[y7h,yb,y3,y2,y0,y1,y4],[y3,y7g,y2,ye,y0,y1,y4],[yb,y3,y2,ye,y0,y1m,y4],[yb,y3,y2,y7i,y0,y1m,y4],[y7j,y3,y2,ye,y0,y1,y4],[y1h,y3,ye,y0,y1,y4,y8],[y1h,y3,y5,y0,yi,y1,y8],[y1h,y3,y2,ye,yt,y0,y4],[y1h,y3,y2,ye,y0,yi,y4],[y1h,y3,yj,y5,y0,y1,y4],[y1h,y3,y2,y5,y0,yg,y4],[y1h,y3,yA,y5,y0,y1,y4],[y1h,y3,y2,y5,y1q,y0,y4],[y7k,y3,y2,y5,y0,y1,y4],[y1h,y3,y5,y0,y1,yQ,y4],[y29,y3,y2,ye,y0,y1,y8],[y3,y2,ye,y0,yB,yi,y8],[y4I,y3,y2,y5,y0,y1,y8],[ym,y3,y2,y3c,y0,y1,y4],[y3,y2,yj,y3c,y0,y1,y4],[y3,y2,y4S,ye,y0,y1,y4],[yu,y3,y2,ye,y0,yB,y4],[y4I,y3,y2,ye,y0,y4],[y3,y2,yas,y5,y0,y1,y4],[y3,yat,y2,y5,y0,y1,y4],[ym,y3,y2,y5,y0,y1m,y4],[y29,ym,y3,y2,y5,y0,y1],[y3,y2,yj,y5,y0,y1m,y4],[y29,y3,y2,yA,y5,y0,y1],[y3Q,y3,yA,y5,y0,y1,y4],[y29,y3,yA,y5,y0,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_19:LN true stop_T 6 stop_d_6_19:=lSF (nl:=700) (nx:=stop_x_5) (dH stop_P 80 42 [0x20fd08900902fd4a300fd4a40fd2a10b300fd4a720060fd3bcfd4a80601fd4aafd52c4fcd4b8fd4afb80fd4b0fd4b290300fd52d23fd52dfd52d31e0055fd52d,0x66fd52e6b3fd52eb3e160e9d9fd52e0b2e30e0100]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_20:List (List Nat):=[[y7k,y3,y5,y0,y1,yQ,y4],[y3,y2,yau,y5,y0,y1,y4],[y3,yj,y32,y5,y0,y1,y4],[yf,y2,y5,y0,y3K,y4],[yb,y3,y2,y5,y0,y3K,y4],[y3,y2,y5,y0,y3K,y8],[ym,y3,y2,y5,y0,y1,y3R],[y3,y2,y5,y0,y3K,yc],[yb,yp,yC,y5,y0,y1,y4],[yp,y2,yC,y5,yt,y0,y4],[yp,y2,yC,y5,y0,yi,y4],[yb,y2z,yC,y5,y0,y1,y4],[yb,y3,yC,ye,y0,y1,y4],[y3,y2,ye,y0,y1,y4,y4J],[y3,y2,y5,y0,yi,y1,y4J],[y3,y2,yC,ye,yt,y0,y4],[y3,y2,yC,ye,y0,yi,y4],[y3,y1a,yC,y5,y0,y1,y4],[ym,y3,yC,y5,y0,y1,y4],[y3,y2,yC,y5,y0,yg,y4],[y3,yA,yC,y5,y0,y1,y4],[y3,y2,yC,y5,y1q,y0,y4],[y3,yC,y5,y0,y1,yQ,y4],[y3,y2,y5,y0,y1,y4F,y4],[y4o,y3,y2,y0,y9,y1,y4],[yb,y4o,y3,y2,y0,y1,y4],[yb,y1p,y3,y0,y9,y1,y4],[y1p,y3,y2,y0,y1,y4,yh],[yo,y1p,y3,y2,y0,y1,y4],[y1p,y3,y2,y0,y1,y4,yl],[yw,y1p,y3,y2,y0,y1,y4],[yb,y1p,y3,y0,y1,y4,y8],[ya,y1p,y3,y2,y0,y1,y8],[y1p,y3,y2,y2Y,y0,y1,y4],[yU,y1p,y3,y2,y0,y1,y4],[ym,y1p,y3,y2,y0,y1,y4],[ya,y1p,y3,y2,y0,y1,yc],[y1p,y3,y2,yj,y0,y1,y4],[y3,y7l,y5,y0,y9,y1,y4],[y3,y3d,y2,y5,y0,y1,y4],[y2Z,y3,y2,ye,y0,y1,y4],[y2Z,y3,y2,y5,yI,y0,y1],[ya,y2Z,y3,y2,y5,y0,y1],[y2Z,y3,y2,y5,y0,yi,y1],[yx,y2Z,y3,y2,y5,y0,y1],[ya,y3,y2,ye,y0,y1,y27],[y3,y2,ye,y0,yi,y27],[y3,y2,y5,y0,yg,y27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_20:LN true stop_T 6 stop_d_6_20:=lSF (nl:=700) (nx:=stop_x_5) (dH stop_P 117 121 [0x11fd2a20e01010e01e0010e21e00e311fd52f0e01e1fd52f0e1fd458fd459fd45a20fd458fd530032fd530fd459fd45afd5300fd4b500fd4b6fd4b810fd4ba0f,0xd4bbfd4bc0fd4bdfd1ac90900b86690cf66900602d5f280200902f98600f0b00bafd53112fd5322fd5310e3fd530fd5310e0fd5330e0b4001fd5320e1]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_21:List (List Nat):=[[yu,y3,y2,y5,y0,y1,y27],[yf,y12,y5,y0,y9,y1,y4],[yf,y12,y5,y0,y1,y4,y8],[yf,y2,y12,y5,yt,y0,y4],[yf,y2,y12,y5,y0,yi,y4],[yp,y42,y2,y5,y0,y1,y4],[yf,yp,y2,y5,y0,yi,y8],[yf,yp,y2,y5,y0,yi,yc],[yu,yf,yp,y2,y5,y0,y4],[y3Q,yf,y2,y5,y0,y1,y4],[yf,y2,y5,y48,y0,y4],[y5H,yf,y2,y5,y0,y1,y4],[y3,y42,y2,ye,y0,y1,y4],[yf,y3,y2,ye,y0,yi,y8],[yf,y3,y2,y5,y0,yg,y8],[ya,y7m,y3,y2,y5,y0,y1],[yf,y3,y2,ye,y0,yi,yc],[yu,yf,y3,y2,ye,y0,y4],[y1b,yf,y3,y2,y5,y0,y1],[yf,y3,y2,y5,y0,yg,yc],[yav,y3,y2,y5,y0,y1,y4],[ya,yf,y3,yA,y5,y0,y1],[y3,yA,y3F,y5,y0,y1,y4],[y6P,y3,y2,y5,y0,y1,y4],[y3,y5,y0,y1,yQ,y4F,y4],[yT,y12,y5,y0,y9,y1,y4],[y3,y5I,y5,y0,y9,y1,y4],[y49,y3,y5,y0,y9,y1,y4],[y3,y12,y5,yt,y0,y9,y4],[y3,y12,y5,y0,y15,y9,y4],[y3,y12,y5,y0,y1,y4,yh],[yo,y3,y12,y5,y0,y1,y4],[y3,y12,y5,y0,y9,yi,y4],[y3,y5I,y5,y0,y1,y4,y8],[y49,y3,y5,y0,y1,y4,y8],[ya,y3,y12,y5,y0,y1,y8],[y3,y12,y5,y0,yi,y8],[y3,y2,y5,y0,y1,y7n],[y3,y2,y12,y5,y0,yi,yc],[y3,yj,y12,y5,y0,y1,y4],[yu,y3,y2,y12,y5,y0,y4],[y5J,y3,y2,y5,yt,y0,y4],[y5J,y3,y2,y5,y0,yi,y4],[y3,y2,yaw,y5,y0,y1,y4],[yax,y3,y2,y5,y0,y4],[yb,y3,y7o,y5,y0,y1,y4],[yay,y3,y2,y5,y0,y1,y4],[yT,yp,y2,y5,y0,y15,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_21:LN true stop_T 6 stop_d_6_21:=lSF (nl:=700) (nx:=stop_x_5) (dH stop_P 121 29 [0xfd533fd534fd535202fd53501fd534fd45b0fd164fd535fd45c20fd45d00fd45ffd2a30e25f0afd45bf0a5fd29060fd5308fd290fd45c8faf6018faffd4c40,0x600fd45d0600fd5330fd45f60fd4c7f4a00fce11060fd4cefd4cf22fd4d0fd4d1c2050fd53660fd537fd5360020e0fd53506e0cde0fd538fd5368e0b4e1fd536,0xcd00fd5380110e31101e1fd4601]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_22:List (List Nat):=[[y3,y3s,y5,y0,y9,y1,y4],[yp,y3,y2,y5,y0,yi,yh],[y14,yp,y3,y2,y5,y0,y4],[y3,y3s,y5,y0,y1,y4,y8],[y3,y3s,y2,y5,yt,y0,y4],[y3,y3s,y2,y5,y0,yi,y4],[yb,y3,y2,y5,y0,y1,y7n],[y49,y3,y2,y1c,y5,y0,y4],[yb,yp,y2,y7,y5,y1,y4],[yP,yp,y2,y1c,y5,y0,y4],[yp,y3,y2,y5,y0,yi,yl],[yb,yp,y3,y5,y0,yi,y8],[yp,y3,y2,y5,y0,y2I,y4],[yu,yp,y3,y2,y5,y0,y8],[yX,yp,y2,y5,y0,yi,yc],[ym,yp,y3,y2,y5,y0,yi],[yu,yp,y3,y2,y5,y0,yc],[y1Z,yp,y3,y2,y5,y0,yc],[yu,y3,yaz,y2,y5,y0,y4],[y3o,yu,yp,y2,y5,y0,y4],[yb,y1I,y3,y0,y9,y1,y4],[y1I,y3,y2,y0,y1,y4,yh],[yo,y1I,y3,y2,y0,y1,y4],[y1I,y3,y2,y0,y1,y4,yl],[yw,y1I,y3,y2,y0,y1,y4],[yb,y1I,y3,y0,y1,y4,y8],[ya,y1I,y3,y2,y0,y1,y8],[ym,y1I,y3,y2,y0,y1,y4],[ya,y1I,y3,y2,y0,y1,yc],[y1I,y3,y2,yj,y0,y1,y4],[yb,y3,y7p,y5,y0,y1,y4],[y2n,y3,y5,y0,y9,y1,y4],[yb,y3,y2w,y5,y0,y1,yl],[y3,y2w,y5,y0,y1,yl],[y2n,y3,y46,y5,y0,y1,y4],[y2n,y3,y2,y43,y5,y0,y4],[y2n,y3,y2,y5,y0,y1,yl],[y2n,y3,y5,y0,y4T,y1,y4],[y2n,y3,y2w,y43,y5,y0,y4],[y2n,y3,y2w,y5,y0,y1,yl],[yb,y3,y46,y5,y0,y1,y4],[y30,y3,y2,y5,y0,y1,yl],[yb,y3P,y3,y5,y0,y1,y4],[y2n,y3P,y3,y5,y0,y1,y4],[y3,y4U,y5,y0,y9,y1,y4],[y3,y4U,y5,y0,y4T,y1,y4],[yb,y3,y2,y43,y5,y0,y4],[yaA,y3,y2,y5,y0,y1,yl]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_22:LN true stop_T 6 stop_d_6_22:=lSF (nl:=700) (nx:=stop_x_5) (dH stop_P 101 7 [0xfd536fd461fd3c400fd537fd463fd3c6fd5390e1fd539966bbfd4649fd466fd539fd164fd53a0fd46822fd53a25fd538fd46afd3ca0fd46bfd46c0fd46e0fd46,0xffd2a40e3fd47322b802fd2a5060cf02fd2a506020fd2a6fd2a62d502fd2a7e0f0bf0b0fd1b6fd1b6448e160fd53b06fd53b6e10fd53c06fd20848fd53c886e2,0xfd53b66]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_23:List (List Nat):=[[y3,y2,ye,y0,y9,y1f,y4],[y5K,y3,y2,y0,y9,y1,y4],[y3,y5,y0,y9,y1,y4V,y4],[y3,y5,y0,y9,y1f,y4V,y4],[y3,y2,y4W,y0,y9,y1f,y4],[yb,y3,y2,ye,y0,y1f,y4],[y5K,yb,y3,y2,y0,y1,y4],[yb,y3,y2,y4W,y0,y1f,y4],[y4X,y3,y2,ye,y0,y4],[ym,y3,y2,y3e,y0,y1,y4],[y3,y2,yj,y3e,y0,y1,y4],[y3,y2,yaB,y0,y1,y4],[ym,y3,y2,y5,y0,y1f,y4],[y3,y2,yj,y5,y0,y1f,y4],[y3,y2,y5,y0,yaC,y4],[y4X,y3,y2,y4W,y0,y4],[y3,y2,y5,y0,y1f,y5L],[y3,y3d,y2a,y5,y9,y1,y4],[y3,y3d,y2,y5,y5M,y1,y4],[y33,y3,y3d,y2,y5,y1,y4],[y3,y2,y2a,y5,y0,y1,y5B],[y5N,y33,y3,y2,y5,y1,y4],[y33,y3,y2,y5,y0,y1,y2J],[y33,y3,y2,y1d,y5,y0,y1],[y3,y2,yaD,y5,y0,y1,y4],[y3,y2a,yj,y5,y0,y1,y4],[y3,yaE,y2,y5,y0,y1,y4],[y3,yaF,y2,y5,y0,y1,y4],[yb,y3,y2,y5,y48,y0,y4],[y3Q,y3,y2,y5,y48,y0,y4],[y7q,y3Q,y3,y2,y5,y0,y4],[y3,y3d,y2,y5,y3S,y1,y4],[y3,y2,y5,y0,y4a,y1,yl],[yb,y3,y3d,y2,y5,y1,y4],[y33,y3,y2,y5,y0,y1,yl],[y4Y,y3,y4Z,y5,y0,y1,y4],[yb,y50,y3,y0,y9,y1,y4],[yb,y3,y4Z,y5,y0,y1,y4],[yb,y5O,y3,y5,y0,y1,y4],[yaG,y2,y5,y0,y1,y4],[y6Q,y3,y2,y5,y0,y1,y4],[yaH,y3,y2,y0,y9,y1,y4],[yb,y51,y3,y0,y9,y1,y4],[y51,y3,y2,y0,y1,y4,yh],[yo,y51,y3,y2,y0,y1,y4],[yT,y3,y2,ye,y0,y15,y4],[yT,y3,y2,y5,y0,yY,y4],[yT,y3,yA,y5,y0,y1,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_23:LN true stop_T 6 stop_d_6_23:=lSF (nl:=700) (nx:=stop_x_5) (dH stop_P 76 13 [0xba0b40b40e1ba0b4b40b40e3b4b40e610e210b2b40e1b4b40e5b40e41e000fd53d0fd53d1e1fd208fd2080e1b1b2b260fd4d3fd1ac900b86690cf60fd460601,0xfd4d660fd4d8]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_24:List (List Nat):=[[yT,y3,y2,y5,y0,y37,y4],[yb,y3,y4b,y0,y9,y1,y4],[yb,y3,y4c,y0,y9,y1,y4],[yb,y3,y3f,y5,y0,y9,y4],[yb,y3,y7r,y5,y0,y9,y1],[yo,yb,y3,y1d,y5,y0,y1],[y1G,yb,y3,y0,y9,y1,y4],[yo,yb,y3,ye,y0,y1,y4],[yb,y3,ye,y0,y9,yi,y4],[y3,y5,y0,y9,y1,y2I,y4],[y1e,y3,y5,y0,y9,y1,y4],[y14,yb,y3,y5,y0,y1,y4],[y1G,y3,y2,yt,y0,y9,y4],[y1G,y3,y2,y0,y15,y9,y4],[yo,y3,y2,ye,yt,y0,y4],[y3,y2,ye,y0,y9,yg,y4],[yo,y3,y2,ye,y0,y15,y4],[y3,y2,ye,y0,yi,yh],[y3,y2,ye,y0,y9,yY,y4],[yo,y3,y2,y44,y0,y1,y4],[yo,y3,y2,ye,y0,yY,y4],[yu,y3,y2,ye,y0,y9,y4],[y14,y3,y2,ye,y0,y9,y4],[y14,y3,y2,ye,y0,y4],[y4w,y3,y2,y5,y0,y1],[y3,y2,y5,y0,yY,yc],[y3g,y3,y2,y0,y9,y1,y4],[y3,y5,y0,y9,y1,y1o,y4],[y3,y5,y0,y9,yg,y1o,y4],[y3,y2,y16,y0,y9,yg,y4],[y3,y2,y5,y0,yg,yh],[yo,y3,yA,y5,y0,y1],[y6R,y3,y2,y5,y0,y1],[y3,y2,y5,y0,yY,yh],[yaI,y3,y2,y0,y1,y4,yh],[y7s,y3,y2,y0,y9,y1,y4],[y3,y5,y0,y9,yY,y1o,y4],[y3,y2,y44,y0,y9,yY,y4],[y14,y3,y2,y5,y0,yY,y4],[y3,y7t,y2,y5,y0,yY,y4],[yo,yaJ,y3,y2,y0,y1,y4],[yo,y3,y52,y5,y0,y1,y4],[yo,yaK,y3,y2,y0,y1,y4],[yo,y7s,y3,y2,y0,y1,y4],[yo,y3,y5,y0,y1,y1o,y4],[yo,y3,y5,y0,yY,y1o,y4],[yo,y3,y2,y44,y0,yY,y4],[y1e,y14,y3,y5,y0,y1,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_24:LN true stop_T 6 stop_d_6_24:=lSF (nl:=700) (nx:=stop_x_5) (dH stop_P 181 12 [0x60fd4d92e200fd53eb20e0fd53e6e00508e0b2b260508fd3f88fd46166b28e0b2b266b2e08b208b2b2660603b288b2b205fd53eb2b28fd53f6e0fd5406e0b28e,0xfd3fa8fd46366fd53e66b2b21e1fd3fb4fd4da661880e11f9b0e3fd5410b3fd542b3fd3fdf9bfcffd2a811fd541f9bf9b1fd542fd2a81e600fd4de6e11e0fd4,0xe06e0fd3fef9bfd4e2fd2a911fd543f9bf9b1fd544fd2a911b8fd5450fd5430fd540fd544006010fd545fd54006fd220090cf66fd2210906e000fd2aa0fd5436,0x6fd5446fd53f]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_25:List (List Nat):=[[y14,y3,y2,yaL,y0,y1,y4],[yb,y7u,y2,y5,y0,y1,y4],[y7u,y2,y5,y0,y1,y4],[y3,y2,y6S,y5,y0,y1,y4],[y3,y1k,y5,y0,y1g,y1,y4],[yaM,y3,y2,y5,y0,y1,y4],[y3,y1k,y5,y0,y25,y1,y4],[y3,y4b,y2,y0,y1,y4,yl],[y3,y1k,y5,y0,y1,yl,y8],[y3,y1k,y5,y0,y1,y4,yh],[y3,y1k,yj,y5,y0,y1,y4],[y3,y1k,y2,y5,y0,yZ,y4],[yw,y3,y4b,y2,y0,y1,y4],[y7v,y3,y2,y1d,y5,y0,y1],[y3,y1k,yA,y5,y0,y1,y4],[yb,yaN,y3,y2,y0,y1,y4],[yb,y3,y4b,y0,y1,y4,y8],[y3,y1k,ye,y0,y9,y1,y4],[y3,y2,y4c,y0,y1,y4,yl],[yw,y3,y2,y4c,y0,y1,y4],[yb,y3,y4c,y0,y1,y4,y8],[yaO,yb,y3,y2,y0,y1,y4],[yb,y3,y2,y3f,ye,y0,y4],[y3,y2,y3f,y5,y0,y4,yl],[yw,y3,y2,y3f,y5,y0,y4],[yb,y3,y3f,y5,y0,y4,y8],[yb,y3,y2,yaP,y3f,y0,y4],[y2L,y3,y2,y5,y0,y1,y2J],[y3,y2,y1d,y5,y0,y1,y2J],[y28,y3,y2,y5,y0,y1,y2J],[y3,y2,y1c,y5,y0,y1,y2J],[yb,y3,y2,ye,y0,y1,y2J],[yb,y2z,y2,y7,y5,y1,y4],[y2z,y2,y7,y5,y0,y1,y4],[yP,y7w,y2,y5,y0,y1,y4],[yP,y3,y5,y0,y1g,y1,y4],[yP,y3,y5,y0,y25,y1,y4],[y3,y2,y7,y5,y1,y4,yl],[yP,y3,y5,y0,y1,yl,y8],[yP,y3,y5,y0,y1,y4,yh],[yP,y3,yj,y5,y0,y1,y4],[yP,y3,y2,y5,y0,yZ,y4],[yw,y3,y2,y7,y5,y1,y4],[yP,y3,yA,y5,y0,y1,y4],[yb,y3,y2,y7,ye,y1,y4],[yP,y3,ye,y0,y9,y1,y4],[yb,y3,y2,y5,y0,yaQ,y4],[yb,y3,y1c,y5,y0,y1g,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_25:LN true stop_T 6 stop_d_6_25:=lSF (nl:=700) (nx:=stop_x_5) (dH stop_P 83 56 [0x6600fd540afd2abfd4e810206fd0f0090060b4b4020669009030fd22c001fd546fd2ac0fd546fd4ea03fd4ebfd4ecfd410b8fd41088fd4edb8e00fd547fd4ef6,0x9010fd4f0fd5470fd4f1603010fd4f2fd5480fd464fd5480fd46510]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_26:List (List Nat):=[[y3,y5,y0,y1g,y1,y4,yl],[yw,y3,y5,y0,y1g,y1,y4],[yb,y3,y5P,y5,y0,y1,y4],[yb,y3,y2,y5,y0,yZ,y4],[y3,y2,y1c,y5,y0,yi,yl],[yb,y3,y1c,y5,y0,yi,y8],[y1e,y3,y2,y1c,y5,y0,y4],[yb,y3,y1c,y5,y0,yQ,y4],[yb,y3,y31,y2,y5,y1,yl],[yb,y3,y2,y3r,y5,y0,y1],[y3,y31,y2,y5,y0,y1,yl],[y3,y2,y3r,y5,y0,y1,yl],[y3,y2,y3r,y5,y0,y1],[yb,y3,yj,y5,y0,y1,yl],[yb,y3,y2,y5,y0,yZ,yl],[y3,y2,y5,y0,yZ,y1,yl],[y3,y2,y5,y0,yZ,yl],[yw,y3,y2,ye,y0,y1,yl],[yb,y3,ye,y0,y1,yl,y8],[yb,y3,y5,y0,y3L,y1,y8],[yb,y3,y2,ye,y0,yi,yl],[yb,y3,y2,ye,y0,y3L,y4],[yb,y3,y2,y5,y0,yg,yl],[y1e,y3,y2,y5,y0,y1,yl],[yb,y3,y5,y0,y1,yQ,yl],[y3,y1j,y5,y0,y1,y4,yl],[yaR,y3,y2,y0,y1,y4,yl],[y3,y2,ye,yt,y0,y4,yl],[ya,y3,y2,ye,y0,y1,yl],[y3,y2,ye,y0,yi,yl],[y3,y2,ye,y0,y3L,y4,yl],[y3,y2,y5,y0,yg,y1,yl],[y3,y2,y5,y0,yg,yl],[y3,y5,y0,y1,yQ,yl],[yu,y3,y2,y5,y0,y1,yl],[y6X,y3,y2,y5,y0,y1,yl],[y3,y5,y0,y1,y7x,y4,yl],[yb,y3,yj,y2x,y0,y1,y4],[yb,y3,yj,y5,y0,y3I,y4],[yb,y3,yj,y5,y0,yZ,y4],[yw,y3,yj,y1d,y5,y0,y1],[yb,y3,yj,y1d,y5,y0,y1],[yb,y3,yj,ye,y0,y1,y4],[yb,y3,y2,y2x,y0,y3I,y4],[yb,y3,y2,y2x,y0,yZ,y4],[yw,y3,y2,y1d,y2x,y0,y1],[y7y,yb,y3,y2,y0,y1,y4],[yw,y3,y2,y1d,y5,y0,yZ]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_26:LN true stop_T 6 stop_d_6_26:=lSF (nl:=700) (nx:=stop_x_5) (dH stop_P 80 71 [0x101036e0fd4f36e2fd549fd2adfd4f5fd2adfd54afd2ad6fd5496fd54b6fd54b6b2fd54b016108fd4f68e06fd54c6fd4666e7fd54d6e0fd54e6e0fd54cfd2a,0xefd4f8fd2ae1f9bfd54ffd2ae00fd4f96e110fd54d61fd54e1e0010fd5506060fd55160]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_27:List (List Nat):=[[yb,y3,y2,ye,y0,yZ,y4],[y1e,y3,y2,y5,y0,yZ,y4],[yb,y3,y2,y1d,y5,y0,yZ],[yb,y3,y2,y4K,y0,yZ,y4],[yw,y3,y2,y3r,y5,y0,y1],[y3,y5Q,yj,y5,y0,y1,y4],[y3,y5Q,y2,y5,y0,yZ,y4],[yw,yaS,y3,y2,y0,y1,y4],[y7z,y3,y2,y5,y0,y1,yl],[yw,y3,yj,ye,y0,y1,y4],[yw,yaT,y3,y2,y0,y1,y4],[yw,y3,y2,y4K,y0,y1,y4],[yw,y7y,y3,y2,y0,y1,y4],[yw,y3,y2,ye,y0,yZ,y4],[yw,y3,y2,y4K,y0,yZ,y4],[yw,y3,y2,ye,yt,y0,y4],[ya,yb,y3,yA,y5,y0,y1],[yb,y3,y2,y1d,y5,y0,yg],[yb,y3,ye,yt,y0,y4,y8],[ya,yb,y3,ye,y0,y1,y8],[yb,y3,ye,y0,yi,y8],[yb,y3,y5,y0,yg,y1,y8],[yb,y3,y5,y0,yg,y8],[yb,y3,y5,y0,y1,y2I,y8],[y3,y5,y0,y1,y2I,y8],[yu,yb,y3,y5,y0,y1,y8],[y1G,yb,y3,y2,yt,y0,y4],[yb,y3,y2,ye,y0,yi,yc],[yb,y3,y2,ye,y0,y2M,y4],[yb,y3,y2,ye,y0,yg,y4],[yu,yb,y3,y2,ye,y0,y4],[yb,y3,y2,y5,y0,yg,y4],[y1b,yb,y3,y2,y5,y0,y1],[yb,y3,y2,y5,y0,yg,yc],[yb,y3,yj,yM,y0,y1,y4],[yb,y3,yj,y5,y0,yN,y4],[yb,y3,yj,y5,y0,yg,y4],[yb,y3,y2,yM,y0,yN,y4],[yb,y3,y2,yM,y0,yg,y4],[y3g,yb,y3,y2,y0,y1,y4],[y1e,y3,y2,y5,y0,yg,y4],[yb,y3,y2,y16,y0,yg,y4],[yO,yb,y3,y2,y5,y0,yg],[ya,y6Y,y3,y2,y5,y0,y1],[y3,y5,y0,y1,y2I,y1Y,y4],[yb,y3,y2j,y5,y0,y1,y4],[y1e,y3,y2j,y5,y0,y1,y4],[y1e,y3,y2,y5x,y0,y1,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_27:LN true stop_T 6 stop_d_6_27:=lSF (nl:=700) (nx:=stop_x_5) (dH stop_P 129 36 [0xfd549060101fd54a06fd5506fd55106fd2430906e1fd2210906606e00603fd54966fd54a6030fd5521fd55208e0fd55388fd290fd2906e4b28e0fd46866fd554,0x6b2b28e3fd553fd2affaffaf8e0fd55581fd55210fd4fffd2affd556fd2af1e1fd5006fd53a6e7150fd5548b2fd54c0fd5535fd54d0fd55410181e301606010f,0xd555fd54f0fd556fd557fd552fd5570e0600]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_28:List (List Nat):=[[yu,y1H,y3,y2,y5,y0,yc],[y1Z,y1H,y3,y2,y5,y0,yc],[ya,y3,y2,ye,yt,y0,y8],[ya,y3,yj,ye,y0,y1,y8],[ya,y3,y2,y16,y0,y1,y8],[ya,y3,y2,ye,y0,yg,y8],[y3,y2,ye,y0,yg,y8],[yu,y3,y2,ye,y0,y8],[y4L,y3,y2,ye,y0,y4],[ya,y3,y5,y0,y1g,y1,y8],[y3,y2,y5,y0,yg,y8],[y3,y1a,y5,y0,yi,y8],[y3,y17,y2,y5,y0,yg,y8],[ya,y4d,y3,y2,y0,y1,y8],[ya,y3,y52,y5,y0,y1,y8],[y3,yj,y5,y0,yg,y1,y8],[y3,yj,y5,y0,yg,y8],[y3,y2,yM,y0,yg,y8],[ya,y3u,y3,y2,y0,y1,y8],[ya,y3g,y3,y2,y0,y1,y8],[ya,y3,y5,y0,y1,y1o,y8],[ya,y3,y5,y0,yg,y1o,y8],[ya,y3,y2,y16,y0,yg,y8],[y3,y5,y0,yg,y1o,y8],[y3,y2,y16,y0,yg,y8],[yu,y3,y2,y5,y0,yg,y8],[yU,y3,y2,y5,y0,yg],[y1e,yu,y3,y5,y0,y1,y8],[yu,y3,y2,y4e,y0,y1,y8],[y4L,y3,y2,y5,y0,y1,y6Z],[y3,y2,y5,y0,y2v,yg],[ya,y3J,y3,y2,yM,y0,y1],[ya,y3J,y3,y2,y5,y0,yg],[y3J,y3,y2,y5,y0,yg],[ya,yaU,y3,y2,y5,y0,y1],[ya,y1G,y3,y2,y0,y1,yc],[y1G,y3,y2,y0,yi,yc],[ya,y7A,y3,y2,y0,y1,y4],[y7A,y3,y2,y0,y1,y4],[yu,y1G,y3,y2,y0,y4],[ym,y3,y2,ye,yt,y0,y4],[y3,y2,yj,ye,yt,y0,y4],[ya,y3,y2,y3M,yt,y0,y4],[yX,y3,y2,ye,y0,yi,yc],[ym,y3,y2,ye,y0,yi,yc],[ym,y3,y2,ye,y0,y2M,y4],[ya,ym,y3,y2,ye,y0,y1],[ym,y3,y2,ye,y0,yi]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_28:LN true stop_T 6 stop_d_6_28:=lSF (nl:=700) (nx:=stop_x_5) (dH stop_P 239 20 [0x58fd55806fd55860b280e38fd5530e43b2b2058fd5596fd55a6e0b28e0fd4148fd46a6006e0fd5546e2b2b286e00e1fd55b0e7110e3110e21e001faffaf06f,0xd24d02d50fd12a43e0fd558fd2b0faffaffd507fd2b0003e1fd55cfd2b0110e1110e3110fd26d0608fd2b103fd541c4fd55c6fd542fd26f0e4fd2b10fd55d8fd,0x555fd541fd55e8e30e3fd26ffd5560e4fd55afd542fd55f066fd5556018fd55dfd55a8e1001e4fd4178fd5086e11fd55e8fd55f6e1fd5556fd559606b3fd55a6,0xfd55b0e11f9be00e1600fd2b201f9bf9b0e2fd2b30e46e0fd5606e0fd561660e36e0fd5626e1fd5606e10e26e0fd5606e006e10fd46bb2fd5638fd564b2b26,0xe3fd46c6b2b28e0fd565]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_29:List (List Nat):=[[ya,y3,y2,y3M,y0,y1,yc],[ya,y3,y2,y16,y0,y1,yc],[ya,y3,y2,ye,y0,yg,yc],[y3,y2,ye,y0,yg,yc],[yu,y3,y2,ye,y0,yc],[y1Z,y3,y2,ye,y0,yc],[y3,y2,yj,y16,y0,y1,y4],[y3,y2,yj,ye,y0,yg,y4],[yw,y3,y2,y16,y0,y1,y4],[yw,y3,y2,ye,y0,yg,y4],[ya,y3,y2,y3M,y0,yg,y4],[y3,y2,y3M,y0,yg,y4],[yu,y3,y7B,y2,ye,y0,y4],[y3o,yu,y3,y2,ye,y0,y4],[yu,y3,y2,y2j,ye,y0,y4],[y1e,yu,y3,y2,ye,y0,y4],[yu,y3,y2,y70,y0,y4],[yu,y3,y2,y16,y0,y4],[y3,y2,y5,y0,yg,yc],[y3v,ym,y3,y2,y5,y0,y1],[yx,ym,y3,y2,y5,yt,y0],[y3,y2,y1a,y5,y0,yi,yc],[y3,yj,y1a,y5,y0,y1,y4],[yu,y3,y2,y1a,y5,y0,y4],[ym,y3,y2,y5,y0,y1,y4f],[yr,ym,y3,y2,y5,y0,yi],[y1b,yX,y3,y2,y5,y0,y1],[y1b,ym,y3,y2,y5,y0,y1],[ya,ym,y3,y2,y5,y0,y1],[y3,y2,y5,y4M,y0,yc],[y1b,y3,yaV,y2,y5,y0,y1],[y1b,y3,y2,y3N,y5,y0,y1],[y1b,y3,y2,yaW,y0,y1],[y1b,y3,y2,y5,y4M,y0],[ym,y3,y1j,y5,y0,y1,y4],[y3,y7,y1j,y5,y1,y4,yc],[y6V,y3,y1j,y5,y1,y4,yc],[y1u,y3,y1j,y5,y0,y1,yc],[ya,y3,y1j,y5,y0,y1,yc],[yaX,y2,y5,y0,y1,y4],[y7C,y26,y2,y5,y0,y1,y4],[y3,yaY,y2,y5,y0,y1,y4],[ym,y3,y2,y7D,y0,y1,y4],[ym,y3,y2,y5,y0,y7E,y4],[yX,y2,y7F,y5,y0,y1,y4],[ym,y3,y4G,y5,y0,y1,y4],[y53,y3,y2,y0,y1,y4,yh],[ym,y53,y3,y2,y0,y1,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_29:LN true stop_T 6 stop_d_6_29:=lSF (nl:=700) (nx:=stop_x_5) (dH stop_P 166 18 [0xfd5660e0fd5660e1b2fd5640e03e2fd567fd5683e2fd46efd56000b2fd5650e1fd569fd56a3e1fd46ffd561b2fd563b2b2fd558b20660605fd54c006fd566006,0x606e3fd5666e1fd255e00660600fd5330fd255fd255fd4738b20608fd54d88fd559fd255fd255660e2fd5676e006fd56b66006e2fd5676e4fd5680e4fd55a0e1,0xfd5680e11fd56c0e1fd56c1101fd56cfd56c60fd50cfd56dfd56c001fd56d0e66fd56e66110e1fd56e1e10e4b8b8fd50ffd510fd419b8b8fd5110b8fd512fd41,0x900fd5130e0fd515b8]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_30:List (List Nat):=[[ya,y53,y3,y2,y0,y1,yc],[y3,y6W,y2,y5,y0,y1,y4],[yX,y3,y2,y5,y0,yg,yc],[ym,y3,y2,y5,y0,yg,yc],[y1Z,ym,y3,y2,y5,y0,y1],[y3T,ym,y3,y2,y5,y0,yi],[yx,ym,y3,y2,y5,y0,y2M],[ym,y3,yj,y5,y0,y1,y4],[ym,y3,y2,yM,y0,y1,y4],[ym,y3,y2,y5,y0,yg,y4],[ya,ym,y3,yj,y5,y0,y1],[ya,ym,y3,y2,yM,y0,y1],[ya,ym,y3,y2,y5,y0,yN],[ya,ym,y3,y2,y5,y0,yg],[ym,y3,y2,y5,y0,yg,y1],[ym,y3,y2,y5,y0,yg],[y5F,y5R,y2,y5,y0,y1,y4],[y3,y5R,y5,y0,y1,y4,yh],[ym,y3,yaZ,y2,y0,y1,y4],[ym,y3,y2,yb0,y0,y1,y4],[ym,y3,y2,y7,y5,y1,y4],[ym,y3,y2,yb1,y5,y0,y4],[ym,y3,y2,y5,y0,y1,y2J],[y4Q,y7G,y2,y5,y0,y1,y4],[y4Q,y3,y5,y0,y1,y4,yh],[ym,y3,y7H,y2,y5,y0,yi],[ym,y3,y2,y2x,y0,y1,y4],[ym,y3,y2,y5,y0,yZ,y4],[yu,ym,y3,y2,y5,y0,y1],[y3,y17,y2,y5,y0,yg,yc],[ya,y4d,y3,y2,y0,y1,yc],[y3,y2,yj,y5,y0,yg,yc],[y3,y2,yM,y0,yg,yc],[ya,y3u,y3,y2,y0,y1,yc],[ya,y3g,y3,y2,y0,y1,yc],[ya,y3,y2,y16,y0,yg,yc],[y3,y2,y5,y0,yg,y1o,yc],[y3,y2,y16,y0,yg,yc],[yu,y3,y2,y5,y0,yg,yc],[y1Z,y3,y2,y5,y0,yg,yc],[yu,y3,y2,y4e,y0,y1,yc],[y1Z,y3,y2,yb2,y0,y1,yc],[y3,y2,y5S,y5,y0,yi,yc],[y17,y2,y47,y5,y0,y1,y4],[y17,y47,y5,y0,y1,y4],[y3,y2,yj,y7I,y0,y1,y4],[y3,y2,yj,y5,y0,y7J,y4],[yb3,y2,y5,y0,y1,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_30:LN true stop_T 6 stop_d_6_30:=lSF (nl:=700) (nx:=stop_x_5) (dH stop_P 98 14 [0x6001b8fd516b8f4a0fd5181fd56cfd563fd56c1011fd56ffd570fd56c00fd56ff9bfd2b4fd570fd564fd2b41e1fd51afd2b411fd571fd2b4fd572b8002b8fd51,0xbfd572b8e01fd56cfd5650f4afd25a00fd56f10e01fd5700e5fd5660fd5410f4a00fd542fd5710e0fd5680e0fd56af4a00fd568f4a0fd56a00fd5680fd56a10f,0xd2b50e0fd2b600]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_31:List (List Nat):=[[y54,y3,yj,y5,y0,y1,y4],[y4d,y3,y2,yj,y0,y1,y4],[y3,yb4,y2,y5,y0,y1,y4],[yw,y4d,y3,y2,y0,y1,y4],[ya,y3u,y17,y2,y0,y1,y4],[y3u,y17,y2,y0,y1,y4],[y54,y3,y2,yM,y0,y1,y4],[y54,y3,y2,y5,y0,yg,y4],[y1b,y3,y17,y2,y5,y0,y1],[ya,y3,y17,yA,y5,y0,y1],[y1Q,y2,y55,y5,y0,y1,y4],[y3,y2,y55,yM,y0,y1,y4],[y3,y2,y55,y5,y0,yg,y4],[y3,y2,yj,y7K,y0,y1,y4],[y3,y2,yj,y5,y0,y7L,y4],[y3,yb5,y2,y5,y0,y1,y4],[y3,yj,y52,y5,y0,y1,y4],[y1Q,y3,y2,y5,y0,y1,yl],[y3,y2,yj,yM,y0,yN,y4],[y3,y2,yj,yM,y0,yg,y4],[y3u,y3,y2,yj,y0,y1,y4],[y3,yj,yM,y7M,y0,y1,y4],[y3g,y3,y2,yj,y0,y1,y4],[y3,y2,yj,y7N,y0,y1,y4],[y3,yj,y5,y0,y1,y1o,y4],[y3,yj,y5,y0,yg,y1o,y4],[y3,y2,yj,y5,y0,yg,yh],[y3,y2,yj,y16,y0,yg,y4],[yO,y3,y2,yj,y5,y0,yg],[y1b,y3,y2,yj,y5,y0,y1],[ya,y3,yj,yA,y5,y0,y1],[ya,y3,y2,y3N,y5,y0,y1],[y5C,y2,y7O,y5,y0,y1,y4],[y3,y2,yj,yb6,y0,y1,y4],[y2m,y3,y2,yj,y5,y1,y4],[y3,y2,yj,yb7,y5,y0,y4],[y7P,y7Q,y2,y5,y0,y1,y4],[y3,yb8,y2,yj,y0,y1,y4],[yw,y3u,y3,y2,y0,y1,y4],[yw,y3g,y3,y2,y0,y1,y4],[yw,y3,y2,y16,y0,yg,y4],[y1b,y3,y2,yM,y0,y1],[ya,y3,y2,yA,yM,y0,y1],[ya,y3,yA,yM,y0,y1],[ya,yu,y3,y2,y16,y0,y4],[y1b,y3,y2,y5,y0,yg],[ya,y3,y2,yA,y5,y0,yg],[ya,y3,yA,y5,y0,yg]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_31:LN true stop_T 6 stop_d_6_31:=lSF (nl:=700) (nx:=stop_x_5) (dH stop_P 100 74 [0xf0bf0b06fd1280900b300fc906fd2b7006110e06110e1fd541fd56f0fd55cfd5420fd573fd5740fd573fd574fd575fd575f0b66fc90906e0066fd54f60110e2,0x10e1110e466fd5680fd5741e40e11fd57318fd574860e21fd57618010fd2b8fd2b80e210e2]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_32:List (List Nat):=[[yu,y3,y2,y5,y0,y1o,y4],[y3,y2,y2j,y5,y0,yg,y4],[y3,y2,yA,y5,y0,yg],[y3,yA,y5,y0,yg],[ya,y3,yA,y3N,y5,y0,y1],[ya,y3,yA,y3G,y5,y0,y1],[y3,y3G,y5,y0,y1,y4,yh],[y3,y5,y0,y1,y4H,y1Y,y4],[y3,y5,y4z,y0,y1,yQ,y4],[yb9,y3,y5,y0,y1,yQ,y4],[y1e,y3,y5,y0,y1,y1Y,y4],[y1e,y3,y5x,y0,y1,yQ,y4],[y1e,y3,y5,y0,yZ,yQ,y4],[y1e,y3,y5,y0,y1,yQ,yl],[y3,y2,y2j,y4e,y0,y1,y4],[y1e,y3,y2,y4e,y0,y1,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_32:LN true stop_T 6 stop_d_6_32:=lSF (nl:=700) (nx:=stop_x_5) (dH stop_P 60 126 [0x10fd55d010ea811fd5520e1110ef60811fd5520ef00fd5761fd5770fd5270603b8e0fd528fd5780fd5290fd57844660fd5790603fd57a06fd5796fd57a6600]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6:List (List Nat):=(((((stop_d_6_0 ++ stop_d_6_1) ++ (stop_d_6_2 ++ stop_d_6_3)) ++ ((stop_d_6_4 ++ stop_d_6_5) ++ (stop_d_6_6 ++ stop_d_6_7))) ++ (((stop_d_6_8 ++ stop_d_6_9) ++ (stop_d_6_10 ++ stop_d_6_11)) ++ ((stop_d_6_12 ++ stop_d_6_13) ++ (stop_d_6_14 ++ stop_d_6_15)))) ++ ((((stop_d_6_16 ++ stop_d_6_17) ++ (stop_d_6_18 ++ stop_d_6_19)) ++ ((stop_d_6_20 ++ stop_d_6_21) ++ (stop_d_6_22 ++ stop_d_6_23))) ++ (((stop_d_6_24 ++ stop_d_6_25) ++ (stop_d_6_26 ++ stop_d_6_27)) ++ ((stop_d_6_28 ++ stop_d_6_29) ++ (stop_d_6_30 ++ (stop_d_6_31 ++ stop_d_6_32))))))
theorem stop_l_6:LN true stop_T 6 stop_d_6:=(LNa (LNa (LNa (LNa (LNa stop_l_6_0 stop_l_6_1) (LNa stop_l_6_2 stop_l_6_3)) (LNa (LNa stop_l_6_4 stop_l_6_5) (LNa stop_l_6_6 stop_l_6_7))) (LNa (LNa (LNa stop_l_6_8 stop_l_6_9) (LNa stop_l_6_10 stop_l_6_11)) (LNa (LNa stop_l_6_12 stop_l_6_13) (LNa stop_l_6_14 stop_l_6_15)))) (LNa (LNa (LNa (LNa stop_l_6_16 stop_l_6_17) (LNa stop_l_6_18 stop_l_6_19)) (LNa (LNa stop_l_6_20 stop_l_6_21) (LNa stop_l_6_22 stop_l_6_23))) (LNa (LNa (LNa stop_l_6_24 stop_l_6_25) (LNa stop_l_6_26 stop_l_6_27)) (LNa (LNa stop_l_6_28 stop_l_6_29) (LNa stop_l_6_30 (LNa stop_l_6_31 stop_l_6_32))))))
def stop_x_6:=t16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6:1552=stop_d_6.length:=by decide +kernel
def stop_d_7_0:List (List Nat):=[[y71,y6,y2,y0,y1,y4],[y6,y2,yd,y0,yJ,y1,y4],[yD,y6,y2,yd,y0,y1,y4],[yq,y2,yd,y0,y1,y4],[yk,y6,y2,yd,y0,y1,y4],[yk,y2,yd,y0,y1,y4],[y6,y2,yd,y0,y1,y4,yV],[yL,y6,y2,yd,y0,y1,y4],[y6,yd,y0,y9,y1,y4],[y6,yd,y0,y1,y4,y8],[y6,y2,y7,y0,y1,y4],[y6,y2,yd,yt,y0,y1,y4],[yr,y6,y2,yd,y0,y1,y4],[y6,y2,yd,yI,y0,y1,y4],[y6,y2,yd,y0,y1,y4,yc],[ya,y6,y2,yd,y0,y1,y4],[yO,y6,y2,yd,y0,y1,y4],[y6,y2,yd,y0,yi,y1,y4],[yx,y6,y2,yd,y0,y1,y4],[y45,y2,yd,y5,y0,y1,y4],[yy,yd,y5,y0,y9,y1,y4],[yy,yd,y5,y0,y1,y4,y8],[y2m,yy,y2,y5,y0,y1,y4],[yy,y2,y2y,y5,y0,y4],[y3t,yy,y2,y5,y0,y1,y4],[yy,y2,yd,y5,y0,y1,y4,yc],[ya,yy,y2,yd,y5,y0,y1,y4],[y2K,y2,yd,y5,y0,y1,y4],[yp,yd,y5,y0,y9,y1,y4],[yp,yd,y5,y0,y1,y4,y8],[yp,y2,y7,y5,y0,y1,y4],[yp,y2,yd,y5,yt,y0,y4],[yp,y2,yd,y5,y0,y1,y4,yc],[ya,yp,y2,yd,y5,y0,y1,y4],[yp,y2,yd,y5,y0,yi,y4],[y30,y2,yd,y5,y0,y1,y4],[y3h,yd,y5,y0,y9,y1,y4],[y1T,yd,y5,y0,y9,y1,y4],[y3,y7,y5,y0,y9,y1,y4],[y3,y7,y5,y9,y1,y4],[y3,yv,y5,y0,y9,y1,y4],[y3,yd,ye,y0,y9,y1,y4],[y3,yd,y5,yt,y0,y9,y1,y4],[yr,y3,yd,y5,y0,y9,y1,y4],[y3,yd,y5,yI,y0,y9,y1,y4],[y3,yd,y5,y0,y9,y1,y4,yc],[ya,y3,yd,y5,y0,y9,y1,y4],[yO,y3,yd,y5,y0,y9,y1,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0:LN true stop_T 7 stop_d_7_0:=lSF (nl:=1552) (nx:=stop_x_6) (dH stop_P 1359 111 [0x72e07e2fd13ae2f81fd13aeb07e82fd13bf0dfd13be6fd13ce109900fd13ce47fc1077f147f147f037f0677f1df37e2f4cf37fc1f2bf0efc1e0f2cf4dfc1e400,0xf610f829f1e9f4900dedc0f1472f2ddbf1fdbe1f2efd13efd13a2fd13ee10e09900f07f2f0fd13f77fd13e0f14077f0ff157e0f08dbf20dbfd13ef3ef3ffd13e,0xe107e4ba07e2f49007e4f38f38f21f38e6f04f38e0baf62baeb0f4099f49f490f22f4100f420e0f49e0090202290909e00e2fd1400c60d00f030f0f0070e6f4e,0xc6e000fd2e2d0e090e19090d0e209099770e4c6c6f9fc6e8f83c6e0d0fa0d0eb09f49e0f300f31f230e0f49f49f24f490fd1410f150e7f32fd071fd0710f430e,0xfd071e0f44fd141e6f4500def2f0e2f4f0e1f490e3f39f84f39e1022fd1420f500f850e3fd14300fd142f060e6f63f39f390f5100f64fd142e2fd2f50e0bbf0,0xdbbb1f1db1f08b1fa1b1fd2f7b1f21f26f26f4ef9fb1f32b1f63bbbbf65fd2f9bbe4f5272b1b12bbe82e0f86f26f26f10f33f66f46f16f87f26f26f67fa2fd30,0x4fa3fd306f88fd308fd309f26fd30af26d2fd13cfd13c0f4c0f200f040e0f8300f4300f510fd30b0b9d2f68d2ef400b3b300fd30df69f89fa40b9fa5fa3fd312,0xb9f53b9fd31400fd31500b30b32e1fd045c9c9dffd316f4ddff8afd13adff2bf0edff3ef3fdff62f17f17fd2e2fa0dff44dff642c9c9fa672c9e3f65fd2f9c9e,0x7f68c9e02e0fd319f17f17fd31afd31bfd31cfd31dfd31efd31ff17f17fd320f54fd322f8bfa7f6afd326f47f17f6bf170f190e3f400e2fd07e0f6c2020f86fd,0x7ee00e02f19f19fd31ff19e0090e3f49e00e5fd07fe0002e00f9cf8c090e4f9c0e1f3000f10fd07f00fd320f9ce000f49f490e0f3a0e6fd0800fa82020f33fd,0x80fd0800fd30d0e02f3af3af54f3ae00b70e3f6d0e0fd13cfd13cf22f31f45fd2f50de0fd32d00f66c7f69c7e0f6efa3c7e1b5fd322f8bb5e4fd32ffd330b5e,0x2f6d0f6f0e0f55fd3330909b7f6f0fd334fd335fd336f2ff70072fa9bff8dbfe1b7e10e0faa9f49f49fab0f34f6fb5fd13cfd13cf41f2300f46bfbff89fa4bfb,0xfb7fa7f6ab7e10f6ff560e1fac0e0700fd085fadfd085e1002e00f11fae0b50e0f49f4900f8e0e0f110e3f16fd08500fd326f11e200f560e1ce0e3f420e1fd30,0x9fd086e00f352020b30fd0860fd31400f47cee30fb000b3b3f8ff57b3b30f550ebb302022b30b30b3e3f600e1f2400fd30afd088fd0880fd31500f6bf60e00b3,0xfd333b3e20209e0020e3fd346fd08a0e0fd14709e2fd1470900b1bbb1e02e1b1fd346b14bbe5b1fd14822f71f720d60e020e4440d2e40e0f90f71f480e02e10e,0x11e0011fd149e011fd14ab2e010ed20e92fd14be40ef801040e31e00110e01e00010e0114fd34bf7120101e020fb122fd34dfd03b09044f900102b4b42550fd1,0x4c7e20e3f73f9df74f9d7fd14cfd14de17fd14c0055b1b1f21b1e0f73b1fb2b1244bbe0fb3f75bbe0b1e0bbe05e1f585fd3545f76fd356f775e000f040e0f740,0xe240d2fb4d2e1030d2e00e050f78f768e0fd35a8e5f97fd14ff62fd14ffd14ff3be020f3bf3bfd14be0fb3f75fd14be1fb4fd14b22fd35b3f1ae2fb5f1afd35d,0xf59f5af1a0500f400e720f5850e0fd15100f190fb6fb5f190500f220b4f762fd35d3f792fb705b40fb82fd14c050f41f78f5930500f420e5f775502050fd35a0,0xe0cef5acee10f7a0f91fb70e02fb944b7b70fd1527e20e3f5b4e07b7e3178e1bb4b1b1f5bb1e0fd368fd369b18e0bbe58e3b1bbb1e02e0b1f92b14bbe5b1fd15,0x322f36fba22bbdaf65dadabbe1fb3bbe02e0dae1f5cda22fbbf18f18fd36ffd370fd371f93fbcfbdfd375bbe3dafd2f9dae2bbe2f75bbe5dae12e0f7bf18f18f,0xd377fd378fd379fd37afd37bdae2f94dae5fd37df18f18fbefd37ffd380fd381fd382fd383fd384fd385f18fd386f1822bbb1f52b1e4bbe12e10b1e1fd156220,0x9900f95fd388055b1b1f21b1e0f0af0ab1b1f0a5588b1f0af0af5cf94f0ae0b1e0f0ae0b1e05e0fd3895fd38a5f96fbffc05f86b12f58fbb0fd38952b12f7cf1,0xfd36f0f3344fd3700b6fd38ff66b12fd3710fd3902fd391bebe2b1dab145fd392f46f930f5d2b12fd394dab1bebe5fd395f16fbc0fd396]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1:List (List Nat):=[[y3,yd,y5,y0,y15,y9,y1,y4],[y24,y3,yd,y5,y0,y9,y1,y4],[y3,yd,y5,y0,y1X,y9,y1,y4],[y3,yd,y5,y0,y9,y1,y4,yh],[y3,yd,y5,y0,y1,y4,yh],[yo,y3,yd,y5,y0,y9,y1,y4],[yo,y3,yd,y5,y0,y1,y4],[y2s,y3,yd,y5,y0,y9,y1,y4],[y3,yd,y5,y0,y9,yi,y1,y4],[yx,y3,yd,y5,y0,y9,y1,y4],[y3,y7,y5,y0,y1,y4,y8],[y3,yd,ye,y0,y1,y4,y8],[y3,yd,y5,yI,y0,y1,y8],[y3,yd,y5,y0,y1,y4,y8,yc],[ya,y3,yd,y5,y0,y1,y4,y8],[ya,y3,yd,y5,y0,y1,y8],[y3,yd,y5,y0,y1,y4,y8,yh],[yw,y3,yd,y5,y0,y1,y4,y8],[yU,y3,yd,y5,y0,y1,y4],[y3,yd,y5,y0,yi,y1,y8],[yx,y3,yd,y5,y0,y1,y8],[yba,y3,y2,y0,y1,y4],[y3,y2,y4N,y0,y1,y4,yc],[ya,y3,y2,y4N,y0,y1,y4],[y3,y7,yv,y5,y0,y1,y4],[y3,y2,y2F,y7,y5,y0,y1,y4],[y3D,y3,y2,y7,y5,y0,y1,y4],[y3,y2,y2r,y7,y5,y0,y1,y4],[y3,y2,y7,y5,y0,y1,y4,y1M],[y3,y2,y5,y0,y1,y4,y1M],[y1N,y3,y2,y7,y5,y0,y1,y4],[y1N,y3,y2,y5,y0,y1,y4],[y2V,y3,y2,y7,y5,y0,y1,y4],[y3,y2,y7,ye,y0,y1,y4],[y3,y2,y7,y5,yt,y0,y1,y4],[yr,y3,y2,y7,y5,y0,y1,y4],[y3,y2,y7,y5,yI,y0,y1,y4],[y3,y2,y7,y5,y0,y1,y4,yc],[y3,y2,y7,y5,y1,y4,yc],[ya,y3,y2,y7,y5,y0,y1,y4],[ya,y3,y2,y7,y5,y1,y4],[yO,y3,y2,y7,y5,y0,y1,y4],[y3,y2,y7,y5,y0,yi,y1,y4],[yx,y3,y2,y7,y5,y0,y1,y4],[y3,y2,y5,y0,y1,y4,y5B],[ybb,y3,y2,y5,y0,y1,y4],[y2m,y3,y2,ye,y0,y1,y4],[y2m,y3,y2,y5,y1,y4,yc]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1:LN true stop_T 7 stop_d_7_1:=lSF (nl:=1552) (nx:=stop_x_6) (dH stop_P 1005 70 [0xf87b12fd354fd37d0fd38a2b12b15f67fbe0fa244fd37f0b6fc3fd304f36b8b12fd380f95b8b124fc3fc444b8fd159fa3fd159fd159f71b8f76b8440fd3990b8,0xe1fbdfd381b8e4f7e00b8f96fd159fd38ff5d44f99fd39cb6fc42b1dab15fd39dfd306fbacffd382fd388cffc4cfcffd39ecf0e0fd15bfd39f22fd3a0fd3a1fc,0x4be44cffd15bf88fd15bfd15bf72cffd356cf44cfe0fd375fd383cfe1fbffd15bfd391fd3962b12b1dab1bebe5fd3a2fd308fd3840fd30944f77fd38502fd3a3,0xfc0fd3a4fd3a5f9928fd30afd3860fd39c22d2fd15cf68fd15cfd15c22fb4d2e033fd3a63fd3a734fd3a8fd3a94fd3aafd15cfd3abfd3acfd3adfd3aefd3affb,0xdfd3b0fd381fd3b1fd3b2fd3b3fd3b4220500f040e0fd15d0e4800fd15d0fd107fd3aafd15de10300fd15de00e650fd3b5f968e0fd3b68e500fd30d0e2fd15e0,0xe040fd15f00fd15efd15efd3abfd15ee103e00e0b60e04fd38f4f6902fd3ac33fd3b724b6bebe202fd3b8fd043050bebef8944fd3ae3e104d5fd3b9d5d5fd3ba,0xd5fd161fd3bb0e0fd3bcfd3bd0fd3be2f5db6e2d5fd161fa4fd161fd161f90d5f78d544d5e0fd3adfd3afd5e23e1fd3b5fd1614f5dfd3bf4fa54402fd3b08802,0x4b62020fd043050bebefd312fd3b18e2004e0f984e0be4e1224e0f98fd163f53fd163fd163f48f988e1f98f98fd3b2f98e28e1fd3bf8e200fd3140e0fd1640e1,0xfd35a0e040fd165fd3b3fd164e10fd3c000550e1fd3b60e0fc550f994400550e3808e400fd3150e0fd1660e040fd167fd3b4fd166e103e00e05fd39c8e00efc0,0xd0e6c6e90ecb5b50e2b5b52c7e00e5fc60e7fc60e12bfe00fd3c30fd3c40e4b3e10e0fc60e1b7bfbf0e0fc60e0202bbfd168fa6fd168fd16822f3bbb220fd168,0xe02209900fd3c5fd3c60bbe022fd3a8fd3c7f3bfd168fd3c8fd3c9fd319fd35bf3b20f7b3b4f1a0fd3ca3fd31a0fd3770f1afd31bf3b20fd378fd3a61b7fd3cb,0xfd3ccfd31cfd3c5fd379fd3a82fd3cb10fd3cdb5e52010fd3cefd169e21e3fd3cf10303112f3bf3b20daf3bfd3d0f1afd3d1fd31dfd3c6fd37afd3a71fd3d2f,0xd3d3112e010110e01201bce01001e13e010011b7b71fd126fd3d4fd16a112f3bfd3d521daf3bb5b5f1afc7fd31e0fd37b0fd3d2fd3d70505badff62bae1f1af1,0xa50f3bf3b5fd16be0f5cf94fd16bfd16bfd3aafd16b0bdbd0babafd3ca003f1ae10fd3cefd3d40dadafd3d8f1afd3d9fd3dafd3dbf1afd31ffb50fd3dc2fbb03,0x3030fd3d8b4fd3200fd36f03f540fd3dd2fd370fd3ab011010b7fd3defd3220fd371f7ffbdf7f01fd3dffd3defc8b5fd16cf8bfd16cfd16cfd35db5e0fd3c8f7,0xffd3acf7ff7ffd3e1fd381f7ff7ffd3cc0fd3d30fd3e2fd3e3fd3d9fd16cfd3e4fd3e5b7fc8b7f3bfd3e621010daf3bf1afd3e7fa70f93f5ffd3ad10fc8b7e0f,0xd3e8fd3e9f5ffd3eaf5ff5f02e00fd16dfd3ebfd3ecfd3edfc8b5b7fd16df6afd16dfd16df59b7fd3c9f5ff5ffd3aefd3aff5ff5f0fd3cdfd3d70fd3dafd16d2,0xf3bfd3ee2b5daf3bb5f1afd3effd3260fbc01f47f5a0fd385fd3f02fd3b30fd3f1fd3f2030fd3cf0fd3dbfd3f3fd3f4fd3e40303f6b0fd386fd3b40310fd3e5b,0x7b711b7e31fd0a4e2fd3f5fd16efd16e1011bc1bc1e3010303131e12e01010020bcbc01e033011b5b511b2e15e0b2050050bdbd0b2e233b2b200fd3f5b20baba,0xb2b2babab2fd16ffd047fd047b2e0fd3f6fd3f7b2e3001e00b5b5112121fd0a8b2e111]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2:List (List Nat):=[[ya,y2m,y3,y2,y5,y1,y4],[y2m,y3,y2,y5,y0,yi,y1,y4],[y3,y2,y5,y0,y7R,y1,y4],[y4O,y3,y2,y5,y0,y1,y4],[y3,y2,y2y,ye,y0,y4],[y3,y2,y75,y2y,y0,y4],[y3,y2,y2y,y5,y0,y7R,y4],[y4O,y3,y2,y2y,y5,y0,y4],[y3,y2,y2y,y5,y0,y4,yc],[ya,y3,y2,y2y,y5,y0,y4],[y3,y2,y5,y0,ybc,y1,y4],[y3,y2,y5,y38,y0,y1,y4],[y3t,y3,y2,ye,y0,y1,y4],[y3t,y3,y2,y5,y0,y1,yc],[y3t,yO,y3,y2,y5,y0,y1],[y3,y2,yd,ye,yt,y0,y4],[y3,y2,yd,ye,y0,y1,y4,yc],[ya,y3,y2,yd,ye,y0,y1,y4],[y3,y2,yd,ye,y0,yi,y4],[y3,yd,y5,y0,y1g,y1,y4],[y5z,y3,y2,y5,y0,y1,y4],[y3,y2,y4B,y5,y0,y1,y4],[y3,yd,y5,y0,y25,y1,y4],[ybd,y3,y2,y5,y0,y1,y4],[y3,y2,yd,y5,yI,y0,y1,yc],[y26,y2,yd,y5,y0,y1,y4,yc],[y3,yd,y5,y0,y1,y4,yc,yh],[y3,y2,y1y,y5,y0,y1,y4,yc],[y3,y2,y1y,y5,y0,y1,y4],[ya,y3,y2,yd,y5,y0,y1,yc],[y3,y2,yd,y5,y0,yi,y1,yc],[yx,y3,y2,yd,y5,y0,y1,yc],[ya,y1Q,y2,yd,y5,y0,y1,y4],[ya,y3,yj,yd,y5,y0,y1,y4],[y3,yj,yd,y5,y0,y1,y4],[ya,y3,y2,y1R,y5,y0,y1,y4],[y3,y2,y1R,y5,y0,y1,y4],[ya,y3,y2,yd,yM,y0,y1,y4],[ya,y3,y2,yd,y5,y0,yN,y4],[ya,y3,y2,yd,y5,y0,yg,y4],[y3,y2,yd,y5,y0,yg,y4],[ya,yO,y3,y2,yd,y5,y0,y1],[y3,yA,yd,y5,y0,y1,y4],[y3,y2,y4C,y5,y0,y1,y4],[y3,y2,yd,y5,y1q,y0,y4],[y3,yd,y5,y0,y1,yQ,y4],[y18,y3,y2,y5,y0,y1,y4],[y3,y2,yd,y5,y0,y1,y2l,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2:LN true stop_T 7 stop_d_7_2:=lSF (nl:=1552) (nx:=stop_x_6) (dH stop_P 1055 31 [0x1122fd0a9fd0a91e7b7b71fd0a9fd3f6fd17050fd3f81003fd3f92fd3f71fd3fab20e010e31311aa0e21bc0e31e00e010e93b1a30fd171e10e3fd0f3e00e1b40,0xfd3fb0e5f9df9d00fd3fc0e0fd0f30ef50bae20e75e50eafd3fc0ef31bae20e7fd172e50edfd3fd0eafd173fd1730e2fd173fd1732fd0c1e00e2b4e00e5fd174,0xfd1740e72f9de0b4e10fd04cfd04c0e3b40fd3fe0e6fd14df9df9d00fd3fd0e0b4b40e3b5b50e2b5b52fd175e00ebfd3ff0e1fd3ff0e12fd176e00fd4000fd40,0x10e2fd177e10e2fd3ff0e1b7fd176fd1760e0fd3ff00f11f1111010112101011a101011bc1bcb2e211003133001e0f3ae3011a1fd0d3011bcfd402fd17811033,0x11221e308e70e1fd3d4b2b2fd40208e10e0bae10ba0e3880e08fd4038e01e401e12b5b51e1211fd179fd403fd17a001e40e022004fd4044e21e00e010e25e0,0xf400e2f7d0e5fd38950e3f7d0bd0e2f7d0fd4050fd3d8b2b2f7d0e6500f220baf9650fd115fd3d9b2033fd403fd406b2b2bafd40705ba0fd4085fd3d4babaf,0xd409fd17c050f41fd3b50fd116fd3dafd3f6030e05e000f420e0d90e5fc050050fd3b60e3d90bd0fd3dbd9fd3f7d9d90e0d90fd40a0e7fd40bfd4070e1500f6c,0xe0fd17efd17e00fd17e0e2fd17ffd3dcfd17efd17e0e3550e1220e0b20220e731130e0b2b230e5b200fb600b20e2fd40500b2e00e4f8c0e5f7cfd1800e32332,0xe0f1ae10e4f1a0e0400fa80e0fd181fd1810040e2fd182fd3ddfd181fd1810e38e42e1010220e71e20e71e10e01e1f6dfd38f0fd11b01fd3de103fd40c42fd4,0xdfd11c0101e0f6efd40db8fd3e1fd40eb804f5dfd3914fd32f0fd40efd11cb500120202b5fd183fd330fd183fd183f79b520fd40f01fd11cfd11cfd390fd11c,0xfd3b7fd11c0bcbc0200203300110fd406fd1831fd410fd4110f6ff5dfc6f3cfc81fd3ff3f55fb7f990fd124fd3e4b20fd41203fd407035fd333fd39c0fd125fd,0x3e51032fd413fd12a11fd184090f70fd3b9fd3e8f0bfd413211fd186fd414fd415fd416fa90f5dfd3e90fd4170f0be1fd186f8dfd186fd186fb1f0bfb8f0b44f,0xd418001022beb6f0be0fd3e6fd3eaf0be21fd408fd1862fd187fd419fd41afd41bfd410fd3ba0bc01030202b7b7fd34db72010fd12afd3b8fd12afd12afd41c0,0xbcfd187e10110fd41d003fd41e3300110fd409fd187fd410fd41ffc90fd414f001fc9fc9fd419cc90f70fd3bb0fd420fd3eb10b3fd1899fd41551fd189fd189,0xfd41afd18a90faafd3bcb3fd130fd3ec1fd4213dd0fd416c41ddddfd41bfd18c05fd411fabfd3bd0d7fd3ed10fd4220e08e000f340e0dd0e3fd392c4c40fd3be,0xe3fd18ce1fd3e711dddd0e0dd0fd4230e4fd4110fd40c1fd41f0fd424f560fd133030e04e000fad0e0f270e8be4e00e1fd18ee1fd3ee11f27f270e08e5f270f,0xd4040e1fd4240e24e500fae0e0f110e8fd3944e00e1fd18fe121120e18eb04e000f8e0e2fd1900e1fd3954e00e1fd191e10e18e1fd3ef11fd1900e4500f350e0,0xd30e24e00e1fd193e1fd3f0d3fd3f9d3d3005e10eafd3a44eb0e4fd3f211fd4250e08e60e0fb00e0cece0f7a0e1fd3a34e2fd3c04400fd40a0080fd4120e0f8f,0x2fd3a420fd138fd3f3103fd426112]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3:List (List Nat):=[[yu,y3,y2,yd,y5,y0,y1,y4],[y3,y2,y5,y0,ybe,y4],[ybf,y3,y2,y5,y0,y1,y4],[y6,y2,y3b,y0,y1,y4],[y3,y2,y5,y0,y1,y4,ybg],[y3,y2,y3b,y5,y0,y1,y4,yc],[ya,y3,y2,y3b,y5,y0,y1,y4],[y3,y2,y5,y0,ybh,y4],[y1s,yk,y2,y0,y1,y4],[y1s,y6,y2,y0,y1,y4,yc],[ya,y1s,y6,y2,y0,y1,y4],[y1s,yf,y2,y5,y0,y1,y4,yc],[ya,y1s,yf,y2,y5,y0,y1,y4],[y1s,y3U,y2,y5,y0,y1,y4],[y3,y2,y77,y5,y0,y1,y4,yc],[y1s,yX,y2,y5,y0,y1,y4,yc],[ya,y1s,y3,y2,y5,y0,y1,yc],[ya,ybi,y3,y2,y5,y0,y1,y4],[ya,y1s,y17,y2,y5,y0,y1,y4],[yD,y3,y2,yR,y0,y1,y4],[yk,y3,y2,yR,y0,y1,y4],[yL,y3,y2,yR,y0,y1,y4],[yf,y6,y2,yR,y0,y1,y4],[y6,y3,yR,y0,y9,y1,y4],[y6,y3,yR,y0,y1,y4,y8],[y6,y3,y2,y41,y0,y1,y4],[y6,y3,y2,yR,y0,y1F,y1,y4],[y6,y3,y2,y0,y1F,y1,y4],[y4P,y6,y3,y2,y0,y1,y4],[y2u,y6,y3,y2,yR,y0,y1,y4],[y2u,y6,y3,y2,y0,y1,y4],[y6,y3,y2,yR,y0,y1,y4,y3O],[y6,y3,y2,y0,y1,y4,y3O],[y5D,y6,y3,y2,y0,y1,y4],[y6,y3,y2,yR,y0,y1,y4,yc],[ya,y6,y3,y2,yR,y0,y1,y4],[yD,y3,y2,y0,yJ,y1,y4],[yk,y3,y2,y0,yJ,y1,y4],[yL,y3,y2,y0,yJ,y1,y4],[yf,y6,y2,y0,yJ,y1,y4],[y6,y3,y2,y0,yJ,y9,y1,y4],[yb,y6,y3,y2,y0,yJ,y1,y4],[y6,y3,y2,y0,yJ,y1F,y1,y4],[y1S,y6,y3,y2,y0,yJ,y1,y4],[y1S,y6,y3,y2,y0,y1,y4],[y6,y3,y2,y0,yJ,y1,y4,y8],[y6,y3,y2,y0,yJ,y1,y4,yc],[ya,y6,y3,y2,y0,yJ,y1,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3:LN true stop_T 7 stop_d_7_3:=lSF (nl:=1552) (nx:=stop_x_6) (dH stop_P 921 19 [0x20fd4272fd3f222fd428cc0e0f570f91fc50fd139fd3f4fd3fa03fd40b0ec2ef700efc012e00e9110e211010e01107ef00fd4297e12ef40002e409900fd42afd,0x42b0e912e10e41e20e41fd42a020e2fd063090fd42b10ed2ef100e32e10efe0c60e2fd4290ef70c6eb009e00ebb50fd42a0e3fd42c20e72c7e000fd42d0e7fd4,0x2d0e2fd42e0fd42f0e12bfe00e0b3e10e0fd42d0e1b70fd42b0e1bfbf0fd42d00110020e0fd067090e32e10220e5220e3fd42c0110e1fd42d0fd1940b30010fd,0x1950b30077fd13ffd13f2fd430dbe0fd431dbe00e4fd13f07e0fd13fe007e0fd13f00fd432db99fd433dbc1fd431c1fd43400fd435fd4360e220e22209e00e0c,0x60e2c6c60e1fd4370e1fd438c6c60990e0cdfd439cdfd43acdcd009e00e190e52200220fd43b0e2fd1430e1fd143e00fd43c0e1fd43df3900f390fd43e00fd43,0xffd4400e1c10fd4410e02722fd4422e1fd443fd4442e200772e07fd13f7fd4377fd43c77fd445299fd4462fd447fd448fd449fd44a09900fcafcb0b1e02b1fd4,0x32b1e0fd44db1fd438b1fd43db1cacab1e0fd445b1e1f4bc1fd44fc1fd450c1b1e0fd4502299fd451fd4520e020fd4330e3fd43e0e0b90caca0e0fd44600fd45,0x3fcc0e1c10e4fd455fd451fd4560e22dada0202fd196e0cde12fd197fd1970f97e1fd447f97e12fd197e0fd44ffd197fd197fd453fd197c1a09900fd457c10fd,0x458b1fd198e02ac1c1a09b1e0fd431b1fd459b1fd439b1fd43ffd198b1b1fd448b1e3fd45a2afd45bc1c1fd45c009fd45d9900fd45efd45f00fd199e1fd19afd,0x19a0fd199e1fd19be32c1b109900fd460c10fd047fd047fd19ae0fd434fd19acdcdfd440cdcdfd19bfd449fd199fd199fd46102b1b1afd19cfd19cc1c1fd462a,0xe2fd19ce1fd463b1c1c109900fd464fd4650ae0fd43afd19caafd44afd450dbfccdbb90fd19dfd19d00c10090e0fd4350e2b9fd19d00fca0e5fd466fd45efd46,0x5fd4670e3b3e0c1e1220e0fd19ee10e4c1fd468c1fd469c10e0c10e1fd4360e3c1c10fcb00c1c1fd441c1fd46a0b5002fd4512c1fd45ec1fd46bfd46cc1fd46d,0xc1c1fd46efd465c1900b70fd45577fd19ffd19f0e6f147e2fd19fe3fd431fd46f00fd4700fd471fd4720fd473fd4740e2990e19e100f030e1fd4750e3fd475d0,0xc6fd439c6fd47690e090e29e00e8fd4770e0fd478fd4790e1f060e1fd47a0e1fd47a00fd43ffd47bfd47c0e0fd47d0e1b3e1fd47eb3e0fd19ffd19ffd47ffc,0x1fc10e377fd19fe07fd4757fd47a2fd4482fd48000fd4810fd4829fd4839f1b00fd484fd48500fd486f1db1b120fc12fd4872b1b12fd488f050fc1c1aa2fd489,0xf1cfd431fd486b1b1fd448b1fc1f37fd45bc1c1fd48afd48b099fc12fd46faafd480fd45bf37fd48cfd48df37f37ae3fd48ea20fd45bb1200209900fd48ffd49,0xae2fd46fafd476afd47bf37f37afd480fd487f37fd491f37fd47c0fd492f4c0022fd4910b3b3fd493b9fd45efd490b9fd47d0fd49400b50fc10b3b3fd495b3,0xe1fd478b3e00e0b70b3]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4:List (List Nat):=[[y6,y3,y2,y0,y1n,yJ,y4],[y6,y3,y2,y0,y1n,y4],[y3a,y6,y3,y2,y0,yJ,y4],[y6,y3,y2,y0,yJ,y1,y4,y2k],[y6,y3,y2,y0,y1,y4,y2k],[y23,y6,y3,y2,y0,yJ,y1,y4],[y23,y6,y3,y2,y0,y1,y4],[yD,y6,y3,y2,y1L,y0,y1,y4],[y6,y3,y2,y1L,y0,y1,y4],[y2u,yD,y6,y3,y2,y0,y1,y4],[yD,y6,y3,y2,y0,y1,y4,y2H],[y6,y3,y2,y0,y1,y4,y2H],[y2g,yD,y6,y3,y2,y0,y1,y4],[y2g,y6,y3,y2,y0,y1,y4],[yD,yk,y3,y2,y0,y1,y4],[yD,y3,y2,y0,y1,y4,yV],[yD,y6,y3,y2,y0,y9,y1,y4],[yb,yD,y6,y3,y2,y0,y1,y4],[yD,y6,y3,y2,y0,y1,y4,y8],[yD,y6,y3,y2,y0,y1,y4,yc],[ya,yD,y6,y3,y2,y0,y1,y4],[yf,yq,y2,y0,y1,y4],[yq,y3,y2,y0,y9,y1,y4],[yb,yq,y3,y2,y0,y1,y4],[yq,y3,y2,y0,y1,y4,y8],[yq,y3,y2,yt,y0,y4],[yq,y3,y2,y0,y1,y4,yc],[ya,yq,y3,y2,y0,y1,y4],[yq,y3,y2,y0,yi,y4],[yf,yk,y6,y2,y0,y1,y4],[yk,y6,y3,y2,y0,y9,y1,y4],[yb,yk,y6,y3,y2,y0,y1,y4],[yk,yy,y2,y0,y1,y4],[yf,yk,y2,y0,y1,y4],[yk,y3,y2,y0,y9,y1,y4],[yb,yk,y3,y2,y0,y1,y4],[y1H,yk,y3,y2,y0,y4],[yk,y3,y2,y0,y1,y4,y8],[yr,yk,y3,y2,y0,y4],[yk,y3,y2,y0,y1,y4,yc],[ya,yk,y3,y2,y0,y1,y4],[yx,yk,y3,y2,y0,y4],[yf,y6,y2,y0,y1,y4,yV],[y6,y3,y2,y0,y9,y1,y4,yV],[yb,y6,y3,y2,y0,y1,y4,yV],[y6,y3,y2,y0,y1,yV,y8],[y6,y3,y2,y0,y1,yV,yc],[y6,y3,y2,y0,yW,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4:LN true stop_T 7 stop_d_7_4:=lSF (nl:=1552) (nx:=stop_x_6) (dH stop_P 1169 52 [0xe2fd4700e0fd470fd47100f610e2fd4810e3fd481fd482fd1a0fd48afd1a0fd48c0e0990edfd4710ebf820e5fd4820e5fd1a0fd488fd1a0fd489fd1a00ef109,0xe0009e2fd4729fd4729b3f1eb3e2fd483b3e3fd483fd496fd1a1fd48bfd1a1fd48d0e0b3e0fd473fd494b3b3fd484b3fc100b3b3fd497b3090e0fd4730e2fd49,0x8de00fd4840e3fd49922fd45e2fd49a0e5b3e0fd497fd478b3b3fd474fd47eb3b3fd4850b3fd497b3b3fd49bb3fd479b3e42fd49cfd49020e5fd4970e1fd4740,0xe3dc00fd485fd4930fd4950b1fd0aadbfd463dbfd430fd431dbf2d0fd13eb1e7fd49db1dbf1fdbdb0b1e2fd49e2b1fd0aaafd463dbfd49fdbe0009900fd4a0fd,0x4a102fd4a20fd1a2c1afd1a2fd463dba0fd0ac0fd4a30fd4a4fd4730e0fd13e0e7f0700fd0ac0e3fd4a522fd4a02fd4a60fd4a70e8fd4a30fd4a80900fd1a3fd,0x4a300fd4a90fd4790e12fd4aafd46520e0b3e10e0fd4a30e2f2f00fd1a3fd4ab0fcd009e10e2fd1a4e1c6fd49dfd43ac60e09e10e690090e3f0f0e2fd1a40090,0x90e2fd1a5fd1a50e2fd4a40e0fd4730e0f150e2fd1a50e1fd4ad0fd4350fd4ae00fd4730e3fd4af0e1b122fd450c1fd432fd4310f08b1b1fd13eae02fd4a200f,0xd13ea2fd49f2a022fcc0fd4abb9fd4a0fd465b9fd433fd4adfd4350f2000b50fcd0fd4aefd4730e0fd13e0e1fd4a80900b7fd4a7007ba7babafd4b0bae200990,0xbae007e8d0007e1fd1a6fd4b1fd1a6fd4b2fd1a69900fd4b3fd1a600fd4b499f1bf1b0fd4b5fd4b600fd4b70e0f1bb1e6c6b1e0f38f21f38f38b1fd4b1b1e3f,0xd4b8bac1f38f38fd4b9f38fd4b9f38f38fd4baf05fd4bbf0509f05e10fd4bcfd4bd0fd4bef050ae4fd4bfaba0fd4b9b1c1c109900fd4c0fd4c10ae2c6aaf38f3,0x8afd4b2c1fd4b9c1f38fd4c2f38fd4c3f1cfd4c4f1c0eaf38f04f38f380fd4b30e1f38fd4c20e1c10e1b3b3fd4c5fd1a7fd4bcfd4c1fd1a7e0fd4c6fd1a7e10e,0x1b3e0c10efb0f400e9fd4b40e5fd1a8fd4bafd1a8fd4c3fd1a80e290ef40f2200fd4b50e3fd4c7bac1fd4bcc1fd4c80b3e0f9ab3e2fceb3e00e2b3e0f9ab3fd4,0xcbb3fd4ccb3e5c1fd4cdfd4c1c10e0b3e10e0f9a0e6f4100fd4b6fd4c500b3b3f9ab3efd0f42b3e5fd4b7b3e7fd1a9fd4befd1a9fd4c4fd1a90e4fd4c60e4fd4,0xce0e0fce0e4990d00fd4cfd0d0090e19020909e00e2fd4370fd1aa0fd4750fd1a40070e49090e1909fd438c60fd4390fd4d0b1f4eb1d09009900fd4d1fd43a00,0xd090aa0ef30fd4d2fd4d30e3d00e7fd1abfd4d4fd1abfd4d5fd1ab09e00e49e00e99d0e3fd4d6d0e2009d0e5090909099770e1fd1aafd4d7fd1aafd4d8fd1aa9,0xf1be0fd4d90fd4dafd1aa009f1be0fd4db0fd4dcfcf0e0f1bf1bfd4def1bb1b10909b1b1fd1acc6f9fc6c6fd4d4fd4d70fd4df0d00d0fd4e0d0b1b1c6e0fd4e1,0xc6fd4e1c6e1f05fd4e2f05e2fd4e3f0500fd4e4fd4e50f05fd4e60990fd4e700d0fd4e8d0d00fd4e1c6e00f1ce1fd4e9f1c00fd4eafd4eb0ae1c6c6fd4d5fd4d,0x8aac6fd4e1c6e1fd4ecc6f1cfd4edf1cfd4ee0eb900fd07bfd07b0efa0c6e10e2fd4d90e1c6e50eec6f83c6c60fd4da0e3c6fd4ecc60b3b30e0c60e0b300fd4e,0xffd1a7fd4e4fd4ebfd1a7e2fd4f0fd1a7e090e2c60edfd4f10e290ef80f300e5fd4db0e1fd1adfd4e2fd1adfd4edfd1ad0ef10f3100fd4dc0e5fd4f2d0b30c6f,0xd4e4c6fd4f3b30e0fd4f40e4fd4f500b3e00e1fd4f40b3e10e4c6fd4f6fd4ebc60e0b3e10e0fd4f40e4f2300fcf00b30fd4ef0b300fd4f40ef00b3b30e1b3b30,0xef70f240e5fd4de0e1fd1aefd4e6fd1aefd4eefd1ae0fd4f00e2fd4f50e0fd1410fd4f7fd141fd1410fd141e30fd1a50e5fd4f800fca20fd4f900fd484fd4fa0,0xe2fd4fb0e1f1b0e0fd4fcf320fd141fd4fd00fd45efd4fe0fd4fff050fd141fd50000fd501fd4650fd502fd503f1c0e2fd4ad0e4b90fd071f43fd071fd0710fd,0x4f800fd071fd5020e120e1fd4abfd4fdfd50400fd5050e520e0fd4ae0e4fd506f4500fd4f90e1fd507fd4fdfd50800fcd0e2fd5090e5fcd0e9fd4af0ebf4f0e5,0xfd4fb0e7fd1affd4fffd1affd503fd1af0e4fd5050e6fd5090e6]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5:List (List Nat):=[[y6,y3,y2,y3Z,y0,y1,y4],[y6,y3,y2,y0,y40,y1,y4],[y2h,y6,y3,y2,y0,y1,y4],[yf,yL,y6,y2,y0,y1,y4],[yL,y6,y3,y2,y0,y9,y1,y4],[yb,yL,y6,y3,y2,y0,y1,y4],[yL,y6,y3,y2,y0,y1,y8],[yL,y6,y3,y2,y0,y1,yc],[y6,y2,yv,y0,y1,y4],[y6,yv,y0,y1,y4],[y6,yy,y2,y0,y9,y1,y4],[yb,y6,yy,y2,y0,y1,y4],[y6,yy,y2,y0,y1,y4,y8],[y6,yy,y2,y0,y1,y4,yc],[ya,y6,yy,y2,y0,y1,y4],[y6,y2,yC,y0,y1,y4],[yf,y6,y2,y0,y9,y1,y4],[yb,yf,y6,y2,y0,y1,y4],[y1H,yf,y6,y2,y0,y1,y4],[yf,y6,y2,y0,y1,y4,y8],[y1v,yf,y6,y2,y0,y1,y4],[yf,y6,y2,yt,y0,y1,y4],[yr,yf,y6,y2,y0,y1,y4],[yf,y6,y2,yI,y0,y1,y4],[yf,y6,y2,y0,y1,y4,yc],[ya,yf,y6,y2,y0,y1,y4],[yO,yf,y6,y2,y0,y1,y4],[yf,y6,y2,y0,yi,y1,y4],[yx,yf,y6,y2,y0,y1,y4],[y6,y3,y2,y0,y9,y1F,y1,y4],[y1P,y6,y3,y2,y0,y9,y1,y4],[y1P,y6,y3,y2,y0,y1,y4],[y6,y1T,y2,y0,y9,y1,y4],[yT,y6,y2,y0,y9,y1,y4],[yb,y6,y3,y0,y9,y1,y4],[y6,y3,y2,yt,y0,y9,y1,y4],[yr,y6,y3,y2,y0,y9,y1,y4],[y6,y3,y2,yI,y0,y9,y1,y4],[y6,y3,y2,y0,y9,y1,y4,yc],[ya,y6,y3,y2,y0,y9,y1,y4],[yO,y6,y3,y2,y0,y9,y1,y4],[y6,y3,y2,y0,y15,y9,y1,y4],[y24,y6,y3,y2,y0,y9,y1,y4],[y6,y3,y2,y0,y1X,y9,y1,y4],[y6,y3,y2,y0,y9,y1,y4,yh],[y6,y3,y2,y0,y1,y4,yh],[yo,y6,y3,y2,y0,y9,y1,y4],[yo,y6,y3,y2,y0,y1,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5:LN true stop_T 7 stop_d_7_5:=lSF (nl:=1552) (nx:=stop_x_6) (dH stop_P 1181 30 [0xe8f39f84f39f390e2fd50a00f39fd50b0e1b9fd50cb9fd50db90eef5000fd50e0e3fd50f22fd50c2fd5100ecfd5110fd4790e42fd512fd50d20e0b3e10e1fd5,0x130e4fd43b00fd4770e3f8500fd514fd5150e1fd5130e0fd142e10fd516fd142fd1420fd142fd1420e0fd50a020fd50e0fd5140e3fd43c0fd47a0e4fd5170fd5,0x180e1fd50c0fd519fd43dfd43f0f630fd142fd51a00fd51bfd50d0fd51c00fd142fd51d0fd50b2fd51e0e220fd5150e0c10e0f39fd43ef39f39fd47c0e1b90e0,0xf39f51f39f390fd51700f39fd51e0e1fd51ab90e2fd5130e0fd51f00fd4410fd47d0e1fd52000fd2f500fd5180e1fd521fd51afd5220e37ef30fd4d27e42c9c9,0xf52c9e0fd523c9e09e00e1c9fd524c9e00c9e12209900fd525fd526009900fd527fd5280e37e9fd4d37e1fa6f52c9bb09900fd529fd52a009900fd52bfd52c0e,0x2b1e8fd4d4b1c9f52c9c92e3c9e0fd52dc9fd52dc9c909900fd52efd52f00ae42e1fd52db12209900fd530fd5310ae2fd4d5ac9fd523c9c92e0fd52d2c9fd532,0xc90ecc9fd524c9c9020e1c9fd5320e120e1fd533fd534fd52efd531fd5350e420eafd527fd52b0e0b50fd536fd537fc2e0fd52efc2fd5380e1fd5390e7fd5390,0xfd53a0fd53b0e52fd53cfd53120e0b3e10e0fd5390e5fd528fd52c0e0b700f25f25fd5330e1fd5390022fd4422e2fd4442e0b1fd47fb1fd0aab1fd4b0fd1b2fd,0x1b2fd4cffd4d6b1fd4f7b1fd5162e5fd53d2ea02e5fd53efd1b2fd1b2fd53ffd540fd541fd542fd543fd544fd1b2fd545fd1b22fd5462e1bbbbb12c9c9fd4452,0xfd4480fd547fd4b1fd4d72e0fd5482fd5482209900fd549fd54a02e1ae020fd54bfd44a0fd5482e009900fd54cfd54d02fd54e22fd53d2e0afd4b2fd4d82fd5,0x4822fd54f2e20e220fd1b30fd1b3e00e1202e00e2fd4d900220f1b002fd5502e1d2d202e1fd4462fd4b3fd4dafd4f8fd5170fca0fd5512fd54fb3b32e00e0fd5,0x52fd553fd554fd549fd54dfd555fd556fd55709092e30e220fd5580fd5590e3202e00e4220fd55a00f190fd53ef19e30f1b0e4fd4b40e0fd55b20f1b0090e3f1,0xbe00e19e00e1fd55c02090e3f9c0fd53ff9cf9c0e2fd4db00f1bf1b00f3a0fd540f3ae30f3af3a0e4fd55d20fd55200b70e3fd55e0e0b5fd55ffd541b5b50e1f,0xd4b5fd4dcfd4f9fd5180fd4840fd5602fd5492fd561fd55e0fd5620e0fd563fd5640909b7fd562b7e10fd565fd566fd567fd4fafd568072fd569fd54d20e0fd5,0x6a9f1bf1bfd56b0fd56cfd562b5b7fd56dfd542b7b70b7b7fd4b6fcffd553fd55a0fd562fd56e00f11fd5370e0fd56f0e0700fd570fd57100220b50e0f1bf1b0,0xfd57200f110fd543f11f110e4fd56e0e0ce0fd544cece00ce0fd5732020b30cece0e3fd4b70e0fd5740fd5752020b30fd55600fd576fd5770b30fd5630e7b30,0x20e2b3020b30b3e2f600fd545f60f600f60f600e1fd4defd55700b3fd564b3e2b1fd459fa1b1fd45ab12fd487c1c1fd578f05b122fd4500fd44dfd459b1fd2f7,0xb1fd0ddfd459b1e2fd0dde10b1ae022009900fd579fd4fe0b1b1dbdbfd486b1b1fd4d0fd4fcb1dbdbb1fd547b1e6fd4dfb1c9f52c9e02e2c9c9fd57ac9fd57ac,0x9c909900fd57bfd57c02fd57d2e1bbbbb1e1f4b2b1fd45ab1fd0ddfd4b8fd4e02e0fd57e2fd57e22fd57ffd1b4fd1b4fd580fd581fd582fd583fd584fd585fd4,0x50fd5862fd5872bb2e2fd0dffd0dffd4b9fd4e1fd52dfd548fd57afd57e22fd588fd589fd4baf860f19fd07bfd07b02b1fd58a22902fd4e2f100f9c09f330f3a,0xfd58bfd58c0f660b5b122fd58d0fd58e0c7c70fd58fb1b9f05fd590f460b7fd5910fd592b12b1fd59322fd59402f05fd595f160f110fd596fd4bbf870fd57f9f,0x502b1fd58afd07bfd07bfd4e3f670fd5800f05fa20fd581fd597fd5980fd304fd57bfd582b12fd588fd58db9fd598fd599b9fd0eafd0eafd451c7fd4bcfd4e4,0xfd4fdfd51a0fd45e0fd59ab8c7fa3c7c7fd52efd5490fd59b0202fd59c2c7fd588c7fd59dfd58cfd591b9b9fd59efd59f0909fd597fd599fd5a0b10f05fd5a1f,0xd306fd57cfd583fd589fd599fd5a20fd5a3fd5a4fd5a5fd4fefd5a60e02200bfe300fd5a79e0fd5a800fd599fd594f3df3dfd452bffd4bdfd4e5cfbff88bfbff,0xd52ffd54abffd589bfbffd58efd596]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6:List (List Nat):=[[y2s,y6,y3,y2,y0,y9,y1,y4],[y6,y3,y2,y0,y9,yi,y1,y4],[yx,y6,y3,y2,y0,y9,y1,y4],[yb,y6,y3,y20,y2,y0,y1,y4],[y6,y3,y20,y2,y0,y1,y4],[y2u,yb,y6,y3,y2,y0,y1,y4],[y1U,yb,y6,y2,y0,y1,y4],[yP,yb,y6,y2,y0,y1,y4],[y28,yb,y6,y3,y2,y0,y1,y4],[yb,y6,y3,y2,y1c,y0,y1,y4],[y2L,yb,y6,y3,y2,y0,y1,y4],[yb,y6,y3,y2,y0,y1,y4,yl],[y6,y3,y2,y0,y1,y4,yl],[yw,yb,y6,y3,y2,y0,y1,y4],[yw,y6,y3,y2,y0,y1,y4],[yb,y6,y3,y2,y1d,y0,y1,y4],[yb,y6,y3,y0,y1,y4,y8],[yb,y6,y3,y2,yt,y0,y1,y4],[yr,yb,y6,y3,y2,y0,y1,y4],[yb,y6,y3,y2,yI,y0,y1,y4],[yb,y6,y3,y2,y0,y1,y4,yc],[ya,yb,y6,y3,y2,y0,y1,y4],[yO,yb,y6,y3,y2,y0,y1,y4],[yb,y6,y3,y2,y0,yi,y1,y4],[yx,yb,y6,y3,y2,y0,y1,y4],[y6,y3,y2,y0,y1,y4,y8,y3O],[y5E,y6,y3,y2,y0,y1,y4],[y6,y3,y2,yI,y0,y1,y8],[y6,y3,y2,y0,y1,y4,y8,yc],[ya,y6,y3,y2,y0,y1,y4,y8],[ya,y6,y3,y2,y0,y1,y8],[y6,y3,y2,y2Y,y0,y1,y4],[y6,y3,y2,y0,y1,y4,y8,yh],[yw,y6,y3,y2,y0,y1,y4,y8],[yU,y6,y3,y2,y0,y1,y4],[y6,y3,y2,y0,yi,y1,y8],[yx,y6,y3,y2,y0,y1,y8],[y6,y3,y2,y0,y2v,y1,y4],[y6,y3,y31,y2,y0,y1,y4],[ya,y1v,y6,y3,y2,y0,y1],[y6,y3,y2,y0,y1g,y1,y4],[y6,y3,y2,y1a,y0,y1,y4],[y6,y3,y2,y0,y25,y1,y4],[y6,y3,y2,yI,y0,y1,yc],[y6,y3,y2,y0,y1,y4,yc,y2k],[y2t,y6,y3,y2,y0,y1,y4,yc],[y2t,y6,y3,y2,y0,y1,y4],[y6,y26,y2,y0,y1,y4,yc]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6:LN true stop_T 7 stop_d_7_6:=lSF (nl:=1552) (nx:=stop_x_6) (dH stop_P 894 73 [0xfd5a9b12b1fd593fd5aafd594f05fd5abfd3080fd5840fd5a2fd4befd3090ce2b1fd5ac20fd5adfd5ae090fd59e00b30b3fd4e6fd30ab3f6009fd59f0afd462a,0xfd5afafd585a2ae0fd462f37f37afd4a2afd4d1afd51cae3fd5af2f37f37afd54bab1ae2209900fd501fd5b00fd585f37fd5b1f370a2fd49fc1fd462aafd0f2f,0xd4502e0ae0c9fd5232e00ae0fd586b12209900fd5b2fd5b30afd4e72fd5862c9fd5b4c92aa2fd5b522fd53d2c9c92e1afd5affd0f2afd5872bb22fd5b6fd1b5f,0xd1b5fd5b7fd5b8fd5b9fd5bafd5bbfd4bffd4e82fd58722fd5bc29fd5bdfd07b0fd5b6f1c00fd5b790f1cfd4e92abffd5bebf0fd5b8fd5bf0fd5b2fd5b9fd5bf,0xfd5c00a2fd5c1fd5882f01f01fd4c0fd4eafd500fd51d0fd5010fd5c2c7c7fd530fd54cfd1b6e0fd5c30202fd5c42c7e3fd5c5fd5c6c7e00fd5c7fd5c80909bf,0xfd5c00fd5c9afd5cab9f1cfd5cbfd5b3fd5bafd5c0fd5cc0fd5cdfd5cefd5cffd465fd5d00e0220fd5d1bfb9b90fd5d29e0fd5d300fd5c0c7f0cf0cfd4c1fd4e,0xbbfbffd531fd54d0fd5bbc70fd5cc2afd5d42fd5d5fd5b1fccfd5b42fd5bc2d222b3e0fd5c1fd5d5b3b3fd588fd5d4b3b3fd0fbfd0fbfd4c2fd4ecfd502fd51e,0xfd532fd54ffd5d6fd5d7b9fd588fd5d8b9fd5d9fd5da220f19029090fd4c3fd5bd2fd07b2a0f9cfd4ed0f3a02bfbffd5c50fd5be2fd5d60b5b9a2fd5882bfe00,0xfd5dbafd5ca2f1cfd5dc0b7fd5c60fd5d7c7fd5dda2afd5d42f1cfd5de0f110ce0fd5dffd5e0090fd5c70fd4c42afd5e12fd5d90b30b3b3f60fd5c80fd4eefd5,0xdab9e0fd30b00b3c1c1b90e6b9fd5e2b9fd5e3b90e6f39f39fd4920e2f39f390fd5510e8fd080fd30dfd080fd0800fd5520020fd080fd5d60e2bf0e0b9fd58cb,0x9f69022fd5e4b9b9bfbfc7c7bffd5e50fd5e62b302c7bfbff89bf00b9b9fd5e7fd5e8fd5e9fd4abfd5eab9fd5ebbfbf0e0fd5ecfd5ed0fd5ee2fd591bfe0fd10,0xafd10afd455bffd4c5fd4efd5bffa4bfbffd533fd553bffd5d7b3e1b9fd591fd5efb9fd10bfd10b0fd5f00b9fd1a7e2202fd534fd5542020b9e0bf09900220b9,0xb9fa502fd5e4b9b9bfbffd5f10fd5e6b30c7c7fd312b9e1fd5f2fd5f3b9b90e0b92e0b9002b9b900b9e0c70b99e0b90e0b9b922b9b9fd10efd10efd456b9fd1a,0x7fd1a7fd504fd1a7f98b9f53b9b9fd535fd555b9e0fd5d8b9b9fd5efb9b9fd1a70e5fd4c60e0b9fd314b9b90fd5560e1b9fd5d9b9e12b3e10e1fd5f4b30fd59e,0xb9b900b90b30e420b3e00e0220e5fd4f00fd088fd315fd088fd0880fd557fd088fd5da0e2b3fd59ffd1a7e20e7c7c70e1fd5580e3fd5f52c7e30e1fd5f60e6fd,0x5f60edbfbf0e1fd5592bfe00e7bfbf0e1fd5f70fd5f80fd5f900220e0b30e1bffd5f60e2bfbf0fd55a0e8fd07ef6cfd07efd07e0fd55b0e1fd07efd5bdfd07e0,0xe292920ef20fd4f1fd07ffd07f00cd20e2fd55c00fd58afd07ffd07f0e029920e6f1c0eab9fa8b9b90fd55d0e1b9fd5beb9b90e1b92bfbf0ebf6d00fd55e0fd5,0xfafd58cfd5fb0fd5fc0e0fd5fdfd5fe00fd5200fd4980fd4990b500b3fd495b3b3b50fcd0fd506fd49800fd11ffd4980e2fd11fe12fd5fffd46b20ebfd46a0fd,0x4940e2fd32d00fd5600e8fd600fd6010e0b5e1fd1b7fd602fd1b7fd60300fd6040e7fd604]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7:List (List Nat):=[[yX,y6,y2,y0,y1,y4,yc],[y6,y3,y2,y0,y1,y4,yc,yh],[ym,y6,y3,y2,y0,y1,y4,yc],[ym,y6,y3,y2,y0,y1,y4],[ya,y6,y3,y2,y0,y1,y4,yc],[ya,y6,y3,y2,y0,y1,yc],[y6,y3,y2,y0,yi,y1,yc],[yx,y6,y3,y2,y0,y1,yc],[ya,y6,yn,y3,y2,y0,y1,y4],[ya,yn,y3,y2,y0,y1,y4],[y6,yn,y3,y2,y0,y1,y4],[yn,y3,y2,y0,y1,y4],[y2g,ya,y6,y3,y2,y0,y1,y4],[ya,y2i,y3,y2,y0,y1,y4],[ya,y6,y3,y2,yj,y0,y1,y4],[y6,y3,y2,yj,y0,y1,y4],[yw,ya,y6,y3,y2,y0,y1,y4],[ya,y6,y3,y2,y0,yN,y4],[ya,y6,y3,y2,y0,yg,y4],[y6,y3,y2,y0,yg,y4],[ya,yO,y6,y3,y2,y0,y1],[y2U,y3,y2,y0,y1,y4],[y6,y3,y2,yA,y0,y1,y4],[y6,y3,yA,y0,y1,y4],[y6,y3,y2,y1q,y0,y4],[y6,y3,y2,y0,y1,yQ,y4],[y6,y3,y0,y1,yQ,y4],[y6,y3,y2,y0,y1,y2l,y4],[yu,y6,y3,y2,y0,y1,y4],[yF,y2,yv,y5,y0,y1,y4],[yb,y3,yv,y5,y0,y1,y4],[y3,yv,y5,y0,y1,y4,y8],[y3,y2,yv,y5,y0,y1,y4,y1O],[y3,y2,y5,y0,y1,y4,y1O],[y1u,y3,y2,yv,y5,y0,y1,y4],[y1u,y3,y2,y5,y0,y1,y4],[y3,y2,yv,y5,y0,y1,y4,yc],[ya,y3,y2,yv,y5,y0,y1,y4],[yF,yv,y5,y0,y1,y4],[y3,yv,y5,y0,y1,y4,y1O],[y1u,y3,yv,y5,y0,y1,y4],[y3,yv,y5,y0,y1,y4,yc],[ya,y3,yv,y5,y0,y1,y4],[y45,y3,y2,y5,y0,y9,y1,y4],[yb,y45,y3,y2,y5,y0,y1,y4],[yb,y3,y2,y5,y0,y1,y4,y5T],[ya,y3,y2,y5,y0,y1,y5T],[y4R,y2,y5,y0,y1,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7:LN true stop_T 7 stop_d_7_7:=lSF (nl:=1552) (nx:=stop_x_6) (dH stop_P 1023 33 [0xb5fd605fd606b5b50e1fd4c7fd4f2fd507fd5210fd4990fd11f2fd6072fd608fd5fa0fd6090e0fd60afd60b0b30b3b7fd609f6efd602fd6070b5c7fd59db9fd5,0x91fd58eb90b52fd603fd608fd59dc7fd60c0fd60dfd46b0fd60e002fd60f220fd59dc7e00209900c7bfbffd121fd121fd4c8fd4f3fd508fd522c7c7fd538fd56,0x1fd58dc7fd5e4c7fd5fbfd60cfd610fd611fd61200b300b70e0fd613fd614fd615fcdfd6160e0fd617fd6180fd6190e0f3cf3cf9afd4f4f6ffd42dfd539fd562,0xfd604fd609fd591fd60c0e5fce00f5500fd5630e2fd60a00b30fd59efd6100fd61ab30e3fd61b0b30e4b3e00e0b3e5fd4f5fd333b3b3fd564b3fd60bfd59ffd6,0x110b3e00e0b3b3fd4a9b3e00fd6140e1fd128f5e0d1fd61cfd61dd10e0fd61eb3fd61fb3fd6200fd621fd613fd612fd6150e1fd334fd42efd53afd565fd5e7fd,0x5f80fd613fd62200fd4a90e0fd46c0d10fd4780fd4a80e92fd46efd62320e9fd33500fd566fd5e80fd6140e0fd128f5e00d1fd624fd625d1fd511fd4780e1b3b,0x30e0fd626fd49b00f5efd3360fd42fd10fd53bf5e0f5efd5670e5d1fd58fd1fd5dbd1b3b300fd5e5fd5e9d10fd5f90b3b300fd612fd615fd1280fd6270e2fd62,0x80b30fd4a7fd4a90b30fcdfd6280fd4790e1c1fd629fd62ac10e0b3e10e0fd6160e2f7000fd568fd5ea00fd61600fd61cfd629bffd5d1bffd62bfd62cfa9fd5e,0xbfd591bff80f80fd46dbf0fd46e0fd62dfd4cdfd4f6f0bbff8dbfbf0202fd53cfd569bffd5d1bffd5cafd5e6bfe1009900c7bfe0fd62e0b9b30fd5c6fd61dfd6,0x2afd5d1bffd62ffd6300fd61eb3fd61fb3e5fd1bafd62bfd62ffd1ba0e2fd617b3e2faab3b3fd56afd5ecb3b3fd617b3e0fd6200fd6210e5fd1bbfd62cfd630f,0xd1bb00b3e0fd6180fd6190e1fab00fd56b00fd5ed00fd6180ef70f340e5fd56c0e7fd1bbfd590fd1bbfd5dcfd1bb0e2fd5ee0e6fd6190e4fd6310fd5fefd6220,0xfd6270e2b30e5fd632fd6330e0fd5fc0e3f5600fd56e0efa0fac0e5fd56f0e5b9fd592b9fd5ddb90ef11b9fad0e3b920e2fd57000b9fd593b9fd5d4b90e42c7b,0x920e6fd6320ef90fd6340e5fd5710e5b9fd635b9fd5d4b90ecfd6330efc0f8e0e9fd5720e5b9fd595b9fd5deb9e10ef80b9f350e2fd57400b920e1b9fd5acb9f,0xd5e1b90e6b9fd5adfd5e0b9b90eff0fd5750e3fd6360e8b9fd637fd638b9b90ef70f8f0e2fd5760e3fd63922fd5ad2fd63a0ecfd63b0fd63c0e5fd63d0202fd6,0x3efd5e020e0b3e00e1fd61a0e8fd4ce00f570e2fd57700b30fd5f400b30e0fd61a0eb7e62bb2fd63f20e4220e2fd6402bbbbae01b12e10ae02209900fd641fd6,0x420aafd523ae0fd63fc3e111afd1bc0e1fd5240e5c320e1fd6430ecfd644fd645f95fd642fd6460e42fd5250010e6110ea1e20e4120e3fd089090fd526fd6430,0x10010220e710bcbc0e01e30330e0110e1110e010e111fd527f7ff7ff95f7ffd647f7f01211fd648202fd649fd64221224fd089090fd528f5ffd6440b710ea70e,0xcbbbb220ef41fd5290e5fd3a8b80e1fd64a0e7fd64bbbf95bbfd6460e4fd64a0fd64c0bbbb0e3fd1bde10e0fd3c6c3c3fd64d0b3e10e0fd64a0e2fd52a0e1fd3,0xc7cf0e0fd64a0e1fd64e0e0fd52b0e5fd3c8f7f0fd64ec3f95c3fd64f0e5fd6500e7fd6500fd6510bbbb0e0fd3c6bbbbfd6520fd1bee10e3b3e10e0fd6500e0f,0xd52c0e1fd3c9f5ffd64b0e1fd6500e0302fd346fd1bf090520fd1c001101e2010fd1c1fd1c10e1110e0330e110e13302fd653fd654207e40990011007e0211fd,0x6550990011007e5fd1c2e2019001e00e1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8:List (List Nat):=[[yb,yy,y2,y5,y0,yB,y1,y4],[y1h,yy,y2,y5,y0,y1,y4],[yy,y2,y5,y0,y1m,y4],[y29,yy,y2,y5,y0,y1,y4],[yF,yy,y2,y5,y0,y9,y1,y4],[yb,yF,yy,y2,y5,y0,y1,y4],[yb,yy,y2,y5,y0,y1,y4,y2b],[yy,y2,y5,y0,y1f,y4],[yb,yy,y3,y5,y0,y9,y1,y4],[yy,y3,y2,y5,y0,y1,y4,yh],[yo,yy,y3,y2,y5,y0,y1,y4],[yb,yy,y1k,y2,y5,y0,y1,y4],[yy,y3,y2,y5,y0,y1,y4,yl],[yw,yy,y3,y2,y5,y0,y1,y4],[yb,yy,y3,y5,y0,y1,y4,y8],[ya,yy,y3,y2,y5,y0,y1,y8],[yy,y3,y2,y5,y2Y,y0,y1,y4],[yU,yy,y3,y2,y5,y0,y1,y4],[y2W,y3,y2,y5,y0,y1,y4,yc],[y2W,y3,y2,y5,y0,y1,y4],[ym,yy,y3,y2,y5,y0,y1,y4],[ya,yy,y3,y2,y5,y0,y1,yc],[ya,yy,y17,y2,y5,y0,y1,y4],[yy,y3,y2,yj,y5,y0,y1,y4],[y1h,y3,y5,y0,y9,y1,y4],[y3,y2,y3c,y0,y9,y1,y4],[y3,y2,y5,y0,y1m,y9,y4],[yb,y3,y2,y3c,y0,y1,y4],[yb,y3,y2,ye,y0,yB,y1,y4],[yb,y3,y2,y5,y0,y1m,y1,y4],[yb,y3,y2,y5,y0,y1m,y4],[y29,yb,y3,y2,y5,y0,y1,y4],[y7j,y3,y2,y5,y0,y1,y4],[y1h,y3,y5,y0,y1,y4,y8],[y1h,y3,y2,ye,y0,y1,y4],[y1h,y3,y2,y5,yt,y0,y1,y4],[yr,y1h,y3,y2,y5,y0,y1,y4],[y1h,y3,y2,y5,yI,y0,y1,y4],[y1h,y3,y2,y5,y0,y1,y4,yc],[ya,y1h,y3,y2,y5,y0,y1,y4],[yO,y1h,y3,y2,y5,y0,y1,y4],[y1h,y3,y2,y5,y0,yi,y1,y4],[yx,y1h,y3,y2,y5,y0,y1,y4],[y3,y2,y3c,y0,y1,y4,y8],[y3,y2,ye,y0,yB,y1,y4,y8],[y3,y2,y5,y0,y1m,y4,y8],[y29,y3,y2,y5,y0,y1,y8],[y3,y2,y5,y0,yB,yi,y1,y8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8:LN true stop_T 7 stop_d_7_8:=lSF (nl:=1552) (nx:=stop_x_6) (dH stop_P 611 126 [0xfd656fd655afd657aa220e321ae021e1afd1c30e920e9211fd6570ef21fd658110e2220e020010e011b111bb229002afd63f20afd6590e920e9211fd6590ef21,0x52bb2e0fd52df954fd65af71fd52e20f7f022020fd010090fd388414f72fd52ff5f220bbfd640afd641441011fd65bfd5301e122020fd010090fd6424fd53142,0xd2014fd532fd65c02fd644414f90fd533f5ffd64544202fd53420fd65d200fd0100902fd6464f48fd535fd65c4d40e0fd53611fd65e1e00e12fd65ffd64820fd,0x1c4e10ecfd34b0e0fd53700110e4fd65e0e04fd6484200fd6474fd538f7f00fd650f12fd65efd539020fd1c50b30fd65110fd64940202fb120fd53cf5ff5f221,0x122112e21e122b2e212e1110102e5121011b1b1b2e401e02e1110102e5121b2b2011fd09e22011b201e002e0110ae0220990011022a2212211afd660fd661afd,0xfcfd662fd0fcfd0fc9900990ac8fd662fd1c602e0110fd09efd09e0220b2b20011022fd6572212211fd663fd1c6101010112e0120bcbc01e23302e311fd664f,0xd1c722113e02e002e31e02fd665fd1c81e1fd6661e00ae0b2b20ae3503300fd1c9fd664fd1c9e2abab2b2fd665fd09cad0fd667fd098fd668fd098029003b2b2,0xfd667b22252a02101e04002a21e0020fd6692fd097afd098fd66a1122a2afd66b2fd097afd098fd66c02fd66d203fd66e2fd666fd668030310e22e310e120e71,0xe20e425fd6650fd107033fd66f8b2fd664b2fd670090e22e310e120e71e20e42211233002e61e0221b3e1fd66ffd1ca115fd6662b3b3fd10ffd6700fd67103]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9:List (List Nat):=[[y3,y31,y2,y5,y0,yB,y1,y4],[y3,ybj,y2,y5,y0,y1,y4],[ya,y1v,y3,y2,y5,y0,yB,y1],[y29,y1v,y3,y2,y5,y0,y1],[y7h,y3,y2,y0,y1,y4],[y3,y2,y3c,y0,y1,y4,yc],[ya,y3,y2,y3c,y0,y1,y4],[y3,y2,ye,yt,y0,yB,y4],[ya,y3,y2,ye,y0,yB,y1,y4],[y3,y2,ye,y0,y1m,y4],[y29,y3,y2,ye,y0,y1,y4],[y3,y2,ye,y0,yB,yi,y4],[y3,y2,y1a,y5,y0,yB,y1,y4],[ybk,y3,y2,y5,y0,y1,y4],[ym,y3,y2,y5,y0,yB,y1,y4],[y3,y2,y5,y0,y1m,y4,yc],[y29,y3,y2,y5,y0,y1,yc],[y3,y2,yj,y5,y0,yB,y1,y4],[y3,y2,y5,y0,yB,yg,y4],[ya,y3,y2,y5,y0,y1m,y4],[y3,y2,yA,y5,y0,yB,y1,y4],[y3,yA,y5,y0,yB,y1,y4],[y3,y2,y5,y1q,y0,yB,y4],[y29,yO,y3,y2,y5,y0,y1],[y3,y2,y5,y0,y7S,y1,y4],[y3,y2,y5,y0,y1m,y7S,y4],[y3,y2,y7i,y0,y1m,y4],[y3,y2,y5,y0,y1m,y3V,y4],[y29,y3,y2,y4S,y5,y0,y1,y4],[y3,y2,y4S,y5,y0,y1,y4],[y3,y2,y5,y0,yB,y1,yQ,y4],[y3,y5,y0,yB,y1,yQ,y4],[yu,y3,y2,y5,y0,yB,y1,y4],[y4I,y3,y2,y5,y0,y1,y4],[yf,y2,y32,y5,y0,y1,y4],[y3,y32,y5,y0,y9,y1,y4],[y3,y32,y5,y0,y1,y4,y8],[y3,y2,y32,y5,y0,y1,y4,y7T],[y3,y2,y5,y0,y1,y4,y7T],[y7U,y3,y2,y32,y5,y0,y1,y4],[y7U,y3,y2,y5,y0,y1,y4],[y3,y2,y32,y5,y0,y1,y4,yc],[ya,y3,y2,y32,y5,y0,y1,y4],[yf,y2,y5,y0,y5U,y1,y4],[yb,y3,y2,y5,y0,y5U,y1,y4],[yf,y2,y5,y0,y1,y4,y3R],[yb,y3,y2,y5,y0,y1,y4,y3R],[y3,y2,y5,y0,y1,y3R,y8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9:LN true stop_T 7 stop_d_7_9:=lSF (nl:=1552) (nx:=stop_x_6) (dH stop_P 747 121 [0xe0fd11200330e52e20ef50fd113032e10e42110e020efe0d0e6fd1cbb2b2fd6600ef5010e312211fd6720e51e10e4110e02fd67312010fd011fd0110e310990,0xe0110e0110e11e00e2b20b25b2b2fd667b20e6b2bd09e10e5fd1cc00900fd116030ecbae60e1fd1cdb2b2fd6620efa030ec5fd674fd66450e6b3e10e0b2b20e0,0xbae0fd66f0e1b3b2b20e4d9e05d9d9fd66800fd6700e4d9bd0e4fd675b2b20e1d90fd6760e4cd3250fd119050e12fd677120ef10110e011400fd678fd672fd12,0x1fd67988fd67a0e010e312211fd6790e51e10e41e3032200b5b51e1211fd67ab2e14fd6694220fd673f80fd67b80e2101811fd66a10e41d70e11e00e01030e62,0xfd67b12010fd09efd09e0e310f29f290e0110e0110e11e0411fd66b422a0fd135033fd67c0e2101411fd67d0e31fd1350e2110e01030e211fd67e10e4101411f,0xd66c0e51fd1360e3130e31e20e02200fd67cfd67e0e21e00e010e22e30e020e6b2bc0031310b2e0002e00e62e50eab2fd09e0b2e40ef30bae60e1fd1ceb2b2fd,0x6630ef50990ec10e312211c2e00e31fd09e001e101e6211002e2fd658221e00bcbc00110033002e0fd674fd1cf5d3d3fd66e0fd1370342fd66d20e2d3e00e3fd,0x1d0fd1d00e5b3e14d3fd67fd30e1fd0110e3fd139fd67500330e02fd680fd66d20e8b3eacee0b30fd6710e0fd6760011b2b2002e40e01e1002200117fd1d122b,0x1e0101e0221102201b2e210e2100210e1110e51e00e0200100fd0a2090e010eb1bc1e10e3130120e1110010220e721e10e0110e0110e121e04212fd68122fd67,0x712fd0a209011fd1d20e090909090e27701e7023090ab7e0010101010e27701e100fd6820e11001101ac8fd68350e2100110e1110e41e000fd6840e31]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10:List (List Nat):=[[y3,y2,y5,y0,y1,y3R,yc],[y3,y2,y5,y0,y3K,y4],[y2f,yb,yf,y2,y5,y0,y1,y4],[y2f,ym,y3,y2,y5,y0,y1,y4],[y2f,y3,y2,yj,y5,y0,y1,y4],[yp,y2,yC,y5,y0,y1,y4],[yb,y3,yC,y5,y0,y1,y4],[y3,y2,y5,y0,y1,y4,y4J],[y3,y2,yC,ye,y0,y1,y4],[y3,y2,yC,y5,yt,y0,y1,y4],[yr,y3,y2,yC,y5,y0,y1,y4],[y3,y2,yC,y5,yI,y0,y1,y4],[y3,y2,yC,y5,y0,y1,y4,yc],[ya,y3,y2,yC,y5,y0,y1,y4],[yO,y3,y2,yC,y5,y0,y1,y4],[y3,y2,yC,y5,y0,yi,y1,y4],[yx,y3,y2,yC,y5,y0,y1,y4],[y4o,y3,y2,y0,y1,y4],[y1p,y3,y2,y0,y9,y1,y4],[yb,y1p,y3,y2,y0,y1,y4],[y1p,y3,y2,y0,y1,y4,y8],[y1p,y3,y2,y0,y1,y4,yc],[ya,y1p,y3,y2,y0,y1,y4],[y3,y2,y7l,y5,y0,y1,y4],[y3,y4p,y2,y5,y0,y9,y1,y4],[yb,y3,y4p,y2,y5,y0,y1,y4],[yb,y3,y2,y5,y0,y1,y4,y27],[y2Z,y3,y2,y5,y0,y1,y4,y27],[y2Z,y3,y2,y5,y0,y1,y4],[y3,y2,ye,y0,y1,y4,y27],[y3,y2,y5,yI,y0,y1,y27],[ya,y3,y2,y5,y0,y1,y27],[y3,y2,y5,y0,yi,y1,y27],[yx,y3,y2,y5,y0,y1,y27],[yf,y2,y12,y5,y0,y1,y4],[yf,y2,y5,y0,y3V,y1,y4],[yf,y2,y5,y0,y1,y4,y5V],[yf,yp,y2,y5,y0,y9,y1,y4],[yb,yf,yp,y2,y5,y0,y1,y4],[yf,yp,y2,y5,y0,y1,y4,y8],[yf,yp,y2,y5,yt,y0,y4],[yf,yp,y2,y5,y0,y1,y4,yc],[ya,yf,yp,y2,y5,y0,y1,y4],[yf,yp,y2,y5,y0,yi,y4],[yf,y2,y2a,y5,y0,y1,y4],[yf,y2,y5,y0,y3i,y1,y4],[yf,y2,y5,y0,y4a,y1,y4],[y2c,yb,yf,y2,y5,y0,y1,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10:LN true stop_T 7 stop_d_7_10:=lSF (nl:=1552) (nx:=stop_x_6) (dH stop_P 753 42 [0xe010e011fd6850e31e100fd6860e310ecfd6820e9fd1d311fd6830e3fd6840ef50fd6860e42fd6550202fd685401fd68144fd67704fd0a9fd0a9b1e3fd4b0b1,0xe02e1fd6872e002322b1fd1d4fd688fd0abfd689fd0ab2e0fd68a212e3fd1d5fd53dfd1d5fd1d5fd6872212211fd68bfd1d52e612e01fd68cfd1d6e21e3fd68d,0x1011311b1e5fd4b0b1e0bae0fd0b5fd68b0b1e25003300fd68cfd1c90b1d0fd68efd0abfd68ffd0abfd53efd688055030fd68efd69022902fd53ffd540211010,0xfd5412fd69121102b10402fd0aab1fd0abfd692fd542102b1fd69322fd65f02fd0aab1fd0abfd694fd543fd544fd689fd69522fd6962030fd68d0fd68f0302fd,0x54510ef60d0d00edfd1d7fd697fd1d7fd698fd1d709e00e49e00e822b1e4fd697b12bb2e6fd6992fd6992209900fd69afd69b00ae4fd6992e009900fd69cfd69,0xd022afd6982e0fd69922fd69e2e00e82d20e32fd69e0e120e1fd69ffd6a0fd69afd69dfd6a10e420e7b50e22fd69a2fd6a200fd6a30e7fd6a30fd1d80fd1d80e,0x52fd6a4fd69d20e0b3e10e0fd6a30e2b70fd69f00fd6a30e7fd6a52e10e4fd1d9e1cd11a0e12e00e4fd0f300bbfd6a52b1c501190995a090ac810a00421e0022,0x1102e0110bcbc0a00fd6a6033002e5112122fd6a7fd1dafd6a8fd6a9fd6aafd6ab0e6fd1dbfd1dbfd68cfd1dbfd6a70e4b3b3fd6acb3e3fd6adb3e00e2b3e0ba,0xe221fd6a80e010e01e1221121e40fd6ae21e00b7b71fd6a9fd6acfd1dc1e10e5202b30fd68dfd6aa00fd6ad0e0fd6af110e2b4b4110e120110e122001fd6ab0,0xe01e2012e40e077fd6b02e10fd6b127e0fd1ddfd1dd112e2117fd1ddfd6b2fd1defd6b3fd1defd1df7e31c2017717b2e621e3fd1e00e0101010e477001e00e32,0x20e0bbfd6b4fd6b0fd4b1110920b4090fd687fd4b2d2fd6b1fd4b3112fd6b509b2b2fd688f19e1020e0fd6b20e0fd4b40e120e0110e12090e0fd4b511fd6b609,0xb40fd0ae090fd4b6ce0fd689cee10e020cecefd6b30e0fd4b700110020e5202fd6b500fd6b7fd6b60e02e40e21e1001100227fd1e1fd1e27e31fd6b8017717b2,0xe1110fd6b91e1cee0090909090e27701e7fd6ba110]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11:List (List Nat):=[[yb,yf,y3,y5,y0,y9,y1,y4],[yf,y3,y2,ye,y0,y9,y1,y4],[yf,y3,y2,y5,y0,y1,y4,yh],[yo,yf,y3,y2,y5,y0,y1,y4],[yb,yf,y2z,y2,y5,y0,y1,y4],[yf,y3,y2,y5,y0,y1,y4,yl],[yw,yf,y3,y2,y5,y0,y1,y4],[yb,yf,y3,y5,y0,y1,y4,y8],[yb,yf,y3,y2,ye,y0,y1,y4],[yf,y3,y2,ye,y0,y1,y4,y8],[yf,y3,y2,y5,yI,y0,y1,y8],[ya,yf,y3,y2,y5,y0,y1,y8],[yf,y3,y2,y5,y2Y,y0,y1,y4],[yU,yf,y3,y2,y5,y0,y1,y4],[yf,y3,y2,y5,y0,yi,y1,y8],[yx,yf,y3,y2,y5,y0,y1,y8],[y7m,y3,y2,y5,y0,y1,y4],[yf,y3,y2,y5,y0,y2v,y1,y4],[yf,y3,y31,y2,y5,y0,y1,y4],[ya,y1v,yf,y3,y2,y5,y0,y1],[yf,y3,y2,ye,yt,y0,y4],[yf,y3,y2,ye,y0,y1,y4,yc],[ya,yf,y3,y2,ye,y0,y1,y4],[yf,y3,y2,ye,y0,yi,y4],[yf,y3,y2,y5,y0,y1g,y1,y4],[yf,y3,y2,y1a,y5,y0,y1,y4],[yf,y3,y2,y5,y0,y25,y1,y4],[yf,y3,y2,y5,yI,y0,y1,yc],[ym,yf,y3,y2,y5,y0,y1,y4],[ya,yf,y3,y2,y5,y0,y1,yc],[yf,y3,y2,y5,y0,yi,y1,yc],[yx,yf,y3,y2,y5,y0,y1,yc],[ya,yf,y1Q,y2,y5,y0,y1,y4],[yf,y3,y2,yj,y5,y0,y1,y4],[ya,yf,y3,y2,yM,y0,y1,y4],[ya,yf,y3,y2,y5,y0,yN,y4],[ya,yf,y3,y2,y5,y0,yg,y4],[yf,y3,y2,y5,y0,yg,y4],[ya,yO,yf,y3,y2,y5,y0,y1],[yf,y3,y2,yA,y5,y0,y1,y4],[yf,y3,yA,y5,y0,y1,y4],[yf,y3,y2,y5,y1q,y0,y4],[y3,y2,y5,y0,y1,y79,y4],[yf,y3,y2,y5,y0,y1,yQ,y4],[yf,y3,y5,y0,y1,yQ,y4],[yf,y3,y2,y5,y0,y1,y2l,y4],[yu,yf,y3,y2,y5,y0,y1,y4],[y3,y12,y5,y0,y9,y1,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11:LN true stop_T 7 stop_d_7_11:=lSF (nl:=1552) (nx:=stop_x_6) (dH stop_P 613 82 [0x2e1fd0dffd699c3fd5485f0afd0e0b1fd6bbf0afd4b1f0a0094b8fd0eafd69afd65db8fd549b80041020f280904cff3dfd69b14cffd54a202fd68af01fd69c14,0x2010fd54c1e100220f28090f0cfd69dfd54d2e00fd0fbfd69e14fd54fae05ba0fd68b5fd0fcafd4b25fd15dfd10708fd68cba8fd15dfd4b3fd15d0fd6bc094fd,0x15efd108014fd15efd552fd6bd24d5fd10afd69f14d5fd553fd10bfd6a02010fd5541e0fd65a200f2809024f98fd10efd6a1f98fd55515fd164fd10f030fd68d,0x4fd164fd556fd6b52b3fd6bcb35fd166fd110014fd166fd5570e12e10ed2e50e0fd6be00fd1110e0fd558110e2fd1120020fd5590fd6be0fd1130fd55ab2b25f,0xd68ef7d50f7d0bdbd0eaf7d0e0fd4b40e2b20e6900fd11500fd4b5b2b2fd6bf090e1ba0fd1e3090fd1160fd6ac0fd4b6d9e0fd68fd950d90bdbd0e7d90fd6ad0,0xe1d90e0fd4b70e0d9d90e4fd6bc0e3fd6c0fd6bf0e05fd17efd1170255cdfd17efd55bfd17e0fd69055925fd119002fd55c4fd181fd11a02114fd181fd55dfd1,0x810fd11b00fd55efd6c1200220fd6914fd121fd6a2fd561fd6c20f3cfd6a30fd562fd1240300fd563fd6b6fd6bf9fd12500fd564002fd1e40901fd5684f0bf0b,0x44fd6c3f80fd6a4f0bf0b0fd5690e1fc90f2890fd1e5010fd5681300fd1899fd1e690fd130b313fd56a0e1dd0fd1e709fd6c2d7010fd56b118fd692dd80fd1e7,0xe10e7dd0fd6ae0e1dd0e0fd56c0e010e3fd6bd0e0fd6c20fd6c10fd65efd6c4fd1330fd56e4fd693f2744fd65f24fd1350f27020fd570114fd6c5f2740fd1e8e,0x10eaf270e0fd5710e010e6fd6c400114fd694fd19040fd1e9e10eafd1900e0fd5720e210e5fd5730e72fd6962fd6c60ef005fd695d35fd13702fd69624d30fd5,0x7420d3e10fd137fd1370e64fd6c7d3440e2fd5750e0d3d30e0d30e2fd1380e0fd576110e120f280e0fd1390030fd6af0fd577fd6b7fd6c022b1e0fd6b0b1e0fd,0x6c8b1fd1eacdfd6c9cdfd6cacdb1e0fd6cafd01afd01ab1e05e0fd6cb5fd6cc5e0fd6cdfd6cefd6cf5]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12:List (List Nat):=[[y3,y12,y5,y0,y1,y4,y8],[y3,y2,y5I,y5,y0,y1,y4],[y3,y2,y5,y0,ybl,y1,y4],[ybm,y3,y2,y5,y0,y1,y4],[y49,y3,y2,y5,y0,y1,y4],[y3,y2,y5,y0,y1,y4,ybn],[ybo,y3,y2,y5,y0,y1,y4],[y3,y2,y12,y5,yt,y0,y4],[y3,y2,y12,y5,y0,y1,y4,yc],[ya,y3,y2,y12,y5,y0,y1,y4],[y3,y2,y12,y5,y0,yi,y4],[yb,y3,y2,y5,y0,y3V,y1,y4],[y5J,y3,y2,y5,y0,y1,y4],[y3,y2,y5,yt,y0,y3V,y4],[y3,y2,y5,y0,y1,y4,ybp],[ybq,y3,y2,y5,y0,y1,y4],[y3,y2,y5,y0,y3V,yi,y4],[y3,y2,y7o,y5,y0,y1,y4],[y2K,y3,y2,y5,y0,y1,y4,y5L],[y3,y2,y5,y0,y1,y4,y5L],[ybr,y3,y2,y5,y0,y1,y4],[y2K,y3,y2,y5,y0,y9,y1,y4],[yb,y2K,y3,y2,y5,y0,y1,y4],[y2K,y3,y2,y5,y0,y1,y4,y8],[y2K,y3,y2,y5,y0,y1,y4,yc],[ya,y2K,y3,y2,y5,y0,y1,y4],[yb,y3,y2,y5,y0,y1,y4,y5V],[y5y,y3,y2,y5,y0,y9,y1,y4],[y5y,y3,y2,y5,y0,y1,y4],[yT,yp,y2,y5,y0,y9,y1,y4],[yb,yp,y3,y5,y0,y9,y1,y4],[yp,y3,y2,y5,yt,y0,y9,y4],[yp,y3,y2,y5,y0,y15,y9,y4],[yp,y3,y2,y5,y0,y1,y4,yh],[yo,yp,y3,y2,y5,y0,y1,y4],[yp,y3,y2,y5,y0,y9,yi,y4],[yb,y3,y3s,y2,y5,y0,y1,y4],[y3,y3s,y2,y5,y0,y1,y4],[y49,yb,y3,y2,y5,y0,y1,y4],[yP,yb,yp,y2,y5,y0,y1,y4],[yb,yp,y3,y2,y1c,y5,y0,y4],[yp,y3,y2,y5,y0,y1,y4,yl],[yw,yp,y3,y2,y5,y0,y1,y4],[yb,yp,y3,y5,y0,y1,y4,y8],[yb,yp,y3,y2,y5,yt,y0,y4],[yb,yp,y3,y2,y5,y0,yi,y4],[ya,yp,y3,y2,y5,y0,y1,y8],[yp,y3,y2,y5,y0,yi,y8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12:LN true stop_T 7 stop_d_7_12:=lSF (nl:=1552) (nx:=stop_x_6) (dH stop_P 767 90 [0x550e0fd6b10e0fd1ebfd6d0fd6d1002200cd0e850fd6d2fd6cd8e0fd6d38e50202f97f9720f3bf3b2fd1ece0fd6c9fd1ecfd1ecfd6d0fd1ec0bcbc0b4b402200,0x110f1af1ab1e010102021a101011b11bcb2e50113001e42e01020020bcbc01e12e01001e0fd19bfd19b1e0fd1edb2e1110220b4b1b1fd1eee1ae0b4cdcdfd0f3,0xe0b4b400b41fd6d41b400aafd6caf9dfd6d1f9dafd1ee0e010eb1bc01e20e71e20220e71e302200110e0110e11e20e4fd6b20e3202fd6cb50e2fd1effd1ef00c,0xdcd1e1050e02fd6cd20d4001cd11b4fd6d505fd6d651b4b4cdfd0be050fd6d20bc0e5fd6b30e1fd6cf55020250fd6d30e2fd1f0fd1f01100cde00e1fd6d7fd6d,0x50e0cd5ac820220110ae3223300110ae0c21e1afd1f1fd6d8fd098fd6d9fd0980e210e111fd6d80e11010190e610e31211c2e00e31bc01e00e71e10e01fd6da1,0x20e6103300110e0110e11e20e210e111fd6d90010e21e70fd6db1e100b1e5ab4f9dfd6dc0b1e21001300110b1fd1f2fd1f30010e71211fd6dd0e41e20e4110e0,0x1c2e20bcbc0e310330e0110e12fd6cac5b1cdf73ae0290fd6dc2c8a2fd6d1f2a04114f74d40e3fd0c5090bc0100110ac822fd6cac5b1b1fb2b1e3ae0fd1f4e1b,0x1e21001300110f9df9db1e0fd1f4bb0fd6c8fd4b811fd6defd0defd6dffd6cabbbbfd4b9fd0dffd6cbfd4ba1e0f580f195fd6ccfd4bb1e0fd3540fd6de3fd6cd,0x4fd4bcfd0ea011b4f7602fd6e0030b4b40bd030fd6ce4fd4bdf3dfd356fd6cffd4be1e0f770ce20fd6e1fd6e00ab40fd6df5ac80ae2b4b4ae1b401ae3b4abc02,0x223300110fd6dffd0c1fd6e2fd0c1ab4fd6e3b4fd6e4b40fd6dcc8acd2fd6e54fd6cab4fd6e60fd687fd6e75b4abbb4fd6e8fd4bf0fd6e60fd6e832fd0f6fd,0x4c0f0141011b402fd6e9030b4b40bd030fd4c1f0cfd6e2fd6d1d233fd4c2fd0fbfd6eafd6e300f1922fd4c322fd6e400cefd6eb0fd6e90fd4c422fd6ea02fd6d,0x24fd4c5fd10af783e005fd6d35500fd4c600110e011005fd35a550e0fd6b5005fd6ea502020e0fd6ecfd6e08e0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13:List (List Nat):=[[y7V,y3,y2,y5,y0,y1,y4,yc],[y7V,y3,y2,y5,y0,y1,y4],[yX,yp,y2,y5,y0,y1,y4,yc],[ym,yp,y3,y2,y5,y0,y1,y4],[ya,yp,y3,y2,y5,y0,y1,yc],[yp,y3,y2,y5,y0,yi,yc],[ya,y7W,y3,y2,y5,y0,y1,y4],[y7W,y3,y2,y5,y0,y1,y4],[yp,y3,y2,yj,y5,y0,y1,y4],[yu,yp,y3,y2,y5,y0,y4],[y1I,y3,y2,y0,y9,y1,y4],[yb,y1I,y3,y2,y0,y1,y4],[y1I,y3,y2,y0,y1,y4,y8],[y1I,y3,y2,y0,y1,y4,yc],[ya,y1I,y3,y2,y0,y1,y4],[yb,y3,y2,y5,y0,y21,y1,y4],[ybs,y3,y2,y5,y0,y1,y4],[y3,y2,y7p,y5,y0,y1,y4],[y4q,y3,y2,y5,y0,y9,y1,y4],[yb,y4q,y3,y2,y5,y0,y1,y4],[yb,y3,y2,y5,y0,y1,y4,y7X],[ybt,y3,y2,y5,y0,y9,y1,y4],[yF,y1T,y2,y5,y0,y9,y1,y4],[yb,yF,y3,y5,y0,y9,y1,y4],[yF,y3,y2,y5,y0,y1,y4,yh],[yo,yF,y3,y2,y5,y0,y1,y4],[yb,ybu,y3,y2,y5,y0,y1,y4],[ybv,yb,y3,y2,y5,y0,y1,y4],[y1U,yb,yF,y2,y5,y0,y1,y4],[yF,y3,y2,y5,y0,y1,y4,yl],[yw,yF,y3,y2,y5,y0,y1,y4],[yb,yF,y3,y5,y0,y1,y4,y8],[ya,yF,y3,y2,y5,y0,y1,y8],[ym,yF,y3,y2,y5,y0,y1,y4],[ya,yF,y3,y2,y5,y0,y1,yc],[yF,y3,y2,yj,y5,y0,y1,y4],[y3,y2w,y5,y0,y9,y1,y4],[yb,y3,y2w,y5,y0,y1,y4],[y3,y2,y5,y0,y4T,y1,y4],[y2n,y3,y2,y5,y0,y1,y4],[y3,y2w,y5,y0,y4T,y1,y4],[y2n,y3,y2w,y5,y0,y1,y4],[yb,y3,y2,y5,y0,y5W,y1,y4],[y7Y,y3,y2,y5,y0,y5W,y1,y4],[y7Y,y3,y2,y5,y0,y1,y4],[y30,y3,y2,y46,y5,y0,y1,y4],[y3,y2,y46,y5,y0,y1,y4],[y2n,y30,y3,y2,y5,y0,y1,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13:LN true stop_T 7 stop_d_7_13:=lSF (nl:=1552) (nx:=stop_x_6) (dH stop_P 631 33 [0xd40e32c2e20bcbc0ecb40e5fd4c711fd6ed0b3b3b4b400230fd4c8fd121fd6ee00f9af3c00fd6d50e0fce00110e0110fb70e1fd6b60e0fd6ed00fd6e0fd6ee0f,0xd6ef0e0fd6f00fd1f50b300bc10e12b4c2e00e0b40bc0e3b3e10e3b40e1b4e00b3e00b3e0fd6d640b40b4fd4cdf80fb803fd6f10e2fd6f2022fd1f60e1fd6ef0,0xe2fd6d70e0fd4ce0e010e1f910e4fd6b7fd6ec0e1fd6ef00220b1e1c622bb22b122b1e22e2fd6f32fd6f32209900fd6f4fd6f500ae42e1fd6f32e009900fd6f6,0xfd6f7022ac622a22fd6f322fd6f82e00e62d20e02e3fd6f80e120e1fd6f9fd1a7fd6f4fd6f7fd1a7e60e7b500b5b50e2b5b52fd6f42fd6fa00fd6fb0e7fd6fb0,0xfd1f7e10e42fd6fcfd6f720e0b3e10e0fd6fb0e2b700b7fd6f900fd6fb002e41109e02e10330011022921e19e92fd6fd9e3011001300110992bb2e2fd6fd2210,0x1100bbb111bbe1fd0dffd6f3fd0eafd6f40119b8022990bd030f3dfd6f5cfcf92e0fd6fd22fd63f290af01fd6f6140119922990bd030f0cfd6f7b3b320fd0fb,0xfd6f802b3b3fd10afd6f91b3d5d599002fd121fd6fa00f3cfd6fb1b30909f80fd6fcf0b22b1e34e0fd6fe4e3fd6fe0b1e18e80220014e20ae02203300fd6ff4f,0xd7004e0aa414e188b1e51141011b1b18e80220fd70140fd1f8e1ae04408e1fd702800fd703114e0aafd6fe4e088b1e54e0fd7044fd7040b1e18e80220fd70440,0xfd1f8e1ae04408e1fd705800fd7064fd7004e1aa4fd7044e18e0112110220110ae3203300110aa1e18e0fd7018fd1f9b1fb9b1e54fd7014fd7070b1e21003300,0x1108e0fd0cb0430fd7080fd7014fd1f8a]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_14:List (List Nat):=[[y30,y3,y2,y5,y0,y9,y1,y4],[yb,y30,y3,y2,y5,y0,y1,y4],[y3P,y3,y2,y5,y0,y9,y1,y4],[y3P,y3,y2,y5,y0,y1,y4],[yb,y3h,y3,y5,y0,y9,y1,y4],[yb,y3,y4U,y2,y5,y0,y1,y4],[y3,y4U,y2,y5,y0,y1,y4],[y2n,yb,y3,y2,y5,y0,y1,y4],[yb,y3h,y3,y2,y5,y0,y1,yl],[y3h,y3,y2,y5,y0,y1,yl],[y3,y2,ye,y0,y9,y1,y4,y2b],[y3,y2,y3e,y0,y9,y1,y4],[y3,y2,y5,y0,y9,y1f,y1,y4],[y3,y2,y5,y0,y9,y1f,y4],[ybw,yb,y3,y2,y5,y0,y1,y4],[yb,y3,y2,ybx,y5,y0,y1,y4],[yb,y3,y2,ye,y0,y1,y4,y2b],[yb,y3,y2,y3e,y0,y1,y4],[yb,y3,y2,y5,y7Z,y0,y1,y4],[y80,yb,y3,y2,y5,y0,y1,y4],[yb,y3,y2,y5,y0,y1f,y1,y4],[yb,y3,y2,y5,y0,y1f,y4],[y3,y2,y3e,y0,y1,y4,y8],[y3,y2,y5,y0,y1f,y4,y8],[y3,y2,ye,y0,y1f,y4],[y5K,y3,y2,y0,y1,y4],[y3,y2,y3e,y0,y1,y4,yc],[ya,y3,y2,y3e,y0,y1,y4],[ym,y3,y2,y5,y0,y1,y4,y2b],[y3,y2,y5,y0,y1f,y4,yc],[y3,y2,yj,y5,y0,y1,y4,y2b],[ya,y3,y2,y5,y0,y1f,y4],[y3,y2,y5,y0,yby,y1,y4],[y3,y2,ybz,y5,y0,y1,y4],[y3,y2,y5,y0,y1,y4V,y4],[y3,y2,y5,y0,y1,y81,y4],[y4X,y3,y2,y5,y0,y1,y4],[y3,y2,y5,y0,y1f,y4V,y4],[y3,y2,y4W,y0,y1f,y4],[y3,y2,y5,y0,y1f,y81,y4],[y4X,y3,y2,y5,y0,y1f,y4],[y3,y2a,y5,y0,y9,y1,y4],[y3,y2a,y5,y0,y1,y4,y8],[y3,y3d,y2,y2a,y5,y0,y1,y4],[y3,y3d,y2,y5,y0,y1,y4],[y3,y2,y2a,y5,y0,y5M,y1,y4],[y3,y2,y5,y0,y5M,y1,y4],[y5N,y3,y2,y2a,y5,y0,y1,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_14:LN true stop_T 7 stop_d_7_14:=lSF (nl:=1552) (nx:=stop_x_6) (dH stop_P 783 106 [0x2fd6fec5b14f5b4e1fd7084fd7074c8a2fd6fec5b1b1fd368fd709b1e5fd70a440fd1fae1b1e21003300110b14fd36944b1b1114fd70988fd70bfd6fe81fd709,0xfd70b12020244ae0fd70c14e10ae3203300110fd70b4e08e0fd707c8a45fd70d2fd6fefd70344fd7034fd6ff4144fd70044f01f014fd708488fd70e88fd1b6f,0xd1b622880bab1fd0e0030b2ba0fd70f52e111010112e3121011b1b1fd71011019001e002fd7112b1c5fd70ffd1fb01b4001302e111010112e3121fd7122011fd,0xcffd713fd1fb1101b4001e2220baba0afd0fcfd714fd0fc02e0110ae0220990011022a2212211afd71501101e02e00b4b400330ac8fd714fd1fc02e0110fd0c,0xffd0cf0220b4b40011022fd6592212211fd716fd1fc0e210e1110e1110e81e20e410e210e3110e1110e81e20e410ecbae60e18fd70f8fd71480efb0fd7170ef7,0x1d0e6fd1fdfd710fd1fdfd715fd1fd0ef4010e312211fd7180e71e10e4110e01fd71912010fd71a0e410990e0110e0110e11e00110fd718fd121fd71b80e010e,0x512211fd71b0e71e10e41e00110fd719f80fd71c80e11fd71c12010fd0cffd0cf0e310fd71d0e1110e0110e11e00e5110e91e10ee2201e10e12e10ec2e200fd7,0x112e10eab4bc08cd1b410e320e810e31211c2e00e31bc001e10e31e40e12c2e20bcbc0e3110e2b40e8b30e0fd7170e0110e52e200fd7122e10eab4fd0cf0b4cd,0x1b41020ef30bae60e3fd1fefd713fd1fefd716fd1fe0ef60fd71e0ee10e312211c2e00e31fd0cf001e101e40e12c2e20fd0cffd0cf0e2110b40fd71f0e7b4e10,0xe0fd71e0e0110e022b1e0101e2fd7201e001001b1fd1ff1e10e21e00e01e00e1110e51e00e01011fd720fd721fd7220202f97f972f3be1110bcbc0fd722a0330,0x110fd12611fd12611f3bfd20002afd7211aafd0d008b1e010101121a101011b11bcb1b2e201133001e02011fd6a6fd723011fd724]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_15:List (List Nat):=[[y5N,y3,y2,y5,y0,y1,y4],[y33,y3,y2,y2a,y5,y0,y1,y4],[y33,y3,y2,y5,y0,y1,y4],[y3,y2,y2a,y5,y0,y1,y4,yc],[ya,y3,y2,y2a,y5,y0,y1,y4],[yb,y3,y2,y5,y0,y3i,y1,y4],[y3Q,y3,y2,y5,y0,y3i,y1,y4],[y3Q,y3,y2,y5,y0,y1,y4],[y3,y2,y5,y3i,y1,y4,yc],[ya,y3,y2,y5,y3i,y1,y4],[y3,y2,y5,y48,y0,y3i,y4],[y3,y2,y5,y48,y0,y4],[y7q,y3,y2,y5,y0,y3i,y4],[y3,y2,y5,y0,y5q,y1,y4],[y33,y3,y2,y5,y3S,y0,y1,y4],[yb,y3,y2,y5,y3S,y0,y1,y4],[y3,y2,y5,y3S,y1,y4,yc],[ya,y3,y2,y5,y3S,y1,y4],[y3,y2,y5,y0,y9,y4a,y1,y4],[yb,y3,y2,y5,y0,y4a,y1,y4],[y3,y2,y5,y0,ybA,y1,y4],[yb,y5H,y3,y2,y5,y0,y1,y4],[y5H,y3,y2,y5,y0,y1,y4],[y33,yb,y3,y2,y5,y0,y1,y4],[y2c,yb,y3,y2,y5,y0,y1,yl],[y2c,y3,y2,y5,y0,y1,yl],[y2c,yb,y3,y2,y1d,y5,y0,y1],[y2c,ym,y3,y2,y5,y0,y1,y4],[y2c,y3,y2,yj,y5,y0,y1,y4],[yb,y3,y82,y5,y0,y1,y4],[y3,y2,y5,y0,ybB,y1,y4],[y4Y,y3,y2,y5,y0,y1,y4],[y50,y3,y2,y0,y9,y1,y4],[yb,y50,y3,y2,y0,y1,y4],[yb,y3,y2,y5,y0,y5X,y1,y4],[y83,y3,y2,y5,y0,y5X,y1,y4],[y83,y3,y2,y5,y0,y1,y4],[y3U,y3,y2,y4Z,y5,y0,y1,y4],[y3,y2,y4Z,y5,y0,y1,y4],[y4Y,y3U,y3,y2,y5,y0,y1,y4],[y3U,y3,y2,y5,y0,y9,y1,y4],[yb,y3U,y3,y2,y5,y0,y1,y4],[y5O,y3,y2,y5,y0,y9,y1,y4],[y5O,y3,y2,y5,y0,y1,y4],[yb,y4g,y3,y5,y0,y9,y1,y4],[yb,y84,y3,y2,y5,y0,y1,y4],[y84,y3,y2,y5,y0,y1,y4],[y4Y,yb,y3,y2,y5,y0,y1,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_15:LN true stop_T 7 stop_d_7_15:=lSF (nl:=1552) (nx:=stop_x_6) (dH stop_P 592 81 [0x112e01010020bcbc01e033001e20fd19bfd19b1e0fd11eb2b21120fd722fd7240220110ae0fd722fd6a603300fd725122fd7260aa1e1afd201021e0fd7271122,0xfd7282122fd729fd0d008010fd72a4ac8fd72b55afd6b811afd202fd72cfd72d0220110ae3203300110ae2fd6b81e1afd2020e010e01e00e01e40e31101e50e,0x1e00e01e00e210e31fd6b9fd20311fd72c0e51fd2040130ef90fd6b90e9fd20311fd72b0efc09e00019e310131191511fd72d019e11bd001e3b1e511a1011b1,0xb1fd20501e0013001e02fd72e1011ae0210110e81e101e10e01e10010e11e00ceb1019011099030fd72f0ab1e6aa11b1b1fd20601e0013001e2022001ae62033,0x110ae0fd6ba1e1afd20701fd73021fd731fd7261fd7312014fd179fd179f01f011e0fd72f1e12fd1b6fd1b61e121fd208fd2090fd726112021fd72840202e1,0x12e23e12e012211882e8121011bc8e902e0fd73220bcbc022033001102e188220b1e1822bb2e6fd7332fd73322033004e00ae4fd7332e0033004e0228e2fd733,0x8e31e02e01102e0110bcbc02e4033001102e0122118e0fd7328bb2e9fd7322e0fd734440bcbc02e4033001108e1fd73288bb2e4fd73422bbfd7352e60bcbc001,0x100330011022bb2e212e0fd7358e0fd0dffd7331fd7350212e60bcbc02e1033001102e58e0fd73488]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_16:List (List Nat):=[[y72,y3,y2,y5,y0,y9,y1,y4],[y1T,y2,y5,y0,y85,y1,y4],[yb,y1T,y3,y5,y0,y9,y1,y4],[y1T,y3,y2,y5,y0,y1,y4,yh],[yo,y1T,y3,y2,y5,y0,y1,y4],[y3,y2,ybC,y0,y9,y1,y4],[y3,y2,y5,y0,y9,ybD,y4],[y86,yT,y2,y5,y0,y1,y4],[y51,y3,y2,y0,y9,y1,y4],[y3,ybE,y2,y5,y0,y9,y1,y4],[yb,yT,y3,y5,y0,y9,y1,y4],[yT,y3,y2,ye,y0,y9,y1,y4],[yT,y3,y2,y5,y0,y15,y1,y4],[y24,yT,y3,y2,y5,y0,y1,y4],[yT,y3,y2,y5,y0,y1X,y1,y4],[yT,y3,y2,y5,y0,y1,y4,yh],[yo,yT,y3,y2,y5,y0,y1,y4],[y2s,yT,y3,y2,y5,y0,y1,y4],[y1U,yb,y3,y5,y0,y9,y1,y4],[yb,y3,y1k,y5,y0,y9,y1,y4],[yP,yb,y3,y5,y0,y9,y1,y4],[yb,y2z,y3,y5,y0,y9,y1,y4],[y28,yb,y3,y5,y0,y9,y1,y4],[yb,y3,y1c,y5,y0,y9,y1,y4],[y2L,yb,y3,y5,y0,y9,y1,y4],[yb,y3,y1d,y5,y0,y9,y1,y4],[yb,y3,ye,y0,y9,y1,y4],[yb,y3,y5,y0,y1,y4,yh],[yo,yb,y3,y5,y0,y1,y4],[yb,y3,y5,y0,y9,yi,y1,y4],[y1G,y3,y2,y0,y9,y1,y4],[y3,y2,ye,yt,y0,y9,y4],[ya,y3,y2,ye,y0,y9,y1,y4],[y3,y2,ye,y0,y15,y9,y4],[y3,y2,ye,y0,y15,y4],[y3,y2,ye,y0,y1,y4,yh],[yo,y3,y2,ye,y0,y9,y1,y4],[yo,y3,y2,ye,y0,y1,y4],[y3,y2,ye,y0,y9,yi,y4],[yo,y3,y2,y5,yt,y0,y1,y4],[y3,y1a,y5,y0,y9,y1,y4],[y3,y2,y5,yI,y0,y1,yh],[ym,y3,y5,y0,y9,y1,y4],[yo,y3,y2,y5,y0,y1,yc],[y3,y2,yM,y0,y9,y1,y4],[y3,y2,y5,y0,y9,yg,y1,y4],[y3,y2,y5,y0,y9,yg,y4],[ya,y3,y2,y5,y0,y1,yh]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_16:LN true stop_T 7 stop_d_7_16:=lSF (nl:=1552) (nx:=stop_x_6) (dH stop_P 696 109 [0x112f92fd20a09b1e01b11fd7362201001b1b2e201e152bbbbfd57af954fd737f36fd57b1e022020fd0db090fd388414fbafd57c2e111010112e3121011b1b1b,0x2e401e02e111010112e3121011fd20bb2e501e12fd736121b1b111b2112e00b1b222b1e4fd738b12bb2e6fd7392fd7392209900fd73afd73b0bbfd6a52b1c501,0x1b10b42e1fd0dffd739fd57e5f0afd0e0b1b1f0afd4b8f0ab1fd73cb4fd0e70055050fd57f2b1fd6defd73c911fd0e80fd580fd0e90011010fd581114b8fd0ea,0xfd73a0b8fd582b8114002b1fd0ddb1b4fd73d4cff3dfd73b14cffd583fd737cfb1fd73efd0ddb1b4fd73ffd0ec0fd5842e2fd58622fd740fd0dffd0dffd741c3,0xc35fd7421fd74322fd5872e05e1fd20cb6b60015fd744f0af0a5e2fd4b9fd745fd0dffd0df55b2e2fd746fd747b2b8b84e2fd588fd20db2e511551e5cfcf441f,0xd744fd589fd20efd746fd20e110fd748fd749fd7471fd74ab2b1e6c5b1e4fd20fc2fd114fd114fd745fd114fd745fd114fd114fd74bfd20ffd74cfd20f09fd20,0xfe106e2fd3895fd4bafd74b0b2b2f7d5e0b25b2b2c5b2fd0e00b2b2bd5e28e2b2fd74db2fd0e0b188fd74e03b2b2fd38a5fd4bbfd74c0b2b2fd73c5e0b25b2b2,0xc50b2b2fd0e05e48e0b2fd74fb20ef805e90ef0030e8f968fd4bc60b2b2ba8b28b2fd0eafd0ea0b2b2bdb2e48fd7508e0b203038e0b2fd0e0b105fd751fd746f,0xd74f8b2b20baba008e006e1fd75260055008e1fd75380b2b2fbf8fd4bd66fd7466e1fd74d6b2b288fc08fd4be60d90d95e0fd7475fd7478e10bd0bdc5c5fd0e0,0xfd0e0558fd754b2b28e1fd7558fd75688b28fd7508e3bd0055030fd74d1422fd58afd2105ea1e001e3fd38f4fd58cfd21111418e0141e0fd75711221144114e0,0xfd58dfd212b2e61b2b21e60fd7581e10fd391f12fd58efd2131e1f121b2e1b1e5c11e0a1011b1b1fd75911019001e0fd75a2b1c5fd74efd21401300130b2b2fd,0x392c4fd590fd214011dd81e0c41fd75bc4e0011d7fd75cfd2141e10130011fd75d1e001e4b2fd75d112f5df12fd591fd21511f121b2e1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_17:List (List Nat):=[[y5Y,y2,y5,y0,y9,y1,y4],[y5Z,y2,y5,y0,y9,y1,y4],[y3,yA,y5,y0,y9,y1,y4],[y3,y2,y60,y0,y9,y1,y4],[y3,y2,y5,y1q,y0,y9,y4],[yo,yO,y3,y2,y5,y0,y1],[yo,y3,y2,y5,y0,y15,y1,y4],[y3,y2,y5,y0,y1X,y1,yh],[yo,y3,y2,y5,y0,y1,yh],[y5A,y3,y2,y5,y0,y1,y4,yh],[y7a,y3,y2,y5,y0,y1,y4,yh],[ym,y3,y5,y0,y1,y4,yh],[y3,y2,y5,y0,yi,y1,yh],[yx,y3,y2,y5,y0,y1,yh],[y3,y2,y4D,y0,y9,y1,y4],[y3,y2,y5,y0,y9,yY,y1,y4],[y3,y2,y5,y0,y9,yY,y4],[yo,y2s,y3,y2,y5,y0,y1],[yo,y3,y7t,y2,y5,y0,y1,y4],[yo,y5u,y3,y2,y5,y0,y1,y4],[yo,y3,y2,y4D,y0,y1,y4],[yo,y3,y2,y5,y0,y2T,y4],[yo,y3,y2,y5,y0,yY,y1,y4],[yo,y3,y2,y5,y0,yY,y4],[y3,y2,y5,y0,yY,y4],[ybF,y2,y5,y0,y9,y1,y4],[ybG,y2,y5,y0,y9,y1,y4],[y3,y2,ybH,y0,y9,y1,y4],[y3,y2,y5,y0,y37,y9,y4],[y3,y5,y0,y9,y1,yQ,y4],[yu,y3,y2,y5,y0,y9,y1,y4],[y3,y2,y5,y0,y1,y1Y,y4],[y14,y3,y2,y5,y0,y9,y1,y4],[y14,y3,y2,y5,y0,y1,y4],[yb,y3,y2,ybI,y5,y0,y1,y4],[yb,y3,y2,y5,y0,y1,y4,ybJ],[y1U,yb,y1k,y2,y5,y0,y1,y4],[y1U,y1k,y2,y5,y0,y1,y4],[y1U,y3,y2,y5,y0,y1,y4,yl],[yw,y1U,y3,y2,y5,y0,y1,y4],[y1U,yb,y3,y5,y0,y1,y4,y8],[y28,y3,y1k,y2,y5,y0,y1,y4],[y3,y1k,y2,y1c,y5,y0,y1,y4],[y2L,y3,y1k,y2,y5,y0,y1,y4],[y3,y1k,y2,y5,y0,y1,y4,yl],[yw,y3,y1k,y2,y5,y0,y1,y4],[y3,y1k,y2,y1d,y5,y0,y1,y4],[yb,y3,y4b,y2,y0,y1,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_17:LN true stop_T 7 stop_d_7_17:=lSF (nl:=1552) (nx:=stop_x_6) (dH stop_P 815 95 [0x2e8121011fd1348e9b1e54e0141011b1b18e822fd593fd216011f274e010101141011fd1358e2101301101e0fd75e141b1e54e0141011b1b18e8fd3958fd595f,0xd217011fd1904e014188011fd13601131e5fd7571e4001e04fd75e4e21e0fd3964fd596fd2181188fd0e70055050fd74f14fc34fd598fd21911418e01e041e0f,0xd75f1e4b2fd760110fc4f12fd599fd21a11f121b2e1f7e42fd399fd59b114b8fd0eafd7610b8fd59cb81b8b8114e0fd59dfd21bb2e511f994fd59efd21cfd6e0,0x88b24e2b2fd21c8fd7508e0b2e2114b2e4141e13fd39c8fd59ffd21d1181881e331b1e5c11e0a1011b1b1fd76211019001e0fd75a2b1c5fd751fd21e01400180,0xb2b2fd39dc4fd5a1fd21e011fd73d81e0c41fd763c4e0011fd21efd764fd21e1e101fd7651e1fd7601e0011fd75f1e4001e04fd75e4e01e0fd5a2fd21f88110f,0xd220fd221b4fd766cffd767f3d201fd222090fd7684fd5a6f3dfd39e0fd221fd22100f00e01f3df3d01e29e010011fd39ff00fd5a6fd769f0011f00fd752fd76,0xa1e0b4b4918e011bde01991e28011fd3a08fd5a7fd2231e08e011fd21e03088b2fd76b4fd752f3dfd753fd21e0fd766100c4e001fd21ee010e01e18811fd760f,0xd3a1c4fd5a8fd21e11fd76cc4e0fd76dfd21e110ef80811c4e00e3c4e10ef20fd7580e42e8121011fd2248e9b1e54e0141011b1b18e8b1e54e0141011b1b18e8,0xfd3a28fd5abfd225011fd73f4e014188011fd22511011331e0fd5acfd2260d30d3220fd1370fd1375e144fd749403304e1fd7494e4fd749c5b1415fd75411b2b,0x2fd3a44fd5adfd2270112114188011bc11011331e02fd749c5b1015fd74afd75511b2b202204e1fd76e440fd228e1fd76ffd228001100113fd7650e0b2b214e0,0xfd3a54fd5aefd228fd6e188fd74a8e1fd2288fd7568e01b2b211032009fd2290101101e02fd770fd64020aa2fd771a2bb2e0002200afd22afd64141fd772fd5b,0x2122020fd0ef090fd64214fd5b32214140fd5b49fd7730fd0f52aa2500fd0f605fd22bfd774fd7750fd0f7a2fd776f01414110fd777fd77820fd779fd0f0ab4f,0xd77afd77bf0c2aa1a00fd0fa0fd77cfd77d2ae12e10ae0fd7402e009900fd776fd77b02e1a2afd77e2fd74022fd77f2]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_18:List (List Nat):=[[yb,y3,ybK,y2,y5,y0,y1,y4],[y7v,yb,y3,y2,y5,y0,y1,y4],[yb,y3,y1k,y5,y0,y1,y4,y8],[yb,y3,y1k,y2,ye,y0,y1,y4],[yb,y3,y2,y4c,y0,y1,y4],[yb,y3,y2,y3f,y5,y0,y1,y4],[yb,y3,y2,y3f,y5,y0,y4],[yb,y3,y2,y5,y0,y1,y4,y2J],[yb,y3,y2,y5,y0,y1,y2J],[yb,y3,y2,y7r,y5,y0,y1],[yP,yb,y2z,y2,y5,y0,y1,y4],[yP,y2z,y2,y5,y0,y1,y4],[yP,y28,y3,y2,y5,y0,y1,y4],[yP,y3,y2,y1c,y5,y0,y1,y4],[yP,y2L,y3,y2,y5,y0,y1,y4],[yP,y3,y2,y5,y0,y1,y4,yl],[yw,yP,y3,y2,y5,y0,y1,y4],[yP,y3,y2,y1d,y5,y0,y1,y4],[yP,yb,y3,y5,y0,y1,y4,y8],[yP,yb,y3,y2,ye,y0,y1,y4],[y2z,y3,y2,y5,y0,y1,y4,yl],[yw,y2z,y3,y2,y5,y0,y1,y4],[yb,y7w,y3,y2,y5,y0,y1,y4],[yb,y3,y2,y5,y0,y1,y4,ybL],[yb,y2z,y3,y5,y0,y1,y4,y8],[y28,yb,y3,y5,y0,y1g,y1,y4],[yb,y3,y5,y0,y1g,y1,y4],[y28,yb,y3,y2,y1c,y5,y0,y4],[yb,y3,y2,y5,y0,y1,y4,ybM],[ybN,yb,y3,y2,y5,y0,y1,y4],[y28,y3,y2,y5,y0,y1,y4,yl],[yw,y28,y3,y2,y5,y0,y1,y4],[y28,yb,y3,y5,y0,y1,y4,y8],[y3,y2,y1c,y5,y0,y1,y4,yl],[yw,y3,y2,y1c,y5,y0,y1,y4],[yb,y3,y1c,y5,y0,y1,y4,y8],[yb,y3,y2,y5,y0,y1,y4,ybO],[ybP,yb,y3,y2,y5,y0,y1,y4],[yb,y3,y2,y1c,y5,yt,y0,y4],[yb,y3,y2,y1c,y5,y0,yi,y4],[yb,y3,y5,y0,y25,y1,y4],[y2L,yb,y3,y2,y5,y0,y1,yl],[y2L,y3,y2,y5,y0,y1,yl],[yw,yb,y3,y2,y5,y0,y1,yl],[yw,y3,y2,y5,y0,y1,yl],[yb,y3,y5,y0,y1,yl,y8],[yb,y3,y2,ye,y0,y1,y4,yl],[yb,y3,y2,y5,yI,y0,y1,yl]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_18:LN true stop_T 7 stop_d_7_18:=lSF (nl:=1552) (nx:=stop_x_6) (dH stop_P 514 28 [0x20a30b40ac81aa01fd77c2fd777fd778fd77dfd77ffd0fbaba0fd780afd0fc02e0fd74120ae02209900fd781fd78202e0fd74122fd7832afd784a3a00b4b40a,0xc8fd785fd22c02e0fd74220b4b400fd22ce0220fd786fd78702e0fd74222fd7882fd789fd22cfd78a11fd78ba1101e12e111fd22de122fd78cb4b4fd78dfd725,0x11fd78b2e012211fd78efd22d02e0fd743204e00fd22ee0220330224e0fd74344880fd770fd68afd78f22afd7712e2fd7902e1ae0fd791afd22f0550fd0f5050,0xfd78c02afd792fd5b69fd0f6050fd78d0a2fd5b7fd6e8fd2300a10fd0f7030fd78a02afd793fd5b8f01fd781fd7948fd786140fd5b9fd795fd796224002afd79,0x7fd0f2ab4fd798f0cfd782fd7998fd78714fd5bafd772fd0fa030fd78b0fd5bbfd79a2fd0fbfd783c35fd78814142fd795fd796fd79afd5bc0fd68bfd0fcafd7,0x9b5fd785fd78e8baafd79cfd4bf14411202fd774fd0f409002300fd79190100110ac8fd79d52055fd79e550fd773fd7925e6fd79e5fd79ffd7a0fd5bdfd2315e,0x3115fd79e5e00101101e03fd7a1c8a8fd7a210fd79f4130550fd0f5050fd7a0143514140144115fd232fd7a3053fd0f6050fd2333041fd234fd7a4100110ac8f,0xd7a231305fd79e550fd7a5fd7a30fd7a6fd7a4fd7a2fd775fd7934e012003e0144fd5befd2358e01e4fd7a7fd7a804fd20811f01f014fd7a9488fd7aafd7abfd,0x5bffd2368e0fd7acf014fd7ad441fd2081f121f01e01e3fd7aefd7af110fd5c0fd237fd7b0fd237fd777fd795448e3fd5c1fd238fd7b1fd2381e1fd7b21e08fd,0x7b08fd7b1b25fd7b3fd7b4541011]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_19:List (List Nat):=[[ya,yb,y3,y2,y5,y0,y1,yl],[yb,y3,y2,y5,y0,yi,y1,yl],[yx,yb,y3,y2,y5,y0,y1,yl],[yb,y3,y2,y5,y0,y3L,y1,y4],[y7b,y3,y2,y5,y0,y1,y4,yl],[y7c,y3,y2,y5,y0,y1,y4,yl],[y3,y2,ye,y0,y1,y4,yl],[y3,y2,y5,yt,y0,y1,y4,yl],[y3,y2,y5,yI,y0,y1,yl],[ya,y3,y2,y5,y0,y1,yl],[y3,y2,y5,y0,yi,y1,yl],[yx,y3,y2,y5,y0,y1,yl],[y3,y2,y5,y0,y3L,y1,y4,yl],[yw,yb,y3,yj,y5,y0,y1,y4],[yb,y3,yj,y5,y0,y1,y4],[yw,yb,y3,y2,y2x,y0,y1,y4],[yb,y3,y2,y2x,y0,y1,y4],[yw,yb,y3,y2,y5,y0,y3I,y4],[yw,yb,y3,y2,y5,y0,yZ,y4],[yb,y3,y2,y5,y0,yZ,y1,y4],[yb,y3,y2,y5,y0,yZ,y4],[yw,yb,y3,y2,y1d,y5,y0,y1],[yw,y3,y2,y1d,y5,y0,y1],[yw,yb,y3,y2,ye,y0,y1,y4],[yw,y3,y5Q,y2,y5,y0,y1,y4],[yw,y7z,y3,y2,y5,y0,y1,y4],[yw,y3,yj,y5,y0,y1,y4],[yw,y3,y2,y2x,y0,y1,y4],[yw,y3,y2,y5,y0,y3I,y4],[yw,y3,y2,y5,y0,yZ,y1,y4],[yw,y3,y2,y5,y0,yZ,y4],[y3,y2,y5,y0,yZ,y4],[yw,y3,y2,ye,y0,y1,y4],[yw,y3,y2,y5,yt,y0,y1,y4],[yb,y3,yA,y5,y0,y1,y4],[yb,y3,y1d,y5,y0,y1,y8],[ya,yb,y3,y2,y1d,y5,y0,y1],[yb,y3,ye,y0,y1,y4,y8],[yb,y3,y5,yt,y0,y1,y4,y8],[yb,y3,y5,yI,y0,y1,y8],[ya,yb,y3,y5,y0,y1,y8],[yU,yb,y3,y5,y0,y1,y4],[yb,y3,y5,y0,yi,y1,y8],[yx,yb,y3,y5,y0,y1,y8],[y1G,yb,y3,y2,y0,y1,y4],[yb,y3,y2,ye,yt,y0,y4],[yb,y3,y2,ye,y0,y1,y4,yc],[ya,yb,y3,y2,ye,y0,y1,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_19:LN true stop_T 7 stop_d_7_19:=lSF (nl:=1552) (nx:=stop_x_6) (dH stop_P 785 25 [0x14fd7acf01fd7b5f01014fd7b68fd7a38fd7b7b2fd7b318e01043380b22fd7b2fd7b4fd7b84412fd5c31e0f01fd7b9140fd5c41e0fd4c066fd208fd208ba0ba8,0xe3f01f01fd239fd2390bd0bdfd7ba88fd7bb8e3fd7bc8e0fd7bd03038e0fd7b0fd79f8fd7ba8101131e0fd5c5fd23a4114e0148e0141e3fd2081f12e01f01e01,0xe3fd7befd7bf1e10fd5c6fd23b1f12fd7bbfd23b1e1fd5c7fd23c4fd208fd6e98e0fd7c08e3f01f01fd23c8fd7bc8e0fd7c18100114fd7c2311318e11e141e13,0xfd5c8fd23d18e01e331fd7c34fd7bd4131e02fd23efd7c44fd7c5fd7c6fd7ac41fd7c7fd779fd7971124e1fd7ac11fd7c8fd5cafd23eb6e111fd7c9fd23e0fd7,0xc4c8fd23ffd7cafd7cb1fd7cc0ae0110ae0c1c109900110aac11c11e0afd7cd3fd7c5fd240fd7ca8fd7a2188fd7c6fd241fd7cb88fd7ad1fd7ce03400880fd7a,0xe0ac8fd7cffd2410fd77afd7980110fd241e08e1fd7d000fd7ad1fd7af1fd7d100fd5cbfd2418181e0fd7d2fd2410fd7c8fd7a8fd0fa4fd7d1100fd7c74fd7d3,0x4fd7abfd242e1fd7cc4408fd7ce80fd5ccfd242448e0fd7c9fd0fca88fd7cffd7b08110fd7d4fd243fd221b4fd7d5fd7d6f0c201fd244090fd7d7fd5d0f0cfd7,0xd411441e5fd5d1fd23efd7d8fd23e0fd221fd22101f001f0cf0c1e19e010011fd5d0fd7d9fd7dafd7db1b4b491811bde01991e08011fd5d2fd24088fd2410308,0x8fd7aefd7daf0cfd7dcfd2410fd7d5101c401fd241e01001e08811fd7affd5d3fd241fd7ddfd2410ef80811fd2410ef11baba0fd7d8806e1fd7da608e4fd7dc8,0xfd7b08fd4c16e0fd7de6e10033030fd7a04fd7de0fd77dfd79a0110fd135fd13504403300110fd5d4fd245414e18e0fd7df88114e1fd5d5fd2462548e6fd7c8,0xfd0fafd7e01fd7dffd15dfd15dfd107fd1075e10fd7b18e0b28e0fd4c26e0fd7e166fd7e26b2b28e0fd7e38e7fd7e1811481fd15efd15e0120443e014e0fd5d6,0xfd2478e0141e55501e4fd7e4fd7e51e15d5d5443e01fd7df13fd5d7fd248fd7e2fd2481e2bebe1e7551f98f9844fd5d8fd249fd65c1fd249fd2498e31141fd16,0x4fd16455fd7e64fd7e7445e0fd7a40b24e0fd5d9fd24afd6ea5fd24a5fd7e3554fd7e8114b2b24415e01181e25e0fd166fd1665e1018e0fd5dafd24b551e50ae,0x3c80ae0fd745b1c2c2099006e3fd7456e1fd7e96e00f7df7d0b2b20bdbd00330550fd7bafd7de0fd4c3fd7e9b2b25b255fd7e15c8c86e4b2b2fd7eafd7eb58e1,0xfd7c986a5fd7ecfd7bb0fd7e2]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_20:List (List Nat):=[[yb,y3,y2,ye,y0,yi,y4],[yr,yb,y3,y2,y5,yt,y0,y4],[yb,y3,y2,y5,y0,y1,y4,y61],[y3v,yb,y3,y2,y5,y0,y1,y4],[yx,yb,y3,y2,y5,yt,y0,y4],[yb,y3,y2,y5,y0,y1,y4,y4f],[y3T,yb,y3,y2,y5,y0,y1,y4],[yr,yb,y3,y2,y5,y0,yi,y4],[yb,y3,y2,y5,yI,y0,y1,yc],[ya,yb,y3,y2,y5,y0,y1,yc],[yb,y3,y2,y5,y0,yi,y1,yc],[yx,yb,y3,y2,y5,y0,y1,yc],[yb,y3,y2,y5,y0,y2M,y1,y4],[ya,yb,y3,yj,y5,y0,y1,y4],[ya,yb,y3,y2,yM,y0,y1,y4],[yb,y3,y2,yM,y0,y1,y4],[ya,yb,y3,y2,y5,y0,yN,y4],[ya,yb,y3,y2,y5,y0,yg,y4],[yb,y3,y2,y5,y0,yg,y1,y4],[yb,y3,y2,y5,y0,yg,y4],[ya,yO,yb,y3,y2,y5,y0,y1],[yb,y5Y,y2,y5,y0,y1,y4],[yb,y5Z,y2,y5,y0,y1,y4],[yb,y3,y2,y60,y0,y1,y4],[yb,y3,y2,y5,y1q,y0,y4],[yb,y3,y2,y5,y0,y1,y2I,y4],[y3,y2,y5,y0,y1,y2I,y4],[y1e,yb,y3,y2,y5,y0,y1,y4],[y1e,y3,y2,y5,y0,y1,y4],[yb,y3,y5,y0,y1,yQ,y4],[yb,y3,y2,y5,y0,y1,y2l,y4],[yu,yb,y3,y2,y5,y0,y1,y4],[ya,y1H,y3,y2,y5,y0,y1,yc],[y1H,y3,y2,y5,y0,yi,yc],[yu,y1H,y3,y2,y5,y0,y4],[y3,y2,ybQ,y0,y1,y4,y8],[y3,y2,y5,y0,ybR,y4,y8],[y3,y2,ye,yt,y0,y4,y8],[ya,y3,y2,ye,y0,y1,y8],[y3,y2,ye,y0,yi,y8],[y3,y2,ye,y0,y87,y4],[y3,y5,y0,y1g,y1,y4,y8],[y3v,y3,y2,y5,y0,y1,y8],[y3,y2,y5,y0,y1,y4,ybS],[ya,y3,y2,y5,yt,y0,y1,y8],[yx,y3,y2,y5,yt,y0,y8],[y3,y1a,y5,y0,y1,y4,y8],[y3,y2,y5,y0,y1,y4f,y8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_20:LN true stop_T 7 stop_d_7_20:=lSF (nl:=1552) (nx:=stop_x_6) (dH stop_P 704 4 [0xd9d90fd74750bdbd05508e1fd7b38fd7bc8e1fd4c466fd7476e3fd7e36e4fd7edfd7ea6e61e0223fd7a12c8afd7ee1013041011001101ac8fd7ee88fd7ee101,0x41fd7effd7f0241304b2fd7ea541033030b2b2fd7eb112fd23efd7f1fd7f2fd7f301e0010fd7f1f00c8fd7f4fd7f51010ae0110ae06609900110aa6161e0afd7,0xf61310fd7f256fd7f4fd7ee1311010fd7f3c4fd24cfd7f55fd7f010105400330fd7be0fd7e4a6fd7ecfd24c0dddd01106608e1fd7f700fd7b51fd7bf1fd7e000,0xfd5dcfd24c8181c41fd7e51c4fd7f8fd24cfd7f0fd7f9fd7effd7f9fd7fafd7df02e01106ea2e012211880ae0110ae04403300110aa414e1880ae0110ae04403,0x300110aa414e1880fd190fd19001106eafd5de6614e188fd748812fd7e6fd5df6fd6eb60202fd7484e2fd7fb4e3fd7e744880bc0bc2020030331100fd7fc6a4f,0xd7a24fd7498fd7a5fd7b680220fd7fd406e1fd7fe604408e0fd7d0800fd7b6114e0fd5e06fd7496e20d3d3006e7fd7a66614e3fd7b74fd7c04e0fd5e16e1114e,0x1114e1fd7fc46afd7ee530fd7c10fd7e8fd7ed0e2300110e0110e24e0fd7ff4e0fd8008e002260e1fd7ff0e33001e10e1440e0fd7ff0e410e1110e1110e61e20,0xe410e210e1110e1110e61e20e410e95fd7e15e00e93e10e58e0fd8018b2fd7deb2055fd802886fd8036e1fd8046fd8056b28e0fd3b58fd4c56e1fd7e26e3fd80,0x166b2b28e2fd3b68e00fd4c600660fd6700fd6bc0e28e26e6fd7e36ef90fd8066e0fd7506e80ef505e30ef80fd8070ef10330fd8088fd7a08e1cd0e8550020e0,0x110fd8090e0120e1110e3110e5110e61e20e411005fd80843fd801140eb110e01e001e00e1110e1110e51e200fd80a0e21e00e1110e1110e41e200fd8090e21e,0x1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_21:List (List Nat):=[[y3,y2,y5,y0,y1,y4,y88],[yr,y3,y2,y5,y0,yi,y8],[ym,y3,y5,y0,y1,y4,y8],[y3,yj,y5,y0,y1,y4,y8],[y3,y2,yM,y0,y1,y4,y8],[y3,y2,y5,y0,yg,y4,y8],[ya,y3,y17,y2,y5,y0,y1,y8],[ya,y1Q,y3,y2,y5,y0,y1,y8],[ya,y3,yj,y5,y0,y1,y8],[ya,y3,y2,yM,y0,y1,y8],[ya,y3,y2,y5,y0,yN,y8],[ya,y3,y2,y5,y0,yg,y1,y8],[ya,y3,y2,y5,y0,yg,y8],[y3,y2,y5,y0,yg,y1,y8],[y3,y2,y5,y0,yg,y8],[ya,yU,y3,y2,y5,y0,y1],[y3,y2,y2x,y0,y1,y4,y8],[y3,y2,y5,y0,yZ,y4,y8],[y3,y2,y5,ybT,y0,y4],[yu,y3,y2,y5,y0,y1,y8],[y3,y2,y5,y0,y1,ybU,y4],[y4L,y3,y2,y5,y0,y1,y4],[y7d,y3,y2,y5,y0,y2v,y1,y4],[ya,y3,y2,y5,y0,y2v,y1],[y3,y31,y2,ybV,y5,y0,y1,y4],[ybW,y3,y31,y2,y5,y0,y1,y4],[ya,y3J,y3,y2,y5,y0,y1],[ya,y1v,y3,y17,y2,y5,y0,y1],[y3j,ya,y1v,y3,y2,y5,y0,y1],[ya,y1v,y3,y2,yM,y0,y1],[ya,y1v,y3,y2,y5,y0,yg],[y1v,y3,y2,y5,y0,yg],[y1G,y3,y2,yt,y0,y4],[y1G,y3,y2,y0,y1,y4,yc],[ya,y1G,y3,y2,y0,y1,y4],[y1G,y3,y2,y0,yi,y4],[y3,y2,ye,yt,y0,y1g,y4],[y3,y2,ye,yt,y0,y4,yc],[ya,y3,y2,ye,yt,y0,y4],[yX,y3,y2,ye,y0,y1,y4,yc],[ym,y3,y2,ye,y0,y1,y4,yc],[ym,y3,y2,ye,y0,y1,y4],[ya,y3,y2,ye,y0,y1,yc],[y3,y2,ye,y0,yi,yc],[y3,y2,ye,y0,y2M,y4,yc],[y3,y2,ye,y0,y2M,y4],[ya,y3,y17,y2,ye,y0,y1,y4],[y3j,ya,y3,y2,ye,y0,y1,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_21:LN true stop_T 7 stop_d_7_21:=lSF (nl:=1552) (nx:=stop_x_6) (dH stop_P 863 39 [0xed1bc01e20e71e1005fd80a550e0110fd8090e01e00e1110e310110122113e014e014e0fd5e46e11e241e022fd5e6614e03344114e0118e01e241e00e5110e1,0x110e81e20e410e9110e110ed1e40e61fd24dfd80b2d5e0fd80c60fd12afd80dfd12afd5ea6fd3b9661e4fd80efd80f11d5d5fd5ebfd24e113e1fd802fd24e1e2,0x6e20110fd8101e1f00fd3bbf00fd5eafd811f001b3e1fd803fd8121e451e23fd8091e15fd3bc8fd5ec6613e31e1fd80e60033b28fd813833fd8036fd804fd24f,0xfd80b1011c4fd80fc4e0016fd24ffd24f10fd81000131e0fd75d1e0c4fd3bdc4fd5edfd24f11fd814c4c40fd815fd24f1e10e58fd7e48020203e20e4fd8050e,0x1fd24f030130b2b20e0501130c4fd3bec4e00fd5ee00fd24ffd24f011fd6bd0e211886e1c4e1fd7e5c4c4fd816c4e2001160fd8170e0fd24fe201fd8181e0fd7,0x5d11fd819011811fd7571e48fd8198e1331e4fd3bf4fd5ef6e11880e5110e1110e61e20e410e5110e1110e61e20e410efc04e50ef804e0fd81a46fd81b6e1fd8,0x186c45b24e0fc54fd5f4600fd6ec34fd7e843e04e00066fd8066e1104b2b24e00e321140ef4024e006e10e3110e2fd81c0e64400fd8070e0110e060e1fd5f501,0x101e300110fd81dfd5f6fd250001f12e03e1020e066003060020e2f12f12fd251e1fd81e0e03fd81f3fd8201f12f120fd5f7fd25133fd252006fd82160030fd2,0x530fd81e06e30b30e11e00e1fd81f0fd8200e18c4e00fd254e10e23e01e00e7c40e3fd81d0efb08c4e40ef326fd74b6fd7e96e60ef406e10b3e0fd822b3e2fd8,0x23b3e00e2b3e0fd822b3fd824b3fd825b3e56e80e0fd8220e4660b3b3fd822b3ef516ef20fd8266e0fd8236e30e7505b20ea5e00035e00e75b2b2fd827b20e53,0xe10e03e1b2e10b20e15fd828fd7de50fd8290bdbd0e13e6b2b200fd8010e3330e033b2b20600fd4c7b2b2fd82a0b35b2b2fd82bfd82c8fd82d0baba0b2b206ec,0xfd4c86b2b28866fd82766fd82d66fd82e66fd82ffd8306603fd8313fd8323e0f9afd822b2fd82df3cf3cb2e30fd407080fce00fd82300b2b2fd6bf0e2b2b2fd8,0x2a06e1b2b2fd7ea03e28b2fd750b2fd82bfd82e0b2b26e20b2606e03e0fd8333e3fd8340e38b2b2fd82cb20e33e0b2e2030e03e0b20ef808b2b2fd7eb0ef803e,0x90ba0fd2550b3006060030fd6acba0fd2550b30]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_22:List (List Nat):=[[ya,y3,y2,yj,ye,y0,y1,y4],[y3,y2,yj,ye,y0,y1,y4],[yw,ya,y3,y2,ye,y0,y1,y4],[ya,y3,y2,y3M,y0,y1,y4],[ya,y3,y2,y16,y0,y1,y4],[ya,y3,y2,ye,y0,yg,y4],[y3,y2,ye,y0,yg,y4],[yu,y3,y2,ye,y0,y4],[ya,y3,y2,y5,y0,y1g,y1,y4],[ybX,y3,y2,y5,y0,y1,y4],[y3,y2,y1a,y5,yt,y0,y4],[ya,y3,y2,y5,y0,y1,y61],[y3,y2,y5P,y5,y0,y1,y4],[y3,y2,y5,y0,yg,y4],[y3v,y3,y2,y5,y0,y1,yc],[ym,y3,y2,y5,yt,y0,y1,y4],[yx,y3,y2,y5,yt,y0,yc],[y3,y2,yj,y5,yt,y0,y1,y4],[y3,y2,y1a,ybY,y5,y0,y1,y4],[y3,y2,y1a,y5,y0,y1,y4,y88],[ybZ,y3,y2,y5,y0,y1,y4],[y3,y2,y1a,y5,y0,y1,y4,yc],[ya,y3,y2,y1a,y5,y0,y1,y4],[y3,y2,y1a,y5,y0,yi,y4],[y3,y2,y5,y0,y1,y4f,yc],[y3,y2,y5S,y5,y0,y1,y4],[yr,ym,y3,y2,y5,y0,y1,y4],[yr,y3,y2,y5,y0,yi,yc],[yr,y3,y2,yj,y5,y0,y1,y4],[yu,yr,y3,y2,y5,y0,y4],[yX,y3,y2,y5,yI,y0,y1,yc],[ym,y3,y2,y5,yI,y0,y1,yc],[ym,y3,y2,y5,yI,y0,y1],[ya,y3,y2,y5,y0,y1,yc],[y1b,y3,y2,y5,y0,y1,yc],[y1b,y3,y2,y5,y0,y1],[y3,y2,y1j,y5,y0,y1,y4,yc],[y3,y1j,y5,y0,y1,y4,yc],[y26,y2,y5,y0,y1,y4,y62],[y26,y3,y2,y5,y0,y1,y4,yh],[ym,y26,y3,y2,y5,y0,y1,y4],[ya,y26,y3,y2,y5,y0,y1,yc],[ym,y3,y2,y5,y0,y1,y4,y62],[y7C,y3,y2,y5,y0,y1,y4,yc],[y3,y2,y7D,y0,y1,y4,yc],[y3,y2,y5,y0,y7E,y4,yc],[y3,y2,y7F,y5,y0,y1,y4,yc],[y63,yX,y2,y5,y0,y1,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_22:LN true stop_T 7 stop_d_7_22:=lSF (nl:=1552) (nx:=stop_x_6) (dH stop_P 715 125 [0x8fd7d886fd8356fd836fd802b20fd40880ba0bafd4cd66fd7d86fd7c96ef20fd8286e20880fd7bbfd7d886fd8376fd8380fd255e06e10e36e1fd8396fd83afd8,0x2f6006e3fd82966fd82f6e10e16fd835fd8376e30b3e10e0fd8300e0fd8030e1b3b3fd830b3e20e08fd836fd83880fd8390fd83a0e33e0fd8313fd83200fd804,0xe333fd8313e10ef808fd74e8fd7ec80e2fd8050ef503e1fd8323e60fd83bfd83c08fd83dfd83e806fd83f6e00fd8400e23fd8333e20fd40b080fd4ce00fd826,0xe0fd67500fd6c00e26e1fd7546fd7ed66fd806663006006e43fd8333e15fd7a060155450fd80810e710660e01e30220e0110e11e00e0110e51e10e11e105001,0xe40e01e00e010e11e00e78fd7a18e10e131130ef21811c4e80ef20d7e50e0110fd841013001fd8420e233030b2b2fd8274fd842fd8430e51fd84301013e15503,0xfd82802cd0e0605001006cdcd50e91e302200110010e11e24115fd84405fd84555313605010e3110050fd80a0e11100cd0e1fd846fd8440e21fd8470e21e400,0xfd8410e21e00010e5110e521120e88e4fd8478fd84800fd8440e1110fd8410e01e00e11fd8481e00e11fd84544303e1fd2560e110e2fd8460e11e00e110e11e0,0x60fd5fafd8491fd84a1e3fd5fb6e0118e0fd84b881e40fd8410e0fd5fcf3ce41e60fd84c00fd5fdfd257011fd849411fd84a330116e001130fd84d101fd84e14,0x6fd257e0fd84f1e23e1fd8500fd40c040fd5fe00fd257fd257011fd6c10e26e111fd7ef03e0011663e6fd600fd11cf7efd11cfd851b5101b511200fd6010e5f,0xd852fd8530fd854fd40ff7efd11cb80e5fd8550e7fd8550e0101fd8561fd8570e31e00e11e0f7e42fd40dfd602110422b50fd8514fd60300fd855f12fd604fd8,0x58fd8596fd85a6fd67a6002fd8572110e010e312211fd8590e51e10e410e010e312211fd85a0e51e10e410fd85b1122140b5fd856fd85b0e1110e0b5e00e0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_23:List (List Nat):=[[y63,ym,y3,y2,y5,y0,y1,y4],[y3,y2,y4G,y5,y0,y1,y4,yc],[y53,y3,y2,y0,y1,y4,yc],[yX,y3,y2,y5,y0,y1,y4,yh],[ym,yX,y3,y2,y5,y0,y1,y4],[ya,yX,y3,y2,y5,y0,y1,yc],[yX,y3,y2,y5,y0,yi,y1,yc],[yx,yX,y3,y2,y5,y0,y1,yc],[ya,ym,y3,y2,y5,y0,y1,yc],[ym,y3,y2,y5,y0,yi,y1,yc],[yx,ym,y3,y2,y5,y0,y1,yc],[ym,y3,y2,y5,y0,y2M,y1,y4],[y3T,ym,y3,y2,y5,y0,y1,y4],[ya,ym,y3,y2,y5,y0,y1,y4],[ya,ym,y3,y2,y5,y0,y1],[y5F,ym,y3,y2,y5,y0,y1,y4],[ym,y3,y5R,y2,y5,y0,y1,y4],[y4Q,ym,y3,y2,y5,y0,y1,y4],[ym,y7G,y3,y2,y5,y0,y1,y4],[yc0,ym,y3,y2,y5,y0,y1,y4],[ym,y3,y7H,y2,y5,y0,y1,y4],[yw,ym,y3,y2,y5,y0,y1,y4],[ym,y3,y2,y5,y0,yi,y1],[yx,ym,y3,y2,y5,y0,y1],[y3,y2,yj,y5,y0,y1,y4,yc],[y3,y2,yM,y0,y1,y4,yc],[y3,y2,y5,y0,yg,y4,yc],[ya,y3,y17,y2,y5,y0,y1,yc],[ya,y1Q,y3,y2,y5,y0,y1,yc],[ya,y3,y2,yj,y5,y0,y1,yc],[ya,y3,y2,yM,y0,y1,yc],[ya,y3,y2,y5,y0,yN,yc],[ya,y3,y2,y5,y0,yg,y1,yc],[ya,y3,y2,y5,y0,yg,yc],[y3,y2,y5,y0,yg,y1,yc],[y3,y2,y5,y0,yg,yc],[yu,y3,y2,y5,y0,y1,yc],[y1Z,y3,y2,y5,y0,y1,yc],[y3T,y3,y2,y5,y0,yi,yc],[yx,y3,y2,y5,y0,y2M,yc],[y3,y2,y5,y0,y1,y7x,y4],[y3,y2,y5S,y5,y0,y1,y4,yc],[ya,y3,y2,y47,y5,y0,y1,y4],[ya,y3,y47,y5,y0,y1,y4],[ya,y3,y2,y7I,y0,y1,y4],[ya,y3,y2,y5,y0,y7J,y4],[y64,y17,y2,y5,y0,y1,y4],[y64,y3,y2,yj,y5,y0,y1,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_23:LN true stop_T 7 stop_d_7_23:=lSF (nl:=1552) (nx:=stop_x_6) (dH stop_P 630 16 [0x2fd685fd6062fd85c2110e8b50e22fd85d2fd85e00fd85f0e7fd85f4b86fd85dfd860b8fd607b80200220fd85c46fd85efd608fd8610f3cfd85ffd6096030fd6,0xafd6edfd82ab360fd60bfd8624130b2fd82bfd8638fd864fd84281fd8658e30b2b2fd82c4fd842fd8655fd847fd8641010fd86646fd8676fd868611433fd869,0xf12fd258fd86a44fd842fd86bfd86cfd86dfd86e1e1fd60cfd25811fd82dfd2582fd851fd86f0fd60efd86f20fd870fd87160fd85c6fd8726fd8736fd874fd87,0x562fd876fd877fd60f20fd8763b280308fd259fd8780fd8666fd87966fd87a1b2e1448e0fd878fd6106fd6ee6b2b24e166fd82e6e0fd87b6fd8486e1fd8426e0,0x1e133fd61161188fd84388fd86610110e4611fd8670e71e10e410e8110811fd8680e91e00e91fd25afd87cfd25afd87dfd25a00fd616f3cfd87e4fd869101f3c,0xe0110fd87f0e0fd616fd8801fd86afd830fd8811e43fd8413e0fd617fd25b1fd86b3e1f4a003e0fd830f3cfd831f4a0fd87c101fd87e1f9b01f4ae010fd87f0,0x13e1fd618f4a1fd86cfd882f4a0e6330b2fd86d0e1fd8320e1f4a030130e3301130fd4110f9b0fd61900f4af4a011fd6c20e211fd8610f4ae0f9b11fd7f00fd,0x883f9b0f9b1fd75d1fd862fd86e011f4af4afd884f4ae501fd885110e011fd886fd25efd8870e01fd8850fd8410e0fd61afd25e00fd6ef33fd7ffb2fd87b00fd,0x25e3fd8333e110e011fd25ffd8883e1fd8863fd84133fd61bfd25ffd6f033fd800b2fd863fd25f3fd8343e010e010110fd8890e11300fd841010e11fd8641e10,0x1e4001fd8651e1010e58b2e00e731310e5112114fd88908fd88a01fd4181fd126e012fd2600901010010fd88b0e11fd4181fd126010fd260fd2600e310990e01,0x10010e11e10e01fd88c1c1c11060e410990e0110010e11e10e01fd88d1fd261010fd262fd2620e31030e1110010e11e1b7fd88e0fd88afd88b0e21e20b700fd4,0x18426fd88c6fd88d]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_24:List (List Nat):=[[y3,y17,y2,yj,y5,y0,y1,y4],[yw,y3,y17,y2,y5,y0,y1,y4],[ya,y3,y17,y2,yM,y0,y1,y4],[y3,y17,y2,yM,y0,y1,y4],[ya,y3,y17,y2,y5,y0,yN,y4],[y3,y17,y2,y5,y0,yN,y4],[ya,y3,y17,y2,y5,y0,yg,y4],[y3,y17,y2,y5,y0,yg,y4],[ya,y54,y3,y2,y5,y0,y1,y4],[ya,y4d,y3,y2,y0,y1,y4],[ya,yO,y3,y17,y2,y5,y0,y1],[ya,y3,y2,y55,y5,y0,y1,y4],[ya,y3,y2,y7K,y0,y1,y4],[ya,y3,y2,y5,y0,y7L,y4],[y3j,y1Q,y2,y5,y0,y1,y4],[y3j,y3,y2,yj,y5,y0,y1,y4],[y3j,y3,y2,yM,y0,y1,y4],[y3j,y3,y2,y5,y0,yN,y4],[y3j,y3,y2,y5,y0,yg,y4],[y1Q,y3,y2,yj,y5,y0,y1,y4],[yw,y1Q,y3,y2,y5,y0,y1,y4],[ya,y3,y2,y52,y5,y0,y1,y4],[ya,y3,y2,yj,yM,y0,y1,y4],[y3,y2,yj,yM,y0,y1,y4],[y3v,y3,y2,yj,y5,y0,y1,y4],[ya,y3,y2,yj,y5,y0,yN,y4],[y3,y2,yj,y5,y0,yN,y4],[ya,y3,y2,yj,y5,y0,yg,y4],[y3,y2,yj,y5,y0,yg,y1,y4],[y3,y2,yj,y5,y0,yg,y4],[ya,y3,y2,yj,y5,y0,y1,yh],[ya,yO,y3,y2,yj,y5,y0,y1],[y5C,y3,y2,yj,y5,y0,y1,y4],[y3,y2,yj,y7O,y5,y0,y1,y4],[y7P,y3,y2,yj,y5,y0,y1,y4],[y7Q,y3,y2,yj,y5,y0,y1,y4],[y3,yc1,y2,yj,y5,y0,y1,y4],[yc2,y3,y2,yj,y5,y0,y1,y4],[y3,y2,yj,y5,y0,y1,y4,yh],[ya,y3,y2,y2x,y0,y1,y4],[ya,y3,y2,y5,y0,yZ,y4],[yw,y3,y2,yM,y0,y1,y4],[yw,y3,y2,y5,y0,yN,y4],[yw,y3,y2,y5,y0,yg,y1,y4],[yw,y3,y2,y5,y0,yg,y4],[ya,y3,y2,yM,y0,yN,y4],[y3,y2,yM,y0,yN,y4],[ya,y3,y2,yM,y0,yg,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_24:LN true stop_T 7 stop_d_7_24:=lSF (nl:=1552) (nx:=stop_x_6) (dH stop_P 738 38 [0xf0b024fd88f4202fd890601fd891fd1280b30fd8926010fd128b30fd8930bc01fc90e2fd8940fc9fc906fc9fd895fc9fc90e0fd128e10eb110fd263b30b3611b,0x4b3e1b4e115b4c2e009b3b4b3603110b3e7010fd2640b3fd87c0d701dd0e1dddd0e08ddfd896dddd0e0fd264e10e9fd80b0e0fd87c01010fd88f2fd265fd895c,0x2fd8960fd128e10e42fd890fd89220e0b3e10e0fd87d0e2b700b7fd80c00fd87d00fd897fd2660fd898062fd899211402fd267fd89ac2fd89b110e21fd89c120,0x1060e410990e0110010e11e10e01fd89d12010fd268fd2680e31030e1110010e11e10fd88efd8991e60e111fd89e6fd89c6fd89d101fd89a1610fd1e50e01099,0xe0110e11b31c2e2b3661090e211b3e1101fd89b18010d7d70e210911fd6ae0010e011fd89f44204fd6296fd4130b7201fd12b090fd8a0fd62a6fd89ffd12afd,0x12a21b7fd269090fd80d0661031166fd8a1fd8a2110fd414f000fc90fc9fd629fd8a311fd8a4f00f00fd7f11106bc0011009900110fd835fd8a556fd8a6c4110,0x1156fd8a1c4113fd41580b40b4fd62b6618fd7f28e106ee118fd26afd8a28fd87e110fd8a74fd80e43300330b20fd8356fd836fd26afd416c40dd0ddfd62cfd2,0x6a11c4fd7f3fd8a8c4c41fd80f1c40660011003300fd8a91fd75d1c4e0fd8aafd26afd87efd8abfd8a94fd8694fd8acfd8abfd8adfd8ae4fd41842fd417fd8af,0xfd8af2fd88f0fd8b066fd8b1fd8b26fd89f20fd8b34106fd8b4f0bf0bfd8b3380fd8a7308fd8661040e11f00e11060e410990e0110010e11e10e01c4e0010fd,0x241fd2410e31030e1110010e11e1fc9fc901f0016e1019e010011fd62afd8b5fd837fd8b61b4b4018016e01091e08c411fd62f6e1050330fd7befd8376fd838f,0xd26b0dddd01c4016d7d71001e08811fd7bffd630fd26b1c4fd8b7fd26b1e0b3e01fd8a116e30e011b3b31b3e11e009ef70611fd7f49e101100119ec01e00110e,0x21fd8a21fd26c10d70010911fd87f0010e11e0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_25:List (List Nat):=[[y3,y2,yM,y0,yg,y4],[ya,y3u,y3,y2,y0,y1,y4],[ya,y3,y2,yM,y7M,y0,y1,y4],[ya,y3g,y3,y2,y0,y1,y4],[ya,yO,y3,y2,yM,y0,y1],[y3g,y3,y2,y0,y1,y4],[ya,y3,y2,y5P,y5,y0,y1,y4],[ya,y3,y2,y7N,y0,y1,y4],[ya,y3,y2,y5,y0,yg,y4],[ya,y3,y2,y5,y0,y1,y1o,y4],[ya,y3,y2,y5,y0,yg,y1o,y4],[ya,y3,y2,y16,y0,yg,y4],[ya,yu,y3,y2,y5,y0,yg,y4],[ya,yO,y3,y2,y5,y0,yg],[y3,y2,y5,y0,y1,y1o,y4],[y3,y2,y5,y0,yg,y1o,y4],[y3,y2,y16,y0,yg,y4],[yu,y3,y2,y5,y0,yg,y4],[yO,y3,y2,y5,y0,yg],[ya,y1b,y3,y2,y5,y0,y1],[ya,y3,y2,yA,y5,y0,y1],[ya,y3,yA,y5,y0,y1],[y3,yA,y3G,y5,y0,y1,y4],[y3,yA,y5,y0,y1,y4,yh],[y3,y5,y0,y1,yQ,y4H,y4],[y3,y5,y0,y1,yQ,y1Y,y4],[y1e,y3,y5,y0,y1,yQ,y4],[y7f,y3,y2,y5,y0,y1,y2l,y4],[y5G,y3,y2,y5,y0,y1,y2l,y4],[y5G,y3,y2,y5,y0,y1,y4],[yu,y3,y7B,y2,y5,y0,y1,y4],[y3o,yu,y3,y2,y5,y0,y1,y4],[yu,y3,y2,y2j,y5,y0,y1,y4],[y3,y2,y2j,y5,y0,y1,y4],[y1e,yu,y3,y2,y5,y0,y1,y4],[yu,y3,y2,y4e,y0,y1,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_25:LN true stop_T 7 stop_d_7_25:=lSF (nl:=1552) (nx:=stop_x_6) (dH stop_P 714 128 [0xef80fd26c11fd7f50e3fd8100ef50fd87f0e5bc0bc0e2fd8930fd8940e1fd26dfd8a3fd8b5fd26d0e0b3e10e0fd8800e2fd81100fd88000fd8a4c16e01bc900,0xb3e10e46fd8a5fd8b66e00b3e10e0fd8810e4fd81200fd8810011fd8b810e1110e2fd8b9fd8ba0e21e00ef716fd7596fd7f66e50e91e04126080110e21fd8a61,0x6e20e410990e0110010e11e10e01c4e0010d7ef50fd8a7860801313fd813060fd8a8c4fd26e08e013fd883fd8140d70e1fd26ffd8aafd8b7fd26ffd8390fd83a,0xb3e0fd8820fd88400fd8150e1fd8bb0fd8820e2fd270003fd885d7010fd8bb11fd8bc10e01fd8ab18010fd271fd2710e210e1fd8bdfd8be0e21e00e7fd75a8,0xe30e86608e30e28e40e3fd75bc4e10e0c40fd8160e7fd26efd26e0fd8bf88fd7f71fd883008e10efb0fd26ffd75cfd26ffd7f8fd26f0e2fd8170ef00fd8400e0,0xfd8840ea8fd8c0fd7f780fd270e10e2110fd8850fd8410e7fd8bf0fd8180e2fd8400e01100fd8850eafd8c1fd8c20e9fd8410efa0811fd7f90ef30fd897101fd,0x8ac14016fd257fd25710fd8b80e013e010fd8bcfd8ae1e6fd631fd272331fd8ad14fd8ae46fd8b96e1fd8bd6fd8c16fd42404fd6326e511fd7df03e011330fd8,0x98101fd8c31406fd273e0fd8ba0e23e1fd8be3fd8c20fd8c4040fd63300fd273fd273011fd6c40e26e111fd7df03e0011663e60e04e000fd6340e0f270e3fd8c,0x54e00e16e1fd3ee11f27f270e08e5f270fd4040e1fd8c400fd8c54fd6356011f274e014188011661e041011311fd75e00fd6360e0d30e24e20e566fd8c66fd8c,0x7d3d3fd8c80e38e00e4fd6376fd8c660d30d38806e2fd8c96e5fd8c96e10d3d3006e1fd8ca604408e1fd8cb80fd8c944fd8cc4fd7c04e1fd6386e1fd8c96e20e,0x1fd63901121102201106ecfd63a61e188020fd2740e266003fd83b060030fd6af020fd2750e0fd63dfd6f2fd83c4fd7fd46fd8cdfd8c0660b20fd83dfd427402,0x2fd63e66fd7fd6fd7fc6ef200430fd7c10fd7fd46fd8cefd7f76fd81afd83e0e16fd8cdfd8ce6e30b3e00e1fd8870e8b30fd81b0e2fd8400e0b30e0fd8870e1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7:List (List Nat):=((((stop_d_7_0 ++ (stop_d_7_1 ++ stop_d_7_2)) ++ (stop_d_7_3 ++ (stop_d_7_4 ++ stop_d_7_5))) ++ ((stop_d_7_6 ++ (stop_d_7_7 ++ stop_d_7_8)) ++ ((stop_d_7_9 ++ stop_d_7_10) ++ (stop_d_7_11 ++ stop_d_7_12)))) ++ (((stop_d_7_13 ++ (stop_d_7_14 ++ stop_d_7_15)) ++ (stop_d_7_16 ++ (stop_d_7_17 ++ stop_d_7_18))) ++ ((stop_d_7_19 ++ (stop_d_7_20 ++ stop_d_7_21)) ++ ((stop_d_7_22 ++ stop_d_7_23) ++ (stop_d_7_24 ++ stop_d_7_25)))))
theorem stop_l_7:LN true stop_T 7 stop_d_7:=(LNa (LNa (LNa (LNa stop_l_7_0 (LNa stop_l_7_1 stop_l_7_2)) (LNa stop_l_7_3 (LNa stop_l_7_4 stop_l_7_5))) (LNa (LNa stop_l_7_6 (LNa stop_l_7_7 stop_l_7_8)) (LNa (LNa stop_l_7_9 stop_l_7_10) (LNa stop_l_7_11 stop_l_7_12)))) (LNa (LNa (LNa stop_l_7_13 (LNa stop_l_7_14 stop_l_7_15)) (LNa stop_l_7_16 (LNa stop_l_7_17 stop_l_7_18))) (LNa (LNa stop_l_7_19 (LNa stop_l_7_20 stop_l_7_21)) (LNa (LNa stop_l_7_22 stop_l_7_23) (LNa stop_l_7_24 stop_l_7_25)))))
def stop_x_7:=t16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7:1236=stop_d_7.length:=by decide +kernel
def stop_d_8_0:List (List Nat):=[[y6,y2,yd,y0,y1,y4],[yy,y2,yd,y5,y0,y1,y4],[yp,y2,yd,y5,y0,y1,y4],[y3h,y2,yd,y5,y0,y1,y4],[y3,yd,y5,y0,y9,y1,y4],[y3,yd,y5,y0,y1,y4,y8],[y3,y2,y4N,y0,y1,y4],[y3,y2,y7,y5,y0,y1,y4],[y2m,y3,y2,y5,y0,y1,y4],[y3,y2,y2y,y5,y0,y1,y4],[y3,y2,y2y,y5,y0,y4],[y3t,y3,y2,y5,y0,y1,y4],[y3,y2,yd,ye,y0,y1,y4],[y3,y2,yd,y5,yt,y0,y1,y4],[yr,y3,y2,yd,y5,y0,y1,y4],[y3,y2,yd,y5,yI,y0,y1,y4],[y3,y2,yd,y5,y0,y1,y4,yc],[ya,y3,y2,yd,y5,y0,y1,y4],[yO,y3,y2,yd,y5,y0,y1,y4],[y3,y2,yd,y5,y0,yi,y1,y4],[yx,y3,y2,yd,y5,y0,y1,y4],[y3,y2,y5,y0,yc3,y1,y4],[y3,y2,y3b,y5,y0,y1,y4],[y3,y2,yc4,y5,y0,y1,y4],[y3,y2,y5,y0,y1,y4,yc5],[y1s,y6,y2,y0,y1,y4],[y1s,yf,y2,y5,y0,y1,y4],[y1s,yF,y2,y5,y0,y1,y4],[y1s,y4g,y2,y5,y0,y1,y4],[y1s,y3,y2,y5,y0,y1,y4,yc],[ya,y1s,y3,y2,y5,y0,y1,y4],[y6,y3,y2,yR,y0,y1,y4],[y6,y3,y2,y0,yJ,y1,y4],[yD,y6,y3,y2,y0,y1,y4],[yq,y3,y2,y0,y1,y4],[yk,y6,y3,y2,y0,y1,y4],[yk,y3,y2,y0,y1,y4],[y6,y3,y2,y0,y1,y4,yV],[yL,y6,y3,y2,y0,y1,y4],[y6,yy,y2,y0,y1,y4],[yf,y6,y2,y0,y1,y4],[y6,y3,y2,y0,y9,y1,y4],[yb,y6,y3,y2,y0,y1,y4],[y1H,y6,y3,y2,y0,y1,y4],[y6,y3,y2,y0,y1,y4,y8],[y1v,y6,y3,y2,y0,y1,y4],[y6,y3,y2,yt,y0,y1,y4],[yr,y6,y3,y2,y0,y1,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0:LN true stop_T 8 stop_d_8_0:=lSF (nl:=1236) (nx:=stop_x_7) (dH stop_P 2483 41 [0x7cc7cab0f81b07f0d7f147f03f49f49f06f1d7f4c7f2b7e0cacaf0ecae6f2ccae0b0f4db0ebf61f49f49f82f1ededcf2df1ff49f2ef497e4c0c077b07e5b07e2,0xf077e247e4c3c3f2fc3e6f0fc3e07e3b0e4f15b0e00f08b0e6f20b07e6fd03be20fd03cfd03c00f3ef3f0e37e1c077b07e0f037e7f2177b07e247e455f045e8f,0x625e07e1b0e0f40b0e733b0e27e657e10f225e10f41f4200f4e0e057e4c0c077b07e8fd2e27e2fd03de17e444f9f4ea7e1b0ed447e6fd03ee20fd03ffd03f004,0xe4c0e0fd040bbfd040f0efd040e2bbf2fbbe3f83bbe3f04bbe2f9fbbe9fa0f30bbe4f317bbecfd040e6f23fd040e5c0e0f2455f32f43f44f45f4ff8455f50f85,0xf63f51f64fd2f5fa1fd2f75f655e10d2fd043f2cfd043e20f0fd2e2f62d2e240e04474d2e9fd2f9d2e73300d23d2e433d2e20fd043e1f52fd043e905500f86f1,0xf33f6604f46f51f164f874f6700fa200505e17ecb0e67e1cae97e6fd3047e10fd044fd04400fa3fd3060e2b0ebfd045f4dfd045e2b0e4f40b0e5c3e1f887c3e,0x9fa0f30c3e7fd2f9c3e0fd045e5b0e0fd3080f1ae1fd3090fd30a0fd30bf68fd30df69f890fd045e2fa4fd045e5fa5f1af1afd312f53fd314fd315fd316f8afa,0x6fd319f1afd31af1ab0e6f15b0d6e5fd047e5b0e0fd0480fd049e1b20fd04831fd31b1fd31c13b0e8f15b0ebd6ef00fd047e2fd31dfd047e5b2e111fd31e1fd3,0x1f1fd32011fd049b0ef100e1b0ea0e07030e35ed0e070e2cc0e2f540e0fd3220ef00f8b0e4fd04ce20e05e10ebb0ebf08b0e50fd01aec0fa700fd04cfd04c0f6,0xa0fd3260e2fd04ce40f47f6b0e0b0e44e1f9ee300fd04de31f691f6c1fd31c1f8c10fd04ee100b0ebf20b0e64b0e30f9eee011fd04dfd04dfa8fd04de501fd04,0xe001f6d11fd32d0e37e15e17e0f037e7baba7e157e2baba7e555f235e6f525e07e4ba7bd77bafa4bae0fd31dbae10f8b5e500bae0fa8baba7e357e10f6e5e10f,0xd32ffd33000f6f0e05e005e000f610e17b07b00b00f19f190f220e450f55c00c00f245e00e3fd051e10e0b00b0f190fd3330e0fa5f19b2f19f190e05e10e7f6e,0xe050e35e00e3b0b000705e00e1b0b00e1f9cfd33470e150e65e000f820e0f9c0e3f3250e3fd053e1fd31211f9cf9c0e05e10e5550e24e000f1e0e17b07b00b0,0xf3a0e444fd33544c00f434e0f86440e1fd055e10e0b00b0f3a0fd3360e0f5311f3af3a0e0f3a030e9b60e3f700e1404e0b5fd057defd057fd057f3eb5f41b54,0x47fa97b07b0b5b500f44bef10bee0f8df51bee1b50fa3d4fd057e1b5fd314fd315b5b51fd31eb5b50f473b5330b5031b51f6d0b5faafabb5e11fd31cb0b5b5fd,0x32ffd057e2f700f340e0f56fac0505b6f347b7e1fadb77c0faeb6f8eb6e11b7f69b7e3f35b7fb07fd059e1f8ffd05970e0f575e0fd3460f71f34b50404e0b7fd,0x59dcfd059fd059f3fb7f42b74400f45b6b6f33f66b6b6b70fd306bcb7bcbc0b7fd316f8ab7b71fd31fb7b70f6b3b73300110fd330fd0590f34f720e1b0b0007,0x4f904e0c00e1b0b00e1f11f48700cccc0070b50e05500fd34b0e24e000f2d0e0f110e3f4f4e00e1fd05be1fa611f11f110e0f11030e2f110fd32d0e2f720e3,0x5e000f1f0e0cece070e1b000f4e0e3fd2f75e00fb1c00c005e00f670e3fd05de1fd319cefd320cece00b00b0ce0fd34d0e45e10e7f6f0e0f73f74050f560e9b0,0xb000705e00e1b0b00e1f6030e2fd03d0fd03de20e05e000f2e0e0f600e3f65550fa20e3fd05fe1fd31a11f60f600e05e10e45fac0e37ef002e17e42ef1107ea2,0xcc07e1fd061e20e11fd062001e0020fb22e1330e12e0fb3220e27ebf757ed2ef017e500232e00e02f582e0007e5fd063e20fd064fd06400fd354f760efa02ef6,0x10e599009e20ef022e40e67e40e22ef400ee7e40cc0e82e10e5fd3560e430e27e3b007e1f757ef50f777e12cae80fd066fd06600fb4f780e277b0e107e4227e4,0x2e277b0e25007b0e107e100b0e00e0b0e0007e02e907e5fd067e20fd068fd06800fd35afd35b0e7b00e62e20e850e570e29e20e65e90efd0b00ef5050e570e2f,0xb50ea2e90efb0b50e211fd3540e9120e1fd35d20e0400fb40e0fd35a0e7f59b05bee00e5f5a0e7f5a0e0fb6021020e1f790b0b00e05b6e00fd069e10e3b3e10e,0xf5a0e1b60e211f760e8400f780e0fd35b0e1b6b60e0f5a0e07e52e107e1fb77e2fb87e2f7a7e0cc007e4cce37e4f917e82cafb9cae29e000caf5bcae0c1fd36,0x8fd369f92c1f36fbaf5cc109e10e1fbbfd36fc1fd3700e09900fd371f930e37e9fbc77fbc7e2fbd7e2fd37577f0d7e8f7b7e7f7bb00e5f37fd377f37fd378f37,0xf37fd379f92f37f37fd37afd37bf379900f94f370e29900fd37dfbe00fd37f0fd3809e0fd3819f020e1fd382fd383fd384fd3850e37fbc7e5f28e2dbdbfd386f,0x95fd388f5cdbdb0e29e10e1fd389fd38af96fbf0e07e1fb77e3fbc7e5fc077f7c7e2f147e8f280e5dbfd38fdbfd390db9900fd391db009900fd392f5d0e37ebf,0x2007e3f037e5fd3947e5f38fd395f38fd396f389900fc3f3800fc499f02f020fd399f7e00f990e0f02e10e8990020e099009e20eafb80e0c60e0fbd0e0fc00e,0x770ebf060e5fd39c0e7c6fd39dc6fd39ec609e00e49e00e970e07090909099770e2d0f1d0f77c60fd39fd00d0fd3a0070070e2c6fd3a1c6fd3a2c69f02e0fd3,0xa30fd3a4c6009f02e0fd3a50fd3a6fd3a70e0f02f02fd3a8f020e9f7c0ef00f4c0e5fd3a90ef00fd071fd3aafd071fd3abfd0710e2fd3ac0e3fd36f020e5fd3a,0xd0e3fd3830fbf0e8fd3ae0e4f020eefd3af0e020e0fd3b00e0fd3b10edf7a0e2fd3750ef00f2b0e5fd3b20e7f39fd3b3f39fd3b4f390e2fd3b50e6fd3b60e87e,0xf10fd39f7e4fd3b7fd3b87e3b00e5c9fd3b9c9fd3bac99900fd3bbc9009900fd3bcfd3bd0e2b0b0fd011b0b0fd3beb0e27b0e57f91727f7b7f287fd394f1bf1b,0xfd39cfd3a07fd3a97fd3b22fd3bf2fd3c02f1bf1bfc52fc62fd3c3fd3c4f1bf1bfd3c5fd3c6fd3c7fd3c8fd3c9fd3caf1bfd3cbf1bc5e02cafb9cae0fd075fd3,0x77fd075fd38ffd075fd075fd3ccf92fd075fd075fd3cdfd3cefd075fd395f05f05fd39dfd3a1fd075fd3aafd075fd3b322bbcaf0ecae1fd077fd3b92fd0772fd,0x3bffd077fd077fd3cf722fd077fd07722fd3d0b0fd0772f052fd0772fd0772e0cae1fd3d1cacafd3d1cae8fd3d2f05f05fd3d3fd3d4fd3d5fc7fd3d7fd3d80f0,0x5e1fd3d90fd3da0fd3dbfd3dcfd3ddfd3defd3df0fc8f05fd3e1f05fd078fd078fd3e2fd3e3fd3e4f5cfd078fd078fd079fd3e5fd07972e0fd3e62b0fd079fd0,0x79cafd3d1cae1fd3e70f1ce1fd3e80fd3e90fd3eafd3ebfd3ecfd3edfd3ee0c8e02cae0fd078fd378fd078fd390fd078fd396f1cf1cfd39efd3a2fd078fd3abf,0xd078fd3b422cae1fd079fd3ba2fd0792fd3c0fd0792f1c2fd0792fd0792e0cafd3d1cae6fd3efcae0fd3f0f1cf1cfd3f1fd3f2fd3f3fd3f4fd3f5fd3f6f1cfd3,0xf7f1c0ef00ca0e0fd07bfd07b00fd07be20ef80fd3a30e3cae10e2fc50e52cae30020e6f02f020e8f2af2a0caf5bcae00f940fd3910fc30e0fd3a400fd3ac00f,0xd3b500fd3f8fd36f00b9fd3f9b92d2caf2ccae10fd3bb202fc60e722002e0cae1fd3efcacafd07de00020220e3fd07dfd07d00fd3fafd3fbfd3fcfd3fd0b9fd3,0xfefd3fffd3dcfd400fd3edb9fd401b9fd40200fd4030e0fd07dfd07d00fd07dfd07d2e00ef00ca0e0fd4040e0fd4050ef21cae10e2fd3c30e52cae70020e6fd4,0x60efb0fc40e8f610edfd3c40eafd4070200fd07efd3d2fd07efd3f0fd07e0f02e00e490e9f02e20ef60b00e270e0fd4080e020090efc0fd3a50e3f820e5fd3c,0x50e5fd07ffd3d3fd07ffd3f1fd07f0e9f02f020e7]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1:List (List Nat):=[[y6,y3,y2,yI,y0,y1,y4],[y6,y3,y2,y0,y1,y4,yc],[ya,y6,y3,y2,y0,y1,y4],[yO,y6,y3,y2,y0,y1,y4],[y6,y3,y2,y0,yi,y1,y4],[yx,y6,y3,y2,y0,y1,y4],[y3,y2,yv,y5,y0,y1,y4],[y3,yv,y5,y0,y1,y4],[y45,y3,y2,y5,y0,y1,y4],[y3,y2,y5,y0,y1,y4,y5T],[yy,y2,y5,y0,yB,y1,y4],[yF,yy,y2,y5,y0,y1,y4],[yy,y2,y5,y0,y1,y4,y2b],[yy,y3,y2,y5,y0,y9,y1,y4],[yb,yy,y3,y2,y5,y0,y1,y4],[yy,y3,y2,y5,y0,y1,y4,y8],[yy,y3,y2,y5,y0,y1,y4,yc],[ya,yy,y3,y2,y5,y0,y1,y4],[y3,y2,y5,y0,yB,y9,y1,y4],[yb,y3,y2,y5,y0,yB,y1,y4],[y1h,y3,y2,y5,y0,y1,y4],[y1H,y3,y2,y5,y0,yB,y1,y4],[y3,y2,y5,y0,yB,y1,y4,y8],[y1v,y3,y2,y5,y0,yB,y1,y4],[y3,y2,y3c,y0,y1,y4],[y3,y2,ye,y0,yB,y1,y4],[y3,y2,y5,yt,y0,yB,y1,y4],[yr,y3,y2,y5,y0,yB,y1,y4],[y3,y2,y5,yI,y0,yB,y1,y4],[y3,y2,y5,y0,yB,y1,y4,yc],[ya,y3,y2,y5,y0,yB,y1,y4],[yO,y3,y2,y5,y0,yB,y1,y4],[y3,y2,y5,y0,y1m,y1,y4],[y3,y2,y5,y0,y1m,y4],[y29,y3,y2,y5,y0,y1,y4],[y3,y2,y5,y0,yB,yi,y1,y4],[yx,y3,y2,y5,y0,yB,y1,y4],[y3,y2,y32,y5,y0,y1,y4],[y3,y2,y5,y0,y5U,y1,y4],[y3,y2,y5,y0,y1,y4,y3R],[y2f,yf,y2,y5,y0,y1,y4],[y2f,y3,y2,y5,y0,y9,y1,y4],[y2f,yb,y3,y2,y5,y0,y1,y4],[y2f,y3,y2,y5,y0,y1,y4,y8],[y2f,y3,y2,y5,y0,y1,y4,yc],[ya,y2f,y3,y2,y5,y0,y1,y4],[y3,y2,yC,y5,y0,y1,y4],[y1p,y3,y2,y0,y1,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1:LN true stop_T 8 stop_d_8_1:=lSF (nl:=1236) (nx:=stop_x_7) (dH stop_P 2327 30 [0xefd0f1e0edfd3c60e8fd4090200fd080fd3d4fd080fd3f2fd0800e2fd3fa0e2bc0edfd40a0e7d4d40fd3710c70fd37d0fd3920fd3990e0fd3a600fd3ad00fd3,0xb600fd40bfd38300fd40cfd40d0b5de0fb4b50fd3bcb50b5fd3c70e7fd40e7b5b500b5b5fd40fb0c7fd3d5c7fd3f3c7fd082fd08200fd3fbc70c7c7fd410fd3d,0xcc7c7fd411fd4120fd082fd08200fd40a0fd413fd4140e3fd41500fd4160e0fd082fd08200fd082fd082fd413bcfd41400fd417fd418fd419fd41afd41bfbf0f,0xd41c0700b7e100bfbffd41dfd41efd41ffd3edbfbf0e2fd084fd420fd084f02fd084fd0840fd4210fd422fd413fd414d40bcbc0f930bf0fbe0f5d0f7e0e0fd3a,0x70e2b7dc0f78b70fd3bdb70b7fd3c80e5bffc7bffd3f4bffd084fd08400fd3fcfd3fdbf0fd4060fd084fd0840e0fd413fd4140fd4230e7fd4240e270e2b00e27,0xe1fd425fd4260e12ca00d40e2f020e2fd4270efa0f2d0e5fd3c90e5fd085fd3d7fd085fd3f5fd0850edfd4230efb0f990e8f1f0e5fd3ca0e2b00e070e9fd086,0xfc8fd086fd3f6fd086fd0860fd4280fd429020ca0e1f02e00e0fd4020e3fd42a0fd42b0e1f02e00e0fd4150ef11fd087fd0870020e0fd087fd08700fd087e40e,0xf10fd3a80e3f2e0e5fd3cb0e5fd088fd3e1fd088fd3f7fd0880e2fd4030e4f02f0200fd4160e97eefd3b77ebfd42c7ec2c3c3f31c3e0fd42dc3e09e00e1c3fd4,0x2ec3e00e07e3c3e322009e10e1fd42ffd430fd431fd4320e07e5fd089e209900fd433fd4340e37e3fd3b87ebfd4357e5f88f31c3bb09900fd436fd437007e5fd,0x89e209900fd438fd4390ed990020e830e0b00eaf070ef90fd08afd43afd08afd43bfd08a0ef10fd08be20e1990efc1fd08c11fd43c0e8fd430020ef01fd43d0,0xe130b00ef207e8b0b07b0fd43e0e67e0211fd43fb0e2fd4400990011007e8b007e1fd08de20e199001e00b00fd441b0e6fd442b00e6990e7700990ebfd42cfd4,0x350e7b00eb2fd4432fd44420efb1b00ee211fd4450e7b0e00ef007e20e8b0e00e5fd4460e5112b1c3f31c3e1fd08fe12e2b155fd43a4114bbc3f2fc3c3fd077f,0xd08ffd3b9fd08ffd08f21120b01b0010b0b1fd443112c3e0fd447c3fd4470fd0100fd010b1fd08f2209900fd448fd4490c3e32e30fd44ab0e0ae0fd447c30fd0,0x10fd01002209900fcafcb0ae1c3fd42dc3e1fd091e122a55fd43b4fd43ca4c3c3fd079fd091fd3bafd091fd0912fd43fae0fd444fd445a2fd4472c3fd44dc3af,0xd0910e1c3fd42ec3e10e220e91fd4300e1440c3f0fc3c300fd3bb0e0110e41b00e1c3fd44d0e120e7f4bfd44ffd448fcbfd4500e420e1fd433fd438004be0e2b,0x50e6fd451fd452f3e0e0fd3bc0e0110e41b00e1f7fe0fd448f7ffd4530e7fcc0e7fcc0e030b010b00e1fd4550b0b00e02fd456fcb20fd093e10e3b3e10e0fcc0,0xe2fd434fd439004b60e2b70e4fd43d0e03f3f0e0fd3bd0e0110e2f5ff5ff4b0e3fcc002e21e02e017b00b02e212252e1fd45721fd0952fd45822c52c5011fd01,0x1b2e57b02e010b02e0b2fd459b2e0524211099001e00b0b00110fd011fd011022d62d6099001102e0fd43f2e212e311a2fd45a22c82c8fd45bfd096d622fd45c,0xfd45d2255242fd45e2ea02e0cc2e052e002e002e032e002e0fd45f2ecfd4402ef00fd4572e6fd4602e0afd097e1fd461fd097e5fd462fd098fd098fd463fd464,0xfd465fd466fd467fd468fd098fd469fd0980e220e211fd099fd0990e0b0b00e1250e82e50220e32bd0e2f290e12030e42e21e02e412252e1fd460fd09afd09a2,0xe00e12fd46a22f2a2f2afd46bfd09be2001e40fd46c32330203221fd46d1e04b02e01fd45f11b0fd46e101192e3020e211fd46f0e1b0b00e12fd4700e82e5022,0xe32fd02e0e2fd4710e12030e220fd4720e17ebb0e607e02fd4582fd45a29900fd46a2007e5fd4737e109900fd474fd4750e37ecbae907e0fd09cb2b2fd45bba,0x5bae2fd46109900fd46bfd09c007eababd07fd0110e5fd47699f29f290b2fd477b2b2ba0fd4789e0ba330e1bae0fd479baba0fd47a0e0f290e6b20b20e0b2b20,0x5b2b2fd462b20e8b2bd00fd4760e09e10e510e4b2b230e7b0b00070fd47b020e21e000b0b00e1770e8101511fd4630e31bd0e310e21030ed1010110411fd4641,0xe81fd0320e01e0fd47c0e51e20e01030e2b5e01e0b5e017b00b01b0411fd465211fd47d01fd47411d41d4b2b2011fd011001e40fd47e313301131e0fd47f1e0,0x7b01b00e3b2e31e0b0b002fd4801201fd011e01070e319f29f2910fd48111b7e01e0b7b7411fd4661fd47101fd47511bc1bcfd477fd09d0e01e10fd482313300,0x1e20b0b000700fd483fd48400220e0fd011fd01100701e000b0b00e1770e0f29f2900fd4850e4101411fd4670e31fd0370e31e00e01030e211fd48610eeb0ef3,0xe12b2b2fd45c0e0fd487020e2f29e10e970e4cc0e0fd4780e4fd09ee20e07030e2f29e10ef70b0e7fd441b0e90fd09ee02fd4592fd45d2fd488200fd46c200,0xfd09ee1fd489fd09ee50fd48af2900fd47efd4820e4b0e322fd48bfd48c1fd45f2200fd09fe313170e3fd0a0e100b0ebfd442b0eb0fd09fe0211fd45e0fd0a0f,0xd0a0001fd46d10fd472011fd09ffd09ffd479fd09fe501fd0a0001fd47f11fd4860e6cee65cecefd4680fd48d0fd48e2020f290fd46e0e4cebd0e3fd47a0e21f,0xd48f1e0b2b20e0b00b0ce0fd4900e4f29e10eefd0a1020e21e200b0b00e1130e6101511fd46910e41bd0e21e10e01030e87ef50fd4917ec2d6fd492d6e6fd493,0xd6e0007e32e1d6e1009e10e1fd494fd495fd496fd4970e07e5fd0a2e209900fd498fd4990ef20fd49a0ef40fd0a3b2b2fd49b0e09e10e09e00ef207e20e5b003,0xe19e00ef31fd49c0ef40fd0a411fd49d0e3fd49e0e3fd495020ef107e40cc0e3fd49f0e3b0030e6fd4a00e430e077b0fd43e07fd4917e8b007e1fd49a77fd49,0xc7e0b0e900b0e407e0211fd4a10990011007e5fd0a5e2019001e00e11c3c31d6fd492d6e11c5c5fd0a62e5010b01b0155b2b21e0bbbbfd077fd0771121010b00,0xb01b021d6d61d61011fd016b2e501e02e0ae0d6e0ae22a55fd49b4fd49da40b0b00110ae02209900110ae2fd4a12121e0afd0a70e1d6fd493d6e10e220e4fd49,0xe0e030e11fd4951100140e410e1110e120e71e20e420e0fd498040e2110e3fd49f0e030e11b00e1330e210e31b0fd0a8e011fd4a20e71e10e41e0fd47c10e02f,0xd4a312010fd016fd0160e310990e01e000fd499040e2110e91fd0a9fd0a910e31e0b0edfd0aafd3befd0aae2b0e2fd4a4b0e82e6fd4a52e8cc2e002e052e002e,0x32e002e0fd4a62e00fd0aae2fd4a7fd0aae5fd4a8fd0abfd0abfd4a9fd4aafd4abfcdfd4adfd4aefd0abfd4affd0ab07ef00fd4b07e3b0b07eb2fd4b12fd4b2,0x29900fd4b32009900fd4b4fd4b50e2]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2:List (List Nat):=[[y3,y4p,y2,y5,y0,y1,y4],[y3,y2,y5,y0,y1,y4,y27],[yf,yp,y2,y5,y0,y1,y4],[y2c,yf,y2,y5,y0,y1,y4],[yf,y3,y2,y5,y0,y9,y1,y4],[yb,yf,y3,y2,y5,y0,y1,y4],[y1H,yf,y3,y2,y5,y0,y1,y4],[yf,y3,y2,y5,y0,y1,y4,y8],[y1v,yf,y3,y2,y5,y0,y1,y4],[yf,y3,y2,ye,y0,y1,y4],[yf,y3,y2,y5,yt,y0,y1,y4],[yr,yf,y3,y2,y5,y0,y1,y4],[yf,y3,y2,y5,yI,y0,y1,y4],[yf,y3,y2,y5,y0,y1,y4,yc],[ya,yf,y3,y2,y5,y0,y1,y4],[yO,yf,y3,y2,y5,y0,y1,y4],[yf,y3,y2,y5,y0,yi,y1,y4],[yx,yf,y3,y2,y5,y0,y1,y4],[y3,y2,y12,y5,y0,y1,y4],[y3,y2,y5,y0,y3V,y1,y4],[y2K,y3,y2,y5,y0,y1,y4],[y3,y2,y5,y0,y1,y4,y5V],[yp,y3,y2,y5,y0,y9,y1,y4],[yb,yp,y3,y2,y5,y0,y1,y4],[yp,y3,y2,y5,y0,y1,y4,y8],[yp,y3,y2,y5,yt,y0,y4],[yp,y3,y2,y5,y0,y1,y4,yc],[ya,yp,y3,y2,y5,y0,y1,y4],[yp,y3,y2,y5,y0,yi,y4],[y3,y2,y5d,y5,y0,y1,y4],[y1I,y3,y2,y0,y1,y4],[y3,y2,y5,y0,y21,y1,y4],[y4q,y3,y2,y5,y0,y1,y4],[y3,y2,y5,y0,y1,y4,y7X],[yF,y3,y2,y5,y0,y9,y1,y4],[yb,yF,y3,y2,y5,y0,y1,y4],[yF,y3,y2,y5,y0,y1,y4,y8],[yF,y3,y2,y5,y0,y1,y4,yc],[ya,yF,y3,y2,y5,y0,y1,y4],[y3,y2,y2w,y5,y0,y1,y4],[y3,y2w,y5,y0,y1,y4],[y3,y2,y5,y0,y5W,y1,y4],[y30,y3,y2,y5,y0,y1,y4],[y3h,y3,y2,y5,y0,y9,y1,y4],[yb,y3h,y3,y2,y5,y0,y1,y4],[y3,y2,y5,y0,y9,y1,y4,y2b],[yb,y3,y2,y5,y0,y1,y4,y2b],[y3,y2,y5,y0,y1,y4,y2b,y8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2:LN true stop_T 8 stop_d_8_2:=lSF (nl:=1236) (nx:=stop_x_7) (dH stop_P 2528 42 [0xe7b0b00ef70fd4b60e020e070e2cc0e230e070ec2fd4b72fd4b8220020ef50f13f130e8b0efd00fd0ace0211fd4b90fd0adfd0ad0021120221fd4a612fd4baf,0xd4bb011fd0acfd0acfd4bcfd0aced01fd0ad00fd4bd11fd4be117130e2fd4bf00fd4c00e01300fd0adfd0adb0e27b0b0fd4a4b0e800b0b03b0e507fd4c17e3fd,0x3947e4fd4c27e2b000fd4c307e32fd4c42fd4c52299200fd4c62007e5fd0aee20fd4c799f13f130fd4c8f9a00fce0e0f1377b007fd4cb7e8fd4cc7e5fd4cd77b,0xea00b0e5007e0211fd4ce0990011007e5fd0afe2019001e00e12e152e0bb2e0c5e02fd0b0fd4b12c32c3c3255fd4b7211422bb2e0fd0b0fd3bffd0b0fd0b02e,0x10b02e017b0fd4c42212e0fd4cf2fd4cf0f280f28fd4d0fd0b02209900fd4d1fd4d202e0577c3002e5fd4d327fd4cf20f28f2802209900fd4d4fd4d502e2fd4,0xa52e0522c8e02afd4b2aa255fd4b82fd4b9242e0fd0b1fd3c0fd0b1fd0b12e0fd4a1fd4c522fd4ce2fd4cf22fd4d62fd4d7fd0b10e1250e1b0b00070e0b00020,0xe2fd0b20fd0b2e00e12e50bdbd0ea2e00fc50e0220e4220e0f13002e152e0d22e0f2ae020fd4b30e03300110b02e01fd4a6b02e04422d22e0fd0b3fc6fd0b3fd,0xb30221fd4c62210b02e017b02fd4d6fd0b4fd0b42e00e0fd4d8fd0b3e2fd4d9fd4dafd4dbfd4d1fd4d5fd4dcfcffd4de09092e202fd4df0e1b0b00e0b0b0007,0x20e2fd4e00fd4e10e32e50fd02efd02e0ea2e00fd3c30e0220e4220e0fd4e2007bae2fd4a7bae05007ba7bd7e6009e10e1bafd4bcbae0007baba7e2fd3947e5,0xbae07e3bae27e3fd0b5fd4d0fd0b5fd4d7fd0b59900fd4d8fd0b5007e2f280e2fd4e399f13f130fd4e4fd4e500fd4e60e0f13b2b25fd4a8f1950fd0b6e10e370,0x7b00b00e3f13e10e4f190e0fd3c40e2b000700b20e1fd4c70e2fd4e720f130e4fd4e30e090e3f13e00e1990070e0b000fd4e8020e290e3115fd4a9f9c50fd0b7,0xe10eaf9c0e0fd3c50e010e7f13f1300114fd4aaf3a40fd0b8e10e3707b00b00e7f3a0fd4bd0e1f3a0e0fd3c60e2b00070010e4fd4e920fd4d90e5b70e3fd4ea0,0xe0114fd4abb540b5d4e0b50fd4b40e03300110e1b5fd35ab5fd0b9fd3c7fd0b9fd0b90101fd4c8b5b510b01b0017b02fd4d12fd4ebfd4e4fd0b9e2fd4ea0fd4e,0xc0e0fd4edfd4ee0909b7fd4ecb7e03770e4b7e1fd4efb772fd4f0fd4d520fd0bae1fd4f1fd0ba70e0fd4f29f13f13fd4f30fd4f4fd4ecb5114fcdb740b7bce0b,0x70fd4b50e03300b71fd4be1b703b7fd35bb7fd0bafd3c8fd0bafd0ba0101f9ab7b71fd4dafd4e2fd4e5fd0ba0fd4ecfd4f500f11fd452f11e200700fd4f6fd4f,0x700220e0f28f280070b50e0f13f1300fd4f800114fd4adf1140fd0bbe10eaf110e0fd3c90e010e7fd4f50e0cee0fd4aece50ce0bdbd0e5ce0fd4f9b00b00e1f1,0x3e10e1ce0fd4bf0e1ce0e0fd3ca0e0cece0e1b00070e0fce0e2fd4fa0fd4fb2020f130fcf0e4fd4e60e0fd4fcfd4fd0f130fd4ed0eaf6030e1b0b00070e0b000,0xfd0bc020e2fd0bc0fd0bce2115fd4aff6050fd0bde10e7f600fd4c00e1f600e0fd3cb0e010e3fd4de0e1f13fd4ee0e47ef50fd4c17ee25fd4fe5eafd4ff5e007,0xe3fd0bee2cdfd500b4fd501cdfd502b4fd503b4fd01ae50e1b4fd504cdfd5050e07e550e2fd5065e10fd507fd50800fd5090e0507edfd4c27e7fd4c27e9fd0c1,0x11fd50afd0c1fd0c11fd50112c2fd50bc2e211007eafd0c3e07e1f290e5fd50c019f29e001e00fd48a0b0139f29e1001fd50d1fd50e100fd50f0e0f29007e3f9,0xdf9dc2fd510c2fd503c22007fd0c5e37e3009e10e1fd511fd512b4fd5130e07f217ef90f9dfd514f9dfd515f9d9900fd516f9d007e5f130e3990e0fd517fd518,0xef20fd4c30ef40fd0c611fd5190e8fd504020ef307e40cc0e13e30e0fd50d0fd5130eab00e75e0b15fd4fe5e1fd077fd0c7fd395fd0c7e2b111fd5140b1e01f,0xd501010b1fd51afd51bb124114bb5f0455fd077fd077b1fd4c4b1e3fd51cb02552255fd51d5fd51d550bd0bd5e1fd51e5fd51f5035e10fd520fd5210fd5225ae,0xfd523afd524fd525afd503ae4fd526ab00fd51d50ae02205e1fd527500fd528fd52905e3aafd396ae0c8aafd50aafd515a24fd519a455ae0fd4c5a5522fd51d,0x25e0fd52a5e0fd52b5fd52c5e105fd4ff5e100fc30e0f2a0011fd5160e71fd5040e14405f62550e0fd4c60e55fd52a5e13e020e733fd52d8fd520fd5298e0fd5,0x2e8e10e13e020e2fd5060e3fc40e6b00e4fd50c0e9f220ef40fd4c70e9205fd51e5fd52b50ee3e00e8fd5070400fd3990e0d40011fd5170e71fd50d0e1fd52ff,0xd530f410e1fd4c80e7fd531b0032fd5202fd5320e43e0fd5333e2fd5343e00e23e0fd5330e0fd5350fd53610fd5130e42fd537fd52920fd0c8e10e33e10e0fd5,0x330e1fd5080400f7e0e0bc0011fd5180e3f420e1f9a0e23fd52d3e0033fd5333e400fd5090e3f990e4fd50f0e4b00ebf4e0ebfce0ed5fd5225fd52c550e020fd,0x1a0e0fd52e0ef10fd5380e0fd5340e4b0ef209e1b0e902e9002b3ea2299229e7029922009ee0b3e57ef00f020e27b0b07e4b0e62fd5392fd53a29900fd53b20,0x9900fd53cfd53d0e3b0e79e3b0e09e5b0e609e0211fd53e2219e1fd53f9e101100119ef200e119e001b3ef11fd540b3e02009e50e09e6b3e4b0b09efa02fd54,0x12fd54229e00b3efe1b0ef100e1211fd5430e89e10ef019e10ef002e5c5e02fd0c9fd539211fd54102e01902e0fd544925211422bb2e1fd44322fd5450b00b02,0xe25e1fd5465fd5460bd0bd5e50fd547fd54802e0fd54929fd54a992e0fd54b20b02e1fd54620bdbd02203300fd54cfd54d02e5c8e02afd53a2fd53e2fd542252,0xfd543242e1fd4442e155fd54655fd54e5e302b300250e0f2af2a00fd53b011b3e50e0190e14402d20e22e10e22fd54e0e120e7fd54f8fd547fd54d8e9b3040e0,0xd4d400fd53c001b300b3e60e0190e1b3b3b50e1b5e10e4b5b52fd5472fd5500e5fd5510e7fd5510e0b3e30e42fd552fd54d20fd0cae10e33e10e0fd5510e1b30,0xb3e1bcbc00fd53d001b300b3e5b70e1b7e10fd54f0e1fd5510e17ef91244fd5534e0fd5544e03ea007e34e0fd5554e0fd5564e03ea07e53ee07ef704fd5574fd,0x55843e407e53ee07ef11411fd559441fd55512fd55afd55b03e407ed3ef41007e344fd55cfd55dfd55efd55644007fd0cbe37e3003eb07fd2e27ef303e107e04,0xfd55f4fd56043e407e53ef1011244fd5534e054c5c5fd0cc411fd55f04e01fd5550104fd561fd5624558e0bb4f9f44fd077fd0770b00b02112244fd5634fd563,0xfd03e0fd03e8ecfd5648fd565fd5668fd5568e00b0b00fd56340ae02203300fd5674fd5684e2ae04fd5544e054ae1fd559afd560a558e2ae04e1fd5634e1a82,0xe111010b00b02e01e02e21212e1011fd01ffd569fd0cdfd0cd2fd56a22c52c5221e1033001e202e3110fd56b2fd56c22525110b0b00110fd01ffd01f02203300,0x110fd56d002e3fd56e2022fd4452242e2122112e1fd56ffd0cefd0ce2fd57022c82c8fd57122fd572fd5732fd57422525aa0e2220e82e010e120e12e10e6fd57,0x50e1f2a0e21e60e1fd5760e13e300220e02e00e022]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3:List (List Nat):=[[yc6,y3,y2,y5,y0,y1,y4],[y3,y2,ye,y0,y1,y4,y2b],[y3,y2,y3e,y0,y1,y4],[y3,y2,y5,y0,y1,y4,y2b,yc],[ya,y3,y2,y5,y0,y1,y4,y2b],[y3,y2,y5,y7Z,y0,y1,y4],[y80,y3,y2,y5,y0,y1,y4],[y3,y2,y5,y0,y1f,y1,y4],[y3,y2,y5,y0,y1f,y4],[y3,y2,y2a,y5,y0,y1,y4],[y3,y2,y5,y0,y3i,y1,y4],[y3,y2,y5,y3S,y0,y1,y4],[y3,y2,y5,y0,y4a,y1,y4],[y2c,y3,y2,y5,y0,y9,y1,y4],[y2c,yb,y3,y2,y5,y0,y1,y4],[y2c,y3,y2,y5,y0,y1,y4,y8],[y2c,y3,y2,y5,y0,y1,y4,yc],[y2c,ya,y3,y2,y5,y0,y1,y4],[y3,y2,y82,y5,y0,y1,y4],[y50,y3,y2,y0,y1,y4],[y3,y2,y5,y0,y5X,y1,y4],[y3U,y3,y2,y5,y0,y1,y4],[y4g,y3,y2,y5,y0,y9,y1,y4],[yb,y4g,y3,y2,y5,y0,y1,y4],[y1T,y3,y2,y5,y0,y9,y1,y4],[y3,y2,y5,y0,y9,y85,y1,y4],[y86,y3,y2,y5,y0,y9,y1,y4],[yT,y3,y2,y5,y0,y9,y1,y4],[yb,y3,y5,y0,y9,y1,y4],[y3,y2,ye,y0,y9,y1,y4],[y3,y2,y5,yt,y0,y9,y1,y4],[yr,y3,y2,y5,y0,y9,y1,y4],[y3,y2,y5,yI,y0,y9,y1,y4],[y3,y2,y5,y0,y9,y1,y4,yc],[ya,y3,y2,y5,y0,y9,y1,y4],[yO,y3,y2,y5,y0,y9,y1,y4],[y3,y2,y5,y0,y15,y9,y1,y4],[y3,y2,y5,y0,y15,y1,y4],[y24,y3,y2,y5,y0,y9,y1,y4],[y24,y3,y2,y5,y0,y1,y4],[y3,y2,y5,y0,y1X,y9,y1,y4],[y3,y2,y5,y0,y9,y1,y4,yh],[y3,y2,y5,y0,y1,y4,yh],[yo,y3,y2,y5,y0,y9,y1,y4],[yo,y3,y2,y5,y0,y1,y4],[y2s,y3,y2,y5,y0,y9,y1,y4],[y3,y2,y5,y0,y9,yi,y1,y4],[yx,y3,y2,y5,y0,y9,y1,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3:LN true stop_T 8 stop_d_8_3:=lSF (nl:=1236) (nx:=stop_x_7) (dH stop_P 2377 68 [0x2e90e72200220efe0b0e30e62e70efb1bae40e98fd5698fd56f8e70bae10ee7e40bd0e13e30e0bae10e7fd5770e43e0007ebb0e607e02fd56a2fd57029900fd5,0x752007e5fd5787e109900fd579fd57a0e510e91b00110211fd57b0e3fd5790e1d40e31e101e10e4fd57c0e13e3001e0001b00e11b0010b0b00e02fd57d12010f,0xd01ffd01f0e33e10e01e1011b011b00e310e3100110e2fd57a0e1bc01e201e10e0fd57e0e1330ef61fd57f0200211fd5710efe0b00ef11b0e10e2fd5800e020e,0x7b00eff0b0e60e1211fd5720ef12b0ef300e12fd56b2fd573220fd581020e23e10e970e4cc0e0fd5770e4fd0cfe20e0fd5820fd5830e23e10ef70b0e7fd446b0,0xe90fd0cfe02fd56c2fd5742fd584200fd576200fd0cfe1fd585fd0cfe50fd586fd58700fd57cfd57e0e47ef50fd4cb7e640e17e02f9efd588f9ee6fd589f9ee0,0x7e3fd58afd58bfd58cfd58dfd58efd58ffd590fd591009e10e122f9ee107e5fd0d0e209900fd592fd5930e37edfd4cc7e7fd4cc7e9fd0d111fd594fd0d1fd0,0xd11fd58d12fd595fd5960990011007eafd0d2e07e1fd0d2e20e119001fd5971fd59810fd5990fd59a139fd59b930e11b01b00e47ef11fd0d3fd0d31fd59c12fd,0x59dfd591fd0d311fd59e09900110e07ecfd0d4e20e213990e11b01b00e019001fd59f1fd5a010ef10fd4cd0ef408fd5a18fd5a28809e10e03e00ef207e20e59e,0x10e03e00ef401441f9efd588f9ee11c5c5fd0d51e3011fd58d11011fd5a3155fd5a122bbbbfd077fd07711010b00b01b0112121e0a1011fd022b1fd0d5220330,0x1e1ae0fd5a4fd5a5ae1fd5a6fd591ae0f9ee0ae2fd594afd59ea55fd5a2220b0b00110ae02203300fd5a71fd5a81fd5a900ae0fd4ceae044121e0afd0d60e14,0xfd5894e10e21e10e6220e11b00e21e00e51b0110e120e71e20e420e0fd592040e31fd5971e0fd59f10e61b00e11b00e01e00e51b001211fd5aa0e51e10e41e00,0x1b00e11b00e0fd593040e31fd5981e0fd5a010e310b0b00e02fd5ab12010fd022fd0220e33e10e0110e01e00010e11e00b0ef0102e5fd5ac223e7002cc2e002,0xe0fd5ad2e0fd5ae2e03ea0fd0d7e13ef3007ef003e207b0b07eb2fd5af2fd5b023ef100b0efd00fd0d8e022112fd5b1221fd5ad12fd5b2fd5b323e4011fd0d8e,0x73efa100b0e322fd5b4fd5b5fd5b6fd5ae2200fd0d9e30e23eb0b0e0fb5b0ef30330fd0d9e022fd5b722fd5b823e40fd0d9e13ef702e5c5e02fd0dafd5af211f,0xd5b702e01fd5ad02e0fd5b9fd5ba2558e022bb2e812e0fd5bb2fd5bb0fd0230fd0238ecfd5bc8fd5bdfd5be8fd5ae8e00b0b00fd5bb20fd023fd023022033004,0xe12e1fd5ac2e0522c8e02afd5b02fd5b12fd5b82558e22e244fd5bb4e188112b1c3f31c3e1b1e2112e1b155fd5bf4114bbc3f83c3c3b1b1fd3cfb1b11121fd5c,0x102b1fd545112c3c3fd5c1c3fd5c10b1e1fd0db2209900fd5c2fd5c302e11121fd5c01b02e412122fd457b111fd0dcfd0dc2fd5c422c52c5b2e3d6d620b2e1,0x1e2b2fd5c5b2e0521e2c31d6fd4921c5c5b1b12e2155b2b21e0bbbbb1e01010221fd5c621e0a1011b1b1b2e401e22252e0bb2e0c5e02b1fd5c7211c32c3c3255,0xfd5c8211422bb2e0fd0ddfd3d0fd0ddfd0dd212e21fd5c6fd51c2212e0fd5c92fd5c9b1fd0dde0fd5cafd0dd22fd5cbfd0defd0defd5ccfd5cdfd5cefd5cffd5,0xd0fd5d1fd5d2bbfd5d3bbfd5d4fd0dfe15e4fd5d555fd5d6fd5d711fd5d8fd0dffd3d1fd0dfe1fd44711fd4cffd5c111fd5c9fd51d55fd546fd56311fd5bbfd0,0xdfe6fd5d9fd0dfe5155b2e11e1b2e111fd5da1fd5db1fd5dc115e0f235e0b1fd395b1b1fd5ddb1b1b2b2fd4d0b1b1b2bab20fd5caba5e18fd569b1885e6fd5d9,0x55fd5d95e5b1b2b2fd0e0b1b1b2bdb20fd0e0e0c5c58fd0e0b18e15fd5de5e18b2fd5dfb2b2fd5e00fd5e15e588b2fd5e2fd5e3fd5e4b205fd5e55e1f245fd3d,0x2fd0e1b12b220b2b2f19fd51e5e5b25b2b25b1b2b2c50b2b2bdfd0e15fd5de5e41141145e21013e010e0b2fd5e6b2b21122b1215fd5e75e11c5c5b11e1031301,0x313151e1f325fd3d3fd0e2011f9c5e0151011bd5e11e051003133001e2f434fd3d4fd0e34212011f3a2114e1141144114011fd0328e01e0b64151e60330011f,0xd5e81e00f44befd3d5fd0e4011b5b121241e0be121511be1fd5e9011d4b2b2b111c51e503301131e0fd5ea1e0311bee1110b2e31e022b12b6e011c5e01b1fd5e,0xb1e14115e01fd5ecfd5ed11f45b6fc7fd0e5011b741e0b611b6011bcfd5dffd0e51e30330011fd5ee1e03112fd5ef21b1fd5f0214fd5f14e0511c5e01b1fd5f2,0x1e1011be010115115e01b2fd5f3b21f4f4fd3d7fd0e6011f114e0141011fd037b2e4103301101e0fd5f4141f845fd3d8fd0e7b12b220b2b2fd5cbfd51fb25e0b,0x225e1b2b25b1b2b2c50b2b2fd0e7fd0e75fd5e05e615e011411415e010e0b2fd5f5b2b210ef215ef400ecfd5e10e95e70ef40122b115fd5e71c5c5b1115e1151,0xe1f505fd3d9fd0e8011fd5cc5e0151011fd0e85e11e000115501e30e650e7550ef215e90ef00550e7f854fd3dafd0e94212011fd5cd4e01211441144114011fd,0xe98e01e6b64151e0033011fd5f61e00f63befd3dbfd0eafd5c211fd5ceb121241e0be1fd5dabe1fd5e9fd0eae1b2b2b111c51e34b2e21fd5f611fd5f71e00b2,0xe3114bef51bee0fd0eafd3dcfd0eae1fd44811fd4d1fd520b2b2fd5474114fd5f801b010fd5f9b04bee5fd5dabee7fd5fafd0eae2fd5e2fd0eaedb2e11fd5e81,0x1fd5ee114e0fd5fb11fd5fc4b201310b231b6fd5f7122b12b6e011c5e01b1fd5fd1e30115e01fd5fefd5ff11f64b6fd3ddf3dfd5c311fd5cf41e0b61fd5db1b6,0xf3de1fd5e3f3d1e1fd5f5181e1fd5f711fd60010fd601b01b0fd602012b6e310f3de4fd603f3d713151210108fd6048313fd605fd6060fd6071fd5f7be4b6fd2,0xf5b6e0f3dfd3def3de1fd44911fd4d2fd52188fd54881144b6e5fd5dbb6e7f3de2fd5e4f3de5fd5e6181e0fd5ea11fd5f44114e02fd60821b1fd60914fd5f144,0xc5e01b1fd60a11be11be115e01b2fd60bb21fa14fd3dffd0ec011fd5d04e0141011fd0ecb2e8001e0fd60041fd2f75fc8fd0ed0ce0ce42b12fd5225e1fd5dc5f,0xd5dc554fd60c445e30bd0bd4c5b14fd0ed5fd5e55e141fd60d1e0b2b24e014fd60efd60f4fd6104e0013e010e0b24fd5fb4e215e1151228e218181e301130101,0x1315e0f655fd3e1fd0ee011f605e015115011bd5e11e20011330011fd5fc1e001155]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4:List (List Nat):=[[y1U,yb,y3,y2,y5,y0,y1,y4],[yb,y3,y1k,y2,y5,y0,y1,y4],[yP,yb,y3,y2,y5,y0,y1,y4],[yb,y2z,y3,y2,y5,y0,y1,y4],[y28,yb,y3,y2,y5,y0,y1,y4],[y28,y3,y2,y5,y0,y1,y4],[yb,y3,y2,y1c,y5,y0,y1,y4],[y3,y2,y1c,y5,y0,y1,y4],[y2L,yb,y3,y2,y5,y0,y1,y4],[yb,y3,y2,y5,y0,y1,y4,yl],[y3,y2,y5,y0,y1,y4,yl],[yw,yb,y3,y2,y5,y0,y1,y4],[yw,y3,y2,y5,y0,y1,y4],[yb,y3,y2,y1d,y5,y0,y1,y4],[yb,y3,y5,y0,y1,y4,y8],[yb,y3,y2,ye,y0,y1,y4],[yb,y3,y2,y5,yt,y0,y1,y4],[yr,yb,y3,y2,y5,y0,y1,y4],[yb,y3,y2,y5,yI,y0,y1,y4],[yb,y3,y2,y5,y0,y1,y4,yc],[ya,yb,y3,y2,y5,y0,y1,y4],[yO,yb,y3,y2,y5,y0,y1,y4],[yb,y3,y2,y5,y0,yi,y1,y4],[yx,yb,y3,y2,y5,y0,y1,y4],[yc7,y3,y2,y5,y0,y1,y4],[y1H,y3,y2,y5,yt,y0,y4],[y1H,y3,y2,y5,y0,y1,y4,yc],[ya,y1H,y3,y2,y5,y0,y1,y4],[y1H,y3,y2,y5,y0,yi,y4],[y3,y2,y5,y0,y1,y4,y8,yc8],[yc9,y3,y2,y5,y0,y1,y4,y8],[y3,y2,ye,y0,y1,y4,y8],[y3,y2,y5,yt,y0,y1,y4,y8],[yr,y3,y2,y5,y0,y1,y4,y8],[y3,y2,y5,yI,y0,y1,y8],[y3,y2,y5,y0,y1,y4,y8,yc],[ya,y3,y2,y5,y0,y1,y4,y8],[ya,y3,y2,y5,y0,y1,y8],[y3,y2,y5,y2Y,y0,y1,y4],[y3,y2,y5,y0,y1,y4,y8,yh],[yw,y3,y2,y5,y0,y1,y4,y8],[yU,y3,y2,y5,y0,y1,y4],[y3,y2,y5,y0,yi,y1,y8],[yx,y3,y2,y5,y0,y1,y8],[y3,y2,y5,y0,y87,y1,y4],[y3,y2,y5,y0,y2v,y1,y4],[y3,y31,y2,y5,y0,y1,y4],[ya,y1v,y3,y2,y5,y0,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4:LN true stop_T 8 stop_d_8_4:=lSF (nl:=1236) (nx:=stop_x_7) (dH stop_P 2608 115 [0x2e0ae0c3fd42dae222a55fd6114fd612a4fd6132fd6142ae0fd5d1c30ae02209900fd615fd6160aafd3e5ae0fd54b2fd5d12c3fd617c3afd0effd6132fd6142e,0x1ae0fd5d22bbafd0f0e022fd618fd0f1fd0f1fd619fd61afd61bfd61cfd61d2e3fd44a2e3afd61e22c8c8252a2fd61f25242fd62022fd5d222fd6212fd622fd0,0xf02aa2e1fd4a522c8e02afd6232c3c3225e02fd624fd62522fd626fd627224fd6282e1fd6292fd62afd5d32bbafd0f2e022fd62bfd0f3fd0f3fd62cfd62dfd62,0xefd62ffd6302fd0f2fd3e6fd0f2fd0f2fd52622fd5d322fd6312fd632fd0f22e0ae1fd629afd62afd5d4b1b1ae02209900fd633fd6340ae0d6e0ae22a5a55fd6,0x354fd636a4d6d6ae0fd4d32fd5d42d6fd637d6afd0f45e0a22afd6385fd639ac8c8a5e0fd63a54fd63bfd63c40fd618fd62b0fd5d550fd0f5e05e3fd63a500fd,0x63dfd63e0fd3e7fd0f55fd5d555fd63f5e00e750e7550ef215e90ef90fd619fd62c0fd5d65e10fd0f6e055fd63a505e10fd640fd6410a2a2fd3e8fd0f6fd5275,0xe3fd5d65e1fd6425ac8c8a25e0fd63a54fd643fd644455fd0f6e0fd6455fd6465e20efd05ef500e830e0550ef40fd0f6e20e1550e74b6b6422a44fd6474c8c8a,0x4b6b64558e00fd61afd62d0fd5d740fd0f7e0440330fd6484fd6494e1fd3e9fd0f74fd5d74e188fd615fd61bfd62efd63311f01e144fd63d88fd640fd6488fd6,0x49fd64a1fd64b4e1fd3eaf01fd567fd5a7a2a24141be1fd64c1bee01fd5da215befd64df01e4fd64efd64f5bebe4fd650fd651fd6525fd6445b6fd64a4bee0f0,0x1fd3ebf01e1fca11fd4d4fd52888fd54c8fd56811fd5a84fd65301210fd65424beef70f01e2fd655f01ef00fd6561811fd65711fd6581151312104fd65911fd6,0x5a4fd65b01310881b6fd64b4e0a22afd65cb6fd65daf0ce1fd65ef0cfd65f4e0fd63cfd6605e0fd661fd662fd663fd64abefd616fd61cfd62ffd63411f0ce144,0xfd63e88fd6418fd64a1fd64bfd6644fd665fd3ecf0c4141e0fd666f0c10fd667212fd6680b6fd669b610f0ce4fd66af0c7144108fd66b8313fd66cfd66d0fd66,0xe1fd64bbe4b6e0f0cfd3edf0ce1fcb11fd4d5fd52988fd54d81144b6ecf0ce2fd66ff0ce5fd670181e241140fd61dfd6300fd5d84be4be0fd0fae04403304e1f,0xd6644fd66542a2fd3eefd0fa4fd5a94e0fd67144544fd5d84e1fd6724e0c8c8a2be454558e2fd0fafd0fa4fd67348fd617fd621d2fd631d2fd637fd0fbe15e0f,0xd63f5e1fd642441fd64c14fd6724e01fd5da14fd67143fd0fbfd3effd0fbe1fd44d11fd4d6fd52a55fd54e41144114fd0fbe2fd674fd0fbe9fd6751511fd6761,0x1fd6771141fd5da11fd67844fd67911fd67a54115e1aafd622bafd632baaa5fd5d95aafd0fce1aa5e888fd64dfd655fd666fd66f8e05e0afd396aafd67baafd4,0x5bafd4d7a5e0afd56fa885e3fd5d95e6fd6745e0afd0fcafd0fcfd0fcc8c8afd0fca85fd67c5e18fd67dfd67e88fd67f8e050f19f190b2b20bdbd05ef10fd645,0x500fd656fd6700fd3f0fd0fda2a2fd52b5e0b2fd63925e1b25e1fd6755ac8ac8fd0fd5fd67c5e1fd68054fd681fd68245e0fd6805fd6835e0a22a25e0ac8c8a5,0x5fd68054fd684fd68540f9cf9c0110bdbd05e30110fd3f1fd0fe51551155fd6805e0fd68650f3af3a0110fd032fd03204e0515b61b6b6004403300fd64e1fd65,0x714e0fd3f2fd0ff42a2244fd6474454414e1fd6764e0c8a48e0b64558e0fd6878e00b5b50110d4d4044033001104e0fd3f3fd100a2a24141e02be1fd5da215be,0xfd67dfd100e2fd6874fd6884e0fd689fd68afd68b5fd6855b6fd688b6e6044a22a2fd68cb6fd65db6e1afd101e1fd68dfd101fd68e44fd682fd68f5e0fd690fd,0x691fd692fd688be0b7b70110bcbc04403300fd64f1fd6581fd67303fd3f4fd1014141b61fd6771b6fd67efd1014fd688fd69344bebe442fd69424afd695244fd,0x6714e0544c8e04afd6964be445e048fd697880f11f110110fd037fd03704403300110fd3f5fd102414e18e1fd6938e00cece0fd5dc50bdbd0554e0fd6984fd69,0x9fd69a4fd69b4e005e1fd646500fd6504fd6594e1fd3f6fd10342a2fd52c55fd5dc5e14fd69c445e24fd6794e0c8a4fd1035fd67f554fd69dfd69e45fd686fd6,0x89445e2440fd63c038e0fd6440388a22a25e0a8c8afd6828fd6858e20f60f600110bdbd05e30fd6511fd65a18e0fd3f7fd104515e01fd67a15e0fd6835fd68a8,0xe30e630e888008e80ef405eb0ef003e90e530e7550e3550ef612005e50eb3e00ea30e2118e50e0150e1880e53328e20e23e0fd69f3e2fd6a03e00e23e0fd69f0,0xe08e30e428e00fd105e10e33e10e0fd69f0e330e2118e40e1338e1033fd69f3e10e530e5550e3550ef315e40020e15e10edfd6a10e0fd6a00e32e11e101402e3,0x18e6008e011402fd6a222f2a2f2a1e741011402fd6a3223232211f9ef9e0e24fd5890e21e10e22e10e21e00e214410e120e71e20e4205f525e00fc300660fd46,0xb0fd4d80e78ba008e1fd107e005e2fd6745e90e2fd1070fd107fd107f2af2a0e38bd008e0fd6a48e5fd6a58e1fd5e28fd66f8e2fd6a68e5fd6a78e43e050ec50,0xfd6a8205e0fd67555330e050e6fd6a40e430e13300fd6a90e21fd6aa0e14410e1fd6ab8b2fd670b20e1fd6ac001330e150e35fd6ad5e10e2110e1fd6ae0e030e,0x11fd6af1100140e5110e1110e71001e200fd6b00e5133104f864e00fd3fa00fd108fd1080e211fd4d90e2114ef00fd676443e8011fd108fd1083e20114e0b603,0xe44013311fd5e8114e2f104fd3fbfd10901140202113e111002151141fd6b1330114011f2a1e341e14e110113e31e0b6b61511bee111b60220214fd6b24e101f,0x2ae010fd6b30e013e010fd6b41e1211be11b6e1f33b6fd3fcfd10a31130114413e213e51130114e11e241e144113e311fd6b51fd6b612b6fd6b7b6e11fd10ae1,0xfd6b81331fd6a93fd6b93fd6bafd6bbfd6bcfd6bd121fd5ee11b6e2f66b6e0fd10afd3fdfd10ae1f4b11fd4dafd52d33fd54f41144b6e5fd677b6b63e08833fd,0x10ae2fd6a5fd10ae5fd6ab131141fd5ee11fd6be441134e1fd10bfd3fefd10be14e021044fd44f11fd4db8ef31c51044fd10be28e8b64e034e00101512108ebf,0x468fd3fffd10c41140202118e61fd6b18e0114011f2a1e141e04e11411401131e1b6b61b6022014fd6b201f2ae010fd6bf1e13e010fd6c011be11bef164fd400,0xfd10d4114418e811441e041e04414114e42b0124407124e03104e4c5c514e00714be10443313440fd6c11014451214e1f874e0fd10efd401fd10ee1fd45011fd,0x4dc8ef10fd6788e5fd10ee28ef00fd6be8e7f678e00fd40200fd10ffd10f0fd46e0fcf0e2fd52e003304e9fd6794e45e33e15e000fd10fe63fd6a63e204e4fd6,0xc2403e1fd6b044fd5fb4e23e05e34e00e223e8fd6a93e5213e305fa25e00fd40300fd110fd110011fd4de0e211445e5fd67a5e50011fd110fd1103e201140fd6,0xac13e011fd5fc118ea0efe05e503ea0ef20fd6a70e9fd6c30fd6c40e13e00ef50bee00fd40400fd111fd11100110fd4e0001200fd6c520e6beef70011fd111e7,0x3ef30fd6c63eefd6c63e600fd6c7200fd6c820b6e00fd40500fd112fd11200fd46f00fd4e10e544b6e300fd112e30e23eb0b6ec3e10fd112e13ef60fd6c930fd,0x6cafd6cb044b6e10fd113e1fd6cc0e23e1fd6cd3fd6ce3e3b60e23fd6c63e40b6e00fd40600fd113fd1130fd4710fd4e20e2b6e80fd113e13e6]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5:List (List Nat):=[[y1G,y3,y2,y0,y1,y4],[y3,y2,ye,yt,y0,y4],[y3,y2,ye,y0,y1,y4,yc],[ya,y3,y2,ye,y0,y1,y4],[y3,y2,ye,y0,yi,y4],[y3,y2,y5,yt,y0,y1g,y1,y4],[y3,y2,y5,y0,y1g,y1,y4],[yr,y3,y2,y5,yt,y0,y4],[y3,y2,y5,y0,y1,y4,y61],[y3v,y3,y2,y5,y0,y1,y4],[y3,y2,y5,yt,y0,y1,y4,yc],[ya,y3,y2,y5,yt,y0,y1,y4],[yx,y3,y2,y5,yt,y0,y4],[yr,y3,y2,y1a,y5,y0,y1,y4],[y3,y2,y1a,y5,y0,y1,y4],[y3,y2,y5,y0,y1,y4,y4f],[y3T,y3,y2,y5,y0,y1,y4],[yr,y3,y2,y5,y0,y1,y4,yc],[ya,yr,y3,y2,y5,y0,y1,y4],[yr,y3,y2,y5,y0,yi,y4],[y3,y2,y5,y0,y25,y1,y4],[ya,y3,y2,y5,y0,y1,y4],[y3,y2,y5,yI,y0,y1,yc],[y26,y3,y2,y5,y0,y1,y4,yc],[y3,y2,y5,y0,y1,y4,yc,y62],[y63,y3,y2,y5,y0,y1,y4,yc],[yX,y3,y2,y5,y0,y1,y4,yc],[y3,y2,y5,y0,y1,y4,yc,yh],[ym,y3,y2,y5,y0,y1,y4,yc],[ym,y3,y2,y5,y0,y1,y4],[ya,y3,y2,y5,y0,y1,y4,yc],[ya,y3,y2,y5,y0,y1,yc],[y3,y2,y5,y0,yi,y1,yc],[yx,y3,y2,y5,y0,y1,yc],[y3,y2,y5,y0,y2M,y1,y4,yc],[y3,y2,y5,y0,y2M,y1,y4],[y3T,y3,y2,y5,y0,y1,y4,yc],[y64,ya,y3,y2,y5,y0,y1,y4],[ya,y3,y17,y2,y5,y0,y1,y4],[y3j,ya,y3,y2,y5,y0,y1,y4],[ya,y1Q,y3,y2,y5,y0,y1,y4],[ya,y3,y2,yj,y5,y0,y1,y4],[y3,y2,yj,y5,y0,y1,y4],[yw,ya,y3,y2,y5,y0,y1,y4],[ya,y3,y2,yM,y0,y1,y4],[y3,y2,yM,y0,y1,y4],[y3v,ya,y3,y2,y5,y0,y1,y4],[ya,y3,y2,y5,y0,yN,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5:LN true stop_T 8 stop_d_8_5:=lSF (nl:=1236) (nx:=stop_x_7) (dH stop_P 2331 36 [0x7ecc50e27e9bd0e1fd114fd5ddfd114fd67bfd11499006e00fd6cf99bdbd0fd6d0fd6d100fd6d20e0bd0f6e050fc400fd6cf0e3fd4760fd4e30e2bdbd00fd6d,0x3505fd5de5fd67c5fd6a450e0c500c50bdbd0bdbd0e13e20e033fd6d4fd6d530fd32f080fd39900fd6d000b2b2fd4e40e7b2ba00fd6d6ba0fd115fd11508b2b2,0xfd67d03e488b2fd5e2b25fd6d7fd6d80b2b2fd115fd115d4d40e3b2bd00fd115fd1150fd6d43e5fd6d93e5fd6da3e4fd6dbfd6dc3e7fd6d900fd6ddbafd6deba,0x88fd6dffd6e0fd6e1fd66f8800fd116fd6e2fd116bdfd116fd1160fd6e3070e23e4fd6e43fd6e53fd6d930fd330080f7e00fd6d100fd4770fd4e50e6fd116f,0xd11608fd5df8fd67e8e3fd6a58830fd1160fd116fd116bcbc0e2fd6d53e4fd6d93e60f6f050f9900fd6d200fd47a0fd4e60e6bdbd05fd5e55fd67f53e4fd6a63,0xe00bd0bd00c5003e0bd003e2fd6e63e0fd6da3e30ee55005b20e05e00eafd6d30e05e10e335e3005e10e75f555e00fd40700fd117fd1170b2b2fd4e700b2200c,0xd20e65e5fd639550e05e3fd6a85e00b2b2fd117e75e20e15e90b2fd6e7b2b205e300b2fd6aacdfd6e80ebfd6e90e9700330ef11511fd6800ef003e00ef81811f,0xd6810e8fd6aa020efe0fd6ea0e13ef300e9fd6eb0e020e2c50e27003300fd6ec0efb0811fd6820e3fd6a90ef50fd6ed0ef20b2b20305b2b2fd6ee0e3fd6d40e4,0x30e13300fd6ed003e20e0b2e40fd6ef001330e1b20e15fd6f0fd67050fd118e10e33ed0e0b2b20e6fd6e74030fd6ab0e4fd6d50e030e2fd6ea0e03e100b2b20e,0x8330e9330e3330ef21511fd68300fd6ac0ee3e10e4fd6ef0ea5e10e2500fd6e90e9110e55e50e5550e05e000fd6f1200cd20fd40800fd119fd1190fd47b0fd4e,0x80e95e2fd5e75e8fd6ad5e000fd119e35ed00fd6f2fd6afcdfd6f30e0fd119e15e20e2fd6e95e10fd6f4fd6f500fd6f60e050ef01811fd6840e3fd6ae0e3fd6a,0xf020ef1070e4c50e13e1fd6f73ef300fd6ec0ef30fd6f80e020e7330efd0811fd6850ef803e90e2fd6f4040e2110e1fd6f70e03ea0e3511fd6f90e510e01e100,0xfd6fa0e51331e030e11fd6fb15010bdbd0e310330e01e00e1fd6f5040e2110e410e21001e30e4fd6f60e83e000fd6ec0ef41511fd6860e5fd6b00ef20fd6fc0e,0x1fd6fa0e44fd3354e00fd40900fd11afd11a011fd4e9001200440e64e5fd6474e23e7011fd11ae73e614451b61203ef9000b7e10012b6e300bceff40f70040fd,0x40a00fd11bfd11b0e211fd4ea0e211fd6fd0fd11be003e0411fd68703e041fd5e81fd6fefd6ff0e211fd11bfd11b3e2011fd11b33fd7003e5fd701fd7023e80e,0x1fd703fd704004be0e233b50e6b5b5fa90e0fd40e00110e21fd7050e1fd11cfd706fd11cfd7070e5fd7080e7fd708b5b51101fd7051212b5b5211fd709411fd7,0xab2b2011fd11dfd11d1fd70b11d41d41e50b2e5fd70cb2e131e1fd47f110e1fd70d040e21fd59710e2fd49f0120e010e21fd70efd11e11fd70f0e51e10e41e0,0x4fd710b540b5d4e0b50fd711b533003300110e1b5f59b5fd11ffd40ffd11ffd11f11fd531b5b51021201fd70e2fd7122fd713fd6d6fd11fe2fd6fd0fd7140e0f,0xd715fd7160b30b3b7fd714f8dbefd410fd120fd70611fd712011b51141bee01fd5fabe1b2b2fd120e51e54b2e711fd5ee11fd5ea1120b5b50110d4d40bebe040,0x33001104e0fd411fd121fd707fd709fd70ffd7131e14be1fd5fa41befd6d7fd121e2fd6fe4fd7174e0fd718fd719fd71a8fd71b8fd71cfd717fd71dfd71e0fd7,0x1f2fd7202fd7210befd5fabefd121e5bee14e1fd72208e1fd723044bebefd724b64e0bee0fd121fd412fd121e1fd453fd47dfd4a2fd4ebfd53288fd5508fd57b,0xfd5aa88bee2fd5e9bee6fd6b1bee0fd121e2fd6d8fd121e5fd6ee88fd6f98fd6ffbefd71cfd71d44fd72588fd72680b5b501fd7271401d4e010fd7280e113e01,0xfd729fd413f3c3113011b73113411fd71c3e0113011bc113ec1fd72a1fd72b1fd72c1f121f3ce1fd72d1331fd6ed3fd72e3fd72ffd730fd731fd7323e1f12f3,0x4f5af12f3cfd414f3ce1fcc11fd4ecfd53333fd551fd70811fd714f3ce1f1211fd688f1233fd69ff121fd5ee1fd717fd71df3ce2fd6d9f3ce5b2e233b2e10f56,0x40fd41500fd124fd1240b2b2fd4ed0e2fd53400330b2b2fd7150fd124e04b2b2fd68903e7fd6a04b2fd5fbb2fd718fd7250b2b2fd124e43fd6da3e20b2b2fd1,0x2403e0fd7333e3fd6fa3e5fd7343e2fd7353ecfd6ed3e7fd6ed3e40fac080fd41600fd125fd125011fd4ee0e211fd7160fd125e0811fd68a03e081fd5fc1fd71,0x9fd726011fd125fd1253e2011fd1250fd6ef3e5fd7363e30eab2b20308b2b2fd71a0e3fd6db0e43e10e0b2e403300fd6ed003e3fd7363e10e1b20ef218b2b2fd,0x68b0e0fd737020e13e00ef20fd6dc0e93e70ef90fd738040e2330e1fd6f70330e3811fd71b0e43e01e100fd7350e43e01e020e1fd739fd73a004b60e0bcbc00f,0xd73b01fd5a01103300fd73c00fd43d10fd73d0e11fd73e1fd126010fd127fd1270e310990e0110010e11e10fd73d1220e12fd73ffd74020fd128e1fd741fd128,0xfd7420e0fd743b3fd744b3fd7450fd746fd72ab511b7f79b7b7fd455b7b714b7fd747b7b70fd748bcb7bcbc0311003300110fd6b5fd6cafd6ddfd1280fd72afd,0x7490e11b7b7fd74ab7401bce010fd74b0e113e010fd74c11fd4be112210fd74d1fd74e1201fd129e010fd74f0e01b3fd750b310fd75111b7b71fd6cbfd6defd1,0x2901e0b7e00e110fd74dfd12afd752fd753fd12a0fd12be10e3b3e10e0fd72b0e1fd7540400fd41c0e0bc001130e5fad0e1fd4ef00fd6b60e1fd72b00fd73efd,0x73ffd74efd75214b61b6fd669b6e1f80e2fd755f80fd75644fd757fd7588fd7598fd75afd75bfd75cfd72cfd727faeb60b70b7fd41df8011b6fd68cb61fd6b71,0xb60bcbc0311003300fd75d1fd5ee1b6e0fd6dff804fd72cfd75e44b6f8eb6e0fd75f0fd7602fd7610fd7622f80fd41ef80e1fd456fd480fd4a3fd4f0fd53788f,0xd5528fd57dfd5ab8b6b6fd669b6e6fd65db6e3fd6b2b6e0f80e5b6e344fd76308e1fd764044fd765beb6e1f80e2fd6e0f80e5fd6f088fd6fb8fd727b6448e30b,0x7b701b601bce010fd766114013e010fd76711fd6581fd7401fd75311b6fd669b6e011f0ce01fd12dfd7681e18fd76981fd76afd76b11fd41ffd12d1b6fd6e1fd,0x12d1e20fd741fd7421fd74f001f00fd755fd7561fd768f00f00bce10e2b3fd76cb3fd76db3b30fd76e0fd76f1fd72dfd7280f8f0f000fd41c00fd7700011fd4f,0x10e6fd771f000f0011fd68d0b3b3001fd6b810fd6cc011bc0fd6e30e0fd7720e21b30e01fd72d1fd7730e37ef70f00fd5ebf00fd68ef009900fd6b3f00007e5f,0xd7747e109900fd728bc0e3330e2fd775040e0bcbc00fd77603300fd77700fd6ea0e11fd75718010fd12ffd12f0e23e10e011fd6ed0010e11e19fd743fd7441fd,0x750b3b315fd758fd7591fd7698819fd130e4fd76cfd130fd76d3e1fd7773fd6ec3fd72e38f57b38b3fd420b3b3fd130fd130b311fd4f23e58fd130e0811fd68f,0x3e3fd6b93e0b311fd130fd1303edfd72e3e4]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6:List (List Nat):=[[ya,y3,y2,y5,y0,yg,y1,y4],[ya,y3,y2,y5,y0,yg,y4],[y3,y2,y5,y0,yg,y1,y4],[y3,y2,y5,y0,yg,y4],[ya,yO,y3,y2,y5,y0,y1],[y5Y,y2,y5,y0,y1,y4],[y5Z,y2,y5,y0,y1,y4],[y3,y2,yA,y5,y0,y1,y4],[y3,yA,y5,y0,y1,y4],[y3,y2,y60,y0,y1,y4],[y3,y2,y5,y1q,y0,y4],[y3,y2,y5,y0,y1,yQ,y4],[y3,y5,y0,y1,yQ,y4],[y3,y2,y5,y0,y1,y2l,y4],[yu,y3,y2,y5,y0,y1,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6:LN true stop_T 8 stop_d_8_6:=lSF (nl:=1236) (nx:=stop_x_7) (dH stop_P 728 61 [0xe18fd75bfd76a80d7e10e23e00e03e3fd72f3fd7310e8fd778400330fd6ba0e0fd6e30e1bc00fd6e40e1d703e003300fd72f0ebfd745fd7461fd751001c4fd7,0x5afd75c1fd76bc4c400d7e4fd76ed7fd76f0e03e11fd730fd729fd7320fd3460c40fd42100d7d7011fd4f30e6d7e0c411fd6900fd779c4001fd6bb10fd6cd011,0xd7d7fd77ad7e503fd77b0e01fd7301fd77c0ef918fd5ec8fd691880fd77d020e23e10e0fd6bc0e770e4bc0e0fd6e50e4d7e20e03e3003e10e0fd7310ef50f710,0xc40fd42200d7d70fd4810fd4f40e6d7e0c4fd5edc4fd692c4fd77ec400fd6b4fd6bdc40fd6ce0d7e1fd77fd7e503fd78000fd729fd732d70fd7810e13fd7823f,0xd7020fd749101fd75e140fd133e1fd7730e23e1fd77c3fd7813e6fd783fd7843e9fd7003e30f72040fd42300fd133fd133011fd4f50e2fd133e0411fd69303e0,0x11fd133fd1333e602e00b0ee0fd134e02fd5ef2fd69423e40fd134e13ef3007ef704fd5f04fd69543e407e53ee004f90404e2200440fd42500fd135fd1350fd,0x4830fd4f60ea4fd135e24e0fd5f14e0fd6714e03ea004bc4e004e0be4e05003eb0fd135e13eefd7833e40fd785040fd42600fd135fd1350fd4840fd4f70e6fd1,0x35e04fd7864fd67143e40fd135e13eefd7843e407ef704fd5f24fd69643e407e53ee0fd34b040fd42700fd136fd1360e2fd4850fd4f80e2fd136e003e04fd5f3,0x4fd6974e103e20fd136e403e8005fb150550fd42800fd137fd1370fd48d0fd4fa0e342004e6fd137e25e0fd60c5e0fd69c5e70e03e30fd137e13e2004bc004e3,0x3e04e0fd60e4fd69b4e63ee0fd42900fd137fd1370fd48e0fd4fb0e2fd7870440e1fd137e13e20fd137e403e04fd788fd789443ec0f73040fd42a00fd138fd1,0x3800110fd4fc0e31200fd78a20e2fd138e0411fd69d03e0441fd60e12fd78bfd78c03e000110fd138fd1383e2001bc00fd138e3003eff000fd78d2fd78e20044,0xfd78ffd790fd791fd69b4400fd139e4fd792fd13970e23e3fd7803d7003fd7333e40f74040fd42b00fd139fd13900fd48f00fd4fd0fd538003e30fd139e04fd6,0xd4fd69e43e1fd6a133fd6c23e000fd139e33fd6e63ecfd6fc3e1fd7333e7]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8:List (List Nat):=((stop_d_8_0 ++ (stop_d_8_1 ++ stop_d_8_2)) ++ ((stop_d_8_3 ++ stop_d_8_4) ++ (stop_d_8_5 ++ stop_d_8_6)))
theorem stop_l_8:LN true stop_T 8 stop_d_8:=(LNa (LNa stop_l_8_0 (LNa stop_l_8_1 stop_l_8_2)) (LNa (LNa stop_l_8_3 stop_l_8_4) (LNa stop_l_8_5 stop_l_8_6)))
def stop_x_8:=t16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8:303=stop_d_8.length:=by decide +kernel
def stop_d_9:List (List Nat):=[[y3,y2,yd,y5,y0,y1,y4],[y1s,y3,y2,y5,y0,y1,y4],[y6,y3,y2,y0,y1,y4],[yy,y3,y2,y5,y0,y1,y4],[y3,y2,y5,y0,yB,y1,y4],[y2f,y3,y2,y5,y0,y1,y4],[yf,y3,y2,y5,y0,y1,y4],[yp,y3,y2,y5,y0,y1,y4],[yF,y3,y2,y5,y0,y1,y4],[y3h,y3,y2,y5,y0,y1,y4],[y3,y2,y5,y0,y1,y4,y2b],[y2c,y3,y2,y5,y0,y1,y4],[y4g,y3,y2,y5,y0,y1,y4],[y3,y2,y5,y0,y9,y1,y4],[yb,y3,y2,y5,y0,y1,y4],[y1H,y3,y2,y5,y0,y1,y4],[y3,y2,y5,y0,y1,y4,y8],[y1v,y3,y2,y5,y0,y1,y4],[y3,y2,ye,y0,y1,y4],[y3,y2,y5,yt,y0,y1,y4],[yr,y3,y2,y5,y0,y1,y4],[y3,y2,y5,yI,y0,y1,y4],[y3,y2,y5,y0,y1,y4,yc],[ya,y3,y2,y5,y0,y1,y4],[yO,y3,y2,y5,y0,y1,y4],[y3,y2,y5,y0,yi,y1,y4],[yx,y3,y2,y5,y0,y1,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9:LN true stop_T 9 stop_d_9:=lSF (nl:=303) (nx:=stop_x_8) (dH stop_P 1878 100 [0xc0e1b0e5ccf81cce2b0f0db0e2f14b0e2f03b0e2c0b0c0e3f06c0e6f1dc0e0b0b0ccf4ccce5b0f2bb0e0f0eb0e1f2cf4db0e1cbcbb0e0fd005b0e0f61b0b0cce,0x2f82cce5f1efd006fd006dedcf2df1ff2ef07fd006f2ffd006c0e1b0b0fd007e57e0f0f7e0f157e0cb7e0f087e0f207e0fd005c0e0b0e0c0fd00777f3e7e7f3f,0x7e2f217e2f047e1c0e9fd007e27e1fd007e2fd009fd00afd00afd0090f62f400e27cccc7f227ca7f417f427f4ef02f02fd2e2f9f7f837fa07b0f817f3eb07f30,0xb07b0f317b07b07b07b0caf23caf24caf02f02f32caf43caf44f45f02f02f4ff84f50f85f63f51f02f64f027e4fd2f5fa17e1c0c07e7b07e0cb7e0fd2f77e0f6,0x57e0fd00577f0d7e3f307e4fd2f97e6f5277f867e4c3f10c3f33c3fd00ffd00f00f66c3007e5fd010e20fd00ffd00f00f46f160e27b0e8fd2f9b0ec7fd011e0f,0xd012f87fd012f67fd012fd012b0e2fa2fd012f29f29fd304fd012fa3fd012fd3067fd011e2b0f88b0e2ccb0cc7fd308fd011e57e0fd309f29f29fd30afd30bf6,0x8fd30df69b0b0f89fa4b0e1cbcbb0e0fd005b0e0fa5b0b0fd312f29f53f297e3fd3147e0c07e7b07e0cb7e0fd3157e0fd3167e0fd0057edf8a7e9d6fa6d6fd31,0x9d6fd015fd01500fd31ad6007e5fd016e20fd015fd01500fd31bfd31c0e2b0e3fd31db0e0c077b0b0ccccb0e17fd31e7e0b0e0cbb0e0fd31fb0e0fd320b0e0fd,0x57b0e0f3fb0e0f28f31f28e277b0e1f8ab0f54b0e5fd322b07f28e0fd018f8bfd018fa7fd018f13f13f6afd018fd326fd018f477f28e1f6bf28e5f6cf13f13,0xf8cfa8f6dfd32df6efd32ff13fd330f13e17e0f6f7e0c07e0f4e7e2cc7e2f557e0fd33377b07e0fd3347e0fd00577f147ebf5477cbe17e6fd01afd335fd01afd,0x336fd01afd01acbe10f70fd01a007e5cb7e10fa9cbe10f8dfaa00fab0e0cbe1b0e0f34b0e0c077b0b0ccccb0e17f56b0e0facb0e0fadb0b07b0e0faeb0e0fd00,0x57b0e0f21b0e5f52b0e7cb7b0e07fd01be0fd01cf8efd01cf35fd01ccbe00fb0fd01c00fd01be1cbe270e1cbe00f8ff570e37e3fd346f717e1c0c07e8f727e0f,0x907e0cb7e03e177f037ef10fd005e27e1fd01ef48fd01efd34bfd01e3e47e63ee7b0e7f86b0e7fd00577b0e27fd01fe0fd020fb1fd020fd34dfd0203300f73fd,0x2000c0b0e2f747fd01fe1fb2fd01fe7b0fb3b0e2ccb0cc03300f75f5800fd354b0e2f760e2fd356b0f77b0e2cbb0cb7e6fb47e0c07e8f787e0fd35a7e0cb7e0,0xfd35b77b07ecfd3227e737e1f9efb5f9efd35df9e3300f59f9e007e5fd022e203300f5afb60e3b0e2f79b0e0c077b0b0ccccb0e17fb7b0e0fb8b0e0f7ab0e0cb,0xb0e03e17b0e0f04b0ef3037fd023e0fd024f91fd024fb9fd0243e47fd023e13ef30c0c0f06c0e0c5f23c5e1f10f87fa6f8bf5b7fd368b0fd3697f92b0fd335fd,0x26fd026f8ef48fb1fb5f91c0e7f36c0c0f36c0e5c5eafbac5e5c0e0f5cfd026fd026fbbfd36ffd370fd371f93fbcfbdfd026e1fd375f7bfd3773fd378fd379f,0xd37afd37bf943fd37dfd026fbefd026fd37f7fd380b0fd381b0fd3827c0f36c0c8e5c0e0fd383fd384fd028e1fd385fd386f953fd388fd389fd38af96fbf3c0e,0x1c8f24c8e1f33f67fd319fa7fd336fd028fd028f35fd34bfd34dfd35dfb9c0e4f36c0e6fc0c0e0c8e2f7cc8e5fd38ffd028fd028fd390fd391fd392f5dfd394f,0xd395fd028fd396fd028070b00b007c033070cc0cc070fd3845e0f7b5e33055fc35e30f3200fd02afd02a0fd3040f6a0e6c0e733c0e30fd02ae1cbe20e2fc433c,0xbcb0fd399f7e00f990e0cbc0c0f1dc0e0f2af43f2ae1f66fa3fd31afd326f7033fb03f73f59347fd39cb0fd39d74b0c0e6fc0c0c03e0c0e43e1f2ae2fd39ef2a,0xedfd39f33fd3a03fd3a1fd3a2fd3a3fd3a434fd3a5fd3a6fd379fd3a7f964fd3a84fd3a933fd3aa34fd3ab338fc383c0e0070b00b007c03c0070cc0337033fd3,0xac3e0fd3ad3e8c0e10f4400fd02efd02e0fd3060f470e6c0eb33c0c00fd02ee13eefd3ae3e47f82757f4e77fd3af77fd3087f6b733cb7fb2737bdbd75fba5f7c,0x5e2fd39e537bd7bdbdcccc7bd73cbfd3b0cbe13fd3b1fd3b233fd3b33e0cb0f1e050f4500fd030fd030070b0070b00fd3090f6c0fa900cbcb30e1bdbd00c0fd3,0xb4fd3b5550fd3845f5c5fd38f55cbe0fc43fd39f53070cc070cc0bd0bdbdfd030cbfd3b0cbe20e13e00fd3b6cb030fd3b70fd3b8033cbe2fd3b60fd3b9fd3ba0,0xe0cbcbfd3bbcb070b00b0070c0fd3bcfd3bd0f7b55070cc0cc073e00fd3b6cb030fd3be0fd3bf030de050f4f00fd031fd0310fd30a0f8c0e6bdbd05fbb5fd390,0x5e2fd3a0500bd0bdbdcbe20e2fd3b63e0cbcb0fd3c0fc500fc60e0cb0dc040f8400fd032fd032070b0070b00fd30b0fa80e6fd032e00c03fd3c33c0034fd36f4,0xfd39143e2fd3a13e3cc07030fd032e13e8fd3c43edfd3c53e6bef2df62bed4f50d4e1f46f68fd31bf6df8d33f8f3f75f5a3fd3c67fd3c7b0fd3c87fd3c9b0d4e,0x1befd370befd392be33fd3993fd3a2be3bebefd3cafd379bebefd3cbfd3ccd4e2fd3b1d4edfd3b933fd3c03fd3c53fd3cdfd3ce3e3fd3cf33fd3d03fd3d1fd3d,0x233fd3d3fd3bf33fd3cdfd3c4fd3cefd3d47fd3d5b0fc7b0fd3d77b6b6fd3d8fd3d9fd3daf96b6b6bce6fd3dbbcfd3dc3e0fd3ddfd3b83fd3de3cb33fd3dffc8,0xfd3e1fd3e2fd3cdfd3ced4b6f1ff40b6bcf85bce1f16fd30dfd31cfd32dfaa33f573f58fb63b6bce0b6fd371b6f5db633f7e3fd3a3fd3a4b63fd3aebce2fd3b2,0xbce5fd3ba33fc533fd3cdfd3ce3fd3e33e6b0fd3e40b0037fd3e503e0fd3e6fd3e73e1c0c00703cccc03e07fd3e833d403e1cb03e1fd3e93e00f2e040f6300fd,0x37fd0370f690f6e0e6fd037e04f934fd39443e40fd037e13ef00fd3e33e40f07050f5100fd038fd0380fd3120fd32f073b0373e0fab3e50bdbd05fd37d5fd39,0x5553fd3ea3fd3eb3c03c03e4f9933fd3a93e00bd0bd3e0cc373e0fd0383fd3b33e9fd3ec3fd3ed3e4fc633fd3cf3ee73e0b03e0c03e0fc33e073e0cc3e0fd3b8,0x3e0fd3bf3e50f2f050f6400fd039fd0390f530fd3300e6bdbd05fbe5fd3965e23fd3aa3e00bd0bdbd3e7fd3bb3e3fd3d03e7]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9:=t16 stop_d_9
theorem stop_n_9:27=stop_d_9.length:=rfl
def stop_d_10:List (List Nat):=[[y3,y2,y5,y0,y1,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10:LN true stop_T 10 stop_d_10:=lSF (nl:=27) (nx:=stop_x_9) (dH stop_P 51 14 [0xc0f81f0dc0fd001f14fd001e1f03f06f1df4cf2bcbcbf0ef2cf4df61f82fd001e1c0f1ec0dec0cbcbdcc0f2dc0f1ffd001e2f2efd001e5f07cbcbf2ff0ff15f0,0x8f20f3ecbf3fcb]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L:Lw true stop_R stop_T 11:=lSr stop_B stop_l_10 (by decide +kernel)
def T_raw : Nat := 6917267339879387596
def wit : Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.or, [3, 1]⟩, ⟨.or, [1, 0]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [5, 4]⟩, ⟨.and, [8, 3]⟩, ⟨.not, [13]⟩, ⟨.not, [6]⟩, ⟨.and, [15, 12]⟩, ⟨.and, [14, 11]⟩, ⟨.or, [17, 16]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fO T_raw x := wOK wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tS2 (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 2) (p1 := 10) (p2 := 58) (p3 := 63) (by decide +kernel) (by decide +kernel) stop_B (by change Lw true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_133783__k13

theorem PEqualNP.Outside.V_meta_133783__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6917267339879387596 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6917267339879387596 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_133783__k13.upper, PEqualNP.Outside.V_meta_133783__k13.lower⟩
