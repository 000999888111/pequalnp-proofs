import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_129313__k13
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


def WD:=[[0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xffff0000ffff0000,0xffffffff00000000,0x5050505050505050,0xffff0000ff000000,0xffff000000000000,0xf000f000f000f0,0xff00ff0000000000,0xffffcccccccccccc,0xcccc0000cccc0000,0xff00ff00000000,0xffffffffff00ff00,0xff000000ff000000],[0xff000000ff0000,0x3030303030303030,0xa0a0a0a0a0a0a0a0,4278255360,0xff0000ffff0000,0xfff0fff0fff0fff0,0xff000000ff00,0xf000f0f0f0f0f0,0xc0c0c0c0c0c0c0c,0xf000f000f000f000,0xf0f00000f0f00000,0xf0f000f0f0f0,0xf0f0f0f0f0f0,4294901760,0xfcfcfcfcfcfcfcfc,0xf0f0f000f0f0f0],[0xffccffccffccffcc,0xff0f0000ff0f0000,0x5500550055005500,0xffffff00ff00ff00,0xc0c0c0c0c0c0c0c0,0xffaaffaaffaaffaa,0xffffaaaaffffaaaa,0xf0f0f0f000000000,0x2222222222222222,0xfafafafafafafafa,0x3333000033330000,0xfffff0f0f0f0f0f0,0xf0f00000f0f0000,0xff505050ff505050,0xfff0fff0f0f0f0f0,0xfffff0f0fff0f0f0],[0xff0fff0f00000000,0xf0f0f0f00000000,0xff000000000000,0xeeeeeeeeeeeeeeee,0xaaaa0000aaaa0000,0xf0f0000ffff0000,0xe0e0e0e0e0e0e0e0,0xfa00fa00fa00fa00,0xaa0aaa0aaa0aaa0a,0xaa00aa00aa00aa,0xffccffcccccccccc,0xffffffffcccccccc,0xffffa0a0ffffa0a0,0xffa0ffa0ffa0ffa0,0x5550555055505550,0xffffff00ffff0000],[0x3330333033303330,0x4444444444444444,0xdcdcdcdcdcdcdcdc,0x3300330033003300,0xf000f000f000f00,0x30003000300030,4042322160,0x50005050505050,0xf0f0f0f0f000f000,0xf0f00000f0000000,0xcfcfcfcfcccccccc,0xa0a0a0a0a0a0a0a,0x5454545454545454,0xaa00aa00aa00aa00,0xff50ff50ff50ff50,0xafafafafaaaaaaaa],[0xfff0f0f0fff0f0f0,0xcc00cccccccccc,0x8888888888888888,0xffcc0000ffcc,0xaafaaafaaafaaafa,0x3310101033101010,0x3333333300000000,0x5f005f005f005f00,0xa000a000a000a0,0xfa00fa00fa00fa,0x50f050f050f050f0,0xffaaff00ffaaff00,0xfff0fff000000000,0xff50ff5050505050,0xcccccccccccc,0xf0f00000f000000],[0xccffcccccccccccc,0xf000f0f0f0f0f0f0,0xfff0fff0ff00ff00,0xecececececececec,0xf0f00000f0f0,0xafafaaaaafafaaaa,0x50505000505050,0xfff00000ff000000,0xff00ff00ff00,0xfffffffff0f0f0f0,0xaaaa0000aaaa,0xffffff00ffffff00,0x2020202020202020,0x5555000055550000,0xcccc00cccccc00cc,0xff0fff00ff0fff00],[0xffff0000cccc0000,0xffff00000f0f0000,0xf0f0f0f0f0f0f0,0xffaaffaaaaaaaaaa,0xff30ff30ff30ff30,0xaaaaffaaaaaaffaa,0xf0f000f0f0f000f0,0xffffccccffffcccc,0x5050f0f05050f0f0,0xafaf0000afaf0000,0xff0fff00ff00ff00,0xff00000000000000,0xcc00cc00cc00cc,0xcc00cc00cc00cc00,0xaeaeaeaeaeaeaeae,0xccfcccfcccfcccfc],[0xccecccecccecccec,0xaa88aa88aa88aa88,0xf0f0fff0f0f0fff0,0xfffff000fffff000,0xccc0ccc0ccc0ccc,0x5f5f00005f5f0000,0xffaaaaaaffaaaaaa,0xcccc0000cccc,0xffaa0000ffaa0000,0xff00ffff00ff00,0xff0f0000ff000000,0xfff00000fff00000,0xffffffff00f000f0,0xf0f00000ffff0000,0x5550555050505050,0xff00ff00cc00cc],[0xff0fff0fff00ff00,0x5555555544444444,0x5000500050005000,0xfaaafaaafaaafaaa,0xff0cff0cff0cff0c,0xeeeeaaaaeeeeaaaa,0x3030f0f03030f0f0,0xf0000000f00000,0xff0fff000f0f0000,0x3330303033303030,0xffcfffcfcccccccc,0xf0f0f0f0f000f00,0xf0f0f000f000f000,0xafafafaf00000000,0xf0f0000000000000,0x7070707070707070],[0x4c4c4c4c4c4c4c4c,0xaf00af00af00af00,0xa0f0a0f0a0f0a0f0,0xc0f0c0f0c0f0c0f0,0xfcccfcccfcccfccc,0xf300f300f300f300,0xa000a000a000a000,0xf050f050f050f050,0x88aa88aa88aa88aa,0xeeceeeceeeceeece,0xf0a0f0a0f0a0f0a0,0x50005000500050,0xfff00000fff0000,0xa0a0f0f0a0a0f0f0,0x50f0f00050f0f0,0xffff0000af000000],[0xafaf8c8c8c8c8c8c,0xafafafafafaaafaa,0x3310331033103310,0xfffff000f000f000,0xffff0000ff00,0xfcfc0000fcfc0000,0xffffffffff0f0000,0xf0f0fffff000ff00,0xff33ff33ff00ff00,0xf000f00ff00ff00,0xf0f000000000000,0xeaeaeaeaeaeaeaea,0xfffff0f0fffff0f0,0x5504550455045504,0xcc88cc88cc88cc88,0xfffafffafffafffa],[0x3322332233223322,0xf0c0f0c0f0c0f0c0,0x3320332033203320,0x1030103010301030,0xcceecceecceeccee,0xffff00aaffff00aa,0xffc0ffc0ffc0ffc0,0x7700770077007700,0xa2a2a2a2a2a2a2a2,0xfcccf000fcccf000,0x5050555050505550,0xf0f0a0a0f0f0a0a0,0xaaaafafaaaaafafa,0xffffaa00ffffaa00,0xf000ff00f000ff00,0xeeee0000eeee],[0xeeee0000eeee0000,0xafafaaaaafaaaaaa,0xefefefefcccccccc,0xafafafaf8c8c8c8c,0xff330000ff000000,0xfff0f0f0ff000000,0xf00000f0f00000,0xffffccccffcccccc,0x3333000033000000,0xf00000ffff0000,0xffafaaaaffafaaaa,4279173120,0xff0f000000000000,0xf0ffff00000000,0xffff0f000f000f00,0xff0f0f0f00000000],[0xf0f00000fff0000,0xf0fcccccccccccc,0x5555444444444444,0xffffffff50505050,0xff00ff00fff0fff0,16711680,0xffff000000ff0000,0xf0f0ffff00000000,0xf0f0f0f00000f0f0,0x5555555550505050,0xb0b0b0b0b0b0b0b0,0xddccddccddccddcc,0x3000300030003000,0xcf00cf00cf00cf00,0xd0d0d0d0d0d0d0d0,0xf4f4f4f4f4f4f4f4],[0x3232323232323232,0xa8a8a8a8a8a8a8a8,0xf0c0f0c0f0c0f0c,0xf3a2f3a2f3a2f3a2,0xf5f0f5f0f5f0f5f0,0xff44ff44ff44ff44,0xf0a0f0a0f0a0f0a,0xafaaafaaafaaafaa,0xffff0030ffff0030,0xffc00000ffc0,0x2232223222322232,0xff88ff88ff88ff88,0xee00ee00ee00ee,0xeecceecceecceecc,0x30f030f030f030f0,0xaaa0aaa0aaa0aaa],[0xf0faf0faf0faf0fa,0x808080808080808,0xfa000000fa000000,0xfa000000fa00,0xfafa00fafafa00fa,0xf3330000f3330000,0xececa0a0ececa0a0,0xfafa0000fafa,0xff00aa00ff00aa00,0xfafaaaaafafaaaaa,0xf00ff000f00ff00,0xe0e0e0e0e0e0e0e,0xffff8888ffff8888,0xf050f0f0f050f0f0,0x1010f0f01010f0f0,0x55ff000055ff0000],[0xaa000000aa0000,0x3322330033223300,0xffcfccccffcfcccc,0x30303000303030,0xa0a00000a0a00000,0xaaaaaa00aaaaaa00,0xffff5050ff505050,0xafaf0000af000000,0xf0ff0f00ff0f0f0,0xffff0000f0000000,0xf0000ffff0000,0xff0fff0000000000,0xfff000f0fff0,0xf0fffff0f00ff00,0xf0f0000ff000000,0xf0f00000ff000000],[0xff0f0f0fff000000,0xffcfcfcfcccccccc,0xcc00cccccccccccc,0xf0fff0f0f0f0f0f0,0xf0f00000f0ff0000,0x5555444455444444,0x5555505055505050,0x3333303033303030,0xa0a0b0b0b0b0b0b0,0xf0f0c0c0c0c0c0c0,0xf0f0c0c0c0c0c0c,0xf000ff00ff00ff00,0xfff0f0f0f0f0f0f0,0xf0ff0f0f0f0f0f0,0xf0f0f000f000f00,0xffcc0000ffcc0000],[0xffccffcc00000000,4291624908,0xff33ff00ff33ff00,0xffffffff33330000,0xccccffff00000000,0xcccc0000ffff0000,0xfffffffff000f000,0xfff0fff00000000,0xff00ff000f000f00,0xffffffffff000000,4278190080,0xffffff00000000,0xffffffff00ff0000,0xff00ffff00000000,0xff000000ffff0000,0xff00ff00ffffff00],[0xff00ff000000ff00,0xffff0000f0f00000,4293984240,0xffff0000ff0f0000,0xf000f0ffff00f0,0xf000000ff0000,0xff00ff00f000f0,0xff0000000f0000,0xffffff00ff0fff00,0x5550505055505050,0xff0f00000f0f0000,0x3333000000000000,0xf000f000000000,0xf0f0f0f000f000f0,0xbaaabaaabaaabaaa,0x1010101010101010],[0xee00ee00ee00ee00,0x1100110011001100,0xbabababababababa,0xbbaabbaabbaabbaa,0xf2f2f2f2f2f2f2f2,0xc8c8c8c8c8c8c8c8,0x2a2a2a2a2a2a2a2a,0x22aa22aa22aa22aa,0x4444cccc4444cccc,0xc0ccccc0c0ccccc,0xccccc0c0ccccc0c0,0xcccccc00cccccc00,0xf0f0f000f0f0f00,0xfbf0fbf0fbf0fbf0,0xfca8fca8fca8fca8,0xfcf8fcf8fcf8fcf8],[0xbb00bb00bb00bb00,0x500050005000500,0xeeaaeeaaeeaaeeaa,0xfcf0fcf0fcf0fcf0,0xaaeeaaeeaaeeaaee,0xf0fcf0fcf0fcf0fc,0xffe00000ffe0,0x5fa05fa05fa05fa0,0xa0a0ffeca0a0ffec,0x7744774477447744,0xe000e000e000e000,0xffe0ffe0ffe0ffe0,0xe000e000e000e0,0x1f001f001f001f00,0xee0eee0eee0eee0e,0xffff2020ffff2020],[0x2202220222022202,0xff440000ff44,0xa080a080a080a080,0x5f4c5f4c5f4c5f4c,0xb3a0b3a0b3a0b3a0,0x80a080a080a080a0,0xff500000ff50,0xe0c0e0c0e0c0e0c0,0xdcfcdcfcdcfcdcfc,0xc0e0c0e0c0e0c0e0,0x3010301030103010,0xaa8aaa8aaa8aaa8a,0x5070507050705070,0xaaaa0022aaaa0022,0xf0c00000f0c0,0xf0f00030f0f00030],[0x7050705070507050,0xffff88aaffff88aa,0x2a0a2a0a2a0a2a0a,0xceeeceeeceeeceee,0xa888a888a888a888,0x88a888a888a888a8,9570295239278626,0x88cc88cc88cc88cc,0x3f003f003f003f00,0xff04ff04ff04ff04,0xffa2ffa2ffa2ffa2,0xff0aff0aff0aff0a,0x404040404040404,0xc000c000c000c,0xff30aa20ff30aa20,0xff300000ff30],[0x3333222233332222,0xdccc5000dccc5000,0xcccc8080cccc8080,0x3232fafa3232fafa,0xfffffa00fffffa00,0x5ff000005ff0000,0xcece0a0acece0a0a,0x1010505010105050,0xe0e0a0a0e0e0a0a0,0xbabafafababafafa,0xaaaafaaaaaaafaaa,0xfa00aa00fa00aa00,0xaa00fa00aa00fa00,0xffff0a0affff0a0a,88304527626320,93458488382720],[0x5500ff005500ff00,0xcccc8888cccc8888,0xaa00ff00aa00ff00,0x2222aaaa2222aaaa,0xfcfcf0f0fcfcf0f0,0xf0000000f000,0xffff0f00ffff0f00,0xff00f000ff00f000,0xcccc0c0ccccc0c0c,0xff000f00ff000f00,0xa0a0aaaaa0a0aaaa,0x202020202020202,0xcececececececece,0xf0f0a0a0f0f0a0a,0x2200220022002200,0xdd00dd00dd00dd00],[0x8a8a8a8a8a8a8a8a,0x3f2a3f003f2a3f00,0xcc80cc80cc80cc80,0xffa0ff00ffa0ff00,0xdfdfccccdfdfcccc,0xff5fff00ff5fff00,0x3020302030203020,0xff50fff0ff50fff0,0x5000f0005000f0,0xcc88cc00cc88cc00,0xf0a0f000f0a0f000,0xaafa00f0aafa00f0,0xaaaaf0f0aaaaf0f0,0x2020303020203030,0x44c444c444c444c4,0xaa0aaaaaaa0aaaaa],[0xa0aaaa00a0aaaa,0xffaa0000ffaa,0xcccceeeecccceeee,0xddddccccddddcccc,0xaaaa8888aaaa8888,0xaaaa0a0aaaaa0a0a,0x5555550055555500,0x3333330033333300,0xff00e000ff00e0,0xffffe0e0ffffe0e0,0x1f1f00001f1f0000,0xeeee0e0eeeee0e0e,0x7777000077770000,0xff00aa00ff00aa,0xf0f0c0c0f0f0c0c0,0xaaaaeeeeaaaaeeee],[0xf0f03030f0f03030,0xc0c0f0f0c0c0f0f0,0xf0f050f0f0f0,0x3333101033101010,0xafaf8c8caf8c8c8c,0xafafa0a0afa0a0a0,0xf0ffffff0f0000,0xff0fff000f000000,0xa0a0b0b0a0b0b0b0,0xffff0000ff500000,0x50ff0000ffff0000,0xffafff00ff00ff00,0x5000ff00ff00ff00,0xff00ff00af000000,0xff00ff00af0000,0xff0000afff0000],[0xffaf0000ff000000,0xffafafafff000000,0xcc404040cc404040,0xff50505000000000,0xff50505050505050,0x50505050ff505050,0xff545454ff545454,0xff54ff5454545454,0xfffc0000ff000000,0xfcfc0000fc000000,0xfcfc00fcfcfc,0xff0f0000cc0c0000,0xf0ffff00c0cccc,0xf0000033f30000,0xff0fff00cc0ccc00,0xf0f0000cccc0000],[0xfff0f000f000f00,0xffff333033303330,0xfff0ccc0ccc0ccc0,0xffcfcccccccccccc,0xff00ff000f0000,0xffff00f0fff000f0,0xaf00aaafafaaaa,0xffafffaaafafaaaa,0xfffff0f0f0f0,0xccffcccccccfcccc,0xafafaf00aaaaaa,0xaf00afaaaaaaaa,0xffafaaaaffaaaaaa,0xffafafafffaaaaaa,0xffff00f0f0f0f0f0,0xaaafaaaaafafaaaa],[0xff00fff0f0f0f0f0,0xf0f00000f3f30000,0xffcccccccccccc,0x3333f0f0f0f0f0f0,0xfff0f0f0f0f0f0,0xff00f0f0f0f0f0f0,0xffff00ff00ff00,0xcc40cc40cc40cc40,0xff500000ff500000,0xaf000000af0000,0xff50ff5000000000,0xffffffffff50ff50,4283498320,0xaf00af00000000,0xaf000000af000000,0x50ff000050ff0000],[0xaf00af0000000000,0xffffffffaf00af00,2936057600,0x50ff50ff00000000,0xffafff00ffafff00,0x5000ff005000ff00,0xafaf000000000000,0xffffffffafaf0000,2947481600,0x5050ffff00000000,0xff00ff0050005000,0xff00ff00500050,0xffff000050500000,0x40404040cccccccc,0xffafffafff00ff00,0x50005000ff00ff00],[0x50500000ffff0000,0x50ff505050ff5050,0xafafafafaf00af00,0x50505050ff50ff50,0x50ff50ff50505050,0xffff505050505050,0x50505050ffff5050,0xff030000ff030000,0xff03ff0300000000,0xfffcfffcff00ff00,0x3030000ffff0000,0xffff000003030000,0xfcfcfcfcfcfc,0xff33ff0000000000,0xfff0fff0ccc0ccc0,0xff0fff0fcc0ccc0c],[0xf0f0ffffc0c0cccc,0xff000000cc0000,0xffffff00ffccff00,0xfff000000000000,0xfff0000ffff0000,0xff00ff00ff00ff0,0xf000f0fff0fff0,0xfff0fff000f000f0,0xfff0000000000000,0xfffcfffccccccccc,0xffff0000000f0000,0xfff0fff0fff0,0xfff0fff00000fff0,0xff0fffff00000000,0x3303000033030000,0xff0f0000ffff0000],[0xffff000000f00000,0xffafffafaaaaaaaa,0xc000c0cccccccc,0xff0fff0ff000f000,0xffff00f000f000f0,0xf0ff000000000000,0xffff00000f000000,0xfff0ff0000000000,0xfff0ff00ff00ff00,0xff0fffffff00ff00,0x3303330033033300,0xf000ff00000000,0xfcfcffffcccccccc,0xfff0ffffff00ff00,0xf0f0000ff0fff00,0x3330333033003300],[0x303000033330000,0xf000000ff000000,0xff0fff00ffffff00,0xf0f0f0fff00ff00,0xf0f0f0f0ff00ff00,0xff000000f00000,0xffffcccccfcfcccc,0x3333000003030000,0x3303330333003300,0xf0000000ff0000,0xf0f0f0f000f0f0f0,0xaaafaaaaaaafaaaa,0xcccfcccccccfcccc,0xfff0f0f00000000,0xf0f0f0f0f000f0f0,0xf00000f0f0000],[0x5050505055505550,0x3030303033303330,0xf0f0000ff0f0000,0xaaafaaafaaaaaaaa,0xcccfcccfcccccccc,0xfff00000f0f0000,0xff00cc00cc00cc00,0x5555505050505050,0xff00fff0fff0fff0,0xafafaaaaaaaaaaaa,0xcfcfcccccccccccc,0x3333330033003300,0x5050505055555050,0x3030303033333030,0xfff0fff0ff00fff0,0xfc00fc00fc00fc],[0xfcfcfcfc00000000,4244438268,0xf0000000f0000000,0xf000f00000000000,4026593280,15728880,0xf0ff0000f0ff0000,0xffffffff0f000f00,0xf0fff0ff00000000,0xfff0ff00fff0ff00,0xfffffffff0f00000,4042260480,0xf0fffff00000000,0xffffffff0f0f0000,0xff00ff00f000f000,0xf000f000ff00ff00],[0xf0000000f0000,0xf000f0f0f000f0f0,0xf0f0f0f0fff0fff0,0xf000f00000000,0xf000f000f0f0f0f0,0xf0f0f0f0fffff0f0]]
def WP:=[[18,19,17,16,0,20,6,7,5,22,4,21,2,23,3,25],[24,26,29,28,32,31,33,34,27,35,8,38,36,39,30,40],[37,41,43,42,44,45,47,46,50,56,49,55,52,48,57,58],[51,60,53,63,59,66,68,64,67,62,65,73,54,69,70,72],[79,78,74,81,83,71,84,85,61,86,87,88,89,82,91,76],[93,80,97,98,92,99,101,95,90,77,103,104,75,102,105,100],[108,110,111,113,116,106,94,118,119,112,120,115,122,123,124,125],[126,117,127,96,128,130,121,132,135,136,137,138,129,139,131,140],[141,142,145,133,146,134,148,149,151,152,107,109,153,154,155,157],[158,159,114,162,163,164,143,144,165,166,150,167,168,169,156,171],[172,173,174,175,176,177,178,179,180,181,182,183,184,186,187,147],[188,189,190,191,192,193,194,196,197,170,198,199,201,161,202,203],[204,205,206,207,208,209,210,211,213,185,215,216,218,219,220,221],[222,223,224,225,227,228,195,230,231,232,233,234,235,236,237,239],[240,241,242,243,200,244,245,246,160,247,249,250,251,252,253,254],[255,256,257,258,259,260,261,262,263,264,212,265,214,266,268,269],[270,271,272,273,274,275,276,217,277,279,280]]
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
def s0d2:=mD WD WP 4 4 [292]
set_option maxHeartbeats 0 in
theorem s0L:Lw true s0R s0T 3:=by
  have z:∀ s∈s0Z,SP true s0R s0T s:=zN
  have tp:TP true s0R s0T s0t:=mTP2 z
  have c:=mDC2 s0B tp 0 15 4 4 16 4369 65535 [2,4,8,32] [1,16,64,128] s0C1 s0K1
  have l2:=lSF2 s0d2 0 [] (dH s0P 0 0 []) c (LN0 true s0T 1)
  exact lSr2 s0B l2

def s1T:=0xbcbcbcbcbcbcbcbc
def s1R:=[0,1,2]
def s1E:=[(0,6,7),(1,0,2),(2,0,4)]
theorem s1B:bOK s1T s1R s1E=true:=by decide +kernel
def s1Z:List SD:=[]
def s1C:List (Nat×List (Nat×Nat×Nat)):=[]
def s1t:Tb:=(s1C.map (mC true s1Z),[],[[]],[2,3,4,5,7],[0,1,6])
def s1C1:=t16 s1t.cuts
def s1K1:=t16 (s1t.kws.map mK)
def s1P:=[[0,1,2,3]]
def s1d1:=mD WD WP 6 10 [0xf6814f6924]
def s1x1:=t16 s1d1
def s1d2:=mD WD WP 10 18 [0xf18124f08b1bcb19b1]
def s1x2:=t16 s1d2
def s1d3:=mD WD WP 4 4 [292]
set_option maxHeartbeats 0 in
theorem s1L:Lw true s1R s1T 4:=by
  have z:∀ s∈s1Z,SP true s1R s1T s:=zN
  have tp:TP true s1R s1T s1t:=mTP2 z
  have c:=mDC2 s1B tp 0 7 5 3 8 4681 32767 [4,8,16,32,128] [1,2,64] s1C1 s1K1
  have l1:=lSF2 s1d1 0 [] (dH s1P 0 0 []) c (LN0 true s1T 0)
  have n1:2=s1d1.length:=by decide +kernel
  have l2:=lSF2 s1d2 2 s1x1 (dH s1P 2 2 [1]) c l1 n1
  have n2:4=s1d2.length:=by decide +kernel
  have l3:=lSF2 s1d3 4 s1x2 (dH s1P 4 4 [291]) c l2 n2
  exact lSr2 s1B l3

def s2T:=0x1a1a1a1a1a1a1a1a
def s2R:=[0,1,2]
def s2E:=[(0,0,1),(1,4,6),(2,0,4)]
theorem s2B:bOK s2T s2R s2E=true:=by decide +kernel
def s2Z:List SD:=[]
def s2C:List (Nat×List (Nat×Nat×Nat)):=[]
def s2t:Tb:=(s2C.map (mC true s2Z),[],[[]],[1,3,4],[0,2,5,6,7])
def s2C1:=t16 s2t.cuts
def s2K1:=t16 (s2t.kws.map mK)
def s2P:=[[0,1,2,3]]
def s2d1:=mD WD WP 6 10 [67382510628]
def s2x1:=t16 s2d1
def s2d2:=mD WD WP 13 21 [0xdd24f080b30d1b3bb0b3]
def s2x2:=t16 s2d2
def s2d3:=mD WD WP 4 4 [292]
set_option maxHeartbeats 0 in
theorem s2L:Lw true s2R s2T 4:=by
  have z:∀ s∈s2Z,SP true s2R s2T s:=zN
  have tp:TP true s2R s2T s2t:=mTP2 z
  have c:=mDC2 s2B tp 0 31 3 5 32 1057 32767 [2,8,16] [1,4,32,64,128] s2C1 s2K1
  have l1:=lSF2 s2d1 0 [] (dH s2P 0 0 []) c (LN0 true s2T 0)
  have n1:2=s2d1.length:=by decide +kernel
  have l2:=lSF2 s2d2 2 s2x1 (dH s2P 2 2 [1]) c l1 n1
  have n2:4=s2d2.length:=by decide +kernel
  have l3:=lSF2 s2d3 4 s2x2 (dH s2P 4 4 [291]) c l2 n2
  exact lSr2 s2B l3

def s3T:=0xe8e8e8e8e8e8e8e8
def s3R:=[0,1,2]
def s3E:=[(0,2,3),(1,1,3),(2,1,5)]
theorem s3B:bOK s3T s3R s3E=true:=by decide +kernel
def s3Z:List SD:=[]
def s3C:List (Nat×List (Nat×Nat×Nat)):=[]
def s3t:Tb:=(s3C.map (mC true s3Z),[],[[]],[3,5,6,7],[0,1,2,4])
def s3C1:=t16 s3t.cuts
def s3K1:=t16 (s3t.kws.map mK)
def s3P:List (List Nat):=[]
def s3d3:=mD WD WP 4 4 [292]
set_option maxHeartbeats 0 in
theorem s3L:Lw true s3R s3T 4:=by
  have z:∀ s∈s3Z,SP true s3R s3T s:=zN
  have tp:TP true s3R s3T s3t:=mTP2 z
  have c:=mDC2 s3B tp 0 15 4 4 16 4369 65535 [8,32,64,128] [1,2,4,16] s3C1 s3K1
  have l3:=lSF2 s3d3 0 [] (dH s3P 0 0 []) c (LN0 true s3T 2)
  exact lSr2 s3B l3

def s4T:=0xaeecaeecaeecaeec
def s4R:=[0,1,2,3]
def s4E:=[(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s4B:bOK s4T s4R s4E=true:=by decide +kernel
def s4Z:List SD:=[]
def s4C:List (Nat×List (Nat×Nat×Nat)):=[]
def s4t:Tb:=(s4C.map (mC true s4Z),[],[[]],[2,3,5,6,7,9,10,11,13,15],[0,1,4,8,12,14])
def s4C1:=t16 s4t.cuts
def s4K1:=t16 (s4t.kws.map mK)
def s4P:List (List Nat):=[]
def s4d4:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s4L:Lw true s4R s4T 5:=by
  have z:∀ s∈s4Z,SP true s4R s4T s:=zN
  have tp:TP true s4R s4T s4t:=mTP2 z
  have c:=mDC2 s4B tp 0 63 10 6 64 0x41041041041041 0xfffffffffffffff [4,8,32,64,128,512,1024,2048,8192,32768] [1,2,16,256,4096,16384] s4C1 s4K1
  have l4:=lSF2 s4d4 0 [] (dH s4P 0 0 []) c (LN0 true s4T 3)
  exact lSr2 s4B l4

def s5T:=0xbebebebebebebebe
def s5R:=[0,1,2]
def s5E:=[(0,0,1),(1,0,2),(2,0,4)]
theorem s5B:bOK s5T s5R s5E=true:=by decide +kernel
def s5Z:List SD:=[]
def s5C:List (Nat×List (Nat×Nat×Nat)):=[]
def s5t:Tb:=(s5C.map (mC true s5Z),[],[[]],[1,2,3,4,5,7],[0,6])
def s5C1:=t16 s5t.cuts
def s5K1:=t16 (s5t.kws.map mK)
def s5P:=[[0,1,2,3]]
def s5d1:=mD WD WP 6 10 [677882400052]
def s5x1:=t16 s5d1
def s5d2:=mD WD WP 15 20 [0xdd24f080b301d349014]
def s5x2:=t16 s5d2
def s5d3:=mD WD WP 4 4 [292]
set_option maxHeartbeats 0 in
theorem s5L:Lw true s5R s5T 4:=by
  have z:∀ s∈s5Z,SP true s5R s5T s:=zN
  have tp:TP true s5R s5T s5t:=mTP2 z
  have c:=mDC2 s5B tp 0 3 6 2 4 1365 4095 [2,4,8,16,32,128] [1,64] s5C1 s5K1
  have l1:=lSF2 s5d1 0 [] (dH s5P 0 0 []) c (LN0 true s5T 0)
  have n1:2=s5d1.length:=by decide +kernel
  have l2:=lSF2 s5d2 2 s5x1 (dH s5P 4 4 [272]) c l1 n1
  have n2:4=s5d2.length:=by decide +kernel
  have l3:=lSF2 s5d3 4 s5x2 (dH s5P 4 4 [291]) c l2 n2
  exact lSr2 s5B l3

def s6T:=0x6a6a6a6a6a6a6a6a
def s6R:=[0,1,2]
def s6E:=[(0,0,1),(1,4,6),(2,2,6)]
theorem s6B:bOK s6T s6R s6E=true:=by decide +kernel
def s6Z:List SD:=[]
def s6C:List (Nat×List (Nat×Nat×Nat)):=[]
def s6t:Tb:=(s6C.map (mC true s6Z),[],[[]],[1,3,5,6],[0,2,4,7])
def s6C1:=t16 s6t.cuts
def s6K1:=t16 (s6t.kws.map mK)
def s6P:=[[0,1,2,3,4]]
def s6d1:=mD WD WP 3 4 [3348]
def s6x1:=t16 s6d1
def s6d2:=mD WD WP 19 24 [0xd1140d1240d14c4014bb024]
def s6x2:=t16 s6d2
def s6d3:=mD WD WP 4 4 [292]
set_option maxHeartbeats 0 in
theorem s6L:Lw true s6R s6T 4:=by
  have z:∀ s∈s6Z,SP true s6R s6T s:=zN
  have tp:TP true s6R s6T s6t:=mTP2 z
  have c:=mDC2 s6B tp 0 15 4 4 16 4369 65535 [2,8,32,64] [1,4,16,128] s6C1 s6K1
  have l1:=lSF2 s6d1 0 [] (dH s6P 0 0 []) c (LN0 true s6T 0)
  have n1:1=s6d1.length:=by decide +kernel
  have l2:=lSF2 s6d2 1 s6x1 (dH s6P 2 2 [0]) c l1 n1
  have n2:5=s6d2.length:=by decide +kernel
  have l3:=lSF2 s6d3 5 s6x2 (dH s6P 5 5 [4660]) c l2 n2
  exact lSr2 s6B l3

def s7T:=0xbeecbeecbeecbeec
def s7R:=[0,1,2,3]
def s7E:=[(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s7B:bOK s7T s7R s7E=true:=by decide +kernel
def s7Z:=[(13107,4,[0,2,3],false),(61680,4,[0,1,3],false),(65280,4,[0,1,2],false),(21845,4,[1,2,3],false)]
def s7C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(1,0,1)]),(2,[(1,0,1)]),(2,[(3,0,2)]),(1,[(3,0,2)]),(3,[]),(1,[(1,0,2)]),(1,[]),(2,[]),(3,[(0,1,2)])]
def s7t:Tb:=(s7C.map (mC true s7Z),[],[[]],[2,3,5,6,7,9,10,11,12,13,15],[0,1,4,8,14])
def s7C1:=t16 s7t.cuts
def s7K1:=t16 (s7t.kws.map mK)
def s7P:=[[0,5,1,2,7,8,3,10,13,15,4,11,17,25,12,14],[19,20,23,27,30,9,6,16,18,21,22,24,26,28,29,31],[32]]
def s7d3:=mD WD WP 5 9 [67937112628]
def s7x3:=t16 s7d3
def s7d4:=mD WD WP 101 32 [0x91dd234cdb101f03afd15f01a01fd160afd16101a01f12af5801a0f6ab39cdb3bb901801fb128f6b01af09cd01240fd1621234fb20b301fb3abb01c680fd1631,0x280f6cb3f0901c624012f5934012f6d8]
def s7x4:=t16 s7d4
def s7d5:=mD WD WP 20 29 [0x1dd234901acdb1bbb1f09b101c6a]
def s7x5:=t16 s7d5
def s7d6:=mD WD WP 5 5 [4660]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7L:Lw true s7R s7T 7:=by
  have z:∀ s∈s7Z,SP true s7R s7T s:=zS 0 s7B s3B s3L (zS 4 s7B s5B s5L (zS 8 s7B s5B s5L (zS 0 s7B s6B s6L (zN))))
  have tp:TP true s7R s7T s7t:=mTP2 z
  have c:=mDC2 s7B tp 10 31 11 5 32 0x4210842108421 0x7fffffffffffff [4,8,32,64,128,512,1024,2048,4096,8192,32768] [1,2,16,256,16384] s7C1 s7K1
  have l3:=lSF2 s7d3 0 [] (dH s7P 0 0 []) c (LN0 true s7T 2)
  have n3:1=s7d3.length:=by decide +kernel
  have l4:=lSF2 s7d4 1 s7x3 (dH s7P 24 25 [0x2032366260a0710300203bb2]) c l3 n3
  have n4:23=s7d4.length:=by decide +kernel
  have l5:=lSF2 s7d5 23 s7x4 (dH s7P 134 41 [0x10e0171b0012030b3228b4339220bc8011b133bd7112121b54b666330be90b122bf11b011b513135b7aa1c08120e0b233c14b60200b841c29130b222c3005b,0x70300b951c41b1ba4ba50c50b24b85b9332e03432]) c l4 n4
  have n5:6=s7d5.length:=by decide +kernel
  have l6:=lSF2 s7d6 6 s7x5 (dH s7P 24 27 [0x710141b0151b30408050b49454]) c l5 n5
  exact lSr2 s7B l6

def s8T:=0xacacacacacacacac
def s8R:=[0,1,2]
def s8E:=[(0,4,5),(1,0,2),(2,1,5)]
theorem s8B:bOK s8T s8R s8E=true:=by decide +kernel
def s8Z:List SD:=[]
def s8C:List (Nat×List (Nat×Nat×Nat)):=[]
def s8t:Tb:=(s8C.map (mC true s8Z),[],[[]],[2,3,5,7],[0,1,4,6])
def s8C1:=t16 s8t.cuts
def s8K1:=t16 (s8t.kws.map mK)
def s8P:List (List Nat):=[]
def s8d2:=mD WD WP 4 4 [292]
set_option maxHeartbeats 0 in
theorem s8L:Lw true s8R s8T 3:=by
  have z:∀ s∈s8Z,SP true s8R s8T s:=zN
  have tp:TP true s8R s8T s8t:=mTP2 z
  have c:=mDC2 s8B tp 0 15 4 4 16 4369 65535 [4,8,32,128] [1,2,16,64] s8C1 s8K1
  have l2:=lSF2 s8d2 0 [] (dH s8P 0 0 []) c (LN0 true s8T 1)
  exact lSr2 s8B l2

def s9T:=0x1818181818181818
def s9R:=[0,1,2]
def s9E:=[(0,2,3),(1,1,3),(2,0,4)]
theorem s9B:bOK s9T s9R s9E=true:=by decide +kernel
def s9Z:List SD:=[]
def s9C:List (Nat×List (Nat×Nat×Nat)):=[]
def s9t:Tb:=(s9C.map (mC true s9Z),[],[[]],[3,4],[0,1,2,5,6,7])
def s9C1:=t16 s9t.cuts
def s9K1:=t16 (s9t.kws.map mK)
def s9P:=[[0,9,1,2,3,4,5,6,7,8,10,11,14,12,13]]
def s9d2:=mD WD WP 52 95 [0xf18dd2401fd164401fb4401fb540fb0140f3024f690b30fd165b3fb60b3f139141f8424fd1661b3fb7b1f19b1c4bb04]
def s9x2:=t16 s9d2
def s9d3:=mD WD WP 44 63 [0xf18012401ddace01af08b1bcb1012d34f1301249b10d1b3012cc4c40124bbb1]
def s9x3:=t16 s9d3
def s9d4:=mD WD WP 4 4 [292]
set_option maxHeartbeats 0 in
theorem s9L:Lw true s9R s9T 5:=by
  have z:∀ s∈s9Z,SP true s9R s9T s:=zN
  have tp:TP true s9R s9T s9t:=mTP2 z
  have c:=mDC2 s9B tp 0 63 2 6 64 65 4095 [8,16] [1,2,4,32,64,128] s9C1 s9K1
  have l2:=lSF2 s9d2 0 [] (dH s9P 0 0 []) c (LN0 true s9T 1)
  have n2:15=s9d2.length:=by decide +kernel
  have l3:=lSF2 s9d3 15 s9x2 (dH s9P 18 23 [0x2345678911ab0b2b3b1b1]) c l2 n2
  have n3:12=s9d3.length:=by decide +kernel
  have l4:=lSF2 s9d4 12 s9x3 (dH s9P 12 13 [38780996754096]) c l3 n3
  exact lSr2 s9B l4

def s10T:=0x38a038a038a038a
def s10R:=[0,1,2,3]
def s10E:=[(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
theorem s10B:bOK s10T s10R s10E=true:=by decide +kernel
def s10Z:=[(43690,3,[3,2,1],true),(42405,5,[0,1,3],false)]
def s10C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s10t:Tb:=(s10C.map (mC true s10Z),[],[[]],[1,3,7,8,9],[0,2,4,5,6,10,11,12,13,14,15])
def s10C1:=t16 s10t.cuts
def s10K1:=t16 (s10t.kws.map mK)
def s10P:=[[1,0]]
def s10d4:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s10L:Lw true s10R s10T 5:=by
  have z:∀ s∈s10Z,SP true s10R s10T s:=zS 1 s10B s8B s8L (zE 0 2 s10B s9B s9L (zN))
  have tp:TP true s10R s10T s10t:=mTP2 z
  have c:=mDC2 s10B tp 2 2047 5 11 2048 17600780175361 0x7fffffffffffff [2,8,128,256,512] [1,4,16,32,64,1024,2048,4096,8192,16384,32768] s10C1 s10K1
  have l4:=lSF2 s10d4 0 [] (dH s10P 3 4 [4320]) c (LN0 true s10T 3)
  exact lSr2 s10B l4

def s11T:=0x2828282828282828
def s11R:=[0,1,2]
def s11E:=[(0,2,3),(1,1,3),(2,1,5)]
theorem s11B:bOK s11T s11R s11E=true:=by decide +kernel
def s11Z:List SD:=[]
def s11C:List (Nat×List (Nat×Nat×Nat)):=[]
def s11t:Tb:=(s11C.map (mC true s11Z),[],[[]],[3,5],[0,1,2,4,6,7])
def s11C1:=t16 s11t.cuts
def s11K1:=t16 (s11t.kws.map mK)
def s11P:=[[0,1,2,3]]
def s11d1:=mD WD WP 6 12 [0xf18bc4f13ce4]
def s11x1:=t16 s11d1
def s11d2:=mD WD WP 12 20 [0xf18024ceb1bc014f13b1]
def s11x2:=t16 s11d2
def s11d3:=mD WD WP 4 4 [292]
set_option maxHeartbeats 0 in
theorem s11L:Lw true s11R s11T 4:=by
  have z:∀ s∈s11Z,SP true s11R s11T s:=zN
  have tp:TP true s11R s11T s11t:=mTP2 z
  have c:=mDC2 s11B tp 0 63 2 6 64 65 4095 [8,32] [1,2,4,16,64,128] s11C1 s11K1
  have l1:=lSF2 s11d1 0 [] (dH s11P 0 0 []) c (LN0 true s11T 0)
  have n1:2=s11d1.length:=by decide +kernel
  have l2:=lSF2 s11d2 2 s11x1 (dH s11P 4 4 [257]) c l1 n1
  have n2:4=s11d2.length:=by decide +kernel
  have l3:=lSF2 s11d3 4 s11x2 (dH s11P 4 4 [291]) c l2 n2
  exact lSr2 s11B l3

def s12T:=0x2c2c2c2c2c2c2c2c
def s12R:=[0,1,2]
def s12E:=[(0,4,5),(1,0,2),(2,1,5)]
theorem s12B:bOK s12T s12R s12E=true:=by decide +kernel
def s12Z:List SD:=[]
def s12C:List (Nat×List (Nat×Nat×Nat)):=[]
def s12t:Tb:=(s12C.map (mC true s12Z),[],[[]],[2,3,5],[0,1,4,6,7])
def s12C1:=t16 s12t.cuts
def s12K1:=t16 (s12t.kws.map mK)
def s12P:=[[0,1,2,3]]
def s12d1:=mD WD WP 6 10 [133199499812]
def s12x1:=t16 s12d1
def s12d2:=mD WD WP 11 17 [0x1dd24ce1b3bcb19b1]
def s12x2:=t16 s12d2
def s12d3:=mD WD WP 4 4 [292]
set_option maxHeartbeats 0 in
theorem s12L:Lw true s12R s12T 4:=by
  have z:∀ s∈s12Z,SP true s12R s12T s:=zN
  have tp:TP true s12R s12T s12t:=mTP2 z
  have c:=mDC2 s12B tp 0 31 3 5 32 1057 32767 [4,8,32] [1,2,16,64,128] s12C1 s12K1
  have l1:=lSF2 s12d1 0 [] (dH s12P 0 0 []) c (LN0 true s12T 0)
  have n1:2=s12d1.length:=by decide +kernel
  have l2:=lSF2 s12d2 2 s12x1 (dH s12P 2 2 [1]) c l1 n1
  have n2:4=s12d2.length:=by decide +kernel
  have l3:=lSF2 s12d3 4 s12x2 (dH s12P 4 4 [291]) c l2 n2
  exact lSr2 s12B l3

def s13T:=0x606060606060606
def s13R:=[0,1,2]
def s13E:=[(0,0,1),(1,0,2),(2,1,5)]
theorem s13B:bOK s13T s13R s13E=true:=by decide +kernel
def s13Z:List SD:=[]
def s13C:List (Nat×List (Nat×Nat×Nat)):=[]
def s13t:Tb:=(s13C.map (mC true s13Z),[],[[]],[1,2],[0,3,4,5,6,7])
def s13C1:=t16 s13t.cuts
def s13K1:=t16 (s13t.kws.map mK)
def s13P:=[[0,1,2,3]]
def s13d1:=mD WD WP 6 11 [0xd3cc4f13c44]
def s13x1:=t16 s13d1
def s13d2:=mD WD WP 16 21 [0x12d34f1312402cc4c4024]
def s13x2:=t16 s13d2
def s13d3:=mD WD WP 4 4 [292]
set_option maxHeartbeats 0 in
theorem s13L:Lw true s13R s13T 4:=by
  have z:∀ s∈s13Z,SP true s13R s13T s:=zN
  have tp:TP true s13R s13T s13t:=mTP2 z
  have c:=mDC2 s13B tp 0 63 2 6 64 65 4095 [2,4] [1,8,16,32,64,128] s13C1 s13K1
  have l1:=lSF2 s13d1 0 [] (dH s13P 0 0 []) c (LN0 true s13T 0)
  have n1:2=s13d1.length:=by decide +kernel
  have l2:=lSF2 s13d2 2 s13x1 (dH s13P 4 4 [257]) c l1 n1
  have n2:4=s13d2.length:=by decide +kernel
  have l3:=lSF2 s13d3 4 s13x2 (dH s13P 4 4 [291]) c l2 n2
  exact lSr2 s13B l3

def s14T:=0x28c028c028c028c
def s14R:=[0,1,2,3]
def s14E:=[(0,6,7),(1,0,2),(2,2,6),(3,1,9)]
theorem s14B:bOK s14T s14R s14E=true:=by decide +kernel
def s14Z:=[(43690,4,[1,2,3],false),(50115,4,[0,1,3],false),(3855,4,[0,1,3],false),(43605,4,[0,1,2],false)]
def s14C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s14t:Tb:=(s14C.map (mC true s14Z),[],[[]],[2,3,7,9],[0,1,4,5,6,8,10,11,12,13,14,15])
def s14C1:=t16 s14t.cuts
def s14K1:=t16 (s14t.kws.map mK)
def s14P:=[[0,2,1,6,4,5,3,7]]
def s14d3:=mD WD WP 14 24 [0xfd1671234fb801af44f09024]
def s14x3:=t16 s14d3
def s14d4:=mD WD WP 20 28 [0xf4512340123d24f4401234f09b1]
def s14x4:=t16 s14d4
def s14d5:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s14L:Lw true s14R s14T 6:=by
  have z:∀ s∈s14Z,SP true s14R s14T s:=zS 1 s14B s2B s2L (zE 1 2 s14B s11B s11L (zS 0 s14B s12B s12L (zE 0 3 s14B s13B s13L (zN))))
  have tp:TP true s14R s14T s14t:=mTP2 z
  have c:=mDC2 s14B tp 4 4095 4 12 4096 68736258049 0xffffffffffff [4,8,128,512] [1,2,16,32,64,256,1024,2048,4096,8192,16384,32768] s14C1 s14K1
  have l3:=lSF2 s14d3 0 [] (dH s14P 0 0 []) c (LN0 true s14T 2)
  have n3:3=s14d3.length:=by decide +kernel
  have l4:=lSF2 s14d4 3 s14x3 (dH s14P 10 10 [17739818291]) c l3 n3
  have n4:4=s14d4.length:=by decide +kernel
  have l5:=lSF2 s14d5 4 s14x4 (dH s14P 12 14 [0xe9112245371e1]) c l4 n4
  exact lSr2 s14B l5

def s15T:=0x8ea08ea08ea08ea
def s15R:=[0,1,2,3]
def s15E:=[(0,0,1),(1,4,6),(2,2,6),(3,1,9)]
theorem s15B:bOK s15T s15R s15E=true:=by decide +kernel
def s15Z:=[(52428,3,[0,2,3],false)]
def s15C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s15t:Tb:=(s15C.map (mC true s15Z),[],[[]],[1,3,5,6,7,11],[0,2,4,8,9,10,12,13,14,15])
def s15C1:=t16 s15t.cuts
def s15K1:=t16 (s15t.kws.map mK)
def s15P:=[[0]]
def s15d4:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s15L:Lw true s15R s15T 5:=by
  have z:∀ s∈s15Z,SP true s15R s15T s:=zS 2 s15B s0B s0L (zN)
  have tp:TP true s15R s15T s15t:=mTP2 z
  have c:=mDC2 s15B tp 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff [2,8,32,64,128,2048] [1,4,16,256,512,1024,4096,8192,16384,32768] s15C1 s15K1
  have l4:=lSF2 s15d4 0 [] (dH s15P 2 2 [0]) c (LN0 true s15T 3)
  exact lSr2 s15B l4

def s16T:=0x280028002800280
def s16R:=[0,1,2,3]
def s16E:=[(0,6,7),(1,5,7),(2,3,7),(3,1,9)]
theorem s16B:bOK s16T s16R s16E=true:=by decide +kernel
def s16Z:=[(43690,5,[1,2,3],false)]
def s16C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s16t:Tb:=(s16C.map (mC true s16Z),[],[[]],[7,9],[0,1,2,3,4,5,6,8,10,11,12,13,14,15])
def s16C1:=t16 s16t.cuts
def s16K1:=t16 (s16t.kws.map mK)
def s16P:=[[0]]
def s16d5:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s16L:Lw true s16R s16T 6:=by
  have z:∀ s∈s16Z,SP true s16R s16T s:=zS 1 s16B s9B s9L (zN)
  have tp:TP true s16R s16T s16t:=mTP2 z
  have c:=mDC2 s16B tp 1 16383 2 14 16384 16385 268435455 [128,512] [1,2,4,8,16,32,64,256,1024,2048,4096,8192,16384,32768] s16C1 s16K1
  have l5:=lSF2 s16d5 0 [] (dH s16P 2 5 [61376]) c (LN0 true s16T 4)
  exact lSr2 s16B l5

def s17T:=0xe80aa000e80aa
def s17R:=[0,1,2,3,4]
def s17E:=[(0,0,1),(1,13,15),(2,11,15),(3,1,9),(4,2,18)]
theorem s17B:bOK s17T s17R s17E=true:=by decide +kernel
def s17Z:=[(2290649224,3,[4,3,2],true),(2779096485,6,[1,0,3,4],false),(4027576335,5,[0,1,4,2],false),(13369548,3,[0,4,2],false),(2857740885,6,[1,0,2,4],false),(3435973836,5,[0,2,3,4],false)]
def s17C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(2,1,3)]),(2,[]),(3,[]),(1,[]),(4,[]),(5,[])]
def s17t:Tb:=(s17C.map (mC true s17Z),[],[[]],[1,3,5,7,15,17,18,19],[0,2,4,6,8,9,10,11,12,13,14,16,20,21,22,23,24,25,26,27,28,29,30,31])
def s17C1:=t16 s17t.cuts
def s17K1:=t16 (s17t.kws.map mK)
def s17P:=[[0,3,2,6,7,1,8,9,10,11,4,5,12,13,14,15]]
def s17d4:=mD WD WP 18 41 [0xfd16802354fd169b10fd16ab30fd16bb3fd16c01a]
def s17x4:=t16 s17d4
def s17d5:=mD WD WP 51 66 [0xdb012354f31b10123c5601c823601235f854f29012354d6b101235f324b9012354]
def s17x5:=t16 s17d5
def s17d6:=mD WD WP 6 6 [74580]
set_option maxHeartbeats 0 in
theorem s17L:Lw true s17R s17T 7:=by
  have z:∀ s∈s17Z,SP true s17R s17T s:=zS 3 s17B s8B s8L (zE 0 2 s17B s14B s14L (zE 2 3 s17B s15B s15L (zS 2 s17B s0B s0L (zE 0 3 s17B s16B s16L (zS 2 s17B s10B s10L (zN))))))
  have tp:TP true s17R s17T s17t:=mTP2 z
  have c:=mDC2 s17B tp 7 16777215 8 24 16777216 (oL [281474993487873,68719480832,281474993487873]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) [2,8,32,128,32768,131072,262144,524288] [1,4,16,64,256,512,1024,2048,4096,8192,16384,65536,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648] s17C1 s17K1
  have l4:=lSF2 s17d4 0 [] (dH s17P 0 0 []) c (LN0 true s17T 3)
  have n4:5=s17d4.length:=by decide +kernel
  have l5:=lSF2 s17d5 5 s17x4 (dH s17P 14 14 [0x4050621708029]) c l4 n4
  have n5:9=s17d5.length:=by decide +kernel
  have l6:=lSF2 s17d6 9 s17x5 (dH s17P 38 44 [0xe1a05010b004060303010103030172289b1b21b31b4]) c l5 n5
  exact lSr2 s17B l6

def s18T:=0xaef8aef8aef8aef8
def s18R:=[0,1,2,3]
def s18E:=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s18B:bOK s18T s18R s18E=true:=by decide +kernel
def s18Z:=[(13107,3,[0,2,3],false),(52428,4,[0,2,3],false),(3855,4,[0,1,3],false),(21845,4,[1,2,3],false)]
def s18C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(1,[(3,0,2)]),(1,[(1,0,1)]),(3,[(1,0,1)]),(3,[(0,0,2)]),(1,[(2,1,0)]),(3,[(2,0,1)]),(3,[]),(1,[(1,0,2)])]
def s18t:Tb:=(s18C.map (mC true s18Z),[],[[]],[3,4,5,6,7,9,10,11,13,15],[0,1,2,8,12,14])
def s18C1:=t16 s18t.cuts
def s18K1:=t16 (s18t.kws.map mK)
def s18P:=[[0,2,1,5,9,12,14,17,19,22,11,13,20,21,4,15],[16,8,24,49,3,18,23,25,7,10,28,29,32,33,34,35],[39,43,6,26,27,30,31,36,37,38,40,41,42,44,45,46],[47,48,50]]
def s18d2:=mD WD WP 7 14 [0xfb9c54c4f86b3]
def s18x2:=t16 s18d2
def s18d3:=mD WD WP 70 117 [0x1fd16d34cdd3ccacd1d3c54cdf8723402fd16ea02fb9ac40d7c5402fd16f34c40fbaac4cd0c54f86123401f6ec54c4f86234c40f5ac54c40f6ea]
def s18x3:=t16 s18d3
def s18d4:=mD WD WP 214 59 [0x12fb5340123fbb40fd1701234f08cdb3cd12d380d3cc801d33c54012f0a340123f884f2301234fd171b1cd123d7402ccac402a0f87b30f87234f89023d74012,0xd7c54f0b012d74fbc01234012fba8cd02cc8c4cd028cd012c54f0bcd01240f4612340123f5a4012f6e34c4013c54c40f46234c4023f5a4c402f6e34c403c5401,0xfd172234012fd17380fd174128012fd1758f060128f0b013c540fbd1234]
def s18x4:=t16 s18d4
def s18d5:=mD WD WP 54 71 [0xf0801234012d380123d74cd0123402cc8c4012ac40a0f451b3f440b30123c54f0b01234]
def s18x5:=t16 s18d5
def s18d6:=mD WD WP 5 5 [4660]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18L:Lw true s18R s18T 7:=by
  have z:∀ s∈s18Z,SP true s18R s18T s:=zS 0 s18B s8B s8L (zS 2 s18B s5B s5L (zS 0 s18B s3B s3L (zS 0 s18B s12B s12L (zN))))
  have tp:TP true s18R s18T s18t:=mTP2 z
  have c:=mDC2 s18B tp 11 63 10 6 64 0x41041041041041 0xfffffffffffffff [8,16,32,64,128,512,1024,2048,8192,32768] [1,2,4,256,4096,16384] s18C1 s18K1
  have l2:=lSF2 s18d2 0 [] (dH s18P 0 0 []) c (LN0 true s18T 1)
  have n2:2=s18d2.length:=by decide +kernel
  have l3:=lSF2 s18d3 2 s18x2 (dH s18P 4 4 [43605]) c l2 n2
  have n3:15=s18d3.length:=by decide +kernel
  have l4:=lSF2 s18d4 15 s18x3 (dH s18P 94 119 [0x220a12b915b011b3b335b30b0320302106b420b5762c76ba0e1371028581b1b0b11100bd3b20e0299220bd0b6bbb72121bcb7bc227b11100202002]) c l3 n3
  have n4:40=s18d4.length:=by decide +kernel
  have l5:=lSF2 s18d5 40 s18x4 (dH s18P 239 60 [0x20e0a01050b000204620201131e04b4b31b51102021371ba8b1b2343949bbb7bebe0bcc8202c92bfc0181ca339402201cbb213346b443934c1c2b9b9c3c411b,0x51e02e13bb3c12121e12e10cc030e020cd0ce0220e022020202c510cf0b62e00d00d11e1b6b7b6c211c61e00d230020e0d3010220020e0d4030e0d501022020e,0x1271bfc3383d611c51c602021e0b81b8113d7b230220b81e0c0c41e0b811]) c l4 n4
  have n5:11=s18d5.length:=by decide +kernel
  have l6:=lSF2 s18d6 11 s18x5 (dH s18P 26 32 [0x422a15414b04612b4b572ba2821b11b2]) c l5 n5
  exact lSr2 s18B l6

def s19T:=0x8e8e8e8e8e8e8e8e
def s19R:=[0,1,2]
def s19E:=[(0,0,1),(1,0,2),(2,1,5)]
theorem s19B:bOK s19T s19R s19E=true:=by decide +kernel
def s19Z:List SD:=[]
def s19C:List (Nat×List (Nat×Nat×Nat)):=[]
def s19t:Tb:=(s19C.map (mC true s19Z),[],[[]],[1,2,3,7],[0,4,5,6])
def s19C1:=t16 s19t.cuts
def s19K1:=t16 (s19t.kws.map mK)
def s19P:List (List Nat):=[]
def s19d3:=mD WD WP 4 4 [292]
set_option maxHeartbeats 0 in
theorem s19L:Lw true s19R s19T 4:=by
  have z:∀ s∈s19Z,SP true s19R s19T s:=zN
  have tp:TP true s19R s19T s19t:=mTP2 z
  have c:=mDC2 s19B tp 0 15 4 4 16 4369 65535 [2,4,8,128] [1,16,32,64] s19C1 s19K1
  have l3:=lSF2 s19d3 0 [] (dH s19P 0 0 []) c (LN0 true s19T 2)
  exact lSr2 s19B l3

def s20T:=0x8ade8ade8ade8ade
def s20R:=[0,1,2,3]
def s20E:=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem s20B:bOK s20T s20R s20E=true:=by decide +kernel
def s20Z:=[(61455,4,[0,1,2],false),(255,4,[1,0,2],false),(13107,4,[0,3,2],false),(61680,3,[3,0,1],true)]
def s20C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(2,[(1,0,1)]),(3,[])]
def s20t:Tb:=(s20C.map (mC true s20Z),[],[[]],[1,2,3,4,6,7,9,11,15],[0,5,8,10,12,13,14])
def s20C1:=t16 s20t.cuts
def s20K1:=t16 (s20t.kws.map mK)
def s20P:=[[1,2,0,5,3,4,6,7]]
def s20d3:=mD WD WP 5 7 [15802932]
def s20x3:=t16 s20d3
def s20d4:=mD WD WP 13 16 [0xbc012349b1012d74]
def s20x4:=t16 s20d4
def s20d5:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s20L:Lw true s20R s20T 6:=by
  have z:∀ s∈s20Z,SP true s20R s20T s:=zE 2 3 s20B s19B s19L (zS 0 s20B s5B s5L (zS 0 s20B s2B s2L (zS 4 s20B s0B s0L (zN))))
  have tp:TP true s20R s20T s20t:=mTP2 z
  have c:=mDC2 s20B tp 5 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) [2,4,8,16,64,128,512,2048,32768] [1,32,256,1024,4096,8192,16384] s20C1 s20K1
  have l3:=lSF2 s20d3 0 [] (dH s20P 0 0 []) c (LN0 true s20T 2)
  have n3:1=s20d3.length:=by decide +kernel
  have l4:=lSF2 s20d4 1 s20x3 (dH s20P 8 8 [540082244]) c l3 n3
  have n4:3=s20d4.length:=by decide +kernel
  have l5:=lSF2 s20d5 3 s20x4 (dH s20P 17 21 [0x1e135560070e01e30e322]) c l4 n4
  exact lSr2 s20B l5

def s21T:=0x88a8dfe888a8dfe8
def s21R:=[0,1,2,3,4]
def s21E:=[(0,2,3),(1,1,3),(2,1,5),(3,0,8),(4,6,22)]
theorem s21B:bOK s21T s21R s21E=true:=by decide +kernel
def s21Z:=[(808464432,4,[0,4,3],false),(255,4,[0,1,2],false),(65535,7,[1,3,0,2],false),(572662306,4,[2,4,3],false),(2863289685,7,[1,2,3,0],false),(4026593280,3,[4,0,1],true),(4042322160,6,[0,1,3,4],false)]
def s21C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(0,[(2,2,1)]),(2,[(2,2,0),(1,0,1)]),(3,[]),(2,[(1,2,0),(0,4,3)]),(2,[(0,2,3),(2,4,1),(1,5,0)]),(4,[(2,1,2)]),(3,[(2,2,1)]),(0,[(1,0,1)]),(3,[(1,0,1)]),(0,[(3,0,1)]),(2,[(0,2,3),(2,4,1)]),(5,[]),(4,[(1,0,2),(2,4,3)]),(4,[(3,0,2),(3,4,3)]),(4,[(3,0,2),(3,4,1)]),(2,[(0,0,3),(1,4,1)]),(2,[(0,2,0),(3,4,3)]),(2,[(0,2,0),(1,4,1)]),(2,[(0,2,0),(1,0,1)]),(2,[(1,2,0),(2,4,1)]),(2,[(2,2,0),(0,4,3)]),(2,[(2,2,0),(2,4,1)]),(2,[(2,2,0),(3,0,3)]),(2,[(3,2,0),(1,4,1)]),(2,[(0,2,3),(1,4,0)]),(4,[(0,3,1)]),(2,[(0,2,3),(1,4,1)]),(6,[(0,0,2)]),(6,[(1,0,3)]),(4,[(0,3,2)]),(4,[(2,3,2)]),(4,[(1,0,2)]),(4,[(3,0,2)]),(2,[(0,2,3),(2,3,1)]),(2,[(3,2,3),(1,4,1)]),(2,[(1,2,1),(0,3,4)]),(2,[(2,2,1),(1,4,0)]),(2,[(2,2,1),(3,4,3)]),(2,[(3,1,2)]),(4,[(3,0,1)]),(2,[(3,0,3),(2,4,1)]),(2,[(3,0,3),(2,3,1)]),(2,[(1,0,1),(0,2,4)]),(2,[(1,0,1),(0,3,4)]),(2,[(1,0,1)]),(2,[(2,3,1),(3,4,2)]),(2,[(2,3,1),(1,4,0)]),(6,[]),(2,[(0,2,0)]),(4,[]),(2,[(1,2,0)]),(2,[(3,0,2)]),(2,[(3,2,0)]),(2,[(0,2,3)]),(2,[(3,2,3)]),(2,[(1,2,1)]),(2,[(0,0,3)]),(2,[(3,0,3)]),(2,[(2,0,1)]),(2,[(2,3,1)]),(2,[])]
def s21t:Tb:=(s21C.map (mC true s21Z),[],[[]],[3,5,6,7,8,9,10,11,12,14,15,19,21,23,27,31],[0,1,2,4,13,16,17,18,20,22,24,25,26,28,29,30])
def s21C1:=t16 s21t.cuts
def s21K1:=t16 (s21t.kws.map mK)
def s21P:=[[0,1,4,13,2,8,12,49,7,40,5,3,9,46,29,6],[10,17,74,67,73,61,72,76,77,66,70,71,18,24,78,27],[48,55,62,63,64,65,68,69,19,20,87,90,113,35,36,38],[43,51,75,79,80,84,25,26,91,92,93,94,99,104,107,112],[120,125,50,52,53,59,14,22,81,82,83,86,88,89,28,95],[96,98,100,101,105,106,109,110,111,114,115,116,117,122,123,126],[42,44,47,54,56,58,21,85,97,102,103,30,32,108,33,118],[119,121,37,124,39,41,127,128,131,132,45,57,11,15,16,23],[31,34,129,130,133,134,135,136,137,138,139,140,141,142,143,144],[60]]
def s21d4:=mD WD WP 71 121 [0xf5bf03354fd17601f03340f5cf03354ce023fbe4f1acef47234f2a013f144fd17701254b401f1ef144f1f0f5c2540f5c23f144b4f1f018fd17801234]
def s21x4:=t16 s21d4
def s21d5_0:=mD WD WP 352 76 [0xfd179023d254f1af18023d24f1af18023401f03c6354b401f03801fd17aa01f033fd17b6fd17c01f0336fd17db10f5bdd2801fd17eaf330f30af330123fd17f4,0xb4f3301354f0cce028b4cebb08cef4723d26ce0f8a236f1ace023d24f1ace0234ce02f6d354fd1800128fd1810123401f3023f144f090f302354b401f308f330,0x123f144f2abc01354f6f012f1e6f6f0123f1440123f1e6b4bc01f1e54f150128f09b1f8b01236bc0f5cabc01f708f20f1f0126f200123f14401f5c23540b3f1f,0x123f144b4f1fbc0154b4bc013f144fd182012354fd183b1bcf47b3bc01f8a8f1abc012340fd18412354fd1850b3f71bcb3bc0f6c18b4bcf24ab4bcf04afd186,0x123401fd1872354f8c01a01fd188abbf2a01801fbf23f8d40fd18912354fd18a0b3bb01f708]
def s21d5_1:=mD WD WP 102 48 [0xfc001234fc0012fc14fd18b0123540123fbe4b4bb0f5b354f1af4701234fd18c012354f1afd18d01234fd18ef1ab3f1a01fd18f8fd190012354f710123fd1914,0xfd19201235401fd193afd19401ab4fc20a01f8eafd19501a]
def s21d5:=(s21d5_0++s21d5_1)
def s21x5:=t16 s21d5
def s21d6_0:=mD WD WP 307 82 [0xf68013540123fd10b80128f8f0128f18023d2801f0323601f038fc3012a01ddc6ab401dd8f33018fd196b1cebb0ace023d26ce01c6236b4ce0180123fbb7bc01,0xf30236b1f33bc01af6fb1bc0123f1e7b1f20bc01236f20b3f1fbcb1bc0123f144bcf15012354f00bcb3bc0123d27f09bc01237b4bc0160123f2b601fc4236f2a,0x1abbf15b101f728f0001fbfab101f70af000123f8d4f00bb0123540fb18fd1970b3f6b01b3f6b0180123fc180128fd1980128f0c01238b4bb018fc5b3f47012,0x3d28f470123701f8aaf1a0123d24f1a01234f710123540f6cb3fc60b3012f6d8b40f24128b4f040ab1]
def s21d6_1:=mD WD WP 9 13 [0xb401f5b2354b1]
def s21d6:=(s21d6_0++s21d6_1)
def s21x6:=t16 s21d6
def s21d7:=mD WD WP 68 101 [0xf1801235401ddace01af08b1bcb19b1f15b10123d76f0001236cdb10d1b3bb0b30f45b30123d26f4401236f09b101c6ab401a]
def s21x7:=t16 s21d7
def s21d8:=mD WD WP 6 6 [74580]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21L:Lw true s21R s21T 9:=by
  have z:∀ s∈s21Z,SP true s21R s21T s:=zS 4 s21B s2B s2L (zS 0 s21B s3B s3L (zS 0 s21B s7B s7L (zS 1 s21B s2B s2L (zE 0 4 s21B s18B s18L (zS 12 s21B s0B s0L (zS 4 s21B s20B s20L (zN)))))))
  have tp:TP true s21R s21T s21t:=mTP2 z
  have c:=mDC2 s21B tp 63 65535 16 16 65536 (oL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,65535]) [8,32,64,128,256,512,1024,2048,4096,16384,32768,524288,2097152,8388608,134217728,2147483648] [1,2,4,16,8192,65536,131072,262144,1048576,4194304,16777216,33554432,67108864,268435456,536870912,1073741824] s21C1 s21K1
  have l4:=lSF2 s21d4 0 [] (dH s21P 0 0 []) c (LN0 true s21T 3)
  have n4:12=s21d4.length:=by decide +kernel
  have l5_0:=lSF2 s21d5_0 12 s21x4 (dH s21P 101 26 [0x14e0b04e32c801ac9ca0b4c8001e082beb801b844145b1b5b40e0f4101cbcccb6bfb11bf3c0bbb40ccc0bbb11b4e1b1b5b9b91b5bfb90811f0b0200b7f0b4b4,0x8101f4211f4305e3330e0b400]) c l4 n4
  have l5_1:=lSF2 s21d5_1 12 s21x4 (dH s21P 38 47 [0x4b64554554e3b634554554e4be044b841e00e0810b40081]) c l4 n4
  have l5:=(LNa l5_0 l5_1)
  have n5:82=s21d5.length:=by decide +kernel
  have l6_0:=lSF2 s21d6_0 82 s21x5 (dH s21P 1098 65 [0xef202e50e5c1e12e21210ef00cd3cd313cd10e52e50ef20cd3cd31e10010e41e10e51e10eab00e2110c80e12e10e3cee1c9ceca0020e220020e52013311aa1b,0xe0b80a0a00202e00022002e5020202020202cbccbfc0ae5100102203003221f2b312e33f2b1231be0bb0322b9b80e0b702013311d78e0f0c110e020e0bc0f0c3,0x232300322138e0311223f440e120e220020e1bd0c2020c30c20012211221122d82e000d9bd00b0e1f0db0f0e1231f0f0322da0bdbc0c302e012120eb3db31133,0xdbf2c10b702f10dc0e0220e020e620b70e2cf2020e113311dcdc10f110dc002c46b702f12f0c63d0c46dd1de1dd31dff13f0002f14301013f15030f2d3320203,0xf136313f1311b3f160f01c463f17f1863b303f2ef2f33003e1138e06116e13021f17f021f19b1e0f10f12b1b5b5dedff18f02661b1b1b5b1b1b5e0f30f1af30b,0x51060f141f4510d060010f01c4631f31131f0333f32f3310f1b20f1c06f1d1f041d12f1e0f1fcf0f151f461012121f2022f210e1d2d200f11bc1f00f1911f1a8,0xe0d200d2d22e110102e102023e0060223d331133d3f3412e002021e2f3500f051001e4600b30f36f0501e0001e2d0b3b3f221e40f0500f220101220202e20360,0x13f3713e0f372302f23d42210102e033232f3800f0602201d4d41d4d41010f013030f063f2436022013f3913e0f39115f23353e1551e155159300f060f24f3ac,0x22e51e52e11ef200ef401e50e51e1022002201e0001e22e51e52e51e52e11ef2002202e50ef20b63b6331133b6f3b10e120020e12e50ef40b6b63b6f3c31e10e,0x51e10e51e10e9322f473030e013f25f4833110bd0e0f253f250e11220f3d0e1d5d5bc0e010e1d50c3d5d50ef201e50e51e101012d8223f26f3e320110f0300f4,0x9120e021188122f1b2e032f26f260d9f03232f1c0e430e513f3f100303f3fb241e0c9f0d55f3e5354141e0443434e0f0b55f4a4b211f4b44f4c13414ca55f0e4,0xf1d44515314e113411431e00220d100f4d021e0001f4e181e122f1e2121e5d12f4f2f1f0e210e51e10010e11e20f5030600301101e1331e30f0ff512320e0101,0xe310e21e332b3f200f521023310f21360f53da0100110011881b3b333b3f27e0]) c l5 n5
  have l6_1:=lSF2 s21d6_1 82 s21x5 (dH s21P 30 43 [0x300f3d01bb0f542da2030030c50e61c5c510e0c5e0]) c l5 n5
  have l6:=(LNa l6_0 l6_1)
  have n6:66=s21d6.length:=by decide +kernel
  have l7:=lSF2 s21d7 66 s21x6 (dH s21P 936 47 [0x20e570e2c80e1c9ca0e11be0e1f07d60e119020e82e50e5b80e2f070e8c1f07f07c1020220e22002e90e22020202e0cbcc0e02072e012e0bf21212e0f0821c,0xbb0a0f080af08f08a0e02e1b90e12e012e0b721b012e08b0100220202002e2b022b0020e0d702bc02202f0902b0bd0c30b00f090b0f09f09b00020ebd80e01,0xe0f280e010e220e42e50ef20dbf28f28db0e2d9f0df0eb9002e0f0f1daf2cf10cff11161c6f12d6d6c486c61900220e020e022d02dd262c420200200de0df0c,0x6067077f0006077c606c6c660e22e100227212f142e01212f292e01002200220e0202e5002002020202027070d3070d3f29f29d3119101f151e001e00101f2d1,0xe82e1d02b32121e62b32f161ef402e5121221e32212e112e012202e0022122113312f01202e0013f4012921e32e0f401e220f17f183b7203cf30303f2e2e0119,0xf2f9d63819192e1dd232112212112f311232f021321192113311391e09191e0210112f191e10f1a1e1071011f03f321e82e51e221e22e11121ef100e02020e32,0x20e12e50e7f1bf1c0e11f1d0e0f2a0e010ef50b6f2af2ab60b90e020e610e0f040e010e0f0a0e3d70e32f162f022c22f3a20ef10d10e2f0a0c2f0af0ac20e0,0x2020e71e50e570e2f1e0010e010e010e310ed1e10b822bc0de002122312f1ff20223b72212f3310e31001e20b2011003003f21003f040010b20e111b21b211b2,0x193b2b2f34b2f35110e020e020eab20e0f550e010e120e2122112210e710e91e421e0f0511b2110e11f360e01e50220df0021121e40e31100101011001001010,0x1e30c0bd01e021f221170071e5001f2300110e21010101e070e01e5001e00010101e33cff38232f06f2400f3bf3c3f04001e00e011baba3ba110bbc307f00007,0x713311ba8100700d103010ba01e00e111077ba011ba1ba1]) c l6 n6
  have n7:18=s21d7.length:=by decide +kernel
  have l8:=lSF2 s21d8 18 s21x7 (dH s21P 40 65 [0xc8c9cabeb877cbccbfc0bb9c7d69b977b7d7bcbdc39c7c79d87d9797c799c7c79]) c l7 n7
  exact lSr2 s21B l8

def s22T:=0xacfaacfaacfaacfa
def s22R:=[0,1,2,3]
def s22E:=[(0,0,1),(1,8,10),(2,0,4),(3,1,9)]
theorem s22B:bOK s22T s22R s22E=true:=by decide +kernel
def s22Z:=[(21845,4,[1,2,3],false),(13107,4,[0,2,3],false),(52428,4,[0,2,3],false),(3855,3,[1,0,3],false),(65280,3,[0,1,2],false)]
def s22C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s22t:Tb:=(s22C.map (mC true s22Z),[],[[]],[1,3,4,5,6,7,10,11,13,15],[0,2,8,9,12,14])
def s22C1:=t16 s22t.cuts
def s22K1:=t16 (s22t.kws.map mK)
def s22P:=[[0,1,2,3,5,4]]
def s22d3:=mD WD WP 5 7 [264049204]
def s22x3:=t16 s22d3
def s22d4:=mD WD WP 6 8 [4038070836]
def s22x4:=t16 s22d4
def s22d5:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s22L:Lw true s22R s22T 6:=by
  have z:∀ s∈s22Z,SP true s22R s22T s:=zS 0 s22B s12B s12L (zS 0 s22B s19B s19L (zS 2 s22B s5B s5L (zS 0 s22B s8B s8L (zS 8 s22B s8B s8L (zN)))))
  have tp:TP true s22R s22T s22t:=mTP2 z
  have c:=mDC2 s22B tp 5 63 10 6 64 0x41041041041041 0xfffffffffffffff [2,8,16,32,64,128,1024,2048,8192,32768] [1,4,256,512,4096,16384] s22C1 s22K1
  have l3:=lSF2 s22d3 0 [] (dH s22P 0 0 []) c (LN0 true s22T 2)
  have n3:1=s22d3.length:=by decide +kernel
  have l4:=lSF2 s22d4 1 s22x3 (dH s22P 5 5 [262435]) c l3 n3
  have n4:1=s22d4.length:=by decide +kernel
  have l5:=lSF2 s22d5 1 s22x4 (dH s22P 12 14 [0xe91121e523534]) c l4 n4
  exact lSr2 s22B l5

def s23T:=0xaef6aef6aef6aef6
def s23R:=[0,1,2,3]
def s23E:=[(0,0,1),(1,0,2),(2,0,4),(3,3,11)]
theorem s23B:bOK s23T s23R s23E=true:=by decide +kernel
def s23Z:=[(255,4,[2,0,1],false),(3855,4,[3,0,1],false),(52428,5,[2,3,0],true),(21845,3,[1,2,3],false)]
def s23C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,1,0),(2,2,0)]),(1,[(2,1,0)]),(2,[]),(0,[(1,1,0)]),(2,[(1,2,0),(2,3,1)]),(2,[(1,2,1),(3,0,3)]),(2,[(1,2,0)]),(2,[(2,2,0)]),(0,[(2,2,0)]),(2,[(3,0,1)]),(1,[(2,2,0)]),(1,[]),(3,[]),(0,[]),(0,[(2,1,0)]),(2,[(1,2,1)]),(2,[(2,2,1)]),(2,[(1,0,1)])]
def s23t:Tb:=(s23C.map (mC true s23Z),[],[[]],[1,2,4,5,6,7,9,10,11,13,15],[0,3,8,12,14])
def s23C1:=t16 s23t.cuts
def s23K1:=t16 (s23t.kws.map mK)
def s23P:=[[1,2,3,11,12,8,21,13,0,18,19,6,7,20,22,23],[25,26,27,30,15,24,31,17,28,29,16,37,4,5,9,10],[14,32,33,34,35,36,38]]
def s23d2:=mD WD WP 8 18 [0xf23c4f464f23c4f904]
def s23x2:=t16 s23d2
def s23d3:=mD WD WP 66 118 [0xc4f46d334c4f90b3c40f0ad34c403f884f23c40d34f23c4034f23c404c40d7c54c40fc734fc8f462ac402fd1994c402fd19a4c40f5ac54c4f06034]
def s23x3:=t16 s23d3
def s23d4:=mD WD WP 110 40 [0xc40d33401d33c54012f0ad340123f884f23012d34f2301234f2301240123fd19b4c4023d74012d7c54fbc01234012fc78f00c4028fc8b1c40f46afd19cc40ac4,0xf90b3c4023f5a4fd19dc40234c403c54f0601234]
def s23x4:=t16 s23d4
def s23d5:=mD WD WP 32 40 [0x12d334f1301280123d74f0001234c40a0123c54]
def s23x5:=t16 s23d5
def s23d6:=mD WD WP 5 5 [4660]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23L:Lw true s23R s23T 7:=by
  have z:∀ s∈s23Z,SP true s23R s23T s:=zS 0 s23B s5B s5L (zS 0 s23B s1B s1L (zS 2 s23B s9B s9L (zS 0 s23B s0B s0L (zN))))
  have tp:TP true s23R s23T s23t:=mTP2 z
  have c:=mDC2 s23B tp 18 31 11 5 32 0x4210842108421 0x7fffffffffffff [2,4,16,32,64,128,512,1024,2048,8192,32768] [1,8,256,4096,16384] s23C1 s23K1
  have l2:=lSF2 s23d2 0 [] (dH s23P 1 1 [8]) c (LN0 true s23T 1)
  have n2:2=s23d2.length:=by decide +kernel
  have l3:=lSF2 s23d3 2 s23x2 (dH s23P 12 12 [0x98a0088089a0]) c l2 n2
  have n3:14=s23d3.length:=by decide +kernel
  have l4:=lSF2 s23d4 14 s23x3 (dH s23P 73 100 [0x9a110088b26b3b4ba22b20602b302b40200c10ba0b560b50c2b60b600b0b7b7910b1bd510be5ab810c3c4b8511b556bb00bb]) c l3 n3
  have n4:21=s23d4.length:=by decide +kernel
  have l5:=lSF2 s23d5 21 s23x4 (dH s23P 138 55 [0x3040e022b0e039b01b01b14a3b2276b3b4ba200b111b14b02b54204304c5b134242e0b9b67b9b91b91b77060bd4422411bf0be40472442bfb800bbc6c7c81e05,0xc9ca50393035b6b8503c0035a3b77464cb33bc3c0bc1bc10202e000]) c l4 n4
  have n5:6=s23d5.length:=by decide +kernel
  have l6:=lSF2 s23d6 6 s23x5 (dH s23P 19 25 [0x1e139a37b2671e1b31e23b437]) c l5 n5
  exact lSr2 s23B l6

def s24T:=0xaacaffdaaacaffda
def s24R:=[0,1,2,3,4]
def s24E:=[(0,0,1),(1,5,7),(2,0,4),(3,0,8),(4,4,20)]
theorem s24B:bOK s24T s24R s24E=true:=by decide +kernel
def s24Z:=[(4042260480,3,[0,1,3],false),(255,4,[1,0,2],false),(808464432,3,[4,0,3],true),(1145324612,3,[2,3,4],false),(16711680,3,[1,0,2],false),(858993459,6,[0,3,2,4],false),(3342387,4,[0,4,2],false),(4042322160,5,[4,3,1,0],true),(4042264335,6,[0,1,3,2],false),(3435934515,7,[0,2,3,1],false)]
def s24C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(1,[(3,0,2)]),(2,[]),(3,[]),(4,[]),(5,[(3,0,2),(1,4,1)]),(6,[]),(7,[]),(6,[(1,0,1)]),(7,[(3,3,0)]),(7,[(1,2,1)]),(8,[]),(5,[(0,0,2)]),(5,[(3,0,2)]),(9,[(2,0,3)]),(5,[(1,0,3)]),(5,[(3,0,3)]),(5,[])]
def s24t:Tb:=(s24C.map (mC true s24Z),[],[[]],[1,3,4,6,7,8,9,10,11,12,13,14,15,17,19,22,23,25,27,29,31],[0,2,5,16,18,20,21,24,26,28,30])
def s24C1:=t16 s24t.cuts
def s24K1:=t16 (s24t.kws.map mK)
def s24P:=[[1,0,4,2,7,3,8,5,21,22,24,20,23,19,25,9],[30,18,26,27,28,29,31,16,32,35,36,37,39,33,34,10],[11,40,41,44,38,12,17,42,45,6,13,14,15,43,46,47],[48,49,50,51,52]]
def s24d3:=mD WD WP 31 64 [0xf3cf2b54f0cf24d7ab40f3cf014023fd19e4bbf243f014f0cb1fd19ff0cb404]
def s24x3:=t16 s24d3
def s24d4:=mD WD WP 102 46 [0xb401f1e54bb03f2b8b401af73bb038903f3c8b401d7f014b4bb0d754b4f241ab4f04b3f0cb40a023f3cf014b4bb038f2412ab4f241ab4f04b3f0cb40ab40f3c5,0x4bb0f243af0cb1b4fc20af0cf73b3b40f8eaf0cb40f3c8]
def s24x4:=t16 s24d4
def s24d5:=mD WD WP 183 127 [0x123f1e54b4bc01360123f2b6f730123690123f0149f3401234bb903549023d28b4901360123d7f014bb023d75402d7d26b4012d78b401801f7223801f70a012,0x3f8d4bb023f014023d28fd1a00238013c58b401238b4018bbf340234023f3c54f0c0238b4bb0a0f2412af0cb40af20b4018b40f24af73b40ab4f04b3f0cb408]
def s24x5:=t16 s24d5
def s24d6:=mD WD WP 72 88 [0xbc0123549b10123d76f000123601235f01401236f31012354f3401234bb02354023d28013c58b401238b4018]
def s24x6:=t16 s24d6
def s24d7:=mD WD WP 6 6 [74580]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24L:Lw true s24R s24T 8:=by
  have z:∀ s∈s24Z,SP true s24R s24T s:=zS 20 s24B s8B s8L (zS 0 s24B s1B s1L (zS 4 s24B s0B s0L (zS 2 s24B s0B s0L (zS 16 s24B s8B s8L (zS 0 s24B s20B s20L (zS 0 s24B s2B s2L (zS 4 s24B s10B s10L (zE 2 4 s24B s22B s22L (zE 1 4 s24B s23B s23L (zN))))))))))
  have tp:TP true s24R s24T s24t:=mTP2 z
  have c:=mDC2 s24B tp 19 2047 21 11 2048 (oL [0x80100200400801,0x4008010020040,72092795598278658,1100048760960]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffffff]) [2,8,16,64,128,256,512,1024,2048,4096,8192,16384,32768,131072,524288,4194304,8388608,33554432,134217728,536870912,2147483648] [1,4,32,65536,262144,1048576,2097152,16777216,67108864,268435456,1073741824] s24C1 s24K1
  have l3:=lSF2 s24d3 0 [] (dH s24P 0 0 []) c (LN0 true s24T 2)
  have n3:7=s24d3.length:=by decide +kernel
  have l4:=lSF2 s24d4 7 s24x3 (dH s24P 26 35 [0xb21b203b00b0389b18b1a8a8335b1b0a5b3]) c l3 n3
  have n4:23=s24d4.length:=by decide +kernel
  have l5:=lSF2 s24d5 23 s24x4 (dH s24P 239 49 [0x2b210b2070b0ce81019225e1b1211b092e002802a23b3190022020e042252104b31b7b84b9160e0a0e01121101e0001e0021ba21e02311b520e2b42027211722,0x121177101001e101e2bb2b42b4b51bdc2b4c311a0e277112c43311223e15b132ba3e053be3355353524532e0323e245bf91153be33b33b5311bb520bf545c5b2,0x70c0b7bd4c9108c1c646070b8c244c73bec0c1c53b93c33e0]) c l4 n4
  have n5:34=s24d5.length:=by decide +kernel
  have l6:=lSF2 s24d6 34 s24x5 (dH s24P 413 8 [0x115225260b220021ca12002112e0622cf6b011522522089001102121b1a6226b3b7d06b80020e1b90e04ba20b500525200bb0bdc2191020110e05225211c3200,0x21be10e120e020e0420e21101001e00e01105141121d1101e501100110112e211b10b920e1b4bc112bf02c0b4bc0b4bc112c901c1c6c71e201171012151e2010,0x11bc1101e00010e0bc0e92e2c42a0e3cbcb2c42cc0e9252554435d22c83311321616b33ba2331bf13cc3166cd1e231132c52b700b50e02e100c00e64422c840e,0x340e554450e1611601c110e55411560110e0601101011612d3924542d42c8500110110b066b8bb0c604e36cd0e010610e211d5d6d7d84e1d94060e24e100bd0e,745598736]) c l5 n5
  have n6:13=s24d6.length:=by decide +kernel
  have l7:=lSF2 s24d7 13 s24x6 (dH s24P 45 63 [0x4b6b64b266b008900b1ab30b74b664b6b804b94b600b64006bab5bb006ca0e2]) c l6 n6
  exact lSr2 s24B l7

def s25T:=0xacecfaa0acecfaa0
def s25R:=[0,1,2,3,4]
def s25E:=[(0,4,5),(1,16,18),(2,1,5),(3,1,9),(4,2,18)]
theorem s25B:bOK s25T s25R s25E=true:=by decide +kernel
def s25Z:=[(13107,4,[0,2,3],false),(3422604288,4,[0,2,4],false),(1426085120,4,[1,2,4],false),(3435973836,7,[0,4,2,3],false),(1145324612,4,[4,2,3],false),(4278190080,3,[0,1,2],false),(1347440720,4,[1,3,4],false),(3233857728,4,[0,3,4],false),(168430090,3,[1,3,4],false),(3435934515,7,[0,1,2,3],false),(855651072,4,[0,2,4],false),(251662080,3,[1,0,4],false),(4278255360,6,[0,1,2,4],false)]
def s25C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(2,2,0)]),(1,[]),(2,[(0,0,2)]),(3,[(0,0,2),(3,4,3)]),(4,[]),(3,[(1,0,2),(2,4,1)]),(5,[]),(6,[(0,0,2)]),(3,[(1,0,2),(0,4,3)]),(7,[]),(8,[]),(9,[(1,0,2),(0,4,3)]),(10,[]),(3,[(0,2,3),(3,4,1),(2,3,1)]),(2,[]),(9,[(1,0,2)]),(9,[(3,0,2),(0,4,3)]),(9,[(3,0,2),(3,0,3)]),(9,[(3,0,2),(1,0,1)]),(9,[(3,0,2)]),(6,[]),(3,[(3,0,3),(2,3,1)]),(9,[(1,0,1),(0,2,4)]),(11,[]),(3,[(1,0,1)]),(3,[(3,1,2)]),(9,[(0,2,3),(1,0,4)]),(3,[(0,2,3),(1,4,1)]),(3,[(0,2,3),(3,4,1)]),(3,[(0,2,3),(2,3,1)]),(9,[(2,2,1),(1,4,0)]),(3,[(2,3,1),(1,4,0)]),(3,[(2,3,1),(3,4,2)]),(12,[]),(3,[(3,0,2)]),(3,[(3,0,3)]),(9,[]),(3,[(0,2,3)]),(3,[(2,3,1)]),(3,[])]
def s25t:Tb:=(s25C.map (mC true s25Z),[],[[]],[5,7,9,11,12,13,14,15,18,19,21,22,23,26,27,29,31],[0,1,2,3,4,6,8,10,16,17,20,24,25,28,30])
def s25C1:=t16 s25t.cuts
def s25K1:=t16 (s25t.kws.map mK)
def s25P:=[[0,3,7,2,5,8,11,10,1,13,15,21,9,4,34,25],[6,44,49,50,52,53,54,55,56,47,51,57,58,59,37,41],[42,43,46,48,64,65,40,45,60,63,66,67,69,73,84,85],[26,92,72,74,75,81,86,94,12,16,61,62,68,70,71,20],[76,77,78,24,80,82,83,87,88,89,90,91,95,96,98,30],[99,100,101,104,105,106,22,79,93,97,102,103,32,107,33,35],[38,39,14,17,18,19,23,27,28,29,31,36,108,109,110,111],[112,113]]
def s25d4:=mD WD WP 111 62 [0xf1fb8f5d254f5e0b8f0a80b82f0aba4c00b82f0a40b82fc98fca0b8280b82fcb340fd1a12354c0f580b824c09cdac0cdf48ac00b82f594c00c62fcc4c00b8c6f,0x494c00b8c6f4a4c0f91b823402fcd3f744c0f4b0280f35c6f4954f91f35238]
def s25x4:=t16 s25d4
def s25d5_0:=mD WD WP 358 67 [0xf1f0b82540b823f1440fd1a2b3bcb8235f0140b8fd11623540b3bcb8f5db3f5e0b8d38fd1a30b8280b82f0a80b82f0a6fce0b82340b82d3ba8c00b82d36012f0,0xaba54c0012f0a6012fc98012f0a5fd1a44fca012f0a54fd1a5b1012fcb360b8fd1a628f580b8ac0f5801269cdb8236c09cd1269b8235f014912fcf354fd1a70b,0x8289b8f5daf5e90b8890b82ba34c090b826c0cd0b8254c0cd0b824c0cdf481254c0cd0f3580b8f922360b8fd1a8a0fd1a9b8a0b82f5980c62fcc80b3c00b8c62,0x8c00b8c6240f93b823540f48b30b8f4aac00f48b8234c00b82f496c00b8f4a26c0012f59540c62fcd36f4b0235f744c0f4b0c6254c001c62f744fd1aa12354c0,0xf7501c624c00f35c6254c001c6f496c001c6f4a6012fd1ab36fd1ac01280f48f35a]
def s25d5_1:=mD WD WP 16 27 [0xf352f493540f35f4a28c0f911a]
def s25d5:=(s25d5_0++s25d5_1)
def s25x5:=t16 s25d5
def s25d6_0:=mD WD WP 339 3 [0xf6902354f1f012801235f14401236f4c01234bc1235f014bc0b823540b82d38012f0a8012f0a6fce01238012d3ba8c0012d3601235fd1ad4f130b82354f5801a,0xfd1aeb19cdb391235f01490b823549012ba8c09012601235f944f150b82354fd1af01acd0b8ac0cd0126fd1b0b30b8235f0140fd1b1b301f922354012fcf8f31,0xb828f7601afd1b2b10b8f5dafd1b30b8a0b82fd1b48f5e0b8280b8c6af0b0b8a0b8235f854f290b823540b82ba34c00b82354c00b8234012f59354f4b0c628f,0x4b0a01c6235f74401afd1b5012354f7501c6ac001c62701235fd1b64012fd119354fd11a0128012fd1b780f93128f290fd1b8a012fd1b98f36128fd1bab101f9,1459]
def s25d6_1:=mD WD WP 40 60 [0x1f952540123f5f8cb01236c00f48b3b1c00f35ac0012f498c001f4a26b1]
def s25d6:=(s25d6_0++s25d6_1)
def s25x6:=t16 s25d6
def s25d7:=mD WD WP 82 115 [0xbc012354012d38f1301289b1f15b1cdb1dbb101235f014f31012354f34b10b8a01c6b3f0b01a01c8a01235f854f29012354d6b1012ba8c00128]
def s25x7:=t16 s25d7
def s25d8:=mD WD WP 6 6 [74580]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25L:Lw true s25R s25T 9:=by
  have z:∀ s∈s25Z,SP true s25R s25T s:=zS 0 s25B s3B s3L (zS 10 s25B s5B s5L (zS 8 s25B s12B s12L (zS 2 s25B s7B s7L (zS 2 s25B s6B s6L (zS 24 s25B s8B s8L (zS 4 s25B s12B s12L (zS 6 s25B s5B s5L (zS 1 s25B s8B s8L (zE 1 4 s25B s7B s7L (zS 8 s25B s19B s19L (zS 8 s25B s8B s8L (zS 8 s25B s22B s22L (zN)))))))))))))
  have tp:TP true s25R s25T s25t:=mTP2 z
  have c:=mDC2 s25B tp 41 32767 17 15 32768 (oL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) [32,128,512,2048,4096,8192,16384,32768,262144,524288,2097152,4194304,8388608,67108864,134217728,536870912,2147483648] [1,2,4,8,16,64,256,1024,65536,131072,1048576,16777216,33554432,268435456,1073741824] s25C1 s25K1
  have l4:=lSF2 s25d4 0 [] (dH s25P 7 7 [8585473]) c (LN0 true s25T 3)
  have n4:20=s25d4.length:=by decide +kernel
  have l5_0:=lSF2 s25d5_0 20 s25x4 (dH s25P 218 31 [0x11c41b2b244114411044101e101401e10c40c500b502c6b615155c5b1b1ccc727225502c632beb63c6265b1dd560b6ccddb165b1dd56c7be8c80b70500b73b85,0xb804050b73b8030e1bf13e100b71911b8bf01e100b53502b90ba00993050e03300bbbcb9b7110ba0909933b513318bf3021bdbb0303bc55b9330c00c003c1007,0x9c10c190229f2700c20907c2abb5bc2]) c l4 n4
  have l5_1:=lSF2 s25d5_1 20 s25x4 (dH s25P 7 11 [1983235214781]) c l4 n4
  have l5:=(LNa l5_0 l5_1)
  have n5:67=s25d5.length:=by decide +kernel
  have l6_0:=lSF2 s25d6_0 67 s25x5 (dH s25P 1598 14 [0xef0014141e10e161150e51e1b21b216151a1a11b21b214141414b2e2c4b2e165651414101042c54e20208084362256020212128281e041414141e2414e31144,0xc64e16115622521210ef6014141e10e561154e06440440046b64646a5e1a61e101ccc71100151139311c4012c51100be1151e1b61b2b21e2515e1c8050b74411,0x5b8bf35395500252b90babb1717368656560808b1e1b8b134817575e00220bcabda5b15b15a75575756565656b155b1e3bfb1e175757575c0c1c2cd06200b583,0x820e04102882e07726b52b9b5b525ba0220bc3644de56252dfbbbd3471e0010240208084325020528281e10f001015133102101e05441e166068386001155022,0x1155cef2855ac92602838200262882e3553385115885155144a6caf2955acf44055005500d0f2a66556556f016445505d1011ce3350220f02515155cad055f0,0x344d7d2022064d72526464f0456c93cfd24b04411308024e102080843b022562252e0020113309101515110210911513313351e0260283820025262211662233,0x190ce151e00120911ca13131933151e0d8d9010101f05a1f1bf06553e100c9a0110acf9d8d99f1b1e10e1a1510e514140ef00b6d00010e34420f07225022323,0x1660010e3432062252121011010660808f07f2b22688f0806441506b05225af01308026080822622562e00410220010b4151513311015010e2201162106030e,0x3688f08050e2660e36b0050036280e165560e3660e1660e110e0bef02990e0150e0f1c55d193390e290010151513310e210015110e21505515150e050590e295,0x93350e291f09d1150e093390e1c8f03050e1990e091da1ce115509f0af0b0909e23e155022053359e0d3d41551095033590220115e09335353992012150e02,0xd50020e122323021db2120700233220020e020e020e11ba1d70e113310ef2093390091f0c21303252f0d00302d80210e2d320220e130e01f0e213e02f0f2f100,0xe19101bb1d213931d909090030099d433991616e05a56a60808daf2c3634811556b1b185850220ad63e09f1d6e533770dc6073379f110ef00677693360e16337,0xe7f2ddc93620f123526121622020808236230802e002022126f1e221402838200262e393237f2e006f1355f14f1507050f16575f1733d6c9aa0f140f1109d3d,0x49f14330f12f13002b012162202080823722508032e002022660e7642150f1f8860e116610e128360e3660e166001216520808223080252202202e1662e10880,0x410f2088602b50dbf2f552625203002e20e1200121626080822080362e00220220e15e26560ef0075750e740e014141e10040ee71150e516165b05b000730e7,0x35280e375750e1]) c l5 n5
  have l6_1:=lSF2 s25d6_1 67 s25x5 (dH s25P 159 89 [0xe15b05b05e10e370ea75570e566220e7622528280e316210e328820e3220e1221f21f18f0530f0e2266a6220880655608800830f0cf211f18213032f192f1a0,0x302f060e1900f15203007f19226af22f0ff1603f23f1a522f1003f171616e00808f0df2322088003806f0822]) c l5 n5
  have l6:=(LNa l6_0 l6_1)
  have n6:73=s25d6.length:=by decide +kernel
  have l7:=lSF2 s25d7 73 s25x6 (dH s25P 1204 6 [0x14410b243b413440c444b014143b31314ac51044c6b614e00cc1b214e0714e0141e0a14c714e0b24b2411b24beb24b246a115a6565a1a14e3744575b07464646,0x4674547043504374747c847474e07575757577b7b853773b35770577bf50b9abaa144104313404471413131a104bb1440141414e271e2414e31144bc4e17a115,0x77575a1a1577604343504e06bd53635b0605b06c0504e3574474b0646c146c24b067454f244a4f24cd4f044f0465656565dfaf00a3e0103e1401447144b014a1,0x4ce1440133414414b0343e01414144343e24c93434ab033a5b05b05a3a3e1603e1106bd17671a144601a6ca1013341a616c1143e04316166393e29cf393f306,0x3a3ab06b06b0a3aad030040e870e0b00e13b30e1af010e414141e1040ef10a1150e64404c7646c24246040440e340404040d10e0b400f02c3430043b4b4622b0,0x2b020b06f03272c06702202d7232ca234e00e2443b413040c31447144b01413131a44b4041014414b01e10044040040401040d20e04a11502200120e0b40e87,0xe0d80e030e0d90e4464646460e240ec6a6b000b00e5f05f060bec8bccdc999cf0d1d200f070f1c09090dedef0999da0f0af0b00d39d4db09336646f0c646bd6,0xa77a6ab033b06a6a66033f25b490f0df0e337373e29f09393f253e07e060f0ff106d6f1d0373e0776767b33b3b3dc3545b05754503e1703e077b3507f1157705,0x3375a557553b03ab05b05b07353e27da3737e03e0737575b33b330e4f1204006776b06b060efa0d50e030e0f1e0e06767070e77505e222b002b020b05427245b,0x50702070f0a0e07007c32300737b47225070270e32202f132327232d57246f152c064007d53b4230f160c30e02d623232f1727707706776b02260220070702,0x70f0b0e0d5622700270700220e2b0f1f0e14f200e770e13b30e1f18f190e45e2b05b000b00ee75750e270e6ab9adf0e0f1a0400a33a0ef50d30e570f2200b33,0x3b30e3b30e130e224f31f322caa4003f263b4330f330c32d6f34727f35f360e03e00330abaaf00a3b33ad00220030300300309d4db0090f26b3dc33b3b30220e,208944]) c l6 n6
  have n7:19=s25d7.length:=by decide +kernel
  have l8:=lSF2 s25d8 19 s25x7 (dH s25P 42 84 [0xcbb4b4cbc4c5c6b6ccb3b3c7bec8b7b8cbb4cbb4cbb4b3b4cbbfb4c3b4c3b9b3b3babbbcbdc0c1b3c2b3]) c l7 n7
  exact lSr2 s25B l8

def s26T:=0xa8eea8eea8eea8ee
def s26R:=[0,1,2,3]
def s26E:=[(0,0,1),(1,0,2),(2,9,13),(3,1,9)]
theorem s26B:bOK s26T s26R s26E=true:=by decide +kernel
def s26Z:=[(3855,4,[0,1,3],false)]
def s26C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s26t:Tb:=(s26C.map (mC true s26Z),[],[[]],[1,2,3,5,6,7,11,13,15],[0,4,8,9,10,12,14])
def s26C1:=t16 s26t.cuts
def s26K1:=t16 (s26t.kws.map mK)
def s26P:=[[0]]
def s26d4:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s26L:Lw true s26R s26T 5:=by
  have z:∀ s∈s26Z,SP true s26R s26T s:=zS 0 s26B s19B s19L (zN)
  have tp:TP true s26R s26T s26t:=mTP2 z
  have c:=mDC2 s26B tp 1 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) [2,4,8,32,64,128,2048,8192,32768] [1,16,256,512,1024,4096,16384] s26C1 s26K1
  have l4:=lSF2 s26d4 0 [] (dH s26P 2 3 [227]) c (LN0 true s26T 3)
  exact lSr2 s26B l4

def s27T:=0x88ac88ac88ac88ac
def s27R:=[0,1,2,3]
def s27E:=[(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem s27B:bOK s27T s27R s27E=true:=by decide +kernel
def s27Z:=[(255,3,[0,1,2],false)]
def s27C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s27t:Tb:=(s27C.map (mC true s27Z),[],[[]],[2,3,5,7,11,15],[0,1,4,6,8,9,10,12,13,14])
def s27C1:=t16 s27t.cuts
def s27K1:=t16 (s27t.kws.map mK)
def s27P:=[[0]]
def s27d4:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s27L:Lw true s27R s27T 5:=by
  have z:∀ s∈s27Z,SP true s27R s27T s:=zS 0 s27B s8B s8L (zN)
  have tp:TP true s27R s27T s27t:=mTP2 z
  have c:=mDC2 s27B tp 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff [4,8,32,128,2048,32768] [1,2,16,64,256,512,1024,4096,8192,16384] s27C1 s27K1
  have l4:=lSF2 s27d4 0 [] (dH s27P 2 2 [0]) c (LN0 true s27T 3)
  exact lSr2 s27B l4

def s28T:=0xa8eca8eca8eca8ec
def s28R:=[0,1,2,3]
def s28E:=[(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem s28B:bOK s28T s28R s28E=true:=by decide +kernel
def s28Z:List SD:=[]
def s28C:List (Nat×List (Nat×Nat×Nat)):=[]
def s28t:Tb:=(s28C.map (mC true s28Z),[],[[]],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
def s28C1:=t16 s28t.cuts
def s28K1:=t16 (s28t.kws.map mK)
def s28P:List (List Nat):=[]
def s28d3:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s28L:Lw true s28R s28T 4:=by
  have z:∀ s∈s28Z,SP true s28R s28T s:=zN
  have tp:TP true s28R s28T s28t:=mTP2 z
  have c:=mDC2 s28B tp 0 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [4,8,32,64,128,2048,8192,32768] [1,2,16,256,512,1024,4096,16384] s28C1 s28K1
  have l3:=lSF2 s28d3 0 [] (dH s28P 0 0 []) c (LN0 true s28T 2)
  exact lSr2 s28B l3

def s29T:=0xa8eaa8eaa8eaa8ea
def s29R:=[0,1,2,3]
def s29E:=[(0,0,1),(1,4,6),(2,2,6),(3,1,9)]
theorem s29B:bOK s29T s29R s29E=true:=by decide +kernel
def s29Z:=[(50115,4,[0,1,3],false),(43605,4,[0,1,2],false)]
def s29C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s29t:Tb:=(s29C.map (mC true s29Z),[],[[]],[1,3,5,6,7,11,13,15],[0,2,4,8,9,10,12,14])
def s29C1:=t16 s29t.cuts
def s29K1:=t16 (s29t.kws.map mK)
def s29P:=[[0,1,12,15,2,3,4,5,6,7,8,9,10,11,13,14],[16,17,18,19,20,21]]
def s29d3:=mD WD WP 64 99 [0xf680134f8f0124fd11b0134fc30124f690234f1f0124fb60234f230124fc50134fb8b1f44f09024f4b0234f16b1b4f0b014]
def s29x3:=t16 s29d3
def s29d4:=mD WD WP 86 119 [0xf180123401ddace01af08b1bcb1012d38f1301289b1f15b10123d740d11234012cc80f451280123d24f4401234f09b101c6a0123c54b401234f0bb1]
def s29x4:=t16 s29d4
def s29d5:=mD WD WP 5 5 [4660]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29L:Lw true s29R s29T 6:=by
  have z:∀ s∈s29Z,SP true s29R s29T s:=zE 1 2 s29B s19B s19L (zE 0 3 s29B s3B s3L (zN))
  have tp:TP true s29R s29T s29t:=mTP2 z
  have c:=mDC2 s29B tp 2 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [2,8,32,64,128,2048,8192,32768] [1,4,16,256,512,1024,4096,16384] s29C1 s29K1
  have l3:=lSF2 s29d3 0 [] (dH s29P 0 0 []) c (LN0 true s29T 2)
  have n3:14=s29d3.length:=by decide +kernel
  have l4:=lSF2 s29d4 14 s29x3 (dH s29P 29 35 [0x415061708190a1b00e0b10b2220b30b433]) c l3 n3
  have n4:20=s29d4.length:=by decide +kernel
  have l5:=lSF2 s29d5 20 s29x4 (dH s29P 24 35 [0x456789ab0b1b2112b300b43b5b6b7b8b9ba]) c l4 n4
  exact lSr2 s29B l5

def s30T:=0xa8a8ecaaa8a8ecaa
def s30R:=[0,1,2,3,4]
def s30E:=[(0,0,1),(1,8,10),(2,9,13),(3,1,9),(4,1,17)]
theorem s30B:bOK s30T s30R s30E=true:=by decide +kernel
def s30Z:=[(3855,3,[1,0,3],false),(3425946675,5,[0,1,2,4],false),(3284386755,5,[1,0,3,4],false),(4278255360,4,[0,1,2,4],false),(4027576335,6,[0,1,2,4],false),(252645135,5,[1,0,3,4],false)]
def s30C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(1,1,2)]),(2,[]),(1,[]),(3,[]),(4,[]),(5,[])]
def s30t:Tb:=(s30C.map (mC true s30Z),[],[[]],[1,3,5,7,10,11,13,14,15,19,21,23,27,29,31],[0,2,4,6,8,9,12,16,17,18,20,22,24,25,26,28,30])
def s30C1:=t16 s30t.cuts
def s30K1:=t16 (s30t.kws.map mK)
def s30P:=[[0,4,9,2,8,7,3,12,6,13,15,16,19,20,22,1],[10,11,14,17,5,18,21,23,24,25,26,27,28]]
def s30d3:=mD WD WP 15 27 [0xf960cc34c00ccf3d4f4d0ccf324]
def s30x3:=t16 s30d3
def s30d4:=mD WD WP 124 64 [0xf8f012540123fd11c40ddcc354fd11b01af9601234fd1bb01354f080cca01fd1bcaf13015f324c0f1301540123f944fd1bd01354012f01f324f31c00124fb701,0x3540f45cca0cc35f3d4f4d0cc35401cc5f324c001cc54c0012f3d4f4d012f324]
def s30x4:=t16 s30d4
def s30d5:=mD WD WP 83 111 [0xf1801235401ddace01af08b1f13018f15012acdb101235f014f3101235401cc80f4512a01235f3d4f4d0123540125f324c0012354c00126]
def s30x5:=t16 s30d5
def s30d6:=mD WD WP 6 6 [74580]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30L:Lw true s30R s30T 7:=by
  have z:∀ s∈s30Z,SP true s30R s30T s:=zS 0 s30B s8B s8L (zE 1 3 s30B s26B s26L (zE 1 2 s30B s27B s27L (zS 8 s30B s28B s28L (zE 2 3 s30B s29B s29L (zS 0 s30B s27B s27L (zN))))))
  have tp:TP true s30R s30T s30t:=mTP2 z
  have c:=mDC2 s30B tp 7 131071 15 17 131072 (oL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) [2,8,32,128,1024,2048,8192,16384,32768,524288,2097152,8388608,134217728,536870912,2147483648] [1,4,16,64,256,512,4096,65536,131072,262144,1048576,4194304,16777216,33554432,67108864,268435456,1073741824] s30C1 s30K1
  have l3:=lSF2 s30d3 0 [] (dH s30P 0 0 []) c (LN0 true s30T 2)
  have n3:3=s30d3.length:=by decide +kernel
  have l4:=lSF2 s30d4 3 s30x3 (dH s30P 11 12 [0xb4550422442]) c l3 n3
  have n4:22=s30d4.length:=by decide +kernel
  have l5:=lSF2 s30d5 22 s30x4 (dH s30P 78 108 [0x30654020b5610b60730900b77ab0b80b900bab1b229bb700b3b4bcbdbebf30b3bcc030bdc10ab10be00c1110101e000b00b2bf0c00e0]) c l4 n4
  have n5:16=s30d5.length:=by decide +kernel
  have l6:=lSF2 s30d6 16 s30x5 (dH s30P 42 55 [0x542b508e0b6071190b7a008b0303b81660bab10010b90e21b2bbb30]) c l5 n5
  exact lSr2 s30B l6

def s31T:=0xaeecfeecaeecfeec
def s31R:=[0,1,2,3,4]
def s31E:=[(0,4,5),(1,0,2),(2,1,5),(3,1,9),(4,12,28)]
theorem s31B:bOK s31T s31R s31E=true:=by decide +kernel
def s31Z:=[(3435934515,7,[0,1,2,3],false)]
def s31C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s31t:Tb:=(s31C.map (mC true s31Z),[],[[]],[2,3,5,6,7,9,10,11,12,13,14,15,18,19,21,22,23,25,26,27,29,31],[0,1,4,8,16,17,20,24,28,30])
def s31C1:=t16 s31t.cuts
def s31K1:=t16 (s31t.kws.map mK)
def s31P:=[[0]]
def s31d6:=mD WD WP 6 6 [74580]
set_option maxHeartbeats 0 in
theorem s31L:Lw true s31R s31T 7:=by
  have z:∀ s∈s31Z,SP true s31R s31T s:=zE 1 4 s31B s7B s7L (zN)
  have tp:TP true s31R s31T s31t:=mTP2 z
  have c:=mDC2 s31B tp 1 1023 22 10 1024 (oL [0x4010040100401,0x4010040100401,0x4010040100401,1074791425]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) [4,8,32,64,128,512,1024,2048,4096,8192,16384,32768,262144,524288,2097152,4194304,8388608,33554432,67108864,134217728,536870912,2147483648] [1,2,16,256,65536,131072,1048576,16777216,268435456,1073741824] s31C1 s31K1
  have l6:=lSF2 s31d6 0 [] (dH s31P 2 5 [61377]) c (LN0 true s31T 5)
  exact lSr2 s31B l6

def s32T:=0xaacaeac0aacaeac0
def s32R:=[0,1,2,3,4]
def s32E:=[(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,1,17)]
theorem s32B:bOK s32T s32R s32E=true:=by decide +kernel
def s32Z:=[(4042260480,3,[0,1,3],false),(3435973836,5,[0,2,3,4],false),(11141290,3,[1,4,2],false),(16711680,3,[1,0,2],false)]
def s32C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s32t:Tb:=(s32C.map (mC true s32Z),[],[[]],[6,7,9,11,13,14,15,17,19,22,23,25,27,29,31],[0,1,2,3,4,5,8,10,12,16,18,20,21,24,26,28,30])
def s32C1:=t16 s32t.cuts
def s32K1:=t16 (s32t.kws.map mK)
def s32P:=[[0,1,2,5,6,4,7,8,3]]
def s32d3:=mD WD WP 15 23 [0xf4c0d134f04d13540d13cf4]
def s32x3:=t16 s32d3
def s32d4:=mD WD WP 24 33 [0xf4c01234bc0d1354b4b1f0412a0123cf4]
def s32x4:=t16 s32d4
def s32d5:=mD WD WP 16 22 [0xbc012354dbb10d1ab401b3]
def s32x5:=t16 s32d5
def s32d6:=mD WD WP 6 6 [74580]
set_option maxHeartbeats 0 in
theorem s32L:Lw true s32R s32T 7:=by
  have z:∀ s∈s32Z,SP true s32R s32T s:=zS 20 s32B s8B s8L (zS 2 s32B s4B s4L (zS 1 s32B s8B s8L (zS 16 s32B s8B s8L (zN))))
  have tp:TP true s32R s32T s32t:=mTP2 z
  have c:=mDC2 s32B tp 4 131071 15 17 131072 (oL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) [64,128,512,2048,8192,16384,32768,131072,524288,4194304,8388608,33554432,134217728,536870912,2147483648] [1,2,4,8,16,32,256,1024,4096,65536,262144,1048576,2097152,16777216,67108864,268435456,1073741824] s32C1 s32K1
  have l3:=lSF2 s32d3 0 [] (dH s32P 0 0 []) c (LN0 true s32T 2)
  have n3:3=s32d3.length:=by decide +kernel
  have l4:=lSF2 s32d4 3 s32x3 (dH s32P 6 6 [5583924]) c l3 n3
  have n4:5=s32d4.length:=by decide +kernel
  have l5:=lSF2 s32d5 5 s32x4 (dH s32P 16 16 [0x533010040026074]) c l4 n4
  have n5:4=s32d5.length:=by decide +kernel
  have l6:=lSF2 s32d6 4 s32x5 (dH s32P 29 33 [0x1e15002e2300214001e40012060e22008]) c l5 n5
  exact lSr2 s32B l6

def s33T:=0xeefaffa0eefaffa0
def s33R:=[0,1,2,3,4]
def s33E:=[(0,4,5),(1,24,26),(2,1,5),(3,0,8),(4,1,17)]
theorem s33B:bOK s33T s33R s33E=true:=by decide +kernel
def s33Z:=[(858993459,7,[0,2,3,4],false)]
def s33C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s33t:Tb:=(s33C.map (mC true s33Z),[],[[]],[5,7,8,9,10,11,12,13,14,15,17,19,20,21,22,23,25,26,27,29,30,31],[0,1,2,3,4,6,16,18,24,28])
def s33C1:=t16 s33t.cuts
def s33K1:=t16 (s33t.kws.map mK)
def s33P:=[[0]]
def s33d7:=mD WD WP 6 6 [74580]
set_option maxHeartbeats 0 in
theorem s33L:Lw true s33R s33T 8:=by
  have z:∀ s∈s33Z,SP true s33R s33T s:=zS 0 s33B s18B s18L (zN)
  have tp:TP true s33R s33T s33t:=mTP2 z
  have c:=mDC2 s33B tp 1 1023 22 10 1024 (oL [0x4010040100401,0x4010040100401,0x4010040100401,1074791425]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) [32,128,256,512,1024,2048,4096,8192,16384,32768,131072,524288,1048576,2097152,4194304,8388608,33554432,67108864,134217728,536870912,1073741824,2147483648] [1,2,4,8,16,64,65536,262144,16777216,268435456] s33C1 s33K1
  have l7:=lSF2 s33d7 0 [] (dH s33P 2 5 [61409]) c (LN0 true s33T 6)
  exact lSr2 s33B l7

def s34T:=0x9a9a9a9a9a9a9a9a
def s34R:=[0,1,2]
def s34E:=[(0,0,1),(1,4,6),(2,0,4)]
theorem s34B:bOK s34T s34R s34E=true:=by decide +kernel
def s34Z:List SD:=[]
def s34C:List (Nat×List (Nat×Nat×Nat)):=[]
def s34t:Tb:=(s34C.map (mC true s34Z),[],[[]],[1,3,4,7],[0,2,5,6])
def s34C1:=t16 s34t.cuts
def s34K1:=t16 (s34t.kws.map mK)
def s34P:=[[0,1,2,3,4]]
def s34d1:=mD WD WP 3 4 [47876]
def s34x1:=t16 s34d1
def s34d2:=mD WD WP 19 24 [0xd12401cc4bb014bb024bb04]
def s34x2:=t16 s34d2
def s34d3:=mD WD WP 4 4 [292]
set_option maxHeartbeats 0 in
theorem s34L:Lw true s34R s34T 4:=by
  have z:∀ s∈s34Z,SP true s34R s34T s:=zN
  have tp:TP true s34R s34T s34t:=mTP2 z
  have c:=mDC2 s34B tp 0 15 4 4 16 4369 65535 [2,8,16,128] [1,4,32,64] s34C1 s34K1
  have l1:=lSF2 s34d1 0 [] (dH s34P 0 0 []) c (LN0 true s34T 0)
  have n1:1=s34d1.length:=by decide +kernel
  have l2:=lSF2 s34d2 1 s34x1 (dH s34P 2 2 [0]) c l1 n1
  have n2:5=s34d2.length:=by decide +kernel
  have l3:=lSF2 s34d3 5 s34x2 (dH s34P 5 5 [4660]) c l2 n2
  exact lSr2 s34B l3

def s35T:=0x9af89af89af89af8
def s35R:=[0,1,2,3]
def s35E:=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s35B:bOK s35T s35R s35E=true:=by decide +kernel
def s35Z:=[(43690,4,[1,2,3],false),(13107,4,[2,0,3],false),(61680,4,[3,0,1],true),(65280,4,[0,1,2],false)]
def s35C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(0,1,2)]),(2,[(0,1,0)]),(2,[(3,2,0)]),(3,[]),(1,[]),(2,[]),(0,[(3,0,1)]),(3,[(3,1,2)]),(0,[(3,0,2)])]
def s35t:Tb:=(s35C.map (mC true s35Z),[],[[]],[3,4,5,6,7,9,11,12,15],[0,1,2,8,10,13,14])
def s35C1:=t16 s35t.cuts
def s35K1:=t16 (s35t.kws.map mK)
def s35P:=[[0,4,1,2,5,6,10,12,3,14,15,17,23,11,13,21],[8,27,16,18,19,20,22,24,7,25,26,9,28,29]]
def s35d4:=mD WD WP 85 10 [0xf330123401fb4afd1be01a01fd1bfacebb0acef09b301f30af6f01af1fb101fc4af2a01af1501c624fd1c001234fb2b101fb3af7101a0f6cb3f0901c624fc601,151398840024]
def s35x4:=t16 s35d4
def s35d5:=mD WD WP 18 30 [0xce01234bcb1f15b1bbb1f09b101c6a]
def s35x5:=t16 s35d5
def s35d6:=mD WD WP 5 5 [4660]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35L:Lw true s35R s35T 7:=by
  have z:∀ s∈s35Z,SP true s35R s35T s:=zS 1 s35B s5B s5L (zS 0 s35B s6B s6L (zS 4 s35B s11B s11L (zS 8 s35B s34B s34L (zN))))
  have tp:TP true s35R s35T s35t:=mTP2 z
  have c:=mDC2 s35B tp 10 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) [8,16,32,64,128,512,2048,4096,32768] [1,2,4,256,1024,8192,16384] s35C1 s35K1
  have l4:=lSF2 s35d4 0 [] (dH s35P 13 14 [0xe020303232282]) c (LN0 true s35T 3)
  have n4:20=s35d4.length:=by decide +kernel
  have l5:=lSF2 s35d5 20 s35x4 (dH s35P 125 26 [0x20e0633b2711b320e0494a302b76200b011b80030102b972b033ba002003001022b41600bb3322b111bc495bd2323b545b5700be11b133bf224a1c0882121b61,0xb00c10b412c22b11b6113e0113]) c l4 n4
  have n5:6=s35d5.length:=by decide +kernel
  have l6:=lSF2 s35d6 6 s35x5 (dH s35P 24 26 [0x4060b20507010454b34119a115]) c l5 n5
  exact lSr2 s35B l6

def s36T:=0x9ab89ab89ab89ab8
def s36R:=[0,1,2,3]
def s36E:=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s36B:bOK s36T s36R s36E=true:=by decide +kernel
def s36Z:=[(43690,4,[1,2,3],false),(13107,4,[2,0,3],false),(61680,4,[3,1,0],true)]
def s36C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s36t:Tb:=(s36C.map (mC true s36Z),[],[[]],[3,4,5,7,9,11,12,15],[0,1,2,6,8,10,13,14])
def s36C1:=t16 s36t.cuts
def s36K1:=t16 (s36t.kws.map mK)
def s36P:=[[0,1,2]]
def s36d5:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s36L:Lw true s36R s36T 6:=by
  have z:∀ s∈s36Z,SP true s36R s36T s:=zS 1 s36B s5B s5L (zS 0 s36B s6B s6L (zS 4 s36B s12B s12L (zN)))
  have tp:TP true s36R s36T s36t:=mTP2 z
  have c:=mDC2 s36B tp 3 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [8,16,32,128,512,2048,4096,32768] [1,2,4,64,256,1024,8192,16384] s36C1 s36K1
  have l5:=lSF2 s36d5 0 [] (dH s36P 6 9 [3944649441]) c (LN0 true s36T 4)
  exact lSr2 s36B l5

def s37T:=0xaadaeaf0aadaeaf0
def s37R:=[0,1,2,3,4]
def s37E:=[(0,8,9),(1,12,14),(2,0,4),(3,1,9),(4,1,17)]
theorem s37B:bOK s37T s37R s37E=true:=by decide +kernel
def s37Z:=[(4042260480,4,[3,1,0],true),(3435973836,5,[0,2,3,4],false),(3425946675,7,[0,1,2,4],false),(572662306,4,[3,2,4],false),(3342387,4,[2,0,4],false),(4042322160,6,[4,3,1,0],true),(13107,3,[0,2,3],false),(808464432,4,[4,3,0],true),(16711680,4,[1,0,2],false),(11141290,4,[1,2,4],false),(858980352,4,[0,3,2],false),(858993459,6,[0,3,2,4],false)]
def s37C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(3,[(1,1,0)]),(4,[]),(4,[(0,1,2)]),(5,[(1,3,1),(0,4,0)]),(3,[(2,1,0)]),(6,[]),(7,[(0,2,0)]),(8,[(3,0,1)]),(9,[(3,0,2)]),(8,[]),(5,[(1,3,1)]),(9,[(3,0,1)]),(8,[(3,0,2)]),(9,[]),(10,[]),(5,[(0,1,3)]),(5,[(2,3,1)]),(7,[]),(5,[(2,1,3)]),(5,[(1,3,1),(3,2,4)]),(8,[(0,0,2)]),(7,[(3,1,0)]),(10,[(2,2,1)]),(5,[]),(11,[])]
def s37t:Tb:=(s37C.map (mC true s37Z),[],[[]],[4,5,6,7,9,11,13,14,15,17,19,20,22,23,25,27,29,31],[0,1,2,3,8,10,12,16,18,21,24,26,28,30])
def s37C1:=t16 s37t.cuts
def s37K1:=t16 (s37t.kws.map mK)
def s37P:=[[0,3,5,1,9,17,13,6,11,2,12,21,27,18,10,8],[15,14,28,20,32,16,34,19,7,31,38,44,54,29,30,33],[39,42,47,48,49,65,4,35,36,37,46,50,55,56,57,59],[61,66,69,71,72,78,79,80,81,40,41,43,45,22,51,52],[53,58,60,62,64,67,68,70,73,74,77,82,83,84,85,89],[104,63,75,76,26,86,87,88,90,91,92,93,94,95,97,107],[23,24,25,96,98,99,100,101,102,103,105,106,108,109,110,111],[112,113,114]]
def s37d4:=mD WD WP 33 60 [0xf77bb0354f77bb03f4e4bb0fd11d354f00b4f04d18fd1c10238b40d1f4f8]
def s37x4:=t16 s37d4
def s37d5:=mD WD WP 322 44 [0xfd11e012354fd11e01f97234cef0412354f20012f1e6f8bbc0236012f1ed260fd1c223f1e6f8b0b3b90128f20f041236f3ebc0180123fd1c36bc0fd1c4236012,0x3fd1c56f8cf2a0236bbf2a08f8cb1bbfd11f0234bb023f4e54bb023f4e4f890c82354fd1c60f72af7701af770123f4e401fd11d2354fd120bb0af00b40d16f00,0xb4f04128bbf3edb0360123fd1c76fd1c801236bbf3e018bbf3e08b4f3e01afd121db0280d123f4f6bb0b3012f4fd260fd1c923f4f6fd1210b3b4012801fd1ca2,0x3601c823f4f4b4db0d13540fd1cb128f04dbb3db0fd1cc1234fd1cdf7602354f20b40d18b4f04b3f60b4b3b40d13cf6cbbb036b40f8e2af04b1fd1cef040afd1,0xcf01ab4023fd1226fd1d001236fd123cb0afd123cb08]
def s37x5:=t16 s37d5
def s37d6_0:=mD WD WP 312 96 [0x1f03235401f97a01f97234f9601a01ddc82354b4ce018ce01c88b9ce018bc01f308f33bc018bc0123f1e7b1f20bc01236f20b3fd124bcb1fd124b3f4cbcb1f4,0xcb3bcdbb1bc0123d27d4bc01237b9b10f3faf2a0b3f2a0180123f944fd11f01234bbf1502354b4f150126bb023d76f89023601f72b301c823d760123f4e70123,0xf4e4fd1d101234fd120012354f000d1af00bb01af00bb08f00d401af00b40127f0001c8236f6b018bbcd0af3edb01af3eb3db0123f4f6b1db0d1236bbdb01abb,0xdb08db0123d26b4db01237db01c8234f29db018db0123540fd1d2a0fd1d3b3f7601b3bbf340ab40d18b90d12ab9bb01a]
def s37d6_1:=mD WD WP 89 26 [0xbb02ba354b9bb02801c823d26fd1d401237b4d4b1f20b4b3b4f04b3b1b401f5baf0cb4018f60b1f60b3b40123cf6b1b901c8234fd1d5012354cbb1cb018fd125,0x12afd125b3fd1d6b1fd1d70b3]
def s37d6:=(s37d6_0++s37d6_1)
def s37x6:=t16 s37d6
def s37d7:=mD WD WP 116 29 [0x1dd2354ce01abcb19b1f15b10123d76f0001236cdb1dbb101235f014f31012354f34b10d1abb01b3bb0a0123d2801235f3d4d401235401c6ab401a01c8af290,0x1a012ba801235f324c0012354b9b1]
def s37x7:=t16 s37d7
def s37d8:=mD WD WP 6 6 [74580]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37L:Lw true s37R s37T 9:=by
  have z:∀ s∈s37Z,SP true s37R s37T s:=zS 20 s37B s2B s2L (zS 2 s37B s4B s4L (zE 1 3 s37B s35B s35L (zS 1 s37B s5B s5L (zS 0 s37B s6B s6L (zS 4 s37B s14B s14L (zS 0 s37B s8B s8L (zS 4 s37B s12B s12L (zS 16 s37B s1B s1L (zS 1 s37B s1B s1L (zS 16 s37B s34B s34L (zS 0 s37B s36B s36L (zN))))))))))))
  have tp:TP true s37R s37T s37t:=mTP2 z
  have c:=mDC2 s37B tp 29 16383 18 14 16384 (oL [72061992352890881,4503874522055680,281492157628480,0x400100040010004]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) [16,32,64,128,512,2048,8192,16384,32768,131072,524288,1048576,4194304,8388608,33554432,134217728,536870912,2147483648] [1,2,4,8,256,1024,4096,65536,262144,2097152,16777216,67108864,268435456,1073741824] s37C1 s37K1
  have l4:=lSF2 s37d4 0 [] (dH s37P 1 1 [0]) c (LN0 true s37T 3)
  have n4:6=s37d4.length:=by decide +kernel
  have l5:=lSF2 s37d5 6 s37x4 (dH s37P 124 31 [0x390193cb90e0930122112e20c21171bdc31e0c2c3be0be002e100b4b91b900391141e00b3201c4bb13b3017973198a00bb6130bb27001e0b6b5220b90ba20e02,0x121b50e1221b53231212e0b5b52ba22]) c l4 n4
  have n5:61=s37d5.length:=by decide +kernel
  have l6_0:=lSF2 s37d6_0 61 s37x5 (dH s37P 1165 77 [0x130101e0010303313e2113e025524004550101e2030313e2400c22542334b3b2475743e11e93e213e54b34c375477b3570ef00313e10e11e10e33e1130e11340,0x34031131be310b423001313113310421311b3131cb5b921c4cbcb550101b6b6bb59cc9393cd3b6b610105b95ce40042bcab4b95bf59339aab9b64004b4b4b8b,0x800c504001331402de4240e1df140e2143e04110e12c6424040e140e040e240c531bb223323b23b231044848ce2040e2113310e1254210e010e04050052113f0,0x33122100140045b45b42e3bcc02e168865b4b452e1f012e268862e56b48b42ed0e12e10e92e10ef0048482e148482e55a5a2e6cf2e53b32b03232112b5220e0,0x2bcc011220e02bacf1221bab52bcf022112e052e00e0220e02b4b4662e1bc881131313b31b0121e1b6010b511c7c8010013e613e51e92552c988f2528280101e,0x5313d031b6110b6504004b654c9401040710101e3c713131e140f0304bd6bd060476741e871eac81e57bd574bdf04bd75740ed1e10e11e10e31e10e148933940,0xf05464477a44c177467721e2b800b811400421e1b522b82d13b3b33133113b3b3322b800b511c100b5112112b5b83ab233110e0122a00a0051e0d222b4b42b8,0xd12b86640044001101331e0200240041e5f0222883b331e300f0212100ba1e02ba101040d340e11331402f06d420e1c50e0f070d50f0800442a6011f16410675,0x70601017aaf09cad669f0a9393f0b3776d7f0c0d40d864474745110701001e10e12f09421011710e0110100d900703b3340413310f071103b33b3100b30e4d30,0xd52cac1210baba0e0100b5031d622332711704f0dd441f0e040f08d726d960e410e14d840e016610e2700f1710010e070e166880e060013310e1264210710e01,0x10e0703e10e181a10e73e1030ed3e11e9313e98558488448840e11e03f183311025520e2110e150e053b31b0313110e41b51210b5110e1b5f0fb4b4da2e132,0xe0db00dc2e5d12d900b42e400220e12411f2612210e32004202e00020020e03b343133104220]) c l5 n5
  have l6_1:=lSF2 s37d6_1 61 s37x5 (dH s37P 406 9 [0x203b32b0323221b51b50e32dd0e020e123b3b33c111ba0e320200f270b50020e0312030e03e10e126420e133710e1303b2b2331040f19f19221ab65bff0f1bf5,0xf10202205d2dabf51f113e0f12112b400522100140045bebcb4b45e0f0e5bcbc23922092b332208004db411f13933940e040e540dcf1a20260e041f1b140e013,0x431413040e1420ec440460e120e040e0420e220e213310e126620e1b2b200880e151152113f1c33120e6500a502020020dd2020e525aa52e1f142002240042e5,0x4500642e20022020e0220013310e116410e2a075b270e176670e2a050070e2707b2b270e176670e250e37e1070ee70e11e10e11e10e71e10ed3e10e33e10e230,60442681581]) c l5 n5
  have l6:=(LNa l6_0 l6_1)
  have n6:86=s37d6.length:=by decide +kernel
  have l7:=lSF2 s37d7 86 s37x6 (dH s37P 1385 86 [0x313e3131e93e113e513313e2c230303e093e053e1c3be30330b9332552c4b2b2b025253313e3030313e013e093e0030313e2131e9313e213e5132b0bb2ccb2b2,0xb02b22cd0e011ce3bf31e252c5dedfc652f00c00e1f01cf1e1010e0115151c70011b100b0b11c815100c950b10e2500d00e01e03131e1b11e051e02110e11f03,0x1e30e0101e2001e0001b11e2001a05e00e2a00522511223923121b72e10b12022f04f051e02e10c120226d11e15151e02e01166181612212d212121212e2d326,0x8862e11e721edf061e29191319131d41e12b6521f07101e00d566b6151262611f08f1610110f09112e019a353195c6a050a51e05caa060a51e15151221e12516,0x11d6b81f0af0b1212161d725e0f0c2d866b826261e33131e20101d91121e0010161eb2161e6f0d1e52e168862e10e0114343114c00e1f0ef1742f18f0f4ca621,0xe4c7001661516010e01e0da00dbdc1dd1611001460f1000f1100f1204500541e10e11e1010e310e41e10e210e230ef306020e260e2f130e13f1a0e11b70e860e,0x20e01e10e181610e210e41618010ec60e41e13f1b131e0b7110e11f1c1e051e0211f131e2001161e30e01011001f141e2001a050e24050451e1b100121d61da,0x1b0b7b11212100b220b1b1f1d0e2200f1e3e013e0b00e03313e0b03e09330e13b03b03e2b0b000121f0a1db00133b0b70e0303b03e0b03e0b00e13320b00e2,0x200f1f3b03b0b0b7b13b03b0300b0b100b1d2f06f0bf0ddc00f14b10b10e2f2000f213e22c81b012121323e21dd161323e393e8232e132303e00f2266b03932e,0x13230303e0b23e10e121610e2f280e210e33e163030e330ef4090e260e03e013e0b20e0330e13b23e0b23e093313e2b2c900121d7140013b2003e063e30e0302,0xf230e220042e412521500a2e152600a2123212322002b12e2002e0b10e0220e126002e00e320e12f29c65151f2af2b29f2c3f2d3292e00e0f2ef150e1f2ff30,0x25bb2b1050552d355f0c2f1000522b1f1d002b0b12e200f23220e1200606020e164c4cc40c00e210e16d5d860f110e210e230e34f22460e520e0f150ef30f240,0xe010e0f310e030e010e360e020e0b2e10e186680f120e786680e560ea62e1500a2e0125212e145006422002f20212329212b7232e2002e0002b12f322f330020,0x20e5226020e02e05b220e126620e250f340f350e210f360e32e1020e29090e230f370ef3020e360e410e050e030e010e720e02e10e12e1050e72e10ef10204ca,0x814186294343294f150e1860e02e15cd2d000526624060452f1e00f1ff212e3002420600f240060220e020]) c l6 n6
  have n7:26=s37d7.length:=by decide +kernel
  have l8:=lSF2 s37d8 26 s37x7 (dH s37P 42 87 [0xb7c2c3b7beb1b1b9c4bbcccdcebfc5deb7dfb1b1c6f00b7c099b7f01b7cfc7b1c8b1c9b1d0b1f03f04f05c1]) c l7 n7
  exact lSr2 s37B l8

def s38T:=0x8ac88ac88ac88ac8
def s38R:=[0,1,2,3]
def s38E:=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s38B:bOK s38T s38R s38E=true:=by decide +kernel
def s38Z:List SD:=[]
def s38C:List (Nat×List (Nat×Nat×Nat)):=[]
def s38t:Tb:=(s38C.map (mC true s38Z),[],[[]],[3,6,7,9,11,15],[0,1,2,4,5,8,10,12,13,14])
def s38C1:=t16 s38t.cuts
def s38K1:=t16 (s38t.kws.map mK)
def s38P:List (List Nat):=[]
def s38d4:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s38L:Lw true s38R s38T 5:=by
  have z:∀ s∈s38Z,SP true s38R s38T s:=zN
  have tp:TP true s38R s38T s38t:=mTP2 z
  have c:=mDC2 s38B tp 0 1023 6 10 1024 0x4010040100401 0xfffffffffffffff [8,64,128,512,2048,32768] [1,2,4,16,32,256,1024,4096,8192,16384] s38C1 s38K1
  have l4:=lSF2 s38d4 0 [] (dH s38P 0 0 []) c (LN0 true s38T 3)
  exact lSr2 s38B l4

def s39T:=0x8abfc8e88abfc8e8
def s39R:=[0,1,2,3,4]
def s39E:=[(0,2,3),(1,1,3),(2,1,5),(3,5,13),(4,0,16)]
theorem s39B:bOK s39T s39R s39E=true:=by decide +kernel
def s39Z:=[(16711935,7,[0,4,1,2],false),(1145324612,4,[2,3,4],false),(1347440720,4,[1,3,4],false),(255,4,[0,1,2],false),(4294901760,5,[3,2,1,0],true),(252645135,4,[0,4,1,3],false),(4042260480,3,[3,1,0],true),(572662306,3,[4,2,3],false),(4278255360,5,[0,1,2,4],false),(858993459,5,[4,0,2,3],false),(4042322160,6,[1,0,4,3],false),(3425946675,7,[0,2,4,1],false)]
def s39C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,0,2),(0,4,3)]),(1,[]),(2,[]),(0,[(0,0,2),(3,4,3)]),(0,[(0,0,2),(1,4,1)]),(0,[(0,0,2),(3,4,1)]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(0,[(1,0,1)]),(1,[(3,1,2)]),(8,[]),(9,[]),(10,[]),(11,[]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,0,3)]),(0,[(3,0,3)]),(0,[(0,2,3)]),(0,[(3,2,3)]),(0,[(1,2,1)]),(0,[(2,2,1)]),(0,[(2,3,1)]),(0,[])]
def s39t:Tb:=(s39C.map (mC true s39Z),[],[[]],[3,5,6,7,11,14,15,16,17,18,19,20,21,23,25,27,31],[0,1,2,4,8,9,10,12,13,22,24,26,28,29,30])
def s39C1:=t16 s39t.cuts
def s39K1:=t16 (s39t.kws.map mK)
def s39P:=[[1,2,6,0,7,10,8,9,14,13,11,15,3,20,28,29],[4,5,12,16,19,21,22,23,24,30,31,18,34,35,36,37],[44,45,27,17,32,33,38,39,40,41,42,43,46,47,25,48],[49,50,26,51,52,53]]
def s39d4:=mD WD WP 6 12 [0xfd1d801f0354]
def s39x4:=t16 s39d4
def s39d5:=mD WD WP 19 35 [0x1f0335fd1d94fd1da01f0335401fd1db28]
def s39x5:=t16 s39d5
def s39d6:=mD WD WP 132 76 [0xf68013540123fd11c4fd1dc0123401f03235401f03801ddc82af2901dd8f0801c88f29f080180123f144f4c0123401f922354fd1dd0126f760123801f84a0d12,0x35f3d4f4dbb0235401f5daf5e01a01fd1dea0fd1df1a01fd1e0a0fd1e11a012fd11980f93128]
def s39x6:=t16 s39d6
def s39d7:=mD WD WP 72 106 [0xf1801235401ddace01af08b1bcb19b1dbb101235f014f31012354f34b10d1b3bb0b30b8b301235f3d4f4d012354d4b101c8af2901a]
def s39x7:=t16 s39d7
def s39d8:=mD WD WP 6 6 [74580]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39L:Lw true s39R s39T 9:=by
  have z:∀ s∈s39Z,SP true s39R s39T s:=zS 0 s39B s7B s7L (zS 2 s39B s2B s2L (zS 4 s39B s2B s2L (zS 0 s39B s3B s3L (zS 16 s39B s15B s15L (zS 0 s39B s28B s28L (zS 20 s39B s0B s0L (zS 1 s39B s0B s0L (zS 8 s39B s38B s38L (zS 0 s39B s15B s15L (zS 4 s39B s20B s20L (zE 1 3 s39B s18B s18L (zN))))))))))))
  have tp:TP true s39R s39T s39t:=mTP2 z
  have c:=mDC2 s39B tp 29 32767 17 15 32768 (oL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) [8,32,64,128,2048,16384,32768,65536,131072,262144,524288,1048576,2097152,8388608,33554432,134217728,2147483648] [1,2,4,16,256,512,1024,4096,8192,4194304,16777216,67108864,268435456,536870912,1073741824] s39C1 s39K1
  have l4:=lSF2 s39d4 0 [] (dH s39P 0 0 []) c (LN0 true s39T 3)
  have n4:1=s39d4.length:=by decide +kernel
  have l5:=lSF2 s39d5 1 s39x4 (dH s39P 5 6 [3883024]) c l4 n4
  have n5:3=s39d5.length:=by decide +kernel
  have l6:=lSF2 s39d6 3 s39x5 (dH s39P 410 101 [0xe51e50ef20b1e10ee10e91e5b5e10e51e1b6e10ef201e10ef203e124423e161610030e43e10e53e10e13e16b46be3e120706150400bf6120705040050efa01e,0x54e30e51e12e10ef201e10101e0607061413763110e01e141a5225b7b75977924425e1b77752442577b7244224420110600521322301e10011611221e00e260e,0x10501130e3330e1359324420e5882280017070e011770e07020e2202030e1611632230e25604004223223011056652e30eb3763144176440400704003006116,0x35930e4706762020674437631001440e9322321120e02e2151e02125070101011322310011451e05141500510013593011011]) c l5 n5
  have n6:25=s39d6.length:=by decide +kernel
  have l7:=lSF2 s39d7 25 s39x6 (dH s39P 798 93 [0xe71b00e11b403009b80e13a0e14be0e12bf0ef2010e91e5b1c8b1c80eb30030e830030e3c9ca0e11b000330e0933020e040031c03c11c213c03c00e610e0103,0x90e030e040e020ef2010e91e5b9e10e480e010e030e0903020e040eff0b21b21c31c41b2e10ea103090e030e14cb0e12cc0e310ef801e5bae11e180e1110e01,0x31e0913121e04110e31100101010101100100505050501e5bbe10eb10e0103020e030020eb20ed1e52e10e21010502002002e2501020502004004800440021a1,0x2114114cd1144112e234a44234a4ce0ee10e0103090e030040ef0020e91e52e34220e128221e12cf232e230e5101020200220025010202020020021212112112,0xe1005d00068010010e01001050505051e00e063889b869883a62846482001e000505050c558061616161bce10ea803090e030e040e020ef8010e5c6061616161,0xbde1002d100220e250502020202e042e01212d2232e230e050502020e02e0002e90ef90c50e720e427d3224420d40e212e1030e0309040e04d544002e04e0141,0x4d623449b844243a0e57050502040258070c62050220e1227d722442e20eb10e0d803020e030020efe02ea1c11c3102d910221e22121212e10282061162e7423,0x2e231e02121e02e0112e1104da44104e0040482e134944231e1c21c41e2c712141261162c7c7224422161221e12e2]) c l6 n6
  have n7:18=s39d7.length:=by decide +kernel
  have l8:=lSF2 s39d8 18 s39x7 (dH s39P 40 72 [0xb4bebfc9cab0b0c1ab3b3ac2c3c4cbccb0b0cdab3b8acecfd0c5ab0b3ac6b0d1b0ab3ab3]) c l7 n7
  exact lSr2 s39B l8

def s40T:=0xaac8eeccaac8eecc
def s40R:=[0,1,2,3,4]
def s40E:=[(0,8,9),(1,0,2),(2,18,22),(3,1,9),(4,2,18)]
theorem s40B:bOK s40T s40R s40E=true:=by decide +kernel
def s40Z:=[(4042260480,3,[0,1,3],false),(252645135,4,[0,1,3,4],false)]
def s40C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s40t:Tb:=(s40C.map (mC true s40Z),[],[[]],[2,3,6,7,9,10,11,13,14,15,19,22,23,25,27,29,31],[0,1,4,5,8,12,16,17,18,20,21,24,26,28,30])
def s40C1:=t16 s40t.cuts
def s40K1:=t16 (s40t.kws.map mK)
def s40P:=[[0,1,2,3]]
def s40d4:=mD WD WP 9 13 [0xf34012340b8b3]
def s40x4:=t16 s40d4
def s40d5:=mD WD WP 6 6 [74580]
set_option maxHeartbeats 0 in
theorem s40L:Lw true s40R s40T 6:=by
  have z:∀ s∈s40Z,SP true s40R s40T s:=zS 20 s40B s8B s8L (zS 0 s40B s28B s28L (zN))
  have tp:TP true s40R s40T s40t:=mTP2 z
  have c:=mDC2 s40B tp 2 32767 17 15 32768 (oL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) [4,8,64,128,512,1024,2048,8192,16384,32768,524288,4194304,8388608,33554432,134217728,536870912,2147483648] [1,2,16,32,256,4096,65536,131072,262144,1048576,2097152,16777216,67108864,268435456,1073741824] s40C1 s40K1
  have l4:=lSF2 s40d4 0 [] (dH s40P 0 0 []) c (LN0 true s40T 3)
  have n4:2=s40d4.length:=by decide +kernel
  have l5:=lSF2 s40d5 2 s40x4 (dH s40P 12 12 [1108373143808]) c l4 n4
  exact lSr2 s40B l5

def rT:=0xffafffb033b0b0b0
def rR:=[0,1,2,3,4,5]
def rE:=[(0,6,7),(1,4,6),(2,0,4),(3,16,24),(4,8,24),(5,8,40)]
theorem rB:bOK rT rR rE=true:=by decide +kernel
def rZ:=[(2852170240,3,[2,4,1],false),(0x33003300000000,4,[0,2,4],false),(0x55005500000000,4,[4,1,2],false),(0x5050000050500000,3,[1,5,3],true),(72340172838076673,4,[3,4,5],false),(2863267840,3,[2,3,1],false),(0x8888888888888888,5,[5,2,3,4],false),(0x1111111111111111,7,[3,2,4,5],false),(0xf0f00000f0f00000,5,[1,3,0,5],true),(0xf0f0f0f0f0f0f0f0,7,[1,4,3,0,5],true),(0x5555555555555555,9,[5,3,4,2,1],false),(0xffff0000ffff0000,8,[5,0,2,3,1],false),(0xc3c3c3c3c3c3c3c3,9,[5,0,3,4,1],false),(0xc0c00000c0c00000,3,[5,0,3],false),(0x202020202020202,4,[3,4,5],false),(0xcc000000cc0000,3,[0,5,2],false),(0xcc00cc00000000,3,[0,4,2],false),(0xf0f0f0f00f0f0f0f,7,[2,3,0,4,1],false),(0x33000000330000,4,[0,2,5],false),(0x5555000055550000,6,[5,3,2,1],false),(0xaaaaaaaaaaaaaaaa,7,[5,2,3,4,1],false),(0xcccccccccccccccc,7,[5,0,2,3,4],false),(0xcccccccc33333333,8,[3,0,4,2,1],false),(0xcc33cc33cc33cc33,9,[5,0,2,1,4],false),(0xaa55aa55aa55aa55,9,[0,5,4,1,2],false),(0xf00ff00ff00ff00f,6,[5,2,0,4,1],false)]
def rC:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(3,0,1)]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[(0,0,2),(1,1,4)]),(8,[(1,2,1)]),(9,[(1,2,4),(0,1,5)]),(10,[(1,1,0),(0,2,5)]),(10,[(1,1,0),(0,2,5),(2,3,6)]),(11,[(3,1,2),(1,3,0),(2,2,6)]),(12,[(3,1,4),(1,2,0),(0,3,6)]),(10,[(1,1,0),(0,2,5),(3,3,6)]),(7,[(0,2,3),(3,1,4)]),(13,[]),(9,[(0,1,4),(2,0,5)]),(1,[]),(9,[(0,2,4),(3,5,1)]),(10,[(2,3,1),(3,5,2),(0,6,0)]),(10,[(2,3,1),(3,5,2),(0,6,0),(1,4,7)]),(11,[(2,2,3),(3,5,0),(1,4,6)]),(11,[(2,2,3)]),(10,[(2,3,1),(3,5,2),(0,2,0),(1,4,7)]),(11,[(1,4,0),(2,2,3)]),(10,[(2,3,1),(1,5,0),(0,2,0),(1,4,7)]),(10,[(2,3,1),(3,5,0),(0,2,0),(1,4,7)]),(10,[(0,3,0),(3,5,2),(0,2,0),(1,4,7)]),(14,[]),(8,[]),(15,[]),(10,[(0,1,2),(1,3,5),(3,4,6),(2,3,5)]),(10,[(0,1,2),(0,1,0),(0,2,0),(1,4,7)]),(10,[(0,1,2),(0,2,0),(1,4,6),(1,5,6)]),(10,[(0,1,0),(2,3,5),(0,2,0),(1,4,7)]),(10,[(0,1,0),(3,5,2),(0,2,0),(1,4,7)]),(10,[(0,1,0),(3,5,2),(0,6,0),(1,7,4)]),(16,[]),(1,[(3,0,2)]),(17,[(2,0,3)]),(10,[(1,1,0),(0,2,5),(3,1,6),(1,7,4)]),(10,[(0,2,0),(1,4,5),(0,1,5),(2,3,7)]),(10,[(0,2,0),(1,4,5),(0,1,5),(3,7,6)]),(10,[(0,1,0),(1,3,5)]),(10,[(1,3,1),(3,4,5)]),(7,[(1,1,0),(0,4,2)]),(11,[(3,1,2),(1,5,3)]),(7,[(3,1,2),(1,4,0)]),(7,[(3,1,2),(3,4,3)]),(7,[(3,1,2),(3,0,2)]),(7,[(3,1,2),(0,2,3)]),(10,[(3,3,0),(1,5,4)]),(10,[(3,4,2),(1,5,1)]),(11,[(3,1,2),(2,4,3)]),(11,[(3,1,2),(2,4,0)]),(10,[(3,4,2),(3,5,0)]),(18,[(3,0,1)]),(7,[(3,1,3)]),(19,[(2,2,1)]),(9,[(2,2,4)]),(9,[(3,2,4)]),(20,[(0,2,3)]),(10,[(0,1,2),(1,3,5)]),(12,[(3,1,4),(0,2,3),(1,5,6)]),(20,[(0,2,3),(1,1,5)]),(11,[(3,1,2),(2,2,3)]),(10,[(0,1,0),(3,5,2)]),(11,[(3,1,2),(1,3,0)]),(12,[(3,1,4),(0,2,0),(1,5,6)]),(9,[(0,2,4),(1,3,5)]),(9,[(0,2,4),(2,0,5)]),(9,[(0,2,4)]),(12,[(3,1,4),(0,2,0),(3,6,3)]),(9,[(1,2,4)]),(7,[(0,2,3)]),(11,[(3,1,2),(1,4,0)]),(7,[(0,2,3),(1,1,4)]),(11,[(3,1,2),(2,2,0)]),(21,[(0,4,0)]),(10,[(3,4,2),(1,5,1),(0,6,0)]),(21,[(2,2,3),(3,5,4)]),(18,[]),(10,[(3,4,2),(1,1,0),(0,2,6)]),(21,[(2,2,3),(3,5,0)]),(21,[(2,2,3)]),(10,[(3,4,0),(1,5,1),(0,6,2)]),(10,[(0,3,1),(0,2,0),(1,4,6)]),(7,[(1,1,0)]),(11,[(0,2,0),(1,5,3)]),(11,[(1,3,0),(2,2,5)]),(10,[(2,3,1),(3,5,2),(3,1,2)]),(11,[(2,2,3),(3,5,0)]),(10,[(2,3,1),(3,5,2),(3,6,0)]),(11,[(2,2,3),(0,5,0)]),(10,[(2,3,1),(3,5,2),(0,2,0)]),(10,[(2,3,1),(3,5,0),(1,4,6)]),(10,[(2,3,1),(3,5,0),(3,6,2)]),(10,[(2,3,1),(3,5,0),(0,2,0)]),(10,[(2,3,1),(0,2,0),(1,5,6)]),(10,[(2,3,1),(0,2,0),(1,4,6)]),(11,[(2,2,3),(1,3,0)]),(10,[(2,3,1),(0,2,0),(1,1,6)]),(10,[(0,3,2),(0,1,0),(3,6,2)]),(10,[(1,1,0),(0,2,5),(0,3,6)]),(11,[(1,3,0),(0,2,5)]),(10,[(0,3,2),(1,1,0),(0,2,6)]),(10,[(3,3,2),(0,1,0),(1,5,6)]),(10,[(0,3,0),(1,5,1),(0,6,2)]),(10,[(0,3,0),(1,5,1),(3,6,2)]),(10,[(0,3,0),(3,5,2),(1,6,1)]),(21,[(0,2,0),(3,5,4)]),(10,[(0,3,0),(3,5,2),(3,1,2)]),(10,[(0,3,0),(3,5,2),(0,2,0)]),(11,[(1,3,0)]),(10,[(0,3,0),(0,2,0),(1,4,6)]),(21,[(0,2,0)]),(11,[(2,2,0),(1,4,0)]),(10,[(2,3,0),(0,2,0),(1,4,6)]),(10,[(3,1,0),(2,5,3)]),(22,[(3,0,4)]),(10,[(3,3,0),(1,5,1),(0,6,2)]),(10,[(0,1,2),(1,3,5),(3,4,6)]),(11,[(2,2,3),(3,1,5)]),(10,[(0,1,2),(0,2,0),(1,4,6)]),(10,[(3,1,2),(0,5,0),(1,6,4)]),(10,[(3,1,2),(0,5,0),(3,6,4)]),(10,[(3,1,2),(0,5,0),(1,6,1)]),(10,[(0,1,0),(3,5,2),(0,6,3)]),(10,[(0,1,0),(0,2,0),(1,4,6)]),(23,[(0,4,0),(2,2,5)]),(24,[(0,2,1),(1,0,5)]),(10,[(0,1,0),(0,2,0),(1,1,6)]),(10,[(1,1,0),(0,2,0),(1,4,6)]),(11,[(1,3,0),(1,4,0)]),(10,[(1,1,0),(0,2,5),(1,4,6)]),(12,[(1,2,0),(0,3,5)]),(10,[(1,1,0),(0,2,5),(3,4,6)]),(10,[(1,1,0),(0,2,5),(1,3,6)]),(10,[(2,1,0),(0,2,0),(1,4,6)]),(10,[(3,1,0),(0,5,2),(1,6,4)]),(10,[(3,1,0),(0,2,0),(1,4,6)]),(10,[(0,2,0),(1,4,5),(0,3,5)]),(10,[(0,2,0),(1,4,5),(2,3,5)]),(10,[(0,2,0),(1,4,5),(0,1,5)]),(10,[(0,2,0),(1,4,5),(1,1,5)]),(23,[(0,4,0),(1,3,5)]),(10,[(0,2,0),(1,4,5),(2,1,5)]),(10,[(0,2,0),(1,4,5),(3,1,5)]),(10,[(0,2,0),(1,4,5),(3,5,2)]),(11,[(2,4,0),(1,2,0)]),(10,[(0,2,0),(2,4,5),(1,1,5)]),(10,[(0,2,0),(2,4,5),(3,1,5)]),(24,[(0,2,1),(1,4,5)]),(7,[(0,2,3),(3,1,4),(1,5,0)]),(10,[(0,2,0),(3,1,5),(1,6,4)]),(20,[]),(24,[(1,0,4)]),(23,[(3,1,2)]),(7,[(3,1,2)]),(11,[(3,1,2)]),(7,[]),(9,[]),(12,[(3,1,4),(0,2,3)]),(10,[(3,1,2)]),(12,[(3,1,4),(3,2,3)]),(12,[(3,1,4),(0,2,0)]),(10,[(3,0,1)]),(10,[(2,0,1)]),(12,[(3,1,4),(1,2,0)]),(10,[(0,1,0)]),(10,[(1,1,0)]),(12,[(3,1,4),(2,2,0)]),(12,[(3,1,4),(3,2,0)]),(12,[(3,1,4),(0,3,0)]),(23,[(3,1,2),(0,4,0)]),(12,[(3,1,4),(2,3,0)]),(10,[(1,4,1),(0,5,2)]),(10,[(1,4,1),(0,5,0)]),(21,[]),(11,[(0,2,0)]),(11,[(2,2,0)]),(10,[(3,4,2),(1,1,0)]),(10,[(3,4,2),(3,1,0)]),(12,[(0,1,4)]),(11,[(1,4,0),(3,1,5)]),(23,[(1,2,3)]),(12,[(3,2,3)]),(12,[(0,3,0)]),(11,[(1,4,0)]),(10,[(3,4,0),(1,5,1)]),(10,[(3,4,0),(3,5,2)]),(10,[(3,4,0),(3,1,2)]),(10,[(0,3,1),(3,5,2)]),(10,[(0,1,0),(2,3,5)]),(10,[(0,3,0),(1,5,1)]),(10,[(1,3,1),(0,5,2)]),(10,[(2,3,1),(3,5,2)]),(10,[(2,3,1),(3,5,0)]),(11,[(2,2,3),(1,5,0)]),(25,[]),(10,[(2,3,1),(3,1,2)]),(23,[(2,2,3)]),(10,[(2,3,1),(0,2,0)]),(24,[(0,2,1)]),(10,[(0,3,2),(0,1,0)]),(23,[(0,2,4)]),(11,[(3,3,0)]),(10,[(0,3,2),(1,1,0)]),(10,[(0,3,2),(2,1,0)]),(10,[(0,3,2),(3,1,0)]),(23,[(3,2,4),(1,5,3)]),(23,[(3,2,4),(3,5,0)]),(24,[(3,4,2)]),(23,[(3,2,4)]),(10,[(0,3,0),(3,5,2)]),(23,[(0,2,0),(3,5,4)]),(17,[]),(10,[(0,3,0),(3,1,2)]),(23,[(0,2,0)]),(10,[(0,3,0),(0,2,0)]),(10,[(2,3,0),(3,5,2)]),(7,[(3,1,3),(3,4,2)]),(24,[(3,4,1)]),(23,[(3,2,0)]),(7,[(3,1,3),(0,2,3)]),(11,[(1,2,3)]),(10,[(0,1,2),(2,3,5)]),(10,[(3,1,2),(0,5,3)]),(10,[(3,1,2),(0,5,0)]),(12,[(3,2,3),(0,5,0)]),(10,[(3,1,2),(3,5,0)]),(10,[(3,1,2),(0,1,0)]),(10,[(3,1,2),(3,1,0)]),(12,[(3,2,3),(3,2,0)]),(10,[(0,1,0),(1,4,5)]),(10,[(0,1,0),(1,5,2)]),(12,[(0,2,0),(3,5,3)]),(23,[(0,4,0)]),(10,[(0,1,0),(0,2,0)]),(10,[(2,1,0),(3,5,2)]),(10,[(2,1,0),(0,2,0)]),(10,[(0,2,0),(1,4,5)]),(11,[(2,4,0)]),(10,[(0,2,0),(0,3,5)]),(10,[(0,2,0),(1,3,5)]),(10,[(0,2,0),(2,3,5)]),(10,[(0,2,0),(1,1,5)]),(12,[(0,3,0),(1,2,5)]),(10,[(0,2,0),(3,1,5)]),(12,[(3,1,4)]),(23,[]),(12,[]),(11,[]),(11,[(3,4,0)]),(10,[(0,3,1)]),(10,[(3,1,3)]),(10,[(1,3,1)]),(24,[]),(10,[(3,3,1)]),(10,[(0,3,2)]),(10,[(3,3,2)]),(10,[(0,3,0)]),(10,[(3,0,3)]),(10,[(1,3,0)]),(10,[(3,3,0)]),(10,[(0,1,2)]),(12,[(0,2,3)]),(12,[(0,2,0)]),(12,[(1,2,0)]),(12,[(2,2,0)]),(12,[(3,2,0)]),(10,[(0,2,0)]),(10,[(2,2,0)]),(12,[(2,3,0)]),(10,[])]
def rt:Tb:=(rC.map (mC true rZ),[],[[]],[4,5,7,12,13,15,20,21,23,24,25,28,29,36,37,39,40,41,42,43,44,45,46,47,48,49,50,51,53,55,56,57,58,59,60,61,62,63],[0,1,2,3,6,8,9,10,11,14,16,17,18,19,22,26,27,30,31,32,33,34,35,38,52,54])
def rC1:=t16 rt.cuts
def rK1:=t16 (rt.kws.map mK)
def rP:=[[0,2,1,4,3,18,6,30,5,82,16,23,162,29,31,9],[75,58,10,156,15,179,38,161,68,57,114,253,74,72,207,19],[160,61,79,25,60,180,181,45,159,164,52,67,158,7,8,189],[44,17,53,88,294,62,89,105,47,49,292,313,48,55,63,276],[289,291,11,296,13,22,308,335,354,104,501,168,170,280,284,288],[290,293,297,298,304,310,316,322,336,359,376,437,117,167,171,279],[282,283,287,300,302,305,312,314,327,328,337,338,349,350,352,353],[355,357,358,374,377,77,399,404,405,411,420,447,457,472,503,507],[515,516,529,530,531,194,272,277,281,295,301,303,306,307,315,331],[332,334,70,339,340,342,345,346,347,348,351,362,368,373,378,379],[380,382,383,384,407,408,412,423,446,456,458,459,469,470,481,484],[493,505,511,517,528,554,614,157,198,275,278,309,311,318,319,46],[299,329,330,333,341,71,343,344,356,361,363,369,370,371,386,387],[388,391,392,393,394,396,400,402,403,406,410,416,422,428,430,431],[432,433,434,435,440,443,444,461,463,466,468,487,490,492,500,508],[510,527,537,541,542,546,556,557,558,562,506,195,251,317,320,285],[286,321,326,360,367,372,375,385,389,390,85]]
def rd4:=mD WD WP 6 12 [0xf1b2b6f0db54]
def rx4:=t16 rd4
def rd5:=mD WD WP 267 58 [0x913f78d8b04fd1e2913f786cbf1b9356cbf1b3f0d8b9f1b23f0d6f1b2b6f0d56b7f1b2af1b23f0db5612b6f0db54913b2d8b04c7913b2691b63b2d84c791b63b,0x2491b6b2d8b04c791b6b26be913b2d84bec7913b24b791b2d8b04c7b791b26fd1e39238c7913fd1266c79fd127136fd1e4123b269fd1e51ac9f791356c9f7935,0xbd6c7f0613b26c7013f25b24fd1e6012354013dcb2d84c7013dcb24c7f3613b2b04c701f378012f618c7f1c138f2ccbf62356f2ccbf1ba02bab6bdd94012fd1e,0x7b2b04c7f7a138fd12801356fd1e8123b26fd12801ac7f98b3c701f408]
def rx5:=t16 rd5
def rd6_0:=mD WD WP 373 53 [0xc191f1223b0491f1223b27123f5057f7b92ba38caf7b9289123fd1e979fd1ea12369123f78569123f787912fd1eb56fd1ec9128912fd1ed8fd1ee91289f3f123,0xb26fd1ef912379fd0e22ba3569123fd1f069123fd1f16d49123b27b9f9912357f99123b569123f9a69123fd12969c6235bd791235f9b791c625d57b4123f0d57,0xc191c823791c823b279123f2d571d023f0d69123fd0e56f0e9235bd7f1b92ba357cb913f0d6f1b2baacb12acb1ab9123f0d6fd1f223f0d56f1b1b1f1bb312b6a,0xb712a123fd1f3a123f0db57f2c13f3856123fd1f48c1912369123b26fd1f512356912bab6b54cab9912b6423f50f075b04f1723f508c21b1c21a123f50f056c1,0x123f506f0f13de56f0f123f056f0fc1123693f07de56c2923f078]
def rd6_1:=mD WD WP 417 106 [0xc293f075b04923f07f056c1923f076f1793de56f17923f056f17c19236c1913de6c29123f056c2c191237c2913f057c2c19136f9cc19128f51912354912b63b2,0x4f519125b04912b6b2691f10238f7c91f10237be9123b24b7912b2b04c79135b0c34913b25d8b04c7913b257913b2d8b0c34c7913b269123b2fd126b049fd127,0x123b279123b2f9d7f9e9123b2791f11a913b2d87c79123b26c7918f79123b556c99135bd7f7923b58935bdd97c99235bd6c99af26935d96123fd1f656123fd1f,0x78c1f191236f19123b256f19123b27012f7da0123fd1f857012fd1f93b27fd1fa0128fd12ad401237d40123f5270123fd1fb57fd1fc012360123cff3970123dc,0xf3954fd1fd01235b040123fd12b5f2140123fd1fe5b04fd1ff01236f020123f397d60123f9a70235bdf9b70c625bdd57fd20001256]
def rd6_2:=mD WD WP 432 8 [0xc1f06123b04f06123b256f06123b27cbf160356c2b1c1f160236f16023b256f16023b270235fd20160123f2d560123f53b270123f25b2540123f25b24fd12c01,0x235b04c7013c5b270123f2d6fd12c01236023fd20257023cff7e8f9f0123cf7123fa05b0f7f4fa1123fa05b040123cfb27023cffd203570123fa25f7f4fd2040,0x12cf5b040123cfb5f7f4fa1fa3012354023cfbdb040235bdf634c203f7e5b040123dcb2540123dcb24023dc5bd40123b2fd205b040123f52b27b4013b2d87c7b,0x4013b270235fd0eebd7f5101c825701c82b6b2701f11236fd12d01ab701c82601c83b2d87c701c83b27fd20612357c1f361236f36123b26012f378123f61fd20,0x756012f615b0c34f9c0123f61b04f51d601257d6012b6b27012f803601f112f8037b7d6012b27c7d60136f020123f2d7013f2df3857c7013f2d6fd12e01236f0,538065703]
def rd6_3:=mD WD WP 397 119 [0xf02023bdb04fd12e0123b2601d03b2d87c701d03b2701fd12f2357fd2080235bd70fd20923f4157fd20a1236fd20bb1c1f1c1236f1c123b256f1c123b27cb0f1,0xd356c2b1c10f1d2360f1d23b2560f1d23b27123f52fd20c56cb013f52601f5423b27123fd130fd20d5701fd12f23b27c7df018f623f5ff3857cbf62038f2ccb1,0x3f388f2ccb13f0d6cb03fa4fd1316cb0380123b2d86c70123b27f27b102bab6b5bd4012bab6b5d94c9012bab6b54012b6b5b2402ba3bdd9b04023b2bd70123b2,0xd96c90123b27c9012bad570f2ef2823570fd1322fd133801f2825d57f553f07de57f0fc223f078f0fc2af17f553de8c1f551236f0fc213de56c1f5513de703de,0x5bd6f0fc2123f056f0fc2c11237c20235bd7c20125d57f0fc213f057f0fc2c1136c20135fd20e6c2035bd7c2015d56c1023bd6c9c101236c1012d57]
def rd6_4:=mD WD WP 378 90 [0xc1fd20f123b04c10f2eac101f28a01f112b63b24012b63b2d84c7012b63b24f27b1da012b6701f112b6b2b04012b6b2d87c7012b6b27f27b10123fd2105702b6,0x35bdd94fa50123b2b0401f103b2d87c701f103b270f10235bd7f7a123b257f7a123b2701fd134b3c7f6401357c7f64013b27be01f1123b24be0123b2d84bec70,0x123b24bef27b3b701f112b2b04b7012b2d87c7b7012b27b7f27b3fd135123b25701f1135d87fd136123b257fd1370b3c7f270136f98123b26012f4080f2e238f,0xd135123b27c701f11a01f113b2d87fd136123b27fd1370b3c7f2701af98128012f40801f652380f2ea01f28b3be0235bdd94fd138123b55b04f020123bd7fa60,0x12357fd13823b55bd7c9fa7238c90b3fa6b1fa602357ca023bdd96c90fd13935bd7c9fd13a0a02f4080fd13b2a]
def rd6_5:=mD WD WP 134 87 [0xfd21123b5bdb0403fd13c56f3a023af3a0afd212023560f65235bd60f28b3f2602f4057fd21301238fd13d018f3a0135d96c101236fd21401235701f6535d97,0x12fd215357c9fd13d018c901f406c90f2e238f3a0125d57f3a018fd21601256fd13e0123b26f2f01f28257]
def rd6:=((rd6_0++(rd6_1++rd6_2))++(rd6_3++(rd6_4++rd6_5)))
def rx6:=t16 rd6
def rd7_0:=mD WD WP 401 13 [0x91f122ba35b04b991f122691f122b6691f12235b0c34be91f12235b04b7b191f1223b57ca91f12237123f2b5b0fa849fd21723f2b5b04f7b9b3f7b9236912ba3,0xf2b8912b66b791289123fd2186fd219912369123fd21a691235b0fd21b4fd21c91235b04fd21db1ca9123f2b69fd21e12379fd21fb39fd220b391235b0fd2214,0xfd22291235b049fd223b39f6a12b66b79f6a1269123fd2246fd225912369fd226b391235b0fd2274fd22891235b049fd229b3b99f3f12379f3f1235b0c34be9f,0x3f1235b049f3f123b5bff661235b0fa84912fd22a35b04fd22b91289123fd22c69f66fd0e22369b3fd22d9f66b39123fd22e6fd22f91236fd230b19f6612ba89,0x123fd13f79123fd1406fd141912369123fd142691235b0fd143491fd144235b04d491235b0c34b7d491235b04f99ab991235b0f214f5691235b049123b55b0f2,361817695673092]
def rd7_1:=mD WD WP 386 29 [0x9123fa95b049fd1451236f759b391235b0fd1464fd14791235b0491c623b569123cf791235b0f6349123dc5b04b4912ba36cab4912691c82b6691c8235b0c34b,0xe91c8235b04b7b19123f577f8191236f02b191d02ba89123faa7912fd148369123f416f0eb991236f0e9123b57912ba3f0d7912812baa12af2c12ba3891ba3f3,0x86cb912ba36cb918cb918b9912ba36912f4235791235b0fd1494fd14a91235b04fd14bb1912bab66b7912ba6912ba3b579fd23112357da9b391235b0fd14c4fa,0xb91235b049123fd14d6b9912b66b9b79126cab9912379123f505712b6a12af0f12b63892b63f076f1792b63691b63de6c2912b636c2918c2918be912b68912b6,0x3f057c1912b637c1912357c191237]
def rd7_2:=mD WD WP 434 105 [0xb7912b6354912b635c34912b65b07912b63b554ca912b6379fd2321235b0491f10235b0c34be91235bfb79125b079123b289123b25b049123b2b0c349123b2b0,0x4f7c9123b0c349fd2331235b049123fac6beb7912354beb79125b04be9123b554beca912379fd2341235b04912fd14e891235fd23579123b55bd79b39238f269,0x23b556913b55d97c99123b557c9918c9913691235d56f2f912357ca9123b579fd236123579123fd14f6912fd15036f1912ba8b9f19128f1912b68f191235b0c3,0x4bef191235b04b7b1f19123b56caf1912360123fd23760123fd2386012f7d35b0c34b7012f7d35b040123fd2397fd23a012360123fd23b6da012cc36b9b7012c,0xc7c1012cc3bf012cc3b257012cc3b2bffd23c0123b557012cc35d5bf012f37d25bff02012380123fd23d7d40123f256d40123cfbf]
def rd7_3:=mD WD WP 411 98 [0xd40123dc5b04d40123f577f02d40123bfd40123fd1517d40123fad57d40123b2bff82123c557d6f821236dfb1b9b1f82123b56f56012c560123fd23e60123cf5,0xb0f2140123dc5bf0123fd23f5b04b40123f396f5601c82370123f375b0f214012fae36012fd24035b04f56d60128d60123f39bff0201235b0f21401d023f395b,0x4fd24101237b9f56012601235fd242701c823fa957d601a0123f9a7f220123cf6f220123dc54fd24301235b04c2018fd244012360123fd12956fd24501360c6,0x23b55bd60c62360123b55f9b70123601c62b55d5701c626f0612ba357b9f06128f0612b68f061235b0c34bef061235b04b7b1f06123b56caf061236f1602ba8b,0x9f16028f1602b68f160235b0c34bef160235b04b7b1f16023b56caf160236cb013c56b90123f537c2013c557fd24601236]
def rd7_4:=mD WD WP 460 35 [0xc10123c5b0401f103c5570123f535b0c340123f255bf0123f575b040123c5b260123c5b2bf0123fd24757b70123f536b70123f25540123fd2485b040123f53b5,0x70123f25fd24957fd12a012370123f25b554ca0123f2570123fd24a5b04fd1520123b554023c55bdb04c9013c557fd24b0123601fd0f83c560123fd24c60123f,0xd24d60123cf5b0f6340123cfdc5b04b4013cf5b0f3b4123cffa05b040123cffd1226fd24e0123cf7b90123cfbf0123cf5b0c34b70123cf5b040123fa260123fa,0x270123cf5b0f7f4fa10123cf5b04fa3b1fa3012370123cfb570123fd24f570123dc60123b55f6340123fd2505b040123fd15360123fd1537b4023f7e56f9fb40,0x1236cab40123dc54123dcfd2515b040123dcf7e60b3fd252023dc6c201a0123dc5c34b70123dc54f9f01235b040123dcb554ca0123dc7b4013fd2535b04b4c10,0x1237b40123b257b40123b2bf01235fd2547]
def rd7_5:=mD WD WP 411 113 [0xb40235bdb04b40125d57f2fb401257b4fd15401236b1012fd25580123fd25660123b55fd0ee701236f0b023b55bd7f0b02360123fd257570123fd25860123fd2,0x596c101c823701c82b65b0c3401f11236fd12d01ab701c82601c823b2701c823b2b04beb701c8257f3612b637f361235b0c34bef361235b04b7b1fd25a0123f3,0x76012f375b0c34be012f375b040123fd12b6fd25b01236012faefd25c80123fd25d70123f616c2d60136c1d601237d6012b65b0c34012f8036012f8035b04b7d,0x60125b0c34d60123b27d60123b2b04fd25e012357beb7d60126f020123f57701d023f2d7fd25f0123f577012b66b701280123f2d80123f2d7fd15501236f81f0,0x2b1fd260b1fd261b10123fd2627fd155f0201236b9f020123bff0201235b0c34bef0201235b04f020123b5bf01d023fd0e55701ac101d0237]
def rd7_6:=mD WD WP 396 94 [0xfd26301235b0401d023b2601d023b2bf012fd2643570d0235bd7b9faf12357faf123b56fd26501236b9fd1560126023b55bdb0f3b40238b9012faa5b04fd1570,0x12360123f415fd2667fd2670123f415bf0123f415fd158bf01236fd1570123f4157f0e023b55bdbff0e0236f1c12ba357b9f1c128f1c12b68f1c1235b0c34bef,0x1c1235b04b7b1f1c123b56caf1c12360f1d2ba8b90f1d280f1d2b680f1d235b0c34be0f1d235b04b7b10f1d23b56ca0f1d236fd2680123fad6012b66b7012801,0x23f5280123f527fd26901236b901f5423701f54235b0c34be01f54235b0401f5423b5bf0123fd13057cbdf0136c2b1c1df01237df0123b257df0123b2bfdf023,0x5bd7c9df01357123f5ff3861b3cb13f5f8fd15912ba38f620b3cb013f386fd1591baaf620b3f2ccb12ba360123fa47]
def rd7_7:=mD WD WP 381 68 [0xf2ccb1ba35b04f2ccb18cb013fa48f3a0136c1012360123b2601fd26a356012bab6b5402ba3b5bdb04012ba3b5d97c9012ba3b5bf0123b5b2bf012bab5d57b9f,0xd26b12357b90fd26cafd26d01ab90f2eab901f28ada01f2e8da0ada0fd132ada012fd1338da01f2826da0125d5bfb901fd26e2357b90123b2bfcab9012b64b90,0x1f10235b0423f43f077f1723f438123f43de81b3c213f438123f43f056c1123f436023f07de560b3c2023f078c20a023f07f056c1023f076f17023de56f170af,0x17c2038f17023f056f17c10236f5512b6356c2013de6c10123de7f551b63de57013def057c1013de6013deb556f0fc212b636c20123f05bfc2c1012370123fd1,0x5a57c20123b56f0fc21b637c2013f057c2c10136f0fc21356c2013fd15a8c2013b56]
def rd7_8:=mD WD WP 423 107 [0xc10123b5b04f9cc101237fd26fb1dab1f51012354012b63b24f510125b04012b6b55c34012b6b25b04012b6b2702b635bd6c9012b6357012b65d5bf02b63b55b,0xd4012b63b55d94c9012b63b554012b6b55d54fa501235b0c3401f1023b25b0401f1023b2bff7c01f10237fa501235701f1023b56f7a1235b0c3401fd134b3f64,0x123b25b04f640123b2bfbe0123b24b7012b25b04b7012b270235bdb0c34c9012356c7b10123b25f9db04f9e0123b25bf01f11a0123b25d8bfc70123b25bff27,0xb1dab101f1123b2b0c340123b2d87c70123b27f27b10123b2f9db04f9e0123b2701f11a0123b2d87c70123b27f27b10123b2d57da0123b27befd27012357befd,0x2710afd27201ab7012fac6be0235bd7bec9012357be023b55bd4be0123b55d94bec90123b554b7fd2731235b04b70fd274afd27501a]
def rd7_9:=mD WD WP 386 82 [0xb70f2e235b04b701f28ab70125d5bfb70235bd7c9b7012357fa7123b5701f67235bd7c901a01235bdd5bfda01235bdbffa723b560f67238023b55bdd970238c9,0x23b55bd7c90236f83b10fd13923b58fd13a0b302f42360235bdd57f2f0235bd7dab102fd2763b58ca023b57f26023b55d97f260236f26c9023b557f26f83023,0x7f260235d57f26da02357c9fd15b01a01f6735d9bffd277123b557012f4235d9701235d9d5bff2f01235d9bfdab1ca0123b57c9f830135bfc9012f428c901235,0xd5bfc9f2f01235bfc9dab3cac90123b5bf0123fd2785bffd279123b560fd27ab3012f40801fd13b28013fd13c8f3a01238f3a018012f425d5701f6523b557fd2,0x7b01235d5bf01f65afd13e01af2fda0125bf0f2e23b5601f28b3cafd27c1237cafd27d0a0123fd27e6]
def rd7:=(((rd7_0++rd7_1)++(rd7_2++(rd7_3++rd7_4)))++((rd7_5++rd7_6)++(rd7_7++(rd7_8++rd7_9))))
def rx7:=t16 rd7
def rd8_0:=mD WD WP 371 5 [0x91f12235b049123f2b69f6a12369f3fb391235b0fa849f661235b049123d26d49123691235b0f214f2291235b0491c6ab491a91c8a91d0af0e91a912ba8b9912,0x8912b6891235b0c34be91235b04b7b19123b56ca91236f19b3fd27f0b1012f7d8012fd2808fd2810128012ccba8b9012cc6012ccb66012cc35b0c34be012cc35,0xb04b7b1012cc3b57ca012cc370123d2c57b40123d2701c8ad601a01d0adf01a0123fd13f70123fd1406fd141012360123d2b560123fd142701235b0fd143401f,0xd144235b04d40123c56b4d401237d401d08d401235b0f3b4f0ed401235b04dfb1d401235b0c34b7d401235b04f82a0123c55b0f214b40123601c8ad601a01d0a,913434]
def rd8_1:=mD WD WP 385 57 [0xb901235b0f214f5601235b040123b55b0f2140123f395b040123fa960fd1451236f220123c56b4f2201237f2201c88d6f22018f2201d08dff22018b9b1f22012,0x3b57b401c63701fd28228f7501a01fd283a01235b0fd1464fd28401235b04fd147b101c63c5601c623b56f061237f160b3f0e013c58012baab90128012b68012,0x3c55b0c34be0123c55b04b7b10123f5370123f256fd152012360123c5b56ca0123c57f6001237b40123cf6b1fd15c01236b401235b0f634b1fd28501235b04b4,0x123dc6b1b4f0b0136b40135b0f3b4f0eb40135b04b4012ba8b4b90126b4012b66b401235b0c34beb401235b04b4b7b3b40123b57cab401237012fd286601235,0xb0fd2874012fd28835b04f0b0123b560123fd2897fd11a0123601f67a]
def rd8_2:=mD WD WP 387 46 [0x1235b0fd28a4fd28b01235b04fd28cb101c82b6801c8235b0c34be01c8235b04b7b1f36180123f37801f9523601235b0fd28d4012fae35b04d6012b68d60123,0x5b0c34bed601235b04b7b1f0e01d0601d023f57601af8101d0236f81018f0201d0af0201801d035b0f3b401d02ba35b04b901d02601d02b6601d0235b0c34be0,0x1d0235b04b7b101d023b57ca01d0237faf18b901235b0f3b4012fd28e35b04fd15601280123b55b0f3b40123fd1515b040123faa6012fd14836f0e0123f416b1,0xf0eb901236f0e0123b57f1c12370f1db30123fad801fd28f23601f54adf012ba8b9df0126df012b66df01235b0c34bedf01235b04b7b1df0123b57cadf012371,0x2ba3f5f7012ba3f38601a01acb012ba38cb0126cb01ba8]
def rd8_3:=mD WD WP 417 68 [0xcb0135b04b9012ba36012f4235701235b0fd1494fd14a01235b04fd14bb1012bab66b7012ba6012ba3b57f60b9012357fd290b101fd2918dab901adab301235b,0xfd14c4fabb901235b04fabb30123fd14d6b9012b66b901235b0c34b9b701235b04b9b70127cab90123712b63f435702b63f076f1702b636012b63de601a01ac,0x2012b638c20126c201b68c2018be012b68012b63f057c1012b637c1012357c101237b7012b6354012b635c34012b65b07012b63b55b04012b63b554ca012b637,0x1f10235b0c3401f10235b04f6401235b0c34be01235bfb70125b070123b580123b260123b25b040123b2b0c340123b2b04f7c0123b0c34be012fd29235b04be,0x1fd15d26b10123fac6beb7012354beb70125b04be0123b56be0123b554beca01237]
def rd8_4:=mD WD WP 163 116 [0xfd15cb701235b04fd293b101fd2948dab701a012fd14e6b70123b560123b55bdbf0b30238f26023b556fd15b01b301f67a0123b55d9bfc90123b55bfc901237f,0x830123b56012f4280123b55d5bf01236f2f0123b557f2f01237da0123b56ca0123b5bfca012fd295357ca01fd0f826b10123fd14f6012fd15036]
def rd8:=((rd8_0++rd8_1)++(rd8_2++(rd8_3++rd8_4)))
def rx8:=t16 rd8
def rd9:=mD WD WP 133 43 [0x91235b04012cca0123d26d40123601235b0f214f2201235b0401c6a0123c56b401236f0bb101c8ad601a01d0a01235b0f3b4f0e01235b04dfb1012ba8b901280,0x12b6801235b0c34be01235b04b7b10123b56ca01236]
def rx9:=t16 rd9
def rd10:=mD WD WP 7 8 [19094276]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem rL:Lw true rR rT 11:=by
  have z:∀ s∈rZ,SP true rR rT s:=zS 9 rB s0B s0L (zS 32 rB s1B s1L (zS 32 rB s2B s2L (zS 20 rB s0B s0L (zS 0 rB s3B s3L (zS 17 rB s0B s0L (zS 3 rB s4B s4L (zS 0 rB s7B s7L (zS 20 rB s10B s10L (zS 4 rB s17B s17L (zS 0 rB s21B s21L (zS 16 rB s24B s24L (zE 1 2 rB s25B s25L (zS 22 rB s8B s8L (zS 1 rB s3B s3L (zS 18 rB s8B s8L (zS 34 rB s8B s8L (zE 2 5 rB s30B s30L (zS 16 rB s1B s1L (zS 16 rB s20B s20L (zS 1 rB s31B s31L (zS 2 rB s32B s32L (zE 1 5 rB s33B s33L (zE 1 3 rB s37B s37L (zE 0 3 rB s39B s39L (zE 2 3 rB s40B s40L (zN))))))))))))))))))))))))))
  have tp:TP true rR rT rt:=mTP2 z
  have c:=mDC2 rB tp 276 67108863 38 26 67108864 (oL [4503599694479361,17592186306560,68719477760,0x40000010000004,70368745226240,274877911040,72057595111669776,281474980904960,1099511644160,0x400000100000040,0x4000001000000,4398046576640,17179869440,4503599694479361,17592186306560,68719477760,4]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,268435455]) [16,32,128,4096,8192,32768,1048576,2097152,8388608,16777216,33554432,268435456,536870912,68719476736,137438953472,549755813888,1099511627776,2199023255552,4398046511104,8796093022208,17592186044416,35184372088832,70368744177664,0x800000000000,281474976710656,562949953421312,0x4000000000000,0x8000000000000,9007199254740992,0x80000000000000,72057594037927936,0x200000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000] [1,2,4,8,64,256,512,1024,2048,16384,65536,131072,262144,524288,4194304,67108864,134217728,1073741824,2147483648,4294967296,8589934592,17179869184,34359738368,274877906944,4503599627370496,0x40000000000000] rC1 rK1
  have l4:=lSF2 rd4 0 [] (dH rP 0 0 []) c (LN0 true rT 3)
  have n4:1=rd4.length:=by decide +kernel
  have l5:=lSF2 rd5 1 rx4 (dH rP 12 20 [0xf04f04002f040e1210e4]) c l4 n4
  have n5:45=rd5.length:=by decide +kernel
  have l6_0:=lSF2 rd6_0 45 rx5 (dH rP 271 92 [0x10404301440e014301f04f4c0e240401e02e2080200102030140430410e020624343030e1232464f7f21212f7f4f246f12012122112f24242e30e12f122100,0x2e042e1442e3442e2d224d2224e2f12f4df25f2642e0f4d2e012e380f1320e02e0f2521002212f2600210e3f130e1112d300100101b4b70e124221100220e010,0x2f130e5220e120e020e420e110e510e01020e1201010010e020e32001020020010e1120e12010020e12010e01011]) c l5 n5
  have l6_1:=lSF2 rd6_1 45 rx5 (dH rP 174 24 [0x10e112002010120e120120e12010e010110110010e020e120010e31010e3f27f140e120e11010e3f05f150e220e01f06df0e01f16d9f07fd00c34f164f06d9,0xfd00cdf2f4ef08b41b4102f170f18b4f0920f07fd00eb4e0f27f05f06f16f07b4b411b4b4f08f17f14f15dfd96b94f280f28af4fb90e0a0a0e8f4f0d62421002,0x20e0101010e5102010e220e4]) c l5 n5
  have l6_2:=lSF2 rd6_2 45 rx5 (dH rP 146 111 [0x14301b4f290e13e14455300305c40b40e2d6022010e0b4f500e0f29f502a0a00330803fd0140120e0fd015f0af1912b0f19fd01800fd018fd0180c8c8fd01a0,0xfd01a03010e4f2af5100fd01b0e0fd01b0e3120f2a2f5100101010b4f520e1b40b4f0b0e210f8000101f80020e02001f52f0b0020120020]) c l5 n5
  have l6_3:=lSF2 rd6_3 45 rx5 (dH rP 202 40 [0xfd01c0fd01c001202e0421210104310b4f1a0e13e00c40b40050e1d3b201b2170212f1ab3522d3d3d22fd020f81b355445e2112f811212f2bb23233b4102b4f0,0x70102fd02100500b305500f00050e050e72010f000710eb20f00fd0220fd0220e310e070030e01e0010e0120e120e01e001a0a00a1e1b900fd02305010010020,0xe12010e010fd023050b3010e4fd0240b30e110e0]) c l5 n5
  have l6_4:=lSF2 rd6_4 45 rx5 (dH rP 149 124 [0x10b30fd02500f27102b32002f14010e2210e6f05102bb0220f1501f2c0e1f0002004b210b4f530e2b2f53f06102b3df0102f16102bbd92001b26fd027bbf1bf1,0xbb2fd0284b24fd0280fc200fd027bb0e4f82010e1bbbbb4b4b3bbb3bbf82f83fc310b4f830e1b40b4fc30e1bb0fd0290e4630e4300b90b90e2a0a0e4a0a0]) c l5 n5
  have l6_5:=lSF2 rd6_5 45 rx5 (dH rP 40 60 [0xb9a0a0b90fd02a0fd02a0b30b30fd02b00d60e01001010e41010e2100100]) c l5 n5
  have l6:=(LNa (LNa l6_0 (LNa l6_1 l6_2)) (LNa l6_3 (LNa l6_4 l6_5)))
  have n6:343=rd6.length:=by decide +kernel
  have l7_0:=lSF2 rd7_0 343 rx6 (dH rP 1304 27 [0x43243243040343630430434f043004f4c4202002026304304324230e02202002020ebd50020e12040e340e03064040020e14040e240303040e340e04040040e1,0x4040e346406344360036446066046cc0e24040e13004e20430f24040e34f120402f2443802010e130080e63030e380e180e230e130e02010080e280e2f844e00,0x44dd0424e124264e074432442020e0880e0220e466002304040e040e240440e12010e0d50e56200407101040e54080e0801002030020640040e140f4d004070e,0x320202020e130e02020e110020e320e166002302040e04040e020100400820082f1288242dd112e3472243220e0220e0220e410e040204040e220e9d50100260,0x23004700430e147004f250e010e5200230040e330e1f260f13004070e120202020e02020e110e610e020202020e22020e410e130030020e63030e220e220e21,0x20e1f010f010e380200610040080e03020e34202e2423220e02233022011422008220e240400660023004700430e0fc40e0fc50400112402042e132240022f27,0x202f14802032320e02e042e242420020022110e6de0de0e060204010e22030e080e2330060030e270fd0320fd0320080e324008f0542020e120080fd0330fd0,0x330e33030080e06060e13030e620e330202020e010e0d50e522004073030e247008f150e120e520202020e02020e210020e110e442004074030e520e64040e23,0x304040e24040e0406404646cf0e24040e134436006644606303004e20430f06040e3480023060e040e22040e24040e0402010e520060410040e0400df040e620,0x202020e02020e310e02020e04202462442420020e022084e40e140f0620f1602436d20402e54322020e3220e110e220620020e1430e54080e020e120202020e2,0x2020e1120e120d70e462006300400fd03603020e2281102042682e002e032242e0020f0223220220e2fd0380e06206004030e22030e2820600bed9a020220266,0x42611244326424e22232b642362e24262e24324e13224242f4e2e1f0822462020be0f4ebe0e320202020e02020e210e020220e1f0862a3f028811040466a626e,0x28068863434aa20202e1022022]) c l6 n6
  have l7_1:=lSF2 rd7_1 343 rx6 (dH rP 1587 113 [0x10e2220020030040e1f17040e34028a2e242320020e0220220e2440233204432002e00220113322332e11102042e3003232002e0020f18224220e220202020e,0x22020e010e020200f8520f282073f4f23304fd03bfd03b0334002323e02473e0437332020e3220e110e3200220c93020220e520220e110e210030e1306203030,0x203030e030e54080e084f2907300820732843a30430434f503004f19420200202010e320033030020e3f2a040e620202020e02020e310020e14402332244320,0x20e022033003e10e1f5100f520273010e3202002202002c630020e02020e211042cc023232e40e0323220302e042be02202be22110404332323220483e04383,0x320202e10220220be200be734f0b27312da22f804f1a210024da21e024da2e04e1da224243426464e071e022020e088440e0220e02e2f81242f03f2b2f002e01,0x12e0da32ddf2c2e242e442fd0402e2f5342f1bfc2242dd2e24f292434f031e024e1f51224242da24dd2ddf2c2f822e0f834e1fc3224ddfc6224dd11da2dd2e2d,0x32f1c3232e00e022008202200242f03fd0412f1c2112e272e073272e242e4141f2b3272e0117272f1a2f003232e5be2e272e33e11e02233223323e2223233223,0x323e22232e23232e272be2e1fd0422270230e2102f2c002e00e310e0fd14300300206203004073030e18d0001102042e33224002e370202bd020b72b720e0220,0x24fc722032e34722332200221100220e420202020e22020e01020e021182f822e9722002e242e180f2d20220204221182f832e100220e0102fc60e122002020b,0x70020e6f2d0e440e04040204010e24020e9660023004700330e020e010e610e22200220e87020220e520204030e0b7b70e010e210e46200430e82008d00e180e,0x320e210e6470e380f2e0070e220e240e210e120d00e32020e5100f2e0e04020110e44040e242004071010e34040e220f8620f870040d5f540f550e010e23004f,0x88008f560e120e32242fd04520020420242be02202002034d51e004e10220e22020e34040e22200100d50e020620300f570f0c3030e28f1d008f2f0020e32010,0xe0f860060e1a0f30f580f590e123008f89008f5a0020e32206010e0f870030e1f8a0f8b3030e28f8c008f5b0020e320e0d500f0c0e11020f3020f8b0e1c23004,0x7008f5c0020e320141f543f5830c20f5df5e0010c2070e0f550030e120f592030e28f31008f320020e3203e01e00233220023e10220030200300303030e12002,0x232302202020e3220e2320e110e82010e0f8800f1d0e120f8920f8c00407f5d0f310e18d00020e328072002010e0f5600f2f0e120f5a20f5b00c40f5cf5e0f32,0xe74402862344320020e0220110808282bef5088c420200220088028be2f5f8c48200202200f04021e00e52c42fd0492002022020020220e2]) c l6 n6
  have l7_2:=lSF2 rd7_2 343 rx6 (dH rP 1292 121 [0x30e02010e920010e9f3320e0be0f340e010ebf0d0280f350e210ef0070e040e48f2d0e02e1020e0112282e5472e0008f2e0e02010e120401040e24040e4400,0xf8df360e130100be0f370e33010080f1e0e1c1fc88400bdbe1104040bd0f0526262bd2d934f8e73f6034f19b4bdb420202020be8be80e02200220010e12002f8,0xffd16cf8d00b40e3f1ebd0700f370f4c021e00e2fd16d0fd16e0e12b42f0920022fc92f6102202002f90b4f91f92fcab4022020200f34f3500f370f1e0220bd0,0xb7010e12002f360040e82010040e123006604020e24040e510e46200430e720e5f330e220100f0d0020e310e44010e8202720220420200200110e210e2202020,0x20e22020e1110402e343220020e0220e0220e040e040e242004071010e3420e3f620b50af3820b50e4fcb0a0f1ff390f630e780b530080e066b50e2860860660,0x660e1f8500aa88a6e10af0b0fd04c0806060e2686808800660b5060b90e4d60f643030e720080e770a0f1ff3a0f640e780730040e04f393070e07070e4f380f6,0x33030e780080e13e0103e2003e2033003030e2330330e13003e20330fd04e080e3880010e52006f4f030040bd0e5b70b70020e270e520202020e02020e310020,0x20e420320010e72e1114844224234466244212002440e0220e310e3200220020020e22020e37011040282e3432e00e0228d002202008220021042f650232e342,0x73232e00e02200420220e460204030e020e210e240e210e0fd17d0030e1206203004073030e247008f660020e32010e1200230040e3f670f68004070e3202020,0x20e02020e110e220e220202020e02020e010020e310e460620300430e720040e14202e24232002002e01002202403310b261310232324713142020e3220e030e,0x160010030620100201010e54080e083004fcc4020230e2200310020e1f93040e210012332244120020e0220330e1131010113303c723e02204343320202e1022,0x2263040310410b38c48c4c41c41010c4f66252c45c42e000202201f673434fccb4bdb4e01b41010b4f682b42b4f09b42e0002f94b4f95b402205e104c731010,0x3004b44a020e0a0e14aa00300a0e0200200fd0500e3606201005043050e280e2110020e080be60aafcd00b033be33003e002003e1b23e02fd05123b03]) c l6 n6
  have l7_3:=lSF2 rd7_3 343 rx6 (dH rP 1457 116 [0xbe600163633600be3e02028320083e00e13e34e1223112e1a5ae1242401600befcea1001bb5f09b4b492002531102205212bb09bb5fd053d95bb2bb25e20e01,0x10060e112050060610e020aa0e1a080e3a1e0a0626628820023302203e08380e010e0300660025020e28080e211010010e66600250a030e020e210e210e210e4,0x60620500a30e720010e310e1110e260620aa00a0e21a1e0010a6aa002a360e0aa00112e2020a44a0220613b262c82f9622f97f98b00013b211001b233002fd05,0x4233830021310031f99100131010330023fcf60e03122112e0020f9644fd18b02200a0f96af981f99073c801020202f010e2af9a2fd18d020de0e0b9aa1a1010,0xa62620142420023213022002020120ae066ae0223112322afd033ae33a3a82b9228388f3b800a0b9af3b0e36600204030e020e110e410e0600a0020e010e110e,0x10e22006103004010e11010020e2b00e130040102400b3f9b4fd056f1710102626223434b3f9b2020e0880e0220e12020e0120e010e030e130e0830e220e666,0x2304030e31020010e4110031233220023e102202010e21010e22002232302202020e3220100123323e12002022020101101030e523232002022020020220e2,0x1f1810102626553430b4b42020221122022022100125522002977902202010e21010e22002252502202020e32200fd19150f9c52b90b90fd057f85b3b300aa58,0x8b3566b30550a00afd1915221f28101026260034002e00201e12e10220f9c50022001f4f00191f9d004412e09121042cc0262e342732b22e00e02200420220e4,0x60204030e020e210e040e210e0cc0060e120620b20040730b20e247008f3c0020e32010e1200230040e3f3d0f9e004070e320202020e02020e110e220e220202,0x20e02020e010020e310e260620b20040730b20e720040e14202e24232002002e01002202406b363b3577405645cc0345735f694e00e05500440550e0b3060e2,0x4030e050e2b370e140e2b30d8606005c20e1600cc0e140730f6a050e24700b3fd1990050e35600bbc10e230040e3f9f0f3e00407006030e23040e05040e0c90e,0x3505060e24030e04050e05c60e05050e3c70f6b606070e3430e750040e06bb5640043443500500447700550440131232e044221e5b2b21323e0237f691341e07,0xf0af0a71221040e2410e170770e040e11010e020440e310e1b2102030030f6a0010e09080e410e060023006600110020e29040e210e0b3b30e21]) c l6 n6
  have l7_4:=lSF2 rd7_4 343 rx6 (dH rP 1213 115 [0xc4b3900810e010e1f3c102050050fd19910e020ec20440e32db004fd19e410e140e3fd19f0fa00010e420031010020e3db040e21f3d5f9f43b49db0fd05a0fd1,0x9e0bd0fd19f110e210e1f9e2050050f3e10e020b4fd1a20e5fd1a30f3f0e0fa00e01010e3620e1101200b3b30e64090e21020200220010e310e0110e41070e36,0x62030010130e480070e07740e64010040e210e0a210012862244120020e022078008fcd780e170e240e8b00e040e01410014001812e0004410e360620300430,0xe520ea110e040e32a0e0b50e16a0a0e0a0aa0e1a0a0800afd1a500660e430440e3b20e170e523006603020e22040e270701b2372e14422137722181010262811,0x2e2020e2480220e030e5320300230030e42080e08012200220e21b23fa1313012010b0f6c0012b0b03636b2b238be3b2b2d33e0be3b2be080e03310e0fd1a8fd,0x1a90e26336fd0513230b2373236363300fd0510e130e0310e1fd05b00fd05bb0b00e0b00e21207008fd1aab002020e01220b230fd014fd1ab373fd05c792f6cf,0xa20fd0140e160010060620300401010e170e1800fd1a812b0fd1adfa220fa330b237300fd1a9122fa420e0fd05dfd05e0fa40e360204020e220300fd05d008fd,0x5f00fd05f00fd0510fa500b0b00030e630100fa30e2331010e02323e02414332020e3220e010e160010e13062030100201010e010e54080e0110e050fa60e03,0xe420010e010e36200430e520e313101010102323232334343e120202020e1220022020101101030e11010e2232320022323022020023e102202020e3220e330,0xe060fcf080fa10e130e030f0a30e0120138f6cfd05c0032060620b20b2002030b2010e030e6108080e2863030fd05403210fd0600e1600fd0600e1a030fa70e0,0x30e533080800fd0540083063030e1b20030e1203030e030e58080e081020e010e1b20010e130fa7203010e58080e0110e550030e4fa80fd1b40e110e110e110e,0x110e81010012862312320020e0220fd06188c40e1fd0620e4fd0540f200e330e830e040e01008113001800188188212200440e020e1f0af0a0e08090e250202,0xe3b3b310e010e14070bd0fd1aa1fa873990010e2502020e0fd1b60fd1b70e010e0fd1b410e010fa9fd1b90e010e1fd0630e36200420e3420e2]) c l6 n6
  have l7_5:=lSF2 rd7_5 343 rx6 (dH rP 1101 87 [0xe250e18c800c8fa5060fcf0e0fa60e0f20fd0640fcf0e0a0c8c80e210e0fd0650e170e1fd0660990040eb10e02090010b3b30021210012862112e0002840e02,0x2018220e110e360620300430e320e5171010112626220434772020221122022022fd1ba52217101026261070e0342e00201e12e102200b50fd1baa02b9a060ab,0x9b500a5a88aa66a05a0ae20a0aa70e36062030010130040e280e2110080e0830e4200330300200db0e0db020e270e2200630010e040e0700110e29141c440844,0x81010fd067f502b32b38820020220faafab4f0edc03f6d44f400f0e00f6df40491010fd06af192bb2f09bdbd2002f0e41104b402204fd1c0fd1c149fab9f40fa,0xa10e1600fd1c20e160630b20040730b20e247008fd1c30080e3810e2300630040e3bd0fd1c4004070e330603040e0be040e010e3be0e260304030e04080010e0,0x80e3f01a020e0c100ac19040e3700fd0650fd1c50e2a040090e0c90b3b30e09c20e160010e16062030f9a004010100c20e070e080e4110080e080e260204020e,0x20300c6080e0de0e02c10e2200610040e2db00110e2c2c210fd1c661fd06b1026260481914c28c28202099fd1c7939110f6e3022099383e04341b20b2031123,0x322002330220c413193038831c40fd1c30c4112b3c428820020220c4c401fd1c70f41f6f2004f70dcc1c1101026261404c1c12002fd1cc30dc113022020401fa,0xc01020b400f70fac491b40fd1c40b4112bbb42b4b42b40fd1c50b421b431103f0e0220b4b43b43fd1ce9f6f9fac0e120602040e23020e2c90b3b309f41200101,0x2001fad80102dbfad1320010e0b20e33030e580e110e210e110010e080e213400fd06cf2a1010262631fd1d013fd1d12b4b42020e0880e0220e560204010e0db,0xe1fd06d0e02020e12283383808373082fd06e0e2200620040080e03020e3102fad080310e1fd06f0030e380e0fd0700e12fae008fd1d382020e1220e0301008,0xe0fd0710e0fd06f0faf0e130e422121f52101026261e12e3020e011db40e0220e1880e2100520020e310e0]) c l6 n6
  have l7_6:=lSF2 rd7_6 343 rx6 (dH rP 1441 85 [0xe120602010e2fae040e210e3bd0fae0bd0fd1d3730e1100520020e2bf0f7100f72fd1d710e410e2200610020e3f42040e8fd0730fd0730050e38c8008faf060,0xfd07400a0e560204030e020e210e210e210e460620500430e720010e560204030e020e110e4100a040020e010e110e0b502f21ae1b9ab50b90a600a0a0e05e00,0xa0a8a8ae06b965a0e02030e11020010e110e766002304030e020e110e21b2363212e0631012127110e220063004010e11010020e2b00e1fd1da32201a2b900b9,0x5005588f21b966bbaafd076f0bbbbb0e0aa012202642fd1db02e242732b22e00e02200420220e460204030e020e110e140e110e1600fd0770020620b200407,0x30b20e247008fd1dd0020e3210e2200230040e3fd1de0fd1df004070e320202020e02020e010e320e220202020e0202001020e210e360620b20040730b20e720,0x40e020042e242320020022120022024077405645cf056b365b3345735fd1e04e00e05500440880e460b304030e050e170b30e140e1c20e1600cf00606b30fd0,0x780040730f730e247008fd1e20080e38c10e35bb00630040e3fd1e30f74004070e330603040e05040e0c90e350e260504030e040800c600580e270e3606c70f0,0x200c70430e780040e0400438683443500800447885008504400120010e24070e4470e180e11010e3110e010e080e31710104007710fd1e561fd07910e026267f,0xce2471fd1e6147720772400440880e0220e560201030e070e170040e0410040e270e040e2f42004fb042020e02070e24010040e040e61710fd1e861e0026262e,0x1e12e0020041011740e0220e02213221b21b21e1273fd1e0332321127f0af0a7312010e3b20e01003f7300230e28080e0880e1fd1dd0e01005fd1e20025020e,0x310e210fd1de1fd1e350bd0f420bd0fb0430e0fd1df0e01005f740025020e2bf0fd1e9001001b4fb10010e560e0b50a0e2808006600a300a0a0e0a0e1a30e2b2,0xe48002d3252d35626d3621121e1d31f1c122d3e1122120201e0010d33d388002202e212125d325fd1eb2d3252e2121212121212e11e2f1c1e2221d3e1122112,0x21255221121e131b2e112212e212125252e212121212e11e222112212211042dd0232e3427b22b22e00e022004202200526b36d2b3577465645fd07a6545775f,0xb24e0575e2445e21e1f751f1c12aa22112e074471221e47b22535257fb22121141e173371221e0242f03fd0412f1c2112e272e07b2272e242e3ab3ad2b35224f,0xd07a5fd1eb45fd07a5774457fb2575e2445e211f2bd32f75210e160010e130620300201010e010e340800]) c l6 n6
  have l7_7:=lSF2 rd7_7 343 rx6 (dH rP 2403 90 [0x11fd1ee2f00f752f1c2e4be2e2be2e31e0233223323e2223233223323e22232e23232e2be2be2e1fd07b22be1322321211b2b21e323fd1effd1f023e02121fd0,0x5cf0af0afd05c31e00031233220023e102202010e21010e22002232302202020e322010012852d08c4820020220201011010d00e525252002022020020220e22,0x1011010b70e11010e22b42b720022b72b702202002b7b4b7b40220202001100101022021121e2321121e222123232e23232e21123e1122121212e1122120101,0x1010f2d201e00e01010e225252e102121005fb325021e1201e100f0ffd1f6002112101011f432101001b00101fd07c005bb055fd1f808050f760050e6fb30e02,0xe010fd1f8b4f0f0f44fb4fd1f610e350f7620500b4f440e6f430e020010e010010e1110fb4101010e4b00e460b2040b20e070e110e140e660b304070e070e17,0xe140e736002302030e2402003003030e46050a0b30e050e1b30fd07d0e180e24030e25210e3530a0fd1fd0e0800fd07d0fd07d0e9560fb5030e0200fd07e0e4,0xafb5003010fd1fd3400f770e3f770100100fd07f0e54030e45020b4090e1110020e010e0910e110090e212020012e21212110e25020b30b3091201011010f2e0,0x1010252502121001e1004032002110061266298890220e220202020e220101010e2282602200220252520022001282502202002110031b288b20220e22020e2,0x1010e32202525262620021e00f570f0c100988f5702202020191e2010f573988f5702209120022001252528250220e2202021020900101011010f0c1010e2988,0xf57022009221025522002110031b288b202202002200128250220e22020e21010e32202525200220012825022020021100f1d198890220e22102090010101010,0xe39221028529898200210010220252520022001022020021100f2f10220ea1e0010af301e0010a620022aa200a88a022020202626a88a0220e2201011010fd20,0x1010e2202020202020e22a2a282a0220a88a022002201e00fd2010610020022662988902201e0010f58f5920022552988902201100fd2021200225529889022,0xe220101010e220202020e228250220022011010f890e120101010e220022aa2a88a022020202102090e1282a02200922101001989820022852022011010f5a0,0xe12010e22002255202202020e3220252525251e0010f8af8b1e0010f8ab2200200988f8a022020201911988f8a02209120012002252528250220e211010f4510,0x10e22020210209001001988f8a02200922102323200120022323022011003120023e10220e21010e22020e32202001252520022825022011010f8c0e11010e22,0x29889022021020900100109221028252001252520020220100198982002022011010f5b0e520020220e510e0d50030e120620b200407b20b20e247008f4600,0x20e321e00f780f0c12aa2200200944902201e0010c2b225252020191e1988c202209198c4898c481e0010c4f5c1e0010c4f462525252520020e022020200220e,0x1d500f0c0e11020fd20020f450e1c2b20047008fd2060020e322010e21101071010e22002242a242a022020202102070e14e1022007221010012852200298c48,0x2202010e211010fd2060e12002252502202020e322010e5a0fd2072050010e647001020010e011f54f57fd20130f780fd208fd2091e00fd2080f1d12aa20020,0x2944902201e0010f5df312525200298890220191191988c41e00fd2090f2f12552002002022098981e0010f5ef322525200202203310b261310232304813143,0x8332020330220100430010fd20a30c2301fd20b10100f5500f780f0c020fd2022030e28fd20c008fd20d0020e321100fd20c125522002988902202010e21010e,0x220022825022021020900101009221098891100fd20d125522002022010012852200202202010e620020220e21e0030200300303030e1233220023e102202002,0x232302202020e32203e08383310b2b2131023232020330220100fd20e3010e350fb62030e1f790010e320010e0]) c l6 n6
  have l7_8:=lSF2 rd7_8 343 rx6 (dH rP 1451 73 [0xe010120010e010e350f4720500c4f480e1f490e4c4c410012b3b3288200202208c4c48fd080f5fc491c40fd2140c4112b3c428820020220c488c4e0020e35fd,0x21500250c40fd21600f490e110e010e420201010e2110110201011010f330e1101025252002252520029b3b392020201011010f34001010e2101025250212102,0x2252501e102002fd217fd218fb7fd21a01101101121020fd21b0e120201010110110e2201011010f0d1010e2252528250220faa88f410220022010ed20080f,0x4300181e001011282511fab88f6f110101e000821280f4321210201011010f350010101010e225250212102525022001e10fd21cfb8fb9fd21f0220011011011,0xf432210fd0810e1600b50b300a0fd207fd20a0fb6050e28c8008f47006600b3fd0780080e38050fd22030e0b23fd0823737f4810e0fd0830e3fd20b0f790e08,0xf490e11010e110e2fd0810e0b30e0fd2210e2c80e080e68fb30e0805010fd2214f0f07fd1f6fd0840ed10080f430e02400c1fbadc3bd44f0ebdbdfbac1310101,0xf8d252f09002002f0ebfbdb40220e0fd223fd224221e14dc4dce010101f362a2a0020020220e02210012332044120023302203e1fd22530c130c1310e22002b2,0x40e3fd2260fd22700407003004fd2284fd22614bd43b4bdb4fd2284fd2291b40fd22701e025b42002002b4bfb4f0e02201b400b4f7a221e10e120202020011,0x2020201011010f370e110102525200225252002fd22bfbbfbcfbd20202202021e0810102825f4088fac00220220e320202020202011201011010f1e1010e2252,0x525250220fd22ffd230fd231fbe02200220fd0850bb0e2fd22500a0e3fd0860f760080c8bb006003007037f4470400bdfc83fd229f07fd05a1fd233565bb2150,0x2e01be654fbafd2343f8e1fd2355fd236fd2344fd1c0b431b40bd40b4bd1f603fd237fd1c1fd1cefd2381fd23913fd2284fd237fd23a522b30018f6dfd22fdcf,0xd22bf8f102bbfd223b4fd2304bf00b4fbbbd00bffd16cfd224f7afd231fd05afbc0102f70fbe4fbdfd087fc91bb1010bbfd23b55252bb5bb55fd088b4f09b420,0x205e12202201001bb5f09b4b4fd0882002e005212bb09bb5fd089f615bb2bb25e21010f0ef902bb2f09fd23cf072002b4b40220b4fd23dfd23cb4fd217fd21cf,0xd22bfd22fb4b4fd08ab4f911b41010b4fd23e2b45b42bbb4fd23fb4fa9b4fd23db4e1f72b42020fd218fb8fbbfd230f07b4022010012bbf092fd23cf0e2002b4,0xb40220f07e0f92fcafd1a2fd1b9fd23cb4b4fd240fd1d7fb1fb7fb9fbcfd2311b40fd2410b4112bbb42b4b42b40fd2420b421b4f0e0220b4e2fd240fd21afd21,0xffbdfbe10e4200510fd24300b4010e520e2bf0e010e45fd24400250b40fd2450e0200910e1100fd21b0e520202020e02020e110e226050e25040e05040e0c90e,0x351b206031123322b34431120020e022033003e0b3330e710020e550a0e05080b9060e0fd08b0b3050e35052020e98fd08b0b30fd2460e3505010fd2460e3202,0x2020e0202001020e760504050e040800c6080e21001233204432002e00220131122332e1]) c l6 n6
  have l7_9:=lSF2 rd7_9 343 rx6 (dH rP 1035 81 [0xe26050a050e080800bb0fd08c080e32020e310e010e1100101010eaa050e0808060500fd08d0bb080e3220e4fd2470e6606b90b20880e0ab20e780080e03006,0xb90fd06fb9b966b9243b9f383b23710b90061051002a060b92100fd24a0e4b50afd24b0e980b5b2008e00e6fd08e0fd08e00f210e28faf0fd24dfd24e0e0b50e,0xfd24fd6f21a00af1faab9ab50b90a600ae10e1fd1f8a50a0fd221fd246a8a8afd24fa6b960a50a0e03b900b9005005588f21b966b50a50fd08f00f39f63fd08,0xffd24b00f21f21fd250fd2510e260e0b50a0e0fd2520e0fd253080a300a0a0e4b500ab90afd25030b50b5b908fd254afd251b9fd0900e1600b50b300a0fd255f,0xd2560fd2570e18f470b3fd25800fd0910e0fd0910e2f9c0fd25900a0fd08600fd0920e4fd0860f760080e0b500600c80e550a0e05080b9060e2fd0930e0b3050,0x5050e5a0fd25a0e0805500fd0940fd0940e6b5b90fd092520080680fd0950bb0fd24f0e3200a0b90e03d6f3a2d62f3ad600d6f643d63030d6b200fd096d60e12,0x2053230220f21d60e0b90fd24e0e0b20e030d60e0fd25b0e050800b90052005fd0970e450300d6050e5505002050e2f020e150fd2580e2d6030e0200fd0980e,0x280e0f3af210e070e3807fd25d0e010e4606b20b2004b20e780040e1fd099410af3a4fd25ec4fd2600100fd261410b410024002020010020af3a00fd26201040,0x10fd24ffd2630fd25d00b20e3fd2640e0800fd2620b23fd082373f480120010037fb4f4472002020e1fd260fd26530e03030e23020300306303002002040e210,0xe3606b90b200407b20b20e780040e070e3606b90300470e780040e070e3a0fd252fd09a0fd25b0040770fd2640e780040e010e3a0fd2532050e7470020010e01,0xe3a0fd2552050e7470020010e010043010fd25630fd25e30f7b1100fd25e30e350fd2572030e1fd2670010e320010e010e0fd0830e3f7b0fd26708f4900fd26,0x80e3fd25930120fd26132005a1040e0fd243dc010130e0b4400fd2680e2fd26a020010c70fd09b0e360650300afd2650e780080e1fd25a30430e0f77fd26a042,0x2e24282002002e01002202406858488454485858e04458788585844810e420031010020e3db040e2]) c l6 n6
  have l7:=(LNa (LNa (LNa l7_0 l7_1) (LNa l7_2 (LNa l7_3 l7_4))) (LNa (LNa l7_5 l7_6) (LNa l7_7 (LNa l7_8 l7_9))))
  have n7:640=rd7.length:=by decide +kernel
  have l8_0:=lSF2 rd8_0 640 rx7 (dH rP 5220 72 [0x3e24343343e0434e234343e2443e4443e243434343e046334643464346334633463434e23434f0444f4cf7ff24f12f4df254f2640d8404d84cccc03b8030f7c0,0xb8f7c04dd0dd400f130b803443300633fc4d1060366fc5f2734460630330034430703474e10430033f140400f050e0f154f0607470df0f160d90f4e0f0804f17,0xb8f7c04021e0030f7c03b804040e123062603230727030332f1807270f850f280f4f0f290f5024232002242602202300324e1022020200f190e0f2a0220477,0x3b8434cd4b8cd34344347437343443864633434747434f188f514df8f524334f0b8f804f1a8f8134433636346466363834344344343434c54c54c5f2b8f00f2c,0x88f53484c504021e000f130b80040403b8030f1b0b8f1b24232002242602200326230620024e1032230032723072020e3fc20d90f290f8202200f83272f1a070,0x330b8f1b0b6404b64cfcf0e2404030f1b03b8036fc36fc6063f1c3bc034707430f280fd1430f080fd1440f0b47074fd14503e04433006344606303004e203433,0xfc7040e3480030236b60e2306030606060e1232323d1032626626260262bc02002230603273a3a02200332020e22f2d0627060f2e060f86060220336e1336e0,0x336766336e0f876e0d13e06e0f546e0f5536336336d7363636636636363bc3e063636336633736363a3a3a3a3a3abeaabebef88bef56c5ac5a2633621e026323,0x6363226336b826236e0f0c2bc32362262bc22662fd04c623bc23262662a323a3a322a332623672a2f1d2e2d126262f2ff3022a6f582626672330306060326603,0x270623060f59060d10627062f89033030236b60e28080e1232320022826032623bc2002383a02202020e3220233223e2231e023e023e32232323232323232e23,0x232e13e02372337233f5a232f8b232f8c33b13323e3223272be2e1f5b2270303030303e003e30370337033f5c030f5d030f5e0303e100300303030e13e2003e2,0x3303303e0b133fd0423e003b1330f31070e37f32034344343434343e0434e034433434334343e1443e3443e243e147334743733473347343443743433434744,0x7f5ff33f34f0d7474030303030303e10e230300300303e203e3003e203303e0030f35030f8d0337033f360373003e4b13303f37080e388023e023e023232323e,0x1232f1e232fc82337233f8e23723321e023323e22323323232e23232e23b133233fd04e3e223e0b1272f602e1f8f2272f04da21e023fd16cfd16dfd16efc9da3,0xf61b82f182f14da2da77c5da22fc7272fd0a3232623262e272be2e2377f90b1f913f92fca2727f3127e1f37227277bef62c52f382fcb2f1f2f397c5727bef622,0xf632e0f64c5f65227c5030fd17d0df0303be606be3037707be3077bef62c50f660f670f680fcc0f4c0becee00e27c50c5f2b0e1be77fd0a5be00bebe77be0f1d,0xbe0be007e207f600bef62077c570f930e0f9407c5c5f9500f7f021e0030fcdfcef9603f97b80f2800f0500f1908080e12c22fd0a60326f98d123f99bc0620022,0x82be022003c27fd18bb1f9a3fd18dfd18e072002f5f88c202200f3bf220f388f9b7c5078fd191f9cf9d0f3cf102f63020f930f3df9e0f3b0f3c0f6922f6a00f2,0x4021e00e2bd0f000e230d9030fd1992c12fd0a920022bd2f880220230603262002f33bdbdc10220f9f30703c1720200f3df9e0f3e0f6b0f10f6b0220fd19dfd1,0x9efd19ffa0070f68bd7fd1a1c50f22f3e030fd1a20f290323062603230727030f3bf112f1f07270fd1a30f3ef230f12021e00e2be0f2c0e12c92fd0ac20022be,0x2be02202002f34bebec9022020200f3b0f3e0f3ffd1a50fa122f6c0030fd1a80f080303260623032707230f6bf230f6627072fd1a90f3cf110f4d021e000f150,0xf2a08080e12c62fd0ad2002282f5602202002f0d88c602202f64020f940f3c0f6b0f3ffd1a502200f250b5e10e230fd1aa030f0b08c508f530e1b577fd0aeb5,0xfd0af03fd1ab6fa2fd1adb53fa3bc06b588c50f30b50f5b0070377fa4b1fa53fa6fa707788707f8f00f380fa80fd1b40f66c5f6508c500f6900fa108f20c50,0x7787c58f2007238fd1b62f1a8323262623238727832f1f2fd1b72f682fa98f20c52772f26821e02f17828e2228272fd0b02e282c52e27f3227887822828c52c5,0xf952f6a22f6c28f202787c53e2b83e0b73b83b8373b83b83b83e263636363636373737373737fd1b977fd1bafaafabfd1bdf6df407fd1c070103030103e00331,0x3e00331036033b0033fd1c10301010fd1c230303303030e13030e23e20303e3033030303e303305050e35504343434e034143414343434e2343e0443e14343e,0x54343e3434343433434e03443343431473341436334131477447b3fd1c3b3fd1c474743030330303010301030e13030e23e103e11033003e203e00303e110330,0x3e203e003010fd1c50301033b0033fd1c60365080e388021e021e0212321232113211321212121211b0211fd1c721121121e2321121e22212332332e2323221,0x22321123e112121321212e112217717171da7fd1b9465645362527573636223457353432145635342125527b0b07522544575e2445e246643663344303374604,0x6b3334455f6e55b37717ce0107fd1ba5757b375510017b0b0701105454b3f4155c2c21b31010b3faa46564536252b35b33656353622345735343014563534012,0x2b388b302205e14745b3f6f5e0b35e1b35c1c11bb1010bbfab4646252bb5bb36362234342002fd1c3bbbdbb02203534013014565e3f705fd1cc45457554664,0x366334432310462410335e044b355c9c91b31010b3fd1bd252b35b32e0002b3e102205e1b3546643663344303324104623155f6e445e0c6c61bb1010bbf6d252,0xbb5bb2e0002fd1c488bb02205f415e17717b50107f404646b97b97b5736c763b536b9b9343410013034763fac3406788701105fd1ce5f6e55b3b3554e0554466,0x4366334432318462418335e2744771718187fd1c02527572e0552788782285e2445a0e4b60e1630e010205006060030e03050040520aa0e55006003003a040e2,0xa0a0e8360025020e130060030050a090e130e230e010e23030300305b330e2a005050e210103343432323e1a3aa3e020023234063034253a022034343a3e1a44,0xa9a9a1a060a1b62662aa2a0fad0a25425a06406a25330220aa4a4b2393ae1934343a3a33a44a9a9a0e130e3306205030e010e120e330060030050a0fd1d00030,0x330e25080e560e0b600660025020e350060060050a0a00a0e230e010e030040030e0a040e22662d2fd0b16d26f2d26d222166d2126d26d26d222626262e2326,0x23212662662e2a5223a7a325ae1522a212521232a52552e16e025212125e022a520101fd0b2010f2e0e210601061010e22626200203265d12110128260261210,0x620020357530598890220010501032020e05005058b0058906609225001010101210621032107210301010101210b02109011201011010f860e11010e2262620,0x2262602120620029bebe902202020e01001092210b50e6b90e01006062050e050050a30ea500600500605500850e090e0900200a0e06060d7d70d70f870e210,0x60106d70b30e2565650606651060366565606505005b330703b379b3b3905500665905090e1b3b60b051030fd1d1010109055021e021e3f5421121e2221e0212,0x1e025626ba2e26f022562212262321212621129f02f02912211321211721212212212121212119221e0b621211b0211606001060106fd038fd0380fd0380f550,0xe18080e3366510656565006588606650603bb707bb30109090103810b08b60665005988905505080e090090988901001443a474a3910016a6a07606aa9330110,0xa9aa3ad7636a6aa3ab6636a63434353ae3533ae1faea5a03e0be903e0663e8a33ab033b0fd1d3353faf1001b033be393e110013301103e4b03e25b0353100183,0x303be39636303e210013301103ec83e2f713533ab033caf723a35331b2a144344325a2e0a2256a6a21621aa9a5aa3ad7636a6aa24243ab6636a6a5353ae05aa5,0xaafd1d7ae1b0332313bb92313663e85353a3cb3a133173e22552e052253e3272353e15066aa90a7a663a6e0a3d73a6e0a3b6ae0f42a5ae133100144344310013,0x3011088ae134343a351001bb5bbc1bb92002e005212bb09656501601bb59bb5fd0b6f8836365bb2bb2536363a3a5e395fd1d9a5a5b0550662510bb9261366336,0x633aa3559aa5e0100188bbc6bb92002e005212bb0988fd0b7f565bb2828595e161616b8161fd0b81e16161e256561651565651161fd1dab21b2fd0b9b2fd1dbb,0x211fd1dc1fd0b91fd1dd1e1fd1de11fd0b9001a1e3a611cc0101fd1daaa002a5626a6aa3010e01232e0aa2231141311fd0ba0101fd1dfae11221a1fd1e002112,0x1017a1141e302530362e0313a3f731121231fd1e201312102131fd1e300131130101b23300c833010e02312c832231131010f7411b011331313e043e043ab223,0x362353e0a3a3e1a3a332a323a322a3e04213214a73a3e04349aafd1e5a4a4331a6e0a112a6e0a25aa2fd1e6a233a22fb04a7a21421aafd1e8acdaa4acda4b2af,0xd1dbae0cdaa3cd3ae03a3a34349aafd1e9aafb14a4ab033001e231130101b2205323063300833010e02e01123a3fd1eb3131b6122331131010fb21181e0a161e,0x12a6e0a252e0112ae131313001a11cf0101fd1dcaa00883010e0321231141e0010a11411]) c l7 n7
  have l8_1:=lSF2 rd8_1 640 rx7 (dH rP 4924 90 [0x1e12b36e05253aa3a122122101f75121021b319001f1d11ce0101fd1dd5b300c855010e0fd0bb1172a21e290101fd1ee22b311b0110101010103210621032107,0x210110f75210b02101010101201011010f2f0e11010e226262060212626022020fd1df021fd1e5b3b3fd1e9022021020fd1ee0010100220e01f301e3b50101fd,0x1de5c70026c76255688b9010e03a3afd0bc1172121221e001022a1919122ab51181e06b516b51b5616f581e366116616161e1b9b56b96ba16b91b9366babab93,0xc866b966c8b9c866b91161af741a3a7a3a7aad4aafb1fb211a11afd1ef11b3f7511a11b31e4b5b01e1ab0b51e1a20101fd0be010f590e210601061010e226262,0x6026210103262626021210200253050357fd1f0b3b3fd1f102200662020050e055fd1f2055b005050101030220218681262862fd0bffd0bf8a8f8928528e222,0x82326212323872583212525218662321212526262e2862662e2a52a88a82282852552e18522850e21004500350e36005006005040a00a0e0b60e162050060600,0x3030e020aa0e1a080e430050030060e2302020e080fd1f30e050e0fb30e21003500330e25050030e030e030b33004334a303324504623e0443afd1f0a9a44a33,0x10103323233a3e120023a02203833406a25425a061a060a1b626628820023302204b2a4aa3443afd1f1a9a44a33aa3a3cd38380e21003005006003003500330e,0x28080e33003062050e030020e28080030e260050030030e060e0b600660025020e28080e41004500350e240800a0e030e030e260050050060e26020a030e020e,0x6105050e355005500fd0c00e050e180e6105050e360050060030085008500b50e36062050e0b900a30e720080e5302131b703103030e120102010e21010e22e2,0x22323022021121b02110212102020e3220211221e1b81e0b721e3321121e22212123232123232e23232e1113b021e192121212121123e1122121212e11221e,0xb26b261133b36b363e17b07b033117b0b3b01e29f0f1e1b3913131fd0c1313f5a1e3b211b21e13e1153133733b331151731337337311711711b31e191e17201,0x1011b8011b701e001030e11010e31231d1231b6012323200223230220113f4a01101e0b0b001e09f4301120023e102202020e322021121e2f8b21121e2221e,0x2121e023232e25252322122321212621e123c13c113221e0321211721212122122121212112211fd1f821211b021121e021e021232123113211211b02119211,0x21121e2321121e222123232e23232e21e123e1122121212e11221010101010321062103210721010101010f0f210b021011201011010f8c0e11010e223232002,0x28250322102002383c60322102020010010022020102010e310e0b11010e22e200225005b12525022021e1b1f762172110212100132020e27070e322010101f5,0xb1e25b9125fbff44253500112011fb4fd1fd21e00f0f181901107001373721fb5f7721e02211227112276e2b8b26b2b76b86cc676b86b86b8b26b26b26b26b26,0xb26b26b26b27b27b27b27b27b27fd20077fd201fd202f45f46f78fd2067fd20776e276d86ba6d8676ba6ba6bacccc676b1cc6cc6cc676cc6cc6b17b17e2b17b1,0x7fd20877fd209fd20afd20bfd20cfd20dfd20e7fb6720012e210021e0b12172112112010e310e0b11010e2200225005b1252502200132020e27070010e010220,0x17101f7c11cc01e57fd2001a311525e0257fd208141731f7911272e077221e07b00e0110170410117b0b0712210e4a03004700390e1300b000700b0010e170e2,0xce0e1fd2019050900b30fd20970e010770e440e07f4700b0b00e410e1f7c00cc0e210e1fd2020a0fd0ba30d80102050050fd20a040730f48010e020b3b30e3f4,0x90047009fd2140e110e29080e3110e210e1f450e12050050fd20b300a10e020c190030fd215004070e5fd2160bd0e0fd2170e010e0fc0001001007fb70fd21a0,0x4070e3101001100110e2fd21b1010e010e210e1f462050050fd20c10e020b3b30e590b30e310e2101001100110e1300100700101010010e210e1f7810205005,0xfd20d10e020c690e110e2fd21c080e0fb80e0104a4f84474e074fd0c449414641464e2fd0c44fd0c4a44af84af84aa34643a6a44af84af84a747443477f0343,0x7414477474774747147417374747f479fd2169fd21c47e0fb94171477fd21f474710101b1010b10e210601061010e2575b1100103fd22065306588fae0110100,0x10377b1d51e00178870171e007010fc001031010e0fd21700fb80fb98b00b08fd2210770fba11fd223001010101210621032107210301010101210b0210fd224,0x11201011010b10e11010e2252520022525022020027e10212072020e010010fd225221070e0b50e1fd2060e1b90b500c70fd20e0a0fd22630d8070e01004073,0xfd2270770ebfb900700fd22800707fd21f008b00e0fba0e0fd2250010040e010011a131147113fd229100121e00720117f7a001e071e37fd20725e0257fb612,0x72e07722170011788771fd2232121101400103030103e003e303733b00301010fd22b30303303030e13030e23e2003e203303003e0b03e00330b00b00e3b0b00,0x3e873b0b0033b003e0fbb3fbc3310b2b21330e03e6913b0b03e2b03e0fbd31010e3110e03e2fd0c53e0f5c3b23b231b26fd22fb831fd0c5b7b263b0b03b0b23b,0x23b23e293933fd230633fd23163b0b03b0fd1d33f733fd1f3373731b0e033b0e133b0b033b0b03737b01b0e0177b0e2fbe9fd2339fd2343e0fd235fd236fd237,0x1fd2381fd239fd23ab0fd23bb0e10103030103e003e01e003fc0033b0033fd23c03f7d10101301030e11010e23e110013e1011010013e101e101010e3110e330,0x2020e0fd0c70fbb0030010e0f7d10e4100110e010fd0c730010101011010e510110e0201011010f5d0e11010e010010101010123232002252502120503212106,0x20023c93c9032210032121072020e01001010101010fd23e22100fd23f21210b0011010101010123012311301101e0b0b001e0fd240fd24101120101101030e1,0x1010e2232320022323022020023e102202020e3220e3303010e11080fbc0030e0330e1b20030e130fd242303030e03001013030fd05c3003030e4b00fd2430e0,0xfd24410101f7d010f5e0e2106fd245b801f7db7061010e0b200b23e1100103fd2466fd247ba33fd248b606383faf01fd1e210fb3100101e133fd249f4a07383c,0x2031e0310010b101071010e0fd24a00fd24b0fd2368b00b08fd24c0330fd24d11fd24e01fd0c81f760e230207107090e12010112e21121b02110212102010e21,0x10e22002252502202020e3220e3302071070fbd010e011fd24f12010e21010e21102012002252502202e2020e2210210022012121b02110113f4a210120012e,0x2101021121b02112110e23020310303010100312010e21010e22002232302202020e32201e12552e071771b0e112211f31101b211301531171b131312712b0b0,0x22110e01100b0b010110e1300b00030070e2b305010e1b0b000b0fbe0e6903007900330e010e1fd0c90e070b0b00e2b00e65020200fd21b0e08090e110e1b200,0x30050fd0ca303001070b13030e010b3b30e3b0b0009fd2500010e310e2502020e0bd0fd2330e010e0fd24a00300100100b110e23005001099003030070b1010e,0x3fd2510fd25200b00b00e1f490e1101001100110e01010e5502020e0b3090e110e010b3b30e010e210030010010070e2502020e080fd2340e010e0fd24b0e210,0x1001100110e01010010010010990010e7c70b9010e1300fd25300300fd236008b000b0fd23b0e0fd23e0e0fd24dfd0cb0e3fcf0fd2543030e070070b13030b0b,0xe2fd25500fd2560e3100b00e02011fd257fd25821e00310011513117b111331001001e32552e071b088b011212fd2441fd24e1f322712b0b022001101b001a,0x15174147114611461e24141e1a44aa34643a61a51a474a9511a4347434714714474477114114b07b01e27fd2591e1471141171e171e1421121e2b121121e2221,0xe02121e025252e25252e2321212621e127e11212171321211721212122122121212112211fd25a21211b0211201011010b1010101010e11010e2252503212106,0x2002282502200321210720027887021207010101010fd259210b02101120200100100220110fd0cc011b5151b900112011fd25bfd25c21e00fd2591817011017,0x1e12afd25dfd25e255a10703434212122112241122440404704070e210601064040e23443300a330603a6344a0a303300344307034144747404300337704070e,0x1470b041070fd25f010107047021e021e02126212321172113211211b021172121212121121e2721121e222124232e242a2e21e0324e112212112172e1122130,0x3001030103e003030e13030e33e1ba3e0b603e3003e203303e0010fd260030133ca0373003e20330ca080e3880]) c l7 n7
  have l8_2:=lSF2 rd8_2 640 rx7 (dH rP 4737 35 [0x21121e2721121e2221e02121e024232e242a2e2321212621124e113221e0321211721212e2121212117221e0721211b021121e021e02123212311321212121e0,0xcb21121121e2321121e222123232e23232e21123e1122121212e112210106060103a6063303410743010fd261070107410b04703340404704070e14040e23443,0x300a344a0a303004e20343307040e3748701010fd0cdf5f4b29b2493b22b32b33a9fd0ce393a883014973934012002c2c2022034973934c288c29e14b0499fd2,0x629c39e0fd2639e11010fd0d0f334b24b22bb2bb3a3abdbd2002c1c102203fd26434013014fd2657c1bdbdc134349fd2639f7bc3f7bbffd267fd2684bf4bfb09,0x94b2b243aa323104724103e04439e04499bf1010fd0d1f342b32b3e02002c9c90220c9b3b3c99e0fd269994b2b243aa30332410472313443f7bbfc344c399101,0xfd0d2f0d2bb2bb882002c6c60220c688c6c3c39f7b9fd2696e1b2b76b26b8b86b86b8676b86b86b26b26b26b26b26b26b26b26b27b27b27b27b27b27c577c5f,0xd26afd26bfd26cfd26dc57c57f010f010f01b1070b10e21060106b00b00e2f0177b1f010fad09fd0d3f0130603fd26e6b0e10fd1e6f010907077910b003b0e50,0x7b10077b0b00b00b000fd26f0fd2700b0b00b0b01030fd27101010fd2720b0b00211221e221e3b121121e222121262321252522522125252e211b02113211211,0xb02119212121212171217e11221211219221212122121121e2b121121e2221e02121e025252e25252e2321212621127e11212171321211b021212e212121211c,0xb221e0cb21211b0211de0de0deb1070b1010601060e18080e2de77b103fd2736de306de00fd0d4de88ca0fb0de0037b0b110b0b10077887077b107010fd2740f,0xd2720103810b08ca077ca080e3ca88ca01c20fd26a0c2112b3b3288401c29fd2754c27c2012002c290220c2c24b29fd0d549cdb23a9fd0d639cda34c2739fd27,0x64c28c289c9994b0499fd2779c69e0fd2789e11c10fd26b0c1112bbbb2bdbd2c10fd26f0c121c1bf02204c17c101401c1fd279fd27ac1c14b24b23a3ac1bdc1b,0xd34349fd2789fd27bc6fd27bbffd27cfd27d4bf4bfb0c992410c9fd27e2c910474b2b243aa334439c294499c11c90fd26c0c9112b3b32b3b32c90fd2700c921c,0x990220c9e0b3c9b39e0fd27f990472c610c6fd2722414b2b243aa33443fd27bc1c344c39c21c60fd26d0c6112bbbb2882002c6c30220c6e08c68c3c39fd27b9f,0xd27f20012e1113b7200221212112010e61010e3320200223230220e0101003030312020e3220e230e533030030110030030e010db0fd2800030300130e4fd281,0x80e210101fc0010f3500b200b2010601061010e23e11001330603fd28263db3f710110130031330701e03c13c101e1003310100fd2830e0fd284fd285fd2860,0xb0dbb00fd2870b10101070110e21010e0fc01010e01010e610e1320020010e030b30fd288001010e310101012106210321072103011210b02109010101012010,0x11010f8d0010011010e223232002252502202100323b33c902202020010e01022010013e183b013e010010e01103e3003e6fd2803fd288033803e083e08330e1,0x318686313386fd28963e018b07b033fd28a18fd28bfd28cfd287813e08781818b13e2fd0d73e0f36383838b238b238383e2fd1d03fd0d838ca3caf723fd1eb38,0x37373383373738ca8ca8cafd28d8fd28efd28f88fd2908e0ca2010e61010e211020103202002282502202e100101008080711fd0d91fd0d92020e22020022012,0x2121e4f37101b211302525153122021fd2911fd2920131212112cab0b0ca71171b131311227110e01100810110e4fd0740300300900fd28700307030e010e5fd,0xda00b350010e3b0b000cafd28d0070e380e510e1b200300520050fd0db30300200100b10030010e0fd2830e0108080e070b1303010e48ca008fd2930010e310,0xe110e35203005020e2bd0fd28e0e1fd29410e030070e3fd2950fd2960080ca0e31010e0fd2971010e01010e4100520020e2b30fd28f0010e510e210100300100,0x7001001100110e01010e3100520020e0fd2840e0108080010e010e6fd0dc0e3c7b900fd0740fd2983030010e3300b0003007008b0008fd2900e070b1303070e9,0x10080e01001181318718131001001e4825282e01128e2112280011018061616b8161b71e16161e2565616515656511617b21b27b27b2117171fd2991e1fd29a1,0x171e12aa234434122122101fd29b121021b3191711ce0101fd2995115007010e02421e290101fd29c22711b01121121e2b121e22121121e22212525212623212,0x2522125252e21171d5131212171e0217e11221211211b021192121212121121922121212210101010103210621032107210110fd29b210b02101010101201011,0x10b10e11010e22525205021252502202070217e1022021020fd29c0010100220171e5b50101fd29a2afd29dfd29e255a51b91150034347010e02121221e0010,0x2241cb1cb122471181e0a151741471e346114614141e1a44a1a51a34643a6a474afd1d7511a14714347434744744771141147117fd29b1141171e47b01e14b07,0x1e14201011010f1e010010010101011010e223232100322106032125250220210032210703213c63c6022001121020fd29f001010210b0210fd2a00101010102,0x2021121e2fc821e1b81e0b72121e121e222123232126232121223225252e21171131f4a2121e13123b33c21221211211b02119212121212112192212121221e3,0x313131e27b0211721e231e3232322113e3113121212e112212213131fd0dd313f8e1e3b2611b2611b211b21e13e1153133fd2a1633fd2a2633733cb311517313,0x37b0337b0337337311711fd2a3fd2a411fd2a5fd2a011711cb1e4cbb01e17b0cb1e172011b3921e00fd2a01001151500110fd29f01191b01cb1e325523773712,0x212211f600e01702721e0221001151b9001001177181cb1e0f8f1e125fd2a6fd2a72535003737017021212211227112276e1b2b76b26b8b86b86b8676b86cf6b,0x26b26b26b26b26b26b26b26b27b27b27b27b27b27fd2a877fd2a9fd2aafd2abfd2acfd2adfd2ae7fd2af76e1cfcf676b1cf6cf6cf676cf6cf6b6676ba6ba6ba6,0x76ba6b66b17b17e2b17b17fd2b077fd2b1fd2b2fd2b3fd2b4fd2b5fd2b67fd2b7710101b1010b10e210601061010e2575b11001530603fd2b86575f420110107,0x171101037e301e100771071700fd2b90e0fd2bafd2bbfd2bc0b07b00fd2bd0f7d0101030110201001010101e0010b10e11010e2210603212525200225250220,0x21072103011210b02109010101012070217e10220207210010e010220484841464146474e0748484e2848a34643a6a44afd0deafd0deaa44a8afd0de84347414,0x371477fd2bd41477834181477474e07447847474747fd2be8fd2bffd2c088fd2c14847171fd2a81e1275fd2b055252202171fd2c201712121127b0b077117101,0xfd0df11cf01a31141731fd2c317212110e01100410110e1700900fd2bd0070e2a0304030e010e4fd2a90e0ce00b3fd2b10059010e3b0b0007fd2be0070e070e1,0x40e4fd2aa0e01005fd2b200250200100f7d0070010e0fd2b90e0108080010e1fd0df00cf0e1a0fd0e030b6010040730fd2c40e010e247008fd2c50010e310e0f,0xd2ab0e01005fd2b30025020e2bd0fd2bf0e1fd29710e31300a001030040e3fd2c60fd2c7004070e1fd2940e110101010e01010e3fd2ac0e01005fd2b40025020,0xe2b30fd2c00010e010e010e310070010030010e2101001100110e01010e2fd2ad0e01005fd2b50025020e0fd2ba0e010808001001001010e5fd2ae0e0b500c7f,0xd2b600b9b5010e3700b000b0003008b0008fd2c10070e5a0fd2c830b600fd0e1040730fd2c90e070e710040e018ca1001181314131001001e081fd2af1e1285f,0xd2b788252e01128e211811818212001101402525212625212e212125252e211fd2ca1fd2cb1b21fd2cc2121121e1f6119b3b39122121e2b7119212121212121e,0x921e0212e01e3221e0221e57f901e0fd2ca11f031e47fd2cd25251ad2125e0257fd2ce12171fd2cf1212112e07e11221e173171e12121141e17b0b071221e02,0x11221e1fd2cb1e0f032121121e2fd2d01e222121252d2212e25525fd2d125252e21e1fd2cfb0119212121212121e0721e0212e017e11221e0221e0d21d21e2f0,0x371f03b1171f031e25d21d2b17d2b1b1d27d29d2115171b117191e17e1b1117fd0e21171e1fd2d21f6112552e07172112b0e11221e4f91f921e0b21131252515,0x3112171fd2cf1212112b0e11221e1b01e2b01e431b73e2b8113e51e23733113e0b03e0b0331e13fd2d31313113fd0e333113e0fca1e23131e13e513313e21131,0x13f7933113e0b03e0b0331e13fd2c31b01b01e1b011b01e1fd2d4125521fd2cf1f032112b0e11221211221e1fd2cc1e0fd0e32121121e2221212523212e25252,0xe21e1b021212121e0b021e0212e01e02211]) c l7 n7
  have l8_3:=lSF2 rd8_3 640 rx7 (dH rP 5219 29 [0x1fd0e333fd2d513e11f79313b03b0311fd2d613131e2b01b01e25313b03b031151b01b01e1b011b00e25020b30b31b01b70b01010e01201011010f62201e00e6,0x25252e2002022021e1220020220211021210010e01201011010f3801011b8011b7010e11010e2252501261d1231b60120022825022001171b1131fd2d7012002,0x9889022001e1d0d00112020e322021121e2fcb21121e2221e02121e025252e2525252212232121262112bfbdbdbf12211321211721121121122121211b021212,0x1e0bf1221e1b71b721211b0121121e1b821e1b72126212321e07b121e03fd2da21e1921121121e2f1f21121e222125252e25252e21129b3b391221211211212e,0x1e02211010101010321062103210721010101010c3210b021011201011010f390e11010e22525200228250522102002c388c3022020200100100c3221021121,0xe2f6321e1221e121e222125252e3121228252e21e1221e12988912212211b02121e0922112121211b021e021e091fd2db221e1212e2121221e121e0b02211211,0x21e2f6421e121e222125252e28252e21e12c388c31221e0c3221212112211201011010f65201e00ea25252e200205fd2dc250022021e1220020fd2ddfd2de002,0x20211011fd2dfb7210102112101001fd2e00101011fd2db001010b010070e2b3050b30070b0fbe0e690307900330e0b00e1fd0e40b0b00e0b00e330e0fd2e10e,0xce00b3fd2e200590700b007f470e6a0900470790e070e170770e040e13e213e013efe113b03e01313b03e093e01313fd2e33393e593e1b377b3b39b39979700,0x10e3b3fd2e40059070fd2e500bf0110e490509090e0110090e09fd0e50e180090e2106060103fd2e6fd2e76ba065fd2e83b603fd2e9707fd2ea30fd2ebbf1e00,0x9910101fd0e5010f660e11010e25f6e5fd0e61001588901101001c388c3011011011009009001e10201011010f670e11010e3101010125252002252502200321,0x210620029b3b390220032121072020010100110110101011b00922100921210b001100c30e2505070fd2ec00c309fd2ed0e450209090e020e0100910e110090e,0x21010101012601230117011301e1b7b7011201011010f680e11010e225252002252502202002bfbdbdbf0220202001100101022010101fd0e7010fcc0e210601,0x61010e25b35b3100103b365306588b3011010010397930798890110010b0010b0110110e0900901e10b089d0d009c3091e0910e3b3050b30b30991e00901091,0x10101fd0e8010f930090901010e25b35b3059590588b3011009e1098890110089b0b00b08909c3091e091fd2ee0e35020c1090e020e010e0900c300100100b0,0x10e25005fd2ef0070e010090e1c30090fd2ed00b00b00e1c300100100b00e25020c6090e020e010e090e210101010e11100110010e2100110010110010090e4b,0x1b0010b00e290509091e0009101090e21010101011b00b01109910101fd0e9010f941010e25f415fd0ea58890110c388c3011001e100119d0210120012e2121,0x210102112110e250209090b0101010091201011010f950e525252002022020020220011fd2ee00101252501261fd2f0251fd2f1012002200128250220011fd2f,0x21fd2f31b21fd2f40120021100f97198890220011011b701e09fd2f501e09fd2f60110e121020901101011010e39221011010f9801011fd2f0011fd0eb010e12,0x101010e311fd2f71fd2f81fd2f91fd2fa012002255298890220011215b601e09fd2fb01e09fd2fc011202021020901101012825022009221020012525251d12,0x22825022011010f9901011fd2f1011b6010e11010e311fd2fd1fd2fe131fd2ff0120029889022001101e09fd30001e09fd30101121020901101010922101e0,0x10c2fd18b1e0fd2f211d51e1010c2fd30225251a1fd2f751fd2fd12525101c21fd303101200200988c202201e0c231147119fd304112020191e1988c2022091,0x201001011fd2f3011d5010e111010fd3051010e31251fd2f8251fd2fe01200225252825022001e1fd303f4a01e07fd30601e09fd307011202021020901101019,0x88c202200922101d5151e2d571d5b1171d51e2551575b157595115171b117191e17e1b1117fd3081171e00fd3090f971255200c2172002988902201e0010f9af,0xd18d1e0b211312525151fd2f93131101c21fd3031012002988902201e19fd30a119fd30b1e091e191131b73e2b8113e51e23733113e0b03e0fd30c331e13f7d1,0x313113f4a33113e0fd18e1e23131e13e513313e2113113f4833113e093e0fd276331e13fd2c419191e1fd30d1191100fd30e125521fd3031d520029889022020,0x1001011fd2f4011f4a010e11010e31251fd2fa231fd2ff0120022825022001101e09fd30f01e09fd31001121020901101010922101f4a33fd31113e11f483139,0x3fd312311fd24913131e2b21b21e25313939311519191e1fd3131190e120202020011b7210209011201011010f3b0010101010e225250212102825022001e109,0x8890220011011011092210201011010f9b01011fd2f5011fd0ec010e11010e2252501251fd2fb251fd3000120022825022001171fd3061fd30a1fd30f0120029,0x889022001e19d00112102090110101092210100128529898191b0210092092210201011010fd19101011fd2f6011d0010e5252501251fd2fc251fd3010120020,0x220011fd3041fd3071fd30b1fd31001200202200110110110101e08686115386b368393879783118b0b3b01e28c31e18918181d0818f9c1e38d0118d01e15b35,0xb31551558985b39811819919fd26289899fd2778118118911b391e18fd3141e1891d0d015995fd3159fd31691991fd3171191d0151d0d01d0f9d1e55f6f5fd0e,0xd155151151fd214fd2501fd29311fd2c51e10e22020202011b7011092021201011010f3c001010e2101025250212102002282501e10200298890110110112102,0x9201011010f3d001010e21010e2252502121020022525200201e1020029b3b391001011011011011fd31821020901e091fd319001e0201011010f9e00101010,0x10e6252502121028250220200201e10fd26388fd27802201001011011011011fd31a0fd31b22101fd31c1fd31d001e001e00e1fd0cc00b50e750fd0eeb90b500,0x50fd31e20500110070fd308fd30d0fd31300c2fd31f00110e2100b000100c3008b0008fd3140e2fd32000100110e1fd31b00900200101101010101fd0ef010f6,0x9009090e610105b35b305959010010b3fd321590588b309e1010010fd322fd32309889099009b0b00b009089b00b089009fd3240909119fd2db011091e021212,0xe21212112121211211921121e2f6a21e1221121e12525221212e382521e1221129889211211b0b021e021e02119fd2ee10101f9f1e125253115002002fd264bd,0xbdfd3250220c1170022101101c11e3fd3261fd32711dc1fd3281e0313113311331331331e23131e13e913313e21131e23fc033113e0b03e0fd329331e13713fd,0x2153313e21e131dc1fd2ef1e1fd32a11dc1c10fd32b01e02552002002c1bdbdfd32c0220c1131c11e1511a0022c1101101e4fd32d1fd32e11417110e12020202,0x112020011b7201011010f3e0e11010e2252520022525200220029b3b391001202001e091fd32f001e00e220202020202011011b7201011010f6b1010e62525,0x282502202002f7b88fd27b0220100102201fd3301fd331001e001e00e750fd3322050b90050c1fd3330fd32a0070e5fd31b0e220e1910e0bf0fd2df0080b0009,0x1fd19d101010101e1252525255115fd264c1fd334c1fd267bfbffd27cfd32611fd32d202020201e3fd3300e0220bd1b00220101101bd1bf1191b71b71b7b71b7,0xfd19e1e3b7611b7611b7b711b7b71e15f705fd088155153fd335653fd336655bdbf559fd1d951151fb7fd2511fd3373fd3387fd3393fd33a7bffd268bdbfbdbf,0xbffd27dfd29511fd2c611bfbf11fd33bc311bdbf119fd2ed19fd31c1191fd3301e0bfb01e1bdb0bffd2df1e1bdbf201011010fd19f0e11010e31010101252520,0x225250220250101252002fd33cfd33dfd33efd33f02201fd32701011fd32e20200110101011fd33102201bf1b0011fd32f1b71b71b7b71b7fa01e2b71b71e15,0xfd1cc5fd08815515fd3405fd34151151fd21afd2521fd342fd343fd344fd345fd29611fd2c71fd3461fd3471fd319fd31d11fd32f1fd331fd2df11bf10012552,0xbdbfbdbf200202201bf1b7201011010fd1a10e6101010125252002022025010125200202201fd32801011701101010110110e110100110110e03001010e010e0,0x10e1fd3482050050fd34920e0b3b30e390b30e710e11010e070110011001010e4100520020e2b3090e3b3b30e411010010301031301030e11010e33e203e2100,0x13e101101e001070301033b0033fd34a030101071100113393e001e101010e311010101fd0f0010fd1a30e210601061010e25b35b3100103b3653065b35b3011,0x100103b37b33079b3b390110010b0010b0110110090e0fd34b1e00b001010b001e10011fd3180e1202020200112020e32020202011092021201011010f3f0e1,0x101025252002252520029b3b392020011fd31a0e12020202021020fd34b0110e220202020202011201011010fd1a51010e2252528250220fd26988fd27f02200,0x220e210101010e2bf01100110e010e750fd34c205001100c9fd34d00110e690e12001011010e21010101009909bf110b011b0010101fd0f1010fa10e510105b3,0x5b310010b3fd34e5905b35b310010fd34ffd35009b3b390090091101101e02211b0212121212e2121211211b021e021212e212122112121e0921121e2f6c2112,0x1e125252e252521129b3b39211211]) c l7 n7
  have l8_4:=lSF2 rd8_4 640 rx7 (dH rP 1974 9 [0x70e25020200fd284080800fd24b0e210101100110e01010010e010e430e0fd3510e01005fd35200250200fd2ba080800fb80e210100110110e01010010e010,0xe2211221e221e3321121e22212123232123232e23232e111321212121211b0211fd3532121212121e123e111221121212e1122100b00e35fd35400250c60fd35,0x500fd356020090e210101010e0110011009100110e521121e2fd1a921e22121121e22212525212623212e28252e211713212112c388c3122121212121e0c3212,0x121212112112122121122110e210101010e1c300100b00010011001100910e350fd35720500c6fd3580e1fd35600100110e420010e0b50b50b5fd1abb96b961b,0x5b5010c7fd359b5c7b5c7b500c7b90b5b9b5b5606b588c70e0c7b50fd35aafd35bafd0bc7c775fd35c5fd35d551010b3b355b9b93aab5818a55a0110b5fd0f20,0xb50fa20e2b5060b5068080b5fd0f20b50fd35e0e1fbf00fd25d0fd35ffd360fd361fd362fd3630fd364d488d4fd365c7c7fd3660fd29dfd2a600fd3670fd3680,0xfd3690fd36ad4fd2dc08d40fd36b0c700fd32100fd34e08fd36cd4b5e0b60c8c8d48c788c8d48fd36c0c80c7b50b5fd0f26b56fd1adb56b56b56c866ba6e0bab,0x56b56f44fd226fd254fd25ed4c8c8d4ba66bafd298fd29efd2a7fd2c8d4c8c8d4ba66bafd31efd332fd34cfd357ba66c8d4c8d4c8ba6b56b900b9b9b5b9b5b90,0x5b5b5d4bab988b505b90b9b50b90fa30e230b2030b28080e2500503fd36dfd36efd36f30fd370fd0f388fd0f30550050fd371050fd3725508500900908550f0,0x2f028f025850f020e2b5d4070fd0bc0e33085009b50e3606b90b50afd3730e780080e4fd0f40e3c70fd0bcb90b500fd35a0fd35f30300cb0e3708fd29000770f,0xd3743030e780080e07007fa44fd0f54fd0f517b50107fd375f3aafd360fd361f3afd36dfd36eab97b9c70070fd3747407e00e1fd376fd377fd378fd379fd2dd7,0x1010fd322fd34ffd37a7cb7344781847fd37a401101001b9c7c7b90010017e0188cb0110fd0f600fa5fa63b23b23fd35bfd362fd3633fd36f3fd37300303770f,0xd37bcbcb00fd37cfd37dfd37efd37ffd2decbfd323fd350fd380cb7e0cbfd3807313e213e913fd3813e01313b03e0cb3e01313b03e9fa73efc0fd2273e5cb3e2,0xfd2c9cb77cbfd31ffd333fd34dfd358cb7cb70e0fd3820e0b500c7fd38300b9b5070e0fd3840e0fd38500308fd2c100ca70e3a0fd364b90fd3700040770fd37b,0xe680040e010e1fd0cc00b50e350fd0eeb90b50050fd3672050070fd386fd3870fd38800fd376fd37c0e2c308fd31400c300fd3890010e320010e0fd0f70e9fd,0x35c0fd36850fd3710b900c7fb500fd377fd37d0fd38a00700fd3890e0fd2eb0bffd2e00e3fd3240e01100100bf0fd2df00101bd0e2b00e09010101fd0f7010fa,0x800fd0f700fd0831010010601060e15fd1ce5fd0f810015bd59530603fd38b601101f7700fd2551bfbdbdbffd38c30703fd38d7011011bf0110bf0c3fd2eb09f,0xd3200090fd356bfb7fd346b70b001e101e100bfb0b0010910b00e110101010e2bf01100110e0b00e09010e550fd3692050100fd378fd37e0e010e0fd38e0110e,0x190e020010e110101012106210321072103011210b0210901010101201011010fd1b40010011010e225252002252502202100fd25629b3b390220210209010e0,0x10220e4c7fd38f00b9b5070fd3900e11011009fd0f90e3fd35d0fd36a50fd37200fd379fd37f0e1fd2eb00fd38e0e2110080e020012e2121210021e0b0b72112,0x1011010f200e92525200205fd36c250022020020fd37afd38000220e010010100100b01e381821121181831e281e081e38fd3912858258fd3922211882e0112,0x8e11221e441e3813187211821e481e4825282e01128e11221e088221e3811313113311331331331e23131e13e913313e21131e23fd39333113e0b03e0ca331e1,0x3713fd2293313e2ca31e13181ca1e18118201011010fd1b70e210101011010e2252520022106032128250220200221070321c388c3022001121020c301010110,0x210b0210c301101011b001022021121e2fa921e22121121e22212525212623212e28252e2117132121129889122121121e0b021e0d0d02121212121e02119221,8893047313]) c l7 n7
  have l8:=(LNa (LNa l8_0 l8_1) (LNa l8_2 (LNa l8_3 l8_4)))
  have n8:284=rd8.length:=by decide +kernel
  have l9:=lSF2 rd9 284 rx8 (dH rP 2395 30 [0xb8f04b8bce1b8f4cb8f7fb8c5b8f24b8f12b8f4dbcb1bcfd0fabcf25d1d1bcc5c5f26bcf13bcfc4fc5b1f27b1f14c5c5b1f05b1f15b1f06c5c5dff16d9f4ef08,0xf17c5f18c53e2bc3e0b13b7bcbc3b83b73b8b1f853636363636363b6bc3b63b13bcb13636363636363b6b63737373737373fc16b13f286d13f4f6b03b06b13f2,0x96b13f506b1f1977f2af51f52f0bf80f1a7f8176e1b6bc6b66f2556b666b76b86b76b8b66b66b665656565b6bc5b66d16d1d1565656ba5bc65f2bf0055fd0fc6,0xb16ba5b1f2c99f53f1b55fc25b6b659595e2f826b05b06ba5f836ba5fc36bafc65596b76b86b86b76b0b06ba9b16b19fd0fc6d19f1c6ba9fc1b6e06ba9fd1436,0xba9fd14466bc66bcd7bc6d76f26d76d76d76b06d76d76b6bc6b66bab66b66b6b66b0b0b6b0b66b669fd145fc79c0b0b0c0f2df2ef86f879b0b099f549f55c0b0,0xc0b016bc16bc1bc616f131e26161e2b7bcbc1b81b71b8baf885bc656ba16ba5bc156ba5bc65b6bc1b66ba6bcba1f56f0c1f1dd4d4f2ff3011f58bafd0fc1b11b,0xabab11d41f591e2fc11ba1d11f89f5a11d4baf8b1b01babab01b6b66b76b86b86b76babc6ba5b16b15fd0fc6d15f8c6ba5fc16ba5b06b05f5b5b6b66e1b6bc6b,0x66fc456b66b66b66b66565656565656565b66ba5b6fd0785f5cf5d5f5efd0fefd0fef31f3255f5f5fd0fe5f335e1f3455fd0fe13131b71b81b71b81fd0ff313f,0xc51e2b21b21e2b63ba3b61d13e11531393931153f0dfd1001b1b11f359b01b09f8d1f361f371f1e1fc8b1b1f8e3f0d1b1393b1311b119191e1f60119ccd8ccd8,0xccb177b1b1ccfd101ccf7cccb7b1bc7b87b7b1b8b1f8fcc77fd101ccfd101ccfd101d877b1d8f2bd8fd0bad8b6b1bc7b17b6b1bab1fd16cd877fd145d8f56d8f,0x5cb1b1f8eb1b17b17b1b177b17fd0e27b17b1b1fd16d7b1fd100b1fd16e77fc9f61f90f91f927fca7b07b07b1b1f627b1b1f387b1fcb7f1f73b73b83b83b73b6,0x3ba3ba3b63f0dfd0ffb1e03f39b0b03b0f63f643f65fd17df663f67f68fcc3e2fd1003e0f273b23b23b03b23b23b23e2f003fd0ca3b03fc73f0c3f5d3f0db1e1,0xf933b0b03b0b13b1f943f95b1fcdb0b0fcef96f97f98f99fd18bb0f9ab01b71b1b8fd1021b81b1b7bc1b65ba1d15b67b1b11b1fd0ff1b17b01b07fd18d1b11fd,0x18e1b11f3b1fd103151b171b1b11e271fd1031e1575b11551575951151b17b1e0f937e1b111717191e1f9b1173e2b73b83b73b83fd1043e0f143b23b23b03b23,0xb23b23b63ba3b63ba3e2f2c3fd0ce3b03c03f1d3f5e3b0b03f357fd1913f397f9c7b1b13f9d7f3c3f3d7f9e3737b0b1b03b07b13737c0b0b0c0f69f6afd199f9,0xfc0b0c0b07b7b1b1b8f3e7b8cdb1b7bc7b6b1ba7b1cdb6b0e07b1b1f6b7b1b1fd19d7b1c07b1b1fd19e7b1b1fd19fcde2b177b1b1cdfd105cdfd0d5cdb0b0c0c,0xdfd105cdfd105cd77b1cdf53cdfd0d6cdb0b0c0cdf2fcdf31b17b177b1b0e0b1b0b17b17c0b0b0c0fa0fd1a1fd1a2fd1a3c0b0c0b03e2b73b83b73b83fd1063e,0xf053b23b23b23b23b23b23b63ba3b63ba3e2f1b3fd0db3ca3f2d3f303f323f3ffd1073f36fd1a5fa13f65f6cfd1a83f9dcab03b0fd1a9fd1aab1e03b13b13b1,0x3b1e0fd1ab3f3fb1b1fa2cacafd1adfa3fa4fa5fa6fa7cafa8ca1fd108151b171b1b11e271fd1081e2b7b1bc1b81b71b8b1fd1b4575b11551575f2e51155b61b,0x11b65ba17b1b1f9417e1b1b1fd1ab1b17b17b1b1171f201e2fd1b61b11b11fd1b7fa91177fd1b91b01b17b01fd107b11b71b81b81b71b63ba1ba3b63f3ffd106,0x1f1e1fd1ba1f671faa1f3dcbb01b0fabfd1bd1b1b113131fd107313f151e2b21b21e13e115313cb3f8631151b1fd16d3f9513b13b13f3f1b1e0fd0d91cb1f6d1,0xe1f4011cb7b7b1b1b8fd1c07b8cfb1b7bc7b6b1b1bafd1c17b1b6b1b6bc7b1b17b1b1fd1c27b1b1fd1c37b17b07b07fd1c4b1b1fd106cfb6cfb6cfb177b1b1cf,0xfd109cffd0dfcf77fd109cffd109cffd109b677b1b6fc2b6fd0e0b677f87b6f58b6f5fb17b17e2b1b17b1e0fd0d9fd1c577fd1c6fd1c7f6ef41f6ff707fd1cc7,0x1fd10a151fd10afd10a1fd10af061b71b8facfd1021b7fd10abc1b81e2b01c01e15f195fd10b1b65ba5b61d115515b05951151f35fd1ceb1fadfd1d0fd1d1fae,0xfd1d3faf1b11fd16efcd1c0b0b0c0fa211fd1c51b0b09f71ce1f721fd1d71f421fd1d9b0c0b01b09f711fd1da1e0fd1dbc0fd1dc11b0c0ceb79b8ceb89b79b69,0xba9ba9b6fd1ddf399b1fd1deb19fd1dfb0e09f71c0fd1e0f739fd1e2fd1e3f749fd1e59cece9cee2df9cece9ceb0b0cee29f2a9fd0bb9e2b0b099f599f339fc9,0xfce9c0b0b0c0fd1adf20f6dfd1c69f71b0e0c0b09fd1e6fb09fd1e8fd1e9c0b0c0c0fb1b01f11151f11f111f11f161b71b8fd1ebfd1021b7f11bc1b81e291f11,0x1e15f515fd10c1b65bafb2fc15b6f75bc1d11551595951151f36fd1eeb1fd1effd1f0fd1f1fd1f2fd1f3fb31b11f61f961f6999fa0fa311fd1c71f0ff221f729,0xfd1f6b0c01b09f43fd1f8f761fbff101fd1da919fd1e61f44fb41f0f1fbffd1fdfb511f7791f23151f23f231f23d91e2bf1f231e2b71b81b71b85f525fd10d15,0x515bf5f5451155b61ba1b65ba1f90f971f6abfbffd1a1fa411f6efd200fd2011b11f67fd202b11bf1fb01f44fb41f451f461f10f46f7811bffd206fd207fd208,0xfd2091b01f74bfb0fd20ac01f22f451b71b81b81b71b65ba1d15b61f1efd20bb11b1fd20cfd20d1f0ff111f429b01b09fd20e1f45f231f22151f22f221f22f4e,0x1e291f221e15f0b5fd10e1551595951151f91f981fd19999fd1a2fa511f4119191f0f1f451fb6f79f47f4811f4991b71b81b81b75b61ba5ba1b6fd214f651b1f,0xd215b11fd2161f46f23fd217f731b0c3b01fd2181fbff111f10151f10f101f10f081e2f101f101e15f805fd10f15515c35f5551151f92f991f9fc3c3fd1a3fa6,0x11f6f1fd1dbc31fd1e8fd1e91fbf1f461fb6f79fb711c3b5e2f4bf4bb5f4bf17b5f4bb5fd0ccb5b7f4bb8b5b7f4bb8b5b0b0c0b5f4bb5f4bb5f1ab5fd0bcb5fc,0x6b5fd0eeb5b6fd21abafd21bfd21cb5b6fb8bcfb9bab5b0b0c0b5f5ab5f34f60fcbfd18bf9bfd21ff9dfd220b1fd221fbafd223b1c0b0b0c0fa7fa9f40f70fd2,0x24f72fd225fd226fd227fd228fd229f73c0fd1dcb0b0c0c0fd1fdfb5f78f47f48fb7c0f7ac0b0e2c0c0f7ab0b01b71b81b81b71b65ba1ba5b61f3dfd22bb11b1,0xfbbfbc1f421fbd1f741fd22fc0f7ac01b0b01fd111151fd111fd1111fd111f181e2b01c01e15f815fd11215515b05c051151f1ff9a1c0b0b0c0fa811fd1cc1b0,0xc01c0fb11f7711f491c0f7a1b0e0c0]) c l8 n8
  have n9:24=rd9.length:=by decide +kernel
  have l10:=lSF2 rd10 24 rx9 (dH rP 59 26 [0xbce2f7ef7ebcf7ef04bcf7ebcfd102bcc0bcf7ebcf7ebcf7ebcf4cbcfd0fcbcf7fbcfc1bcc0bcf24bcf12bcf4df25f26f13fc4fc5c0c0f27f14f05f15f06dfc0,0xc0f16d9f4ef08f17f18c0f85c0]) c l9 n9
  exact lSr2 rB l10

def T_raw:=18424225732842533040
def wit:Circuit:=⟨[⟨.not,[0]⟩,⟨.and,[3,5]⟩,⟨.and,[4,5]⟩,⟨.or,[2,8]⟩,⟨.or,[1,8]⟩,⟨.and,[6,2]⟩,⟨.and,[3,4]⟩,⟨.or,[11,12]⟩,⟨.or,[12,9]⟩,⟨.and,[13,10]⟩,⟨.not,[15]⟩,⟨.and,[16,14]⟩,⟨.or,[17,7]⟩],18⟩
theorem wit_legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxHeartbeats 0 in
theorem wit_ok:∀ x:Fin 6 → Bool,wit.eval (List.ofFn x)=fO T_raw x:=wOK wit_legal (by decide +kernel)
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) 13:=⟨wit,wit_legal,by decide,wit_ok⟩
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) t):13 ≤ t:=by
  by_contra! hlt;exact tS2 (T:=T_raw) (Tp:=rT) (V:=13) (p0:=4) (p1:=6) (p2:=7) (p3:=31) (by decide +kernel) (by decide +kernel) rB (by change Lw true rR rT 11;exact rL) h hlt
end PEqualNP.Outside.V_meta_129313__k13
theorem PEqualNP.Outside.V_meta_129313__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18424225732842533040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18424225732842533040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_129313__k13.upper, PEqualNP.Outside.V_meta_129313__k13.lower⟩
