import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127052__k13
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
theorem zS {u R T E R' E' G d L vs flip l} (w:Nat) (_hB:bOK T R E=true) (hB':bOK G R' E'=true) (hL:Lw u R' G L) (hl:∀ s∈l,SP u R T s) (h:hU u R T R' G d vs w flip=true:=by decide +kernel):∀ s∈(d,L,vs,flip)::l,SP u R T s:=zC (mS (w:=w) _hB hB' hL h) hl
theorem mTP2 {u R T} {Z:List SD} {C:List (Nat×List (Nat×Nat×Nat))} {mts xts:List Nat} (hZ:∀ s∈Z,SP u R T s) (hC:C.all (fun c=>Nat.blt c.1 Z.length)=true:=by decide +kernel) (hp:gp T (C.map (mC u Z),[],[[]],mts,xts)=true:=by decide +kernel):TP u R T (C.map (mC u Z),[],[[]],mts,xts):=mTP (cG hZ hC) hp
theorem mDC2 {u R T E t} (hB:bOK T R E=true) (ht:TP u R T t) (n0 blkM M N pow2N repM allM:Nat) (PM QM:List Nat) (C16:List (List fB)) (K16:List (List KwM)) (h1:C16=t16 t.cuts:=by rfl) (h2:K16=t16 (t.kws.map mK):=by rfl) (hc:jX t n0 n0 blkM M N pow2N repM allM PM QM=true:=by decide +kernel):DC u R T E t n0 n0 blkM M N pow2N repM allM PM QM C16 K16:=h1 ▸ h2 ▸ mDC hB ht hc
theorem lSF2 {u R T E t k next n0 n1 blkM M N pow2N repM allM PM QM cuts kwms} (Wpart:List (List Nat)) (nl:Nat) (nx:List (List (List Nat))) (hs:List Nat) (hC:DC u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms) (hI:LN u T k next) (hnl:nl=next.length:=by rfl) (hnx:nx=t16 next:=by rfl) (h:fw u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs=true:=by decide +kernel):LN u T (k+1) Wpart:=lSF hs hC hI hnl hnx h
theorem lSr2 {u R T E K W'} (hB:bOK T R E=true) (hI:LN u T K W') (h:W'.contains (R.map xN)=true:=by decide +kernel):Lw u R T (K+1):=lSr hB hI h
theorem zE {u R T E R' E' G d L vs flip l} (src dst:Nat) (_hB:bOK T R E=true) (hB':bOK G R' E'=true) (hL:Lw u R' G L) (hl:∀ s∈l,SP u R T s) (h:gl u R T R' G d vs src dst flip=true:=by decide +kernel):∀ s∈(d,L,vs,flip)::l,SP u R T s:=zC (mEq (src:=src) (dst:=dst) _hB hB' hL h) hl


def y0:=0xf0f0f0f0f0f0f0f0
def y1:=0xcccccccccccccccc
def y2:=0xff00ff00ff00ff00
def y3:=0xaaaaaaaaaaaaaaaa
def y4:=0xffff0000ffff0000
def y5:=0xffffffff00000000
def y6:=0xf0f00000f0f0
def y7:=0xf0f0f0f00000000
def y8:=0xeeeeeeeeeeeeeeee
def y9:=0xff00ff0000000000
def ya:=0x5555555500000000
def yb:=0xcc00cc00cc00cc
def yc:=0xfafafafafafafafa
def yd:=0x3030303030303030
def ye:=0xf000f000f000f00
def yf:=0xeaeaeaeaeaeaeaea
def yg:=0xffffff00ffffff00
def yh:=0xc0c0c0c0c0c0c0c0
def yi:=0xf0f00000f0f00000
def yj:=0xffffccccffffcccc
def yk:=0xafafafafaaaaaaaa
def yl:=0xaaeeaaeeaaeeaaee
def ym:=0xff30ff30ff30ff30
def yn:=0xfff0fff0fff0fff0
def yo:=0x5500550055005500
def yp:=0xffffaaaaffffaaaa
def yq:=0xf000f000f000f000
def yr:=0xcc00cc00cc00cc00
def yt:=0xc8c8c8c8c8c8c8c8
def yu:=0xf000f000f000f0
def yv:=0xcccc0000cccc
def yw:=0xffccffccffccffcc
def yx:=0xcccccc00cccccc00
def yy:=0xaaaafafaaaaafafa
def yz:=0x5050505050505050
def yA:=0x4444444444444444
def yB:=0xccccfcfcccccfcfc
def yC:=0xfafa0000fafa
def yD:=0xcccc0c0ccccc0c0c
def yE:=0xfff0fff0f0f0f0f0
def yF:=0xfafaeaeafafaeaea
def yG:=0xf030f030f030f030
def yH:=0x3333222233332222
def yI:=0xff00fff0ff00fff0
def yJ:=0xf000f000ff00ff00
def yK:=0xf0f0f000f0f0f000
def yL:=0x3232323232323232
def yM:=0xc0c0c0c0c0c0c0c
def yN:=0xfcfcfcfcfcfcfcfc
def yO:=0xccc0ccc0ccc0ccc0
def yP:=0xf0f0c0c0f0f0c0c0
def yQ:=0x2222222222222222
def yR:=0xfff00000fff0
def yS:=0xa0a0a0a0a0a0a0a
def yT:=0xcf00cf00cf00cf00
def yU:=0x3300330033003300
def yV:=0x5510551055105510
def yW:=0xfffff0f0fffff0f0
def yX:=0xc0c00000c0c0
def yY:=0x5550555055505550
def yZ:=0x3330333033303330
def y00:=0x505050500000000
def y01:=0xffff0f0f00000000
def y02:=0x5500555055005550
def y03:=0xffaaffaaffaaffaa
def y04:=0xffaaffaaaaaaaaaa
def y05:=0xaa00aa00aa00aa
def y06:=0xf0000000f0
def y07:=88304527626320
def y08:=0xff00fff00000f0f0
def y09:=0xaaaaeeeeaaaaeeee
def y0a:=0xe0e0e0e0e0e0e0e0
def y0b:=0xee00ee00ee00ee
def y0c:=0xf0f0f000ffffff00
def y0d:=0x5555550055555500
def y0e:=0x5555444455554444
def y0f:=0xffff0c0cffff0c0c
def y0g:=0x3333330033333300
def y0h:=0xa0a0a0a0a0a0a0a0
def y0i:=0xfcf0fcf0fcf0fcf0
def y0j:=52982716575792
def y0k:=0xf0c0f0c0f0c0f0c0
def y0l:=0xccc0ccc0ccc0ccc
def y0m:=0xfaaafaaafaaafaaa
def y0n:=0xffff00ccffff00cc
def y0o:=0xff000000ff000000
def y0p:=0xff00ff30ff00ff30
def y0q:=0xfcfc0000fcfc
def y0r:=0xaaaaeaeaaaaaeaea
def y0s:=0xaa00aa00aa00aa00
def y0t:=0xaf00af00aa00aa00
def y0u:=0xffffc0c0ffffc0c0
def y0v:=0xbabababababababa
def y0w:=0x505151500000000
def y0x:=0xfa00fa00fa00fa00
def y0y:=0xcc00ccc0cc00ccc0
def y0z:=0xffc0ffc0ffc0ffc0
def y0A:=0xff33ff3300000000
def y0B:=0xff00cc00ff00cc
def y0C:=0xc0ccc0ccc0ccc0cc
def y0D:=0xfaaafaaaffaaffaa
def y0E:=0x1010101010101010
def y0F:=0x1515151500000000
def y0G:=0xf0f0a0a0f0f0a0a0
def y0H:=0x88cc88cc88cc88cc
def y0I:=0x3f3f3f3f00000000
def y0J:=0x2a2a2a2a2a2a2a2a
def y0K:=0xfcccfcccfcccfccc
def y0L:=0xf0c0f0c0f0c0f0c
def y0M:=0xcccc8888cccc8888
def y0N:=0xcccccc0ccccccc0c
def y0O:=0xfcc0fcc0fcc0fcc
def y0P:=0x4444545444445454
def y0Q:=0xfcf0fcf00cc00cc
def y0R:=0xf000f0000000000
def y0S:=0xaaa0aaa0aaa0aaa0
def y0T:=0xee00ee00ee00ee00
def y0U:=876173328588
def y0V:=0xff000000ff00
def y0W:=0xffffc8c8ffffc8c8
def y0X:=0xccccdcdcccccdcdc
def y0Y:=0xcc00fcf0cc00fcf0
def y0Z:=0x5544554455445544
def y10:=0x5511551100000000
def y11:=0xffffafafaaaaaaaa
def y12:=0xf000ff00ff00
def y13:=0xaa22aa22aa22aa22
def y14:=0xfff0fff000000000
def y15:=0xcccc0000cccc0000
def y16:=0xf0fcf0fcf0fcf0fc
def y17:=0x3232222232322222
def y18:=0xfafac8c8fafac8c8
def y19:=0xf00fff00f00fff0
def y1a:=0xfafa0000fafa0000
def y1b:=0x5500550000000000
def y1c:=0xddccddccddccddcc
def y1d:=0xfcfcf0f0fcfcf0f0
def y1e:=0xccccc0c0ccccc0c0
def y1f:=0xfff00000fff00000
def y1g:=0x303030f0303030f0
def y1h:=0xc8c80000c8c8
def y1i:=0xaaffaaeeaaffaaee
def y1j:=0xafafafaf00000000
def y1k:=0xeeeeaeaeeeeeaeae
def y1l:=0x3c3c3c3c3c3c3c3c
def y1m:=0xcfcfcfcf00000000
def y1n:=0xffff0f00ffff0f00
def y1o:=0xb0b0b0b0b0b0b0b0
def y1p:=0xecececececececec
def y1q:=0xaaaa0000aaaa
def y1r:=0xf0f0c0c0f0f0c0c
def y1s:=0x3333000033330000
def y1t:=0x30f030f030f030f0
def y1u:=0xafefafefaaeeaaee
def y1v:=0x5550555050505050
def y1w:=0x500050005000500
def y1x:=0xc000c000c000c0
def y1y:=0xf0f03030f0f03030
def y1z:=0xffffff0000000000
def y1A:=0x3300333033003330
def y1B:=0xcfcccfcccfcccfcc
def y1C:=0xf2f2f2f2f2f2f2f2
def y1D:=0x8888888888888888
def y1E:=0xf0faf0faf0faf0fa
def y1F:=0xffcc0000ffcc
def y1G:=0xff000000ff0000
def y1H:=0xf0f00000f0f0000
def y1I:=0xaf00af00af00af00
def y1J:=0xeeee0000eeee
def y1K:=0x8888c8c88888c8c8
def y1L:=0xfafafa00fafafa00
def y1M:=0x5500f5f05500f5f0
def y1N:=0x3f3f3f3f30303030
def y1O:=0xff10ff10ff10ff10
def y1P:=0xffc0ffc0c0c0c0c0
def y1Q:=0xfabafabafabafaba
def y1R:=0xff30ff3030303030
def y1S:=0xeeaaeeaaeeaaeeaa
def y1T:=0xf0c0f0c0ffccffcc
def y1U:=0xff000f00ff000f00
def y1V:=0x50005000500050
def y1W:=0xcc88cc88cc88cc88
def y1X:=0xd0d0d0d0d0d0d0d0
def y1Y:=0xa0f0a0f0a0f0a0f0
def y1Z:=0xc0f0c0f0c0f0c0f0
def y20:=0x8888cccc8888cccc
def y21:=0x5555000055550000
def y22:=0xe0e0e0e0e0e0e0e
def y23:=0xf300f300f300f300
def y24:=0x5500555000005050
def y25:=0x5510551000000000
def y26:=0xaaaaaafaaaaaaafa
def y27:=0xeeee0e0eeeee0e0e
def y28:=0xffffcf00ffffcf00
def y29:=0xf0ff0000f0ff0000
def y2a:=0xfafafaaafafafaaa
def y2b:=0xffffeeeeffffeeee
def y2c:=0x3333303033333030
def y2d:=0xf0f0f000f0f0f00
def y2e:=0xa8a8a8a8a8a8a8a8
def y2f:=0xff0aff0aff0aff0a
def y2g:=0xdd00dd00dd00dd00
def y2h:=0xeecceecceecceecc
def y2i:=0xfc00fc00fc00fc00
def y2j:=0xffffcc00ffffcc00
def y2k:=0x33ff000033ff0000
def y2l:=0xff00ffccff00ffcc
def y2m:=0xefefefefeaeaeaea
def y2n:=0x5510551010101010
def y2o:=0xfaeafaeaffeeffee
def y2p:=0xf0ffc0ccf0ffc0cc
def y2q:=0x2222323222223232
def y2r:=0xf0a0f0a0a0a0a0a
def y2s:=0x5050500055555500
def y2t:=0xfafafaaaffffffaa
def y2u:=0xf0f0fff00000000
def y2v:=0xfcfcfcccfcfcfccc
def y2w:=0xfa32fa32fa32fa32
def y2x:=0xffff0e0effff0e0e
def y2y:=0xeeeeee00eeeeee00
def y2z:=0xf5f0f5f0f5f0f5f0
def y2A:=0xaafaaafaaafaaafa
def y2B:=0xff30ff3000000000
def y2C:=0xeaeeeaeeeaeeeaee
def y2D:=0xcccc8c8ccccc8c8c
def y2E:=0xffccff0cffccff0c
def y2F:=0xff00fff000000000
def y2G:=0xfffffff0f0f0f0f0
def y2H:=0x3f003f003f003f00
def y2I:=0xfffff000fffff000
def y2J:=0xfff0fff00000000
def y2K:=0xdcdcdcdcdcdcdcdc
def y2L:=0xf4f4f4f4f4f4f4f4
def y2M:=0x4c4c4c4c4c4c4c4c
def y2N:=0xaaa0aaa0aaa0aaa
def y2O:=0x50f050f050f050f0
def y2P:=0x8a8a8a8a8a8a8a8a
def y2Q:=0xbbaabbaabbaabbaa
def y2R:=0xa2a0a2a0a2a0a2a
def y2S:=0xff22ff22ff22ff22
def y2T:=0xfc00fc00fc00fc
def y2U:=0xf0f0fafaf0f0fafa
def y2V:=0xaaaa0000aaaa0000
def y2W:=0x44004400440044
def y2X:=0xaaaaaaeeaaaaaaee
def y2Y:=0xa0a0e0e0a0a0e0e
def y2Z:=0xeeeeaaaaeeeeaaaa
def y30:=0xcc00ff00cc00ff00
def y31:=0xff0cff0cff0cff0c
def y32:=0x323222ea323222ea
def y33:=0xeeee2e2eeeee2e2e
def y34:=0x1515151510101010
def y35:=0x3737373732323232
def y36:=0xff32ff3232323232
def y37:=0xaaff88ccaaff88cc
def y38:=0xffeaffeaeaeaeaea
def y39:=0x5040504055445544
def y3a:=0x500555005005550
def y3b:=0xf0f0fff000000f0
def y3c:=0xcccc3c3ccccc3c3c
def y3d:=0xff00ffc00000c0c0
def y3e:=0xaaaababaaaaababa
def y3f:=0x5500555000000000
def y3g:=0xf010f010f010f010
def y3h:=0xe0e00000e0e0
def y3i:=0x5555040455550404
def y3j:=0xeee0eee0eee0eee
def y3k:=0x5555050500000000
def y3l:=55190329766450
def y3m:=0xfffafffafafafafa
def y3n:=0xf0a0f0a0ffaaffaa
def y3o:=0x5000500055005500
def y3p:=0xc000c000ff00ff00
def y3q:=0xef00ef00ef00ef00
def y3r:=0xfcfc0c0cfcfc0c0c
def y3s:=0xaa20aa20aa20aa20
def y3t:=0xcf00cf0000000000
def y3u:=0xffcc0f0cffcc0f0c
def y3v:=0xaa00aaa0aa00aaa0
def y3w:=0xfaeafaeafaeafaea
def y3x:=0xf0fc0000f0fc
def y3y:=0xfff3fff3f0f0f0f0
def y3z:=0xfcf0fcf00000000
def y3A:=0x3300f3f03300f3f0
def y3B:=0xf0f3f3f00000000
def y3C:=0xfff0ff30fff0ff30
def y3D:=0xccccccfcccccccfc
def y3E:=0xffffffaaaaaaaaaa
def y3F:=0x3330333030303030
def y3G:=0xffeeffeeffeeffee
def y3H:=0xffff00f0ffff00f0
def y3I:=0xff44ff44ff44ff44
def y3J:=0xffff4444ffff4444
def y3K:=0xffff5050ffff5050
def y3L:=0x3322332233223322
def y3M:=0xf0a0f0a0f0a0f0a0
def y3N:=0xffaaffaa00000000
def y3O:=0xffff5500ffff5500
def y3P:=0xff00aa00ff00aa
def y3Q:=0x30003000300030
def y3R:=0xffff3030ffff3030
def y3S:=0xffccffcc00000000
def y3T:=0x5454545454545454
def y3U:=0x5f4c5f4c5f4c5f4c
def y3V:=0xaa88aa88aa88aa88
def y3W:=0xaaaaaa00aaaaaa00
def y3X:=0xaa00aaaaaa00aaaa
def y3Y:=0xccffccccccffcccc
def y3Z:=0x2200220022002200
def y40:=0xa0aaa0aaa0aaa0aa
def y41:=0xeac0eac0eac0eac0
def y42:=0x7777000077770000
def y43:=0xdddd0000dddd0000
def y44:=0xaaaa2222aaaa2222
def y45:=0xf0f000c0f0f000c
def y46:=0xa0a0a0e0a0a0a0e
def y47:=0xa0e0a0e0a0e0a0e
def y48:=0x5555004455550044
def y49:=0xeeee0000eeee0000
def y4a:=0xff330000ff330000
def y4b:=0xff33ff00ff33ff00
def y4c:=0xcccccc00cccccc
def y4d:=0xffccf0c0ffccf0c0
def y4e:=0xff33f030ff33f030
def y4f:=0xfc00f000fc00f000
def y4g:=0xfcfc0000fcfc0000
def y4h:=0xc000c000c000c00
def y4i:=0xc000c000c000c
def y4j:=0xf3f30000f3f30000
def y4k:=0xf3f0f3f0f3f0f3f0
def y4l:=0xff00cc00ff00cc00
def y4m:=0xff00f000ff00f0
def y4n:=0xf0fff0f0f0fff0f0
def y4o:=0xee00eee0ee00eee0
def y4p:=0xaaaafaaaffaaffaa
def y4q:=0x3737222237372222
def y4r:=0xc8c8d8d8c8c8d8d8
def y4s:=0xfa30fa30fa30fa30
def y4t:=0x3f3f3f3f32323232
def y4u:=0x323232fa323232fa
def y4v:=0xd0c0d0c0ddccddcc
def y4w:=0xef00ef00ea00ea00
def y4x:=0xfcfc3c3cfcfc3c3c
def y4y:=0x7530753030303030
def y4z:=0x5010501055105510
def y4A:=0xcc00fc30cc00fc30
def y4B:=0x330033f0330033f0
def y4C:=0xafefafefaaaaaaaa
def y4D:=0x545054500440044
def y4E:=0xc00ccc00c00ccc0
def y4F:=0xafafafffaaaaaaaa
def y4G:=0xf0fcfcf0000c0c0
def y4H:=0xf0f5f5f00005050
def y4I:=0x1100111011001110
def y4J:=0xeee0eee0eee0eee0
def y4K:=0x1f1f1f1f00000000
def y4L:=0xfef0fef00ee00ee
def y4M:=0xf0f0e0e0f0f0e0e0
def y4N:=0xeeeefefeeeeefefe
def y4O:=0x4444f4f44444f4f4
def y4P:=0xffc8ffc8c8c8c8c8
def y4Q:=0xff32ff32ff32ff32
def y4R:=0xff00fffa0000fafa
def y4S:=0xdcdc0000dcdc
def y4T:=0xcc00dc50cc00dc50
def y4U:=0xff00ff5000005050
def y4V:=0x7030703070307030
def y4W:=0xf0f000c0f0f000c0
def y4X:=0xf0f0f030f0f0f030
def y4Y:=0xfff0ccc0fff0ccc
def y4Z:=0xf000f030f000f030
def y50:=0xeeeaeeeaeeeaeeea
def y51:=0x10f010f010f010f0
def y52:=0xea00ea00ea00ea00
def y53:=0xea00ea00ea00ea
def y54:=0xf030f030ff30ff30
def y55:=0xff00ff3000003030
def y56:=0xfcf0cc00fcf0cc00
def y57:=0xff00ff50ff00ff50
def y58:=0x4400545044005450
def y59:=0xffbbffbbaaaaaaaa
def y5a:=0xa0a2a2a0a0a2a2a
def y5b:=0xeaea0000eaea
def y5c:=0xffffafafffffaaaa
def y5d:=0xf000ff00f000ff0
def y5e:=0x1110111011101110
def y5f:=0x5550555000000000
def y5g:=0xffaafffaaaaafafa
def y5h:=0xc0c0ccc0c0c0ccc
def y5i:=0xcc00ccc00000c0c0
def y5j:=0x3300333000003030
def y5k:=0xaa00fa00aa00fa
def y5l:=0xff00ffc0ff00ffc0
def y5m:=0x5500551055005510
def y5n:=0xccc0ccc00cc00cc
def y5o:=0xfcccfcccffccffcc
def y5p:=0xccc0ccc0c0c0c0c0
def y5q:=0xfa00fa00fa00fa
def y5r:=0x4040404040404040
def y5s:=0xff50ff50ff50ff50
def y5t:=0x5010501050105010
def y5u:=0xff0fff0f00000000
def y5v:=0xffaa0000ffaa
def y5w:=0xffffffaaffffffaa
def y5x:=0xcc0ccc0ccc0ccc0c
def y5y:=0xaeaeaeaeaeaeaeae
def y5z:=0xf3c0f3c0f3c0f3c0
def y5A:=0xfc30fc30fc30fc30
def y5B:=0xc0cfcfc0c0cfcfc
def y5C:=0xfcfcfc00fcfcfc00
def y5D:=0xffff0f0cffff0f0c
def y5E:=0xffffffccffffffcc
def y5F:=0xfafefafefafefafe
def y5G:=0xa0e0a0e0a0e0a0e0
def y5H:=0xccf0fc00ccf0fc
def y5I:=0xff00ff00ff00ff0
def y5J:=0xaaaafffaaaaafffa
def y5K:=0xcc00fc00cc00fc
def y5L:=0xfff00000f0f0
def y5M:=0x5000500050005000
def y5N:=0xcececececececece
def y5O:=0xeafaeafaeafaeafa
def y5P:=0xf200f200f200f2
def y5Q:=0xec00ec00ec00ec
def y5R:=0xa0eca0eca0eca0ec
def y5S:=0xffa0ffa0ffa0ffa0
def y5T:=0xf050f050f050f050
def y5U:=0xaa0aaa0aaa0aaa0a
def y5V:=0xcceecccccceecccc
def y5W:=0xf0f0f0faf0f0f0fa
def y5X:=0x3030323230303232
def y5Y:=0xfaf0fafafaf0fafa
def y5Z:=0xaa000000aa0000
def y60:=730144440490
def y61:=0xeeeecccceeeecccc
def y62:=0xffaaff00ffaaff00
def y63:=0xff00ffaaff00ffaa
def y64:=0xaaaa8888aaaa8888
def y65:=0xcfcfcccccfcfcccc
def y66:=0xf0f2f0f2f0f2f0f2
def y67:=0xfdf0fdf0fdf0fdf0
def y68:=0x202020202020202
def y69:=9570295239278626
def y6a:=0xfaf0faf0faf0faf0
def y6b:=0xfdfdf0f0fdfdf0f0
def y6c:=0x2a0a2a0a2a0a2a0a
def y6d:=0xa000a000a000a000
def y6e:=0x5f005f005f005f00
def y6f:=0x44cc44cc44cc44cc
def y6g:=0x88aa88aa88aa88aa
def y6h:=0xaaee0000aaee0000
def y6i:=0xffbb0000ffbb0000
def y6j:=0xaaeeaaaaaaeeaaaa
def y6k:=0xffbbaaaaffbbaaaa
def y6l:=0xcc000000cc0000
def y6m:=0xfcfcfc00fcfcfc
def y6n:=0xfc00fcfcfc00fcfc
def y6o:=0xff0c0c0cff0c0c0c
def y6p:=0xfcf00000fcf00000
def y6q:=0xfcf00000fcf0
def y6r:=0x33cc33cc33cc33cc
def y6s:=0x33ff30f033ff30f0
def y6t:=0xccffcc00ccffcc
def y6u:=0xffcc00ccffcc00cc
def y6v:=0xf000f0c0f000f0c
def y6w:=0xf300f000f300f000
def y6x:=0xccc0fff0ccc0fff0
def y6y:=0xfcfcfcf0fcfcfcf0
def y6z:=0xffcc0000ffcc0000
def y6A:=0xffccff00ffccff00
def y6B:=0x3300ff003300ff00
def y6C:=0xff003300ff003300
def y6D:=0xf3f3f0f0f3f3f0f0
def y6E:=0xff00f000ff00f000
def y6F:=0xfff0f0f0fff0f0f0
def y6G:=0xcccc00cccccc00cc
def y6H:=0xcc00cccccc00cccc
def y6I:=0x505f5f50000f0f0
def y6J:=0x505d5d50000c0c0
def y6K:=0xcdcddd00cdcddd00
def y6L:=0xfafaea00ffffff00
def y6M:=0xaf00ef00aa00ea00
def y6N:=0x505cdcd0000c8c8
def y6O:=0x505373700003232
def y6P:=0xafff8fcfaaff88cc
def y6Q:=0x1515f5f50000f0f0
def y6R:=0xffffefefeaeaeaea
def y6S:=0x3f303f3030303030
def y6T:=0xf5f0f5f0f0f0f0f0
def y6U:=0xfabafabaffbaffba
def y6V:=0xafccafccaaccaacc
def y6W:=0xff00ccc00000c0c0
def y6X:=0xfa00ea00ff00ff00
def y6Y:=0xfafaea00fafaea00
def y6Z:=0xf5f0f5f1f0f0f0f0
def y70:=0xafafefefaaaaeaea
def y71:=0x505454500004040
def y72:=0xafafbfbfaaaababa
def y73:=0x505151500001010
def y74:=0xff00cfc00000c0c0
def y75:=0x5000505055005550
def y76:=0xafafafffaaaaaafa
def y77:=0x505055500000050
def y78:=0xeaeaeaaaeeeeeeaa
def y79:=0xfa10fa10fa10fa10
def y7a:=53807350296816
def y7b:=0xffe0ffe0e0e0e0e0
def y7c:=0xff10ff1010101010
def y7d:=18622978199792
def y7e:=0xee00fef0ee00fef0
def y7f:=0xf0e0f0e0ffeeffee
def y7g:=0xeeeeee0eeeeeee0e
def y7h:=0xffb0ffb0b0b0b0b0
def y7i:=0xf040f040ff44ff44
def y7j:=0xffc80000ffc8
def y7k:=0xfafafa32fafafa32
def y7l:=0xfa00fa32fa00fa32
def y7m:=0xfafacacafafacaca
def y7n:=0xcc00ccc8cc00ccc8
def y7o:=0xf0a0ffaaffaa
def y7p:=0xf0f0f0a0ffffffaa
def y7q:=0x8fcf8fcf88cc88cc
def y7r:=0xfcccf888fcccf888
def y7s:=0xf333f222f333f222
def y7t:=0xccc0ddd0ccc0ddd0
def y7u:=0x333f222a333f222a
def y7v:=0xfff0ffa0f0f0a0a0
def y7w:=0xfff0faf00ff00aa
def y7x:=0xea00ea00ff00ff00
def y7y:=0x1510151015101510
def y7z:=0xeaeafafaeaeafafa
def y7A:=0xeaea0a0aeaea0a0a
def y7B:=0xfc00fc00fc00fc0
def y7C:=0xf0c0f0c0ffc0ffc0
def y7D:=0xfcf0fcf00c000c0
def y7E:=0xc0c3c3c0c0c3c3c
def y7F:=0x5540554040404040
def y7G:=0xaaffaaaeaaffaaae
def y7H:=0xffbaffbababababa
def y7I:=0x4500450045004500
def y7J:=0xffbaffbaaaaaaaaa
def y7K:=0xf3f0f3f00300030
def y7L:=0xffff3f3f30303030
def y7M:=0xfefaeeaafefaeeaa
def y7N:=0xafbfafbfaaaaaaaa
def y7O:=0xffc0ffc0f0c0f0c0
def y7P:=0x3300f3c03300f3c0
def y7Q:=0x5544555455445554
def y7R:=0xf0c0ffccffcc
def y7S:=0xcc00ccffccffcc
def y7T:=0xf0f0f0c0ffffffcc
def y7U:=0xfafe0000fafe
def y7V:=0xffff0a0effff0a0e
def y7W:=0xf5f1f5f1f0f0f0f0
def y7X:=0xffeeffeeaaeeaaee
def y7Y:=0xfaf2aa22faf2aa22
def y7Z:=0xf0fc000cf0fc000c
def y80:=0xff3fff3ff030f030
def y81:=0xff30ff30f030f030
def y82:=0xfafaaaeafafaaaea
def y83:=0xf0f0fcf000000cc
def y84:=0xfcc0fcc00cc00cc
def y85:=0xffff0fcf00cc00cc
def y86:=0x1100515011005150
def y87:=0x3300735033007350
def y88:=0xfaffeaeefaffeaee
def y89:=0xfa00ea00fa00ea00
def y8a:=0xfff0ffc0f0f0c0c0
def y8b:=0xfff0ccc00ff00cc
def y8c:=0xfff0fcf00ff00cc
def y8d:=0x5500551100000000
def y8e:=0xfff0ccc0f0f0c0c0
def y8f:=0xfff0ff30f0f03030
def y8g:=0xf000f0c0ff00ffcc
def y8h:=0xf000fcccff00ffcc
def y8i:=0xfff03330f0f03030
def y8j:=0xccc0cfc0ccc0cfc
def y8k:=0xfcccfc0cfcccfc0c
def y8l:=0xccccdddcccccdddc
def y8m:=0x300333003003330
def y8n:=0x4444555444445554
def y8o:=0xc0ccc0cccfcccfcc
def y8p:=0xf0fff000ffffff00
def y8q:=0x5555151500000000
def y8r:=0xccccfc0cccccfc0c
def y8s:=0xf030f000f030f000
def y8t:=0xaa00aa20aa00aa20
def y8u:=0xff00ff3000000000
def y8v:=0xf0f3f3f00003030
def y8w:=0x4400444044004440
def y8x:=0xf0ff00fff0
def y8y:=0xff00fff0000000f0
def y8z:=0xfff00f00f0f00000
def y8A:=0xef00ef00ee00ee
def y8B:=0xcccc8c8ccccc8888
def y8C:=0xccccc000cccccc00
def y8D:=0x3333300033333300
def y8E:=0xc0c0c000cccccc00
def y8F:=0xfcfcfcccffffffcc
def y8G:=0xc0c0ccc000000cc
def y8H:=0x3030300033333300
def y8I:=0xfefe0000fefe
def y8J:=0xf0e0f0e0f0e0f0e0
def y8K:=0xe0eee0eee0eee0ee
def y8L:=0xeeeee0e0eeeee0e0
def y8M:=0xf4f40000f4f4
def y8N:=0xf040f040f040f040
def y8O:=0xf0f04040f0f04040
def y8P:=0xffc8ffc8ffc8ffc8
def y8Q:=0x3737373700000000
def y8R:=0xcdcdcdcd00000000
def y8S:=0xfac8fac8fac8fac8
def y8T:=0xfafa0a0afafa0a0a
def y8U:=0x3332333233323332
def y8V:=0xfffa0000fffa
def y8W:=0xcdcccdcccdcccdcc
def y8X:=0x3333323233333232
def y8Y:=0xccccfefeccccfefe
def y8Z:=0xcccc0404cccc0404
def y90:=0xff00fffaff00fffa
def y91:=0xffff050500000000
def y92:=0x8ccc8ccc8ccc8ccc
def y93:=0xcc8ccc8ccc8ccc8c
def y94:=0x50005000ff00ff00
def y95:=0x1050105010501050
def y96:=0x5040504050405040
def y97:=0x4050405040504050
def y98:=0x5050404050504040
def y99:=0x5050500050505000
def y9a:=0xff50ff5050505050
def y9b:=0x3070307030703070
def y9c:=0xc0d0c0d0c0d0c0d0
def y9d:=0xffff0f0affff0f0a
def y9e:=0xffaafffaffaafffa
def y9f:=0xffaa0f0affaa0f0a
def y9g:=0xf0f0f0a0f0f0f0a0
def y9h:=0xf0f00050f0f00050
def y9i:=0xfffafffaf0f0f0f0
def y9j:=0xd0c0d0c0d0c0d0c0
def y9k:=0xd5c0d5c0d5c0d5c0
def y9l:=0x7530753075307530
def y9m:=0x3030707030307070
def y9n:=0xc0c0d0d0c0c0d0d0
def y9o:=0xf000f050f000f050
def y9p:=0xffeaffeaffeaffea
def y9q:=0x1500150015001500
def y9r:=0xffffeaeaffffeaea
def y9s:=0x5540554055405540
def y9t:=0x5555404055554040
def y9u:=0xbfbfbfbfaaaaaaaa
def y9v:=0x3f303f303f303f30
def y9w:=0xcfc0cfc0cfc0cfc0
def y9x:=0x3f3f3f003f3f3f00
def y9y:=0x5554555455545554
def y9z:=0xfffc0000fffc
def y9A:=0xffff000cffff000c
def y9B:=0xff000c00ff000c
def y9C:=0xf3f3f300f3f3f300
def y9D:=0xff300000ff30
def y9E:=0x30ff000030ff0000
def y9F:=0xcfcfcf00cfcfcf00
def y9G:=0xf0ccf0ccf0ccf0cc
def y9H:=0xf3f0f3f00000000
def y9I:=0xffccfffcffccfffc
def y9J:=0xf0f0f0c0f0f0f0c0
def y9K:=0xffffaaeeffffaaee
def y9L:=0xaaee0000aaee
def y9M:=0xcc000c00cc000c
def y9N:=0xfff0ccc0fff0ccc0
def y9O:=0xa0a0e0e0a0a0e0e0
def y9P:=0xf000f0c0f000f0c0
def y9Q:=0x4440444044404440
def y9R:=93802085766480
def y9S:=0xffffccc0ffffccc0
def y9T:=0x5555555055555550
def y9U:=0xccccccc0ccccccc0
def y9V:=0x3333333033333330
def y9W:=0xccccfffcccccfffc
def y9X:=0xcccc000ccccc000c
def y9Y:=0xffffcc0cffffcc0c
def y9Z:=0x5555005055550050
def ya0:=0xffafffafaaaaaaaa
def ya1:=0xf0fff000f0fff000
def ya2:=0xcc00fc00cc00fc00
def ya3:=0x3300f3003300f300
def ya4:=0xffaaafaaffaaafaa
def ya5:=0xffcccfccffcccfcc
def ya6:=0xccc0cc00ccc0cc
def ya7:=0xefefefefeeeeeeee
def ya8:=0x4040404044444444
def ya9:=0xfffff000ffffff00
def yaa:=0xa0a0a0f0a0a0a0f0
def yab:=0x5555550000000000
def yac:=0xc0c0c0f0c0c0c0f0
def yad:=0xffeeffeeeeeeeeee
def yae:=0x44004444444444
def yaf:=0xffffffaaffffaaaa
def yag:=0xfff00000f0f00000
def yah:=0xfefefefefefefefe
def yai:=0x1100110011001100
def yaj:=0xbb00bb00bb00bb00
def yak:=0xfffafffafffafffa
def yal:=0xfffffafafffffafa
def yam:=0x8c8c8c8c8c8c8c8c
def yan:=0xf0a0f0a0f0a0f0a
def yao:=0xf0f0a0a0f0f0a0a
def yap:=0xc000c000c000c000
def yaq:=0xfffcfffcfffcfffc
def yar:=0x300030003000300
def yas:=0xfffffcfcfffffcfc
def yat:=0xc0c00000c0c
def yau:=0x3000300030003000
def yav:=0xf0f0fcfcf0f0fcfc
def yaw:=0xfffffff0fffffff0
def yax:=0xccfcccfcccfcccfc
def yay:=0xafaaafaaafaaafaa
def yaz:=0x5555505055555050
def qn:=[y0,y2]
def q2a:=[y1,y0]
def q5:=[y0,y2,y4]
def q6:=[y0,y2,y5]
def q9:=[y2,y4,y5]
def qa:=y1::qn
def qe:=[y1,y0,y4]
def qv:=y3::q2a
def q0l:=y3::qn
def q0J:=[y0,y2,yw]
def q16:=[y2,yE,y4]
def q1d:=[y0,y4,y5]
def q1l:=[y2,y4,yj]
def q1v:=[y3,y1,y2]
def q2B:=[y1,y8,y0]
def q2D:=[y1d,y2,y4]
def q0:=y0::q9
def q1:=y1::q5
def q2:=y1::q6
def q3:=y3::qa
def qf:=[y1,y0,y9,y2]
def ql:=y0::q1l
def qm:=[y0,ym,y4,y5]
def qo:=y1::q1d
def qs:=[y0,yc,y2,y5]
def qu:=[y0,y9,y2,y4]
def qz:=y1::y8::qn
def qB:=[y1,y0,ym,y4]
def qE:=[y3,y1,y2,y4]
def qF:=y1::yi::qn
def qK:=[y0,yF,y2,y5]
def qO:=[y1,y0,y2,y01]
def qS:=y3::qe
def qY:=[y2,y4,yj,y5]
def q06:=[y1,y0,yI,y5]
def q09:=[y2,y4,yp,y5]
def q0b:=[y0,y2,yj,y5]
def q0e:=[y2,yn,y4,y5]
def q0f:=[y0,y2,yg,y5]
def q0m:=yk::qa
def q0x:=[y1,y0,yF,y2]
def q0y:=[y1,y0,y2,yg]
def q0B:=yi::q6
def q0H:=[y0,yn,y4,y5]
def q0K:=[y1,y0,ym,y5]
def q0M:=[y1,y0,y0p,y5]
def q0Q:=y1::yf::qn
def q1b:=[y1,y0,y2,y11]
def q1c:=[y0,y1a,y2,y5]
def q1h:=[y3,y1,y2,y5]
def q1k:=[y0,y2,y1f,y5]
def q1t:=[y0,y2,y4,yg]
def q1u:=[y0,y2,y04,y4]
def q1F:=[y1,yG,y2,y5]
def q1N:=[y3,y1,y0,y5]
def q1O:=[y0,y2,y03,y5]
def q1P:=[y3,y1,yq,y0]
def q1Q:=[y1,y0,yn,y4]
def q1R:=[y0,y2,yw,y4]
def q1V:=[y1,yT,y0,y5]
def q26:=[y2,y4,yg,y5]
def q2o:=[y0,y2,y1n,y5]
def q2C:=y3::y1p::qn
def q7:=y3::q1
def q8:=y1::qu
def qb:=y1::q0
def qc:=y0::yc::q9
def qd:=y3::q2
def qg:=y1::q0B
def qh:=y1::y0::q16
def qk:=y0::q26
def qp:=y1::y8::q6
def qq:=y1::y8::q5
def qt:=y1::yJ::q5
def qw:=[y0,y2,yw,y4,y5]
def qy:=y1::q1u
def qA:=y1::yf::q5
def qC:=y1::q1t
def qI:=[y1,y0,y2,yI,y5]
def qN:=y1::yB::q6
def qP:=[y3,y1,y0,y2,y08]
def qQ:=[y1,y0,y2,yp,y5]
def qT:=yk::q1
def qX:=[y1,y0,yc,y2,y4]
def q04:=[y3,y1,y0i,y2,y4]
def q05:=y1::yT::q1d
def q07:=y3::y1::yB::qn
def q0a:=[y1,y0,y4,yg,y5]
def q0g:=[y1,yi,y0,y9,y2]
def q0h:=y3::y1::yq::qn
def q0i:=[y0,yc,y2,yp,y5]
def q0j:=y1::yf::yi::qn
def q0n:=y1::yf::q6
def q0p:=y0::yN::q9
def q0s:=[y1,y0,y2,y14,y4]
def q0v:=[y1,y0,y2,y4,y01]
def q0w:=[y1,y0,y2,y4,y0u]
def q0z:=[y0,y2,y4,y0u,y5]
def q0C:=y0::yF::q9
def q0E:=y1::yG::q5
def q0L:=y3::q0
def q0O:=[y1,y0,y2,y0A,y4]
def q0R:=y3::yy::qa
def q0S:=[y1,y0,y2,y4,y11]
def q0X:=y3::qf
def q0Y:=[y1,y0,yF,y2,y4]
def q0Z:=[y1,y0,y2,y0z,y4]
def q11:=[y0,yF,y2,yg,y5]
def q12:=[y3,y1,yT,y0,y4]
def q13:=[y3,y1,y0,y9,y4]
def q15:=[y0,y2,y0z,y4,y5]
def q17:=[y3,y1,y0,y4,yg]
def q18:=[y1,y0,y2,y4,yp]
def q1g:=[y3,y1,y0,y2,yj]
def q1m:=y3::yD::qa
def q1p:=y3::y1::q9
def q1x:=y1::y0k::q5
def q1A:=[y3,y1,y0,yN,y2]
def q1B:=[y3,y1,y0,y2,yn]
def q1C:=yl::q1
def q1K:=[y3,y1,y0,y4,y0n]
def q1L:=[y1,y0,y0x,y9,y4]
def q1M:=[y1,y0,y2,y1P,y4]
def q1S:=[yt,y0,y2,y4,y0W]
def q1T:=[y1,y0,y18,y2,y4]
def q1U:=[y1,yT,y0,y28,y5]
def q1Z:=y3::y1::y0a::qn
def q20:=y3::y1::y1X::qn
def q21:=y3::y1::y0c::qn
def q29:=[y1,y0,y2,y4,y1z]
def q2b:=y1::yK::q5
def q2g:=[y3,y1,yK,y2,y5]
def q2h:=[y3,y1,y9,y2,y4]
def q2k:=[y3,y1,y0,yg,y5]
def q2m:=[y1,y0,y2,ym,y4]
def q2n:=[y1,y0,y2,yj,yg]
def q2p:=[y1,y0,y2,yI,y4]
def q4:=y3::qb
def qi:=y1::y0::q09
def qj:=y1::y0::qY
def qr:=y1::y0::q0e
def qx:=y1::y8::q0
def qD:=y1::yq::q0
def qG:=[y1,y0,y2,y4,yW,y5]
def qH:=y1::yf::q0
def qJ:=y3::q8
def qL:=y3::y1::q1R
def qM:=[y1,y0,y2,y03,y4,y5]
def qR:=[y3,y1,y0,y2,y0f,y5]
def qU:=[y3,y1,y0,y2,y4,yW]
def qV:=y3::y1::ql
def qW:=y7::q7
def qZ:=y1::qc
def q00:=y3::y1::y0c::q5
def q01:=y1::y0::y0m::q9
def q02:=[y3,y1,y0,y0o,y2,y4]
def q03:=[y3,y1,y0,y2,y08,y4]
def q0c:=y3::y1::qm
def q0d:=y3::yD::q2
def q0k:=[y3,y1,y0,y0D,y2,y4]
def q0o:=ye::y3::qo
def q0q:=[y1,y0,y2,y4,y0n,y5]
def q0t:=[y3,y1,y0,yN,y2,y4]
def q0u:=[y3,y1,y0,y2,yn,y4]
def q0A:=ya::q7
def q0D:=y3::yO::q0
def q0F:=y3::yh::q0
def q0G:=y3::y1::qs
def q0N:=y3::qg
def q0P:=y3::yr::q1
def q0T:=[y3,y1,y0,y2,y1R,y4]
def q0V:=[y3,y1,y0,y2,y4,y0n]
def q0W:=y1::y0::y0x::q9
def q10:=y1::y0::y16::q9
def q14:=[y1,y0,y2,y4,y3K,y5]
def q19:=[y3,y1,yB,y0,y9,y2]
def q1a:=[y3,y1,y0,y2,yw,y5]
def q1e:=[y1,y0,yc,y9,y2,y4]
def q1f:=yC::y3::yt::q6
def q1i:=y3::y1::yq::q5
def q1j:=[y3,y1,y0,yN,y2,y5]
def q1n:=y3::yt::q0
def q1q:=y1::yG::q0
def q1r:=y3::yy::q2
def q1s:=y6::y7::q3
def q1w:=y3::y0Y::q2
def q1y:=y6::y3::q0m
def q1z:=y3::y1j::q1
def q1D:=y3::qt
def q1E:=y3::qh
def q1G:=yl::qb
def q22:=y1::y0::y2w::q9
def q23:=y1::y0::yc::q1l
def q24:=yY::qb
def q25:=y3::qT
def q28:=y1::y0::y9::q1l
def q2d:=y3::yh::q2
def q2f:=y6::ya::q3
def q2i:=[y3,y1,y0,y2,y2l,y4]
def q2j:=[y3,y1,y0,y2,y3m,y4]
def q2l:=y3::y1::yK::q6
def q2r:=[y3,y1,y0,y1O,y4,y5]
def q2u:=y3::y1::yP::q5
def q2v:=[y3,y1,y0,y3r,y2,y5]
def q2w:=[y3,y1,y0,y2B,ym,y4]
def q2x:=[y3,y1,y3t,yT,y0,y4]
def q2z:=y3::y1::yP::q6
def q2E:=y3::y15::q1
def q2F:=y3::y0C::q1
def q08:=y3::y1::qk
def q0r:=y3::yh::qb
def q0I:=y3::y1::yK::q0
def q0U:=y3::y1::qw
def q1o:=y1::y8::qc
def q1H:=[y3,y1,y0,y2,y4,y3H,y5]
def q1I:=yz::q4
def q1J:=[y3,y1,y0,y2,y4,y0f,y5]
def q1W:=[y3,yr,y1,y0,yI,y4,y5]
def q1X:=[y3,y1,y0,y2,ym,y4,y5]
def q1Y:=[y3,y1,y0,y2,yI,y4,y5]
def q27:=[y3,y1,y0,yc,y2,yj,y5]
def q2c:=y7::y3::qq
def q2e:=y3::yr::qb
def q2q:=y3::qx
def q2s:=y3::qZ
def q2t:=y3::qD
def q2y:=y6::y3::yr::q2
def q2A:=y3::y1::yB::q0
def s0_T:=0x1a1a1a1a1a1a1a1a
def s0_R:=[0,1,2]
def s0_E:=[(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B:bOK s0_T s0_R s0_E=true:=by decide +kernel
def s0_Z:List SD:=[]
def s0_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s0_t:Tb:=(s0_C.map (mC true s0_Z),[],[[]],[1,3,4],[0,2,5,6,7])
def s0_PM:=[2,8,16]
def s0_QM:=[1,4,32,64,128]
def s0_C16:=t16 s0_t.cuts
def s0_K16:=t16 (s0_t.kws.map mK)
def s0_P:=[[0,1,2,3]]
def s0_d_1:=[[y3,y1o],[yf,y0]]
def s0_x_1:=t16 s0_d_1
def s0_d_2:=[[y3,y8,y0],[yA,y3,y0],[y3,yh,y0],[yd,y3,y0]]
def s0_x_2:=t16 s0_d_2
def s0_d_3:=[qv]
set_option maxHeartbeats 0 in
theorem s0_L:Lw true s0_R s0_T 4:=by
  have z:∀ s∈s0_Z,SP true s0_R s0_T s:=zN
  have tp:TP true s0_R s0_T s0_t:=mTP2 z
  have c:=mDC2 s0_B tp 0 31 3 5 32 1057 32767 s0_PM s0_QM s0_C16 s0_K16
  have l1:=lSF2 s0_d_1 0 [] (dH s0_P 0 0 []) c (LN0 true s0_T 0)
  have n1:2=s0_d_1.length:=rfl
  have l2:=lSF2 s0_d_2 2 s0_x_1 (dH s0_P 2 2 [1]) c l1 n1
  have n2:4=s0_d_2.length:=rfl
  have l3:=lSF2 s0_d_3 4 s0_x_2 (dH s0_P 4 4 [291]) c l2 n2
  exact lSr2 s0_B l3

def s1_T:=0x3e3e3e3e3e3e3e3e
def s1_R:=[0,1,2]
def s1_E:=[(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B:bOK s1_T s1_R s1_E=true:=by decide +kernel
def s1_Z:List SD:=[]
def s1_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s1_t:Tb:=(s1_C.map (mC true s1_Z),[],[[]],[1,2,3,4,5],[0,6,7])
def s1_PM:=[2,4,8,16,32]
def s1_QM:=[1,64,128]
def s1_C16:=t16 s1_t.cuts
def s1_K16:=t16 (s1_t.kws.map mK)
def s1_P:=[[0,1,2,3]]
def s1_d_1:=[[y1,y1C],[y5N,y0]]
def s1_x_1:=t16 s1_d_1
def s1_d_2:=[q2B,yQ::q2a,[y1,y0,yc],yS::q2a]
def s1_x_2:=t16 s1_d_2
def s1_d_3:=[qv]
set_option maxHeartbeats 0 in
theorem s1_L:Lw true s1_R s1_T 4:=by
  have z:∀ s∈s1_Z,SP true s1_R s1_T s:=zN
  have tp:TP true s1_R s1_T s1_t:=mTP2 z
  have c:=mDC2 s1_B tp 0 7 5 3 8 4681 32767 s1_PM s1_QM s1_C16 s1_K16
  have l1:=lSF2 s1_d_1 0 [] (dH s1_P 0 0 []) c (LN0 true s1_T 0)
  have n1:2=s1_d_1.length:=rfl
  have l2:=lSF2 s1_d_2 2 s1_x_1 (dH s1_P 2 2 [1]) c l1 n1
  have n2:4=s1_d_2.length:=rfl
  have l3:=lSF2 s1_d_3 4 s1_x_2 (dH s1_P 4 4 [291]) c l2 n2
  exact lSr2 s1_B l3

def s2_T:=0x2c2c2c2c2c2c2c2c
def s2_R:=[0,1,2]
def s2_E:=[(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B:bOK s2_T s2_R s2_E=true:=by decide +kernel
def s2_Z:List SD:=[]
def s2_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s2_t:Tb:=(s2_C.map (mC true s2_Z),[],[[]],[2,3,5],[0,1,4,6,7])
def s2_PM:=[4,8,32]
def s2_QM:=[1,2,16,64,128]
def s2_C16:=t16 s2_t.cuts
def s2_K16:=t16 (s2_t.kws.map mK)
def s2_P:=[[0,1,2,3]]
def s2_d_1:=[[y1,y0a],[y2K,y0]]
def s2_x_1:=t16 s2_d_1
def s2_d_2:=[q2B,yQ::q2a,y0h::q2a,yz::q2a]
def s2_x_2:=t16 s2_d_2
def s2_d_3:=[qv]
set_option maxHeartbeats 0 in
theorem s2_L:Lw true s2_R s2_T 4:=by
  have z:∀ s∈s2_Z,SP true s2_R s2_T s:=zN
  have tp:TP true s2_R s2_T s2_t:=mTP2 z
  have c:=mDC2 s2_B tp 0 31 3 5 32 1057 32767 s2_PM s2_QM s2_C16 s2_K16
  have l1:=lSF2 s2_d_1 0 [] (dH s2_P 0 0 []) c (LN0 true s2_T 0)
  have n1:2=s2_d_1.length:=rfl
  have l2:=lSF2 s2_d_2 2 s2_x_1 (dH s2_P 2 2 [1]) c l1 n1
  have n2:4=s2_d_2.length:=rfl
  have l3:=lSF2 s2_d_3 4 s2_x_2 (dH s2_P 4 4 [291]) c l2 n2
  exact lSr2 s2_B l3

def s3_T:=0x2e2e2e2e2e2e2e2e
def s3_R:=[0,1,2]
def s3_E:=[(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s3_B:bOK s3_T s3_R s3_E=true:=by decide +kernel
def s3_Z:List SD:=[]
def s3_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s3_t:Tb:=(s3_C.map (mC true s3_Z),[],[[]],[1,2,3,5],[0,4,6,7])
def s3_PM:=[2,4,8,32]
def s3_QM:=[1,16,64,128]
def s3_C16:=t16 s3_t.cuts
def s3_K16:=t16 (s3_t.kws.map mK)
def s3_P:List (List Nat):=[]
def s3_d_2:=[qv]
set_option maxHeartbeats 0 in
theorem s3_L:Lw true s3_R s3_T 3:=by
  have z:∀ s∈s3_Z,SP true s3_R s3_T s:=zN
  have tp:TP true s3_R s3_T s3_t:=mTP2 z
  have c:=mDC2 s3_B tp 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16
  have l2:=lSF2 s3_d_2 0 [] (dH s3_P 0 0 []) c (LN0 true s3_T 1)
  exact lSr2 s3_B l2

def s4_T:=0xacacacacacacacac
def s4_R:=[0,1,2]
def s4_E:=[(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s4_B:bOK s4_T s4_R s4_E=true:=by decide +kernel
def s4_Z:List SD:=[]
def s4_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s4_t:Tb:=(s4_C.map (mC true s4_Z),[],[[]],[2,3,5,7],[0,1,4,6])
def s4_PM:=[4,8,32,128]
def s4_QM:=[1,2,16,64]
def s4_C16:=t16 s4_t.cuts
def s4_K16:=t16 (s4_t.kws.map mK)
def s4_P:List (List Nat):=[]
def s4_d_2:=[qv]
set_option maxHeartbeats 0 in
theorem s4_L:Lw true s4_R s4_T 3:=by
  have z:∀ s∈s4_Z,SP true s4_R s4_T s:=zN
  have tp:TP true s4_R s4_T s4_t:=mTP2 z
  have c:=mDC2 s4_B tp 0 15 4 4 16 4369 65535 s4_PM s4_QM s4_C16 s4_K16
  have l2:=lSF2 s4_d_2 0 [] (dH s4_P 0 0 []) c (LN0 true s4_T 1)
  exact lSr2 s4_B l2

def s5_T:=0x1818181818181818
def s5_R:=[0,1,2]
def s5_E:=[(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B:bOK s5_T s5_R s5_E=true:=by decide +kernel
def s5_Z:List SD:=[]
def s5_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s5_t:Tb:=(s5_C.map (mC true s5_Z),[],[[]],[3,4],[0,1,2,5,6,7])
def s5_PM:=[8,16]
def s5_QM:=[1,2,4,32,64,128]
def s5_C16:=t16 s5_t.cuts
def s5_K16:=t16 (s5_t.kws.map mK)
def s5_P:=[[0,9,1,2,3,4,5,6,7,8,10,11,14,12,13]]
def s5_d_2:=[[y1D,y8,y0],[y3,y1,y1C],[y3,y1,y1X],[y3,y1,y2L],[y3,y1o,y1],[y3,y1p,y0],[y2M,y3,y0],[y3,yt,y0],[yL,y3,y0],[yS,yz,y1],[y1,yf,y0],y0J::q2a,y2e::q2a,y3T::q2a,[yM,yd,y3]]
def s5_x_2:=t16 s5_d_2
def s5_d_3:=[y1D::qv,y3::q2B,yQ::qv,yA::qv,y0h::qv,[y3,y1,y0,yc],yS::qv,yz::qv,y3::yh::q2a,[y3,y1,y0,yN],yM::qv,yd::qv]
def s5_x_3:=t16 s5_d_3
def s5_d_4:=[qv]
set_option maxHeartbeats 0 in
theorem s5_L:Lw true s5_R s5_T 5:=by
  have z:∀ s∈s5_Z,SP true s5_R s5_T s:=zN
  have tp:TP true s5_R s5_T s5_t:=mTP2 z
  have c:=mDC2 s5_B tp 0 63 2 6 64 65 4095 s5_PM s5_QM s5_C16 s5_K16
  have l2:=lSF2 s5_d_2 0 [] (dH s5_P 0 0 []) c (LN0 true s5_T 1)
  have n2:15=s5_d_2.length:=rfl
  have l3:=lSF2 s5_d_3 15 s5_x_2 (dH s5_P 18 23 [0x2345678911ab0b2b3b1b1]) c l2 n2
  have n3:12=s5_d_3.length:=rfl
  have l4:=lSF2 s5_d_4 12 s5_x_3 (dH s5_P 12 13 [38780996754096]) c l3 n3
  exact lSr2 s5_B l4

def s6_T:=0x1ad81ad81ad81ad8
def s6_R:=[0,1,2,3]
def s6_E:=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s6_B:bOK s6_T s6_R s6_E=true:=by decide +kernel
def s6_Z:=[(13107,4,[3,2,0],false),(65280,4,[0,1,2],false),(43690,3,[1,3,2],false),(61680,3,[3,0,1],true),(52275,5,[0,1,2],false),(52428,3,[0,2,3],false),(255,3,[1,2,0],false),(61455,5,[0,1,2],false)]
def s6_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(1,[(1,0,1)]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(7,[(3,0,2)])]
def s6_t:Tb:=(s6_C.map (mC true s6_Z),[],[[]],[3,4,6,7,9,11,12],[0,1,2,5,8,10,13,14,15])
def s6_PM:=[8,16,64,128,512,2048,4096]
def s6_QM:=[1,2,4,32,256,1024,8192,16384,32768]
def s6_C16:=t16 s6_t.cuts
def s6_K16:=t16 (s6_t.kws.map mK)
def s6_P:=[[0,2,1,4,5,6,7,10,11,13,14,16,17,18,12,15],[8,19,20,3,9,21,22,23]]
def s6_d_3:=[[yS,y1,y1X,y2],[y2N,yz,y1,y2]]
def s6_x_3:=t16 s6_d_3
def s6_d_4:=[yS::qz,q1Z,q20,[yQ,y1,y0,yc,y2],yS::yQ::qa,yL::q0l,[y3,y1,yq,yc,y2],y0h::q3,[yz,y3,y1,yq,y2],y2O::q3,y1Y::q3,y2e::q3,y2P::q3,y2N::q3]
def s6_x_4:=t16 s6_d_4
def s6_d_5:=[y3::qz,yQ::q3,y0h::q3,[y3,y1,y0,yc,y2],yS::q3,yz::q3,y0s::q3,yo::q3,q1A,yd::q3,q0h]
def s6_x_5:=t16 s6_d_5
def s6_d_6:=[q3]
set_option maxHeartbeats 0 in
theorem s6_L:Lw true s6_R s6_T 7:=by
  have z:∀ s∈s6_Z,SP true s6_R s6_T s:=zS 0 s6_B s2_B s2_L (zS 8 s6_B s0_B s0_L (zS 1 s6_B s3_B s3_L (zS 4 s6_B s4_B s4_L (zE 1 3 s6_B s5_B s5_L (zS 2 s6_B s3_B s3_L (zS 0 s6_B s4_B s4_L (zE 2 3 s6_B s5_B s5_L (zN))))))))
  have tp:TP true s6_R s6_T s6_t:=mTP2 z
  have c:=mDC2 s6_B tp 10 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) s6_PM s6_QM s6_C16 s6_K16
  have l3:=lSF2 s6_d_3 0 [] (dH s6_P 0 0 []) c (LN0 true s6_T 2)
  have n3:2=s6_d_3.length:=rfl
  have l4:=lSF2 s6_d_4 2 s6_x_3 (dH s6_P 11 11 [30072252456]) c l3 n3
  have n4:14=s6_d_4.length:=rfl
  have l5:=lSF2 s6_d_5 14 s6_x_4 (dH s6_P 214 113 [0x10e01701b808131144212210010533b3422401009a0505330550116226133119131e10101051b431b0316b5212213b105301132267a31131105101b112261e,0x3b2b922064e0600633b612e116262e00410131b71212e0ba1310e0303004223511bb30e0452e05440503005061bc1b0b2620404262232e13]) c l4 n4
  have n5:11=s6_d_5.length:=rfl
  have l6:=lSF2 s6_d_6 11 s6_x_5 (dH s6_P 24 32 [0x780b39ab4b022b10b20b60204b722b5]) c l5 n5
  exact lSr2 s6_B l6

def s7_T:=0x2c002c002c002c0
def s7_R:=[0,1,2,3]
def s7_E:=[(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s7_B:bOK s7_T s7_R s7_E=true:=by decide +kernel
def s7_Z:=[(43690,5,[1,2,3],false)]
def s7_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s7_t:Tb:=(s7_C.map (mC true s7_Z),[],[[]],[6,7,9],[0,1,2,3,4,5,8,10,11,12,13,14,15])
def s7_PM:=[64,128,512]
def s7_QM:=[1,2,4,8,16,32,256,1024,2048,4096,8192,16384,32768]
def s7_C16:=t16 s7_t.cuts
def s7_K16:=t16 (s7_t.kws.map mK)
def s7_P:=[[0]]
def s7_d_5:=[q3]
set_option maxHeartbeats 0 in
theorem s7_L:Lw true s7_R s7_T 6:=by
  have z:∀ s∈s7_Z,SP true s7_R s7_T s:=zS 1 s7_B s5_B s5_L (zN)
  have tp:TP true s7_R s7_T s7_t:=mTP2 z
  have c:=mDC2 s7_B tp 1 8191 3 13 8192 67117057 549755813887 s7_PM s7_QM s7_C16 s7_K16
  have l5:=lSF2 s7_d_5 0 [] (dH s7_P 2 5 [61376]) c (LN0 true s7_T 4)
  exact lSr2 s7_B l5

def s8_T:=0x8f0a80008f0a8
def s8_R:=[0,1,2,3,4]
def s8_E:=[(0,2,3),(1,1,3),(2,1,5),(3,3,11),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s8_B:bOK s8_T s8_R s8_E=true:=by decide +kernel
def s8_Z:=[(2290649224,3,[4,3,2],true),(11141290,3,[1,2,4],false),(2863289685,6,[1,2,3,0],false)]
def s8_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s8_t:Tb:=(s8_C.map (mC true s8_Z),[],[[]],[3,5,7,12,13,14,15,19],[0,1,2,4,6,8,9,10,11,16,17,18,20,21,22,23,24,25,26,27,28,29,30,31])
def s8_PM:=[8,32,128,4096,8192,16384,32768,524288]
def s8_QM:=[1,2,4,16,64,256,512,1024,2048,65536,131072,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s8_C16:=t16 s8_t.cuts
def s8_K16:=t16 (s8_t.kws.map mK)
def s8_P:=[[0,2,1]]
def s8_d_5:=[q7]
set_option maxHeartbeats 0 in
theorem s8_L:Lw true s8_R s8_T 6:=by
  have z:∀ s∈s8_Z,SP true s8_R s8_T s:=zS 3 s8_B s4_B s4_L (zS 1 s8_B s3_B s3_L (zE 0 4 s8_B s7_B s7_L (zN)))
  have tp:TP true s8_R s8_T s8_t:=mTP2 z
  have c:=mDC2 s8_B tp 3 16777215 8 24 16777216 (oL [281474993487873,68719480832,281474993487873]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) s8_PM s8_QM s8_C16 s8_K16
  have l5:=lSF2 s8_d_5 0 [] (dH s8_P 9 10 [60163162641]) c (LN0 true s8_T 4)
  exact lSr2 s8_B l5

def s9_T:=0x2828282828282828
def s9_R:=[0,1,2]
def s9_E:=[(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s9_B:bOK s9_T s9_R s9_E=true:=by decide +kernel
def s9_Z:List SD:=[]
def s9_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s9_t:Tb:=(s9_C.map (mC true s9_Z),[],[[]],[3,5],[0,1,2,4,6,7])
def s9_PM:=[8,32]
def s9_QM:=[1,2,4,16,64,128]
def s9_C16:=t16 s9_t.cuts
def s9_K16:=t16 (s9_t.kws.map mK)
def s9_P:=[[0,1,2,3]]
def s9_d_1:=[[y1D,y0h],[yS,yQ]]
def s9_x_1:=t16 s9_d_1
def s9_d_2:=[[y1D,y3,y0],[yQ,y3,y0],[y0h,y3,y1],[yS,y3,y1]]
def s9_x_2:=t16 s9_d_2
def s9_d_3:=[qv]
set_option maxHeartbeats 0 in
theorem s9_L:Lw true s9_R s9_T 4:=by
  have z:∀ s∈s9_Z,SP true s9_R s9_T s:=zN
  have tp:TP true s9_R s9_T s9_t:=mTP2 z
  have c:=mDC2 s9_B tp 0 63 2 6 64 65 4095 s9_PM s9_QM s9_C16 s9_K16
  have l1:=lSF2 s9_d_1 0 [] (dH s9_P 0 0 []) c (LN0 true s9_T 0)
  have n1:2=s9_d_1.length:=rfl
  have l2:=lSF2 s9_d_2 2 s9_x_1 (dH s9_P 4 4 [257]) c l1 n1
  have n2:4=s9_d_2.length:=rfl
  have l3:=lSF2 s9_d_3 4 s9_x_2 (dH s9_P 4 4 [291]) c l2 n2
  exact lSr2 s9_B l3

def s10_T:=0x1aca1aca1aca1aca
def s10_R:=[0,1,2,3]
def s10_E:=[(0,0,1),(1,4,6),(2,1,5),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s10_B:bOK s10_T s10_R s10_E=true:=by decide +kernel
def s10_Z:=[(65280,4,[0,1,2],false),(61680,4,[1,0,3],false),(52428,3,[0,2,3],false),(255,3,[1,0,2],false),(21845,4,[2,1,3],false),(13107,4,[3,0,2],false)]
def s10_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,1,2),(1,0,3)]),(1,[(1,1,0)]),(2,[]),(0,[]),(3,[]),(0,[(2,1,0)]),(4,[]),(0,[(0,1,2)]),(5,[]),(1,[]),(1,[(3,1,2)]),(4,[(0,1,0)]),(4,[(3,1,0)]),(0,[(3,1,2)]),(4,[(0,0,2)]),(5,[(0,2,0)]),(4,[(2,0,2)]),(5,[(2,2,0)])]
def s10_t:Tb:=(s10_C.map (mC true s10_Z),[],[[]],[1,3,6,7,9,11,12],[0,2,4,5,8,10,13,14,15])
def s10_PM:=[2,8,64,128,512,2048,4096]
def s10_QM:=[1,4,16,32,256,1024,8192,16384,32768]
def s10_C16:=t16 s10_t.cuts
def s10_K16:=t16 (s10_t.kws.map mK)
def s10_P:=[[3,1,2,9,8,4,6,7,19,18,20,22,23,12,14,21],[24,25,13,26,27,15,16,0,5,10,11,28,29,30,31,17]]
def s10_d_3:=[[y3,y1,y0a,yq],[yd,y1Y,y3,y2],y1::y5O::qn]
def s10_x_3:=t16 s10_d_3
def s10_d_4:=[q1Z,[y3,y1,y8,yq,y0],yu::y3::q2B,y1Y::q3,yo::y3::yh::qn,yd::yo::q0l,y3::y0v::qa,yd::y3::y0v::qn,yd::y3::yT::qn,y3::y2Q::qa,y3::y1Z::qa,[y3,y1,y0,y0m,y2],[y3,y1,yq,y0,y0m],[y3,y1,yq,y0,y0K]]
def s10_x_4:=t16 s10_d_4
def s10_d_5:=[y3::qz,yz::q3,yo::q3,y3::yh::qn,yd::q3,yd::q0l,yU::q3,q0h,q1P,yu::qv]
def s10_x_5:=t16 s10_d_5
def s10_d_6:=[q3]
set_option maxHeartbeats 0 in
theorem s10_L:Lw true s10_R s10_T 7:=by
  have z:∀ s∈s10_Z,SP true s10_R s10_T s:=zS 8 s10_B s0_B s0_L (zS 4 s10_B s0_B s0_L (zS 2 s10_B s3_B s3_L (zS 0 s10_B s4_B s4_L (zS 0 s10_B s9_B s9_L (zS 0 s10_B s2_B s2_L (zN))))))
  have tp:TP true s10_R s10_T s10_t:=mTP2 z
  have c:=mDC2 s10_B tp 18 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) s10_PM s10_QM s10_C16 s10_K16
  have l3:=lSF2 s10_d_3 0 [] (dH s10_P 1 2 [188]) c (LN0 true s10_T 2)
  have n3:3=s10_d_3.length:=rfl
  have l4:=lSF2 s10_d_4 3 s10_x_3 (dH s10_P 22 23 [0x1129910185181bda6112751]) c l3 n3
  have n4:14=s10_d_4.length:=rfl
  have l5:=lSF2 s10_d_5 14 s10_x_4 (dH s10_P 220 3 [0x62e06211224224911252028a11422466500561613e1005224511b450be650e0b0b150504e33113bf77b044347743317312b5261124202542242441214242332b,0x62b24e02b72b83113b2b7b2b13313312b9262e011c02042e100505c16550055242335005001e00e11b38b3ba5c2b3531135c3ba53311330ec3bbabbc43113e01,307]) c l4 n4
  have n5:10=s10_d_5.length:=rfl
  have l6:=lSF2 s10_d_6 10 s10_x_5 (dH s10_P 28 35 [0x69646368600a4b434b0b1400b5b6b800b93]) c l5 n5
  exact lSr2 s10_B l6

def s11_T:=0xeac8eac8eac8eac8
def s11_R:=[0,1,2,3]
def s11_E:=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s11_B:bOK s11_T s11_R s11_E=true:=by decide +kernel
def s11_Z:List SD:=[]
def s11_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s11_t:Tb:=(s11_C.map (mC true s11_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
def s11_PM:=[8,64,128,512,2048,8192,16384,32768]
def s11_QM:=[1,2,4,16,32,256,1024,4096]
def s11_C16:=t16 s11_t.cuts
def s11_K16:=t16 (s11_t.kws.map mK)
def s11_P:List (List Nat):=[]
def s11_d_3:=[q3]
set_option maxHeartbeats 0 in
theorem s11_L:Lw true s11_R s11_T 4:=by
  have z:∀ s∈s11_Z,SP true s11_R s11_T s:=zN
  have tp:TP true s11_R s11_T s11_t:=mTP2 z
  have c:=mDC2 s11_B tp 0 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) s11_PM s11_QM s11_C16 s11_K16
  have l3:=lSF2 s11_d_3 0 [] (dH s11_P 0 0 []) c (LN0 true s11_T 2)
  exact lSr2 s11_B l3

def s12_T:=0x388038803880388
def s12_R:=[0,1,2,3]
def s12_E:=[(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B:bOK s12_T s12_R s12_E=true:=by decide +kernel
def s12_Z:=[(43690,4,[1,2,3],false)]
def s12_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s12_t:Tb:=(s12_C.map (mC true s12_Z),[],[[]],[3,7,8,9],[0,1,2,4,5,6,10,11,12,13,14,15])
def s12_PM:=[8,128,256,512]
def s12_QM:=[1,2,4,16,32,64,1024,2048,4096,8192,16384,32768]
def s12_C16:=t16 s12_t.cuts
def s12_K16:=t16 (s12_t.kws.map mK)
def s12_P:=[[0]]
def s12_d_4:=[q3]
set_option maxHeartbeats 0 in
theorem s12_L:Lw true s12_R s12_T 5:=by
  have z:∀ s∈s12_Z,SP true s12_R s12_T s:=zS 1 s12_B s0_B s0_L (zN)
  have tp:TP true s12_R s12_T s12_t:=mTP2 z
  have c:=mDC2 s12_B tp 1 4095 4 12 4096 68736258049 0xffffffffffff s12_PM s12_QM s12_C16 s12_K16
  have l4:=lSF2 s12_d_4 0 [] (dH s12_P 2 3 [229]) c (LN0 true s12_T 3)
  exact lSr2 s12_B l4

def s13_T:=0xac80ac80ac80ac8
def s13_R:=[0,1,2,3]
def s13_E:=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s13_B:bOK s13_T s13_R s13_E=true:=by decide +kernel
def s13_Z:=[(43690,3,[1,3,2],false),(52428,3,[0,2,3],false)]
def s13_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s13_t:Tb:=(s13_C.map (mC true s13_Z),[],[[]],[3,6,7,9,11],[0,1,2,4,5,8,10,12,13,14,15])
def s13_PM:=[8,64,128,512,2048]
def s13_QM:=[1,2,4,16,32,256,1024,4096,8192,16384,32768]
def s13_C16:=t16 s13_t.cuts
def s13_K16:=t16 (s13_t.kws.map mK)
def s13_P:=[[0,2,1,3]]
def s13_d_3:=[yS::qa,yb::q0l]
def s13_x_3:=t16 s13_d_3
def s13_d_4:=[q3]
set_option maxHeartbeats 0 in
theorem s13_L:Lw true s13_R s13_T 5:=by
  have z:∀ s∈s13_Z,SP true s13_R s13_T s:=zS 1 s13_B s3_B s3_L (zS 2 s13_B s3_B s3_L (zN))
  have tp:TP true s13_R s13_T s13_t:=mTP2 z
  have c:=mDC2 s13_B tp 2 2047 5 11 2048 17600780175361 0x7fffffffffffff s13_PM s13_QM s13_C16 s13_K16
  have l3:=lSF2 s13_d_3 0 [] (dH s13_P 0 0 []) c (LN0 true s13_T 2)
  have n3:2=s13_d_3.length:=rfl
  have l4:=lSF2 s13_d_4 2 s13_x_3 (dH s13_P 4 4 [291]) c l3 n3
  exact lSr2 s13_B l4

def s14_T:=0xe8e8e8e8e8e8e8e8
def s14_R:=[0,1,2]
def s14_E:=[(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s14_B:bOK s14_T s14_R s14_E=true:=by decide +kernel
def s14_Z:List SD:=[]
def s14_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s14_t:Tb:=(s14_C.map (mC true s14_Z),[],[[]],[3,5,6,7],[0,1,2,4])
def s14_PM:=[8,32,64,128]
def s14_QM:=[1,2,4,16]
def s14_C16:=t16 s14_t.cuts
def s14_K16:=t16 (s14_t.kws.map mK)
def s14_P:List (List Nat):=[]
def s14_d_3:=[qv]
set_option maxHeartbeats 0 in
theorem s14_L:Lw true s14_R s14_T 4:=by
  have z:∀ s∈s14_Z,SP true s14_R s14_T s:=zN
  have tp:TP true s14_R s14_T s14_t:=mTP2 z
  have c:=mDC2 s14_B tp 0 15 4 4 16 4369 65535 s14_PM s14_QM s14_C16 s14_K16
  have l3:=lSF2 s14_d_3 0 [] (dH s14_P 0 0 []) c (LN0 true s14_T 2)
  exact lSr2 s14_B l3

def s15_T:=0xae80ae80ae80ae8
def s15_R:=[0,1,2,3]
def s15_E:=[(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s15_B:bOK s15_T s15_R s15_E=true:=by decide +kernel
def s15_Z:=[(43690,4,[1,2,3],false),(255,4,[0,1,2],false),(13107,4,[0,2,3],false),(52428,3,[0,2,3],false),(43605,4,[1,0,2],false)]
def s15_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(2,[(2,0,1)]),(0,[(1,1,0)]),(2,[(2,0,2)]),(0,[(2,0,2)]),(2,[(0,0,2)]),(0,[(1,0,2)]),(4,[]),(2,[(0,0,1)])]
def s15_t:Tb:=(s15_C.map (mC true s15_Z),[],[[]],[3,5,6,7,9,11],[0,1,2,4,8,10,12,13,14,15])
def s15_PM:=[8,32,64,128,512,2048]
def s15_QM:=[1,2,4,16,256,1024,4096,8192,16384,32768]
def s15_C16:=t16 s15_t.cuts
def s15_K16:=t16 (s15_t.kws.map mK)
def s15_P:=[[1,2,3,0,16,13,21,10,12,19,20,22,15,18,6,24],[9,48,4,14,17,7,23,25,26,8,11,27,28,29,30,33],[34,40,44,5,31,32,35,36,37,38,39,41,42,43,45,46],[47,49]]
def s15_d_2:=[[yu,y3U,y3],[yu,y2R,yw]]
def s15_x_2:=t16 s15_d_2
def s15_d_3:=[y5P::qv,yS::y1p::qn,y5Q::q0l,y3U::q0l,[yu,y0h,y3,yw],y5R::q0l,[y3,y0,y2f,yw],[y05,yb,yS,y0],[y05,yu,yS,y1],[yu,yS,y3,yw],[yu,y0L,y3,y1],y2R::qa,[yu,y3,y0k,yw],[yu,y0L,y3,yw],y2R::q0J]
def s15_x_3:=t16 s15_d_3
def s15_d_4:=[[y3,y1,y0,y1C,y2],q20,[y3,y1,y0,y2,y2S],yS::yQ::qa,yS::y0h::qa,y0h::q2C,q2C,y2M::y0h::q0l,[y3,y1,y0,y2,y5S],y0h::y3::q0J,yb::y0h::q0l,[y0h,y3,y1,y2,yn],yu::y0h::q1v,[y3,y1,y0,y2,y2f],y05::yS::qa,yS::y3::q0J,yb::yS::q0l,[yS,y3,y1,y2,yn],yu::yS::q1v,[y3,y1,y0,y1E,y2],y3::y1::y5T::qn,[y05,yb,y3,y0],y05::yu::qv,y2e::q3,y2T::q3,y2P::q3,[y3,y1,y0,y2,ym],y3V::q3,[yu,y3,y1,y0,yw],y3::y1::y0k::qn,y0L::q3,y3V::y3::q0J,[yu,y3,y0,yw],y3::y0k::q0J,y0L::y3::q0J,y0S::q3,[yu,y3,y1,y0,yn],y5U::q3]
def s15_x_4:=t16 s15_d_4
def s15_d_5:=[yQ::q3,y0h::q3,yS::q3,y05::q3,q1A,yd::q3,y3::y1::q0J,y3::q0J,yb::q0l,q1B,yu::q3]
def s15_x_5:=t16 s15_d_5
def s15_d_6:=[q3]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_L:Lw true s15_R s15_T 7:=by
  have z:∀ s∈s15_Z,SP true s15_R s15_T s:=zS 1 s15_B s1_B s1_L (zS 0 s15_B s14_B s14_L (zS 0 s15_B s9_B s9_L (zS 2 s15_B s3_B s3_L (zE 0 3 s15_B s2_B s2_L (zN)))))
  have tp:TP true s15_R s15_T s15_t:=mTP2 z
  have c:=mDC2 s15_B tp 12 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s15_PM s15_QM s15_C16 s15_K16
  have l2:=lSF2 s15_d_2 0 [] (dH s15_P 0 0 []) c (LN0 true s15_T 1)
  have n2:2=s15_d_2.length:=rfl
  have l3:=lSF2 s15_d_3 2 s15_x_2 (dH s15_P 4 4 [34901]) c l2 n2
  have n3:15=s15_d_3.length:=rfl
  have l4:=lSF2 s15_d_4 15 s15_x_3 (dH s15_P 94 117 [0x3081201b73551c852e0b82212b14b91334b209ab206903a61230b3200b3b3ba93a2022002be11b03bb0201b02be001146b4bcb5bd01b4210bc213]) c l3 n3
  have n4:38=s15_d_4.length:=rfl
  have l5:=lSF2 s15_d_5 38 s15_x_4 (dH s15_P 231 49 [0x13e028250b82013e1b11221431b92b22911330a703343bfbf6b0bbb4431221330bc703b143e1bdb7b7c0c1c2c30312217c97ca3e0bd03e000b30c40c521cb323,0x1e021221e002cc0233cd21e00ce20121211211221cf3231212001010e1c6d022d1016b5c0b50e1d222b50e1c70d322d4001e6010b0bac1ba0e1c40e2bbc2d537,0x300121200b60e1b6733d6122100b60b4c30c5c60c70e0b600]) c l4 n4
  have n5:11=s15_d_5.length:=rfl
  have l6:=lSF2 s15_d_6 11 s15_x_5 (dH s15_P 26 31 [0x138353b8303b13141b90b291a006b00]) c l5 n5
  exact lSr2 s15_B l6

def s16_T:=0xaeac8000aeac8
def s16_R:=[0,1,2,3,4]
def s16_E:=[(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s16_B:bOK s16_T s16_R s16_E=true:=by decide +kernel
def s16_Z:=[(572662306,4,[3,2,4],false),(13369548,3,[0,2,4],false),(168430090,4,[1,3,4],false),(11141290,3,[1,4,2],false),(2863289685,5,[1,2,3,0],false),(16711935,5,[0,1,2,4],false),(65535,4,[0,1,2,3],false),(50529027,4,[0,3,4],false),(4027576335,7,[0,1,2,4],false)]
def s16_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(0,[(0,1,2)]),(1,[]),(2,[(1,0,2)]),(3,[]),(4,[(2,3,2)]),(2,[]),(0,[(2,2,1)]),(5,[]),(6,[]),(4,[]),(7,[]),(8,[(1,1,3)]),(5,[(2,1,3)]),(8,[(1,2,3)]),(8,[(3,2,3)]),(8,[])]
def s16_t:Tb:=(s16_C.map (mC true s16_Z),[],[[]],[3,6,7,9,11,13,14,15,17,19],[0,1,2,4,5,8,10,12,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
def s16_PM:=[8,64,128,512,2048,8192,16384,32768,131072,524288]
def s16_QM:=[1,2,4,16,32,256,1024,4096,65536,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s16_C16:=t16 s16_t.cuts
def s16_K16:=t16 (s16_t.kws.map mK)
def s16_P:=[[0,2,3,6,9,8,4,11,17,18,7,14,19,22,25,20],[21,23,24,26,10,1,27,30,12,5,28,29,31,35,39,40],[15,32,33,34,36,37,38,13,41,42,43,44,16]]
def s16_d_4:=[y05::y3W::qe,y05::y3X::qe,[y05,y3,y3Y,y0,y4],[y05,y3,y5V,y0,y4],[y05,y3,y1,y5W,y4],[y1q,y05,y0,y4,yj],[y05,y1r,y3,y4,yj],[y5X,y3,y2U,y2,y4],y3::y2U::q1l,y1F::y1G::qv,[y3,y1,y5Y,y2,y4]]
def s16_x_4:=t16 s16_d_4
def s16_d_5:=[[y0s,y3,y0,y4,yj],y1q::y05::q1,y05::y3::ql,y05::q17,y05::y1G::qS,y5Z::y05::qS,y60::y05::qS,y1q::y05::qe,[y05,y3,y0,y4,yj],y3::y61::q5,[y3,y1,y0,y2,y62,y4],[y3,y1,y2U,y2,y4],[y3,y1,y0,y2,y63,y4],y1q::y3::ql,[y1G,y3,y1,y0,yw,y4],y1F::q7,y1r::qE,y64::y3::ql,[y3,y0,y2,y4,yj,yW],y3::yP::q1l,y1r::y3::ql,y1r::y3::q1l,[y3,y0,y2,y4,yj,yg],yv::y3::q1t,y3::y65::q5,y3W::q7,y3X::q7,y3::y3Y::q5]
def s16_x_5:=t16 s16_d_5
def s16_d_6:=[y0s::qS,y05::q7,y05::qS,y2V::q7,y1q::q7,qL,qV,y3::ql,yv::y3::q5,y1s::q7,qU,y1H::q7,y3::qC,y1G::q7]
def s16_x_6:=t16 s16_d_6
def s16_d_7:=[q7]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_L:Lw true s16_R s16_T 8:=by
  have z:∀ s∈s16_Z,SP true s16_R s16_T s:=zS 1 s16_B s0_B s0_L (zS 2 s16_B s3_B s3_L (zS 1 s16_B s1_B s1_L (zS 1 s16_B s3_B s3_L (zE 0 4 s16_B s12_B s12_L (zS 0 s16_B s13_B s13_L (zS 0 s16_B s11_B s11_L (zS 0 s16_B s9_B s9_L (zE 2 3 s16_B s15_B s15_L (zN)))))))))
  have tp:TP true s16_R s16_T s16_t:=mTP2 z
  have c:=mDC2 s16_B tp 17 4194303 10 22 4194304 (oL [17592190238721,0x4000010000040,72057611217801216,262144]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) s16_PM s16_QM s16_C16 s16_K16
  have l4:=lSF2 s16_d_4 0 [] (dH s16_P 2 3 [186]) c (LN0 true s16_T 3)
  have n4:11=s16_d_4.length:=rfl
  have l5:=lSF2 s16_d_5 11 s16_x_4 (dH s16_P 122 18 [0x101e102101100110108009b109b408b5261bebe00660b20e022100b22b60e1110e133ab7b3a23b32b200b8001b8121a1a1202212212121e0baba2211b6a11211,0x1008bb2091b11100]) c l4 n4
  have n5:28=s16_d_5.length:=rfl
  have l6:=lSF2 s16_d_6 28 s16_x_5 (dH s16_P 369 73 [0x50e050e013512315150e530e880e0232310e226320046b960150e190e1b1023266b46b5050e22632b26b660e9b70e4b30e0232340040b80e123321bb410e340,0x40e02240e22b93bf33231c0b910e030e09b740e1bc0e0220e610e010110712117001c141c610e810101010e21012131171c71e1002020180b1b3040bc0c8010,0x1bd212c2242c911cacb1c3141e10ef10bd0ed7e147744c4cc40e110bd17121e10e21003e2030c270101b032324341b01c5223003041cd1400431b041223e2a44,0x24235b4ce0b90c3c40101b052b02c515145411400cf041d014002b04245115b5c15441415]) c l5 n5
  have n6:14=s16_d_6.length:=rfl
  have l7:=lSF2 s16_d_7 14 s16_x_6 (dH s16_P 42 56 [0xe130305809b10b40b5007030b2050b6b70b3b83d1353bb3bf5c05bc]) c l6 n6
  exact lSr2 s16_B l7

def s17_T:=0x2d802d802d802d8
def s17_R:=[0,1,2,3]
def s17_E:=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s17_B:bOK s17_T s17_R s17_E=true:=by decide +kernel
def s17_Z:=[(3855,4,[0,1,3],false),(43605,4,[2,1,0],false),(43690,4,[1,2,3],false),(13107,5,[0,3,2],false),(255,3,[1,2,0],false)]
def s17_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(2,0,1),(2,0,2)]),(1,[(2,2,1)]),(2,[(3,1,2)]),(3,[]),(3,[(0,0,2)]),(2,[(1,0,1)]),(3,[(2,0,1)]),(3,[(0,0,1)]),(0,[(2,0,1)]),(0,[(2,0,2)]),(3,[(2,0,1),(1,3,2)]),(3,[(1,2,1),(0,0,3)]),(2,[]),(3,[(2,0,2)]),(4,[]),(1,[]),(0,[]),(0,[(0,0,2)]),(3,[(1,2,1)]),(3,[(3,2,1)])]
def s17_t:Tb:=(s17_C.map (mC true s17_Z),[],[[]],[3,4,6,7,9],[0,1,2,5,8,10,11,12,13,14,15])
def s17_PM:=[8,16,64,128,512]
def s17_QM:=[1,2,4,32,256,1024,2048,4096,8192,16384,32768]
def s17_C16:=t16 s17_t.cuts
def s17_K16:=t16 (s17_t.kws.map mK)
def s17_P:=[[2,3,8,12,14,1,16,0,6,20,7,26,9,15,21,23],[25,27,28,29,18,22,24,13,4,31,32,19,5,10,11,30],[33,17,34,35,36,37]]
def s17_d_2:=[[yQ,y2g,y1E]]
def s17_x_2:=t16 s17_d_2
def s17_d_3:=[[yS,yQ,y1C,y2],[y3Z,y3,y0,y2S],[yQ,y3,y66,y2],[y05,yQ,y2g,y0],[yQ,y3,y67,y2],[yQ,y0,y2,y2f],[yS,yQ,y2,yn],[yQ,y0,y1E,y2],[yQ,y1E,y2],yQ::y40::qn]
def s17_x_3:=t16 s17_d_3
def s17_d_4:=[[yQ,y3,y0,y1C,y2],y68::yQ::q0l,y3Z::yQ::q0l,[yQ,y3,y0,y2,y2S],y69::yQ::q0l,yQ::y3::y2g::qn,yS::yQ::qn,y05::yQ::qn,[yQ,y3,y0,y2,yn],ye::yQ::q0l,[y3,y1,y0,y2,y2f],y05::yS::qa,[yS,y3,y1,y2,yn],[y3,y1,y0,y6a,y2],[y3,y1,y0,y1E,y2],[y3,y1,y1E,y2],y0S::q3,y40::q3]
def s17_x_4:=t16 s17_d_4
def s17_d_5:=[yQ::q0l,yS::q3,y0s::q3,y05::q3,q1B,ye::q3]
def s17_x_5:=t16 s17_d_5
def s17_d_6:=[q3]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_L:Lw true s17_R s17_T 7:=by
  have z:∀ s∈s17_Z,SP true s17_R s17_T s:=zS 0 s17_B s9_B s9_L (zE 0 3 s17_B s0_B s0_L (zS 1 s17_B s0_B s0_L (zS 0 s17_B s5_B s5_L (zS 0 s17_B s4_B s4_L (zN)))))
  have tp:TP true s17_R s17_T s17_t:=mTP2 z
  have c:=mDC2 s17_B tp 20 2047 5 11 2048 17600780175361 0x7fffffffffffff s17_PM s17_QM s17_C16 s17_K16
  have l2:=lSF2 s17_d_2 0 [] (dH s17_P 1 1 [7]) c (LN0 true s17_T 1)
  have n2:1=s17_d_2.length:=rfl
  have l3:=lSF2 s17_d_3 1 s17_x_2 (dH s17_P 8 9 [40769001221]) c l2 n2
  have n3:10=s17_d_3.length:=rfl
  have l4:=lSF2 s17_d_4 10 s17_x_3 (dH s17_P 64 90 [0x901bdc18b3b3505aba201b4bb21100b5592b02155b6b75e005b477b0050b80b52b10b00b6b10e1c2b7b10c30b8]) c l3 n3
  have n4:18=s17_d_4.length:=rfl
  have l5:=lSF2 s17_d_5 18 s17_x_4 (dH s17_P 140 56 [0x1e029b32bab4bbb52033b003033b602b72b82bd1bcbc1004c4b243e0bcb020023bebf6481aa12c54200a303404c64a18812b2c7c8b2b226008838b63be4055b1,0xb1b9b76bfc90b20b961b91b92424e022400ca1c0414622c0b8002424]) c l4 n4
  have n5:6=s17_d_5.length:=rfl
  have l6:=lSF2 s17_d_6 6 s17_x_5 (dH s17_P 18 25 [0x1e19163b33ba3b431e56bb6b5]) c l5 n5
  exact lSr2 s17_B l6

def s18_T:=0xae4a0000ae4a0
def s18_R:=[0,1,2,3,4]
def s18_E:=[(0,4,5),(1,8,10),(2,1,5),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s18_B:bOK s18_T s18_R s18_E=true:=by decide +kernel
def s18_Z:=[(3435973836,7,[0,2,3,4],false)]
def s18_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s18_t:Tb:=(s18_C.map (mC true s18_Z),[],[[]],[5,7,10,13,14,15,17,19],[0,1,2,3,4,6,8,9,11,12,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
def s18_PM:=[32,128,1024,8192,16384,32768,131072,524288]
def s18_QM:=[1,2,4,8,16,64,256,512,2048,4096,65536,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s18_C16:=t16 s18_t.cuts
def s18_K16:=t16 (s18_t.kws.map mK)
def s18_P:=[[0]]
def s18_d_7:=[q7]
set_option maxHeartbeats 0 in
theorem s18_L:Lw true s18_R s18_T 8:=by
  have z:∀ s∈s18_Z,SP true s18_R s18_T s:=zS 2 s18_B s17_B s17_L (zN)
  have tp:TP true s18_R s18_T s18_t:=mTP2 z
  have c:=mDC2 s18_B tp 1 16777215 8 24 16777216 (oL [281474993487873,68719480832,281474993487873]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) s18_PM s18_QM s18_C16 s18_K16
  have l7:=lSF2 s18_d_7 0 [] (dH s18_P 2 5 [61409]) c (LN0 true s18_T 6)
  exact lSr2 s18_B l7

def s19_T:=0x1ac81ac81ac81ac8
def s19_R:=[0,1,2,3]
def s19_E:=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s19_B:bOK s19_T s19_R s19_E=true:=by decide +kernel
def s19_Z:=[(13107,4,[3,0,2],false),(61680,4,[1,0,3],false),(21845,4,[2,1,3],false),(65280,4,[0,1,2],false),(52428,3,[0,2,3],false),(43690,3,[1,3,2],false)]
def s19_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(1,1,0)]),(2,[]),(3,[(1,0,1)]),(4,[]),(5,[]),(1,[]),(3,[]),(2,[(0,0,2)]),(0,[(0,2,0)])]
def s19_t:Tb:=(s19_C.map (mC true s19_Z),[],[[]],[3,6,7,9,11,12],[0,1,2,4,5,8,10,13,14,15])
def s19_PM:=[8,64,128,512,2048,4096]
def s19_QM:=[1,2,4,16,32,256,1024,8192,16384,32768]
def s19_C16:=t16 s19_t.cuts
def s19_K16:=t16 (s19_t.kws.map mK)
def s19_P:=[[0,2,1,3,4,5,6,7,13,10,11,12,14,15,17,16],[8,9]]
def s19_d_4:=[q1Z,y3::y1::y0T::qn,y3::y1I::qa,[yz,y3,y1,yq,y2],y1Y::q3,y3::y1::yT::qn,y3::y1Z::qa,yU::q1P]
def s19_x_4:=t16 s19_d_4
def s19_d_5:=[y3::qz,yz::q3,yo::q3,yd::q3,yU::q3,q0h]
def s19_x_5:=t16 s19_d_5
def s19_d_6:=[q3]
set_option maxHeartbeats 0 in
theorem s19_L:Lw true s19_R s19_T 7:=by
  have z:∀ s∈s19_Z,SP true s19_R s19_T s:=zS 0 s19_B s9_B s9_L (zS 4 s19_B s0_B s0_L (zS 0 s19_B s9_B s9_L (zS 8 s19_B s0_B s0_L (zS 2 s19_B s3_B s3_L (zS 1 s19_B s3_B s3_L (zN))))))
  have tp:TP true s19_R s19_T s19_t:=mTP2 z
  have c:=mDC2 s19_B tp 10 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s19_PM s19_QM s19_C16 s19_K16
  have l4:=lSF2 s19_d_4 0 [] (dH s19_P 14 14 [584115840766208]) c (LN0 true s19_T 3)
  have n4:8=s19_d_4.length:=rfl
  have l5:=lSF2 s19_d_5 8 s19_x_4 (dH s19_P 114 128 [0x10e02201309224a33422044011533b0121286310440522b11e0551131e054120e0433b204020040154130422b40e0300b37151568b570404b667b3332e0332]) c l4 n4
  have n5:6=s19_d_5.length:=rfl
  have l6:=lSF2 s19_d_6 6 s19_x_5 (dH s19_P 24 27 [0x910161a171b00608070b1b2676]) c l5 n5
  exact lSr2 s19_B l6

def s20_T:=0x1e1e1e1e1e1e1e1e
def s20_R:=[0,1,2]
def s20_E:=[(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s20_B:bOK s20_T s20_R s20_E=true:=by decide +kernel
def s20_Z:List SD:=[]
def s20_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s20_t:Tb:=(s20_C.map (mC true s20_Z),[],[[]],[1,2,3,4],[0,5,6,7])
def s20_PM:=[2,4,8,16]
def s20_QM:=[1,32,64,128]
def s20_C16:=t16 s20_t.cuts
def s20_K16:=t16 (s20_t.kws.map mK)
def s20_P:=[[0,1,2,3,4]]
def s20_d_1:=[[y8,y0]]
def s20_x_1:=t16 s20_d_1
def s20_d_2:=[[y3,y8,y0],q2B,[y8,y0],yQ::q2a,[yA,y3,y0]]
def s20_x_2:=t16 s20_d_2
def s20_d_3:=[qv]
set_option maxHeartbeats 0 in
theorem s20_L:Lw true s20_R s20_T 4:=by
  have z:∀ s∈s20_Z,SP true s20_R s20_T s:=zN
  have tp:TP true s20_R s20_T s20_t:=mTP2 z
  have c:=mDC2 s20_B tp 0 15 4 4 16 4369 65535 s20_PM s20_QM s20_C16 s20_K16
  have l1:=lSF2 s20_d_1 0 [] (dH s20_P 0 0 []) c (LN0 true s20_T 0)
  have n1:1=s20_d_1.length:=rfl
  have l2:=lSF2 s20_d_2 1 s20_x_1 (dH s20_P 2 2 [0]) c l1 n1
  have n2:5=s20_d_2.length:=rfl
  have l3:=lSF2 s20_d_3 5 s20_x_2 (dH s20_P 5 5 [4660]) c l2 n2
  exact lSr2 s20_B l3

def s21_T:=0x3ec03ec03ec03ec
def s21_R:=[0,1,2,3]
def s21_E:=[(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s21_B:bOK s21_T s21_R s21_E=true:=by decide +kernel
def s21_Z:=[(21845,4,[1,2,3],false),(43605,4,[1,2,0],false),(13107,4,[0,3,2],false),(43690,4,[1,2,3],false)]
def s21_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,1,2),(1,0,3)]),(1,[]),(0,[]),(0,[(0,1,2)]),(2,[]),(3,[]),(0,[(3,1,2)])]
def s21_t:Tb:=(s21_C.map (mC true s21_Z),[],[[]],[2,3,5,6,7,8,9],[0,1,4,10,11,12,13,14,15])
def s21_PM:=[4,8,32,64,128,256,512]
def s21_QM:=[1,2,16,1024,2048,4096,8192,16384,32768]
def s21_C16:=t16 s21_t.cuts
def s21_K16:=t16 (s21_t.kws.map mK)
def s21_P:=[[2,4,1,5,7,0,3,6,8,9,10]]
def s21_d_3:=[[y3,y0,y0K,y2]]
def s21_x_3:=t16 s21_d_3
def s21_d_4:=[q0h,q1B,yu::q3,ye::q3]
def s21_x_4:=t16 s21_d_4
def s21_d_5:=[q3]
set_option maxHeartbeats 0 in
theorem s21_L:Lw true s21_R s21_T 6:=by
  have z:∀ s∈s21_Z,SP true s21_R s21_T s:=zS 0 s21_B s0_B s0_L (zE 0 3 s21_B s0_B s0_L (zS 0 s21_B s2_B s2_L (zS 1 s21_B s20_B s20_L (zN))))
  have tp:TP true s21_R s21_T s21_t:=mTP2 z
  have c:=mDC2 s21_B tp 7 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) s21_PM s21_QM s21_C16 s21_K16
  have l3:=lSF2 s21_d_3 0 [] (dH s21_P 1 1 [5]) c (LN0 true s21_T 2)
  have n3:1=s21_d_3.length:=rfl
  have l4:=lSF2 s21_d_4 1 s21_x_3 (dH s21_P 12 12 [35614174097927]) c l3 n3
  have n4:4=s21_d_4.length:=rfl
  have l5:=lSF2 s21_d_5 4 s21_x_4 (dH s21_P 17 20 [0x10e530032e01e7489a]) c l4 n4
  exact lSr2 s21_B l5

def s22_T:=0x2ec02ec02ec02ec
def s22_R:=[0,1,2,3]
def s22_E:=[(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s22_B:bOK s22_T s22_R s22_E=true:=by decide +kernel
def s22_Z:=[(43690,4,[1,2,3],false),(13107,4,[0,2,3],false),(3855,4,[0,1,3],false)]
def s22_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s22_t:Tb:=(s22_C.map (mC true s22_Z),[],[[]],[2,3,5,6,7,9],[0,1,4,8,10,11,12,13,14,15])
def s22_PM:=[4,8,32,64,128,512]
def s22_QM:=[1,2,16,256,1024,2048,4096,8192,16384,32768]
def s22_C16:=t16 s22_t.cuts
def s22_K16:=t16 (s22_t.kws.map mK)
def s22_P:=[[0,1,2]]
def s22_d_5:=[q3]
set_option maxHeartbeats 0 in
theorem s22_L:Lw true s22_R s22_T 6:=by
  have z:∀ s∈s22_Z,SP true s22_R s22_T s:=zS 1 s22_B s20_B s20_L (zS 0 s22_B s9_B s9_L (zS 0 s22_B s2_B s2_L (zN)))
  have tp:TP true s22_R s22_T s22_t:=mTP2 z
  have c:=mDC2 s22_B tp 3 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s22_PM s22_QM s22_C16 s22_K16
  have l5:=lSF2 s22_d_5 0 [] (dH s22_P 9 13 [0xe110e81e72e1]) c (LN0 true s22_T 4)
  exact lSr2 s22_B l5

def s23_T:=0x1ac01ac01ac01ac0
def s23_R:=[0,1,2,3]
def s23_E:=[(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s23_B:bOK s23_T s23_R s23_E=true:=by decide +kernel
def s23_Z:=[(61680,4,[1,0,3],false),(65280,4,[0,1,2],false),(21845,4,[2,1,3],false),(13107,4,[3,0,2],false),(52428,4,[0,2,3],false),(43690,4,[1,3,2],false)]
def s23_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,1,2),(1,3,0)]),(1,[(0,1,2),(1,0,3)]),(2,[(0,1,0),(0,0,2)]),(3,[(0,1,0),(0,2,0)]),(2,[(0,1,0)]),(3,[(0,1,0)]),(3,[(3,1,0)]),(2,[(3,1,0)]),(0,[(0,1,2)]),(1,[(0,1,2)]),(0,[(3,1,2)]),(2,[(0,0,2)]),(1,[(3,1,2)]),(4,[(3,0,2)]),(5,[(3,0,2)]),(3,[(0,2,0)]),(2,[]),(5,[]),(4,[(0,0,2)]),(1,[]),(3,[]),(0,[]),(5,[(0,0,2)]),(4,[])]
def s23_t:Tb:=(s23_C.map (mC true s23_Z),[],[[]],[6,7,9,11,12],[0,1,2,3,4,5,8,10,13,14,15])
def s23_PM:=[64,128,512,2048,4096]
def s23_QM:=[1,2,4,8,16,32,256,1024,8192,16384,32768]
def s23_C16:=t16 s23_t.cuts
def s23_K16:=t16 (s23_t.kws.map mK)
def s23_P:=[[8,9,4,16,5,6,7,20,13,19,21,17,10,14,24,25],[11,2,12,15,0,3,26,27,28,23,18,29,1,22]]
def s23_d_2:=[[y41,yq]]
def s23_x_2:=t16 s23_d_2
def s23_d_3:=[y41::qn,[y0s,yh,yq]]
def s23_x_3:=t16 s23_d_3
def s23_d_4:=[y0s::yh::qn,yd::y0s::qn,[y0s,y1,yq,y0],yo::yh::qn,yd::yo::qn,[y3,yh,yq,y2]]
def s23_x_4:=t16 s23_d_4
def s23_d_5:=[y0s::qa,yo::qa,y3::yh::qn,yd::q0l,q0h]
def s23_x_5:=t16 s23_d_5
def s23_d_6:=[q3]
set_option maxHeartbeats 0 in
theorem s23_L:Lw true s23_R s23_T 7:=by
  have z:∀ s∈s23_Z,SP true s23_R s23_T s:=zS 4 s23_B s0_B s0_L (zS 8 s23_B s0_B s0_L (zS 0 s23_B s9_B s9_L (zS 0 s23_B s9_B s9_L (zS 2 s23_B s2_B s2_L (zS 1 s23_B s2_B s2_L (zN))))))
  have tp:TP true s23_R s23_T s23_t:=mTP2 z
  have c:=mDC2 s23_B tp 24 2047 5 11 2048 17600780175361 0x7fffffffffffff s23_PM s23_QM s23_C16 s23_K16
  have l2:=lSF2 s23_d_2 0 [] (dH s23_P 0 0 []) c (LN0 true s23_T 1)
  have n2:1=s23_d_2.length:=rfl
  have l3:=lSF2 s23_d_3 1 s23_x_2 (dH s23_P 10 20 [0xb9c1b3b9b9b6bab3b6b6]) c l2 n2
  have n3:2=s23_d_3.length:=rfl
  have l4:=lSF2 s23_d_4 2 s23_x_3 (dH s23_P 63 84 [0x24b32e054601b40066426b100b5b50b50b5ba0b4ba01055225b11155b78b1b266b8b8b61b4b61181b800]) c l3 n3
  have n4:6=s23_d_4.length:=rfl
  have l5:=lSF2 s23_d_5 6 s23_x_4 (dH s23_P 130 42 [0x2332432023e0b04b304bfb4414bf9bb01905885b2b1b1b03e05bcb158bd5158911b1277274202a2b312c2bc77a4147ac0010a6b2867e08b7b7be606b26b4b76b,0x2bda0b702b22b2b59bbb594848b8ac0b8a110e0110]) c l4 n4
  have n5:5=s23_d_5.length:=rfl
  have l6:=lSF2 s23_d_6 5 s23_x_5 (dH s23_P 28 41 [0x3b03b03b03b03b3b03b0b47bba7bebc799bebd99a]) c l5 n5
  exact lSr2 s23_B l6

def s24_T:=0x246ece00246ece0
def s24_R:=[0,1,2,3,4]
def s24_E:=[(0,4,5),(1,4,6),(2,1,5),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s24_B:bOK s24_T s24_R s24_E=true:=by decide +kernel
def s24_Z:=[(1145324612,4,[2,3,4],false),(15728880,3,[1,0,4],false),(65535,4,[1,2,0,3],false),(202116108,4,[3,0,4],false),(3342387,4,[0,2,4],false),(16711935,7,[1,2,0,4],false),(2863311530,6,[3,2,1,4],false),(252641280,4,[0,3,1],false),(84215045,4,[1,3,4],false),(4278255360,6,[0,1,2,4],false),(252645135,7,[0,3,1,4],false)]
def s24_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,2,0)]),(1,[]),(0,[]),(2,[]),(3,[]),(4,[]),(5,[(2,2,0),(3,4,3)]),(6,[(0,2,3),(1,4,1)]),(3,[(0,2,1)]),(7,[]),(8,[]),(5,[(2,2,0)]),(9,[]),(6,[]),(6,[(2,2,0)]),(10,[(2,2,1)]),(10,[(0,2,3)]),(10,[]),(5,[])]
def s24_t:Tb:=(s24_C.map (mC true s24_Z),[],[[]],[5,6,7,10,11,13,14,15,17,18,22,25],[0,1,2,3,4,8,9,12,16,19,20,21,23,24,26,27,28,29,30,31])
def s24_PM:=[32,64,128,1024,2048,8192,16384,32768,131072,262144,4194304,33554432]
def s24_QM:=[1,2,4,8,16,256,512,4096,65536,524288,1048576,2097152,8388608,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s24_C16:=t16 s24_t.cuts
def s24_K16:=t16 (s24_t.kws.map mK)
def s24_P:=[[2,0,5,4,9,3,1,12,11,13,15,10,17,19,14,7],[8,20,16,21,22,6,18,23,24,25,26,27]]
def s24_d_5:=[[y3,y1,y6b,y2,y4]]
def s24_x_5:=t16 s24_d_5
def s24_d_6:=[y42::q7,y3::y1::y43::q5,y3::y1::q2D,y44::q1]
def s24_x_6:=t16 s24_d_6
def s24_d_7:=[y1D::q7,yQ::q7,y2V::q7,y1q::q7,yb::qS,q2E,qV,yv::q7,y1s::q7]
def s24_x_7:=t16 s24_d_7
def s24_d_8:=[q7]
set_option maxHeartbeats 0 in
theorem s24_L:Lw true s24_R s24_T 9:=by
  have z:∀ s∈s24_Z,SP true s24_R s24_T s:=zS 2 s24_B s1_B s1_L (zS 4 s24_B s3_B s3_L (zS 0 s24_B s11_B s11_L (zS 2 s24_B s0_B s0_L (zS 0 s24_B s9_B s9_L (zS 0 s24_B s19_B s19_L (zS 1 s24_B s21_B s21_L (zS 16 s24_B s0_B s0_L (zS 0 s24_B s9_B s9_L (zS 8 s24_B s22_B s22_L (zS 0 s24_B s23_B s23_L (zN)))))))))))
  have tp:TP true s24_R s24_T s24_t:=mTP2 z
  have c:=mDC2 s24_B tp 19 1048575 12 20 1048576 (oL [1099512676353,1099512676353,1099512676353,1099512676353]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s24_PM s24_QM s24_C16 s24_K16
  have l5:=lSF2 s24_d_5 0 [] (dH s24_P 4 4 [5649]) c (LN0 true s24_T 4)
  have n5:1=s24_d_5.length:=rfl
  have l6:=lSF2 s24_d_6 1 s24_x_5 (dH s24_P 124 8 [0x10010110566362561100110e110101101010011556b265336ba561e461b412161b415216162122151216e1563162651e20101001001010010100100101012e1b,1421165281]) c l5 n5
  have n6:4=s24_d_6.length:=rfl
  have l7:=lSF2 s24_d_7 4 s24_x_6 (dH s24_P 602 8 [0x100100100b01003100210021004100b210010101010101010100101001001010132323b03b02e11001001003100310e08710e0281004100b6101010010101081,0x100109010100100101013e5282810010101010100b0100310e07710e0280091101011001041010e0410e11010010010010014b04b054455445100101010101,0x41003100710020041e2010101010e2401010010010010014e90720288372327270e2b3030b30b3303020203a3a002900520e2b70302020040052e05322b7b8,0x52323a52e052e00e03030220220e0422003232543552251e20101010101010101010010100100100400101003e5031010032424020810100707020e022992202,0xb92e0332422332e50e540302020040043030220220220e14323234342e1101010101001003100310e07710e0280021e20101010101001010010010010e043e1,1396003877]) c l6 n6
  have n7:9=s24_d_7.length:=rfl
  have l8:=lSF2 s24_d_8 9 s24_x_7 (dH s24_P 42 57 [0xb29b69a9b198778b89b99ab1b1a8bb77bc8bdbebfc08778ab1ab18787]) c l7 n7
  exact lSr2 s24_B l8

def s25_T:=0x3c803c803c803c8
def s25_R:=[0,1,2,3]
def s25_E:=[(0,2,3),(1,1,3),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s25_B:bOK s25_T s25_R s25_E=true:=by decide +kernel
def s25_Z:=[(21845,5,[1,2,3],false)]
def s25_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s25_t:Tb:=(s25_C.map (mC true s25_Z),[],[[]],[3,6,7,8,9],[0,1,2,4,5,10,11,12,13,14,15])
def s25_PM:=[8,64,128,256,512]
def s25_QM:=[1,2,4,16,32,1024,2048,4096,8192,16384,32768]
def s25_C16:=t16 s25_t.cuts
def s25_K16:=t16 (s25_t.kws.map mK)
def s25_P:=[[0]]
def s25_d_5:=[q3]
set_option maxHeartbeats 0 in
theorem s25_L:Lw true s25_R s25_T 6:=by
  have z:∀ s∈s25_Z,SP true s25_R s25_T s:=zS 0 s25_B s5_B s5_L (zN)
  have tp:TP true s25_R s25_T s25_t:=mTP2 z
  have c:=mDC2 s25_B tp 1 2047 5 11 2048 17600780175361 0x7fffffffffffff s25_PM s25_QM s25_C16 s25_K16
  have l5:=lSF2 s25_d_5 0 [] (dH s25_P 2 5 [61376]) c (LN0 true s25_T 4)
  exact lSr2 s25_B l5

def s26_T:=0x6a6a6a6a6a6a6a6a
def s26_R:=[0,1,2]
def s26_E:=[(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s26_B:bOK s26_T s26_R s26_E=true:=by decide +kernel
def s26_Z:List SD:=[]
def s26_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s26_t:Tb:=(s26_C.map (mC true s26_Z),[],[[]],[1,3,5,6],[0,2,4,7])
def s26_PM:=[2,8,32,64]
def s26_QM:=[1,4,16,128]
def s26_C16:=t16 s26_t.cuts
def s26_K16:=t16 (s26_t.kws.map mK)
def s26_P:=[[0,1,2,3,4]]
def s26_d_1:=[[y3,yh]]
def s26_x_1:=t16 s26_d_1
def s26_d_2:=[[y3,yh,y1],[y3,yh,y0],[y3,yh],[yM,y3,y1],[yd,y3,y0]]
def s26_x_2:=t16 s26_d_2
def s26_d_3:=[qv]
set_option maxHeartbeats 0 in
theorem s26_L:Lw true s26_R s26_T 4:=by
  have z:∀ s∈s26_Z,SP true s26_R s26_T s:=zN
  have tp:TP true s26_R s26_T s26_t:=mTP2 z
  have c:=mDC2 s26_B tp 0 15 4 4 16 4369 65535 s26_PM s26_QM s26_C16 s26_K16
  have l1:=lSF2 s26_d_1 0 [] (dH s26_P 0 0 []) c (LN0 true s26_T 0)
  have n1:1=s26_d_1.length:=rfl
  have l2:=lSF2 s26_d_2 1 s26_x_1 (dH s26_P 2 2 [0]) c l1 n1
  have n2:5=s26_d_2.length:=rfl
  have l3:=lSF2 s26_d_3 5 s26_x_2 (dH s26_P 5 5 [4660]) c l2 n2
  exact lSr2 s26_B l3

def s27_T:=0x1af81af81af81af8
def s27_R:=[0,1,2,3]
def s27_E:=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s27_B:bOK s27_T s27_R s27_E=true:=by decide +kernel
def s27_Z:=[(43690,4,[1,2,3],false),(61455,5,[0,1,2],false),(65280,4,[0,1,2],false),(13107,4,[2,0,3],false),(50115,4,[0,1,3],false),(52428,3,[0,2,3],false)]
def s27_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(0,[(1,1,0)]),(4,[]),(2,[(1,0,1)]),(3,[(0,1,2)]),(0,[(1,2,0)]),(5,[])]
def s27_t:Tb:=(s27_C.map (mC true s27_Z),[],[[]],[3,4,5,6,7,9,11,12],[0,1,2,8,10,13,14,15])
def s27_PM:=[8,16,32,64,128,512,2048,4096]
def s27_QM:=[1,2,4,256,1024,8192,16384,32768]
def s27_C16:=t16 s27_t.cuts
def s27_K16:=t16 (s27_t.kws.map mK)
def s27_P:=[[0,3,1,2,9,5,14,10,13,4,11,12,6,7,18,8],[15,16,17,20,25,31,19,21,22,23,24,26,27,28,29,30],[32]]
def s27_d_3:=[yS::y1p::qn,yS::y2h::qn,[yS,y2O,y1,y2],[y3,y2h,yq,y0],y6c::qa]
def s27_x_3:=t16 s27_d_3
def s27_d_4:=[[y3,y1,y0,y1C,y2],q20,y3::y1::y2g::qn,yS::yQ::qa,yS::y0h::qa,y0h::q2C,q2C,y2M::y0h::q0l,y6d::q3,y6e::q3,yS::y0s::qa,y0s::y3::y2h::qn,y3::y2h::qn,y6f::y0s::q0l,y2O::q3,y0s::q1P,y2e::q3,y2P::q3,y3::y1::yT::qn,y6g::q3,y3::y1Z::qa,yU::q1P,y2N::q3]
def s27_x_4:=t16 s27_d_4
def s27_d_5:=[yQ::q3,y0h::q3,yS::q3,y0s::q3,q1A,yd::q3,yU::q3,q0h]
def s27_x_5:=t16 s27_d_5
def s27_d_6:=[q3]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_L:Lw true s27_R s27_T 7:=by
  have z:∀ s∈s27_Z,SP true s27_R s27_T s:=zS 1 s27_B s1_B s1_L (zE 2 3 s27_B s5_B s5_L (zS 8 s27_B s0_B s0_L (zS 0 s27_B s26_B s26_L (zE 1 2 s27_B s2_B s2_L (zS 2 s27_B s3_B s3_L (zN))))))
  have tp:TP true s27_R s27_T s27_t:=mTP2 z
  have c:=mDC2 s27_B tp 10 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) s27_PM s27_QM s27_C16 s27_K16
  have l3:=lSF2 s27_d_3 0 [] (dH s27_P 0 0 []) c (LN0 true s27_T 2)
  have n3:5=s27_d_3.length:=rfl
  have l4:=lSF2 s27_d_4 5 s27_x_3 (dH s27_P 38 47 [0x23110771979512ab01b1b2b4ab4b18b1b12b0802920622]) c l3 n3
  have n4:23=s27_d_4.length:=rfl
  have l5:=lSF2 s27_d_5 23 s27_x_4 (dH s27_P 159 64 [0x10e0574a433b010e181414601b54b65b71100b322bb00606014410023320860e0b80301bc4bd4be11b322bf00b200b80030b23b9391c00401e05151411233250,0xc151e0522c214151141400c333522c413144113e0ba3b30c50b9314153ba2e5]) c l4 n4
  have n5:8=s27_d_5.length:=rfl
  have l6:=lSF2 s27_d_6 8 s27_x_5 (dH s27_P 24 28 [0x1070a0b008030161b5133b6b7322]) c l5 n5
  exact lSr2 s27_B l6

def s28_T:=0x246eee20246eee2
def s28_R:=[0,1,2,3,4]
def s28_E:=[(0,0,1),(1,1,3),(2,2,6),(3,2,10),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s28_B:bOK s28_T s28_R s28_E=true:=by decide +kernel
def s28_Z:=[(16711935,7,[1,2,0,4],false),(1145324612,4,[2,3,4],false),(251662080,3,[0,1,4],false),(13369548,3,[2,4,0],false),(252641280,4,[0,3,1],false),(252645135,7,[0,3,1,4],false),(11141290,3,[4,1,2],true),(202116108,4,[3,0,4],false),(3855,3,[3,0,1],false),(4042264335,7,[1,3,0,2],false),(2863289685,6,[3,1,2,0],false),(2857740885,7,[1,2,0,4],false)]
def s28_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(0,[(2,0,3),(1,4,2)]),(0,[(1,2,0),(2,4,1)]),(2,[]),(0,[(0,2,0)]),(3,[]),(4,[(2,2,1)]),(1,[(1,2,0)]),(4,[]),(0,[(2,0,3),(1,4,2),(2,5,1)]),(5,[(0,0,2),(3,4,3)]),(6,[]),(5,[(1,0,2),(3,0,3)]),(7,[]),(0,[(1,2,0),(0,4,3)]),(8,[]),(9,[]),(10,[(2,3,1)]),(0,[(2,2,0),(3,2,3)]),(5,[(3,0,3),(3,4,2)]),(0,[(3,2,3),(3,4,0)]),(10,[(2,1,0)]),(5,[(3,0,3),(2,2,1)]),(9,[(2,0,1)]),(5,[(2,2,1),(1,4,0)]),(0,[(2,0,3)]),(0,[(0,0,3)]),(5,[(2,2,1),(3,4,3)]),(5,[(0,2,3),(1,0,4)]),(0,[(0,0,3),(1,4,1)]),(5,[(0,0,2)]),(0,[(1,2,0)]),(0,[(2,2,0)]),(11,[]),(5,[(3,0,2)]),(0,[(3,2,0)]),(10,[]),(5,[(0,0,3)]),(0,[(1,2,3)]),(0,[(3,2,3)]),(5,[(3,0,3)]),(5,[(2,2,1)]),(5,[(0,2,3)]),(0,[(1,0,3)]),(0,[(3,0,3)]),(5,[])]
def s28_t:Tb:=(s28_C.map (mC true s28_Z),[],[[]],[1,5,6,7,9,10,11,13,14,15,17,18,22,25],[0,2,3,4,8,12,16,19,20,21,23,24,26,27,28,29,30,31])
def s28_PM:=[2,32,64,128,512,1024,2048,8192,16384,32768,131072,262144,4194304,33554432]
def s28_QM:=[1,4,8,16,256,4096,65536,524288,1048576,2097152,8388608,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s28_C16:=t16 s28_t.cuts
def s28_K16:=t16 (s28_t.kws.map mK)
def s28_P:=[[1,9,4,7,0,6,14,2,12,16,27,3,8,5,17,31],[37,47,48,49,26,50,52,24,35,46,51,11,13,15,18,22],[54,55,56,59,32,33,34,40,42,53,57,58,61,62,63,30],[36,39,20,25,60,29,64,65,38,66,67,43,10,19,21,23],[28,41,68,69,70,71,44,72,73,74,75,45,76]]
def s28_d_4:=[[yb,y20,y09,y0,y4],[yb,y20,yl,y0,y4],[y2W,y45,y3,y1,y4],[yb,y46,y3,y1,y4],[yb,y46,y2X,y1,y4],[yb,y2Y,y09,y1,y4]]
def s28_x_4:=t16 s28_d_4
def s28_d_5:=[y20::y09::q1,[yb,y20,y3,y0,y4],yb::y21::yl::qe,y0U::y3::yl::qe,[yb,y47,y3,y1,y4],yb::y3::y6h::qe,[yb,y3,y1,y0,y6i,y4],y2W::q1K,yb::y3::y6j::qe,yb::y48::qS,[yb,y45,y3,y1,y4],yb::y3::y2X::qe,yb::y2X::qe,[yb,y3,y1,y0,y6k,y4],[yb,y3,y15,y1,y1d,y4],yb::y09::qe,y3::y1::y2Z::q2D,y2Y::qE,[y2Y,y09,y1,y2,y4]]
def s28_x_5:=t16 s28_d_5
def s28_d_6:=[y42::q7,y21::qq,y22::qE,y0b::qS,y3::y1::y49::q5,y3::y1::y49::qn,y1J::q3,y3::y1::y43::q5,yQ::y21::q1,[yb,y3,y1,y0,y4,yp],y3::y0M::q1,y20::q7,yb::y21::qS,yb::y3::yl::qe,y2W::yb::qS,y6l::yb::qS,yb::q1K,y0U::yb::qS,[yb,y3,y1,y0,y4a,y4],yb::y3::y15::qe,yv::yb::qS,y3::y15::y1::y2Z::q5,y3::y1::y2Z::q5,y3::y15::y1::q2D,y1r::qE,y0B::qS,y3::y09::q1,y09::q1,y44::q1,[y3,y1,y0,y4b,y4]]
def s28_x_6:=t16 s28_d_6
def s28_d_7:=[y1D::q7,y3::qq,yQ::q7,yA::q7,y2V::q7,y3::q18,y1q::q7,y21::q7,yb::qS,q2E,qV,yv::q7,y1s::q7]
def s28_x_7:=t16 s28_d_7
def s28_d_8:=[q7]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_L:Lw true s28_R s28_T 9:=by
  have z:∀ s∈s28_Z,SP true s28_R s28_T s:=zS 0 s28_B s6_B s6_L (zS 2 s28_B s1_B s1_L (zS 8 s28_B s3_B s3_L (zS 2 s28_B s3_B s3_L (zS 16 s28_B s0_B s0_L (zS 0 s28_B s10_B s10_L (zS 1 s28_B s4_B s4_L (zS 2 s28_B s0_B s0_L (zS 0 s28_B s4_B s4_L (zE 2 4 s28_B s17_B s17_L (zE 0 4 s28_B s25_B s25_L (zE 0 3 s28_B s27_B s27_L (zN))))))))))))
  have tp:TP true s28_R s28_T s28_t:=mTP2 z
  have c:=mDC2 s28_B tp 47 262143 14 18 262144 (oL [0x40001000040001,281476050456576,4398063288384,0x40001000040001]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) s28_PM s28_QM s28_C16 s28_K16
  have l4:=lSF2 s28_d_4 0 [] (dH s28_P 0 0 []) c (LN0 true s28_T 3)
  have n4:6=s28_d_4.length:=rfl
  have l5:=lSF2 s28_d_5 6 s28_x_4 (dH s28_P 55 77 [0xb644b70b60e07b70b0b0002b80b25b855352ba772bf3270b603bb0e0330b113b1b133b11f01bb]) c l4 n4
  have n5:19=s28_d_5.length:=rfl
  have l6:=lSF2 s28_d_6 19 s28_x_5 (dH s28_P 596 3 [0xe52c0c0242240e980e01078e10e2c10e630e5b0e16e10ef40b0e10e240e042e25250ef2026260ef0026624224006e15c25c20efc06e15c2c2556650010e43e1,0x51350ef4051350eb296b36621422400660c30e130e0c3c3f02c30e18025250e03030e123230e730211242240e430b6070e0802d7d7242240eaf03b7902525b80,0x8030e3c40b72c4f04bcc4c4260e230e120e0b005d85ba020e0b8400452655d8bf2bb535002020b22e232ce02002022c5200220c6202b9b92e0bc2e06252a2e03,0x225c5552325e0050c75540402565235cf2e102d0c822002aa2e25ba2772e035e0f055525230d9054040552bc252e0424a0550e5302d16bc66260e13066244203,0xd20e13023320070550e2330e0330800d3da0e2880e180e328da242240e4b1d3b19b1b11e29d49d4b1b1d4d1b111b1960e553153e10ef4053510e240e042e252,0x50ef202323030e210307070e030010e1121181db247740e6b600831e0dc37e10e031130107707d2010707e13e17e10efe031313e113310ef3040040e22e23235,594]) c l5 n5
  have n6:30=s28_d_6.length:=rfl
  have l7:=lSF2 s28_d_7 30 s28_x_6 (dH s28_P 609 52 [0xe6b40e01040b20e040e010e0b60eff0b2e1c0b4c0b4b2e10edc90e5b70e460ea1b40e16b80e1440e1c9ba0400bfbb0e11ce00b06c1b0c16c16b0c9b0c90e660,0xe010400cacb0e1440e010e0c50eaca0e5c60eb56656e15ca5ca0e410e0bd0e040e0d5040b50e010ef70bd0e88bd686bd6bd8d58d50ebb30e010400cbcb0e1440,0xb50ed10ef201dd1dd1e191190e21030808001001e0b5130108d60d6c7010301cf00310031313e2131313113311431341d60ee10e01040cb0e040010ef0010ed,0x31313e11331e18b50e1b5d0119b5b3b38b31b51b4848cc8b5840e2b70c6008010808001100110f0608cc0ccc8090101cc181e181190d9d104e06cdcd6d2d3dbd,0xc0e2cd060c70c86060de0df06cd6bc00f07f08009b50e2f00010a0a0010091e29f09b3b39b31f001b494aa9aa40e01060aa0ade0e01e0001a1a16116191190ef,0x2110e451353e1010b30e210f0a535104040e040f0b0f0c010e011f0df0e31010f0f11a31313131741b931740e51030b90700300130107b90b9df0110e1171373,0x1331373710eb60e010400f10f110e14400a0efe0156151e15159]) c l6 n6
  have n7:13=s28_d_7.length:=rfl
  have l8:=lSF2 s28_d_8 13 s28_x_7 (dH s28_P 34 63 [0xb6b7b8bab4bebeb44e1bfbbcec5b4bebeb44e1c64c7cfd0c84e1b4beb3b34e1]) c l7 n7
  exact lSr2 s28_B l8

def s29_T:=0xaf0c0000af0c0
def s29_R:=[0,1,2,3,4]
def s29_E:=[(0,16,17),(1,4,6),(2,2,6),(3,4,12),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s29_B:bOK s29_T s29_R s29_E=true:=by decide +kernel
def s29_Z:=[(2863311530,6,[1,2,3,4],false)]
def s29_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s29_t:Tb:=(s29_C.map (mC true s29_Z),[],[[]],[6,7,12,13,14,15,17,19],[0,1,2,3,4,5,8,9,10,11,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
def s29_PM:=[64,128,4096,8192,16384,32768,131072,524288]
def s29_QM:=[1,2,4,8,16,32,256,512,1024,2048,65536,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s29_C16:=t16 s29_t.cuts
def s29_K16:=t16 (s29_t.kws.map mK)
def s29_P:=[[0]]
def s29_d_6:=[q7]
set_option maxHeartbeats 0 in
theorem s29_L:Lw true s29_R s29_T 7:=by
  have z:∀ s∈s29_Z,SP true s29_R s29_T s:=zS 1 s29_B s25_B s25_L (zN)
  have tp:TP true s29_R s29_T s29_t:=mTP2 z
  have c:=mDC2 s29_B tp 1 16777215 8 24 16777216 (oL [281474993487873,68719480832,281474993487873]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) s29_PM s29_QM s29_C16 s29_K16
  have l6:=lSF2 s29_d_6 0 [] (dH s29_P 2 5 [61218]) c (LN0 true s29_T 5)
  exact lSr2 s29_B l6

def s30_T:=0xeee2ece0eee2ece0
def s30_R:=[0,1,2,3,4]
def s30_E:=[(0,4,5),(1,4,6),(2,1,5),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s30_B:bOK s30_T s30_R s30_E=true:=by decide +kernel
def s30_Z:=[(168430090,3,[3,4,1],false),(16711680,3,[2,0,1],false),(65535,4,[1,2,0,3],false)]
def s30_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s30_t:Tb:=(s30_C.map (mC true s30_Z),[],[[]],[5,6,7,10,11,13,14,15,17,21,22,23,25,26,27,29,30,31],[0,1,2,3,4,8,9,12,16,18,19,20,24,28])
def s30_PM:=[32,64,128,1024,2048,8192,16384,32768,131072,2097152,4194304,8388608,33554432,67108864,134217728,536870912,1073741824,2147483648]
def s30_QM:=[1,2,4,8,16,256,512,4096,65536,262144,524288,1048576,16777216,268435456]
def s30_C16:=t16 s30_t.cuts
def s30_K16:=t16 (s30_t.kws.map mK)
def s30_P:=[[0,1,3,4,2]]
def s30_d_4:=[yQ::q1,yb::qS]
def s30_x_4:=t16 s30_d_4
def s30_d_5:=[q7]
set_option maxHeartbeats 0 in
theorem s30_L:Lw true s30_R s30_T 6:=by
  have z:∀ s∈s30_Z,SP true s30_R s30_T s:=zS 1 s30_B s4_B s4_L (zS 16 s30_B s4_B s4_L (zS 0 s30_B s11_B s11_L (zN)))
  have tp:TP true s30_R s30_T s30_t:=mTP2 z
  have c:=mDC2 s30_B tp 3 16383 18 14 16384 (oL [72061992352890881,4503874522055680,281492157628480,0x400100040010004]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) s30_PM s30_QM s30_C16 s30_K16
  have l4:=lSF2 s30_d_4 0 [] (dH s30_P 0 0 []) c (LN0 true s30_T 3)
  have n4:2=s30_d_4.length:=rfl
  have l5:=lSF2 s30_d_5 2 s30_x_4 (dH s30_P 10 11 [137458958561]) c l4 n4
  exact lSr2 s30_B l5

def s31_T:=0x2ccf2c002ccf2c0
def s31_R:=[0,1,2,3,4]
def s31_E:=[(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s31_B:bOK s31_T s31_R s31_E=true:=by decide +kernel
def s31_Z:=[(2863311530,7,[1,2,3,4],false)]
def s31_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s31_t:Tb:=(s31_C.map (mC true s31_Z),[],[[]],[6,7,9,12,13,14,15,18,19,22,23,25],[0,1,2,3,4,5,8,10,11,16,17,20,21,24,26,27,28,29,30,31])
def s31_PM:=[64,128,512,4096,8192,16384,32768,262144,524288,4194304,8388608,33554432]
def s31_QM:=[1,2,4,8,16,32,256,1024,2048,65536,131072,1048576,2097152,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s31_C16:=t16 s31_t.cuts
def s31_K16:=t16 (s31_t.kws.map mK)
def s31_P:=[[0]]
def s31_d_7:=[q7]
set_option maxHeartbeats 0 in
theorem s31_L:Lw true s31_R s31_T 8:=by
  have z:∀ s∈s31_Z,SP true s31_R s31_T s:=zS 1 s31_B s6_B s6_L (zN)
  have tp:TP true s31_R s31_T s31_t:=mTP2 z
  have c:=mDC2 s31_B tp 1 1048575 12 20 1048576 (oL [1099512676353,1099512676353,1099512676353,1099512676353]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s31_PM s31_QM s31_C16 s31_K16
  have l7:=lSF2 s31_d_7 0 [] (dH s31_P 2 5 [61377]) c (LN0 true s31_T 6)
  exact lSr2 s31_B l7

def s32_T:=0x2ce02ce02ce02ce0
def s32_R:=[0,1,2,3]
def s32_E:=[(0,4,5),(1,4,6),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s32_B:bOK s32_T s32_R s32_E=true:=by decide +kernel
def s32_Z:=[(43690,4,[2,1,3],false),(21845,4,[1,2,3],false),(65280,4,[0,1,2],false),(52275,4,[0,1,2],false),(61680,3,[0,1,3],false)]
def s32_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,1,2)]),(1,[(0,0,1),(0,0,2)]),(1,[]),(1,[(0,0,1)]),(2,[]),(3,[]),(1,[(0,0,2)]),(0,[]),(4,[])]
def s32_t:Tb:=(s32_C.map (mC true s32_Z),[],[[]],[5,6,7,10,11,13],[0,1,2,3,4,8,9,12,14,15])
def s32_PM:=[32,64,128,1024,2048,8192]
def s32_QM:=[1,2,4,8,16,256,512,4096,16384,32768]
def s32_C16:=t16 s32_t.cuts
def s32_K16:=t16 (s32_t.kws.map mK)
def s32_P:=[[0,4,2,9,10,6,7,8,1,3,5,11]]
def s32_d_3:=[[y3,yh,yr,y0],[yd,y3,yr,y0]]
def s32_x_3:=t16 s32_d_3
def s32_d_4:=[y3::yh::qa,yd::q3,y3::yr::q2a]
def s32_x_4:=t16 s32_d_4
def s32_d_5:=[q3]
set_option maxHeartbeats 0 in
theorem s32_L:Lw true s32_R s32_T 6:=by
  have z:∀ s∈s32_Z,SP true s32_R s32_T s:=zS 1 s32_B s26_B s26_L (zS 0 s32_B s9_B s9_L (zS 8 s32_B s2_B s2_L (zE 1 3 s32_B s2_B s2_L (zS 4 s32_B s3_B s3_L (zN)))))
  have tp:TP true s32_R s32_T s32_t:=mTP2 z
  have c:=mDC2 s32_B tp 9 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s32_PM s32_QM s32_C16 s32_K16
  have l3:=lSF2 s32_d_3 0 [] (dH s32_P 3 3 [128]) c (LN0 true s32_T 2)
  have n3:2=s32_d_3.length:=rfl
  have l4:=lSF2 s32_d_4 2 s32_x_3 (dH s32_P 21 22 [0x293201a4050e050501134]) c l3 n3
  have n4:3=s32_d_4.length:=rfl
  have l5:=lSF2 s32_d_5 3 s32_x_4 (dH s32_P 24 26 [0x206220220206202037741b01e5]) c l4 n4
  exact lSr2 s32_B l5

def s33_T:=0x2ccfec002ccfec0
def s33_R:=[0,1,2,3,4]
def s33_E:=[(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s33_B:bOK s33_T s33_R s33_E=true:=by decide +kernel
def s33_Z:=[(855651072,3,[0,2,4],false),(1347440720,3,[1,3,4],false),(252641280,4,[0,1,3],false),(1431655765,7,[1,2,3,4],false),(2863311530,7,[1,2,3,4],false),(1145324612,4,[2,3,4],false),(21845,4,[1,2,3],false),(252645135,6,[0,1,3,4],false),(251662080,3,[0,1,4],false),(4278190335,6,[0,1,2,3],false)]
def s33_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[(1,1,3),(0,2,3)]),(4,[(0,0,2),(1,4,1)]),(5,[(1,1,0)]),(3,[(0,2,3),(2,0,4)]),(6,[]),(4,[(0,0,2),(3,4,0),(1,4,1)]),(3,[(0,0,2),(3,4,0),(1,4,1)]),(4,[(0,0,2),(1,4,1),(1,0,2)]),(3,[(0,0,2),(1,4,1),(2,5,3)]),(4,[(0,0,2),(1,0,2),(3,4,5)]),(5,[]),(3,[(0,0,2),(1,1,3),(3,4,5)]),(5,[(1,0,2)]),(4,[(0,0,3),(1,4,1)]),(7,[(0,1,3)]),(4,[(0,0,3),(1,4,1),(2,2,3)]),(4,[(1,0,1),(2,0,2)]),(8,[]),(4,[(1,0,1),(1,1,3)]),(7,[(0,1,2)]),(4,[(1,0,1),(0,4,2)]),(4,[(1,0,1),(0,4,3)]),(4,[(1,0,1),(2,4,3)]),(4,[(0,2,3)]),(4,[(3,2,3)]),(7,[(3,1,2)]),(4,[(2,0,1),(3,4,3)]),(3,[(0,0,2),(1,4,1)]),(3,[(0,0,2),(3,4,1)]),(4,[(0,0,2),(3,4,1)]),(4,[(0,0,2),(1,4,3)]),(3,[(0,0,2),(1,4,3)]),(4,[(0,0,2),(3,4,3)]),(4,[(3,1,2)]),(3,[(0,0,2),(1,1,3)]),(4,[(3,1,3)]),(4,[(2,2,3)]),(3,[(0,0,2),(2,2,3)]),(4,[(1,0,2),(3,1,4)]),(4,[(1,0,2),(0,4,3)]),(4,[(1,0,2),(2,4,3)]),(4,[(2,0,2),(1,4,1)]),(4,[(2,0,2),(1,4,3)]),(3,[(2,0,2),(1,4,3)]),(4,[(2,0,2),(3,4,3)]),(3,[(2,0,2),(1,1,3)]),(3,[(2,0,2),(2,2,3)]),(4,[(3,0,2)]),(4,[(0,0,3),(3,4,2)]),(4,[(1,0,3),(0,2,4)]),(4,[(3,0,3),(1,4,1)]),(4,[(3,0,3),(3,4,2)]),(4,[(1,1,2),(0,4,3)]),(4,[(3,1,2),(1,1,3)]),(3,[(1,1,3),(0,0,4)]),(4,[(1,1,3),(0,0,4)]),(4,[(1,1,3),(0,2,3)]),(4,[(1,1,3),(0,2,4)]),(3,[(1,1,3),(0,2,4)]),(4,[(0,2,3),(2,0,4)]),(4,[(0,2,3),(1,1,4)]),(9,[]),(3,[(2,2,3),(3,4,0)]),(4,[(2,2,3),(3,4,0)]),(4,[(3,2,3),(3,4,0)]),(4,[(3,2,3),(1,4,1)]),(7,[]),(3,[]),(4,[(1,0,1)]),(4,[(2,0,1)]),(3,[(2,0,1)]),(4,[(0,0,2)]),(3,[(0,0,2)]),(3,[(2,0,2)]),(4,[(1,0,2)]),(4,[(2,0,2)]),(4,[(0,0,3)]),(4,[(1,0,3)]),(4,[(2,0,3)]),(3,[(2,0,3)]),(4,[(3,0,3)]),(4,[(1,1,2)]),(3,[(1,1,2)]),(3,[(3,1,2)]),(4,[(1,1,3)]),(3,[(1,1,3)]),(3,[(1,2,3)]),(4,[(1,2,3)]),(3,[(2,2,3)]),(4,[])]
def s33_t:Tb:=(s33_C.map (mC true s33_Z),[],[[]],[6,7,9,10,11,12,13,14,15,18,19,22,23,25],[0,1,2,3,4,5,8,16,17,20,21,24,26,27,28,29,30,31])
def s33_PM:=[64,128,512,1024,2048,4096,8192,16384,32768,262144,524288,4194304,8388608,33554432]
def s33_QM:=[1,2,4,8,16,32,256,65536,131072,1048576,2097152,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s33_C16:=t16 s33_t.cuts
def s33_K16:=t16 (s33_t.kws.map mK)
def s33_P:=[[0,2,1,7,13,5,4,3,20,26,69,70,22,36,19,39],[21,15,16,30,17,93,104,111,38,74,76,95,97,28,102,103],[109,110,119,130,68,6,96,98,99,100,101,27,105,106,107,108],[123,127,129,55,64,75,78,164,89,29,31,112,41,114,115,117],[118,120,50,121,122,124,53,126,128,94,72,73,79,81,84,85],[86,88,92,23,113,116,42,125,54,56,59,60,61,63,131,77],[136,137,138,139,140,142,143,144,145,146,151,152,82,157,83,161],[162,165,168,169,87,171,176,90,91,8,9,10,11,12,14,18],[24,25,32,33,34,35,37,40,43,44,45,46,47,48,49,51],[52,57,58,62,65,66,67,71,132,133,134,135,141,147,148,149],[150,80,153,154,155,156,158,159,160,163,166,167,170,172,173,174],[175,177,178,179,180,181]]
def s33_d_5:=[[yb,y3,yN,y2,y4,yW],q04,[y3,y1e,yN,y2,y4],[y3,y1,y2i,y2,y4,yW],[y3,y1,yN,y0o,y2,yW],[y3,y1,y2i,y0i,y2,y4],[y4c,y3,y0,yN,y2,y4],y6m::q7,[y3,y1,y0,y6n,y2,y4],[y3,y1,y0,y2,y6o,y4],[yb,y3,y0i,y2,y4],[y3,y1,y0i,y2,y4,y2j],y2k::q04,[y3,y0i,y2,yw,y4],[y3,y1,y6p,y0i,y2,y4],y6q::q04,[y3,y1,y0i,y0o,y2,y4],y0V::q04,y1t::y2k::qE,y6r::y3::q5,y6s::q7,[y0L,y3,y1,y0o,y2,y4],y0V::y0L::qE,[y3,y1,y0,y2,y4d,y4],y6t::q7,[y3,y1,y0,y2,y6u,y4],[y0V,yb,yU,y3,y0,y4],[y3,y1,y0,y2,y4e,y4],[y3,y1,y0,y4f,y2,y4],y3::y1::y4f::q2D,[y0V,y3,y1,y1d,y2],y6v::qE,[y3,y1,y0,y6w,y2,y4],y3::y30::q1Q,ye::y3::y30::qe,y3::y6x::q1,y1s::y3::yO::q5,[ye,y3,y1,y0o,y2,yW],[y3,y1,y6y,y2,y4]]
def s33_x_5:=t16 s33_d_5
def s33_d_6_0:=[[yb,y3,y0,yN,y2,y4],[y3,y1,yN,y2,yn,y4],[y3,y1,yN,y2,y4,yW],[y3,y1,y0,y2i,y2,y4],y2T::q7,[y3,y1,y0,y4g,y2],y0q::q3,[y3,y1,y0,yN,y0o,y2,y4],y1G::q0t,y4h::q7,[y3,y1,y0,y2,y31,y4],y4i::q7,[y3,y1,y0,y23,y2,y4],[yM,y3,y1,y0,y4j,y2,y4],yM::y3::q1R,yb::yM::y3::q5,yM::ye::qE,yM::q02,yb::y3::yr::q5,[y3,yr,y1,y0,y0i,y2,y4],[y3,yr,y1,y0i,y2,y4],[y3,y1,y0,y0i,y2,y4],q04,[y1t,y3,yr,y1,y2,y4],[y3,yr,y1,y0,y2,y4,y2j],y2k::q0P,y3::yr::q1R,ye::q0P,[y3,yr,y1,y0,y2,y4,yW],y1H::q0P,[y3,yr,y1,y0,y0o,y2,y4],y0V::q0P,y0L::q7,y0L::qE,[y3,y1,y0,y2,yw,y4,yW],y1H::qL,[y3,y1,y0,y0o,y2,yw,y4],y0V::qL,[y3,y1,y0,y2,y6z],y1F::q3,[y3,y1,y0,y16,y2,y4],yb::q0V,[yb,y3,y1,y0,y2,y4a,y4],yb::yU::y3::q5,yb::qU,yb::y1H::q7,yb::q02,y0V::yb::q7,[y3,y1,y0,y4k,y2,y4],ye::yU::q7,yU::qU,y1H::yU::q7,yU::q02,y0V::yU::q7,y3::y1::y0::q2D,y3::y1::q2D,[y3,y1,y0,y2,y6A,y4],y6B::q7,ye::q2E,y0V::y3::y15::qa,[y3,y1,y0,y4l,y2,y4],y0B::q7,q2i,[y3,y1,y0,y6C,y2,y4]]
def s33_d_6_1:=[[yv,y3,y1,y0,y0o,y2],[y3,y1,y0,y6D,y2,y4],[y3,y1,y0,y2,y4b,y4],y3::y30::q1,y1s::q0u,ye::y1s::q7,y3::yO::q1,[ye,y3,y1,y2,yn,y4],[y3,y1,y0,y0o,y2,yn,y4],[y3,y1,y0,y2,y1f,yn,y4],q2F,[ye,y3,y1,y2,y4,yW],ye::q02,y3::y1e::q1,[y3,y1,y0,y0o,y2,yW],[y3,y1,y0,y6E,y2,y4],y4m::q7,y4c::q7,[y3,y1,y0,y2,y6F,y4],[y3,y1,y0,y0o,y2,yg],y3::yx::q1,y3::y6G::q1,y3::y6H::q1,[y3,y1,y0,y4n,y2,y4],[y3,y1,y4n,y2,y4]]
def s33_d_6:=(s33_d_6_0++s33_d_6_1)
def s33_x_6:=t16 s33_d_6
def s33_d_7:=[q0t,yM::q7,q0P,qL,yb::q7,yU::q7,q2E,qV,yv::q7,y1s::q7,q0u,ye::q7,qU,y1H::q7,q02,y3::qC,y0V::q7,y1G::q7]
def s33_x_7:=t16 s33_d_7
def s33_d_8:=[q7]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_L:Lw true s33_R s33_T 9:=by
  have z:∀ s∈s33_Z,SP true s33_R s33_T s:=zS 8 s33_B s3_B s3_L (zS 4 s33_B s3_B s3_L (zS 16 s33_B s2_B s2_L (zS 0 s33_B s15_B s15_L (zS 1 s33_B s27_B s27_L (zS 2 s33_B s1_B s1_L (zS 0 s33_B s14_B s14_L (zS 0 s33_B s32_B s32_L (zS 8 s33_B s3_B s3_L (zE 3 4 s33_B s7_B s7_L (zN))))))))))
  have tp:TP true s33_R s33_T s33_t:=mTP2 z
  have c:=mDC2 s33_B tp 93 262143 14 18 262144 (oL [0x40001000040001,281476050456576,4398063288384,0x40001000040001]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) s33_PM s33_QM s33_C16 s33_K16
  have l5:=lSF2 s33_d_5 0 [] (dH s33_P 107 11 [0xe0220e3220e020e12200221070062250ca362262020e2f3ef3f00f4050e76262f415050e2f4240e0f43b6b60e16210b7210311b910e0f44300220e455170e02,2259186360832]) c (LN0 true s33_T 4)
  have n5:39=s33_d_5.length:=rfl
  have l6_0:=lSF2 s33_d_6_0 39 s33_x_5 (dH s33_P 1296 40 [0xb3401018455b34e1b30e1ba884e000220e220e320e020600220e01b62e272b512b6ba02c002cb2212e1302c11001244b1426f18624762442f180e01410815485,0x12cc60e02002cbb1223113006600270e22010e010300842040e2225423522b923223323323323f4512213511454512313212123e121e021e3221e22542452212,0x1224424f46122145451212975cd21c132ce231b3221020cfd0331002600270e0260e010300220e38800207006060e72010e02040e03300110e02600270e020e0,0x10300220e5c2c2207006060e410e2100202003010de310e250e1840e31010e510e410e240e1880e2240e7102e00e020e4970c3030040e210e1880e08c40e1626,0xb864800b11060620b80e06b80e1c40b110e0bb0d10e162e1622b82e16227226020502018800b1002b12b12400232120662b802262b822b800662626020500d20,0xc400505cc002d32d42c50c60b1e0060df0f47df0df0e710bc0e1f48f49bb10031f4a3d1bc0e1840e28d20e3f000e346012040b2221b52f4b21020f19040120bd,0x22197c5101051340031040b43f4cc61132272e0620520e02001212342e1f012242280205800282822422f01205202008282805424024004f0124240e2505f020,0xf030b62b5b61231f1a02020012bd1231791f02f04031f053b41f033105453053f1b53353003f1b535305050e250580083e20301e101101e20010545401e35400,0x4f4d01010e11001f4e2e362272280e02010e12810023212f4ff50003f51310e1f000e4400840e0c7b522113020f06f52ba0102bd21397f0500f04b4300f53c70,0x2e007002060e720e4301020015f07502b2002b5125020b60520012bd795010e05001005503b400c7b72e1b72232e1622722b70201020100100221221b92f080,0x221322123103b723022b723223003b7212302010e2103f090023321b923301d50e08300207006060e310020e0330e033001002700660e21020e05010e0f5430,0xe1303b7082013b2221b910e01e00e2110e21d50e1441126264f550505e00012121e10011006600270e22010e010100110e21001100207006060e411010020f0a,0xe210100110e011207006060e510020100101001]) c l5 n5
  have l6_1:=lSF2 s33_d_6_1 39 s33_x_5 (dH s33_P 608 98 [0xe110030e1110e11e0042e232e2f0b210201221212f1c0021210e08350300207006060e48100200303010262643f1d35335f1d011012215500135500f0cd6330,0xf0c500f0d5f0bd7528255f0b218d606062070e0b1b10e3260010e2103020e2d7002200202010e81791003d810e06062070e0880e22010e210320e022722b6221,0x2e0120223f1e22f1e00c812002127921211321c806062070f560f5700110e3230010e210102c00e110e01100f1f7117177f1fc11001e031c81e13100f20f2111,0x2626f21f2005051202e21e0011006600270e3230010e11100100110e320e11006600270e02010e210300ca0caf58ca00cd0e13f222e232f222e21020512e0121,0x201210e0110e611030d90e06062070e0110e32f2300110e2101010010e16062070f590f5a00110e22010e210110e01006062070e0f5b30e22010e21030e0300,0xc92e1c92232e16227228020102050010021212100212123103c923022c923223003c9212302080e2103100232123301d90]) c l5 n5
  have l6:=(LNa l6_0 l6_1)
  have n6:89=s33_d_6.length:=by decide +kernel
  have l7:=lSF2 s33_d_7 89 s33_x_6 (dH s33_P 1366 28 [0x25424522a242272649274b02624424f5c2124141241e24544ba541152a412f0e1a212c01a24cb244c124e03cc21141cd23ce11cf072f0f69062f107b00112440,0xc30c40bb0d1031101d2304f0f2f10022a2a22f1000def0f212de012414100d30d4001041a002c51212c60100766be947dab00606be4da046be4da64da006be46,0x460bcbf01f00f19f02f030c3b1f1a1a04403f04101f053040404c70bc040404b100f06b1f08b1f09d50f0a005454054f2454454004f24574b006075649545405,0x40d3504c7040404405058008414a04014f1c4f0c8d68f0d0bf4d70c80443f2301441f5d0307b3db69064bf7b00bcbe018f5e0bb8104403f5f101f60304db4bf0,0x4b3db4bfb34bf00b3db4b34b304ba0d440bc0404f25040480088f268f27f280f290547b006546907044510f61540104be5301510305454054f0754454004f075,0x4540505040404f250505c200f2ac2f2bc2f2cf2d0f2e0073639373b00603f1133013f1133133003f1131130110133f62f6303131a030f64030f653e004010e11,0x410133100f2f1311b913301f3005545451e354454f661e271e261e14545141e331ef40f671e2f681e001e06901e07b001301e001e0010f69010f6a1e004f123f,0x3101e33f3100f12f121e101010e21e1411001e5f320110575656571e23f6b5311533f6c533f6d3e055453513f3353153353f33511315414545331e0411f341f3,0x51e131130d8f132f14022a2a22f1400d8f1327f14b0060726f139212d802f0e01a0e2f6e040bb04010f3411a012dc2b2dc1212011f36010f6f301e0032f157b0,0x262b269272c384248f702dca1e0231121832b2b22f15b222b22a22f1582b2b2212b21a22c51f0688f2af2f11f35112dc11a12f371a2f381182b5f392f16b5212,0x1271f1622f16b52b5f3921212721212612c0211f08d6f26f2b1e2f7121211411212f371e22121e0f3a1e2f7221211f731e027212621231123112112311231e22,0x3bd23322121223323bd21211221f09f0df27f2c1e22121121e231e17397331397317736773673373971131cec613e043f7433d5d7f28f2d3311f323113f75113,0x31f361f3811f3a1131e03e01f3b1e0330ddf3c3dd01e33dd00ddf3c1e271b00101161901010e21010f760101041001e40101e1f3b1e001031e461e071e041e0f,0x771e731e03b4b43f3db41e33f3db43b4b41e5f0ac8f29f2e1f301ef10d9107336906337b00304030f780133f79f7a03131a0113e003d033013d033133003d031,0x130cf010e210310081e133011d91]) c l6 n6
  have n7:18=s33_d_7.length:=rfl
  have l8:=lSF2 s33_d_8 18 s33_x_7 (dH s33_P 46 81 [0xb09f17b0b09a9f17b0b09b0b09b09f17b09b09abaf0eac0cbc1cccdcecfc3ac4abbad1ad2d3d4c5c6]) c l7 n7
  exact lSr2 s33_B l8

def s34_T:=0xafcfa000afcfa
def s34_R:=[0,1,2,3,4]
def s34_E:=[(0,0,1),(1,8,10),(2,0,4),(3,1,9),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s34_B:bOK s34_T s34_R s34_E=true:=by decide +kernel
def s34_Z:=[(572662306,3,[4,3,2],true),(202116108,3,[0,3,4],false),(3342387,3,[0,2,4],false)]
def s34_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s34_t:Tb:=(s34_C.map (mC true s34_Z),[],[[]],[1,3,4,5,6,7,10,11,12,13,14,15,17,19],[0,2,8,9,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
def s34_PM:=[2,8,16,32,64,128,1024,2048,4096,8192,16384,32768,131072,524288]
def s34_QM:=[1,4,256,512,65536,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s34_C16:=t16 s34_t.cuts
def s34_K16:=t16 (s34_t.kws.map mK)
def s34_P:=[[1,0,2]]
def s34_d_5:=[q7]
set_option maxHeartbeats 0 in
theorem s34_L:Lw true s34_R s34_T 6:=by
  have z:∀ s∈s34_Z,SP true s34_R s34_T s:=zS 1 s34_B s4_B s4_L (zS 2 s34_B s3_B s3_L (zS 0 s34_B s3_B s3_L (zN)))
  have tp:TP true s34_R s34_T s34_t:=mTP2 z
  have c:=mDC2 s34_B tp 3 262143 14 18 262144 (oL [0x40001000040001,281476050456576,4398063288384,0x40001000040001]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) s34_PM s34_QM s34_C16 s34_K16
  have l5:=lSF2 s34_d_5 0 [] (dH s34_P 12 12 [17669513281792]) c (LN0 true s34_T 4)
  exact lSr2 s34_B l5

def s35_T:=0x8faf80008faf8
def s35_R:=[0,1,2,3,4]
def s35_E:=[(0,2,3),(1,1,3),(2,0,4),(3,1,9),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s35_B:bOK s35_T s35_R s35_E=true:=by decide +kernel
def s35_Z:=[(168430090,3,[1,3,4],false),(11141290,3,[1,2,4],false)]
def s35_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s35_t:Tb:=(s35_C.map (mC true s35_Z),[],[[]],[3,4,5,6,7,9,11,12,13,14,15,19],[0,1,2,8,10,16,17,18,20,21,22,23,24,25,26,27,28,29,30,31])
def s35_PM:=[8,16,32,64,128,512,2048,4096,8192,16384,32768,524288]
def s35_QM:=[1,2,4,256,1024,65536,131072,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s35_C16:=t16 s35_t.cuts
def s35_K16:=t16 (s35_t.kws.map mK)
def s35_P:=[[0,1]]
def s35_d_5:=[q7]
set_option maxHeartbeats 0 in
theorem s35_L:Lw true s35_R s35_T 6:=by
  have z:∀ s∈s35_Z,SP true s35_R s35_T s:=zS 1 s35_B s3_B s3_L (zS 1 s35_B s3_B s3_L (zN))
  have tp:TP true s35_R s35_T s35_t:=mTP2 z
  have c:=mDC2 s35_B tp 2 1048575 12 20 1048576 (oL [1099512676353,1099512676353,1099512676353,1099512676353]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s35_PM s35_QM s35_C16 s35_K16
  have l5:=lSF2 s35_d_5 0 [] (dH s35_P 6 7 [15012096]) c (LN0 true s35_T 4)
  exact lSr2 s35_B l5

def s36_T:=0x606060606060606
def s36_R:=[0,1,2]
def s36_E:=[(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s36_B:bOK s36_T s36_R s36_E=true:=by decide +kernel
def s36_Z:List SD:=[]
def s36_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s36_t:Tb:=(s36_C.map (mC true s36_Z),[],[[]],[1,2],[0,3,4,5,6,7])
def s36_PM:=[2,4]
def s36_QM:=[1,8,16,32,64,128]
def s36_C16:=t16 s36_t.cuts
def s36_K16:=t16 (s36_t.kws.map mK)
def s36_P:=[[0,1,2,3]]
def s36_d_1:=[[yc,yN],[yS,yM]]
def s36_x_1:=t16 s36_d_1
def s36_d_2:=[[y1,y0,yc],yS::q2a,[y3,y0,yN],[yM,y3,y0]]
def s36_x_2:=t16 s36_d_2
def s36_d_3:=[qv]
set_option maxHeartbeats 0 in
theorem s36_L:Lw true s36_R s36_T 4:=by
  have z:∀ s∈s36_Z,SP true s36_R s36_T s:=zN
  have tp:TP true s36_R s36_T s36_t:=mTP2 z
  have c:=mDC2 s36_B tp 0 63 2 6 64 65 4095 s36_PM s36_QM s36_C16 s36_K16
  have l1:=lSF2 s36_d_1 0 [] (dH s36_P 0 0 []) c (LN0 true s36_T 0)
  have n1:2=s36_d_1.length:=rfl
  have l2:=lSF2 s36_d_2 2 s36_x_1 (dH s36_P 4 4 [257]) c l1 n1
  have n2:4=s36_d_2.length:=rfl
  have l3:=lSF2 s36_d_3 4 s36_x_2 (dH s36_P 4 4 [291]) c l2 n2
  exact lSr2 s36_B l3

def s37_T:=0x6e206e206e206e2
def s37_R:=[0,1,2,3]
def s37_E:=[(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s37_B:bOK s37_T s37_R s37_E=true:=by decide +kernel
def s37_Z:=[(255,3,[2,0,1],false),(65280,4,[0,1,2],false),(21845,4,[1,2,3],false),(3855,4,[3,0,1],false),(43690,3,[3,1,2],true),(52428,4,[2,0,3],false),(43605,5,[1,2,0],false)]
def s37_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(2,[(2,0,1)]),(1,[(2,1,2)]),(6,[])]
def s37_t:Tb:=(s37_C.map (mC true s37_Z),[],[[]],[1,5,6,7,9,10],[0,2,3,4,8,11,12,13,14,15])
def s37_PM:=[2,32,64,128,512,1024]
def s37_QM:=[1,4,8,16,256,2048,4096,8192,16384,32768]
def s37_C16:=t16 s37_t.cuts
def s37_K16:=t16 (s37_t.kws.map mK)
def s37_P:=[[0,2,1,3,4,5,10,12,9,11,13,6,7,14,8]]
def s37_d_4:=[[y3,y1,y0,y2L,y2],yM::yA::q0l,y3::yt::qa,yM::ye::q1v,[y3,y1,y0,y0i,y2],y3::y0C::qa]
def s37_x_4:=t16 s37_d_4
def s37_d_5:=[yA::q3,[y3,y1,y0,yc,y2],yM::q3,y3::yr::qa,ye::q3]
def s37_x_5:=t16 s37_d_5
def s37_d_6:=[q3]
set_option maxHeartbeats 0 in
theorem s37_L:Lw true s37_R s37_T 7:=by
  have z:∀ s∈s37_Z,SP true s37_R s37_T s:=zS 0 s37_B s4_B s4_L (zS 8 s37_B s36_B s36_L (zS 0 s37_B s9_B s9_L (zS 0 s37_B s2_B s2_L (zS 1 s37_B s4_B s4_L (zS 2 s37_B s0_B s0_L (zE 0 3 s37_B s5_B s5_L (zN)))))))
  have tp:TP true s37_R s37_T s37_t:=mTP2 z
  have c:=mDC2 s37_B tp 9 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s37_PM s37_QM s37_C16 s37_K16
  have l4:=lSF2 s37_d_4 0 [] (dH s37_P 10 10 [8878432321]) c (LN0 true s37_T 3)
  have n4:6=s37_d_4.length:=rfl
  have l5:=lSF2 s37_d_5 6 s37_x_4 (dH s37_P 95 101 [0x41e03843022014115641e1313419445110220144133530220563b035335b137041002020a030020e120401050b20200370020]) c l4 n4
  have n5:5=s37_d_5.length:=rfl
  have l6:=lSF2 s37_d_6 5 s37_x_5 (dH s37_P 24 25 [0x15181613122b335937225322a]) c l5 n5
  exact lSr2 s37_B l6

def s38_T:=0x2cfc20002cfc20
def s38_R:=[0,1,2,3,4]
def s38_E:=[(0,4,5),(1,5,7),(2,1,5),(3,2,10),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s38_B:bOK s38_T s38_R s38_E=true:=by decide +kernel
def s38_Z:=[(1145324612,4,[3,2,4],false),(2863311530,7,[2,1,3,4],false)]
def s38_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s38_t:Tb:=(s38_C.map (mC true s38_Z),[],[[]],[5,10,11,12,13,14,15,18,19,21],[0,1,2,3,4,6,7,8,9,16,17,20,22,23,24,25,26,27,28,29,30,31])
def s38_PM:=[32,1024,2048,4096,8192,16384,32768,262144,524288,2097152]
def s38_QM:=[1,2,4,8,16,64,128,256,512,65536,131072,1048576,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s38_C16:=t16 s38_t.cuts
def s38_K16:=t16 (s38_t.kws.map mK)
def s38_P:=[[1,0]]
def s38_d_7:=[q7]
set_option maxHeartbeats 0 in
theorem s38_L:Lw true s38_R s38_T 8:=by
  have z:∀ s∈s38_Z,SP true s38_R s38_T s:=zS 2 s38_B s0_B s0_L (zS 1 s38_B s37_B s37_L (zN))
  have tp:TP true s38_R s38_T s38_t:=mTP2 z
  have c:=mDC2 s38_B tp 2 4194303 10 22 4194304 (oL [17592190238721,0x4000010000040,72057611217801216,262144]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) s38_PM s38_QM s38_C16 s38_K16
  have l7:=lSF2 s38_d_7 0 [] (dH s38_P 36 37 [0x11010110010010010010100101010101010e9]) c (LN0 true s38_T 6)
  exact lSr2 s38_B l7

def s39_T:=0xfe0e0000fe0e0
def s39_R:=[0,1,2,3,4]
def s39_E:=[(0,4,5),(1,4,6),(2,1,5),(3,16,24),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s39_B:bOK s39_T s39_R s39_E=true:=by decide +kernel
def s39_Z:=[(2857740885,6,[1,2,0,4],false)]
def s39_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s39_t:Tb:=(s39_C.map (mC true s39_Z),[],[[]],[5,6,7,13,14,15,16,17,18,19],[0,1,2,3,4,8,9,10,11,12,20,21,22,23,24,25,26,27,28,29,30,31])
def s39_PM:=[32,64,128,8192,16384,32768,65536,131072,262144,524288]
def s39_QM:=[1,2,4,8,16,256,512,1024,2048,4096,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s39_C16:=t16 s39_t.cuts
def s39_K16:=t16 (s39_t.kws.map mK)
def s39_P:=[[0]]
def s39_d_5:=[q7]
set_option maxHeartbeats 0 in
theorem s39_L:Lw true s39_R s39_T 6:=by
  have z:∀ s∈s39_Z,SP true s39_R s39_T s:=zE 0 3 s39_B s25_B s25_L (zN)
  have tp:TP true s39_R s39_T s39_t:=mTP2 z
  have c:=mDC2 s39_B tp 1 4194303 10 22 4194304 (oL [17592190238721,0x4000010000040,72057611217801216,262144]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) s39_PM s39_QM s39_C16 s39_K16
  have l5:=lSF2 s39_d_5 0 [] (dH s39_P 2 3 [238]) c (LN0 true s39_T 4)
  exact lSr2 s39_B l5

def r_T:=0x373027e0323022e0
def r_R:=[0,1,2,3,4,5]
def r_E:=[(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,4,20),(5,8,40)]
set_option maxHeartbeats 0 in
theorem r_B:bOK r_T r_R r_E=true:=by decide +kernel
def r_Z:=[(1347440720,4,[4,3,1],false),(0xf000f000000000,4,[0,1,4],false),(75058848482372,4,[5,2,3],false),(0xffff00000000,7,[2,0,3,1],false),(0xf0000000f000000,3,[5,0,1],false),(0x5500000055000000,3,[5,2,1],false),(43690,3,[2,3,1],false),(0x5555000000000000,3,[3,2,1],false),(0xcccc3333cccc3333,6,[3,5,0,2,1],false),(56294136348672,3,[0,3,2],false),(0x5555555500000000,7,[3,4,2,1],false),(0x1100110011001100,3,[4,5,2],false),(858993459,4,[0,2,4,3],false),(4294967295,8,[2,0,3,4,1],false),(5570645,4,[2,1,4],false),(15728880,4,[0,1,4],false),(0xf0f000000000,3,[0,1,3],false),(0x9999999999999999,8,[2,5,4,3,0],false),(0xcccccccc33333333,9,[3,2,0,4,1],false),(0xff0000000000,3,[1,2,0],true),(0x4444444400000000,4,[3,4,2],false),(0x1111111100000000,3,[4,3,2],false),(0xffffffff00000000,9,[3,2,0,4,1],false),(0xcc33cc33cc33cc33,7,[5,4,2,0,1],false),(0x3333333333333333,6,[3,2,0,4,5],false),(65535,5,[0,2,1,3],false),(0xffff0000ffff,8,[5,2,0,3,1],false),(0xff0000ffff0000ff,9,[5,2,0,3,1],false),(0xcccc00000000,4,[2,0,3],false),(61680,3,[0,1,3],false),(0xff00ff00ff00ff00,6,[5,4,0,2,1],false),(0xffff0000ffff0000,6,[3,5,2,0,1],false),(0xaaaa5555aaaa5555,8,[5,2,3,0,1],false),(0xf0000000f00,3,[5,0,1],false),(0xff00ff0000ff00ff,9,[3,2,0,4,1],false),(0xc3c3c3c3c3c3c3c3,6,[0,5,3,4,1],false)]
def r_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(1,0,2)]),(2,[]),(3,[(1,1,0),(3,3,1),(3,5,4)]),(2,[(3,1,0)]),(2,[(1,0,1)]),(4,[]),(5,[]),(1,[(1,0,1)]),(6,[]),(7,[]),(0,[(0,2,1)]),(1,[]),(0,[(2,2,1)]),(2,[(3,0,2)]),(3,[(0,0,3),(1,1,4),(0,3,2)]),(8,[(2,2,4)]),(9,[]),(10,[(1,3,1),(0,2,4)]),(10,[(0,3,2)]),(11,[]),(12,[]),(13,[(1,1,4),(2,5,2),(2,0,3)]),(10,[(2,2,1)]),(14,[(2,0,2)]),(10,[(2,2,1),(3,4,3)]),(10,[(1,0,1),(0,3,4)]),(15,[(1,0,1)]),(3,[(1,0,2)]),(3,[(1,1,3),(1,0,1)]),(16,[]),(3,[(0,0,2)]),(10,[(2,3,1),(3,3,1)]),(15,[(1,0,2)]),(10,[(3,3,2),(1,4,0)]),(13,[(3,4,0),(1,5,2),(3,1,6)]),(17,[(3,4,0),(2,0,2)]),(17,[(3,0,1),(1,5,4)]),(18,[(1,2,1),(0,4,5),(1,6,3)]),(19,[]),(13,[(1,4,3),(2,0,3),(0,0,5)]),(13,[(2,4,3),(1,5,1),(2,0,3)]),(13,[(2,0,3),(0,5,4),(1,6,1)]),(13,[(2,0,3),(2,5,4),(1,6,2)]),(13,[(2,0,3),(3,5,4),(1,1,6)]),(2,[(0,2,0)]),(10,[(0,3,2),(0,2,1)]),(10,[(0,3,2),(2,2,1)]),(10,[(2,3,0)]),(10,[(2,3,0),(3,2,0)]),(10,[(2,3,0),(0,2,1)]),(10,[(2,3,0),(3,4,2),(2,2,1)]),(15,[]),(10,[(1,3,1),(3,0,4)]),(17,[(3,4,1),(2,0,2)]),(20,[(2,2,1)]),(21,[]),(22,[(0,4,1),(1,2,5),(2,1,3)]),(22,[(0,4,1),(1,2,5),(0,1,3)]),(13,[(3,4,0),(2,0,3)]),(20,[]),(22,[(3,4,1),(1,5,0),(0,1,3)]),(13,[(3,4,0),(1,5,2),(2,0,3)]),(22,[(3,4,1),(1,5,0),(2,1,3)]),(3,[(2,0,1)]),(22,[(2,4,0),(1,5,2),(3,1,0),(1,5,7)]),(14,[]),(23,[(2,2,1)]),(22,[(2,4,0),(1,5,2),(2,1,3)]),(22,[(2,4,0),(1,5,2),(0,1,3)]),(14,[(3,1,0),(2,0,2)]),(3,[(2,3,2),(3,4,0)]),(22,[(1,4,3),(3,1,0),(1,0,3),(0,4,7)]),(24,[(3,1,0)]),(3,[(0,3,0),(1,1,4)]),(13,[(2,0,3),(0,5,4)]),(3,[(2,0,3)]),(25,[]),(26,[(0,4,3),(3,1,3)]),(27,[(2,1,3),(3,5,4)]),(26,[(1,1,3),(3,1,0),(0,4,3)]),(26,[(2,1,3),(3,1,0),(1,6,2)]),(26,[(0,4,3),(1,1,3)]),(3,[(3,0,2),(0,3,2),(3,5,0)]),(26,[(1,1,3),(3,1,0),(1,6,2)]),(3,[(3,1,2)]),(3,[(0,3,0)]),(28,[]),(29,[]),(22,[(2,1,3),(1,5,4),(2,5,0),(3,2,6)]),(3,[(3,0,3),(1,1,4)]),(3,[(1,0,2),(3,1,4)]),(3,[(2,0,2),(1,4,1)]),(26,[(3,1,0),(1,5,2),(0,6,3)]),(3,[(0,3,2),(3,4,0)]),(17,[(2,0,4)]),(13,[(1,1,4),(0,5,0)]),(13,[(0,4,0),(1,1,5)]),(13,[(1,1,4),(2,5,2)]),(13,[(1,1,4),(0,0,3)]),(13,[(1,1,4),(2,0,3)]),(17,[(2,0,2)]),(13,[(1,1,4),(1,2,3)]),(13,[(2,4,2),(1,5,1)]),(22,[(3,4,1),(1,5,0),(3,2,6)]),(13,[(1,1,4),(0,5,2)]),(26,[(2,4,3),(1,5,2)]),(27,[(1,2,4),(3,2,0)]),(10,[(0,2,1)]),(10,[(1,0,1)]),(27,[(1,2,4),(2,1,3)]),(30,[]),(22,[(1,2,4),(2,5,0),(3,6,1)]),(10,[(2,3,0),(3,4,2)]),(31,[]),(22,[(1,2,4),(0,1,0),(1,2,6)]),(22,[(1,2,4),(0,1,0)]),(17,[(2,0,2),(3,5,1)]),(17,[(2,0,2),(3,0,1)]),(17,[(2,0,2),(0,3,1)]),(17,[(3,0,1),(3,5,3)]),(17,[(0,3,1),(1,0,5)]),(22,[(3,2,4),(0,1,0)]),(24,[(2,1,3)]),(3,[(3,1,3)]),(26,[(1,2,1),(0,4,5)]),(10,[(2,3,1)]),(26,[(1,2,1),(0,5,3)]),(26,[(1,2,1)]),(13,[(0,4,0),(1,5,3)]),(13,[(3,4,0),(1,5,2)]),(18,[(1,2,1),(0,4,5)]),(10,[(0,3,2),(1,4,1)]),(24,[]),(17,[(0,0,2)]),(17,[(3,0,1)]),(17,[(0,3,1)]),(13,[(2,4,2),(1,5,3)]),(13,[(1,4,3),(2,0,3)]),(13,[(1,4,3),(0,0,5)]),(13,[(1,4,3),(1,2,3)]),(13,[(1,4,3),(3,2,5)]),(13,[(2,4,3),(1,5,1)]),(13,[(2,4,3),(2,0,3)]),(32,[(2,1,3)]),(13,[(2,0,3),(2,5,4)]),(3,[(1,1,0)]),(10,[(1,0,1),(0,2,4)]),(27,[(3,2,1),(1,5,3)]),(22,[(1,2,0),(0,1,5)]),(26,[(3,2,1),(3,5,3)]),(27,[(3,2,1),(1,1,3)]),(10,[(1,0,2)]),(17,[(2,3,4)]),(14,[(0,0,2)]),(33,[]),(22,[(1,2,0),(0,4,5),(2,1,3)]),(22,[(2,1,3),(1,5,0),(3,2,6)]),(17,[(1,3,4)]),(17,[(2,2,4)]),(22,[(1,2,3),(0,4,5),(2,1,3)]),(13,[(1,1,3),(3,4,5)]),(3,[(0,0,1)]),(17,[(3,4,1)]),(10,[(3,2,0),(1,0,1)]),(17,[(1,1,4)]),(18,[(0,4,1),(1,2,5)]),(27,[(0,4,1),(1,2,5)]),(32,[(0,4,1)]),(22,[(0,4,1),(1,5,0),(3,2,6)]),(22,[(1,4,0),(0,1,5)]),(22,[(2,4,0),(3,5,1)]),(22,[(2,4,0),(3,5,1),(2,1,3)]),(22,[(0,4,1),(2,1,3)]),(18,[(1,2,4),(2,1,3)]),(13,[(3,4,0)]),(27,[(3,4,1),(1,5,3)]),(22,[(3,4,1),(1,5,0)]),(22,[(3,4,1),(1,5,0),(0,1,6)]),(23,[]),(22,[(3,4,1),(2,1,3)]),(22,[(2,1,3),(0,5,4)]),(26,[(3,1,0)]),(13,[(0,4,0)]),(23,[(0,4,0)]),(27,[(1,4,3),(0,3,0)]),(23,[(3,2,0)]),(26,[(0,4,3)]),(22,[(0,4,1),(1,5,0)]),(22,[(1,4,0),(2,1,3)]),(22,[(2,4,0),(0,1,3)]),(22,[(2,4,0),(2,1,3)]),(13,[(2,4,2)]),(13,[(1,4,2)]),(13,[(1,4,2),(1,5,3)]),(22,[(2,4,0),(1,5,2),(3,5,1)]),(22,[(2,4,0),(1,5,2),(3,1,0)]),(27,[(2,4,3),(1,5,2)]),(22,[(0,4,1),(2,5,0)]),(22,[(2,4,0),(1,5,3),(3,1,0)]),(22,[(2,4,0),(2,5,3),(3,1,0)]),(22,[(2,4,0),(3,1,0),(1,5,6)]),(22,[(1,4,3),(3,1,0),(1,0,3)]),(22,[(1,4,3),(3,1,0),(3,0,5)]),(3,[(0,2,3)]),(22,[(1,4,3),(3,0,5),(1,6,2)]),(13,[(2,4,3),(1,5,2)]),(13,[(1,2,3),(3,4,5)]),(26,[(1,1,3),(0,4,5)]),(0,[(1,1,0)]),(22,[(1,1,0),(1,0,3),(0,4,6)]),(26,[(2,1,3),(3,1,0)]),(22,[(3,1,0),(3,5,4)]),(22,[(3,1,0),(3,5,4),(1,2,6)]),(27,[(3,1,0),(3,5,3)]),(34,[(3,1,0),(1,5,3)]),(34,[(3,1,0),(1,0,3),(0,4,6)]),(27,[(3,2,0),(0,1,3)]),(22,[(3,1,0),(1,0,3),(0,4,6)]),(27,[(3,1,3),(0,4,3)]),(26,[(0,3,0),(1,2,5)]),(13,[(2,0,3)]),(22,[(2,1,3),(0,5,4),(1,6,2)]),(22,[(2,1,3),(1,5,4),(2,5,0)]),(22,[(2,1,3),(1,5,4),(3,2,6)]),(22,[(2,1,3),(2,5,4),(1,6,0)]),(3,[(3,0,3)]),(22,[(2,1,3),(1,5,0),(0,4,6)]),(3,[]),(22,[(2,1,3),(2,5,0)]),(22,[(2,1,3),(2,5,0),(3,6,4)]),(3,[(2,0,2)]),(22,[(2,1,3),(1,5,0)]),(13,[(0,0,3)]),(13,[(3,1,4)]),(13,[(1,1,4)]),(17,[]),(10,[]),(27,[(1,2,4)]),(22,[(1,2,1),(3,4,5)]),(17,[(0,0,3)]),(27,[(1,2,4),(1,1,3)]),(22,[(1,2,4),(2,1,0)]),(17,[(3,0,3)]),(27,[(3,2,4)]),(27,[(3,2,4),(1,1,3)]),(22,[(3,2,4),(2,1,0)]),(27,[(3,2,4),(2,1,3)]),(10,[(3,3,2)]),(26,[(2,4,3)]),(13,[(1,4,3)]),(13,[(2,4,3)]),(10,[(2,2,0)]),(26,[(1,2,1),(2,1,3)]),(22,[(1,1,0),(3,2,5)]),(13,[(1,2,3)]),(27,[(3,2,1),(3,5,4)]),(34,[(3,2,1),(3,5,4)]),(27,[(3,2,1)]),(26,[(1,2,3)]),(22,[(1,2,0),(0,4,5)]),(22,[(1,2,0),(2,5,3)]),(26,[(3,2,3),(3,5,4)]),(27,[(2,1,3)]),(27,[(3,1,0)]),(27,[(0,3,0)]),(13,[(1,1,3)]),(22,[(1,2,3),(0,4,5)]),(26,[(3,1,3)]),(22,[(1,2,3),(3,0,5)]),(27,[(3,2,0)]),(22,[(0,4,1),(1,2,5)]),(22,[(1,1,0),(0,4,5)]),(27,[(0,4,1),(1,5,3)]),(27,[(0,4,1)]),(18,[(0,4,1)]),(22,[(1,4,1),(3,2,5)]),(22,[(1,1,0),(3,4,5)]),(22,[(1,4,1),(2,5,3)]),(34,[(2,4,1),(1,5,2)]),(26,[(2,4,1),(3,5,3)]),(22,[(2,4,1),(1,5,3)]),(35,[]),(22,[(3,4,1),(3,5,0)]),(27,[(3,4,1)]),(22,[(0,4,1)]),(22,[(0,4,0),(1,2,5)]),(27,[(1,4,3)]),(27,[(1,1,3)]),(22,[(2,4,0),(3,1,0)]),(27,[(3,1,3)]),(22,[(3,0,4)]),(22,[(2,4,0),(1,5,2)]),(22,[(2,4,0),(1,5,3)]),(22,[(2,4,0),(2,5,3)]),(22,[(2,4,0),(1,1,0)]),(27,[(2,4,3)]),(22,[(1,4,3),(3,1,0)]),(22,[(1,4,3),(3,0,5)]),(22,[(2,4,3),(3,1,0)]),(22,[(0,1,0),(1,2,5)]),(22,[(0,1,0),(2,4,5)]),(34,[(3,2,0)]),(22,[(3,0,1)]),(22,[(1,1,0),(2,5,3)]),(22,[(0,1,0)]),(22,[(1,1,0)]),(34,[(3,1,0),(1,0,3)]),(22,[(3,1,0),(1,0,3)]),(22,[(2,1,3)]),(22,[(2,1,3),(1,5,4)]),(22,[(2,1,3),(3,5,4)]),(22,[(2,1,3),(2,5,4)]),(13,[]),(27,[]),(22,[(3,1,4)]),(22,[(2,1,4)]),(22,[(1,4,1)]),(22,[(0,4,0)]),(22,[(2,0,4)]),(22,[(1,4,0)]),(22,[(2,0,1)]),(22,[])]
def r_t:Tb:=(r_C.map (mC true r_Z),[],[[]],[5,6,7,9,13,20,21,25,28,29,37,38,39,40,41,42,45,52,53,56,57,58,60,61],[0,1,2,3,4,8,10,11,12,14,15,16,17,18,19,22,23,24,26,27,30,31,32,33,34,35,36,43,44,46,47,48,49,50,51,54,55,59,62,63])
def r_PM:=[32,64,128,512,8192,1048576,2097152,33554432,268435456,536870912,137438953472,274877906944,549755813888,1099511627776,2199023255552,4398046511104,35184372088832,4503599627370496,9007199254740992,72057594037927936,0x200000000000000,0x400000000000000,0x1000000000000000,0x2000000000000000]
def r_QM:=[1,2,4,8,16,256,1024,2048,4096,16384,32768,65536,131072,262144,524288,4194304,8388608,16777216,67108864,134217728,1073741824,2147483648,4294967296,8589934592,17179869184,34359738368,68719476736,8796093022208,17592186044416,70368744177664,0x800000000000,281474976710656,562949953421312,0x4000000000000,0x8000000000000,0x40000000000000,0x80000000000000,0x800000000000000,0x4000000000000000,0x8000000000000000]
def r_C16:=t16 r_t.cuts
def r_K16:=t16 (r_t.kws.map mK)
def r_P:=[[0,6,2,1,12,7,9,4,20,8,17,19,28,30,114,111],[10,52,66,23,21,133,228,48,60,175,31,13,237,25,39,45],[86,11,5,88,24,18,221,27,95,123,34,182,97,64,74,236],[101,55,109,103,77,87,183,96,130,313,108,85,235,268,226,128],[155,192,238,36,73,250,193,106,91,59,76,252,255,249,233,113],[187,251,234,135,231,332,46,147,177,57,100,204,323,324,259,63],[136,179,266,14,335,32,68,104,171,220,325,326,328,333,35,71],[125,126,157,172,342,344,345,414,75,170,272,289,314,334,337,338],[341,356,368,371,58,405,67,411,69,79,456,263,340,346,348,350],[352,390,398,428,446,161,173,191,207,211,336,343,351,42,363,364],[365,367,369,374,56,382,385,386,406,407,421,425,427,431,433,434],[443,444,448,453,454,457,458,461,467,468,469,478,482,487,490,134],[515,522,163,628,678,728,180,189,190,208,254,283,327,329,330,357],[43,359,361,362,47,375,376,387,391,392,393,394,396,399,401,417],[418,422,424,429,436,437,439,451,465,466,471,472,473,483,484,488],[489,98,139,523,533,601,607,612,619,637,659,681,752,779,803,232],[271,277,290,15,354,40,366,50,372,373,379]]
def r_d_3:=[y32::ya::qn,y0w::y32::qn]
def r_x_3:=t16 r_d_3
def r_d_4:=[[ya,yx,y0,yF,y2],[y6,yd,y1K,yk,y2],y0e::yk::yx::qn,y6I::q0x,[y6,y0w,y17,yP,y2],yX::y0w::y17::qn,y6J::q0x,y6K::qK,[y1,y0,y6L,yF,y2],[y0w,yx,y0,yF,y2],y32::qK,[y3,y0t,yx,y0,yj],y6::y0r::y6M::q2a,[y1g,y3,y0t,y1,y4]]
def r_x_4:=t16 r_d_4
def r_d_5_0:=[[y6,ya,y1,y8,yG,y2],[ye,ya,yx,y8,y0,y4],y6::ya::yx::y8::qn,[y6,ya,y1,y8,yK,y2],y6::ya::y1::y33::qn,y6::ya::y1::y4o::qn,y6::ya::y0N::y8::qn,yy::yx::y8::q6,yy::y1::y33::q6,yy::y0N::y8::q6,[yy,y1,y8,y0,y2,y08],y6::y4p::qz,[y6,y1,y8,y0,y0D,y2],y6::y24::qz,[yu,yA,yk,y1,yi,y2],y1h::y4q::qs,yv::y4r::qs,[yv,y00,yH,y0,yc,y2],yH::q1L,[yH,y1,y0,y1L,y2,y5],yH::y1::yc::q16,[yV,y1,y0,y4s,y4,y5],yk::yt::ql,[y6,y3,yt,y0,y0p,y5],yt::y2m::q5,yk::q1S,y6::yL::y0r::q6,y34::yL::q5,y0E::y35::q5,y34::yL::y35::q5,y34::yL::y4t::q5,[yL,y2n,y0,y2,y36,y4],yL::y2n::q5,yk::q1T,y4u::y3::q0b,yC::y6N::q3,yC::y6O::q3,[y1,y4v,y0,y2o,y2,y4],y37::qT,y3::y6P::q1,y1M::y1::y0X::q6,yH::qP,yH::q21,y0O::ya::yl::qe,[ya,y3,y1,y0,y2p,yg],[ye,ya,y3,yx,y0,yj],y6::ya::q0x,[y6,ya,y1,yP,yF,y2],yX::ya::q0x,[ya,y1,y0,yF,y2,yg],ya::y3::yx::yP::qn,[ye,y1g,ya,y3,y1,y4],y6::y2q::yf::q6,[y6,y0F,yd,y1,yf,y2],[yh,y1,yf,y4w,y0,y4],y6::y6Q::q0Q,[y6,y1,yf,y0,y2,y6R],y6::y1::yf::y2m::qn,[y6,y1,yf,y0,y2,y38],[y6,y1,yf,y2,yE],[y1,yf,y4w,y0,y4],y6::y6S::q1v,[y6,y7,y0r,y1,yN,y2],[y6,y7,y3,y1,y4x,y2]]
def r_d_5_1:=[[yu,yk,y0v,y1,y2,y4],yV::y4y::q1,yV::y4y::qB,[y6,y1N,y3,y1,ym],[y3,y1,y0,y0D,ym,y4],y4z::y3::qB,yV::yk::qB,[yV,y1,y0,y6T,ym,y4],[y25,yV,y1,yi,y0,ym],y4z::yV::qB,[y3,y1,y0,y6U,ym,y4],[y6,y7,yd,y1K,y3,y2],[y6,yd,yy,yk,y1,y2],[y6,yd,y3,yk,yD,y2],[y6,yd,y3,y1,y0D,y2],y3::y0Y::q0M,y3::y4A::q06,[y6,y4B,y02,y1,y0,y5],y6::y39::q3,y6::y0Z::q0m,[y6,y3,y1,y0,y2o,y2],yb::yl::y0t::qe,y0O::y10::yl::qe,y6::yl::q0m,y6::y3::y1u::qa,yl::y0t::qe,y6::yl::y1u::qa,[y6,y3,y4C,y1,yG,y2],[y6,y3,yk,y1,yG,y2],[y3,y0t,y1,y0,y4,y0n],y0U::y3::y0t::qe,y6::y4D::q3,yb::y3::y6V::qe,[ye,y0e,y3,yx,y0,y5],y6::y0e::q0m,y0e::yk::q0y,y0e::q21,y7::y0e::y3::yx::qn,yv::y0w::q0x,y6::yt::qK,y6::y17::qK,y6::y0w::q0x,[y6,y3,yk,y1,yP,y2],[y6,y17,yP,yF,y2,y5],[y6,y0w,y1,yP,yF,y2],[y3,y1,y0,y6W,y2,y08],y3::yx::qK,yX::y17::qK,y0w::y17::yP::q5,yX::y0w::q0x,yt::q11,y17::q11,[y1,y0,y6X,yF,y2,y4],[y0w,y1,y0,yF,y2,yg],yx::qK,[y1,y0,y6Y,yF,y2,y5],[y2r,y3,y1,yP,y2,y4],[y3,y0t,y1,y0,yj,yg],y0B::y3::y0t::qe,[y3,yk,yx,y0,y2,yj],[y1i,y1,y0,y6Z,y2,y4],yv::yy::q0m,y3a::y4E::q2,[y19,y3,y0N,y1,y0,y5]]
def r_d_5_2:=[[ye,y3,yx,y1,yE,y4],[y19,y3,yx,y1,y0,y5],yy::yk::q0y,y3::yy::y1::y0c::qn,y3::y1::yB::y0c::qn,y6::y0d::q0m,y6::y2s::q3,[y6,y3,yk,y1,yK,y2],[y6,y3,y1,y0,y2t,y2],[y6,y2u,y3,y1,y2v,y2],[y6,y3,y4F,y1,yK,y2],y4G::q0R,yX::yy::q0m,y3b::q0R,y06::yy::q0m,y6::y1K::q0m,y3::y0y::y0X::q6,[y3,y1,y0X,y0,y2,y08],y4H::q1m,y6::y0r::q0m,y6::y0r::y70::qa,y7::y3::y3c::qa,y3::y3c::qf,[y3,y1,yB,y0,y2,y3d],y6::y71::q3,y3b::q07,y6::y0P::q1b,y6::y0P::q0m,y0P::qP,[y6,y0P,y1,y0,y2,y04],y6::y3e::q0m,y6::y3::y72::qa,[y6,y3,yk,y1,y0,y0p],y6::y73::q3,[y3,y1,y0,y74,y2,y08],y6::y02::q0m,y6::y4I::y3f::qa,y6::y75::y02::qa,y6::y26::q0m,y6::y3::y76::qa,y6::y77::q3,y3::y0t::yx::qe,[y1g,y3,yk,y1,y2,y4],y1::y78::y0c::q5]
def r_d_5:=(r_d_5_0++(r_d_5_1++r_d_5_2))
def r_x_5:=t16 r_d_5
def r_d_6_0:=[yC::yt::qp,y00::yL::y8::q5,y1::y8::y0::y2w::q9,[y6,y1,y0a,y8,yc,y2,y5],y1::yf::q1c,yC::q0n,y00::qA,y1::y8::y0::y79::q9,y1::q0C,[y1,y8,y0,y0x,y9,y4],[y00,y1,y8,y0,y1a,y2],yC::y00::qz,yx::y8::qc,y1::y8::y0::y1L::q9,y1::y8::yc::q16,y1b::y1c::y8::q5,y1b::q1C,[y6,y0b,yo,y1,y8,y0,y5],y6::y1M::qp,y6::ya::yh::qz,[ya,y1,y8,y0,y2,y0f],ya::y1::y8::yG::q5,[yb,ye,ya,y1,y8,y0,y4],y6::yb::ya::qz,y6::ya::y1::y0a::y8::qn,[ya,y1,y8,y0,y2,y2x],ya::y1::y8::y3g::q5,[y0b,ye,ya,y1,y8,y0,y4],y6::y0b::ya::qz,ya::yO::y8::q5,ya::y1::y4J::q5,yR::ya::qq,yR::ya::qz,[ye,ya,y1,y8,y0,y4,yg],[y6,ya,y1,y8,y0,y2,yg],yX::y6::ya::qz,y6::ya::yD::qz,y3h::y6::ya::qz,y6::ya::y1::y27::y8::qn,[y6,ya,y1,y8,y0,y2,yI],y06::y6::ya::qz,ya::yx::y8::q5,ya::y1::y8::yK::q5,y7a::y3::qp,y3::y0Y::qp,[y6,y3,y1,y8,yG,y2,y5],y0Q::y3::qq,y4K::qA,[y7,y3,y1,y0a,yi,y2],[y3,y1,y0,y2,y7b,y4],[y3i,y1,y8,y0,y2,y2x,y5],[y6,y3,y1,y0,y1O,y5],[y7,y3,y1,y0,y1O,y4],[y3,y1,y0,y2,y7c,y4],y7d::y3::qp,y3::y1::y7e::y8::q6,[y6,y3,y1,y0T,y8,y0,y9],[y3,y1,y0T,y8,y0,yE,y4],y3::y1::y7f::q5,[y6,y0b,y3,y1,y8,y0,y9],y4L::y3::qq,[y0b,y3,y1,y8,y0,yE,y4],[y0b,y3,y1,yi,y0,y9],[y6,y0b,y3,y1,y0,y9]]
def r_d_6_1:=[y4L::q7,[y0b,y3,y1,y0,yE,y4],[y7,y3,y1,y4M,y2,y4],[y6,y1,y8,y0,y0m,y2,y5],y3j::q0N,y6::y3j::qd,[yu,y7,y3,y1,y8,yi,y2],ye::y3::yx::y8::q1d,ye::y3::y1::y2y::q1d,y3::y1::y8::yJ::yi::qn,yy::y1::y8::q0f,y6::y0d::qp,y6::y3::yx::y8::q6,y6::y3::y1::y2y::q6,[y6,y3,y1,y8,yK,y2,y5],[y3,y1,y8,y0,y2,y08,y4],yX::yy::qp,yy::yD::qp,y3h::yy::qp,yy::y1::y27::y8::q6,[yy,y1,y8,y0,y2,yI,y5],y06::yy::qp,[y6,yy,y1,y8,y0,y2,y01],y6::y3k::yy::qz,y6::y7::yy::qz,[y6,yy,y1,y8,y0,y9,y2],y6::y3::y1::y33::q6,y06::y3::y1::y4N::q6,y6::y02::qp,y6::y3::y1::y4o::q6,y6::y26::qp,y6::y3::y0N::y8::q6,y6::y3::y1::y7g::q6,y12::y6::y3::qz,y6::y3::y1::y8::yJ::qn,[y6,y3,y1,y8,y0,y2,y08],[y1,y8,y0,y0D,y2,y4],y3::y1::y8::y0c::q5,y7::y3::yx::y8::q5,y7::y3::y1::y2y::q5,y1v::qq,[y6,y7,y3,y1o,y1,y2],[y3,y1,y0,y2,y7h,y4],y3::y1::y7i::q5,[yu,y7,yA,y3,y1,yi,y2],yu::yA::qT,yA::yk::qF,yA::y3::y1::yJ::yi::qn,y6::yA::q0S,y6::yA::qT,y6::yA::q2g,yA::q03,y06::y4O::qd,y6::yA::y02::q2,y6::yA::q1b,y12::y6::yA::q3,y6::yA::q0m,y6::yA::y3::y1::yJ::qn,y6::yA::qP,yA::yk::qC,yA::q00,yv::yt::q0i,yH::yt::qc,y1h::yt::q0i]
def r_d_6_2:=[y4q::yt::qc,[y00,yL,y0,y2,y4,yp],yv::yH::qs,[yv,y00,y1,y0,yc,y2,yp],y4r::qZ,yH::y1::yc::q0e,yu::yH::y1::yc::q9,y6::yH::y1::qs,y7::yH::qX,yH::q0W,y1w::yH::qb,yC::yH::y1::qs,y00::yH::qX,[yH,y1,y0,yc,y2,yg,y5],yH::q1e,[y1,yc,yn,yp,yg,y5],[y6,y1,y0G,yc,y2,y5],[y1,y0,y0x,y9,y4,yp],yx::y1::q0i,[y1,y0,y1L,y2,yp,y5],[y1,yc,y2,yE,y4,yp],yL::yh::yf::q0,[yV,y1,y0,yc,ym,y4,y5],y3::yt::qm,[y6,y3,y1,yc,ym,y5],[y3,y1,y0,y4s,ym,y4,y5],yC::y3::q0K,[y6,yd,y3,yt,y2,y5],yC::yt::q0n,[y00,y3,y1,y0,y2,y4,y0W],yC::y3::yt::q0b,y00::y3::yt::ql,yv::q1f,y1h::q1f,y3l::q1f,yk::yt::q1,y6::y3::yt::q0b,y7::y3::yt::ql,y3::yt::y0::y9::q1l,y0j::y6::y3::yt::q6,[y3,y1,y0,y2,y4P,y4],yt::yf::q1c,yC::yt::yf::q6,y00::yt::yf::q5,[yC,y3,yt,y0,y2,y0W,y5],y00::y3::q1S,yk::yt::q5,y7j::q1n,[y6,y3,yt,y0,y2,y0W,y5],y7::y3::q1S,[y3,yt,y0,y9,y2,y4,y0W],[y3,yt,y0,y2,y4P,y4],y1h::yC::yL::y3::q6,yb::yL::yl::q0,yX::y6::yL::y3::q6,[y3,y1,y0,y2,y36,y4],y00::y0E::yL::q5,yL::y35::y3::q5,[yL,yV,y0,y2,y4Q,y4,y5],yL::yV::q0,yL::y4t::y3::q5,[yL,y3,y0,y2,y36,y4],yl::q22,yC::yl::q2]
def r_d_6_3:=[y3::y1::y0::y7k::q9,[y6,y3,y1,yP,yc,y2,y5],[y6,y3,y1,y0,y18,y2,y5],yk::q23,y7::y3::q1T,[y3,y1,y0,y0x,y9,y4,yj],[yC,y3,y1,y0,y18,y2,y5],yC::y00::q1g,y00::y3::q1T,[y3,y1,y0,y18,y2,yg,y5],[y3,y1,y0,y18,y9,y2,y4],[y3,yx,y0,yc,y2,yj,y5],[y3,y1,y0,y1L,y2,yj,y5],y3::y1::y0::y7l::q9,[y3,y1,yc,y2,yE,y4,yj],[y3,y1,y0,y2,y3m,y4,yj],y6::y09::y1::qs,y09::q0W,yv::yk::qX,yv::y3::q1L,yv::yC::y00::q3,yv::y3::y1::yc::q16,yv::q2j,y6::y1::y0X::qs,y6::y0r::y1::qs,[y6,y3,y1,y0,y7m,y2,y5],[y6,y3,y1,y0,yc,y0p,y5],yC::y1::y0X::qs,y1h::yC::y00::q3,y3l::yC::y00::q3,[y3,y1,y0,y2,y4R,y4],yC::y02::q2,yC::y3::y7n::q2,[yC,y3,y1,y0,y2,y4R],y1g::y3::y1::yc::q9,y4u::q4,y1j::qA,y4S::yo::q2,[y3,y1j,y1,y0,y1O,y4],yl::y1I::qo,y3::y1I::yx::qo,y3::y4T::qb,[y3,y1,y0,y2,y4U,y4],[y6,yz,y3,y1,ym,y5],y3::y1::y3n::yi::qn,y6::y02::q2,y7o::y6::q3,y6::y3::y1::y3n::qn,y3::y1::y7p::q5,y3::y1::y4v::q5,y6::y4V::q1h,y7q::q7,y0H::qT,yH::y1::y0::y2z::q9,yH::y1b::yo::q1,yv::yH::yo::q6,y6::yH::yo::q2,y7::yH::yo::q1,yH::yo::q8,y1M::qQ,[y6,yo,y1,y0G,y2,y5],y7::y3::y37::q1,y3o::qV,yo::yk::y1::ql]
def r_d_6_4:=[yv::y3o::q7,yv::yo::qT,y07::y1M::q2,y6::yo::y1::y0X::q6,y07::yo::yD::q2,y6::y0P::yo::q2,y6::yo::y1::y1k::q6,y3::y0Y::qQ,yv::y7::yH::q0l,[yv,yH,y3,y0,y9,y2],y3::y1::y0::y7r::q9,y6::y7::y3::y0M::qa,y6::y3::y0M::qf,y3::y0M::qt,y3::y0M::qh,y3::y1::y0::y7s::q9,yH::q01,y0l::yH::q0L,y3::y7t::qb,yH::q24,yH::q0D,yH::y2A::qb,ye::yH::q2k,y6::y7::yH::q3,y6::yH::q0X,yH::q1D,y7::yH::y3::q0y,yH::q2l,yH::q1E,y7u::q0D,[ye,y3,yx,y1,y0,yp,y5],[y7,y3,yD,y1,y0,y2,yp],[y6,y7,y3,y1,y0G,y2],[y6,y3,y1,y0G,y9,y2],[y3,y1,y0,y2,y08,yp],[y3,y1,y0,y2,y7v,y4],[y3,y1,y0c,y0,y2,yp],[y7,y3,yx,y1,y0,y2,yp],y7w::q7,[ya,y1,yf,y0,y2,y4,y0u],ya::yh::q0j,y6::ya::yh::q0Q,ya::q0j,y6::ya::qA,y6::ya::q0Q,yV::ya::q1,yV::ya::qB,[ya,y3,y1,yG,y0,ym,y4],[y6,ya,y3,y1,y0,ym],ya::yl::q0E,yb::ye::ya::yl::qe,yb::ya::yl::qF,ya::yl::qF,y6::ya::yl::qa,[y6,ya,y3,y1,yG,y2],ye::ya::q1K,ya::y3::y1::y4W::q5,ya::y3::y1::y4X::q5,y0U::ye::ya::qS,yb::y0O::ya::qS,y4Y::q0A,[ya,y3,y1,y0,y2p,y2,y4],[ye,ya,y3,y1,y0,yj,yg],y0B::ye::ya::qS]
def r_d_6_5:=[y6::ya::y3::y1::yP::qn,[y6,ya,y3,y1,yP,y2],[ya,y1,yP,y0,yF,y2,y4],ya::q0Y,yX::ya::y3::y1::yP::qn,[ya,y3,y1,yP,y0,y2,yg],[ya,y3,yx,y0,y2,yj],[ya,y3,y1,yK,y0,y2,yj],ya::y1i::q1,ya::y3::y1::y4Z::q5,ya::y09::y1::yq::q5,ye::ya::y09::q1,y6::ya::y09::qa,ya::yO::y50::q5,ye::ya::y3::yx::qe,y02::ya::q1,y6::ya::y3::yx::qa,[y6,ya,y3,y1,yK,y2],y6::ya::y0r::qa,y06::ya::q07,[y6,ya,y3,y1,y0,y0p],y6::ya::y1::y1k::qn,y6::y02::ya::qa,y6::ya::y3::y0y::qa,y6::ya::y3::y0N::qa,y1g::q0A,yk::yh::qA,y6::yy::q0n,yk::qA,y3::y1::yf::yJ::q5,y1::yf::q1u,[y3,y1,y0,y2,y38,y4],y1::yf::qm,y1::yT::yf::q1d,y0F::yd::qA,[y6,yd,y1,yf,y2,y5],[y0F,y1,yf,y0,y2,y4,y0u],y3p::qA,y0I::q0j,y6::y0I::q0Q,y1l::yf::q0,y0F::yh::q0j,y6::y0F::yh::q0Q,yh::y1::yf::y2m::q5,[y1,yf,y0,y2,y1P,y4],[y6,y1,yf,yN,y2,y5],y0q::q0n,y0F::y1::yf::ql,[y1,yf,y0,y1O,y4,y5],y1::yf::y3q::q1d,y51::y1::yf::q9,[y1,y52,yf,y0,y9,y4],[y53,y1,yf,y0,y9,y4],y1::y7x::yf::q5,y0F::q0j,y6::y0F::qA,y6::y0F::q0Q,yZ::yf::q0,y7y::qb,yR::q0n,y7::q0j,[y1,yf,yi,y0,y9,y2],y6::y1::yB::yf::q6,y6::y1::yf::y7z::q6]
def r_d_6_6:=[y6::y1::y7A::yf::q6,[y6,y1,yf,y0,y2,y01],y6::y7::q0Q,[y6,y1,yf,y0,y9,y2],y1::yf::y2m::q5,y1::yf::yJ::q5,y0g::yf::q0,[y1,yf,y0,y2,y38,y4],y1::yf::y0::q16,y0J::q1M,y0I::y3::qB,y6::yd::y0I::q1v,[y3,y3p,y1,y0,y0z,y4],y7B::y3::qo,y3::yk::q0Z,[y3,y1,yJ,y0,y0z,y4],y3::y1::y7C::q5,y6::y3::q1F,y7D::q7,y1x::q25,y3::yk::q0w,yX::q25,[y3,y1,y0,y2,y3d,y4],y6::y1l::q1h,y7::y1l::qE,y1l::q2h,[y3,y1,yi,y0,y2,y1P],y6::y2q::y3::yh::q6,y6::y7E::qd,y6::y3::q0K,y6::y7::yd::q1v,[y6,y3,y1,y0,y2,y1P],[y6,y3,yh,y1,y2,yE],[y3,yh,y1,y0,y0D,y2,y4],y7F::q7,y0q::yl::q2,[y6,y0r,y1,y0,yN,y2,y5],[y6,y3,y1,y0,y4x,y2,y5],[yX,y6,y7,y3,y1,yN,y2],[y6,y7,y3,y1,y3r,y2],[y3,y1,y0,y23,y9,y4,yj],[y3,y1,y0,ym,y0f,y5],[y7,yd,y3,y1,y2,y0f],[y7G,y1,y0,y2,y0f,y5],y6::yM::y3::q0M,[yu,y7,y3,y0v,y1,y2,y4],yk::y0v::q1,y3::y0v::qt,[y3,y1,y0,y2,y7H,y4],yV::q05,yV::y1::y1m::q5,yd::yV::y0H::q0,yd::y25::yV::q1,[yV,y1,y1m,y0,ym,y4],[y6,y3,y1,y1m,y0,ym],y7I::yV::y1::qm,yd::yV::y0H::qm,yd::y25::yV::qB,[y6,y7,yd,y3,y1,ym],y1N::y3::qB,y25::yV::q1,yV::qg,y6::yV::q2,y7::yV::q1]
def r_d_6_7:=[[y3,y1,y0,y0m,ym,y4,y5],[y6,ye,y3,y1,ym,y5],[y3,y1,yi,y0,y9,ym],[y6,y3,y1,y0,y9,ym],y3::yk::q2m,[y3,y1,yJ,y0,ym,y4],y3::y1::y54::q5,[y3,y1,y0,ym,y04,y4],[y3,y1,y0,ym,yE,y4],y6::y3s::q0K,y7::y3s::qB,y7::yV::y3::qB,y1w::yV::y1::qm,y25::yV::qB,[yV,y1,yi,y0,ym,y5],y6::yV::q0K,y7::yV::qB,[y6,yZ,y3,y0,ym,y5],[y7,yZ,y3,y0,ym,y4],[y3,y1,y0,y1Q,ym,y4,y5],[y6,y3,y1,yG,ym,y5],[y7,y3,y1,yi,y0,ym],[y3,y1,yi,y0,y2B,ym],y6::y3::yD::q0K,[y6,y3,y1,y0,ym,y01],[y6,y7,y3,y1,y0,ym],[y6,y3,y1,y0,y2B,ym],y3::yk::qB,[y3,y1,y54,y0,ym,y4],[y3,y1,y0,ym,y7J,y4],y7::y3::qB,y7K::q7,[y3,y1,yT,y0,y1R,y4],[y3,y1,y0,ym,y28,y5],[y3,y1,y3t,y0,ym,y4],[y6,y7,yd,y3,y1,yT],y1N::q12,y3::yx::q1U,y6::y3::yy::q1V,y6::y3::yD::q1V,[y7,y3,y1,y0,y0p,y4],[y3,y1,y0,y2,y55,y4],yd::y10::q1C,[y6,yd,y3,y1,y0m,y2,y5],[y7,yd,y3,yO,y2,y4],yR::y7::yd::q1v,[yu,yd,y3,yk,y1,y2,y4],[y3,y1,yi,y0,y2,y1R],y6::yd::y1K::y3::q6,[y6,y7,yd,y3,yy,y1,y2],[y6,y7,yd,y3,yB,y2],[y6,y7,yd,y3,yD,y1,y2],[y6,y7,yd,y3,yD,y2],[y6,y3,y1,y0,y2,y7L],y6::y1N::q3,y6::yd::y1N::q1v,[y6,yd,y3,yk,y1,y2],[y6,yd,y3,y1,yJ,y2],[y6,y3,y1,y0,y2,y1R],yd::q0k,y2n::q0T,y2n::q7,y6::yy::y1::y1S::q6,y7::y3::y1::y0i::q1l]
def r_d_6_8:=[[y6,y3,yr,y1,y0,y3u,y5],y3::y0Y::y1::q0b,[y3,y1,y0,y56,y7M,y2,y5],y3::yy::yr::q06,y6::y3::y4T::q2,[y6,y3,yr,y1,y0,y57,y5],y07::q1w,y07::y3::yr::q06,y0j::q1w,y6::y58::qd,y58::q1w,[y3,yr,y1,yB,y0,yI,y5],y6::y3::y4A::q2,y6::y3::yr::q0M,y0j::y3::yr::q06,y6::y3v::yr::q06,y6::y02::yr::q06,y6::y4B::y3::q06,y6::y7::y0Z::q3,y39::q7,y0Z::qT,y0Z::qy,y0Z::q1E,y0O::q13,[y6,y3,y1,y0,y3w,y2,y5],y3::y7N::q1x,y3::yk::q1x,y3::y1::y0k::q1u,[y3,y1,y0,y2,y7O,y4],y3::y1::y0k::q16,y3::y1::y1T::yi::qn,y6::y7P::qd,y6::y7Q::q2,y7R::y6::q3,y6::y3::yk::y1::q0J,y6::y3::y1::y1T::qn,y6::y7S::q3,[y3,y1,y1T,y0,y2o,y2,y4],[y3,y1,y0,y2o,y2,y4],y39::y3::y1::y1T::q5,y3::y1::y7T::q5,y1v::qL,y0O::y3::yl::qo,y0Q::y3::q1C,yb::yl::qT,yb::y3::y1u::q1,[y6,yl,y1,y16,y2,y5],y3x::yl::q2,y10::yl::q0E,y6::yl::q1F,[yl,y1,y0,y2,y3y,y4],[yl,y1,yi,y0,y2,y0A],[y6,yl,y1,y0,y2,y0A],yb::ye::y10::yl::qe,yb::y10::yl::qF,y0O::yl::qo,y0Q::q1C,yb::yl::y1u::q1,y6::y7::y3::yl::qa,yl::qT,y3::y1u::q1,yl::qy,y3::yl::qh,y7U::yl::q2]
def r_d_6_9:=[[yl,y1,y0,y2,y7V,y5],[yl,y1,y0,y7W,y2,y4],y10::yl::qF,y6::y10::yl::qa,y7::yl::qF,yl::q0g,y6::yl::qN,y6::yl::qO,y6::y7::yl::qa,y6::yl::qf,yl::y1u::q1,yl::qt,[yl,y1,y0,y2,y7X,y4],yl::qh,y6::y13::q1F,[yb,y1,y0,y7Y,y2,y5],y0Q::y13::q1,[y6,y3,y1,y7Z,y2,y5],[y3,y1,yG,y0,y2,y59,y4],[y3,y1,yG,y2,y3y,y4],[y6,y3,y1,yG,y2,y0A],[y6,y3,y1,yG,y1Q,y2,y5],[y6,y3,y1,y0,y1Q,y2,y5],[y6,ye,y3,y1,yG,y5],y3::y4C::q0E,y3z::y3::qB,[y6,y3z,y3,y1,yG,y2],[y6,y7,y3,y1,yG,y2],[y6,y3,y1,yB,yG,y2,y5],[y6,y3,y1,yG,yI,y5],[y6,y3,y1,yG,y1U,y5],[y6,y3,y1,yG,y2,y01],[y6,y3,y1,yG,y9,y2],y3::yk::q0E,[y3,y1,y0,y2,y80,y4],y3::y1::yG::q1u,[y3,y1,y0,y2,y81,y4],y3::y1::yG::q16,y1::y0::y82::q9,[y3,yk,y1,y0,y2,y4,y0n],y83::q7,y0U::q25,[y0O,y3,y1,y0,y0A,y4],yb::y19::q1N,[yb,y7,y3,y1,yi,yn],y0Q::y3::q1Q,[yb,ye,y3,y1,yE,y4],y0R::y0O::qS,ye::y84::qS,ye::y0Q::qS,y0Q::y3::qF,yb::y3::yk::qF,[yb,y3,y1,yB,y0,yI,y5],[y6,y3,y1,y0,y2,y85],y6::y0Q::q3,y6::yb::y3::q0m,y0Q::y3::y1u::q1,y4D::q7,yb::y3::y0t::qe,yb::y1v::q7,y07::y3A::qd,y6::y86::qd,y6::y87::qd,y6::yU::y0r::q2]
def r_d_6_10:=[ye::y0e::q2k,y6::y7::y0e::q3,y0e::qT,y0e::q1D,y7::y0e::y3::q0y,y0e::y3::yx::q6,y0e::q2l,y0e::q1E,yv::y1::qK,[y3,yx,y0,yn,yj,y5],y1::y0::y88::q9,[y3,y1,y0,y2p,yg,y5],[ye,y3,yx,y0,yj,y5],y6::y3::y1::qK,y6::y1::qK,[y6,y7,y3,y1,yP,y2],[y6,y3,y1,yP,yF,y2,y5],[y6,y1,yP,yF,y2,y5],[y6,y5a,y1,yP,y2,y5],[y6,y3B,y3,y1,yP,y2],[y6,y3,y1,yP,y9,y2],[y6,y3,yk,y1,y0,y2,yj],y6::y1i::q2,[y3,y1,y0,y2,y08,yj],y0w::y1::y0::yF::q1l,yX::y3::y1::qK,y3::y1::q11,y17::yP::q0C,yX::y1::qK,y3B::q0Y,[y0w,y1,yP,y0,yF,y2,y4],yt::q0C,y17::q0C,y7::q0Y,y1::y0::y89::yF::q9,y5b::y1::qK,y0w::q0Y,y1::q11,[y1,y0,yF,y9,y2,y4],y3::yk::y1::yP::q5,y3::yx::yP::q6,y3::y1::yP::q1u,[y3,y1,y0,y2,y8a,y4],y3::y0t::y1::ql,y3::yk::q2n,y0B::q25,y3::y1::y0::y0D::q1l,y8b::q1D,[y3,y1,y0c,y0,y2,yj],[y7,y3,yx,y0,y2,yj],y8c::q7,y7::y1i::q1,[y3,yx,y0,y9,y2,yj],y8d::y1i::q1,y2r::qV,y1v::qV,[y3,y1,y0,y2,y8e,yE,y4],y6::y7::y3::y09::qa,y3::y09::qt,y3::y09::qh,[y6,y3,y1,y0,y3C,y5],[y7,y3,y1,y0,y3C,y4],[y6,y7,y3,y1,y1y,y2],[y6,y3,y1,y1y,y9,y2]]
def r_d_6_11:=[[y3,y1,y0,y2,y8f,y4],y3::y1::y8g::q5,yv::y7::q0R,yv::q1y,yv::y3::y0t::q1,[yv,y3,yk,y1,y0,y2,y5c],y3::y1::yJ::y8h::q5,yv::q0k,yv::y2r::q7,[y3,y1,y0,y2,y8i,yE,y4],yv::y1v::q7,y6::y0l::y3::q06,y5d::y3::qo,y6::y8j::qd,[y6,y3,y1,y0,y8k,y2,y5],y6::y5d::q1N,y5e::y5f::q1,yY::y1::y8l::q0,y3a::y19::q2,y4E::y19::qd,y8m::y19::qd,y06::y19::q1N,[y6,y3,yx,y1,y0,yn,y5],[y6,y3,y1,yK,yn,y5],[y6,y3,y0N,y1,y0,yn,y5],[y3,y1,y0c,y0,yn,y4],y7::y3::yx::q1Q,yR::y8n::qd,y06::q25,[yu,y3,yk,y1,yi,y2],y3::y8o::q1,y1::y2C::q2o,[y1,y2C,y0,y29,y2,y5],y0R::y1::y2C::q5,[ye,y3,y1,yE,y4,yg],[ye,y3,y1,y0,y8p,y4],y0R::ye::y3::yx::qe,[y6,ye,y3,yx,y1,y0,y5],[y6,ye,y3,y1,yK,y5],y6::y3a::q2,[y6,ye,y3,y0N,y1,y0,y5],[ye,y3,y1,y0c,y0,y4],ye::y7::y3::yx::qe,[ye,y3,yx,y1,y0,y9,y4],[ye,y3,yx,y1,y0,y4,y1z],[ye,y1g,y3,y1,y4,y5],[y3,y1,yi,y0,y0D,y2],yy::q0S,yy::qT,y3::yy::qt,y7::y3::yy::q0y,y3::yy::yx::q2,y3::yy::y1::yK::q6,[y3,y1,y0,y2,y5g,y4],y12::y3::y1::yB::q5,y3::y1::yB::yJ::q5,[y7,y3,y1,yB,y0,y2,yg],y3::y1::yB::yK::q6,[y3,y1,yB,y0,y9,y2,yg],y3::yD::q0S,y12::y3::yD::q1,y3::yk::yD::q1,y3::yD::qt,y02::q0v]
def r_d_6_12:=[[y12,y3,y1,y0,yI,y4],y3f::y02::q1,y7::y02::q1,y3::yk::q2p,[y3,y1,yJ,y0,yI,y4],y6::y3::yk::q0y,y6::q0k,y6::q21,y6::y7::y0d::q3,y6::y7::y3::yx::qa,y6::y7::y0g::q3,[y6,y7,y3,y1,yK,y2],y6::y3::yx::qf,y6::y0g::q0X,[y6,y3,y1,y0,y2a,y2,y5],[y6,y3,y1,yK,y2a,y2,y5],[y6,y3,y1,yK,y2v,y2,y5],y6::y5h::q2g,[y6,y2u,y3,y1,yK,y2],[y6,y3,y1,yK,y9,y2],y24::q03,y24::q7,[y3,y5i,y1,y0,y2,y08,y4],y5j::q03,yX::y7::q0R,y3::yy::y0y::q2,y3::yy::y0N::q2,y06::y7::q0R,y6::yy::q1b,y6::y7::y1K::q3,y6::y7::y2q::q3,[y6,y5k,y3,y1,y0,y9],y6::yy::q0m,y6::y3::yy::y1::yJ::qn,[y3,yy,y1,y0,y2,y08],[y6,y3,y1,y0,y2,y5g],[y3,y1,y0X,y0,y2,yI,y5],y6::y7::y3::y1::y0X::qn,[y6,y3,y1,y0X,y0,y9,y2],y6::y7::y3::y2D::qa,y6::y3::y2D::qf,y07::y7::q1m,y07::y3::yD::qf,y07::y3::y0y::q2,y6::y4H::q3,[y6,y3,y1,y0,y2,y4U],y07::qP,y6::y7::y3::y0r::qa,y6::y8q::y0r::qa,y6::y7::y0r::qa,y6::y0r::qf,[y3,y1,yB,y0,y2,y5l,y5],y3::y3c::q2,yX::y7::q07,yX::q19,y6::y4G::q3,yX::q1y,[y6,y3,y1,y0,y2,y3d],[y3,y1,yB,y0,y2,y2E,y5],y0P::y3::qI,y3::y1::y8r::yB::q6,y06::y0P::qd,y06::y7::q07,y06::q19]
def r_d_6_13:=[y6::y0P::y3::qO,[y6,y3,y1,yB,y0,y2,y11],y12::y6::q07,y6::y7::y0P::q3,y6::y0P::q0X,[y6,y3,y1,yB,y8s,y2,y5],y6::y3::yk::y1::yB::qn,y6::y3::y1::yB::yJ::qn,[y3,y1,yB,y0,y2,y08],[y6,y3,y1,yB,y0,y2,y04],y6::y7::y3::y3e::qa,y6::y5m::q2,[y6,y3,y1,y0,y9,y0p],y6::y8t::q0M,y6::y5m::q0M,[y6,y7,y3,y1,y0,y0p],[y6,y3,y1,y0,y8u,y0p],y0j::y7::q1m,y0j::y3::yD::qf,y6::y8v::q3,y0j::q1y,[y6,y3,y1,y0,y2,y55],y0j::qP,[y6,y3,y1,y1k,y0,y2,y01],y6::y3::yD::q1b,y12::y6::q1m,y6::y7::y3::y1::y1k::qn,[y6,y3,y1,y1k,y0,y9,y2],[y6,y3,y1,y0,y9,y2E],y6::y3::yk::yD::qa,y6::y3::yD::y1::yJ::qn,[y6,y3,yD,y1,y0,y2,y04],y6::y02::qO,y6::y3::y0y::qO,y6::y1A::y3::qO,[y12,y6,y3,y1,y0,yI],y6::y3v::y0y::q2,y6::y7::y02::q3,y6::y02::y0y::q2,y6::y1A::y02::q2,[y6,y02,y1,y0,y2,y2F],y6::y8w::y02::q2,y6::y4I::y02::q2,y6::y3f::y02::qa,y6::y7::y02::qa,y6::y02::qf,[y6,y3,y0y,y1,y0,y2,y2F],y6::y7::y3::y0y::qa,y6::y3::y0y::qf,[y6,y1A,y3,y1,y0,y2,y2F],y6::y7::y1A::q3,y6::y1A::q0X,[y6,y3,yk,y1,y0,y2,yI],[y6,y3,y1,yJ,y0,yI],y8x::y6::q3,y6::y7::y3::y26::qa,y6::y7::y3::y1::y3D::qn,[y6,y3,y1,y3D,y0,y9,y2],y6::y7::y3::y0N::qa,y6::y3::y0N::qf,y6::y3b::q3,y06::q1y,[y6,y3,y1,y0,y2,y8y],y6::y3::y4p::qa]
def r_d_6_14:=[[y6,y3,y1,y0,y0D,y2],y6::y24::qP,y6::y24::q3,[y6,y3,y5i,y1,y0,y2,y08],y6::y5j::qP,[y6,y3,y1,y0,y2,y8z],y8A::y3::yk::qe,[y3,y0t,y1,y0,y4,yg],y3::yk::y8B::q1,y0d::yk::qC,y0d::qT,y2s::y3::qC,y2s::q7,y3::yk::yx::q1,y3::yk::q2b,[y5n,y3,y1,y0,y5o,y2,y4],y3::y8C::qt,y8D::q1D,y3::yx::qt,y0g::q1D,[y3,y1,y0,y2t,y2,y4,yg],y0d::q00,y3::yx::y1::y0c::q5,y0g::q00,[y3,y1,y0c,y0,y2t,y2,y4],[y3,y1,y0,y2t,y2,y4],y2s::q00,y3::y8E::y1::y0c::q5,[y3,y1,y0c,y0,y8F,y2,y4],y8G::q00,y8H::q00,y7::y1g::qE,[y0d,y1,y0,y2,y4,y3E],y0d::qy,y0d::q1E,[y3,yx,y1,y0,y2,y4,y2G],y3::yx::qh,[y0g,y3,y1,y0,y2,y4,y2G],y0g::q1E,[y3,y1,yK,y0,y2,y4,y3E],[y3,y1,yK,y2,y4,y2G],[y2u,y3,y1,y0,y2v,y2,y4],y3::y4F::q2b,y3::y1::yK::q1u,y3::y1::yK::q16,y1v::y3::qC,y3F::y3::y5p::q1,[y3F,y3,y1,y0,ym,yE,y4]]
def r_d_6:=(((r_d_6_0++(r_d_6_1++r_d_6_2))++((r_d_6_3++r_d_6_4)++(r_d_6_5++r_d_6_6)))++(((r_d_6_7++r_d_6_8)++(r_d_6_9++r_d_6_10))++((r_d_6_11++r_d_6_12)++(r_d_6_13++r_d_6_14))))
def r_x_6:=t16 r_d_6
def r_d_7_0:=[yh::q1o,yt::q1o,yt::y8::qc,yL::y8::qc,yb::q1o,y1::y0a::y8::qc,y1::y0a::y8::yc::q9,y1::y0a::qc,y22::y1::y8::yc::q9,y0E::qZ,y1::yf::qc,y0b::q1o,[y1,y0,yc,y2,y4,y2b,y5],y1J::qZ,y1::y8::yc::q0e,yu::y1::y8::yc::q9,y1::y8::yi::qs,y6::q1o,y6::y1::y8::qs,[y7,y1,y8,y0,yc,y2,y4],y1::y8::y0::y0x::q9,y1w::qx,[y1,y8,y0,y1a,yc,y2,y5],yC::y1::y8::qs,[y00,y1,y8,y0,yc,y2,y4],y1::y8::y0::yc::q26,[y1,y8,y0,yc,y9,y2,y4],yo::y1c::y8::q0,yo::y0H::y8::q0,yo::q1G,y1::y8::y0::y2z::q9,y1b::yo::qq,yo::y1::y0a::q0,y0E::yo::qb,yo::y1::y0T::y8::q1d,y0b::yo::y1::y8::q1d,[yo,y1,y0,y2,y4,y2b,y5],y1J::yo::qb,yo::y1::y8::q0B,y6::yo::qx,y6::yo::qp,y7::yo::qq,yo::y1::y8::qu,ya::yh::qq,yM::ya::qq,ya::yr::qq,yb::ya::qq,ya::y1::y0a::y8::q5,y22::ya::qq,ya::y1::y0T::y8::q5,y0b::ya::qq,ya::y1::y8::yq::q5,[ya,y1,y8,y0,y2,yn,y4],yu::ya::qq,ye::ya::qq,ya::y1::y8::yi::qn,[ya,y1,y8,y0,y2,y4,yW],y6::ya::qq,y6::ya::qz,ya::y1::y8::q1t,y6::y3::yh::qp,y7::y3::yh::qq,[y3,y1,y8,y0,y2,y0f,y5],y1t::q2q]
def r_d_7_1:=[y6::y3::yr::qp,y3::y1::y8::yG::q0,yb::ye::y3::y1::y8::q1d,y6::yb::y3::qp,yb::q2c,y6::y3::y1::y0a::y8::q6,y7::y3::y1::y0a::y8::q5,y1::y0a::yf::q0,y4K::y3::y1::y0a::q5,y3::y1::y0a::q0B,y6::y3::y1::y0a::q6,y7::y3::y1::y0a::q5,y3::y1::y0a::qu,y8I::qd,[y3,y1,y8,y0,y2,y2x,y5],[y3,y1,y0,y2,y2x,y5],q2r,y3::y1::y3q::q1d,y6::y0E::qd,y7::y0E::q7,y0E::qJ,y51::q2q,y6::y3::y1::y0T::y8::q6,[y3,y1,y0T,y8,y0,y9,y4],[y3,y1,y0T,y0,y9,y4],y3::y1::y8J::q0,[y6,y3,y1,y0,y2,y3G,y5],[y7,y3,y1,y0,y2,y3G,y4],y3::y1::y8::y3g::q0,y0b::ye::y3::y1::y8::q1d,y6::y0b::y3::qp,y0b::q2c,[y0b,y3,y1,y8,y0,y9,y4],y3::y1::y3g::q0,y0b::q0o,y0b::q0N,y6::y0b::qd,y0b::qW,y0b::q13,y3::y1::y4M::q0,[y7,y3,y1,y0,y2,y4,y2b],[y3,y1,y0,y9,y2,y4,y2b],y1J::qW,y1J::qJ,y1::y8::y0::y0m::q9,y3j::q4,y3::y1::y8::yq::q0B,y6::y3::y1::y8::yq::q6,yY::qx,y3::yO::y8::q0,y3::y1::y4J::q0,yR::q2q,yR::y3::qp,y2A::qx,[y3,y1,y8,y0,y2,y4,y3H,y5],yu::y3::y1::y8::q0B,y6::yu::y3::qp,yu::q2c,y3::y1::y8K::q0,[ye,y3,y1,y8,y0,y4,yg,y5],y7::y3::y1::y8::yi::qn,[y3,y1,y8,yi,y0,y9,y2],y3::y1::y8L::q0,y6::yy::qx]
def r_d_7_2:=[yy::qx,y3::y1::y27::q0,[y6,y3,y1,y8,y0,y2,y4,y01],y6::q2c,y6::y3::y1::y8::q0f,y6::y3::y1::y8::qu,y6::yy::qp,yX::y6::y3::qp,y6::y3::yD::qp,y3h::y6::y3::qp,y6::y3::y1::y4N::q6,y6::y3::y1::y27::y8::q6,y6::y3::y1::y27::q6,[y6,y3,y1,y8,y0,y2,yI,y5],y06::y6::y3::qp,[y6,y3,y1,y8,y0,y1U,y2,y5],[y6,y3,y1,y8,y0,y2,y01],y6::y7::y3::qz,[y6,y3,y1,y8,y0,y9,y2],y3::y1::y8::yJ::q5,y7::y3::y1::y8::q1t,y0d::qx,y3::yx::y8::q0,y3::y1::y2y::q0,y3::y1::y8::yK::q0,y3::y1::y8::y0::q16,y8M::qd,y6::y3::y1o::q2,y7::y3::y1o::q1,y3::y1o::q8,y3::y1::y8N::q0,[y6,y3,y1,y0,y2,y3I,y5],[y7,y3,y1,y0,y2,y3I,y4],y3::y1::y8O::q0,[y7,y3,y1,y0,y2,y4,y3J],[y3,y1,y0,y9,y2,y4,y3J],yA::y3::y1::yq::q0B,y6::yA::y3::y1::yq::q6,yA::q24,yR::yA::q4,yR::yA::qd,yA::q1H,yu::yA::q0N,y6::yu::yA::qd,yu::y7::yA::q7,ye::yA::y3::q0a,y7::yA::y3::qF,yA::y3::q0g,y6::yA::y3::q0v,y6::y7::yA::q7,y6::yA::y3::y1::q0f,y6::yA::qJ,y6::y4O::qd,y6::yA::y3::qI,y06::y6::yA::qd,[y6,yA,y3,y1,y0,y1U,y2,y5],y6::yA::y3::qO,y6::y7::yA::q3,y6::yA::q0X,yA::qT,yA::q1D,y7::yA::y3::qC,yA::q0I,yA::q1E]
def r_d_7_3:=[y07::qZ,yt::y1::y0::yc::q09,yt::y0::yc::q09,yL::y0::yc::q09,yv::y1::q0i,yH::qZ,[y1,yc,y2,yn,y4,yp,y5],yu::y1::yc::q09,y6::y1::q0i,y1::y0G::qc,[y7,y1,y0,yc,y2,y4,yp],y1::y0::y0x::q09,y1w::qi,yC::y1::q0i,[y00,y1,y0,yc,y2,y4,yp],[y1,y0,yc,y2,yp,yg,y5],[y1,y0,yc,y9,y2,y4,yp],yh::y1::yf::qc,[y3,y1,y0,yc,y2,y4,y0u,y5],yX::q2s,yL::q0F,yC::q2d,[y3,y1,y0,yc,ym,y4,y5],yd::q1n,[y6,yd,y3,y1,yc,y2,y5],yC::yd::qd,yt::y1::yf::qc,[y3,y1,y0,yc,y2,y4,y0W,y5],y1h::q2s,yL::q1n,y3::yt::y0::yc::qY,yv::y3::yt::qc,y3::yt::y1::q1c,yC::y3::yt::qb,yC::y3::yt::q2,y00::y3::yt::q1,y3::yt::qw,y3::yt::y0::qY,y3::yt::qg,y6::y3::yt::qb,y6::y3::yt::q2,y7::y3::yt::q1,y3::yt::q8,yt::yf::qc,[y3,yt,y0,yc,y2,y4,y0W,y5],y1h::y3::yt::qc,y3::yt::q1c,yC::q1n,q1f,y00::y3::yt::q5,[y3,yt,y0,y2,y8P,y4,y5],[y3,yt,y0,y2,y4,y0W,y5],y8Q::y3::yt::q5,y3::yt::q0B,y6::q1n,y6::y3::yt::q6,y7::y3::yt::q5,y3::yt::qk,y3::yt::qu,yC::yL::qd,y00::yL::q7,yb::yL::q0L,y6::yL::qd,y7::yL::q7]
def r_d_7_4:=[yL::qJ,y0E::yL::qc,yL::y3::q1c,yC::yL::q0L,yC::yL::y3::q6,y00::yL::y3::q5,[yL,y3,y0,y2,y4Q,y4,y5],yL::y3::y8R::q5,yL::y3::q0B,y6::yL::q0L,y6::yL::y3::q6,y7::yL::y3::q5,yL::y3::qk,yL::y3::qu,y3::y1::y0::y8S::q9,yC::q1a,yb::yl::qZ,yl::qZ,yb::y3::q22,y3::q22,[y3,y1,y0,yc,y2,y4,y0n,y5],y0U::q2s,[yb,y3,y1,yc,yn,y4,y5],yC::yb::qd,y6::q27,y3::y1::yP::qc,y7::y3::q23,y3::y1::y0::y0x::qY,y1w::y3::qj,yC::q27,y3::y1::y0::y18::yc::q9,y3::y1::y0::y18::q9,y00::y3::q23,[y3,y1,y0,yc,y2,yj,yg,y5],y0B::q2s,y3::y1::y0::yc::y9::q1l,y09::qZ,yv::y6::q0G,yv::y7::y3::qX,yv::y3::q0W,yv::y1w::q4,yv::yC::q0G,yv::y00::y3::qX,yv::y3::q1e,[y3,y1,yc,yn,y4,yg,y5],y07::y6::y1::qs,yX::y6::q0G,y0j::y6::q0G,[y6,y3,y1,y0,y8T,y2,y5],yk::qX,yC::qW,yC::y7::q3,y3::q1L,q24,y8U::q0L,y8V::qd,y5q::q13,y3::y8W::q0,[y00,y3,y1,y0,y1a,y2],y8X::q0L,yC::y00::q7,y07::yC::y1::qs,y1h::yC::q0G,y3l::yC::q0G]
def r_d_7_5:=[yC::y00::q3,yC::qJ,yC::y3::y1::y8Y::q6,yC::y3::y8Z::q2,[yC,y3,y1,y0,y2,y90,y5],[yC,y3,y1,y0,y2,y91],yC::q0X,y3::yx::qZ,y3::y1::y0::y1L::q26,y3::y1::y0::y1L::q9,y3::y1::yc::q16,q2j,yz::qH,y5r::q1z,yo::y1::y2K::q0,y4S::qd,yz::y0v::qb,yz::q2r,yz::y3::y1::y3q::q1d,y0E::q1z,yz::q01,yz::y92::q4,[y3,yr,y1,y0,y5s,y4,y5],yz::y3::y93::qb,y1V::q1z,y1V::q0N,y6::y1V::qd,y1V::qW,yb::y3::y1I::qo,y3::y1I::q0a,yo::q14,y3::yr::q14,yz::yy::qb,yz::y3::y2D::qb,y07::q1z,y07::yo::qb,y07::q2e,y07::qW,y07::qJ,y94::yz::q7,[yu,yz,y3,y1j,y1,y2,y4],yz::q0c,yz::y3::q05,y6::yd::yz::q1h,y95::q4,y1t::yz::q1p,[yz,y3,yr,y1,yn,y4,y5],y96::q4,yz::y0Z::qb,y5t::q4,yz::q1G,[yb,yz,y3,y1,yn,y4,y5],y97::q4,yz::y3::y1Z::y1::q9,y98::q4,y0l::q1I,[yz,y3,y1,yn,y4,yg,y5],[yu,yz,y3,y1,yi,y2,y5],y6::yu::yz::q1h,yu::y7::yz::qE,[yu,yz,y3,y1,y2,y5u,y4],yu::yz::q2h,yz::y3::yD::qb,y6::yz::yy::q2]
def r_d_7_6:=[y6::yz::y3::qN,y6::yz::q0d,yz::q1D,y99::q4,yz::y0d::qb,yz::y3::yx::qb,[y3,y1,y0,y2,y9a,y4],yz::y3::y1::q16,[y1,yf,y0,y2,y03,y4,y5],y3L::q0F,y0q::y3::y1::q1O,[y3,y1,y0,y2,y03,y0f,y5],y5v::yM::q4,yd::y3::y1W::q0,y9b::q4,y3::y1W::qg,y3::y1W::qG,y6::y3::y1W::qb,y6::y3::y1W::q2,y3::y9c::qb,y6::y3L::qd,y3::y1::y3M::q0B,y6::y3::y1::y3M::q6,[y3,y1,y0,y2,y9d,y5],[y7,y3,y1,yi,y0,y2,y03],[y3,y1,yi,y0,y9,y2,y03],[y3,y1,yi,y0,y2,y3N,y03],y6::y3::y1::yB::q1O,y6::y3::yD::y1::q1O,[y6,y3,y1,y0,y2,y9e,y5],[y6,y3,y1,y0,y2,y9f,y5],[y6,y3,y1,y0,y2,y03,y01],[y6,y7,y3,y1,y0,y2,y03],[y6,y3,y1,y0,y9,y2,y03],[y6,y3,y1,y0,y2,y3N,y03],y3::y1::y3n::q5,[y7,y3,y1,y0,y2,y4,y5w],[y3,y1,y0,y2,y03,yE,y4],y3::y1::y9g::q0,y3::y1::y9h::q0,[y3,y1,y0,y2,y03,y9i,y4],y1b::y3::y1::y1c::q5,y3::yh::y1c::q0,y3::y1::y9j::q0,y6::y3::y1::y1c::q6,y7::y3::y1::y1c::q5,y3::y1::y1c::qu,y1b::y0H::q7,y4V::q4,yd::y0H::q0L,y0H::q0N,y6::y0H::qd,y7::y0H::q7,y0H::qJ,y1::y0::y2z::q09,[y1b,y3,y1,y0,y2,y4,y3O],[yo,y1,y0,y2,y3O,yp,y5],yo::qy,y1b::yo::q18,yv::yo::qQ,yH::yo::qb,y6::yo::qQ,yo::y1::y0G::q0,y7::yo::q18]
def r_d_7_7:=[[yo,y1,y0,y2,yp,yg,y5],[yo,y1,y0,y9,y2,y4,yp],y3::y1::y9k::q0,yo::qH,y9l::q4,yo::q0c,y3::y37::qb,yo::y3::y1::yP::q0,y7::yo::qV,yo::y09::qb,yv::y7::yo::q7,y1M::q4,y6::y1M::qd,y07::y6::yo::q2,y6::yo::y3::qN,y6::yo::q0d,y3o::q7,yo::qT,y1::yf::y0::q09,yH::q0F,[y3,yr,y1,y0,yn,y4,yp,y5],y6::y3::yr::qQ,yl::qi,yb::yH::q0L,yv::yH::y3::q6,[yv,y7,y3,y1,y0,y2,yp],[yv,y3,y1,y0,y9,y2,yp],y9m::q4,y3::y0M::qD,ye::y3::y0M::qb,y6::y3::y0M::q2,y7::y3::y0M::q1,y3::y0M::q8,y3::y9n::qb,yH::q2t,yH::y3::qr,yu::yH::q4,ye::yH::q4,y6::yH::qd,y7::yH::q7,yH::y3::y1::q0f,yH::qJ,y1::y0::y0m::q09,y0l::y3::qi,yY::qi,y3::yO::qi,y3::yO::y0::q09,[y3,y1,y0,yn,yp,yg,y5],y2A::qi,y3::y5x::qi,[ye,y3,y1,y0,yp,yg,y5],y3::yD::qQ,[y3,y1,y0,y2,yI,yp,y5],y6::y3::y1::y0G::q6,[y6,y3,y1,y0G,y2,y5],[y6,y7,y3,y1,y0,y2,yp],y6::y3P::qd,[y6,y3,y1,y0,y9,y2,yp],y7::y3::y1::y0G::q5,y3::y1::y0G::q0f,y3::y1::y0G::qu,[y3,y1,yJ,y0,y2,y4,yp],[y7,y3,y1,y0,y2,yp,yg],y3P::qW]
def r_d_7_8:=[y3::yx::qQ,[y3,y1,yK,y0,y2,yp,y5],[y3,y1,y0,y9,y2,yp,yg],y3::y1::y9o::q0,[y3,y1,y0,y2,yE,y4,yp],ya::yh::qA,ya::qA,ya::y3::q0Z,y1x::q0A,ya::y3::yh::q0w,ya::y3::q0w,yX::q0A,ya::y3::yh::qF,y6::ya::y3::yh::q1,y6::ya::y3::yh::qa,y0q::ya::q3,ya::y5y::q1,[ya,y3,y1,y0,y2,y4,y0f],[ya,y3,y1,y0,y2,y0f],ya::y3::q2m,ya::y3::qB,ya::q12,y6::yd::ya::q3,ya::y1::y1S::q5,ya::y3::q1x,y6::ya::y3::y1::q0J,yb::ya::q1C,ya::q1C,yb::ya::y3::q0E,ya::y3::q0E,ya::q0V,y0U::q0A,yb::ya::y3::q1Q,yb::ye::ya::qS,yb::ya::y3::qF,y6::yb::ya::q3,ya::y3::y1::yq::ql,ye::ya::qV,y6::ya::q1g,ya::q2u,ya::y3::q2n,y0B::q0A,ya::y09::q1,yv::ya::q1i,yv::ye::q0A,yv::q2f,y0l::q0A,yY::ya::q1,ya::y3::yO::q1,ya::y3::yO::q5,yZ::ya::y3::q5,[ya,y3,y1,y0,yn,y4,yg],yR::q0A,yR::ya::q3,y06::q0A,ya::q2F,ye::ya::q17,ya::y3::y1e::q1,ya::y3::yD::q1,ya::y3::q2p,y6::ya::y3::q0y,yX::q2f,y6::ya::q07,y0j::q2f]
def r_d_7_9:=[y6::ya::q1m,[y6,ya,y3,y1,y0,y2,yI],y06::q2f,ya::y3::yx::q1,ya::y3::y1::yK::q1t,ya::y3::q2b,y3::y1::yf::q0z,y0I::y3::qA,y3::yh::y1::yf::q0B,y6::y3::yh::q0n,y7::y3::yh::qA,y0F::y3::qA,y3::y1::yf::yq::q0,y3::y1::yf::q0B,y6::y3::qH,y6::y3::q0n,y7::y3::qA,y3::y1::yf::qu,yd::qH,y1::yf::q15,y2H::qH,y1::yf::q0z,y0I::qA,yh::yf::q0p,yU::yh::yf::q0,y0F::yh::qA,yh::y1::yf::q0B,y6::yh::q0n,y7::yh::qA,yh::y1::yf::qu,y1::yf::q0p,y1::yf::qw,yU::qH,y1::yf::y0::qY,y0E::qH,y1::y52::yf::q0,[y1,yf,y0,y2,y9p,y4,y5],y53::qH,y9q::qH,[y1,yf,y0,y2,y4,y9r,y5],y5b::qH,y0F::qA,y1::yf::yq::q0,y1::yf::y0::q0e,yu::qH,ye::qH,y1::yf::q0B,[y1,yf,y0,y2,y4,yW,y5],y6::qH,y6::q0n,y7::qA,y1::yf::qk,y1::yf::qu,y0J::y1::q15,y0J::y1::q0z,y0J::y0I::q1,y0J::yU::yh::q0,y0J::yh::qg,y6::y0J::yh::q2,y7::y0J::yh::q1,y0J::yh::q8,y3::yh::y1::qm,y3::yh::q05,[y6,yd,y3,yh,y1,y2,y5]]
def r_d_7_10:=[[y7,yd,y3,yh,y1,y2,y4],[yd,y3,yh,y1,y9,y2,y4],y0I::y3::q0Z,y9s::q4,q0D,[y3,y1,yq,y0,y0z,y4,y5],y3::y1::y0k::q0,[y3,y1,yi,y0,y2,y0z,y5],[y6,y3,y1,y0,y2,y0z,y5],y7::y3::q0Z,y3::q1q,y1x::q0o,y1x::q0N,y6::y1x::qd,y1x::qW,y2H::y3::q0a,y0I::y3::q0w,y9t::q4,y7::y3::q0w,[y3,y1,y0,y9,y2,y4,y0u],yX::qW,yX::qJ,y3::y9u::yh::q1,y3::y3p::yh::q1,y0I::y3::yh::qF,y6::y0I::y3::yh::qa,y1l::q4,[y6,y3,yh,y1,yN,y2,y5],[y7,y3,yh,y1,yN,y2,y4],y0q::q2d,y1l::q1p,[y3,yh,y1,yN,y9,y2,y4],y1l::q0F,y1l::q0L,y3::y1::y0::y5z::q9,y3::yh::y0::y5z::q9,y3::yh::q01,y3::yh::y0::y0K::q9,yY::yh::qb,y9v::q4,yZ::q0F,yR::q2d,y3::y1::y9w::q0,y6::q2d,y7::y3::yh::qF,y3::yh::q0g,y3::yy::yh::qb,y3::yh::yB::q0,y6::y3::yy::yh::q2,y6::y3::yh::qN,y6::y3::yh::yB::q6,y6::y3::yh::yD::q6,y6::y3::yh::qO,y6::yd::qd,y6::y7::y3::yh::qa,y6::y3::yh::qf,y3::yk::yh::q1,y3::yh::qt,y9x::q4,y0g::q0F,y3::yh::qy,y3::yh::q1M,y3::q1M,y3::yh::qh]
def r_d_7_11:=[yl::y1::q0p,y3::y1::y0::y5A::q9,y0q::yb::qd,y5B::qd,[y6,y7,y3,y1,yN,y2,y4],yX::y6::q1j,y6::q2v,q2v,[y6,y7,y3,y1,yN,y2],y0q::qW,y0q::y7::q3,y9y::qb,yZ::q0L,y9z::qd,y0q::qd,y0q::qJ,y0q::q0X,y3::y1::y0::y5C::q26,y3::y1::y0::y5C::q9,[y3,y1,y0,y9,y31,y4],[y3,y1,y0,y2,y9A,y5],y3::y1::y0::y23::qY,[y3,y1,y0,y23,y9,y4],y3i::q4,[y7,y3,y1,y0,y2,y4,y0f],[y3,y1,y0,y9,y2,y4,y0f],y3i::qR,yd::qR,[y3,y1,y0,y2,yw,y0f,y5],[y7,y3,y1,y0,y2,y0f],y9B::qR,[y3,y1,y0,y9,y2,y0f],qR,yM::q0c,y6::yM::yd::q1h,yM::y7::yd::qE,yM::yd::q2h,y6::yM::y3::y1::q0b,yM::y7::qV,yM::y3::q28,y6::y5B::qd,y0j::y6::yM::qd,y3::y1::y0::y9C::q9,y3::y0v::qD,yu::y3::y0v::qb,y6::y3::y0v::q2,y7::y3::y0v::q1,y3::y0v::q8,y3::q05,y3::y1::yT::qm,[y3,y1,y1m,y0,y2,ym,y4],yd::yV::qb,yd::y3::yr::qm,[yd,y3,y1,y0,y9,ym,y4],[y3,y1,y1m,y0,ym,y4],yd::yV::y1::qm,y6::yd::y3::q0K,y7::yd::y3::qB,yd::q2w,yV::q4,yV::qb,y3::yr::y1::qm,y3::yr::qm,y3::y1::yq::qm]
def r_d_7_12:=[ye::q0c,[y3,y1,yi,y0,y2,ym,y5],[y6,y3,y1,y0,y2,ym,y5],y7::y3::q2m,[y3,y1,y0,y9,ym,y4],y3s::y1::qm,yV::q0c,yV::y1::qm,yZ::y3::qm,y3::y1::yG::qm,[y3,y1,yi,y0,ym,y5],[y3,y1,y0,ym,y4,yW,y5],y6::q0c,y6::y3::q0K,y7::y3::qB,y9D::q0c,q2w,q0c,y6::y3Q::qd,y3Q::qW,[yd,y3,y1,yT,y0,y9,y4],[y3,y1,yT,y1m,y0,y4],yd::y3::q1U,yd::q2x,y6::yd::y3::q1V,y7::yd::q12,[y3,y1,yT,y0,y4,yg,y5],[y3,y1,yT,y0,y9,y4],[y3,y1,yT,y0,y4,y28,y5],y3::q1U,y9E::y3::q1V,q2x,[y3,y1,yT,yi,y0,y5],y6::y3::q05,y6::y3::q1V,y7::q12,[y7,y3,y1,y0,y2,y4,y3R],[y3,y1,y0,y9,y2,y4,y3R],[y3,y1,y0,y0p,y4,y5],y0j::qW,y0j::qJ,y6::yd::y3::y1::y1m::qn,yd::y3::y0::y5A::q9,yd::q1G,yd::y3::q01,y0l::yd::q0L,[y6,yd,y3,y1,yq,y2,y5],yd::q24,yd::q0D,[y7,yd,y3,y1,y2,yn,y4],yR::yd::qd,[yu,ye,yd,y3,y1,y4,y5],yu::y7::yd::qE,y6::ye::yd::q1h,y7::yd::y3::qF,yd::y3::q0g,[y7,yd,y3,y1,y2,y4,yW],yd::y3::yD::q0,y6::y7::yd::qE,y6::yd::q1r,y6::yd::y3::yB::q6,y6::yd::q0d,y6::yd::y3::yD::q6,y6::yd::y3::qO]
def r_d_7_13:=[y6::y7::yd::q3,y6::y7::yd::q1v,y6::yd::q0X,yd::y1N::q7,yd::q25,yd::q1D,y3::y1::y9F::q0,yd::y3::yx::q0,yd::q0T,q0T,yd::y3::qy,yd::q1E,y3::y1::y1S::q0B,y6::y3::y1::y1S::q0,y6::y3::y1::y1S::q6,y3::y1::y0::y0i::qY,y7::q04,[ye,y1t,y3,y1,y4,y5],y7::y1t::qE,[y3,yr,y1,y0,y9,yw,y4],[y6,y3,yr,y1,y0,yw,y5],[y7,y3,yr,y1,y0,yw,y4],[y3,yr,y1,y0,yn,y4,yj,y5],[ye,y3,yr,y1,y0,y4,yj,y5],y6::y3::yr::y1::q0b,y7::y3::yr::y1::ql,y3::yr::q28,yZ::y3::yr::q1d,yb::q0o,[y3,y1,y0,y56,y2,y5],y3::yy::yr::qb,y3::y0Y::qb,y6::q1W,q1W,y6::y3::yy::yr::q2,y07::q2y,y6::q1w,q1w,y6::y3::yr::qN,y0j::q2y,y6::y3::yr::q06,y6::yb::qd,y6::y0Z::qd,y7::y0Z::q7,y0Z::qJ,yb::y0L::y3::qo,[y6,yb,y3,y1,y0,yw,y5],[yb,y7,y3,y1,y0,yw,y4],y0O::q4,[y3,y1,yq,y0,y9,yw,y4],y3::y1::y9G::q0,[y3,y1,y0k,y0,y2,y3S,y4],y3::y1::y0k::y0::y3w::q9,y3::y1::y0::y3w::q9,y9H::y3::q1x,y3::y1::y0k::q0B,y6::y3::y1::y0k::q6,y7::y3::q1x,y3::y1::y0k::qu,[y3,y1,y0,y2,yw,y5D,y5],[y3,y1,y0,y2,y5D,y5],y6::q1a,y7::y3::y1::yi::q0J,[y3,y1,yi,y0,y9,y2,yw]]
def r_d_7_14:=[[y3,y1,y0,y2,y4d,y4,y5],[y3,y1,y0,y2,y3u,y4,y5],[y6,y3,yD,y1,y0,y2,yw,y5],[y6,y3,y1,y0,y2,y9I,y5],[y6,y3,y1,y0,y2,y3u,y5],[y6,y3,y1,y0,y2,yw,y01],y6::y7::y3::y1::q0J,[y6,y3,y1,y0,y9,y2,yw],[y6,y3,y1,y0,y2,y3S,yw],y3::yk::y1::q1R,y3::y1::yJ::q1R,y3::y1::y1T::q1R,y3::y1::y1T::q5,[y7,y3,y1,y0,y2,y4,y5E],y1F::qW,[y3,y1,y0,y2,y04,yw,y4],[y3,y1,y0,y2,yw,yE,y4],y1F::qJ,y3::y1::y9J::q0,y3::yl::q10,y3::yl::q1q,y3::yl::q0O,yb::ye::y3::yl::qo,yb::y3::yl::qg,yb::y7::y3::q1C,yl::q10,yl::q1q,yl::q0q,yl::q0O,yb::yl::y1::y0::y5F::q9,yb::y10::q1C,yb::ye::yl::qo,yb::yl::qg,y6::yb::yl::q2,yb::y7::q1C,y5G::q4,y10::y3::q1C,y3::yl::qg,y6::y3::yl::q2,y7::y3::q1C,y3::yl::q8,y5G::q1G,yl::y1::y0::y5F::q9,y47::q1G,y5t::q1G,[yl,y1,y0,y2,y4,y9K,y5],y9L::q1G,y10::q1C,yl::qj,yl::qD,ye::q1G,yl::qg,yl::qG,y6::q1G,y6::yl::q2,y7::q1C,yl::q8,y13::q1q,y13::q0q,y13::q0O,yb::ye::y13::qo,yb::y13::qg,y6::yb::y13::q2,yb::y7::y13::q1]
def r_d_7_15:=[[y6,yb,y3,y1,y16,y2,y5],y3x::yb::qd,y6::y3::y1::y16::q9,[y6,y3,y1,y16,y2,y5],y3x::qd,[y3,y1,yG,y0,y2,y0A,y4],yb::y3::y1::y0::y1Q::q9,y6::yb::y3::q1F,y3::y1::yG::y0::y1Q::q9,y3::y1::y0::y1Q::q9,ye::y3::y1::yG::q1d,y3z::y3::q0E,y3::y1::yG::q0H,y3::y1::yG::q0B,[y3,y1,yG,y2,y4,yW,y5],y6::y3::y1::yG::q6,y6::y3::y1::yG::q9,y6::y3::q1F,y7::y3::q0E,y3::y1::yG::qu,[y3,y1,y0,y2,y0A,y4,y0n],y48::q4,[y3,y1,y0,yn,y4,y0n,y5],[ye,y3,y1,y0,y4,y0n,y5],y3::y1::y4W::q0,y7::q0V,[y3,y1,y0,y9,y2,y4,y0n],y3::y1::y4X::q0,y0U::q0o,y0U::qW,[yb,y3,y1,y0,y2,y59,y4],[yb,ye,y3,y1,y0,y0A,y4],[yb,y3,y1,y0,y2,y3y,y4],[yb,y3,y1,yi,y0,y2,y0A],[y6,yb,y3,y1,y0,y2,y0A],[yb,y3,y1,yi,y0,yn,y5],[y6,yb,y3,y1,y0,yn,y5],yb::y7::y3::q1Q,yb::ye::q13,yb::y0O::y3::qo,ye::y0O::y3::qo,[yb,ye,y3,y1,y0,y1n,y5],[yb,ye,y3,y1,y0,y29,y5],yb::y0R::ye::qS,[yb,ye,y3,y1,yi,y0,y5],y6::yb::ye::q1N,yb::ye::y7::qS,yb::y7::y3::qF,yb::y3::q0g,[y3,y1,y0,y2,y4e,y4,y5],y5H::q4,y6::y5H::qd,y6::y9M::qd,y6::yb::y3::qN,y6::yb::y3::q06,[y6,yb,y3,y1,y0,y1U,y5],y6::yb::y3::qO,y6::yb::y7::q3,y6::yb::q0X,yb::y0Q::q7,y0Q::q7,yb::q25,yb::q1D,yb::y3::qy]
def r_d_7_16:=[yb::q1E,y6::y3::y2Q::q2,y3A::q4,y6::y3A::qd,y6::yU::q1r,y07::y6::yU::qd,yX::y6::yU::qd,y6::yU::q0d,[yU,y3,y1,y0,y9,y4,yg],y0e::q2t,ye::y0e::q4,y6::y0e::qd,y7::y0e::q7,y0e::y3::y1::q0f,y0e::qJ,yv::q2z,yv::y7::q1g,[yv,y3,y1,y0,y9,y2,yj],y3::y1::y0::y0m::qY,y4Y::q4,yY::qj,y3::yO::y0::qY,[y3,y1,y0,yn,yj,yg,y5],[y3,y1,y0,y2,y9N,y4,y5],y3::y1::y0::y2p::q9,[ye,y3,y1,y0,yj,yg,y5],y0B::q0o,[y3,y1,y0,y2,yI,yj,y5],y6::q2z,[y6,y3,y1,yP,y2,y5],y6::y7::q1g,y6::y0B::qd,[y6,y3,y1,y0,y9,y2,yj],y1::y0::yF::qY,y3::y1::yP::q0C,y3::y1::q0C,y1::yP::q0C,y1::q0C,y5a::y1::yP::q0,yX::q2z,y3B::q2u,y7::q2u,y3::y1::yP::q0f,y3::y1::yP::qu,y3::yk::y1::ql,y3::y1::yJ::ql,y7::y3::q2n,y0B::qW,y3::yx::q0b,y3::y1::yK::q0b,[y3,y1,y0,y9,y2,yj,yg],y1i::qj,y3::y1i::qb,y1i::qb,y3::y1::y4Z::q0,[y3,y1,y0,y2,y04,y4,yj],[y3,y1,y0,y2,yE,y4,yj],y9O::q4,y3::y09::qD,ye::y3::y09::qb,y6::y3::y09::q2,y7::y3::y09::q1,y3::y09::q8,[y3,y1,y0,y3C,y4,y5]]
def r_d_7_17:=[y6::y3::y1::y1y::q6,[y6,y3,y1,y1y,y2,y5],y7::y3::y1::y1y::q5,y3::y1::y1y::qu,y3::y1::y9P::q0,[y6,y3,y1,y0,y2,y2l,y5],y7::q2i,yv::y3::q01,yv::q24,yv::q1r,yv::q1s,yv::y6::q0X,yv::q25,yv::q1D,yv::y3::qy,yv::q1E,[y3,y1,yi,y0,y0m,y2,y5],y6::y3::q01,[y6,y3,y1,y0,y0m,y2,y5],y0l::y3::y1::y0::y0K::q9,[y3,y1,y0,y0K,y2,y4,y2I,y5],[y2J,y3,y1,y0,y0K,y2,y4],[y6,y3,y1,y0,y0K,y2,y5],[y7,y3,y1,y0,y0K,y2,y4],[y3,y1,y0,y0K,y9,y2,y4],y0l::q0o,[y0l,y3,y1,y0,y2,y4,y2I,y5],y0l::y2J::q7,y0l::y3::y1::q0H,y0l::q0N,y6::y0l::q4,y6::y0l::qd,y0l::qW,y0l::qJ,[y2J,y3,y1,y0,y2,y4,y2I],y5I::y3::qo,y5I::q1p,y3::yy::qD,y3::y1::yB::yq::q0,y3::yD::qD,[y3,y1,yq,y0,yI,y4,y5],y6::y3::yy::y1::yq::q6,y6::y3::y1::yB::yq::q6,y6::y3::yD::y1::yq::q6,[y6,y3,y1,yq,y0,yI,y5],y3::yx::qD,y0g::q2t,y3::y1::yq::q16,y0S::yO::qb,y0S::yO::q0,yZ::y0S::q0,y0S::y1::q1k,yR::y0S::qb,yR::y0S::q2,y0S::q0s,yY::yO::qb,yY::yO::q0,yZ::q24,yZ::yY::q0,yY::y1::q1k,yR::q24,yR::yY::q2,yY::q0s,y9Q::q24]
def r_d_7_18:=[y5e::q24,y9R::q24,y5f::yY::q1,yY::qg,y6::q24,y6::yY::q2,y7::yY::q1,yY::q8,yZ::q0D,y3::yO::y1::q1k,yR::y3::yO::qb,yR::y3::yO::q2,y3::yO::q0s,y3::yO::qg,y6::y3::yO::qb,y6::y3::yO::q2,y7::y3::yO::q1,y3::yO::q8,y3::yO::q1k,yR::q0D,yR::y3::yO::q6,[y3,yO,y0,y2,y14,y4],y3::yO::y50::q0,[y3,yO,y0,y2,y4,y9S,y5],y3::yO::q0B,y6::q0D,y6::y3::yO::q6,y7::y3::yO::q5,y3::yO::qu,yR::yZ::q4,yR::yZ::qd,yZ::y3::q0s,y6::yZ::qd,y7::yZ::q7,yZ::qJ,yZ::y3::q1k,yR::yZ::q0L,yR::yZ::y3::q6,[yZ,y3,y0,y2,y14,y4],yZ::y3::q0B,y6::yZ::q0L,y6::yZ::y3::q6,y7::yZ::y3::q5,yZ::y3::qu,y19::qd,[y7,y3,y1,yi,y2,yn],[y6,y3,y1,y0,yn,yg,y5],[y06,y6,y3,y1,y0,yn,y5],[y3,y1,yJ,y0,yn,y4],[y7,y3,y1,y0,yn,y4,yg],yR::qW,yR::y7::q3,y3::yx::y1::q0H,y3::y1::yK::q0H,yR::qJ,yR::q0X,[y3,y1,y0,y2,y1f,y14],y9T::qb,y3::y9U::q0,y9V::q0L,yR::y3::q0s,[yR,y3,y1,y0,y2,y14],y3::y5J::qb,yR::y3::y5J::q2]
def r_d_7_19:=[yR::y3::y1::y9W::q6,yR::y3::y9X::q2,[y3,y1,y0,y2,y9Y,y5],y9Z::q4,y3::y26::qb,y06::q0o,y06::qW,[yu,y3,y1,y0,y2,ya0,y4],[yu,y7,y3,y1,yi,y2],yu::q2A,y6::yu::y3::qN,y6::yu::q0d,y6::yu::y3::q06,yu::q25,yu::y3::qy,y3::y1::y1B::q2o,y0R::y3::y1::y1B::q5,y6::y3::y1::y1B::q6,y7::y3::y1::y1B::q5,y3::y1::y1B::qu,y3::y0C::y1::q2o,[y3,y0C,y1,y0,y29,y2,y5],y0R::q2F,ye::y1::y2C::q0,y3::y0C::qg,y6::y3::y0C::q2,y7::q2F,y3::y0C::q8,[y0R,y3,y1,y0,y2,y4,y1n],[y0R,y3,y1,y0,y2,y1n],[y0R,y3,y1,y0,y29,y2],ye::y3::y1::q16,[ye,y3,y1,yJ,y0,y4],y0R::ye::q17,y6::ye::q2k,y6::y19::qd,y06::y6::ye::q1N,ye::y7::q17,ye::y3::yx::qb,ye::y0g::q4,[ye,y3,y1,y0,y9,y4,yg],[ye,y3,y1,y0,ya1,y4,y5],ye::y0d::y3::q0a,ye::y3::yx::q0a,ye::y3::yx::qo,ye::y0g::y3::q0a,ye::y3::y1::yK::q1d,[ye,y3,y1,y0,y4,y1z,yg],y3::yk::qF,y3::y1::yJ::yi::qn,[y3,y1,yi,y0,y2,y04],[y3,y1,yi,y0,y2,yE],y6::y3::y1e::q2,y7::y3::y1e::q1,y3::y1e::q8,y6::y2c::qd,y7::y2c::q7,y2c::qJ,y3::yy::q0v,y3k::y3::yy::q1,y7::y3::yy::q1,y3::yy::y1::q0f,y3::yy::q8,[y3,y1,yB,y0,y2,y4,y01]]
def r_d_7_20:=[y7::y3::y1::yB::q5,y3::y1::yB::q0f,y3::y1::yB::qu,y3::yD::q0v,y6::y3::y1::y1k::q0,y7::y3::yD::q1,y3::yD::q8,[y3,y1,y0,y2,yI,y4,y01],y6::y02::qb,y6::y3::y0y::qb,y02::q4,y02::qb,y7::y3::q2p,y6::y3::q0S,y12::y6::q7,y6::q25,y6::q1D,y6::y7::y3::q0y,y6::y0d::qd,y6::y3::yx::q2,y6::y0g::qd,y6::q2l,y6::q2g,[y6,y3,y1,y0,y9,y2,yg],y6::q03,q03,y6::y3::qy,y6::q1E,yX::q1r,y3::yy::yD::q2,y3::yy::qI,y06::q1r,y6::y3::yy::qO,y6::y1K::qd,y6::y2q::qd,y6::y5k::qd,y6::y3k::q0R,y6::y7::q0R,y6::y3::yy::qf,y6::y3::y1::y0X::q6,y6::y3::y2D::q2,[y6,y3,y1,y0,y2,y57,y5],y07::q0d,y07::y3::qI,y07::q1s,y07::y6::q0X,y6::y3::y0r::q2,y6::y0r::q2,y6::q0d,[y6,y3,y1,y0,y2,y5l,y5],yX::y3::qN,yX::q1s,yX::y6::q0X,y3::yD::qN,[y3,y1,yB,y0,y2,yI,y5],y06::y3::qN,[y6,y3,y1,yB,y0,y2,y01],y6::y0P::qd,y6::y3::ya2::qN,y6::y5K::y3::qN,y6::y5K::qd,y6::y7::q07,y6::q19,y6::y3::y3e::q2]
def r_d_7_21:=[y6::y3::qN,[y6,y3,y1,y0,y2,y0p,y5],y6::y3::q0M,y0j::q0d,y0j::y3::qI,y0j::q1s,y0j::y6::q0X,y6::y3::yD::qO,y6::y3::yD::y1::y1k::q6,y6::y3::y1::y1k::q6,[y6,y3,yD,y1,y0,y2,y2E,y5],[y6,y3,y1,y0,y2,y2E,y5],y6::ya3::q0d,y6::y7::q1m,y6::y3::yD::qf,[y6,y3,y1,y0,y2,yI,y01],y6::y3v::qI,y6::y02::qd,y6::y02::qI,y6::y02::q2,y6::y3::y0y::qI,y6::y3::y0y::q2,y6::y1A::y3::qI,y6::y1A::qd,[y6,y7,y3,y1,y0,y2,yI],[y6,y3,y1,y0,y9,y2,yI],[y6,y3,y1,y0,y2,y2F,yI],y6::y3::y26::q2,y6::y3::y1::y3D::q6,y6::y3::y0N::q2,y6::y3::qI,y06::q1s,y06::y6::q0X,[y6,y3,y1,y0,y2,ya4,y5],[y6,y3,y1,y0,y2,ya5,y5],y6::ya6::qd,y6::y3::q1b,y12::y6::q3,q1y,y6::y3::y1::yJ::qn,y6::qP,[y6,y3,y1,y0,y2,y04],[y6,y3,y1,y0,y2,yE],y3::yk::y1::ya7::q5,ya8::q25,y3::y0t::q1,[y3,yk,y1,y0,y2,y4,y5c],y3::yk::qC,q0k,[y3,y1,yJ,y0,y5o,y2,y4],y5n::q1D,[y3,y1,yJ,y0,y2,y4,ya9],y3::y1::yJ::q1t,y3::y1::y0c::q1t,q00,y7::y0d::y3::qC,y7::y0d::q7,y7::y3::yx::qC,y7::y3::yx::q1,y7::y0g::y3::qC,y7::y0g::q7,y7::y3::q2b,y0d::q0I,y2d::y0d::q4]
def r_d_7_22:=[y0d::y3::q29,yaa::q4,yab::y0d::q7,y0d::qJ,y3::yx::y1::yK::q0,y2d::y3::yx::qb,y3::yx::q29,y1g::q4,y3::yx::q8,y0g::q0I,y2d::y0g::q4,y0g::y3::q29,y3::yac::qb,y0g::qJ,y3::y1::y0::y2a::q26,[y3,y1,yK,y0,y2,y4,y1z],y3::y1::yK::y0::y2a::q9,y3::y1::y0::y2a::q9,y3::y1::yK::y0::y2v::q9,y5h::q0I,y2u::y3::q2b,y3::y1::yK::qu,[y3,y1,y0,y2,y04,y4,yg],[y3,y1,y0,y2,yE,y4,yg],[y3,y1,y0,y2,y4,yg,y3E],[y3,y1,y0,y2,y4,yg,y2G],[y3,y1,y0,y2,y04,yad,y4],yae::y3::qy,y2r::q7,[y3,y1,y0,y2,y04,y4,yaf],y1v::q7,y3::y5p::qh,y3F::q1E,[y3,y1,y0,y2,yag,yE],y5L::q1E,[y5L,y3,y1,y0,y2,yE]]
def r_d_7:=((((r_d_7_0++r_d_7_1)++(r_d_7_2++(r_d_7_3++r_d_7_4)))++((r_d_7_5++(r_d_7_6++r_d_7_7))++(r_d_7_8++(r_d_7_9++r_d_7_10))))++(((r_d_7_11++(r_d_7_12++r_d_7_13))++(r_d_7_14++(r_d_7_15++r_d_7_16)))++((r_d_7_17++(r_d_7_18++r_d_7_19))++(r_d_7_20++(r_d_7_21++r_d_7_22)))))
def r_x_7:=t16 r_d_7
def r_d_8_0:=[q1o,yo::qx,ya::qq,y3::yh::qx,yM::q2q,y3::yr::qx,yb::q2q,y3::y1::y0a::y8::q0,y3::y1::y0a::q0,y3::y1::y0::yah::q9,y22::q2q,y22::q4,y0E::q4,y3::y1::y0T::y8::q0,y3::y1::y0T::q0,[y3,y1,y0,y2,y3G,y4,y5],y0b::q2q,y0b::q4,yai::q4,[y3,y1,y0,y2,y4,y2b,y5],y1J::q4,y3::y1::y8::yq::q0,y3::y1::y8::y0::q0e,yu::q2q,ye::q2q,y3::y1::y8::q0B,[y3,y1,y8,y0,y2,y4,yW,y5],y6::q2q,y6::y3::qp,q2c,y3::y1::y8::qk,y3::y1::y8::qu,y3::y1::y0::y2L::q9,y3::y1o::qb,[y3,y1,y0,y2,y3I,y4,y5],y3::yaj::qb,[y3,y1,y0,y2,y4,y3J,y5],yA::q2t,yA::y3::qr,yu::yA::q4,ye::yA::q4,yA::q0N,yA::y3::qG,y6::yA::q4,y6::yA::qd,y7::yA::q7,yA::q08,yA::qJ,yz::qZ,y1::y0::yc::q09,y3::yh::qZ,yd::q2s,y3::yt::qZ,y3::yt::qb,y3::yt::qc,q1n,yL::q2s,yL::q4,yL::y3::qc,yL::q0L,[y3,y1,y0,yc,y2,yw,y4,y5],yb::q2s,y3::y1::y0::yc::qY,yv::q2s]
def r_d_8_1:=[y3::y1::yc::q0e,yu::y3::y1::yc::q9,y3::y1::yi::qs,y6::q2s,y6::q0G,y7::y3::qX,y3::q0W,[y3,y1,y0,y2,yak,y4,y5],y5q::q4,y1w::q4,[y3,y1,y0,y1a,yc,y2,y5],[y3,y1,y0,y2,y4,yal,y5],yC::q2s,yC::q0G,yC::q4,yC::qd,y00::y3::qX,y3::y1::y0::yc::q26,y3::q1e,y5r::q1I,y3::y1::y2K::q0,y0E::q1I,yam::q4,y5M::q1I,y5M::q4,[y3,y1,y0,y2,y5s,y4,y5],y1V::q1I,y1V::q4,y3::y1I::qb,y3::q14,y07::q1I,y07::q4,yz::q1z,yz::yo::qb,yz::q0r,yd::q1I,yz::q2e,yz::q0U,yb::q1I,yU::q1I,yz::y3::qj,yv::q1I,yz::q2t,yz::y3::y1::q0e,yu::q1I,yu::yz::q1p,yz::q0N,y6::q1I,y6::yz::qd,y7::yz::q7,yz::q08,yz::qJ,yo::qM,y3::yh::qM,[y3,y1,y0,yN,y2,y03,y4,y5],yM::y3::qM,yd::y3::qM,y3::y1W::qb,y3L::q4,[y3,y1,y0,y2,y03,y4,yj,y5],yv::y3::qM,y3::y1::y3M::q0,yan::q4,y3::y1::yi::q1O]
def r_d_8_2:=[[y3,y1,y0,y2,y03,y4,yW,y5],y6::y3::qM,y6::y3::y1::q1O,[y7,y3,y1,y0,y2,y03,y4],[y3,y1,y0,y9,y2,y03,y4],[y3,y1,y0,y2,y4,y5w,y5],y5v::q4,[y3,y1,y0,y2,y3N,y03,y4],yo::y3::y1::y1c::q0,y3::y1::y1c::q0,yo::y0H::q4,y0H::q4,y3::y1::y0::y2z::q9,y1Y::q4,[yo,y3,y1,y0,y2,y4,y3O,y5],y1b::yo::q7,yo::qi,yo::q0r,yd::yo::q4,yo::q0U,yb::yo::q4,yo::y3::qj,yv::yo::q4,yo::q0N,y6::yo::q4,y6::yo::qd,y7::yo::q7,yo::q08,yo::qJ,y3::yh::qi,yM::y3::qi,y3::yr::qi,yb::y3::qi,yv::y3::qQ,y3::y0M::qb,yH::q4,y3::y1::yq::y0::q09,[y3,y1,y0,y2,yn,y4,yp,y5],yu::y3::qi,ye::y3::qi,y6::y3::qQ,y3::y1::y0G::q0,yao::q4,y7::y3::q18,[y3,y1,y0,y2,yp,yg,y5],y3P::q4,[y3,y1,y0,y9,y2,y4,yp],ya::y3::yh::q1,ya::q0t,yM::q0A,yd::q0A,ya::q0P,ya::qL,yb::q0A,yU::q0A,ya::qV,yv::q0A,ya::q1i,ya::q0u,yu::q0A,ye::q0A,ya::y3::qF,ya::qU,y6::q0A]
def r_d_8_3:=[q2f,ya::y3::qC,y3::yh::qH,y3::qH,yh::qH,qH,y0J::yh::qb,yM::q0F,yd::q0r,yd::y3::yh::y1::q9,y3::yap::qb,y3::yh::y1::q15,y3::y1::q15,y1x::q4,y2H::q0r,y2H::q4,y3::yh::y1::q0z,y3::y1::q0z,yX::q4,y0I::y3::yh::q1,y3::yh::y1::q0p,y3::yh::y1::yN::q9,y3::yh::q0p,y3::yh::yr::q0,y3::yh::y1::qw,yU::q0r,yU::q0F,y3::yh::qj,y3::yh::qD,y3::yh::qr,yu::q0r,ye::q0r,y3::yh::qg,y3::yh::qG,y6::q0r,y6::q2d,y7::y3::yh::q1,y3::yh::y1::qk,y3::yh::q8,y3T::q4,yM::y3::y1::yN::q9,yd::y3::q0p,yb::y3::y1::q0p,[y3,y1,yi,y0,yN,y2,y5],y6::y3::y1::q0p,y6::q1j,y7::q0t,y3::y1::y0::y2i::q9,[y3,y1,y0,y2,yaq,y4,y5],y2T::q4,yar::q4,[y3,y1,y0,y4g,yN,y2,y5],[y3,y1,y0,y2,y4,yas,y5],y0q::q1j,y0q::q4,y0q::qd,y3::y1::y0::yN::q26,[y3,y1,y0,yN,y9,y2,y4],y3::y5y::qb,y4h::q4,[y3,y1,y0,y2,y31,y4,y5],y4i::q4,y3::y1::y0::y23::q9,yM::q1J]
def r_d_8_4:=[yM::qR,q1J,qR,yat::q4,[yM,y3,y1,y0,y4j,y2,y5],yM::yd::q4,yM::yd::q1p,yM::yd::q0L,yM::q0U,yM::y3::qj,yM::q0N,y6::yM::q4,y6::yM::qd,yM::qW,yM::q08,yM::qJ,y3::y0v::qb,yau::q4,yd::q1X,yd::q0c,q1X,q0c,y3Q::q4,yd::y3::y1::yT::q0,yd::y3::q05,y3::y1::yT::q0,y3::q05,[y3,y1,y0,y2,y4,y3R,y5],y0j::q4,yd::y3::y1::y1m::q5,yd::q2e,yd::y3::yr::q0,yb::yd::q4,yd::yU::q0L,yd::q2t,yd::y3::qr,yu::yd::q4,ye::yd::q4,yd::q0N,yd::y3::qG,y6::yd::q4,y6::yd::qd,y7::yd::q7,yd::q08,yd::qJ,y3::y1::y1S::q0,yb::y3::yr::q0,y3::y1::y0::y0i::q9,y1t::q4,yU::y3::yr::qo,[y3,yr,y1,y0,y2,y4,y2j,y5],[y3,yr,y1,y0,y2,y2j,y5],y2k::y3::yr::q2,y3::yr::y1::qw,[y3,yr,y1,y0,yw,y4,y5],y3::yr::qw,y3::yr::qj,y3::yr::y1::q0H,ye::y3::yr::qo,y3::yr::qg,y6::q2e,q2y,y7::q0P,y3::yr::y1::qk]
def r_d_8_5:=[y3::yr::q8,y0Z::q4,[yb,y3,y1,y0,yw,y4,y5],yU::y3::qw,y3::y1::yq::qw,ye::q0U,y3::y1::y0k::qw,y3::y1::y0k::q0,y0L::q0U,y0L::q4,[y3,y1,yi,y0,y2,yw,y5],[y3,y1,y0,y2,yw,y4,yW,y5],y6::q0U,y6::q1a,y7::qL,[y3,y1,y0,y9,y2,yw,y4],[y3,y1,y0,y2,y4,y5E,y5],y1F::q4,[y3,y1,y0,y2,y3S,yw,y4],yb::y3::q1G,yb::q1G,y3::q1G,q1G,yb::y13::qb,yb::y3::q10,y3::q10,yb::y3::q1q,y3::q1q,yb::y3::q0q,y3::q0q,y0U::q4,yb::y3::q0O,yb::y3::qj,yb::q2t,yb::y3::y1::q0H,yb::ye::q4,yb::q0o,yb::q0N,yb::y3::qG,y6::yb::q4,y6::yb::qd,yb::qW,yb::qJ,y3::y2Q::qb,y3::y1::y0::y4k::q9,y3::y1Z::qb,yU::q0N,y6::yU::q4,y6::yU::qd,y7::yU::q7,yU::q08,yU::qJ,y0e::q4,yv::y3::y1::q0b,y3::y1::yq::y0::qY,[y3,y1,y0,y2,yn,y4,yj,y5],yu::y3::qj,ye::y3::qj,y6::y3::y1::q0b,y3::y1::yP::y0::qY,y3::y1::yP::q0,y1r::y3::qj,y1r::q4,y7::qV]
def r_d_8_6:=[[y3,y1,y0,y2,yj,yg,y5],y3::y1::y0::y4l::qY,y0B::y3::qj,y0B::q4,y3::q28,y3::y09::qb,y3::y1::y0::yav::q9,y3::y1::y1y::q0,[y3,y1,y0,y2,y2l,y4,y5],yv::q2t,yv::y3::qr,yv::yu::q4,yv::ye::q4,yv::y6::qd,yv::qW,yv::qJ,y3::q01,y3::y1::yq::y0::y0K::q9,y3::y1::y0::y0K::q9,y0l::q2t,y0l::q4,yu::y3::y1::yq::q9,ye::y3::y1::yq::q1d,[y3,y1,yq,y0,y2,y4,y2I,y5],y2J::q1i,y3::y1::yq::q0H,y3::y1::yq::q0e,y3::y1::yq::q0B,y6::q2t,y6::y3::y1::yq::q6,y7::q1i,y3::y1::yq::qk,y3::y1::yq::qu,y0S::qr,yY::q4,yY::qr,q24,y3::yO::qr,y3::yO::qb,y3::yO::y0::q0e,q0D,yZ::y3::qr,yZ::q4,yZ::y3::y0::q0e,yZ::q0L,yu::y3::y1::q0H,ye::y3::y1::q0e,[y3,y1,yi,y0,y2,yn,y5],y6::y3::qr,[y6,y3,y1,y0,y2,yn,y5],y7::q0u,[y3,y1,y0,yn,y4,yg,y5],[y3,y1,y0,y9,y2,yn,y4],[y3,y1,y0,y2,y1f,yn,y5],[y3,y1,y0,y2,y4,yaw,y5],yR::y3::qr,[yR,y3,y1,y0,y2,yn,y5],yR::q4,yR::qd,[y3,y1,y0,y2,y14,yn,y4],y3::y2A::qb,y3::y1::yax::q0,y3::y5x::qb,q1H]
def r_d_8_7:=[y06::q4,[yu,y3,y1,y0,y2,y5u,y4],yu::q0o,yu::ye::q1p,yu::q0N,y6::yu::q4,y6::yu::qd,yu::qW,yu::qJ,y3::yay::qb,ye::y3::y1::y1B::q0,y3::y1::y1B::q0,ye::y3::y0C::qb,y3::y0C::qb,[ye,y3,y1,y0,y2,y4,y1n,y5],ye::y3::y1::q2o,[ye,y3,y1,y0,y29,y2,y5],y0R::ye::q7,ye::q0N,y6::ye::q4,y6::ye::qd,ye::qW,ye::q08,ye::y3::q0a,ye::qJ,y7::y3::qF,y3::q0g,yaz::q4,y3::y1e::qG,y3::y1e::qb,y2c::y3::qG,y2c::q4,[y6,y3,y1,y0,y2,yW,y5],y7::qU,y4m::q4,[y3,y1,y0,y9,y2,y4,yW],y6::y3::yy::qb,y3::yy::qb,y6::q2A,q2A,y6::y3::yD::qb,y3::yD::qb,y6::q1Y,q1Y,y6::y3::y1::y0::y1U::q9,y6::y3::q0v,y6::qW,y6::y3::y1::q0f,y6::qJ,y6::q1r,y07::y6::qd,yX::y6::qd,y6::y3::qN,y0j::y6::qd,y6::q0d,y6::y3::qI,y06::y6::qd,[y6,y3,y1,y0,y1U,y2,y5],y6::y3::qO,q1s,y6::q0X,q25,q1D,y7::y3::qC]
def r_d_8_8:=[y0d::q08,y0d::q4,y3::yx::y1::qk,y3::yx::qb,y0g::q08,y0g::q4,y3::y1::yK::qk,q0I,y2d::q08,y2d::q4,[y3,y1,y0,y9,y2,y4,yg],[y3,y1,y0,y2,y4,y1z,yg],y3::qy,q1E]
def r_d_8:=(((r_d_8_0++r_d_8_1)++(r_d_8_2++r_d_8_3))++((r_d_8_4++r_d_8_5)++(r_d_8_6++(r_d_8_7++r_d_8_8))))
def r_x_8:=t16 r_d_8
def r_d_9:=[q2q,yA::q4,q2s,q1I,y3::qM,yo::q4,y3::qi,q0A,q0r,y3::y1::q0p,yM::q4,yd::q4,q2e,q0U,yb::q4,yU::q4,y3::qj,yv::q4,q2t,y3::qr,yu::q4,ye::q4,q0N,y3::qG,y6::q4,y6::qd,qW,q08,qJ]
def r_x_9:=t16 r_d_9
def r_d_10:=[q4]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem r_L:Lw true r_R r_T 11:=by
  have z:∀ s∈r_Z,SP true r_R r_T s:=zS 4 r_B s0_B s0_L (zS 36 r_B s1_B s1_L (zS 2 r_B s2_B s2_L (zS 32 r_B s6_B s6_L (zS 24 r_B s3_B s3_L (zS 24 r_B s3_B s3_L (zS 1 r_B s3_B s3_L (zS 48 r_B s3_B s3_L (zE 1 4 r_B s8_B s8_L (zS 32 r_B s4_B s4_L (zS 32 r_B s10_B s10_L (zS 8 r_B s4_B s4_L (zS 0 r_B s11_B s11_L (zS 0 r_B s16_B s16_L (zS 0 r_B s9_B s9_L (zS 4 r_B s1_B s1_L (zS 36 r_B s3_B s3_L (zE 0 1 r_B s18_B s18_L (zE 1 5 r_B s24_B s24_L (zS 40 r_B s4_B s4_L (zS 34 r_B s0_B s0_L (zS 32 r_B s4_B s4_L (zS 32 r_B s28_B s28_L (zE 1 3 r_B s29_B s29_L (zS 0 r_B s30_B s30_L (zS 0 r_B s13_B s13_L (zS 0 r_B s31_B s31_L (zE 3 4 r_B s33_B s33_L (zS 34 r_B s0_B s0_L (zS 4 r_B s3_B s3_L (zS 8 r_B s34_B s34_L (zS 16 r_B s35_B s35_L (zE 0 4 r_B s38_B s38_L (zS 8 r_B s3_B s3_L (zE 3 5 r_B s28_B s28_L (zE 1 2 r_B s39_B s39_L (zN))))))))))))))))))))))))))))))))))))
  have tp:TP true r_R r_T r_t:=mTP2 z
  have c:=mDC2 r_B tp 323 1099511627775 24 40 1099511627776 (oL [1099511627777,1048576,1099511627777,1048576,1099511627777,1048576,1099511627777,1048576,1099511627777,1048576,1099511627777,1048576,1099511627777,1048576,1099511627777,1048576]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) r_PM r_QM r_C16 r_K16
  have l3:=lSF2 r_d_3 0 [] (dH r_P 0 0 []) c (LN0 true r_T 2)
  have n3:2=r_d_3.length:=rfl
  have l4:=lSF2 r_d_4 2 r_x_3 (dH r_P 4 10 [0xf210f22f22]) c l3 n3
  have n4:14=r_d_4.length:=rfl
  have l5_0:=lSF2 r_d_5_0 14 r_x_4 (dH r_P 65 86 [0x32fd0037c770101500960e27090e1707e1090e1690e2b5b5202f21f210c60909910e091969e31e240033c7]) c l4 n4
  have l5_1:=lSF2 r_d_5_1 14 r_x_4 (dH r_P 68 3 [0x99c777177117e0117c0f28c0f226f22009e5446f2ff2f07f30b5f91b5f91fc8f21fd010f31f31f91f920f31af93cafd14bf1aa1af321e1fc8f1a11a6f4236f2f,3906]) c l4 n4
  have l5_2:=lSF2 r_d_5_2 14 r_x_4 (dH r_P 16 29 [0x314040e0f22c7f290e0f5f3f42f5f]) c l4 n4
  have l5:=(LNa l5_0 (LNa l5_1 l5_2))
  have n5:172=r_d_5.length:=by decide +kernel
  have l6_0:=lSF2 r_d_6_0 172 r_x_5 (dH r_P 321 44 [0xe17b00e290e370e077090010e02290e220090010e090e110e060e090e7662e11e0216612110e19611090e390e57090070770e0960e7900118b910e496001109,0xe5959e05009e0595959e05005595fd01610b80e790e1ca02f21c6b80c90f2190e690e1ca02690fd0160e490e890ec9002f2200b8f2f2f30b80c225b80220b8f,0x312b802f92f30b5b5fd01ab9885282e08f222f2fca020f30ccccf21690e110e4c70701001070017711770e010e3331221121221e1776c71e077171010e33136c,0xccc919617e010e1713fd01663661e2611661eac05511]) c l5 n5
  have l6_1:=lSF2 r_d_6_1 172 r_x_5 (dH r_P 227 47 [0x660060101e961661611c01776c71e0717717e011730139f22136100f9310f932f2f3f306411b1c250f1a10b855fd01d01f32109c200c210330f3110f1a1f923f,0x42f29f32b21f5f41006e03e0006f299061bfb9130e390e26346300c70170e07010e933770e171f4333f430e1770033007070770f4307677671b112b2b270e233,0xe1b2b270e57330e0701b2167b971bf2022a201a20f44aa]) c l5 n5
  have l6_2:=lSF2 r_d_6_2 172 r_x_5 (dH r_P 474 7 [0x20f44a07b00e030e17e1030e13300221212212fd153221e3f2af511170c77f51702fd153fd0030112801012e001012f450101c7707f5118f3901f60f453e1188,0x13e213e223e31320302200203030e13611f45030e530330e111821f393e5003fd0213300611f60030e3330e4901825f3a21cff33822822344c024e0c04212255,0x2e01252242325544552f3a32254c0c022112122321e1b22e040e02e00f080e033400490e1f3bc70e06030300b90e8330e134436f3bb960e0af3baf52330e0330,0xe33300906690e290090090e09090e190b9fd02506fd0250e090e4f53fd02600fd0250ef1034436f53b960e734360af5380e0330e3336030096f080230e1c3330,0xe33307f5407f610e090e1707e1090e570f610e234737e100f550f5400330070040e0692e16929e20e33300fd1610f5400330400330e2fc9fd1630e1330259612,18174433]) c l5 n5
  have l6_3:=lSF2 r_d_6_3 172 r_x_5 (dH r_P 351 66 [0x100300a2b5fca010230f3bf460f46c7010010b501030c70f46c76001a310c3001af945a2b5b91a303010b521fd029266b9601b5060c7601b5102e1f08f08b5f,0x620102302f522b5f9510fd16660af96c70e1160e13e1003e0153e3006100330e3331ab90330f9460e110e850e017e01c771171961e8313030e33322121e021e1,0x21221211001003110e1101101133153e2130e31001e10e13010e166330e161e07fd16877330e174221e5553311660e133440b9b900330e1664c0443366440150,0xf28552e011221e022551e10810101523353183e3133123003e0233f97f98013f97]) c l5 n5
  have l6_4:=lSF2 r_d_6_4 172 r_x_5 (dH r_P 333 52 [0x15f631133153e2f63101b22b21fd02c37177177177b5c71e07711611c41e2551e1b51c70170110010101011c7017701f6401f65182010f60101e077c70107700,0x110e070170037710e01010e1310010e03011f6400330e230e333003e1bf11f65431e13311770e13371f1b0e0f990020e190020e190e12e0022b002f99020e190,0xe290e225e030022995565cf25e142e1cff3355cf5cf5225cfc05e0224244552e255255bc625fcbfd031fcc603966229e1002e0522552235e099550055225545f,0xd033b655f215e1c0b5060205b50205c0fcbb50600f66f66f4745]) c l5 n5
  have l6_5:=lSF2 r_d_6_5 172 r_x_5 (dH r_P 532 94 [0xb50b5fcaf670552500b52b5fca5522fd1722ca6202f48fd172ca636e1ca62e3f6726fcd202f48fcdfce44b52b5b95582e0825f47fce22435e0fd0356552e05b,0x502b566b552552235b5fd029550e690e1f22f684f475533223e16552fd0360f2f550055b55b5b655f3055b6552235e0b5f6255005522b52b5f95552e05c2b222,0x3b5c2b2fd02cc2005e065533223e14fd036055fd0360f92b5025b9f6860e0f9a190e160e290e4330e0690630e16363060e4909060e3364368212118821e2921e,0x2119cc21e0b00c78cc0f9b1221e0002e1f08012d6f9b11690e190e0119010e11001e001e001090e110e010090e31f1b00f990f9b0e0b9fd1798081e08160e01,0xe1a0902090090e190e1162116621e292961e021121e698981199c66119e1b09e11169e0119e11916e21e19900690e16900990e0960e190e16e0066f6906fd17a,0x60e190e090e2f9b002290e310019090e210e2190e116001f1e0e01001e00101101001160911010110e012020f9a90]) c l5 n5
  have l6_6:=lSF2 r_d_6_6 172 r_x_5 (dH r_P 540 65 [0x2901010e11fcf0e1110f4910fd17c0e110e011010e11fd17d09100f6a0e01b96fd0250060e2990069fd17f696fd17c90690e311008821e2606069690e16fd17d,0x96b0960e0101910610e31f6a10e4110e11177c771171177117c707170e0770e0100174113001e14c01e106060134100116641330e111221e155331e3660e1331,0xe16060460c705515180011332e0b240e140e4400840e0410e033101e100330f9a02e1112e0122321e3c701771070e01007700331011003300331e2001f6a0e33,0x310f0e336006c960e03360e012551e1af6b202f6cc7f6b0f6cc7a0e07700440e44772e01223211221e1070e010e177353e32f9c0e8330f9c0e0630060e333292,0x2cc9121121e096221e1219fd18495ccf280f33bd22121e121e02e41121e32212f33cf29fd185f33ccf28c0c7fd03d1771fd03e7f5677117e217e0117e0c77117,0xe017117e017f5695995565cf0055652e169212e11e1221e02551e19691e191711]) c l5 n5
  have l6_7:=lSF2 r_d_6_7 172 r_x_5 (dH r_P 680 119 [0x84c01e251e35531e2c041131e641e251551131e2417406440640f9d41131e041001166330e01401e15e045544c05e041e04c031e141e1412e1112e0122121e37,0x7c0c71e07e117717714f9ef9ff33728f3a12f33cf5cf5fa0f33cf5cf585e1fd18b52e1fd18bc312212e11e1221e0522551e5f33fa1cf1e1f33771e12211332e0,0x1221e3774c71e073371718254c0221e151e0551e57747f244c7117e01773771771e1c0c01e941771451e0551e64fd03d77c0441e041e07731e451551e5417477,0x477f9fc77c0f9e477c0fd18df9e1e341e25e0c05544c05e0774c71e07713771770e13371c6c6c4c4331343313411331121223212331e1221e1c041131e041141,0x1c741771e047e01133717733773e1773e11e077123c6277b5c71e077171550011313b5bc95cc00f080010e010e1110011010e01001100334f9c0010e033101e1,0x31340f576fa2c700f577c7b2771711b27e01100770033c77f6c1b277b21fd190b21e0b21100331170310070e0331e170e070e0330e27330117c77710e171f5,0x67e1110017d27fa20c707fd1907070e0770e37040e04471e5001e100fa34330010110e110331010e031346c9f9d40fa3146cf60e0366360e19003c9]) c l5 n5
  have l6_8:=lSF2 r_d_6_8 172 r_x_5 (dH r_P 329 92 [0x3afd02125313c9afd19233c93e013fd1932fd1921fd1931c61fd19413fd194b6c70f4af6d670e17f4a0e57f6d0e1651060161e04c04141e1030603060c706066,0x3300110061330014417e133770e17177112211221e23550e1770f6d0f4a1177f6ef4a77330e11e1550e133647e167967007f6e006770e171716006fd041fcbc0,0x6e0006b7fd1986b7041e1551e2211551e1bc9f6955121e15511f4b1e496191e191e0961eb551e1fd199fd031fcc011fd041fd1991e1691e3b91e2b7b7fd198fc,0xcfd19a9f4c00690430e19969fd19c696fd19a66b969e10060606f4c50500550996556bc5591996011061211551e1]) c l5 n5
  have l6_9:=lSF2 r_d_6_9 172 r_x_5 (dH r_P 490 23 [0x5521e20096969e7669e1006655665e06959955006991f2b91e391e56991e691e19551e29f4d11fd19d991e091e25e01e09199b99e469fd19c696fd19d6919119,0x1e25e29e06556bc559191961e091e19151221e1551e6210012e301af1b11002212e01e12211b7b90e11b71e3001010e01e0001560541e0441e45511b61e4fd04,0x6454b601301e54c01160304c0f3cc0c0c771ebf3cb641e0001e241711fd19f441e000331121e3551e9551e471e04551eb5e0131431e141606047fd19f6633110,0x1100560544166314311001101046133011014416e01e261661e1fd1a0660e11b91f341b91e16060fa411c0c01e5331e74c01e041e1331e1c0441ef9033141e1,0x4141c0441141eb66110e111331e560604c0fd1931e13155110e11e3f4cfa5400100413311fd19a0f4c00fd19f46416e10e16b96fa5fd1986fd19c6c0fd1a3433,0x44fd1a0fa44e506604fd021]) c l5 n5
  have l6_10:=lSF2 r_d_6_10 172 r_x_5 (dH r_P 542 71 [0xfd1a4c7f6f0e3337e0f6ffa67fa6fd1a7fa72e0fd01012a2e05fd1a4b5fa7552e0121221a211af701151e15e01181e86e01e261661e3af661e231e8fd1a4fd04,0x8f47f091f091e202d3f6702301a22121e122fd1aaf71121e1d3f581e0a110011fa8fcab51e2772afd172a2b5fca1e021122afd1ae221e1af721121001121221e,0x500afcab51e27711001e15511b5100f6ffa82211551e25b11e033f3d17f700af482d3fcdf7332f74bd6fd1aefd1b31a2e101e122af7411afa91e1661e06e11e0,0x61e0cafd1b306fa9f72226aa66fd1aaa6e2faa66a262e2f71bd626e0fd1b626bd61661e06e11171e161e02112fc8661612e01e16611661166ca6e1fab6e07766,0xf706f5866fd1b86faafd1b6a1fd1b91e5fd1ba1d3fd1b8221e16e01e26e016161161160c7070fa8f731fd1b911afcea1a1221e760600f75566001133c31f763f,0xd1bdfa6f76f5946060fd1bd1fd1a7bf1431e133f59b9b51e1b91fa7b91b91e2660e11e16e01e16115e01151881e4b5165fd1bf6556565f75001c7fd0296e0312,0xe31e12e0122121e377c3c71e07717717e1171c7f0f710077b57110077110011551e1b51]) c l5 n5
  have l6_11:=lSF2 r_d_6_11 172 r_x_5 (dH r_P 367 18 [0x661c31c30011313c3c317e30e1710f77c7007f77c73fa40d9760130160131e1b24b61b21e33b21b21e64b641e00e1660e290010e13fd1c1100331303310e2331,0xfd1c113e01fd1c21e54b61131fd04e1e3551e531f4e1e0b21e0b211431e431fd050b260604fd05130304fd0510e2f43fd051003fd0510e23fd05140e33300330,0xe190e3101001190e21e000160e110e191001e2b21b2fac14141331e2b21b21143fac1131fd05231e84b611001b2103e00010301030e03fd1c231e5b21b2431e0,0x31e031fac1ebfd053fd053f681f0960600303606e10e04005600330e16500550e1b9600330e16f7700f786630f78b1f79f935212060e1364350e1fd1c712f280,0x60e06701035113e113]) c l5 n5
  have l6_12:=lSF2 r_d_6_12 172 r_x_5 (dH r_P 423 17 [0xb51e00011313e35665363e50606fd05401e0b21b24133001131f78b100f4f40f7af7b6c96f791fd1c7130040113113fd1cbf7a4110b50e011f000f7af4fa3101,0x1c777140011f7b4b51e0771131101305b5b6fd1cc110011f7cb6b51e0fd1cc1e0001e15e01141e1b51006060e03360e1300101401fd1ce0fd1cfa0f1a55fd1d0,0xfadc3005b25055005b2003300af0f0fae107f57c70c5071e2b255110e1fd1cfb260b2fad00faeb200330fa2b2e0301f320e1b2b250053530050e1b2003b24351,0xf7dc9c71070710f7ea011f7f711c9f7d0e31001f7fc70110e2c7330e030c710e130e13310f7e110330e23d3fd1d6f62da05e06b55b5f6255001f62d311faff62,0xb51e0f6b1e25e01e0b512e112d6fb0fb1d6c7fb07fb1fd1da0f3d0c70fd1ce11c7c71c7c7dafd1dbb500c733c7c7fd1d60da07fd1cfa51fd1da1e000550033c8,0xb21fd059fd1dc11b2]) c l5 n5
  have l6_13:=lSF2 r_d_6_13 172 r_x_5 (dH r_P 369 56 [0xfd1dd0fd1ddb2c7f8007fd1dffd1e020f80707b2b2101b2fd1df1e1b2b211330e0fd1e0c7fd1e1f810221e02551e5551e1b512e1112e01221e1221122551e2f9,0x5da77fb2f95b51e2771e1551e1b51afb07fb110a0101e0a7711f81fb3b50013377fd1e10f810fa8fb2411005500313b5511b211311341f3db2b20b2fd05ab2fd,0x2c51c81e25511b21b2a0b20d2fd19001154113e053e141b51e0331100c9b2f0d0d2fd1e6331e1353e3113f8253563e35f8213f0d133fb43e211313353e14a30,0x7131c7171b2b1fd0540fd1e60d2b21b213311331141410013550e151c81e033fd05cfb5f830c7707a3101131104030fd1d01fd1dc1e03113f83fd1ebb5001004,0x1e0fb50f830f7bfadc3fd051451b21e03300550e15e0003f420030e1]) c l5 n5
  have l6_14:=lSF2 r_d_6_14 172 r_x_5 (dH r_P 290 14 [0x60b2c9f29003030fa30e3b2b2005050b20e033f5f0e1301b210b201140e11b21b21031130e3101010e03134676c0767767c777c0b7b7664e366f76fd05dfd1ec,0xfa44e1330660e06b90e16e0f4f40660e06606f7a06b9fd1ec0fd1ed4f596060470f7b00130131b764060bf361411bf1bf3166416b76633006fd1cb006614bf36,0x6fd1eeb741141bf4114bf3a1fd1edb91e0b91e2fd05e1b90e165650550e06565101601631131fac5060541e0b5b51fd1cc06030460f7c560054611c31c301101,0x413e0416040603]) c l5 n5
  have l6:=(LNa (LNa (LNa l6_0 (LNa l6_1 l6_2)) (LNa (LNa l6_3 l6_4) (LNa l6_5 l6_6))) (LNa (LNa (LNa l6_7 l6_8) (LNa l6_9 l6_10)) (LNa (LNa l6_11 l6_12) (LNa l6_13 l6_14))))
  have n6:944=r_d_6.length:=by decide +kernel
  have l7_0:=lSF2 r_d_7_0 944 r_x_6 (dH r_P 1697 2 [0x29001b9090e02a2f21ab900209060e060b000660e090e190e2b00e090e1202020e020cd00220e090e190e4f2209b70f2f9018b902900212f30b06dc00620022,0x88b066226e1b00e0200202021e00e410e31020090e6220e29002020b02e20e310e110e310e1a0b00020cd60e0201190e190e1901002d3001f310e1b00e0d1098,0xf9390186fb6662e4112112e01e12162d32266121122001212e062e21121e22166110e1980e19880e011090e120e39089090e189e00099009e01e09e50020e0,0x2e00e020f49002020b82e00e190090e2fd06309122901e02f1f112020290e12d50e0f300e0d50f1e0e290090e2f1f090e5dc090e1b90e060e060d100110e0900,0x90e29a1198110929009909e10e0990dc90f1a90e1a0e06cd0e090e1dc0e39611090e290020e020e02e00d30e4900202090e2f320911002090e0f210e060e060f,0x310e290090e2f42090e3b00e090e1b90e070f2260e060d10070660e0900909007f32006f420f292118f5f0fd066090080e060e060d10096110e1f430e090e3dc,0x9f1a0e2952e0592259f4455202292e1599552295225e06559e0595995522922515912e011259d8559bc520112251e05595995500a0e080e098110090e220e2d,0xc0e09e8b0958f44958956956d89009009696009e0565e09e151e00e199202e11e925f2c220021212e490e19921e2292029e2fd0699922929292e19e022928625,0x2586e0fb6662e0f51bc6112212e052f0c552e21121e02e012112e01201221221122552e01e22292e092f4d220e190fd06390e02212e11292e19e18912961f1f1,0x12f45911229cc955d5915d5f2b0e190f1f90e01191f5119e109dc09e9b99196d80e3119161e09e05589156d80090dc90e2119e0161e09e30cab0b008dcca2b02,0xb0b0b98b00e2228e12e10e02002822f390e2202b00e0808002f6000220e490e120e1ca0ca28349e18282bc800cc2e082fd06b2e382e082e08cc2cc08cab0ca80,0xdc8282b7800f3a2e4828bcb9882282e08f3b2f522b00cab0b008dcca2b0b0dc8b0220e22200228e12e2002822fd15b0e2202020e0808002f5300220e490e0200,0x202200280ca0ca349969fd069692e002e182800cc2e082fd06b2e182e082e08cc2cc08cab0ca80dc220282800fd15d2e4828bcfb668fb6682e182e08f542f61c,0xccc340caccb00ccdcca9e1008282828288002fd06bcc20880cccc0e4900dc0e1b0008e00f55002028e00fd16100202080e3808cc02200fc9fd163009cab0ca90,0xdc822882288cc002cc82cc8349e1008008cccc00dc0e0b00020802080e0cc00fd06bfd06b00220e4900ccf3bccf540e0800f46cc02202f1b02202b102202200d,0xf0fd06300fd063cc0ccdf0e02e2002e9002e4b82e3cc0cc0e590e320022002020e1cc00820b80b8cab0caf1f0dc2e7cc88cc002b52b5b8f1ff1fb80b802002e8,0x22f94cc20b8e00f1ffd16622f96fd16822f972e0ccf98f63cc02b80b8b80240b8b800b80f1f00f1fb80b8b80e0f39002cc2f522fd15b002cc2f612cc0cc02b,0x52b5d7fd0668808dcca0ca8b02e28f642e88f462f94f650802282e18d50f390b800b9c760e32020e090a0e1f600e33213a2120e6890100322fd06eca09cc13b7,183]) c l6 n6
  have l7_1:=lSF2 r_d_7_1 944 r_x_6 (dH r_P 1578 12 [0xf66fd06e09cc560f3a1040142ca0f47c6f3bd50c90f47b80f52f67060c9b9d50f30fd15b00b8002dcc76060e0771200b002200221e12112019b0110d1600211b,0x81e30e0140e010e11d10e510e27701e171170e31f490e020e310e42e30311301040e1202e0010e2f480110112e0010e21f1e0e510e4220311301040e410e01b,0xd0e010e31d10e510e27703113711707f480e31d10e710e2110010fcd0e131131e10e210e12e10e332230ef8032230ef0040e12020e090fce0e1f530e33213821,0x20e680ef80321382120ef2031310e140e22eab42ef801e12e1f6821c0cf16f9a2e16b41cfcf12e532232332e33232232232332e33323e224322343343223243e,0x43342332211210201020e020321f68223402040e610e2107b00e210070e070371f9a77347e10e21010010e010010f9b0e1311b411341e10e410e2190100322f,0xd06eca09cc13b7fd17afd06e099cc123fcf686699669e0669fd069c6686bc6686833636636e1fd17c66fcfc66c6636c63c633636b76346e13443433434436c48,0x63e3434334436433433464344336360202e11220202e201102e101343100112e0121e1221221e0212e310201e021120032340776c7110707067fd17d17717e11,0x707117e260fd15d3080182ca036226f54d503b80f51f6122f6afd17f0603fb6667768864f2865856e186e1fb65516c016e2116fd18066f6a0601e0fd070f143,0x4011012e0102112013431001ec31e46221e26fb611c0c01e1012f4d22020032e1100122013431002e212e212e11e26f6b1e3221e1015f2b1101003100122013,0x43100115155221e2c0f6c1101b7f9c110e016d8110100310017e0117bcbcc3161fb61e0b71161771e25b415bc18181e1c3bdbd1e15656165156bc56bc51151c0,0xc016c38661161c0fd18416fb61f6b11f6c16116021d302e012e01220202e43113200212001343100112212b31e06fd1851211776c71e07070617717e4117fd18,0x507070173731771155115161c41e301061160106113141311b411071007707007100737137e16c71e0717717e21051010061001061031131e1551e05161e1610,0xa6e01166463e01100886f56fd0736900660dc6b70660400310010220211203309988c0c0f9df9ef69b78860cc32f9d310fd01d0f560cc32f9e3b8060e160e42,0xe0dc0e5634161361160e680e0a0a0e090e1f550e33113a11a0e680e080e380e290e1fd1610e8311321120e681228fc9811b11b2180e28080e090e1fd1630e33,0x1130e485a5956cd190e020990dc001e39e3cc8332901323fd01d09ccf9f901323b809ccfd0749013739901f9f0e11cd0e310e73223211201040e612f46fa01b2,0xfd18b10e1fd0630e27b80e0fa10e070770e19007e20f480e2371370770f9f0e060660e4fd063090016610e5634161f6b36060660e0f280e690e731132e10e680,20583126528274]) c l6 n6
  have l7_2:=lSF2 r_d_7_2 944 r_x_6 (dH r_P 1356 117 [0x52e052d3220099060660dc002212e3b8b86fd18d26b80202e30202e00023113280e02203302c2c2b28860177b2c7f1fb111b17c760177b2f1fb111b17fd18d22,0xf57f94fa22fd190212fa30b8601618fd1920f1f41b111b1600fd193fd1941f4a1f6d22f6efd198b8fd1995d55f085d5d51f0800990b8fd19a0f1f0011b8f4c,0xfd19cb8d50c22b80fd19322fd166fd194220f08f965d50c22b80f4a22fd16822c22e0b2f3cb2b22e3100232130330b2b2c8b2f6d220f08f971c2c22e3c2b20c2,0xc2e1010200131130330c2b2c8c2f6eb210fd19ff9841fd1a02120b8fa402fa5122fd1a3fa3b80fd198f3c1f6309cc3213310b8fd19901b21b270b80e1fd0750,0xfd0750e0cc0e1f1f0e341140e4fd1a4da0daf4c01b21b270e2f1f0e4f6f0e0fd0760fd0760e090e070e13113fd19c01c81c860fa60e1fd0770fd0770e3f1f090,0xe7fcf341f6a1f6c30e0b80b70fd078b7fd0786b7fd1a7b769e1003b7b7310013113bf11bf0e3fa1f6ffd0660fa706f7071b1fd1aa7172252e052cd002060dc60,0x2212212e0f57d7668020a22f292282e2b9f645282122122b3228fa02fa2fd01af70880202e30202210013223282432203308fd18b2fd190fd01afd1aa8860f65,0x1282141bf20ca0fa30e0fd0790fd07900f430e090e1f710e3fd17c341fd1801fd18430e1b111b1b70e2b00e42e10e332230ef8032230ef004021122010ec2031,0x2302040e12010e2f58010e07b00e010eb7031737e20010e07f580eb10010fa80e131131e20e310202e002032201102e1013431001121e2221221e0220202e202,0x310201e02112003234077c3c71107070b77fd1ae17e00707e0070310707117e2021d30202e20202e231132002120013431002212b31e0211776c71e07070677,0x707e0070771107017373177551501056101061e201061160106113131e03263a032f08301b80e320e4311361160e320e581226811b11b2180080e431130e280,0xe4863321323a0f721323b80fd07a1373fd1b001f7221b2f090e3f730e07b80e0f7470e07e10e1371307007070770f7260e016610e53113060060e06060660e0f,0x281776c7b111b1fd1b37c71776fa907b111b17220f08212ce2faa0b81c416fd1b60b111b16c22e4b2fabb2b2022002201002321303302e1b2b2c8b2b21f08212,0xfd1b80b8122f082cefaab80fab132130b81b21b270b80fd0750e441140e2fd0750e1fd1b90e2fd1bafd07c0df1b21b270e4f750e2f76fd0760e570f5831130f,0xd0760e071c81c860fd1bd0fd0770e831130fd0770e4b800760e260e176476747e10070060e26060607b9007b97b97e2b70fd1b007f730fa9f7507f59b77fd078,0xb7003b7b7310013113bf11bf0fd0780b7660e3f74f76f590fd1bf1b16717b9712621bf20a0faafd0790e431130e1b111b10fd0790e3b70e2b00e0]) c l6 n6
  have l7_3:=lSF2 r_d_7_3 944 r_x_6 (dH r_P 1866 54 [0x2e002020030e0610e030e130e2330321123026f776fd1c12a206fd1c26fac30e130e020e130020e02f350e1b000330300202e130e130e020e130020e0220e3fd,0x1c4330300221212e1102200f772e2f78221122121e12e012f36f79112e012fd1c720e0212fd1c12212e1f7822f4ff7a2f7bbdfd1cbfd1ccf7c2fd1cebdfd1cff,0xd1d02fadbd003100811f4f030e120e53031fae33030e020e333003323e2811f7a3e9001b220202330e13002001f7b0e0302f7d0e13002b10e2322002e0020b80,0xe130e32f7d0030e233030e230e3611fd1cb0e030e070030070e07b1003300fd07f11fd1cc0323003303e3003e022323e20f7e30e530e020e02200611f7c030e3,0x330300160020330e130e01fd1ce0e03020e13002f040e230e1b00e030e370fd1c46f796fd1cf0e030e070030070e07d9003300331fd1d0f7f13e1fae3e023e62,0xb13e01fd1d63e223233001300611fad0e1faf0e030e010e23f7e0e010e01b10e0300330e02900afb0a1ab910a2212020b5fd081602301a221b5b90e120e03320,0xe0fb0cd0e52034432e104040e240e2411220010e01f310e720311301040e42330e012e21212fb12e44fd1da2e232e0552242fd1db44fd1dc1142e142fd1dd24e,0xcf4e0ddc040e320324fd1da22342e102040e2cd0e320e03340040e02f800e04b22012b22040e020e02025fd1db2e00020e420f80003340e2f0e0421120010e4,0x20321fd1dd223402040e520e0330e010290e2cdafd1dfab910a20212020b5fd1e0602301a221b5b90e120e534232e102040e3cdcd0e420e434432e104040e240,0xe246022fd1e1a020af81600a002f7722fb2ab900ad30e220e120e62e1344304040e52e132430e520042e1a22640102112b506fd1e1fb261622fb36fd1e560040,0xe0fd1dff310e2f210e9311304040e534430e4400fd1e60b9bd0e440e1b9d10e3b90e734437fd1e0b970e134436f81b9600820202e03e148402024e12442e2003,0x2340a20202e2a262aa2f82a020afb482323afb5a220330e0af490e220e120e22e10e1311304040e12e10e132430e1202e00e142e1a22a401002112b502b2f82c,0xeb221b222ceb2f83b22040e0d5f1e0e2d50ea20311304040e520f8034430e4400fd1e60e1b9bd0e840e1b9d10e2b90e7311371170e134436fb4b960e18d10e28,0xea80fd1eb0e1311361160e534436fb5860e2400cd0cd9060e0606690e190e1909006fd1ec006fd1ed0e1b00e0fd1ee09602afd1efa020afd1f060230fd1c22a,0xfb3ab900fd1ec0e6f350ee2aa234430040ef1034230040e440e2a6220e136430e06040e160e46fd1effb3640e43436040e5fb36fd1e560e336430040e2fd1ed0,0xef3034430040ee40e1fd1f100fd083fd0830e540e5fd1ee0ef1034436fd1f0b960e734368806064843a3e0484e00204e2a84e028fd1f2280034340aa0606afd0,0x84a2a2e0ae0fd1f3a020afd1f48a383afd1f5ae00330e640e840e3ba0ef1048a46aa60e7684600f840e2f350ee2aa20e134430040e1f35034f352340040ee40e,0x2ab22e0034430e04040e1d50e52b2fd1f3ceb24002f350e23434040e5ceb2f83b20f35034430040e2d50ef40f8034430040ee40e2fd1f10e3fd0830e840e5f18,0xef1034436fd1f4b960e734368e10606488488a8a8484e2040443232e0443380034340e0f250ef90fd1f60e034436fd1f5860ef0040e134362612fd1f7226004,0xe8312302040eb32430e4407b00e640e370e534737e1007f220e370e237437e10400330fd1f82cd220040042e304343b600332e14424e22b212fd1f922b22040,0xe8312302040eb32430e44007b00ea40e931737e10e537437e10400]) c l6 n6
  have l7_4:=lSF2 r_d_7_4 944 r_x_6 (dH r_P 1469 80 [0xe8c40fd1fa0e1311361160eb34436c4c460e24002020cd2e202020e190e190e4fd1fb090e52e132230020e620efb032230020e4402e10e536430e06040e12e2,0xea3432040e126fd1f720e736430040e834230040efd040e0fd1fcb00e840e7fd1fb0e234737e10e9fd1c40e440e434372323e02e1020202fd1fdfd1fe224e00,0x4024e022442e1b60034340e320e22e50efb040eb2e10e12e10e132230020e220ef002032e0320020ee402e10e12034430e04040e12e20e5220e23432040e12b2,0xfd1f920e22034430040e834230040efd040e0fd1ff0ee40eb34737e10ed40e434372e70202e044244040443232e04433b60034340e8fd2000e034436c4c460ef,0x2140e134362e010202e2040203e120205524e001102e104343b60044221221e00202e1323e010201e0211200323400191fd201961afd1f85a1ab900515159cd9,0x1e296a9cd2929cd22559e211992f0c191fd20229e0bc9e0d899fd201f14304b623254b9f2ff14110f140601e14b633040403310104554e20220211204343b600,0x4410a2521a010b5fd08960100f85301a2521b5b955335e045e38511551155445e145445e11e2211015fd202110033100122013431005532231e32010f822fd20,0x4fd205020b5fd08a60a22030fd20421afb7fd206c7710fb4771fd20707010212323ab5d9fd2082a12020ad9b5102010fd1e12fd209020b5f86600a220302fd20,0x9afb82202ad302e30a0202e40202fd205afd20731132002a200a343a00fd20c2fd20dafd206c7c760f8177f86fb8070182fd20e5fd20c2fd20f1b5fd08c36010,0xfd21030a2521afd08d10fb5c4fd211fd212d9fd2081b11fd20d010e0212e06d32e262e1552fd213fd01d6fd214622626e1fd08e6fd01d0fd213002100212ce2,0xb5fd08f601007fb9c771b9771fd2140321312b5b9fd2160210602a12b9b51060100212fb22b5fd21760b9007fb9c7c7f79b977fd21760100c418c4fd218fd219,0xb9fd2161b1185115e01fae15e0445e0885e04545e0445e3335500fd21a110f7d10b1301b21010fd0903e00010e230030e13fd21b0223012cefd1f9b5f3d01fd2,0x4fd21cfd21d3302f832b5fd0910e110fd09002e20e0344304040e120e42b10e32e20220e1500312302040e240efb0fd1e60fd1f10e234436fd206fb960e440e,0x540e73436010b10e517760e131130e410e561160e1313100fd0920b10e516160e331130ef0040ed31130e3f1a0ef30f7e0e434430e16fd208fd21660e140ee40,0xb00e134360efc0311361160ef2031310e140ea32232e10ef4132320e140e616160e331130ef8031130ef0040e213130e24013130ef8061160ef8132232e10e12,0xee32320e140ef10d9b80e2400f320e6d90e87e137430e74034730e532232e10ef4132320e140e260b10e1b97760e136430e640e160e26f86fd21760e1343600,0xfd21e11010f04301600103e00e330030e136023012fb3fd1f7b5fd21f01fd209302fd1e52b5fd220]) c l6 n6
  have l7_5:=lSF2 r_d_7_5 944 r_x_6 (dH r_P 1550 81 [0xfd0920b10e1fd21f6fd22060e336430ee400f420ec34430e516160e210fd2210e131130e561160e410e1313112e062e06b3660202e2100232130330b266b266,0x221212c22660606e011200131130330c266c25161e1313e0110101051fd22255fd22321210201e40031340e216160e31e1040ef5041140ef0040e216160e5fd2,0x240e031130ef8031130e9460f29f7f0fd225a00fd2263a2fd20e82b3ab915230b5b63b64f5ff1c110601f1c1fd1d61fd07f4b6a2a2fd20ffd07f10104554e202,0x20400133004343b600334400f430ef00faf0e634430e16fd211fd21860040ef3034360efb034430e36fd212fd21960eb40b00e234360e310e020010020e21010,0x2010e1b00e0d10010e03360010e2110d110bd00701e171170e410e050e2bd20e310e02fd2280e2bd0e12e10e32e10ef10fd2280e72e10ef00bd020e320e120e1,0x20e03320010e2112e41e12e1116cf116fd229212e01221121e2332e131132e31134316b6332323221e021121e07070b00070771fd229771b67e10e410e01010e,0x10030e130e110010e110e36001101011c044b9663c6e01e14c641fd09414112233c6e3301011c6c6ab910104177b910e071170e010e010030122a211210e110,0x40e1100300101e00e11e12101030122d510e11040e230e2110fd09530177b910e071170e210e030016fd22a1e1331e34c0221eab7164b61e1211221e2fd096fd,0x22b1e433110e2505020e410130123006a210e220e110e010e033006061010e11101202012ab91010b1177b9701e10e410e2161001e03f0d332e0313e000310e1,0x3e1613e6fd22c13833b91210df10177b97031130e410e230061001e001c41810010fd22d0e131130e4300610e21001130e310e310e11010e030e010e01010e33,0x10e31010010e5110e010e110112e41e12e1114cf11c0dd212e012e112112212fd22e1e1332e131132e3113431c6b6332323221e021121e1202102110e22020e,0x121fd22e2e00e020e010e2f0e0e0100120133100a1131001322112013431003e1661e330e0303301001e2331a311341e04b6334b61133c6e5114c641fd09714c,0x6e31202302201102e101343100221121e2020202e1112211200200221121e36300411012e0102112013431001e1661e6091050122a221e3fd22a2112119bc116,0xd81050e0661eac61e451e3551e33302202230032e101343100332e01e233030302233110303e022001e22d302202231130220013431002e21e121e0001c044b9,0x151e8511551e0881e80e130300110010e1130e5b61003001e00011201101e00e230300220010e030e330e0110e23030e610e2130e010030e13030e110e030e33,0xe010e13030010fd0980e330e63140120202c2ab92010e21b2101e0010e210e110e033b8001010e01]) c l6 n6
  have l7_6:=lSF2 r_d_7_6 944 r_x_6 (dH r_P 1853 25 [0x1020b2c8202c22b22010c2c801100101030e010e230e010e01010e530e110e110e016122a11012e010013001343100661e5050102e11e5500100661e6010128f,0xd22b2b3ab901e080ea40eb41140e161160ee40e11e10e940ef2040e541140e161160e11e10e360a12121fd099631361411936610101e10011211210d1119b00e,0x21003321fd0992e012e11e121e2002e10e0303002e10e610e11040e130300a2120e81e20e11040061012e1ba2121b42e10022003321e20310100a1131001322,0x11201343100b7b71a1e302032e312e210013003033012212c92e1afd09afd09aaa00f05a2c91b21aab9211221b21c922fd09cc90403c9e11e0001300303301e1,0xfd09cc9e00310202212202202230032e1013431002e01e22b212e0d6c902302e0001300303302e0c9221221d6c9e00e110e130012a210211210e31040e1101e0,0x10e01e121010e530012ce20110e31040e210e010ef803113b211b20ef2031310e140e240e11b80e010e31fd22f10e1303fd09a71710117171010e310e3303f,0xd09a11c410101e30e4101f1b0010e110e01fd09a11c4101e001e10e410e014c9212c8b214c911c9c8c21e351f3755d521210201e4003134051e6010355c92122,0x101130301e00031340101e20e110100c911c90e610e110fd231010df101e10e210e31fd2320e030301c911c90e310101e10e2303c911c90e4101b80010101e1,0xe010e01c911c90e410e014060606b70640e2410640106c966c910014114611610e114410e0611610101fd22f01fd23201e16e01e160101061fd2333361b9717,0x1e001077110e230300b711b71001b70e81010b00e21e10e06016133f1cf1c12a2181102201001e00013431001e3b31e10310101e16e012a21131001321001e00,0x13431001e1b31e30e030300b711b701b70e81010b00e21e1004545bc4e0558f44550550505545e133443355400505505e14528fd09e22002233223322480e12,0xe04e20210202e0020322332201102e1013431001121e22512252255220202e0334233100202102003234044557e040707047fd2344c74e07e007073347337710,0x707107e24550105e0334433551001500554bc0011051154e054545bd454e05055d8550033500405505e285e1443355450610300411012e0102112013431004b,0x614331e3fd2351e1332e04322342e10cd20e24b62e04e20a2f4d220332e11001022004343a002e74233252e14e11515e02255055f2b15033150e051fd2350210,0x53435005d55e14433445504b9fd23604044bcfd2374e70b96d81b90331001071071176b9b9644336644055d8150331001054bd550e01105115585e34433554e,0x545811fd2380030e4300220e020e133030065466565b165e205055665566560503305053e42323361183e623e0013353530030e253003535400435530660655,0x63030e2640540e05300353505063e3b03e1530e13e053e05d9655fd2393e65002212e0122102e0b0112e1552e1fd23a21e0221152e1112e0b00225fd238f7c22,0x82fd239bd12212e1fd23a2fd23bbdfd23c82fd23dbd13fd23e331823e0003e010e13e02b1331fd23b32fd23f3e423e02330e13e12e23e200323e02fd23f3ed0e,0x13e073e07b1611fd23c3e6700]) c l6 n6
  have l7_7:=lSF2 r_d_7_7 944 r_x_6 (dH r_P 1975 11 [0x3e22322332318813e62323e00130033003e013e01b1611fd23d3ee1008501105051e3550203e020020110211250035340454455992fd09e29a1e0956cd100100,0x211290d19e0b009200129161e0969e320252f2c03002100102e202e1500353402e012e33325445512e215412e354dd554cf52e01020052e132254455025f0c02,0xe83100102202e03053435002e05afd24055353112fb7a600305d9fd241fd24217373fd240102252cd22562e156fd08e552012e112e05f36655371360b9fd243f,0xd244110155f0d0a22520020110330500250035340851151fd23e15e1845443355331515fd245b2554335510155f370ce2251002011050035340f455115544550,0x13f3733fd246113fd23f13e1113fd245331fd24713e110e13e3b2b3253235c8b20fd248fd2473535e0c8c2fd24905364b7343430e130e0363606060e2603060,0x6400434436fd241fd24363030640440343600630034434fd23730e130e0363606060e360030606400434436fd242fd244630306404403436602e5fd09f003322,0x12e11122662120101e022112110e0120e02100332e01fd09f2212212e1112212b31121e1211312fd24a183313220e032212e11122552e1cd2e1fd09f2121121e,0x22112112e01211212fd09f22112e112b31133221221221121e12112e5b32e5b32ef50f782e5fd23a2e31e2b5f2a1f2afd24bf2afd24c1b5f2a1710770771771,0x770077b5c71e0717717e3fd24b7101101611c41e00110011551151e081fd24c1e1b5102202002e031132002013431002e21e23fd24d232aab9010221b32b9a1,0xb20212e0b3b30202e5001312303301221fd0a0fd24efd24ffd0a0770b9077b9ac7b9fd250b970707e30013173700717717e0fd24e0606e0881e00010b980311,0x3600611b981e1fd251b9c4fd24faf28021020212212202202231132201002013431002e21e12113fd252230fd25322fd2541b32f2af5a13200fd2550f4f2fd25,0x61fd2572182b3f5af2a2313fd25821228f2af5a0f7a101022f7c21b32f5af2a13011fba0b220202b3212b32e188d6b302202e00013123033022f7b22fd23b221,0x221d6fd25afd25bd60f5a07e1f5af2ac7f5afd25cf5a707707e00013173770e07e1fd1cb77fd23c17717e1fd24b7fd25afd25d72e21332e0822fd1d022828221,0x2212e01b38fbafd25e8dafd25d228e106601e00010c3c3031136c40e086e0fadc4e1fd23d11c4f5a118181fd24cfbbf5ac4fd25bf2af28f5ac488611fd253001,0xe5306212622326611331100212112afd254003020e120e461811fd2560e5113131010e321211281a11fd2570e030e01010081a11fd2600e5113131010e353fae,0x31e051e0551e0881e9212122121e03110e03323e0223e1611fd2583e9001231323311211221e133b21e0b7b71fbafd2611e531100b22282e112e011282212e1c,0x2c2fd262883e101001515581811811221e3331e0212110100220e3201e00e02b10e3f7d002003002e200220312302040e11010e1fd0a20e0fd2630102b3202e2,0xe02e01e10b5b310b3020202202202202fd23f002002e602202e102e0020fbc1b5fd0a2010b101001fd26270110e910e430107fd24e11fd25a07fd2630e13131,0x302e011022b12302e200121023432003223221e10100181010fd26500110e9301fd24f11fd25b0e01fbc0e210e131310e07b80e010e17b10e53007e207e0031,0x730e510e07fd2631722b13223323302012e413223402003221e3221e1001b10e73001c481c4110010fd2660e131130e91fbc010011663e10101bf1bf1fd25011,0xfd25c0e11bf313b7001e001011313100b7b7b51e1b711b71fd2673e1b1101011fd25dfd2681e43737e00100307b7fd269770e077b17307e200171700377c3c71,0xe0737737177]) c l6 n6
  have l7_8:=lSF2 r_d_7_8 944 r_x_6 (dH r_P 2081 87 [0x22f7f2282e112112e0822122122b3228fd2612b3fd01afd26888010103e1bf1bff1c181fd25e1e02e01100301e73311335e03d713510101181881e6b51b11b,0x13131e0010030202332e501103002013431001121e200faf0e030e2101b11fd25111fbb10e6101131310e6b0e008d1b0e04a8b0b0b98b00e2228e12fd26a82b0,0x20e0200288fbdfd26c02b00b0b0064b00d16ca00b00d100d1b00b0b00602b0b0220e1b00028282e2b000286862662cc0802fd26d0fd26efd26f028cc24544550,0x5050b55ca85050585e00502025b652020b65e2255205b5ca550e055f875500545b655255245445585e1c0b65b5fd081fd26a2fd084252b52b5fd08155050b522,0x202e00202252020525e12505b5ca550e052f87220052e05e22b52b5b9552e450e1f1bf1b0e320e1400fbdfd26d0e220e020e02e204b6b64220e02422022b002,0xe28b50fd26e0025522f9905c822c8c820e2f99b80e6400fd26cfd26f0e2f390e22045540e02440e52e10e32e10ef0040020ec2e10ef7040e320ef104282e20e7,0x28420e250e520e62e50e525525e10ef2040e3f600ef10425282520e75e14244c05dd55cf5cf05050b55ca2e30202025fd27025b62e2502020b655c0b6050252e,0x8cf2e2c0c0cfc0ddc0c0dd55cfcf2ef10fd2712e6b62e5fd27255c02e1fd2732e342e2c64c9c644c6c64c64c62ef014c6c6422b62e4b622c852d602c820020b8,0xe720225fd273224b60e5f0e04020e220e042b60622866466ca64464cc648644266282262082424282e28646462e06624e12b64b6b622842420b5bdca0b60b54,0xe12202020202e042e005502e1552b65522522542445502020b52b8220202252e1b60205255b9bc556d8220585cc5f882e055245e0bcb9552252255fd275fd276,0x5564bc6d85ca62286ccbc6d8cc6d855ccbc255252e00656562255255282828252e2cc55cc2fd27755fd27822552f14b6f88f144055bcb92c055440b5f14ca0b6,0xb54e1f3af14060640808844550fd2722e0c002552c055c0b65b65fd279b52b5fd08955050b5220202e45fd27a25fd27b05052e3505b5ca550e052f872200525,0xfd27c2252b52b5b9552e35fbe25e3c65e0c0522525545445585e3225c05c05e0fd27ec0fd031c0fd275c04c6c0c0fd27afbe442255c0c04e1f3bc0e00fccf1,0xbe0b60e0fd2762fd277220042e2b600b62242e04e12e142e1522c0c05e3225505b5b8550e055fd278550054550e05b6fd27922454455f52552255c0b5d952422,0xfd27fd9b552020fd280fd2814fd282552252e05e0202020b52b5fd08a55020b5220202e0fd2832fd28402025225a20b5caca0fb70b5cafb7fb7ca2202fd285fd,0x28602020202e445542002fd2872022fd2832fd284fd2882b52b5fd08c5e12e45fd289225fd281fd2882fd28a552e35b62205b5ca550e052fd28b22002e1500fd,0x28c2e3a2fd035fd08d552e15fd282252e4ca2e16b5f366fd08eb56fd08e55b5f362e502ef70fd28d55fd28e2e1fd28f2e2fd28d05252b5b90250fd28e04fbeb9,0xb552520e0220250022fd28f22002252002e05252552e2522b52b5fd08f55220b5b50086f87680044500b6022025524e38e0b644c0c0b6b60e920efa040e54554,0x65560e75e10ea4008f870e38f550e7255225520e14554855c80ef2040e3fd2900ef104554855c80e75e10e520e22e70eb40ef802e145445e185e7885b65b15b6,0x5e125252252550e552280e125520e450e1fc90e2855b10e15e10e55c8580e35e10ef00400fd1630ec45540e25b5ca550e055052285bf5e1b55b545585e185b6b,0x65e00e18ca0e64008f870e280e64224255200440044552b6b622b6bf4e1b6fd0a4f46b7e0fd281c8fd291fbeb6e1440e84008f870e220e645542e10042e000a2,0xb50b5c2b988028f870202e25220024554280e02282e3c245445505050b55ca850505055fd2925585825258b652020b15e52050025e12e15e305050b55b54550,0x5050b55b8f9450505fbf2525b6b65fd29405052e105b5b8550e055fd29555005c22e05e622522b55b5f3d55fd1665b2b252e0c22e0c8fd296b22020b5b2b2c8d,0x6220202e0c82c800242522502b5b8220e02202e0fd283fd284225fd297225b6552252e055b52b5fd0915522]) c l6 n6
  have l7_9:=lSF2 r_d_7_9 944 r_x_6 (dH r_P 2278 120 [0xc2b2c2c2225252e0c2c20b50b5c2b2c8c20c2c8fd2980c20c2f96c255200c84554c8c85e1c855b15e345445505050b55b8f9850505055fd299b65fd29a252b65,0xb60205e105b5b8550e0550522fd29b5b6fd2945e3fd29655b65e1b55b5455f6355b6a20b50b5fd01ab988028f870202e0f642e152800fd29c2e282b62e082252,0x2fd289228fd2912fbfb5b6b6f1c2b62505e14e00b5f1cca0b60b54e1f65f1c0606f1cbf8282fd28abf550bf2e0b60bf005450b655b6bf5b65fd29444fd084010,0x6afd26aa210202b5fd0810e0fd0a500d10e0640e480060e06010e210601060e8411671170e1100afbd0f1b0e040e0100f1efd26c02f990e040fd29db9bdbd0e0,0x10e4fd0a50e0640e080060e06060e260606060e8868676670e16019cc0325330b00e020e020102020e21090e0f490e0fd26d0e42e10e1311306040e1202e00e1,0xf1b06102e1b00e010d3f1efd26e02112b5020fd29e101b22e00f990e0d50e0f08010e21090e0f1e0e0fd26f0e520e131130f99040e4f990e0fd29f00d10e06bd,0xe4fd2a00e160e06010e210901060e8311371170e160e06010e4fd2a10e0d1010901060e960fd2a20e1634161b4361160e2b00e12b021221fd2a3221fd2a42e1,0x29b0220d1cd0202012e0bdfd2a5112212f891e18e01a1e0a1ba202181b0109881e00201e7211210d1119b00022101912001e0211210d1119b00989191981e7a,0xfd08422a1a202a1a102afd2a71e00201e901900a0a06b00d1600b00d100d110afd2a80106aba60e01001a118611610018116611610101fc001fd2aa01e100201,0xfd2ab10b0090e410e11910b000912e1112211981e3b0e18aab0b9880e28fd2a58e16fd2a786880e08008e0fd2acfd2ad0e22112e01e1019f49110fc0a011200,0x21e1afd2ac1ef200e211f891e1019f1e110fd2aace0ce001e0f1efd2ad1e1b91fd0a6fd2aeb9a1e1b90e21e7b90b9001e20e21101b9fd2af110d11e5808001e0,0x8e01e2a10020e02020b000690e190e02fd2b000901002d3002fd2b10e3982212e1b020988102021e12112e20d1229b0022062b02001292e109209212e1122982,0x9e2a2e51a206afd2b22110201e021221e0220290e321221fd2b3221fd2b42e1029b0220d160202011661121e292a099881e090b0091fd2b599291fd0a7192d30,0x99b0990d111611911989e5fd2b69966a1cd2021fd09961e0916610201e5211210d1119b001209191001e02112019b0110d1881161881e46fd2b711092fd09e29,0xacd11200199211290d19e0b009986119161e0969e36e01a1cd2021fd09f12116212e0661e00201e9019012062210021e3019b0110d1661612112162661e30b0b,0x8d16b0b000b00d100d180ccfd2b806068f876dc0e1800fd2a58e16fd2b28680068686e2cc0806fd2b90fd2bafd2bb068cc69012a216829cc11002112019b01,0x10d101101e30e0191a0ba0020fd2bc0191b00b00060fd2bd90010e510110102d3001fd2be0e0d10e0b001229192911002112019b0110d1909191981001e40201,0x1010e01001fd0a7002d300d10e0b00e0919190e110e11101af8420e02e110029212029026d36d321002911909f4990fd2b91d3f1e21d321d309f4920d31010e,0xf4900fd2bf0fd2c019f490e12a002b000290020e310010110f1e0e1122a162e11e10e019b0110d1d5022d311d3d311d3f1efd2ba12d30021e501901fd2c11ce,0x1fd2c21fd2c31d3f491e109f1e10fd2c4d5e00e010fd2b001f89911909901001911909f1e90fd2bb1010e0f1e00fd2c50fd2c619f1e00b90b906fd2c70d160b0,0xb00d1109fd2c801d106d1b9f1860e010019119611610019119611610101fd2bf01fd2c501e18818a1ba2121fd2c9188116881e20101e0212e01e20d1119b008f,0x2560e010010b98091196116100106fd2ca60d19fd2b611fd2b79611600fd2cb00d110101fd2c001fd2c609b0b001061e25010515e0a1e00102021e020201e721,0x1210011b5ca0220202e202022120201e021e32101b50ef61b70e5a717e20e7711700212e410021221e121e201f490e02fd0a80e32e201e1010f1b0e1220e0212,0x202e00e1100112211201001f1e0e3201e1010b80e42110e010e01bd0e010e01d10e3701e171170e07110e01d10e510010fd2cc0e11e50e01e00e21221fd2a32e,0x612212e01e12e1114cf11c0dd2212121121e2221fd2a42e53e01132e3113431c6b63323321e021121e12e11e00e22e21f8922002200110110f0e1211]) c l6 n6
  have l7_10:=lSF2 r_d_7_10 944 r_x_6 (dH r_P 1911 66 [0xa7e0b9c71e070e277170e11177170e21e30088001e1a1881e1a1fd2cf01010a1b0010681a1e00107071e10701e3711711023020020110211250035340651e355,0x65fd0a96550ef803113a11a0ef2031310e140e24b61a131e1fd2d01e1001e30202e0020322332201102e1013431001121e401064b6431301020331e12121e220,0x201e400313401e321e00105e0431301020331e00201e40031340fd2d1441e041fd2d20101041f3e14010641431301070331e00701e3711706014b63040143311,0x12e0102112013431001e5f2d1e3fd2d011331e94c041e2016f8411003321121e101343100114b6331ec21e3015d511003311f38110134310055331e44f2d016,0xf181100331e17117fd2d6441e1441331e332321e284818a1e43311afd0811e2a010a010677a107071e00701e62022020023113022003302e45b565255fd2d7fd,0x81b51e1c5010c5010677b9107071e0070113131e05501058101061e2010b511c5010c3113131e1b9f0f016f1811001b977311311f8ab9b51e1b91c5771b9110,0x15f251100181101b9fd2d911003113115515181e1b510e1afd0a50e5440e640070a8a87aa70e07a80084081fd2a801b7100341b031410e311311fd2cf11341e1,0x40013300110e01410e11001fc00e310e07117701e30e071e001e001e40e1140e01001fd2aa0e510f0e1e10e01e00e920e22031132e10eb20e22032132e10e140,0x40022002fd2da0e1bd0e0fd2db042e0b2a0400cefd2b00e3ce0fd2da33040e020040e0c70e2400b90e0b90fd2db447e00e02e30020e01fd2b10e720311301040,0xe42330e010220e02248842e10440020202020202002002e602202e10fd2dc44bd0022080e280fd2dc8010e140e120e033001fd2ab0e3203113211201040e610e,0x5311321120ef4131320e140e3202e012e00120332323202024e001102e1033044110048223e111001e10011600121240a24012002e13e1110021e000110e21fd,0x2bd0e41031131e101040e41330e210e110fd2bd0e9312e01321120e11040e4434130e311010e120e03223001fd2bc0e52031132e101040e110e31e20e11fd2be,0xe710311301040e41330e010ee434130e11321e0321120e11040e41101e022112010e01f1e0e720311301040e42330e010e01f0f01f5b0e01001fd2bf0e310e2,0x7117703113110e0733101101001fd2c00e310e21e20010fd2dd0e13113110e01331010110e016002e1a204025b5012002212e2121100332e01e121152b2fd29e,0x1b222cefd2de40b50221b22fd2c12fd2dfb2c8220211221b2221e300b2c81b222112002331e1b21e3b21e300b2c80c20101e1b2001331e8010e01fd2c40e71,0x1e1010fd0ae0e41e00e012112212010e420321f24223402040e720e03310e2f0e0110c51e40e11fd0ae0e01001fd2c50e510f0e31130e01331e4010e01fd2c6,0xe710010fd2e20e131130e013300fd2e30e010e1fd29dfd29f0e5b90e0400bdbd0e6400704fd2d1fd2d647fd2d7f8a70e07440e0fd2a01fd2c801b7100fd2e44,0x314f3e113411311fd2d211341e14001330e3110160022020023223213210031340881e30021003321fd2c92e311221121e2008fd2a10e440e1804554080fd2,0xa20e165560e08440e44081fd2af01fd2cc10088001e30e01e18001e0001e108080e21040c3fd2a20b9fd2e5010c310014411448b900811c310101001001fd2dd,0x1fd2e20441441e2b911c3001fd2cb0e910311310be1e10e013310e31fd2e310e0]) c l6 n6
  have l7_11:=lSF2 r_d_7_11 944 r_x_6 (dH r_P 1734 50 [0x52269cc212e19229e1212e0f0c2e0fd2e629292990202e1122330202322310104424e002e202e10330442e112e0012fd2e6220033100122013431002232231e3,0xe12e10e332230efa032230ef0040c7077b20440e640e5707e107b10e13437fd2e702fd2e8302afd2e90e1a22a20e0344304040e9a0e0c22120220e040e2fd2e,0xa31130e240efa0a2a232430ef2034430e5400da0e2fd2e977b20fd2ea034430ef5040eaf0e037430e97e10e137130e410e57e10e131370e77e10e337130ef004,0xed37130efc032232e10ef2032320e140ea32e032e20ef4132320e140e62e10e332230ef8032230ef0040e22e10e332230ef8032230ef0040e21c4160e531130,0xe5c411c40e410e131310e11c41c40e731130ef8031130e942303b640202e212e410104424e002202002330033033440efc03113811c30ef0040e131310ef8031,0x13a11a0ef2031310e140e212323a3afd2eb0efa034430e18fd2eb8c80ef4034340e1102e10e131130e820020e1220e152050e210ee7b911b2b97170e53131313,0x10e9811c881160e810e5313131310010a2250e131130e3a0010e1a50e155050e320321fd2ec2234212102040e720e0331210020e3fd2ed010202e1323e010202,0x21e021e021220032340ef1040ef90fd2ed3113b911b20e73131015fd2ee1100122a2001e0330134310015e01a1e13131e00efc03113811c80ef0040e131310ef,0x803213a2120ef2031310e140e22e112e04118242fd2ec2e14e12e082212e0328424e0c0420b222b24002fd2da0e02040e12e00e033040e07fd2db071007fd2ed,0xe070e240e1770c4fd2dc010e3c40840e0420c5a17c51fd2eb1b1c50e32e20344304040e52e10e020232130e520e14fd2dfafd2ef33022060688481e02a28810,0x104e302204001330033033440362330cf02313cf010030fc1012b21220d6002020ee312302040e4d600fd2f10e17b00e4fd2f20e07070e170e931737e10fc10e,0x1060e310ea60fd2f30e1311361160e2f282e132232332e33232232232332e33323e224322343343223243e043342332ea1fd2f42e0342e032323e12e11e12e0,0x12fd0b02e114dd114cf1131321e02e11c6b6313412e30202021fd2f521b62e210202011c01dd11b61bd01010b61bd1e2010212e85292e01221f2c221fd2f42e3,0x9f2c226fd2f52fd2f622fd2f7bd2e011221e22e2421332e334324b62e01221122123321e3c415141e1c3f1d114dd1141e1c0c0c4c41e181e4d612ef10fd2f82e,0xab62e51c0cfc0dd1c0dd11d6bd2e11e12e1fd2f92e352fd2fa2e0121fd2f42e3cff2c22f33fd2f82fd2fb22fd2fcbd2e011221e221122122112e41214224f242,0x2c0fd2f92e212e21121e2d6fd2fd11dd7fd2fe77cfc71e07e517147e417e0117117717fd2fd1c4151c01e1c3f1d11c0dd11b61e1c0c0c4c41e181e4cf1123002,0x100102e202e1500353402e29212e012252e39f2c226fd27025cf6559225159151b42e11126fd2ff59f2c512929212e262921e12fd30011fd301219f2c19fd302,0x21129b419f2c121212e68221214412e042fd0b02e14e113323312e443323324e084342323312b4125b42e23434b63e12e03143243e11313243143e0433421124,0xb6334123312fd30321e04b6128231e22112114cf114dd001e3]) c l6 n6
  have l7_12:=lSF2 r_d_7_12 944 r_x_6 (dH r_P 2426 8 [0x21424221e2211fd0b0112214dd114cf1e04c014331e7fd3041e32e30202021fd3002e0342e03e002020212e71e2010112214fd305114fd03d110031340221e75,0x121250101051fd301554342123e0010101e3fd30411f380101e02214fd306114f24110031340fd30744141dd1141fd3080101041f2d1471740101061fd302434,0x7173e0010101e2010117e01177117585814515c0fd30a54dd5b4115b4511514414c384e0118b4811c314fc214dd1e2fd30511fd3061c3bdbd411c31e12e9f2c2,0xeeb42e91e12e1fd30c21c0cf1c0fd30d2e1c0b41cfcf12e112e215412e35c0dd554cf52e2fb1212e012e5cff2c22cffd2715225cffd30e55822515fd30f12e11,0x12f33fd3105cff2c512828b4212b42e182821e12fd31111fd31221cff2c1f33fd3132112f33b41cff2c121212e742eeb42e71e12e1fd314214bd14fd3152e1c0,0xb414bd12e2fd31621e0fd0b2fd2721282181e32112114cf11c0dd1e5fd3171e12ef10fd3112ec42e7f242e91e24fd03d14fd318c0fd31914fd03d12e012e332e,0x2112212e01e521f2441412e71e22114cf11c0dd2e012e312e2112e01221121121121212512122fd31a2e01e24f241c0fd31b2e24fd1db21fd22e2fd30c125fd3,0x1224f242c0fd273124244212fd314c02421fd3171e0fd30414f2414fd31cc0fd31d14f2417c0fd31e4dd7477dd4cfcf4dd11ddfd31f71dd17dd7e24717fd30d1,0x7fd30efd3137e1174744717fd3157e11e17fd31811fd31c771172e51e12212141c0212212e01121e021221158581c0515c0fd3205c0dd5b4115b451151c0c01c,0xc38c08b6118b4811c31c0fc21c0dd1e2fd31911fd31d1cfe0c011c31e12eaf2c2ec42e91e12e1f24214cf14dd2e1c0b414cf12e2112e0110220332121f24023,0x432002e1331e374f3e0770337171dd7e34c71e0733711c41c63311b411314fc311341e1c6c6c443313431e041e32ef41c641441e222b62e01c64c6412e5b62e2,0x3321fd0b02121212234324b62e13323231211221e6c41c63314fc311dd1e3c6c6c4433134341e141e1211221e022112e13321f2421223432c6b62e33323231e4,0x4fd32647fd32777114c717e23371dd717e33373731e07e017fd3262eb11212e21121131311331c6b631341c6c4c6c4311313313c6b7c634c611c431131331344,0x3c411c43e2434344331431433433414314331342ef00113232e21123131313113323311c6b6313412e131232331212b723434b632131332fd328212433233434,0x32e0343343143143e043344b633412e9422332423232e3322323322323223223233223323e243343e04334c6c4c6c43c6b7c63431131331c611c434433113133,0x1c411c43443343433143443e2143141431432e132232e433223232232232e233223323242f4e32e03e2433432242323223343342e531132233113431c6b62e73,0x132112e03321123312fd32912122fd32a3141432e01343c6b62e1312323312343c6b632131332c63323e243343e043343c6b73473734343e043443143747e131,0x7373317e137131337e233433431437474314377b5c71e070107e00707e10707170103137e0551501051c460101e2010b51010c33131e02eab42ef801e12e1b32,0x1b5bd1f95fd32b2e1c3b41b5bd12e17c5c507707e01371fd32b77347e1b5c71e07e111705101c41101c3fd32c1100311b411341155c41e2b511c411211221102,0xe420420221fd2f9221b60e320e0120e1f0e0110213e02234220022001121e002201129252e01221b4221f262e39bc226d8cd2bdfd32d2e011221e2012628fd3,0x34400cd2fd32e40330e31131134114b61e9221e10011f381e500fd32e14b611ce1330e0110f0e110e310311b411341e101040e510e0330e210e310311b41134,0x1e101040e710e03310e4fd32f01010e210e1bd0e33113410110e14313b90fd32f0010110e01fd3301e10e510311b4113401040e710e03310e2fd330011031413,0x13341e00010e510e214314131334001141fd33141e04fc11003113110033101e40010e210100f0e0e111fd3041e00e2434130107c50e07f8b0e010e37e20371f,0xd318773400707e00e03370f0e77010e31e20010fd3320e1311fd30511340010e01e00e0331010110e01070e010e37e20e033700170f0e2b2212e5002e1003312,0x21e2c7f0e17b17e1171100f0e7e0110107007e1b17e10e070717e3117b25b2012b2255fd329b5001fd33320240fd334221212e01e120020212e1002e2020331e,0x2b2fd335112e2fd2e8fd31afd32ac2c8201b2fd3361212b212e11e0b21e300b21b2c820b20331e2b2fd3371e57010e4101e0fd31b1e0b6010fd0b50e710e01e0,237964801]) c l6 n6
  have l7_13:=lSF2 r_d_7_13 944 r_x_6 (dH r_P 1991 18 [0x10f0f1e37001f5b0e210e310311fd31c11340e310e2331010f0ef0ff0e71d017b10fd3341017fd3357fd336fd3371e1f0ef0efd33a00fd33b0f0e0070f0e0f0e,0x104fd33c0770e171fd2fd71fd3260070070104e071741e4010e410010fd33d0e1311fd30611340e310e0330e1f0e10010e1770e171771fd2fe771fd3277e3a00,0x71100707017117717fd33a070fd2f10e270b00e37077fd307fd31e774b77e10e370e040e2470e0470fd3310e07fd33b0fd2f210e0314f2d113411311fd308113,0x41e100fd33e410403340bd010e01101e1fd33c0202e3020221001232e132124322100313401121e022112e0ba2121b42e3b322002e10033121121e20c410e01e,0x2f1d1e0fc30e01e100c4c410c4011001e2cf0c40c40e21040c3fd2f30fd33ffd340010c3100144114400c3c4c311c310101001001fd33201fd33d0441f1d44cf,0x1e2c311c30e3804c45fd30a5c44b70c40fd2f30e165560e040080e0440e440e310311fc2113410db1e10e310e03310e210e02233223e12e06b620202e1100130,0x30330242e1466462161846b621122fd341c91b21c9224c9c9f083e344c94b6c90101001300303304e11a0fd34221a020ef6040efa03443b9fd342b9b20e7343,0x43443131313131431434334313131313143143e04334c6b7c6b7c611b7c6343c6b6f0911fd053c633c6c633134434b73443434343e0431434413131313e04334,0x143143b9b7c9b93113c911b73113b911fd05e313184c6c61e14e08fd0b841fd0b914e03344334e0a442e0fd3434b6221242f4b3e14422774c77747174e07fd0b,0xa473e1741c328211f05f09fd3441a83f05afd342117f05b91b1c382e342332e333232232332e3323223e2243223e1223243e0433423321e1331e3221e34c01e1,0x2e23342fd3452a342323434b6443324a2a23224324332443443e0433433433434f152324334343343603653e0b9520606c9fd24ac9b24b6a22120023113e1040,0x422033011b2fd344ceb24343443434e13341134b611fd0528e1481e14841b314112288334e13484b25fd346fd34103b2533c93fd347132fd34833c9fd3491fd,0x34ac9b2fd349c933ceb2fd34bb2b24344344343b24b60b20fd34c4b6ce221100231130330114e1c9b2c9fd34dc9f66c9ce4334344343434b6ceb2fd34bb24433,0x4234434334e03344344343343e34334343343b2b3fd34e123fd34fafd35033c9fd34b1cefd351fd346fd34a1414b3fd34efd351fd0524334b6fd352fd3534b61,0xe14fd35411223344b641e1221e1015f2b110033110e011f3822013431005532231e422521225522023010020210200323402e0112e0d6fd355550707067fd356,0x67fd357776c76b767e00730100707107e4117e1fd3551105301001500556bc001105115651156fd358551e1fd359665651e02331e12e112112e21e02e01e1212,0x1e020112e21e0221e071717077ac77717e1171016040031001102120211210031340144b643131e64fd35a11b740018331e04bd1e1fd35a1e041100114106014,0xb60203e0200202202112013431001e50202e00202e012e0011001c3bd11002e11e0c3bd1121e021420bd64b62e0121292e1060202e0020552fd35bbd601102e1,0x63436006bdfd35cb64141e106010707e01177011071171e10202e4020322332e3011001343100212e11e52e1110fd35b014b602032233220110013431001e3f,0xd35d441bd41e1406010703773377011071171e10601fd35e40403413311014fd0bc110e01101e24fd3601e3410202e1323e01020221e021e021220032340110e,0xf803213b22120ef2031310e140e240221221e00202e1323e010201e0211200323407747f8c4c7110707047fd3617707077373e0717e31e00701711c340106431,0x3e01ec0104141f8d11]) c l6 n6
  have l7_14:=lSF2 r_d_7_14 944 r_x_6 (dH r_P 2194 53 [0x202e0330203202021e00101e02e103300202e732e002021e031311211210e02210031340fd362c8c22212110202022fd3632e310201e021120032340512e111,0x22110105e0fd3431c22132010113131e10031340771e240105e0b61e04110101e40011b5fd364014da771e1fd365441e00101041fd366010fd355774313e0101,0x1e95501054313e01e20104141f5c11221e0221220202212e11e00201e02424747747740707077fd357c77440707067fd356747e1fd35d0707fd365bc7e2b741,0x4010b74313e0114141f061e00101e57e417e147c71147017717117e7fd368fd3697fd36afd356747171747e1f0b74717474471747e114040744114071171e17f,0xd36111fd36677117e0b5c71e0707070fd0c27fd36b0707e11107017e0071007707737100737137e1b5c71e07e31175e040505055fd35885e045b7544fd35e050,0xc35e40505065bc5e141010fd3594fd36c4313e01e3fd36001010141e24bd1e24fd0bc01001e2410510143610010c31031131155151c31e1b511c3110202e2020,0x2e20110200212001343100112212b31e129219cc10200130525bc62621fd0c3f880021154b62bc6511565616515115e06fd0a5556d8511550061001011005645,0x5005115f69665e0fd36dc0fd0c4fd2754c02120fcc6afd2764b6fd36e611bc0fd36fb9fd37041519219cc1912921e5fd3711e021e02f0c1e0fd3722119bc119d,0x811295115fd0c3fd37312a21a11f4b1e3b42112112119bc116d81e5fd3741e15151225522a1a2121e9221e3619156561651511556bc56d851151cca1a1186aa6,0x61161e2afd37516d81fd37611fd37716d81abc1e261160fd20196afd1f85a1ab95b9bc550585cc5fd3735e3a5f69b95585e0855fd378fd379511fd37a1c0191e,0x3221e3fd0c4fd3781e12201921121e122119f4d116fd37611afd3791221ef6050191e0fd3711e0fd3741e19f2b11ccfd3775511f4b1e6b9fd37b119d81bc0191,0xe7fd37cb9a1e1b911b91e2015cd110100311011021120134310051e2551e365fd0a5654f6965e265656565e6006500605505e165212e69212129229f4d226fd2,0x7720032e11001022006343600252e1fcc66fcc151515152255115d55f0819515115e09f2b55ccfd27850031001021005343500f2bfd37d55966fd37e96d86066,0xfd37f06066bc6b76611b96fd025619919119611640031001071071176fd37d1156561951556fd380559d855bc1515511550031001056bd550050151bc05115fd,0x381665651512291121e02112119bc116d851e2551e3005151e296a9cd2929cd5e19e221992f0c191fd38229e0bc9e0d89911522a592115251fd383152f0c559b,0xc559d8001551e05595995519122a1e2b4211fd22a2112119bc116d81151e0661e7215212e05561a1cd2121fd09f1e7221e361912212261e1221e39bc116d8112,0x1215255161e36bcbc6b9686ccfd3846d8cc6d855ccbc655656dc50656565e58cc8fd32d85586556cc55cc6fd38555fd38665e1215225e02e411221e121221e02,0x2629226519cc12a2191e12112119bc119d81e721919221e2211fd0c5112f0c19d8119bc1919cc91eaa22926f0c6f0c21991221969f4d96fd3852e11292921262,0x921f0cf2b21f0c21f0c29f4d26f0c1e29f4d19fd3879fd38819f4d15115e0a2121212e01e7f2b91911515122a221e59bc116d85115e0f0c11f0c12f0c1121e5c,0xc19115151fd3891ce1f0cf4d1e29f2b1ccfd38a5d5591951511559f2b5ccfd38619919119cc99cc1e29f2b19fd38b9fd38c19f2b196fd38d9d869b99b99bcbc9,0xd8119fd38e91d816d8b96fd02591991911961161991911961161e2fd38711fd38b1e25659195156fd38f59d85bc11b45511519919b9899119611619fd39019d8,0x1e2fd38811fd38c19bcbc91161e10f1401f1411f14e010a01a1e1012e010211201b5ca11001e5fd3911e1220202e6112110101e02e2112101b50efb0a1180e1a,0x11a0ef20ca01e10e11e0c01c61e3221e4c0e01e22f4d12e210012201af1b110022fd3922e112e112e11e751221e25f2b1c9110e011fd3912201b5b8110055122,0x1e401b9fd39311001bcd81b910017e0117bcb9a1e1b91bc1771e2]) c l6 n6
  have l7_15:=lSF2 r_d_7_15 944 r_x_6 (dH r_P 1885 87 [0x1e7015fd37111003311f3811013431005531431e821e1015fd3721100331001e0013431005531431e4a10110010e4b211b20220e33131010e51b21b20fd39403,0x1130040ef7031130ef0040e21b21b20e331130040ef7031130ef00400601fd395b610a01a11b61e0011b411001abc11001e6afd3961e3fd397116f140024f146,0xa254b91e221e35fd374115fd3911441101e14f3811b6fd3975511f4b1e6ba40fd316f146fd3984b66f141e366a6060601010556fd399f1460220211206343600,0x6f141121e34c034141e7fd39a11fd39bb64141e1060110b901b91e1011dd1101e9fd39d114c034141e3fd2d01eb0601e04b630401433211211012e0100134310,0x11f381e95533a1e0221e7f381e021e30fd3990114514b6304014413311011f24210013431001e3fd39a114f38114fd39e1e0a212121e55115e011f3411f341e,0x221e021e5b614115151fd39f1ce11b111211fd3a011fd3a114f381b6fd3a25f475ce1fd39851511554f385fd033fd27914ce1441144b644b611fd31711fd39a,0x14f381b6fd39d4fd3a314f381fd3a4441fd0c641e1406013040143311011dd71071171e5fd39e0601fd3a6441304014314311014f1d110e011b41101e24fd3a8,0x1e7fd3a3415501051aa1a1161e40101e6a010a1e02e210013223022003302e45b56525e01e0551181431ef60fd0c7fd27af091431e5061fd3a90101afd27b123,0x2a1e031e1321001e00013431001e3b31e3fd3aafd089b51e1fd089010fd0890106b9147371e2010113731e05e0101051c48141361e4010b511c3010c3113131e,0x6011f34f34fd27c10a01a1f3411012e0101001e00013431001e5b31e6f091eaf05fd0c8fbe1f091e101b9fd3ab110e016f1811001b910017711fd3acb9b51e,0x1b91f051b91e1055fd0a555005a500fd39555056455005e2a55a55c044a55c0bc5511fd3ad1e0c61e041e0c01e3c0c01e101f69fd375110033110e011fd3961e,0x10e014bc1e14f6931431e041e141016fd3761100141e2001e14411ab611a1ef50015fd377110014110e011fd3971e0445511b61e6331e422121e141e04c01221,0xe2fd3ae1e44fd3af1e5fd0c51e1331e2211f241151e0551221e54fd3b01e1331e2711dd11c0441e1441e0411771e2fd3af1e3fd35a11331e041151141e2411c0,0x414fd3b11e4fd36dfd37a1e041e2c0fd3ad2e111fd0c9fd27e1e4441e34fd3b211431e34c01e5331e441e34c01e7331e3221e54c01e44fd3b311fd3b211331e1,0x41c0441fd3b11441141e7331e32211fd0c51e34c01e7fd3ae1e5331e1fd39a11221e14c041e34fd3b41e1331e3771e1c04411411014fd3b5110e016fd3871100,0x337117100177fd3b6441f5c41e237731e3fd3af11016fd3881100331e200114da1e1c344131431e7410105e03e00101e00101e10202112112033005101223200,0x2322312010020134310055b21e9b21e305101223110e0122321301343100551e351b21e2015d511001ce210e011b11101343100551e1b3b2fd3b7fd3892fd34f,0xb2fd39fb2c8221e151fd3b71e741e1fd3a01211b31e1551221ee331e1fd3a11e155221ec4015fd38a110014110e011fd3a21101b5fd3b811005511b61e94f8d1,0xe1014fd3b9110e01fd37dfd38b110033110e011fd39e11fd3ba441e04131431e9015fd38c110033110e011fd3a314fd0ae115e0131431e14114011fd36efd37b,0x11b7fd3931441e7fd370b91e3b91e2b9fd3bbfd37fb9fd3bcb7b9b944140401401144b911f34b9f67b7b914414114b711f341441441144b911f3411fd3b011fd,0x3b41fd3b511fd3b91e20fd36f6fd37e6bc0e0fd3706fd37f6b70044fd2d600fd3a47e0fd3aafd3ac744b9b94e3c04fd3bdc044774c0c0fd3b6fd3ba01b7fd38e,0x110b73314f0b1001e4b7431431141e2055fd380550054500fd3a655056bd55005e6455855c044c355c0bc55]) c l6 n6
  have l7_16:=lSF2 r_d_7_16 944 r_x_6 (dH r_P 2021 71 [0x1fd381fd390110033110e011fd3a81e10e014f1d1e141414fd3be31431e1fd3b1141e24412b212e04c93322332202202001300303304e102202e20023113e00,0x400203302e112e34e0334433b2fd3bf2e1334b20b2fd3c00122c21002311303304b6114f4b4e1b253b2353c93fd3c11323c9fd3bf1fd362fd3c2223c92155114,0xe0b5363648848811448e14e4f283e026352b560201526b5fd3c310202e15e12202201002321303302e1b5fd3c455070667fd3c5776c76fd3c667e00770100737,0x1307707e4fd3c4fd3c772e1123352e35fd3c8225fd3c3fd3c95b5fd3c7225e1110560100105603113011065e01165fd3ca6656556552212e0012e2121fd3cb2e,0x71e37177177177077b5c7117b97e1171811b91e20551581e2b5110a226b5d9016042231001022021130330afd27f1e550105581e061e10101e13131e20330010,0x5e0a212a1e10101e13131e2033051e15e0118181fd3cc1ee22121e1413110105e00102021a1e020201e13131e5001e000330061fd3cd0101afd2800202a12020,0x1e132231001e000134310011fd3ce1e7fd3ce1e2fd3c3fd0cafd281b21f091fd3cf1e74131e431e3221e1b31e1fd0cbfd2821e45e081a181e0221e331431e9a1,0x12020221e10fd3d01fd3d101012fd20421c5fd283020212a2e03113013431001e3b5c511fcafd3d211251212b32ab31102e01e2b5c51b5b32e2fd3d3fd3d42fd,0x3d5121252b5c52b5fd28412a2a212a2b521e2b5c51afd3d6fcafd3d71b5c511b1b11e0b9771e101010fd3d8fd08ab51e0010fd08a010fd3c477b11e0fd3d2010,0x131311311221e1015fd3d9110012231001220134310055221e681e0fd08afd3da1e301010550105b11e2fd3d70101b51010fd08a3131a2e511221e021a226afd,0x3db121221e022fd3cb62fc82e01afd285a202fd3dcca6fd3d321afb72e26212121262e36d3226fd286060202e20202fd3d0ca63113200262006343600fd3dd26,0xca12a2e0afd3dea12e101e22d31e0fd3df211fc8d3116fd3e01e1fd3d411a1afd3e11e22a2afd3e2262fd3e3a2122d322fd3cb262fc8216221e12d311fd3d121,0xfc8d316fd3e4fd3e51162d311fd3e6266d366fd3e721fd3e812d36fd3e91fc8d31212121d32e10202e41e1200212001b5ca11002212fd3d51e021e2a2202e01e,0x1fd3dc1fd3df11afd2872e31e3afb7a141e2a061fd3e001010707e0a1771e2001e001e1fd3d611fd3eafb7bd1bda1e1c5061fd3e40101770707e0c5177311310,0x1e001e3fd3d211fd3dd1fd3e811c5fd2882e1a1fd3eb112231134114131e5221e1061fd3e90101fd3ecfb70b101c41c51e001c3fd3ed110031131001e001e3f,0xd3d7a11c5117d977fd20677fd2420707077fd3c5c77fd3eefd24107067e4fd3d8fd3ea070fd3ef7477fd3f077fd3f1fd241010fd3c6bf1e0bf1e0d911bf313fd,0x3f21e2010113131e0fd3effd08cb51e1fd08c11fd08c1fd3f31fd3c7b11b91fd3f41e53131771141301fd08dfd3f5110e016fd3f61100177310017e0113fd3f0,0xfd08da1e1fd08d771e3282a2fd20e21212522b322fd3c82b5f202b5fd2891baa1a122abab3ab5b5a11fd3cc11fd3cf1fd3eb22b311b5f201b9fd3f41221b9fd3,0xf71b5f201b52b521fd3c9bffd28a1abf1e12e01e0431e833115e0115188181fd3f71e7b51b11b13131e2413215225e02e411221e121221e02262a2212e262121,0x252e36fd0cd226fd28b2e03100102202e030534350025fd03565e022616512215211256fd0cd56fd3f812a2a212e262a21e12f0c11fd3d921afd0cd16fd3f621,0x126b41ab4121210601f34fd28c324211012e0103112013431001e75e0d9050585e065fd212fd3f9c45fd3ec0505e5050655fd2111fd212fd3fa010fd3cab11e0,0xb11e1d91e00101e13131b11fd3fb01011012d32202002e03113022001343100212e012e01e262fd28d3253b56260201526b5fd28e3152102022552e1fd213225,0x2e0b5fd28f2002100232130330b5fd3fc557767fd08e07066c76fd3fd67e267767e00071007371307707fd3fc115665e16fd08e5511500610010650534151b43,0x110fd3fe665652eab42eeb42eb1e12e1fd3ff21c3da1dafd4002e1b42c3b41c3da12e1]) c l6 n6
  have l7_17:=lSF2 r_d_7_17 944 r_x_6 (dH r_P 1657 6 [0x2e2122102022110202e50202e21321fd3ff2234023432001e3b5f0f11f0ffd401112e6b32202e01e2b5f0f1b5b32ef81f0ffd4021b5f0f177c57c5f0fc71e070,0x707e10707e21371fd40077347007e00117717fd4010601c4c41c41080181c41101c3fd4031100311b411341001e001e3fd402f0f10202e532e3011032e001343,0x1001121e22e31223110202e5310201e02112003234077c3c71107070fd0ce7fd404170707e537710707117e037e06012121b5b91005161001311311033051551,0x181e40220052e25225212e012e355b5fd40555170e0710fd08f100fd3fc101b1170e071fd40131131b1b1fd4051177177fd406fd08fb51e077110e01105101b1,0x110011fd4020fd08f103113511c41e35511b510770076077f8a00747fd3ac7e1b977fb977fd24477c77fd407fd243fd4087e3fd4060fd3fd101bf3fd40913100,0x1311311fd40afd2431bf11bf1e0b91e2055056500c45e106505e2b95e185fd219fd40bc45e00fd3fe101b110013113100fd40c11fd2181fd219fd40d1b111b11,0xe1b91e1b116060e130300a262602626e10e340e46040e24011212401062112b5001601b21240f560e13030e0fd32ec92f0820e250e44040e24303f052bf1bf21,0x24b633c770303440606113e110104e10110611622122b24b60202e0123e110204402100330447e044c70704e170707173e11070447407107e10606c44113e110,0x104e10440011061164411331e34e4c0114e11bf221bfaf0503300660331001011061164b9334e111334e1331144114e0c0114e90660332aa2100102200330aa4,0xb61133a4a44a4e31212844b912112a121b2a4fd40e44b60d5f080331400ce1f38021003304b614ce1334e30440066033100107107117b74e611334e106603310,0x1044008114006116844c01138434e6b61e13303031bf01061bfb911f051e2010330101330e143430e113130e140ef50b211b20ef30340434300331313043340,0x8080103010500400b63113811c3033031310433400330325303052b5032830b32b2c83f262310ab91e0b24b6181b21e1fd40f3131e0001e131e0b25b23b2533,0xb502b3b2132fd410301b2c83fd411b23011c2c8b21b21131311331e14b61fd40e41e2fd4121101101e132a30132a1f09ab9382328d6f5d0b70b704b70340103,0xe210c3344331134004c311c30e0344313130033131440140ef10311321120e53113811b20e640efa03113811b20ef2031310e140ea32e032e20ef6132320e14,0xeff032232e10ef203223220e140e612280e131130eb811b20e33131010e51b2180e331130efa031130ef0040efb03411b430e1811b20ef404031b43410ef203,0x11361160e53113811b20e640ef803113811b20ef2031310e140ec381b414361160eb434181b43811b20e784040e531b4134b21180ef6131b43410e140efd0311,0x361160ef2031f0d3410e140e61b2180e131130e9811b20e33131010e51b2180e331130ef8031130ef0040ef9031130e161160ef204031310e160e4311361160e,3542616]) c l6 n6
  have l7_18:=lSF2 r_d_7_18 944 r_x_6 (dH r_P 1654 68 [0x60e4361b4163461160e160e220e0fd4130e48101fd414180e131130e53010e2610e111010ef0040e5fd4130ee455465560e75e10e5f0d0ec1f0df0d10e131130,0xe2f0d031f0d1340040ee40e21b2181031130e01040e7b211b201f0d0e23131010e51b21b20f0d031130040ef7031130ef0040ef1040ef80311361160e731310e,0xfc0311361160ef0040e131310e7381b4143a11a0ed432181321120e240e384040ed311321120e53113a11a0e5a4041b1221b21a811b1811b21b1181b2180ef00,0x31130e531130e440ed31130e161160e131130e1811b20e240e5a0e22aa20e131130e11aa10e131130e1a0a440e142b22a1b21a402112b211b2a1b22b21b21b2a,0x40ee31130e531130e440ea40eeb90311371170e1b90fd32f3113b911b20ef40311361160e53113811c30e240ef803113a11a0ef2031b43410e140e61b21a0e1,0x31130e9811b20e33131010e51b2180e331130ef8031130ef0040ef9031130e1811b20ef204031310e4a0a0e090e1fd2900e33113a11a0e680105e0a1e0a1e101,0x1e13131e20330e4f8e0ee1aa10e131130e2f8e031f8e1340040ee40e21b21a1031130e01040e7b211b201f8e0e23131010e51b21b20f8e031130040ef703113,0xef0040ef1040ef90fd32f3113b911b20e731310efc03113811c30ef0040e13131281212281b11184811b2181b11b2180e9381b41430ed43418130e140e140e7,0x381b41430e161160e7434181b430e1811b20e44842b212122b22040e8321f242230ed23422130e140e140ea40e9371dd7737e10e573477137e10ed381b414361,0x160eb434181b43811c30e44840e532e032e20ef413223220e140e228120e531130e314b21180e510e43131010e1181b20e731130e931b41340ef3040eb40e631,0xb41340e1b21180ef614031b43410e52e10e132e0320e320ef002032e0320020ee402e10e12031130e01040e12e30e5100220e23132010e12b2120e2203113004,0xe831fd3142340ef3040eb40ef1040eb31fd3157347e10ef4031370e931b4134c31180ef4140e131b43410e1fd4150fd4161fd41710e33411fd41830e140ef50,0x3411fd3ae30ef2040eab10e440e5b10e3b10ea1b1b113411fd3af30e331b11340b1004051b21e2f4e331e151e05511fd4191e2fd41a1e3b1121e1331fd41b11f,0xd41a11b11151b21e2f4e1151e0551e50ef4034430e7b211b20e24031340ecfd0d1441e141141fd41c41e1b141e1b1fd41d1e2b11e471711b117330e5177b90e2,0x1031130e410e61b111b101b10e131310e71b21b20e3b1031130ef0040eefd33031130e18e71e18e01438118e01fd3cc18f098fd052fd419fd0d2fd41d8e11e0b,0x24b6181e0b21e1fd40f11331e5fd41a1e30e11c3180e531130e5811b10e410e131310e11c3180e731130ef8031130e940ef80311361160ef2031b13410e140ef,0xd0311361160ef2031310e140efd03113a11a0ef2031310e140ea32232e10ef4132320e140e61b2180e131130e9811b10e4131310e51b2180e331130ef8031130,0xef004001010e152260e131130e8650e155050010e058005501005b2580e131130e45]) c l6 n6
  have l7_19:=lSF2 r_d_7_19 944 r_x_6 (dH r_P 1824 13 [0x1818e022880b20fd41eb2c81e000131130330b2b2c3b288b281818b2a0808e01e000131130330b2b288585a1331311351155343b5b613313113a11a433433433,0x4143143e043343131343343b5331336225100130030110033033115565b565e111651e35e02261001011003100534350065b565511fd40f1f0911331e6b24b64,0x11b21e24bf0610177b91e133fd41f4b51e141f05411f051e1f5e113303040e1545450e13040e15e10e030050e730344031013131341f5e30e2fd4200400404e0,0xf5e0430340f9f0f720f5ef5e0f5e101031f5ef5e1311331f5e13413232b3b2c80b32b21323b2c82313c2c8131351b21e0331e041e000101151e0551001e20304,0xe23040e1fd2d677440e074fd41f70e0fd1b00040e030e530fd33140e1fd051fd4200e03040e1545450e13040e15e10e23005450e730ea4313110e11341e031e,0x10e11040e31010e01fd0d40e010e943130e11341e031e10e0100112112212010ea23230e123422130e12040e110e57b00e010e973730e173477137e1010eb431,0x30e510bc01341e031e10e41e0001fd4220eb31131e101040e333110e2101001fd4230e310e62112322301040e311330e11e00010e01bd0e010e11fd4240e9311,0x31e100330e010101010e01001fd422001fd42300fd4240e0fd0d50e0919190e110e11101001f840e310e221120e1322301040e1110033101e00e11e021e1010e,0x1d50ec10321301040e41330e010e11bd0e410e11f180e93713711700330e11f250ec10bd0e131131e100330e210e210e21b10e5b211b2b911b20e5313131310,0xee400fd0d6b10ef203113b211b20e731310ecd9fd0d70040e7d90e81d9d9131130e74031d91340e940efa03411fd3b130e1b211b20e331fd4253410ed40efa03,0x4430e1b211b20e2431340e341b7441fd4251441fd42641141e3d91e0b21b2fd4271e23311b1b21b21e0331e74b641fd4281e0fd4291e30e31b21b2101341e0fd,0x418301040e510fd42a0ce2210e01021341e030e11040e11410e010e013311fd4121fd42b11fd4291e1fd418b21b21e64b641e47117b111b7441141141fd42c1b,0x21b2fd42d1e233020121b32b9a01313118fd42efd0d8010221b32f5dd61351141e2b51e1b111b741b71c8fd42e114fd4251e341331e3fd0d91e2b24b61f091b2,0x1e533112b23b6412411b211fd42ffd0da1e188fd0dbfd04efd427fd0d8fa0f09fd261fd04efd0dafd2911e0f09f091fd430f09143f0911f091fd3cf1f09fd04e,0xfd428fd0dafd42d2b23f091e021e4b24b61f091b21e1331e3fd4291e5b11e2b7b7b61c8fd42f1e6410e5f7300d20eb40e3d20eb47e10e147fd3b670d207d2d27,0x4d20e1fd42000fa10f7404fd4310340bfbf0bf10e210334431bfbf11001311334bf3413040b100340e01bf431bf1343004340e5f2e0e940e06c4c460e14c3c34,0xe2f2e06c3f2e64f2e00f2e0ee40e4b10ef101b1b110e131130e2b1031b11340b10cb040e540e11b122b2b22040ec31130e3330e040e640ec70311371170e073,0x3110ef20311361160033110e242b1122b22040e831230e7330e040e640e931737e10e133770ed311361160e333110e240160e110e1fd4320057760e151150e55,0x40e1650e155050e1fd4320540e050e0560e150057760e15e10e465005500fd4330e16b10e4fd4340e0160e1100b97760e131130e46fd40500fd435611fd18d5,0x1100552212335e3fd43655b2fd4375b5fd435225e10160e310056560e250fd4380e1534151b430e4650e2500550707e217e3b510074717e00700707b507b2c77,0xb37b2fd439b27]) c l6 n6
  have l7_20:=lSF2 r_d_7_20 944 r_x_6 (dH r_P 2568 64 [0x7e0b2070b1b2c7b2fd43ab270707e017e21007371377070077b2fd43b72e312e012332b322b2b2fd43cb3dafd43b22fd43ddab3da0606c4c41e1c41c4110010c,0x3c303113c460c4006b2b2c4c8b2f28c8c4fd43dc40606b3b2fd43eb911700141147b90e0b970b5b5011b911b9b5b5b2b2ab9b9fd43fb9b9620202c26c820022f,0xd440b90b90b9e0aab9fd441b9b90606fd262b2117700b91b131137b90e0b971771b911b9b2b206068e11e00010b980381b41834680e086118118b2b9c8c8aa01,0x1051fd44215e0b61b97171b11e007011b11eab5fd443170100710011b5b801415131b218113113e0113f0d316fd4423115e0b211b211f0d331e03131e0b2331,0x2423b2aab93112b2b2a116225200201103002500353405656133131135115e03f0d356fd29265f0d65565651331311331156fd44433f0d513313113611663363,0xe11f0d31f373e0f0d33fd44531313b433f0d36331fd446441e041fd4470101041b1140101061fd4451b14141b97171b11e007011b11e131313301007050fd432,0xe1577fd43e705e10e05040e2fd1b30e050e3d255d207d20e25e1050e13b51b83141550e1313b505101fd4391fd43f11311fd44311340e0105bf11bf0011bf00,0x131310b20fd4330e2b10b10e1f8a77fd440704fd446fd41f40e2fa90e040e440e27d2fd3d8fd406d207d20e04fd4484d20fd434101fd43a1fd441314b1113411,0x311fd447113400fd4494010bf41bf11bf0e131340011bf001313114b1fd4351fd43b1e03113e001010fd4484b51e00101041fd44a010fd44b41fd44c11fd44d1,0xe1fd44e0101e0301011225511f082251001012050035340f5751e155b5fd44b55fd436b33b2ce1b34b21212b322b3e10d50f08fa2cef20fbf1e0001312303301,0xe1fd419fd428f20fd44cfd44ff203b21212e0d6b302202e0001312303302e11221d6fd44dfd450d6fd4371fd43c1331010113113110fd4510114514b612ce214,0x41e0011b1210013431001e0fd41a1e0fd42911b5bf114fd44e1e05151b31b311011211b311b31b5bf1b5b35fa35faa1fd4525151155b5bf5b5fd2941fd453fd4,0x5414114bfb5b5bf11bf11fd4291b5bf1bffd4554fd4561b5bf151fd43d1e23113e0010105e01010514fd44f11fd4501e3fd4560101b5141b11105101b21b21e3,0xe2550105b111b10011b1001e4001b10fd1920fd1b60e21050b2fd4380fd457fd45801fd26505b110014114fd459b2b2fd45ab11fd3da1b1b110101001001b10,0x1cb04414411411410e01cbb10e15c458505e1050fd4380e450e3f2e55f2e0e05f2e0e15e20e51b21b210311310d90e710b111b110e11b10e01031310e2550022,0x5c2225e111fd19351155221255b5fd45b55c2b20b20c2fd194c2c2b2c2c2020c205252c22c2b2552b255b2b2c2b2c8c211f6e5110505e0b251153530500355fd,0x3465fd45c5b25b22b2b25e3005e0fd45d5fd4375e111fd19851155f3c511335e0b2b5fd45e550010e05b2505e0001fd1990e2fd45f005b25b20e1511505040e4,0x51020552255055d51505c2150e02e03113053435005d55e1cefd333b5fd4605520201202252e05e102202e00013123023432002e1fd2de2b5fd4615510301e30,0x510122ce1001e00134310015e01e2b5fd4621150b80050e05b2505500fd45f0540e0505fd19a0e05b25b20e15e1b20fd0920010e0fd45bb260b2fd45e00fd463,0xe1b2b10e4fd46401f4c0e0fd460b2fd461b20e131130fd3340010e05c85050fd465005501fd19c0e25c85c80e250fd4660e1534151fd46230e05b3212b32202,0x20c22e0fd467b3d6b3220202fd21a22fd2462e11221100232130330d6fd468fd469d6020c21122c2b30c20c2e2112001311303301e1c2fd46afd46bc21e1010,0x3113153031051f3755fd3481ce2121e00201e40031340b2c22e3c2b300b2c2c2fd247c2c21121e2c2fd46cfd46dc215fd4671e0331e13e10100155fd34a1fd46,0xe1e121e50010fd46f101fd4681fd46a10fd263311310d201001fd46c10110e210e030100101fd4691fd46b10fbc010fd4700e1311301001fd46d1010fd471001,0x10e230e01151510202255115d55f081fd21b515115e0b5fd0de55b5fd295500c21002311305343500b5fd4725515151b31b31d3d31e2b5b31b5b35d55f081fd2,0x1b5151155b5fd0de5b5fd4731fd2e7ce1ce11fd3c2f62b5b5f621e2b5fd0de1f62fd474f62fd4751b5fd0de1c2c2221212e0c2b20c20c2e01120013113033011,0xc2b2c8c251fd4761e423110105e0ce1ce2131e00201e40031340b32b22b32fd47722fd476b3d6b32e51212d6fd478fd479d61e0f3dfd47a01fd472fd47411001,0xb211fd40131131f3dc5fd45b11fd4781e1fd47bf3db51e0fd2e91e0015fd47511001c811fd40201f3dfd47c11003113511fd4791e35511b512e1b22c22022fd4,0x7db222b22b22b2b2c8b2b2fd47eb2e0c81e1fd34efd3b7ceb2e011b23b23b244b23b2b222b2b2b3b2c8b2e0b3cef4efd47fb3fd43cb2b2b3b3f3cfd480fd0dff,0xd2961e333b2b2fd0dffd481fd482fd0df1b31b2e077b2b3b2b20b20fd483fd484b21e1b5b5100141140b5b50b2e0fd485020c2b22e2fd47efd480d6fd4832202,0x2010023213033022b222fd2482b2fd0e022d6fd486fd487d6b2b3b2123b3b2b23b2fd488b2c8221131221e105101223110e011bf220134310055221e3b2b2da1,0xfd4781b2e077b2fd481fd489b2e00b10b2e1fd48a0b20fd4861e0771fd335170e071b131131fd4791c8e0c4c4b2c8fd48bc8b2c8fd4820c80fd487fd48cc81e2,0x10c8c803113b2e12120102e15e12e212202202001312302343200b5fd48d55]) c l6 n6
  have l7_21:=lSF2 r_d_7_21 944 r_x_6 (dH r_P 2314 66 [0x12e0c22e0b2b3b2b20202e212100232130330b2b2c8b2221e431121250101051fd48e55fd35021232121e201011221f95fd48f11b5fd0e11100313402512122b,0x32e01e2b5b31b5b32e2fd21d212fd490125fd4912b5fd0e12b5fd29712fd2ef2fd350212f952b521e2b5fd0e11f95fd492f95fd4931b5fd0e112e0cefd4772e0,0xa2e312e01e02ce2d6fd494fd495d6511b211311341e355fd3511ce1e0221e8fd091fd4960fd48d101b211fd3d2311fd49211341f0ff0f1e0fd4947711fd497fd,0x91b51e0771105101c811fd3d701fd091fd4981100311fd48f11341e0fd4951e0fd091fd4991e15511b51b2b3b2b21b21b3b2b2c2c20fd49a0b2fd49bb21e000,0x141140b5b5011b5b5c2b2b2fd49cb22c2c2b2c80b2c2020c222c2fd49ac2f08c2b2b2c2c2fd249c2e1fd298c2010200131130330c2fd49dfd49ec2fd47db213c,0x8c8c251fd47d1e2321e250105e0ce1f4e2131e00101e2c8fd49f1e0003134013b2c8b2b2f03b2fd46cb2b21b21fd494b2b2fd4a0b20b20b1b2b2c2c2b2fd4a10,0xfd49d0b21e0b20e0b21d031131b2fd3361fd337c8fd46dc8c81c81fd495c8c8b2b20fd49e0c8fd4a2c81e00010c8c803c81fd49f1c83411b2b2c2c251b21e0b1,0x1e440101051fd4a355b61fd4a411fd4a51e00101e4b5fd4a610011b5b8051b21e85151f3755fd3521fd4a72121e00201e40011b5b8005031515565511f082251,0x20110500353405fd19f5fd1b813313113553f3735fd021fd299f37fd4a85513b21e1313e01151055fd3531fd4a911fd4aa1e03131e4b2fd4ab313f37115131,0xb21b21f0df0d311313f373b2fd4a3fd4ac5fd4ad513313113fd021fd4ae33f37513313113fd02133fd0213e3f3733fd4af3fd4b033f37341b2fd4a7fd4a94121,0xe0fd4b1fd0e3fd45cfd46e14ce42ce3b2ceceb2aafd0e3fd4a40d50f08fd0e3fd29a1e0002311303301e1fd0e3fd4b2fd4b3fd0e313b214ce2fd4aa121fd4b4d,0x624132b222d6fd4a502202e0001321b322303302212e11d6fd4b5fd4b6d614b1b21b21e0b11313e0fd4b7441e041fd4b80101041bb01010fd4a81fd4af4141fd,0x4b211fd4b51e00101151c81e3313e0550101051fd4b041fd4b311fd4b61e20104141fd0e51151b21e8550101051fd4abb61fd4b111fd4b41e20101e14141e003,0x565511fa451e15e022f081001011005343500b5fd4ba5512123c222d6b3220202e21221100232130330d6fd4bbfd4bcd6fd45db332ce1f4e4c21ce1b3b3aab3,0xf4eb3b30d50f08fa5cefd0e6fd29b1e0001311303301e1fd41bfd42bfd0e6fd4bdfd4befd0e651b21e1313e0110101051f375541ce2121e00201e40031340331,0x4fd4bf0fd4ba101fd4bb1fd4bd11fd44e1e04f19fd45e1fd4811e0f5e3113fd4c04b51e041e03305101fd4bc1fd4be11fd45614fc41151fd4821e231135e0114,0x1e1b51e40101e03e355c921220101130301e0003134021221e0221e00202e1323e0102011324231211200323401121e4015d5110033110e01223213013431005,0x5331e100fd45f0e05fd4845fd49b0d205e10040e5fd1b90e8b60e4c955c90ef00403b5b83410b5fd4c2340343430e130e15101fd4851fd49c1bf431fd4a61340,0xfd1a40fd1ba0e21031001311330030e1fd4630e2b10e0fd47bfd489fd497fd4a00d204fd4b7fd4c040e5f750e840ec40e2fd33b4fd365fd3ba40e2fd464101fd,0x48a1fd4a134bb1341bf431fd4b81340f6f0f7604fd4c30340e2103344310401fd33c311330e130e030030e05fd4651fd47101b2fd48b1fd499b21b1b1141e040,0xe1fa60fd1bd0e21050b2fd4660fd4c4fd4c510014114fd4c6b2b2fd4c710101001004414410e15fd48c5fd4a20f2e05e100fd4660ed40e445540ef0040e21b21,0xb20b1031130fd4c80f130ef30fd2e30e131130e240e540e3dc0e1707f170e060e07070e060e374b777b7fd4c97e20060f0170e46b76476670e360e06070e260e,0xf6140e734e0fd3bd3fd05dfd3eefd407fd05d0e934fd4ca3440e060e060e06d90e060e07076fd408fd4cb7670e3b76466b70044b7f594e1b7d20b70606fd4ccf,0xd4cdb54b74fd4cab74b7d20b70606fd4cefd4cffd3efd2fd4d07fd3ac7fd0d1b7d2fd448fd4d10fd41f04747e04406fd1a70b760e16440460640606fd2e400fd,0x33ec966c94b7b746fd3f1fd40a6c90060040406fd4310fd449fd4c304460e06e2b746b740b70b743fd4d23e24e0fd4d24410104e13110bf11bf0b7b7033fd4d2,0x410010113bf11bfb743fd4d243e04e5b741bf010b71bffd4d311fd4d41141313141e30103e010133b741bf010b71bffd4d511fd4d611413341d91e20103131e0,0x33fd4d7fd4ce1bfb711fd4d81bffd4d911fd4da1e1bf14101ed4b7fa7b7fd1bfb7fd4dbfd4dcb7fd4ddfd4cf14414114bf1fd2671bfbffd4defd4dffd4e0fd4e,0x114414114bf1fd3f31bfbf140401441140bfbf114411fd41c11fd42c1bf11fd44a11411414fd4cefd4cc6fd4d8b1301e00606066fd4cf66fd4cd6e0b56b76611,0x677b91001017001306b71e36fd44bb9fd4d9411b171e0fd4d0b90b90b9e0aab9fd4d5b9b90606f70b9fd268f201e0b90e0b91fd4e231737b9143b971e1b91fd3,0xf41b9fd41dfd42df20fd44cf5dfd4dab13b91710f5d07e1f5dd6c7f5dfd4d6f5d707707e000131737737e017717e0fd44dfd4d1441fd0e541e1406011bf17b97,0x1bf11011b171010013301e5fd44e33120051bf3b6462122b565020112526b50103]) c l6 n6
  have l7_22:=lSF2 r_d_7_22 944 r_x_6 (dH r_P 1111 45 [0x11656510010110011050055640651e356fd4e35565b56550510122a11011003100134310051551e365465fd4e3b565e1656560050550055065565e1651165651,0x1500556b10051b11500130651156fd4e45e0151e0fd4e5665651202411bf2a12f092ab9b3020121f09b32b9a0131806068e31e00014114681b61860b5b501e,0x181b318b5b58fd42ff20b3fd4e6b98a0610100a1131e132123114201343100fd22511fd05efd05efd29c1a1fd05e1e1fd4301e2b9fd4e21106068e51e00010b9,0x80381b1183681438611b98811881fd3f718fd4e7b98fd42ef20fd44faa240141bf328122d6f5db3010221b32f5dd601b306601e0001411461160b5b508e11e3b,0x5b5c4b3fd4e8f5d8f280202e002202231132322013431002e01e206601e000108b10311361368e111c381e1fd4e9f5dc4fd450d6f281f1c65214200b5b66f1c0,0x6011bffd4eab61c4811bf11011b11101001e0001b5b111001e5b31b5fd4eb1e6066f1c6fd452414b66f1c1e1331166a2621010556fd451f1c602206001610063,0x436006f1c12a22d6fd4ecfd4534121411af09aab9fd454fd4edb64141e2bf06011bf1fd4ecb911bf11011bf1101001e001e5fd455110601fd4ee4411bf1c4811,0x41bf11014b1110e011b1110100133014fd4ef1e7fd45641335e24550505055fd4e4585885585b744c35fd4ee0505c3b15e50505065b15541414fd4f01b1010fd,0x4e5141b1fd4e711fd4e91e1fd425141e1fd4ef010101e043131e04141b101010335e10505055fd4e35b55885585b7c35fd4ea050b545e4b5b15e200556401b50,0x10b5e01b1fd4e611fd4e81e3fd4eb010101b53131e233b511b5b1010010600dc06f170060e9646b05656bc06655660f010e36554606556060e060e460ef0040e,0xfa03443b2fd3f9fd40bb20e73434050e05d9855c40e65e20e05050ed40e7f710eb40e54fd36cfd3be46fd3fafd40d60e76fd4f0460ed3113fd4f10b111b10033,0xe0fd4f140e240ea3fd4f21fc21434fd4f10b111b10e533fd4f10e040e240efd03443b1e10e240ea34b1344040e2b10e21b21b20e1311310e8b111b110e41031,0x3101b10e41b21b20e331130b10ef7031130e240e540e1]) c l6 n6
  have l7:=(LNa (LNa (LNa (LNa l7_0 l7_1) (LNa l7_2 (LNa l7_3 l7_4))) (LNa (LNa l7_5 (LNa l7_6 l7_7)) (LNa l7_8 (LNa l7_9 l7_10)))) (LNa (LNa (LNa l7_11 (LNa l7_12 l7_13)) (LNa l7_14 (LNa l7_15 l7_16))) (LNa (LNa l7_17 (LNa l7_18 l7_19)) (LNa l7_20 (LNa l7_21 l7_22)))))
  have n7:1444=r_d_7.length:=by decide +kernel
  have l8_0:=lSF2 r_d_8_0 1444 r_x_7 (dH r_P 4812 60 [0xe0f21002f22baf2f00cd2f3092f912e20290f31f92f9300fd14b2f1a6d4f32d400cd2f1a92f422e0f292f5f2029002290f439f4402fd1530f51f450e0c100f3,0x99f60090f3a2f3b06f5200dc0c100fd15bdcf012f53920fd15d99c1009209cd2f5428f61ba9cd2b426f55d4d499fd1619f3a92e16929fc9dcf0199c19dc2b0b0,0x82929282e262928fd163292f469f942b48fd166b42e0f962fd168262929e12f979f98f63299c199f6428929f6599c192926bd2b02b0b0bd2b02b0b0dcb0c1dcf,0x1b0dcf01b0dcb0c12b0dc22b0b0fcb2f662f472f672e2fd1722f482fcd2fce2e2f68f9af9bfd1792fd17afcffd17cfd17d22f6afd06b2028d402e00202e0f21,0x2282e0b0fcb0e2228e12e10b0cab0ca80f010e020028210024212e202402fd17fb0fd1808b00020e0cd00202b00e0808002f6b00220e42020e090e1f660e120e,0x232832e10e6802e0029cd2e392292e0b9f478282bc800f6c2e082f072e10caca02282e082e0833232832e183328b72f9cf69b788082d422028282b7800fd1842,0xe308cab0ca80f012e3f912282e0b9f672282e012424212e282428fd1852f56bcf9d880202028d402e3f31f922e082e0b0fd172220e2220e0228e12e10b0cab0c,0xa80f0120202e08212e202b002f9eb0f9f8b000200200b0b0fa0d400b01b000b0f930b00b00b010b0fd163020200b000b01b0220e11020228212e202b002e0141,0xb41b414221b31b32200b0b04b0140fd18b0be10102fa101fd18d0e0b000f5721120fa21b0b000120efd020fd0ef32232e10ef6040e040e12b10e12fd1900e732,0x320e140e420e0cd0020202b00e0808002fa300220e420200fd14b0e090e1f480e020e120232832e10e680e820e0b00e340e040e1b3fd1920e12b10ef31232432,0xe10ef2034320e140e22e00e022b02e1b4fd1932e14fd1942e500224b022020be00200200f1a02002202f4602020020022002e6022010102202f4a0e0bd00f6d2,0xe10f6e1cfbd002202e102e0029cd2292e19f942e0ccfcd2e002e182bc800fd1982e082f072e10caca08332e18232e283328b72fd199f69b786fd19a862e1304b,0x72034233434b72342e23434b634224bc304332322432e24332343030343223244b3f0734242b130343430334334243443e043343432344f4c3343423342eab42,0xefe01e12fd19c202e002e1fd19d21c3bd16f3c2bc2e26b41c3bd12e70be2e14b0202e1082d42202e002824800fd19f2e308cab0ca80f012e3f422e18fd1662e0,0xbcfce2e1128282e782828fd1a02fa4bcfa586fd1a386205b4bcd41bc2bc01bc2e00841b410101fd1a42e21b31b42210c3bc4b014c3b40be2e2bc212bc1bc25bc,0xb42e2c3bc2bcbc128282212e3828211b411f6f2fa611fd1a721c3bc1bcfa72112c3b4bcf701c3bc1bc21212e33230303432432e032e0303432302e233232232e,0x23232e033232232e23323e1223243e0433432323433432332e4f292e5f962ef011e12e1b322fd1aa202e001b5bd16f7122b32e142e2b46f581b5bd12e502e042,0x202e202e202e0b320202e042e0b42e302e04202e3f5f2e5fd1682efc01e12e1b321b5da16fa82e16fd1ae1b5da12e10b70fd0f0b7fd0f006b7f720b7269e1cc,0xb7b7ccf680082828342b728b7fd1b023210013113bf11bf033088002f07b720b7cab0cab70f010880f73f74fd074b7e00e080800f430e090020e1fd1b30e1f9a,0x8e00fa9002020e1834181b4380faa0e3202811b10e280e5808fd0f10802200fd1b6fab0e0f010e0b00096fd1b86902822818b43221223848b7002fd1b98208,0xcab0ca80f010808e19f4498998e0ccf9b0010013113811c303308008fd1baf75fd0f2f76880020e0f3a002080e1220e18fd1bd0e0b700f07f07002200f010e0b,0xe1fd0f30fd0f30e090e1fd17900b7fd1850e1b7341fd1a01f6f3b211b20e480e1f59b70b7002002e202202200fd15302002202f970202002dafd17a0e02e20,0x2e202202e6fa10e12e042e0fa622002e040022b82e302e002f730fd1ba0e0da00fd1bf0f77fd01dfd01dda0e12020e090e5fcf0020020e132132e20fd1c10e3,0x2020e220e3b70080da20b80e2fd1c22fac2202e212b32e3b22fd1c422b788b70e0b8cab0caf780f010202e0f5122f980202e1b8fd17c002e110024212e0b122b,0x322b322b102b502e0002b8f792fd1c7fd06e2f4fb80b8200b8f7ab80b8f7b22fd1cbfd1ccb32f7c2b3fd1cefd1cf2e0fd06efd1d0fadfae0b8e00f7d00b8002d,0x52b8d500f450b800b8b80b8f630b80b800b8b8fd17d0e0fd17f002f9c2f56202b80f9efd18d0e12f4afd19942fd19dfa4fd1a7240024b8400f740f750e0b800f,0x7e0f7fb8e000dc0c10dcf01f010070f01007f01006f010b0b00f01b70b7fd1d606f0107f0100c1007f187f18f1800f390c100c1606f6407070e0fd180007b77f,0x9d7e2f9ff570e17f6db747f3cfa5fa7747b17f717fa87b1b70f7607fd1bf0f79f7e07fafb772e3f532282202e0028fb02e0daf6a2e28fb12e212424212e1b32e,0xb128fd1da2e11b42e082b528f592fd1c7fd1db080dafaf2282e0882880f01ca8cab00e0c1006f256f25f2500fd15d0c100dc0c100f01dcf010c1606f6506060,0xe0800c40c4808e16c4868fa20e16f6e006f016f01008fd19a4f4c6b48fd1a3b4f70646b16f586fd1ae6b100fd1dc00f01b70806f770f4ff7f0b0e0060668b760,0x20efe020e220e2232232e10ef6040e040e12b10e12fd1dd0e732320e140e4220022002002002002020202020020020e12e3b02e0b42e042e500224b022020be,0x22002e7022010102202f800e0bd00fd1df2e10fd1e01cfbd002202ec02e002ef9002e71e12fd1e1202e002e1f8121c3bd1bdfb22bc2e2c3b41c3bd12e70be2e1,0x4b0202e1302e0032e533232e032e332322302232e03230303432432e032e030343230233232e132e23323e1223243e0433432323433432332ef2002e002ef900,0x2e31e12e1b322fb3202e001b5bd16fd1e522b32e142e2b46fd1e61b5bd12e502e0420fd0f0b7006342b726b7cd23210013113bf11bf03300fd0f00b70606b7b7,0xa2a288002fd0f4b720b7ab0ab70f170880f82fb4fd07ab7e080e4311360cd0e3202811b10e280e320e1fb50088a0ba00202080e5808fd0f50802200f83fd1eb0,0xe0f170e0b0016cd3221223640660a22a8b7002fd1ec8208ab0a80f17880010013113811c303300808e3008fd1edfd1eefd0f6fd1ef880e1220e16cd0e220a0e0,0xb700fd0f4fd0f4002200f170e0b00fd0f30e43113b211b20e2fd0f30e1b7f090e080e1fd1f0b70b72e00e02e6f840e12e042e0f8422002e040e1220020220220,0xe2202002002e3002e2022022b82e302e002f820fd1ed0e0df00fd1f10fd1f2aadf020e432132e20cd0e32020e220e52002020e3b70080fd07c20b80e112cd2e3,0xb22cd02202e3b788b70e0b8ab0afd1f30f17220010024212e0b122b322d522b102b5002020202e7002b8fd1f42fd1f5fd0f72fd1f6b80b820f08d52fd1f72b3f,0x8d50b8b80ce22ce2e0fd0f7fd1f8fd1f9fd1fa0b8e00fd1fb2d5b80e0f08d50e12f80f0842f81f08d5240024b840e12d500b80e2b80b800b800b8ce002ce2ce,0x202b80fb40fd1ee0e0b800fd1fc0fd1fdb8e00e07f17006f1800f17c1fd1fe0f170f17070b90b0b00f17b70b7fd1ff06f1707f177f18f010e06f180e17fd1df6,0x47fb26f18747b17fd1e57f187b1007f1800fd0250e26060707b9007b97b97e2b70fd1ef07fd1f10fd1f4fd1fc07fd200b772e112424212e1b32e0b128cd2e11c,0xd2e082b52e40202e38ba2e28fd1f02fd1f5fd201080d7fd2002282e0882880f17a8ab006f25f010e06f250e1c4fd1e0006f176f2500648b46b4846b16fd1e66f,0x256b1006f2500fd0770e3c100f1706060606800c40b9808e16c48600fd20200f17b70806fd1f20fd1f6fd1fd0b0e0060668b760e1f1a0e4b00e5f850ee311361,0x160e840eb40ed31310e140e21002fd204fd205002fd20632132f0422fd2072e0f2922fd208033002230fd2093f8602f0401fb802fd20c201f850200fd09200fd,0x20d3fd20e030fd20f2f04201fd210022f042b101f850200fd09200fd21131fd21232f0431320fd21333fd0920e23300330e0fd214f320e2f210e610e22020234,0x432fb9fd216204040e42a0b00020fd217330e040e1401002c5001fd2180e1b00e0db040e120f1a0e02020b0324fd21922342e102040e220e620e020e020fd21a,0x202330e040e02fd21b004010022002fd21c0e1bd0e0be0400fd21df320e3f22f2f0e7fd2040e620234432fd21efd21f204040eb20fd22034436fd221fd2226,0xe440e1404002fd22300fd224fd2250e1b00e0fd2260400b0b0bad400b0ab0002b0ba00b0b02b00e2b004020200b000b00e0ab00e122448b4ab44422ab3ab322,0x4b04b0440ba0beab00e12fd21a442fd227aba242f352fd2282ba2f350024e00040402fd2290fd22afd22b0e0b000fd22c28420fd22d44b000420e0fd22e0ef,0x10fd2050ebfd2200fd0ef34436fd22ffd23060040e740eb40e040e1f35fd2310e1fd232fd2330e4b00e2fd23434360e140e3b0d40b0b00e2b0040b00b000b000,0xb0b000fd21a4fd235ba4f35fd236baf3504b040fd2374040f35fd2380fd239fd23a0e0b000fd23b4fd23c4f350fd23d44b000440e220f1a0e420b034232e1020,0x40e32f300e720e420fd2200e332432e10e440e14040022002fd23e0e1bd0e0fd23f04002e10e2220e12b02e0b42e042e500224b022020be002200220e2202020,0x20020022fd2170e12e042e0fd2402e7002e040040402202fd2410e0bd00fd2422e10fd24344bd00220e2fd2440e3fd2200b034232e10040ef10fd2060ed40eb4,0xe040e12fd2450e1fd246fd2470e4fd0ef0e2fd24834320e140e3220200fd2172fd249242e104fd0ef20fd24a0e2fd0f804020200fd0ef00fd0f840402fd24b0,0xfd24cfd24d0e0fd0ef00fd24e2fd24f420fd25044fd0ef004202e21210202e34fd2272e3323e02255402024e111442fd2510202e00202e142fd25224e0bd4e0f,0xb42442e200323400fd2536fd2546bc0033400414b4400100fd2554fd2562e0fd257fd258204343b600f91bc2121e24bca4ba2424fd24032232245fba54e3114,0x42f12141fd25a24e0bc4e0f06442e212122022f290202e1fd221fd2282ea552fd25bfd25c020bdfd25dfd25e11fbb2e1fd2602b32fd2612fd2620202e0020bdb,0xdb5b1b5fd263bdf0afbc2323fd265fd266bd220330022fd267220022fd2160022fd21fb32002002e032fd25832203302e212122fd2072e2fd222ba2e8552fd26,0x8f36fd269fd26a11fbd2e1fd26c2b32b9f36b5b1b5fd26db9f16fd26ef36]) c l7 n7
  have l8_1:=lSF2 r_d_8_1 1444 r_x_7 (dH r_P 4329 61 [0xf430ef20fd2090ec3455fba30e3855b20e340e5b00ef004035fd26f3450e140ef10350053533440e0535303430408f440f1080f104050305f860f10500400b,0x64400443553855fd0fd0330340304e00540e0400435350433400330e0fd1530e2f040ef502e10e2fd2290fd2380e220fd24b32430e2f0400f040b834f0423400,0x40e740e540e040e4b10e2f130e140e210f850fd21622b22020234430e04040e1f510e61fb80e42fd22a0fd2390020fd24cb2fd25bfd268b20e0502f040e24010,0x2b10e11b80e3b80e0cb3434040e5fd2700fd271b2fd272b20f0400fd2730df34430040e2f450efa0fd21b0fd22b0fd23a0e2fd2410fd24d34430e840e540e04,0xe4b80e2cb0e140e2f880edb00e0be0e440e5f390ef10fd20d0e5fd22c0fd23b0e2fd2420fd24e34436fd25dfd26960e440e540e040e1b1d00e1fd275fd27600,0x34360b7f600b7b7040e04004b7003404b70340b7fd20e0b7b700400b6400434424ba323443fd07ffd25efd26afd07f033034004b03440030043400440440e040,0x40e0324b3344200344b034040be3434040fd2773340e0330edf8f0eb31130ba0d40e220fd27961160ef604031310e140e02b10e1b3fd27a0e2be0e2b00e5341,0xb4001b4321234340e1340e012341b43200344b034040be08080e21b4034010500400b610013113811c30330300300140140e040043131040fd27b3340e0330e5,0x2fd27c0e1bad40e240e1b3f070e12b10e0be0e2b00e1f3a0ecfd20f0ea34436fbbfbd60e540ea34360e140e4f3b0e9f040ef202e10fd2230fd2310e220fd2453,0x2430ee40e5f040b834230040e140e040e4b10e2fbe0e140efc032132e10ba0d40e220fd27e0ef503132040e240e1400b80b80ed10f850fd21f2260e120236430,0xe06040e160e61fd2100e3fd2240fd2320020fd2466fd260fd26c60e050e3401002f040e6b80e0fd27f3436040e5fd2800fd2816fd28260e4f040b136430040e2,0xf520efa0fd2250fd2330e2fd23e0fd24734430e840e540e040e4b80e2fd2830e140e05b81b8001b32e16ba1b80e122141b41b4140e26b84b0140b30be02020e2,0x105002b8002b800b800b8100242122f042b32b32f0402b5010102f04001b80e1b800fd275241b3142f040fd2841b5b80e014240e0b8b80b3fd285b3fd286b8b8,0xf04b14fd287b3404b840fd2880b80b80e2b80400b800b8fd21800fd21c4fd252fd25a404404040e0b800fd2760fd28944b80e1f880e6b00e0b00e240e5fd15,0xb0ef10fd2110e5fd2260fd2340e2fd23f0fd24834436fd263fd26d60e440e540e040e1d9fbe0e1fd27ffd283003436f53d72121e0d71fd2121d706064b684fd2,0x3c2424fd24ffbcf04fd28a2fd2582e045fd26f54e10404e011442b1141b324fd28bfd28c01041b404044b5b1b544f113232e04433b60034340e0fd15d0ef70fd,0x2130e5fd22d0fd23d0e2fd2430fd2500e134436fd266fd26e60e4fd28d0e540e9fd28e0e2be004fd2770e14fd27b0e1b1bb0e1fd284fd2890e140e1343620210,0xfd28f002021e12112010b00e620e210102010e1b00e0fd2900e410e010e210ef70fd2910e820e42e50ea40e0b40e12b10e12fd2920ef802e10e1bd0e220b020f,0xbf0020b0221fd294221fd2952e1020b00e3f1a20e510102020e1bd0e0fd2960e410e010e210e7b00e8b40e040e0b30e020ef41a2a2e20ef2028fd10020e1fd10,0x10e210b410fd297122fd29810f10002112010b00e31010e310e01010e140e0b60e230e010e2164b73442324ba3440e0321b3341200344b034040be06060e2103,0x10600400b61001311361160330304340140140e0400431310433400330ed40e7f8f0eb4fd29911b440ba0e22811c30efd0b4011b41fd09410e1b40020e0b30e,0x2be0e2b00e3104104122fd29a10b7002112010b00e31010e010e31010e1f100e0fd29b0e210e010e215441cd82128ba1b7b70e0121b31b412006b44b0140b40b,0xe06060e241054010500f1000f10100141146116044010101fd29c01fd29d0e0f1000fd29e1e10b414b400160ef2120e0ba0e7b00040e1b3f070e12b10e0be0e2,0xb00e33411fd29f3fd09611fd0960e740ea31fd2a03410e140ef20fd2a10ef60fd2a2212e20ba0e220efa02112040e2b40e1d200b80ea20210fd2a3122fd2a420,0x21e10e010b00e3f851020e0101020e6b80e0fd2a50e210e161010e111015b3b81cd2e1b3ba2e0141b41b4140e26b84b0140b30be020200f850b800b8105f8900,0x200200b800b81002fd2a72122d222b3202b5010102d201b80e0b800fd2a821b312d20fc01b5b800120e4b00fd2900e0fd2960e3b60e0fd29b0e0d20e0fd2a50e,0xf60b60ef10fd2aa0e5b611b661160e1fd2ab0e41e13004f8f140010fd2911f4600b043004140010fd2a11f890e0400b634343040e0340e031360433401001311,0x361160330304340140140e0400431310433400330e11b00e1220e010e020e210102010e1b00e0db001fd28f0e810e1201e12112010b00e4211010e212020e320,0xb0020fbf0e320221fd2ac221fd2ad2e1020b00e320e020e210102020e1bd0e0be0e410020e012010e02fd2ae0e013313404014fd2af030a22a223c64fd2994c6,0x342fd2a2fd2a7244343b64b606062323e04b61e040e041fd2b02e041fd102142d20440112112c64fd2b14c64e312e41e22fd2b20202e00202e1114bd11b6f0b2,0x12e010202022fd2b32e012e11e002021e12112e200224b0011cd10010011fd2b4016fd2b511001410012e0112014b0110014122a221e0b41e0fd29f2112114bc,0x11b9f062121e0bcbc1221e0fd2b61e532e00030021fd2b702202e10e021fd2b8242e10420332e334432e144343b64b62323e02212e114424e212e41e12e112fd,0x2b90202e002011b5b111bdf0a212e010202e6112110201e021221e022024021cd2002002e002202210021212e0021012e41e12e112b3211b5b111b9f16212e01,0x2e51121e20010100340e11b40e230e010e01010e140e0b6001fd2970e630012fd2ba210f10002112010b00e310e310e540ef8040e0b00ec4fd2b111fd2b640e3,0x811f050e2f10011fd2bb1fd09710e1fd0980ee10b40e330403040e1122410e02112010b00e31010e030e010e01010e140e0b60e040e0300100110e31fd2bc001,0xfd2bd0e1f100e0fd2be011040b000140054104014140e01e104f1010fd2bf0441010140010041010e0f1000fd2ab0808041054010500f1000f104114811f0504,0x401e10fd2c014f1000140e2f840e020e020e0d20e340e0fd29c0e4b10e2f130e3d20ec40e32e10e142120e2d2021d221d200d20e4fd2bc0e8d2010b80e320201,0xfd2a30e1122fd2c1201e10e010b00e31020e0101002b10e11b80e3b80e0cb0e210e42d211d20102d20e21e1010e2b80e2b100fd2c20e01fd2c31fd2c40d201e,0x100b80e4d50e0f4a0e340e0fd29d0e4b80e2cb0ed40e8fd2ae41140e5fd2bd0e8b80e1b00ef00fd2c50e7f180e0f6d0e340e0fd29e0e0b10e0fd2a80ef0040e5,0x411461160e1fd2be0e41e241228221e0b41e0fd2a012b11e0b3211fd2c601011b401011b5b111b6f112121e1d20101061fd2c7d2d71d2fd2c821211fd2bb1e20,0x101e0212e01e200114b00e2f250e0f6e0e7fd2c90e2be040e0b40e0b10e0fc00ef6040e9411461160e1fd2ca0e5fd2c00e6b00e11e135353e24454b0b0313534,0x33431331311381b418b7611663363e1143143143143e0433414b0313134334311b41b716b633416331061fd2cb01b010e010141b0b000221e3b711b411cd11b7,0x2112014b0110b7200211a1ba2121fd2cc10101e10011211210db114b00e53030020e0202e10e740100c9b70e11b40e12f23002fd2cd0e542e10e14040e310e11,0xb4004b70e11b40e18b7001fd2ce002f230e43030e120a2a20e8428fd2cf20e140400220e021221b4221b72e11b42e11b72e1024b0220b70e0201212e00201221,0xfd2d02e2101021e000112e110be114bd0208b720a422b722b72b72b728282e2ab72b9b7ab7bcab7b70a0b7fd2d1a48b0202e1ab3ab722a0a4a4a0aba2a2fd2d0,0xa2b7ab72e2a2a2c988c92fd2d2fd2d3fd2d4fd2d52b9afd104ab9b728c92b9b7aab782a2a202e202e30202fd2d62e0b020242e60242e002ecb72e8fd2cc2e5b7,0x2e6c988c92e1fd2d72c9d6bdd6c9b72e1c9b78c9bd82e41210202ea1e12110201122121221e02e112b72e312b41bdf0a11b5b112202400220221002121221b72,0xe11cd2e202102e01212e91e121e022112e11b9f1611b5b110b70b700c9b7001400b700b7041044010b700b700b71b7b72b7ba1210014114f0511f0504401b7b4,0x141b00e1121b31b712004b74b0140b70be10b71b701f8a01fd2d90e0fd09500b71e10b714b700140e920e0ba0e340e040e1b3fd2da0e12b10e0be0e2b00efc03,0x113b211b20e540ea31310e140e320202f230df20e34006464400df00df2e110024212fd09afd2d2221f842202401f23b821f2321f23221f23221f2306df20f23,0x10101f8a001fd29c0e1df00fd2db0e1fd2dc14df00fd2dd0f13146df4b100]) c l7 n7
  have l8_2:=lSF2 r_d_8_2 1444 r_x_7 (dH r_P 5302 102 [0xe03030e3fd2d321280020e220e5100101211210b70e310b40e1104010b80e25101228221e3b711b411b411b70e014b0110b70101510105e0fd2d4212f0511f0,0x5101012f2300211001e42b111b311b312b110cb11b5b80014005101fd2de1fd2df1f23df1e2b31fd2e01b31fd2e104b810fd2e20b80b80e34005454400b800b8,0x10014114c9fd2d51fd19d1d5c9fd2d7044010101fd2d9001fd29d0e1b800fd2e30e1fd2e414b800fd2e50cb144b84b80e1b70b700b70b70b0b00b7104b700b7b,0xe1b7006b7b7fd2e601b706b706060e340064644010610014114c9b71f3c1f18c9b7611610101b7001fd29e001fd2db01fd2e30e11e2b11fd2e71b71b106060e3,0xb700b70040054544010510010c38041148b71b41b48b7611600fd2e800b710101b7001b4001fd2dc01fd2e404b0b06b0e001060e01e2b11b41b71b12e26212d7,0x125b42e15f00b426d726d712828212e28ba221cd2262b521e12f2311b321fd2e9101b4101b5d716fd2e72112e16b41b5d711b7b721216b40be146d74b010205b,0x714201b72e16ba1b710101fd2ea141b020221b7d7106414602e26212b7125b722b722b726b726b712fd2cf2c9212e262b521e12f2311b321b5fd10516b721b71,0x2b76b71b5b71212106060e3b6005b600b700b75b6b60105100181180c3808b71b41b48b761161010e0fd2eb00b71b7001b4001fd2dd01fd2e500b71b0b00e11e,0x16b0e001061b71b41b71d95232432e052bc45452e354fd2ec554bd522f5422022b402b0224252e333423322400232502e20b6323402544552e402e002ef60fd2,0xed2e242ecfd2ee20202e042e0bc202e70be2e14b02045542e1fd2ef244bd44fc12e14fd2f154bd52e455344232445452e055254fd2f2554bc5055f55550b0335,0x4025325520534350b658f615e042525e2443355454455205babcd45bc2bc04e05ba4050bafd2f320225bc54225b35b322504bc4b054aba0be22bcba2bc2bc2,0x42bc25252e24bc2b9bcaba242fd2f44425242ba2e0fd106a24245542fd2f555fd2f6244bc44fd2f725524fd2f854bc5252500fd1610ef30f8f0e3fd2f90ebba0,0xe223553855b20e540ee40e040e12b10e1b3f500e2be0e2b00035350e140e4341b4001ba3212343440e1343412341b33200344b034040be080800400f10010301,0x500400b610013113811f050330340304140140e04004313104334003301162251561223243142e156fd2fa556f0056511212151fd2fb15051b401b05e166252,0x656050463e0502553350b635340344b004b7fd2fc0404004040344b0050654b7345fd2ec345fd2f2340e1340e0345fd2fa345d906fc90b76040e04005400405f,0xd2fd0b7540043553655630306405403535323533fd2f93fd20f3322321fd2fb32f002321b432f002b13fd2fd33f003133232132f0022fd2fe2e0f9622fd2ff63,0x323e12f0031fd30032fd30131f893e0f0033fd30231fd30332f00321b432b423fd30433f0032b0b023312331e031458fd30534451ba442fd2ed24aba10010021,0x1240db4e0b00068fd3060b0b06080b0b0110101e04b00022355325520434380b62002334e323225fd3072e13420b02e0f460e024325fd30822342e10234320b6,0x12e342fd2f41001002e140be4e0bd00202fd0f8210102e30203324e212e215412252bc2e154f0b554bd52e012122022b402b02e3323e0454020254452e0552e2,0xb6323402e0055f55550b03350042e05520534350b611422515412e011254f06554bc585112121e05532235445445512e215fbb12e052b32e13242e032252fd3,0x95bdf0a55b5b152e01212e1022f9602b02e75fd30a020bdfc2523235e02203302342e15b3232022fd30c220b0225002325322033012e215fbd12e35b9f1655b,0x5b152e01212e1fd2fe2e65f00fd30d5564df3422324fd2f5326f003422340e1340e140f1334344b10e02f970df202f000f002040e04006400400400b62e14002,0x324303304f00434f0023403430b63030e0400404334013455fd30e15b353410b0515f89052282235530e0534350b611422510010032451b331452b150cb55b5b,0x80f985110101051fd30001b85e0f0055f0042f00002443535e00330345fd30f5b3340b855fd31005fd3115fd3124f004355303430b654b8345fd2ef345fd2f63,0x40e1340e140cb34344b80e0b8f630b8b8040e04005400400400b84004355303303030e04004043340e04be3400344fd313004b7fd31404040404044043034064,0x6464b7344fc1344fd2f7340e1340e0346fd108346b106f640b76040e04006400406fd3020b76400434436fc2fd30d6303064044034361142251541223241314,0x2e154f1155b5b158511212151fd30315051b401b05e02258825254454050443232e0553350b63534054b7345fd2f1345fd2f8340e134040be34344b00e2345fd,0x109345b106f650b76040e0400b74fd2fc0404005400405fd3040b754004044035536556004004303064054034405063535021fd31502e00012210202e200221e,0x12e112b32e112b312cd2e001b5b0110f27200212e2ba2e1fd3162120101e022112110e0120e320e010b7002b300220e12b30e1220e430e02020e1202e30e5823,0x8320f030e42023e12e51210012e0b72b32e1322b72b33242e00b5b5012e012e4fd317b72fd31823fd2a73f20b7823832b7b72e033b9012fd31922021210012e3,0x12b32e112b312cd2e001b5b0110f2712212e512e4ba2e1fd31a112121121e022112112e0121202e202e1b32e5b32202e3b02e7fd2072e5fd2fe2ef70fd31b2e1,0x1e12e1b321b5f361f36fd31c2e1f36fd31d1b5f3612e202e002efe00202fd31e2e0b42e042e202e00242e002ba2e5ba2e8fd31f88fd3202e1fd3212b9afd10ba,0xb9fd3222e1b9fc3aafd10b82e202e202e30202fd3242e0b42e042e2b0202e10242e002e5fd2082e5fd2ff2e8fd3162e5fd31a2e5fd31b2e2fd325fd326fd327f,0xd3282e1fd3292bdf2abdf2abdfd32a22fd32b2e0bdfd32cf2af2abdbd2e1061fd32d01213e10101bf1bfb712fd32e2bf1fd31f11fd3251100211b3112232211b,0x331412201b5b0110f2701101e00101e13131e00e0330e0fd2090e030020e1fd32f0e010100fd3171fd3300fd3310020281811fd326010e91011fd33211313101,0x22001b300220e11b30e2f270e0b00e535fd3331302122fd33411001221e0b3212231411b432201b5b0110f2753f8631330101515581811fd3271001e10101e1,0x3131e00e0330e020e0fd20f002010e01001b300220e11b30e12200f270e0b00e130e010100b71f021fd32011fd3280e010e511fd335113131010e55b310b801b,0x322b3fd3362e011fd3371b310e21b82b82b00b5b810b3020200fb80b800b8105fd3002b8b100b800b81002fd3182122fd3212b32d52fd32902b5010102fd3382,0xfd339001b800200b800fd33a241b3142fd33b0fd33c1b5b80e014240e0202002e0b1002e0002fd20c020202202fd301002002002002e7002e8022022b82e0b42,0xe042e0b1220e4224b022020be101022022fd3382fd3390e0df00fd33d22fd33e2e00fd33f1f1bdf00220e920e020e340e040e12b00e12b10ef2132232e10eb20,0xe432320e140e4c10c10070f270b0b00f2710b7fd34001f2707d0001f27007f27070700fd20d0c100c1106fd30200b1007b17b1b11007b77177d077fd31c77fd3,0x227f717f187fd32a10107d001fd33a07fd33d001fd2a80071fd34117d0741fd2e7147fd3420e02e2d7fd2122d712d7125fd3032b1b120d71205b32b5d72b5d71,0x2828212e0b322fd32b8fd34321b3282b5211fd33211fd3352fd33e11b321fd34411b311b5d71b7fd3412421142e2b7fd3451b5d7122d7b0120142121b5b31b5d,0x71202e0b12e102e80202fd34622d72e202e00224b02e10be2ecb42ef801e12e1fd33b21c3fd10d1b7fd3422e3c3b41c3b412e1060600fd2130c10e0c100c10c1,0x105fd30400b1005b15b1b110010c4f270b711c46bb11fd31d6c4fc31f581f25c4fd32c00fd34700f2710101bb01fd33c01fd33f001fc000b0e001f2706bb001f,0x27006f2711fd34511bb141b4141b40e1b0b000b0cab0b000dbbeb0ca02b00b0b000b00db00dbb00b0b00b00200b0b0fd348fd34900b0e1002fcb00b0b020e2b0,0xb002020e02e08b68fd34a8fd34b8b622fd34cfd34d8fd34e22020e0228b6282b62e1b60802fd34f0fd350fd351028b620ef8040e320ef6020e3202e50ebb60e,0xb60e12bb0e12fd352002e10eafd3530e2b000b00e3b60e0b60e1fd354fd3550e12bb0ef0040e3f660ef20204282e20e728420022cab022020be002e10e222b0,0x2e1fd356fd3572e1b6fd3582e50bd202202cf00bd0be00becf0cfbd02020022002fd0f820e22020202e00e0202b62e5b60b602202fd35902e14e10b9cab904ca,0x8228b94e1cc4488442b6b92208b7b6fd35a20b6b04b622f472b72242b628242e18b6bc4b640404b62e2b6b6fd10efd10e4b62b62bb8b6242b622b68b62e344b6,0x44b62b64b6b6228422bd2e2b6b6bdb6f0bb6b6f0b55b6bd202be2e002ca2b02ef1002e002e9b62e8b655b62fd35b202e002e1fd35c22bc2ea50b9bccab05cab9,0xf060be205fd35dbcfd35e5bc2bc0b08b6b65fd34bb6050fd35ffd3602e25fd3615fd36222bce08228b9bcbcb9f06bcb9f0655bcbc2552e0f672bc22bc2bc2525,0x2e182828b62e1b62e1b65fd3635b6fd3642fd36555fd36622552202ca2e00202e202e30202b622b62e642e2c94e1cc4488442ef50b62e7b62e14e12e1b62e3b1,0x2e2bdb5bdbdf0ab5bdf0a55b5bd2e202e002ca2ef1002e002ef20fd36755fd3682e1fd36922fd36a202e0022fd36b2e1b62e2fd36c2e102e0ca20202e0fd36d2,0xe10b02e1fd34e20202e0b62e0fd3622e3b12e2b9b5f36b9f16b5b9f1655b5f362ef51fd36e55fd36f2e1fd3702e20440b60b600c9cab6b000b6be4ca00404004,0xc90440b60bf0b7f680b7b700c9b7004b60e2c9040b70bf4b6b62b6fd37142b600b64b6b64bffd367fd36ebf4b6b60e042b6fd10e4b6bf200b64b600bfb60b6b6,0x4b64bf0ef0040e0be0e4b00e3f9a0edb00e4fd3720e54b655fd36340fd3730fd3740e220fd375855b100b60ebb6055fd3765b65002bb0e1fd377fd3780e144c,0xab05ca040be005b65f10005fd34b42524b64b6b60e0525b65fd379520440b608004040045044050b608f9b0f10800b600f1005050505800b64554855f194b60e,0x1b6e005b605e10e0be0e2b00ea20e0fd37a0e2b60e1fd10efd10e0e12bb0ef0040e3fd1790ef104b6e0fd3644c8fd368fd36fc80e3b60e34b6fd37b4b6b60b1b,0x1020f1b0f1bdf0bb200df0f1300f13f1b0f1bdf02fd17a0df202bb0df20e2df0b62e1fd34f002b62fd3652bbbbb82bbbb2b6bbb60b60ef1040ebfcf0ef904252,0xe20fd37c0e220e320e425520b60e2b60b80b800b5b8cab05ca0cb0be005b85b8005fd34e2e1c8fd37d2e05b65fd37e5fd3795b60e1b8b8020b500b80cb00cb50,0xb5b8005b8002b802fd17c0b820e2505002b8002b8fd350002b62522bb2fd3692fd3702bbb60502bb2bb0e122b65fd37f5b62bb]) c l7 n7
  have l8_3:=lSF2 r_d_8_3 1444 r_x_7 (dH r_P 4694 98 [0xb8e00cb0b8b80fd380fd381fd382fd383bbbbdfb6fd384fd385b60b8b80b80b800b80cb00cbb80b8b80b8fd17d0b8b80e2b80b8fd35100fd359b6fd35cfd366,0xb6b60b60b5b1b1822b5b6b5d7b6f11b5b6f1155b5d72552b50f11be5ca50b5cad7b022f6a2d722b62d7252522d722d7205d7205d782828252e0fd36b22bb8fd3,0x86225fd36222b65fd3765b6fd37b2bb55fd37f2fd387fd388505fd379b602b625b62e25b6b601b00b0b061cd0ab080b0b0a1e0fd214b01b0118a11ab0b0afc5a,0xb0b0fd3480e2228e12fd389820b0e180fd38aab0b020e12002881002411421120b04b0480dbfd38bfd38cb0fd38d8b000b02d400b0b02cd6b0cd0b00f320b00f,0xd28f0b06fd2cb0b06fd3060b02fd3150b02d30b00b0b0fc50b00b0b0fd349b0e1220e2b00028282e202b00b0b00e122846b48b464226b36b322006b04b0640fd,0x38e0befd38f0802fd3900fd391fd3920e0b000fd39328fd0a720fd394b0e000620ababab0e11bafd3951ba1fd3961ba1fd3971d31fd3981ba1d31d1abab0fc51,0xb0abad1fd399aba8ab0b0babafd39aaba1baaba118fd39ba11ae21fd214b018118a11a8afc5ab9fd39c1e2fd39d11fd39e11afc51b9fd39f1e1b9fd3a01afc51,0xa1a1bad4d4cdb0b0bafd3a1bafd395bafd3a2bafd3a3d3fd3a4bad3d1b0b0d1fa0f32b0fd3a5fd3a6fd3a7fd3a8fd3a9d3fd3aafd3abd3d1b0fc5b0d1fd3acfd,0x3adfd3aefd3affd3b0d3fd3b1fd3b2fd3b3fd3b4d3d1b0fc5b0d1fd3b5d3fd3b6fd0a7d3d1fd3b7b0b0fc5d1d3b0b0d3b0b0bad40020020e210b002b002b000b,0xb00e02e01b71fd3b81ba1b7221fd3b91ba2200ab0cab01ca0ba0fd3ba020e022aba212fd3bb2e102a010102fd3bc01fd3bd0e0b000fd3be21120fd3bf1ab0,0x120e6b0b00e540e9ba0ef40ba031131e10040ef1031310e140e3220e1221fd3c0221fd3c12e1024b0220db021fd39502e0002e30e01e12e1014bd110be2022,0xba121e12e112fd3c2211abd11b9fd3c3112e3b0b02ef30ba2ef60ba21e12e11abd1aba2ba2edb9fd3c41abd12e1304b74d4404b034a88a13313113a11a43434,0xb644ba3443443214b3f0734142b130344b034340be13313113a11a4334334334143143e0433431313433434331181fd39651fd3b81880108e0141e1ba11b41e0,0x41e34fd0bc11b6fd3c581e0a1ba11a1ba202141e00201e7211210db114b00585814515115501b4105fd3c6511554fd0bc5b6fd34a14414ba411b4448bab4f3f1,0x210424811c3844b61fd3c811b411f3e1012101fd3ca11fd3cb114fd0bc14fd3cc1b4b411b41fd11114b414b41121b41b312c3b40be144b44b010c3141105b4d4,0xd41cd5b40b04e01b4f2d1b4b4121b31b412104b44b014ab40be585a14515115511554fd0c65b9fd34b1441441144a11aa44a11b411fd3ce1fd3cf11fd3d0114f,0xd0c614fd3d11e14b414b41a141014011b4300232412001e0211210db114b00181fd39781b718848331e0341e0ba1e334314b64331434131e7301b73410301232,0x1ba32303034344321b33412340be34344b0308e113313113811b743434b613313411ba3811f054334343343143143e0433431fd3d234134334343312fd3891fd,0x39821fd3b91afd084010aafd34c1a221e22c511b32e111b5c511afd3d3211211a1a2021e00201e901402e2fb92121252e201b3205fd3d42b5c52b5fd34d12a2a,0x2122c522b32ac5221022a2b521e12c511b321c5102e001b5c51c5fd3d521b312c5141b4141b4c5fd3d61b5c511c5b32121b5014b5410205b3d4d41cd2b30b0ab,0x3ba2e0141b41b4141b3c510b5c54b014b5b30be2e2fd21621212522b322c52b5c52b5fd34e12a2a212e0b322c5a2b521e12c511b321b5c51b9fd3d72112b9fd3,0xd81b5c51212100fd3d90db0ab0e00a0a00b00db00db10afd3da010a008fd38abafd39900bafd3ba1ba00800a0e2108010a0e01babe1b61fd3c51ba1b61d91fd3,0xd31ba1d90ba0e01baab6118b6a11a10101fd3db01fd3dc01e100bafd3a10ef2020ba0fd3dd34432e104040e42022032132e10e34040022002fd3de0e1bd0e0fd,0x3df401002c5002fd3e00e3402ba02202020e220202020020020e02ba2fd3e148a42e104bd40ba2e802202020220220e22e10fd3e244bd00220e0fd39a0efa020,0xfd3e30fd3e4311321120040ef5040eb31320e140e218ba8ba130440313313113a11a43434b634ba4f3f14301ba431ba414341e23434b6334030343443143443,0xe34334143143e0433431313433434331221fd3a22e30202e012e01e2242e1114bd11b6f0b2212212e14102021e12112e20db224b00022028fd3e52e0001242e1,0x420228fd3a32e7332234432e14434384b62332e1342212e1433224e230232044fd3e633030334432323e128fd39b2fd3bb1233131232e23434b62e031414321,0x1213434b63e1243143e0433431323433432331221fd3a42e30202e012e01e12e112b3212f0311b5b111af0a221212e5110201e021221e02202400fd38f1fd3ad,0x1b710e0fd3e7014b60013411f3e11b423211311fd3c811341e10134310b6121fd3e8a1ba240013311002112014b0110db01101e3001fd3ae0e7b00e1fd3e90e,0x1101341e0b4310fd3ea1e101040e4143413a0ba0020fd3eb010e510110102c5001fd3ec0e0db0e0b00041011b43141223141324234411002112014b0110db081,0xfd3af01f1010041480011311b411341e10134310b64001331001e40e21fd3ed0e020e010e01001fd112002c500db0e0b00e01fd3b00e7101341e0fd3ce31e101,0x40e41434130e010e1110100fd38bfd390fd39dfd3b100fd3bcdf1f8400200202c50c520e210400c500fd34f0e0221c51c52e2141fd3ca1fd3cf14004c54b114,0xfd3db0f1322c52c52020e02244212402401c5f5b21c521c504c520c51010e0c500fd3ef0fd3f014c50e01fd3b20eb203113211220201040e4233a002020e310,0x10110f5b0e2fd3f11011c511b12e3112fd3f221aba221e10e014b0110db0fd3911fd3b301b810e010c5c5fd35000221e22b111b311b312b101b5b8110cb2002,0x11c511c512c50021e501400fd3f3101b31bb1b31b11fd3f4fd3f51cefd3f61c5c51e104f5b10fd3f700fd38cfd392fd39efd3b400fd3bdb81d500fd17f00ce0e,0x210400f5b00fd3510e01fd3c2f8b141fd3cb1fd3d014004f5b4b8140fd3dc0cb0fd3de0e01fd3c244114404401010e0f5b00fd3f90fd3fa14f5b0e0fd3fb0db0,0xb9dbfd113fd1130b90b90b0b00db104fd3fc01db0c5db00fd38dfd393fd39ffd3b500fd3bec11f1800fd18000b90e2104010c50e01fd3c3be141fd3cc1fd3d11,0x41b11fd3d51fd3d71b10fd3df0e01fd3c3441144b911c510101fd3ef01fd3f901e1281fd3b621d7188180108e014221e0b41e0fd3d2211b3112b111ba11b411b,0x411fd3fd11b5b111b6f1121121e08a1ba2121fd3fe1e20101e0212e01e20db114b00e08fd394fd3a0fd3b700fd3bfc11f250080080e3fd3ff00db0104010c50e,0x1fd3c4be00b9fd400dbfd4011db0db0be141b41b4141b11fd3d61fd3d81b10fd3e20e01fd3c40b980441144811c500fd40200db10101fd3f001fd3fa04b0b00,0x10c51e10e120e020e840e0b40e020e020e920eb40e5fd1140e52e50ef202e10e1bd0e820e0b00ef312032232e10ef0032320e140e720020b032e032e20020efd,0x140eb32320e140e3ba2fd4032200334004ba2fd4042e304343b6002e412e13223424424e12e012e2f122e0fd40524242440e320ef702e1020e32032230e22002,0xfd40632e0320020ee40e040eb40e22e20b20f0334430e04040ed20e0202e100400220e4fd407401002b10e12b30e43432040e5fd40822b20200fd4090fd40a3,0x4430040efe0fd3de0e3f8b032430e540e9fd40b040e040eb40efb040efd0fd3df0e3be037437e10e440e4fd407fd40b0040e040e1b1d00e1fd40cfd40d003437,0x2020e34b700340403020200400b644002434224bc32322432e2033034003400300300240440e040040e0324b334220034340034320433400330edb00e4fd40e,0xeb32e13020fc62e10ef604032320e140e02b10e12fd4100e2be0e2b00e5341b4001bc32e034340e1340e022341b43200344b034040be02020e2103020200400,0xb61002322132e20330300300240140e0400431320433400330e820e240e12f070e12b10ef2132e132e10ef2032320e140ef2120e22e102032230ef6020fd1163,0x2230e240e040eb40ef1132232e1020ef603232040e240e140020fd1160ed2e10e420b132230efd020e32032230ef0040e040eb40e02e1002e6b80e12e042e0b4,0x220e22e040e02020e2202002200220020022002ea0220101022002b30e1da00fd40c2e0b324220fd4121b5da0e024220e02202e1b3b8002b142b32024002020e,0x2fd2cd0400fd11600fd352fd3e000242fd405202404040e0fd11600fd40d0fd41344fd11602e30202e112e742442440404e0212e0b12e0b322fd414fd4150202,0x1b402042b523232e04433b60034340efe0fd3e20e3be0e23443c4e10efa040e040e1b1bb0e1fd412fd4130e140e134340e5cd0e840e9fd3530e020e0b00e8b40,0xe040e0b30e020e94282e20ef2028420e1fd1170ecba0e240e1b3f070e12b10ef213443ae10ef2034340e140e38080e21b4034001b40034010500400b61001341,0x1b4334121b432811c3033030030034003400140140e040040e03131040fd41633400321b43412040be34344b00e0330e3d40e2b000baf3f0e240e1b3fd4170e1,0x2b10e2b00e2be0ef803113a11a0ef2031310e140e38080e34b7003404b70340b70b700400b644004434424ba3234e0ba38fd4188fd1180330340034003003004,0x40440e040040e0324b33442003434003434040fd4193340e0330e310e01040e42f030220ed20ae22a20e734343434040e7]) c l7 n7
  have l8_4:=lSF2 r_d_8_4 1444 r_x_7 (dH r_P 4843 122 [0xe7ba0e340e0400f03b10ef11ba03443ae10ef2034340e140e32020e2105002b3002f03001b3005fd41a00f0300fd354100242122ba2b32b32f03aba221c5220,0x2b5010102f03001b30022001b80e1f0300fd41b241b3142f03141b4141b40fd41c1b5f030e314240e114b540e0f6b0ba0e2fd2ce040b30fd41d00fd11900fd35,0x5ba00fd41e4fd41fba4bab3b3f0304404040f03b10b3b80e0fd11900fd4204b34fd4210fd42244fd11900440e8c50e340e0400b3fd1190ef0132132e10ef2031,0x320e140ecc50e2f03fd1190e040e040ef11202e132430ef2034230e54002fd3dd0e220e0104002fd41e00220e720324fd42422342e102040eb20ba0e032132e1,0xe14040022002fd4250e1bd0e0fd426042ba2fd3e10e12ba2040402ba0220e2220e12e702e002020202020202002002e602202e10fd42744bd00220e0fd11afd,0x3e40eb40ecba031fd11a2342e10040ef3131320e140e22e112e0411442fd3e5242fd41f2e14e10202e012e1323e0402024e12442e200323402e112e0a11fd418,0x2a2b32e1a2c5ab5b5a0202e012e7fd428a020afd42982323afd42aa220330e8c500f03fd40a0e340e040ebf030ee2e10e22032430e2f03034f032340040ee402,0x20e1a22a2034430e04040e610e01040e11b30e12b10e920b2fd428ceb202f030e23434040e2fd42b0fd4060e1ceb2fd42cb20f03034430040eaf5b0e340e040,0xefd0fd425034430ef0040ef10db0e340e040e1fd41bfd4200e1b1d00ef2040ef90fd42603443b9fd429b9b20e73434284211224114241b3142b104041b401048,0xfd42d4b5b5488080848122188a2a24e2040443232e0443380034340e8db0ec4fd4160e14fd4190e1fd41cfd4220e1b1bb0ef90fd4270e234438fd42a8c80ef00,0x40e134342e000220022020e0fbf02020220220020020e22e0fd0ef2e10e12b02e0b42e042e500224b022020be2002e60220fd42e0fd42f02202fd4300e0bd00f,0xd4312e10fd432cfcfbd00220302232202e0324324f9032e032e030324b032320be2e233232232e23232e033232232e23323e1223243e0433432323433432332e,0x512e41fd4342142e34f1d22b6fd4352e302e0021fd4362e2121fd4372e31402e11e201021e02e31bdfd43811cfbd12e110be114bd02eafd3c022fd434f902e9c,0xff1d2e1bdfd4392ecfd43a2edfd11a2fd4372e91e12e1fd43b21cfbd1bdfd43c2e1bdfd43d1cfbd12e6421221b4225fd30820b4b01b4205fd43eb4fd43f2e24f,0x1d2cffd35612424fd4404fd441221b4224e1201bc22b4fc62e182421fd4421b41b41fd4431f2d101b4102fd44411fd445214f1d14fd4462e21b41fd0b0224b4d,0xdfd4471cf4b4cff1d1b4221b41b322c3b40be144b44b01021212e2fd2192fd2ac2fd448b42fd449fd44a2e2cff1d2cffd357fd3c02fd4242fd440fd4412b42fd,0x44b2e1bd2cf2fd44cb4b4fd4432fd44dfd44efd44ffd4502ddcff1dcfddfd4512b4fd4522ddfd453cfcff1db42cf2da202e202e2f3e22b4f1d2e60224b02e10b,0xe2ef9042e91e12e1fd455214bd14fd4562e14b414bd12e53321b42123221fd4342e634324b6220202e5342203023232342e03210012e012fd11c2e110be114bd,0x1e121e02e114fd457114bd12eafd434f1d22fd3c12e94f902e1b6fd4582ef7042e742e51e122fd4592e04fd45a14bd12e1fd45b214bd14fd45c2e5301b72034,0x2331321b722342e23434b634221bc30133234221f2632e24332343030343223214b3f0734242b1340be34344b03034343434243143e04334321fd45d3422344f,0xd45e34344f903423312e2b724242fd2ad2e24f902b6fd35842f262fd3c1242e2b62424e12fd45ffd46042fd4614fd46244f9042fd4634fd464fd465244f9044f,0xd466242b62ef1002e002ef7002e51e12e1b32e102c5201b5f0f1f0ffd4672e4b42422f0ffd4681b5f0f12e50242e00202e202e2c52e1b4fd4692e14f072e1022,0x4b02e10be2ef611e12e1b321b5bd1bdfd46a22b32e0bdfd46b1b5bd12e1002e10e222bdb022db2e1fd435fd4392e1b6fd4582e50020020020020e22020202022,0x220e0202b62e500bd0be00be10b6bd020210102202fd46c02e64fd4043324324fd44022342e334324b60202e41210012e042fd11c2e1044021ba323221232e2,0x43324424e22e14fd46d41ba431fd4374fd44124342e23434b6304203233131232e23434b63303033223143243e34334243143e0433431323433432331124012f,0xd46e220212410012e3014bd110be2e41221b4221f262e34bc22b9f062e4112e01121e232e0fc622302e3432242232e3323223023203320303232432323e12332,0x32232e2323223e1223243e04334323234334323320fd42e10e023211f2d21213411311fd44211341e10134310b60e0fd46f014b61212ba1fd470210403311002,0x112014bd110be01101e1fd4711e10e310311b4113410fd3ed1e101040e720e1fd4720010e043413ba0fd47300202010e7fd474101101022001fd4750e0be0e0b,0xd012231411b43220410132e034411002112014bd110be0fd42f10e011311b411341e10134310b600414b61040331001fd4761e24fd4771101fd3ea0e420e010e,0x1001fd11c002200be0e0bd0e410311fd44311341e101040e510e0434130e01fd4760e01fd478001101002e10e22e7c52e1fd444fd44d2e14fd46300224b1220,0x20f130020020220220e2202002002e60e020242e1022022f8b2e302e0021010e0f0f00fd4790fd47a14f0f0e420321fd44e22342e20c502040eb20e033200210,0x20e5fd47b10010120f8b0e12e012b112c52e002202e212fd47c221e10e014bd110be0220e021221fd44f221fd46422b122b322b322b102b5b8220cb00220202,0xe102012e2112e00021e0f0efd47d21121101202b31bb1b32b10fd47e1012fd47f2fd480fd4812e01e104f8b10fd482002fd4302f4a0e21fd3c2f5b241fd43bfd,0x445fd4502fd4551fd45b4fd465004f8b4b8240fd46c0cb00200200fd21b00fd2ae010400f8b00fd3591fd3c20e0fd425044212402401fd471010fd4780f0e0f8,0xb00fd483f0efd4840fd48514f8b0bebefd486fd11d00fd4870be0070be0bdbd0be104fd48801be07be007fd4317f6d0e21fd3c3db741fd43cfd446fd4517fd45,0x61fd45c4fd4667b17fd4677fd46a7b10070070e210407071fd3c30e0fd42604471747e110fd4741fd47707fd4790fd47b1fd483fd47dfd484071172e41221b42,0x21fd45d22b12e0b32e21b42e11fd48922b5b122b6f112e10202e3112e11fd48a2e211211010112212e0112110be114bd0e0c4fd4321f6e0e21fd3c4db00befd4,0x8bbefd48c1be0be0be141fd438b4fd4471b41fd4574fd45e1b11fd4681fd46b1b100c400c40e3fd48d00be0104010c41fd3c40e0fd42700c4be0441144c411c4,0xfd48e00be10101fd47a01fd48504bdbd010c41e12b72e0cd6442642462462642e2b66b726b7b6fd35a8b7226bc2082424282e262428b760406fd2af446b020,0x2e16b36b722606464604e12fd48f4fd490fd491264fd11e46b728426b744b76262615b415b74bc4b01433141b441e23434b6345313313113511553434b63e244,0x3143443e34334143143e04334313134334343310eff0ba0e4ba0f3f0e2203443b2fd492bab20e540ef00fd493040e040e12b10e1b3f500e734340e140e210341,0xfd2af301b43012343443234034344f90142b13414b3f503230344b034340beb7f6cb7ba13431fd2b03113b711fd05e43434b61ba33413113fd05e11fd05e4334,0x34343344fd49414314334343344fd495313134334343313232324b02e033432332323e22232e2332e33232e0423e2243223e124332e4332e03243e0433423322,0xb724ab78a2b72a4b61e04412232431442f152e04b5b54112112ae22a24e034343434434343432443343344334344b74b734a88a43343443ab78a43434b644ba3,0x434343434e1f15b134343434e0334e0ba4e034ae14334334334e03443e04334343434334343342e14f154f072e24334434232334324b722342e2334342323434,0xb644ba3434343432234343434e03324224e03243323343343343343433432ef001214412242f26242fd11f2e14e1133221b4232332e143324e232324e12e244f,0xd4964e0bd42e24b632342efa0b424e12ba2f2622ba2e04e12ef2042e1fd497244bd44fd4982eb3423233131232e63434b63e22244b4f263143243e5143243243,0x143e0433414b431323433432e14b6334223312e7121fd492a12e0a2b32e1a2f12ab5b5a12e012e0ba2e1fd499fd49a2fd49ba323afd49c82323afd49da22a332,0x34c63c68c68c6343c6fd2b1c6433c64c6fd317c6fd052c6343c6b644b4343e04344344fd120fd12034e03e144334e1323424fd49e8fd4998fd052c633c634e13,0x443e04334e03443343343c633c63c63c63344f9032343442324434434434434334334c63c6b7c6b7c633c6c6b7c6b7c6343c6b644f4034343344fd494344fc7f,0xc734e03e1443344f09fd49af09fd04ec633c6443443e04334c633c6304fd48f20342e3f152f1522334342323434b644f8d3244f15fd4a034242b134303034322,0x303434302e1443324224e03243324f15434f1523423434b63343343343343433432fd4a1fd2a72134b24fd4a214b3434a22a223fd4a34fd4a444343344343b64,0xb60fd49004c9fd318c9f154b61e00012232441b331442b10b5b50112112cefd49bcef154e02f15332443434e1334c9fd4a5fd4a6c9344fd4a74fd4a84b34f503,0x4cefd4a9fd4aace4f15434fd4ab43443434b6304fd4914034c9f9cc9ce4334344343434b644f5c343030343443034343044334e0fd4974e03443343343343343,0x3434334334b734430343034344344344343e04344344304b74034b9b7c9b943343443c9b7c9b744f0634340fd49330344fd49534434e0fd108fd10834e0b1d04,0x4334e0fd4984e034b9fd49cb9f20334334e0344334342824882828481e04412e041b3142b12e04b5b5411211288a2a24e2343443232e0443384b634344]) c l7 n7
  have l8_5:=lSF2 r_d_8_5 1444 r_x_7 (dH r_P 5059 29 [0x304b740348e1433434b743434e0b738b78b744b4343030343034343034434e0fd109fd10934e0b1bb44334434e134fd4964e0348fd49d8f20334334334334e03,0x443344343434342e702fd2b220202e042e0bc202e70be2e14b0202e8fd2b322b42efd0b755b72e1fd4ad26d6bdd66fd4ae2e16fd4af5d6bd52e3b42e1b421e12,0xbc2b02e11abd1ab42ef81fd4b02e1fd4b121abd1b9fd4b22eb32323e2242e0b032323e1233232232e6323223e1243223223243e0433424232323433432e3332e,0x3322b72114010b74b612824313e01e3fd4b32112114bd114f0b1e20101e44fd4b41e40b63134021424221e4fd4b5211fd11f112214f0b114bd1010b74b64313,0xe01e1b410101e3f401e600313402ee12e14221e2202e1114bd11b6f0b112e3121e12112e2b6fd4b6224f3e2e30fd4b7fd4b8201fd2b2242121242e24f3e2b6fd,0x35b1b02240221224224421242e1b6242e1141b41b410221b31b322104f3e4b014b6fd4b90be11b41b412fd4ba11fd4bb214f3e14fd4bc21124fd4bd14f3e1212,0x12e71e22f3e212fd4be2e114f0b114bd10202e3323e01e00202e11e12fd4b0112e20032340e920e0b00e340e040e1b3fd4bf0e12b10e0be0e2b00efb023421fd,0x4b032e10e540ea31320e140e22ef1002e002ef0042eaf8c2ef201e12fd4ba202e0014da14fd4c12f8d24fd4c214da1220f132e14b1200202e5323e02e1102022,0x12e01e021e32e21fd4c32002002e1003234021f8c41412e71e22b32e312fd4c412114bd11b6f0b0202e512e510202e01221e0221121122b122b322b322b120cb,0x22b5b8021212512122fd4c52e01e2b32fd4c62b31fd4c714f8c1b6fd4c82e24212125202fd19d202fd4ad24f8c2b6fd35c12424fd49741fd4b124244b62421e2,0xfd4bb202fd4551014f8c14fd4c91f5cfd4b14fd4ca14f8c1b6fd4cb0cb244f8c4b8207b7fd4cc4f0b7477f0b4bdbd4f0b114fd4cd40f0bbe7f0b70f0bf0bfd4c,0xefd4cf71f0b17f0b7e24717174707f3c707fd4ae7e117474fd49841fd4b2747447e11e2fd4bc707fd456107fd4c111fd4c971f06fd4b271177b17fd4d07fd4d1,0x7b1585814515c3fd4d254f0b5115501b4105fd4af511514414c3844fd49641b44e2811c314fd4d314f0b1fd4b411b411fd4bd101b4101fd4c211fd4ca14bdbdc,0x3f0bb4fd123411c31b4b411b41fd0b911b11b41fd4d41b12ee02e002ef901e12e1b322fd4d5202e001b5bd1bdfd4d02e2b42c3b41b5bd12e60be2e14b020202e,0x202e6b320202e042e0b42e302e04202ef811e12e1b321b5da1dafd4d122b42e0c3fd4d41b5da12ef5002e002e9b62ec1e2c3bd1b6f0b2fd4b6202e002e1fd4cb,0x2c3b41c3bd12b42e3bd2b02e912bc15cd52bc220585fd4d65fd4d72e055255bcbc556fd4d811585a1fd2535151155115e0afd12455b9fd35d522414512215211,0x2554bc55b9f0652255fd4d9fd4da5bcfd4db5e0bcbcb0ab4ba1b41fd4dc1b41fd4dd1b4b41f0c1fd4de1b41f0c1d8ab4bcfd1241bcab4d8fd4df585a1fd4e051,0x511551155afd1245b9fd4e11baa1ab41b48f4bf4ba11ae211b411fd4e21fd4e311fd4e411afd1241b9fd4e51e1b9b41ab41a1a15bccd2bc2d42bc2cd2bc6fd25,0x42bc6fd2b52bc5b42bc5f552bc2fd3192bc2f0c2bc6bcbcfd1242bc6bcbcfd35e5bc2e00645fd4e660506fd2b420225bc54225b35b322506bc4b0546fd4e70be,0x82828252e26282b755b72fd4e855fd4e926bce06fd4ea25526fd4eb5bcbc52525bad4bccdfd4ecfd4edfd4eefd4efbcb4b4f55f0cfd4f0fd4f1f0cd8bcfd124b,0xcd8fd4f2bafd403bafd46ebab4b4f26f0cfd4f3baf0cd8bcbcd8fd4f4b4b4fd4f5f0cfd4f6fd4f7fd4f8fd4f9f0cd8bcfd124bcd8fd4faf0cb4fd0c5f0cd8fd4,0xfbbcbcfd124d8d8bcbcd85b4bcd4ab7b71b410101fd4fc2e21fd4fd1b42210abccab01caab40fd4fe2e2bc21212522bc22bc2abc2b9bc12a2ab72e1b72e1a2a2,0x11b411fd4ff2fd50011fd50121abc1b9fd5022112b9b41abc1212101fd4d6fd4dc11003311b41001e0f2d1e30134310024214b614124231431e1b41e3fd5031e,0x1221e0f4012f121e0fd5042114bc114f06110efd0ba0e2ba0e223113b211b20e840e4fd505fd5060e540e040e12b10e1b3fd5070e4b00e2be31310e140e211fd,0x4d7fd4dd11f14fd4fc14411011b41e0b41e54f2d11b6fd5082fd50921f2dfd35f12a21a11f4b1e3b4211f402112114bc11b9f0611b41e3fd50a1e1f14fd184f1,0x4ba10fd50bfd50cf1401fd2b414414114f3411f34b64f2d4b6fd3601440baba121ba44ba1441144f3411f34b644b61b4b4141fd44cb4f1d121fd50d0121b31b3,0x12104f2d4b014b6fd50e0be11fd50fb41b41fd50d1fd5101fd5111fd512fd513fd514114f2d14fd5151e14fd51614f2d1b6141215fd4de112fd4fd1a1e12212b,0x411b42e111b5fd12511afd5172125e01221a1a2121e9221e3a1412e2fd2572121252e201b3205fd5182b5fd1252b5fd36112a2a2122ba22b32aba221422a2b52,0x11fd51911fd51a2f1211b321fd51b101b3101b5fd1251fd089fd51c21b412b42e1141b4c3fd51d1b5fd12511b4b42121b5014b5410205b4d4d41cd2b40b0ab4b,0xa1b410101fd51e2e01b4b310b5b44b014b5b40be2e2fd25821212522b322f122b5fd1262b5fd36212a2a212e0b322baa2b5211b411fd51f2f1211b321b5fd126,0x1b9fd5202112b9b41b5b412121105b4fd4d8fd4df1b45b40fd4feab6b61b410101fd5081b4b4abcbcb01d91fd5171b41d9585a1b65151155afd5215b9f065115,0x1b6a1ab61b48f4bb6ae211a11b411fd5221afd5231b9f061fd52411fd5251b9b41abc1e2a11a212fd4f32e1121e12e312b3212f1511b5b111af0a2e312e61121,0x1221e121221e022a24201b7fd4f4110b73311fd4b51001e40134310b62b7214b612a231431e1f402112114bc114f061e85b415b44e01b41b411b4fd50f1b4121,0x1b4b4f1d11fd5191b4114b41c0b4585814fba51fd2b65b4115b4511554fd1275c0fd36314418b412182b4811c3c044c01f40b41fd52611fd527114fd12714fd5,0x281b411b414b414b41c0141e0fd4b301b7fd4f51100331001e40134310021424221e2211fd128112f1214f06114bc141144b64341431e0b41e84fd529114f401,0x1fd52afd52b1fd4d9fd4e21c0fd4ff4e01fd3ce1e0fd50d11fd51a1fd51f114f401c0fd52241414124211b4b411fd52c11fd52d4fd52e14f401c0fd185c0f091,0x441c011f05c04f404c0fd3641441f0911f05c044c01fd52f11fd530114f4014fd531c014120fd4dafd4e3fd4e8fd4f61f842fd5000df4e0221f121f12221fd3c,0xf10101fd5102e0104f8d4b114afd5240f132e3f122f1222421212424f8d2fccfd3652e11242442e14a2421f12f5c21f1221f1224f8d2af1211fd52611fd52f14,0xf8d14fd5324fd53314f8d1015fd4f7110033110e011fd5112e011211b410010011fd534013431002125e03223a2121e0212e01e7f5c4141e0b411fd53511b311,0xb42512122a221e0b41e0fd1281e14bc11b9f06015fd4f8110b814110fd505011fd5132212b111b311b312b101b5b8110cb5115e01221ce11f051e02f121121e5,0xb61411b31fd5361b31fd53715151fd5381ce1f12f8d11fd53911fd53a14f5c1b6fd53b105fd4e4fd4e9fd4f91d55fd5010b84e01fd3d01fd5030fd506101fd50,0xafd512fd5141fd4b1f8c104f5c4b814b6fd5250cb5f565ce1451511554f5c5b6fd3661441441fd4b14f4b4b644b611fd52711fd53014f5c14fd53c4fd53d14f5,0xc110b9fd53ef06fd53f1f064f060be10fd4dbfd4e5fd4eafd4fa1f18bcfd5020c14e01fd3d110101fd5151fd4b2f0b1b11fd51c1fd5201b14b7fd5404f06bc4b,0x94b94bcbc4f06114fd54141f061f05f06b9f9dbcb914414114bc11f051441441fd4b24fd0ba4b911f0511fd52811fd5311fd53211fd53c1e305b4fd4ebfd4fb1,0xb45b40c14e01b410101fd516b9b4f06fd1131b4b41b11fd51d1b41b1585814515c3fd54254f065bc11bc5511514414b984e01b44fd0b84811c314fd54314f061,0x1b411fd5291fd53311fd53d14bcbc411c31e12ef0042e802e60202fd2b72e0b020242e60242e002ed4e12e1fd544264bd46b72e16b744bd62e10ef41200b00e3,0x20fc63424f2632e10e540ee40e040e12b10e1b3f500e734320e140e22034301fd2b72e23431fd2b831232e23434b61b032e0303223430343422341b33230344b,0x34340be13232232132e14332343e04243143e0433431323433432331302232202e032e032e032303034324303432302e8332322323232e44332232e242332e0,0x432e0322323223e34334343343232b22fd54512b3232e83443e044343b64b602202e00012432422b332422b10b5202e312e112e4332443432442334344fd5464,0xb3342fd547fd5482fd54922fd54a2e0344343434b6302fd544342024f8c34303034344303434302e2334342323434b644332434244f4b443323e343343433433,0x34303434b7347374344344343e04344374307b7347074f0b34303034344347fd108347b17e233434737e144337434744fd0ba47e13e174344334372e4421243,0x242324228f152b5242e712e112e344244343443232e044fd54b443384b634344304b7344044b43430303430343430344344fd109344b18e1433434b743434438,0xc48c444334434e1334e1fd0b848c48c4334334343343443443344343434fd54b3442e702fd2b920202e042e0b42e60202e04202efa1fd54c55fd54d2e1fd54e2,0x6b5bdb56fd54f22fd5502e06fd5515b5bd52e9b32e5b32e1b02ef911e12fd5522e11b5bd1b9fd5532e1b9fd5541b5bd12e2fd55521010fd54cbffd36712a2bf1,0xe0bf1e2211b3112231412232211fd55611b5b111bff0a1e40101e13131e20330512121251fd5570105e0fd4991a1fd5582121281e0b11e70101e3fd559113141,0x311b41e0221e0b3211fd55a0201220101b1f0a11b5b11e003302512122a1e2221e0b3211b432212231411b5b111d9f0a510105e081e0c31e50101e13131e2033,0x21fbb2a221e2211b3112201012202011fd55b1d9f0a11b5b11010fd54dfd129fd368fd49a1f021e0b21e50101e1fd55c113141311fd55d1e1033025121b32b3,0x2b3b3ba2e011fd55e1b311b3b3202b31b3b3fd1191b5b31b5b32e2fd25b212125202b3202fd54e2b5bb2b5fd36912fd4282fd49b2122b1b1d62b521e2fd55fb3,0xfd560202b310b31b5bb1fd08afd561142b3241fd562fd08afd5631b5bb1b5024b5420221fd5642ef601e12e112b3212011b5b111af0a2212b32e31e121221e02,0x2fd552a2a2e30fd565fd566fd567fd56820fd569b01fd2b92fd25c21212fd30a2e2ac52cafd36a1b022a022122a22a2122c522fd5522a2a2e1141b41b4142c52,0xb11c51fd56ac52010ac54b014afd56b0be1e12c51c51fd55fc5fd56021ac51c5fd56c21fd56d12c5c5fd56e1ac5121212e71e1212b32e112c5a1b510202ea12b,0x310202e01e023231e0220330e920e0b00e340e040e1b3fd1190e12b10ef11232132e10ebb30e431320e140e27f0afd56fd9f0a7d977f0ab1e0d9f0a11f0afd57,0x71f0a17d0d907f0a70f0af0a7e2fd25d71717fc27e207f71707fd54f17fd4297fd49c7177d0b17fd5537b17b1b11e17d011fd56171fd56c707fd46a1071fd57,0x117d0147fd4d0741fd5727d0fd553]) c l7 n7
  have l8_6:=lSF2 r_d_8_6 1444 r_x_7 (dH r_P 4836 128 [0x2e2fbc21212522b322fd55021252b5bb2b5fd36b128282122b1b18bab3fd57321b32b382b5211fd55911fd55c1fd56d22b311fd57411b311b5bb1fd08cfd5711,0x4b32241b32e0fd08cfd5751b5bb11b3b3f0721b324b52b52b5b31b5b312ef401e3211323112e012b32e112b4a1b5112b32e23221e022a332212fd5762e51e12e,0x312b3212411b5b111af0a2eb11211221e12b32212e31122a2a2205b4fd577fd5781b42b40b01bc2e1a41b410101fd5792e21b31b42210ab44b014ab40be2e2fd,0x2652121252e2afd12a2fd035fd36c12a2a2212e3a2a211b411fd55d2f1211fd56221afd12a1fd08dfd57221b41b32c3b41ab4121215c45c41fd266515f0afd57,0xa5d9f0a51155115501f58105fd5511c4fd42a1d9c4f0ac4fd49d11c4b1bbb11fd554b1e21f0afd57b1d9f0a1e2bb11fd56311fd56e101fd46b10b1e11f0a1b1b,0xbd901f0a10f0af0a11fd57511fd0b9141b4141b41bbfd5542e8fd2672e5fd30c2eadafd36d2e202e0fd57c20202e042e0b42e002e402e04202edfd57d55fd57e,0x2e1fd57f26b5dab56fd5802e16fd5815b5da52e10efd020e220e2232232e10ee20e540e040e12b10e12fd1160e732320e140e22e202e002ef7002ef80c52e1b4,0xfd5822e14fc72e0b12e3020224b02e10be1e12e2fd5832fd58421f0ff0f1f0ffd5852e1f0ffd5861f0ff0f12ee02e002ef811e12fd587202e002e1fd58821c3d,0xa1dafd5892b42e4c3b41c3da12e70be2e14b0202e10fd57d101bf13421211b3232100131131103302fd58a211bfbffd36e12a211bf1e2211211b5b111b9f161e,0x705101810011341e0b4311b3200100212110330512121251fd58b15e081a1ba212121181ef00221e0b321b9f1611b5b11e0b4232134212051018100131131103,0x302512122a1e1211211b5b111b9f165115e01181e90021211b320e0fd57e101b210011341e0fd51f311033021fbd2a221e2211b311221b9f1611b5b111f02fd1,0x2bfd36ff091e0f021ebb322b3fd1161022b3202fd57f2d5202b1b11b32201022fd583fd584142fd5881b3241024142025fd58c1b3212b32e0b3b32e01e2b5b31,0xb5b32e2fd2682121252b5bb2b5fd37012ce2ce212da2b521e2b5bb1fd08ffd58dfd08ffd58e1b5bb1107f161f1670707fd5807f18707b1b11fd3d770107fd585,0x147fd5891fd520747fd553d07f16fd58fb9f167b977b9b1e0b9f1611f16fd59071f1617d07e2fd26971717fd30d77fd31c77d017b97b97177b17fd5537d0b11e,0x17d011fd58d77117105fd5811f25508b1b11fd3d810101fd58610b9f161f16b90141b41b4141fd554bb58581fd26e515f16fd5915b9f16511551fd31d15bb1c4,0x818b98b981188b11fd554b1bbb11f16fd5921b9f161e2bb11fd58e1b1e0b911b11e106f720b760b70e0fd29764404606406fd32d0b7600b700b7fd3e700fd46f,0xc9b7626cdc924b7b746fd555fd58a60440c9b7006b40040b74b706fd5930fd594fd5950e0fd12c00b7446b00e1626b36b762006b74b0640b70be6b7460b744b7,0x6602b7240b70b74b6434fd596232113e14e0fd596ba442fd597424e0bd4e0fd59810104e53110bf11bf0330442e602e002eefd3e82e542eaf3e202e004e12e,0x1fd599244bd44fd59a242e0bc202e602e04202e14fd59b44bd42e10b7b7033fd5964210010113bf11bf03304b7844b6434fd59643411334e1fd59c4fd59d4a4e,0xfd12d4e0fd59e4e7a08d4acd804e0ab44040baf2d4082abc44a2ab3ab3a2a04e1a0a88a844fd2ba4884afd32e8a84fd12d4b9fd371aba44bafd470448a44ae2,0x44a44fd59f44fd59cafd5a04fd5a1fd5a24e0fd12d44fd5a3484a4fd5a444fd12d4a44a13131313344b03441313e04334585834b75343113511553434b634433,0x113811c343343443131334334313134334343310e74b00ef3134e0fd59c30e1b211b20e24031fc73410040ef101b7511bf010b74b61fd597fd59d11bff0511f0,0x51e1fc73143141e0211b5bf114fd5a51e4010113e0101e0330330e040b600303344b000404004303403030b70b7004b700340e2103010bf344fd5984fd59e341,0x13113bf11bf3440e0341fd5a5341bf004340014014031310efa034e0fd59f30e7b211b20e240040fd5a631fd1203410040ef1180804b70340103040e040105,0x400b634433113440044811c30330e1344fd5a73131034304344313104334014014004004003300f730f82004fd59300340bfbf0bf10e210300400b634424fd,0x5a0321bfbf1100131130330321bf34123440e2344b134040f131bf431bf13403430bf004340e140040433400fd5a8101fd5a91fd5aa13411b111b423211311fd,0x5ab11340e0134310b60fd59401010bf4b612fd5a1241bf11bf110032411b331412b101b5b8110cb011011bf001e03131e003300fd5ac101fd5ad1fd5ae341bb1,0xb3341bf431fd5af13403430b60f740fb4004fd59500340e210300400b6344fd5994fd5a23410401fd471311303303440e2344b834040cb004340e14004043340,0xe0b70400404344fd12e0440430340140440b70b7004b700340e2103010bf344fd59a4fd5a33410013113bf11bf3440e0341fd108341b1004340014014031312b,0x7211bf010b74b612821bffd5b011fd5b11e1f023241314211f0211b5b1114f111e4010113131e23310b6313400b70b7004b700340e3b7004001003010bf344fd,0x59b4fd5a4341001044031fd4b4134bf11bf34400344bb34040be0e0341fd109341b10044fd5b204040043400140140344010431310eef8f0eb3411b430fd5b30,0xfd5b40e220fd5b5811b20e340ef204031b43410e140e02fd5b60e1fd5b7fd5b80e2fd5b90e2b00e7cd0e020e840e0b40e020e0b30e2be0e2b00e2fd1b30e0fb5,0xe8b40e040e0fd32f0e0f0d0e2f8f0e2fd3720e1455465560ef205e10e1fd0980ef40b00eb3411b430fd5ba0fd5bb0e2fd5bc0fd5bd811b20e340ef204031b43,0x410e140e0f0dfd5be0e1fd5bffd5c00e2fd5c10e2f8f0e3fd5c20fd5c30e240b40f0d0fd5c400fd5c500f8f0fd3e900fd4724b4b44f0dfd557fd58bf0d044040,0x40f0dfd5c60fd5c7fd5c80e0f8f00fd5c94b44f0d0fd5ca44f8f00440eafd5b30e1fd5ba0e5434181b43802811b10e5434181b430e380fd5cb811b20e240e540,0x84040afd5cc00fd5cdfd5ce0e0fd5cf0e0f3f0e08d400acd008fa900aba0e28040fd3300a00f3f00fd3730e0ab00e1ba2448b4ab442a2ab3ab3a2004e100aba0,0xe1bafd473448b4ab444abaafd558abaaf8e004e1004040afd5d00fd5d1fd5d20e0f3f00fd5d3484a0fd5d444f3f00440ef00fd5b40e4fd5bb0eb3411b430fd5c,0xb0fc6811b20e340ef204031b43410e140e0f8efd5d50e1fd5d6fd5d70e2fd5d80e2f3f0e4fd5d90ba0e2b4040fd3310f8e00f3f00fd374ba00fd4734b4b44baf,0xd5dabaf8e04404040f8efd5db0fd5dcfd5dd0e0f3f00fd5de4b44b40fd5df44f3f00440e8381b4143480bab11180e920e1fd5bc0e3434181b4380fd5cb0e3811,0xb20e240e540840402200fd5e0fd5e10e0fd5e20e0bd0e02e10e2220e12b02e1b4f1d2e142e50024220e12200220e220202020020022fd3eb0e12e14fd49e2e1b,0x42e7002e040040402202fd5e30e0bd00fd5e42e10fd5e544bd00220e631b41340fd5cb0f3fb21180eefd5b50e4fd5bd0e940ef204031b43410e140e02fd5e60e,0x1fd5e7fd5e80e2fd5e90e2fc60e4220200fd3eb2b4fd44b24fd49e2e10420e3b404020200fc600fd37540402fd5ea0fd5ebfd5ec0e0fc600fd5ed2b4420fd5ee,0x44fc600420e21b43134040040b01341b430040ef51811b20efd140e0b00ef213411b430e3811b20e24031b43410e140ef50b10eddf0e4fd5c60e31b1b110e134,0x11fd52630fd5d00fd5db0e220fd5ea0e2b1031b11340b10fd5ef0040e240ecfd5f0040e240e1f130e2b10e31b218101341e0b4310f070e01040e5b80e1fd5c70,0xe341fd5d10fd5dc0020fd5ebb111b1010e21b10e210311fd5f131410102b10e11b30e2cb0e0b80e61b21b20b103411fd5f230f500f070040ef20b80e4fd5c80e,0x73411fd52730fd5d20fd5dd0e2fd5e30fd5ec0e340eb40e240e1cb0e2b80ef404fd5f30e0be0e4bb0ef50c10e4fd5c90e6fd4743411fd52830fd5d30fd5de0e2,0xfd5e40fd5edb111b10040e6b1fd5f00e34031fd5f434100b1d00e1fd5f5fd5f600585814fd26f51fd2bb5b4115b451fd33215b1511554b15b1fd37614418b411,0x8b481fd5591b1b18fd5f711b48844b11f02b41b111fd5f111fd5f8b411b41b414b114fd5f41b1211b4121b1e011b4124b414b11144b1141b1b414b110ef50c10,0xe4fd5ca0e93411b430fd5d40fd5df0e2fd5e50fd5ee811b10e540ec40e0fd12f0e24031b434100b1bb0e1fd5f9fd5fa0ef50fd5b60e4fd5be0e73411b43811b1,0xfd5cc0fd5d50e220fd5e60e340ef1031b1341040e2400b10f500e4fd5fb0e2b10ef30b00e4fd5fc0e73113811b10ba0fd5fd0e220fd5fe0ef503131040e2400,0xb10f500e4be0e2b00e31b2180e11341e0b431020e7fd5b70e1fd5bf0e341fd5cd0fd5d600fd5e00fd5e7811b1010e710311b431410101b10e5fd5ff0e0b10e61,0xb2180e33411b430b10b10ef30fd5b80e4fd5c00e73411b430fd5ce0fd5d70e2fd5e10fd5e80e340eb40e240e1fd6000e2fd1300e15fd6011b3001b3b2212b2ba,0x1b80e112141b11b4120e2b54140e0fd1b60f830e2105001b3005b100b100fd37710014114b1b11b31b3b1b10b5b5010101b1001b30e1b100fd5f5141b4141b10,0xfd5f91b5b10e014b540e0fd602b30b3fd603b3fd604b3b800b1b14b4b4404400fab0fd1eb0e2b40400fd13000fd378fd3ec00fd4754b4b4404404040e0fd1300,0xfd5f60fd5fa44fd1300ef60fd5b90e4fd5c10e53411b430e2fd5cf0fd5d80e2fd5e20fd5e9811b10040ef504004031b43410e0b00e3b1fd5fb0e1fd5fffd600,0x5b4406fd1b80f106040e0405404305fd3330f10500400b65ba325234340e1340e1343452345b33200344b034040be40043553655603303030640540e040043,0x53504334003302e2032302e033232232e23232e34332232e0432e23323430303234303432e032e032303234303e1223243e0433432323433432332304d44034a,0x88a43343443afd3348a43434b644b434303034343430323244b3fd60534e02b13034343044334434e13ae14334334334e03443e04334343434334343345fd1b9,0x5fd1ec1331311351155034305fd6065343b5b613313113c311c34ba323442433433433414314334303430334334314314323034343433431b44b533130343430]) c l7 n7
  have l8_7:=lSF2 r_d_8_7 1444 r_x_7 (dH r_P 5357 30 [0x105fd6071b4501b482128ba1b4bf1b4b114410b5b44b014b5b40be58581451511551b315f195b5fd0e55b5fd3791441411481b31c3f198b5b5b611b411fd6081,0xf1911b311b5fd0e514fd6091411414b41b5b41b51b5100341b4001b4341b4343440e0344b01d9341b434080800400fd2bf010300fd60a0040105100131130440,0x811c3340e1400400414014004334031310104040fd5a60e11fd3ce31340401341fd60830040eff1fd476b211b20ef20344fd5a7031013130e0131303430400b7,0x40010134401401404004008080103010500400b631b4134811c3033031310433400330e0341fd29c001fd3cf32123412341f19323440e2344b134040f130fd1,0xba0fd1ed0f19f190f19100400fd2bc010300400b61f19f1911001311303301f19431f1913403430b6340e1404040044fd60b04334011b413413421205101fd60,0xc1811311b411340e0134310b605101224110012b131411b332401b5b8110cb510105e0f0511f051001e0f19001e03131e003301b334341b105101fd60d1fd60e,0x1f19431fd60f13403430b600341fd29d001fd3d0341fd455343440e2344b834040cb0f750fd1ee00400fd2bd010300400b6100131130330340e1400400404334,0x344fd13100341fd29e001fd3d1341fd456343440e01b1341fd6093400fd61004004040440430340140440f760fd1ef00400fd2be0103010f0510401fd477311,0x3f0511f05340e1414f5efd60b01404313100341b4001b4341b434344344fd1320e01b1341b434080800400fd2c000fd61100400100301051001044031b413481,0x1c3004004340e14140140344010431310ef0040ea20e0cd0e8b00e040e0b30e020e0be0e2b00e3411461160e5b70ea1e10e1b70ec101ba0e01001fd612002200,0xfd6130e0bd0ea434130e11341e0f4031e10e11040e110e11101002002002200220e220202020020020e020e12e042e602202b00e12e14f902e1bc2e7020be2e1,0x4b00010102202fd6140e0bd00fd6152e10fd61614bd00220e3120e010e31001fd617001fd61800fd6190e0fd0d40e01fd61a0eb1341e0f4031e101040e343413,0xe010e11101008d4bad400bab01cd00800a0e2104010a00fd0d400fd37a0e01b00e11214121bc14121b31b312004ba4b0140ba0be10e11441144a11a04401010,0x1fd61b01fd61c0e0fd0d400fd61d1e10fd61e14fd0d400140e31010e010e41f0201200fd61f0e0fd0d70e841b211b2b211b20e010e7311fc73141311f0231410,0x10e71040e9fd6120e0fd6170e2400f02b10e0fd6200e2fd0d70efa03411fd52c3b211b20e740e931fc73410e140e240e920e0fd6180e2f02f070040e0fd6210e,0x2b10e9f020ee1f02f0213411fd52d30ed40e331f021340040e440e1b00eafd622004fd6230eefd6130e0fd6190e240e1fd61ffd6200e1d9fd6210ef203411fd5,0x2e3b211b20e340e331fd6243410e820e0fd61b00f02f070e240e0f130e2b10e5f020ee1f02f0210e13411fd52f30e2f02031f021340040e640e74010b10e11b2,0x1b2101341e0fd60830e01040e62010e010e11b30e12b100cb0e0b80e5141b211b20e0101f020e2311fd6253141010e2fd6260fd5ef0e11b21b20f0203411fd62,0x730040ebfd6140e0fd61c0e240e0cb0e2b80ef70fd4783411fd53030e740e740e1be0e2b00eafd6150e0fd61d0e240e1fd108fd1080e1b1d00ef204fd6230ef8,0x3411fd5313b211b20e340e331fd62834121424221e2211b3112b111bf14f1111b5b1141141b7010b74b641141f05fd62911fd62a1e0b41e201011313141e14f,0xd62b114fd13313310031340414141411b4b1121fc711f022b11fd62cbf4fd62414fd1331b7f59b7fd1f01441b21fd3351b2f02b711fd62db64fd1344b6fd37b1,0x441b21fd55c1b2f02fd62efd62f11fd51ffd630b644b61f0211fd62511fd63111fd608114fd13414fd628144b2141b6fd63214fd13410e8fd6160e0fd61e0e3b,0xe0e2b00e140e1fd109fd1090e1b1bb0efc03411fd5293c811c80e1fd6220e740e540e131fd62b34100fd6330f1300f130f13d9f13d0fd1350b1b10f13404fd63,0x40fd1bf0fd1f10d0d00d0b10e2fd2db04b1d0d0b1fd3ef00fd4794fd4c1fd5324d0d0cb4d0d0b14d040fd5f04fd60b00f770fd1f20bbbb0bbb10e3fd63500f13,0xfd2dc04b1bbbbb1fd3f000fd47a0f13f1304fd4c2fd5334bbbbcb0d9bbb10bb4bbbbb14bb00fd63600f1340404b1b10e1cd0e020e840e0b40e020e0b80ef704,0xd20ea4252e20ef2025520e1d20ef50311321122020e333110e32020e3400404c50fd6370e38d400acd0020020e2804020200c500fd37c0e0ab00e122448b4a,0xb44422ac5ac522004e100a0e12442a2422c52c52024040402c50c5fd6370e0c500fd63828420fd63944c500420e831232e20c50eb332e00e420e340040420fd6,0x3a0e32e10e2220e12b02e0b42e042e50024220e120020e2202020200200220e12242e7022040402202fd63a0e0bd00fd63b2e10fd63c44bd00220e21b21b20b1,0x31130b80b00040eff031130fd6370e2fd63a0ef0040e240e140ef9040ef91fd47b3113b111b10fd6380e2fd63b0e3b10e43131040e240d00cb00341b4001b43,0x21234340e1340e012341b43200344b034040be08080e2103010500400b610013113811c30330300300140140e0400431b43410433400330ef513113b111b10fd,0x6390e2fd63c0e9b10e640e93131040e240cb0cb10b815b30e1522b2225e10e05b5b8550fd63d11fd1c2511051b301b85e122b2100251150e351b852b805b5b85,0x50cbb255b2b22f04002b5b25e305b505b8b302fac0b820b80e0fd2a30505002b300b8200b800b85ba2e16cd5b80e122545b45b4540e25b8e022006b84b0540fd,0x63e0befd3f1002fd4a12522f0422fd58c202b50fd5a80502f0405b80e0b800fd63f25fd64052f040fd6415b5b8005202e112b32e1b22ba22b3b2b3b2b22b2e0b,0xdb2e0fd6420202e612e1b322b3210024212e0b120022b322b102b502e0b222b2b22b3b32c8b22b22b22e202e002ef60fd3f22ef30b120202e042e0b42e302e0f,0xd1162e002e0420fd5a9b2fd60cb22e1fd1362b2b2bdb2b2fd64322fd6442e0bdfd645b2b2bdbd2e2b2b32e11ab3212b322f4e88b2e0b9b2af03ab2b9fd6460fd,0x6470b2c2b3c2b2b2c81120014114b22b1b21b3b200b22b10b5b5011b2b31b3b31b3b2b22f03b2b22b2e0b3f4eb2c8b2b2c2c2b2208d420acd2e2b22fd2c12828,0x22fd33622f032af032b9fd37dab3c52e00a0b2b1a48b4ab48422abab3fd119a02ba2a0a4a4a0aba2a2fd47ca2a2e0bab32b32baa2a2fd5aa88b22f03b2b2fd13,0x72b9af03ab9fd64828f4e2b9fd649aaf0382a2a15151b2181e1b311b41e041e14b111b1fd64a01b81051fd64b5115e0fd4a31fd64c212b111b11e002011b11e7,0xb311b31e12410011b312b110cb11b5b80b114158581451511550b4b01b4105fd64db4fd64e51fd33715b154b15b1fd37e14414fd4a411b448ba121b48281fd55,0xe1b1b1844b11fd5ab11b411b11012101b111fc4114b114fd64f1b4b4141b114b114b414b11142101b4b1f5012b1b40be144b14b010b114115151b21b21e1b113,0x41e0b3331134314b601055115e0421241b211b220101e1f02331e232411b330012b110cb11b5b80311b33141e04331005fd63d1b3001b3b2fd6421b3b2fd6461,0xb1b11b61fd64a1b31b60e0b5b8b8b00f780fd1f30e2105001b3005d000fd65000cb1001b611b6b1d01b31b3b1d00b5b5010101d0b1d00e1b100b800d01b61b31,0xb61d00cb1b5fd6510e01b3b5b800b1e100b2fd63f1fd2a8001fd3d7b2fd6431fd46ab2fd6481b1b1141fd64f1fd609140e2fd6520cb00cb0cb0b8b80cb104fd6,0x53001cb00b1d00f790fd1f40e2104001fd33a00b1d010fd40701fd47d4114b1d01fd5611fd58db1d010101d0b1d00e1b1141fd654141d015fd6401b351b3fd64,0x41b3b31b1b1141b311b34144101b31b3b3f071b5b31b5b35fd1c75fd1f514515115501b3105fd6555b5bb5b5fd37f14414114b3fd6561b31b3b3fd657b6b5b5b,0x611fd5f111fd6251fd658b3fd659101b310b31b5bb14fd6541b1b14fd65a1b5bb1b5b30cb14b5b34b810e05fd6411fc0001fd3d8c8fd6451fd46bc8fd6491b1b,0x100c8fd65bcbfd65c1cb0cb0be141b41b4140e1f4f0fd1f60e3fd65d00cb0105001fd33c005bb10010cbcb04114b1bb1fd5631fd58eb1bb00fd65e00cb10101b,0xbb1bb0e1b14b8b8001cb00b1cb141fd65a141bb0b805b30e25fd65fb25b2fd660b2f04f0455fd6615fd66250b5b850fd6635b8b30b8f7a0b8b80b80e0fd2c205,0x500b800b85fd664b2f7c5fd665b2d55b80e1b2b1545fd2e05fd6665400b5b84b8540fd6670cbfd3f300fd47efd4a555fd5470b5b50fd5ac050e0b800fd6680f,0xd6695b5b80e15b3b81d5b3fd66a1b3b3fd66b1b3fd338fd339141fd66c1b31400b5b84b8140b30cb005b30b801b3b31b3fd66d1d2d211fd66e1b310b5b810b30,0xb80b800fd2700b800b8105fd31000b800b81001fd4a611fd5480b5b501010e0b800fd66f0fd6701b5b801b3b3105b3fd671fd6721d55b30b8b3b3fd1371b3fd5,0x83fd584141fd6741b31410b5b34b814b5b30cb15fd65f1b35b3b3fd6751b3e01c5c51e2b5b31b5b35f7b5ce1fd2715151155b5fd0b55b5fd3801fd408ce1ce11,0xfd549f3db5b5f3d1e2b5fd0b51f3dfd676f3dfd6771b5fd0b512b2b32b3b3fd6752b3b2fd678b2fd137fd6782e0b3b2fd679b3fd67ab2e0fd136b2b2fd67b2e2,0x2f7c202fd67c2b22fd2c32fd2de2fd3112b2fd1362d6fd3812b3b3fd3f4fd3f52b22fd47ffd4a92fd5382d62b22b2bb20b202b1fd67d42fd4c6fd67efd67f24,0xb2024b2420fd5adb2fd60db2e0fd136b2b2fd680c8fd681b2b2fd136c81b3b3202fd6822b3202b3fd1361b3fd55ffd560241b3fd684fd6852b31b34f5020b5b3,0x4b824b5b30cb25121b32b3e0fd6862e011fd6871b311b5b31b5b32e2fd2722121252b5fd1382b5fd38212fd42c2fd4aa212d62b521e2b5fd1381fd091fd688fd,0x91fd6891b5fd1381c2b2fd660b3fd66dc2b2fd136fd678b3b3b2fd678b3b3fd686b2f03f03f4eb2b3b2b2c2fd137c2b2fd68ac20fd68bfd68cc20b2d5c2fd1c,0xbc2cec2b2c2fd2c4c2fd2dfc2fd312c2c2fd137c2c2fd383b3e0b2b1b20b20b2bbb24fd68dfd68eb2fd537fd68f4b20c24c24b20cefd3f6b2b2fd480fd481cef,0xd4c5cefd54ac8c2c2c8fd5aeb2fd60eb2b2c2fd137c2b2fd690c8fd691c2c2fd137c815fd6611fd66e51b2fd6791fd687b21b1b11b341b31414414fc41b2fd69,0x25fd1d05fd1f81451511550fd693b81fd2e0105fd694fd695fd69654fc45b6fd38414414fd4ab11fd5394fd697fd6981fd4c61fd537fd699fd69ab644b61fd5a,0xf11fd60f11bb101b11014fc414fd69b1b3b34fd69c14fc41b2fd69d0cb144fc44b810144105fd69e1b3501b3b3fd69f1b3b3fd6a01b3fd658fd6591b3fc410b5,0xb34b814b5b30cb15fd6621b351b3fd67a1b3b31b3f19141b31b341b5b31b5b35fad5fd1f9145151155b5fd0e55b5fd38514414114b6b5b5b611fd5f211fd6271,0xb5fd0e514fd6a24fd6a31b5fd0e5115151b21b21f0241fc4434141b3413434b65fae5fd1fa1331301fd6a41034311353434b61331341fd6a51fd6a6343411fd5,0x3a3433434303430343343e04334344340cb34344b8303433430fd663b30b3fd67bb3fd68ad0e0b6fd692b3b6b8e00f7d0fd1fb0e2fd2e20b600fd6a700cbfd3f,0x700fd482b6fd4c8fd53bb60cbcb0b60b60e0b800cb0cbb6b6fd6a80cbbbcbbb0fd668fd66f0fd676fd680fd688fd690d0e04fd69bfd6a2400fd6a90cb00cb0cb,0xb8b80cb404fd6aa0f7e0fd1fc0e2fd2e304fd3f90fd40b0fd483fd4844fd4c9fd53c440400fd669fd6700fd677fd681fd689fd691bbe00cbfd6abcb0cb4fd69,0xcfd6a340f7f0fd1fd0e3fd6ac00cb0fd2e404fd3fa00fd4850cbcb04fd4cafd53d400fd6ad00cb40404b8b80bebe0c1c10c1fd1fe00f880c100c1b70b7fd3140,0xc10d20fd6ae0fd6af00b00bb00fd6b0b70b7fd3130fd6b10d2fd3fb00fd487b7fd4ccfd540b7d2fd56ffd58fd2b70fd6100d2fd6330fd652fd6a90d2fd6b2b7d,0x2b7fd1d6b7fd1ff4b7fd6b3b74fd313b744fd2c54b7b74bffd340b7bf4fd6b4fd6b54fd3fc44fd4884fd4cdfd5414bffd570fd590bf44bb4b044bebe4fd6b64b,0xf44fd5f344fd623bffd6344fd653fd6aa44fd6b74bf4b7fd6b24f11b74f114f114b1b14f11114fd6b741f111b1d040f11be1f1110f11f11fd6b8fd6b9b7fafb7,0xfd20014414114b11fd3411b1d0b701fd2e710fd6bafd6bb14414114b11fd5711b1d0fd6bcfd6bd1fd4d01fd520fd6befd6bf11fd5f411fd6281d011fd65411fd,0x6c0101fd6091014b1141b11b1b1144]) c l7 n7
  have l8_8:=lSF2 r_d_8_8 1444 r_x_7 (dH r_P 1199 52 [0x1182251541512252b115142e005b5f1155b5b15851e151b315251b421d75e0882525fd62df005fd6c155fd6c2b5fd6ba5252e05e26fd6c355b5f0055b4d76cd2,0xe15ba6fd2c650605fd6c4545b12e00225f0054206fd6c50be546f004b05022fb02d722d7626fd2c725b42d7522f002f00226f0026d782828252e262b52b755b7,0x2f0055fd65526b5f00b56fd6bb25526fd6c65b5f00525252828e22828e01e0441412e081b3182b12e08b5b5b61e181b31821b4a1b428fd62ef15b3fd6c788fd6,0xc8f20fd6bc8282e088b388b9fd6c9a8af208208d420acd22fb122ba2fd28a2fd2c8282822fd34322f152af202b9fd386ab4b4ababa0a0bafd6caa48b12e3abab,0x3f07a42ba2a0a4a4a0aba2a2fd48aa2b4ab42e0bab3fd5732b32baa2a2fd5b08fd5f78fd629fd62f2f15b3b3fd6562b9af20ab9fd6bd28b32b9fd6cbaaf2082a,0x2a2e4421212422b12e04228ba2b5282e7122122b32e41b48fd6302b3fd6cc88fd6cddafd6be2282e088288dafd6ce88d6bd8202e202e30202fd6cf2e0b12e042,0xe60242e002ef70fd3fe2e5b42e8fd5b188fd62a2e1fd6572bdd6bdd6bdfd6bf2e1bdfd6d08d6bd82e2fd6d1211bff1c11fd6c1bffd38712821bffd6c711fd6cc,0x1e2b1211f0212b11e04211011b5b111bff1111b41e3b311b411b41ea41bffd6d2114bf1f1cfd1dbf1cfd20110fd6d3fd6d4f1c01fd2c614414114bf1fd3441bf,0xe04bf4bffd3881bafd6d52fd6d6ba1214414114bf1fd5741bfe044bf1b4b4141bfb1b1121fd63101bf2b11bf14410104bf4b014bffd6d70be11fd5f8b41b41fd,0x6311bf1bf1fd658bffd659114bf14fd6c01411414fd6d814bf1bf14121424221e2f0211221211b3112b111bf14f1111b5b111f05010fd6c24b61f05fd6c811fd,0x6cd11b41e3b3101011b4113131e23310031340e920e0ba0e340e040e1b3f070e12b10e0be0e2b00efa03113b211b20e540e4b30e431310e140e2585814515c3f,0xd6d954f115d711d7551fd34515bb501b4105fd6c614414c38441b414fd54b81fd5751b1bb8fd6cb1b41b48fd6d014fd6da14f1111b411fd62b1bb11fd65a11fd,0x6d8101b4104b1b1411b1e214b1141b11b1b114458581b651511551b315bb5b5fd6db5b5f11501b4105fd6c31b681811881b31b1bb8b5b5b68fd6c91b41b48fd6,0xce11b411fd6321bb11b311b5fd6dc1b6f111fd6d2101b4101b6b11b61b1c3b41b5b111b1b1b51b511b6b6b5b1b1b00c10c10e2c1b70b7fd2fc0bebe0c10f2efd,0x3ff00fd48db7fd4d2fd542b70fd6ddfd6de0f2efd57afd591f2eb70fd6110e0fd28e00fd6dff2efd6350fd65dfd6ac00bbb7b0b00b7fd6d9b7f2e0fd6e00f2e0,0xfd1dc0fd20200fd28d00fd2ca0fd2e80400fd28e00fd6e10fd3470b1fd40200fd48e4fd4d3fd5434fd6e200fd6e3b1fd57bfd592b14fd5b2040fd6220bebeb1f,0xd6360fd65efd6ad04bb00b044fd6da4b1b1fd6e40fd6e5fd6e60]) c l7 n7
  have l8:=(LNa (LNa (LNa l8_0 l8_1) (LNa l8_2 l8_3)) (LNa (LNa l8_4 l8_5) (LNa l8_6 (LNa l8_7 l8_8))))
  have n8:526=r_d_8.length:=by decide +kernel
  have l9:=lSF2 r_d_9 526 r_x_8 (dH r_P 3048 23 [0x2b0c12b02d42d4d42c1f212c1c12c1c12c1f222e2f01b0c12b0c1f01f2f2b0b0f302f912f312f922e2bd2b02f93fd14b2f1af32f422f29f5ff432f44fd153f51,0x2f452b12f392f602b1bdbe2b0e02bef3af3bf52fd15b2f53fd15df54f612f01b0c1b0f01f552fd161f072f01fc9b0b0c1f012b02da2d4c12b0b0cdd42fd163cd,0xd42f46cdd42f94cdd42fd1662b12f962d42b1bdbe2b0e02be2b02d42b0cd2c12c12c12c12e2b0c12b0c1ba2ba2ba2ba2e2bd2b02fd168f97f98f632f64f65fcb,0xf662f17b0c1b0f17f472f67fd0f42f17fd172b0b0c1f172b02fd07c0c1f210c1c10b0c10b00f480c1f480c1040c1fcd0c1f0400c100c1fce00f68f9af9bfd179,0xfd17a0f1a0d4fcffd17cfd17df6a4fd17ffd1804f04f6bf6cf0404400b0b040f9c4fd1840f04fd1850f56f9d0e0c100f9e4f9f0fa04fd18b0fa1f04fd18db1bb,0xf57fa2fd190fa3fd1920b10be0c1b0bb0b00fd193bede4fd1944f040f4a44c1004400f48c1f6dd40f6efd198f290fd1990b0b0fd19af4c0fd19cfd19df3c0fd,0x19fd2b10fd1a0fa4fa50b10be0c1b0bb0b00fd1a3bede0c10c10b00f480b0c10c1c10c1fd1a40c10d200c100c1f6f00fa6fd1a7fa7f70fd1aad2f71f58d20b0b,0xfa80fd1aef72fd1b00d2f730f74fd1b30e0c100fa9d2faafd102d20fd1b6b0b0c100b0b00b0c1b0c1b0c1b0c1b0b0c1b0b0b7fabb7c1fabb0c1b0c1b0b0c1b,0xb0c1fd1b8fd1b9fd1baf75b7b4b4b7b7f76b4f44b4d4b7fd1bdf23f59fd1bff23b7b0b0b7b7b4b4b7b7f77b4fa0b4f3cb7fd1c1f23fd1c2facfd1c4f78f23b7,0xb0c1b0b7f79b0e0b7b4b7b4b7fd1c7b0b0c1b7b7b1b4f4fb7f7ab4b1b7f7bbedeb0e0c1b0bbb7beb7b0b0b7b7fabc14d4fd1cbfd1cc4f45f7cfd1ce4f4c4fd1c,0xf4fa14fd1d04b0b04b1fadf414f07f00b14faebede4b04c1b0bb4beb0c1f22b0c1c1b0c144c1fd1a44b0b7fabb0b0c1b0c1f7db0c1f00b04c14b0c1f7e44f7f4,0xfd1d6faf4f00fb0fb1f00b644b64e1f00fd1da4fd1dbfd1dc4e0c144fd1dd4f804f004fd1df44c14b644b62e2c1fcd2c1c12c1c12c1f7d2b0b12b02b12b1b12b,0xbb2b0c1fd1e02fd1e12f812fb222bb22fb322fd1e52f392d42fd1e6bb2b02f82fb4fb5f832bbb3b3fd1eb22fd1ecb3f57b3fa52fd1edbbb0bbb0bbfd1ee2b3f,0xd1efb32bb2f41b3f4fb3f072fd1f0bbfd1f1b0b0bbbb2b0b02b02b12beb0b02b0b3beb0bbbbbeb0beb0beb0c1bedeb0bedeb0beb0c1beb0beb0b0c1f2fb0c1c1,0xb0c1b0c1b0c1b0c1b0c1b0bbfd1f2fd1f3fd1f4fd1f5fd1f6fd1f7fd1f8fd1f9bbfd1fafd1fbbbfd1fcfd1fdfd1fefd1ffbbfd200fd201fd202f85bbbbfd204f,0xd10ebbb0b0fd205fd206fd207fd208b0b0fd209c1bad4b0b0f30b0b0bab0fceb0f6fb0fd1b8b0f7eb0fd1e0b0c5b0b0fd11db0b0fd1f2baf86fd13bfb8fd20cf,0xd13cbafd20dfd20efd20fbafd210fd211fd212c5b1fd213fd214bafb9c5b1babeb0fd11db0bbb0b0dbfd216bedefd217fd218fd219baf86fb8fd20cbafd21afd,0x21bbafd21cfd21dc5fd21ebac5bab0b0dbfd21ffd220fd221fd222c5fd223fd224fd225fd226c5dbb0fd11db0dbfd227c5fd228fd112c5dbfd229b0b0fd11ddb,0xc5b0b0c502020e2b00f1a0b00fd22a0fd1b904020200fd13d00fd1f3fd217fd218fd2190fd22b2fd22c2fd13cfd22c42fd22d2e202400fd13bfd22b40402fd22,0xe0fd22ffd2300e0fd13d00fd2314fd2320fd2334fd2340fd2352fd236b1bb0fd2372fd238fd239fd23a0b10be0b00b00be2fd23b420fd23c44fd13d004200b00,0xfd23d0d40b0baf86fd11d0fd22bfd13d0fd23e4fd23f0fd2404fd2410b1fd242fd243fd244fd2450fd246f03fd247b1bb0be0b00b00be0f910ba0e2fd1ba040f,0xd1e10f0300fd13b00fd1f4baf860fd22bfd248fd249fd24a4fd24bba4bafd24cbaf0304404040f03fd24d0fd24efd24f0e0fd13b00fd2504fd2514f030fd2524,0x4fd13b004402b02fd2532f292b02fd22cfd13dfb8fd20cfd11d2fd254fd255fd256fd257fd2582fbafd25afd25bfd25cfd25d2b12fd25e2fbb2b12bebdfd13cb,0xbb2b0bdfd260bede2fd0f822fd0f822f682fa62f752f7f2e2bdfd13c2bdfd1f5fb8fd20c2fd22cfd248fd249fd24afd261fd2622fd2632fbc2e1bd2bd2fd265,0xfd266fd267fd2682fd269fd26afbdfd26c2bebdfd13cbdbefd26d2fd26efd11c2befd26fbdbdfd13cbe2bd2f0f4b0b7fd270b7b04d4b7f31b7bab744fd1a74b7,0xb74b7f81b7f15b64fd13e4b6fd1f6bafd271fd1234fd20d4fd2724fd23e4fd2734f88fd13f4b1fd275fd276f41f414f07f15fd277b1bb4be4b04b04bebafd21a,0x44fd261fd262fd278fd279fd27abafd2714f88bafd27bbaf15b644b644fd27c44fbef15fd27e4fd27ffd2804e0fd13e44fd2814fd2824f154fd28344fd13e4b6,0x44b62e2fd17f2fa72b42fd1d62b02f442b02fd2842e2bdfd1402bdfd1f7fd21b2fd24b2fd278fd279fd27ab4fd2852fd2862fd13ffd2862e1bd2bd2fd287b4b4,0xfd288fd289fd28a2fd2332fbafd28bfd28c2fd28dfd28efd28ffd2902f0bbdfd140bdf0bfd291b4fd123fd2852b4fd11f2f0bfd292bdbdfd140b42b12fbf2fd2,0x942b1bdfd295bede2b0bdfd140b0bb2be2bd2dabcb0fd296fd297fd298fd299b4d4bcfd29ab0c1bafd271fd13eb4fd210fd29bfd29cb4fd240fd29dfd29eb4fd,0x285fd140b4b1fd29ffd2a0b4fd2a1f12b1b4bebcfd123b0bbbcb0f06fd2a2bedebcf92bcbabcfd180bcf70bcb4bcfafbcfb2bcf12bcbcfd123bcbcfd1f8bafd2,0x2dbafd263bafd271b4fd285f26e0bafd2a3baf12babcbcf06fd2a4b4fd2a5b4f89fd2a7f12fd2a8fc0fd2aafd2abf12f06bcfd123bcf06fd2acf12b4fd128b4f,0x6fd2adbcbcfd123b4f06bcbcf062b02fd2ae2f452b02fd286fd1402fd2544fd2af2fd2354fd2b04f88fd13e2b12f412f072b12be4b02b04be2e242fd1aa2b72,0x42e24fd13f2b6fd1f9fd21cfd21d242fbc4f882fd286f26e02e1b62424e12fd2b14fd2b2fd2b3244fd13f44fd2b42fd2b5424fd2b644fd13f4242b62e2f6b2f7,0x12f592fb02e2b02f392b02fd2b72b1bb2bdfd1fafd21e2fd24c2fd27b2fd2a322bbb12fd2b82b12b1b1bd2b12fd2b9fd2bafd2bbfd2bc2bbb3b3fd2bd2fd2bef,0xd2bf2fd2372fbbfd2c0fd2c1bbb1bbb1bbfd2c22b3fd2c3b32bbfd2c4f412fbf2f07fd2c5fd2c6bbfd2c7b1b1bbbb2bbfd2b82b12b1bdbe2b0b1b02be2b02fd2,0xc82d42b02b1b1b3fb92fd2c9b3fd2462fd2cab3f072fd2cbb3fd2a12f412fd2b8bbdabe2b0b1b02be2e2f6c2f582fd1bf2fb122fb322bb2b1bb2f36fd1fbba2b,0xa2ba2ba22b12fd2b82bbb1da2b12fd2ccfd2cdfd2cefd2cf2bbb3b3fd2d02bbb1bbb1bbfd2d12b3b32bbfd2d2b1b1bbbb2b12b1b7f3ab7fd1684b0b7fd2d3b7b,0x4f4cb744fa84b7b74bff82b7bfb64fd1314b6fd1fc4fd20dfd2d4fd2d5fd2d6fd2d74fd254fd21f44fd2654fd287fd2a44bffd2b9fd2ccbfb644b64f8afd12f,0x4fd2d9fd1414b1fd2daf414f07bfb14be4fd131b0bb4b04fd2dbbede4fd2dcfd2dd4f8a4fd2d9bffd2de4fd2dffd2e04e0fd13144fd2e14fd2e24bf4fd2e344f,0xd1314bf44bf0f3b0f9700f9c00fd1ae0b4040b0fd2e4c10fa00b00fd2e5fd2e6fd2e70fb40b100fd13200fd1fdfd22000fd2664fd27cb4b4fd2a54fd2e8fd2e9,0xfd2eafd2eb0fd2330fd240fd2ecfd2edfd2eefd2efb1fd2bafd2cdb104404fd2dcfd2dd4fc10fd2f10fd141fd2f1b1fd2f20fd2f3fd2f40e0fd13200fd2f54fd,0x12ffc14b4fd2f64fd120b10fd2f744fd1320b1fd2f8b1bb0fd2f9fd2fafd2fbfd2fcfd2fd0b10fd2febede0b00fd132b0bb0be0440b4b04fd2ffb4f3c4b0b4fd,0x2104fd300b4fba4fd3014f8afd1314fc1fd132b4b14fd302b4fd3034b14be4fd12fb0bb4b04fd304bedef10f52f10f98f104fd1844f72fd1b04b4b44f19fb5f1,0xf19b64fd12f4b6fd1fefd22144fd2674b4b44f19fd2bbfd2cef19b644b64f8a4fc14fd305fd306f19fd3074fd308fd3094e0fd12f44fd30a4b44b44fc244fd1,0x2f4b644b60b00fd30c0fa10b00fd23efd30dfd30e0fd235fd30ffd3100fd2f1fd1324fd2d9fd1310b1fd311fd312f41f410f07f02fd313b1bb0fd314bede0b00,0xfd141b0bb0be0fd15b0f630e2b7040f830f0200fd14100fd1fffd22200fd2684fbefd288f89fd2a74f02fd2bcfd2cff0204404fd2d90fd2f14fd305fd306f02f,0xd3150fd316fd3170e0fd14100fd3184fd319fd31a4fc7f020fd31b44fd14100440dff53dff64b1bbbbdfbbb1dffd185dff73dffd1c2dffd1dadfb1bbb1dffd20,0xb1bbbbb1fd223fd22efd24dfd269fd27efd28dfd2a8fd2b1bbb1b1bbe0fd135b1bbbbb1bbbbb1b1bbb1b1bbfd2defd2f2fd307fd315bbb1bbb1bbfd31cbbfd3,0x1db1b1bbbb0fd15d0f650e2fac040b30b10b00f570b00fd31e00bb00fd201fd22400fd26a4fd28efc04b1b3b3b1fd31ffd3200fd2370fd246fd321fd32204404,0x40b1bbb1b3fc30b10b1b100bb00fd3244b34b14f410fd2f90f074fd3250fd32644bb0b3bbfc3fd13504400be0b00b00beb8b0fd327fd328b3fa5b8b0b3fb9fd,0x329fd32ab3fbbfd32bfd32cb1e0b3f07fd32dfd32eb3fd303fd32ff41b3fc3bbb3beb8bbb0bbb8b0cbfd330bedeb8f54b8fcbb8f56b8f74b8fd1c4b8fd1dbb8b,0x8b3fd1ebb8b8b1bbb8b8bbb8b8fd202fd225fd22ffd24efbdfd27ffd28ffd2aafd2b2b1bbb3fd2bdb3fd2d0b1bbcbb8b8cbfd2dffd2f3fd308fd316b1bbb1bbb,0x3fc3b1bbb1cbb8bbb8cbfd331b1bbb3fd332b3f50b1bbcbfd333b8b8bbcbb1cbb8e1b1cbb8fd334fd335b8fd336fd337fd338fd339bbe0f50fd33afd33bfd33c,0xcbb8fd135b8cbfd33db8f61b8f66b8f9db8fd1b3b8f78b8fd1dcb8b8fd135b8b8f85fd226fd230fd24ffd26cfd280fd290fd2abfd2b3cbb8b8cbfd2e0fd2f4fd,0x309fd317cbb8fd135b8cbfd33ecbfd33fb8b8fd135cbbedefd340bedec1bedebedebbe0bededebedefd341bededebed0dec1f55c1f47c1f9ec1fa9c1f79c1fd1,0xddd0fd1eec1d0fd227fd231fd250fd26dfd281fd291fd2acfd2b4d0fd2c2fd2d1d0fd2e1fd2f5fd30afd318d0fd31cfd324fd331fd33ed0d0fd342fd108d0d7f,0xd161d7f67d7fd194d7faad7b4d7f80b1b3fd1efd7b1bbd7b0b4f4fd7b0fd343fd344d7b1bbb1d7fd204fd228fd23bfd251fd26efd282b4b4fd2b5b1b3fd2c3b3,0xb1bbfd345fd346b4fbfb4fd2a1fd347fd348bbb1b1bbfd2e2b4fd2f6b4fd319fd31ab1bbb3b3fd332b1fd349fd34ab4fd2f9b4fd303fd34bfd34cbbb1bbb1bbf,0xd342b1bbb1b3f07b1e2bbfd34db1b1bbb4b3bbf07b1e1bbfd34ebedeb1b0b1bbb0bbb4bec1fc9c1fd172c1f4ac1fd1b6bedefd34fc1bedec1fd1c7c1fd1dfbbf,0xd1f1c1bbfd229fd23cfd252fd26fbededebefd283fd292fd2adfd2b6bbfd2c7fd2d2bbbedefd350debedefd2e3fd2f7fc2fd31bbbfd31dfd326fd333fd33fbbe,0x1bedebebbbbfd34dfd109bb]) c l8 n8
  have n9:29=r_d_9.length:=rfl
  have l10:=lSF2 r_d_10 29 r_x_9 (dH r_P 66 51 [0xc1f21c1f22c1f2fc1f30c1f91c1f31bbf92c1bbc1bbfd142bbc1f93fd14bf1af32f42f29f5ff43f44bbfd153f51bbdebbbbdef45f39f60f3abbf3bf52fd15bf5,0x3bbdebbfd142bbdefd15dbbf54f41bbdef61bbbbfd142debbe1]) c l9 n9
  exact lSr2 r_B l10

def T_raw:=3976722314836320992
def wit:Circuit:=⟨[⟨.not,[1]⟩,⟨.or,[0,4]⟩,⟨.and,[6,7]⟩,⟨.and,[0,3]⟩,⟨.or,[9,2]⟩,⟨.and,[3,5]⟩,⟨.or,[10,11]⟩,⟨.or,[6,3]⟩,⟨.or,[13,4]⟩,⟨.and,[14,10]⟩,⟨.not,[15]⟩,⟨.or,[8,16]⟩,⟨.and,[17,12]⟩],18⟩
theorem wit_legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxHeartbeats 0 in
theorem wit_ok:∀ x:Fin 6 → Bool,wit.eval (List.ofFn x)=fO T_raw x:=wOK wit_legal (by decide +kernel)
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) 13:=⟨wit,wit_legal,by decide,wit_ok⟩
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) t):13 ≤ t:=by
  by_contra! hlt;exact tS2 (T:=T_raw) (Tp:=r_T) (V:=13) (p0:=40) (p1:=44) (p2:=60) (p3:=62) (by decide +kernel) (by decide +kernel) r_B (by change Lw true r_R r_T 11;exact r_L) h hlt
end PEqualNP.Outside.V_meta_127052__k13
theorem PEqualNP.Outside.V_meta_127052__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3976722314836320992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3976722314836320992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127052__k13.upper, PEqualNP.Outside.V_meta_127052__k13.lower⟩
