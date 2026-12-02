import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127144__k13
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
def y1:=0xffff0000ffff0000
def y2:=0xaaaaaaaaaaaaaaaa
def y3:=0xcccccccccccccccc
def y4:=0xff00ff00ff00ff00
def y5:=0xffffffffcccccccc
def y6:=0xffffffff00000000
def y7:=0xffffccccffffcccc
def y8:=0xffff0000cccc0000
def y9:=0xff000000ff0000
def ya:=0xff000000ff000000
def yb:=0xaaaaaaaa88888888
def yc:=0xf0f00000f0f00000
def yd:=0xaa00aa00aa00aa
def ye:=0xf0f00000f0f0
def yf:=0x3333000033330000
def yg:=0x3030303030303030
def yh:=0xffff0000cccc
def yi:=0xeeeeeeeeeeeeeeee
def yj:=0xff00ffffcc00cccc
def yk:=0xff00cc00ff00cc
def yl:=0xaaaa0000aaaa
def ym:=0xf0f0c0c0f0f0c0c0
def yn:=0xfffff0f0fffff0f0
def yo:=0x5555555544444444
def yp:=0x5555000055550000
def yq:=0xf000f000f000f0
def yr:=0xf0f0f0f0c0c0c0c0
def yt:=0x8888888888888888
def yu:=0xaa00aaaaaa00aaaa
def yv:=0xcc00cc00cc00cc
def yw:=0xff000000ff330000
def yx:=0xff00cc00ff00cc00
def yy:=0xff00ff00cc00cc
def yz:=0xaaaa0000aaaa0000
def yA:=0xaa00aa00aa00aa00
def yB:=0xf0f0f000f0f0f0
def yC:=0xcccc0000cccc
def yD:=0xffffff00cccccc
def yE:=0xffffaaaaffffaaaa
def yF:=0xff000000cc0000
def yG:=0xaaffaaaaaaffaaaa
def yH:=52982716575792
def yI:=0xfcfcccccfcfccccc
def yJ:=0x5500550055005500
def yK:=0xa0a0a0a0a0a0a0a0
def yL:=0x5050505050505050
def yM:=0xff000000cc000000
def yN:=0xff000033ff0000
def yO:=0xa0a0a0a0a0a0a0a
def yP:=0xc0c0c0c0c0c0c0c
def yQ:=0xc0c0c0c0c0c0c0c0
def yR:=0xff00ff00cc00cc00
def yS:=0xffffffffffff0000
def yT:=4294901760
def yU:=0x3333333300000000
def yV:=0x55ff000055ff0000
def yW:=0xf0f00000c0c00000
def yX:=0xf0f0f000c0f0f0
def yY:=0x5555444455554444
def yZ:=0xffffff00ffffff00
def y00:=0xfff0f0f0fff0f0f0
def y01:=0xf030f000f030f0
def y02:=0xaa00aa22aa00aa22
def y03:=0x5555000077770000
def y04:=0xffcccc00ffcccc
def y05:=0xff000000ff00
def y06:=0xeeee0000eeee
def y07:=0x5500555544004444
def y08:=0xff00fff0ff00fff0
def y09:=0xf000f000f000f000
def y0a:=0x55ff555544cc4444
def y0b:=0xfff0fff0fff0fff0
def y0c:=0xa000a000a000a0
def y0d:=0xff00ffffff00ffcc
def y0e:=0xf0fffff0c0ccccc
def y0f:=0xccccc0c0ccccc0c0
def y0g:=0xaa00aaaa88008888
def y0h:=0xffcccc33ffcccc
def y0i:=0xffffcccccccccccc
def y0j:=0xffccffccffccffcc
def y0k:=0xffaaffaaffaaffaa
def y0l:=0xff00ccccff33cccc
def y0m:=0x3333333333330000
def y0n:=0xf0f0f030f0f0f0
def y0o:=0xaf00af00af00af00
def y0p:=0xf0f00000f0f03030
def y0q:=0xcccc0000cccc0000
def y0r:=0xaaffaaaa88cc8888
def y0s:=0xff50ff50ff50ff50
def y0t:=0x5555444477774444
def y0u:=0xaaffaaeeaaffaaee
def y0v:=0xccccccccffffcccc
def y0w:=0xaaaa8888aaaa8888
def y0x:=4294945450
def y0y:=0xcc00cc00cc00cc00
def y0z:=0xccffccccccffcccc
def y0A:=9570295239278626
def y0B:=0xcc0ccc0ccc0ccc0c
def y0C:=0x5050505070707070
def y0D:=0x3030000030300000
def y0E:=0xffff00ccffff00cc
def y0F:=0xff000f00ff000f00
def y0G:=0xcccceeeecccceeee
def y0H:=0x2222222222222222
def y0I:=0xff330000ff330000
def y0J:=0xff00ff33cc00cc00
def y0K:=0xffffeeeeffffeeee
def y0L:=0xc0c0f0f0c0c0f0f0
def y0M:=0xfcfcfcfcfcfcfcfc
def y0N:=0xff55f050ff55f050
def y0O:=0xaaffaaaaaaeeaaaa
def y0P:=0x5555ffff4444cccc
def y0Q:=0x50ff000050ff0000
def y0R:=0x4444444444444444
def y0S:=0xff00ffccff00ffcc
def y0T:=0xcccc4444cccc4444
def y0U:=0xff00aa00ff00aa00
def y0V:=0xff00aa00ff00aa
def y0W:=0xff000000ff003300
def y0X:=0xccccfcfcccccfcfc
def y0Y:=0xaa00aaaa8800aaaa
def y0Z:=0x5555000044440000
def y10:=0xfafafafafafafafa
def y11:=0xa000a000a000a
def y12:=0xaaaa2222aaaa2222
def y13:=0xaaaaa0a0aaaaa0a0
def y14:=0xf0f05050f0f05050
def y15:=0xf0303000c03030
def y16:=0xffffaaaacccc8888
def y17:=0xffffaaaaffff8888
def y18:=0xeeeecccceeeecccc
def y19:=0x5555555555550000
def y1a:=0xffff0a0affff0a0a
def y1b:=0xfff0f0f0fcf0f0f0
def y1c:=0xff33ff00cc00cc
def y1d:=0xff00aaaaff00aaaa
def y1e:=0xaaaa0000bbbb0000
def y1f:=0xe0e0e0e0e0e0e0e0
def y1g:=0xaaffaaaa88ff8888
def y1h:=0xaa00aaaaaa22aaaa
def y1i:=0xfff0fcf0fff0fcf0
def y1j:=0xeecceeeeeecceeee
def y1k:=0xa0aaaaa0a0aaaaa
def y1l:=0xffffffffffffcccc
def y1m:=4294954188
def y1n:=0xff003300ff003300
def y1o:=0xaaaa0a0aaaaa0a0a
def y1p:=0x55ff555544ff4444
def y1q:=0xbabababababababa
def y1r:=0x3300330033003300
def y1s:=0xccfcccfcccfcccfc
def y1t:=0xf030f030f030f030
def y1u:=0xaa00eeccaa00eecc
def y1v:=0xaaaaeeeeaaaaeeee
def y1w:=0x55ff55ff44cc44cc
def y1x:=0xf0f01010f0f01010
def y1y:=0xee00eeeeee00eeee
def y1z:=0xf0f00003f3f0000
def y1A:=0x55ff44cc55ff44cc
def y1B:=0x5050f0f05050f0f0
def y1C:=0xffffeeeecccccccc
def y1D:=0xffff3030ffff3030
def y1E:=0xcccccc00cccccc00
def y1F:=0xaa00aa88aa00aa88
def y1G:=0xa0a00000a0a0
def y1H:=0xff00f000ff00f000
def y1I:=0xff00f000ff00f0
def y1J:=0xffff5050ffff5050
def y1K:=0xaaaafafaaaaafafa
def y1L:=0xf0000030f03030
def y1M:=0xaaffaaaabbffaaaa
def y1N:=0xffffff00ffcccc
def y1O:=0x50ff505050ff5050
def y1P:=0xddddccccddddcccc
def y1Q:=0xfafaaaaafafaaaaa
def y1R:=0xa0a00000a0a00000
def y1S:=0xc4c4c4c4c4c4c4c4
def y1T:=0xffccccccffcccccc
def y1U:=0xffff0c0cffff0c0c
def y1V:=0x888800008888
def y1W:=0xa0a00000a0a
def y1X:=0xff00ffaaff00ffaa
def y1Y:=0xddddccccffffcccc
def y1Z:=0xccffccccffffcccc
def y20:=0xaa00aa00aa22aa22
def y21:=0xaaaaffff8888cccc
def y22:=0xffccccccffffcccc
def y23:=0xafaf0000afaf0000
def y24:=0x5555aaaa5555aaaa
def y25:=0xf0f0f0f0f0f00000
def y26:=0x7070707070707070
def y27:=0xaaa0aaa0aaa0aaa0
def y28:=0x22a222a222a222a2
def y29:=0xaaffaaee88ff88cc
def y2a:=0x5500000055110000
def y2b:=0x55ff000077ff0000
def y2c:=0x50ff40cc50ff40cc
def y2d:=0xf0f0f000c0c0c0
def y2e:=0x5500550077007700
def y2f:=0xff00cc33ff00cc
def y2g:=0xaaff0000aaff0000
def y2h:=0xffffffffaaaaaaaa
def y2i:=0xa2a2a2a2a2a2a2a2
def y2j:=0xc8c8c8c8c8c8c8c8
def y2k:=0x88008800880088
def y2l:=0x44cc44cc44cc44cc
def y2m:=0xaa00aa0aaa00aa0a
def y2n:=0xffffc0c0ffffc0c0
def y2o:=0xccccc4c4ccccc4c4
def y2p:=0xaaffaaffaaeeaaee
def y2q:=0xffffeeeeffffcccc
def y2r:=0xff00cc00ff33cc00
def y2s:=0xf0f0c0c0c0c0c0c0
def y2t:=0xff00ffffff00cccc
def y2u:=0xeeee0000eeee0000
def y2v:=0x4c4c4c4c4c4c4c4c
def y2w:=0xecececececececec
def y2x:=0xf000f000f000f00
def y2y:=0xccecccecccecccec
def y2z:=0xcc4ccc4ccc4ccc4c
def y2A:=0xc0ccccc0c0ccccc
def y2B:=0xcccc00cccccc00cc
def y2C:=0xccc0ccc0ccc0ccc
def y2D:=0xfff00000fff00000
def y2E:=0xaaccee00aaccee
def y2F:=0xaa88aa00aa88aa
def y2G:=0xff00eeeeff00eeee
def y2H:=0xaaffaaee88cc88cc
def y2I:=0x55ff55dd44cc44cc
def y2J:=0xff00ffeeff00ffee
def y2K:=0xaaaaffffaaaaeeee
def y2L:=0x5500555555005544
def y2M:=0xffff0f0fcccc0c0c
def y2N:=0xddffccccddffcccc
def y2O:=37529424241186
def y2P:=0xf0f00000c0c0
def y2Q:=0xf0f0f0f00000f0f0
def y2R:=0xff00ff00ff0000
def y2S:=0xff0aff0aff0aff0a
def y2T:=0x2a2a2a2a2a2a2a2a
def y2U:=0xff33ff00ff33ff00
def y2V:=0xff30ff30ff30ff30
def y2W:=0x22aa22aa22aa22aa
def y2X:=0x30f030f030f030f0
def y2Y:=0xfafa0000fafa
def y2Z:=0x880c8c00880c8c
def y30:=0xaa0aaa00aa0aaa
def y31:=0x55ff50f055ff50f0
def y32:=0xf0f0fafaf0f0fafa
def y33:=0x88888c8c88888c8c
def y34:=0xc0c00000c0c
def y35:=0x5500000077330000
def y36:=0xfff0f0f0fff3f0f0
def y37:=0x55ff000055dd0000
def y38:=0x50f0505070f07070
def y39:=0xaaffaaff88cc88cc
def y3a:=0x5555101055551010
def y3b:=0xf0f3f3f0c0c0c0c
def y3c:=0xaa00aaaaaa00aa88
def y3d:=0xff00fff0cc00ccc0
def y3e:=0xeeffeeeeeeffeeee
def y3f:=0xe0eeeee0e0eeeee
def y3g:=0x1111000011110000
def y3h:=0xffffaa00ffffaa00
def y3i:=0xffaa0000ffaa0000
def y3j:=0x3333222233332222
def y3k:=0xffffaaaa00000000
def y3l:=0xff005500ff005500
def y3m:=0xa0a0f0f0a0a0f0f0
def y3n:=0xbbbbaaaabbbbaaaa
def y3o:=0x8888aaaa8888aaaa
def y3p:=0x5555555555005500
def y3q:=0xffffffff0000f0f0
def y3r:=61680
def y3s:=4042322160
def y3t:=0x5454545454545454
def y3u:=0x808080808080808
def y3v:=0xf4f4f4f4f4f4f4f4
def y3w:=0xa8a8a8a8a8a8a8a8
def y3x:=0xffa0ffa0ffa0ffa0
def y3y:=0xffccff00ffccff00
def y3z:=0xc000c000c000c0
def y3A:=0xcccccc00cccccc
def y3B:=0x3333330033333300
def y3C:=0xffddfcdcffddfcdc
def y3D:=0xfffffafafffffafa
def y3E:=0x5555505055555050
def y3F:=0xf0f0fcfcf0f0fcfc
def y3G:=0xaaffeeee88ffcccc
def y3H:=0xaaffeeeebbffcccc
def y3I:=0xbabababab8b8b8b8
def y3J:=0xf0000030f00000
def y3K:=0xfafaeaeaf8f8c8c8
def y3L:=0xff50ff50ff70ff70
def y3M:=0xaf00af008f008f00
def y3N:=0xaa00aa2288008800
def y3O:=0xf0fcccc3f3fcccc
def y3P:=0xaa002222aa002222
def y3Q:=0xff00fff0cc00fcf0
def y3R:=0xf000f0f0c000f0f0
def y3S:=0xafafafaf8c8c8c8c
def y3T:=0xffaaffaacc88cc88
def y3U:=0xff00aa00ff33aa22
def y3V:=0xff003030ff003030
def y3W:=0x5050707050507070
def y3X:=0x55ff444455ff4444
def y3Y:=0xffaaffaaff88ff88
def y3Z:=0xff00ccccff00cccc
def y40:=0xf000f0f0c000c0c0
def y41:=0xffaaaaaaffbbaaaa
def y42:=0xf0f0a0a0f0f08080
def y43:=0xfafaaaaaf8f88888
def y44:=0xff00ff30ff00ff30
def y45:=0xf0f03030f0f0
def y46:=0xf0f0a0a0f0f0a0a0
def y47:=0xffff5555ffff4444
def y48:=0x5050000050500000
def y49:=0xfffffffff0f00000
def y4a:=4042260480
def y4b:=0xffaaaaaaffaaaaaa
def y4c:=0xffffffffff00ff00
def y4d:=4278255360
def y4e:=0x3232323232323232
def y4f:=0xb0b0b0b0b0b0b0b0
def y4g:=0x88aa88aa88aa88aa
def y4h:=0xcae0cae0cae0cae
def y4i:=0xf0faf0faf0faf0fa
def y4j:=0xd0d0d0d0d0d0d0d0
def y4k:=0xff88ff88ff88ff88
def y4l:=0xff770000ff770000
def y4m:=0xfff0ff00fff0ff00
def y4n:=0xaaaaaa00aaaaaa
def y4o:=0xa8a0a8a0a8a0a8a
def y4p:=0xcc0c0000cc0c
def y4q:=0x8a8a8a8a8a8a8a8a
def y4r:=0x8080808080808080
def y4s:=0xcccc0c0ccccc0c0c
def y4t:=0xffff00aaffff00aa
def y4u:=0xfff00000fff0
def y4v:=0xf0f00000f0f0000
def y4w:=0x3030f0f03030f0f0
def y4x:=0xaaaa0e0eaaaa0e0e
def y4y:=0x44cc44c444cc44c4
def y4z:=0x8888808088888080
def y4A:=0xa0a0e0e0a0a0e0e
def y4B:=0xffffa0a0ffffa0a0
def y4C:=0xfff0fcfcfff3fcfc
def y4D:=0xaaaababa8888b8b8
def y4E:=0xff303030ff333030
def y4F:=0xaa00222288002222
def y4G:=0xf0f0e0e0f0f0c0c0
def y4H:=0xaaaaccccbbbbcccc
def y4I:=0x5050404070704040
def y4J:=0xa0a0b0b08080b0b0
def y4K:=0x5500551144004400
def y4L:=0x5454444474744444
def y4M:=0xeecceeeecccccccc
def y4N:=0x55ff000044cc0000
def y4O:=0xaa00ffff8800cccc
def y4P:=0xaa00ffffaa00eecc
def y4Q:=0x50ff50ff40cc40cc
def y4R:=0xccccccccffffeeee
def y4S:=0x5555777744444444
def y4T:=4294962926
def y4U:=0xaaaa8888bbbb8888
def y4V:=0xf030f000c030f0
def y4W:=0xaaaa0000aaaa2222
def y4X:=0x5050000070700000
def y4Y:=0xa0a0f0f08080f0f0
def y4Z:=0xaaaafafa8888f8f8
def y50:=0xf0000000f0303030
def y51:=0x30303000003030
def y52:=0xffff5555cccc4444
def y53:=0xe0e0c0c0e0e0c0c0
def y54:=0xceceeeeececeeeee
def y55:=0xf0f0f0f0f0f0c0c0
def y56:=0xffffff00cccccc00
def y57:=0xffff00ffcccc00cc
def y58:=0xff00ff00ff000000
def y59:=0xeaeaeaeaeaeaeaea
def y5a:=0xdcdcdcdcdcdcdcdc
def y5b:=0xcececececececece
def y5c:=0xaeaeaeaeaeaeaeae
def y5d:=0xf8f8f8f8f8f8f8f8
def y5e:=0xff0cff0cff0cff0c
def y5f:=0xcc44cc44cc44cc44
def y5g:=0xf2f2f2f2f2f2f2f2
def y5h:=0xfc00fc00fc00fc00
def y5i:=0xf3f0f3f0f3f0f3f0
def y5j:=0xff220000ff22
def y5k:=0xcc80cc80cc80cc80
def y5l:=0xffa00000ffa0
def y5m:=0xfff500c4fff500c4
def y5n:=0xffff0088ffff0088
def y5o:=0xff22ff22ff22ff22
def y5p:=0x8800aa008800aa
def y5q:=0xcceecccccceecccc
def y5r:=0xcc44cccccc44cccc
def y5s:=0xff300000ff30
def y5t:=0xff3f0000ff3f0000
def y5u:=0xf0fc00ccf0fc00cc
def y5v:=0xc00cc000c00cc
def y5w:=0x3333ff003333ff00
def y5x:=0xfc00cc00fc00cc
def y5y:=0xccc0cc00ccc0cc00
def y5z:=0xaa000000aa0000
def y5A:=0xffc0ffc0ffc0ffc0
def y5B:=0xcc000000cc0000
def y5C:=0xffcc0000ffcc0000
def y5D:=0xaaa0aaa0aaa0aaa
def y5E:=0xfcccfcccfcccfccc
def y5F:=0xf0300000f030
def y5G:=0xeecceecceecceecc
def y5H:=0xff550000ff550000
def y5I:=0x2222aaaa2222aaaa
def y5J:=0xf0500000f050
def y5K:=0xaa0a0000aa0a
def y5L:=0x7777707077777070
def y5M:=0xccccc8c8ccccc8c8
def y5N:=0xffff4444ffff4444
def y5O:=0x8c8c8c8c8c8c8c8c
def y5P:=0xf0f0a0a0f0f0a0a
def y5Q:=0x22222a2a22222a2a
def y5R:=0xccaaee00ccaaee
def y5S:=0xc0c00000c0c0
def y5T:=0x5510101055111010
def y5U:=0xff50cc40ff70cc40
def y5V:=0x50ff40cc70ff40cc
def y5W:=0xff333300cc0000
def y5X:=0xaaffaaaabbff8888
def y5Y:=0xeeffeeeecccccccc
def y5Z:=0x55ffffff44cccccc
def y60:=0xaaffeeeebbffeeee
def y61:=0xff500000ff700000
def y62:=0x50ff000070ff0000
def y63:=0xd0d0c0c0f0f0c0c0
def y64:=0xfaf0fafaf8f0f8f8
def y65:=0xeecceeeecccceeee
def y66:=0xffaaaaaacc888888
def y67:=0xaa00eeeeaa00eeee
def y68:=0x5500ffff4400cccc
def y69:=0xffff1111cccc0000
def y6a:=0x5555eeee5555eeee
def y6b:=0x55ff00ff55dd00cc
def y6c:=0xaa000000aa222222
def y6d:=0xaa000000aa220000
def y6e:=0xdcffccccdcffcccc
def y6f:=0x50ff000040cc0000
def y6g:=0xaf00ffff8c00cccc
def y6h:=0xaf000000bf330000
def y6i:=0xaf00ffffaf00efcc
def y6j:=0x50ff50dc50ff50dc
def y6k:=0x50ff50ff50dc50dc
def y6l:=0x50ff505040cc4040
def y6m:=0xff00aa00cc0088
def y6n:=0xff00ee00cc00cc
def y6o:=0x5555101077773030
def y6p:=0xf0f30300f0f3030
def y6q:=0xff00ee22ff00ee22
def y6r:=0x55ff55dd44ff44cc
def y6s:=0xf0303000f03030
def y6t:=0xffffaa22ffffaa22
def y6u:=0xaa00aa228800aa22
def y6v:=0xff33ff00ff00cc
def y6w:=0x5500555044004440
def y6x:=0xaafaaaaabafababa
def y6y:=0xa0f0f0f0a0e0f0f0
def y6z:=0xfcfccccccccccccc
def y6A:=0xfff0ff00ccf0fc
def y6B:=0xe0e00000e0e0
def y6C:=0xff001100ff001100
def y6D:=0xecec0000ecec
def y6E:=0x3333101033331010
def y6F:=0xefefccccefefcccc
def y6G:=0x5050ffff4040cccc
def y6H:=0xafaf8c8cafaf8c8c
def y6I:=0x1133000011330000
def y6J:=0xffaacc88ffaacc88
def y6K:=0xffeeccccffeecccc
def y6L:=0xaaff88ccaaff88cc
def y6M:=0x1010303010103030
def y6N:=0xff55ff00cc44cc
def y6O:=0xcccc8888ffffaaaa
def y6P:=0xc0c0e0e0c0c0e0e0
def y6Q:=0x3030101030301010
def y6R:=0xbaba0000baba0000
def y6S:=0xbaba0000baba
def y6T:=0xaaaa8a8aaaaa8a8a
def y6U:=0xff00cf00ff00cf00
def y6V:=0xa0a0a0a080808080
def y6W:=0x3030303000003030
def y6X:=0xff00ee00ff00ee
def y6Y:=0xf0f0d0d0f0f0d0d0
def y6Z:=0xff00ff22ff00ff22
def y70:=0xff00ff00ff00cc
def y71:=0xa0a08080a0a08080
def y72:=0xa0a2a2a0a0a2a2a
def y73:=0xaaaa000088880000
def y74:=0x5555555555554444
def y75:=0xff005500ff0044
def y76:=0xfff0ff00ccc0cc
def y77:=0xffaaffffeeaaeeee
def y78:=0xececccccececcccc
def y79:=0xa8a88888a8a88888
def y7a:=0xfcfcfcfcccccfcfc
def y7b:=0x3333333330300000
def y7c:=0xccccccccfcfccccc
def y7d:=0xffffffff00005050
def y7e:=0xaaaaaaaaaaaafafa
def y7f:=0xffffff00ff0000
def y7g:=0x55ff555555ff0000
def y7h:=0xe0e00000e0e00000
def y7i:=0xffff2222ffff2222
def y7j:=0xdddd0000dddd0000
def y7k:=0x5f5f00005f5f0000
def y7l:=0xffaa0000ffaa
def y7m:=0xcceecceecceeccee
def y7n:=0xffff5500ffff5500
def y7o:=0xcfcf0000cfcf0000
def y7p:=0x3030303030300000
def y7q:=0xffffffccffffffcc
def y7r:=0x2222000022220000
def y7s:=0xf0f0f0f0c0c0f0f0
def y7t:=0xfffff0f0ffffc0c0
def y7u:=0xffffff00ffffcc00
def y7v:=0xffff00ffffff00cc
def y7w:=88304527626320
def y7x:=0xccccccccfcfcfcfc
def y7y:=0xffff0000fffff0f0
def y7z:=0xffff00000f0f0000
def y7A:=0xaaaaaaaaffffaaaa
def y7B:=0xbbaabbaabbaabbaa
def y7C:=0xfcf4fcf4fcf4fcf4
def y7D:=0xc040c040c040c04
def y7E:=0xc000c000c000c
def y7F:=0xf500f500f500f500
def y7G:=0xfaf0faf0faf0faf0
def y7H:=0xa0aaa0aaa0aaa0aa
def y7I:=0x300030003000300
def y7J:=0xec00ec00ec00ec
def y7K:=0x2202220222022202
def y7L:=0x2a002a002a002a
def y7M:=0x8a008a008a008a
def y7N:=9570879354831018
def y7O:=0xa00aa000a00aa
def y7P:=0x33cc33cc33cc33cc
def y7Q:=0xf0cffcc0f0cffcc
def y7R:=0x3333cccc3333cccc
def y7S:=0xccfc0000ccfc
def y7T:=0xff0cffccff0cffcc
def y7U:=0xc0f0c0f0c0f0c0f0
def y7V:=0xffff3300ffff3300
def y7W:=0xccff0000ccff0000
def y7X:=0xccccffccccccffcc
def y7Y:=0xf0f03030f0f03030
def y7Z:=0xf0f0f000f0f0f00
def y80:=0xf0fff0f0f0fff0f0
def y81:=0xcf0f0000cf0f0000
def y82:=0xfabafabafabafaba
def y83:=0xcc0c0000cc0c0000
def y84:=0xfa00fac8fa00fac8
def y85:=0xa000e0c0a000e0c0
def y86:=0xa000e0c0a000e0c
def y87:=0xffff50f0ffff50f0
def y88:=0xf0f05a5af0f05a5a
def y89:=0x44cc444444cc4444
def y8a:=0xffff0aaaffff0aaa
def y8b:=0xeecceeceeecceece
def y8c:=0xf8f80000f8f8
def y8d:=0xffff0808ffff0808
def y8e:=0xf4f40000f4f4
def y8f:=0xfafa3232fafa3232
def y8g:=0xcccc0404cccc0404
def y8h:=0xffffc4c4ffffc4c4
def y8i:=0xcccc0808cccc0808
def y8j:=0xa0acece0a0acece
def y8k:=0xa0afafa0a0afafa
def y8l:=0xc8c0c8c0c8c0c8c
def y8m:=0x3f3f2a2a3f3f2a2a
def y8n:=0xc0c0c4c4c0c0c4c4
def y8o:=0xc0c0c8c8c0c0c8c8
def y8p:=0xc0c0eaeac0c0eaea
def y8q:=46359877003818
def y8r:=0xffff2a2affff2a2a
def y8s:=0xaaaa8080aaaa8080
def y8t:=0xaa002200aa002200
def y8u:=0xaa002200aa0022
def y8v:=0xffff8888ffff8888
def y8w:=0xff44ff44ff44ff44
def y8x:=0xbb00bb00bb00bb00
def y8y:=0xfa00fa00fa00fa
def y8z:=0xf0a0f0a0f0a0f0a
def y8A:=0xf050f050f050f050
def y8B:=0xcccc8888cccc8888
def y8C:=0x8800880088008800
def y8D:=0xaeae0c0caeae0c0c
def y8E:=0xcc00cc88cc00cc88
def y8F:=0xcff0c0c0cff0c0c
def y8G:=0x4444cccc4444cccc
def y8H:=0xaa22aa22aa22aa22
def y8I:=0xcc00cccccc00cccc
def y8J:=0x5500eeee5511eeee
def y8K:=0xaa00222288000000
def y8L:=0xaaffeeee88cccccc
def y8M:=0xff00eeeeff33eeee
def y8N:=0xffffaa22cccc8800
def y8O:=0xff003333cc000000
def y8P:=0xaaffaaaf88cc888c
def y8Q:=0xf0f01010c0c00000
def y8R:=0xf0fefef0c0ccccc
def y8S:=0xf1f11111c0c00000
def y8T:=0xee00eeeecc00eeee
def y8U:=0xeeeeee00cceeee
def y8V:=0xf0f01010d0d01010
def y8W:=0x5050404073734040
def y8X:=0x50ff000050dc0000
def y8Y:=0xa0f0f0f080c0f0f0
def y8Z:=0xff44ee00cc44cc
def y90:=0xaaaaefef8888cccc
def y91:=0xaaffaaeebbffaaee
def y92:=0x55ff44cc55dd44cc
def y93:=0xfff0fcf0fff3fcf0
def y94:=0x5555cccc7777cccc
def y95:=0x55ff55dd55ff44cc
def y96:=0xaa00aaa088008880
def y97:=0xaa00aaa08800a8a0
def y98:=0x5500555044005450
def y99:=0xaa0aaaaa8a0a8a8a
def y9a:=0xc0f0c0c0f0f0c0c0
def y9b:=0xaa0aaaaa8a0aaaaa
def y9c:=0x50f0f0f050d0f0f0
def y9d:=0x5544444455554444
def y9e:=0xf0c0c0c0f0f0c0c0
def y9f:=0xeeee2222eeee
def y9g:=0xfaffaaaafaffaaaa
def y9h:=0x1033000010330000
def y9i:=0xffffffff50ff0000
def y9j:=1358888960
def y9k:=0x50ff50ff50ff0000
def y9l:=0x5050000073730000
def y9m:=0xffffeeccffffeecc
def y9n:=0x55ffff0044cccc
def y9o:=0x55000033770000
def y9p:=0xeeffcccceeffcccc
def y9q:=0x5050f0f04040c0c0
def y9r:=0x5555a0a05555a0a0
def y9s:=858989090
def y9t:=0xf0f05050c0c04040
def y9u:=0xff00ffaacc00cc88
def y9v:=0xffaaff00cc88cc
def y9w:=0xff00ffaacc00eeaa
def y9x:=0xffaaff00ccaaee
def y9y:=0xff55aaaaff55aaaa
def y9z:=0x1010101030303030
def y9A:=0xf0f0c0c3f3f0c0c
def y9B:=0xff00cc00cc00cc
def y9C:=0xff00ff33ff00cc00
def y9D:=0xeeeececeeeeecece
def y9E:=0xbb33aaaabb33aaaa
def y9F:=0xff00aa00ff008800
def y9G:=0xff00aa00ff0088
def y9H:=0x3333111133330000
def y9I:=0xeeeeccccffffcccc
def y9J:=0xaaaaaa00888888
def y9K:=0xaa000022aa2222
def y9L:=0xaa000022aa0000
def y9M:=0xeecceecceeeeeeee
def y9N:=0xaaaaaa0088aaaa
def y9O:=0xf0000000f0300000
def y9P:=0x5555444444444444
def y9Q:=0xfcfcccccfcfcfcfc
def y9R:=0x5a5aaaaa5a5aaaaa
def y9S:=0xa0f0f0f0a0f0f0f0
def y9T:=0x5500555555000000
def y9U:=0x1010f0f01010f0f0
def y9V:=0xeeee0e0eeeee0e0e
def y9W:=0xeeeeee00eeeeee00
def y9X:=0xeeeeeeeeeeee0000
def y9Y:=0xeeeeeeee0000eeee
def y9Z:=0xecec0000ecec0000
def ya0:=0xff500000ff500000
def ya1:=0xff505050ff505050
def ya2:=0xbb33aa00bb33aa00
def ya3:=0xccccffeeccccffee
def ya4:=0xffaaaa00ffaaaa
def ya5:=0x8a8aaaaa8a8aaaaa
def ya6:=0xfffffffff0f0c0c0
def ya7:=4042309824
def ya8:=0xd0d0f0f0d0d0f0f0
def ya9:=3149638314
def yaa:=0x7070505070705050
def yab:=0x2a2a0a0a2a2a0a0a
def yac:=0xaabbaaaaaabbaaaa
def yad:=0xaa88aaaaaa88aaaa
def yae:=0xaaaaaaaabbbbaaaa
def yaf:=0xff00ff00ff33ff00
def yag:=0xaaaa0000fafa0000
def yah:=0xaaaa0000fafa
def yai:=0x3333000033333030
def yaj:=0xffffcccccfcfcccc
def yak:=0x5555555555000000
def yal:=0x5500000055000000
def yam:=0xff00ffffff000000
def yan:=0xffffccccffcccccc
def yao:=0xccccffffccccffcc
def yap:=0xfcfcfcfcfcfccccc
def yaq:=0x3322332233223322
def yar:=808464432
def yas:=0x5544554455445544
def yat:=0xffcc0000ffcc
def yau:=0x33000000330000
def yav:=0xcc00ff00cc00ff00
def yaw:=0xffffffff33330000
def yax:=858980352
def yay:=0xaaaaaaaafafafafa
def yaz:=0xffffffffff000000
def yaA:=0x5555550055555500
def yaB:=0xaaaaffaaaaaaffaa
def yaC:=0xffffffff00ff0000
def yaD:=0x3333333333003300
def yaE:=0xffff0000ff000000
def yaF:=0xffff0000ff00
def yaG:=0xaaaaaaaaffaaffaa
def yaH:=0xffff0000ffffff00
def yaI:=0xffff000000ff0000
def qS:=[y1,y5]
def q0L:=[y3,y0]
def q3e:=[y2,y0]
def q3q:=[yi,y0]
def q3Q:=[y2,y3]
def q3:=[y1,y7,y5]
def q5:=y0::qS
def q8:=[y3,y0,y1]
def qf:=[y1,y7,y6]
def qj:=y4::qS
def qk:=[y4,y1,y6]
def qp:=[y3,y4,y1]
def qr:=y2::q0L
def qx:=[y0,y1,y6]
def qy:=[y0,y4,y1]
def qC:=[y1,y6,y5]
def qK:=[y0,y4,y8]
def qY:=[y3,y0,y4]
def q07:=[y8,y7,y6]
def q08:=[y8,y7,y5]
def q09:=[y0,y7,y5]
def q0b:=[y0,y8,y7]
def q0i:=[y3,y1,yn]
def q0t:=[y0,yj,y1]
def q0u:=[y2,y0,y4]
def q0U:=[y4,y1,yn]
def q0W:=[y2,y0,y1]
def q1b:=[y2,y3,y1]
def q1c:=[y0,yw,y5]
def q1o:=[y0,y1,y7]
def q1J:=[y3,y4,yn]
def q1P:=[y0,y0l,y8]
def q24:=[y3,y0,y0E]
def q2b:=[yj,y1,y6]
def q2z:=y8::qS
def q2J:=[y0,ya,y8]
def q2K:=[y0,yM,y8]
def q32:=[y8,y1,y6]
def q3x:=[y0,y4,y5]
def q3U:=[yc,ya,y5]
def q0:=y0::qk
def q1:=y0::qj
def q2:=y3::qy
def q4:=y3::qx
def qa:=y2::qY
def qd:=[y0,ya,y1,y6]
def qg:=y0::yj::qS
def qh:=y0::ya::qS
def qn:=[y0,y4,y8,y7]
def qt:=[y0,y4,y8,y1]
def qv:=y2::q8
def qw:=y0::yw::qS
def qA:=[y0,y4,y7,y5]
def qB:=[y1,y7,y6,y5]
def qG:=y3::q5
def qI:=y0::yR::qS
def qT:=y0::q3
def q0a:=y2::q1J
def q0h:=[y3,y0,y8,y1]
def q0r:=y2::qp
def q0v:=yi::q5
def q0y:=[y0,ya,y7,y5]
def q0z:=[y0,yj,y8,y7]
def q0A:=[y2,y3,y1,y6]
def q0B:=y0::yx::qS
def q0I:=y0::y0d::qS
def q0J:=y0::qf
def q0N:=y2::q5
def q0O:=[y0,y4,y8,y5]
def q0P:=[y0,y4,y0j,y1]
def q0Z:=[y4,y1,y6,yS]
def q11:=[y0,y0J,y8,y7]
def q14:=y2::y3::qS
def q1g:=[y0,y4,y1,y7]
def q1i:=[y0,y1,y0K,y5]
def q1k:=[y3,y0,y1,y16]
def q1l:=[y0,y4,y8,y6]
def q1p:=y2::q09
def q1t:=[y3,y1t,y0,y1]
def q1y:=y0::y08::qS
def q1H:=[y3,y0,y4,y0I]
def q1I:=[y3,y4,y0b,y1]
def q1K:=[y3,y0,ya,y5]
def q1Q:=[y0,y0d,y7,y5]
def q1R:=y4::q3
def q25:=[y3,y0,y4,y6]
def q2e:=[y3,y0,y7,y6]
def q2l:=y2::q0i
def q2n:=[y0,y4,y8,y2q]
def q2o:=y0::q07
def q2p:=y0::q08
def q2q:=[y0,yI,ya,y5]
def q2u:=[y0,y0l,y8,y6]
def q2v:=[y0,y0l,y8,y5]
def q2B:=[y3,yc,ya,y6]
def q2I:=[y3,y0,y1,yE]
def q2N:=[y3,y1s,y4,y1]
def q2Q:=y2::qy
def q2U:=y3::q0t
def q2W:=[y0,y4,y1,y0i]
def q2Y:=y2::q3
def q35:=[y4,y1,y1D,y5]
def q3k:=[y0,ya,y7,y6]
def q3r:=[y2,y3,y0M,y4]
def q3y:=y0::qC
def q3z:=[y0,ya,y8,y7]
def q3A:=[y0,yx,y8,y7]
def q3B:=[y0,yM,y8,y7]
def q3C:=[y0,yI,y4,y8]
def q3T:=y3::q0U
def q3V:=[y3,yr,y0,y1]
def q7:=y0::y4::qf
def q9:=y0::q1R
def qb:=y2::q2
def qc:=y2::qG
def qi:=y2::qT
def ql:=y0::y4::q2z
def qm:=y2::q4
def qq:=y0::y4::q08
def qs:=y3::q0
def qu:=y2::q3T
def qE:=y0::y4::q07
def qL:=y3::q1
def qM:=[y3,y0,y08,y1,y6]
def qN:=y3::y0::q2b
def qO:=y0::y4::q32
def qP:=[y3,y0,y1,yE,y6]
def qU:=y0::y4::qC
def qW:=y0::ya::q3
def qX:=y2::q1
def q00:=y0::yx::q3
def q01:=y2::y3::qk
def q02:=[y2,y3,y0,ya,y6]
def q05:=[y3,y0,y1,y6,yS]
def q06:=[y3,y0,yj,y8,y1]
def q0d:=y0::yR::q3
def q0l:=y0::yI::qj
def q0s:=yi::q1
def q0C:=y3::y0::q32
def q0D:=y3::y0::q2z
def q0F:=y0::yI::qk
def q0Q:=[y3,y0,y4,y1,yE]
def q0R:=[y2,y3,y09,y0,y1]
def q0S:=[y2,y3,y0,y0S,y1]
def q0X:=y3::yi::qx
def q0Y:=[y3,y0,y1d,y1,y6]
def q12:=[y3,yc,y0,ya,y5]
def q15:=y2::yc::qj
def q16:=y2::ym::q5
def q17:=[y2,y3,ya,y1,y6]
def q1d:=y2::y3::yw::qS
def q1h:=[y2,y3,y0,y1n,y1]
def q1j:=y2::qA
def q1m:=yc::q0
def q1n:=[y2,y3,y0,y4,y0E]
def q1q:=[y3,y0,y4,y8,y17]
def q1r:=[y0,y4,y1,y0K,y5]
def q1s:=[y3,y0,y0U,y1,y6]
def q1u:=y2::yQ::qp
def q1x:=y0::y0J::q3
def q1z:=[y3,y0,y1,y0K,y6]
def q1B:=[y3,y0,y0d,y1,y6]
def q1L:=[y2,y3,yc,y0,y6]
def q1O:=[y2,y3,y0,ya,y1]
def q1Z:=[y3,y0,y1,yE,y5]
def q20:=[yp,y2,y3,y0,y6]
def q22:=[y3,yc,y0,y4,y6]
def q26:=[y2,y3,y0,y4,y0b]
def q28:=yt::yA::q8
def q29:=yb::qn
def q2a:=y2::y3::qj
def q2c:=y0::yj::q3
def q2d:=yG::q4
def q2g:=y0::ya::qC
def q2h:=y2::y3::qf
def q2i:=y2::y0y::q8
def q2j:=y2::y0f::qp
def q2k:=y2::y0q::qY
def q2m:=[y2,y3,y0,y0U,y1]
def q2w:=[y0,y4,y1,y2q,y5]
def q2x:=yu::q4
def q2y:=y3::qg
def q2A:=[y3,y0,y4,y1,y16]
def q2C:=[y2,y3,y00,y1,y6]
def q2L:=[y3,y0,y2G,y1,y6]
def q2M:=[y2,y3,y0,y08,y1]
def q2O:=[yd,y3,y0,y1,yZ]
def q2T:=[y2,y3,y0,y1,yn]
def q2V:=[y2,ym,y0,y8,y6]
def q2X:=[y2,ym,y0,y8,y5]
def q2Z:=y3::y0::y3d::qS
def q30:=y3::y0::y3Q::qS
def q33:=y3::y0::y0s::qS
def q36:=y3::q0J
def q37:=[y3,y0,y1,y6,y1l]
def q38:=y3::y0::y0F::qS
def q39:=y3::ya::y00::qS
def q3f:=yl::yd::q8
def q3g:=y2::ym::qj
def q3h:=[y3,y0,yw,y8,y6]
def q3i:=[y2,y3,yc,y0,y5]
def q3j:=[y3,y0,yw,y8,y5]
def q3l:=y0::yx::qf
def q3n:=[y0,y4,y8,y1,y7]
def q3o:=[y3,y0,ya,y8,y1]
def q3p:=[y3,y0,yM,y8,y1]
def q3D:=y2::y3::yj::qS
def q3E:=yc::q1
def q3G:=[y2,y3,yc,y1,y6]
def q3I:=[yc,y0,yI,ya,y6]
def q3K:=[y2,y3,y0,yE,y6]
def q3W:=y3::y1y::qx
def q3Z:=y3::y0v::qx
def q6:=y2::qs
def qe:=y2::qL
def qo:=y2::q36
def qz:=y2::y3::qd
def qH:=[y3,y0,y4,y1,yE,y6]
def qQ:=y2::q9
def qR:=y2::y3::yc::qk
def qV:=[y2,y3,yc,y0,ya,y6]
def qZ:=[y2,y3,y0,y4,y1,yZ]
def q03:=y3::y0::ya::qf
def q0c:=y2::y3::yc::qx
def q0e:=y2::y3::qh
def q0f:=[y2,y3,y0,y0F,y1,y6]
def q0j:=y2::q2y
def q0k:=y2::y3::qw
def q0m:=y0::y4::qB
def q0q:=[y3,y0,y4,y1,yZ,y6]
def q0w:=[y2,y3,y0,y0s,y1,y6]
def q0x:=[y2,y3,ya,y00,y1,y6]
def q0E:=yb::y3::qt
def q0G:=y3::yi::q0
def q0M:=y2::ym::q1
def q0T:=y2::y3::q3y
def q0V:=[y3,y0,y4,y1,y17,y5]
def q1a:=y2::y3::yc::qy
def q1v:=[y2,y3,y0,y10,y4,y1]
def q1w:=y2::y3::qI
def q1A:=y2::qq
def q1C:=[y3,y0,y4,y1,y0K,y6]
def q1D:=y2::q7
def q1E:=y3::y0::y4::y0k::qS
def q1M:=[y2,y3,y0,yw,y1,y6]
def q1N:=[y3,y0,y4,y1,y6,y1l]
def q1S:=[y2,y3,y0,yx,y1,y6]
def q1T:=y3::y0::y4::yj::qS
def q1U:=y3::q7
def q1V:=[y3,y0,y4,y1,yE,y5]
def q1W:=[y3,y0,y4,y1,yZ,y5]
def q1Y:=y2::y3::ym::qk
def q21:=y2::y3::yc::q5
def q23:=y2::y3::y4::qf
def q27:=y2::yQ::q2
def q2f:=y2::y3::qt
def q2r:=y2::y0o::q4
def q2D:=yb::qL
def q2R:=y2::y3::y09::qy
def q2S:=y2::y3::y0::q0U
def q31:=y2::q00
def q34:=yb::q9
def q3b:=y3::y0::y1Q::qk
def q3c:=y2::y0L::y3::qk
def q3m:=[y2,y3,y0,y4,y0b,y1]
def q3s:=[y2,y3,y0,y4,y1,y1a]
def q3t:=[y2,y3,y0,y4,y1,y1J]
def q3u:=[y2,y3,y0,y32,y4,y1]
def q3v:=[y2,y3,y0,y3F,y4,y1]
def q3w:=[y2,y3,y0,y4,y0k,y1]
def q3F:=y2::y3::yc::qj
def q3H:=y2::y3::ym::qx
def q3J:=y2::y3::yc::qK
def q3L:=[y2,y3,y0,y1X,y1,y6]
def q3M:=[y2,y3,y0,y3l,y1,y6]
def q3N:=[y2,y3,y0,y58,y1,y6]
def q3O:=y3::y0::ya::qj
def q3P:=[yU,y2,y3,y0,y0F,y1]
def q3R:=y2::y0y::q2
def q3S:=y2::y0q::q2
def q3X:=y2::q0s
def q3Y:=y2::q0d
def qD:=y2::y3::q1m
def qF:=y2::q1U
def qJ:=y2::y3::y0::q0Z
def q04:=y2::y3::ym::q0
def q0g:=[y2,y3,y0,y4,y0k,y1,y6]
def q0n:=y2::y3::ql
def q0o:=y2::y3::q3l
def q0p:=y2::y3::q3E
def q0H:=y2::y3::y0::ya::qk
def q0K:=y2::y3::y0v::q0
def q10:=y2::y3::y09::q0
def q13:=[y2,y3,y0,y4,y1,y6,y2h]
def q18:=y2::y3::qO
def q19:=y2::y3::qU
def q1e:=y2::y3::yr::q1
def q1f:=y2::y3::yc::qd
def q1F:=y3::yc::y0::y1Q::qk
def q1G:=y2::y3::y0X::q0
def q1X:=yf::q6
def q2s:=y2::y0L::qs
def q2t:=y2::y3::q0F
def q2E:=[y2,y3,y0,y4,y3i,y1,y6]
def q2F:=[y2,y3,y0,y1d,y1,yE,y6]
def q2G:=[y2,y3,y0,y4,y0j,y1,y6]
def q2H:=[y2,y3,y0,y4,y1,y6,y4c]
def q2P:=[y2,y3,y0,ya,y1,y6,yS]
def q3a:=[y3,yc,y0,y4,y1,yE,y6]
def q3d:=y2::y3::y25::q0
def s0_T:=0x9898989898989898
def s0_R:=[0,1,2]
def s0_E:=[(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B:bOK s0_T s0_R s0_E=true:=by decide +kernel
def s0_Z:List SD:=[]
def s0_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s0_t:Tb:=(s0_C.map (mC true s0_Z),[],[[]],[3,4,7],[0,1,2,5,6])
def s0_PM:=[8,16,128]
def s0_QM:=[1,2,4,32,64]
def s0_C16:=t16 s0_t.cuts
def s0_K16:=t16 (s0_t.kws.map mK)
def s0_P:=[[0,1,2,3]]
def s0_d_1:=[[y4e,y2],[y3t,y3]]
def s0_x_1:=t16 s0_d_1
def s0_d_2:=[[y2,y3,y10],yL::q3Q,[y2,y3,y0M],yg::q3Q]
def s0_x_2:=t16 s0_d_2
def s0_d_3:=[qr]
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

def s1_T:=0x8282828282828282
def s1_R:=[0,1,2]
def s1_E:=[(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B:bOK s1_T s1_R s1_E=true:=by decide +kernel
def s1_Z:List SD:=[]
def s1_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s1_t:Tb:=(s1_C.map (mC true s1_Z),[],[[]],[1,7],[0,2,3,4,5,6])
def s1_PM:=[2,128]
def s1_QM:=[1,4,8,16,32,64]
def s1_C16:=t16 s1_t.cuts
def s1_K16:=t16 (s1_t.kws.map mK)
def s1_P:=[[0,1,2,3]]
def s1_d_1:=[[yO,yt],[y0H,yK]]
def s1_x_1:=t16 s1_d_1
def s1_d_2:=[yt::q3e,y0H::q3e,yK::q3Q,yO::q3Q]
def s1_x_2:=t16 s1_d_2
def s1_d_3:=[qr]
set_option maxHeartbeats 0 in
theorem s1_L:Lw true s1_R s1_T 4:=by
  have z:∀ s∈s1_Z,SP true s1_R s1_T s:=zN
  have tp:TP true s1_R s1_T s1_t:=mTP2 z
  have c:=mDC2 s1_B tp 0 63 2 6 64 65 4095 s1_PM s1_QM s1_C16 s1_K16
  have l1:=lSF2 s1_d_1 0 [] (dH s1_P 0 0 []) c (LN0 true s1_T 0)
  have n1:2=s1_d_1.length:=rfl
  have l2:=lSF2 s1_d_2 2 s1_x_1 (dH s1_P 4 4 [272]) c l1 n1
  have n2:4=s1_d_2.length:=rfl
  have l3:=lSF2 s1_d_3 4 s1_x_2 (dH s1_P 4 4 [291]) c l2 n2
  exact lSr2 s1_B l3

def s2_T:=0x1a1a1a1a1a1a1a1a
def s2_R:=[0,1,2]
def s2_E:=[(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B:bOK s2_T s2_R s2_E=true:=by decide +kernel
def s2_Z:List SD:=[]
def s2_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s2_t:Tb:=(s2_C.map (mC true s2_Z),[],[[]],[1,3,4],[0,2,5,6,7])
def s2_PM:=[2,8,16]
def s2_QM:=[1,4,32,64,128]
def s2_C16:=t16 s2_t.cuts
def s2_K16:=t16 (s2_t.kws.map mK)
def s2_P:=[[0,1,2,3]]
def s2_d_1:=[[y2,y4f],[y59,y0]]
def s2_x_1:=t16 s2_d_1
def s2_d_2:=[y2::q3q,y0R::q3e,[y2,yQ,y0],yg::q3e]
def s2_x_2:=t16 s2_d_2
def s2_d_3:=[qr]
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

def s3_T:=0x2c2c2c2c2c2c2c2c
def s3_R:=[0,1,2]
def s3_E:=[(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B:bOK s3_T s3_R s3_E=true:=by decide +kernel
def s3_Z:List SD:=[]
def s3_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s3_t:Tb:=(s3_C.map (mC true s3_Z),[],[[]],[2,3,5],[0,1,4,6,7])
def s3_PM:=[4,8,32]
def s3_QM:=[1,2,16,64,128]
def s3_C16:=t16 s3_t.cuts
def s3_K16:=t16 (s3_t.kws.map mK)
def s3_P:=[[0,1,2,3]]
def s3_d_1:=[[y3,y1f],[y5a,y0]]
def s3_x_1:=t16 s3_d_1
def s3_d_2:=[y3::q3q,y0H::q0L,yK::q0L,yL::q0L]
def s3_x_2:=t16 s3_d_2
def s3_d_3:=[qr]
set_option maxHeartbeats 0 in
theorem s3_L:Lw true s3_R s3_T 4:=by
  have z:∀ s∈s3_Z,SP true s3_R s3_T s:=zN
  have tp:TP true s3_R s3_T s3_t:=mTP2 z
  have c:=mDC2 s3_B tp 0 31 3 5 32 1057 32767 s3_PM s3_QM s3_C16 s3_K16
  have l1:=lSF2 s3_d_1 0 [] (dH s3_P 0 0 []) c (LN0 true s3_T 0)
  have n1:2=s3_d_1.length:=rfl
  have l2:=lSF2 s3_d_2 2 s3_x_1 (dH s3_P 2 2 [1]) c l1 n1
  have n2:4=s3_d_2.length:=rfl
  have l3:=lSF2 s3_d_3 4 s3_x_2 (dH s3_P 4 4 [291]) c l2 n2
  exact lSr2 s3_B l3

def s4_T:=0x8e8e8e8e8e8e8e8e
def s4_R:=[0,1,2]
def s4_E:=[(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s4_B:bOK s4_T s4_R s4_E=true:=by decide +kernel
def s4_Z:List SD:=[]
def s4_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s4_t:Tb:=(s4_C.map (mC true s4_Z),[],[[]],[1,2,3,7],[0,4,5,6])
def s4_PM:=[2,4,8,128]
def s4_QM:=[1,16,32,64]
def s4_C16:=t16 s4_t.cuts
def s4_K16:=t16 (s4_t.kws.map mK)
def s4_P:List (List Nat):=[]
def s4_d_3:=[qr]
set_option maxHeartbeats 0 in
theorem s4_L:Lw true s4_R s4_T 4:=by
  have z:∀ s∈s4_Z,SP true s4_R s4_T s:=zN
  have tp:TP true s4_R s4_T s4_t:=mTP2 z
  have c:=mDC2 s4_B tp 0 15 4 4 16 4369 65535 s4_PM s4_QM s4_C16 s4_K16
  have l3:=lSF2 s4_d_3 0 [] (dH s4_P 0 0 []) c (LN0 true s4_T 2)
  exact lSr2 s4_B l3

def s5_T:=0xbebebebebebebebe
def s5_R:=[0,1,2]
def s5_E:=[(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B:bOK s5_T s5_R s5_E=true:=by decide +kernel
def s5_Z:List SD:=[]
def s5_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s5_t:Tb:=(s5_C.map (mC true s5_Z),[],[[]],[1,2,3,4,5,7],[0,6])
def s5_PM:=[2,4,8,16,32,128]
def s5_QM:=[1,64]
def s5_C16:=t16 s5_t.cuts
def s5_K16:=t16 (s5_t.kws.map mK)
def s5_P:=[[0,1,2,3]]
def s5_d_1:=[[yL,yi],[y0R,y10]]
def s5_x_1:=t16 s5_d_1
def s5_d_2:=[y2::q3q,y0R::q3e,[y2,y3,y10],yL::q3Q]
def s5_x_2:=t16 s5_d_2
def s5_d_3:=[qr]
set_option maxHeartbeats 0 in
theorem s5_L:Lw true s5_R s5_T 4:=by
  have z:∀ s∈s5_Z,SP true s5_R s5_T s:=zN
  have tp:TP true s5_R s5_T s5_t:=mTP2 z
  have c:=mDC2 s5_B tp 0 3 6 2 4 1365 4095 s5_PM s5_QM s5_C16 s5_K16
  have l1:=lSF2 s5_d_1 0 [] (dH s5_P 0 0 []) c (LN0 true s5_T 0)
  have n1:2=s5_d_1.length:=rfl
  have l2:=lSF2 s5_d_2 2 s5_x_1 (dH s5_P 4 4 [272]) c l1 n1
  have n2:4=s5_d_2.length:=rfl
  have l3:=lSF2 s5_d_3 4 s5_x_2 (dH s5_P 4 4 [291]) c l2 n2
  exact lSr2 s5_B l3

def s6_T:=0xbcbcbcbcbcbcbcbc
def s6_R:=[0,1,2]
def s6_E:=[(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B:bOK s6_T s6_R s6_E=true:=by decide +kernel
def s6_Z:List SD:=[]
def s6_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s6_t:Tb:=(s6_C.map (mC true s6_Z),[],[[]],[2,3,4,5,7],[0,1,6])
def s6_PM:=[4,8,16,32,128]
def s6_QM:=[1,2,64]
def s6_C16:=t16 s6_t.cuts
def s6_K16:=t16 (s6_t.kws.map mK)
def s6_P:=[[0,1,2,3]]
def s6_d_1:=[[y26,y3],[y2v,y0]]
def s6_x_1:=t16 s6_d_1
def s6_d_2:=[yt::q0L,y0R::q0L,yK::q0L,yL::q0L]
def s6_x_2:=t16 s6_d_2
def s6_d_3:=[qr]
set_option maxHeartbeats 0 in
theorem s6_L:Lw true s6_R s6_T 4:=by
  have z:∀ s∈s6_Z,SP true s6_R s6_T s:=zN
  have tp:TP true s6_R s6_T s6_t:=mTP2 z
  have c:=mDC2 s6_B tp 0 7 5 3 8 4681 32767 s6_PM s6_QM s6_C16 s6_K16
  have l1:=lSF2 s6_d_1 0 [] (dH s6_P 0 0 []) c (LN0 true s6_T 0)
  have n1:2=s6_d_1.length:=rfl
  have l2:=lSF2 s6_d_2 2 s6_x_1 (dH s6_P 2 2 [1]) c l1 n1
  have n2:4=s6_d_2.length:=rfl
  have l3:=lSF2 s6_d_3 4 s6_x_2 (dH s6_P 4 4 [291]) c l2 n2
  exact lSr2 s6_B l3

def s7_T:=0x2e2e2e2e2e2e2e2e
def s7_R:=[0,1,2]
def s7_E:=[(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s7_B:bOK s7_T s7_R s7_E=true:=by decide +kernel
def s7_Z:List SD:=[]
def s7_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s7_t:Tb:=(s7_C.map (mC true s7_Z),[],[[]],[1,2,3,5],[0,4,6,7])
def s7_PM:=[2,4,8,32]
def s7_QM:=[1,16,64,128]
def s7_C16:=t16 s7_t.cuts
def s7_K16:=t16 (s7_t.kws.map mK)
def s7_P:List (List Nat):=[]
def s7_d_2:=[qr]
set_option maxHeartbeats 0 in
theorem s7_L:Lw true s7_R s7_T 3:=by
  have z:∀ s∈s7_Z,SP true s7_R s7_T s:=zN
  have tp:TP true s7_R s7_T s7_t:=mTP2 z
  have c:=mDC2 s7_B tp 0 15 4 4 16 4369 65535 s7_PM s7_QM s7_C16 s7_K16
  have l2:=lSF2 s7_d_2 0 [] (dH s7_P 0 0 []) c (LN0 true s7_T 1)
  exact lSr2 s7_B l2

def s8_T:=0x8bec8bec8bec8bec
def s8_R:=[0,1,2,3]
def s8_E:=[(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s8_B:bOK s8_T s8_R s8_E=true:=by decide +kernel
def s8_Z:=[(21845,4,[1,2,3],false),(13107,4,[0,3,2],false),(61680,4,[0,1,3],false),(43690,4,[1,2,3],false),(3855,4,[0,1,3],false),(65280,3,[2,1,0],true)]
def s8_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(1,0,1)]),(1,[]),(0,[(1,0,1)]),(2,[]),(3,[(1,0,1)]),(0,[(3,0,1)]),(3,[(3,0,1)]),(4,[]),(3,[(1,0,2)]),(5,[]),(3,[]),(3,[(3,0,2)])]
def s8_t:Tb:=(s8_C.map (mC true s8_Z),[],[[]],[2,3,5,6,7,8,9,11,15],[0,1,4,10,12,13,14])
def s8_PM:=[4,8,32,64,128,256,512,2048,32768]
def s8_QM:=[1,2,16,1024,4096,8192,16384]
def s8_C16:=t16 s8_t.cuts
def s8_K16:=t16 (s8_t.kws.map mK)
def s8_P:=[[2,4,1,0,8,5,3,6,7,10,11,9,13,14,12,15],[16]]
def s8_d_4:=[y1r::y7B::qY,y1r::y4g::qY]
def s8_x_4:=t16 s8_d_4
def s8_d_5:=[q3r,[yg,y2,y3,y4],[y2,y3,y0,y4,y0j],y1r::qa]
def s8_x_5:=t16 s8_d_5
def s8_d_6:=[qa]
set_option maxHeartbeats 0 in
theorem s8_L:Lw true s8_R s8_T 7:=by
  have z:∀ s∈s8_Z,SP true s8_R s8_T s:=zS 0 s8_B s2_B s2_L (zS 0 s8_B s3_B s3_L (zS 4 s8_B s4_B s4_L (zS 1 s8_B s5_B s5_L (zS 0 s8_B s6_B s6_L (zS 8 s8_B s7_B s7_L (zN))))))
  have tp:TP true s8_R s8_T s8_t:=mTP2 z
  have c:=mDC2 s8_B tp 13 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) s8_PM s8_QM s8_C16 s8_K16
  have l4:=lSF2 s8_d_4 0 [] (dH s8_P 2 2 [50]) c (LN0 true s8_T 3)
  have n4:2=s8_d_4.length:=rfl
  have l5:=lSF2 s8_d_5 2 s8_x_4 (dH s8_P 88 96 [0x2002611611656500120201e178870104e1200278782020b0b03535002029094141223b15a5b23390411422b3b3002920]) c l4 n4
  have n5:4=s8_d_5.length:=rfl
  have l6:=lSF2 s8_d_6 4 s8_x_5 (dH s8_P 26 30 [0x3a3031343a3a01b104b20b40b54141]) c l5 n5
  exact lSr2 s8_B l6

def s9_T:=0xacacacacacacacac
def s9_R:=[0,1,2]
def s9_E:=[(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s9_B:bOK s9_T s9_R s9_E=true:=by decide +kernel
def s9_Z:List SD:=[]
def s9_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s9_t:Tb:=(s9_C.map (mC true s9_Z),[],[[]],[2,3,5,7],[0,1,4,6])
def s9_PM:=[4,8,32,128]
def s9_QM:=[1,2,16,64]
def s9_C16:=t16 s9_t.cuts
def s9_K16:=t16 (s9_t.kws.map mK)
def s9_P:List (List Nat):=[]
def s9_d_2:=[qr]
set_option maxHeartbeats 0 in
theorem s9_L:Lw true s9_R s9_T 3:=by
  have z:∀ s∈s9_Z,SP true s9_R s9_T s:=zN
  have tp:TP true s9_R s9_T s9_t:=mTP2 z
  have c:=mDC2 s9_B tp 0 15 4 4 16 4369 65535 s9_PM s9_QM s9_C16 s9_K16
  have l2:=lSF2 s9_d_2 0 [] (dH s9_P 0 0 []) c (LN0 true s9_T 1)
  exact lSr2 s9_B l2

def s10_T:=0x2828282828282828
def s10_R:=[0,1,2]
def s10_E:=[(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s10_B:bOK s10_T s10_R s10_E=true:=by decide +kernel
def s10_Z:List SD:=[]
def s10_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s10_t:Tb:=(s10_C.map (mC true s10_Z),[],[[]],[3,5],[0,1,2,4,6,7])
def s10_PM:=[8,32]
def s10_QM:=[1,2,4,16,64,128]
def s10_C16:=t16 s10_t.cuts
def s10_K16:=t16 (s10_t.kws.map mK)
def s10_P:=[[0,1,2,3]]
def s10_d_1:=[[yt,yK],[yO,y0H]]
def s10_x_1:=t16 s10_d_1
def s10_d_2:=[yt::q3e,y0H::q3e,yK::q3Q,yO::q3Q]
def s10_x_2:=t16 s10_d_2
def s10_d_3:=[qr]
set_option maxHeartbeats 0 in
theorem s10_L:Lw true s10_R s10_T 4:=by
  have z:∀ s∈s10_Z,SP true s10_R s10_T s:=zN
  have tp:TP true s10_R s10_T s10_t:=mTP2 z
  have c:=mDC2 s10_B tp 0 63 2 6 64 65 4095 s10_PM s10_QM s10_C16 s10_K16
  have l1:=lSF2 s10_d_1 0 [] (dH s10_P 0 0 []) c (LN0 true s10_T 0)
  have n1:2=s10_d_1.length:=rfl
  have l2:=lSF2 s10_d_2 2 s10_x_1 (dH s10_P 4 4 [257]) c l1 n1
  have n2:4=s10_d_2.length:=rfl
  have l3:=lSF2 s10_d_3 4 s10_x_2 (dH s10_P 4 4 [291]) c l2 n2
  exact lSr2 s10_B l3

def s11_T:=0x8ac08ac08ac08ac
def s11_R:=[0,1,2,3]
def s11_E:=[(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s11_B:bOK s11_T s11_R s11_E=true:=by decide +kernel
def s11_Z:=[(52428,4,[2,3,0],true),(255,3,[0,1,2],false),(43690,3,[1,2,3],false),(52275,4,[0,1,2],false)]
def s11_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s11_t:Tb:=(s11_C.map (mC true s11_Z),[],[[]],[2,3,5,7,11],[0,1,4,6,8,9,10,12,13,14,15])
def s11_PM:=[4,8,32,128,2048]
def s11_QM:=[1,2,16,64,256,512,1024,4096,8192,16384,32768]
def s11_C16:=t16 s11_t.cuts
def s11_K16:=t16 (s11_t.kws.map mK)
def s11_P:=[[0,1,5,4,2,7,8,9,6,10,3]]
def s11_d_2:=[[yP,y2,y2S],[yP,y27,y4]]
def s11_x_2:=t16 s11_d_2
def s11_d_3:=[y2v::q0u,[yP,yK,y2,y4],[y2,y3,y0,y2S],[yO,yP,y2,y4],[yP,y2,y4,y0b],[yq,yP,y2,y4],y27::qY]
def s11_x_3:=t16 s11_d_3
def s11_d_4:=[yK::qa,yO::qa,yd::qa,yP::q0u,q26,yq::qa]
def s11_x_4:=t16 s11_d_4
def s11_d_5:=[qa]
set_option maxHeartbeats 0 in
theorem s11_L:Lw true s11_R s11_T 6:=by
  have z:∀ s∈s11_Z,SP true s11_R s11_T s:=zS 2 s11_B s4_B s4_L (zS 0 s11_B s9_B s9_L (zS 1 s11_B s7_B s7_L (zE 1 3 s11_B s10_B s10_L (zN))))
  have tp:TP true s11_R s11_T s11_t:=mTP2 z
  have c:=mDC2 s11_B tp 4 2047 5 11 2048 17600780175361 0x7fffffffffffff s11_PM s11_QM s11_C16 s11_K16
  have l2:=lSF2 s11_d_2 0 [] (dH s11_P 0 0 []) c (LN0 true s11_T 1)
  have n2:2=s11_d_2.length:=rfl
  have l3:=lSF2 s11_d_3 2 s11_x_2 (dH s11_P 4 4 [13090]) c l2 n2
  have n3:7=s11_d_3.length:=rfl
  have l4:=lSF2 s11_d_4 7 s11_x_3 (dH s11_P 19 19 [0x3281510025679460a7]) c l3 n3
  have n4:6=s11_d_4.length:=rfl
  have l5:=lSF2 s11_d_5 6 s11_x_4 (dH s11_P 19 22 [0xe1342414810e150e21671]) c l4 n4
  exact lSr2 s11_B l5

def s12_T:=0x2ee02ee02ee02ee
def s12_R:=[0,1,2,3]
def s12_E:=[(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s12_B:bOK s12_T s12_R s12_E=true:=by decide +kernel
def s12_Z:List SD:=[]
def s12_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s12_t:Tb:=(s12_C.map (mC true s12_Z),[],[[]],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
def s12_PM:=[2,4,8,32,64,128,512]
def s12_QM:=[1,16,256,1024,2048,4096,8192,16384,32768]
def s12_C16:=t16 s12_t.cuts
def s12_K16:=t16 (s12_t.kws.map mK)
def s12_P:List (List Nat):=[]
def s12_d_3:=[qa]
set_option maxHeartbeats 0 in
theorem s12_L:Lw true s12_R s12_T 4:=by
  have z:∀ s∈s12_Z,SP true s12_R s12_T s:=zN
  have tp:TP true s12_R s12_T s12_t:=mTP2 z
  have c:=mDC2 s12_B tp 0 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) s12_PM s12_QM s12_C16 s12_K16
  have l3:=lSF2 s12_d_3 0 [] (dH s12_P 0 0 []) c (LN0 true s12_T 2)
  exact lSr2 s12_B l3

def s13_T:=0x9e9e9e9e9e9e9e9e
def s13_R:=[0,1,2]
def s13_E:=[(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s13_B:bOK s13_T s13_R s13_E=true:=by decide +kernel
def s13_Z:List SD:=[]
def s13_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s13_t:Tb:=(s13_C.map (mC true s13_Z),[],[[]],[1,2,3,4,7],[0,5,6])
def s13_PM:=[2,4,8,16,128]
def s13_QM:=[1,32,64]
def s13_C16:=t16 s13_t.cuts
def s13_K16:=t16 (s13_t.kws.map mK)
def s13_P:=[[2,0,1,5,8,3,4,6,7,9,10,11]]
def s13_d_1:=[[y26,yi],[yL,y5b],[yg,y5c]]
def s13_x_1:=t16 s13_d_1
def s13_d_2:=[[y2,y3,y5d],y26::q3Q,yt::q3q,[y2,y5b,y0],[y2,y1S,y0],[yO,yL,y3],y5c::q0L,y2i::q0L,[yP,yg,y2]]
def s13_x_2:=t16 s13_d_2
def s13_d_3:=[yt::qr,y2::y3::q3q,y0H::qr,y0R::qr,yK::qr,[y2,y3,y0,y10],yO::qr,yL::qr,y2::yQ::q0L,[y2,y3,y0,y0M],yP::qr,yg::qr]
def s13_x_3:=t16 s13_d_3
def s13_d_4:=[qr]
set_option maxHeartbeats 0 in
theorem s13_L:Lw true s13_R s13_T 5:=by
  have z:∀ s∈s13_Z,SP true s13_R s13_T s:=zN
  have tp:TP true s13_R s13_T s13_t:=mTP2 z
  have c:=mDC2 s13_B tp 0 7 5 3 8 4681 32767 s13_PM s13_QM s13_C16 s13_K16
  have l1:=lSF2 s13_d_1 0 [] (dH s13_P 0 0 []) c (LN0 true s13_T 0)
  have n1:3=s13_d_1.length:=rfl
  have l2:=lSF2 s13_d_2 3 s13_x_1 (dH s13_P 6 6 [1122816]) c l1 n1
  have n2:9=s13_d_2.length:=rfl
  have l3:=lSF2 s13_d_3 9 s13_x_2 (dH s13_P 12 12 [19792655513668]) c l2 n2
  have n3:12=s13_d_3.length:=rfl
  have l4:=lSF2 s13_d_4 12 s13_x_3 (dH s13_P 12 13 [317029647424176]) c l3 n3
  exact lSr2 s13_B l4

def s14_T:=0x8a408a408a408a4
def s14_R:=[0,1,2,3]
def s14_E:=[(0,2,3),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s14_B:bOK s14_T s14_R s14_E=true:=by decide +kernel
def s14_Z:=[(39321,4,[0,2,3],false),(43690,4,[1,2,3],false),(52275,4,[0,1,2],false),(3855,4,[1,0,3],false),(255,4,[0,2,1],false),(52428,5,[2,3,0],true)]
def s14_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(2,0,1)]),(1,[]),(0,[]),(2,[]),(3,[]),(4,[]),(1,[(2,0,1)]),(1,[(0,2,0)]),(5,[]),(5,[(1,0,2)]),(3,[(0,0,1)]),(5,[(3,0,1)]),(3,[(2,0,2)]),(4,[(2,2,1)]),(5,[(2,2,0)]),(5,[(2,2,1)]),(5,[(1,0,1)])]
def s14_t:Tb:=(s14_C.map (mC true s14_Z),[],[[]],[2,5,7,11],[0,1,3,4,6,8,9,10,12,13,14,15])
def s14_PM:=[4,32,128,2048]
def s14_QM:=[1,2,8,16,64,256,512,1024,4096,8192,16384,32768]
def s14_C16:=t16 s14_t.cuts
def s14_K16:=t16 (s14_t.kws.map mK)
def s14_P:=[[4,1,8,5,18,6,17,19,20,25,13,15,0,2,21,23],[26,3,27,14,22,24,31,16,7,9,10,11,12,28,29,30],[32]]
def s14_d_2:=[[yO,y4h,y4],[y4h,y2,y0b]]
def s14_x_2:=t16 s14_d_2
def s14_d_3:=[[yP,y2,y4,y2S],[y11,yP,y2,y4],[yd,yO,yP,y4],[yd,yO,y3,y0b],[yO,yP,y2i,y4],[y2,y0,y7C,y4],y7D::q0u,y4h::q0u,[yd,yP,y2,y0b],[yP,y2,y5e,y0b],[yP,y27,y2,y4]]
def s14_x_3:=t16 s14_d_3
def s14_d_4:=[[y2,y3,y0,y4,y2S],y11::qa,yd::yO::qY,[yO,yP,y2,y4],[yO,y2,y3,y4,y0b],[yd,y2,y5f,y0,y4],[y2,y5f,y0,y4],[y2,y3,y0,y4i,y4],yd::yP::q0u,[yd,y2,y3,y0,y0b],y3u::yP::q0u,yP::y2i::q0u,[yP,y2,y0,y4,y5e],y7E::yP::q0u,[yP,y2,y4,y0b],y27::qa]
def s14_x_4:=t16 s14_d_4
def s14_d_5:=[yO::qa,yd::qa,yP::q0u,q26]
def s14_x_5:=t16 s14_d_5
def s14_d_6:=[qa]
set_option maxHeartbeats 0 in
theorem s14_L:Lw true s14_R s14_T 7:=by
  have z:∀ s∈s14_Z,SP true s14_R s14_T s:=zE 0 1 s14_B s10_B s10_L (zS 1 s14_B s3_B s3_L (zE 1 3 s14_B s10_B s10_L (zS 0 s14_B s1_B s1_L (zS 0 s14_B s0_B s0_L (zS 2 s14_B s13_B s13_L (zN))))))
  have tp:TP true s14_R s14_T s14_t:=mTP2 z
  have c:=mDC2 s14_B tp 17 4095 4 12 4096 68736258049 0xffffffffffff s14_PM s14_QM s14_C16 s14_K16
  have l2:=lSF2 s14_d_2 0 [] (dH s14_P 0 0 []) c (LN0 true s14_T 1)
  have n2:2=s14_d_2.length:=rfl
  have l3:=lSF2 s14_d_3 2 s14_x_2 (dH s14_P 7 9 [47615514180]) c l2 n2
  have n3:11=s14_d_3.length:=rfl
  have l4:=lSF2 s14_d_4 11 s14_x_3 (dH s14_P 58 79 [0x6b2b6403785b100645b35718b2bdb9b42b4bab4047591819bebf0b1b3b520c0c1b5a22a9b7400b7]) c l3 n3
  have n4:16=s14_d_4.length:=rfl
  have l5:=lSF2 s14_d_5 16 s14_x_4 (dH s14_P 99 4 [0x1b82b2b811364301e1700b808b3031b6b022b2b9b0b40ba4011b011731e1b093b0b53b755c2020ac3c4a0e180a59500bb0e1b33b5c514100bc0bbbc2b620e03,768]) c l4 n4
  have n5:4=s14_d_5.length:=rfl
  have l6:=lSF2 s14_d_6 4 s14_x_5 (dH s14_P 25 26 [0x21210161314102e07032230803]) c l5 n5
  exact lSr2 s14_B l6

def s15_T:=0x1818181818181818
def s15_R:=[0,1,2]
def s15_E:=[(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s15_B:bOK s15_T s15_R s15_E=true:=by decide +kernel
def s15_Z:List SD:=[]
def s15_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s15_t:Tb:=(s15_C.map (mC true s15_Z),[],[[]],[3,4],[0,1,2,5,6,7])
def s15_PM:=[8,16]
def s15_QM:=[1,2,4,32,64,128]
def s15_C16:=t16 s15_t.cuts
def s15_K16:=t16 (s15_t.kws.map mK)
def s15_P:=[[0,9,1,2,3,4,5,6,7,8,10,11,14,12,13]]
def s15_d_2:=[yt::q3q,[y2,y3,y5g],[y2,y3,y4j],[y2,y3,y3v],[y2,y4f,y3],[y2,y2w,y0],y2v::q3e,[y2,y2j,y0],y4e::q3e,[yO,yL,y3],[y3,y59,y0],y2T::q0L,y3w::q0L,y3t::q0L,[yP,yg,y2]]
def s15_x_2:=t16 s15_d_2
def s15_d_3:=[yt::qr,y2::y3::q3q,y0H::qr,y0R::qr,yK::qr,[y2,y3,y0,y10],yO::qr,yL::qr,y2::yQ::q0L,[y2,y3,y0,y0M],yP::qr,yg::qr]
def s15_x_3:=t16 s15_d_3
def s15_d_4:=[qr]
set_option maxHeartbeats 0 in
theorem s15_L:Lw true s15_R s15_T 5:=by
  have z:∀ s∈s15_Z,SP true s15_R s15_T s:=zN
  have tp:TP true s15_R s15_T s15_t:=mTP2 z
  have c:=mDC2 s15_B tp 0 63 2 6 64 65 4095 s15_PM s15_QM s15_C16 s15_K16
  have l2:=lSF2 s15_d_2 0 [] (dH s15_P 0 0 []) c (LN0 true s15_T 1)
  have n2:15=s15_d_2.length:=rfl
  have l3:=lSF2 s15_d_3 15 s15_x_2 (dH s15_P 18 23 [0x2345678911ab0b2b3b1b1]) c l2 n2
  have n3:12=s15_d_3.length:=rfl
  have l4:=lSF2 s15_d_4 12 s15_x_3 (dH s15_P 12 13 [38780996754096]) c l3 n3
  exact lSr2 s15_B l4

def s16_T:=0x9a009a009a009a0
def s16_R:=[0,1,2,3]
def s16_E:=[(0,4,5),(1,8,10),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B:bOK s16_T s16_R s16_E=true:=by decide +kernel
def s16_Z:=[(65280,4,[2,0,1],true),(3855,4,[3,0,1],false),(13107,5,[0,2,3],false),(52428,4,[0,2,3],false),(43690,4,[1,2,3],false),(42405,4,[0,1,3],false)]
def s16_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(2,1,0),(1,2,0)]),(1,[(0,1,0),(3,2,0)]),(1,[]),(2,[(2,0,1),(3,3,2)]),(2,[]),(3,[(2,0,1)]),(0,[(2,1,0)]),(2,[(0,0,2),(1,3,1)]),(1,[(0,1,0)]),(3,[(0,0,2)]),(1,[(0,2,0)]),(0,[(1,2,0)]),(4,[(1,0,1),(0,3,2)]),(4,[(3,0,2),(1,3,1)]),(0,[(2,2,0)]),(4,[]),(5,[]),(2,[(2,0,1)]),(2,[(0,0,2)]),(0,[]),(3,[]),(4,[(1,0,1)]),(1,[(3,2,0)]),(4,[(3,0,2)]),(2,[(3,1,2)])]
def s16_t:Tb:=(s16_C.map (mC true s16_Z),[],[[]],[5,7,8,11],[0,1,2,3,4,6,9,10,12,13,14,15])
def s16_PM:=[32,128,256,2048]
def s16_QM:=[1,2,4,8,16,64,512,1024,4096,8192,16384,32768]
def s16_C16:=t16 s16_t.cuts
def s16_K16:=t16 (s16_t.kws.map mK)
def s16_P:=[[2,5,4,6,3,19,15,20,9,26,11,25,8,10,14,0],[1,16,27,28,13,29,30,18,31,32,22,7,12,17,21,33],[34,23,35,24,36]]
def s16_d_3:=[[yO,y2,y5h,y4],[yA,y2,y0,y5i]]
def s16_x_3:=t16 s16_d_3
def s16_d_4:=[[y2,y3,y0,y7F,y4],[yO,y2,y0M,y4],yO::y1r::q0u,[yO,y2x,y2,y3,y4],[y2,y3,y0,y7G,y4],[yA,y2,y0,y0M,y4],y1r::yA::q3e,y2x::yA::qr,[y2,y0,y5h,y4],[y2,y0,y5i,y4],y7H::qa,y7I::y2x::q0u]
def s16_x_4:=t16 s16_d_4
def s16_d_5:=[yO::qa,yA::qa,[y2,y0,y0M,y4],y1r::q0u,y2x::qa]
def s16_x_5:=t16 s16_d_5
def s16_d_6:=[qa]
set_option maxHeartbeats 0 in
theorem s16_L:Lw true s16_R s16_T 7:=by
  have z:∀ s∈s16_Z,SP true s16_R s16_T s:=zS 8 s16_B s5_B s5_L (zS 0 s16_B s1_B s1_L (zS 0 s16_B s15_B s15_L (zS 2 s16_B s10_B s10_L (zS 1 s16_B s3_B s3_L (zE 0 2 s16_B s2_B s2_L (zN))))))
  have tp:TP true s16_R s16_T s16_t:=mTP2 z
  have c:=mDC2 s16_B tp 25 4095 4 12 4096 68736258049 0xffffffffffff s16_PM s16_QM s16_C16 s16_K16
  have l3:=lSF2 s16_d_3 0 [] (dH s16_P 2 4 [46261]) c (LN0 true s16_T 2)
  have n3:2=s16_d_3.length:=rfl
  have l4:=lSF2 s16_d_4 2 s16_x_3 (dH s16_P 61 82 [0x4004211b4b4b0113e0133c0b1824889833b5b5080b1b2b0ac124b2b211b9b99b311b3b324144b3b2a]) c l3 n3
  have n4:12=s16_d_4.length:=rfl
  have l5:=lSF2 s16_d_5 12 s16_x_4 (dH s16_P 128 35 [0x411460b633b006003310900c2b70b83341140bab6066b1b16336bbbcbc885bd5be0e1907117bbaac30020e17c41a17171717c51772e0bfc6b7bf5bd335e033,0x5b666c7c8421c917430e1b8be50055030e0]) c l4 n4
  have n5:5=s16_d_5.length:=rfl
  have l6:=lSF2 s16_d_6 5 s16_x_5 (dH s16_P 23 29 [0x2e106b00965602b72202e2b8050ba]) c l5 n5
  exact lSr2 s16_B l6

def s17_T:=0x82cca20082cca2
def s17_R:=[0,1,2,3,4]
def s17_E:=[(0,0,1),(1,1,3),(2,3,7),(3,1,9),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s17_B:bOK s17_T s17_R s17_E=true:=by decide +kernel
def s17_Z:=[(16711680,4,[0,1,2],false),(2863311530,7,[4,3,2,1],true),(2694881440,4,[3,4,1],true),(4042322160,6,[1,0,3,4],false),(3855,4,[1,3,0],false),(11141290,4,[4,1,2],true),(168430090,4,[4,1,3],true),(43690,4,[3,2,1],true),(2863267840,4,[3,1,2],true),(3425946675,4,[0,1,2,4],false),(3233857728,3,[0,3,4],false),(4042264335,7,[1,0,3,2],false),(2863289685,7,[1,2,3,0],false)]
def s17_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,0,1)]),(1,[(2,3,1),(3,4,0)]),(0,[(2,0,1),(0,0,2)]),(2,[]),(3,[(2,1,2),(2,0,2),(1,5,3)]),(0,[(0,0,2)]),(4,[(2,2,1)]),(5,[(2,2,0)]),(5,[(1,0,1)]),(5,[(3,1,0)]),(0,[(2,0,2)]),(4,[(2,2,0)]),(6,[]),(5,[]),(3,[(2,1,2)]),(0,[(2,0,1)]),(3,[(2,1,2),(2,0,2)]),(7,[(3,0,1)]),(3,[(2,1,2),(1,2,3)]),(8,[]),(0,[]),(3,[(2,1,2),(0,0,2)]),(1,[(2,3,1),(1,4,0)]),(5,[(0,2,0)]),(3,[(2,1,2),(2,2,3)]),(3,[(2,1,2),(1,2,3),(0,0,5)]),(4,[]),(9,[]),(3,[(2,0,2),(3,4,3)]),(1,[(3,3,0),(1,4,1),(1,2,1)]),(3,[(0,0,2),(2,1,4)]),(3,[(2,0,2),(1,4,3)]),(1,[(1,3,1)]),(1,[(3,1,3)]),(1,[(1,2,1)]),(1,[(3,1,2)]),(3,[(1,0,2)]),(10,[]),(3,[(2,0,2)]),(3,[(0,0,2)]),(1,[(1,3,1),(2,3,1)]),(3,[]),(1,[(0,3,0),(1,4,1)]),(1,[(0,3,0),(1,2,1)]),(3,[(0,0,3)]),(3,[(2,0,3)]),(1,[(3,3,0),(1,4,1)]),(1,[(3,3,0),(1,2,1)]),(3,[(1,2,3)]),(3,[(2,2,3)]),(3,[(1,2,3),(0,0,4)]),(1,[(0,3,0)]),(11,[]),(1,[(3,3,0)]),(12,[]),(1,[(3,1,0)]),(1,[])]
def s17_t:Tb:=(s17_C.map (mC true s17_Z),[],[[]],[1,5,7,10,11,14,15,17,23],[0,2,3,4,6,8,9,12,13,16,18,19,20,21,22,24,25,26,27,28,29,30,31])
def s17_PM:=[2,32,128,1024,2048,16384,32768,131072,8388608]
def s17_QM:=[1,4,8,16,64,256,512,4096,8192,65536,262144,524288,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s17_C16:=t16 s17_t.cuts
def s17_K16:=t16 (s17_t.kws.map mK)
def s17_P:=[[0,6,13,3,20,12,19,7,1,26,9,37,5,14,41,32],[17,16,33,8,38,4,10,36,11,2,57,60,65,66,86,18],[92,106,56,67,87,107,110,34,35,39,58,59,61,62,63,64],[70,74,75,76,85,90,91,95,96,97,98,102,103,22,105,114],[30,115,132,51,68,69,71,72,73,79,82,88,89,93,21,99],[100,104,108,109,112,113,31,78,81,84,94,101,27,116,53,77],[80,83,111,28,117,120,121,122,131,133,134,140,42,45,46,165],[15,23,24,118,119,123,124,125,126,128,129,130,40,135,136,137],[138,142,144,155,43,162,48,49,52,55,25,29,127,139,141,143],[147,148,149,150,151,152,153,156,157,158,159,160,161,47,170,173],[50,54,146,154,44,163,164,166,167,168,169,171,172]]
def s17_d_3:=[[y5j,y0A,y0c,y3],[y0A,y0c,y5k,y1],[y5l,y0A,y0c,y3],[y0A,y0c,y3,y0E],[y0A,y0c,y1E,y1],[yd,yv,y3,y5m],[yd,y3,y5m]]
def s17_x_3:=t16 s17_d_3
def s17_d_4:=[[yd,y3,y0,y4k,y5n],[yd,y3,y0,y4l,y4k],[y2k,yd,y1E,y0,y1],[y0A,y0c,y3,y5o,y1],y5j::y0A::yd::q0L,[y0A,y0c,y2y,y4,y1],[y0A,y0c,y2z,y4,y1],[y0A,y0c,y3,y3x,y1],[y0A,y0c,yv,y3,y1],[y0A,y0c,y3,y1,yZ],y0A::yd::q24,[y0A,yd,y1E,y0,y1],[yd,yv,y2y,y0,y1],[yd,yv,y2z,y0,y1],y0c::yd::q24,[yd,y3,y2y,y3x,y1],[y0c,yd,yv,y2y,y1],[y0c,yd,y7J,y3,y1],[yd,y2z,y3,y3x,y1],[y0c,yd,yv,y2z,y1],[y0c,yd,y5k,y3,y1],[y5l,y0c,yd,y3],[y0c,yd,yv,y3,y0E],[y0c,yd,y3,y0E],[y0c,yd,yv,y3,y0I],[y0c,yd,y1E,y3,y1],[y11,yd,yv,y3,y0E],[y11,yd,y3,y0E],[y11,yd,yv,y3,y0I],[y11,yd,y3,y3y,y1],[y11,yd,y0q,y3,yZ],y11::y5p::qp,[y11,yd,y3,y2U,y1],[y11,yd,y1E,y3,y1],[yd,yv,y5q,y0,y1],[yd,yv,y5r,y0,y1],yd::yQ::q24,[y5s,yd,y3,y0,y2V],yd::yg::q24,[yd,yv,y3,y0I,y0b],[yd,yv,yq,y3,y0I],[yd,yv,y0B,y0,y1],[yd,yv,yq,y1s,y1],[yd,yv,yq,y0B,y1],[yd,yv,y3,y0,y5t],yd::y3z::q24,[yd,y3,y1t,y0,y0E],[yd,yv,y3A,y0,y0I],[yd,y3,y0,y5u,y1],y5v::yd::q8,[yd,yv,y0,yI,y1],[yd,yv,y2A,y0,y1],yd::y5w::q0L,yd::yf::y2B::q0L,yd::y5x::q8,[y05,yd,y3,y0,yI],yd::y5y::q8,[yd,y2B,y3,yc,y0],y28::q2N,y7K::y28::qp]
def s17_x_4:=t16 s17_d_4
def s17_d_5_0:=[y0A::y2k::q2,[y2k,yd,y3,y0,y4k,y1],[y2k,yd,y3,y0,y4,y5n],[y2k,yd,y3,y0,y4,y4l],[yd,y3,y0,y4,y4l],y2k::q2O,[y0A,yd,y3,y0,y5o,y1],y0A::y0c::q2,y0A::y0c::qp,y0A::yd::yv::q8,y0A::q2O,yd::y3::y2y::qy,yd::y2z::q2,y0c::yd::yv::q8,[y0c,yd,y3,y2y,y4,y1],y0c::yd::y2z::qp,[y0c,yd,y3,y3x,y1],[y0c,yd,yv,y3,y1],[y0c,yd,y3,y1,yZ],[y11,yd,yv,y3,y1],y11::yd::y0q::qp,y11::yd::yf::qp,[y11,yd,y3,y1,yZ],yd::y3::y5q::qy,yd::y5r::q2,y5z::yd::yv::q8,y7L::yd::q2,[yd,y3,y0,y4,y5A,y1],yd::yQ::y0y::q8,yd::yv::yQ::q8,y7M::yd::q2,[yd,y3,y0,y4,y2V,y1],[yd,y3,y0,y2V,y1],yd::yg::y0y::q8,yd::yv::yg::q8,[yd,yv,y3,y0,y0j,y1],yd::yv::q1H,yd::q1H,[yd,yv,y3,y0b,y1],yd::yv::yq::q8,[yd,yv,yq,y3,y1],yd::y3z::yv::q8,yd::yv::q1t,yd::y5B::yv::q8,yd::yv::q24,yd::q24,[yd,yv,y3,y0,y0I,y1],[yd,yv,y3,y0,y0I],yd::yv::y0q::q8,yd::yv::yf::q8,[yd,yv,y3,yc,y0,y1],y7N::yd::q2,[yd,y3,y0,y3y,y1],[yd,y0q,y3,y0,yZ],y5p::yd::q2,[yd,y3,y0,y2U,y1],y05::yd::yf::q0L,yd::y3::y1s::qy,yd::y0B::q2,yd::yq::q2N,yd::yq::y0B::qp,y7O::yd::q2,[yd,y3,y0,yI,y4,y1],yd::y2A::q2]
def s17_d_5_1:=[[yd,y3,y0,y4m,y1],[y05,yd,y3,yc,y0],yd::y1E::q8,yd::y2B::q8,y2W::yQ::q2,[y2,yQ,y3,y0,y4,y0E],[y5s,y2,y3,y0,y4,y2V],y2W::yg::q2,yg::q1n,y7P::qv,[y2,y3,y0,y4,y0I,y0j],[yv,yq,y2,y3,y0j,y1],[yv,y2,y3,y0,y0j,y0E],[yv,y2,y3,y0,y0I,y0j],y2::y0B::q0P,[yq,y2,y1s,y4,y0j,y1],[yq,y2,y0B,y4,y0j,y1],y2A::y2::q0P,y7Q::qb,yv::y2::y0B::qy,[yv,y2,y3,y0,y4,y5t],y3z::q1n,[y2,y3,y1t,y0,y4,y0E],[yv,y2,y3,y0,y3y,y1],yv::y2::q1H,[yv,y3A,y2,y0,y4,y0I],[yv,y2,y3,y4,y0I,y0b],[yv,yq,y2,y3,y4,y0I],[y2,y3,y4,y0I,y0b],yv::y4g::q8,yv::y2::y1s::qy,[yv,yq,y2,y1s,y4,y1],[yv,yq,y2,y0B,y4,y1],[y2,y3,y0,y5u,y4,y1],y5v::qb,[yv,y2,y0,yI,y4,y1],yv::y2A::q2Q,[yv,y2,y3,y0,y4m,y1],y7R::qa,y5w::qa,[y2,y3,y2U,y0b,y1],yf::y2::y2B::qY,y28::y0B::q2,y28::q2,y2::y0B::q2N,[y7S,yq,y2,y3,y1s,y4],yq::y28::y0B::qp,yq::y28::qp,y5x::qb,[y05,y2,y3,y0,yI,y4],[y2,y3,y0,y4,y7T,y1],y2::y5y::q2,[y2,y2B,y3,yc,y0,y4]]
def s17_d_5:=(s17_d_5_0++s17_d_5_1)
def s17_x_5:=t16 s17_d_5
def s17_d_6_0:=[y2k::yd::q2,y0A::yd::q2,y0c::yd::q2,y0c::yd::qp,y11::yd::qp,y5z::yd::q2,yd::yQ::q2,yd::yg::q2,yd::y0y::q8,yd::y3::q0P,yd::yv::q2,yd::yv::q8,yd::y0q::q2,yd::yf::q2,yd::q1I,yd::yq::q2,yd::yq::qp,yd::y3::yc::qy,q2O,y05::yd::q8,[y2,y3,y0,y4,y5A,y1],y2::yQ::y0y::q2,yv::q27,[y2,y3,y0,y4,y2V,y1],yg::q3R,yv::yg::qb,y2W::q2,y2X::q0r,[y2,y0y,y3,y0,y0j,y1],yv::y2::y3::q0P,[yv,y2,y3,y0,y0j,y1],y2::y0q::y3::q0P,[y2,y3,y4,y0j,y0b,y1],yq::y2::y3::q0P,[yq,y2,y3,y4,y0j,y1],y2::y3::yc::q0P,[y2,y3,y0,y4,y5C,y0j,y1],y3z::yv::qb,yv::y2::y3::y1t::qy,y5B::yv::qb,yv::q1n,q1n,[yv,y2,y3,y0,y4,y0I,y1],yv::y2::q1H,y2::q1H,yv::y1r::qv,yv::q3S,yv::yf::qb,yv::y2::q1I,yv::yq::qb,yv::yq::q0r,yv::q1a,y4g::q2,y2::y7U::qp,[y2,y3,y0,y4,y7V],[y2,y3,y7W,y0,y4],[y2,y3,y0,y4,y3y,y1],[y2,y0q,y3,y0,y4,y7],y2::y0q::q1I,[y2,y0q,y3,y0,y4,yZ],yC::yf::qa,[yC,y2,y3,yc,y0,y4],[y2,y3,y0,y4,y2U,y1],yf::y2::q1I]
def s17_d_6_1:=[y05::yf::qa,y5D::q2,[y2,y3,y0,y5E,y4,y1],y2C::qb,y2::y3::y1s::qy,y2::y0B::q2,yq::y2::q2N,yq::y2::y0B::qp,[y2,y3,y0,yI,y4,y1],y2A::qb,[y2,y3,y0,y4,y4m,y1],[y05,y2,y3,yc,y0,y4],y4n::q2,[y2,y3,y0,y4,y1T,y1],[y2,y0,y4,y1T,y1],y3A::qb,y3A::q2Q,yB::q0r,y2::y1E::q2,y3B::qb,y2::y3::y7X::qy,y2::y2B::q2]
def s17_d_6:=(s17_d_6_0++s17_d_6_1)
def s17_x_6:=t16 s17_d_6
def s17_d_7:=[yd::q2,q27,yg::qb,q3R,y2::y3::q0P,yv::qb,y1r::qb,q3S,y2::y3::q1g,yC::qb,yf::qb,q2R,y2::q1I,yq::qb,yq::q0r,q1a,[y2,y3,y0,ya,y4,y1],qZ,y05::qb,y9::qb]
def s17_x_7:=t16 s17_d_7
def s17_d_8:=[qb]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_L:Lw true s17_R s17_T 9:=by
  have z:∀ s∈s17_Z,SP true s17_R s17_T s:=zS 16 s17_B s1_B s1_L (zS 1 s17_B s8_B s8_L (zS 5 s17_B s4_B s4_L (zS 4 s17_B s11_B s11_L (zS 0 s17_B s0_B s0_L (zS 1 s17_B s3_B s3_L (zS 1 s17_B s6_B s6_L (zS 1 s17_B s2_B s2_L (zS 17 s17_B s5_B s5_L (zE 1 3 s17_B s12_B s12_L (zS 6 s17_B s7_B s7_L (zE 2 4 s17_B s14_B s14_L (zE 0 4 s17_B s16_B s16_L (zN)))))))))))))
  have tp:TP true s17_R s17_T s17_t:=mTP2 z
  have c:=mDC2 s17_B tp 57 8388607 9 23 8388608 (oL [70368752566273,0x80000100000200,2199023517696,16]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,134217727]) s17_PM s17_QM s17_C16 s17_K16
  have l3:=lSF2 s17_d_3 0 [] (dH s17_P 0 0 []) c (LN0 true s17_T 2)
  have n3:7=s17_d_3.length:=rfl
  have l4:=lSF2 s17_d_4 7 s17_x_3 (dH s17_P 68 113 [0x80bebfbfbee03cfd03bec0bed1c0d10bab11b1b133b1cfb1e1337d0b8c0babab1b1b8c0ab1d1d2bab1bae0bbd3baaa0e51a00ba10babd5bd]) c l3 n3
  have n4:60=s17_d_4.length:=rfl
  have l5_0:=lSF2 s17_d_5_0 60 s17_x_4 (dH s17_P 505 113 [0x270bfcf8bf80cf0a1a88a801a1e001010d070c07d1332b2377c02d2d3d422be2c1bee0c22872c17c80101c2f35f09f0a1031031031d533f0ad53b6f0bf0cd27,0x3f0db1d61b11d77b2d3b13d8331f0c1d7b131b1b112d43e0b1f243e1b1f1cb62d63f0dd8725c1372c17b1b1f0eb1f25b1f1db1b11bbb11312c2b11311b1f0fb1,0xe0b62b65b6e1337e1f26bbf1ebbd9bbbbb5c37c9b57f10f117a1b1bbc4bbc47733c9bbdabb77db13061b806c566dbc56435110f1235011b610101b6881b608b6,0x110f1f06b6f13f13dc0040addde1a88a801a1e0337722001b64040ddb6b600b6b6334df732277b23004040def14f1500df4f20f00f010084f02b8c8b8e0f0ef2,0x600f00babaf01840044f02b8c8b8f0bf25babaf1eb8600b8f12babadc6006e000ba604024488aaf1dd9aa4464f1620600604f03c66caf174b511c38860e2711c,0x90016f18b58f10a1f1188a108104010a0ae01f18acba11a1a00110031073001dff13f140b2107b21f1303f153531f361ca00f273f190c6f17]) c l4 n4
  have l5_1:=lSF2 s17_d_5_1 60 s17_x_4 (dH s17_P 209 78 [0x1c488411c4f1ac614c40e01040b5b56f0461611f361f36f1911f370077d0f09f0fda0e1f4ff4f007e12e1006060cb600cbf046f121f1f90dc4f21220040810e0,0x10011df08f20f28f00f010080f160dd0deae10a9a119f28004f2122101f140101f15f030e03c611ca01f171146e04e0ae3f18aaf50f509040519a940cb8f05bd,0xe0f0533f05bdf05bde0f060191f06bd3bdf22f06bdbdf05bdbd3b200f27f1bf1990f1a0f04f1b3]) c l4 n4
  have l5:=(LNa l5_0 l5_1)
  have n5:117=s17_d_5.length:=by decide +kernel
  have l6_0:=lSF2 s17_d_6_0 117 s17_x_5 (dH s17_P 1794 107 [0xbf2771331cf2b41d0040c01d172bf72288202b70e022d22bf2771331d32b71001bf7722d4c12e272c27f35f3522c82331f091f0a113e010012d47323b21331b2,0xb212d5b121b11b1b11e02b221f0b1f0c2f0d2cc1b1b112722c177551b1b11b12e0d6b11b1b11b1b1d7b12b12b223b23b22b22cd3bbb23b2b227273e027bb772e,0xd87f24bbbbf1c7bbf0e72bb001f251f1d13311261e02e070012f0f1421e071217f2611b23e1110f1e101001b2331d9c3b21e37c911b23e11101f10f11110210,0x113b23dadbb21e072e17227227227200722b7022022006020d9f13f13da40044004772e2827202c50e22213132c5b74210012728772288001331c5214040f12,0x1f1f202c520e02b62dcdd2de22424b722c288b722c222d5d62b6d82f0f242e1dfb6b6f14f154f206f0046f01f16c3b6b6dbf034e1c6cab64b617f1711f24b5b5,0x14001331014f181102114f03400141e041cb1e07f2711f1cb5b5a1001331014f191102114c6104041e0a1f1a27273e0223327200702e0dc0b233b2400422b200,0x4020b2b200b2317381721331f041f06003310011b2b212dd032b2301001e127221272775510011f221f292b22100102e0de0100100402017f3811b233411f39f,0x2a11b24ca140e014f2b110233b2130031141f2cd22c821d72c4f0e11020121080221c4c411cb00616f3a00661001100c402272202202f3b02201202627271272,0x211200211f37f37110601f1a1f2c00615e0f1e5858bc5b0b032301bc15513bc3150591e00013f3cd90310b0031b0133031f3d1c3b025e2f10f1158585b9b0b00,0x3831b915513b93150119e0190f51061b93f3eda31ceb0ce13f3f1db27272272270787202007f3cf05f05f3e0220400402e1040040e1157155151505315010015,0x7570757201001022010010e12e6b02e0b0f40b0b00e04f2df41c5220b0f0722828f2ef2ff41b0f41b0224400612e03232e00b00e0bcbc002b02bcbc3354004bc,0x4b0f4213132bc131322f43f44bc2131b32e0323202f070e22f07421001b0f4541b01f5213162040413f30b04f53b91f461df31b9f541f1400f47841f15f02b8b,0x8f0200f46f1bf1bf54f2e4848f02f0244f024f200f2e40e04e16b86b866b866b806b86b864f000600b8f3df1bf1bf3f0440600604e106600660e2144f0102448,0xe1aa1f28f281f2ff2d4468e2f12f16af2ff21a4f67f55f568ebf1f8e21991af2d8a14499119f5719a1e29a1f212f40004f212e1f582b02e3120061f030f47206,0x10c64233200b02533b944040f554f572e1dc220b020b9b9002b942b941331133141f59f30ddb91b331233200f07214040f561922f5af5bb92e2de0f0720e01f6,0x8f4811361caf5cf5d4f5e227272272270787202007b0e102e0f580400402e1040040e11575515757075720100115150531501001022010010e12272272272270,0x727202007b0e102e10600602e1060060e1272710011272210727201001199102201010e3221209f3144f314f18f318f3184f47620e11414913131e20016e0466,0xe196f5f1144169166493f49344f49f49940e0440933f699440091144946e24cb660e196f606b0441e169f5f11aa660099446e24994e111690303646e44b099f,0x3244004e19f3344f334f19f338f338b040086904094f6144131311a1a19880a01933f620e094f614402933b094e0f62b0904011aa94]) c l5 n5
  have l6_1:=lSF2 s17_d_6_1 117 s17_x_5 (dH s17_P 799 62 [0xa9f60ae0f4aaa11aa0099ae5f1aaa5757153351038720100113310220100103215010030e15e085852110e3131325028010015885001331028010015e02110e1,0x25e18585e0f041151b01b0f59115153b03003309190b0061b0558585f6af6b85e2f06110ce33515033010011ce515f42f3011ce55955151f345f345b05e03535,0xf2211f43f5a1103b309190f6c0415e0f341f3415e0ce59535e0f6df6e35e0f29110b3301001f44f5b115e28585f39515b01e0b0f5c91b01155303b0b050b0f6f,0x9330b0039f6358851103310f70f48030035e2f2a11f45f5d11f325e34f2b58585f4b4f5ef71b0f48b0941415513430e211414193304036e0f646963e06116e4,0x4f2cf6399f4c004e127271272210787201001199102201001022120100100602027272e282819910220e01001221313020810011272210727202727100102212,0x1919100102020e1100128820013310280140098827272e3199102201404091922942e0772199102201040191272210727201200210221201900410020021571,0x551515053150100157570757201001022010010e168686e44f3a00133104101001f65f654400446886001331041016020b016e24b0b044b006044aa28282e10e,0x31331028010012e08282e3f3b22001331028016060f4a100600f4a22f64622]) c l5 n5
  have l6:=(LNa l6_0 l6_1)
  have n6:86=s17_d_6.length:=by decide +kernel
  have l7:=lSF2 s17_d_7 86 s17_x_6 (dH s17_P 1523 33 [0xbf2cf2d0c02b2d122b4b4d2242d3b2b2d42c1c2c8f092f0a44d52b2f0bf0cf0d2d6b24b224d72d841538553853533533535355d331353e1155155f2415521516,0x15193b33e015f1cb0f0eb0199113b31531531391991153838553e0155155f2515521516151953533533535355d431353153e0b33f1db0f0fb0199113b3153131,0x3199102782b4722f26082272272272270272722c10200722b705223b303225f1e02202060204f1ccecef1d2d92e002400402e1040040e1b42b42b4b42b4b42e0,0xb42c22b4b428b4b428b4242b0bcbcb02d92c3c92e2f104e1b02bcf11dadb2b05bc3b05bc3c544bcc3b7c92424f1294646b09b7b78e1b7b72e0f1f5b93b93dc5c,0x3c9b4dd94de6df46f14f159f20b78b78b7b78b7b782b78b72b7c8f098b7848f0eb9b9f0f22c3c92f002f014e1f162b9f03c6ca2f1744b9242402728b408722f1,0x822b405223b303225cb02202026f2702024f192272272272270727202007b0e102e1f002400402e1040040e119b58b5f0818f08b5f08b519b59f0814b5f08f08,0xf0ab519b5b5f0816e015131315129f1a194219919914f10f0146f046e01919f0619419119116f226196e906e0406006e00806689b0b0904e106f04606e19604e,0x106006656f4d0305636b3040060020602040660668086e19056303650204060206eb06e0406600669f32f32904e1066066f29604e106f38006600600419b5818,0xb5f236e015131315129f391942199f23b5b0b519b59f2314b5f23f23d5b51b5b5119914b0f164196e0f29619f2a1941e2966f2b1535305385b4755f2c0835335,0x30357201003055f3a5f3b05133102201001155cd03305060504332150310030e1cc3cc323cc2f0b33cc33cc3cc3432f11f032b333b3f0644f2ab3cdb32424b3b,0x334b3315383855155f3c155f3d1553e0151615195353353535355355f0c31353153b33b3152dac6214411533b3b33321534153914215cd5e0cd5f515f3eb3b3c,0xc5459cd5cd525cd2f0d595452dbca2944924245353153855383533535355d631353155f3f5f40151533b314c5f1741966f381155155f2d15523e013b3153e061,0x5331966f071272712722102782b4722f2e080727201200211991022f2f2f422f432f4402022010401905132b3152f45030221201900410220240260202626266,0x26620626264d706002660806289f4bf4b904406f22006e0f5206066f3004e10600665030563026020604602202728b408722f66022f53022f4605223b303225f,0x4d02202627272272270272722d802200279f4cf4c9022060606f2b02e106f0700660202026190818041904190415031305066022f4e2f4e21929f4e102424010,0x11991044019004104414010010206026]) c l6 n6
  have n7:20=s17_d_7.length:=rfl
  have l8:=lSF2 s17_d_8 20 s17_x_7 (dH s17_P 46 99 [0xc7b4c7b4c7c7b4b3c7b4c7b4c7c7bfb4c7b4f66b4cfb3b3d0c0d1d2d3d4c1c2c8f09b3f0ad5f0bb3f0cb3f4db3f0dd6d7d8]) c l7 n7
  exact lSr2 s17_B l8

def s18_T:=0x1e1e1e1e1e1e1e1e
def s18_R:=[0,1,2]
def s18_E:=[(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s18_B:bOK s18_T s18_R s18_E=true:=by decide +kernel
def s18_Z:List SD:=[]
def s18_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s18_t:Tb:=(s18_C.map (mC true s18_Z),[],[[]],[1,2,3,4],[0,5,6,7])
def s18_PM:=[2,4,8,16]
def s18_QM:=[1,32,64,128]
def s18_C16:=t16 s18_t.cuts
def s18_K16:=t16 (s18_t.kws.map mK)
def s18_P:=[[0,1,2,3,4]]
def s18_d_1:=[q3q]
def s18_x_1:=t16 s18_d_1
def s18_d_2:=[y2::q3q,y3::q3q,q3q,y0H::q0L,y0R::q3e]
def s18_x_2:=t16 s18_d_2
def s18_d_3:=[qr]
set_option maxHeartbeats 0 in
theorem s18_L:Lw true s18_R s18_T 4:=by
  have z:∀ s∈s18_Z,SP true s18_R s18_T s:=zN
  have tp:TP true s18_R s18_T s18_t:=mTP2 z
  have c:=mDC2 s18_B tp 0 15 4 4 16 4369 65535 s18_PM s18_QM s18_C16 s18_K16
  have l1:=lSF2 s18_d_1 0 [] (dH s18_P 0 0 []) c (LN0 true s18_T 0)
  have n1:1=s18_d_1.length:=rfl
  have l2:=lSF2 s18_d_2 1 s18_x_1 (dH s18_P 2 2 [0]) c l1 n1
  have n2:5=s18_d_2.length:=rfl
  have l3:=lSF2 s18_d_3 5 s18_x_2 (dH s18_P 5 5 [4660]) c l2 n2
  exact lSr2 s18_B l3

def s19_T:=0x9890989098909890
def s19_R:=[0,1,2,3]
def s19_E:=[(0,4,5),(1,4,6),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s19_B:bOK s19_T s19_R s19_E=true:=by decide +kernel
def s19_Z:=[(65280,4,[0,1,2],false),(255,4,[2,0,1],false)]
def s19_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,0,2),(3,1,3)]),(0,[(1,1,2),(3,0,3)]),(1,[]),(0,[]),(1,[(0,1,0)]),(0,[(1,0,2)]),(1,[(3,1,0)]),(0,[(3,0,2)]),(1,[(0,2,0)]),(0,[(1,1,2)]),(1,[(3,2,0)]),(0,[(3,1,2)])]
def s19_t:Tb:=(s19_C.map (mC true s19_Z),[],[[]],[4,7,11,12,15],[0,1,2,3,5,6,8,9,10,13,14])
def s19_PM:=[16,128,2048,4096,32768]
def s19_QM:=[1,2,4,8,32,64,256,512,1024,8192,16384]
def s19_C16:=t16 s19_t.cuts
def s19_K16:=t16 (s19_t.kws.map mK)
def s19_P:=[[2,3,12,13,14,15,16,17,18,19,20,0,1,4,5,6],[7,8,9,10,11,21,22,23]]
def s19_d_3:=[[yt,yi,y0,y4],[y2,y3,y5g,y4],[y2,y3,y4j,y4],[y2,y3,y3v,y4],[y2,y4f,y3,y4],[y2,y2j,y0,y4],y4e::q0u,y3w::qY,y3t::qY]
def s19_x_3:=t16 s19_d_3
def s19_d_4:=[yt::qa,[y2,y3,yi,y0,y4],y0H::qa,y0R::qa,yK::qa,[y2,y3,y0,y10,y4],yO::qa,yL::qa,y2::yQ::qY,[y2,y3,y0,y0M,y4],yP::qa,yg::qa]
def s19_x_4:=t16 s19_d_4
def s19_d_5:=[qa]
set_option maxHeartbeats 0 in
theorem s19_L:Lw true s19_R s19_T 6:=by
  have z:∀ s∈s19_Z,SP true s19_R s19_T s:=zS 8 s19_B s0_B s0_L (zS 0 s19_B s1_B s1_L (zN))
  have tp:TP true s19_R s19_T s19_t:=mTP2 z
  have c:=mDC2 s19_B tp 12 2047 5 11 2048 17600780175361 0x7fffffffffffff s19_PM s19_QM s19_C16 s19_K16
  have l3:=lSF2 s19_d_3 0 [] (dH s19_P 2 4 [45233]) c (LN0 true s19_T 2)
  have n3:9=s19_d_3.length:=rfl
  have l4:=lSF2 s19_d_4 9 s19_x_3 (dH s19_P 42 50 [0x122013410561010b278b3010110b4b510b69ab7010110b8b9]) c l3 n3
  have n4:12=s19_d_4.length:=rfl
  have l5:=lSF2 s19_d_5 12 s19_x_4 (dH s19_P 24 31 [0x234567890e110ababbbc0e110e010e0]) c l4 n4
  exact lSr2 s19_B l5

def s20_T:=0x282c2820282c282
def s20_R:=[0,1,2,3,4]
def s20_E:=[(0,0,1),(1,1,3),(2,1,5),(3,6,14),(4,14,30)]
set_option maxHeartbeats 0 in
theorem s20_B:bOK s20_T s20_R s20_E=true:=by decide +kernel
def s20_Z:=[(2852170240,4,[4,1,2],true),(2863267840,4,[3,1,2],true),(3233857728,3,[0,3,4],false),(255,4,[0,1,2],false),(65535,6,[1,2,0,3],false),(65280,4,[1,2,0],false),(16711680,4,[0,1,2],false)]
def s20_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,0,2)]),(0,[(0,0,1)]),(1,[(0,1,0),(3,3,2)]),(1,[(0,2,0),(2,1,3)]),(2,[]),(3,[(0,0,1)]),(1,[]),(1,[(0,1,0)]),(1,[(0,2,0)]),(3,[(2,0,1)]),(3,[(0,0,2)]),(3,[(2,0,2)]),(4,[(0,0,1),(1,0,1)]),(5,[]),(4,[(2,0,1),(3,4,2)]),(4,[(3,0,1),(3,4,2)]),(6,[]),(3,[]),(0,[]),(0,[(2,1,0)]),(0,[(2,2,0)]),(4,[(0,2,0)]),(4,[(0,2,1)]),(4,[(0,0,1)]),(4,[(1,0,1)]),(4,[(2,0,1)]),(4,[(3,0,1)]),(4,[])]
def s20_t:Tb:=(s20_C.map (mC true s20_Z),[],[[]],[1,7,9,14,15,17,23,25],[0,2,3,4,5,6,8,10,11,12,13,16,18,19,20,21,22,24,26,27,28,29,30,31])
def s20_PM:=[2,128,512,16384,32768,131072,8388608,33554432]
def s20_QM:=[1,4,8,16,32,64,256,1024,2048,4096,8192,65536,262144,524288,1048576,2097152,4194304,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s20_C16:=t16 s20_t.cuts
def s20_K16:=t16 (s20_t.kws.map mK)
def s20_P:=[[4,6,0,13,5,16,18,8,7,10,28,29,31,17,30,32],[33,1,34,35,37,2,3,9,11,36,38,39,40,41,42,27],[19,20,21,22,43,44,46,49,52,55,56,58,61,12,14,15],[23,45,24,47,48,25,50,51,26,53,54,57,59,60,62]]
def s20_d_3:=[y5F::y4o::q0L,y4p::y28::q0L]
def s20_x_3:=t16 s20_d_3
def s20_d_4:=[y2X::yt::q0W,y2C::yK::q1b,[y3w,y2,yQ,y4,y1],[y05,y2,yQ,y0M,y4],y05::y2i::qY,y05::y4q::qY,y4o::q1t,[y5F,y2,y3,y1t,y0],y28::y0B::q8,y4p::y2::y0B::q0L]
def s20_x_4:=t16 s20_d_4
def s20_d_5:=[y4r::qb,y26::qb,yt::y2::yQ::qy,yg::yt::q2Q,yt::q2i,[yt,y2,y0y,y0,y1],yt::q0R,[y0H,y2,y0y,y0,y1],y2v::qb,yK::q1u,yP::yK::q0r,yK::q2i,yK::q0R,[yK,y2,y3,y09,y1],[yO,y2,y3,y09,y1],[y2,yQ,y0M,y4,y1],y05::y2::yQ::qY,y3w::qb,[y05,y2,y3,y0,y0M,y4],y2i::qb,y2i::q2,y05::yP::qa,y4q::qb,y4q::q2,y05::yg::qa,y2X::qv,y2::q1t,yC::yv::qr,ye::yv::qr,[y2,y3,y7Y,y0,y4],yC::yq::qr,y2C::qv,y2::y0B::q8,ye::yq::qr,y2::y4s::qY]
def s20_x_5:=t16 s20_d_5
def s20_d_6:=[yt::qb,y0H::qb,yK::qb,yO::qb,q27,[y2,y3,y0,y0M,y4,y1],yP::qb,yg::qb,q2i,yv::qv,yC::qa,q0R,yq::qv,ye::qa,y05::qa]
def s20_x_6:=t16 s20_d_6
def s20_d_7:=[qb]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_L:Lw true s20_R s20_T 8:=by
  have z:∀ s∈s20_Z,SP true s20_R s20_T s:=zS 9 s20_B s6_B s6_L (zS 17 s20_B s6_B s6_L (zS 6 s20_B s7_B s7_L (zS 0 s20_B s1_B s1_L (zS 0 s20_B s19_B s19_L (zS 8 s20_B s0_B s0_L (zS 16 s20_B s1_B s1_L (zN)))))))
  have tp:TP true s20_R s20_T s20_t:=mTP2 z
  have c:=mDC2 s20_B tp 28 16777215 8 24 16777216 (oL [281474993487873,68719480832,281474993487873]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) s20_PM s20_QM s20_C16 s20_K16
  have l3:=lSF2 s20_d_3 0 [] (dH s20_P 2 3 [694]) c (LN0 true s20_T 2)
  have n3:2=s20_d_3.length:=rfl
  have l4:=lSF2 s20_d_4 2 s20_x_3 (dH s20_P 8 13 [0xbabba2ab0b6b0]) c l3 n3
  have n4:10=s20_d_4.length:=rfl
  have l5:=lSF2 s20_d_5 10 s20_x_4 (dH s20_P 231 31 [0x20041241048004244004a4e080470422008bc0e1bc80e020091291098097007200799b0979707220e17bd0e1bd7b30e8d2b14342b1b343b1420e7d3b4342b42,0x40e7d4b5342b52420405b2a0e3ba0ba56b760e4223b8003e0b60030e0c50e033003230e0c6010e41044003e0b60e130c5040205b2b00e1bb0bb5006be6022003,0xb90e33300320030c60e01010e0440e3]) c l4 n4
  have n5:35=s20_d_5.length:=rfl
  have l6:=lSF2 s20_d_6 35 s20_x_5 (dH s20_P 566 38 [0x22a00b042244114200200b3b1b44b564c71e1b76c716101220e3232045001100430220e0160e0bcb80e2110e16100a00be2242244114002002b9bfc06c81c1,0x9c269c81e161010e12200232045001100430e0220160e4bdc30e21161a202b30b90e3452023004300110e0c90e7d5cad620200c90ec452023004300110d7cb00,0x2120d8d90e323204500110043bf0eadacc002120dbdc0e323204500110043b10eaddcd485e04b4b500b88c000848843e045005de4544540e14b208504b208502,0xe133523023df2332336202620232320e13303ce03303cf01e3311001f001e2511001e0001e20e15503ce05503d00b7007475e04c1c200c3747744505f010e24b,0x207503e04544544b207502e23023f023352332336202620232320e13303d003303d101e3001f031131e251001e0001e30e15503cf05503d10422141141341141,0x341312121212212212cacbcccd452234452234]) c l5 n5
  have n6:15=s20_d_6.length:=rfl
  have l7:=lSF2 s20_d_7 15 s20_x_6 (dH s20_P 47 65 [0xa1b01b31b115131e2b4b5b7b85be33b953c411bf35c033c153c411c233c411c33]) c l6 n6
  exact lSr2 s20_B l7

def s21_T:=0x2ca02ca02ca02ca
def s21_R:=[0,1,2,3]
def s21_E:=[(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s21_B:bOK s21_T s21_R s21_E=true:=by decide +kernel
def s21_Z:=[(43690,3,[3,2,1],true),(43605,5,[1,2,0],false)]
def s21_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s21_t:Tb:=(s21_C.map (mC true s21_Z),[],[[]],[1,3,6,7,9],[0,2,4,5,8,10,11,12,13,14,15])
def s21_PM:=[2,8,64,128,512]
def s21_QM:=[1,4,16,32,256,1024,2048,4096,8192,16384,32768]
def s21_C16:=t16 s21_t.cuts
def s21_K16:=t16 (s21_t.kws.map mK)
def s21_P:=[[1,0]]
def s21_d_4:=[qa]
set_option maxHeartbeats 0 in
theorem s21_L:Lw true s21_R s21_T 5:=by
  have z:∀ s∈s21_Z,SP true s21_R s21_T s:=zS 1 s21_B s9_B s9_L (zE 0 3 s21_B s15_B s15_L (zN))
  have tp:TP true s21_R s21_T s21_t:=mTP2 z
  have c:=mDC2 s21_B tp 2 2047 5 11 2048 17600780175361 0x7fffffffffffff s21_PM s21_QM s21_C16 s21_K16
  have l4:=lSF2 s21_d_4 0 [] (dH s21_P 3 4 [4320]) c (LN0 true s21_T 3)
  exact lSr2 s21_B l4

def s22_T:=0x88fa88fa88fa88fa
def s22_R:=[0,1,2,3]
def s22_E:=[(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s22_B:bOK s22_T s22_R s22_E=true:=by decide +kernel
def s22_Z:List SD:=[]
def s22_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s22_t:Tb:=(s22_C.map (mC true s22_Z),[],[[]],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
def s22_PM:=[2,8,16,32,64,128,2048,32768]
def s22_QM:=[1,4,256,512,1024,4096,8192,16384]
def s22_C16:=t16 s22_t.cuts
def s22_K16:=t16 (s22_t.kws.map mK)
def s22_P:List (List Nat):=[]
def s22_d_3:=[qa]
set_option maxHeartbeats 0 in
theorem s22_L:Lw true s22_R s22_T 4:=by
  have z:∀ s∈s22_Z,SP true s22_R s22_T s:=zN
  have tp:TP true s22_R s22_T s22_t:=mTP2 z
  have c:=mDC2 s22_B tp 0 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) s22_PM s22_QM s22_C16 s22_K16
  have l3:=lSF2 s22_d_3 0 [] (dH s22_P 0 0 []) c (LN0 true s22_T 2)
  exact lSr2 s22_B l3

def s23_T:=0xa8eca8eca8eca8ec
def s23_R:=[0,1,2,3]
def s23_E:=[(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s23_B:bOK s23_T s23_R s23_E=true:=by decide +kernel
def s23_Z:List SD:=[]
def s23_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s23_t:Tb:=(s23_C.map (mC true s23_Z),[],[[]],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
def s23_PM:=[4,8,32,64,128,2048,8192,32768]
def s23_QM:=[1,2,16,256,512,1024,4096,16384]
def s23_C16:=t16 s23_t.cuts
def s23_K16:=t16 (s23_t.kws.map mK)
def s23_P:List (List Nat):=[]
def s23_d_3:=[qa]
set_option maxHeartbeats 0 in
theorem s23_L:Lw true s23_R s23_T 4:=by
  have z:∀ s∈s23_Z,SP true s23_R s23_T s:=zN
  have tp:TP true s23_R s23_T s23_t:=mTP2 z
  have c:=mDC2 s23_B tp 0 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) s23_PM s23_QM s23_C16 s23_K16
  have l3:=lSF2 s23_d_3 0 [] (dH s23_P 0 0 []) c (LN0 true s23_T 2)
  exact lSr2 s23_B l3

def s24_T:=0x8ea08ea08ea08ea
def s24_R:=[0,1,2,3]
def s24_E:=[(0,0,1),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s24_B:bOK s24_T s24_R s24_E=true:=by decide +kernel
def s24_Z:=[(52428,3,[0,2,3],false)]
def s24_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s24_t:Tb:=(s24_C.map (mC true s24_Z),[],[[]],[1,3,5,6,7,11],[0,2,4,8,9,10,12,13,14,15])
def s24_PM:=[2,8,32,64,128,2048]
def s24_QM:=[1,4,16,256,512,1024,4096,8192,16384,32768]
def s24_C16:=t16 s24_t.cuts
def s24_K16:=t16 (s24_t.kws.map mK)
def s24_P:=[[0]]
def s24_d_4:=[qa]
set_option maxHeartbeats 0 in
theorem s24_L:Lw true s24_R s24_T 5:=by
  have z:∀ s∈s24_Z,SP true s24_R s24_T s:=zS 2 s24_B s7_B s7_L (zN)
  have tp:TP true s24_R s24_T s24_t:=mTP2 z
  have c:=mDC2 s24_B tp 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s24_PM s24_QM s24_C16 s24_K16
  have l4:=lSF2 s24_d_4 0 [] (dH s24_P 2 2 [0]) c (LN0 true s24_T 3)
  exact lSr2 s24_B l4

def s25_T:=0x88ae8c0088ae8c
def s25_R:=[0,1,2,3,4]
def s25_E:=[(0,6,7),(1,0,2),(2,2,6),(3,1,9),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s25_B:bOK s25_T s25_R s25_E=true:=by decide +kernel
def s25_Z:=[(2694881440,3,[1,3,4],false),(168430090,3,[1,3,4],false),(3435973836,4,[4,3,2,0],true),(65535,4,[0,1,3,2],false),(4027576335,6,[0,1,2,4],false),(252645135,5,[1,0,3,4],false)]
def s25_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[(2,1,2)]),(5,[])]
def s25_t:Tb:=(s25_C.map (mC true s25_Z),[],[[]],[2,3,7,9,10,11,13,15,19,23],[0,1,4,5,6,8,12,14,16,17,18,20,21,22,24,25,26,27,28,29,30,31])
def s25_PM:=[4,8,128,512,1024,2048,8192,32768,524288,8388608]
def s25_QM:=[1,2,16,32,64,256,4096,16384,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s25_C16:=t16 s25_t.cuts
def s25_K16:=t16 (s25_t.kws.map mK)
def s25_P:=[[0,1,2,3,10,6,16,5,7,8,9,11,12,13,14,15],[17,4,18,19,21,20]]
def s25_d_4:=[q28,y2::y2j::qp,y2Y::q0r,y2l::q2Q,yd::yA::q8,[yA,y2,y5G,y0,y1],y2l::yA::q0W,[y2,y3,y0,y4,y4t],[yd,y2,y3,y0,y4t],[yd,y2,y3,y0,y5H],q3f,[y2,y3,y4,y1,y1U],q0S,q1h,q2j,y05::q0a]
def s25_x_4:=t16 s25_d_4
def s25_d_5:=[yt::qb,[y2,y3,y10,y4,y1],yA::qb,yA::qv,yd::qb,yd::qv,yl::qb,yP::q0r,q3R,yv::qb,yC::qb,qu,qZ,y05::qb]
def s25_x_5:=t16 s25_d_5
def s25_d_6:=[qb]
set_option maxHeartbeats 0 in
theorem s25_L:Lw true s25_R s25_T 7:=by
  have z:∀ s∈s25_Z,SP true s25_R s25_T s:=zS 5 s25_B s7_B s7_L (zS 1 s25_B s7_B s7_L (zS 2 s25_B s22_B s22_L (zS 0 s25_B s23_B s23_L (zE 2 3 s25_B s11_B s11_L (zS 0 s25_B s24_B s24_L (zN))))))
  have tp:TP true s25_R s25_T s25_t:=mTP2 z
  have c:=mDC2 s25_B tp 6 4194303 10 22 4194304 (oL [17592190238721,0x4000010000040,72057611217801216,262144]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) s25_PM s25_QM s25_C16 s25_K16
  have l4:=lSF2 s25_d_4 0 [] (dH s25_P 2 2 [0]) c (LN0 true s25_T 3)
  have n4:16=s25_d_4.length:=rfl
  have l5:=lSF2 s25_d_5 16 s25_x_4 (dH s25_P 70 90 [0x150e280e192a01440b0b10150e0100101b2344001b3b40e0610010160e11b50e22b6b610b7b80e3ba03b910b9]) c l4 n4
  have n5:14=s25_d_5.length:=rfl
  have l6:=lSF2 s25_d_6 14 s25_x_5 (dH s25_P 47 56 [0x5020e080079a04b0030b101700b21b32b423262101010b51703b7b83]) c l5 n5
  exact lSr2 s25_B l6

def s26_T:=0xabecabecabecabec
def s26_R:=[0,1,2,3]
def s26_E:=[(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s26_B:bOK s26_T s26_R s26_E=true:=by decide +kernel
def s26_Z:=[(21845,4,[1,2,3],false),(3855,4,[0,1,3],false),(13107,3,[0,3,2],false)]
def s26_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,0,1)]),(0,[(3,0,1)]),(1,[]),(2,[]),(0,[])]
def s26_t:Tb:=(s26_C.map (mC true s26_Z),[],[[]],[2,3,5,6,7,8,9,11,13,15],[0,1,4,10,12,14])
def s26_PM:=[4,8,32,64,128,256,512,2048,8192,32768]
def s26_QM:=[1,2,16,1024,4096,16384]
def s26_C16:=t16 s26_t.cuts
def s26_K16:=t16 (s26_t.kws.map mK)
def s26_P:=[[2,0,3,6,4,5,1,7]]
def s26_d_3:=[[y3t,y3,y0M,y4],[y2,y0M,y4,y0j]]
def s26_x_3:=t16 s26_d_3
def s26_d_4:=[q3r,[y2,y3,y0,y4,y0j],y1r::qa]
def s26_x_4:=t16 s26_d_4
def s26_d_5:=[qa]
set_option maxHeartbeats 0 in
theorem s26_L:Lw true s26_R s26_T 6:=by
  have z:∀ s∈s26_Z,SP true s26_R s26_T s:=zS 0 s26_B s2_B s2_L (zS 0 s26_B s6_B s6_L (zS 0 s26_B s9_B s9_L (zN)))
  have tp:TP true s26_R s26_T s26_t:=mTP2 z
  have c:=mDC2 s26_B tp 5 63 10 6 64 0x41041041041041 0xfffffffffffffff s26_PM s26_QM s26_C16 s26_K16
  have l3:=lSF2 s26_d_3 0 [] (dH s26_P 0 0 []) c (LN0 true s26_T 2)
  have n3:2=s26_d_3.length:=rfl
  have l4:=lSF2 s26_d_4 2 s26_x_3 (dH s26_P 8 9 [8058700579]) c l3 n3
  have n4:3=s26_d_4.length:=rfl
  have l5:=lSF2 s26_d_5 3 s26_x_4 (dH s26_P 23 25 [0x1412101014140050e023270e1]) c l4 n4
  exact lSr2 s26_B l5

def s27_T:=0x3ec03ec03ec03ec
def s27_R:=[0,1,2,3]
def s27_E:=[(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s27_B:bOK s27_T s27_R s27_E=true:=by decide +kernel
def s27_Z:=[(21845,4,[1,2,3],false),(43690,4,[1,2,3],false),(13107,4,[0,3,2],false)]
def s27_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,1,2),(1,0,3)]),(1,[]),(0,[]),(0,[(0,1,2)]),(2,[]),(0,[(3,1,2)])]
def s27_t:Tb:=(s27_C.map (mC true s27_Z),[],[[]],[2,3,5,6,7,8,9],[0,1,4,10,11,12,13,14,15])
def s27_PM:=[4,8,32,64,128,256,512]
def s27_QM:=[1,2,16,1024,2048,4096,8192,16384,32768]
def s27_C16:=t16 s27_t.cuts
def s27_K16:=t16 (s27_t.kws.map mK)
def s27_P:=[[1,4,2,6,0,3,5,7,8,9]]
def s27_d_3:=[[y2,y0,y5E,y4]]
def s27_x_3:=t16 s27_d_3
def s27_d_4:=[[y2,y3,y09,y0,y4],q26,yq::qa,y2x::qa]
def s27_x_4:=t16 s27_d_4
def s27_d_5:=[qa]
set_option maxHeartbeats 0 in
theorem s27_L:Lw true s27_R s27_T 6:=by
  have z:∀ s∈s27_Z,SP true s27_R s27_T s:=zS 0 s27_B s2_B s2_L (zS 1 s27_B s18_B s18_L (zS 0 s27_B s3_B s3_L (zN)))
  have tp:TP true s27_R s27_T s27_t:=mTP2 z
  have c:=mDC2 s27_B tp 6 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) s27_PM s27_QM s27_C16 s27_K16
  have l3:=lSF2 s27_d_3 0 [] (dH s27_P 1 1 [4]) c (LN0 true s27_T 2)
  have n3:1=s27_d_3.length:=rfl
  have l4:=lSF2 s27_d_4 1 s27_x_3 (dH s27_P 12 12 [2555807662118]) c l3 n3
  have n4:4=s27_d_4.length:=rfl
  have l5:=lSF2 s27_d_5 4 s27_x_4 (dH s27_P 16 19 [0xe120020e5201e73789]) c l4 n4
  exact lSr2 s27_B l5

def s28_T:=0x888ffaf0888ffaf0
def s28_R:=[0,1,2,3,4]
def s28_E:=[(0,8,9),(1,21,23),(2,0,4),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s28_B:bOK s28_T s28_R s28_E=true:=by decide +kernel
def s28_Z:=[(11141290,4,[1,2,4],false),(286331153,4,[2,3,4],false),(1145324612,4,[2,3,4],false),(168430090,4,[1,3,4],false),(4278255360,4,[0,1,2,4],false),(50529027,4,[0,4,3],false),(3435973836,6,[0,2,3,4],false),(858993459,6,[0,2,3,4],false)]
def s28_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(1,[(1,0,1)]),(2,[(1,0,1)]),(4,[]),(5,[]),(6,[(1,1,2),(1,1,3)]),(6,[(1,1,2)]),(6,[(3,1,2)]),(6,[(1,1,3)]),(6,[(3,1,3)]),(7,[(1,2,3)]),(6,[(1,2,3)]),(7,[(3,2,3)]),(6,[(3,2,3)]),(7,[]),(6,[])]
def s28_t:Tb:=(s28_C.map (mC true s28_Z),[],[[]],[4,5,6,7,9,11,12,13,14,15,16,17,18,19,23,27,31],[0,1,2,3,8,10,20,21,22,24,25,26,28,29,30])
def s28_PM:=[16,32,64,128,512,2048,4096,8192,16384,32768,65536,131072,262144,524288,8388608,134217728,2147483648]
def s28_QM:=[1,2,4,8,256,1024,1048576,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s28_C16:=t16 s28_t.cuts
def s28_K16:=t16 (s28_t.kws.map mK)
def s28_P:=[[0,3,1,6,2,7,4,5,19,23,20,21,22,26,8,9],[24,25,11,17,18,10,12,13,14,27,28,15,16]]
def s28_d_3:=[[y27,y3,y2D,yn]]
def s28_x_3:=t16 s28_d_3
def s28_d_4:=[[y2,y3,y4,y2D,yn],[y27,y3,y0b,y1,yn],[y27,y3,y0,y2D,y1],[y2,y3,y2D,y0b,yn],[y4u,y2,y3,y0b,yn]]
def s28_x_4:=t16 s28_d_4
def s28_d_5:=[[y2,y3,y4,y0b,y1,yn],[y2,y3,y0,y4,y2D,y1],y4u::qb,[y27,y3,y0,y0b,y1],[y2,y3,y0b,y1,yn],[y2,y3,y0,y2D,y0b,y1],[y4u,y2,y3,y0,y0b,y1],y4v::qu,y7Z::qb,[y2,y3,y0,y80,y4,y1]]
def s28_x_5:=t16 s28_d_5
def s28_d_6:=[q3m,[y2,y3,y0,y0b,y1],y2x::qv,q2S,y4v::qb,qZ,y9::qb]
def s28_x_6:=t16 s28_d_6
def s28_d_7:=[qb]
set_option maxHeartbeats 0 in
theorem s28_L:Lw true s28_R s28_T 8:=by
  have z:∀ s∈s28_Z,SP true s28_R s28_T s:=zS 1 s28_B s6_B s6_L (zS 0 s28_B s2_B s2_L (zS 2 s28_B s2_B s2_L (zS 1 s28_B s6_B s6_L (zS 8 s28_B s22_B s22_L (zS 0 s28_B s3_B s3_L (zS 2 s28_B s26_B s26_L (zS 0 s28_B s27_B s27_L (zN))))))))
  have tp:TP true s28_R s28_T s28_t:=mTP2 z
  have c:=mDC2 s28_B tp 19 32767 17 15 32768 (oL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) s28_PM s28_QM s28_C16 s28_K16
  have l3:=lSF2 s28_d_3 0 [] (dH s28_P 0 0 []) c (LN0 true s28_T 2)
  have n3:1=s28_d_3.length:=rfl
  have l4:=lSF2 s28_d_4 1 s28_x_3 (dH s28_P 5 5 [524424]) c l3 n3
  have n4:5=s28_d_4.length:=rfl
  have l5:=lSF2 s28_d_5 5 s28_x_4 (dH s28_P 59 68 [0x80240814216e00e0676700a1b0311a1005b35b35b3b190011b06701b17610900330]) c l4 n4
  have n5:10=s28_d_5.length:=rfl
  have l6:=lSF2 s28_d_6 10 s28_x_5 (dH s28_P 194 108 [0xe6320e3760232424345b40010e281010303a3b031101101001001b1010110101e165767b465767b40e01191e0b53b630e710ef001e15e2ba1e320205b725242,0x4b741891e2b21b203031120022442b2103301e15bb1e0b2110e0320e2bcbd2324243430131be0e03030e324421bf3130e4c0c1300300]) c l5 n5
  have n6:7=s28_d_6.length:=rfl
  have l7:=lSF2 s28_d_7 7 s28_x_6 (dH s28_P 43 52 [0x2b802b902020e22020242404202b8424b908a10b01b1190b50b6]) c l6 n6
  exact lSr2 s28_B l7

def s29_T:=0x282ca8a0282ca8a
def s29_R:=[0,1,2,3,4]
def s29_E:=[(0,0,1),(1,5,7),(2,1,5),(3,6,14),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s29_B:bOK s29_T s29_R s29_E=true:=by decide +kernel
def s29_Z:=[(4278255360,5,[0,1,2,4],false),(3233857728,3,[0,3,4],false),(16711680,4,[0,1,2],false),(2863267840,4,[3,1,2],true),(11141290,4,[4,2,1],true),(65280,3,[1,0,2],false),(3435973836,5,[0,2,3,4],false)]
def s29_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(2,1,3)]),(0,[(0,1,3)]),(1,[]),(2,[(0,0,1)]),(3,[(2,2,0)]),(2,[(0,0,2)]),(4,[(0,2,0)]),(2,[]),(4,[]),(5,[]),(6,[]),(3,[]),(0,[])]
def s29_t:Tb:=(s29_C.map (mC true s29_Z),[],[[]],[1,3,7,9,11,14,15,17,23,25],[0,2,4,5,6,8,10,12,13,16,18,19,20,21,22,24,26,27,28,29,30,31])
def s29_PM:=[2,8,128,512,2048,16384,32768,131072,8388608,33554432]
def s29_QM:=[1,4,16,32,64,256,1024,4096,8192,65536,262144,524288,1048576,2097152,4194304,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s29_C16:=t16 s29_t.cuts
def s29_K16:=t16 (s29_t.kws.map mK)
def s29_P:=[[2,3,7,0,4,9,6,8,10,1,12,13,11,15,5,16],[14,17,18,19,20,21,22,23,24,25,26,31,32,33,27,28],[29,30,34,35,36]]
def s29_d_3:=[[y26,y2,y0B,y1]]
def s29_x_3:=t16 s29_d_3
def s29_d_4:=[yq::y26::q1b,[yt,y2,y0B,y0,y1],[yK,y2,yQ,y0q,y4],[yK,y2,y3,y1t,y1],[y4w,y2,yQ,y0q,y4],[y2X,y2,y3,y81,y0],[y3,y1t,y0,y82,y1],y4o::q1t,y2::y83::y0B::q0L,y4p::y2::y0B::q0L]
def s29_x_4:=t16 s29_d_4
def s29_d_5:=[y4r::qb,y26::qb,yt::y2::yQ::qy,yq::yt::qv,y2v::qb,yK::q1u,yP::yK::q0r,yv::yK::qv,yK::q2k,yq::yK::qv,y2::yQ::y0q::qy,[y2,yQ,y0q,y0,y4],y2i::qb,y2X::qv,y2::q1t,y4w::qb,y5I::q2k,y4w::q2k,[y2,y0q,y3,y09,y0],yq::y2::y0q::q0L,yC::yq::qr,y2C::qv,y2::y0B::q8,y2A::qb]
def s29_x_5:=t16 s29_d_5
def s29_d_6:=[yt::qb,yK::qb,yO::qb,q27,yP::qb,q2i,yv::qv,q3S,q2k,yC::qa,q0R,yq::qv,q1a,y4v::qb]
def s29_x_6:=t16 s29_d_6
def s29_d_7:=[qb]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_L:Lw true s29_R s29_T 8:=by
  have z:∀ s∈s29_Z,SP true s29_R s29_T s:=zS 8 s29_B s21_B s21_L (zS 6 s29_B s7_B s7_L (zS 16 s29_B s1_B s1_L (zS 17 s29_B s6_B s6_L (zS 1 s29_B s3_B s3_L (zS 8 s29_B s9_B s9_L (zS 2 s29_B s24_B s24_L (zN)))))))
  have tp:TP true s29_R s29_T s29_t:=mTP2 z
  have c:=mDC2 s29_B tp 13 4194303 10 22 4194304 (oL [17592190238721,0x4000010000040,72057611217801216,262144]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) s29_PM s29_QM s29_C16 s29_K16
  have l3:=lSF2 s29_d_3 0 [] (dH s29_P 0 0 []) c (LN0 true s29_T 2)
  have n3:1=s29_d_3.length:=rfl
  have l4:=lSF2 s29_d_4 1 s29_x_3 (dH s29_P 4 6 [11579449]) c l3 n3
  have n4:10=s29_d_4.length:=rfl
  have l5:=lSF2 s29_d_5 10 s29_x_4 (dH s29_P 109 8 [0xb0001b50b040b3b2b3b4b26b3010b20010e2b60030102b770060e21b8b9b40e433500596410b656e0010e29e20904305003349303040103070e312b503300ba,3138261845]) c l4 n4
  have n5:24=s29_d_5.length:=rfl
  have l6:=lSF2 s29_d_6 24 s29_x_5 (dH s29_P 473 32 [0x44b000b513315115400400b28717818181b17b400b000b644133151154004b7b87b9bab17b37bbb344070e53a301201050e140770e4670e04b0004b20b70e3,0x12303a05010e5bcbd0e240be0e33a30120105b80e816617700767006211622812002bf1e10e12801202010373a2e03a03ac332358007b900752270e158028050,0x2054b14562611500c4133100bc825012120255020696956c568006ba00669962e0500c669960bd0e086899806c099c101414228100213318b10084b100413310,0xe11233801233c20700616262177007621161202c70e22c0012022a1e12010343a3a03ac82e034a35ab4004bb004e20e15c104c20504054b145250c9025521e03,0x3100250110040b10e53a3012020e6122]) c l5 n5
  have n6:14=s29_d_6.length:=rfl
  have l7:=lSF2 s29_d_7 14 s29_x_6 (dH s29_P 44 60 [0xb0787b57b272772b1227b48b682b78ab82b9ba22bb82bcaabd2be22bf2e1]) c l6 n6
  exact lSr2 s29_B l7

def s30_T:=0xac80ac80ac80ac8
def s30_R:=[0,1,2,3]
def s30_E:=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s30_B:bOK s30_T s30_R s30_E=true:=by decide +kernel
def s30_Z:=[(43690,3,[1,3,2],false),(52428,3,[0,2,3],false)]
def s30_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s30_t:Tb:=(s30_C.map (mC true s30_Z),[],[[]],[3,6,7,9,11],[0,1,2,4,5,8,10,12,13,14,15])
def s30_PM:=[8,64,128,512,2048]
def s30_QM:=[1,2,4,16,32,256,1024,4096,8192,16384,32768]
def s30_C16:=t16 s30_t.cuts
def s30_K16:=t16 (s30_t.kws.map mK)
def s30_P:=[[0,2,1,3]]
def s30_d_3:=[yO::qY,yv::q0u]
def s30_x_3:=t16 s30_d_3
def s30_d_4:=[qa]
set_option maxHeartbeats 0 in
theorem s30_L:Lw true s30_R s30_T 5:=by
  have z:∀ s∈s30_Z,SP true s30_R s30_T s:=zS 1 s30_B s7_B s7_L (zS 2 s30_B s7_B s7_L (zN))
  have tp:TP true s30_R s30_T s30_t:=mTP2 z
  have c:=mDC2 s30_B tp 2 2047 5 11 2048 17600780175361 0x7fffffffffffff s30_PM s30_QM s30_C16 s30_K16
  have l3:=lSF2 s30_d_3 0 [] (dH s30_P 0 0 []) c (LN0 true s30_T 2)
  have n3:2=s30_d_3.length:=rfl
  have l4:=lSF2 s30_d_4 2 s30_x_3 (dH s30_P 4 4 [291]) c l3 n3
  exact lSr2 s30_B l4

def s31_T:=0x8bfc8bfc8bfc8bfc
def s31_R:=[0,1,2,3]
def s31_E:=[(0,10,11),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s31_B:bOK s31_T s31_R s31_E=true:=by decide +kernel
def s31_Z:=[(21845,4,[1,2,3],false),(43690,4,[1,2,3],false),(3855,4,[0,1,3],false),(50115,4,[0,1,3],false),(65280,3,[2,1,0],true)]
def s31_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,0,1)]),(1,[(1,0,1),(3,0,2)]),(1,[(1,0,1)]),(0,[(3,0,1)]),(2,[]),(3,[]),(1,[(3,0,2)]),(0,[]),(1,[]),(4,[])]
def s31_t:Tb:=(s31_C.map (mC true s31_Z),[],[[]],[2,3,4,5,6,7,8,9,11,15],[0,1,10,12,13,14])
def s31_PM:=[4,8,16,32,64,128,256,512,2048,32768]
def s31_QM:=[1,2,1024,4096,8192,16384]
def s31_C16:=t16 s31_t.cuts
def s31_K16:=t16 (s31_t.kws.map mK)
def s31_P:=[[0,2,4,10,11,7,8,9,1,3,5,6,12]]
def s31_d_3:=[[y2,y0y,y0M,y4],[y1r,y2,y0M,y4]]
def s31_x_3:=t16 s31_d_3
def s31_d_4:=[q3r,y2::y0y::qY,y1r::qa]
def s31_x_4:=t16 s31_d_4
def s31_d_5:=[qa]
set_option maxHeartbeats 0 in
theorem s31_L:Lw true s31_R s31_T 6:=by
  have z:∀ s∈s31_Z,SP true s31_R s31_T s:=zS 0 s31_B s18_B s18_L (zS 1 s31_B s5_B s5_L (zS 0 s31_B s6_B s6_L (zE 1 2 s31_B s6_B s6_L (zS 8 s31_B s7_B s7_L (zN)))))
  have tp:TP true s31_R s31_T s31_t:=mTP2 z
  have c:=mDC2 s31_B tp 10 63 10 6 64 0x41041041041041 0xfffffffffffffff s31_PM s31_QM s31_C16 s31_K16
  have l3:=lSF2 s31_d_3 0 [] (dH s31_P 3 3 [8]) c (LN0 true s31_T 2)
  have n3:2=s31_d_3.length:=rfl
  have l4:=lSF2 s31_d_4 2 s31_x_3 (dH s31_P 20 22 [0xe110101923401a2310b04]) c l3 n3
  have n4:3=s31_d_4.length:=rfl
  have l5:=lSF2 s31_d_5 3 s31_x_4 (dH s31_P 27 30 [0x5101601010510162232e0477b12e1]) c l4 n4
  exact lSr2 s31_B l5

def s32_T:=0x8a008a008a008a0
def s32_R:=[0,1,2,3]
def s32_E:=[(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s32_B:bOK s32_T s32_R s32_E=true:=by decide +kernel
def s32_Z:=[(43690,4,[1,2,3],false)]
def s32_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s32_t:Tb:=(s32_C.map (mC true s32_Z),[],[[]],[5,7,11],[0,1,2,3,4,6,8,9,10,12,13,14,15])
def s32_PM:=[32,128,2048]
def s32_QM:=[1,2,4,8,16,64,256,512,1024,4096,8192,16384,32768]
def s32_C16:=t16 s32_t.cuts
def s32_K16:=t16 (s32_t.kws.map mK)
def s32_P:=[[0]]
def s32_d_4:=[qa]
set_option maxHeartbeats 0 in
theorem s32_L:Lw true s32_R s32_T 5:=by
  have z:∀ s∈s32_Z,SP true s32_R s32_T s:=zS 1 s32_B s3_B s3_L (zN)
  have tp:TP true s32_R s32_T s32_t:=mTP2 z
  have c:=mDC2 s32_B tp 1 8191 3 13 8192 67117057 549755813887 s32_PM s32_QM s32_C16 s32_K16
  have l4:=lSF2 s32_d_4 0 [] (dH s32_P 2 3 [231]) c (LN0 true s32_T 3)
  exact lSr2 s32_B l4

def s33_T:=0x88a4840088a484
def s33_R:=[0,1,2,3,4]
def s33_E:=[(0,2,3),(1,0,2),(2,2,6),(3,5,13),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s33_B:bOK s33_T s33_R s33_E=true:=by decide +kernel
def s33_Z:=[(65280,4,[0,2,1],false),(202116108,4,[3,0,4],true),(13369548,4,[2,4,0],true),(2694881440,3,[1,3,4],false),(255,4,[1,0,2],false),(3422604288,4,[4,0,2],true),(2863311530,5,[1,2,3,4],false),(2290649224,3,[2,4,3],false),(3435973836,6,[3,4,2,0],true),(65535,6,[0,2,1,3],false),(983055,4,[1,0,4],false),(4027576335,7,[0,1,2,4],false),(3435934515,5,[0,2,1,3],false)]
def s33_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(0,[(1,2,1)]),(0,[(1,0,2)]),(1,[(0,1,0)]),(2,[(2,0,1)]),(1,[(0,1,0),(2,2,3)]),(3,[]),(2,[(1,0,1)]),(4,[]),(1,[(0,2,0),(2,1,3)]),(5,[]),(4,[(0,1,0)]),(6,[(2,1,3)]),(7,[]),(6,[]),(8,[(2,3,1),(1,2,1)]),(1,[]),(0,[(3,0,2)]),(9,[(1,0,2)]),(9,[(1,0,1),(0,0,1)]),(9,[(2,0,1),(3,4,2)]),(9,[(3,0,1),(3,4,2)]),(10,[]),(2,[]),(11,[(2,0,2),(2,1,2)]),(0,[(2,2,1)]),(8,[(2,3,0),(2,3,1)]),(8,[(2,3,0),(2,3,1),(1,2,1)]),(1,[(2,1,0)]),(9,[(2,0,2)]),(9,[(2,0,1)]),(9,[(1,0,1)]),(1,[(2,2,0)]),(12,[(2,1,2)]),(1,[(0,2,0)]),(9,[(0,2,1),(0,3,1)]),(9,[(0,0,2)]),(8,[(0,1,3)]),(12,[]),(8,[(2,3,1)]),(9,[(3,0,2)]),(6,[(2,0,2)]),(11,[(2,0,2)]),(9,[(3,0,1)]),(8,[(1,2,1)]),(8,[(2,3,0),(1,2,1)]),(9,[(0,0,1)]),(9,[(0,2,1)]),(9,[(2,1,2)]),(9,[(1,2,1)]),(2,[(2,1,0)]),(8,[(1,2,1),(3,0,4)]),(8,[]),(11,[]),(9,[]),(9,[(2,2,1)])]
def s33_t:Tb:=(s33_C.map (mC true s33_Z),[],[[]],[2,7,10,13,15,19,23],[0,1,3,4,5,6,8,9,11,12,14,16,17,18,20,21,22,24,25,26,27,28,29,30,31])
def s33_PM:=[4,128,1024,8192,32768,524288,8388608]
def s33_QM:=[1,2,8,16,32,64,256,512,2048,4096,16384,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s33_C16:=t16 s33_t.cuts
def s33_K16:=t16 (s33_t.kws.map mK)
def s33_P:=[[0,6,3,8,4,16,10,14,7,22,13,23,12,36,54,30],[38,11,39,52,28,17,44,31,32,58,63,67,56,57,61,66],[69,62,65,68,70,40,59,60,64,73,2,71,72,15,78,81],[25,104,141,5,75,76,77,79,80,82,85,26,101,102,103,29],[119,120,133,42,74,83,89,90,100,110,111,121,126,130,140,142],[46,47,86,87,88,92,95,96,97,98,105,106,107,108,109,117],[122,124,125,127,129,131,132,134,33,135,137,143,144,145,43,167],[180,1,84,21,91,27,99,112,123,128,138,139,159,166,168,169],[185,53,19,20,93,94,114,115,118,136,146,149,156,158,160,161],[162,163,170,173,177,179,193,199,9,113,116,34,147,37,41,148],[151,153,154,157,164,165,171,172,176,45,182,183,184,186,188,189],[190,191,192,195,196,197,200,201,238,239,51,18,35,150,152,155],[174,175,178,181,187,194,198,202,203,204,205,206,208,209,210,211],[212,214,216,217,218,219,221,222,223,224,227,228,230,233,235,236],[241,242,243,245,248,249,252,254,255,256,257,24,207,213,215,48],[220,225,226,49,50,229,231,232,234,237,240,244,246,247,250,251],[253,258,259,55]]
def s33_d_2:=[[y1F,y4x,y3]]
def s33_x_2:=t16 s33_d_2
def s33_d_3:=[[ye,yt,y1u,y2],[yC,ye,yt,y1u],[yC,ye,yt,y1F],[y1G,yl,y3,y0N],[yl,yQ,y3,y0N],[yl,y0,y0N,y3C],[yl,y2Z,y0,y0N],[yl,y0N,y3C,yn],[yl,y2Z,y0N,yn],[yl,y0f,y3,y0N],[y5J,y2Z,y2,yn],[yl,y30,y0f,y3],[ye,y1F,y1v,y3],[y4x,y2,y3,y0S],[y5K,y4y,y2,yn]]
def s33_x_3:=t16 s33_d_3
def s33_d_4_0:=[[yt,yA,y1S,y0,y1],[yt,yA,y0T,y0,y1],[yl,yC,yt,yA,y0],[yl,yt,yA,y3,yn],yt::y1u::q0W,[yC,ye,yt,yA,y2],[yC,yt,y1u,y0,y1],[yC,ye,yt,yA],y31::yt::q8,y31::yt::q0i,[yl,yC,yd,yt,y0],[yl,yd,yt,y3,yn],y2E::yt::q0W,[yC,ye,yd,yt,y2],[yl,yt,y0T,y4,yn],[yl,yC,yt,y0,y0S],[yl,yC,yt,y0,y1n],yl::y4z::q1J,yl::y5L::q1J,[yl,yt,y3,y1H,yn],[yl,y1I,yt,y3,yn],[yC,ye,yt,y1v,y4],[yC,ye,yt,y12,y4],[yC,yt,y1F,y0,y1],[yC,ye,yt,y2,y0S],[yC,ye,yt,y2,y1n],yt::y2m::q0i,y13::y2j::qp,[y2,y3,y0,y84,y1],[yl,yd,y3,y0,y1a],[y2,y3,y4,y1a,y2n],[y2,y3,y0,y0S,y1a],[y2,y0f,y3,y4,y1a],yl::y1u::qr,yC::ye::y1u::q3Q,y85::y1u::q1b,y86::y1u::q1b,ye::y1u::q3Q,[y31,y2,y3,y87,yn],yl::y2E::qr,[y1V,yl,yd,y3,yn],[yl,yC,yd,y0T,y0],[yl,yd,y0T,y3,yn],[y1G,yd,y3,y32,y1],[y1G,yl,yd,y3,yn],[yl,yd,y2o,y0,y1],[yl,yd,y3,y14,yn],[yl,yd,y3,y0,y2n],[yl,yd,yQ,y3,yn],yl::yC::y2E::q0L,[yl,y3,y0,y0N],yl::yd::y0f::q0L,[yl,yd,y3,y1J,yn],[yl,y3,y0N,yn],[yl,yd,y0f,y3,yn],[y2,yQ,y3,y0N,y1],yC::ye::y2E::q3Q,[y2,y0,y0N,y3C,y1],[y2Z,y2,y0,y0N,y1],[y2,y0N,y3C,y1,yn],[y2Z,y2,y0N,y1,yn],[y2,y0f,y3,y0N,y1],[y5J,y2,y3,y0N,yn],[y2,y3,y88,y4,y1]]
def s33_d_4_1:=[yl::yC::y2F::q0L,[yl,y13,y3,y4,y1J],[yl,y13,y0f,y3,y4],yl::y33::q1J,[yl,y33,y4,yn],[yl,y2,y0f,y3,y1H],[yl,y30,y3,yn],y1F::y1v::q8,[y4A,y2,y3,y0S,y1],[ye,y2,y1v,y3,y0S],y2F::y1v::q8,[y4A,y2,y3,y1n,y1],[yC,y4x,y2,y3,y4],y1F::y12::q8,y2F::y12::q8,yC::ye::y1F::q3Q,y89::y1F::q0W,yC::ye::y2F::q3Q,y4y::y2m::q0W,y13::y5M::qp,[y05,y13,y3,y4,y3D],[y05,y2,y2o,y4,yn],[y05,y33,y2,y4,yn],[y30,y2,y0f,y3,y1],[y30,y2,y3,y8a,yn],[y2m,y2,y8b,y1,yn],[y4y,y2m,y2,y1,yn],[y5K,y2m,y2,y3,yn]]
def s33_d_4:=(s33_d_4_0++s33_d_4_1)
def s33_x_4:=t16 s33_d_4
def s33_d_5_0:=[y8c::qb,yt::y2::y1S::qy,y3u::q28,[y2,y3,y0,y4,y1,y8d],yt::y2::y0T::qy,y1V::q28,y1V::yA::qv,y1V::yd::qv,yO::q28,yl::q28,yC::yt::yA::q0W,yt::yA::q2l,ye::yt::yA::q1b,[yP,yt,yA,y0,y1],[yC,yt,yA,y0,y1],[yt,yA,y3,y0,y1,yn],yt::yA::q0i,[ye,yt,yA,y3,y1],yl::yd::yt::q8,yC::yd::yt::q0W,yd::yt::q2l,ye::yd::yt::q1b,yl::yC::yt::q0u,yl::yt::q0a,yl::yt::y0T::qy,yl::yP::yt::qy,[yl,yC,yt,y0,y4],[yl,yt,y3,y0,y4,yn],yl::yt::q1J,yC::yt::y1v::qy,yC::yt::y12::qy,[yC,yt,y2,y0,y0S,y1],[yC,yt,y2,y0,y1n,y1],[yC,ye,yt,y2,y4],y4z::qb,yt::y13::q2,y4z::qu,y5L::qu,yt::y13::q3T,y3E::yt::q3T,[yt,y2,y3,y1H,y1,yn],y1I::yt::q2l,[yv,y2,y0,y3v,y4,y1],y8e::qb,[y2,y3,y4,y5N,yn],y0R::yA::q0i,[ye,y0R,yA,y3,y1],yl::y0R::q1J,yl::yd::yK::q8,yC::y2::y2j::qy,y2::y2j::q3T,[y2,y3,y0,y8f,y4,y1],[y2,y3,y0,y10,y0S,y1],yC::y2Y::qa,[y13,y3,y10,y4,y1],y2Y::q0a,y2::y8g::q2,y1W::y2Y::q0r,yA::y2::y1S::q8,yd::y2::y1S::q8,[y2,y3,y0,y4,y1,y8h],yv::y2::y1S::qy,y2::y1S::q3T,[yA,y2,y3,y0,y1,y1a]]
def s33_d_5_1:=[[yd,y2,y3,y0,y1,y1a],[yl,y2,y3,y0,y4,y1a],[y2,yQ,y3,y4,y1,y1a],[yP,y2,y3,y4,y1,y1a],[yC,y2,y3,y0,y4,y1a],y2::y8i::q2,[y2,y3,y4,y1a,yn],[y2,y3,y0,y4,y1a,yZ],y2::y2o::q2,y2::y2o::qy,y1W::q1u,yl::yd::yO::q8,[yd,yO,y2,yQ,y3,y1],ye::yd::yO::q1b,[yO,y2,y3,y4,y1,y2n],[yv,yO,yP,y2,y4,y1],y8j::qb,yO::q0S,yO::q2j,yO::y8k::q0r,y5O::y2::q0U,[y2,y3,y4,y1J,yn],yd::y2l::q0W,yA::y2::y0T::q8,yl::yC::yA::qr,[yl,yA,y2,y3,yn],yC::y1u::qv,y1u::qv,yA::y12::qv,yC::ye::yA::q3Q,y31::qv,yA::y2::y0f::q8,y31::q2l,yA::y2::y0f::q0i,yd::y2C::q0W,yd::y8l::q0W,yd::yQ::q2I,yd::y2::y0T::q8,yl::yC::yd::qr,[yl,yd,y2,y3,yn],y1V::q3f,yl::yd::y0T::q8,y1G::q3f,[yl,yd,y3,y0,y32,y1],y1W::q3f,[yl,yd,y3,y14,y0,y1],yl::yd::yQ::q8,yl::yd::yP::q8,yl::yC::yd::q0L,[yl,yd,y3,y0,yn],[yl,yd,y3,yn],yd::y2T::qv,[yd,y2,y3,y0,y1,y2n],yd::y2::yQ::q0i,yC::y2E::qv,y2E::qv,yd::y12::qv,yC::ye::yd::q3Q,[y2,y3,y0,y0N,y1],yd::y2::y0f::q8,[ye,yd,y2,y3,yn],[y2,y3,y0N,y1,yn],yd::y2::y0f::q0i,yd::y1o::qv]
def s33_d_5_2:=[ye::yd::y1o::q1b,y8m::qb,y5P::q1u,y2::y8n::q2,y1V::yl::q0a,[yl,yC,y2,y0T,y0,y4],yl::y2::y0T::q1J,y2::yQ::y0T::qy,[y1G,y2,y3,y32,y4,y1],y1G::yl::q0a,y2::y8o::q2,yl::y2::y2o::qy,[y1W,y2,y3,y14,y4,y1],[yl,y2,y3,y14,y4,yn],y2::y8p::q2,y8q::qb,[yl,y2,y3,y0,y4,y2n],yl::y2::yQ::q1J,yl::yC::y1v::qY,yl::yC::y12::qY,[yl,yC,y2,y3,y0,y0S],[yl,yC,y2,y3,y0,y1n],yl::y2::y0f::qY,[yl,y2,y3,y4,y1J,yn],yl::y13::q1J,yl::y3E::q1J,yl::y2::y0f::q1J,[yl,y2,y3,y1H,yn],[yl,y1I,y2,y3,yn],[y2,y3,y0,y4,y1,y8r],y2T::qu,y8s::qb,y13::q1u,y1I::y2::yQ::q0i,[y2,y1v,y3,y0,y0S,y1],[y2,y1v,y3,y0,y1n,y1],yC::y4A::q0r,[yC,ye,y2,y1v,y3,y4],y12::q0S,y12::q1h,[yC,ye,y12,y2,y3,y4],y8t::y12::qv,y8u::y12::qv,[y2,y3,y0,y3F,y0S,y1],[y2,y3,y0,y3F,y1n,y1],yC::y1F::qv,[yC,ye,y2,y3,y0S],y1F::qv,yC::y2F::qv,[yC,ye,y2,y3,y1n],y2F::qv,[y2,y0f,y3,y0,y1H,y1],y1I::y2::y0f::q8,y5Q::qb,y1o::q0a,[ye,y1I,y2,y3,yn],y2m::qv,[y13,y3,y4,y1,y3D],y13::q2j,y05::y13::q0a,y2::y5M::q3T,[y05,y2,y3,y4,yn,y3D],y2::y2o::q3T,y2::y2o::q0U]
def s33_d_5_3:=[y1W::q2j,y1W::y05::q0a,y33::qu,y33::y2::q0U,y05::y3E::q0a,y5Q::qu,[y2,y0f,y3,y1H,y1,yn],[y2,y0f,y3,y1H,y1],y1I::y2::y0f::q0i,[y34,y2,y3,y1H,y1],y30::q2l,y2m::q2l]
def s33_d_5:=((s33_d_5_0++s33_d_5_1)++(s33_d_5_2++s33_d_5_3))
def s33_x_5:=t16 s33_d_5
def s33_d_6_0:=[[y2,y3,y0,y5d,y4,y1],y3u::yt::qb,y3u::qb,[y2,y3,y0,y4,y1,y8v],y1V::yt::qb,y1V::qb,yO::yt::qb,yt::yA::qv,q28,yd::yt::qv,yt::q0Q,yl::yt::qb,yl::yt::q2,yP::yt::q2Q,yC::yt::q2Q,yt::q2S,yt::qu,ye::yt::q0r,[y2,y3,y0,y3v,y4,y1],[y2,y3,y0,y8w,y1],y2::y8x::q8,[y2,y3,y0,y4,y1,y5N],y0R::yA::q8,yl::y0R::q2,yv::y0R::q2Q,y0R::qu,ye::y0R::q0r,yO::qb,[y2,y3,y0,y4,y1,y4B],yd::yK::qv,yl::yK::qb,yK::qu,y2::y2j::q2,yv::q1v,yC::q1v,y2::y3::y10::q0U,[ye,y2,y3,y10,y4,y1],y8y::qv,y2Y::qb,[y2,y3,y0,y10,y4,y1,yZ],yO::y2::y1S::q2,y2::y1S::q2,[yO,y2,y3,y0,y4,y2S,y1],yO::q3s,q3s,y1W::qb,yO::yA::qv,yd::yO::qb,yd::yO::qv,yl::yO::qb,yO::q1u,yO::yP::q0r,yv::yO::qb,yC::yO::qb,yO::qu,ye::yO::q0r,yO::qZ,y5O::q2Q,y2::y0o::q8,q3t,[y2,y3,y0,y4,y1J],yL::qu,y2l::q2Q,yd::yA::qv]
def s33_d_6_1:=[yd::yA::q8,yd::qv,[yA,y2,y5G,y0,y1],y2l::yA::q0W,yl::yA::qv,yP::yA::qv,yC::yA::qv,yA::q2T,yA::q2l,ye::yA::q1b,y8z::qb,[y2,y3,y0,y4i,y4,y1],yd::q0R,yA::qv,[yd,y2,y3,y0,y4i,y1],[yd,y2,y3,y8A,y0,y1],yd::q2I,yl::yd::qv,q3f,yd::y2::yQ::q8,yd::yP::qv,yC::yd::qv,yd::q2T,yd::q2l,ye::yd::qv,ye::yd::q1b,y2::yQ::q0Q,y2::y8B::q2,y5P::qb,q2m,y0V::qv,y1V::yl::qb,yl::y2::y0T::q2,y2::y0T::q2,y1G::yl::qb,yl::q3u,q3u,y1W::yl::qb,yl::y2::y3::y14::qy,yl::q27,yl::yP::qb,yl::yC::qa,[yl,y2,y3,y0,y4,yn],yl::q0a,y2T::qb,[y2,y3,y0,y4,y1,y2n],y2::yQ::q3T,y34::qb,yv::yP::q2Q,yP::qu,yC::y2::y1v::q2,yC::y12::qb,y12::qb,yC::q3v,q3v,yC::q0S,q0S,yC::q1h,q1h,[yC,ye,y2,y3,y4],y5D::qb,y2C::q2Q,y13::qb,y2::y0f::y3::y0::q0U]
def s33_d_6_2:=[y2::y0f::q2,ye::q0a,[y2,y3,y0,y1H,y1,yn],y1I::q2T,y1I::qv,y13::qu,[y2,y3,y4,y1,yn,y3D],y1W::qu,y3E::qu,y2::y0f::q3T,y34::qu,y05::q0a,[y2,y3,y1H,y1,yn],y1I::q2l,y1o::qb,ye::y2::y1K::qp,ye::y1o::q0r]
def s33_d_6:=(s33_d_6_0++(s33_d_6_1++s33_d_6_2))
def s33_x_6:=t16 s33_d_6
def s33_d_7:=[yt::qb,y0R::qb,yK::qb,q1v,yO::qb,yL::qb,yA::qb,yA::qv,q3w,yd::qb,yd::qv,yJ::qb,y2::q0Q,yl::qb,q27,yP::qb,q3R,yv::qb,yC::qb,q2R,q3m,q2S,qu,ye::qb,ye::q0r,qZ,y05::qb]
def s33_x_7:=t16 s33_d_7
def s33_d_8:=[qb]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_L:Lw true s33_R s33_T 9:=by
  have z:∀ s∈s33_Z,SP true s33_R s33_T s:=zS 8 s33_B s0_B s0_L (zS 2 s33_B s6_B s6_L (zS 2 s33_B s18_B s18_L (zS 5 s33_B s7_B s7_L (zS 0 s33_B s1_B s1_L (zS 10 s33_B s5_B s5_L (zS 1 s33_B s30_B s30_L (zS 3 s33_B s7_B s7_L (zS 2 s33_B s31_B s31_L (zS 0 s33_B s19_B s19_L (zS 0 s33_B s1_B s1_L (zE 2 3 s33_B s14_B s14_L (zE 1 4 s33_B s32_B s32_L (zN)))))))))))))
  have tp:TP true s33_R s33_T s33_t:=mTP2 z
  have c:=mDC2 s33_B tp 56 33554431 7 25 33554432 (oL [0x4000002000001,1099511660544,1073741856]) (oL [0xfffffffffffffff,0xfffffffffffffff,0x7fffffffffffff]) s33_PM s33_QM s33_C16 s33_K16
  have l2:=lSF2 s33_d_2 0 [] (dH s33_P 0 0 []) c (LN0 true s33_T 1)
  have n2:1=s33_d_2.length:=rfl
  have l3:=lSF2 s33_d_3 1 s33_x_2 (dH s33_P 6 11 [0xf36c10c1cf]) c l2 n2
  have n3:15=s33_d_3.length:=rfl
  have l4_0:=lSF2 s33_d_4_0 15 s33_x_3 (dH s33_P 70 109 [0xc1c1c222c24e000d8d82112440be0be4cfc24e084d84cfc14e08d830cb10cccb1cc1c3c60e0cb1bfcdc7100c7ccc3c6bff36cdc4c70c4]) c l3 n3
  have l4_1:=lSF2 s33_d_4_1 15 s33_x_3 (dH s33_P 32 47 [0x41e0c0881100c010c8c5c804f5d4c54c8be4c08cfc900c9]) c l3 n3
  have l4:=(LNa l4_0 l4_1)
  have n4:92=s33_d_4.length:=by decide +kernel
  have l5_0:=lSF2 s33_d_5_0 92 s33_x_4 (dH s33_P 322 53 [0x10c1c1100c264c204302c110c2becb0cc1b6bec31b6cbb1c321212e0126122412b61c6b6e0112200ab6442b62b6bf4cd1121200118e2c78b6112e2800b1224e,0x2e0b6bf0ac4c0c80b6c4c58c02c5101bec411cbc01c92117621062022440a1011d0d100221e000d2c988251100cef0911d9da5b66dbb62d30dcd0dd0b6d1d45,0x100dbd3ddd4552e100c34bfc5402141ce1f09118218858d91deda4401e20011d2ba11881e021818118e11e12e01b14b1224e022f80188211d210e01e0d2ba1e1,0x110105f0a40f370201e1f0a1e1f470088001e300f47b12c11410]) c l4 n4
  have l5_1:=lSF2 s33_d_5_1 92 s33_x_4 (dH s33_P 369 53 [0xdf0100dff17121f182001e0211f19188110041e0f48240df1f17441f1808f19021e3f389112251e000118811224244223344993e12c22f0b0be80e0210e03311,0xcb1e04cfc6f0c003cff39f1a4b0ccb0e03f0bcfcfd83d83f494022f0c4f494400220024c32bf22001898cd1e2d81d83910200f4a881c71e2319812423e1629fb,0xd5e0901f1b1c4f000e1110101c01f3a1e230af1c01f1df1e1f3bf0df3b11030f00f01df170f02f030d60117100f00f1df1f0e2110e1f0d11f02170e41f20d61,0x1f3af2110e5f1cf3af3af1ef0d11f220e6f23f0e11f3af0390f0fd60f1ff3c3400c8600f1b0e14b91f3c0e0b9b90200c5b911410010f20f0f1f5ef4b0e1f210b,0x900110e0201b91e00010f2311f4cf5ff2410f4d0e01f24f0eb901]) c l4 n4
  have l5_2:=lSF2 s33_d_5_2 92 s33_x_4 (dH s33_P 285 78 [0x1f0403f1c0f1d01c9f1e1f05f3bb42f0df011f051f022122f030d60e16d004d1f0621f21021f2201f10001f10ce11010011f251e0bc1e1f3df2610e01e22ce11,0xf0ef25f27008811d91e13f111133f2710e3110e1101da1e04001414f280bdf3e306f29f1209f2a404f3ef2a2f292f2bdb024040f0740f2cf2d0240d30f2c4f07,0x6434f28f07dc0f2ebdbdf29f2d0040bdbd00ddbdf2e0e26f4e660e3f12f2cb0f06f2f4f2d0e14f2dd444f2f04e2f5df5d3e1401f600bd12288001e151e000110,0xe0101e0bd1006f3f61001e3f401f47f1311f47118211f252080f13f4080f13801e3f48d711f481]) c l4 n4
  have l5_3:=lSF2 s33_d_5_3 92 s33_x_4 (dH s33_P 89 8 [0x88f19088d708f3d1e2f38f2611f38f1411b11088f140811f60118f30f81f271100848e0f818e0bd1818141e38e21f313001e03f1111f3013100f32f4f0f6111d,3774996481]) c l4 n4
  have l5:=(LNa (LNa l5_0 l5_1) (LNa l5_2 l5_3))
  have n5:204=s33_d_5.length:=by decide +kernel
  have l6_0:=lSF2 s33_d_6_0 204 s33_x_5 (dH s33_P 1685 19 [0x121211612e011a1a2121e051430100401c1022c21abe22151140040cb10221e05ae16020ae0010b2b221214040b2a0f62cc6b0aac3b5f04b5b721124b50e0b54,0x3aac6bfb2b2162e06c21acd14a02e01121120ac6066ab01221a72acd2b6ac7b611ac4c0c84ab0602a772abe2b6ac3b642b024b02b0424b64b622b02c52b62b0b,0xc922d0d12ceb606036ab06e111911a0abf01661b9aaf09116d9dadb110e1aa11ab22112b2b2224ab04ab2ab20206cca077c7f09aad3dc06020b722dd2244aa7,0x70e0aa0b7d4b2b2b7b2def0ab2f37b2b22a712211211512e01a266125121b0c51e0d451150a010df11f1711f18f196e10e0aa055c4b6c9d9b6b2b2d3b2de5b25,0xb2f0bb0b05115f0c11a55d0f0af39a1e15b06881180080b2b20f1a11f491881c08d1da8b2b2dcb2f37f4af1bb2b21188f1cf1d552525225e0b222b1b140040b2,0xb20b122b1c84cedb4b2b25e0b2f0b112112e11e06115152125f1e1e05400401f3b06161e2030e961160ef40431302a22121123131423243214243432e1323221,0x32317e1110201babab7b5b70b201caf0dca121214040116e0a7b02112171742b024b021424b04b02e1b02b0221f012f021f8072e144117b270e071010babab7b,0x71caf03ca14b0364644b0664cff1ef6346b04baba55b04b064baba56baba6ba1e0b2110e018301caf0d11001e4818f011e2caf0311baba118811b11252b12211,0x22b154b10e0b1430cab10b12b12b14f02b14b1ca5ba552212251140040b410211211511551e501051521221255201021099413040102201039219119161e0019,0xb91e071e0d6911920101210d61e05181800120125501151e451991122612211a2a2aa11211240040ab5011af1ff20504044f6340b511f21f229f1f65300f231,0xe5f0e11f201181830100110011bcf0f01001e009911b11b1b15b11122b1b152b1255b1430b10040b1bc0e330e96161e20e161160e8120b522f3cbc001f5e1040,0x4117e111bcf231bcf0fbc130300122115112251c2522f4bf4c11211240040f5fb50115f24f485f4d5104b1110115b1b1f05f06b4f105020f25f3db4f26f272b,0x521b4f11b4101b10b401f28b440401e32621f3ef2911410e01431b41e1f1211b44902e0122f4b110f0510919919cd121129119030415100390f0801911f081e0,0x61f4c110f06101e2f2af2b11f07102015f100f2a122aa2244f25f12119f2b11f2c51262122122144f3d121121551e25f2e04044f2404f2e1f4eb5151f2f9f260,0x51e081f4d100801b4f1111001e1001e5f3f19911515f4011551122522540040b4b409f0755f2801003a212e2525252522711727717717171212121f13251f389,0x9f38431304a52217211231314224214243432e1323221323157e317101015252525221f33d7255120f3302509e1404022a5221727117277177171712e1525252,0x52212121d72519e11e18bb115f13110e018301f33d711001151e499112264b049494e0b044334349e143e0f1443e143e0943e3433433020601020e13366336f1,0x431190e1644697970e3]) c l5 n5
  have l6_1:=lSF2 s33_d_6_1 204 s33_x_5 (dH s33_P 1741 126 [0x30e260e544344343430e364640e930e96161e20e361160e733643b02342433433ab022ab02a923e12922b023323b022332334b03b0b04b0b049494343433f1,0x44334394334339e13e7430e1c622f302112110e03e1c7701103f3113f323142121212e2021061292412c52e012e1124f4f3f613343c611f64002112e0003344c,0x4b0c9b0b03f3102202323f5000338113884131431f82d01e89118f65212202390e0220e088388308388083113f83c0d1181f010313f3201e10830f6611833923,0x242b1292e13930e0423243033403c8ce22b1f0203300323f500114212260e71e00610e11e142106162120010e210e82060110e031f08100363663f673660e842,0x324321420340ab02217211201302e10230013230010e0101e4006161160e620601010e131f0819f08006e29f846e00ef403f5111a0e1a11a0e31e10070e3bf66,0xf689119100300f097f007d67f2a701070e0f5210f410e5f53f00f00f54f55f56f69f6a070ecf42f00f34f000e1f430e0f440f570e1620606e091f6b19f2bf51f,0x4211660f6c906116f58906016266161e26110b9101e2f3411611b90f850f860e1bf11f6d00911960030e1d9600f520f43060e1b90f59010e91f871e10010f441,0xe1f5811f6ef5a1160010f350e110030ecf88da1f6e10e2f410f5701e10e1f6f11f6e00f350e1911f70966b90010020e19b1f07b1009b9b990b9010f350e39b1b,0x1f719b99b90f350e030e5dbb1b9b10e7f590f51212f452f7296602011ae111211240040ab2011ab2e01002122f891140040b4101e3f7211b4ab044171e143130,0xe21309414e0343404304134013e000340e330e96161e20e161160e72f0403ab7b5f53f732b5b707ddf5401f74f750201ccb7f30f68b5b2211240040710f76b7b,0xabab7b5caca1b41f772f55f5bf7712f5611011010211f8a2121e0bc400401702f15b7f7803f101f79f69112f79f6a70f7a2f8bf5c22f762f12f42f7b0f7c1221,0x2101d4f3417662100b722f742244f8c11f8d0011f8ef8fd3b7deb7b7f310f520f430e1f5b2511f7a28821717f0a1e3010f441e1f7c11d2f901300100110e0f73,0xd2d2f75380038f5b511fb1d7dcf371d21f033f320e0f410f5711f911e0f923003f9311d23f94010f95221225211240040fb2f5c055229f6b11f9655f2c9f6cf1,0x6f7bfb31f5c1885e0010882bb25520bb02808840402251f9619f58f16f7cf97f121180080bb505fb422884994f98221e2511410e0143221e685d581212558842,0x3246b02442e05f634f3642245d55f2e9624524d55691e251008025512002112001e55d512218841b04122b51f04f99f9adff8c065fb53006f9b1b5b5f9cf9d06,0x3002f17f8df9eb5b202202112fb6430fb70040620f62f62f64f6df04e1512f9ffa05061e7510202f36f3611212540042021660fb8fb9b5f99b5f9c00bdf9fb5b,0xd30360f186fba00f8e0e060e3bd0fa1006e1bdf22f2fbd0fbb0e56e10ef80b5f9ab5f9d009fa0b590e044f19b03fbc3f8f03044033f603fa244b044b09e143e0,0xfbd4033094940e04340430433403e10034025e12f2df9bf2df9e0e040fa104fa2252522522520045f0b22554f5000f59440e12e052250110140f080040330223,0x43f084335535113e15252e242423232255243e0f6743e12324233233434311f0c221210e012143010040120f391e0f0e1e2f15f9711f15500821e15fa3fa42]) c l5 n5
  have l6_2:=lSF2 s33_d_6_2 204 s33_x_5 (dH s33_P 550 29 [0xf0c1fbe1e05f3ff65f5af16f90112bb0e0824004052081185b5882bb2558825125f7d2e2800380e052213900f351e2300255215239010f7e1e9911833fa34148,0x100101390e0880e031010e4131e101e2f9811f7ffa41160010f7e0e110e2fbf0ed6161e20e161160e711f1a181183010011001155011f4a1e3f15f9111fa511f,0xa61f15fa711f151e4fa51e1fc0118bcfa81181301010b11bc1f0f1e38bb11fc1fc2110e01831b4f111e7fa91b4faa11b41e28bb11fc3fc4110e018301f33d711,0x11f1b1e3f33f921e1f33fab11b11f1a1fc51e0f66f6ff16f93fa6fa91180080bb5088bbf168118e1facfad8fae5e01e2bb110e01831551e7d5d511818e01fa,0xf11515080e980e18e1080e1fa7fa8faafab080e18e1080e1f1c1818313fc610313f9401e18838380830facfad11faf8083880e13390e2fc70e93f1d1f7f10e1f,0x9501e10e1fae11f7f00f7e2252250b11150040040b4102b1b129f70b4b45e11b4f7d512b152b15b11122b1e0bc522b1b1430b10040b1bc055b1b12b12b15e0b4,0xf7d22522540040b4b409f71b4b455]) c l5 n5
  have l6:=(LNa l6_0 (LNa l6_1 l6_2))
  have n6:145=s33_d_6.length:=by decide +kernel
  have l7:=lSF2 s33_d_7 145 s33_x_6 (dH s33_P 1792 3 [0x6e0a7755ac1c2bea5b036060a3b20acbccc3a0676e0a755ac6a5b0bfb0cd66c7ab0b2ac4c0c8a56b85c56e2b26b8b8c96566b05d0d15ceb2b06b06166a7b8171,0xf09171513670d910773da107db1770a716676151e07e0b0d3167177177dc15116e0b86dd6ca6b86516151d45de1b06b0615f0a2526262527723102013201f372,0x51055221517515279919df1f151f17125225252525252212121f182519e1a1a1175171717e117717171511aaf191617a69af0babcaf0ca1f0a7515151f395f1a,0x1773f4610770f491370177f4a109f1b9bc1551be5616f1cf1d17713f1e0109310f3bf0d1f01b40c615115171759f021f03d61b41f1f15f2011f21595f225b45f,0x235515151f0e5f0f19f3c9b417727276b826275f5e27523770f4620773f4b2077f4cf5f27e00b3a52217271717577177171712e152525252212121f242519e10,0xe043436b84343b0f4d4339433543300334300b0b0447b097970700f050f064303309494430b00b04304304309094303e1003030303f05f06f103b0f253b0f3d3,0x9393e1bfcd7b07d397f02737f2639b0f2793b0f1133f28f3e9f2936161e2070e330e461160e260e260e650e2f120e6f100eb30e060e060e0f2a0e050e86e197f,0x370f050f060e070e46e1060e260e2f2b0e2f080ebf05f06f0706060f2c0f2e0e1c7667df7d6707f4ef2ff3f0f406f13606d700f14f30f31f320e14346434b04,0x3194315433f0700334300ab044171e1430e07001309414400404304004013e00e2ac41a171e1370e070f4e1070770e2f4f11a30030ab30af611617a6300101b3,0xe001517171f640e1337f500013007f827b370e0f65c3b76b76f83f66f675f84f51f68f01f525330e1337e0c0c87b77dcf177f1f73f260e0f2f0f3f30077070f4,0x1b7f53b730030b3b7b3f54030030b3f55b3f56b3b30b30e125575f6927522525e0f2029966f409f16f4ff41f1625526623602053205f6a255026525266262525,0x225625925f4225596961be2717252552661320102310251f34205c522512511f2129f2716f131fc81f53125262656256f432525225121b021f44251969643363,0x643644659954300640330e143364336433003343006464060e043043043006403e10e03030e170e0b00030e0b00e050e864646dd5f0bf2250b00e56466f4340e,0x260e550edb5c3f577b57f6bf6c0e055f58f85b5f3455330f860f6d003f593f876e0b8c966b8b85f0cf2353f1100d730b3e0f540565630e130066060300305b3b,0x355b3f5a00b000b00522523373f352325524300f2b4033023263b8253f88232522524300520230e14330033230e050e043033230030e036161e2090e290e270e,0x161160e260e260e250e330ef40d01511f181f391f0e1f243f2800f1410b31b3f5501f6f171f01175f421bb1f445bb300305b30f70f71161f3456330e11305055,0xb3f450e39009033f72f46001300f89f735e0d1bbbbd43f3e00f3030b3e0f560f74f75f76f7730030bbb30f5bbbf8abb0b300f7803f79030f7ab3b3f452557275,0xf8b252626250e0230e13355b35225255f1a5f0f253900f3130b3b30252525253002052550230e1330055b3f45050e25f5c5f7b5e13003b3f45b3ce55de3f2900,0xf3230b3b3030030b35b3f5a0e26e19f1bf3c9030e630e236e1030e630e230e830e230eb30e030e030e030e030e030e5b044b09e1030e59494030e5b00e490f78,232]) c l6 n6
  have n7:27=s33_d_7.length:=rfl
  have l8:=lSF2 s33_d_8 27 s33_x_7 (dH s33_P 44 91 [0xc1b8b8c2becbccc3c6bfcdc7c4c0b3c8c5b3c9b8d0b8d1b8ceb8b3b8f09b8d9daf46f46b3dbd3dcddb3b3d4deb3]) c l7 n7
  exact lSr2 s33_B l8

def s34_T:=0x1890189018901890
def s34_R:=[0,1,2,3]
def s34_E:=[(0,4,5),(1,4,6),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s34_B:bOK s34_T s34_R s34_E=true:=by decide +kernel
def s34_Z:=[(61680,4,[3,0,1],true),(65280,5,[0,1,2],false),(255,4,[2,0,1],false),(52428,4,[0,2,3],false),(43690,4,[1,2,3],false)]
def s34_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,1,0),(3,3,2)]),(0,[(0,2,0),(2,1,3)]),(1,[]),(2,[]),(3,[(2,0,2)]),(4,[(2,0,2)]),(3,[(0,0,2)]),(2,[(0,1,0)]),(3,[(0,0,1)]),(2,[(0,2,0)]),(4,[(0,0,1)]),(1,[(0,0,2),(3,3,1)]),(0,[(0,1,0)]),(3,[(0,0,1),(0,0,2)]),(1,[(0,1,2),(2,0,3)]),(0,[(0,2,0)]),(4,[(0,0,1),(0,0,2)]),(1,[(0,0,1)]),(4,[]),(3,[]),(1,[(0,0,2)]),(1,[(0,1,2)]),(4,[(0,0,2)]),(0,[])]
def s34_t:Tb:=(s34_C.map (mC true s34_Z),[],[[]],[4,7,11,12],[0,1,2,3,5,6,8,9,10,13,14,15])
def s34_PM:=[16,128,2048,4096]
def s34_QM:=[1,2,4,8,32,64,256,512,1024,8192,16384,32768]
def s34_C16:=t16 s34_t.cuts
def s34_K16:=t16 (s34_t.kws.map mK)
def s34_P:=[[2,3,4,5,12,18,19,7,9,24,6,8,10,25,15,0],[1,17,27,28,26,30,31,33,35,23,11,13,14,16,29,20],[32,34,21,36,22]]
def s34_d_3:=[y2l::yK::q0L,[y2W,y2,yQ,y0]]
def s34_x_3:=t16 s34_d_3
def s34_d_4:=[y4r::qa,y26::qa,y8C::yt::qr,yt::yK::qY,[yt,y2,yQ,y0,y4],y2v::qa,yK::yA::q0L,yK::y2::y0y::q0L,y2l::qr,yA::y2::yQ::q0L,y2T::qa,[y2,yQ,y0y,y0],y2W::qr]
def s34_x_4:=t16 s34_d_4
def s34_d_5:=[yt::qa,yK::qa,yA::qr,y2::yQ::qY,y2::y0y::q0L]
def s34_x_5:=t16 s34_d_5
def s34_d_6:=[qa]
set_option maxHeartbeats 0 in
theorem s34_L:Lw true s34_R s34_T 7:=by
  have z:∀ s∈s34_Z,SP true s34_R s34_T s:=zS 4 s34_B s6_B s6_L (zS 8 s34_B s15_B s15_L (zS 0 s34_B s1_B s1_L (zS 2 s34_B s10_B s10_L (zS 1 s34_B s10_B s10_L (zN)))))
  have tp:TP true s34_R s34_T s34_t:=mTP2 z
  have c:=mDC2 s34_B tp 24 4095 4 12 4096 68736258049 0xffffffffffff s34_PM s34_QM s34_C16 s34_K16
  have l3:=lSF2 s34_d_3 0 [] (dH s34_P 2 4 [46261]) c (LN0 true s34_T 2)
  have n3:2=s34_d_3.length:=rfl
  have l4:=lSF2 s34_d_4 2 s34_x_3 (dH s34_P 62 77 [0x1023a272b0383b13bf003379774c07b000113393b4b48b12c18b2b3c2002288110022b5b5b22]) c l3 n3
  have n4:13=s34_d_4.length:=rfl
  have l5:=lSF2 s34_d_5 13 s34_x_4 (dH s34_P 126 35 [0x2233944b2b9110b600132523b755b6b866b644922c3331001b75344357ba57b0b0bbc40e01e2c51e153a35ba3435bca4a93c63b86b1b1bcc744221001244268b,0xd681e1c816226bbb3b3c90e01e16bd2b326]) c l4 n4
  have n5:5=s34_d_5.length:=rfl
  have l6:=lSF2 s34_d_6 5 s34_x_5 (dH s34_P 20 28 [0x9565b25be50b90e1b76be60b80e5]) c l5 n5
  exact lSr2 s34_B l6

def s35_T:=0x1a8a90001a8a900
def s35_R:=[0,1,2,3,4]
def s35_E:=[(0,8,9),(1,8,10),(2,8,12),(3,0,8),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s35_B:bOK s35_T s35_R s35_E=true:=by decide +kernel
def s35_Z:=[(858993459,7,[0,2,3,4],false)]
def s35_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s35_t:Tb:=(s35_C.map (mC true s35_Z),[],[[]],[8,11,13,15,19,21,23,24],[0,1,2,3,4,5,6,7,9,10,12,14,16,17,18,20,22,25,26,27,28,29,30,31])
def s35_PM:=[256,2048,8192,32768,524288,2097152,8388608,16777216]
def s35_QM:=[1,2,4,8,16,32,64,128,512,1024,4096,16384,65536,131072,262144,1048576,4194304,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s35_C16:=t16 s35_t.cuts
def s35_K16:=t16 (s35_t.kws.map mK)
def s35_P:=[[0]]
def s35_d_7:=[qb]
set_option maxHeartbeats 0 in
theorem s35_L:Lw true s35_R s35_T 8:=by
  have z:∀ s∈s35_Z,SP true s35_R s35_T s:=zS 0 s35_B s34_B s34_L (zN)
  have tp:TP true s35_R s35_T s35_t:=mTP2 z
  have c:=mDC2 s35_B tp 1 16777215 8 24 16777216 (oL [281474993487873,68719480832,281474993487873]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) s35_PM s35_QM s35_C16 s35_K16
  have l7:=lSF2 s35_d_7 0 [] (dH s35_P 2 5 [61393]) c (LN0 true s35_T 6)
  exact lSr2 s35_B l7

def s36_T:=0xaa08a000aa08a
def s36_R:=[0,1,2,3,4]
def s36_E:=[(0,0,1),(1,5,7),(2,1,5),(3,1,9),(4,7,23)]
set_option maxHeartbeats 0 in
theorem s36_B:bOK s36_T s36_R s36_E=true:=by decide +kernel
def s36_Z:=[(572662306,4,[4,2,3],true)]
def s36_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s36_t:Tb:=(s36_C.map (mC true s36_Z),[],[[]],[1,3,7,13,15,17,19],[0,2,4,5,6,8,9,10,11,12,14,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
def s36_PM:=[2,8,128,8192,32768,131072,524288]
def s36_QM:=[1,4,16,32,64,256,512,1024,2048,4096,16384,65536,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s36_C16:=t16 s36_t.cuts
def s36_K16:=t16 (s36_t.kws.map mK)
def s36_P:=[[0]]
def s36_d_5:=[qb]
set_option maxHeartbeats 0 in
theorem s36_L:Lw true s36_R s36_T 6:=by
  have z:∀ s∈s36_Z,SP true s36_R s36_T s:=zS 1 s36_B s6_B s6_L (zN)
  have tp:TP true s36_R s36_T s36_t:=mTP2 z
  have c:=mDC2 s36_B tp 1 33554431 7 25 33554432 (oL [0x4000002000001,1099511660544,1073741856]) (oL [0xfffffffffffffff,0xfffffffffffffff,0x7fffffffffffff]) s36_PM s36_QM s36_C16 s36_K16
  have l5:=lSF2 s36_d_5 0 [] (dH s36_P 2 3 [237]) c (LN0 true s36_T 4)
  exact lSr2 s36_B l5

def s37_T:=0x88e2a20088e2a2
def s37_R:=[0,1,2,3,4]
def s37_E:=[(0,0,1),(1,1,3),(2,3,7),(3,6,14),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s37_B:bOK s37_T s37_R s37_E=true:=by decide +kernel
def s37_Z:=[(168430090,4,[3,1,4],true),(3233857728,3,[0,3,4],false),(3435973836,5,[0,2,3,4],false),(11141290,4,[4,2,1],true),(65280,3,[2,0,1],false),(983055,4,[0,1,4],false),(2290649224,3,[2,4,3],false),(2863289685,5,[1,2,0,3],false),(4042322160,5,[0,1,3,4],false)]
def s37_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[(2,1,3)]),(3,[]),(3,[(1,1,0)]),(4,[]),(0,[(2,2,0)]),(3,[(2,2,1)]),(0,[(2,1,0)]),(3,[(0,2,1),(1,3,0)]),(3,[(2,1,0),(3,3,2)]),(5,[]),(6,[]),(7,[]),(8,[]),(2,[])]
def s37_t:Tb:=(s37_C.map (mC true s37_Z),[],[[]],[1,5,7,9,13,14,15,19,23],[0,2,3,4,6,8,10,11,12,16,17,18,20,21,22,24,25,26,27,28,29,30,31])
def s37_PM:=[2,32,128,512,8192,16384,32768,524288,8388608]
def s37_QM:=[1,4,8,16,64,256,1024,2048,4096,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s37_C16:=t16 s37_t.cuts
def s37_K16:=t16 (s37_t.kws.map mK)
def s37_P:=[[0,1,3,5,15,2,14,11,4,16,17,7,18,19,25,12],[20,21,8,26,27,28,32,33,23,24,31,13,22,29,30,9],[35,36,37,42,43,6,10,34,38,39,40,41,44,45,46,47]]
def s37_d_3:=[[y2,y0T,y4,y1U],[y2,y3,y1X,y1U],yC::y5R::q3e,[y2,y1E,y4,y1U]]
def s37_x_3:=t16 s37_d_3
def s37_d_4:=[[yl,yC,yt,y0,y4],[yt,y2,y0f,y4,y1],y2::y8D::qp,[yz,y2,y3,y4,y1U],[yP,y2,y0T,y4,y1],[yP,y2,y3,y1X,y1],y2::y8E::q8,[yl,y2,y3,y4,y1U],y5R::qv,yl::yC::yv::q3e,[y2,y3,y4,y1U,yZ],[y9,y2,y3,y4,y1U],[yP,y2,y1E,y4,y1],y8F::q0r,[y5S,yC,yv,y2,y1],[y34,yC,yv,y2,y1],[yC,y2,y4s,y4,y1],[yC,y2,y0f,y4,y1]]
def s37_x_4:=t16 s37_d_4
def s37_d_5:=[yl::yt::q2,yC::yt::q2Q,yt::qu,y8G::qb,yP::yz::q0r,yC::yz::qa,y2::y0T::q2,[y2,y3,y0,y1X,y1],yl::yP::q0r,yl::yv::qv,yl::q2k,yl::yC::qa,yl::qu,[y2,y3,y4,y1,y2n],[y2,y3,y4,y1,y1U],[yP,y2,y3,y4,y1,yZ],y9::yP::q0r,y2::y0y::q0i,yv::y8H::qv,yC::yv::q0W,yv::q2l,ye::yv::q1b,y5I::qb,y12::qb,y5S::yC::q0r,y34::yC::q0r,yC::qu,yC::ye::q0r,q2j,y2::y4s::qp,y2::y1E::q2,y2::y8I::q2]
def s37_x_5:=t16 s37_d_5
def s37_d_6:=[yt::qb,yz::qb,yl::qb,q1u,yP::q0r,q2i,yv::qb,yv::qv,q3S,yC::qb,qu,ye::q0r,qZ,y9::qb]
def s37_x_6:=t16 s37_d_6
def s37_d_7:=[qb]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_L:Lw true s37_R s37_T 8:=by
  have z:∀ s∈s37_Z,SP true s37_R s37_T s:=zS 1 s37_B s6_B s6_L (zS 6 s37_B s7_B s7_L (zS 2 s37_B s30_B s30_L (zS 1 s37_B s2_B s2_L (zS 8 s37_B s9_B s9_L (zS 0 s37_B s1_B s1_L (zS 3 s37_B s7_B s7_L (zE 0 4 s37_B s32_B s32_L (zS 4 s37_B s24_B s24_L (zN)))))))))
  have tp:TP true s37_R s37_T s37_t:=mTP2 z
  have c:=mDC2 s37_B tp 16 8388607 9 23 8388608 (oL [70368752566273,0x80000100000200,2199023517696,16]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,134217727]) s37_PM s37_QM s37_C16 s37_K16
  have l3:=lSF2 s37_d_3 0 [] (dH s37_P 0 0 []) c (LN0 true s37_T 2)
  have n3:4=s37_d_3.length:=rfl
  have l4:=lSF2 s37_d_4 4 s37_x_3 (dH s37_P 11 15 [0x9a9ab1b1b2b215]) c l3 n3
  have n4:18=s37_d_4.length:=rfl
  have l5:=lSF2 s37_d_5 18 s37_x_4 (dH s37_P 153 78 [0x10290e098a013b11b20323b5cab6c13e2221b5b6b0bdbe3b3b70e09b3380e01e3c4c41100b2bd5e100b8b911b8ba1c21b98e0181e2512e0c3bf113e0b3338133,0x1e0311515511353b75332101bb1c30bc5bf013bc01bb3a1e2001e0bc0e3515cb75e0bb1ba30113]) c l4 n4
  have n5:32=s37_d_5.length:=rfl
  have l6:=lSF2 s37_d_6 32 s37_x_5 (dH s37_P 445 38 [0x10e42e13b4c030010090e0b402e0b42b4ab1030311b203060e12e10e1300b5233b6030e02230c011c10e12c02bd2e100900230e1be2b3b8b90ba0e0220ef2060,0xe3c20e077174141417e110060e0161b016c3166b4010b00b00b50be0b0414414141b0bfb0bb2e5112e0112e442112e2171141414171bc7712002e00110113e12,0xe1742e0112332131332323322cc2e0311b73e1b4112b711232b321411413144c5131c6b7c7130cd03b834031613002332114e03133133c000ce33cf001d01602,0x33211a4b6b94e0343c53113c8c9b1010808030ba060108bc13c6131c811d1116183838611360e9d20e360eb7753c7535c953e12e00207bf23d31313301012e03,0x232e0002311d40316130032e27bb2323e02322]) c l5 n5
  have n6:14=s37_d_6.length:=rfl
  have l7:=lSF2 s37_d_7 14 s37_x_6 (dH s37_P 43 56 [0x9040e22020a0b100b266b502b64c1bd2be4b34070206b80b962ba2c2]) c l6 n6
  exact lSr2 s37_B l7

def s38_T:=788220988280034
def s38_R:=[0,1,2,3,4]
def s38_E:=[(0,0,1),(1,1,3),(2,2,6),(3,1,9),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s38_B:bOK s38_T s38_R s38_E=true:=by decide +kernel
def s38_Z:=[(2863311530,6,[4,3,2,1],true)]
def s38_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s38_t:Tb:=(s38_C.map (mC true s38_Z),[],[[]],[1,5,6,7,10,11,14,15,17],[0,2,3,4,8,9,12,13,16,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
def s38_PM:=[2,32,64,128,1024,2048,16384,32768,131072]
def s38_QM:=[1,4,8,16,256,512,4096,8192,65536,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s38_C16:=t16 s38_t.cuts
def s38_K16:=t16 (s38_t.kws.map mK)
def s38_P:=[[0]]
def s38_d_6:=[qb]
set_option maxHeartbeats 0 in
theorem s38_L:Lw true s38_R s38_T 7:=by
  have z:∀ s∈s38_Z,SP true s38_R s38_T s:=zS 1 s38_B s26_B s26_L (zN)
  have tp:TP true s38_R s38_T s38_t:=mTP2 z
  have c:=mDC2 s38_B tp 1 8388607 9 23 8388608 (oL [70368752566273,0x80000100000200,2199023517696,16]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,134217727]) s38_PM s38_QM s38_C16 s38_K16
  have l6:=lSF2 s38_d_6 0 [] (dH s38_P 2 5 [61377]) c (LN0 true s38_T 5)
  exact lSr2 s38_B l6

def r_T:=0x55f0101044c03030
def r_R:=[0,1,2,3,4,5]
def r_E:=[(0,26,27),(1,4,6),(2,0,4),(3,18,26),(4,4,20),(5,5,37)]
set_option maxHeartbeats 0 in
theorem r_B:bOK r_T r_R r_E=true:=by decide +kernel
def r_Z:=[(1426085120,4,[1,4,2],false),(0xcc33cc33cc33cc33,9,[2,4,5,1,0],false),(0x1100110011001100,3,[5,2,4],false),(0xa000a000a000a0,4,[1,5,4],true),(0x5000500050005000,4,[1,5,4],true),(0x30003000300030,4,[0,4,5],true),(0xcccc000000000000,3,[2,3,0],false),(1431655765,6,[1,4,2,3],false),(4294967295,8,[2,1,4,3,0],false),(0x3300330033003300,5,[2,5,4,0],false),(0x50005000500050,4,[1,5,4],true),(9570295239278626,4,[2,4,5],false),(11141290,4,[2,1,4],false),(0x2020202020202020,4,[3,4,5],true),(0x3000300030003000,3,[0,4,5],true),(0xffffffff00000000,7,[4,2,1,3,0],false),(0xf0f0f0f0f0f0f0f0,8,[0,3,1,5,4],true),(0x3333333333333333,8,[2,5,4,3,0],false),(0xf000f000f000f000,6,[0,1,5,4],true),(0x3333000000000000,3,[2,3,0],false),(0xaaaaaaaa55555555,9,[4,2,1,3,0],false),(5570645,4,[2,1,4],false),(0x5555555500000000,4,[4,2,3,1],false),(0xa5a5a5a5a5a5a5a5,8,[4,1,5,0,3],false),(0xf0f0f0f000000000,4,[0,3,1,4],true),(0x3333333300000000,5,[2,4,3,0],false),(4026593280,4,[0,1,4],true),(2694881440,4,[3,1,4],true),(0xaaaa5555aaaa5555,6,[2,5,0,1,3],false),(0xf000f000f000f0,6,[0,1,5,4],true),(0x9999999999999999,8,[2,4,5,3,0],false),(3435921408,3,[2,3,0],false),(0xff0000ffff0000ff,7,[2,3,5,1,0],false)]
def r_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(1,3,2),(0,4,5),(3,3,1),(1,7,6),(0,1,5)]),(2,[]),(3,[(1,0,1)]),(4,[(1,0,1)]),(5,[(3,0,2)]),(6,[]),(5,[(1,1,0),(0,3,2)]),(1,[(1,3,2),(0,4,5),(3,3,1),(1,7,6)]),(1,[(1,3,2),(0,4,5),(3,3,1),(0,1,5)]),(7,[(0,1,0)]),(8,[(3,3,2),(3,5,1),(3,4,6)]),(9,[]),(10,[(1,0,1)]),(1,[(3,3,1),(3,5,4),(1,6,3)]),(11,[]),(12,[]),(7,[(1,0,1),(0,1,0)]),(8,[(3,4,3),(1,1,2),(0,2,1)]),(13,[(3,0,1)]),(7,[(0,3,1),(3,4,0)]),(14,[]),(15,[(1,2,0),(0,1,5)]),(16,[(1,2,4),(1,2,3),(0,0,6),(0,4,6)]),(5,[]),(5,[(0,0,2)]),(17,[(0,4,1),(0,0,2),(0,2,1)]),(18,[(1,1,2),(3,0,4)]),(17,[(0,0,2),(3,3,1),(3,6,2)]),(5,[(1,1,0)]),(5,[(3,1,0)]),(1,[(1,3,2),(3,3,1),(3,6,4),(3,7,5)]),(1,[(1,3,2),(3,3,1),(0,1,5)]),(8,[(1,1,2),(0,2,1),(3,4,6),(3,7,5)]),(8,[(1,1,2),(0,2,1),(3,4,6),(3,3,6)]),(8,[(1,1,2),(0,2,1),(0,3,6),(3,7,5)]),(8,[(1,1,2),(0,2,1),(3,3,6),(3,7,5)]),(13,[]),(8,[(1,1,2),(0,2,1)]),(7,[(0,2,1),(0,3,1)]),(1,[(1,3,2),(0,4,5),(3,3,1),(3,7,6)]),(1,[(1,3,2),(0,4,5),(3,3,1)]),(17,[(3,4,1),(3,3,2)]),(8,[(0,0,2),(0,3,2),(3,6,1)]),(8,[(0,0,1),(0,3,1)]),(8,[(0,0,1),(3,3,2),(3,6,1)]),(17,[(0,0,1),(3,3,2)]),(18,[(1,1,3),(1,1,2)]),(9,[(2,0,2)]),(17,[(0,3,1),(3,5,2)]),(17,[(3,3,1),(3,5,2)]),(1,[(1,3,2),(3,3,1),(3,1,5)]),(8,[(3,3,2),(3,5,1),(3,4,6),(2,0,6)]),(19,[]),(20,[(1,2,4),(3,4,0),(0,6,5),(3,3,0)]),(21,[(0,0,2)]),(21,[(0,0,1)]),(8,[(3,4,1),(0,0,2),(0,3,2),(3,7,1)]),(17,[(0,0,1),(3,5,2),(3,3,2),(3,7,1)]),(9,[(2,1,3)]),(15,[(3,3,0),(3,5,4)]),(7,[]),(15,[(1,4,2),(0,4,3),(3,6,0)]),(15,[(1,4,2),(0,4,3)]),(22,[]),(8,[(3,4,3),(0,2,1)]),(7,[(1,0,1)]),(23,[(0,3,0),(1,1,2)]),(20,[(3,4,0),(1,2,4),(3,5,6)]),(3,[]),(8,[(3,4,1),(3,5,2)]),(8,[(3,4,1),(3,3,2)]),(8,[(0,0,1),(0,2,1)]),(20,[(1,4,2),(2,5,0),(3,6,1)]),(8,[(0,0,2),(0,5,1)]),(8,[(0,0,2),(3,5,1)]),(8,[(0,0,2),(0,2,1)]),(8,[(0,3,2),(3,5,1)]),(20,[(1,4,2),(3,3,0),(3,6,5)]),(15,[(3,4,1),(1,5,3)]),(4,[]),(21,[]),(15,[(3,4,1),(3,5,3)]),(8,[(3,4,3),(1,1,2)]),(7,[(2,0,2)]),(13,[(3,0,2)]),(8,[(3,4,2),(3,3,2)]),(8,[(3,4,2),(1,1,2),(3,3,2)]),(8,[(3,4,2),(1,1,2),(0,2,1)]),(15,[(3,4,0),(3,3,0)]),(15,[(3,2,1),(1,5,4)]),(17,[(0,4,1)]),(16,[(1,2,4),(1,2,3)]),(8,[(3,1,0),(2,5,2),(0,2,1)]),(16,[(1,2,4),(1,2,3),(0,4,6)]),(16,[(1,2,4),(1,2,3),(0,0,6)]),(16,[(1,2,4),(1,2,3),(3,4,6)]),(8,[(3,1,0),(0,0,2),(0,3,2)]),(17,[(0,0,2),(0,2,1)]),(8,[(3,1,0),(0,0,2),(0,2,1)]),(18,[(1,1,2)]),(15,[(3,2,1),(2,1,3)]),(17,[(0,4,1),(0,0,2)]),(16,[(1,2,3),(0,0,5),(0,4,5)]),(24,[]),(8,[(3,1,0),(2,0,3)]),(17,[(0,0,2),(0,5,1)]),(17,[(0,0,2),(3,5,1)]),(17,[(0,0,2),(3,3,2)]),(17,[(0,0,2),(3,3,1)]),(17,[(0,0,2),(3,2,1)]),(16,[(1,2,3),(3,4,5)]),(17,[(3,2,1),(3,5,0)]),(8,[(1,1,2),(3,4,5),(0,2,1)]),(15,[(1,2,0),(3,4,5)]),(1,[(3,3,0),(3,3,1)]),(8,[(1,1,2),(0,0,5),(0,2,1)]),(8,[(1,1,2),(0,3,2),(3,6,5)]),(8,[(1,1,2),(0,3,2),(0,2,1)]),(1,[(1,3,2),(3,3,1),(3,6,4)]),(8,[(1,1,2),(3,3,2),(0,2,1)]),(1,[(1,3,2),(3,3,1)]),(8,[(1,1,2),(0,3,5),(0,2,1)]),(8,[(1,1,2),(3,3,5),(0,2,1)]),(8,[(1,1,2),(0,2,1),(3,4,6)]),(8,[(1,1,2),(0,2,1),(0,3,6)]),(8,[(1,1,2),(0,2,1),(3,3,6)]),(15,[(3,0,2)]),(25,[]),(20,[(1,4,2),(1,5,0)]),(7,[(0,2,1)]),(17,[(0,4,1),(3,3,2)]),(16,[(1,2,4),(1,2,3),(0,0,6),(0,5,6)]),(15,[(1,2,0)]),(8,[(3,4,1),(0,0,1)]),(17,[(0,0,1),(3,5,2)]),(8,[(0,0,2),(0,3,2)]),(8,[(0,0,2),(3,2,1)]),(26,[]),(8,[(0,0,1),(0,3,2)]),(1,[(1,3,2),(3,3,1),(3,6,5)]),(8,[(3,3,2),(3,5,1)]),(8,[(3,2,1),(3,5,0)]),(18,[(1,1,3)]),(1,[(1,1,2),(3,3,5)]),(18,[(3,1,3)]),(8,[(3,4,1),(3,5,2),(3,3,2)]),(8,[(0,0,2),(1,1,5),(0,2,1)]),(15,[(0,1,0),(0,3,0)]),(15,[(0,3,0),(3,3,0)]),(15,[(0,3,0),(1,1,5)]),(18,[]),(15,[(0,3,0),(2,1,5)]),(15,[(3,3,0),(1,5,4)]),(17,[(3,3,2),(3,5,1),(0,4,6)]),(17,[(3,3,2),(3,5,1),(3,4,6)]),(8,[(3,3,2),(3,5,1),(2,0,6)]),(17,[(3,3,1),(3,5,2),(2,0,6)]),(8,[(0,2,1),(3,4,5),(3,3,5)]),(8,[(0,2,1),(0,3,5),(3,6,2)]),(8,[(0,2,1),(3,3,5),(3,6,2)]),(20,[(1,2,4),(3,4,0),(0,1,0)]),(20,[(1,2,4),(3,4,0),(3,3,0)]),(15,[(3,3,0)]),(15,[(0,3,0)]),(20,[(3,4,3),(1,2,4),(0,0,6)]),(20,[(1,2,4),(3,4,0),(0,6,5)]),(17,[(0,4,1),(3,5,2),(0,2,1)]),(20,[(1,2,4),(3,4,0),(0,0,5)]),(20,[(1,2,4),(0,1,0),(0,0,5)]),(15,[(0,1,0)]),(8,[(3,4,1),(0,0,1),(0,3,2)]),(8,[(3,4,1),(0,0,1),(3,3,2)]),(17,[(0,0,1),(3,5,2),(3,3,2)]),(17,[(0,0,1),(3,3,2),(3,6,1)]),(8,[(0,0,1),(0,3,1),(3,6,2)]),(17,[(0,3,1),(3,5,2),(3,6,4)]),(17,[(3,3,1),(3,5,2),(1,0,6)]),(8,[(0,0,2),(3,5,0),(0,3,2)]),(16,[(0,1,4),(2,4,3)]),(18,[(1,0,3),(2,4,2)]),(18,[(1,3,2),(3,0,4)]),(16,[(0,1,4),(1,4,3)]),(8,[(3,4,3)]),(15,[(1,4,2),(3,4,3)]),(17,[(2,4,2)]),(7,[(0,2,0)]),(23,[(0,3,0)]),(8,[(3,4,2)]),(27,[]),(27,[(3,0,2)]),(15,[(1,4,2)]),(8,[(3,4,1)]),(20,[(1,4,2),(0,5,1)]),(15,[(1,4,2),(0,5,1)]),(8,[(3,2,1)]),(8,[(0,2,1)]),(20,[(1,4,2),(2,5,0)]),(20,[(1,2,4),(0,1,0)]),(20,[(1,2,4),(0,3,0)]),(17,[(3,3,2)]),(20,[(1,4,2),(3,3,0)]),(23,[(1,1,2),(3,4,0)]),(23,[(1,1,2),(3,4,5)]),(16,[(0,0,1),(3,5,4)]),(4,[(3,0,1)]),(15,[(3,4,1)]),(23,[(1,1,2),(0,3,5)]),(1,[(1,3,1),(1,3,2)]),(7,[(3,0,1)]),(1,[(1,3,2),(3,3,5)]),(15,[(1,4,3)]),(15,[(3,4,3)]),(10,[]),(28,[]),(17,[(0,4,2),(3,5,1)]),(15,[(3,4,0)]),(29,[]),(28,[(3,4,2)]),(17,[(0,4,2)]),(8,[(3,4,2),(1,1,2)]),(8,[(3,4,2),(3,1,2),(3,3,2)]),(8,[(3,4,2),(0,2,1)]),(17,[(2,0,2)]),(16,[(1,2,4),(3,2,4)]),(16,[(1,2,4)]),(17,[(0,0,2)]),(8,[(3,1,0),(2,5,2)]),(8,[(3,1,0),(0,0,2)]),(8,[(3,1,0),(0,2,1)]),(16,[(1,2,3),(0,4,5)]),(8,[(3,1,0)]),(15,[(3,2,1)]),(16,[(1,2,3),(0,0,5)]),(16,[(1,4,3),(3,2,5)]),(16,[(2,4,3),(1,5,2)]),(30,[(2,1,4)]),(8,[(1,1,2)]),(8,[(1,1,2),(3,4,5)]),(8,[(1,1,2),(3,4,5),(3,3,5)]),(8,[(1,1,2),(0,0,5)]),(8,[(1,1,2),(0,3,2)]),(8,[(1,1,2),(3,3,2)]),(8,[(1,1,2),(0,3,5)]),(8,[(1,1,2),(3,3,5)]),(8,[(0,0,2)]),(8,[(0,0,1)]),(8,[(0,3,2)]),(17,[(0,3,2)]),(8,[(3,3,2)]),(20,[(1,2,0),(0,1,5)]),(31,[]),(1,[(3,3,1),(3,5,4)]),(29,[(1,3,2)]),(30,[(1,1,4)]),(8,[(2,0,2),(0,3,2)]),(7,[(3,1,0)]),(17,[(3,3,2),(3,5,1)]),(17,[(0,4,1),(3,5,2)]),(20,[(1,2,4),(3,4,0)]),(17,[(0,4,1),(0,3,2)]),(17,[(0,4,1),(0,2,1)]),(17,[(0,4,1),(3,5,0)]),(20,[(1,2,4),(3,4,3)]),(15,[(0,1,3)]),(15,[(2,1,3)]),(1,[(1,3,2),(0,4,5)]),(20,[(1,4,2),(0,0,5)]),(8,[(3,1,2)]),(17,[(0,0,1),(0,2,1)]),(32,[(1,3,2)]),(17,[(0,3,2),(3,5,1)]),(27,[(0,0,2)]),(7,[(2,2,1),(0,3,1)]),(32,[(3,3,2)]),(29,[(2,3,2)]),(23,[(3,0,3)]),(29,[(2,2,3)]),(29,[(0,2,3)]),(20,[(1,4,2)]),(23,[(1,1,2)]),(15,[]),(23,[(3,4,0)]),(1,[(1,3,1)]),(1,[(3,3,1)]),(32,[]),(1,[(1,3,2)]),(8,[(3,4,3),(3,1,2)]),(7,[(3,0,2)]),(7,[(2,2,1)]),(8,[(2,0,2)]),(16,[(3,2,4)]),(20,[(3,2,1)]),(17,[(0,0,1)]),(16,[(1,2,3)]),(16,[(1,4,3)]),(16,[(2,4,3)]),(8,[]),(20,[(1,2,0)]),(1,[(1,1,2)]),(1,[(2,1,2)]),(17,[(2,1,2)]),(8,[(3,1,2),(3,5,0)]),(20,[(3,2,0)]),(17,[(0,1,2)]),(17,[(3,4,1)]),(20,[(0,1,0)]),(20,[(2,1,0)]),(20,[(0,3,0)]),(20,[(3,3,0)]),(17,[(3,3,1)]),(20,[(2,2,4)]),(1,[(2,2,3)]),(17,[(0,3,1)]),(16,[(3,2,3)]),(17,[]),(23,[]),(16,[]),(1,[]),(20,[])]
def r_t:Tb:=(r_C.map (mC true r_Z),[],[[]],[4,5,12,13,22,23,26,30,36,44,52,53,54,55,56,58,60,62],[0,1,2,3,6,7,8,9,10,11,14,15,16,17,18,19,20,21,24,25,27,28,29,31,32,33,34,35,37,38,39,40,41,42,43,45,46,47,48,49,50,51,57,59,61,63])
def r_PM:=[16,32,4096,8192,4194304,8388608,67108864,1073741824,68719476736,17592186044416,4503599627370496,9007199254740992,0x40000000000000,0x80000000000000,72057594037927936,0x400000000000000,0x1000000000000000,0x4000000000000000]
def r_QM:=[1,2,4,8,64,128,256,512,1024,2048,16384,32768,65536,131072,262144,524288,1048576,2097152,16777216,33554432,134217728,268435456,536870912,2147483648,4294967296,8589934592,17179869184,34359738368,137438953472,274877906944,549755813888,1099511627776,2199023255552,4398046511104,8796093022208,35184372088832,70368744177664,0x800000000000,281474976710656,562949953421312,0x4000000000000,0x8000000000000,0x200000000000000,0x800000000000000,0x2000000000000000,0x8000000000000000]
def r_C16:=t16 r_t.cuts
def r_K16:=t16 (r_t.kws.map mK)
def r_P:=[[6,0,3,15,24,2,12,37,4,5,16,13,61,80,151,19],[53,138,69,217,100,81,127,91,163,104,281,164,66,47,133,48],[170,189,27,22,143,64,213,251,226,128,200,10,74,60,152,148],[315,145,17,153,136,92,38,225,209,248,21,216,39,294,223,232],[108,245,297,130,247,291,111,230,253,317,219,237,89,150,275,179],[115,206,249,82,94,114,321,149,185,26,182,44,79,265,106,191],[121,211,212,11,505,340,348,264,284,322,342,59,190,240,323,330],[333,341,350,351,480,490,85,110,208,224,231,268,327,335,345,30],[42,489,509,295,329,338,347,422,423,428,510,511,290,320,325,326],[328,332,334,336,337,343,346,378,407,425,46,454,75,98,649,283],[296,324,339,344,349,25,32,393,409,415,418,429,431,434,448,463],[482,501,503,512,513,521,530,537,101,762,187,233,244,246,293,314],[331,353,363,374,382,387,389,403,404,406,437,445,446,449,452,50],[462,467,484,492,514,518,522,538,103,566,581,608,610,745,752,770],[785,789,872,196,242,310,23,357,359,381,386,392,395,397,400,402],[417,420,424,430,440,444,455,456,459,460,465,479,485,486,488,491],[498,500,502,504,506,526,76,86,515,603,612]]
def r_d_2:=[[yB,y3G,y8],[y01,y29,y8],[y0n,y3H,y8],[y15,y0r,y8]]
def r_x_2:=t16 r_d_2
def r_d_3:=[y8J::q1c,[y06,yX,y2a,y5],yX::y5T::qS,[y15,y0O,y8,y6],[yb,y0,y5U,y8],[y5V,yb,y0,y8],yB::y3G::qS,[yB,y04,yb,y8],y3G::q2J,y01::y29::qS,[y01,yk,yb,y8],[y29,y0,yx,y8],y3H::qK,[y0h,yb,y1b,y8],[y0n,y0h,yb,y8],y3H::q2K,[y0h,y3H,y0,y8],[y0h,y8K,y0,y8],[y15,yb,y4,y8],y0r::q1P,y0g::q1P,[y15,yF,yb,y8],[yb,y0l,y4C,y8],[y15,yb,y0l,y8],[y0h,y8L,y0,y8],[y15,y0O,y8,y5],[y15,y2,yj,y8],[y15,y5W,y2,y8],[yB,y1g,y3,y8],[y0n,y5X,y3,y8],[yX,y0r,y3,y8],[yN,y35,y5Y,y0]]
def r_x_3:=t16 r_d_3
def r_d_4_0:=[yV::yi::q1c,y1w::yi::q0t,yX::yJ::yi::qS,yu::y0::y2G::qS,y2::y1x::q1c,[y2,y0,yw,y8M,y5],y06::y2a::q1c,[y06,y2,yw,y36,y5],[y06,yX,y2,yw,y5],y0a::yi::q0t,[y2b,yi,y0,yj,y5],yX::y2p::yi::qS,y37::yi::q1c,[y5Z,yi,y0,yw,y1],yX::y2a::yi::qS,[yb,y0,y0s,y8,y7],y2c::y02::q5,y2c::yb::q5,yb::y0o::q0b,yJ::q2n,[y9,yu,y0,y16,y7],yb::y4D::qK,[yH,yq,yb,y4,y8],[y1L,yg,y07,y1,y6],[yb,y3I,yc,y4,y8],[yD,yg,yo,yc],[y2d,yD,yg,yo,y1],[y2,yc,yw,y4E,y5],[yg,y0g,yr,yj,y1],[yg,y07,yr,yj,y1],[yN,yg,y1M,yr,y1],[yN,yg,y0Y,yr,y1],yg::y0a::q0t,y1L::yg::y07::qS,y3J::yg::y1M::qS,[yN,yg,y0r,y0,y1],y5T::qw,yX::y2::y4E::qS,[yB,y04,y2,y8,y6],[y01,yk,y2,y8,y6],[y0h,y2,y1b,y8,y6],[y0n,y0h,y2,y8,y6],[y0h,y60,y0,y8,y6],[y0h,y4F,y0,y8,y6],[y15,y2,y4,y8,y6],y0O::q2u,y1h::q2u,[y15,yF,y2,y8,y6],[y2,y0l,y4C,y8,y6],[y15,y2,y0l,y8,y6],[y0C,y2,ym,y4,y8],[y2,y0,y3K,y4,y8],y2::y4G::qK,yb::y4H::qK,[yF,y0Z,yb,y0,y7],[y0h,yb,y2,y0,y8],yb::y2::q1P,yb::y0::y5U::qS,[yb,y0,y3L,y8,y7],y5V::yb::q5,yb::y3M::q0b,y4I::yb::qK,y0C::y0t::qK,[y0C,yb,ym,y4,y8]]
def r_d_4_1:=[y2e::q2n,yb::y4G::qK,[y0t,yb,y0,yx,y8],[yk,y0t,yb,y0,y8],y4J::yb::qK,y0t::yb::q2J,[y9,y0t,yb,y0,y8],y0t::yb::q2K,[yF,y0t,yb,y0,y8],[yb,ym,y0,yx,y8],[yk,yb,ym,y0,y8],[yb,y0,y3K,y4,y8],yb::ym::q2J,[y9,yb,ym,y0,y8],yb::ym::q2K,[yF,yb,ym,y0,y8],[yB,yb,y4,y8,y7],y04::yb::y00::qS,[yb,ya,y00,y8,y7],yB::y04::yb::qS,[yB,yb,ya,y8,y7],y3G::qh,y04::yb::q2J,y1g::qn,y9::y1g::q0b,y9::y0g::q0b,y01::yk::yb::qS,[y01,yb,y4,y8,y7],y29::q0B,[yk,yb,y0,yx,y8],[yb,yx,y1i,y8,y7],[y01,yb,yx,y8,y7],y29::qn,yk::y29::q0b,yk::y3N::q0b,y3O::yb::qK,[yb,yW,y0,yM,y7],[y0n,yb,y4,y8,y7],y0h::yb::qK,[yF,yb,y0,yM,y7],[yb,yM,y1b,y8,y7],[y0n,yb,yM,y8,y7],y0h::yb::q2K,[y0h,yb,y0,y8],y0r::qn,[yb,y0,y0l,y4,y8],yF::y0r::q0b,yF::y0g::q0b,yF::yb::q1P,yb::q1P,[yD,yo,yc,y0,y7],[y1c,yo,ym,y0,y1],[yD,yo,ym,y0,y1],[yF,yD,yo,y0,y7],[y1c,y2,ym,y0,y8],[y2,ym,y0,y0J,y8],[yD,y2,ym,y0,y8],[y2,ym,y0,yj,y8],[y0h,y2,yr,y0,y8],y2::yr::q1P,[yD,y2,y0,yj,y7],y3P::y00::q3,[yD,y2,y00,y8,y7],[yB,y04,y2,y8,y5]]
def r_d_4_2:=[[yh,yB,y04,y2,y5],[yB,yD,y2,y8,y7],y0h::y4F::q5,[yh,y0a,y0,y4,y7],[y0r,y0,yj,y1,y7],yG::q0z,y9::y0r::q0b,[y0a,y0,yj,y1,y7],yu::q0z,[yh,y9,y0a,y0,y7],y15::y2::y0l::qS,y0g::q0z,y07::q0z,[y01,yk,y2,y8,y5],[yh,y01,yk,y2,y5],[y1c,y2,y1i,y8,y7],[y01,y1c,y2,y8,y7],y2H::qn,[yh,y2I,y0,y4,y7],[y2H,y0,y0J,y1,y7],y0u::q11,yk::y2H::q0b,[y2I,y0,y0J,y1,y7],y02::q11,[yk,y02,y0,y8N,y7],[yh,yk,y2I,y0,y7],y3N::q11,y4K::q11,yN::y0r::q1o,y2f::y2H::q1o,[y0h,y2,y1b,y8,y5],[yD,y2,y1b,y8,y7],[y0n,y0h,y2,y8,y5],[y0n,yD,y2,y8,y7],[y0h,yD,y2,y0,y8],[y0h,y60,y0,y8,y5],[y0h,y4F,y0,y8,y5],[y0h,y2,y0,y8O,y8],[y15,y2,y4,y8,y5],y0O::q2v,y0O::q0z,y1h::q2v,y1h::q0z,[y2,y0,y0l,yj,y8],[y15,yF,y2,y8,y5],[y2,y0l,y4C,y8,y5],[y15,y2,y0l,y8,y5],y5W::y2::q1P,[yh,y0a,y0,y0d,y7],[yX,y0O,y3,y8,y6],[yb,y3,y0,y61,y8],[y62,yb,y3,y0,y8],[y9,y0Z,yb,y1Y,y0],yb::y63::qK,y4L::yb::qK,yB::y1g::y3::qS,[yB,y9,yb,y3,y8],y1g::y3::q2J,[yN,yb,y3,y1b,y8],[y0n,yN,yb,y3,y8],y5X::y3::q2K,[y0r,y3,y0,yw,y8],[y0g,y3,y0,yw,y8],[yX,yF,yb,y3,y8]]
def r_d_4_3:=[[yD,yo,yc,y0,yI],[ye,y2d,yD,yo,y3],yD::y0a::q8,[yD,y2,yc,y0,y0i],[y8P,y3,y0,y3Q,y1],[y1L,y07,y3,yr,y1],[y1M,y3,y3R,yr,y1],y0a::y1j::q0t,y1N::y0a::q8,y38::y07::y3::qS,[y2b,y4M,y0,yj,y5],y0a::y4M::q0t,[y0a,y3,y64,yj,y1],[y38,y2b,y3,yj,y5],[y38,y0a,y3,yj,y1],[y0a,y3,y0,yj,y17],[y2b,y0a,y3,y0,yj],[y35,y07,y3,y0,yj],[yN,y0r,y1Z,y0,y1],[yN,y0r,y5Y,y0,y1],[yN,y0r,y3,y0,y17],yN::y35::y0r::q0L,[yN,y2b,y65,y0,y5],[yX,y2,y3,y66,y1],[y07,y0,yj,y1,y0i],[yX,y0O,y3,y8,y5],[yX,y2,y3,yj,y8]]
def r_d_4:=((r_d_4_0++r_d_4_1)++(r_d_4_2++r_d_4_3))
def r_x_4:=t16 r_d_4
def r_d_5_0:=[yV::y67::q1,y9::yV::q0v,y4N::q0s,y4O::q0s,y06::yV::q1,yy::yV::q0v,y06::y1w::q1,y9::y1w::q0v,yh::y1w::yi::qy,yA::yi::qg,yA::yi::qw,y4P::q0s,y68::q0s,y35::q0s,[yJ,y0,y4,y1,y69,y5],yJ::y1y::q5,yJ::yi::qg,yJ::yi::qw,y0P::y1f::q1,y0P::yi::yr::qy,[yy,y0P,yi,y0,y1],y6a::q1,y9::yp::y1y::q5,yy::y6b::q0v,y9::y1p::q0v,y9::yo::y1y::q5,y2::y1f::qg,y2::y1f::qw,y9::yu::q1i,y9::y2::y0::y2G::qS,y2::y0::y2G::qS,yy::y20::q1i,yz::y1x::q1,y2::y1x::y0::y2J::qS,y2::y8Q::q1,y8R::qX,y9::y2::y1x::q5,yy::y2::y1x::q5,[y2,yr,y0,y4,y1,y69],y06::y1z::y2::q3x,y06::y2::q1c,y2::y0::y8S::qj,y2::yi::yc::q1c,y2::yi::yr::q0t,yD::y6c::q0v,yG::y1y::q5,yG::yi::qg,yu::yi::qg,y9::y0a::q0v,y0g::yi::qg,y07::yi::qg,yN::y0Y::q0v,yN::y2::y8T::q5,yX::y2::yi::qj,y2p::yi::qw,y20::yi::qw,yy::y37::q0v,yX::yy::y2::yi::qS,y6d::yi::qw,y2a::yi::qw,y8U::y2::qw,y2::yi::yw::y36::qS,yX::y2::yi::yw::qS,y2::y8V::q1]
def r_d_5_1:=[yu::q2L,y2::y0::y0s::q07,yb::y0::y0s::q3,y2::y0::y0s::q08,[yh,y2,y0,y0s,y7,y5],[yb,y3,y0,y0s,y8,y1],y0Q::yu::qG,y0Q::y2::y6e::q5,y0Q::qi,y6f::qm,y2::y6g::q4,y6f::qc,y2::y6g::qG,y0Q::yb::qG,y2c::qi,y2c::y02::q4,y2c::y2::q3y,y2c::q0N,y2::y0o::q2o,yb::y0o::qT,y4Q::qi,y2::y0o::q2p,yh::y2::y0o::q09,y2::y6h::q4,y2::y6i::q4,yb::y0o::q0h,y2::y6h::qG,y2::y6i::qG,y8W::qX,y2::y3S::qn,yL::y0t::q1,yL::q29,y1O::qi,y6j::qi,y6k::qi,y6l::qm,y6l::qc,y8X::qc,y9::yV::q1p,y4N::q1j,y4O::q1j,yk::yV::q1p,yy::yV::q1p,yV::y2::y3::q1c,yk::y1A::q0N,y9::y1A::q0N,yy::y1A::q0N,[yh,y1w,y2,y0,y4,y7],y4P::q1j,y1w::y2::q2U,[yb,y0,y4,y0k,y8,y7],[y2,y0,y4,y3T,y8,y7],y2::y39::qn,yJ::q29,y8Y::q2a,yJ::q2w,yJ::q1q,yX::yJ::q14,y1B::q3g,[yg,y0P,y2,yr,y4,y1],yy::y0P::y2::q1o,y0P::y2::qn,yD::y0P::qv,[y0P,y2,y3,y0,yw,y1]]
def r_d_5_2:=[[y9,yu,y0,yE,y7,y5],[y9,y2,y0,y1d,y7,y5],[y9,y2,y0,y16,y7],y9::yu::q1k,yy::y20::q1k,y6m::y20::q1k,[y9,yu,y3,y4R,y0,y1],[y9,yp,y0,y1,y1C],[y8Z,y2,y0,y1,y1C],[y2,y0,y3U,y1,y1C],[y6n,yp,y0,y1,y1C],y9::yu::y1P::q5,y9::y2::y21::q09,y2::y21::qn,y9::yp::yb::q09,yp::q29,y9::yp::yu::q09,yF::yp::q1p,[yp,y2,y0,yj,y7,y5],yp::y2::q1Q,yb::y1q::qt,y2::y1q::qg,y2::y1q::qw,y2::y1q::y0p::qj,y90::q1,y9::y3a::q5,yy::y3a::q5,y6o::yb::q1,y6o::q1,y6p::q15,y6p::y2::qj,y2::y0::y3V::qS,[yH,yq,y2,y4,y8,y6],y2::y4D::q1,yH::yb::y2::qK,yb::y4D::q1,yH::yq::yb::qj,yH::yb::qK,yH::yq::yo::qj,[yH,yo,yr,y4,y1],[yH,yq,y2,y4,y8,y5],[yH,yh,yq,y2,y4,y5],yH::y2::q3U,[yH,y2,yr,yR,y1],[yH,y2,yr,y4,y8],[y0e,yg,y2,yc,ya,y6],yg::y0g::y0::q2b,yg::y07::y0::q2b,y1L::yg::y2::q2b,[yg,y03,y2,yc,y4,y5],[yg,yb,y2,yc,y4,y8],yb::y3I::yc::qj,yb::y3I::qt,[yg,y03,yb,yc,y4,y5],yg::y03::yb::qK,[yq,yg,yb,y4,y8,y1],yg::yb::q3U,[yg,yb,yc,y4,y8],yg::yo::q3U,[yg,yo,yW,yr,y4,y1],[yg,yo,yr,ya,y1],[y9,yg,yo,yr,y1],[yD,yg,yo,y0,y1],[y0e,yg,y2,yW,y4,y1]]
def r_d_5_3:=[yg::y2::yW::q3U,y0e::yg::y2::q3U,[y0e,yg,y2,yc,y4,y8],[yD,yg,y2,yc,y5],[yg,y2,yc,yw,y5],[y0e,yg,y2,yr,y4,y1],[yg,y2,yW,yr,yR,y1],[yg,y2,yr,yj,y1],[yN,yg,y2,yr,y1],y2d::yD::yg::y2::qS,yg::y0g::qg,yg::y07::qg,y1L::yg::y2::yj::qS,yN::yg::y1M::q5,yN::yg::y0Y::q5,y3J::yN::yg::y2::qS,y2::y0::yw::y4E::qS,yX::yg::y2::yw::qS,y3W::q3g,yy::y4S::y2::q1o,y4S::y2::qn,yk::y02::q1i,yk::y2::y0::y6q::qS,y4T::yk::y02::q8,yk::yY::yb::q5,yY::q29,yk::yY::y02::q5,yY::y2::y0::y2r::qS,y9::yY::yb::q5,yY::yb::qt,y9::y3X::q0N,y9::yY::yu::q5,yF::yY::q0N,yY::y2::qg,yY::y2::qw,yY::y2::q0I,[y04,yf,y2,y00,y1,y6],[yB,y04,yf,y2,y1,y6],[y2,ym,y0,yx,y8,y6],yk::q2V,[y2,ym,y0,ya,y8,y6],y9::q2V,[y2,ym,y0,yM,y8,y6],yF::q2V,yB::y2::y4::q07,y04::y2::y00::qC,y2::ya::y00::q07,yB::y04::y2::qC,yB::y2::ya::q07,[y04,y2,y0,ya,y8,y6],yG::qE,y9::yG::q2o,y9::y0a::q0J,y9::yu::q2o,y01::yk::y2::qC,y01::y2::y4::q07,[yk,y2,y0,yx,y8,y6],y2::yx::y1i::q07,y01::y2::yx::q07,y0u::qE,yk::y0u::q2o,yk::y2I::q0J,yk::y02::q2o,y2::y4H::q1l]
def r_d_5_4:=[[yF,y0Z,y2,y0,y7,y6],y3O::y2::q1l,[y2,yW,y0,yM,y7,y6],y0n::y2::y4::q07,y0h::y2::q1l,[yF,y2,y0,yM,y7,y6],y2::yM::y1b::q07,y0n::y2::yM::q07,[y0h,y2,y0,yM,y8,y6],[y0h,y2,y0,y8,y6],y0O::qE,[y2,y0,y0l,y4,y8,y6],yF::y0O::q2o,yF::y1h::q2o,yF::y2::q2u,y2::q2u,y4I::qX,y0C::q3g,y0C::y2::qn,y9::y03::q1p,y0t::y2::q0B,yk::y0t::q0N,y4J::qX,y0t::y2::qh,y9::y0t::q0N,y1e::yb::q1g,y4U::yb::q1g,y9::yo::yb::q1o,yk::yo::yb::q1o,y2::y0::y3K::qj,yb::y2::ym::qK,yb::y2::q3z,y9::yb::y2::q0b,yb::y2::q3A,yk::yb::y2::q0b,y2::q2n,y0Z::q29,yb::y2::q3B,yF::yb::y2::q0b,yb::y0::y3L::q3,yb::y3M::qT,y4I::yb::q1,y0C::y0t::q1,y0C::yb::ym::qj,y0C::q29,[yb,y0,y4,y3Y,y8,y7],y2e::q2w,y2e::q29,y9::y03::yb::q09,y03::q29,yb::y4G::q1,yb::q2n,y0t::yb::q0B,yk::y0t::yb::q5,y0t::q29,y4J::yb::q1,y0t::yb::qh,y9::y0t::yb::q5,y0t::yb::qt,y0t::yb::qK,yb::y09::qn,yq::q29,yb::yc::q0y,yb::yc::qn]
def r_d_5_5:=[yb::ym::q0B,yk::yb::ym::q5,yb::ym::qn,yb::ym::q2W,yb::y0::y3K::qj,yb::ym::qh,y9::yb::ym::q5,yb::ym::qt,yb::ym::qK,yB::yb::q1R,y9::yb::q0y,[yb,y0,ya,y4,y8,y7],yb::ya::y00::q3,yB::yb::ya::q3,y04::yb::qh,y04::yb::q5,yb::q3z,y1g::q9,y9::q29,y9::y1g::qT,y9::y0g::qT,y9::yb::q0b,y01::yb::q1R,yk::yb::q0B,[yb,y0,yx,y4,y8,y7],yb::yx::y1i::q3,y01::yb::yx::q3,yb::q3A,y29::q9,yk::q29,yk::y29::qT,yk::y3N::qT,yk::yb::q0b,yb::yW::qn,[yb,y0,yM,y4,y8,y7],yb::q3B,yF::q29,yF::yb::q0b,yo::yc::q0y,yo::ym::q0B,yk::yo::ym::q5,yo::ym::qh,y9::yo::ym::q5,[yo,yr,y0,ya,y1,y7],y9::yo::yr::q1o,[yo,yr,y0,yx,y1,y7],yk::yo::yr::q1o,y04::yo::q5,yD::yo::q1o,y1p::q9,y9::y1p::qT,y9::y07::qT,y1c::yo::q1o,y6r::q9,yk::y6r::qT,yk::y4K::qT,y3O::qX,y2::yW::q0y,y0e::y2::q0y,y0e::y2::qn,y04::y2::yc::q5,y04::y2::yc::q09,yD::y2::yc::q09,[y2,yc,y0,yw,y7,y5]]
def r_d_5_6:=[[ye,y2,ym,ya,y5],y2::y2s::q0B,y3b::y2::q0B,y3b::y2::qn,y04::q16,y1c::q16,[y2,ym,y0,yx,y8,y5],[yh,y2,ym,y0,yx,y5],y2::ym::y0::y0J::qS,yk::q2X,[yh,yk,y2,ym,y0,y5],y2f::q16,y2::ym::y0::y2r::qS,[yh,y2,ym,y0,y4,y0i],y3b::y2::ym::qK,y2::y2s::qh,yD::q16,[y2,ym,y0,ya,y8,y5],[yh,y2,ym,y0,ya,y5],y2::ym::qg,y9::q2X,[yh,y9,y2,ym,y0,y5],yN::q16,y2::ym::qw,yh::y2::ym::qK,[y2,ym,y0,yM,y8,y5],yF::q2X,[yh,y2,ym,y0,y0d,y5],[yh,y2,ym,y0,y0W,y5],y04::y2::yr::q5,y2::yr::q3z,[y2,yr,y0,yj,y1,y7],y9::y2::yr::q0b,y2::yr::q3A,[y2,yr,y0,yx,y1,y0i],[y2,yr,y0,y0J,y1,y7],yk::y2::yr::q0b,yN::y2::yr::q1o,y2f::y2::yr::q1o,y2::yr::q3B,yF::y2::yr::q0b,yB::y9::q2Y,yB::yk::q2Y,yB::yy::q2Y,yB::y2::y4::q08,[yh,yB,y2,y4,y7,y5],y9::yD::q1p,yD::y2::qn,yu::qW,[y2,y0,ya,yj,y7,y5],y02::qW,y04::y2::y00::q3,y04::y2::y00::qS,yD::y2::y00::q3,y2::ya::y00::q08,[yh,y2,ya,y00,y7,y5],yB::y04::q2Y,yB::y04::y2::qS,yB::yD::q2Y,yB::y2::ya::q08,[yh,yB,y2,ya,y7,y5],y3P::qW,y04::yD::q0N,[y04,y2,y0,ya,y8,y5]]
def r_d_5_7:=[[yh,y04,y2,y0,ya,y5],y0h::q0N,yD::y2::q3z,yF::yD::q1p,yD::y2::q0b,y2::y0p::q0y,[y2,y0,ya,y2t,y7,y5],y0r::q9,yG::qq,yh::yG::qA,y0a::q9,yu::q00,yu::q0d,yu::qq,yh::yu::qA,[y2,y0,y4,yj,y8,y7],y01::y9::q2Y,yu::yG::qT,yG::q2c,y9::y0r::qT,y9::yG::q2p,yh::y9::yG::q09,yu::y0::y3Z::q3,yu::q2c,y9::yV::yu::q09,y9::y3X::yu::q5,y9::y0a::qT,y9::yu::q2p,yh::y9::yu::q09,y6s::y9::q2Y,y2::y0::y0l::qS,y9::y2::q0z,y0g::q2c,y07::q2c,[y2,y0,yM,yj,y7,y5],y2::q0z,y9::y1N::q1p,y01::yk::q2Y,y01::yk::y2::qS,y01::yy::q2Y,y01::y2::y4::q08,[yh,y01,y2,y4,y7,y5],y1c::y2::qn,y02::q00,[yk,y2,y0,yx,y8,y5],[yh,yk,y2,y0,yx,y5],y1c::y2::y1i::q3,y2::yx::y1i::q08,[yh,y2,yx,y1i,y7,y5],y01::y1c::q2Y,y01::y2::yx::q08,[yh,y01,y2,yx,y7,y5],y1c::y2::q3A,y1c::y2::q0b,y2H::q9,y0u::qq,yh::y0u::qA,y2I::q9,y02::q0d,y02::qq,yh::y02::qA,[y2,y0,y4,y0J,y8,y7],y02::y0u::qT,y0u::q1x]
def r_d_5_8:=[yk::y2H::qT,yk::y0u::q2p,yh::yk::y0u::q09,y02::q1x,[yk,y02,y0,y6t,y7,y5],yk::yV::y02::q09,yk::y1A::y02::q5,yk::y2I::qT,yk::y02::q2p,yh::yk::y02::q09,yk::y2::q11,y3N::q1x,y4K::q1x,y2::q11,y0Y::q0d,yN::y1M::qT,yN::y0Y::qT,y6u::q0d,y2f::y91::qT,y2f::y6u::qT,yX::y2::q1R,y4V::y2::q1R,yy::y37::q1p,yy::y92::q0N,yX::yy::q2Y,y2::yw::y36::q3,yX::y2::yw::q3,y4V::yy::q2Y,y2::y2r::y93::q3,y4V::y2::y2r::q3,y2::y0p::qn,y94::y2::q0O,y2::y4H::q0O,yF::y0Z::q1p,y3O::y2::q0O,[y2,yW,y0,yM,y7,y5],y0n::y2::y4::q08,y0h::y2::q0O,[yF,y2,y0,yM,y7,y5],y2::yM::y1b::q08,y0n::y2::yM::q08,[y0h,y2,y0,yM,y8,y5],[y0h,y2,y0,y8,y5],yD::y2::q3B,y0O::qq,y1h::qq,[y2,y0,y0l,y4,y8,y5],yF::y0O::q2p,yF::y1h::q2p,yF::y2::q2v,y2::q2v,yF::y2::q0z,y2::y2K::q1Q,y4W::y2::qn,[y2,y0p,y0,y0W,y7,y5],[y2,y0,y0W,y0d,y7,y5],yh::y3c::qA,yh::y2L::qA,yh::y3c::q1Q,yh::y2L::q1Q,y3P::y3::y00::qf,[y9,yV,y1j,y0,y7,y6],y01::y6v::q0A,[yk,yV,y1j,y0,y7,y6]]
def r_d_5_9:=[yk::y95::q4,[y2,y0L,yc,yI,ya,y6],[y2,yW,y0,yI,ya,y6],y1N::q1L,[y6w,y3,y0,y3d,y1,y6],[ye,y2d,yD,y2,y3,y6],yB::y2::y3::q2b,[yB,y9,y2,y3,y8,y6],[yh,yB,y9,y2,y3,y6],[y2,y3,y2t,y00,y1,y6],[yB,y2,y3,y2t,y1,y6],y1N::q2d,y07::qN,y07::y0a::q4,y1N::q2x,y1p::qN,y07::y3::y40::qx,y1L::y07::q4,y6x::qN,y0n::y2::y3::q2b,[yX,y2,y3,y41,y1,y6],[y6y,y2,y3,yw,y1,y6],yX::y2a::q0A,[y2,y3,yW,y0,yw,y6],y0n::yF::q0A,[yN,y2,y3,y1b,y8,y6],[y0n,yN,y2,y3,y8,y6],y0O::q3h,y1h::q3h,[yX,yF,y2,y3,y8,y6],[y0C,y2,y3,yc,y4,y8],y2::y3::y42::qK,[y9,y03,y2,y1Y,y0,y5],[y2,y3,y0,y43,y4,y8],y4L::qX,yb::y2::q3C,y9::y1e::yb::q8,yF::y0Z::yb::q8,yb::y3::y0::y61::qS,[yb,y3,y0,y3L,y8,y1],y62::yb::qG,yb::y3M::q0h,y4X::yb::y3::qK,[y0C,y03,y3,yc,y4,y5],y0C::y03::y3::qK,[y0C,yb,y3,yc,y4,y8],y2e::q1q,yb::y3::y42::qK,y0Z::yb::y1Y::qy,[y9,y03,yb,y1Y,y0,y5],y03::yb::y1Y::qK,yb::y63::q1,yb::y1Y::qK,y4Y::yb::y3::qK,y9::y0Z::y03::yb::q0L,[y03,yb,y3,y0,y4,y2M],y03::yb::y3::q2J,[y9,y03,yb,y3,y0,y8],y03::yb::y3::q2K,[yF,y03,yb,y3,y0,y8],[ye,yq,yb,y3,y4,y8],[yb,y3,y0,y43,y4,y8],yb::yc::q2q,yb::yc::q3C]
def r_d_5_10:=[y4L::yb::q1,yb::q3C,yb::y3::yc::q2J,[y9,yb,y3,yc,y0,y8],[yb,yc,y0,y4,y8,y0i],yb::y3::yc::q2K,[yF,yb,y3,yc,y0,y8],yb::y4Z::y3::qK,yB::y9::yb::y3::qS,[yB,yb,y3,y4,y8,y1],y1g::y3::qh,y9::yb::y3::q2J,[yb,y3,ya,y00,y8,y1],[yB,yb,y3,ya,y8,y1],y1g::y3::qt,y9::y1g::q0h,y9::y0g::q0h,yb::yW::q2W,yb::y2s::qt,[yb,y3,yW,y0,yM,y1],[y0n,yb,y3,y4,y8,y1],[yF,yb,y3,y0,yM,y1],[yb,y3,yM,y1b,y8,y1],[y0n,yb,y3,yM,y8,y1],yN::yb::y3::q2K,y0r::y3::qt,yF::y0r::q0h,yF::y0g::q0h,[yF,yb,y3,y0,yw,y8],yo::yc::q2q,[yD,yo,y3,yc,y0,y1],[yD,yo,y3,yc,y0],[ye,yo,y3,yr,ya],ye::yD::yo::q0L,y2d::yD::yo::q8,[yD,yo,y3,y50,y0,y1],yF::yD::yo::q8,y2::yW::q2q,y0e::y2::q2q,y0e::y2::q3C,[yD,y2,yc,y0,yI,y5],[y2,yc,y0,yI,yw,y5],[y0e,y2,y0,y6z,y4,y1],y2::y3::yW::q0t,[yD,y2,y3,yc,y0,y8],[y2,y3,yc,y0,yj,y8],y1N::q3i,[y2,yc,y0,yw,y22,y5],[yX,y2,y3,yc,yw,y5],[y2,yc,y0,yM,y0i,y5],[yh,y2,yc,y0,y4,y0i],[ye,y2,y0,y3V,y5],y96::q2Z,y6w::q2Z,[ye,y2d,yD,y2,y3,y5],y97::q30,y98::q30,yX::y6A::q14,[ye,yX,y2,y3,yw,y5],y1z::y2::q2U,y0g::y3::yr::q0t,y07::y3::yr::q0t,[y1L,y2,y3,yr,yj,y1],yN::y1M::q3V]
def r_d_5_11:=[yN::y0Y::q3V,[yN,y2,y1Z,yr,y0,y1],[yN,y2,y3,y3R,yr,y1],[y2,yr,y0,yM,y1,y0i],yB::q3D,[yB,y9,y2,y3,y8,y5],[yh,yB,y9,y2,y3,y5],yD::yu::qG,yD::y2::q2U,y0a::y3::qh,[yD,y2,y3,y00,y8,y1],y2::y3::y2t::y00::qS,[yB,yD,y2,y3,y8,y1],yB::y2::y3::y2t::qS,yD::y1h::qG,yh::y0a::q2,y0a::yG::qG,yG::y3e::qg,y0g::q2y,y0r::q2U,yG::q06,y9::y0r::q0h,y1N::yG::qG,y0a::y2::q2U,yu::y1j::qg,y07::q2y,y0a::yu::q2U,y0a::q2U,yu::q06,y9::yV::y1j::q5,y9::y0a::y1j::q5,y9::yu::y2N::q5,y07::y0a::qG,yh::y9::y0a::q8,y1N::yu::qG,y0g::y0z::qg,y07::y0z::qg,y1g::q2y,y1p::q2y,y38::q3D,[y2b,y2,y3,y0,yj,y5],y07::y0g::qG,y0g::y4M::qg,y0g::y3::y64::yj::qS,y38::y0g::y3::yj::qS,[y0g,y3,y0,yj,y17,y5],[y2b,y0g,y3,y0,yj,y5],y0a::y0g::q2U,y0g::q06,y07::y0r::q2U,y07::y3::y40::q5,y1L::y07::qG,y07::q06,y6x::q2y,y99::q2y,y0n::q3D,y0Y::y1Z::qI,yN::y0Y::qG,yN::y1M::y1Z::q5,y3J::y1M::qG,y1M::y3::y3R::q5,yN::y0r::q8,yN::y0Y::y1Z::q5,yN::y0Y::y65::q5]
def r_d_5_12:=[[yN,y2b,y0Y,y3,y0,y5],yN::y2::y9a::q5,yN::y9b::qG,yX::y2::y4::y22::qS,y51::yX::y2::qj,yX::y2::y3::y0F::qS,yX::y2::y2p::y3::qS,y37::y2::y3::q1c,yX::yy::y2::y22::qS,y51::yX::yy::y2::qS,y9c::q1d,[y5Z,y2,y3,y0,yw,y1],yX::y2::y3::y41::qS,[y2,y3,y0,yw,y66,y1],y6y::q1d,yX::y2a::q14,y9d::y2::qw,y2::yw::y22::y36::qS,yX::y2::yw::y22::qS,y2::y9e::qw,yX::q1d,y51::yX::y2::yw::qS,y0e::y2::q2W,y2::y2s::y0::yM::qS,[yD,y2,y0,y1,y0i],[y2,y0,yj,y1,y0i],y2::y3::yW::q1c,y0n::yF::q14,[yN,y2,y3,y1b,y8,y5],[yD,y2,y3,y1b,y8,y1],[y0n,yN,y2,y3,y8,y5],[y0n,yD,y2,y3,y8,y1],[yN,yD,y2,y3,y0,y8],y0O::q3j,y0O::q06,y1h::q3j,y1h::q06,[y2,y3,y0,yw,yj,y8],[yX,yF,y2,y3,y8,y5],y2::y0p::q2W,[yh,y0a,y3,y0,y0d,y1]]
def r_d_5:=(((r_d_5_0++(r_d_5_1++r_d_5_2))++(r_d_5_3++(r_d_5_4++r_d_5_5)))++((r_d_5_6++(r_d_5_7++r_d_5_8))++((r_d_5_9++r_d_5_10)++(r_d_5_11++r_d_5_12))))
def r_x_5:=t16 r_d_5
def r_d_6_0:=[yV::y67::qs,y9::yV::q0X,yV::q0s,y06::yV::qs,y1w::q0s,y06::yA::q1,y9::yA::q0v,yy::yA::q0v,yA::yi::ql,yh::yA::q0s,y2g::q0s,y39::q0s,y06::yJ::q1,y9::yJ::q0v,yy::yJ::q0v,yJ::yi::ql,yh::yJ::q0s,yJ::q3W,y0P::q0s,yz::y1f::q1,yz::q1r,y06::yz::q1,yz::yi::q3E,yz::yi::yr::q1,yz::yi::qh,y9::yz::q0v,yz::yi::qI,yy::yz::q0v,y6a::qs,y21::q0s,y06::yp::q1,y9::yp::q0v,yy::yp::q0v,y9::yp::q3W,y3f::yg::y2::yc::qk,y1e::q0s,y06::yo::q1,y9::yo::q0v,y6B::qX,y9::y2::y1f::q5,yy::y2::y1f::q5,y2::y1f::ql,yh::y2::y1f::q1,y9::y2::q1i,yy::y2::q1i,y2::yi::y0::y2J::qS,y06::y2::y1x::q1,y2::y1x::q1,y06::y2::y0::y2J::qS,y06::y2::y0::y6C::qS,y06::y2::q3E,y06::y2::yr::q1,y06::y2::qh,y06::y9::q0N,y06::y2::qI,y06::yy::q0N,y3f::y2::q3E,y3f::qX,y2::yi::yW::q1,y0e::q3X,y9::y2::yi::yc::q5,yy::y2::yi::yc::q5,y2::yi::yc::q0O,yh::y2::yi::yc::q3x]
def r_d_6_1:=[y2::yi::q1y,y1z::q3X,y9::y2::yi::yr::q5,y2::yi::yr::qt,yD::y2::q0v,y2::y1y::q1,y2::yi::y0::y4::yj::qS,y9::yG::q0v,y9::yu::q0v,y9::y2::y3e::q5,y9::y2::y1y::q5,yF::y2::q0v,y9::y2::yi::qg,y2::yi::qg,yN::y2::q0v,y2::yi::y0::yw::qj,yy::y2p::q0v,yy::y20::q0v,yy::y2::yi::qw,y2::yi::qw,y9f::qX,y2::yi::y0p::q1,y2::yi::q0I,y9::yu::q1z,y9::y2::q2L,y2::q2L,[y2,y3,y1x,y0,y2J,y1,y6],y9::y2::y3::y1x::qx,y9::y3g::q2x,yG::q3W,y6D::qX,y9::y2::y2w::q5,yy::y2::y2w::q5,yK::y2::qW,y9::yK::qi,yK::q31,yk::yK::qi,yK::q3Y,yy::yK::qi,yK::q1A,yh::yK::q1j,yD::yK::qc,yK::q0j,yN::yK::qc,yK::q0k,yf::y2::y0::y0s::qf,y2::y0::y0s::qB,y2::y0::y0s::q3,y2::y3::y0::y0s::q32,yh::q0w,yb::q33,y2::y3::y0::y0s::q2z,yh::y2::q33,y0m::q0w,[y2,y3,y0v,y0,y0s,y1,y6],[y0Q,y3,y0,y9g,y1,y6],y0Q::q2x,y0Q::y2::y3::y6e::qx,y9h::y0Q::qm,[y0Q,y2,y3,y0,y1,y6,y9i],y9j::y0Q::qm,y0Q::qo,yf::y0Q::qm,y0Q::q0T]
def r_d_6_2:=[y0Q::qc,yU::y0Q::qv,y0Q::y2::q05,yT::y0Q::qm,y2c::qo,y2c::qm,yf::y2::y0o::q0J,y2::y0o::y0::qB,y2::y0o::qT,y4Q::qm,y2::y0o::q0C,yh::q2r,yb::y0o::qG,y4Q::qc,y2::y0o::q0D,yh::y2::y0o::qG,y9k::qm,y0m::q2r,y2::y0o::q3Z,y6E::qX,y2::y6F::q1,y2::y23::q9,y6G::q6,y6G::qe,yL::yz::q9,yL::y0P::qL,y1O::yp::q4,y2::y6H::q9,yL::y0w::q9,yL::y2::qE,y2::y3S::q9,yL::q34,y9::yL::qi,yk::yL::qi,yy::yL::qi,yL::q1A,yh::yL::q1j,y1O::qo,y6j::qo,yf::y1O::qm,y1O::q0T,yL::y2::qN,yL::y2::y3::y0p::qk,y9l::qe,y2::y3S::y3::qt,yL::y03::qL,yL::q0E,y1O::qc,yL::q0j,y6k::qc,yL::q0k,yL::y2::y3::y0p::qj,yU::y1O::qv,y1O::y2::q05,yT::y1O::qm,[y2,y0,y4,y3h,y7,y5],[y2,y0,y4,y1,y9m,y5],y9::yV::qP,[yf,yV,y2,y2N,y0,y4,y6],yV::y2::y2N::q1,[y6I,yV,y2,y0,y4,y7,y6],yV::q2d,y9::yV::y2::q2e,[y9,yf,yV,y2,y3,y0,y6]]
def r_d_6_3:=[y9::yV::qc,[yf,yV,y2,y0,y4,y7,y6],yV::qQ,yV::q1j,yk::yV::y2::q2e,y2::y2N::q1,y4N::qe,y4O::qe,yy::yV::qc,y1A::qQ,yk::y1A::qm,y1A::qX,y9::y1A::qm,y1w::qQ,y9::yA::qi,yk::yA::qi,yy::yA::qi,yA::q1A,yh::yA::q1j,y9::y1w::qc,yh::y1w::qb,yA::q0j,yA::q0k,y4P::qe,y2::y0::y4::y0k::q07,yb::y0::y4::y0k::q3,y2::y0::y4::y3i::q3,y2::y0::y4::y6J::q3,y2::y0::y4::y3T::q3,y2::y0::y4::y0k::q08,[yh,y2,y0,y4,y0k,y7,y5],[yb,y3,y0,y4,y0k,y8,y1],y2::y0::y4::y6K::qS,y9n::qe,y9o::qe,[y2,y3,y0,y4,y3T,y8,y1],yd::q1A,yh::yd::q1j,y2::y2g::q9,y2::y9p::q1,y68::qe,yJ::y0G::q7,yJ::y0G::q1,yl::yJ::q9,[yJ,y3,y0,y4,y1,y52,y5],y2::y6L::q9,y2O::yJ::q9,yJ::y2::qE,y2::y39::q9,yJ::q34,y9::yJ::qi,yk::yJ::qi,yy::yJ::qi,yJ::q1A,yh::yJ::q1j,y35::qe,y2::y39::y3::qt,yJ::q0V,yJ::q0E,yJ::q0j,yJ::q0k,y2::y0L::y18::q0,yf::y2::y53::q0,yo::y18::q1]
def r_d_6_4:=[y2::y53::q1,y6M::qX,y2::y18::q3E,y2::y18::yr::q1,y2::y18::qh,y9::y2::y18::q5,y2::y18::qI,yy::y2::y18::q5,y1B::qQ,y1B::q1Y,y9q::qe,y1B::q3F,y1B::y2::y3::yr::qj,y1B::y3::yc::y1Q::qk,y24::q1s,y0V::y24::q4,y0x::y24::q2,y24::qL,y24::y3::q1m,y24::y3::qd,y9::y24::q4,yz::q2A,yH::yz::qX,yg::y0P::qX,yg::yz::q15,yg::yz::y2::yr::qj,y0P::qQ,yo::yz::q9,yz::q0M,yz::y2::qW,y9::yz::qi,yz::q31,yk::yz::qi,yz::q3Y,yy::yz::qi,yz::q1A,yh::yz::q1j,y0P::y2::y3::yr::qy,y0P::q0e,y9::y0P::qc,yy::y0P::qv,y0P::q2f,y9::yo::yz::qG,yz::y2::q0l,yD::yz::qc,yz::q0j,yN::yz::qc,yz::q0k,y9::yp::q0Y,yp::q0Y,[y9,y2,y0,yE,y7,y5],y2::y0::y0U::q3,y0V::qi,[y2,y0,y4,y1,y16,y7],[y9,yu,y3,y0,yE,y7,y6],[y9,y2,y3,y0,y1d,y7,y6],y0x::yk::qv,[y9,yf,yu,y3,y0,yE,y6],[y9,yf,y2,y3,y0,y1d,y6],y9::y3j::q2x,y6N::qm,[y2,y3,y0,y3U,y1,y6],yb::q1r,yb::y3::y0::y0U::qS]
def r_d_6_5:=[y0V::yb::qG,yb::q2A,y9::yu::q1Z,y9::y2::y3::y0::y1d::qS,y2::y3::y0::y1d::qS,y9::y2::q1k,y6N::qc,yy::y20::q1Z,yy::y2::y3::y0::y3U::qS,y2::y3::y0::y3U::qS,yy::y2::q1k,[y2,y0,y4,y1,y16,y1C],y6m::y2::q1k,y9::y2::y6O::q8,[y0x,y9,y2,y3,yc,y0,y1],y0x::q2M,ye::y9r::q25,yG::q0Y,y0x::y9::yG::q8,y0x::y9::yu::q2I,y0x::y9::yu::q8,[y0x,y9,y2,y3,y0,y1d,y1],[y0x,y2,y3,y0,y1d,y1],[y9,yp,y3,y0,y1,y3k],[y9,y2,y0,y1,yE,y1C],[y9,y2,y3,y4R,y0,y1],[y2,y0,y0U,y1,y1C],[y0V,y2,y0,y1,y1C],[y6n,y2,y0,y1,yE,y1C],[y9s,y2,y0,y4,y1,y1C],yp::y0G::q1,y2::y0G::ym::q0,yo::y0G::q1,y2::y6P::q1,y6Q::qX,y2::y0G::q3E,y2::y0G::yr::q1,y2::y0G::qh,y9::y2::y0G::q5,y2::y0G::qI,yy::y2::y0G::q5,[ye,yp,y3,y14,y4,y6],yg::y2::y14::qj,y2::y14::q9,y2::y3::y9t::q1,y2::y0::y1X::q3,yo::y3::y0::y1X::qS,y2::y3::y0::y9u::qS,y2::y0::y3l::q3,y9v::qc,yl::yY::q1,yl::q0M,[y2,y3,yr,y0,y4,y1,y52],y2::y3::y0::y9w::qS,y9x::qc,yb::y1P::q1,y9::y2::y1P::q5,yy::y2::y1P::q5,y9::yu::y3::y1P::qx,y1k::y3m::y3::yc::qk,y9::y3m::q3G,[y9,yf,yp,y2,y0,y7,y6],[y9,yp,y2,y0,y7,y6,y5],yp::y2::qE]
def r_d_6_6:=[y2::y21::q9,yp::q34,y9::yp::qi,y9::yp::q1p,yk::yp::qi,yy::yp::qi,yp::q1A,yh::yp::q1j,y9::yp::yu::q2e,[y9,yf,yp,yu,y3,y0,y6],[y9,yf,yp,y2,y0z,y0,y6],y9::y2::y21::q4,yp::y2::qN,yp::q1M,y9::y2::y21::qG,y2::y21::y3::qt,y9::yp::yb::qG,yp::q0E,y9::yp::yu::qG,y9::yp::y2::y0z::q5,yF::yp::qc,yp::q0j,yy::y6b::qc,yp::q0k,yp::y2::y3::q0I,[ye,y1k,yp,y3,yc,y4,y6],[ye,y9,yp,y2,y3,yc,y6],[ye,yp,y2,y3,yc,y08,y6],[y9,yp,y3,y0,y9y,y1,y6],y9::y0m::q20,[y9,yp,y2,y3,y0v,y0,y6],y9::y2::y6R::q4,y6S::qX,yb::y1q::q1,y9::y2::y1q::q5,yy::y2::y1q::q5,y2::y1q::ql,yh::y2::y1q::q1,y3a::q1,y9::y3a::q4,yb::y0::q35,y2::yc::q35,y2::yr::q35,[y9,y2,y0,y1,y1D,y5],[yy,y2,y0,y1,y1D,y5],[y2,y3,y0,y3V,y1,y6],yH::y6T::qX,yH::yq::y2::y0X::qk,yH::q3g,yH::y2::y0::y44::qS,yH::y2::y0::y6U::qS,yH::yq::yf::y2::qk,yH::yq::y2::y4::qC,yH::y2::q1l,yH::yb::qX,yH::yb::q1,yH::yo::q1,yH::yq::y2::qj,yH::q15,yH::y2::yr::qj,yH::y2::qh,yH::y9::q0N,yH::y2::qI,yH::yy::q0N]
def r_d_6_7:=[yH::y2::q0O,yH::yh::y2::q3x,yH::y2::q2B,[yg,yf,y2,yc,ya,y6],yg::yo::yc::qk,y9::yg::yo::qx,yq::yg::y2::y4::q32,y0e::yg::y2::yc::qk,[yg,y2,yc,ya,y6,y5],[yg,y2,yc,y4,y8,y6],yg::y2::y0::q2b,yg::y03::qX,yg::yb::q15,yg::yb::y2::qt,yb::y3I::q1,y9z::yb::q1,yg::y03::yb::q1,yq::yg::yb::qj,yg::yb::yc::qj,yg::yb::qh,y9::yg::yb::q5,yg::yb::qt,yq::yg::yo::qj,yg::yo::yc::qj,[yg,yo,yr,y4,y1],yg::yo::qh,y9::yg::yo::q5,yq::yg::y2::y4::q2z,yh::yq::yg::y2::qj,yg::y1R::q15,y1k::yg::q15,yg::y2::yW::yc::qj,yg::y2::yW::qj,y0e::yg::q15,y0e::yg::y2::qj,yg::y2::yc::ya::qS,yg::y2::q3U,y9::yg::y2::yc::qS,yg::y2::yc::yR::qS,yy::yg::y2::yc::qS,[yg,y2,yc,y4,y8,y5],[yh,yg,y2,yc,y4,y5],yg::y6V::y2::yr::qj,yg::y2::yW::yr::qj,y1z::yg::y2::qj,yg::y2::yr::ya::qS,y9::yg::y2::yr::qS,[yg,y2,yr,yR,y1],[yg,y2,yr,y4,y8,y1],yD::yg::q0N,yg::y2::qg,yN::yg::q0N,yg::y2::qw,yg::y2::y0p::qj,yq::yg::y0m::y2::qk,yq::y6W::q01,[yg,y2,yc,yI,ya,y6],y3W::qQ,y3W::q1Y,y0w::q1r,y4S::qQ,yo::y0w::q9,y0w::q0M,yH::y0w::qX]
def r_d_6_8:=[y0w::y2::qW,y9::y0w::qi,y0w::q31,yk::y0w::qi,y0w::q3Y,yy::y0w::qi,y0w::q1A,yh::y0w::q1j,yk::y2::q1i,y6X::qi,yk::y02::q1z,[yk,y2,y3,y0,y6q,y1,y6],y4T::yk::qv,y2::y6Y::q9,y2::y0::y6Z::q3,y2O::q0M,yk::yY::y2::q3y,yY::y2::qE,yY::q34,y9::yY::qi,yk::yY::qi,yk::yY::q0N,yy::yY::qi,yY::q1A,yh::yY::q1j,yk::yY::y02::q4,y70::yY::qm,yY::yb::q1,y9::yY::q0N,yy::yY::q0N,yY::y2::ql,yh::yY::qX,y9::y3X::qm,y9::yY::q2x,yf::y2::yc::q3k,[yf,y2,ym,y0,yx,y1,y6],yk::yf::y2::ym::qx,yf::y2::ym::qd,y9::yf::y2::ym::qx,yB::yf::y2::y4::qf,y9::yf::y2::q3k,yf::y2::ya::y00::qf,yB::yf::y2::ya::qf,y04::yf::y2::qd,yf::yG::q7,yf::yu::q7,y9::yf::yG::q0J,y9::yf::yu::q0J,y01::yf::y2::y4::qf,yf::y2::yx::y1i::qf,y01::yf::y2::yx::qf,yf::y0u::q7,yf::y02::q7,yk::yf::y0u::q0J,yk::yf::y02::q0J,y2::y09::qE,yq::y2::qE,[y2,yc,y0,ya,y7,y6,y5],y2::yc::qE,y2::ym::y0::yx::qC,yk::y2::ym::q3y,y2::ym::qE,y2::ym::q2g,y9::y2::ym::q3y]
def r_d_6_9:=[y2::ym::qO,y2::ym::q1l,yB::y2::y4::qB,[y9,y2,y0,ya,y7,y6,y5],y2::y0::ya::y4::q07,y2::ya::y00::qB,yB::y2::ya::qB,y04::y2::q2g,y2::y0::ya::q07,yG::q0m,y9::y2::qE,y9::yG::y0::qB,y9::yu::y0::qB,y9::y2::q2o,y01::y2::y4::qB,yk::y2::y0::yx::qC,y2::y0::yx::y4::q07,y2::yx::y1i::qB,y01::y2::yx::qB,y2::y0::yx::q07,y0u::q0m,yk::y2::qE,yk::y0u::y0::qB,yk::y02::y0::qB,yk::y2::q2o,y0Z::y2::qE,y2::yW::qE,y2::y0::yM::y4::q07,y2::y0::yM::q07,yF::y2::qE,yF::y2::q2o,y0C::qQ,y03::qQ,y0t::qQ,y0t::qX,yo::yb::q1g,yb::q0M,yb::y2::qW,y9::yb::qi,yb::q31,yk::yb::qi,yb::y2::q3n,yb::y2::qn,y0C::q34,yb::y0::y4::y3Y::q3,y2e::q34,y03::q34,yb::q2w,y0t::q34,y0t::yb::q1,yb::y09::q9,yq::q34,yb::yc::q9,yb::ym::q9,yb::ym::q1,yb::y0::ya::q1R,yb::qW,y9::q34,y9::yb::qT,yb::y0::yx::q1R,yb::q00,yk::q34,yk::yb::qT,yb::q3n]
def r_d_6_10:=[q29,[yb,y0,y4,y1,y0i,y7],y1e::qQ,y4U::qQ,y9::yo::qi,yk::yo::qi,yo::y1e::q9,yo::y4U::q9,yq::yo::q9,yo::yc::q9,yo::ym::q9,yo::ym::q1,yo::yr::q1g,yo::qW,y9::yo::q9,y9::yo::qT,yo::q00,yk::yo::q9,yk::yo::qT,y2::y09::qq,yh::y2::y09::qA,ye::yq::y2::q1R,yH::yq::y2::q1R,yq::q1A,yh::yq::q1j,y2::yW::q9,y0e::qQ,y2::yc::qW,y2::yc::q0y,y9::y2::yc::qT,y2::yc::q00,yk::y2::yc::qT,y2::yc::q0d,yy::y2::yc::qT,y2::yc::qq,yh::y2::yc::qA,y2::y0::y08::q3,y2::y0::y0F::q3,ye::q3g,ye::y2::q0y,y2::y2s::q9,y3b::qQ,y2::ym::qW,y9::y2::ym::qT,y2::ym::q00,y2::ym::q0B,yk::y2::ym::qT,yk::q16,y2::ym::q0d,yy::y2::ym::qT,y2::ym::qq,yh::y2::ym::qA,[y2,ym,y0,y4,y1,y0i,y5],y71::q0M,y72::q0M,y2::y2s::ym::q1,y3b::q0M,y2::ym::qh,y9::q16,y2::ym::qI,yy::q16,y2::ym::ql,y2::ym::q0O,yh::q0M]
def r_d_6_11:=[yh::y2::ym::q3x,y2::y0::y44::q3,yH::y2::q0B,yH::yk::q0N,y1z::qQ,y9A::qQ,y2::yr::qW,y9::y2::yr::qT,y2::yr::q00,yk::y2::yr::qT,[y2,yr,y0,yR,y1,y7],y2::yr::q3n,y2::yr::qn,[y2,yr,y0,y4,y1,y0i,y7],yB::y2::q1R,yD::qQ,y9::y2::qW,y9::y2::q0y,yk::y2::qW,yy::y2::qW,y2::y0::ya::y4::q08,[yh,y2,y0,ya,y4,y7,y5],y2::ya::y00::q3,yB::y2::ya::q3,y04::y2::qW,y04::y2::qh,y2::y0::yM::q3,yD::y2::qW,yD::qi,y2::y0::ya::q08,yh::y2::q0y,yG::q9,yu::q9,y2::y0::y4::yj::q3,y9::q31,y9::q3Y,y9::q1A,yh::y9::q1j,y9::y2::yG::qT,y9::yG::qT,y9::yu::qi,y9::yu::qT,y9::y2::y0::y3Z::q3,yF::qi,y9::y2::q2c,y2::q2c,y9::y2::q2p,yh::y9::q1p,y01::y2::q1R,y1c::qQ,yk::q31,yk::y2::q0B,yy::q31,y2::y0::yx::y4::q08,[yh,y2,y0,yx,y4,y7,y5],y2::yx::y1i::q3,y01::y2::yx::q3,y1c::q31,y1c::qi,y2::y0::yx::q08,[yh,y2,y0,yx,y7,y5],[y2,y0,yx,y1,y0i,y5],y0u::q9,y02::q9]
def r_d_6_12:=[y2::y0::y4::y0J::q3,yk::q3Y,yk::q1A,yh::yk::q1j,yk::y2::y0u::qT,yk::y0u::qT,yk::y02::qi,yk::y02::qT,y9B::qi,yk::y2::q1x,y2::q1x,yk::y2::q2p,yh::yk::q1p,[yk,y2,y0,y1,y0i,y5],yN::qQ,y2f::qQ,[yy,y2,y0,yR,y1,y7],yN::q3Y,yN::qi,y2f::q3Y,y2f::qi,y2::y0::yw::q1R,y2::y0::y2r::q1R,yy::y2::y2p::qT,yy::y20::qi,yy::y2::y0::yw::q3,y2::y0::yw::q3,yy::y2::y0::y2r::q3,y2::y0::y2r::q3,yh::y2::qn,y73::q1A,y0Z::q1A,y2::yW::qq,y2::y0::yM::y4::q08,y2::y0::yM::q08,yF::q1A,yF::y2::q2p,y2::y0p::q9,y2::y0::y0d::q3,y2::y0::y0W::q3,yh::y2::y2K::qA,yh::y4W::q1j,yh::y2::y0p::qA,[yh,y2,y0,y4,y0d,y7,y5],yh::y2::q1Q,[yh,y2,y0,y0W,y4,y7,y5],[yh,y2,y0,y0W,y7,y5],[yh,y2,y0,y4,y0i,y7],yq::y2::y0X::y4::qf,y04::q0c,[y04,y2,y3,yc,y0,y7,y6],[ye,y2,y3,ym,ya,y6],y04::q3H,y0m::y2::ym::q0,[yh,y2,y3,ym,y0,y4,y6],y2::y54::ym::q0,yB::y9::q2h,yB::yk::q2h,yu::q03,y02::q03,y04::y2::y3::y00::qf,y04::q2C,yB::y04::q2h,yB::y04::q0A]
def r_d_6_13:=[y3P::q03,yu::y3::q3l,y01::y9::q2h,yu::yG::q36,yu::y3::y0::y3Z::qf,y9::yu::y1j::q0J,y9::yV::yu::q2e,y9::y3X::q2x,y6s::y9::q2h,y01::yk::q2h,y01::yk::q0A,[y01,y2,y3,y4,y1,y6,y1l],y1m::y01::q01,y02::y3::q3l,[y2,y3,yx,y1i,y1,y6,y1l],[y1m,y2,y3,yx,y1i,y1,y6],[y01,y2,y3,yx,y1,y6,y1l],[y1m,y01,y2,y3,yx,y1,y6],[y2,y3,y55,y0,yx,y1,y6],y6v::q1S,y0u::q1N,y1m::y0u::qs,y02::y0u::q36,yk::y0u::q37,y1m::yk::y0u::q4,yk::y02::y1j::q0J,[yk,y02,y3,y0,y6t,y7,y6],yk::yV::y02::q2e,yk::y1A::y02::q4,yk::y02::q37,y1m::yk::y02::q4,[yk,y2,y3,y0,y9C,y1,y6],yk::y74::q4,yk::y2::y3::y55::qx,yk::y19::q4,y9::yu::y3n::q4,y2::y0L::y9D::q0,y2::y0L::yc::yI::qk,y2::y0L::q2B,yf::y2::q3I,yB::y9::yf::q0A,yf::yu::y3::qd,yf::yu::q2d,y9::yu::y9E::q4,[y9,yf,yV,yu,y3,y0,y6],y9::y1e::qm,y75::yo::q4,y9::yo::y1e::q4,y9::yo::y3::yc::qx,yo::qM,y1p::qs,y9::yo::y1p::q4,y9::y1p::q4,y9::y07::q4,[ye,yq,y2,y3,y4,y8,y6],[ye,yh,yq,y2,y3,y4,y6],y45::yq::q01,y2::yW::q0F,[y2,yc,y0,yI,ya,y6,y5],[y2,yc,y0,yI,y4,y8,y6],[y2,y0,yI,y4,y8,y6],[y2,y3,yW,yc,y0,ya,y6],y2::y3::yW::qd,y9::y2::y3::yW::qx]
def r_d_6_14:=[y0e::qV,y0e::qz,y9::y0e::qm,yD::q0c,[y2,y3,yc,y0,ya,y8,y6],yh::qV,yD::q1L,y2::y3::yc::y0::q2b,[y9,y2,y3,yc,y0,y8,y6],yh::y9::q1L,[y2,y3,yc,y0,yM,y8,y6],[yF,y2,y3,yc,y0,y8,y6],[yh,y2,y3,yc,y0,y0d,y6],[yh,y2,y3,yc,y0,y0W,y6],[y2,y3,y0,y3d,y1,y6],y76::qm,[ye,y2,y3,yr,ya,y6],[ye,yD,y2,y3,y0,y6],y1z::qz,y9::y1z::qm,yB::y9::y2::y3::qC,yB::y2::y3::y4::q32,yh::yB::q01,y9::yD::qm,y2::y3::y0::ya::q2b,[y9,y2,y3,y0,ya,y8,y6],yh::y9::q02,yD::q2C,y2::y3::ya::y00::q32,yh::q0x,yB::yD::q0A,yB::y2::y3::ya::q32,yh::yB::q17,y2d::yD::qm,yD::y2::y3::y50::qx,yF::yD::qm,y2::y3::y0p::qd,[y2,y3,y0,ya,y2t,y1,y6],yG::y3::qO,yh::yG::qs,y07::y3::y0::y4::q2b,yG::qN,y9::yG::q0C,yh::y9::q2d,yu::qN,y9::y0a::q4,y9::yu::q0C,yh::y9::q2x,y9::y07::qN,y0g::qN,[y2,y3,y0,yj,y77,y1,y6],y07::y2::qN,y07::qN,y2::y3::y40::y0::q2b,y1L::y2::qN,y2::y3::y0::yM::q2b,y9::y1N::qm,y9::y2::y3::y0p::qx,[y2,y3,y0,yw,y41,y1,y6],y2a::q1M,[yX,y2,y3,yw,y1,y6],yF::y0Z::qm,[y2,y3,yW,y0,yM,y1,y6],yF::y2::y3::yW::qx]
def r_d_6_15:=[y0n::y2::y3::y4::q32,[yF,y2,y3,y0,yM,y1,y6],y2::y3::yM::y1b::q32,y0n::y2::y3::yM::q32,[yN,y2,y3,y0,yM,y8,y6],y0O::y3::qO,yF::y0O::q0C,yF::y1h::q0C,yF::y2::q3h,y2::y2K::q1B,[y2,y3,y0p,y0,y0d,y1,y6],[y2,y3,y0p,y0,y0W,y1,y6],[y2,y3,y0,y0W,y0d,y1,y6],yh::y2L::qs,yh::y3c::q1B,yh::y2L::q1B,y4X::qe,y0C::q3F,y0C::q2f,[y2,y3,yc,y0,y4,y17,y5],y2::y3::y42::q1,[y9,y2,y3,y0,y17,y5],y2::q1q,y03::y2::y1Y::q1,y4Y::qe,y03::y2::y3::yc::q3x,ye::y03::y2::y3::q3x,y03::q0e,y9::y03::qc,[y9,y03,y2,y3,y0,y5],y2::y3::y0::y43::qj,yb::y2::q0l,yb::q3J,y2::y4Z::qL,[yb,y2,y3,y0,y4,y1,y2M],ye::yb::y2::y3::qK,yb::y2::q3o,y9::yo::yb::q8,y9::yb::y2::q0h,y0Z::q0E,yb::y2::q3p,yF::yb::y2::q0h,yb::y3::y0::y3L::qS,yb::y3M::qG,y4X::q2D,y0C::y03::qL,y0C::yb::y3::yc::qj,y0C::q0E,[yb,y3,y0,y4,y3Y,y8,y1],y2e::q0V,y2e::q0E,[yb,y3,yc,y0,y4,y17,y5],yb::y3::y42::q1,[y9,yb,y3,y0,y17,y5],yb::y3::y0::y9F::qS,y9G::yb::qG,yb::q1q,y03::yb::y1Y::q1,yb::y1Y::q1,y4Y::q2D,y0Z::y03::yb::q2,y03::yb::y3::yc::q3x,ye::y03::yb::y3::q3x,y03::yb::y3::qh]
def r_d_6_16:=[y9::y03::yb::qG,[y9,y03,yb,y3,y0,y5],y03::q0E,y03::yb::y3::qK,yb::y3::y09::qt,ye::yq::yb::y3::qj,yq::q0E,yb::y3::y0::y43::qj,yb::yc::q0l,yb::q0l,yb::y3::yc::qh,yb::q12,y9::yb::y3::yc::q5,yb::y3::yc::qt,yb::y3::yc::qK,yb::y4Z::qL,yb::y3::q1y,yb::q38,[yb,y3,y0,y4,y1,y2M],ye::yb::q1K,ye::yb::y3::qK,yB::yb::y3::qj,y9::yb::y3::qh,y9::yb::q1K,[yb,y3,y0,ya,y4,y8,y1],yb::y0::ya::y1T::qS,yb::q39,yB::yb::y3::ya::qS,yb::q3o,[yb,y3,y0,y4,y1,y56],[yb,y3,y0,y4,y1,y57],y1g::qL,yb::y0z::q1,y9::q0E,y9::y1g::qG,y9::y0g::qG,y9::yb::y0z::q5,y9::yb::q0h,[yb,y0,y4,y8,y1,y0i],yb::y3::yW::qt,[yb,y3,y0,yM,y4,y8,y1],yb::q3p,yF::q0E,yF::yb::q0h,y1e::yb::q2,y9::y1e::qc,y9::y1p::qc,y9::yo::yu::qG,y9::yo::y2::y0z::q5,y9H::yo::q1,y75::yo::qG,yo::y9I::q1,y9::yo::y1e::qG,ye::yq::yo::y3::qj,yo::yc::q0l,yo::q0l,yo::y3::yc::qh,yo::q12,y9::yo::y3::yc::q5,yo::y3::q1y,[ye,yo,y3,yr,y4,y1],ye::yo::q1K,yo::y3::yW::yr::qy,y2P::yo::y3::yr::qy]
def r_d_6_17:=[[yo,y3,yr,y0,ya,y1],y9::yo::q3V,yD::yo::q8,y1p::qL,yo::y0z::q1,y9::yo::y1p::qG,y9::y1p::qG,y9::y07::qG,y9::yo::y0z::q5,yH::ye::yq::y2::qj,[ye,yq,y2,y3,y4,y8,y5],[ye,yh,yq,y2,y3,y4,y5],y45::yq::q2a,y2::y78::q3E,y1R::y2::q0l,y2::y54::q3E,y1k::y2::q0l,y2::yW::q0l,y0e::y2::q0l,y2::yc::y0::yI::ya::qS,y2::yc::q2q,y9::y2::yc::y0::yI::qS,y2::yc::y0::yI::yR::qS,yy::y2::yc::y0::yI::qS,[y2,yc,y0,yI,y4,y8,y5],[yh,y2,yc,y0,yI,y4,y5],y79::y2::q0l,y2::y0::yI::ya::qS,y9::y2::y0::yI::qS,y2::y0::yI::yR::qS,yy::y2::y0::yI::qS,[y2,y0,yI,y4,y8,y5],[yh,y2,y0,yI,y4,y5],ye::y2::y3::q3U,y0e::y2::y3::yW::qy,[y2,y3,yW,yc,y0,ya,y5],y2::yW::y0::y6z::qj,y2::y3::yW::qh,y9::y2::y3::yW::q5,y0e::y2::q12,y0e::q3J,y0e::q0e,y9::y0e::qc,y0e::q2f,yD::q21,[y2,y3,yc,y0,ya,y8,y5],yh::y2::q12,yD::q3i,y2::y3::yc::qg,[y9,y2,y3,yc,y0,y8,y5],yh::y9::q3i,yN::q21,y2::y3::yc::qw,y2::y3::yc::q1c,yh::q3J,[y2,yc,y0,y4,y8,y0i,y5],[y2,y3,yc,y0,yM,y8,y5],[yF,y2,y3,yc,y0,y8,y5],[yh,y2,y3,yc,y0,y0d,y5],[yh,y2,y3,yc,y0,y0W,y5],yH::y1o::qX,yH::y2::q1y,yH::y2::y0::y0F::qS,[yH,ye,y2,y0,ya,y5]]
def r_d_6_18:=[y2::q2Z,y76::qc,[ye,y2,y3,yr,ya,y5],[ye,y2,y3,yr,yR,y1],[ye,y2,y3,yr,y4,y8],[ye,yD,y2,y3,y0,y5],y2::q30,y6A::qc,ye::y2::y3::q1c,y0e::y2::y3::yr::qy,[y2,y3,yW,yr,y0,yR,y1],[y2,y3,yr,y0,y4,y1,y2M],[y2P,y2,y3,yr,y0,yR,y1],y1z::q0e,y9::y1z::qc,[y2,y3,yr,y0,ya,y8,y1],y2::y3::yr::q0t,[y9,y2,y3,yr,y0,y8,y1],yN::y2::q3V,[y2,yr,y0,y4,y8,y1,y0i],[y2,y3,yr,y0,yM,y8,y1],[yF,y2,y3,yr,y0,y8,y1],yB::y9::q14,yB::yy::q14,yB::y2::y3::y4::q2z,yh::yB::q2a,y9::yD::qc,yD::q2f,yu::y3::qh,y2::y0z::qh,y2::y3::y0::ya::yj::qS,[y9,y2,y3,y0,ya,y8,y5],yh::y9::y2::q1K,y9::y2::y0::y1T::qS,yD::y2::y0::y1T::qS,yD::y2::y3::y00::qS,y2::y3::ya::y00::q2z,yh::y2::q39,yB::yD::q14,yB::y2::y3::ya::q2z,yh::yB::y2::y3::ya::qS,yD::y2::q3o,y9J::yD::qc,yD::y6c::qc,y2d::yD::qc,yD::y2::y3::y50::q5,yF::yD::qc,yD::y2::q0h,y2::y3::y0p::qh,y2::y3::y0::ya::y2t::qS,y0r::qL,yG::y3::ql,yh::yG::qL,y0a::qL,yu::y3::qI,yu::y3::ql,yh::yu::qL,y2::y0z::qI,y0g::q1T,y07::q1T,[y2,y3,y0,y4,yj,y8,y1],yu::yG::qG,y2::yG::q2y,yG::q2y]
def r_d_6_19:=[y9::yG::y3e::q5,y9::y0r::qG,y9::yG::q0D,yh::y9::yG::qG,yu::q0j,y9::y2::y1j::q5,y9::y0a::qc,yu::q2y,y9::yu::y1j::q5,y9::yV::yu::qG,y9::y0a::yu::qG,y9::y0a::qG,y9::yu::q0D,yh::y9::yu::qG,y2::y0z::qg,y9::y0g::q2y,y9::y07::q2y,y9::y2::q06,y0g::q0j,y0g::q2y,y2::y3::y0::yj::y77::qS,y9K::q0j,y07::q0j,y07::q2y,y2::y3::y40::qg,y1L::q0j,y2::y3::y0::yM::yj::qS,y2::q06,y9::y1N::qc,y9::y2::y3::y0p::q5,yN::y0Y::qL,yN::y2::y1Z::q1,yN::y0Y::y3::qI,y0Y::y3::qI,yN::y2::y1Z::qI,y2::y1Z::qI,y9L::yN::qc,yN::y1M::qG,yN::y0Y::qc,yN::y0Y::qG,yN::y2::y1Z::q5,y3J::yN::qc,yN::y2::y3::y3R::q5,y2::y0::yw::y4::y22::qS,yX::y2::y3::yw::qj,yX::q2a,y2::y2p::y3::qw,y20::q0k,yy::y2::y9M::q5,yy::y37::qc,yy::y2::y0::yw::y22::qS,yy::y2::y0::y22::qS,yX::yy::q1d,yX::yy::q14,y6d::q0k,y2::y3::y0::yw::y41::qS,y9N::q0k,y2a::q0k,y2::y0::yw::y22::qS,y2::y3::y9O::qw,y2::y3::yw::y36::qS,yX::q0k,yX::q1d,yF::y0Z::qc]
def r_d_6_20:=[y9P::y2::ql,[y2,yW,y0,y4,y1,y0i,y5],y2::y2s::ql,[y2,y0,yM,y1,y0i,y5],[yF,y2,y0,y1,y0i,y5],y2::y3::yW::y0::yM::qS,yF::y2::y3::yW::q5,y0n::y2::y3::y4::q2z,yF::y2::y3::y0::yM::qS,y2::y3::yM::y1b::q2z,y0n::y2::y3::yM::q2z,[yN,y2,y3,y0,yM,y8,y5],yD::y2::q3p,y0O::y3::ql,y1h::y3::ql,yF::y0O::q0D,yF::y1h::q0D,yF::y2::q3j,yF::y2::q06,y2::y3::y0p::qt,y2::y2K::y3::q0I,y2::y3::y0p::q0I,y2::y3::y0p::y0::y0W::qS,y2::y0p::y0::y9Q::qj,y2::y3::y0::y0W::y0d::qS,yh::y3c::qL,yh::y2L::qL,yh::y3c::y3::q0I,yh::y2L::y3::q0I,[ye,yU,y2,y3,yc,ya],yB::y9::yU::q1b,yq::y2::y3::y7a::qk,y9R::y3::q1m,y0D::y2::q3I,y0D::y2::y0L::q2B,[y2,y3,y0X,yc,ya,y6],y7b::qV,[y2,y3,y7c,yc,y0,ya,y6],[y2,y3,yc,y2Q,ya,y6],y0m::qV,[y2,y3,y0v,yc,y0,ya,y6],y9::y19::y3::yc::qx,[y2,y3,y0,y08,y1,y7d],[ye,y2,y3,y0,y3V,y6],y7e::qM,y19::qM,[ye,y2,y3,y25,ya,y6],[yB,yG,y3,y1,y6],[yB,y9,y2,y3,y1,y6,yS],yT::yB::y9::q0A,yB::y0m::q01,yB::y2::y3::y0v::qk,y9::y0m::q02,[y9,y2,y3,y0v,y0,ya,y6],y0m::q0x,[y2,y3,y0v,ya,y00,y1,y6],yB::y0m::q17,yB::y7f::q0A,[yB,y2,y3,y0v,ya,y1,y6],y0m::yG::qs,yG::y3::y0v::q0,[y9,y9S,yG,y3,y1,y6],y9::y9T::q4,y9::y0m::q2d]
def r_d_6_21:=[y9::yG::q3Z,y9::yV::y3::y1j::qx,y9::yu::y3::y2N::qx,y9::y7g::q4,y9::y0m::q2x,y9::yu::q3Z,y9::y19::y7g::q4]
def r_d_6:=((((r_d_6_0++r_d_6_1)++(r_d_6_2++(r_d_6_3++r_d_6_4)))++((r_d_6_5++(r_d_6_6++r_d_6_7))++(r_d_6_8++(r_d_6_9++r_d_6_10))))++(((r_d_6_11++r_d_6_12)++(r_d_6_13++(r_d_6_14++r_d_6_15)))++((r_d_6_16++(r_d_6_17++r_d_6_18))++(r_d_6_19++(r_d_6_20++r_d_6_21)))))
def r_x_6:=t16 r_d_6
def r_d_7_0:=[yV::q0G,yA::q0s,y06::yA::qs,y9::yA::q0X,y2g::q0G,yJ::q0s,y06::yJ::qs,y9::yJ::q0X,yg::yz::yi::q0,yz::q0s,yz::y3::y1f::q0,yz::q1C,y06::yz::qs,yz::y3::yi::q1m,yz::y3::yi::qd,y9::yz::q0X,yp::q0s,y06::yp::qs,y9::yp::q0X,yg::y2::y2u::q0,yg::y2::yi::yc::qk,y9::yg::y2::yi::qx,y06::y2::qU,y9::y2::yi::q3y,yo::q0s,y2::y1f::q1,y2::y2u::q0s,y2::q1r,y06::q3X,y06::qX,y2::yi::q3E,ye::q3X,y2::yi::yr::q1,y2::yi::qh,[y2,yi,y0,y4,y1,yZ,y5],y9::q3X,y9::y2::q0v,y2::yi::qI,yy::q3X,yy::y2::q0v,y2::yi::ql,yh::q3X,y2::y3::y7h::q0,y6B::q6,y9::y2::y3::y1f::qx,y9U::q6,y2::y3::y2u::q1m,y2::y3::y2u::qd,y9::y2::y3::y2u::qx,y9::y2::q1z,[y2,y3,yi,y0,y2J,y1,y6],y06::y2::y3::y1x::q0,y2::y3::y1x::q0,[y06,y2,y3,y0,y2J,y1,y6],[y06,y2,y3,y0,y6C,y1,y6],y06::qD,y06::qz,y06::y9::qm,y9::y3g::qm,y2::y3::y7h::q1m,y3f::qD,y3f::q6,y9::y2::y3::yi::yc::qx,y2::y3::y9V::q0]
def r_d_7_1:=[[y2,y3,yi,y0,y08,y1,y6],y2::y3::y9W::q0,y2::y3::y1y::q0,y9::yG::q0X,y9::yu::q0X,y9::y2::y3::y3e::qx,y9::y2::q3W,y2::y3::y9X::q0,y2R::y2::q0X,y2::y3::y9Y::q0,[y9,y2,y3,y0,y1,y7i,y6],y9::y2::y3::y7j::qx,y9::y0H::yp::q4,y2::y2w::q1,y2::y3::y9Z::q0,y6D::q6,y9::y2::y3::y2w::qx,[y9,y2,y3,y0,y1,y4B,y6],y9::y7k::qm,y9::yp::yK::q4,yf::yK::q1D,yK::qQ,yK::y2::q03,y9::yK::qo,yK::q0o,yk::yK::qo,yf::yK::qz,y9::yf::yK::qm,yK::q0e,y9::yK::qc,yK::q1w,yy::yK::qc,yK::q0n,yh::yK::qe,y2::y3::y0::y0s::qf,yf::q0w,y2::y3::y0::y0s::qC,y2::q33,[yU,y2,y3,y0,y0s,y1],[y2,y3,y0,ya0,y1,y6],[y2,y3,y0,y0s,y1,y6,yS],yT::q0w,y0Q::qm,y2::y0o::q36,yf::q2r,y2::y0o::y3::q3y,y2::y0o::qG,yU::y2::y0o::q8,y2::y0o::q05,yT::q2r,[yp,y3,y0,y4,y1,y1J,y6],y6E::q6,[y2,y3,y0,y4,y1,y1J,y5],yU::q3t,y2::y3::y6F::q0,y2::y23::q1U,yf::y2::y23::qs,y2::y23::y3::qU,y2::y23::qL,yU::y2::y23::q2,y2::y23::y3::y0::q0Z,yT::y2::y23::qs,yL::yz::q1U,yf::yL::yz::qs]
def r_d_7_2:=[yL::yz::qL,y9::yL::yp::q4,y2::y6H::q1U,yL::y0w::q1U,yf::yL::q1D,yL::y2::q0m,yL::qQ,y9::yL::qo,yk::yL::qo,y9::yf::yL::qm,y9::yL::q0T,yL::q18,yh::yL::q6,y2::y3S::qL,yL::q2D,y9::yL::qc,yy::yL::qc,yL::q0n,yh::yL::qe,y9::yU::yL::qv,[y2,y3,y0,ya1,y1,y6],y1O::qm,y9::yL::y2::q05,yT::y9::yL::qm,y0m::yL::q6,yL::q0K,[y2,y3,y0,y4,y3h,y7,y6],[yf,y2,y3,y0,y4,y3h,y6],[y2,y3,y0,y4,y1,y3h,y5],yV::qH,yV::y2::y3::y2N::q0,y6I::yV::q6,y9::yV::qm,yV::qF,[yV,y2,y3,y0,y4,y7,y6],yf::yV::q6,yf::yV::y2::q25,yV::qe,y9::yA::qP,y1A::qF,y1A::q6,yf::yA::q1D,yA::qQ,y9::yA::qo,yk::yA::qo,y2::ya2::qs,y9::yf::yA::qm,y1w::qe,y9::yA::qc,yy::yA::qc,yA::q0n,yh::yA::qe,yA::q2d,yf::y2::y0::y4::y0k::qf,y2::y0::y4::y0k::qB,y2::y0::y4::y0k::q3,y2::y3::y0::y4::y3i::qf,y2::y3::y0::y4::y6J::qf,yf::q2E,y2::y3::y0::y4::y0k::q32,yh::q0g,yb::q1E,y2::y3::y0::y4::y3i::qS,y7l::qe]
def r_d_7_3:=[y2::y3::y0::y4::y3T::qS,y2::y3::y0::y4::y0k::q2z,yh::y2::q1E,[yB,y2,y3,y0k,y1,y6],[y2,y3,y0,y4,y6K,y1,y6],y2::y3::ya3::q0,y0m::q0g,[y2,y3,y0v,y0,y4,y0k,y1,y6],y2::y7m::q1,yd::yf::q1D,yd::qQ,yd::q0n,yh::yd::qe,[y2,y3,y0,y4,y1,y7n,y5],y2g::qH,y2::y2g::q1U,yf::y2::y2g::qs,y2::y2g::qL,y9::yJ::qP,yJ::y3::y0G::q0,yl::yJ::q1U,yl::yf::yJ::qs,yl::yJ::qL,y2::y6L::q1U,y2O::yJ::q1U,yf::yJ::q1D,yJ::y2::q0m,yJ::qQ,y9::yJ::qo,yk::yJ::qo,yf::yJ::y3o::qs,y9::yf::yJ::qm,yJ::q18,yh::yJ::q6,y2::y39::qL,yJ::q2D,y9::yJ::qc,yy::yJ::qc,yJ::q0n,yh::yJ::qe,y0m::yJ::q6,yJ::q0K,yg::y2::y18::q0,yf::y2::y18::q0,y2::y18::q1,y2::y3::y53::q0,y6M::q6,y2::y3::y18::q1m,y2::y3::y18::qd,y9::y2::y3::y18::qx,y1B::qF,yf::y1B::q6,y1B::qe,y1B::qR,y9::yp::qm,y24::qH,y24::qs,y3j::yz::qs,yz::q1V,yz::q3a,yz::y3::y46::q0,[yz,y3,y0,ya,y1,yE,y6],y9::yz::qP,[yz,y3,y0,y0U,y1,yE,y6]]
def r_d_7_4:=[y0V::yz::qP,y0x::yz::q0Q,y0D::yz::q6,yH::yz::q6,yg::yf::yz::y2::q0,yg::yz::qX,yg::yz::qR,yf::yz::q1D,yz::qQ,yz::q04,yz::y2::q03,y9::yz::qo,yz::q0o,yk::yz::qo,yz::y3n::qs,yz::q2s,yf::yz::qz,y9::yf::yz::qm,y0P::qe,yo::yz::qL,yz::q0p,ye::yz::qe,yz::q1e,yz::q0e,y9::yz::qc,yz::q1w,yy::yz::qc,yz::q0n,yh::yz::qe,yz::q1F,yz::q3b,yz::q2t,ye::yz::qR,yz::q1G,y9::yp::qP,y3j::q1D,[y2,y0,y4,y1,yE,y7,y5],[y9,y2,y3,y0,yE,y7,y6],y2::y3::y0::y0U::qf,y0V::qo,yk::y2::qP,y0x::y2::y3::q1g,y9::yf::q3K,yf::y2::q1s,y0V::yf::qm,y0x::yf::qb,y9::y3j::qm,y2::y3::y0::y0U::qC,y0V::q0T,yy::y2::qP,[y2,y3,y0,y4,y1,y16,y6],yb::q1V,y9::y2::q1Z,y2::y3::y0::y0U::qS,y0V::qc,yy::y2::q1Z,[y2,y3,y0,y4,y1,y16,y5],y2::q2A,y2::y6O::q2,y9::yU::y2::q2I,yU::q2m,y0V::yU::qv,[ye,y2,y3,yc,y4,yE,y6],[y9,y2,y3,yc,y0,y1,yE,y6]]
def r_d_7_5:=[[y9,y2,y3,yc,y0,yE,y6],y0x::q1a,[y2,y3,y0,y08,y1,yE,y6],ye::y2::y3::y46::qk,ye::y9::q3K,y0x::ye::qb,[ye,y1o,y3,y0,y4,yE,y6],[ye,y2,y3,y0,y08,yE,y6],y9::y2::y3::y46::qx,y9::y2::qP,ya4::qm,y0x::q1O,y0x::qZ,y0x::y9::qb,y9::yG::qP,y9::yu::qP,y9::q2F,y9::y2::q0Y,q2F,y2::q0Y,[y9,y2,y3,y0,yE,y6,yS],yT::y9::q3K,[y9,y2,y3,y0,y1,y3k,yE],y0x::y9::y2::q2I,y0x::y9::qv,[y2,y3,y0,y0U,y1,y3k],y0x::q2m,[y2,y3,y0,y0U,y1,y6,yS],yT::y2::q1s,[y0V,y2,y3,y0,y1,y3k],y0x::y0V::qv,y0V::y2::q05,yT::y0V::qm,y2R::y2::qP,[y2,y0,y4,y1,yE,y1C],y2::y3::y4R::qy,yp::y3::y0G::q0,yg::y2::y0G::q0,y2::y0G::q7,y2::y0G::q1,y2::y6P::qs,y6Q::q6,y2::y3::y0G::q1m,y2::y3::y0G::qd,y9::y2::y3::y0G::qx,yp::y3::y14::q0,yg::y2::y3::y14::qk,y2::y3::y14::q7,yf::y2::y3::y14::q0,y2::y3::y14::q1,ye::y2::y3::y14::qk,y2::y3::y0::y1X::qf,yf::q3L,y2::y3::y0::y1X::qS,y2::y3::y0::y3l::qf,yf::q3M,y2::y3::y0::y3l::qS,yl::yp::qL,yl::yp::y3::q1m,yl::yp::q22,yl::ye::yp::q25,yl::yp::y3::qd,yl::y9::yp::q4,yl::yg::qX]
def r_d_7_6:=[yl::yY::qs,yl::qQ,yl::q04,[y2,y3,y0,y4,y1,y52,y5],yl::yo::qL,yl::q0p,yl::q1e,yl::q0e,yl::y9::qc,yl::q1w,yl::yy::qc,yl::y1K::qs,yf::y2::y1P::q0,y2::y1P::qU,y2::y1P::q1,y9::y2::y3::y1P::qx,y3m::qR,y9::y3m::qm,yf::yp::q1D,yp::y2::q0m,yp::qQ,y9::yp::qo,y9::yp::y2::q2e,yk::yp::qo,yk::yp::qm,y9::yf::yp::qm,y9::yf::q20,y2::y21::qs,y9::yp::q0T,yy::yp::qm,yp::q18,yh::yp::q6,y2::y21::qL,yp::q2D,y9::yp::qc,yy::yp::qc,yp::q0n,yh::yp::qe,y9::yU::yp::qv,y1k::yp::y3::q1m,ye::yp::qR,[ye,yp,y2,y3,yc,y4,y6],y9::yp::q0c,y9::yp::q1L,y1k::yp::q22,ye::yp::y2::qM,yp::y2::qM,ye::y9::yp::qm,ye::y9::q20,y1G::ye::yp::q25,[ye,yp,y2,y3,y0,y08,y6],y9::yp::yV::qm,y9::yp::q2d,y9::yp::q2x,y9::yp::y2::y3::y0z::qx,y9::yp::y2::q05,[y9,yp,y2,y3,y0,y6,yS],yT::y9::yp::qm,yT::y9::q20,y0m::yp::q6,y2R::yp::qm,yp::q0K,[y9,y2,y3,yc,y0,y1,y6,y2h],y2::y6R::qs]
def r_d_7_7:=[y6S::q6,y2::y1q::q1,y9::y2::y1q::q4,y0D::yg::qX,y0D::ya5::q6,y0D::y2::q0F,y0D::q3c,y0D::qz,y9::y0D::qm,y3a::qs,[yf,y2,y0,y4,y1,y1D,y6],[y2,y0,y4,y1,y1D,y6,y5],y2::y0::q35,[y2,y3,yc,y4,y1,y1D,y6],[y9,y2,y3,y0,y1,y1D,y6],yH::yg::qX,yH::y6T::q6,yH::y2::y0X::q0,yH::q1Y,[yH,y2,y3,y0,y44,y1,y6],[yH,y2,y3,y0,y6U,y1,y6],yH::yf::y2::q0,yH::y2::qU,yH::qX,yH::yq::q01,yH::qR,yH::qz,yH::y9::qm,y9::y2::y3::y7o::qx,yg::yf::y3o::y2::q0,yg::yf::y2::y0L::qk,yq::yg::yf::y2::qk,yg::yf::y2::yc::qk,yg::yf::y2::qd,y9::yg::yf::y2::qx,yg::yo::q0,yq::yg::y2::y4::qC,yg::y2::yc::y4::qC,yg::y2::q2g,y9::yg::y2::q3y,yg::y2::qO,yg::yb::qX,yg::yb::q1,yg::yo::q1,yq::yg::y2::qj,yg::q15,yg::y2::yr::qj,yg::y2::qh,y9::yg::q0N,yg::y2::qI,yy::yg::q0N,yg::y2::ql,yh::yg::qX,yq::yg::y2::y3::q0Z,yT::yq::yg::q01,yg::y1R::qR,y1k::yg::qR,yg::y2::yc::yI::qk,[yg,y2,y3,yc,ya,y1,y6],yg::y2::q2B,y9::yg::q3G,y7p::q6,yg::y0m::y2::q0,yg::y2::y3::y25::qk]
def r_d_7_8:=[y6W::q6,y3W::qF,y0w::q1C,yf::y0w::q1D,y0w::qQ,y0w::q04,yH::y0w::q6,y0w::y2::q03,y9::y0w::qo,y0w::q0o,yk::y0w::qo,[y2,y0,y4,y1,y7,y0K,y5],yk::y2::q1z,y6X::qo,y4T::y2::y3::q1g,y2::y3::y6Y::q7,y2::y3::y0::y6Z::qf,y2O::qQ,y2O::q04,yf::yY::q1D,yY::y2::q0m,yY::qQ,y9::yY::qo,yk::yY::qo,yk::yY::qm,yY::y2::q1N,y1m::yY::q6,yY::qX,y9::yY::qm,yf::y2::y09::q7,yq::yf::q1D,yf::y2::yc::q7,yf::y2::ym::q7,yf::y2::ym::q0,yf::y2::y0::ya::y4::qf,yf::y2::y0::ya::qf,y9::yf::q1D,y9::yf::y2::q0J,yf::y2::y0::yx::y4::qf,yf::y2::q3l,yk::yf::q1D,yk::yf::y2::q0J,y2::y09::q0m,yq::y2::q0m,y2::yc::q0m,y2::ym::q0m,y2::ym::qU,y2::y0::ya::y4::qB,y2::y0::ya::qB,y9::y2::q0m,y9::y2::y0::qB,y2::y0::yx::y4::qB,y2::y0::yx::qB,yk::y2::q0m,yk::y2::y0::qB,y2::y0::y4::y8::qf,y2::qE,yb::qQ,q34,yo::qQ,yo::q9,y2::y09::q9,yq::qQ,y2::yc::q9]
def r_d_7_9:=[ye::qQ,y2::ym::q9,q0M,yH::qQ,y2::yr::q9,y2::y0::ya::q1R,y2::qW,[y2,y0,y4,y1,y7,yZ,y5],y05::qQ,y9::qQ,y9::qi,y2::y0::yx::q1R,q31,[y2,y0,y4,y1,y7,y7q,y5],yk::qQ,yk::qi,y2::y0::yR::q1R,q3Y,yy::qQ,yy::qi,y2::y0::y4::y8::q3,q1A,yh::qQ,yh::q1j,[y2,y0,y4,y1,y0i,y7,y5],ye::yq::q23,yH::yq::q23,y2::y3::yc::y0::ya::qf,y2::y3::yc::q3k,y9::y2::y3::yc::q0J,y2::y3::yc::q3l,yk::y2::y3::yc::q0J,y2::y0X::q7,y2::y3::y0::y08::qf,y2::y3::y0::y0F::qf,ye::q1Y,ye::y2::y3::q3k,y2::y3::ym::y0::ya::qf,y9::y2::y3::ym::q0J,y2::y3::ym::q3l,[y2,y3,ym,y0,yx,y1,y6],yk::y2::y3::ym::q0J,yk::q3H,[y2,y3,ym,y0,y4,y1,y6,y1l],y1m::q04,y71::q04,y72::q04,[y2,y3,ym,y0,y4,y1,y6,ya6],ya7::q04,y2::y3::ym::qd,y9::q3H,y2::y3::ym::y0::q0Z,yT::q04,y2::y3::y0::y44::qf,yH::q1S,yH::yk::qm,yB::q23,y9::y2::q03,y9::y2::y3::q3k,yk::y2::q03,y2::y3::ya::y00::qf,yB::y2::y3::ya::qf,y04::y2::q03,y04::qz]
def r_d_7_10:=[y3B::q1D,yG::q1U,yu::q1U,y9::q0o,y9::y2::yG::q36,y9::yG::q36,y9::yu::qo,y9::yu::q36,y9::y2::y3::y0::y3Z::qf,y01::q23,yk::q0o,[y2,y3,y0,yx,y4,y1,y6,y1l],y1m::y2::y3::y0::yx::qk,y2::y3::yx::y1i::qf,y01::y2::y3::yx::qf,[y2,y3,y0,yx,y1,y6,y1l],y1m::q1S,y0u::q1U,y02::q1U,yk::y2::q1N,y1m::yk::q6,yk::y2::y0u::q36,yk::y0u::q36,yk::y02::qo,yk::y02::q36,yk::y2::q37,y1m::yk::qm,yk::y2::q05,yT::yk::qm,y3p::q1U,y19::q1U,y0m::q1D,y2::y3::y25::q7,y2::y3::y0::y58::qf,y2R::qo,y74::q1U,y2::y3::y55::q7,y70::qo,yf::y2::y3::ya8::q0,y7r::q2s,ya9::yf::qb,y9::y2::y3n::q4,y3g::y3o::qs,y0D::y3o::q6,yf::yaa::q6,yf::y2::q0F,yq::yf::q3c,yab::q2s,yq::q3c,y2::y0L::y3::yc::qk,y2::y0L::y3::qd,y9::y2::y0L::q4,yf::yac::qs,yf::yad::qs,yf::y2::y0z::q0,yf::yae::qs,yf::y2::y0v::q0,yf::y2::y3::y7s::q0,yf::y2::y3::y7s::qk,[yf,y2,y3,y0,yaf,y1,y6],ye::yq::yf::q01,yf::y2::yc::q0F,yf::q1f,yf::qV]
def r_d_7_11:=[y9::yf::q0c,yf::y2::qM,yf::q0f,ye::yf::q02,yB::yf::q01,y9::yf::qz,y9::yf::q02,[yf,y2,y0,ya,y1T,y1,y6],yf::q0x,yB::yf::q17,yf::yG::qs,yf::yu::qs,y9::yf::y2::q2d,y9::yf::q2d,y9::yf::yu::qm,y9::yf::q2x,y9::yf::y2::y0z::qx,yf::y3p::qs,yf::y19::qs,yf::q3d,yf::q3N,y2R::yf::qm,[y2,y3,y0,y4,y1,y47,y6],y1e::q6,y9::yo::qm,[yo,y3,y0,y4,y1,y47,y6],yo::y1e::qs,yo::y3::q1m,ye::yo::qs,yo::y3::qd,yo::q0q,y9::yo::qs,y9::yo::q4,y2::y3::y09::qO,yh::q10,ye::yq::y2::y3::y4::qC,yq::q18,yh::yq::q6,y2::yc::y0::yI::y4::qC,y2::y0::yI::y4::qC,y2::y3::yW::q1m,y2::y3::yW::q0,y0e::qD,y0e::q6,y2::y3::yc::q2g,[y2,y3,yc,y0,ya,y6,y5],y9::y2::y3::yc::q3y,y2::y3::yc::qO,y2::y3::yc::q1l,yh::qD,yh::y2::q22,y2::y3::y0::y08::qC,y2::y3::y0::y0F::qC,y2P::q6,[y2,y3,y0,y4,y1,y2M,y6],ye::y2::y3::yr::qk,[ye,y2,y3,y0,ya,y6,y5],ye::y2::y3::q1l,ye::yh::y2::q25,y2::y3::yW::yr::q0,[y2,y3,y0,y4,y1,y7t,y6],y2P::y2::y3::yr::q0,y1z::q6,y2::y3::yr::qd]
def r_d_7_12:=[y9::y2::y3::yr::qx,yB::y2::y3::y4::qC,yD::q6,y9::y2::y3::q2g,[y9,y2,y3,y0,ya,y6,y5],y2::y3::y0::ya::y4::q32,yh::q0H,y2::y0::ya::y1T::qC,y2::y3::ya::y00::qC,yB::y2::y3::ya::qC,yD::qz,yD::qm,y2::y3::y0::ya::q32,yh::qz,[y2,y3,y0,y4,y1,y56,y6],[y2,y3,y0,y4,y1,y57,y6],yG::y3::qU,y2::y0z::qU,y2::y3::y0::y4::q2b,y9::q18,yh::y9::q6,y9::yG::y3::q3y,y9::yu::y3::q3y,y9::y2::y0z::q3y,y9::y2::qN,y2::qN,y9::y2::q0C,yh::y9::qm,q1M,y0Z::q18,y2::y3::yW::qO,y45::q6,y2::y3::y0::yM::y4::q32,y2::y3::y0::yM::q32,yF::q18,yF::y2::q0C,yh::y2::y2K::qs,yh::y2::y3::y0p::q0,y2::y3::y0p::q0,[yh,y2,y3,y0,y4,y0d,y1,y6],yh::y2::q1B,yh::y2::y3::y0::y0W::qk,[yh,y2,y3,y0,y0W,y1,y6],y0C::qe,y2::q0V,y03::qe,yb::q0p,ye::yb::qe,yb::q0e,y9::yb::qc,yb::q2f,y0C::q2D,yb::y3::y0::y4::y3Y::qS,y2e::q2D,yb::q0V,y03::q2D,yb::y3::y09::q1,yq::q2D,yb::y3::q3E,ye::q2D,yb::q3O,yb::y3::qh,yb::q1W,y05::q2D]
def r_d_7_13:=[y9::q2D,y9::yb::qG,q0E,[y2,y3,y0,y4,y1,y47,y5],y1e::qe,y9::yo::qc,[yo,y3,y0,y4,y1,y47,y5],yo::y1e::qL,yq::yo::qL,yo::y3::q3E,ye::yo::qL,yo::y3::yr::qy,yo::y3::qh,yo::q1W,y9::yo::qL,y9::yo::qG,y2::y3::y09::ql,yh::y2::y3::y09::q1,ye::yq::q2a,yq::q0n,yh::yq::qe,y1R::q0p,y1k::q0p,y2::yc::q0l,y2::q0l,ye::q3F,y2::y3::yW::q3E,y2::y3::yW::q1,y0e::q0p,y0e::qe,y2::y3::yc::qh,y2::q12,y9::q21,y2::y3::yc::qI,yy::q21,y2::y3::yc::ql,y2::y3::yc::q0O,yh::q0p,yh::y2::y3::yc::q3x,ye::y1o::qe,yH::ye::qX,ye::y2::y3::q1y,y2::y3::q1y,ye::y2::q38,y2::q38,y2P::qe,[y2,y3,y0,y4,y1,y2M,y5],ye::y2::y3::yr::qj,ye::q0e,ye::y2::q1K,ye::y9::qc,ye::q1w,ye::yy::qc,ye::y2::y3::q0O,ye::yh::y2::y3::q3x,y6V::q1e,y2::y3::yW::yr::q1,[y2,y3,y0,y4,y1,y7t,y5],y2P::q1e,y1z::qe,y2::y3::yr::qh,y9::y2::y3::yr::q5,[y2,y3,yr,y0,yR,y1],y2::y3::yr::qt]
def r_d_7_14:=[yB::q2a,yD::qe,[y2,y3,y0,ya,y1,yZ,y5],y9::q0e,y9::y2::q1K,yy::q0e,y2::y3::y0::ya::y4::q2z,yh::y2::q3O,y2::y0::ya::y1T::qS,y2::q39,yB::y2::y3::ya::qS,y2::y3::y0::yM::qS,yD::q0e,yD::qc,y2::y3::y0::ya::q2z,yh::q0e,[y2,y3,y0,yR,y1,yZ,y5],[y2,y3,y0,y4,y1,y56,y5],[y2,y3,y0,y4,y1,y57,y5],y05::yy::qc,yG::qL,yu::qL,y2::y0z::q1,y2::q1T,y9::q1w,y9::q0n,yh::y9::qe,y9::y2::yG::qG,y9::yG::qG,y9::yu::qc,y9::yu::qG,y9::y2::y0z::q5,yF::qc,y9::q0j,q0j,y9::y2::q0D,yh::y9::qc,[y2,y3,y0,y4,y1,y7u,y5],yN::qe,[y2,y3,y0,yR,y1,y7u,y5],yN::q1w,yN::qc,[y2,y3,y0,y4,y1,y7v,y5],y2::y3::y0::yw::qj,yy::y2::y2p::qG,yy::y20::qc,[yy,y2,y3,y0,y1,y7v,y5],yy::q0k,q0k,y73::q0n,y0Z::q0n,[y2,y0,y4,y8,y1,y0i,y5],y2::y3::yW::ql,y45::qe,y2::y3::y0::yM::y4::q2z,y2::y3::y0::yM::q2z,yF::q0n,yF::y2::q0D,yh::q2f,yh::y2::y2K::qL,yh::y4W::qe,yh::y2::y3::y0p::q1,y2::y3::y0p::q1,yh::y2::y3::y0::y4::y0d::qS]
def r_d_7_15:=[yh::y2::y3::q0I,y2::y3::q0I,yh::y2::y3::y0::y0W::qj,yh::y2::y3::y0::y0W::qS,y2::y3::y0::y0W::qS,ye::yq::yU::q0r,[ye,yU,y2,y3,yc,y4,y1],[yU,y2,y3,yc,y0,ya,y1],[yU,y2,y3,yc,y0,ya],[y9,yU,y2,y3,yc,y0,y1],ye::yU::q2M,yU::q2M,ye::q3P,q3P,ye::yU::q1O,[ye,yU,y2,y3,y0,ya],ye::y9::yU::qv,yB::yU::q0r,[yU,y2,y3,y0,ya,y1,yZ],y9::yU::q1O,[y9,yU,y2,y3,y0,ya],[yU,y2,y3,ya,y00,y1],[yB,yU,y2,y3,ya,y1],yU::yG::q2,y9::yU::yG::q8,y9::yU::yu::q8,y0m::q10,y2::y3::y0v::y09::q0,ye::yq::y2::y3::y0X::qk,yq::y2::y3::y0X::qk,yH::ye::yq::q01,[ye,yq,y2,y3,y4,y1,y6,y3q],y3r::ye::yq::q01,ye::yq::y2::y3::q0Z,yT::ye::yq::q01,yq::y0m::q6,yq::q0K,yq::y2::y3::y2Q::qk,y2::y3::y78::q1m,y1R::q1F,y1R::q3b,y1R::q2t,y0D::y1R::q6,ye::y1R::qR,ye::y2::y3::yc::y1Q::qk,[y9,y2,y3,yc,y0,y1Q,y1,y6],[y9,y2,y3,y0,y1Q,y1,y6],y2::y3::y54::q1m,y1k::y48::y3::q1m,y1k::q2t,y1k::y0D::q6,ye::y1k::qR,ye::y48::qR,y9::y48::q0c,y0D::y2::yc::q0F,[y2,y3,yc,y0,yI,ya,y1,y6],y2::y3::q3I,[y9,y2,y3,yc,y0,yI,y1,y6],y79::q2t,[y2,y3,y0,yI,ya,y1,y6],[y9,y2,y3,y0,yI,y1,y6],y0D::y2::y0L::y3::yc::qk,y0D::q1f,y0D::qV]
def r_d_7_16:=[y9::y0D::q0c,ye::y2::y1K::y3::yc::qk,ye::y1o::qR,y2::y3::y0X::yc::qk,[ye,y2,y3,yc,y08,y1,y6],[ye,y2,y3,yc,y0F,y1,y6],[ye,y2,y3,yc,ya,y1,y6],ye::y2::q2B,ye::y9::q3G,y7b::qD,[y2,y3,yc,y0,ya,y1,y6,y49],[y2,y3,yc,y0,ya,y6,y49],[y9,y2,y3,yc,y0,y1,y6,y49],y2::y3::y7c::q1m,y2::y3::yc::y2Q::qk,y4a::q1f,y4a::qV,y4a::y9::q0c,[y2,y3,yc,y0,ya,y1,y6,yS],[y2,y3,yc,y0,ya,y6,yS],yT::q1f,yT::qV,[y9,y2,y3,yc,y0,y1,y6,yS],yT::y9::q0c,y19::y3::q1m,y0m::qD,y2::y3::y0v::q1m,y1G::y1K::qs,ye::y2::y1K::qM,y2::y1K::qM,ye::y9::y2::y1K::q4,y9::y2::y1K::q4,[ye,y2,y3,y0,y4,y1,y7d],y7w::y2::qM,y1o::q1G,yH::y1o::q6,[y2,y3,y0X,y0,y08,y1,y6],[y2,y3,y0X,y0,y0F,y1,y6],[ye,y2,y3,y0X,y0,ya,y6],y2::y3::y0X::qd,y9::y2::y3::y0X::qx,yH::y2::qM,yH::q0f,yH::ye::q02,[y2,y3,y0,y08,y1,y6,y3q],y3r::y2::qM,[y2,y3,y0,y08,y1,y6,yS],yT::y2::qM,[y2,y3,y0,y0F,y1,y6,y3q],y3r::q0f,[y2,y3,y0,y0F,y1,y6,yS],yT::q0f,[ye,y2,y3,y0,ya,y6,y3q],ye::y7e::qs,ye::y2::y3::y25::qk,y3r::ye::q02,[ye,y2,y3,y0,ya,y6,yS],yT::ye::q02,ye::y19::qs,yag::q6,yah::q6,y2::y3::y7x::qd,yai::q6,[y2,y3,y0,ya,y1,y7y,y6]]
def r_d_7_17:=[[y2,y3,y0,y4,y1,yaj,y6],[y2,y3,y0,ya,y7z,y1,y6],[y9,y2,y3,y0,y4b,y1,y6],yB::y9::q0A,yB::y2::y3::q0Z,yT::yB::q01,y3B::qz,yG::y3::qd,yu::y3::qd,y2::y3::y0z::qd,y9::q2P,[y9,y2,y3,y0,ya,y6,yS],yT::y9::qz,yT::y9::q02,y3p::y3::qd,y0m::q0H,y2::y3::y0v::y0::ya::qk,[yB,y2,y3,y4b,y1,y6],y4n::q2C,[y2,y3,ya,y00,y1,y6,yS],yT::q0x,[yB,y2,y3,ya,y1,y6,yS],yT::yB::q17,yak::y3::qd,y19::y3::qd,y0m::qz,y2::y3::y25::qd,y7f::qz,y2::y3::y0v::qd,y2::y3::y2Q::qd,y19::q0q,yG::y3::y0::q0Z,yT::yG::qs,y9::y19::qs,y9::y0m::q6,y9::q0K,yu::q2d,y9::yG::y3::y3e::qx,y9::yal::q2d,y9::yG::q05,yT::y9::q2d,y9::y2::y3::y1j::qx,y9::yu::y3::y1j::qx,y9::yV::q2x,y9::yu::q05,yT::y9::q2x,[y9,y2,y3,y0,yam,y1,y6],y9::y19::qm,y9::y19::q4,y9::y0m::qm,y9::y2::y3::y25::qx,y9::y2::y7A::q4,y9::y2::q3Z,y9::y2::y3::y2Q::qx,[y2,y3,y0,y4,y1,yan,y6],y2::y3::yao::q0,y2::y3::y0::yap::qk,y7p::q3d,y2::y3::y0::y7a::qk]
def r_d_7:=((((r_d_7_0++r_d_7_1)++(r_d_7_2++r_d_7_3))++((r_d_7_4++r_d_7_5)++(r_d_7_6++(r_d_7_7++r_d_7_8))))++(((r_d_7_9++r_d_7_10)++(r_d_7_11++r_d_7_12))++((r_d_7_13++r_d_7_14)++(r_d_7_15++(r_d_7_16++r_d_7_17)))))
def r_x_7:=t16 r_d_7
def r_d_8_0:=[yA::q0G,yJ::q0G,yz::q0G,yp::q0G,yg::y2::yi::q0,y2::yi::qU,q3X,y2::y3::y1f::q0,y2::y3::y2u::yi::q0,y2::y3::y2u::q0,y2::q1C,y06::y2::q0G,y06::q6,y3g::q6,y2::y3::yi::q1m,ye::y2::q0G,y2::y3::yi::qd,[y2,y3,yi,y0,y4,y1,yZ,y6],y9::y2::q0G,y9::y2::q0X,y2::y3::yi::y0::q0Z,yT::y2::q0G,y2::y3::y4j::q0,[y2,y3,y0,y4,y1,y7i,y6],y2::y3::y7j::q0,y0H::yJ::qs,y0H::yp::qs,y0H::qD,ye::y0H::q6,y0H::qz,y9::y0H::qm,y2::y3::y2w::q0,[y2,y3,y0,y4,y1,y4B,y6],y7k::q6,yp::yK::qs,yK::qF,yf::yK::q6,yK::qe,yK::qz,y9::yK::qm,y2::y3::y5a::q0,q0w,q2r,[y2,y3,y0,y4,y1,y1J,y6],y2::y23::qs,yL::yz::qs,yL::yp::qs,yL::qF,yf::yL::q6,yL::q19,yL::qe,yU::yL::qb,yL::qz,y9::yL::qm,yL::qJ,yT::yL::q6,[y2,y3,y0,y4,y1,y3h,y6],yV::q6,yA::qH,yA::qF,yf::yA::q6,yA::qe,y9::yA::qm,yaq::q6]
def r_d_8_1:=[y2::y3::y0::y4::y0k::qf,yf::q0g,y2::y3::y0::y4::y0k::qC,y2::q1E,yU::q3w,[y2,y3,y0,ya,y0k,y1,y6],q2E,y7l::q6,[y2,y3,y0,y4,y0k,y1,y6,yS],yT::q0g,y2::y3::y7m::q0,[y2,y3,y0,y4,y1,y4t,y6],[y2,y3,y0,y4,y5H,y1,y6],yd::qF,yd::q1X,yd::qe,yd::qz,[y2,y3,y0,y4,y1,y7n,y6],y2::y2g::qs,yJ::qH,yl::yJ::qs,yJ::qF,yf::yJ::q6,yJ::q19,yJ::qe,yU::yJ::qb,y9::yJ::qm,yJ::qJ,yT::yJ::q6,y2::y3::y18::q0,y1B::q6,yp::q6,yz::qH,yg::yz::q6,yz::qF,yf::yz::q6,yz::qe,yz::qD,ye::yz::q6,yz::qz,y9::yz::qm,yp::qH,[y2,y3,y0,y4,y1,yE,y7,y6],yf::y2::qH,y3j::q6,[y2,y3,y0,y4,y1,yE,y6,y5],y2::q1V,yU::y2::q0Q,y2::q3a,[y2,y3,yc,y0,y4,yE,y6],ye::y2::qH,[ye,y2,y3,y0,y4,yE,y6],y2::y3::y46::q0,[y2,y3,y0,ya,y1,yE,y6],[y2,y3,y0,y4,y1,yE,yZ,y6],y9::y2::qH,y9::y2::qP,[y2,y3,y0,y0U,y1,yE,y6],y2::q1s,y0V::y2::qP,y0V::qm,[y2,y3,y0,y4,y1,yE,y6,yS],yT::y2::qH,[y2,y3,y0,y4,y1,y3k,yE]]
def r_d_8_2:=[y0x::y2::q0Q,y0x::qb,y2::y3::y0G::q0,y2::y3::y14::q0,q3L,q3M,y2::qH,yl::yp::qs,yl::yg::q6,yl::qF,yl::q1X,yl::qe,yl::qD,yl::ye::q6,yl::qz,yl::y9::qm,y2::y3::y1P::q0,y3m::q6,yp::qF,yf::yp::q6,yp::q19,yp::qe,yU::yp::qb,yp::qD,yp::y2::q22,ye::yp::q6,ye::yp::y2::q25,yp::qz,yp::y2::q0q,y9::yp::q6,y9::yp::qm,yp::qJ,yT::yp::q6,[y2,y3,y0,y4,y1,y7,y6,y2h],yf::q13,[y2,y3,yc,y0,y4,y1,y6,y2h],ye::q13,[y2,y3,y0,ya,y1,y6,y2h],[y9,y2,y3,y0,y1,y6,y2h],y2::y1q::qs,y0D::yg::q6,y0D::q6,[y2,y3,y0,y4,y1,y1D,y6],yH::yg::q6,yH::q6,y2::y3::y7o::q0,yar::yg::q6,yg::yf::y2::q0,yg::y2::qU,yg::qX,yq::yg::q01,yg::qR,yg::qz,y9::yg::qm,yg::qJ,yT::yg::q6,yas::q6,[y2,y3,y0,ya,y0j,y1,y6],[y2,y3,y0,y4,y5C,y1,y6],yat::q6,[y2,y3,y0,y4,y0j,y1,y6,yS],yT::q2G,y0w::qF,[y2,y3,y0,y4,y1,y7,y0K,y6]]
def r_d_8_3:=[y2O::qF,yY::qF,yY::q6,yf::q1D,y2::q0m,qQ,y2::y3::y09::q7,yq::qF,y2::y3::yc::q7,ye::qF,y2::y3::ym::q7,q04,yH::qF,y3s::qF,y2::y3::y0::ya::y4::qf,y2::q03,[y2,y3,y0,y4,y1,y7,yZ,y6],y05::qF,y9::qF,y9::qo,y2::y3::y0::yx::y4::qf,q0o,[y2,y3,y0,y4,y1,y7,y7q,y6],yk::qF,yk::qo,yk::qm,[y2,y3,y0,y4,y1,y7,y6,y4c],y4d::qF,[y2,y3,y0,y4,y1,y7,y6,yS],yT::qF,[y2,y3,y0,y4,y1,y7,y6,y1l],y1m::qF,y7r::q1X,yf::y2::y3n::qs,y2::y3n::qs,y3g::q1X,yf::y3o::q6,y0D::q1X,yf::q2s,q2s,[yf,y2,y3,y0,y4,y2U,y1,y6],yau::q1X,yf::y2::yav::qs,[yf,y2,y3,y0,y4,y1,y6,yaw],yax::q1X,yf::q10,yq::q1X,yf::qD,ye::q1X,y3s::q1X,yf::q0H,yf::qz,yf::y2::q0q,y05::q1X,y9::q1X,y9::yf::qm,yf::q2H,y4d::q1X,yf::qJ,yT::q1X,yo::q6,yo::qs,y2::y3::y09::qU,yq::q19]
def r_d_8_4:=[y2::y3::yc::qU,ye::q19,y2::y3::yr::q0,y2::y3::y0::ya::y4::qC,y2::y3::q2g,[y2,y3,y0,y4,y1,yZ,y6,y5],y05::q19,y9::q19,y9::q0T,yy::qm,q18,yh::q6,yb::qe,q2D,yo::qe,yo::qL,y2::y3::y09::q1,yq::qe,q0p,ye::qe,q1e,y2::q3O,q0e,y2::q1W,y05::qe,y9::qe,y9::qc,y2::y3::y0::yR::qj,q1w,yy::qe,yy::qc,q0n,yh::qe,yU::q2R,yq::yU::qb,yU::q1a,ye::yU::qb,[yU,y2,y3,y0,ya,y4,y1],yU::q1O,yU::qZ,y05::yU::qb,y9::yU::qb,y9::yU::qv,y2::y3::y09::y0::q0Z,yT::q10,ye::yq::q01,yq::qJ,yT::yq::q6,y1R::qD,y2::q1F,y2::q3b,y1k::qD,y48::qD,y2::y3::yc::q0F,q2t,y0D::qD,ye::qR,[y2,y3,yc,y0,y4,y1,y6,y49],y4a::qD,q1f,qV,y9::q0c,y2::y3::yc::y0::q0Z,yT::qD]
def r_d_8_5:=[y1G::ye::q6,ye::y2::y1K::qs,y2::y1K::qs,y7w::ye::q6,ye::y1o::q6,ye::q1G,q1G,yH::ye::q6,ye::y2::qM,y2::qM,ye::q0f,q0f,[ye,y2,y3,y0,y4,y1,y6,y3q],y3r::ye::q6,ye::qz,ye::q02,ye::y9::qm,ye::qJ,yT::ye::q6,y2::yay::qs,y2::y3::y7x::q0,[y2,y3,y0,y4,y1,y7y,y6],[y2,y3,y0,y4,y7z,y1,y6],y3s::qz,y3s::y9::qm,[y2,y3,y0,y4,y4b,y1,y6],yB::q01,[y2,y3,y0,ya,y1,yZ,y6],y9::qz,y9::q02,[y2,y3,y0,ya,y1,y6,y4c],y2::y3::y0::ya::q0Z,yT::q0H,[y2,y3,y0,ya,y4b,y1,y6],y4n::qz,[y2,y3,y0,ya,y1T,y1,y6],q0x,yB::q17,y9::qm,[y2,y3,y0,ya,y1,y6,yaz],q2P,yT::qz,yaA::q6,y3B::q6,[y2,y3,y0,y4,y1,yZ,y6,yS],yT::y2::q0q,y2::yaB::qs,qz,y05::qJ,yT::y05::q6,y2::yG::qs,yG::qs,yu::qs,y2::y3::y0z::q0,y4d::y9::qm,y9::qJ,yT::y9::q6,y9::y2::q2d,y9::q2d,y9::yu::qm,y9::q2x,y9::y2::y3::y0z::qx,[y9,y2,y3,y0,y1,y6,yaC],y9::y2::q05]
def r_d_8_6:=[yT::y9::qm,y3p::q6,y3p::qs,yaD::q6,[y2,y3,y0,y4,yaE,y1,y6],yaF::q6,y2::yaG::qs,[y2,y3,y0,y4,y1,yaH,y6],[y2,y3,y0,y4,yaI,y1,y6],y19::q6,y19::qs,y0m::q6,q3d,q3N,y2R::qm,y2::y7A::qs,q0K,y2::y3::y2Q::q0]
def r_d_8:=((r_d_8_0++(r_d_8_1++r_d_8_2))++((r_d_8_3++r_d_8_4)++(r_d_8_5++r_d_8_6)))
def r_x_8:=t16 r_d_8
def r_d_9:=[y2::q0G,y0H::q6,yK::q6,yL::q6,yA::q6,q0g,yd::q6,yJ::q6,yz::q6,y2::qH,yl::q6,yp::q6,q13,yg::q6,q2G,qF,q1X,q19,qe,yU::qb,q10,yq::q6,qD,ye::q6,y3s::q6,q0H,qz,y2::q0q,y05::q6,y9::q6,y9::qm,q2H,y4d::q6,qJ,yT::q6]
def r_x_9:=t16 r_d_9
def r_d_10:=[q6]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem r_L:Lw true r_R r_T 11:=by
  have z:∀ s∈r_Z,SP true r_R r_T s:=zS 8 r_B s0_B s0_L (zE 1 3 r_B s17_B s17_L (zS 8 r_B s9_B s9_L (zS 5 r_B s18_B s18_L (zS 12 r_B s2_B s2_L (zS 4 r_B s3_B s3_L (zS 50 r_B s7_B s7_L (zS 0 r_B s19_B s19_L (zS 0 r_B s20_B s20_L (zS 8 r_B s21_B s21_L (zS 4 r_B s2_B s2_L (zS 1 r_B s1_B s1_L (zS 1 r_B s1_B s1_L (zS 5 r_B s6_B s6_L (zS 12 r_B s9_B s9_L (zS 32 r_B s25_B s25_L (zS 4 r_B s28_B s28_L (zS 0 r_B s29_B s29_L (zS 12 r_B s26_B s26_L (zS 48 r_B s7_B s7_L (zE 0 5 r_B s33_B s33_L (zS 0 r_B s1_B s1_L (zS 32 r_B s23_B s23_L (zE 0 2 r_B s35_B s35_L (zS 36 r_B s22_B s22_L (zS 32 r_B s24_B s24_L (zS 12 r_B s6_B s6_L (zS 5 r_B s6_B s6_L (zE 0 4 r_B s36_B s36_L (zS 4 r_B s27_B s27_L (zE 0 1 r_B s37_B s37_L (zS 18 r_B s7_B s7_L (zE 3 4 r_B s38_B s38_L (zN)))))))))))))))))))))))))))))))))
  have tp:TP true r_R r_T r_t:=mTP2 z
  have c:=mDC2 r_B tp 320 70368744177663 18 46 70368744177664 (oL [70368744177665,4294967296,262144,0x4000000000010,68719476736,4194304,0x40000000000100,1099511627776,67108864,0x400000000001000,17592186044416,1073741824,65536,4]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffffff]) r_PM r_QM r_C16 r_K16
  have l2:=lSF2 r_d_2 0 [] (dH r_P 0 0 []) c (LN0 true r_T 1)
  have n2:4=r_d_2.length:=rfl
  have l3:=lSF2 r_d_3 4 r_x_2 (dH r_P 10 28 [0x1f52e0f1bf1bfd001f2ef2ef33e0]) c l2 n2
  have n3:32=r_d_3.length:=rfl
  have l4_0:=lSF2 r_d_4_0 32 r_x_3 (dH r_P 28 57 [0x51f52f1bf1b5528f1b89058e0fd007f2ef2ef33f33001f66f66f53f53]) c l3 n3
  have l4_1:=lSF2 r_d_4_1 32 r_x_3 (dH r_P 41 126 [0xe0f54f41f41f54f55f55f41fd001f49f34f34fd008fd001fd001fd009f34fd001fd00100f56f35f57f42f35f57f58f59f4af67f2af67f2af36f2ff5a00f41]) c l3 n3
  have l4_2:=lSF2 r_d_4_2 32 r_x_3 (dH r_P 28 78 [0x1f341e0f35f57f68f59f59f4af67f43f2af2af5bf43f5bf36f2ff5af4bf4bf2be0f69f69f37f37]) c l3 n3
  have l4_3:=lSF2 r_d_4_3 32 r_x_3 (dH r_P 5 11 [134099472183]) c l3 n3
  have l4:=(LNa (LNa l4_0 l4_1) (LNa l4_2 l4_3))
  have n4:219=r_d_4.length:=by decide +kernel
  have l5_0:=lSF2 r_d_5_0 219 r_x_4 (dH r_P 133 78 [0x252255d05122f525d052f1b115f1bf525251512121521e25f2e5e01e001158051120202525f3312f33f33202021e15f66205e0f665f53505f5450f41f5552121,0x2521e1f49f491f34f491f282e0f2e15f85f5652f565f85f56f355861f54f5765b08b0f41f57f55]) c l4 n4
  have l5_1:=lSF2 r_d_5_1 219 r_x_4 (dH r_P 53 100 [0xfd00e23f421f421f4229f583f58aaf593f59f4a1af4a1f4a00f42f4a223a39d73f5233f1b00fd012fd0121fd012f2e202005]) c l4 n4
  have l5_2:=lSF2 r_d_5_2 219 r_x_4 (dH r_P 218 44 [0x3f2a33f2a0030e2b40e0f2a1e3210112022002fd01411220202e0121212e011221e001211202233030e02e2020e0df2e00020220e12e002e7022022020e6dfb4,0xb4dfb40e51f36f2ff3600c80e1fabf2f0e39900f2f990400440e399440e598f5af5a02e0f680f680200f2f20f6a0b0022b0500f680f1e0e1200902292202e2,0xf439022902e00b40c7b4220e02f5b2e0929020f4322]) c l4 n4
  have l5_3:=lSF2 r_d_5_3 219 r_x_4 (dH r_P 97 53 [0x90e122400220f43fd01c0f4b0e065002090e0f2bf6965002040f37f382290092e1f5b1c78f2b8f86f6965f86fd162fd01dfd163f3788f44f3832fd16224fd164,0xfacf4b5fac1310100202202fd166e0fd01f2fadfadf6bfadfd021]) c l4 n4
  have l5_4:=lSF2 r_d_5_4 219 r_x_4 (dH r_P 142 125 [0xfd02200fd168fd169fd168fd1690fd023fd16af870fd023fd0230fd0230e0fd16cfd16dfd16efd16dfd16e0fd024fd16ffd0240fd170fd171fd02400fd024007,0xfd17200fd17200113311fd173fd173fd1720e0300d7fd0120e1db0e4fd1750f880fd177fd17800f88fd1793f5c1fd17bfd17c1fae1f897fd17ff5cfd17cfae0f,0x89fd17ffd1801fd1803010fd181d7fd18000d70fd1810e42faf1f8a0faff8a1fd1841f8b10fd1860e2f8bfd18600faefd18400d7f8900fd187fb0f2f0f010]) c l4 n4
  have l5_5:=lSF2 r_d_5_5 219 r_x_4 (dH r_P 204 18 [0xf6cfd18a0f6cfd18ac8fb10fd18cfb200fd18cfb2fb1faefabfd17f0e3fd18efd18ffb3a1fabfb3fd191fb4af8cf8dafd195fd191f8cf8e5e0050e1f8bfb4f8d,0xfd18c0e0f8e0e0f5d1f5dd7fd008fd1981fd028f6d1fd198f6d00fd0090030fd186fb20e0fd19afd19bafd008fd029fd009fabfd19bfd009fd19eafd19af6ea0,0xfaffd19ef6ef6c0e0fd0090e0fd008fd1a01fd1a0d7fd009fd008fb51f6f1fb5f6f00fd00900f8afd18a0e0fd1a30fb6fabfd1a5f4cf4d0fd187fb7f5efb60fd,0x18e0f4d0fd1aa0fd1ab00f4ed7f70f4dfb8f71f4d0fd1b00fd1b10f880fb0fd18f0e1f72fd1b30fd1b400b490e0f4530055b40f8f0a022f720fd1b409933fd1b,0x309920e1f720fd02b0]) c l4 n4
  have l5_6:=lSF2 r_d_5_6 219 r_x_4 (dH r_P 109 124 [0x400440e2fd1b3fd1b6f6cfd1b6f20fd1b7fd1b7fd18a00fd1b40fb9fd18c0fb9fd02dfd1b9fd1b9fb20fd18e0fb9fd1b9fd18ff5fb40fd02d0900f200090e1f,0xd1bafd1bb0393fb3fba3c25fbac25f903dfb4b4aab43fd1913b4e1a3f91afb4f91332e0c4aaf8c3fd1bff73a3f92af8dfd1bff92f73f90552a3f8efd1bf5]) c l4 n4
  have l5_7:=lSF2 r_d_5_7 219 r_x_4 (dH r_P 135 74 [0xf733fd03150e040e0f91f92fbaf8ffb90e13f4e1f4efd1c3c2d7fd1c3d739322f931fd1c513f93f601fd1c5f60c2fbb1fbc13322fd01ffbbfd1c9fbcf6dfd1c9,0x39900c2f941100fd1c5fbcf6dfbb1fbd1f93f28fbef28fbafbdfbefd1b90e0332e0c2aafd19a3fd1cdf95afd19bfd1cdf95c2fd009f6bfd0333f74afd19ef74a,0x3fd1d0af6efd1cdfd1d0f95f74fd1d0fd1b60e023fbf1fbffd1d2d7fd1d2d733f961fd1d41]) c l4 n4
  have l5_8:=lSF2 r_d_5_8 219 r_x_4 (dH r_P 115 108 [0x2f96fd1d51fd1d4fd1d5fd1d6fd1d71fd1d833fd1d6fd1d9fd1d7f6ffd1d9fd1d4fd1d7f6ffd1d6fd1da1f962fd1dbafd1dafd1dbfd1b70e03fd1dc12fd1ddc2,0xdfc4c2c20d7fd175f880fd1a3fb60fd1a5f4cf4dfb7fd1defc0f5ef39fd1e1fd1aafd1def39f75fd1e3f970fc1fd1770fd1ab00fd1ba0e0fc0fd1e1f75f4ed7f,0x70fc2fd1e7fc3fb8f46f3af71fd1e7f46fc4fd1b0f98fd1780fd1b100fd1edfd1eefd1bb00fd1ef00fc3f3afc4f710fd1c3fd1f0f903]) c l4 n4
  have l5_9:=lSF2 r_d_5_9 219 r_x_4 (dH r_P 62 123 [0x2828f5afd034282fd1f1fd1f1020e3100f882fc51f5c2fc5fd1f3fd1f31fd17c002002fd18000b5fc6fc6010f760d7f760e41fc6fd0360e310e21f2f0e0]) c l4 n4
  have l5_10:=lSF2 r_d_5_10 219 r_x_4 (dH r_P 174 97 [0xfc70fc7c80e4f010e2fd03700fd0370e2f77fc8afb3fc8f77f29f29001fc8afb4af8dfc81f5df29f291fd1981f6d0e0fd03800fb60afd1a5201f4dafb7fc9af5,0xefd1fbfd1fc00b5afc9fd1fb1f4e22f471fb8f4f1f71f47f4f0b501f500f78090f72902fd03922f7892292f43029002e102e1900220f792e30f5bf7902f99209,0xf8f0e0f780010e0fd02b0e2c4fd0370fd02b0b4dfb400b4df0e1c7122f79fd204800fd03af2b1f69fd2050fd205f9af37]) c l4 n4
  have l5_11:=lSF2 r_d_5_11 219 r_x_4 (dH r_P 125 55 [0x8f380f9a20e02fc8f9912fbac7f99af918af922f99fd1c31e1c71e15811f935231fd1c521f60f49f30fd2071fd207f30f301c7e01fbbf301fbcb05fd207131fd,0x208fd1c9fd208c711f281c7f7af342f7a2f9bfd20bc7f7afd20dfcafd20ff9bfd20d2fd210fd20bf30c7fcafd20ffd2101fbdd211f28fd2118f86fd205f28fbe,0x1c72f7b8fd162f9af7b322fd2132fd214fd2153fd163fd1dc3fd216]) c l4 n4
  have l5_12:=lSF2 r_d_5_12 219 r_x_4 (dH r_P 51 124 [0x2fd216f85f56f352fd2171fd2178f57facc2fd038022fd02b01f28fd02d002fc99afc0fd1fbafd1e10af47f7c1fc3f4f51f3af4f015f9cf7cf9cf50fd1f0]) c l4 n4
  have l5:=(LNa (LNa (LNa l5_0 (LNa l5_1 l5_2)) (LNa l5_3 (LNa l5_4 l5_5))) (LNa (LNa l5_6 (LNa l5_7 l5_8)) (LNa (LNa l5_9 l5_10) (LNa l5_11 l5_12))))
  have n5:809=r_d_5.length:=by decide +kernel
  have l6_0:=lSF2 r_d_6_0 809 r_x_5 (dH r_P 916 85 [0x35f52325f1b52f525622f1b211f2ef3322525f66b112e5f1b2f53fd03efd03e2f663f3051122fd03f2f2eca112e0f545b1b1112e2f412e1fd03ffd03ff555565,0xe025e025d05e2f665f545225251e121121f49151f1b1f4152251e1211f3412151f531fd03f52251e0f2e15d021f8515112f551e051e221f56525125112112211,0x21151e2f3512525125112121122115e025e025fd0415525252525251e25f4212121f5851212152251e25121f59125121215225112115fd041211251121e1315b,0x451f42115b4b55112e111f4a0e050b111f670e1110f2a005e425f4a52255225252e1c12f36002e002e0055211215525fd0435e02505e025005052252f67512b0,0x2e2002e20012e111201e2210151210580511b02e2002e00012e001e201215121e00f2a58051100f360e1fd0445fd0442522102e2002e1020e12f362202e00022,0x55202e0020f1b22f2f2200522561120225250012200f5a20022522561120225250012235f2f7b712b552e1102e0020fd0462e2020e0202e202e0002e00552e00,0x20f6822f432200251120112e0050fd04711225525e025e02505e22522525e325f5b5e22525225525e0f4b525e22525225525225fd048252552522f2b22f692f3,0x70e02e002e055211212f38002e102e002e05521121151e02125211251121012fd04355f862e05522fd0432e0fd04925522d1f6120202fd1642fac5565e0f865e,0x2505e20502505e025e025e02505e225225252e25d1fd04820fad2e202202f3722002202e002e25520e05525565e0fd16452505e02505e00502e102202e00022,0x2e002e105e365e0fac52505e20fd168525e00502e05e02255d15e2252252515512e05fd16a2252fcb2e1]) c l5 n5
  have l6_1:=lSF2 r_d_6_1 809 r_x_5 (dH r_P 569 91 [0x151e02125211251e021101250fadf872512fd04822022fd16cfd04d2102e10202e4002e2001e051e1f4212125215251e022121f49f58121121e45fd16d12121f,0xd16e1e05121252251e321121fd16f151f1b1fd17058f2b51e25121015121252251e1fd16d1e0521121fd04e1e051f2f1f4358251e4010151010580511fd16efd,0x16f0fd04e1121160fd171fd1720e1f5b0fd04e10e01f8702211002fd1732fd17422102202e102e1002e00012f34f592552fd17521e25121f881215121252251e,0x1211fd17712151fd1781fd03f58f38511f88fd1771122552fd17960f5cfd17b0e1f4b00fd17c5050fd16801faef89fd16a01122005525e0fd0495525505e0050,0x505250151e0010581105112101fd00ef2b1d23fd00e1f691fd00e30e1f370011f86fd1641e235b451fd16d115b4535525e225e02505e225225251e22101e021,0x252251e20121e02125225112e0530b422b42e10b4b42e3d70d72e2062e20612fd181116622faf37736232263655f8afd1841e0fd1812151251e225811faf5113,0x113311f8bf21f8b15f8a215112fd1841f21f211b4b4b23223e11188fd186bafd1873b293b2a9fb0f6cfd18ab23a]) c l5 n5
  have l6_2:=lSF2 r_d_6_2 809 r_x_5 (dH r_P 370 80 [0x3fd186fd187322fb1fd18c22fb233b4fb033aa33ba99ab232fd18e3fd18f323fb3fd191331fb3fb41122f8c33fb03e0fd18efd1913f8d4499fd195f8ea1f6cf5,0xd32332f6c1fb49fd1982982e08e0fb28f1888f8c311f6df183afb1fd19a2e1f18334f8d33af6d2fb1a9fd195fd19b291f8e32f18a1f18f181228522118e00800,0x808228058080511080836312551122308e31133b4b436202fd181fb40d7023360fd19cfd19dafaff8c22fd19ef6e1fd1a0632232fb56303f6f62e0f8afd1950f,0xd19df6efd184f8e3813fd1a03213fb5fd1a3813188110521202020afd19d808f1ef8bf6d1f6e8e132fb68228e038388fd1a0311608e1fd1a5832e08388f6f311,0x608801183139311338130040e5500220040e455112ba11c1502331e0b4b41e13e01b4b41139f4c31]) c l5 n5
  have l6_3:=lSF2 r_d_6_3 809 r_x_5 (dH r_P 337 37 [0x32105f1bf4c6053c123f4c3c13f4c55f4dfb743e1c1c13b43443f5e3fd1aa32f5e220040e15110e11151f2ed0f4d151e0f33fb71fd1ab105f53fd1aa603533f4,0xe31f4e322c1443f4e051143e1c1c13b433f703fb831f7000f4d0112c13f71390f4c0f70230f5e0f4e30fd1aa0fb820f4dd7fd1b000f7113fd1b1011f411e0f55,0xf71060fd1b1f492060fd1abf3421511f85fd1b0d70f721065060306fd1b31f72fd1b301f722200b00e55115122101201fd1b311d7620931e0058510511010121,0xe0f561e0b01b0158251181b01b01621e063036320d7fd01202303fd1b41fd053f8f1c19332c13320fd1b4f8f1052fd1b61f351021fd1b421fd0531fb92fd0412,0xfb91f8f11f581e0f59fd1b921e070090170e2]) c l5 n5
  have l6_4:=lSF2 r_d_6_4 809 r_x_5 (dH r_P 445 78 [0x5e0758055fd054b05b052255809011805508080808050b07510b02200b00060901b0e0011001e20101e205805112200b000901b00e01e00101e0058051e16330,0xfd1ba1fd1ba511201b0017b0b70e01e10010e230030e0110e1b70033b701e20010d02e10030e0101210e1b4211028fd1bb84052b0400fd1bb7b000110c1fbaf9,0x113e04fd1ba23253e0032303230fba0e0f90d721f671fd1bb2910b0f91101101e1fd1bf1ca1e25f2a1e080158fba5101f901103032030f91030600320060fd1,0xbf05bab01b01e000b403f73f92030e030e2b400500fd1c20022004040e030e030600990e01660e02202002200705500113e00e322027070e030fd1c20e73f731,0x3f921001e02b0331d21102004001b201e002200c12e302e00552112102e0b000b00011b00010e1]) c l5 n5
  have l6_5:=lSF2 r_d_6_5 809 r_x_5 (dH r_P 769 92 [0x1e20101e025805110e02e0002230e01012170e42b0f73f2b5fd1c3d23b003105f92122b0b00e1b000b00011b0021003fd1c3032200220e130e0fd1c20010121b,0x40e030102e10030e2401f38f9320520220030030011f3b00122003f930e12e10e130e010121f3b02202101212e002ea02e01210120010100223fd1c502002e10,0xe130e010121f3b01e00e22001e0211070e17b71e0b01e0b03e01b4e11e3331e0b41212baf60d211b41133ba1100ba300b4021e12110e01fcc11b401e2212ba10,0x1e0212fcc12e4110e02023f6030e012121221221ba21221ba212ef101e02e2fbc0e11ec21e221e621e22e60e11e001e32fd1c9121e0212fd1ca12e411020212e,0x10112e201e02e001102e10202e3020e13b0b0110070220170e221b0b0001170220170e25e275758255b5b05b05225522118e00800808725b0751b022b0b00e1b,0xb02201b0e0011001e20101e201058251122b0b00e1b002201b00e01e20101e00105825118800b0b00085008e02208055020808082e0051066032200c20e45,0x5001121b0b01130e011b4020e16b0b00060e011b00201100220040e455001e00121e2035805110e02f362202e00011202022c242012e0b0b02200b00e011b002,0x110121e0058051102e03005011210e33fbd0322002200300511002e100300511fd00efbdb721fd05730d7fd058]) c l5 n5
  have l6_6:=lSF2 r_d_6_6 809 r_x_5 (dH r_P 563 120 [0x23051fbefd1cda530f95f74135002f4c33fd1d033fbffd1d200553fbeb4300f953b4b4350fbf5200fd1cdf74fbff960fd1d0113152f11103511fbe001afd1cd,0x5300f95f110f1e20201f74b0fbd50fd1d00523050fbf060fd1d22f11f5a060050f96011f11fd057f112e102e01122022020e082e3520112828fd1d4fd05a282,0x8228fd1d52e1822520118fd1d62e382252011fd1d420028122fd1d78202eefd0442ef10fd1d92e2fd1da0e1df3220e1fd1d900b40e12fd1db0fd1dcb49f6ae00,0xe0f6a0bc50ef30dfdf99da0da0edb407dfdf0e1990e190490e4b4dfdfb499df0fc00e0220fd1d900b40e060650e8dfdf0e1990220fd1da00df0e060650e6dfb4,0xe1fc000b4dfb40e011200c80e3c2c20e7b400c2040011c2c200c2c20e7220404990e1440e72f390c80e3fd05d0f19f3900fd05d0e2fd1e102217f75fd1e300c,0x80e11001170fd05ff970e7fc100120c8009910707fc20070fd1e70e54c2c249944c24c2474f97fc24c24c2fc3f460460e2700c2c240e040f3a0ed70fd1e7c2c2,0x40e040fc40e1f9800220404fc09910e04e00f3a0e140e344220c20011c2e140e1b40e5220c8009910e0440040fc40e140e2220c80011c2c20040e6]) c l5 n5
  have l6_7:=lSF2 r_d_6_7 809 r_x_5 (dH r_P 1068 26 [0xc80e3f750fc100f19fc300f190f980e690c80e9fd060f460e3990400f3a004490029409402204292200469e1002207c7c72e00b720c7b4c7b422030e0800b40,0xf392520fd1ed4040090929b02020220b746fd06100fd0610fd1ed20242042099f62090090022fd0630020fd06320420e1600fd1eefd1efb9fd1f000b90200800,0x2008fd1f182050fd1f1077b0fc50fd1d4f75202fc582e35201155fd1f32fd05a22828fc6fd05a225580e01122802e0550808080800f6a0020f768fc7b05e1b05,0xb05e0b0f6af975e02b05b05f77f7dfd1f300fd066bc050e2f7670558800b00fc80e3f2900200b0b00e01022b0e00fc80e1880e18e1558080885500118e000808,0xfc600f1e0e3fc1020fc7f9df7700f9d0f290e52922c72c72929fc292e0552c72c7973099009002270c7c7220020fc920e22902020929920970fd1e7927272e,0x20272c7c72fd1fb00be2fd1fc02c7f472292e090902e002e00fc92e00fd1fc2e002e00f4fb40c7b4c7b4220012030e01008800b40f4700529fd069fc3f772525,0x52f464052b0b942457b040f230be0f50f789f236050e155be0f500e220fd06b0f50f79f99995520f500e89430940090e0f3a9b02020046220040e52290940f3a,0x92949420209b02b02e2b0fc8202fc924e062f7800f7924024fcdb90b9b9554040e0f056050e2b400880e19430990090022004422002042040e05500b90fd2044,0xfd06d6050e2f3b00880e1f62090090022fc50f290e020f9920420e299220be2002400f3c0e22027b040fd1fbf0bbef9ab592055be020e82940e0290220fd1f,0xc4400224020420e0b90b9b95540e0b90fd207850080e0b40f4700880e0229020929920940fc49b02b02e2b020224e062f9a00be24024fd20890090e1f9822020,0xbe20420e34f7a4802e1030e2220f4f40fcd0e3fd1d50061b90e0100f9bfd20b00b9fd20c00b90fd2070020880040fd20dfcafd20f422802203904090e1220e14,0xfd2080e1fd1d6006fd2100e010e0b9fd211b90fd2040e18820e0fd1d709fd0706050e355020e52f7d992922994422006320f7b1f7b2e1c10e070e4550110101,0x10c1fd213fd214112324f7b320]) c l5 n5
  have l6_8:=lSF2 r_d_6_8 809 r_x_5 (dH r_P 272 103 [0x20530320020302020fd21300fd214d73fd21522fd2160e230e0b405501101660e0220e0220070550011b0fd2151fd2173b01fd216003fd21702c820660300c20,0xe45500112c24b4130d7fd071f1a302fd218f7caf1a3350220f4e33f9c22aa003b40511b4300fd2183afd21b20d7f7cf1a2b0f9cf1a2022052112122002e0fd21,0xc2f1afd21df1afd21e22fd21f22fd220fd2212e105112e00fd21c2fd220fd2222e305112e00f1a202020fd21d2fd220f1a5102fd2232031fd21e3fd21f200212,0xfd2242fd225fd224fd2251131fd00e12f1522f151e1f390f01f010d70afd2261fd2270d70fd226fd227c8fd07410fd2281fd229]) c l5 n5
  have l6_9:=lSF2 r_d_6_9 809 r_x_5 (dH r_P 622 113 [0xfd228fd229c8c8fd074fd074c80e1c8fd07400f19c8fd22afd22bc8fd074fd22caa11f19fd22c0d7fd22dfd22eaafd22ffd230aa21fd22dfd22f300fd075fd,0x231fd0760fd22efd230fd2280fd0760e0fd23100fd0760e3fd23211fd232d70d73fd23311fd077fd234fd23511fd233fd23500f6b00fd078fd0780fd2290fd07,0x80e4f9efd237aa2af251f6bf19fd2370d7f6bfd239aaf9efd23aaafd07a0fd239fd23afd2260fd07a0e0f6b00fd07a0e32fd23b11fd23bd70d7f6b2fd23c11fd,0x23dfd23e11fd23cfd23e00f6b00fd07bfd07b0fd2270fd07b0e4fd23f0d7fd07cfd240fd2410d70fd242f19fd243fd2440d7f9ffd07d0fd246fd247fd2420fd2,0x2a0fd07d0f9f0fd2480fd2490fd07d0e3fd24ad7fd24b0d7f9ffd24cfd24df9f0fd24e0fd24f0fd07e0fd240fd07e0fd22b0fd07e0e563fd250027fd251fd252,0x1050fd25300fd254fd255022c1fd250fd2562511c1fd19e00c1f1afd257fd258f1ae1003fd2591311fd25a77c1c1773fce3fd25c55fd25dfd2504fd251227fd2,0x5e0fd2572235fd25f130fd2530fd2580f950fd21cfcefa010fd254223fd261a0fd2550fd218fd25cfa110e13d700f74fd21dfd25ffa0bb00d7fd25200d70db0d,0x7d7fabd7f6ed7f72d7f8fd700fcfd700f7cfd25ef75fd265fd266fd261fa1bbcefd267fd268fd2690fd26a7fd26bfd26c1fd26d1fd26efd26f15300fd270fd27,0x11c1fd08100c10c10fd0810e45500fd0810e01101300fd274fd275fd276c1f1a00fd269fd27705c111f1a1c1fd26a00c1f1afd278fd279f1af1afd27af1afd27,0xbf1af1afd27c1f97fd27d1f6a0fd27efd27ff080fd280fd281fd282fd283c8fd284fd269fd05ffd26b7c80e05c8c800fd285fd286c8c8fd287c8fd288c8c8fd0,0x5ff635fd28afd28b10fd27830fd28cfd28dfd27e0fd2850fd28a0fd28e0fd0830e3fd2900e1ba01fd291c13fd28afd2921fd293fd294fd28a0fd0290fd0290e0,0xfd2700fd279fce0fd28605500fd2950e01101fd05ffd296fd029fd298a0fd27430fd299fd29afd2800e0fd0290e4fd29b0e1ba00fd29cc1fd029fd29d1fd29ef,0xd29f00fd0290e1fd275fd25c0fd28105500fd2a00e0110103d700fd2710fd27afd27f00fabfd2870e0fd28b0fd29000fd2920fd2950e3bb00]) c l5 n5
  have l6_10:=lSF2 r_d_6_10 809 r_x_5 (dH r_P 622 21 [0xd7fabd7fd26cd7fd26dd7fd26fd700fcfd70fd2730fd276fd27bfd27cfabfd27dfabfd2a100fabfd282fd28800fc1fabfd2a2fd2a300fd2a4fd2a5fd298fd29b,0xfd29dfd2a00bbce03101c1fd28300fd0840e1a0ba1010100c30e412fd259010fd25a330110322fce1103fd25c2fd25930fd25a2fc290fd2a60fd2a7fd2a822,0x7c80e09c8c8007c8fd2a9fd2aac8e17e12200fd086fd086007070fd1e7fd2abfd2acfd2adfd2ae99223033fd2a60fd2a90fd2ab03030f450030fd2b0990e1fd2,0xb1393fd2b2fd2b330303003021fce0fd2aa0fd2ac0e31223033fd2a70fd2ad0e030e030fd2b4990e1fd2b533fd2b6fd2b70030e031fd25c0fd2a80fd2ae0e31f,0xd27c34439c244c2fd27dfc3f46fd0870fd2b90910fd2bafd2bbf6190e0f05922fd27efd2a6004699fd2b9fd2ba4e0040f3a4f054fd2bed9f0144b4090494b409,0x4fd2bfdf0fd27f00fd2bb0440fd089660b42200c2060e06030e155001122003340e230600990e1c80e370e040040fd2c00e4404990e122004e00fd2c00e140e,0x3fd2c1b61c80fd2c2b6fd2c3fd0544900f059400c2922fd280fd2a7004609fd2c1fd2c244004c24fd2c5fd2c6fd2c740c2e03c2e04c2fd2c833fd281fd2a80e0,0x5b6b600fd2c9fd2ca04fd2cbc2fd2cc0fd2820fd2c30fd2c6fd2c9c8fd074c80fd2c7fd2cafd2cdfd283c800fd05404c2c8fd2cd2f7b72c24b4400c8b60b6fd2,0xce22fd285fd2a900464099fd08bb64e0040fd2c04c24fd2d0fd2d1fd2d2c2e03c2c244c2fd2d322b4b4fd286fd2aa0e05b6b600fd2d4fd2d522c8c80e09c8c80,0x4c84fd2d64c8e0c2fd2d74c822c8c80e05c8c800c8c8fd2870e34c2fd2d1fd2d4c8fd2d8fd25ec8fd288c8c80e1c8fd2ce00f19c8fd2d9fd2dac8c8fd2d8c85,0xc2400fd2d2fd2d5fd2d8]) c l5 n5
  have l6_11:=lSF2 r_d_6_11 809 r_x_5 (dH r_P 939 58 [0xfd2dbfd2dcfd2d8c8e000c8c8660b400c20e060e2550011220404990e1440e84300c20011c2e10eaf2300c80fd2abfd2b90fd08b100f5f4fd2defd08b4fd2dff,0xd2acb610fd2e0b6fd2adfd2c1004fd2e1fd2e2fd2e3fd2aeb610fd2e4b6220046f20f2044004040fc44fd2e54fd2e6990e34fd2defd2e0bbd7d70e5f190f190f,0x98fd2e7fd2e8fd2e1fd2e4bbce001004fd2e2b6f1943443322f6333fa23fd2ea3fd2eb99fd2ecfd2edaa0e0513fd2ee3fd2efa3fa39c2fa2556e0400996fd2f1,0x3322fd28a3e044553fd2ee113fd2f26c2fd2ea556c2fd2eb5fd28bf19fd2ec00fd2ef66fd060fd2ed334322fd28c3343c23fd2f3fd2f43fd2f54e399fd2f6fd2,0xf7aa434e13322fd28d33fa23fd2f8fd2f93f7e99fd2fbfd2fcaa3fd2fd69fd2f3fd2f85562e06640050596a5353fd28e33b43fd2f443fd2f934455300fd2fefd,0x2fffd3002200334040403030fd03130990e160613fd2f5f7efd2eefd2fe3fa4afd3030e0fd04d060030220030fd2b0fd2be0fd2d00e2fd3040e1fd04d00fd25f,0xfd29000fd2f6fd2fbfd2b90fd2d10fd2de0e060fd2ff0e0fa40fd3040e4fd3050fd30690e2fd2f7fd2fcfd2d20fd3000e23622fd3073367736363655fd308fd,0x309116c13c12c1c1fd30a6c2e0fa36fd30b6fd30c655fd30dfd30e11c1300fd2f16011fd30f13fd30b9c2fd310653fd30c93fd308fd30d00fd30ffd29233fd30,0x9fd30efa53e02203226fa56c2636336fd3123322fd313fd2b3c2c255fd314fa611fa530f4c2fd21ef73fd1d0f2bfd21f6fa5c266fa36fd316fd0776fd317f73f,0xd318f2bfd319fd294fd31ac2c255fd31bfd31c113fd3169c2fd31d6556e0060f94600fbf0fd22000c20550011fd312fd317fd2f1fd08c6fd294fd2b33011fd31,0xf1fd320fd3210fd1d20fd22100fd2d30fd2df0fd3220e0fd08c031060e2fd3230e1fd08d01fd314fd31b0030f6b0e0fd31f0fd32303fa00fd29500fd2d40fd2e,0xe5fd3243050e0fa6fd31cfd0330e2fd2d50e043443322fd29633fd3103e0fd325fd3263fd32799fd328fd329aa001313fd32a13fd32bc2fd325562e06640e0,0x96a33fd0293e043f250511f6bfd0336c2fd327fd298f19fd3280fd32af6bfd060fd329fd033334322fd2993343c23c23fd32e4e399fd32ffd330aa43443322fd,0x29a33fd3103fd325fd3263fd33199fd332fd333aa603fd32efd33113fd334a00101030220030fd2b4fd2c50e2fd3350e01101fd2610fd29b00fd32ffd332fd2c,0x60fd2e10e0f6b0e0fd3340fd3350e590e2fd330fd333fd2c70fd0330e222a0ba00aafd2c10fd2e2001006100a11090e13622fd3363367736232263655fd337fd,0x338116c13c13c1c1fd3396c2e0fd2f26fd32b6fd33a655fd33bfd33c11]) c l5 n5
  have l6_12:=lSF2 r_d_6_12 809 r_x_5 (dH r_P 545 106 [0xc1300a61fd33d13fd33a1fd337fd33b0fd33dfd29df6bfd338fd33cfd033fd33e233036fd33e6c2636326fd33f33fd340fd2b7c2c255fd341fd34211fd33e0f5,0xe0f4efd215f9c6fd33ec266fd2f26fd32b6fd343fd344fd345fd215fd346fd29ffd347c2c255fd348fd34911660060600a00c20550011fd33ffd343a6fd29ffd,0x2b711fd34a1fd34bfd34c0a00fd2c80fd2e30e0a01060e2fd34d0e1a01fd341fd34800f6b0e0fd34a0fd34dfa10fd2a000fd2c90fd2e40e650e0fd342fd349fd,0x330e2fd2ca0e01e001e001e00a1e30b60b600500113c100133c100364002244553fd34e93fd34ffd350303030e032200fd2d60fd2e50e43fd3513fd352fd353,0x30e1300fd2cb0fd2e60e44fd35400564fd35500620fd3560fd357f386c2fd35850fd22200fd359fd35afd2bf0fd2d70606060e416c2fd35b0fd21b00fd35cf,0xd35dfd2cc0e060e7d70fd35e0e3fd2d80e4fd35ff90d7fd360fd1cdfcffd361fd2a1fd362fd2bb0fd363fd2a2f19fd364fd365fd2effd366fd2650fd2a300fd3,0x67fa7fd3630fd2d90fd2e70fd3660fd3690fd36afd36b0fd3040e3fd36cfd36dfd36efd30ffd2a4fd366fd36ffd370fd3660fd3710fd372fd3730fd3230fd361,0xfd2660fd2a500fd2da0fd2e80e690fd305fd35efd08e660f960fd22300c2060e06030e155001122004040e030e030600990e1fd374d7fd376fd35e0fd377fd37,0x8fd379fd37400fd37750e0fd37afd37b00fd2db0e4fd3770fd3760fd37790e2fd2dc0eafd2cd0e42f052f0500200400fd2c00044f05c839fa232fd2eafa3c95f,0xd2f2c95fd37c2fd224fd2f383df8b2b4b482b433b43fd2243fd22dfd2f433b4e132fd225fd2f8223232c4323fd2253fd22ffd2f933]) c l5 n5
  have l6_13:=lSF2 r_d_6_13 809 r_x_5 (dH r_P 235 54 [0xfd2fdfd37c5fd30bc9139fd31031313fa5fd00efd316c91fd00efd37d133fd37dfd31833fd319399f15fd31d32f15fd325223232c4323f153f15f1533b022c4f,0xd32bc91b02b6b02fd37eb6fd09012213131b0fd33ea13b0fd37f1b0fd34413b0fd37ffd345b03fd346fd0371fd380afd03713fd380302001e02011d2fd381002,0x44fd3814e2fd3812036d631d2310fd0921e0201300110fd092201101b4001101211313c731131c7313f3013b4113c7e011c7131b412313b4311b4f392e0b50f,0xd382fd3820f01f010fd0930fd0930c80f190e6f01fd38209019015]) c l5 n5
  have l6_14:=lSF2 r_d_6_14 809 r_x_5 (dH r_P 401 99 [0x9fd1ed0d4290d45fd01c0fd02b00f012029942e200440e01022008d400fd0372092008291fd3846001102001101102e20e44002e1004402e0080400fd385402e,0x20e13c4fd386b23afd387fd388afd22c2c4fd3879c429fd388103fd0143a15126b9fd38620129f1c0201fd387155fd38888448b232e04322343344a4af12afd2,0x2e289fd3899f1222442e1c4b332e233ad3afd2302c4fd3879fd38a9fd388d302fd3853fd014030a1520d412fd389fd38a1f1c1fd232215125121f2831e0f2811,0x6b961b9b91b923611d8121fd2335fd38b51e2f28116b961881d2b0fd00e611d21e0fd38d11c711ba11f301c7c7fd234f30c711c7d211b01fd2355fd38e5d2f28,0x131e2f281e1fd09afd1eed21881d2b0d2d211d2f2801e1d8f28fd09bfd1efd8f28fd390fd391f28d823d8f28f28d8fd39001fd392110fd391fd1f0fd09cb0216,0xb9fd3930129f1cfd38bfd38e1fd39410b2fd3951fd396b2b2c4b3fd394fd396d3fd09dc4c415fd09efd24000fd24290d415]) c l5 n5
  have l6_15:=lSF2 r_d_6_15 809 r_x_5 (dH r_P 466 7 [0xafd2432fd39892b0091f9f8fd3985afd2468fd3999afd247fd398fd39a9020b5afd399fd39a0fd09f91fd24a2152fd39b1fd24c5b0fd39c1fd24d5fd39bfd39c,0xb50fd0a001fd39d1520b02125b0525105120177b0fd39e0e021fd252fd39e022050fd39f1e20101e00105805110e0d0d0fb90e1b50e2db00fd39f0e550fd3a0,0x501fd0a1fd1f110e020110500fd25351e4f1101fd3a0515fd0a21e081f11581e005fd3a10fd3a2227fd3a3fcbfd3a1fd39e2f1e2fd3a3fc51050e02b5210f750,0x2b52020b521fd25f1e0201e23fd3a415fd0471e081158fce50e0b531fa00f1eca020d03fcf2fd3a5020b52afd265bdc00e0b5fd3a51fd2661e2c75811fd26751,0x1fd3a6113311fd3a7f2182e088188fd3a88f1888fd268311fd3a9f18051b0fd3aa802fd3ab8fd3ac01fd3ab7b0fd3adf1e0fd3a7fd3a9fd3aa02fd3ac1fd26cf,0xd3ad1fd26d1fd26e1fd3ae2fd0a52fd3ae1fd26f0b07050fd3af1e20101e00105805110e02e0b000b00011b0e00e0110e11e20101e005805110e0d0d0fd3ae00,0xd00b50e2fd27300fd3af0e45fd3b0001fd3b1fd3b20c1c10fd3b3005011010e3fd3b4005002fd3b5001cafd3b02fd0a6fd3b612fd0a1fd3abf761fd3b7200320,2085816]) c l5 n5
  have l6_16:=lSF2 r_d_6_16 809 r_x_5 (dH r_P 867 2 [0x530e0fd2705fd3b9f111e4f1101fd3b15fd3b6f1115fd0a21e081f1158110f1e20e21fd271fd0a7fd3b8fd3b900fd3b20fd3b40fd0a7fd3aafd3b500d00fd0a,0x80d0d0fd3ac00fd0a7fc7d0fd0a7fd3bafd3bb1fd27cb0f97b0fd3bcf771fd27dfd3bc05fd3bd50fd3befd3bf0fd3c070c8005110e3fd3c10e030fd27ef6a0fd,0x3c2d4b02b0b022fd3bef6ab000b0fc8b0b0f6af0100b01b0e0d4b0050fd3c30f1e0f08fd27ff1e0fd3c2fd3c3fd0a9f1efd3bdfd3aaf9dfd3ad720fd3bffd3c1,0xf1e0f1e00f9df29fd3c4f1e0e3fd3c5fd3c605002fd3c71e405811051e0011010e02e0b000b00e1b0b0010e2b50fd3b702b50e0101010e6b0880e02e0b000b00,0xb0b00e1fd3c70e2fc10f1e0e2b502b50e0f9dfd3bc0e1b0e22b0b022f6333ab0fd3c8b0d3fd3c9d3fd3cab00305fd28a58fd3c8fd3cbf1c1e28101e2258b051,0x18b00f1e1fd28bf9dfd3c9fd3cb02e0b0e00b00b00b00e3100b0288b0b022b0e1fd28c33ab0b088b0f12b0e1fd3ccf12b0e42b0b022b0b0fd28d33ab0fd3c8b0,0xd3fd3cdd30b5020fd3b8b500b500ba0100fd29000fd3ccfd3cdfd3c20e0fd3cb0e01e358051101010e0202b00e011b00e41e2258fd29151181fd3ca1d81fd3ce,0xd81e0058510511010100fd3ced00f1e1fd292fd3cb1e281fd3ca1d81e2358fd293511fd3cfd81e1811b01d21e4c758fd294511fd3d0d21e0510101e205805110,0xfd3cffd3d00b500fd3cb00b5030fd3b9b501010100fd29500fd3c30e0101d00d00d0fd3d100fd084fd3c40fd3d20a0ba101010e7c30e0f1e0fd3d1fd2a1be0f,0xd3d30f1eafd2a2f9dfd3d4bdfd3d50b5020fd3bab500b500ba0e1fd2a300fd3d6fd3d7fd3d30fd3c50fd3d50fd3d80bd00fd3d9d00f1ec01fd2a4fd3d5fd3daf,0xd3db0b5fd3d50fd3dc0c00b50fd3a50fd3bbb501010100fd2a500fd3c60e0ca0ca00322ca0fd0460277caca37fd25933fd3a40010fd3a4301e0f68f303110311,0x2211207211033003070e4c73020021e030e011b40213070090170e5fd3a4032fc2290fd3dd2170c807009010e490fd2a690fd3de2e0b0fd3dd92292fc9229d40,0x2e7d4fd3df203021b4c711b40b40e011b40220e170e2fd1e7be0e02e370e1be20fd3e020900202e102e1902e00fd3e02e20fd3e1fd0869fd1fb0be9fd086c5c7,32]) c l5 n5
  have l6_17:=lSF2 r_d_6_17 809 r_x_5 (dH r_P 602 42 [0x2e59fd0ab2292fd1fc22fd2ab902e50fd3e02b4c7b4c7b4b4c72e1b41b4e001fd0acb400b4f47fd2acb40e123329300a2fd3e222fd3e3fd3e400c02202292e20,0x2393229f4f90fd2b0930fd3defd3df20fd3e12313c7c713c7fd2b1311b43c7c73c73c721e0c70e1901c70e23f3013133c7c7b4b433c7d2f301c71c7c7fd2b2f3,0x11c7e03c73b4b422c7d821e03b4fd2b3311b4b4c7c73030e021e0c70e11c7094c2c244fc3fd3bc2f4622fd069050b03725b022c2442b50fd3e55100f61fd3e6,0xfd3e79004922fd3befd3dd009944fd3e5fd3e64040f3a4e1d9f014fd3e8450904fd3e950fd3bf00fd3e704402e000404e000600990140e2c2c20340e0220b400,0xc200511002200c804009010040e2402200c80051100fd3a30fd3c100c80f190eec80e4f3a2204220e040400440e11f61f50d99fd3e5f78005f610090fd2b90fd,0x3eb1509f01fd3e6f790d4fd3e7f9909120fd2ba0d451010f61fd2bb0fd01cfd3de030fd2be40fd3ecfd3c200d99202fd3ec9f01004fd02b2e1d422d4fd3dffd3,0xe844004fcd4fd02b0e060fd3eb02fd3ed2fd3edfd3c3008d4002030060fd2bffd01c0fd16afd01cd4d4fd3e9fd01cfd01c00b9fd204fd3effd01cfd01cb60061,0xd4d4b9fd3f02400fd089fd3c40e0fd3f1fd089fd3c500fd3f1920fd3ec2fd3edfd3c60082009fd03700320220c20430011c2c20b400c2c20e140e42204046990,0xe1440e7992204fd2c004fd3f30e04f3a040e1440e1]) c l5 n5
  have l6_18:=lSF2 r_d_6_18 809 r_x_5 (dH r_P 808 24 [0x6fd3f4fd3f50060610011b9020110030102e10220330e9400220220fd3e0400400442e00420e2fc4be004002e340e0440be20420e2f98be0e3b522b50e12204,0x20080e040040fd3f642e10220fd3e140e222fd3f7fd3f822004040e240e0220e0100b50fd3f9c410020b500b50e9fd01c880e0b500b500b500b9fd3fa00201f0,0xbf209f9a00f20129f20c5b920be0200fd3fb0500fd0ad0fd08bfd2de202f87fd0aefd3fcfd3fdb901fd02db900b9fd207b9fd02dfd2dffd0ae0061fd3ebfd3fb,0xb9fd3fe002420b6fd2e080fd3fffd400fd40144fd4022e3400fd0af4004fd208fd2e540e7fd403b6f190fd4039fd2e72200bd2c00b6fd2e8802234223232c4c4,0x322c4fd4042e1fd3c83fa233afd405fd406223422c4d32e1d33fd2eb33afd3c9a9fd2ec2c4fd4059ac42fd2edfd406103fd40703fd4085113fd2ee1afd2ef2b0,0x6b0b02b0b0fd4096b0b06fa36118b0b9b08b0b011b0fd407220060505665059013340110e1b020691fd2f1b9fd40420fd4082f1c02fd3cb015fd40515100fd40,0x6669069322002e10030905511003902002e1022033040e090320e0883a448b92e143f12223e04fd2f533a4e1fd40af12fd3cca9fd2f628fd40a9afd40bfd2f7f,0x122234e02e13ac4d32e1d32233f7e33afd40cd3fd3cda9fd2fb2c4fd405fd40c9afd40dfd2fcfd406d320b5afa4fd40afd40c202230323fd16c33022fd3e2f7a,0xfd3f62fd3e3033fd40e03fd408511fd3e4fd303b50020c00b522b50e0fd04d0e1fd30400fd3ec0e190fd30520d4b020b590fd306fd40bfd40d1f1c1e2258fd30,0x7511813113311fd3d9d8fd3d915fd308215112fd309f301cac711c7c7fd30af3011c7e1fd409c7d2c7d2fd40fb06b0e0d26b0fd30c61188b0e0d211d015fd30d,0xb01511b0fd40ffd30e22006051090140e0112c711b01e1312c7c7d01fd30f1e48131fd41011811b01358fa5511fd16e610611fd41161d21d81d8fd4131d86b96,0x1fd312611b9e12311fd414d8]) c l5 n5
  have l6_19:=lSF2 r_d_6_19 809 r_x_5 (dH r_P 733 43 [0x1e05fd16d12121fd41115121252251e68131e0d8fd4131e2358fd313511fd415d812fd414fd41515fd314fd41651fa6060fd417fd16f631e20101e0510105825,0x1e0fd410fd41701e0fd170f301fd4186d2d23d8d2d2fd41ad2fd41b6b961fd31761188b9d2b0d211fd41cd21e1811b01fd418151fd41d1fd41e58f2b511b03b0,0xfd41f5fd41dfd31813fd410fd41a11fd41ef301c7c73fd420c7e2fd409c7e0d2fd41bf301e0c7c7fd31af3011c7c7d2fd4211b0fd41cfd3d015fd31bfd42251f,0xd421fd31c06fd423fd424006056110050611b90e01100d8fd423fd09a13c711d2fd424fd09bc71131fd414fd41c0b51fd3d01fd31f106b9fd4270fd428fd417f,0xd171fd09afd429fd42afd09afd42bfd42cfd429d8fd42dfd42efd42fd2fd41bfd09af9bfd09a1fd320fd09a1188fd3fcd2b0d211fd430d2d861d206611fd172f,0xd09bfd429fd09bf28fd429d2fd431d8fd413fd09bfd20bfd09bf28fd321fd09bf28f28fd432fd433fd3fdd823c7c7fd434d8fd432618fd435fd4360610fd433f,0xd20cfd3feb020690fd322b9fd437fd4082f1c0b5fd430fd434b50b50e0fd08d0100fd32300fd3eb0fd3ed0010bd00fd416fd4220b5511fd3240502c111b0b03c,0x110032fd4383b0e22b0b0d2b0b0fd34e31188b0e0d2113fd43893220040e190140e030e0d2032d23fd43a3fd43bfd43c22d8d82e13d8fd43d3e0fd20dfd34f33,0xafd3ffd8e030323fd173fd0b03e1fd43efd07788b0b01d2fd43ffd0b03fd440d2d2fd0b0fcafd350fd0b0bad2fd400d2e0fd43afd43e3030e0220300fd4410e2,0xfd4010e03fd442032fd43b2fd20ffd43c230fd402c2fd44300562fd443c4d3c4e0fd444c4fd445fd175c4c4fd1b9d3d3fd354c4c4b6d3c4d3c4d3d3f8811fd44,0x6060fd447fd177810101e0058051e0fd447105fd178fd3566c2fd44850e1602200c200511008c4fd448c4fd3f9c4c4fd449fd446c4c4d3c4d3fd179c4d3d3fd3,0x58c4c4b6d3d306b9fd44afd4470fd44bf5c806fd44cfd44d006806b9fd44e1fd17bfd44f0fd45000fd451fd452fd4530fd3ef06060e310e06d38faefd0b188b9,0xb9f12f12fd451fd0b1b9b9fd359fd0b1b6b6d3b98824b9e1f12f126010fd09dfd211b9fd3f0fd3fafd09dfd455b9b9c4fd3faf89fd09dfd44cfd44fd3d3fd452,0xfd09dfd35afd09dfd09dd3c4c4d3e1150fd3a5fd361]) c l5 n5
  have l6_20:=lSF2 r_d_6_20 809 r_x_5 (dH r_P 407 11 [0x15021d021fd3d19f610fd3d2050e1fd457b622a0ba00aafd3f10fd4570fd4030a0a06a0fd04d090e11e0010310fd08d1e30b60b60050011fd3d3090fd3630d4f,0xd3eb150fd3d4a9fd3642fd45b2b009fd3d515fd3668fd45bfd3d6a9fd3678fd45cfd45dfd3d7a9fa7fd45bfd45efd45f02fd3d80b5a9fd45cfd45efd46020b5a,0x9fd36bfd45dfd45ffd460fd3d915fd36c21d015fd36db012fd461fd462fd3da15fd36fb0fd463fd464fd3db15fd370fd461fd4630b5fd465fd3dc015fd4661fd,0x462fd4640b5fd465fd3db15fd37310fd08efd35e0051fd374050090fd3762050b021590fd377511b0fd40ffd3785112fd37951b0fd468fd37a512fd37b009904,0x449e13e1c499a3e0b7fd38122fd3810e0404002404e09d40d420900d4fd0b220f14b6d4fd0b2b2b390d4d4092fd0b4b400220e2b482dfb400fd3f300b4dffd,0xb5b400220011011211200b60e1f1fb62e13232c42b72a2a23232323232323e7ae3b23a9d3d391f1cf1c19f12f1299d32e132d3aad3d391d8d81b4b4b2322331,3415591817688]) c l5 n5
  have l6_21:=lSF2 r_d_6_21 809 r_x_5 (dH r_P 21 42 [0xd8135fd37dfd41dfd00efd41f13b4113d211d2d213]) c l5 n5
  have l6:=(LNa (LNa (LNa (LNa l6_0 l6_1) (LNa l6_2 (LNa l6_3 l6_4))) (LNa (LNa l6_5 (LNa l6_6 l6_7)) (LNa l6_8 (LNa l6_9 l6_10)))) (LNa (LNa (LNa l6_11 l6_12) (LNa l6_13 (LNa l6_14 l6_15))) (LNa (LNa l6_16 (LNa l6_17 l6_18)) (LNa l6_19 (LNa l6_20 l6_21)))))
  have n6:1351=r_d_6.length:=by decide +kernel
  have l7_0:=lSF2 r_d_7_0 1351 r_x_6 (dH r_P 2143 6 [0x5e03f525632f1b21e1343e0af2e3343535f3311b43442332f1baa522121212212212f2e12212f6652252251155225f5325b121e021212e9121f5422121f41f55,0xfd03ffd03ff4955655115f44511552115e2f335e0af535e03351e1211215151f1b115451f541153351e051e051e22115451f3411535135113113311521512212,0x112e1121f3422121f855225225211255225f5625fd0b721e022112e9121f3522121f57f42fd0b8fd0b8f585115115f4451e0552115535e1af565535351e25f59,0x1b41251e051e131e05b451f351153351199115500b202e15e10e15b1f1d1218121e02e11b101b1f4a5f67252fd043511552f2a5f3625b121e02112f2f202f5a2,0x22f68121f432f5b121f4b0e15e42115e0fd0baf675e000511b752e1c10f2b0e1f2a0070e25501101556115f7f5e00115e005e00f36550520f2f05b799b502e1,0x11300300f6800b7003001133b701e40151510115051f43115005112e5bc2e9b12e2f692edf3722fd0bc2ef50f382e2fd1600e23f2b010700221133550e1f3700,0x70e0f1b30f86225035503561e130e2f3800b40505011b40e099552e15252e200550e6500404402207505fd16240e2552e00b720b4b20b2552210011801155006,0xe058580e42a200c60022510501100aa0220525200a2020025250e3551e221e2010101e40f310e011251e6201f3101001152ef50fd16322b12ebfd1642e0f24f,0xd0c02ef60fac2e2f240e1552552522522525e025f6725225fd0c1252e25e2225fd16625fd0c1252e0552e8525fad22525fd168fd169fd0c2fd0c2fd16a15b151,0x5525e4225255f1d5252511552501052525e0225252e8f2a2e5fd0812ef90f872e8fd16c2f1d20e122b1b12e111552551b15e0252551fd16d15525250105e4225,0x252525e3225252522525e0f1d2bc525f365fd16625fd16efd16f55fd17055fd1712e05fd0c3050fa852525f535e0f565f3622522f375fd0c5252fd1642552fd1,0x72202fd1732022fd174525fd1752f88525fd1770e1221212e0f2f2e1fd0c6252e05fd178fd1792e1fd172fd0c62022112e0f5c00fd17b2202e2fd17c2faef89f,0xd17f12e101b105fd1662e1502201fd18012e20e12e102e102e1002e002e002e2020e0221212e0f5a2f242e15fd0c1fd0c1251212e0fd173f242e0022112f5c00,0xfd1812e0022022faf2e1f24f8af242ebf682e2fd0c72ef20fd17422fd0c72ef40cf2e2fd1840e1151e0211b11e121252255115112112121e1cf21210101e121e,0xb11152115f8b12121e02101fd1861511f541e1f351212525115251121121221122121e0fd18711fb015f6c15fd18a12182e01fb101fd18cfb256612121f4321,0x2f381fd0c9212fac5fad252fd0ca52f875fd17525fd0c921e0fd17c202faf2020e12ebf5b2e2f242ef00f8822f242ef50fd18e22f240e11e021e0b1151512121,0xe001fd18f121511f411e1f57121252511525112112212112211211fb311fd191151512181fb101fb4f8c2e056612121f4b212fd1601f24212f245fd168252fd0,0xcb52fd16c5fd17725f2421e0fae202f242020e1b50f55f4210b12120200d00e0fd1690520250fd0c510e1fa800f5c202f890f8a02021210fb10e9102e001b105,0xfd0c320115022fd195201f8e10220e1b50f49f580e1fd16a0e2fd17f0e61515e11515e205115521051b751556551511557551e05535210515e2050fd1665505e,0x1515521515e1b451515e0f31fad5e00505b4105112215805e0201e0023220010012200550e2505200b71212e0909130030e1b72202012e0100133b705500551,0x515501515e1151505e28505010513f5d22fd1980f6d0030e2f8700b4808550110e0bd1e15151e00115051fd16d1158501e150501e1217f7f255fd19ab7fd16e1,0x21255f44f44f7f2275850e07c6fd16f77552112402210010e1b7fd19b15565515115585fd19a5535010515e205e00fd1705505e135e525b75515250505e205e0,0xfd171550542b247fd172b710232019019022b703f6d221001330220e2fd1740033b70550055315565515115585fd19b5010515e005e005e00fd175551f15103,0xfd19c22030e088b455100130e0202b727fd162fd178b71551511552575115525410515e275e075c6fd17955b752b40fd17c50501515e1151505e025051155052,1069317]) c l6 n6
  have l7_1:=lSF2 r_d_7_1 1351 r_x_6 (dH r_P 1868 100 [0x1e05151e00115051fd1801158501e150501e221e7505152501e150521e101151e351e1f59131e15b71551f8b11525b71e25152531e2331e75fd19d1b4121e051,0xe3513115b451fd18711585353531e7b411315151f1b115b251fb011585b25f5d5fd19c1e4512151510115051f6c11585050501e3fd19d115115b41131e051e35,0x1f861e15b251fd18a11585b2505f151e155151515e20515150505e025051155112105105001e421e051510115051f2411585050501e1551515e10515150f245e,0x250511512511051051e0010ba1e001e30e0505001b40b48081e501bd1e501e35050e1138801e3b401e40131013101e155110e01b401e0521521212121e021b1,0x21221b1212252252251155225fd19e25b121e02112e8121f6e22121fd1a00e11515e1151505e225051155210510515565515115e026557551e05535210515e20,0x5e00fd19e55051e421e40115051f6e11585050501e4210ba1e001e30e0505001b40b48081e501bd1e521e15005388b41e5b4e01b4b41e42b4188110113101e1b,0x4e01b4b41e0443e0663c1007c12020272c1007344344c17c12272c17e0fb5f6ffd1a3fb6fd1a5f4c55f4dfb71e021212fb5530b4101b4b41b4f6fb0202b02fd1,0xa312101b41b4fb612211b4010b4b42292e002e6b0202b0202e6b02b02e2fb53112e1112f5e1e621fd1aa1e15f6e115618101b4101b41e081e0b41b458f6f5112,0x292e002e6b0202b0202e6b02b02e0fd1a53112e0fd1ab1e6f4e121e15fd1a0115618101f3b101ca1e081e0f3b1ca58f4c5110b51212d0012d015f4d211221215,0x1120b5fb7661212565f706f706fb8f716672723623312161551f21f2111221f70672272112551f21f2116e075f7056e0361eb336711fb861151e3271727231e3,0x331e3f21f211fd1b0f21f21fd1b1151521521212161e0612121f72212356256752115256f715661e0211272727272231216231216fd1b3f21f21fd1b41e361ef,0xc056561e156561e17b47b4131e2212121212121121121e1622323626363133613223232b7b72b7b7212a1e23211aa1e6a3f2115f215f8fb62f212a11a31e4f21,0x1e1f211e15fd1b6f215f2122b61e3f211e2f2111f21a11f2111b23fd1b73b2fb93fd1b9fd1ba3fd0ccb4b4fd0cc3e0afd1bbfbaa3e1b43b43b23b23a3a33b43b,0x43f903f913fd1bff733af92fd0ccb4fd0ccb4ab4f31aafd1c2fd1c3a12123f9023e023f93fd1c5939f603f603fbbfbc334242991f18f18112212332f60342249,0x91f18f1813f91349f6093e02282821bab22123e2fd1bf232323e023f18fd1c934fbb391931a11a2424242af18f18afd1caf18f18fbd992e182282e382828fbe2,0x8232932932e23323f7323323fd1cd93229493fbc93e1a42424242f95f18f18f741e23193a3191a1a1a13191319191313139e1119e03393f929e239349491bab2,0x212a3afd1c22a3a2af18fd1d0f18a9f189fbfc62f182a1f181e0af1812212aa29fd1d2f189f1822c611f18ae1fd1c3f18aaf181f18a1b0b08830f7f0e170710e,0x1221e022188022521120025100188330030e2f960e1228e022018212838088005868508f96008e02120828312186082208080800101033003010913035050701,0x9190090319101001212880e1fd1d4005220023101120052100100363fd1d5b088625063638306311081808fd1d6ab081212e283580fd1d48856122882318162e,0x808fd1d788fd1d533a88b08b081a1aa8aa131933500519913931fd0cd11933773fd0cd83a1ab088121a101803fd1d8b0183]) c l6 n6
  have l7_2:=lSF2 r_d_7_2 1351 r_x_6 (dH r_P 1648 68 [0x882820fd043118e0038e02e38fd1d988fd1d8311b08b08b23fd1da33b232283b20800118008113883113e1b4b4aa362fd1dbb08802fd1dcb011f70f60fb8fbb2,0x2300db2fd1dd113e07336f71633fbc300fd1d52320202fd1db300fd1de3e0433fd1d83fd1dc2232fc03773f393fd1e13f7533fd1e3f97a1fc1633808313f39fc,0x262380813fd1e1fd1e7608833fc311f466018013808131fd1b0fd1ca28280d0121fd1dd2132882212f3a123fd1b1fbd18b12128228e2382233580b1125212288,0x2318162808fc42288fd1de33a88b08b08f98f168825bc820fd0cf511881f72188fbe3808380882e28fd1ed2288fc0311b08b08fd1eef16188fd1ef1868e2228f,0xd1f088256820fd0ca51138083808221818838388f3931e088fd1f11868e1fc52288256820fd0cb51138083808221818838388f75311b50fd1b3f9528280f9882,0xfd1eea3fd1e328288228312fd1f382b50fd1b4f74f97113fc61e431e2831500511300fd0cd131e038282232232232e038b228238282322328823e7223232b7b7,0x2b7b72a2a22382812828ae118b281b238b28e011b2fd0cc838318b21131318b21b281b2313fd1da1e1388b43fc13fd1e71fc3fd1ef31fc6b28b2818b211f76fc,0x71f761a3808a130883fc7101a28821f8ffbff162828fd1b6fd1d20dbf161e05050e2f770040e020201011500110e0422550030550e1221e02120030e0f770050,0xf3d50601140420220202031210600110e332f2921e23e3b43b7e032332f293311aa31b131c1305031fc9fd1fb313135315dd030fd1fc31311f4711b411331f2,0x91e25005b288b21e3f1b11b21f291e1f4ff50f781b2b211660053c1313f79f993f4f313c135fd1fc53f4f553343e0131c1c133f793c1fcd33b43442332fd204c,0xaca01153160603ddf793f5061e0513dd1f7934422caca3dd5fc9353f503343e0dd33433b431322b1165fd1fb0f3d03564224321f7816211f9a00fd20723f2e32,0x43e0131b1b13343f99fcd3311b43442332f783fd208caca11211213ba1f2913e11b731e23166003513c1f7a3f9b1322c11e00014224321f9b112105110013343,0xe1c1c133c1fd20b33b433fd20cb5010f796634343e10f7703f99fcd330f3d03f7afd20b300fd20d4336633c1232c12c1343443fca3fd20f3fd21055fd211f7b1,0x139060f4f101fd20c31fca32060fd204101f9b31fd20f121233b531001422421126115100134b53e1b531b501310f50c712323135601e14224321ca162f9a00c,0xa1123f663243e3b11b1b11334fd20d31143443fd2132332cacafd2141e131e121121fd2151e15f2511561818101f78101fd21315f541e08311358fca51e5211f,0xd216121e15fd0d211561818101fd208101ca15f411e08311358fd2105110b5101f9af5521d015fd211211fd217011251120b50fd214f49f7b1e971e2f471ef20,0x525353531131e072721e6db006fd2181136e03622f7c33676647766363636f9c006fd21b006fd21c00655fd21dfd21e11f9c06b015fd21b0b0610115066061fd,0x21821b0101d00512011b051e62585115f7c51181811811b01b01b0101b0101fd21ff2622b061212e0b036b050b0fd2205660f9c611b06b02b02b0b02b031216b,0x1166b0611b000fd22112215005022b020161023110e12266220060e011b000110e0]) c l6 n6
  have l7_3:=lSF2 r_d_7_3 1351 r_x_6 (dH r_P 1506 93 [0x22b06e01b0b1212b0b022336b05011fd21c611b06b02b02b0b02b031216b06b01166b000fd22211fd223f26fd21f15fd21d21b0101fd22305112011b0fd21e2e,0x13232e03224c42b72a2a2b02b02233b02b02b02b02b022b03e7b0ba2b023b02b02ae112120e3fd2200072022031210e0105110011212660060e2722021125110,0x10010e011b01f26f26b01101db01521521212121e0212121b1212252252251155225625621e02112e812162212160e116363636e0003620202326003663622c1,0x363c2c236363655fd224fd225110b51212d015fd22421122151120b5fd2251e6058055115118112101e131e1601210101e3213ba3e0131731331131e33163109,0xfd226331311621606031e061e15f341e081e031e03115f3d115612181e26112101fd22858fd226511811331131e1b41213ba31e031e13e21b4e031e431e431e0,0x5f44fd229551fd22a115f441125113131fd229621b01fd22bb01361e05fd22a1e081161e021fd22c11b01b0158fd22b51181b01b0163102fd22d31fd229632b0,0x1fd22eb011300db2fd0533fd22f116634343e000fd226300fd22d300fd2304336363fd22b232fd22e2fd231334e03fd2323fd2333fd23455fd235f9e11c19331,0x1331fd232c12310131fd233012dd0113313321210d021fd0411fd22f21521121212511b11e25f851e081e131e133151512181e261101fd2371258fd23051181,0x3113311fd238f271151518181e0b0101b010115fd0b71e081e1fd23911258fd23151181b01b01fd23af271e3b11e08121fd23b11515181813101310115f351e0,0x8311358fd23251e681fd23c1211515181813101310115f571e08311358fd23451121210fd238f4221fd23a15fd235212112125112f58f9e2112121f2721210db,0x21fd053f271e1291155110e1225252e00200550e11001100110fd23d115500fd23e05050e015215218181e20131b1013fd23f5fd240850fd241511550bc5605b,0x101e08118fd242808fd243808b0fd244101f9fb0fd246101fd2470e1151551515e0fd23e5fd0bafd2405e00511550521051cb512218855201e0023290010010e,0x1fd24100550e1500fd242505200cb1e02121130030e1fd24400cb22020620092100133cb01e801e7505051f9f11585050501e1633208fd248fd2498b01288460,0x631221856880fd241511281618232208fd24a8082211228788fd24871e1fd24b8fd24c8b08b080014101b2b280081fd24d1b277fd24bf081188b0cbcbb0b21e4,0x2015005388b41e30113101e13e01b4b4112e11e10e370070030fd24e1010fd24f1101b10e0fd25013003fd0d677fd0d63113301e000130303110e210fd25101b,0x13113fd25200710013fd253101fd2541e200130e13110110103e1030e532e1b10fd2510030e12f2a201170e41100fd255002fd2528b7f087b27b22e10e177001,0xe100b7b22e1ba0fd2530e133b70b701e401ba01e1010ba1010fd2540e01b201e2012e1ba0fd24e0e17001e201ba01]) c l6 n6
  have l7_4:=lSF2 r_d_7_4 1351 r_x_6 (dH r_P 1817 17 [0x1e00101210fd24f0e01701e201001e02e1b10fd2500070e21e03213104b4101b0fd2568407427898408fd24188202fd043557fd256118e02282882e0808fd257,0x8820828755fd2588fd2598b08b0840504b40fd258cb1300c144fd2483663e3c100fd25ac1fd1d8300320f2a02c1fcefd25cfd256fd25dfd25efd25ffa0fd261f,0xa155fd263fcf1e03134fd24931fd25c301fd25d53e001fd25e300fd25f1b0301fa00e12e1aa00731131131373e0b51214fd23d4131321310331601b51063012c,0xa231b15601e1fd24a22ca2112200311b10f4a0b1b1fd1d9001b1b11cafd0d7fd257fd25afd0d711fd265cafd266fd267ca11cafd268fd269ca00201e03700119,0xb10fd23f039372272332e0b100ca37fce311773fd26a3cafd242413124fd24b2f2f31fd26b5fd258b02105fd2561b00420b0fd24341be1fd24a4fd24cbefd265,0xf5a13751fd259b0009b00fd2440b093b022b02b062e0b000fd26620f6802b0e12002b03b0e1fd25d311b0e111b0fd26c1e6b01fd26d1e15f9f1156181813101f,0xd26715f431e08101e0fd26a58fd25e511009b00fd2460b093b022b02b0b02e0b000ca20f5b02b0b02002b03b0b0fd261311b0e0fd26e1e4fd26f1b01e15fd247,0x1156181813110bb11cafd26815f4b1e08101e0ca58fa15110b510120fd269001d015fd263b01f0010511b00b50fcf72fd24d21b777b232e10033701e13b21013,0x1fd26b717cb04121413f29322fd2700fd2711e20e3b40b40110e01fcc010e220010e1c3330e022070e43e00e030022020070700470e030fd27230fd2730060f,0xd2740e8202020200fd2750e0c30013fd276fd2770303010105050e2fd27200b40101150e112129090e2fd2730040420200302030130699100166001012120312,0x125050e2fd274007202551001e121e30ba1e0010505001b40b48081e301fd27810e1c3001012120e37202002031210fd27800323fd27903fd27a0110e0b45500,0x3030550e112210e02242312991001309090e040e0301212660012210e0227551001605050e310012210e022721120030e413103fd27b033013010e0883011501,0x10e0bd1030030e222b020210ba2120330030091901a1140a20242020120232030230fd27c0e5991e201e7031e90360e01151e3201720210010e1151e001e30fd,0x27d1e2010505001b20b28081e301bb122d03001012120d020230e051015210e1707202d02020020312101202d001010e211006052102e000b102230e0502fd08,0x152bc01170780800b00fd27f1010fd28000110e1fd2810e0bb03fd2820322fd2830fd2840022101030e030e0fd27200502f87526011b40b4808110e1fd2850e0,0xbd092202e7b0202b0fd27f202393229429393290fd27393003a2e1442042420223023623023fd2860e11161161521521212162123162123152152121212121fd,0x280212356250750fd2745601e0720272020e13fd2870010601fd2880f632e1101030e030e0502fd16c526011f3b0f3b8081100fd28a0e0bb022330010b12120d,0xfd2812020330e0500b1522100707202720200203121062030230fd28a0e010e122d02202e432e03d0fd2552023d0fd2812023e02207203200fd275030e03fd,0x28bb122012e1772072720223023fd28523023fd28c0e11013101313131e2013003030a0a03110e01130303110e23113700b433101fd28d1e0010ba101e50fd28,0xd1e0010e05050b40b400b41e30a3191a1319101010191913131910139e60909e14490499301ef8031e361ef2050505050700b40e1220e1b7770e0b7b7b2040b8,0xe12cbb480b6fd28e]) c l6 n6
  have l7_5:=lSF2 r_d_7_5 1351 r_x_6 (dH r_P 2144 83 [0xb4b232b4b2b2b4cb11b4b40e1b4b400880088b4b4770a01c5f081212e03030e22112e10022b7b72fd28e1e2010e0505001b40b4808121e00ba1ea01fd28f1022,0xe12120e022b7702207007c4022020b7202210010e0b41801100b4b2b2b4b20cbb40e1880e010e412210e27201fd28f10232e17b7022020b7202207001122b20,0xfd290007b70e310010e0b4221801100b2b4b40e0b4b20880b20cb0e1b4b21b41b2b4b2221313e0b2b45050e0b4b400b21181001001e0210ba1e0010e0505001b,0x40b48081e501bd1ef2031ee31e1525050501131e0b72021e50223003030022a23020e13202e63202322020320e1223232b7b720b7233bd0e01101e10110b7112,0x101e1bd211a013301131e031e0b11013121b71e021e1311031131331101e0b41213fd2911e0313e0535331b4e08381e531fd2921e0b411331baba1e0f291f29f,0xd276fd2795f5d5fd27bfd2821b2e08b281e5fd2931fd29413ba213fd2701e1fd2951e0fd2911e0ba10131b01b2101b01e7ba1e0fd2705050fd277fd27afd2831,0xb28b28b2b21e9ba3101030fd2710e5b40b400b0221e40e01ba0e0fd296110131b01b01bab01b0ba1ba013fd2711e130b00b0030e210fd28401bab0e1cbcb00cb,0xb01001b0301e10011001e1010101e000100f3101101e401e10e0f311101e101e001101101e001e1210ba1e0010fcc0e01fd298110e1b40b400b41e20bd0e01e1,0x3fd29322fd2950fd296101030e4b40b400b41e0a01130100fd2990bd00a0a001e1fd29211fd29410131b41fd0b43e01013131310133030e2fd28e00b41212121,0x21321231ba21231e1322020320e1103afd29a03132e177207212012301e102110010223003030022a23020e13202e63202322020320e12e177207223023bd10b,0xa21203009090c60c6202001120301e10101e00012219009022c62a1e100a0e0c60a0e01e0001ef2031ee31e13220e21131fd29b1e172021e6221122100303002,0x2a001e13113121212121bd21231212121212123220e272021e001e3031e303015050b62021101e101e55005022b61101e10110110101e221e30ba1e001050500,0x1b20b28081e301bb11212121e0211b1112e2fd0bc1b1212e0112ef30121fd2982e0fd29a1122112fd29b22121fd29c1e00e12fd28b2e0fd29d2230033003e700,0x303a30303030e2a0a03030e23e1700b433003fd2990303e01e130e2fd29e0070201170e01e02911550e122f44f44005252e090e0550e1c1fd229001010505010,0x110e0fd29f0e2550015215218181b11e0fd22a1b1013fd29e1b1013fd2a05fd2a1850fd2a251155025f1d05b101e08118fd2a3808fd2a4808b0fd2a5101fd2a6,0xb0fd2a7101fd2a80e11515e175115505115525610515e0b5fd2a155b5512218855211200291001f44f440e1fd2a20e17050fd2a35250cb1e021233001130030e,0x1fd2a500b522020329200100133cb01e801e6011500551fd2a611585050501e17e1b0b0110e177117022117070fd2a900b7b2118891e050e27f44f4400b40585,0x8b00e2fd2aa0055090017fd2ab482880b0108238b50221212118e0227875868508fd2a28808fd2aafd2ab71e121124822fd2ac8088080b08b0810010e01e00e0,0x8800b2b20070fd2a900c4c40880b00cb00660310135050e2fd2ad00c9808006031010155100113010e088b501165510016603605050e215b11561818161e0610,0x131b1013fd2ae56850b9511550fd2ad5601e08118b9808b98086310166fd2af10160e112125050e2fd2b0004202002031210155100112210e022421125510013,0x5050e215215212121e22121b12123532594511550fd2b05301e021124202420223121623121fd2b10e23fd25100fd29e0e0700220e03b0b0110030e01170e2f,0xd252220b7b2b27e02277b2b7b2f081177b0b000770e122070e27fd2a90e1880700b0b0007b703fd2530e0b703fd2712200b01e00033b701e131fd0dafd254011,0xb2101e20110e01b208894880fd2a28e124288fd2aa288b98824228080225500118e0220805508080808]) c l6 n6
  have l7_6:=lSF2 r_d_7_6 1351 r_x_6 (dH r_P 1642 98 [0x3f2b0e07002200b0b01100fd2b20e2c1040fd2ab006fd2ad003fd2b00e02020e0bc0e1c1fd22b00300220fd2b200fd2b30e4550011fd29f41214c94fd2b30b5,0xb1fd22c00102120310b110b50e050601e3fd2ac202fd2b40e0203121060e22001103900fd2a000930227203fd2ae0023220e121b0b0001130e01170e2fd2a342,0xb9427050b0fd2a441be1fd2acb94befd2b47510b00b0900fd2a50093022b00b0fd284220e122b0b00220e0b000b00011b0e0011001131e15fd2a611561818101,0x101e20101e20105805110b0900fd2a70093022b020b0fd2b50023220e122b0b00220e0b00e011b00e01e2fd2b61e061e15fd2a8115618181010101e00101e20,0x1058051103f7f0e07002200b0b0110e222020e010e130e4223202022030e110e01101121a2020020230e732202e732023fd2b72023e02207203200bc06003020,0x12e17202720223023fd2b823023fd2b90e13fd2ba1013300310130e3fd2b8003880105110010024102200227fd2bb2e077b7b72e0b7b72fd2bc1b41b2b4b2b2b,0x42213015005331801100133b4b4fd2bcb41f0ffd2bdf0f300db2fd0dc3fd2befd2bf1100343736633c13f0ff0f300fd2c073303020202fd2c137e13e0fd2c2fd,0x2c33fd2c43fd2c533fd2c6fd2c7a1350e013fd2bdfd2c2f4f33fd2c833005e100b431010fd05733fd2bd3fd2befd2c333b4b4f11f1132501fd2c41e420150053,0x88b41e30113101e131b4b40115310600fd2bd32f5033fd2c9fd2ca361e0513b51fd2bd3b4b4f11f1100533500b43fd0dd33b4331f001212020027300a2233511,0x5722721121001130652133773fd2cbaf001fd2cc061001300fd2cb0fcc313fd2be1f11e11e2fd2cd11015005388b21e30113101e131b2b20b521210d021fd0de,0x1fd2bf213f00ca121231f00b1212020f69027300f00223e0560a11572272112100b12237fd2c033a773fd2ce3f00fd2cff0000530fd2b7035bc3887b011b0112,0x33020f00b10fd0bc0277002237fd2c1311773fd2d03f00fd2d1f001f78133fd2d2fd2d3322fd2d4fd2d500530fd2b80356388b411300fd2ce20f3802b431010f,0xd2d033b43fd2c2fd2c33311b4b4f11f111fd2d613fd2d4fd2d72200530fd2b90356388f3b11300f0020fd16002f3b31010f0033f3bfd2c5311f3bf3b0b520210,0xfd2cf020fd2d1a3fd2c62fd2d4f00ca0231fd2d820b50fd2c71e431e43110150053b43b4110113101133b4b422771fd2bbfd2d9b7b2b2100b7fd2dab27007722,0xfd2dbb700b34e0007fd2d9c67e0b7b723181b2fd2bc31b4b2fd2dab2b4b4b232b4b2b4b41b2181b488b4e01b41b2b4b4b2b4e4fd2dab4f11f11b27e02277b2b7,0xb2f081177b0b07e1fd2d97810200fd2db2b4015005b488b41e7011b41e001e1b4e01b4b4121e12810200fd2dab422880101b4b4fd2dab4f11f11b2b4b4b2b2b4,0x8800b4b4b2b4e02207fd2900e07fd2a90e1880700b0b0007b7880101b4b4fd2dbb422f31f310088b4b200b4b4b2b4b2b4e1b213321f29101e13f471e3b4121,0x1e25335388b41e30113101e13e01b4b41e43ba11b4113fd2dc15fd2bafd19c5b288b21e3011b2101e1fd2c8fd2c9fd2d21b2b211500501fd2cafd2d332a1013,0x1f111e2a01e2011a1e3af111f11fd2ddf31f111f111e131010fccf111e5a11fd2def11f11f31f111e4011a11011a11fcc11f1111f1121151210b5f00fd2dd1e2,0x2015005a88b21e3011a101e1f001b2b210150db21fd0dcf001fd2de210011212004322a3100141142112e010013e0fd2df]) c l6 n6
  have l7_7:=lSF2 r_d_7_7 1351 r_x_6 (dH r_P 2350 33 [0x122110010114201e00232210012200fd2e00e12ef00fd2e12ef00fd2e02212ef30fd2e22e2fd2e3fd2e4fd05afd05afd2e53df131df220e1b43a318016115fd2,0xdf00310013afd2e23300da822804f032882990e1400490090e1440e72100f3e0010e44100c40e612210e04241299100199004e00401f1510d6d60f054013010e,0xb50010010b40020292e60232023922929929090903afd2e693032e1442042a20223023fd2e720230e19900f030070e04e00e040bc0e8220a700b4004e00e040,0xbc0049090e3909df0e81190910e199b499b49b4df9700b4b44929b424fd2e67fd2e800b4799494944fa290494944bc996944fd2ea90949409dffd2eb949e0494,0x9dffd2ec0da40e24fa8904940e7b300fa200dfdf99dc0dc0e5b4dfdfb499df0fd2ed1010130fd2e70e1508500b200fd2eb00b40e06068580e3110e0bd100822,0x804cd208b98024990e2404040404090490e4440e72101b0fd2ee0010f3e0e5f3efd2ef0e4410e5fa300c4c40e11b4010e0c9043001001c9c90e1fd2f100c4c40,0xe222b00e04041990e5fd2f200440e340f3e0e5f3efd2f30e1220c80e2110e0110011fd0e300700dafd2f400da0040e1400c20e5fd2f50e27202fd2eedafa3da0,0xc2fd2f104fd2f2044010e0b1744747c24fd256007fd2f6fd2f7007fd2f844da4fd2f94daf7e004dadafd2fb004da4fd2fc00c2fd2fd4fd2fe00c2fd2ff0fd300,0xe0fd3014232c4fd2ef42c4429944c44744fd2f34fd2f4fd2f94e0c40e0460e270e1f7e00c4c44040fa40012210e0404fd2ed9910019090e0fd2fc004e00fa40,0x4004413010e0f05001001c9c9c4c4400b40e1fd2fd0e1b4df0b4101399101350580e15880e01001b40e0820e37004040e1660e14624626e04944fd2f326494f,0xd2f392e155f7df7d644600b30e0cdbc0e3700b30e040e27664040fd3030090402034090092202202299004e00fd3030040d60f150d6d66640e0b208060e1b400,0x880e3b4002902933299209090790792e60272072772272b727fd3042027e020722b702c7fd305202c70e146e1452526224644fd2f4494929645252f7d22f7db7,0x46252524426fd069f7df7dfd069fd306f7d550cdbc0ea7fd0e40070070fd3046640fd0e400fd0e400fd307040fd30800400b940b80e5fd3090e1220340e11a90,0x911290ab02020220b74e00fd308004202022040202420420e499b90b9b96640808b900b90fd30aa0060e0110e0118011808b400b40fd30500b98080880e7b590,0x90e1fd2f50022fd0e50f0cfd3060220f0c0fd30900fd0e5020420e4490e282e008f3f88f6a2fd2e102fd0cf8557fd2f6118e02282882808fd30b228e6087208,0x27755fd30c8f048b08b08fd30df048f6afd30e0fd30f8f6abcbc088b000fd2e80fd2f7001800b18e608fd3107e088f808fa58f80fd312808f80bef04808f04b0,0xfd313808fd314b0f04808f040fa600f04022902293329920970fd2f8907a207972e6027e0bc2272fd31627fd3172027e0f04fd318207272fd31902c7fd31a2f0,0x402c7f040e15245625e26656252456252452252565244944fd2f99424955655452525fa5252fd316245256245256fd31bf7df7dfd31c0404044cdbc0f7e46040,0x4004fa20f7e040e1fd31d7fd31e747b94fd25807077fd30cfd312007fd3174b96b964e1fd31ffd32000fd321fd32244fd323fd324004b9fd3254fd32600b9fd3,0x270fd3280e0fd3290404044046040400fd2ea0fd2fb0e04004fd32a7be747b94fd259007f04f0407077f04fd3184b96b964fd32bfd32000befd32c4e1fd32d00,0xb9fd32e44f04fd32f004b9f040fd33000f04002e199332949420940fd2fc90a20942e5b0202b0fd313202fd31922424244fd323fd324204244fd32d2024e0b92,0x4024fd3310e18b4b980b988b988b98688684e08b908b9fd3328b4fd2e20fd0ca86e000fd2eb0fd2fd001800b98e208b48fd31408b4fd31ab9fd325808b9b9fd3,0x2e808b90e22e1993329920940fd2fe904a204942e5b0202b0f04202f042242424fd3262024e0f04fd32f2042424024fd33344b90e18df808e2688688b908b9fd,0x3344e08dffd2e30fd0cb86e000fd2ec0fd2ff001800b98e208f3b8f0408f3bf04b9fd327808b9b9f04808b90e1fd2e400b5090400f3f90e1fd3000e18282fd30,0xd0fa600f0cfd31bf0c0fd32020204f0c0fd32800f0c0fd330002048280b90eb1909408228002420f0bfd335208b980240e1fd2e500b50e1fd3010e1f0bfd31cf,0xb0fd3290e9a5953f7d5fd336959fd3375f7daf7d40504b4fd31dcb04b340457fd31ecb0e470740c9c94040e240fd3380e19430940090e0fa4904cb00b790944,0x9040900fd30300fd32300469940e39099440940fa49e04949090990b7094cbb7cbb79449fd06100b790fd338940949e04904fd308fd324940494e069fd06100,0xfd0619094b30b3b30f05554040e0f056050e2f050b4505f050e1fd32500b4012210e0b521120119100100f040e3904020b50e122022022090e1fd0eafd3360e5,0x9be6050e2ce505bece0e2f040055090e1]) c l6 n6
  have l7_8:=lSF2 r_d_7_8 1351 r_x_6 (dH r_P 1499 10 [0x12210e0b52112190110010e3f0400fd0ebfd3370e1632208fd339fd33a8b012202c10fd0ec0e1fd33b0070e25501101100c144fd3393663c1003e02c100fd33c,0xc1fd1dc0030fd33b03c1fd33dfd33efd33ffd340fd341fd342fd343fd344fd34555fd346fd3471e03124fd33a31fd33e2101b0fd33f201fd34053033001fd341,0x200fd3421b0301fd343330030fd33b020230e072027004002020230fd34830f3d0060fd3490e3f1d0e7f100e0c303fd34a02fd34b0ba0030e2fd34800b480855,0x110e0fd34c166001012120312125050e2fd3490072025510010e1c30e132020e37202002030230fd34c0017fd34d482280b016610135050e2fd34e00c980800,0x603101015510010c1040fd34d006fd34e003f3d0030020e1c1fd22e0e130e0fd34f0e4550011fd29f2c94b4fd34f2300db2fd0ee32fd350fd351af1af1aaa003,0x4373663300c13c1300c17300320230fd352372723fd353232323fd354fd3553fd35633fd357fd358af1af1aa33510e0fd3532100fd3541f9b133fd3593200100,0x1388b41051100100b4300fd0ef33fd350fd355331c12f1a2fd35a2db112c130dbfd0eef1a2ecbc2e512ebfd2b222fd35b2ef30fd35c2e2fd35dfd35ef1af1afd,0x35f1fd360133fd36122001001388b41051100100b4300a33afd35c3311fd2f3440fd36240fd363fd364b56b5b544c8c80e3fd365fd3661f3efd3676fa70e1300,0xfd369fd36afd3620fd3650fa70fd36b0cf00fd36cfd36d31fa7fd36efd36ffa70f150f150e110e0fd2bdfd3660e02f3efd370f150e1300fd371fd372fd3630e0,0xf150e0fd373fd3741f15fd375fd37600f150e2100fd3640e0300dbfd377116004fd2f4fd378114db00db0fd379fd37ad1d1db00db0fd37bfd37cfd37df32c8c8,0xf32f32c822f32c8c87c8c80e1f321c8c8f3211c8c800dac8c84fd37efd37f4c8c8c2c8c8f32c8c8f32fd380c8fd381c8e1dafd3826300dbfd383300fd0f1fd38,0x41122fd0f100300fd385fd386fd3790fd37e0fd0f1004fd3830fd3870cf300fd0f10e7fd3880e010e01a00a0100fd389c13600dbfd383fa9006fd38a11fd38bf,0xd38cfd3830f250f25600fa90e0fd2be0afa900fa900fd37f0fa900c20e5fd38d0e010e0110110100dafd38e300dbf25300fd0f3fd390aa22fd0f300300fd391f,0xd392fd37b0fd0f300400f250300fd0f30e7fd3930e5a00a0e1fd394c1600dbf25f81006fd39511fd396fd39700f250600f810e0fd350f8100f8100fd37c0f810,0xc20e5fd3980e010e0110110100d700fd2bfdb0fd37a00f19fd3800db0e0fd3840fd38800fd38a0fd38d0e3bb00bc0e4c30e0db00d7f19d7fd1ddd7fd218d7fd,0x22fd700fd399d700fd351d7db00c3d7fd377f19fd378f19fd39a00f19fd37dfd38100fd2f5f19d7db00c3d7fd39bfd39c00fd39dfd39efd390fd39300fd395fd,0x398d700d70bbce00c300db00c300db00c144fd39f3663c100fd3a0c1c10fd0810c1fd3a1fd3a233c1fd05fc1fc0c1f7cc1fd231c100fd2c1c120fd08102fd352,0xfd35b3003c3fd3a3fd3a4fd2f6fd3a5fd3a6fd3a7fd3a8c3c355fd3a9c3fd3aac3c3c111c31c1fd05fc1fd3abc1fd3acc1fd3adc100fd3aec10fd0810fd3b0fd,0x3b1c3fd3a3c3fd3b2fd05ffd3b3fd05ffd3b400fd05ffd3b5fd3b600fd2f7fd05fc300fd05ffd3b7fd3b800fd3b9fd3bafd3bbfd3bc00fd3bdfd3bec3c300c3c,0x30bcbc0fd3bfc3fd3c000c30c30fd3c1b1b100c3010034373663300fd3c22320101fd3c33c17373e2fce003fd33d20202323c3fd3a30307e13fd3c43fd3c53c3,0x33c3c3a137373e200fd3c632002fd3c7c3fd3a3bc37fd3c83fd3c9007fd3cafd3cb00fd2f87c3fd3cc00c373fd3cd00fd3cefd3cf3fd3d000fd3d1fd3d23c300,0xc3c30330c30e0c30c30e0a3e322fd3b23663e000c2300c2300c24663443c23c23c299fd3d3fd3d4a16364636e0004600460046422fd3b3fd3c866464fd3d54e0,0xfd3d6fd2f946464655fd3d7fd3d811c13c137722fd3b4fd3c90036634e2fd3d900fd3da4004da0da0f7e4fd3dbfd3dc4fd3ddfd3defd3dffd3e0fd3e144fd3e2,0xfd3e3f06d1]) c l6 n6
  have l7_9:=lSF2 r_d_7_9 1351 r_x_6 (dH r_P 2213 74 [0x30c10da006fd3e4003fd3e50e160e0da0e372200dafd3d50040da0fd3e60e140fd3e70e9c13c13fd33e7fd34f7fd3b5fd3ca003663da004e0fd3e800fd3e900,0x40da0fa34fd3eafd3eb4fd3ecfd3edc24c2fd3eefd3effd3f0fd3f144fd3f2fd3f3fd3f4c8c8f32fd3f572fd3f672744747c24fd25c7fd2b37fd3a4fd3b6c8c8,0x7fd3cbdafa3da4c2c24dadabc464fd3f7f82c8c8fd3f8b64e1da4dadafd3e64dac8c844fd3f9c24c2fd3fa4fd3fbc8c8c2fd3fcfd3fdfd3fec8c8fd3fffd4000,0x30c10da006fd401003f3d0040e3fd33f00700dafd3d600da0fa3040da0e140fd40200c20fd4030e7c13c1322c377c3fd3cc003663fd3d900fd404f82fd3e8f82,0xf2001fd4054400da0da0fd2fb4004fd406fd407fd408fd4094c3fd40a4c344fd40bc3fd40cc3c3fd40dc3f82c3f203e522fd3b73343da43fd40e334434e1006,0xe2300fd40f6006fd410fd411300fd412300fd41399fd414fd415a1fb5343e2fd25d003fd34002032fd3a5fd3b8003fd3cd34fd4164fd4173fd3dbfd3dc00fd3e,0x74fd3eafd3f900fd2fc4fd406004fd410fd411cffd418fd419cfcf3fd41a00fd41bfd41c0330fd41d0e0fd41e0f090e0a0322c100300c20c200460e260cf0055,0xe5110e2303040403de0e722004040e060e2990e01663fd41f66c1fd420646c20063633600fd421fca66fd2323322fd3b9fd3cec266c2e06fd410fd411060fd4,0x22006fd42300655fd424fd425116fd426fd4276fd428fd4296c26c2fd410fd411defd42af25f3df256fd42b00fd42cfd42df6fc2c2f39fd25e0fd2720fd2c2fd,0x2c3fd3410f870fd353fd35cfd3a6fd3ba00fd3c4fd3cffd3dd00c2fd3ebfd3fa00fd2fdc2fd40700c20660fd42e0e0fd42f0f170e013e522fd3bb3343da43fd4,0x303344344003006e0300fd431300fd4226006fd432f25300fd43499fd435fd436aafd1a3343e2fd25f003fd34202032fd3a7fd3bc003fd3d034fd4374fd4383f,0xd3de004fd3ecfd3ed00fd4024fd4080043de00fd422cffd432f25cf3f3d00fd439fd43a0330fd43b0e0fd43c0fd43d0e0a03c100300c20c20040060e060cf005,0x50030e1110e1663fd43e66c1fd43f646c200600363600fd440fd20f66fd23333fd3bdfd3d1c266c2e0fd4120066fd432f25060fd44100655fd442fd443116fd4,0x44fd4456fd446fd4476c26c26cf00fd412defd432f25f3d6fd44800fd449fd44afb6c2c2fd1e1fa000fd2c4fd3430fd3480fd354fd355fd3a8fd3be00fd3c5fd,0x3d2fd3df00c2fd3eefd3ef00fd403c2fd40900c20660fd44b0e0fd44c0fd44d0e013e522c33344334434e100300fd44e300fd44f66300fd423300fd4416006c3,0xfd45099c3c3a1fd1a5343e2fd261003fd34402032c3c3003c33443fd3e0004fd3f0fd3fb00fd2fe4c3fd40a00c343fd41a00fd451fd4523f3d00fd453fd454c3,0xfd450c30330c30e0c30c30e0a636c1646c200600fd455600fd45663fd21066fd23422c3c3c266c2e0fd413006fd4340066c3fd45006055c3c3116fd4576fd458,0x6c26c26fd42b00fd459fd45a6fd44800fd45bfd45cc3fd450c3f4cc2c2f75fa100fd2c5fd3450fd16c0fd356fd35dc3c300c3c3fd3e100c2fd3f1fd3fc00fd2f,0xfc2c300c20660c30e0c30c30e01c1003fd26300fd2c60fd35efd3a90fd3bf00fd3d9004fd3e200f19fd3fd0fd40b030fd41a0060fd42bfd4140fd41d00fd4240,0xfd42e0e5bb0e3c30e0fd45d0e1f4df19f19fd1e3fd211fd21dfd224fd235fd45e00fd45ffd34600fd357c3fd3aac3fd3c000c3e0fd3d3f19fd3d7f19fd46000f,0x19fd3f2fd3fe00fd300f19c3fd40c00c3f19fd461fd46200fd463fd464fd435fd43b00fd442fd44bc3c300c3c30bbce0fd45dc300c300db030c1040fd465006f,0xd466003fd4670e160e0100fcf00fd2c70fd35f00fd3e300fd060fd3ff0fd4150fd41e00fd4250fd42f0e5fd45d0e0c300fd0c30e0fd4680fd4690fd0600fd46a,0xfd46bfd46c0fd46dfd46e060e0bc0fd45dc3fb7fd060fd060f97f7bfd21efd225f9efd34700fd358c3c300c3c3fd3d4fd060fd3d8fd060fd3f3fd40000fd301,0xfd060c300fd060fd436fd43c00fd443fd44cc3c300c3c30fd46f00c30c1003101ac10fd3c100fd3e8004fd3f400b6fd40d0e030f3d0060fd448a0fd43d1010fd,0x44d0e1c30e060e3fd46f0e3c300113fd47024c44fd3d544c43fd47092c44fd2f3fd3d64c44fd362fd3db90e1f059b02b0299004fd3624fd379fd3dc440046994,0xe02040fa424f05f01d4d4f0144fd3ddb400fd3de9004b2944fd3dfb40e510e1f3efd47000f3e0e6660b4101b45050e2fd3e400c980860e060310101551001b02,0x29090e2fd3e5003342020020302306990e6410e470e1fd3e600c4c4004040fd47300900904049920e03b02020e1fd3e7004e00fd473202040e2fd365fd3ea49,0x20e0f0594fd366fd3eb800fd363fd3ec200f059b02b029020e0949fd3634fd37bfd3ed440024624092a00a44004f054fd364fd3ee800c9c91c913c9c9f054131,0x35050e0f05fd364f05fd37cfd3eff05f0500b2058100100fd0fa7c8fd475b64c9f3cc8c804214ccc80db2fd33a71fd3f5fd47742c94b4417fd3f6c8f32011ccc,0x80f3212129020e0949fd3654fd37efd3f9440024624e0099210014e0040fd4734f05c9c91c913c9c9441313b4b45050e0f05fd366f05fd37ffd3faf05f0500b2,0x58100100fd0fa7c84fd475405b64c9c8c8042f234ccc80166101b45050e2fd40100c98080060310101551001022b00e0404b2990e19090e0fd40200440e2441,0x3010e0f05001001c9c9c4c40e3fd4030e143424233b02b02939fd3673fd3673fd382fd40e3e0fd47823e023fd479b399ad3d3a3fd47a96fa7fd410c9fd478556,0x699640099331212556fa76fd383fd41166334242551f1cf1c13fd47b62fd412c9fd479553343b02b0234939fd3693fd3693fd385fd4163e043c93fd47cfd47d4,0xe02424499af12f12a434e024233b02b02939fd36a3fd36a3fd386fd4173e0fd4783fd47efd47f99ad3d3a3fd48069fd36bfd418fd47cfd47e551623261ba9012,0x622400511059100153535050565fd36b6fd387fd419663b43fd47d43fd47f34455300fd075]) c l6 n6
  have l7_10:=lSF2 r_d_7_10 1351 r_x_6 (dH r_P 1406 71 [0x5500110100c90e111055361212565fd36c6fd36c6fd389fd41f663672723623312161551d8d81c166c13c1131c1565fd36d6fd36d6c1fd4206e0c9c98c98fd4,0x7a66fd481ba16161551d2d213fd4819fd422c9fd482615fd4833e01313031013fd4266fd4836c96363e11313565fd36e6fd36e6fd38bfd42766c98c98551d8d8,0x1fd4833060f4f101fd360fd276fd2c81f5d1fd361fd4286fd483c966fd47a6fd484fd0fcfd4856fd276fd4861f5d1fd487565fd36f6fd36f6fd38cfd42966c98,0xc98551d2d213fd4849f15fd42ac9fd48865543424233b02b02939fd3703fd3703fd38efd4303e0fd48223e023fd489f1599afd48bfd48ca3fd48df15fd432c9f,0xd4895b02befd48b1202626112602befd48c0db3343b02b0234939fd3713fd3713fd391fd4373e043c93c9b24e02424499afd48efd48fa43424233b02b02939fd,0x3723fd3723fd392fd4383e0fd4823fd489f1599afd490fd491ab00ba202030e1fd48efd490fd49220200fd090010e422b09009022cc2fd0f3020090e0fd0f30e,0xfd48ffd491fd0f30e1fd0f300361212565fd3736fd3736fd394fd43e663672723623312161551fd494fd4951c166c13c1131c1565fd3746fd3746c1fd43f6e0,0xc9c98c98fd47b66fd48dba16161551caca1fd494caa13310113210113fd495ca0dbfd496213131013fd4446fd4966c9636331313565fd3756fd3756fd396fd44,0x566c98c98551fd497fd4981fd496b0060fd204101f9b1fd34a1fd359fd4466fd496c966fd47b6fd48dbafd4996fd49afd49b1fd34a1fd49c565fd3766fd3766f,0xd397fd44766c98c98551fd49dfd49e1fd497fd49d00fd49f0a1010130fd4a00e1fd4a18080e31f810113011001088cc105100fd498fd49e0e0f81f810e0f810e,0x1e001e30a1e30fd4a2015050b68081101e101e55005088b61101e101e10110101121215050e2c3007202002031210155100120130e5c3007202002031210fd4,0xa20010010e510e1fd4750eac3401900f0db6d1be12129090e2c300420200203013069910010010101603101a5050e2c300c980855100120230e5c30072020020,0x30230fd4a00e3c3401200fd492fd4a1f32be0010101603101fd35a5050e2c300c98085510012284086002fd23db40e62230e022723020030e43fd4a3131ba220,0xe1b53a31001b48836115311030bd13b4330b5fd0fe0e0b055110e1208228b50e0f3e0e110e1f3e0e72fd2f32fd4a444b417243020044c44c4474e02c44224e1c,0x4770044100400b50fd4a5b50b5b5c4c444b5b54b5fd4a64b5121290020024429924043100100994e2b5fd4a644b544b5d6d6141b5d6b5c4c4441313b4b450050,0x5806100100b5e312210e02272112551001605050e213010e088d60116551001605050e2100110d60110550060e05050e12230e022723020e33030e470e410e3,0xcc0b50e4cc0e212040b50b560b500b50b50e0b50b50b50b50e3b50e61b5010e088b50116551001605050e239fd2f3404fd4a5460fd4a703294b59030fd362400,0xb022b0fd362443432994422b54fd4a62442f01d4d4f019fd4a7944004fd3034e1004644]) c l6 n6
  have l7_11:=lSF2 r_d_7_11 1351 r_x_6 (dH r_P 1927 122 [0x40685b5b50601b4010e088b50116551001660b460605050e060e122b00e02242302990e130039090e033009909090404022b00e022424020e14004004e024234,0x43b022b0fd3673233299ad3d3a339fd36793e1fd4a813123fd4a9030115506fa76d6fd4a8163319266966964001221fa764224261e0551f1cf1c133645356e03,0x32e00022009399003e004030309090b022b0fd36932332422499af12f12a3343e149fd36993e143d64e2242344344b022b0fd36a3233299ad3d3a3e19fd36a93,0xe1fd4a81221fd36c672272112551d8d8136675fd36c56e0363613dd1fd36d6d688d66116551d2d216dd3dd6d65fd36d56e1d6fd4a96fd4aa1331130133031616,0x6fd4aa6e0d6631331fd36e6d688d6551d8d81336d65fd36e56e0fd4aa13011fd4a3fd19c10f50fd279fd2c916166fd4aa66d666fd4a91fd4abfd0fc1fd36f6d6,0x88d6551d2d21fd279fd4ac6d65fd36f56e010106e0060100110d6550e0fd2ca60505021120e02272112551001605050e223120e0227211200100130e7b52b5e0,0xd1be012210e02242312991001309090e21610e01a010e088b5551001605050e033022010212031010e0720200203121012210011323201100172272112e01001,0x7320023afd0463e0733a73fd4ad1e6201e2388b4300fd4ad13161e10131313101311fd0471e13b4311b43320203003309010e07202a0e02031210fd4ae2210,0x10e13720203e0afd046100972272112e010013733a73fd4af2727227790907007fd30477002112e010012002772b7b72fd4b02702900907201fd4b110232210,0x1220770e07b702207020b72020292e602320323393229b72939329090903903223232b7b720b72aa20b7233f452032330e121130130911001c711210101e1f4,0x521e43fd4b211231019121c71e021e13113313c731103131131c71331101e2fd4b3fd4b413fd4b510131b41c73e01e130113b43b4300fd4af10f4501fd0473f4,0x5030fd3050e110f4501f45fd4b000b41fd04700bd110011fd377282821928821293fd2f4c44b2b7b644c4fd4b6fd4b71212fd3061fd3782fd4b8fd4b62151221,0x125fd4b76cc00ccfd4b900d1d1fd4bafd4bb22cc00700c80da004da0e110e0110110100400c20e5fd4bc0e1d1fd4b9f2300be40c5d1fd4bd121251d115f23100,0xf23d1002112bebe1f23065d1100fd4befd4bf02f3c4fd3070f61c5fd4c012215115022f0b211220041fd06b065f611fd06b00f0bfd06bf6100f61f0bfd4c1fd4,0xc2f61c5cbb7030fd3794d9a00afd4be00fd4c104fd4c3d9d4d4d9fd4c4d4d4fd4c522b02b02b0d4cb2b02d4b7fd4ba44004fd308449494f01d94f010041d9d4d,0x4d9fd4bdd4d4fd4c04e02424242242424e024d4fd4c6994b2fd4c7b2fd4b0060b61001fd4bf00fd4c2fd4c8fd4c90b50d1fd37af62d10020d00e04b2fd4c4fd4,0xc84c5fcb22fcbfd0a90fd4bbfd4bcf620f6200f0cfd309fcbf62f62fcb0040402c500fcb2002fcbc52fd4ca42fd4cbf62fcbbeb2440fd4c5fd4c9fd08922bebe,0x2e0fd4ccfd4cd24f3cfd0890e1f3cf3c0e11eb0fd4b16011001151e3801b9808101e40fd4ce1e30010e11522b0202b00ba2020330030090900a0033a20242020,0x120232030230fd4cf0e599122151150f0b201e00230010065010e31212cc0b50e0510150100d1202f0c0e0203121010e020010065010e0bebb0e8b5070700c4c,0x400be00440fd4d00040e34040e522b0202b00cb2020b7400490900fd0ff004e020240fd4d02020420242040240fd4d1990e1fd2f50fcb0e522cc0b50e2f0cfd4,0xb60220f0c020420e24020e0f3c0e3220220200240e1f0bfd4b7f204004f20bebef2310121203506050e1be0be20200203121010e2110e01d1c5b944f200be012,0x2150050022bebebb2112bed1100100befd087be0be0fd4d2fd4d3221212e090210044002442fd4be00fd4d214039214e0040fd4d020024f5f22fd08bc0]) c l6 n6
  have l7_12:=lSF2 r_d_7_12 1351 r_x_6 (dH r_P 2593 78 [0xb9e0f5f1b91b9e044b9b9f31f5f1313b4b4515100f5ff5f00fd4bf00fd4d31f5f06581008008b6bd3443a2424242e033b02b02b0baba2b0233fd38239393aa3a,0x3fd4d4232323e023d3b3ad3d3afd4d5d3d3fd4d6991221511542240201c01132310011306521223e12230303e044344300fd4d7233020aac03ba03600a101fd4,0xd81306fd38361b9fd4d41001300fd4d71f1cf1c1fd4d9f1cf1cfd4da1e24101ef203364361151e2331241424213212323150b51fd384f0cfd4d521210d02121f,0xd4d99bd21129f0bfd4d6fd4dac022b020202203e1040a202303020232020e0910901a903210e399223343b02b02b0baba2b023e24fd38539393aa3a343b92323,0x23e023f12fd4db44a2424242af12f12afd4dcf12f12fd4dd99344344a2424242e033b02b02b0baba2b023e1fd38639393aa3a3fd4d4232323e023d3fd4dead3d,0x3afd4dfd3d3fd4e09912219012422400100b31303921223e12230303e043fd4db43fd4de3443fd4d7233020aac0fd01433fd0143003fd4e144fd4e2fd4e3100c,0xf94a0c003e00a03afd0143fd0143fd014003a0303e0030e4c000fd04dfd4c3fd4c600fd4d14a00a0fd04d00c001212cc0b500b5900a90100fd3880e1fd4dcfd,0x4dffd4be202fd4c40cc020302101fd4d900cc0010039010e112219019022fd4e40fd4e5bd0010039010e1fd4ddfd4e0fd4c50fd4da0e2c01e360e01e101b9202,0x10011031e40e020110161e1212b0030e0515100404202a0e020312101220101001006521ec3367fd38961151e2311271727231e3331e3d8d81fd4e6d8d8fd4e7,0x151e4060010011051e6801b9001e201e100100151e7fd4e836b961101e161b911b9b92b921b91bd31e1011fd4d8101e46200316161e1bdfd4e6d00b510120d01,0xfd38a3101fd4d95c001135fd4e7fd100fd4da1e2b9131e7d8fd4e91e9d8fd4b56b9fd38b61151e38b91b98b981d8d81fd4ead8d8fd4eb151e1b911ba1e7d2fd4,0xec1e9d2fd4ed6b9fd38c61151e38d21b98d281d2d21fd4eed2d2fd4ef151e00101e401e4060e011051e6801b90100100151e0fd4e91e0fd4ec10161b91b9101f,0xd4d81161e7fd4f0fd4b56b91e161b98b981b9300f1516161e1bd10161b91f461fd4f1fd4f21fd4f3fd4f4101fd2cc1e16fd101060fd30a60110e110bd01fd08d,0xfd4f5b9fd4f6b9fd4c700b91fd08d00bd1fd4f7300bdfd03110bd0161fd08d00bd1fd4eafd4ee0b510101303fd4d900cc1013cc0b50510150100fd38d0e1fd4b,0xf808fd4c80cc0e010065010e2fd4f8c013015115088fd4f9001006501fd4ebfd4effd4da0e2fd4c90e210161b21b21fd4fa1fd4fb101fd2cd1e160606060e210,0xf9401f94b3b2b3b3fd4fcb2b3b300b3b21001e200110010b51ca0d020ccd0fd3992fd4fd30b50d1fd39a2be0d00e0fd4fefd4fff23122150050d1201e0023020,0x190100f0cfd4b80e2b5afd39bf0cfd5001bd0d002fd5019b0202cc0b500b5900a90e1fd39c0e1fd502fd503fd4fe202fd4ca0cc0fd50101fd5040bd0cc0e239,0xe3fd505d00b52c00d01fd39dfd501105fd506fd5070b5fd50103fd5080c00cc101fd4fdcc0b50510150100fd39e0e1fd4ff808fd4cb0cc0e010065010e221fd,0x50923200fd50afd50bfd070fd08ef3c001212f0bf3a5050e0f0bfd0700021124002190100fd08ef0bfd4e4fd4f9fd08ec501fd50c25fd100fd50d1fd50901511,0x5088fd50a0fd50c3001006501fd50efd50f0e1fd4cc0e412fd50c09022b09009022fd50b0fd50c10e2390e3fd4cd0e4182281b1252880f3f51128161823fd510,0x8082208221818e178227788fd39f71e1fd5118f168b08b08fd512f160b5b1fd239101010b12120e0b50e0500fd081502011fd5130fd5142020110fd515203121,0x6001100fd5160e130e021022b11b15fd5170f100fd10256fd51022fd5182112112003b10fd1030b1b1fd1ed1010b1f00fd102fd30bfd3a0fd10211fd519fd51,0xafd51b11fd51cfd51df00e1fd0c621fd51e1fd5104fd511fd513fd519fd0c6fd06613137e0fd51f5fd30cb0fd5201fd5210113015fd2f61b0cafd522020fd51a,0xb5077b0fd523009b00fd0c702e0b022b02b0b02b000fd51b22b020fd0c7023fd104b0e6003200233b0e1fd3a5311b0e111b0c0fd524c01e8b01bd1e15fd0c91,0x1561818110fd51511fd51cfd51d13115fd0c9115fd0831818101fd2d01011bdfd52558fd3a6511fd526bd00d00fa80d0d0fd512d00302d00fd5160d0e000d0f1,0xefd105d0f9dd0fd1eed0fd21fd0fd23ad02002fd5273d000fd2d1fd105fd30d1d01fd1051fd105fd3a9fd3aafd105fd105fd520fd523fd528fd529fd524fd526,0xcaca8e05bc880fd30f511881fd52a188fd52bfd52c8083808e01818e1fd52d87788fd3abfd1061e1fd52e8f168b08b08fd52ff161e63585115fd3ac511818118,0x11b01b01b0101b0101fd530f261151518181e0b0101b010115fd1071e081e1fd53111258fd3ad51181b01b01fd532f270b5b1fd5311010b10b10b50e0500fd08,0x150bc011fd5330fd5348080110fd535b00fd5361010fd537001100fd5380e1fd2810e0bb0e05fd5390fd53a0fd1025bcfd52c88fd53bb011b011fd53c330f000,0xbbf00b10fd1030b1b1fd52d1010b1f00fd102fd310fd3aefd10211fd53dfd53efd53f11fd540fd541f00f00fd542f00fd543f00f00821818e022585088fd3b23,0x1e188b0808b08088118b08b08fd544f2c1e2515181e001b0101b01e425e08fa5fd3b351e1818fd545b01b01fd546f22fd0c6fd0661fd5471fd52cf80fd52efd5,0x33fd53d7750fd548fd5495fd066bc0fd06600f80fd312fd3b4fd066fd066f0800b011b088c500c58008b0fd54afd54bb0fd54cc5c5fd54dc5fd54ec5c51fd54f,0x105bc0e0fd2f750fd066001fd55010b0fd551880e0bb0e0fd5520b50fd53e70b50e2f80fd5450880e0b00fd5530e3fd55400b021b01b0e222b0b050b0fd10a5,0xb0bc0b0030fd3b7311b08b0f80b0b0fd5558b0e30011b000c01001fd556fd557b000c0fd558c0b00fd0c703fd104b0e600fd53f3e1fd1040b00fd313b00fd559,0x3fd1040e0fd3b80fd10400babab0b0fd55ab0fd55bb0fd54afd54b00fd553b0c000b0fd556fd557fd083b0c000c0c00fd55c00c001e6058055115118118101e1,0xfd08301010010fd55d110bb11b0015005088b00b0c0110e0bb0e0fd55e02e0b00e011b000110e2]) c l6 n6
  have l7_13:=lSF2 r_d_7_13 1351 r_x_6 (dH r_P 2775 108 [0x1e0fd55f1e0b1115fd560115bc18181e0b0101bd1e63585115fd3b951181181fd556fd557110bd101fd561bd11fd56211fd56315fd56415fd0831818fd556fd5,0x57c01bd01bdbd15fd0c915fd083181810fd5351fd540fd541bdfd525f455fd083850fd31450fd3ba5fd08301e0fd54c808bd8080fd56500bd0d00fd10b0f1efd,0x105d0f9dd0fd52fd0fd530d0fd532d00fd2810fd5273d00fd5380fd542fd543f1efd1050f1e0fa6f1e0f1e0e0b1fd566b10fd1050100fd105fd3bffd3c00fd10,0x50fd105fd544f9dfd546f9dfd56700f9dfd54dfd54e00fd554f9dfd568fd56900fd56afd56bfd558fd55c00fd561fd5650bbbb2233022010212030030e050601,0xf40007202002031210600220e2113232011ca0f10035672272112e0100b120fd163027320023cafd56c3e07fd3c233a773fd56d3cae01fd56e13c733fd56ff,0xd570322bdbd0025601e1388b4300fd56d11320fac023f45b43b43fd26a0031bdfd5250103b4fd3c4311b4b422332020303030e09030900fd57100720270e0203,0x230fd57200220e52020fd0463720203cafd56c9ca0fd573039372272332e0b100ca37fd3c633a773fd5743cae02e19292e2c7202c72022122112292fd316fd3,0xc89112e2fd5752e0c72c72e0727227fd06690fd576fd57797307007fd317fd3c977c5002c7c72e0c500c52002772fd578fd5792fd57ac5e127020930e0fd2f89,0x720c7fd57b0023220e12e17070e27fd575022070fd57c0020fd57d20e222b42292772772272272e272797e027afd08697272977fd318299297fd3cc97e0bb72,0xc7c72fd57ebefd57fbe2e17277fd57c22fd580c72c7fd5812202292e6023e0c093229fd31929393290fd3cd93003a223232fd578fd57920fd57d2c0fd58020c0,0x233f452303233c0fd5820e12120231130e0909011c7202c70202030f4500220e12c73fd58333239c70fd5840393c722c70022c700bd213e1113c73030fd3ce31,0x13b4c73c7c7233020300c73fd585fd586c73fd58730fd58803f45c7b4b4c73e0c7bd00bdbd3f4500fd04733b43b4300fd574bdfd525fd0833f45030fd31a00fd,0x3cf0f4500f45fd047fd57a00b4bdfd58100bdb40e1fd544a9fd3d328282891288282fd3d44232c444fd5894fd2f92c442e044c4224c44227422fd545fd575fd3,0xd544b62442c44c4fd58afd58b1212fd546fd31b15fd3d72fd58cfd58a2112215112fd31cfd3d8fd58bfd58d42fd24b271fd58e5fd31db0fd58f42b9424177fd5,0x905fd31eb0fd58e7fd59072277fd548fd576004464c2c24e0fd59100fd592da0da0f7e4004da4f06d14fd593fd5944fd595fd596fd597fd598fd5997447fd59a,0x207247c24fd26b007fd51ffd549007fd577dada00da4e2da004da00440c20e0bc0600b10e014fd59b00c2fd59c4fd59d00c2fd59e0fd59f0e0fd5a00e1f7e04,0x60e2b5070e0b50e1c4c440e040fd5a10e3f064fd591f23fd31f00be0c5fd5a2fd5a3f5cf231212c5c550fd5a4b15f2361f2300f0cfd320fd3d9f23d1d1002112,0xbebefd5a2fd06b00fd5a5fd5a6c5c54d102f3cfd592fd06bfd3210fd5a2c5fd5a7fd5a81221fd06b560f61115022f0b21122004fd5a2f23fd17bfd06bc5c5fd0,0x6b00f0bfd322fd3dafd06bf61f6100f0bf0bfd5a9fd5aac5c5fd5abc522b02b02b02b02fd54afd57890fd593fd59b94304004fd3234494fd3dbfd3dc94e1d900,0x2462e0fd5a500fd5a9442040fd5a124b94fd5acfd5add4d4fd5ae922b022b02b02e6b0fd54b2b02fd57994fd59494494242944fd32429494244d94fd5a1424e0,0x62fd5a3d4d4fd5a7224242424224424fd5afb9e11b913b9b94e0b9fd5b0fd17cf051313b4b4fd54cfd57a50fd595fd59c5f0560b900b9fd325fd3ddf05f05b60,0x88fd5a600fd5aa8008fd5b1fd5b222b02b02e0c5c590fd596fd59d94304004fd326fd3e044c5002442e0c500c52002442442fd5b34b9c5c51b91b9e1fd5b4fd,0x5b544faefd06d1313f3bf3bc5c550fd597fd59e5fd06d60b900b9fd327fd3e1fd06dfd06db60088c500c58008c5c5fd54d0b50f064fd3e2f62f230020fd5ab0e,0x4b9fd5adfd5b1c5fd5b6f89f6222fd520c5fd54efd0a9c50fd598fd59ff620f6200f0cfd328fd5b7f62fcbfcb0040402c500fd5a82002f0cc52fd5b842fd5b9,0xc5c5fd5b6f3c4d1beb940b50fd3e3f3c0fd5aefd5b2fd5b622f3cfd089bebe2e0fd5bafd5bb24fd5b6f62fd17ff3cc5c50fd599fd5a0f3c0f3c00f0bfd329f3c,0xfd0890e1c5c52105fd5bc1b0040200b0006220dafd3e60e140e070fd5bc0daf7e00c2fd5bd004fd5be0e4700dafd5890040e040fd5bf0e31b4010560e0fd5bd5,0xb9043880e2b5b9b90b400b50b50e2c4c40880e04040e315fd1801561818161e06101b41fd55001b4fd57b56850b956115650fd3e45601e08118b9808b980866,0x3106166fd5c010160e222b00930e0fd5be904046220e12e10040040e1440220e020420e292202e7b0202b0fd551202393229429393290fd3e593003a22323242,0x2420223023623023fd5c10e11221056001150f0b201610230e2b500b50e9b51212fd5220fd55200b50e0500b1506100f23202f0c0e0203121060e220e5fd2fb,0xbebb0e8b5070070fd57cb50e2c4c400be04040fd5c20040fd5c30e1fd5c40e022b00930e0fd2fc90404b9220e122b0202004004900fd3e79040e04e00fd5a12,0x20e040e522b09400fd5bf94fd5a144b940e192202e7b0fd553202fd57d94229429494204fd0ff2242424fd5c2202424024fd5c504413010560e0fd2fd50b9880,0xe1b9b90b5c4c44040e0b50b400b50e3880e322b00930e0fd2fe904204fd5c60023220e12e10040e244022040fd5c3002042040e010b9fd5c7001613010560e0f,0xd2ff50b9880e1c4c400b90fd5c8400b50f3b00b50e3880e6fd3000f620e6b522fd5230fd55400b50e2f0cfd58a0220f0c0fd5c40020420e44020e1fd3010f3c0,0xe3220e0220200240e0b500b50e0f0bfd58b0e1f8222f16271751fd32ab0fd57ef824f23d1fd32b00f0bbebefd5ca0b510b12120300b50e05060500f4000be0be,0x20200203121060e740e024f20f23c5b94f0cfd57fb50e0befd5cc12215be0f100be560022bebebb2112bef232004fd181fd087bee000befd32cfd404fd087fd0,0x87bebe0be0fd5cdfd5cebee122b02b02c022c0fd580943020fd08ba4004fd32d44fd40644fd08b002442fd5a500fd5cd224e0040fd5c220024f5f2442c0fd5cf,0xc0b9e0f5f1b91b9e044b9e0bdfd5d0faff5f1313bdb4b4bdfd5815f5f6051b61f5f00b9fd32efd407f5ff5fb600fd5a600fd5ce88008008fd5d1bd922b022b02,0xb02e6b02b0294e024af2094242944fd32f299294fd40a94e0bb424e062fd5cabefd5ccbe2242424244fd5c3224424fd5d2f8afd10dd0d022f0c00fd048f0c00f,0xcfd330f82fd5d3f82fd10df20fd10dfd40bfd40cfd10dfd10d0040402be00be2002f0c0f0c0fd5c42fd5d442fd5d5fd5cffd5d1bebe]) c l6 n6
  have l7_14:=lSF2 r_d_7_14 1351 r_x_6 (dH r_P 3076 121 [0x2e1932942e0422342424242922b02e13223b02b02b0fd5552b023299293fd40e93e1a23323fd5d623323fd5d7fd5d8d3d3fd5d912213560a11542240201c0163,0x2310062e13e1c0223e043030fd40f33a344344300fd5da233020c0fd5dbc022b020200600600909011334042021130fd10e00220e1662326b0fd5dc960fd5dd0,0x6936224600fd5de2213131212fd556364503f25566056fd410fd41156e011383b943fd5d684242300fd5dafd5dff1cf1cfd5e011611615615616218466316161,0x52152121212121fd55721235625945935621e022323242422323622b09002622400600c02e11313c0364503fd0d25660fd413611383b943fd5d784411300c0fd,0x5580b5a9fd414f0cfd5d820210fd5db2026fd5df91bd26020b5fd415f0bfd5d9fd5e0c02e5922022b0202b0fd5592023223232932942442042420293e1f25230,0x23fd5e290de93093020a0e1922b02e032232242e03b02b02b0fd55a2b02329393293229493fd41693e1a23433b923323fd5e3442442442442fd5e4f12f12fd5e,0x52e19329422434424424242922b02e13223b02b02b0fd55b2b02329393293fd41793e1a33fd5d623323fd5e6fd5e7d3d3fd5e892202e7b0202b0c02023932294,0x29393290fd41a93003a22323244204244204233fd03133c00e1b022b03930a0a2422400600c02e13e1c0223e04303fd5e233fd10f0fd41b33a343fd5e343fd5e,0x63443fd5da233020fd5e9c0fd5ea33fd5eb3fd10f00fd04d3fd5ec44fd5edfd5ee600c0f943e10fd18403fd10ff5e343fd26c003c0c003033c0fd5823fd10f03,0xfd33100fd41c0fd10f00fd04dfd04dfd5acfd5af00fd5c54c00040fd5ef00c000b5b0202fd5240fd55c00b500b5900f099030e0fd41d0e1fd5e4fd5e7fd5a52,0x2fd5ad0fd5cf020302606fd5df0e0fd5e90fd5ef0e622b00930e0a9022fd5f00fd5f1bd0e2b500b500b500fd41e0e1fd5e5fd5e8fd5ae0fd5e00e4c022b0202,0x60e0909011420240e030f2511220e26121210fd55d1060e0501e1b9202b90e020312106011060e020011221212b00fd55e0030e050510040420240e0203121,0x620320e11002206c0130150050884110e32e10060e01140152152121213116112121fd5f22123562567511556fd41f5661e023116272727272231216231216f,0xd5f3d8d8fd5f415b1156181811611b1131b11b1d21b1fd5f556856b9511556fd4205661e081618b9b98b98b98d286fd5dc16166fd5f61616fd5f7d2d2fd5f815,0x215218181e20131fd560013fd58456850b956116550bc5605601e08118b9808b98086fd5dd10166f3d10160e1fd1866fd21566fd23b1fd5fab1212fd5fb3bdbd,0x6b9606056601e1fd421611b966b9b92b92b9b92bd31662010fd5de006bd100166200311fd5fcbd662326b0fd5f6960f3d069362240022600bd221313bd364501,0x1fd423611384844300f2511fd5f3fd5f70b510120fd5fcfd56115fd4243101fd5dfc0510113fd5f4fd5f80b5fd425fd5e01e2fd5fd1e28121fd5fe1e15fd1871,0x156181813131313115f6c115618181013101358fd42651e06fd5fd15615616818b966316616fd5ff15fd600156181813131fd601313fd58756856b956fd42756,0x61e0b98b98b98b98fd602d8d8fd6031e2fd5fd1e1811b01fd6041e15fd60511561818101f78101fd606115fb0115618181fd2821fd2d21d21fd56f58fd42851e,0x6fd5fd15615618b916866fd5dc16616fd60715fd60815618181fd2821fd6091fd563d21fd60afd60b56856b956fd4295661e0b98b98b98d28fd60cd2d2fd60d,0x116116566181866fd5dd16016fd60e15f6c1561818101fd2d31fd56401fd570fd58856850b950cf5605601e0b9808b98080e1116116156156181866f9466bd15,0xfb11561818101fd2d41bd01bdbd56850b950fd42b5601e0b9808b98080e166fd5fefd5ff66fd604fd607660fd60e066fd1016b96b9006fd5de166010fd18c61f,0xd60ffd563313fd610fd587bdbd6b956601e1fd42c611b98b98b9b9300f2511fd611bd60fb206fd101fd1aab9b9fd1f0fd612fd613fd614fd615fd616fd617fd2,0x6d00fd2d5bdbd00bdbd6fd101060fd3326fd101060fd08d00fd42d0fd10100fd08dfd08dfd618b9fd619b9fd5b000b9bdfd5d000bdb9fd61a300bdfd0316e00f,0xd61b00bd0fd602fd60c0b510601303fd5df0e0fd6110fd61b0b51013fd5260fd56500b50500f17506100fd42e0e1fd5a6808fd5b10fd5d10e7fd61cc01301056,0x115088fd61d0e1fd603fd60d0b5fd5e00e1b500b50e0fd42f0e1fd5b20e22e112120030e05010e0420220202031210600220e2113232fd61e1b11fd61f0f3d,0x35642240201f2516323221006223e122bd3343030fd44e33a344344233020f25300bde02e1b02020030e09090e0420240202030fd03130220e3b03232fd620b,0xfd6219fd6220f3d039342240022600bd223e122bd3343030fd45133a3443442330203bde0fd6243fd6253fd626fd62730fd62803fd031fd62944fd62a3e0bd6,0xbdbd30fd18e03fd031fd1ab343fd26e03033bdbd003bd3fd031030fd33300fd4520fd03100fd031bdfd5b3004bdfd5d200bd40bd0e0bd0612120060e050501,0x1b90b920201102031210600110e22fd18f61212fd21666fd23cc0c06b950fd62bf1056606060fd455611b92b94b9fd62cfd62d2b966b9e0c0236160102112003,0xc0100166c0006c0c01e481fd62e121e05fb31e083113151518181013101358fd45751e5811fd62f1b01e15fd63011561818101fd631101ca15fd1911e08fd287,0x11ca58fd45851e001060f94600610130060e0505011b90b9808110e36fd62e6fd62f60066b96b9001660106c0fb461313c0c06b950fd632fd6335660fd459611,0xb98b9e0fd634fd6358b9b911300c0e060f8c06f94f4eb9b9fc5fd636fd637fd638fd639fd26f00fd2d7c0c000c0c06f94060fd33460fd63a6f940e0fd45a0f94,0xf94c0fd63bb9fd63cfd63dfd63eb9fd5b4fd5b500fd5c8b9c000b96e0c0300c0c00c00e0c00b52f00fd269001d015fd45eb010b51cafd2cf020fd527a3fd45,0xf2fd63f101a0fd640d00fd56600fd64100b6fd5b70fd6420fd5d30a0fd6431010fd6440e7600fd0c300c30e5fd5670b50fd641f23fd4602befd5ab0e0fd645fd,0x64612210560e0f3f50f2320161023020e020e0b500b50e2f0cfd58c0e5fd5680b5a9fd461f0cfd6471bdfd5db02fd6480b5b0202fd5280fd56900b500b5900fd,0x6439030e0fd4620e1fd649fd64afd645202fd5b80fd5d40fd64806fd64b0bdfd64c0fd5ef0e5fd64dfd64e0b52c0fd5fcfd56a15fd463fd64810fd64ffd6500b,0x5fd64803fd6510c0fd6520fd61b0b5101fd63ffd5290fd56b00b50500fd644506100fd4640e1fd646808fd5b90fd5d50e7d00e2fd6530e160e0b5b50e0fd0c30,0xe1fd45d00fd5b60e5213afd65420b50fd468210511b0d00b50fd469fd070fd08e200fd655fd656fd6530b50fd46af3c00fd195fd0701212f0bfd1f3c5c550fd6,0x57b65fd07060f0b00f0bfd335fd465fd070fd070fd08e0021124002f2320fd06b00c5f0bfd5f0fd61dc5c5fd653c55101fd6582fd659fd65ab50fd46b]) c l6 n6
  have l7_15:=lSF2 r_d_7_15 1351 r_x_6 (dH r_P 1394 107 [0x1fd6540105600115088fd6550fd65830e2b5fd65bfd65c00b50b50e0fd46c0e1fd5ba0e615f8e1561818161e06101fd2d81bd01bdbd56850b956115650fd4665,0x601e08118b9808b98086310166bd10160e19a12fd65800b5fd46d022b00930e0a9022fd6560fd65860e2b500b500b500fd46e0e1fd5bb0e692202e7b0202b0c0,0x202393229429393290fd46793003a2e1442042420223023623023c00e14939c4449c449e044c4994b6474779449c40e0410e47c4c44040fd65d00d941b51b5f0,0x1d9f01d91313f01fd110f01fd1109090e09494009419e0449040fd65d94f05f01e14d94f01d9f01d9499494499449f01fd110f01fd1104994944994949949949,0xe14fd65d494e019e04949b6b61b613b6b64e0b6b91b51b51313b4b45050e2b4e000b410011b40150050b60430e1b6b60b4c4c400b40404001e361efc050501e1,0x50501e1b600b41131e20e230fd037900904041990e0fd1104409909049003030a3099a93090e190093993933930039e609099393949099309311001130190090,0x404b6990e3fd11100fd11090904e00fd65d99040e3fd1100fd11190094fd65d44b640b50b50fd0ff409949409900949949449e849490441001130150050f0500,0xb6b6c4c44040e0b400b40a9a93939e4499349493e2a39339ae1933993e093e29e239393393fd65e101e59110334041191131fd11291e531e0ba10191914161ed,0x505056563b43b643fd65e349491ef1041131e361ef2059595959e039393e2a39339aa99a4ae1933993e1934993e39e239e04939393433b6449449a9a93939e34,0x34494493e2a39339ae1933993e093e29e2393e0fd65e1e361efc056561e15656131e17b47b4131ef20b61131e361ef2056565656b6b4b6b41eab61e2ba1e361e,0xf2056565656b6dfb6df28821f2cf2c288214c4fd2efc4442244c44744fd2effd4704e02e044c44c4c4494c4fd2ef4c44fd5894d3f134c4b7b2c44b6d3f0dac44,0xb2b7f0d4c4b6af1312121fd336f221212f222fd3371b5b52be302bebeb6f1300b6c6fd65ffd337f22b62bebe224f13b6500fd58d505200cb2fd24dfd66021b7b,0x27b27fd1142e177b7b23fd58e14217104717cb2704b72b23b41b483b2131b222b43e0b23505033b4101b211810017050fd58f5250cbfd66021fd2bbcb8b70412,0x14c94417fd5903d6441b3b80b3fd2d9cbb22b3b8b2b7fd0ccb221fd2bc83b24fd4a54e0fd6614004fd4a7fd59390e04492b02b02949fd6614004fd3384fd6614,0xfd4bafd5944400994e020440fa42442442f01d4d4f014f0500fd595500201fd59a121240e09090e0fd59b0042024e0020620040992100140c9c910134010130b,0x4f050e4fd59c00f05805005810014fd4a5400b5fd6629b59040b022b0fd661499fd6624fd4a62442f01d4d4f019fd661940044004e1]) c l6 n6
  have l7_16:=lSF2 r_d_7_16 1351 r_x_6 (dH r_P 1552 68 [0x45b5b40f052007b71070cb070e0b50e2b500c4c44040fd6630e2b210b300b3b30fd2db00c4c4b20b30b80e2430b30e0b700b8b34040b80e2430b3b300cb00b70,0xe3b8b340b30e3b70cb00fd6630fa404e0b3e00e14004cbb7cbb74b7b74fd0b200b740404040e0fd5a100fd65d4b8b8b3b34fd0b200fd0b2400fd0b20b3b80e0b,0x2100b3b3c4c4b30b80fd2da00b200b51540b5c5cc0fd664d9010d9d44d92f01b02b0200d4d99d49fd66400f1fb6d9f01d4f01e0f1ff0dd9d4d92d422d42b6d9d,0x4d9b601b500c5b50510040ccfd665c6c6b5b500c5cc4be100b6b6bebec500ccbe00bef13ccfd666cccc1ccb60d90b022b09fd665d49f01f01d4f14fd6662b3b2,0x2d4d900d4d900f14b6f01d4d9f01f14f131ccb6d90b6cbb7b60b6d9d4f01b0d4cb2b02d4b700d4d99d49fd66700f1f1e0b6b6f1ff0dd92d42b6b6d9d40a214cc,0xf010a0d4d9b022b09fd668d49d9a4a21f01d9d422d4f14fd6662d9b22d4d9d9d400d4d900f1411d4d91f14f13d9d4d4d9e0b2fd669b60181b2ccd90127212230,0x30e077002112e0100120022b7b72fd669f08f080b50540b50c5fd667c5b50910040dbfd66807f7f0e07002200b0b0110e31208b420e1b4b4b2b400b2b45005b4,0x11b4b211b418011001b4b422b432001208b43b2131b2220e1b4300a35005b4113180110013302270e2720b7fd66a0023220e122007b7022020b7200b450050b4,0xb2ba88100fd66a0011b2b40e1220e0412140173101b00fd5bc101b4d6d60b400b50b50e2b5850b511058001001c4c40040e0b02020040040e142202042920e3,0x440e2909e004fd66304b020200400400422020420e14412120040049090e042202042992004010014e00fd6630040d6d60b5101b5c4c44010130b400b50e2b58,0x5058001001001b4010e0c9043001001c9c90b40e1fd5bd00c4c40040e122b00e04046990e5fd5be00440e199022b00e04fd47304fd66b0e1900904fa40400fd5,0xbf0044b6b60f31b60101b4005050b60b6101b60e0b60b6101001810e010b4fd66c001150050b60b6a0e1b6b60f3100b60e21e70fd66d015050b6808101e00a1e,0x401e101e15005088b61e301e40110101e2011cc0b0202009090f14f13f140f142020e0cc202b30e020e32320b0ba90090f1f0b610e3f1ff0d0e1b00ba2020300,0x9090aaf1f2020120302a110e622b09009022f142a020e1a0e0ae00010a0e2d40b60e3cc0b0202009090f14f13f140f142020cc202b30e02270e2720b7fd66c00,0x23220e122007b7022020b720e1d110e8c600c4c400be0f0d0fd66e0e52b720b0cb90090f1ffd66e0b6b60e0d40b60e3f1ff0d0d90b610010120e0ab00cb2020b,0x7009090f1ff0df1f0fd66e2020b60e322b09009022f142b3020e0d90b60101cc0e0f14f13f1400cc17020e27201fd66d102322100122007b7022020b720e0122,0x1500571172112e0100173223e0b6102320150050117201e0023221001330220e212120b60040e0c000a22120420e119200134e009940990012210e022f202112,0xe0501900410b5b50e4b60e112129090e0b6fd115b60a212b60fd1150bd0e4120041]) c l6 n6
  have l7_17:=lSF2 r_d_7_17 1351 r_x_6 (dH r_P 2083 10 [0xb512120b5b50e4c300f2020200203121010e05109112129090e0b6fd1161202b602021b60e01021001e2b41e2b0ba12131e0350503e01b4838b4b41eac444b3,0x44b73343443c444b344a4b8ac43b33fd66f33b2b33c4c43e1ab6c4a3e1b233b233a3a33fd4783fd4a83fd4d4fd5d63afd65eafd670fd671af1fab62d32aab0ba,0xba2b02a3d3a9d39fd672afd6702a3a2ad3b3aad3ae1d3c422b3b022b09fd673d392aa2aad3af14aad3ae1d3aafd671ad3aa1221e0022626020029100160060e1,0x33401e021212121121121121121e162232362636313361323232b73fd66f2b7b72b7b7212a1e23211aa11ba161b01b01b0ba1b0ba1331baba1e16b06f44636b0,0x6fd47a6fd4a91bafd5dc61bab0b0b2bab3b0bab0b2b3b3b0b3b3b01b0ba1e2ab011baba11212116050565050e0fd5dd006220520566250605921001334011aba,0xa13b6fd67011f1c1e1b6101e0a1e5a3f1c15f1c5fd674aab62b621e2f1c1321e3aba0ab6fd67101f1c11a131e45fd675f1c5b622b61e4f1c1e1b6101e5f1c1aa,0x1b61a112121212121212121e2922929929090103913223232b7b720b721201e202110012115211210b5c0fd0eafd672fd674c0105121121fd0ebfd6730dbfd67,0x52232243232e03224b7b72b7b72a2a2b02b02233b0ba2b023b02b02b022b03e7b0ba2b023b02b02ae123382822b72e038b22823828282822b72e038b22823828,0x233223b73e7b7b72b7b72aa2ab72ae3baab0baba2b02a3f1ff1ff12a9f129fd676af1fab6ab6b6f1ff1faf12f1f2f122aaf12ae1f12b022b09fd677f1292aa2f,0x1222f14aaf12ae0baae0f14f14f12aaf14ab6aaf14f14af12af12aaf1faf0de02d32aab0baba2b02a3d3a9d39fd678afd670ad3fd679aad3ae1d3b322f13b022,0xb09fd67ad392aa2aad3af14af13f13ad3ae1d3aafd671ae0d3aa20292e60232023922929929090903903223232b7b720b72a20233bd20230e120232e60232023,0x322020320e33003223232b7b720b72a20233fcc20230e112210e022b52b51200190130e01b500b50e1c000fd676fd678fd6670fd6740e012129090e0c0d9002f,0x1f12d9440f01121001f1ff0dd90f1f0fd66e00b6b6d9f01c0f011e2019121b6101e001e7a0b50c01ab6ab6b6afd679ab6b61e5c011212fd0f10e4c000b522020,0x61009110e113fd677fd67afd6680fd0f10fd67500fd0f10012129090b5b5c0cc001b2b32b612f1404a1001f14f13f14ccfd666f14f1400b6e12113011001b711,0x2101e1fcc21eaa3d815d85fd67ba1b62b62a11a31e4d81e1d81e15fd67cd85b622b61e3d81e2d81a11b6a11d81e13b111231013121b71e021e13113311031311,0x31331101e2a10fd67bdd0b501131bdfd674fd67cc110190dbbd31101fd6751e9b21e2f471e7b21e5ba1e1585b45fd4835fd4aa11fd5fd1e0b28b281e85fd19d1,0xb4121e051513115b451fd60011585353531e23f4711ba1b412315335338b283b4fd67d1e33113131e13e01b4b41e2b61a1aa1e5d8fd67ed815d85fd67fb68b68,0x11d81e1d81e55fd680d85b688b611d81e1b61a1e3d811b61d81e801e051e351011500551fd60511585050501e9b211ba1e05151fd681115b2fd485551fd60811,0x585b25f5d5fd0fc1e2baba11f47b211babaf2915fd682fd0fc5b288b21e3fd68111b21f291e1fd486fd4acfd6091b2b21e1b611ba1d2ba1e7d2fd683d215d25f,0xd684b68d2811d21e1d21e55fd685d25d288b611d21e0b611ba1e3d211d21d21e2a1e0ba101b51b61b6101a1e7afd67e115050bd1a8b681e9bd1e72015005388b,0x41e6013131310131e1311fd686fd68313fd67e10131b41fd0b53e01e130033b43b4301e00013030e210bd01fccfd66900b4100110011b510fd67ffd6840b5fd6,0x74013010e088b501150110e010fd2ddb50e2bd0e1b6b61b61ab6e0d91313f31f315050e0bdb600b211810010e1b6bd1e421013131e15005b48831e431bd1311b,0x4fd680fd6851013fd67500fa910130fd2defa90e4bd00b5880105110e111fa90e0b6b6141b6e1c0b6b61313f31f315050b5b5bdb60018011001ccb60e0612126,0xe4c300c920200203121011015109112120060e2b5220211251101091001212be0e2be20521120e0210010e15b50bebe12120be0e5be0bb2050befd65f002112,8590983424]) c l6 n6
  have l7:=(LNa (LNa (LNa (LNa l7_0 l7_1) (LNa l7_2 l7_3)) (LNa (LNa l7_4 l7_5) (LNa l7_6 (LNa l7_7 l7_8)))) (LNa (LNa (LNa l7_9 l7_10) (LNa l7_11 l7_12)) (LNa (LNa l7_13 l7_14) (LNa l7_15 (LNa l7_16 l7_17)))))
  have n7:1147=r_d_7.length:=by decide +kernel
  have l8_0:=lSF2 r_d_8_0 1147 r_x_7 (dH r_P 5698 59 [0x165156566121213313313f521e453259451155353133af1b531354252351e155235f2e2112511214123424212a123121f331e2aa15611511656115113bc21211,0x3323121f661e453259451155353133af535313542523531e03155235f542112511231142424212a123121f411e2aa11651565b1f1d171b1131e03e11e45f0f05,0xf555115505010f0fb1f495b11b15f34050f7f511550f855f5601105113113f3500710013f57101f421e20012603233626232233bc2e232e03e0b1202303e122,0x720320e33af580303272e032e1032303f5920a20232e1772072a20223023f4a20230e21242b44101242047b13e02b4020e370c602442e242e047f5520277202,0x27242742242e040f6720270270c62e072b727f2a202772022b702b7f36202b70e12aa12121a1e0a1b1212a1a121a1211b12112a2c62e0a211202a0f2f21a1220,0xa121b10ab1b121e12112c62021a220c612c6c620c622a121f5a121a121a2a121f241a0f240f241a0e2332bcbc2e2f1b2e0f53b1f492b12f58b1fd1172b12f682,0xf432e0fd1182e1f5b2f4bf2bf692fd117fd1172b12b12e1f372f382fd1602f2422f86fd1622fd163fd1642facf242fd166fadfd168f24f24fd1695e215351565,0x23523545e045f3425275252565756515275b475e2757577c6f4357a7233535151535fd16a275f872751275bb2125527272a2722b7525fd16c2525ac6c6a5e115,0xb1515565e4035e015e005e00f5b5e1f1d5250511552105150505e2035503505005e3153515653535e203533505d0565b156515f0f050f675e20f0f50f0f50f0f,0x50f0f5fd16a04540fd16d53515153033510bb5bb013553fd16e007d000d03fd16f505fd170d05050e13202e332e033f85202323e0202322020320e233003af4b,0x3032e1720227232324a20223023fd171233b82123213b320230f1d30e231b12303abf211553551b15515e0f0f5257551fd17215535210515e8035e005e00f2b,0x5e00505e303503505005515f1d3bc565f561565b151565f877454fd173fd174535fd1751b3515f883b8033510bb5bb015e23535f2e5e0f545f5603533f595053,0x50505e20f1d50f1d50f1df2ff695f1d0f1d3553fd177007a00a3fd178505fd17935050e1233033232423272321212303f0f210a23013202e6320232023322072,0x320e330032e17202a20223023f5c20230e17474e0121244f35227e150507007f2a7c6f37775fd17bfd16a2735fd17cfae273744747b74fd16e7fd1777d17c57,0x2112e0100120022b7b72f891023201b1500505f8702302305fd17f07201fd180102322100170e04044022070070e0f3800704040b70e67b7022020b7203e00,0x3232332e232e033f572023320203e1220b7203e020e33af8603032b7232423232323230fd16f230fd178230a230a23223232b7b720b72a20233cf20230e11e05,0x151e0011b11e131150511551fd1621158501e1505051fd1811e35131e1b7112101e1cf21e531e0b115151e1531e15faf121b71e021e451511f331e1f4113115b,0x7511551fd16311585351b81e351f1553531e131131331101e3f8a11fd1841515115f8b115fd1861b41b23e01e36115656613131f42013f4a1e45cf050f365050,0x10cff5afd1645cf1cf5fd16c0b25b20fd11a5fd1700fd1715fd1790f5c110bd5bd11f8900b4100110011010a0aa0010b12120311ce0e0f24005050c60be0a110,0xe2100150fd18720350bb203c6202002031210fb00101e0001221500505bb02302305f6c022c6211211001010a0aa00a011ce0e0f2400c60be0a110e31b10e0bb,0x1a0e0100113313311831183118118131e031b131331e13683863e083833b011b03e113e0131e0831e183e08b2338b2118b13311811878781871b031b01b21e2b,0x1b1110131313131e0311b101133113b103113e01e130303110e0300306030603103013311377007b437030334100133101fd18a3e0b81103113b31e5001131b1,0x303b1bf1e00131103113313131e301131e10603060330303110e03003103013e0043307331e1031e20b10311311377007b4100133101fb11e2001e331e231e5,0x31e761e931e558591e153531131e131e148481e231e93e00331731331e2031b101a1e033600363e311331e100130303110e2103013311377007b4100133101fd,0x18c1e200144771b213731b21373744747b24b2b477b2b477d17b274774131344b2b4b4775050e07700b011b08810018008b0cbcbb0b201100300301e00330011,0x500507001e00b03881001040e040707040e070e070e3704400b407007b20880b00cb001330331bab0314b0313b0313b031ba031ba031a131ba131303e11b01b0,0x13b01b031ba01331e130b00b0030e2103013b0b03b03b0cbcb00cbb01001e20011001ef7031e6cf1e0b21e0b21e0fd18a1e0fb11eb61e6fd18c1e15850505011,0xcf1e0b28081e75115115311561212141e041b121271e457250751155050107b1fb2571757245623531e1535fd18e275fd18f2711275b1112112720212012b712,0x1fb31e2001121212121b11e0711b121127117b123112371e1b422021120e2627260710701721127720722724232412012b7121fd191237b81123117b31e50011,0x71b12707b1bf1e123231126b4727b4623242427231e1231e27b1271e021212121e321121e1b422b42112b47b47177b417211277277212712b7121fb41e2b1b11,0x27723232242422411241e1a211271722331e32711b121a1e0a322b421123737177317211277277212712b7121f8c1e2b1b114460063e0663c10071c112071012,0x77db007344344c171c1121277575f8d7f8d7c1fd1957e0272f8ef5d2fd198b7121f6d1551caca1011727027b51e0221f8d772272112551caca14460063e0663d,0xd007dd007344344dd7e05f8d57e0fd19afd19b14416527fb217526bc233131616131b1271b1271b1271b1271521522341423141e041b121271b121275725b475,0x11557fd1955771e02112727272722fd19c121fd19d2fd19e121f6efd1a0cacafb5144132b71ba23233132b71b7231ba2b71ba2b71a1b71ba1a12122341423142,0x1241ba212b71e1322423323f8e3fd19a1bafd19c31ba22b72b72b7b72b7b7212b71e2a211baba1ef70b71e7fb31e0611b21e0fd1911e0fb41ebb21e6f8c1e158,0x5b45f5d5fd19b11fd19d1e0b28b281e5803833818381838e238e038b20833808303e18807b0880e430038384868183818183038b2038b2018b203818e17808a8,0x8b03808b2b08080e1131613131b31e0b313131e1676761166f6f6fd1a31fb6fd1a561f4c3113b37b3717b613f4d131b31e2fb7f5e13e57343b23b23a3a3e343,0x43b8b83b8fd1aa3a3a34343fd1ab3f4e3f70fb83af71b84b84a4c6aafd1b0fd1b1a80838e2b28e0b28b203833f7281b2838183b2b380833880b0880e368b2860,0xfd1b300fd1b400f8f8e1b2b280b288b1848184a808b0cb808b283b2b8818381b2b3b08080330e218b20bb818183818383838e633833838386b2fd1b68b236818,0x4848b18b23b8818b21b383e181b2bb8b2a13887b088b03fd1b73fb93fd1b9fd1ba3afd1bb8e1b2b28b2b28a8b28b0cb8b08b2b08b08afbaf90a8b2b138b23f7f,0x81e081b218b238b23f7f811831e0b113184148131e03e11e13887b011b03f913fd1bf1b1f7331b18118b28b2818b11b0cb1b01b21e2b1b112233b32323233233,0x237223223233f7223e023323a232322342323232e03e0b12323322323323e72e1772772a2a223323f922323ae133600637336f6f633fd1ab300fd1b723380b22,0x38fd1c2b2300db3e0433f9131fd1c3b12123e2f933f933fd1c5f603372723fbb233121fbcb2331f16f161023b58b208b23231221f93372272112331f16f1613,0x3600637336fd1a3633f4e300fb9300dd3e0433fd1bf3373f933e2fd1c93326a020a611331fb6133f70300fd1b921380bb20381b123380b22038f16b222131433,0xb1382821b1b12123e07fd1c5331331a11a27272723fd1ca2828233121f16b2af16f16afbdf16f16fbe33233226bc83223fd1188623723236fd1a526233fb8238,0xfd1b4238fd1ba238bb238fd1cd82282e0323234232e038f7328238f952823e02237288233f603e2a2e17272727223828f7423828fd1d0fbff16f16fd1d2113a1,0x1331e13a31a1a1e2a1a3e163e261e033131f4c113e0f713e0f8f3e0fd1bb13131133114131e031b1313e4113e31137b47b433131f9623323b0323b0323b72323,0x3fd1d423233b823b0cb23b0cb23b0a23b0ab02b022323234232e03b0cb2b023b02b02322323323e7223232b7b72b7b72a2a233b22323ae1118b2b2fd1d511b2b,0x38b211b211b21b21318183e01e18b2b2368b23fd11a861e03fd11a8b23fd11a8b2118b23bd1e0313118b211b21b2313f921e1388b43fbb3fd1c91fd1caf7431f,0x96b28b2818b211fd1d6fd1d71ae000b511aa1fb71aafd1b0a00fba10012a380b22038f16b21a1b1aab1a1b1b1212a3f16a3f163fd1d8c62c62afd1d62a3121f1,0x6b2a1f161e0af16023f168b208b2a2312213fd1d9f163c622c6211211f16ae100b511aa1f5e1aafd1b1a00f901a0bb0a1b11a1b1aab1ae0f16aac6afd1d71f16,0xa1101313131e30113110311331e130303110e0fd1da00fd1db060f64060f2d10fd1dc01b13113b8b800b84b8b8040b844100133b81031fd11d33b8b8110311fd,0x11db31e50b10b11e00b10b11e13fd1dd3e01b11b136fd1def64fc0f2d36b8b84e1b8b83b831e0f391b3331e2b1e11e03f521b131b1313b811b111b1113fd1dd1,0x1b131b11e0b1343431133fd1e1f753fd1e3f971b1fc131b131fd0cc13fd0ccb8b84b8b8414b1133b8b81331f391e2b1e111313121213313313fd1dd2331e1322,0x321123e22323313e013217123b7b72b7b722b7223212a123121fc223112113b31e5aa1131b1233116e030f64036bc34343e10fd1da03fd1e1f7513130f641013,0xfd1e7fc3300db334336633c112331c112c13535f463f463c1f3a334342423fc4233121f981551caca1011b53fd1ed03f2d31e03232dd11f46342242112551cac,0xa16e000634343e10fd1db03fd1e3f97300dd334336633dddd3345f4653e0433fd1ee16616533fd11e13536bc13241324133133fd1dc133fc1133bb133fd1ef15,0x23f1b135214212313616131231b121b12123532594511553f3a5331e02141234242424223121fd1f023121fd1f1fc5cacafd1f31e4fc61e741e231e7f2d1e061,0xe0b21e0b21e0fd11d1e0f391e7f331e5b211fc21e658545fc45fd1ee11fd1f01e0b28b281e756531e207560456561e1560ba560ba5611560ba1e0531561b01b0,0x161e0610131e156050751e1550501065166116700b010016310161e2001]) c l7 n7
  have l8_1:=lSF2 r_d_8_1 1147 r_x_7 (dH r_P 5327 5 [0x36e03612126060565f766f766fc7f77663676647272663623312161fc80066f29ba10160ba161db006551f26f2611221f7667227211206ba611011b56ba551f2,0x6f26136e0366760605f7656e03676646636fc9006dd0061ef0033676110fc761151e2317114127172721131e3331e2ba101e0b111611bb1161baba1e10ba1e1f,0x26f261fd1fbf26f26fd1fc151521521212136161613612121f47212356256751155616165656f775661e023116227161624727272721662312162312166f4f16,0x6f50166f78166bb16f79f26f26f991e361ef8156561e261e265656131e271e247b47b41e131e2ba1e0ba1e0212121211211213312121e1622323626313136363,0x6313361323232b73fcd22b7131324b7b72b7b7212a12331e1321b0ba13b0ba131a131a131aa113161b01b01ba11ba1e0b0311b031331331e16b0676116e0bafd,0x20466b0ba6fc86fc91baf4f61bab0ba11b3b0b0bab04b0b3b04b3b3b0b3b3b01b0ba1b03bab811b0311bab0ba11b011b3b31e6fd037bab0ba1e0baba1e0b0303,0x11060fd2050ba060bab0404b0b3031ba1b111b0ba3b81e20ba0ba1e00161b01b01ba1e0ba1031331e160606110e210f5001bab011b0b3b300b3b01001b0ba110,0x11b31e2001eaa3b5110f2615f265f9aa1ba11bab62b6211a11a31e2ba101e3baba1e10ba1e2f261e1f261e15fd207f265b622b61e101ba1e3ba1ba11f261e6b5,0x110f261a1ba11ba1b611a1ba101e0b11e0bb11f261e15115115311561212161e0612121e456250b751e155050106afd208561656235623561e15656235623112,0x356112112b720212012312161e200112121212131e03112112112311231e1622021120e262326031030132112b7b720b722b723232412012311211b3233b8112,0x3113b31e5001e0230a1e02121212113113112311231121121e16223211226336623636313361321b712323242b723b7b72b7b7212a1233b811231132311211b3,0xb31e63a231e0aa163600663636e0003161203101233600366361212565f7a6f7a6c1f9b6e03c92c923623312161551caca110123316120363600663636e00036,0x31221f7a6d622d62112551caca166366d65f7a56e133616316526fd20816526bc1623162316616231623162316231521521212161613612121b1212356256b,0x9511556f9b5661e0216123b92b92b92ca2231216231216fd20bcacafd20c133132313231b72314232331ba231ba231a131a131212121212312312121e1622323,0x6263631336132273b32323b7b72b7b7212a1e23211aa1efd058501e15050161e2f2d11fd20d1e4b28081b21e241e3b81e5b11e4b31e231ef00b31e4f661e5b21,0xe6fca1eaf641e061e041e0b21e5b31e131e558541e15fd20f5fd21011fd2111e1b21e1b28b281e3b8b81ea212121211332311211fca23112113b31e132232112,0x3e22323313e01323117277277227223212a123121f7b231121131e5aa1131fd0b72331e4fd2131e5b21e1b31e331ef00ba1e5585f441e15fd2145fd21511fd21,0x61e1b21e1b28b281e2ba1e96e000634343e000fd20f2331012031fd2171300db334336363fd21412331fd21812fd0533535f7c3f7c3f9cfd21b3e0442423fd21,0xc233121fd21d1551f27f271023b51101132313232fd21e11f7c342242112551f27f2716e000634343e000fd210300dd334336363fd215fd11f3345f7c53e143f,0xd21f1161013131e03101e0311bb11311b11331e1031e13a1e031e131e0fd0b71e131e33e04f9c31151e2311241424231e3331e3f27f271fd220f27f27fd22115,0x1665613531623142314133231fd20d231fd211231bb231fd2221523f53135214212313161361231fd21621fd2232123532594511553fd21b5331e02311424242,0x424223121fd22423121fd225fd226f27f27fd2271ed31ed61e031e031e031e331e031e131e531e631e059591e15353131e14949131ecb11e6b21131e561e0f15,0x1e0b21e0b21e0b81e0b81e9f411e5b211f7b1e6585b45fd21c5fd21f11fd2241e0b28b281e7a101a1a1e0a101e3a31e1031e0a11a1e1a1e6a3f2715f275fd228,0xa1c62c62a11a31e4f271e1f270131e3a131a131e15fd229f275c622c61e3f271e0a101a1a1e0a101e1bb1e0b1a11a1e1a1e0fd0b711f271a11c6a11f271e1511,0x51153115613131e20131e45f0f050fd22a51e155f0f050fd22b10f0fb1fd22c5b11b15fd22d04540fd22e531e1535f0f0bc5603110b15b1113113fd22f007100,0x13fd230101fd2311e2001e0838311768b2b2fd22e861e0831b21b3118b23b87384b2b38b2118b1e01e07171181181e2771771e17887b011b07fd2327fd2331b1,0xfd23471b181e18b2fd2358b28b218b11b0cb1b01b21e2b1b112332633233623242327231e1231e23a231e0231321721231e32311b11a1e03322321123e113e01,0x3211277277212a123121f9e1e2aa11013171b1131e03e1b1b1fd237fd2381e130303110e4f8500fd23910fd23a01b13113fd23b0077fd23c00f7f710013fd23d,0x101fd23e3fd23f101fd2401e50011b11b100fd241110119740b2fd22e911011303f7f18855b011b0fd2427fd243717ca1009b20fd22a07947997966933b200fd,0x6970f5507e03003b275858b0b07fd2447fd120f9f7755fd2467cbb2006006c144fd2323663e3db00db00c1f913003130f851013c1c15f0f5fd247ddfd247f0f,0xc1fd248c1c1fd2498fd2438fd24afd24bb0fd24cba1b01fd24d1551caca1011b5ddbc03361e0b53fd24e3b511fd247c1fd24288fd24fb011b0551caca1006dd0,0xfd22b0dd6bcdd44fd2333663e0dd00dd00ddfd1bf3003ddddf0ffd2445fd2475f0ff0fddfd250fd2511b1b1165b1f0ffd22c1b15b16bc1b184148fd234131616,0x13e11b1b1bb1b1b1fd25215b1f0ff491b15b11b1818f731e133fd23a1b1331b1313fd2535f0f857f9f51155f0ffd2485f0ff0f1e08118fd2548fd2558fd2568c,0xa8b0fd2571b01fd258b0fd2591b01fd25afcecacafd25cb2b24fd22fb241b21b2b3b3141373b2b24b34b2b2fd2354b2b247e0d1f08b2d1f35b213fd25dfd25e1,0xb213b2b27fd23bb27b2f085fd25f5fd242b2fd246fd254f08fa0b2b011b0881caca18b2fa08b0cbcbb0b27e0011303f7f15fd261fd2435fa0b2b0b21e0cbb0ba,0x881caca1004004b244b24b2b247e0b200b600b2b27007b2ccfd255fd121b2b2fa088b2b0cbcbb0b21baba13bafd2301ba331bab0414b0cb13b0ba1bab03e11a1,0xba1ba1a13f571ba31bab01b0cb1b0ba1bab033fd23d1ba331ba1e0ba3b0b0cbb033b03fd24a3fd2501bafd25731bab0b0bab0bab0cbcbb0cbcbb01b0ba1e2ab0,0x11baba1ef70ba1e7fd2311e061e0b21e0b211f9e1e7f421e5b211fd23e1e7585b25fd24b5fd25111fd2581e0b28b281e520232e232e03e0b1233b12023322020,0x320e2232030030032e1772072272232a20223023fa1232e0320230b130e23afd0bc20323e10e03010b1212030e3bc0e1fd2630e1fcf0070700472020030fd265,0x30fd2660060fd2672031210fd2680e3b120310120600f100e0fd2690100112210e022721120e1f1d10013e00e03030e87070040030fd26a30fd26b0060fd26c0,0xe1f400e0fd26d00133033103307330433033101330bc030106031b10303bbbf0130303eafd239003e0003e003073030e0fd263030e03003e2700b4a00a33003f,0xd26e30030e12233101030320210b12120330e22a02a001001a11707004a20272020030fd26f1010fd27020232031210fd271110e61b120300bb21300fd272203,0xbb2030032202e432e03e0fd23a032323e0fd2732023e02207203200fcf03006232f4b262bc0303a2e177207227232324720223023fd274233fd2752623263f,0xd27623023fd2770b130e23fd278fd2792303bbbf231e10a31a1a1e2010113b103110a3fd27a10131313131e0311b1113e30303110e36030603311377007b4370,0x3033433101fd27b3e0fd27c1103113fd27d1e1212b777fd23b727e13030e0b47b474747e0002112e0b27b210012070fd27e274742b7e02b7fd27ffd28047b874,0xb77b3b27f08c6c6f087d1f0677c5fd2817b42b42712712e3b72e0727e0272b47b47b4272b4727b42b422b4b477b47e0fd27e72b7b727b27f08c6c6f082e34224,0x7272247b8224272b72b77727721023201b10e27201fd28210232201102302300b11001b7770020770e87b770fd27e22070fd2830040b320b702b70fd28440b80,0xb70b30e5f510e0fd2850012727fd28610e17fd27e72b7fd28702b7012420b37b10e1b4202e3b72e0727e0202b422020b420220e070072272b72272422477202,0x247b822427202b70720723232212321232232232b72e077fd23c2727a2a2362726b473272b47233237373773a7233232121237b3277124a1277bb212e17277fd,0x2832a2722b7b72b7fd2882a2aac6c6a3202e332e03e0fd23d032323e0202322020320e23232303003003223232b7b720b722b7232324a20233f63233fd28a202,0x30ba30e23af092303afd28b231e201011b11e13005050011001b70b7808b7112101e00b81e4f631121e001b11e32131e101fd28c1e531e0b11013121b71e0213,0xba1e3fc21e1f7b1e03133110335353313113b7e083813311013b81e10b81ec31fd28d1e0fd28e11fd28f10131b41b23e0fd290fd291fd292fd2931e201313131,0x1fd23e113fa13f9efa11e13030e0fd26500fd26a060fd171060fd26e10fd27401fd27bfd27ffd28000fd284b4b4fd2880b20fd11ab4b21001e20fd2940fd2951,0x1fd2961f170bd0fd297bdfd298113202e332e03e0fd23f032323e0202322020320e232323030030032e177207227232324a20223023f63233b320230ba30e23a,0xfd2992303afd29a23e27343e2ba3ba3a3a334343e2fd2663fd26b3fd26ffd2753afd27c3443b8b84b8b84a4c6a3b8b83b8b33a3aafd29bfd29ca113113121212,0x121f632123233b81e2212121211fd24011232331e13220e36232603103013772072272323271201e2001131fd29d2303afd29e1e1b311b3161613131b3313b81,0xe2316131313131e167676fd2676fd26c1fd270fd27661fd27db37b3717b611fd29ffd2a01aa1010a010b1212030e7c60c600bec62020110fd294a0fd29b1010f,0xd29f2031210fd2a1110101e001b10e0bb100b12031e30012210e222c621121e200aa1010a0a0e4c60c600bea00110fd295a0fd29c1010fd2a01e000101b10e0b,0xb112121212131e0311b111231e1233fd0bc322021120e1103afd2a2031303232303211277207212012723232723121fd2961e1233fd2991123113fd29d1001e1,41919]) c l7 n7
  have l8_2:=lSF2 r_d_8_2 1147 r_x_7 (dH r_P 5378 8 [0x223003030022a23020e2a3b13202e332e03e0fd241032323e022020320e232323032e17720722723232723023fd297233fd29a2323233fd29e0b13a33a3afd2,0xa3bbbf3bba7a3aa3bbab1a3e17373e2b13b1337373e2fd2693fd26d37b73fd2817fd28573fd28bfd28c3fd28dfd2981151151153115613131b11e0fd2131b101,0x3fd2a41e45f1d050fd2a5511550fd2a65f1d010f1db1fd2a75b11b15fd2a804540fd2a9531e15356035f1d0bc110b15b1113113fd2aa00710013fd2ab101fd2a,0xc1e20011717118311831181181b11e0b21b177177fd2ad1e1768b286b2fd2a978b287fd2aeb011b07fd2af7fd2b01b1fd2b171b11e0831e183b2b38b27384118,0xb1e0118118b28b2b2fd2b2818b1e01b0cb1b01b21e2b1b111b1161b11b11b11e0b31b11b11e16b26b361166fd2b36fd2b41b1fd2b561b1b211b2b3b2b3b21b1b,0x11bab81ba1b31e2b1b11131313131e23131e1343431133fd2b63fd2b71b1fd2b831b13113b84b8414b113b8131b31e2b1b1112121212131e0311b111232331e1,0x322021120e26232603103013211277207227232324120123121f63233b81123113b31e5001131b12303abf11b1b1fd0d6fd23810fd2a41b101b171b1fd2ad11b,0x111b10331a1e0a300337373ba113ba1e100130303110e210fd2b901b13113fd2bafd2bb00fd2bc710013fd2bd101fd2be1e200110109419100fd2a907900fd2a,0x500940094907fd2ae906b300940e313018855011b00e1100107f44f4400305858b00e2fd2bf00550e2c10e0fd2a60e0bc040fd2af006fd2b3003fd2b60010100,0x310100bc0e1c1fd21400301010130fd2c05050e2fd2c100fd2c280800b00ba101015510010030dd0e240fd2b0006fd2b4003fd2b70e313010e088b5011b05510,0x1ddfd2150030b505050e21b1b1165b1f1dfd2a71b15b16bc1b184148fd2b1131b16fd2b5161b13fd2b80331b10bb1b10fd2c315b115b118181b11e0fd2161b1,0x3e0fd2b91b1013fd2c45f1d850fd2bf511550fd2c15f1d01e08118fd2c5808fd2c6808b0fd2c7101fd2c8b0fd2c9101fd2ca0e1b2b24fd2aab247e0b244b24b,0x2b2b3b2b24b87e0d1f08b2d11313b2e077fd2bafd2bb5050e0fd2c5f0800b011b08810018008b0cbcbb0b210100b31010030b20e34b300b2fd2b200b2b3004b8,0x70e1103fd2cb001150050b2001e00b0ba881001b2b20070fd2bc00b2b20880b00cb001baba130fd2ab1ba031bab0414b0cbb0babafd2930331a1ba1ba1a101,0x31b01b01bab01b0ba1ba03e0fd2bd1e130b00b0030e210fd2c701bab0b0bab0bab0cbcb00cbb01001e20011001e1fd28a1e3fd2ac1e061e0b21e0b211f631ef6,0xba1ef00fd2be1e15850505011fd2c81e0b28081e530303e0103013e8003300303e00303030030e0fd2cc003fd2cdfd2ce0303e004330733013103030bc06010,0x10bb03013e1700b4a00a33003fd2cf30030e1212323213627b47262332321212371247b327a1277bb213232e032232e17272a2a2322b4233237373773a72272b,0x727fd2d02727a2722b7b72b7fd2d12a2aac6c6a006006343736633c13f0ff0f300db00733030120310b12fd0dc3e1fd2d23fd2d23fd2d3fd2d4337e02723e0fd,0x2d5fd2d6233121fd2d7fd2d8331f00f001023b53b101162613232b51b1fd2d2372272112331f00f00100630fd2cc036bc343736633dd300dd00733030cc3373f,0xd2d23e1773e0fd2d9fd2da00630fd2cd036bc343731131121330bb20331b123e00bb2033f00fd2db20a027310103afd0bc232331b1b12123e07fd2d3331331a1,0x177a27272723fd2dc2323233121f00fd2ddaf00f00afd2def00f00fd2df33233263e0fd2ce23e06bc2324232723262623e0b1233bb233fd2e03223f58332e072,0xe032e13323e0fd2b93fd2e12323e02237233233fd2d43e2a2e1772772727223323fd2e223323fd2e3fd2e4f00f00fd2e5113a11331a11313a31a1a1e2a1a3e16,0x3e263e043e07331e1331e1331331731331e33311b13e2113e311377b477b433131fd2e67747742737b3b12431b21774b3477fd2d04b7747b27c57d17712731fd,0x2e7b127e027e0fd2bafd2bbc673737e0b47b47e0fd2e872112e01c6c61277fd2e8fa222b7e02b7fd2eafd2ebf08c6c6f082772b42b4277b3b124712274242724,0x2e042727b427b472712771fd2ec2272e072e17c62727b47b47b4272b4727b42b477b47e0fa272b7b72f08c6c6f082e172722b72b7b27b201b1202313773fd2e8,0x72fd2ed1fd2ee1b723221c6c6100400474474b7747b2700b6007e020770fd2bcc67b47b47e1b77fd2e8fa22272b7e02b7fd2effa3c6e17b277fd2f1122771b47,0x7b47fa272b7fd2f2b72b7c6e12772b42b4224242242e042727b427b472272e072e17c62727b422b427b42b477b4772272b7272722b72b723323e023e02324232,0xb723232323e0ba233a233a323e022b72e032232323323e0fd2bd3a2323322323323e7223232b7b72b7b72a2a233f9e2323ae1015005388b71e331ba1e1011310,0x1e53e011331b7e0112131e1f9e21e83b11e1231e031e0b11313121b71e021e1315335388b731b81e331b81e331131e231e13113e113113b7b71331131e5fd2f3,0xf39113b811fd2f411fd2f51fd2f6131b41b23e01e13fa1f63363fd2cf3f5c363fd11ab4b23b2b4fd2d11e2abd3bd1e03f4a1fd18c31f8c313f92113fa111fd2b,0xe1fcc1e0fcc3b43b43fd2d5fd2d63fd2d9fd2da1fd2dcfd2e231fd2e6fd2eafd2ebb4fd2effa3b41b4f3111fd2f7fd2f8fd2f9f7e100a00b5abeac6a11a1e000,0x1e100b1a1010aa1b1b1212a3f00a3f003fd2fbc6e02c62a11fd2f7fd2f82a3121f00fd2fca1f001e0af00023b1ab11e4a232b11b13fd2fdf003c622c6211211f,0xa00a00b5abeac6a11a1e0a0bb0a1b100b1a1010aafd0bcaaf00ac6c6ac6a11fd2f9f7e1f00a1121230e030e6c30e37202707004002031210130060e3100101,0x10230230110012210e0227211200100101102302301130e03030e87070040030060e31212e07d17e13030e0774747002112e01001f0811723723f081120027e0,0x4742b7b72fd2fe474b7f0877f08b2712210e27201e00232210010110230230112270e070e47b7022070700420b720400b70e3121212121212121213a131313e0,0x22020320e110301313232313223232b7b720b721a20b711b72323141e1032131323231310011ba23231ba1a31ed31ef013030e211bd1e3bd1611fd2fe00b41e1,0xbd1e1b21bd1e6bd1bd1e2233923e02242e032e132323a23239123932624232126232121233fd2ff233fd3002331233a21922929929393933afd30193e02e1424,0x2a2a223323fa42323ae100f03030700dc04f039609e00e24040e04040490409040e240e0440e2fd30300440e217303fd30410fd305dcf0afd306f0303d610143,0x44010bb0bb014004744747d64fd242007cc00740404040e4cd00cd4e1cd004cc0044fd30700d6fd308400d60e19009b499b49b4df9700b4b414b19391b434fd,0x309700b49e6404904fd30a9649496944b3904fd30bfd30c940499494944fd30d90494944bc949694e09099409dffd30e934b89193914b3909df0f0340e241b19,0x404bbbf9100cd030700f0a04cd906b30094990e24040e04040409049040e240e0440e2fd30f00440e217303fd31010fa5f03dcfd312dc03c9fd3131b3014fd31,0x43b8044010bb0bb014004744747c94fd243007fd0e3007404040400f030e0fa600f03fd316fd3170f030f0344dc4fd3184dcfd319004dcdc0044fd31a00c9fd3,0x1b400c90e1900991030193b499b49b4df9700b4700b4969496949e604904904904969494949391919304cd910bb94019e144904949099409dffd31c909df0e31,0x37007fd12400b604f83906b300940e19904040e0404040e2904904040b40e0440e2f040044009900990e14f0ab30fa60404044bcbc0404004fd30a0fa6040e,0x27707fd31d04f0a404f0afd31e04d604404400f040f040744747d64fd244007cc00744f0a4fd31f4f0afd320004f0acc0044fd32100d6fd322400d60e24a0a44,0xbcbc040400fd30b0fd31600f3f1b1040f040410104004b1b1744747b94fd120007fd069f3f070f0477f04f0407077f04fd32344f024fd3244f02fd325004f02b,0xef3f040f0444bef0404044f044fd32600b9fd327440b904b9b944f04b8004b9f040f3f0f040f040f3f0fd32800f04004474fd3017fd11844bcbc4e1fd3034fd3,0xcfd30ffd3174f3fb14f044f02744747b94f9f7fd2bf7fd329fd32a7f047fd32b44f024fd32c4f02fd32d4f024f02f02fd32e4f044f024fd32fb94b9fd3304fd,0x331b94b9fd332fd333f04f04fd3345964bc56965e2656556656656959459595935946965659464944fd3189494955b755655655453535353565e0656656fd31f,0x566fd324fd32c56e09459569595fd069fd335fd336fd06904040b3b3044cdbc0fd319460404004fd30d0fd319040e140f2a04cdfd3377fd338747b34fd246070,0x77fd0e4007460fd33946cd04b8040b80cd0e0fd32000cdfd325fd32d0cd0cd4b36b364e1fd0e400fd0e444fd33afd33b004b3fd33c400b30e2ba930394944933,0x939494930fd307940fd31a940a940c09a90b709449939339cb003cb0039394934949e0494090fd321904fd326fd32f940499494944fd33afd33b90494490944b,0x390940e21b4b3610b36b4b36b2b360b306b366b466df4e0600b601b4fa40fd11ab410b2b26e00fd3080fd30e0fd31b0fd31c010bd0bd0160f3606cfb4e1b200b,0x4b200b4660b266b20cf0e0fd32200cffd327fd3300cf0cfb3fd33c00b4b3b600b40e11a010e0b5011a0e1100100fd33d90400bb9040ceb20fd124003070e0bec,0xe0e2f04009040900fd33ef48fd33500f480fd33f90904009040960b30e7bb09409400fd340030b20940e0f049099cc96090e11a010e0b5011a0e21b10e0bb10c,0xef3f0e1bece0e2f0400f65fd33600f3f0e41e161e031e031e031e831e031e931e531e531e652591e153531131e442421e231ea019191313191313131310131e1,0x9e26996993390901039139939399314149344904919019331e1091931b3931b3131b3131a1001101919131e303119310131e19e2311399693969390390310391,0x39119939494934490491901933b811931139311911b3b31e60bb931e0001e0339311969393969394939493131bc11933b81e20bb931e001919131e20131e19e2,0x119903903103913911944904919019311911b31e2001e80301e001015050b611beb680811011031e20101e3031e1031e201e101e15005088b61e10131e301311,0x1e401e00101b611be1011010101e3011006006c144fd3413663c1003e1db00db00c1fd1c30030fd3421013c1c15f0f5fd343ddfd343f0fc1fd344c1c1fd3458,0xfd3468fd347fd348b0fd349ba1b01fd34a1551caca1330030fd342020330e6fd26300fd34b0072027004002030230fd34c30f640060fd34d0e1f1d0010e3f100,3774690528]) c l7 n7
  have l8_3:=lSF2 r_d_8_3 1147 r_x_7 (dH r_P 4653 52 [0xc100fd2a6040fd34f006fd350003f640030030e1c1fd21800101030fd0ec5050e2fd35100fd35280800b00ba1010155100100600634373663300c13c11300db,0x7300320330fd0ecfd0ee3e1fd3533fd3533fd354fd3553372723fd35623e023fd357fd35833afd359fd35aa233263323312324232723212123233bc2631213,0xa2331323e02272e032e13233fd2c023a2323322323323e4afd35b3e12e17272a2a223323fd35c2323ae10b50b50b50b50b50b50bcbc0bcbcb100c30c30f8df3e,0xf3ef93f46f76f7af7cfd24700fd2d2fd34300fd353cc00ccfd35df3efd35ef3efd35f00f3efd360fd36100fa6f3ecc00f3efd362fd36300fd364fd365fd366fd,0x36700fa7fd369cc00cc0bcbc0e5c1dac1fd1c5c1fc7c1f9cc100fd2d3c10a0fd354adbf100c30c3dbf10c1c300c3c3fd36adafd36bdafd36c00dafd36dfd36e0,0xfd316dadbf100da0c3dbdac300dafd36ffd37000fd371fd372fd373fd37400fd375fd376dbf100c30c3dbf10c3c300c3c30bcbc0f100c30c30f100fd377c3fd,0x37800c30c30f1010c30c30f101b10f10b1b100c3010bcbcfd195dadaf60f3af77f9bfd21bfd248fcffd2c1fd2d4fd344fd34bf4bfd351fd355fd35bfd379fd37,0xac3c3fd37bfd37cfd37ddafd37edafd37fdafd380dafd381fd382dafd383fd317dafd384dac3dafd385fd386fd387fd388fd389fd38afd38bfd38cfd38df3dfd,0x38efd38ffd390fd391c3c3fd392fd393bce0fd394fd395c3c3fd396fd397fd398f07c3c3f10b13e312126060939fd35d3fd35d3fd36afd37d33663e000c92338,0xb22038c9b2300db466342423c9233121c9b2991f2cf2c163646006636e0004161204101244600464121266565fd35e6fd35e6fd36bfd37e6e1464fd399424e0,0xfd39afd31824624412161551f22f221c13c1377b27b276060e04cd4fd35fcdfd35fcdfd36cfd37fcdcd0036634e2db00db4004dc40b3dc0fd31944fd39bfd39c,0x4fd39d4fd39eb8b24b2fd39fb344d1c5c5d1030c10e0fd3a00e0bc0dc006fd3a1003fd3a20e1600400f0300bc0e27b20070e5fd38000dcfd3990040dc0fd3a30,0x40b340fd3a40040b800b20b30e3c13c13fd3457fd35276060e04cd4fd360cdfd360fd361cdfd36dfd381cdcd003663dc004e1db00db0040dcdc0fd3124fd3a5,0xfd3a64fd3a7fd3a8c94c9fd3a9fd3aa44f32fd3abfd3acf324774fd3ad173fd3ae173744747c94fd2497fd2c27f327fd0fa746dcdc46cdcd44dc44cd4e2cddc4,0xcdfd3614cdcdfd36efd3824cde0dcfd312f0343c91c9143dcb3dcbc4644f321fd3afbbfd3b0bbf3214e1dc4dcdcfd3a34dc4dc44fd3b1c94c9fd3b24c94c9f32,0xfd3b3fd3b4f32030c100fd3a00dc006fd3b5003f640040040e1fd3460070e3fa600fd38300dcfd39a00dc0fd312040dc0040fd3b600c90fd3b70e430c10e2db0,0x6030e3bb00b600bb00b600101a070e5c300dc0040040e0a0b81010b640e31b10e0bb13e5121260603030939fd3623fd3623fd36ffd3853e043dc43fd3b833443,0x4e0242006e2300db6006fd3b9fd3ba23310b32031fd3bbb3300fd0f1991c0c013003f8e343e2fd24a003fd347ba030ba33fd0f10033030303003de030fd3630d,0xefd36300defd370fd3860de0de34fd3bc4fd3bd3fd39bfd39c00fd3a44fd3a5fd3b1040fd31a44fd0f1004fd3b9fd3bacffd3befd3bfcfcf300fd0f10330e2a0,0xc00c00a031013c10035050e2bc0e1fd3c000fd38700c9808c900460e060b81010160cf550e1bc01101100310010e23030e0f640e0bc040403de0020610120300,0xbc0e112129090e2fd3880040420200602031210b3991001663fd3c166c1fd3c26006646c90063633600dbfc466fd21c3313136060565fd3646fd3646fd371fd3,0x8966c966c9c98c986fd3b9fd3ba0606fd3c3b810160f15161fa9006551bdbd16fd3c4fd3c56fd3c6fd3c760066c96c9fd3b9fd3badefd3c8f2ddede600fa9600,0x6f5dc9c9fbbfd24b0fd2650fd2d5fd2d6fd34810fd17101fd356fd35cfa900fa9606006cf060fd3650cffd36500cffd372fd38a0cf0cffd39d00c9fd3a6fd3b2,0xb20fd31bc9b2fa900c90660e210bd0bd013e5b02b0260603030939fd3663fd3663fd373fd38b3e043dc43fd3c9334434242003006e01300db300fd3c360f642,0x36fd3caf2d300fd0f399afd3cbfd3cca3003fd198343e2fd24c003fd349ba030ba33fd0f30033030303003de030fd3670defd36700defd374fd38c0de0de34f,0xd3cd4fd3ce3fd39e004fd3a7fd3a8040fd3b644fd0f30043de00fd3c3cffd3caf2dcfb3300fd0f30330e2a0fd3cf0fd3d00a1013c10035050e2fd3c000fd38d0,0xc9808c90040060f64010160cf5500300310010e1663fd3d166c1fd3d26006646c9006003633600dbf9866fd21d13136060565fa76fa76fd375fd38e66c966c9,0xc98c98fd3bb0066fd3caf2d10160f15f81006551fd3d3fd3d416fd3d5fd3d66fd3d7fd3d860066c96c96cf00fd3bbdefd3caf2ddeb8600f816006f6dc9c9fbcf,0xd24d00fd2d7fd34a10fd34c01fd357fd358f8100f81606006cf060fd3690cffd36900cffd376fd38f0cf0cffd39f00c9fd3a9fd3aa0b20fd3b7c9b2f8100c906,0x60e210fd3d90fd3da01e0b311b316161b21b21b3b31b3b81e2cf161b21b21fd2681fd2d81e16b26b36cf6cf1cfcf61cfb3b2b3b21b2b611fd3dbfd3dc11013c1,0xfd12a0030fd3dd5050e2c30e3c9808c90040060a1010160e060550e1100100a01101100a0e03030e2404030e12031012031010012129090e2c300420240e020,0x3121010060991001101ac10fd12a0030fd3de0e5c30e1bc0e1fd3dffd3b300befd3e000400a0fd12b1010fd3db30fd3e10060fd3e20e61b10e0bb100b100bb00,0x60110e030c100bc0e0c30040cc06030e1fd0c300101af100e6c300fd3b400bef100e0a0fd12c1010fd3dc0e3100bb001b1ca00fd359c10fd12a0030fd3e30e5c,0x30e1fd3dffd3ab00befd3e400400fd3cb0fd3cf00fd3d30fd3d930f640060fd3e50e3fd12d00f1000bb0e010e030c100bc0e0c30040cc06030e3100ca00fd35a,0xf100e6c300fd3ac00bef100e0fd3cc0fd3d000fd3d40fd3da0e4bb00f100030b500fd22b040fd3e606030030e23fd0fe00110e088fd3e7011b0551001f0f0505,0xe33fd0fe0233b531b537227233233ab5b5a0e133b53b53600673433663b50063b5f40030fd3e83373b53e2b523e023e02e332e033fd24e23233a23233123e02,0x627232423232121233bc233126331b123e0abf2133223723323e72e17272a2a223323fd3e92323ae10010300fd2cc0407060300f0f0e32303fd3ea0e02272302,0xe330e63e0011303fd3eab5b5fd3eb88b5b011b0551b5b51006006b544fd3ec3663600b5b500b500ddfd21eb5e2fd31d5b55b5e2004030dd00fd3ed0b5060300,0x40e270fd3eb0e04f0a00f0afd3060d6040e3cd0e6fd3e777b54e0b5b50f0afd306404f0a4b5d64e0b5e23dd3b56bc0b50fa66003663600b5b500b5b500f0afd3,0x1e4b54b5e0f0afd3eeb5e4173fd3ef1734774744747d64fd24f7b57fd12e7b5746b5f03b5f0346f0afd306cd43d61b51434644b5b3b5bcb51b5bbb5bbb5144f0,0x344f034e2b54b54b5f034b5f0344f0a4fd3f04f0afd3f14b54f0af0afd12e4b54f0a4fd3f2b54d6fd3f34b54d6b5e11331b56d688b506f3d0116363551b5b51d,0xd6636d60060605b556e0d666400b56b56b5006b5006003003fd3f400ddfd3f500fd3f6040d6060030e113010e088d6001106f2d55100160e05050e2b022b0661,0xb534224023606f2d99ab5b5a3e16006343400600b5300b534009b593e1b53b50b50b500c30b50b50b50b50e1f4000bb0e01dd003b50e8cc0040030060e71003f,0xd3f700ddfd12f00fd3f8004f0a00fd3f9fd3fa006fd3fb003f2d00fd1300e0b50b500c30b50b50b50b50e2bb00f40cc0b50e4cc0e21221fd35d3023b58b208b2,0x32342242112991f2cf2c13e36060349fd35d93e0663e000d6300d646633d610124416120463646006636e000460041221fd35e644242fd3ee4fd3f02112551f2,0x2f221646e04fd31f5fd35e56e2464fd3fc46b277b2fd35fdc0cdcdb5b3bc044646cdb54b34b5f0afd3f14b2b24e0d1c5c5d1dd3dd37760fd3fdfd3ed6cdbc0cd,0xf0afd3204fd35f4cde000366344dd00dd40044fd3fefd3ff4fd400004030dd00bc0e0fa600cd006fd401003fd4020e470b50e040b50b5040e47b50e4f0afd3,0xfc004040fd4030e1bb00b600bb00b6030dd0e2dd06030e31a010e040b5011a0e01b10e0bb107b50e640e040e01221fd36234224023b53bc011626023b51b301b,0x3323991c0c013e64603f2d63bc030309fd36293e143f0a43fd40433443440066300dd6006fd405fd406300cc0ba3303b5ba0fd363de0fd3074404b5fd3f203b5,0xde0b3330330a0c00c00a3003fd19a343e2fd250003cc0033de030fd32130fd4073de0030fd36303de00de00de34fd4084fd4093fd3fefd3ff00fd4034cc004fd,0x405fd406cf300cc0e113010e088b5011655003100103dd003605050e4d600460e060cf0e5603030e240403de0e312210e02242112991001309090e040e060101,0x6b5bc161603663fd40a66ddfd40b660fd3f6066bc646d60063600dd1331fd3646d688d606f15611011b56b8551bdbd1fd1ee66fd21f336d660605fd36456e0d6,0x66d66fd405fd406060cc00601b5cf610f156fd40cfd40d6fd40efd40f60fd41006cf6d66d6fd405fd406de600cc01b5fd3e90f5cb510fd365cf0fd308b5b20b2,0xb5fd3f3066010bd0bd016006fd19bd6d6fd1c9fd2510fd26a0fd2d9fd2dacc00cc6cf060fd322060fd36506cf00cf00cffd40000d6cc00d60e113010e088b501,0x1655100100a01101100add0fd12f0030fd411605050e4d60040060e060e420310120310103030e2404030e312210e02242112991001309090e040e2601a010e0,0xb50b5011a0e01b10e0bb100fa8dd0fd12f0030fd412b50e8fd4130040030fd4140060fd4150e7bb00b1006101030dd0e0fd3f80e0bc040cc06030e11a010e0b5,0xb5011a00100bb001b1cc0b50e4cc0e423326331e123242327231e123233fd416233fd4171133abc261311323132317231723131313131b1231b12313afd0c01,0x313a13e0223721123e113e013211272721a2a7123121fd4181e2aa13e27373e2fd4193fd41a3abf3afd0c03fd131737fd3233e2fd1313fd1313bbbf3afd0c037,0xb73fd41b7fd41c7afd0c07bbbfa3fd41dfd41e3fd41ffd4203a3aabbbba221313e082821bab221233606034fd36a391931a1e13e000b921380b920381b123380,0xb22038b9b24113a24242423b92828233121b9b2af2cf2cafd421f2cf2cfd422991e2016131e00141161141161141e1041e1441ebf22b76e04fd324fd36b61151,0xe4414fd4231241424241e3441e3f22f221fd424f22f22fd42515]) c l7 n7
  have l8_4:=lSF2 r_d_8_4 1147 r_x_7 (dH r_P 5862 11 [0xc6c6131377f067c57b2c5fd1327b27c5fd41b60fd426fd4276cdbc0cd00f02fd325fd36ccd4d14cdd1f06d1d100311344f061b1c50bbc50bbf061b1fd428c5fd,0x429c50bbc50bbfd42ac5fd42b4004f064c54f024c544fd42cfd42d4fd42e4b94b94c5b8b24b2c5b3f06c5c5f06fd42fc5fd430c5c5fd431c5fd43244130100bc,0xe0fd31600c5001fd433103fd4340e01b100bb00bb01b100fd43500bb00bb00fd4360b507cc007b20fd1330070fd41cb50e5f5100f02fd4230040cc004f020fd,0x4370040b340fd43800400b940b800b20b30e3fd4390e1fd43a0047c674c6fd0ba173be173744747b94fd0ba7fd0ba7f2077be7746beb146f20144f8344f834e2,0xf834f834bebf4f20f82bebbbb43b91b9143fd43bfd429befd43cfd43dfd435befd43ef201bebfbcbc464414e1f024f02f02fd4374f2044bbbebb4e0fd43fb94b,0x9fd44044b944f20f20f82bebebff20221313e2b02b021baba2123e04603fd11e63bc03030fd36f391931a11343f0243fd4413344344a2424242001121330bb20,0x331b123e00bb2033c0fd4421001fd443fd44423360c02036af0923310b32031c0b3ac0c0afd445c0c0fd4469930a03aba343e2ba003af09030c033babac0fd13,0x4030ba33c0fd41d3de030fd32630fd4473de0e0fd3700de003a030f09af090aa34fd4484fd4493fd42cfd42d00fd4384af09040c0a4c0fd43f040c044fd443fd,0x444bd330c003af0933c0b80c003c0fd44ac0fd44b0f090c00c00f090fd44c0c00c00fd44d0331ed0fd41e60e11101151e2b91141801b9808101e1bd1e20b81e2,0x110010e111b111611bb11610fd44e1e10bb1e1513010e240403c01121300bb20301b120300bb20300fd44f22b020210ba2120330e091901a1140a2024202011,0x20262031210b30e5991e0fd4501e0b1110fd451116bc141b91e0311611bb11611b11e10bb1e1bdfd4521edbdfd41f6b96110fd37161151e2b911b918b91b98b,0x981fd443fd44411011f1711611bd1161bdb81e10f151e1bdbd1fd453bdbdfd4541511fd45511fd45610fd45716cf1b91b9fd443fd444c0161bd161f1711bdb30,0xbd11bdfd458bdfd45910f5a16cf1b91fd1ca101fd2dc1f171bd1bd1fd0c911bdfd1350bd11bdfd418bdfd4206cf060fd32700fd3720cf0161061cf1f171e0fd4,0x2e00b91f170b90bd1b9bdfd4400b20bdb9b21f170bd0bd1f170fd45a0bd0bd0fd45b0661e26161b21b21b3b31b3fd45c11b311b31faa161b21b21fd2711fd2dd,0x1e16b26b36faa6faa1bbbf61faab3b2b3b21b2bb11bbbb1d000b5d0f0cd0fbdd0fd1fbd0fd220d010301fd45d3d000fd2ded0fa800fd10bd0b5fd1300b50fd32,0x8b50b50060b1fa8b106fd1300100fd130fd377fd3780fd1300fd13000bf00fa8fd421f0cfd424f0cfd45efd429040fd45ff0c4fd42ffd43000fd439f0cd0fa80,0xbfd0fd4603fd461b80103fd4621fd463b3fd445fd44c00fd453fd45ad000d00bbbb010bfbcbc060fa8100bfbb0bb0fa801fd464303fd1001060b101060fd435,0xf0b404fd465fd46603fd467fd4681b301fd469fd46a3b80bbbb010bfbcbc060fd0c31b500b5fd100f0bf0bfbefd100fd1fcfd100fd221fd10000fd2dffd08900,0xfd089b50b50b50b50e0fd12d00fd12d00bf00fd0c3fd422f0bfd425f0bfd431fd43200fd43af0bfd08900f0bfd446fd44d00fd454fd45bfd08900fd0890fd0c3,0xbb0bfbb01b1b1165b1bcfd1171b15b16bc1b184148fd46b131616131b1b1fd46c1b1b1fd46d3e01b15b1bcfd1171b15b1bcbc1b18f801b18f951b11f471b11f,0xd2231b13fd2731b13fd2e133bb1b133bffd1375bc857fd32951155bcfd3795bcbc1e08118fd46e8fd46f8bf8ca8b0fd4701b01fd471b0bf1b01bfbffd472caca,0xbfbfb1bcfd117b1bcbcb1f80b1fd473b1fd474b1fd475b1fd476b1fd477bffd137bfbce2fd32abce3fd37abce0b1e0fd478f80fd479f80fd47af80fd47bf80bf,0xbbbbf80fd47cfd47dfd47efd47ffd480fd481bfbfbbbbbfe0fd482bbbbbfbf233226bc33223b1362324232723262623233fd483233fd48433b133223f6833223,0xfd13127232723232323233fd253233fd2c423e0bffd13723e0bb332237233233fd37b3e2a2e1727277277223323fd48523323bfbfcacabf3fd13133fd0c03373,0x73e2fd4863fd487bffd137bc3fd131737fd32b3e2fd131fd37c3fd131fd131cefd0c0fd0c037fd4883fd4897fd48a7bffd48b7bbbf73fd48cfd48d3fd48efd48,0xf3bfbb3bfe0bbbbbf82282e032323232e3322382828fd478282326838623932294288293fd37d93e1a266233238b9238b9238b9238b924626234242424223828,0xb923828b9fd490f2cf2cfd49116131614165616562631661624162416241624152152121211611412121fd479212fd48856265964fd32c511556fd37e5661e02,0x6162464244fd49224242241216241216fd493f22f22fd49447f3774cdfd495b173fd496b173744747b94fd25477fd2c577fd46efd47a7c57fd48946cdcdfd497,0xfd49846cdbccdcd4cd4cd44cdf02fd32d4e2cdfd37f4cde1f06f02fd499f0343b96b96434e0fd49afd49bc5bbc5bbfd49cfd49d4e3f02f02fd49944f024c54e0,0xfd49efd49fb944b9fd4a04fd4a1b94b9fd4a2fd4a3fd4a4c5c5fd4a5fd4a60b17303fd4a7b10f036bc0f030fd4a8f03fd31706f02fd499cd03b9fd4a96fd4aa0,0x64fd4ab3fd4ac0440fd4ad0bb0bb0fd4ae40f3804f03744747b94fd25507077fd46ffd47b007fd48a4f03040f024040e0fd3800f0300f03f5144f024fd4924f0,0x2fd49904e0f02f02fd4af004f0244fd4b0fd4b1004b9fd4b24fd4b300b9fd4b40fd4b50e0fd4b647fd16074f83fd4b7b173beb173744747b94fd2567fd2c67bf,0xbf77be77bffd48b46f83bcbef8346f82b1f82b14f834f8344f83f02fd32e4e2f83fd3844f83f83cef82f82bebbbb43b96b9643fd4b8fd49bbefd4b9fd4bafd4a,0xdbefd4bb4e4f024f02f02fd4af4e0bbbebb4e0fd4bcb94b9fd4bd44bffd4beb944b9bfbffd4bfbebebfbf922b02e4323232323232323b02b02b0fd47c2b02393,0x229426933fd11e963bc232393932393fd38593e1a23243f02243fd4c0232324242344244242422336e0233bb233fd4c166fd4c22366fd4c3fd4c4236c0236fd4,0xc5fd4c6c0c0fd4c733f8633defd19c343e2fd2573fd2c73fd470fd47d3c03fd48c3de434fd32f33fd4c83de33defd3863dedef09e034fd4c94fd4ca3fd49efd4,0x9f4fd4b0fd4b14fd4bc4c04fd4c3fd4c4cf3fd4cbc03fd4ccfd4cdfd4cec0c0fd4cf15fd16215618181e20131b11616131fd47e013fd48d56850b9511550fd38,0x7560561616561e08118b98088b9161684b980866fd4c20616166cf6fd4d010160360e2fd4d1160bb16232323232693239623242324233de066230bb230fd4d29,0x2202e7b0202b0fd47f2023932294299290fd38893003a2e144204242022306e0fd10e23026fd4d30e116163fd4d41616b1fd4d516566fd4d616566bc1684168b,0x916e13166bb166fd4d715fd16315618181fd1f016161fd22413131fd480313fd48e56856b95616165656fd3895661e08b916168b9b98b98b98b9866fd4c3fd4c,0x416e0fd10e6fd4d8166f2516fd4d9bdbdfd4da6fd4dbfd4dc6fd4ddfd4de66fd4df66cf6b96b9fd4c3fd4c4de6fd4e0bd6fd4e1fd4e26cffd164cf6cffd19db9,0xb9f74fd258fd274fd2c8fd2e2fd471fd481bdbdfd485fd48f6cfb96cffd3306cffd38a6cfe1f17fd4a0b9fd4b2b9fd4bdb9bdb9fd4e3bdbdfd4e4922b02e4323,0x232323232323b02b02b0bf2b023932294269396232393932393fd39093e1a23242423232424234242442442233233fd4e5233fd4e66e0236fd4d0236fd4d866b,0xb2366bffd138bfbbbbbf33fac33fd139fd19e343e2fd2593fd2c93bfbf3bb3bf3fd139434fd3313e2fd139fd3913fd139fd139cefd138bf3443fd4a14fd4b34b,0xffd4be4bbbf43fd4cbfd4e73fd4e8fd4e9bffd138bfbfbbbbbf1613161b1165616561684168b9166166fd4ea166fd4eb66315fd16615618181fd1f116161fd22,0x513131bf313bf56856b95616165656fd3925661e08b916168b9b98b98b98b986fd4c5166fd4d316e0bffd13816e0bbbfbbbbbf6fd4ec6fd4ed6e2b96b96fd4e0,0xfd4ee6fd4effd4f0bffd138bf6faafadfaa6faaf6eb9b9fd1d0fd25afd277fd2cafd2e3bfbfbbbbbfbf6faab96faafd3326faafd3936faafaacefaabffd4a2b9,0xfd4b4b9bfb9bbb9bfbbbbbfb50fd1680b5fd130fd1a0f0cf0cfbffc5f79fd20bfd226fd4f1b1030b1fd4f23fce00fd2e4bffd472bffd48200fd10bbfbfb5fd13,0xb50fd333b50b50060f07fd4f3f0706fd130bc0b100fd130fd394fd3950fd1300fd1300fa8fa8fd490f0cfd493f0cfd4f4fd49b040fd4f5f0c4fd4a3fd4a400,0xfd4b5f0cbffd4bf00bff0cfd4f63fd4f7fd4cb0603fd4f86fd4f9fd4e0fd4c6fd4ce00fd4d9fd4e3bfbf00bfbf0bbbb0fd4fabf0bfbb0bb0fd4fa0b1fd4fb303,0xfd4fcb10fd12d6bc0f070fd0c3b1b1060fd4adf0b404fd4fdfd4fe03fd4fffd5006fd50106fd502fd5033fd5040bbbb0fd4fabfb50fd1690b5fd12dfb5f0bf0b,0xfd1d2fd1f3f99fd20cfd227fd25c00fd2e5bfbf00bfbfb5fd12d0b50fd334b50b50e0fd12dfd396fd3970fd12d0fd12d0fd0c3fd0c3fd491f0bfd494f0bfd4a5,0xfd4a600fd4b6f0bbf00f0bfd4c7fd4cf00fd4dafd4e4bfbf00bfbf0fd4fa0bb0bfbb1e13a3113a1193191a1e2a1a13191133119319131131131313969396939e,0x211993931e0933933b6933b6141e093494993191b61ef1061e061131e341e041e361efc05965961e156561e2414944fd5059141e1d177f08cdf06cdd11f06ced,0x11f06ced144b64b6d14d1f06d1f064774f08173f08173744747f084f0877f087746cdcd46cdcd44cd44cd4e2cd4cdf84fd506f0343b61b61434e6f84f84fd506,0x4e1fd507fd508b644b6fd509010ce0ce01017303fd1211060f030f0306f84fd506cd03b6fd50a1fd50b014fd50c3fd50d044070b50f51f03040b50b5040e1400,0x4744747b64fd1210707740404040e244f844fd5054f84fd50604e0f8444fd50efd50f004b6fd5101e13a3191a113a1193131a1a131a1a1319191311331193131,0x3131313139e2693969393131393939393943f84943fd51193931414934494499331e2fd5129311fd513fd514a33af09f09dea4af093aa3af09af093e1ba343e2,0xba3ba334343e2de3de34fd5154fd5163fd507fd5084fd50efd50f4fd513fd514cf1e361efa150501e15050161e261e1b600df1b61e2411fd5121e4cf131e00a9,0x31e13393119693939693949394933f091e40a3191a1e2010101919131e20139e211990909119449049931e1fd1121eafd5171e2b11e061e061e041e0b61e231e,0x361ef215656161e2656561b61e2b6b6dfb6df11fd513fd5141e1fd1121e3fd51811fd51916161b61b6fd513fd514f091e1cff17cf1b61b61f171f171cf161b61,0xf961fd27b1fd2e66b66cf6cf6cffd509b6fd510b61a1ae01bab2212a3a0b50f2ca9f2c9fd51a11ae000b610012a380b22038b6b2be11ab62b62ab62a3121b6b2,0xa1f2c1e0af2c12219fd51bf2c9023b68b208b2a23b622b6211211f2ca1a1ae30b50f2ca11ae000b61001be11aab6ab61f2ca1c44b84b843c4b3b2b7b7b24fd51,0xcfd51dfd51efd318443c4b3c44b834e0b6fd51ffd520b6c44c44e3b3b3c4b344c444b8c44c444b7b244c4b3c44b8b2b7b7b2b7b7b2b7b2b74e2fd3994fd3fc4f,0xd423fd4924b6fd50544b8b8c444c4b34c44c4b6fd521fd522b61e201b51a1e001f0d1e5041e1f0d41e5f22b7b6fd335f2215f225fd52311be1b6fd521b62b62f,0xd11f0d41e4f221e1f221e0cc140141e45fd524f225b6b6242f22b6fd5251e3f221e301b51a1e001f131e5b6fd336f221e0be1b6fd5221b6f1311f2211b2b24f,0xd526b24773b2b2fd2354b2b247e0d1f08b2d17fd527fd5281b217e05fd5295fd52ab2fd337fd495f08fd52bb2b011b0881caca18b2fd52b8b0cbcbb0b27fd527,0xfd52872737e1b77fd25d22773737e04747e0fd52c7b2712b7b72e0ac6c6a747427fd52c247b74b3277b2244d17c572b7b72fd52d3232272e03233232e033fd25,0xe2323323232233623263323323e7272323212e17272a2a2232121233b323312331233a2123323fd52e2323ae1b2b24fd52fb24773b244b24b2b2b3b2b24b847e,0xb2b2b3b3d1f08b2d11b2177fd530fd114b2e277fd2e7fd2ec5fd5315fd532b2fd338fd496f08fd533b2b011b0881caca18b2fd5338b0cbcbb0b27747747b217,0x7fd2d047b7b3774b87b2b27c57d172737fd530fd114223737e2fd53472b7b72e0ac6c6a27fd53422b7b72fd535fd5297fd5317b27b27e04cdcd40fd536fd305d,0xc00dcfd339cdfd536cdfd3fdcdfd426fd497cdcd004464c9c94e0cc00ccdc40b3dc0fd319440044b2b24b3dc44d1c5c5d14fd537fd5384fd53940047447fd53a,0x103017347c94fd25f007cc0074dc040dc0cdfd30540400cd0e0fd3ed00cdfd427fd4980cd0cddcdc040f03464e1dc004dc0044301c91030b30bc0604010bb0bb,0x14fd53b00c9fd53c400c90e1b277b2fd536dc446fd53df0afd3f14b2b24e1d1c5c5d1fd52a7fd5327e040fd536fd3054cdcd00cdcd004d6d64e0cc00cc40044,0xfd53efd53f4fd5400fd5410fd54200fd5430fd3190b3e0b10b3fd5440b8fd5450b3b30e1b500b5fd52bfd52cfd533fd534b8b3b3b8fa00fd27e0fd2e8fa2cc00,0xccb50b50b50b50e4fd49900fd506b8b3e1b8b3e0cc00ccb8b8fd546fd54700b8b3fd548b800b30e1cac6cac6e0b27b27b50b50e0c5f064c54fd54900f0db6b6f,0xdbebef06d1f06c50bbd1e01be00bef06c5f064c54f0dfd54afd54bf0dfd54c4b24b2f06c5b3c54d1c5c5b277b24fd54dc54d1d11c5f65fd54e4b2b24b6e0c5c,0x5cac6cac6e0b50b50e0c5f0600f13b6b6f13bebed1c50bbf06d1f06be00bef13fd54ffd550f13fd5514b7cb4cbbab73cbbab73b744b74b7b74cbcbb7b7cbcbb7,0xb7d9b7cbb743fd537fd53b43fd53efd30744b844fd33a4e3fd39bfd39c44fd3fefd3ff4fd42cfd49e4d9fd507b8fd546b843b8b8b3b3434e0d9afd54ac0fd54f,0xc0d9a44b84b84e0b8e0fd546fd54744d94b84b3e04b84d9e0fd552fd553fd554fd555d9d94b7cb4cbb7cbb7b744b74b7b74d9b7cbb74fd5384fd53f44b844fd3,0x3b4e2fd42dfd49f4d9fd508b8fd547b84b8b8b3b34d9fd54bfd550d944b84b84d94b844b84d9b2b2b3b2b2b3b2b3b2f05b21b3b3b21b3b3b2b2b3b2b2b3e0b8b,0x8b2b6b2b6b2f89b2f05b21fd52dfd52eb21fd535fd11ab2e2fd27ffd280b2fd2eafd2ebb2fd2feb2b6f056fd539fd53cf056fd540fd308f05b2b3b2b3fd33cf0,0x5fd39df05fd400f05fd42efd4a0f05b6fd509b3fd548b3b2e0b61fd54cbdfd551bdb61b2b2b3b3fd548b2b2b6b2b6b2b6fd556fd557b61a1ac6c6b2c5fd1327b,0x27c5fd558b50b50e0c5f064c54fd55900a11abebe1001b6e0be00bef064c54f0dfd552fd553f0dfd5564c5b8b24b2c5b3f06d1c5d1e0c5c5b277b24fd55ac540,0xc5bbb1b3b10441d11c5c54b34c5f65fd54e4b2b24d1d1c5c51a1ac6c6f06c5b50b50e0c5f0600a11abebe1c50bb0f061b1be00bef06c5f13fd554fd555f13fd5,6034905040593]) c l7 n7
  have l8_5:=lSF2 r_d_8_5 1147 r_x_7 (dH r_P 5032 13 [0x30b20e2b2fd2b200b2b3004b80070e27fd55b001150050b2001e00b0ba881001b2b20070fd2f100b2b20880b00cb0e07fd55b0237b2713773fd54172fd55cb,0x7fd55db7b72322ac6c6a0e17720702c674004744747b74b22040277b6007e1b7fd5412272b7b72fd55e23e023e02272e032e13233fd2cb23a23233623e026272,0x321232321212331233b32331233a21322323323e72e17272a2a223323fd55f2323ae1001070e27fd28300b7b3004b800b20e0fd5600e0f51002307f7f0e2720b,0x7fd5610023220e1b7702207007b7022020b720773011707f7f5fd562fd5635fd542b2b0b21e0cbb0ba881caca1004004b244b24b2b24b2b20b307e0b200b600b,0x2b270fd28607b2ccfd4a7fd121b2b2fd54288b2b0cbcbb0b2070fd56200f0300fa50e060f0afd54300d6fd564004fd5650e3b50070700b50e2b504040b50e6f0,0xafd51c004040fd566004004b51030173744747d64fd261007cc0070f03fa54f03040f0a4040e0fd3a00f030e0f0300f03b5f0304460cd4301b510306040b30bc,0x10bb0bb0144f0a4fd51d4f0afd543004f0acc0044fd56700d6fd568400d60e36070b20e0dcfd3a300b2b3004b80040e270fd5630e0fa500f030dcfd31900c9f,0xd569004fd56a0e470e1fd4a800dcfd51e004040fd56b0e01fd55cfd55d0fd561b21060fd5640fd56906b3fd544b3b3b8b3b80b2b2010fd56c0fd56d01b500b5b,0x2e2b3b2e0b3b20fd2870fd2edfd2f2b200b6b50b50b50b50e4fd4a900fd50ab2b2b3b2b3b2b3fd5440b2e0b3b600b2b3b3b8b800b3b2b3b600b20e11fd180161,0xb21b21b31e0b31fd2821fd2ee1e16b26b361166fd3a16fd4011fd433fd4aa61fd50bb211b2b3b2b3b21b2b61b3b3b81b3b31b31e2fd56efd56f10bab7303cbba,0x30fd5650fd56a03b8fd545b8b3e10440a0fd5700fd5710a4004b744b74b7b74cb0b70b7b7cb00b740404040e4fd4ab00fd50c44b84b84b8fd54504e0b8b8004,0xe0b8b8004b3b3400b80e13e1b7343e2ba3ba3a3a334343e2fd3a23fd4023fd434fd4ac3afd50d34b84b83b84b84a4b8a3b8b83b3b33a3aafd572fd573a0c60ca,0xe2c500b6fd56c00f13fd5700e1f5100bb0e010c6cc0b20070e3f65fd51f00be0cc0cc004f130fd57400400b20e71007fd57500b2fd1330e2f48fd57600b2b30,0x4b800b60e0c60ca0e2c500b6fd56d00f0dfd5710e2bb00f510c600f48fd52000be0f0d0fd5770e2bab7303cbba030fd5670fd31a03b8fd546b8b3e10440a0c0,0xc00a4004b744b74b7b74cbcb0b70cbb7b7cb00b740404040040fd3a4040fd40300fd4b000fd50e44b84b84b8b8fd546fd54704e0b8b8004b3e0400b80fd0ff0,0xfd5780fd5790fd0ffcbb7b7cb4fd566fd56b4b8fd547b8b3e0fd0fffd574fd577fd0ff4b7cb4b744b74b7b74cbb7cbb74e6fd438fd4b14fd0fffd50f44b84b84,0xb84b844b84b8b3b8b3b801fd55efd55f0fd11ab21060fd5680fd31b06b3fd548b30b2b2010bd0bd01b2b2b3b2b2b3b500b5b2b3b2b2b3b2b3b3b8b8b200b6b50,0xb5b2e20fd2840fd2effa3b200b6b50b50e4fd4b200fd510b3fd5480b2e0b3b600b20e11a010e2c5001fd56e10afd57200100bb001b101100400bb00b10c6b20,0xfd1330070fd57a0e3f48fd52100be0f480fd5760040b3f0d0fd5780040b800b20b30e7b6070b20e240cc0b2040e11a010e2c5001fd56f10afd5730e01b10e0bb,0x10c6cc0e0f65fd52200be0cc0f130fd5790e3233132123172123131e031b121231131a13623e02627231e1231e1233fd57b233fd57c2311233a11322321123e1,0x13e0132112727212a123121b61e2aa14004b51030173744747b64c6007ce070770bbbb4ce040b64040e4cebbbf0bb0ceb5b10446014301b51030ce0b60ce0b60,0x10440bb0ce1b14e1b6004ce0404e0fd57d00b6b644004ce0b600ce0b500b5b6e5c600c6b610301b63b600b6b50b50b50b50e360b6060fd57e00bf00b6e400b6e,0xb10401b64b600b6b6fd57f00b6e03b6b80103b61b6b3b600b60bbbb0b60bb0bfbb00b61040b6bbb301b500b5b6e610301b63c600c6b600b6b50b50b50b50060,0xfd580060b60e3bf00b6e31040b1b64b6b600b6e000b6b630103b61b6fd58100b6e000b60bbbb010bb040100bb0bb00baa303baba030fd57d0c003ae003b6b80c,0xa30c00fd57f0c00fd58104e000ab7a4ae2ba00aa0b70ab74040a040e4c000f09a4b84b8ab8b800b84aa04a4ab6e0a4004a0f0900c0011b6b60b61e1b6b60bd1,0x1060b60bd061e00bd0b60bd0b60b2b211b611b6101b51b21b2b6b6c011b611b6101b51b21b2101f3111bd11b6b50b50e210bd01b6b600b2110b21b211b600bd1,0x12121212133113132331ba21231e132232112b062326b03e213e0132311722723232477277212a1233b8112311323121fd5821e1b0ba231e323b0a1e0aa1b733,0x4344334b843b8b34b84a4b8a3e3fcd33b8ba3ba3a3a3e3fd3b83fd4043fd441fd4c03afd5113b8b33b3fd5833a3aafd584fd585a10161313131310131ba131ba,0x131e160606060e331b3130fd58610fd4c201fd51234b34b83b3b300b34b2b3141b3441001e1b3b8b3fd11d100103310011a1b31c01a1ba1b33fd587131b3bafd,0x588136fd5891b3631b34414b2b31a1c01b31a13161313113fd582113b8113311331e16464663f2d663f1566fd3b9fd3ba66fd405fd4061fd443fd4c361fd5133,0xb34b2b3b34b3b8fd5833b2b3b344b3b34414b61e0abd3bd1e1fd58afd58bfd58cfd58d1e1b311b316161b341b2b3e0b81e2316131313131e1646463631fd444f,0xd4c461fd51434b34b8314b611a3110161313131310131e2aafd134131a13afd58e60606060e210c001a031b3130a3ae13b3b300b341001aa141b3aa1e20011ae,0x10010a1b31b30a1331a1ae21baba212a3a0b50a0b50c0a9c09fd58fabeaf48f0dafd584aaf1ff0daf0de02c02001e0001e2001fd58afd58ba00a2a310b32031,0xc0b3a1c01e0ac012219fd590c09c022f13023b1ab11e3023c01b301b3a2311c0a1a1ae50b50a0b50c0aabeaf65f13afd585aaf14f13af13f13ac0001e0a0bb0a,0x1b11001fd58cfd58da00a1c0a1b02b02e3332323233b0ba2b023b02b0232232332b032323b03e823232b73fd59122b7232324b7b72b7b72a2a223e1fd5822323,0xb0ba23b0ba23b0a23b0a23ae1133132313231b72314232331ba231ba231a131a131212121213232331ba21231e1322323323e113e01322b73fd5922323b7b72b,0x7b7212a1e23211aa19030933993933993030393300330039e233939393393090fd407903fd447fd4c8930399393993949493449049a90993e1f2d9093930de93,0xb3930c0930a0e13e2b833fd5923b7b8343b8ba3ba3a3a3e3b8434b83fd3bc3fd4083fd448fd4c93afd5154b8b8b3e03a3ab8b84b8b84ab84b8b8aafd593fd59,0x4ab733434434b8e14b8b84a4b8a3e3fd59133b8ba3ba3a3a3e3fd3bd3fd4093fd449fd4ca3afd516b8b8fd5833a3aafd595fd596a11b311b316161b21b2b3b3b,0x81e2cf161b21b21f631f9e1e16b26b36cf6cf1bdcf61cfb3b2b3b21b2b611bdbd13003a3a3e2a003a03033ae0fd134030a33afd59730303030e4c000a030c003,0xa3ae13b8b800b84a00ae0040c0ae1bd33a03ae20a00c000a0c00b30a033b500abaabaae2ba00aa00ababac0fd134030baa3c0fd598b50b50a0b50e4c000f090,0x30c0030fd599af1ffd593f0dfd595afd552fd55300fd578f1fa00ac0fd59a040c0c04fd58afd58bbda00ac0fd59bc0f170f09a0c00a0aa0c0c00baa303baba03,0xfd59c0c0030c0c0404c0fd59d03c0f090b3a30aa0c0c0b500abaabaae2ba00aaf0900c0ab50b50a0b50e4c000f09af14fd594f13fd596afd554fd55500fd579,0xf14af0900c0afd58cfd58dbda0c00af090a0c00f09a1e161e031e031e031e831e031e931e531e531e652531e153531131e472721e231eb56531e20b356045656,0x1e1560bc56035611560bb1e051513131e20131e156050b351e1550fd3c05601065166116b300df10016fd58610161e2001ea0fd59e0110015050b611beb68081,0x1e1bd10b81e201e001e2b11e0bb110b11e1031e101e15005088b61e301a01e6011001b611be10101e1bd01101e3233123132172123131e031231ba21a1e03b0,0x623b032627232423231e1231e1b0ba231123b0a11322321123e113e013211277277212a123121fd11d1e2aa13e1b7343e2ba3ba3a3a334343e2de3de3c0de3af,0x934b84b83b8b84b8b84a4c0ab3e03a3aac0c0a1a010e2be0f0d0ac01e000bb001b11e320300b110ba21203009090f0d0f0d20201102031210b30101e0001e12,0x219009022cc211211001a010e2be0f130ac01e0001a0e0f130a001101001e431e061e031e031e0fc61e731e031e831e061e031e031e5b31e231e031e552531e1,0x53531131e131e172721e231ea31613131fc611b3113131e1676761166fd3c16fd40a1fd450fd4d461fd5173b311b33b37b3717b613fd587131b31e2fd59ffd5a,0x11b1161b11b111b111b11b11b11e16b26b361166fd3c26fd40b1b1fd4d561b1b21b31b2b3b3b2b3b21b1b11bafd5881ba1b31e2b1b1115151153115613131e2,0x131e456050b3561e061556050fd3f6106fd451fd4d656165604560b35661e061b356560bc5603110bb56116116b300df10016fd58910161e2001ea61e0f151e,0xb61e0b21e0bd1e0bd1ef3031ef406060e211bd1e0b60041e1b61e5fd59f1e0b1101b51be1b61e0a1e2aa1e9bdfd5a1b5110bd15bd5fd5a2b611b6b68b681fd5,0x8afd58b1101e2bdb81e10bd1e2bd1e1bd1e0b11b10131e45fd5a3bd5b688b601bd1e3bd1b811bd1e1fd5a01e0b1101b51be1b61e0a1e0bb1e0b11e5b5110bd1b,0x611b61b61fd58cfd58d1101e2bd1e7fd5a41e9b21131e7f8a1e061e0b21e0b21e0fd28e1e0fd2f41e8f8b1e061e0b21e0b21e0f631e0b81e5585b45fd3c45fd4,0xc11fd4db1e0b28b281e6b3fd5a416161b3b21b2b3e0fd5871e2fd5a5161b21b21fd28e1fd5a61e16b26b36fd3c56fd40d1fd455fd4dc61fd518b3b2b3b21b2b,0x611fd5a7fd5a81e6fd5a41e6b21e2ba1e7fd5a91e061e0b21e0b21e0f631e0f391e8fd1841e061e0b21e0b21e0fd28f1e0fd2f51e5585b25fd3c65fd40e11fd4,0xdd1e0b28b281e6b3fd5a416161b2b31b3b2b3b3fd5881e2fd5aa161b21b21fd28f1fd5ab1e16b26b36fd3c76fd40f1fd456fd4de61fd519b3b2b3b21b2b611fd,0x5acfd5ad1e0611611611565661616e0fd5891e2515115f8b11561df1b2101fd2f61e456050b356050fd410106fd457fd4df5616560b2560b3560cf560f15110b,0xd5611b300df10011001eec01ef016060e211bd1e3bd1611b600b21e1b61e1b21b61e3bd1e1bd1bd1e4fd5a711fd5ac101b51b61b6fd58afd58bc01e1bdfd5aeb,0xdf09101b51b61fd1d610fd2941fd2f7fd2f81e3bdfd1350bd11bdfd5afbdfd5b0b50b50e210bd01f17060bd060fd5b1fd55600b61001bdfd5b20b20bdb6b21f1,0x710bd1e20bdbd]) c l7 n7
  have l8_6:=lSF2 r_d_8_6 1147 r_x_7 (dH r_P 1520 110 [0x11bdf170bd1e1bdfd5b30bd11060fd5b40bd060bdb6b20b2bdfd5b51e00bdbd11fd5a811fd5ad101b51b61b6fd58cfd58dc011bd11f17101b51b61fd1d710fd2,0x951fd2f9f7e1f1711bd1b50b50e210bd01f17fd55700b61f1700bd1e00bd1f171e261e031e031e031e831e031ea31e061e031e031e831e031e552531e1535311,0x31e472721e231e961313131e23131e2676761166fd3dd6fd4111bbbf61fd0b73113b37b3717bb13fd58e131b31e2bbbb1e056531e20a560a56561e1560a560a5,0x6161b1560631e051513131e20131e156050b351e155050106abf56166116b300df10016a1016161161100110161a1a1e30311a3101a1e160606110060fd5b606,0xa0e110bf01aa11ae0040b3aab3b300b3b21001a3ab8110311ae011011b3b31a1e0a1e20a031e00a0a1e0a30311060fd5b70a060aa40aab3031a1b111aa3b81e,0x20a031e00161a1a1e201a1e160606110e210bf01aa11ab3b300b3b21001aa11011b31e20a0a1e631ec31e461e031e071e041e8ba1e0ba1e732231e13e11131e4,0x72721e171131ef6130301e10e1161e2f2d11bf1e4b60041b61e241e3b81e5b11e4b31e231ef9130301e4f6416110e111bf1e741b611b60041e1b61e8b311b8b8,0x1ea31eb2332633233623242327231e123233b11e33a231e0323132317231723131313131b1231b1231a131a13322321123e113e0132112727212a123121fd5af,0x1e2aa13e27373e2fd0bc3b13a3a37373e2fd3de3fd4123bbbf3afd0bc37b73fd5587fd57a7a7bba3fd598fd59e3fd5a1fd5b03a3aabbbba01b5303b510bbbb0f,0xd33db5404b5ce03b5101b530bc0b101060ce1b10bb0cebb01b500b5ddfd0eaddfd1d8ddf9addfd228dd00fd2fbce00ceb5ce0b50fd33eb50b50e0fd3df0ce0e0,0xcebbbf0bb0cefd51afd0eafd523fd0eafd55900fd0eace00cefd58ffd59900fd5a2fd5b1ce00ce0f4000ce0cec6f08cef081be3be1c63f08bebec6f08b6f08c6,0xf08c6f08c6d1bebed1ce6befd5b8be6fd5b9fd33dcebef48bef48fd33fceb6cef0dcefd3e0cefd413d1bebfbed1f06bebbbbf0d3be1b61be3f06b3beb1d11be4,0xd11bebbbebbd11b6beb6bef06bef48f48fd576bed1bebbbebbd1f0dfd59ab6f0db6fd5b2d1bebed1d1f06bebebfd13e1b7343e2ba3ba3a3a334343e2fd3e13fd,0x4143bbbf3af093443b84b84a4bba3b8b83b8b33a3aabbbba1e26161b21b21b3b31b3b81e2fb0161b21b21fd2a11fd2fc1e16b26b36fd3e26fd4151bbbf61f17b,0x3b2b3b21b2bb11bbbb12331321231212131e031b12123131313a13623e02627232423231e1233b1231e23123e0abf11322321123e113e013211272721a2a7123,0x121fd5b31e2aa1b500b5b510301b53c1fd0ebc1fd1d9c1fd207c1fd229c100fd2fddbf1000cedb0bbbbb50b50b50b500ce0e0fd3f800cebbbf0bb0ceb5ce04b5,0x40fd340b5301b51030b10bc0601010cebb0bb0ce1b1fd51bfd0ebfd524fd0ebfd55a00fd0ebdbf1000cedbfd590fd59c00fd5a3fd5b4db00db00ce00f10cec6c,0xccecc1be3be1c63c6bebec6f13b6b6c6fd121c6ccc6b6bebeb6ce6befd5babe6ccfd340cecebebececcceb6cecccecccecccebebfbecef51bebbbbcc3be1b61b,0xe3b61be4ccb3beb1be1bebbbebbbe1b6bef65b6fd525bef65fd54ebeccbef65bebebbbebbbef13fd59db6ccb6fd5b5b6bebeb6b6bebeb6]) c l7 n7
  have l8:=(LNa (LNa l8_0 (LNa l8_1 l8_2)) (LNa (LNa l8_3 l8_4) (LNa l8_5 l8_6)))
  have n8:402=r_d_8.length:=by decide +kernel
  have l9:=lSF2 r_d_9 402 r_x_8 (dH r_P 3574 58 [0x3b1bc3b13bc3bcbc73733f523e0f1bb1f2e3b13f33a3a33b1b13d5737f663e2d53d53d5d5f53f543d5ad57f413b37b33fd13c3b83b33b33b8f55f493f34f85f5,0x63f35ab13bfabf3b137b73f577f427a7c6a3f58f593f4af673a3aaf2af36a1b1b13b1d51b13b31b13f2f1b11b31b11b81b13f5a1b13f681b11b11b11b11b13b1,0x3b1bc13131b11e0f431b1313f5b1e1373731133d53d51b1d531b13113f4b7f2b717b113f69131f371e2b1b111b1b11b17f381b17bc7b1fd13c1b11b31b11b81b,0x17fd1601b17f861b11b11b11b117177b1b31b17b11b11e0b81b1717fd1621e17e211b77fd1637fd1641b1fac71b1b7117f0e7f0e717b11b7fd1661b71fad1e2b,0x1b113b3b33bc3fd1683fd13c3bc7b1b13b83fd13cb3fd1693b33fd13cb8fd16a3fd13cb2f873fd13cb2fd16c3b1abf3bfab13e17b13b37b1b33b83e0b8b1fd16,0xd3b13fd16ea3a337373e2fd16f3fd1703fd171fd1723afd17337b73f0e7f0e7a7c6a3fd174b23b2fd1753a3aaf88fd177a1b1b11b13fd13e1b13bc1b14b31b14,0xb81b1b81b1b1fd1781b1b1fd1791b11b11b11b113f521b131b1313b81b1b31b11b113f5c1b131b11e0b1343431133fd17b3fd17c1b1fae31b131b813b8b84b84,0x14b113b8131f891e2b1b11131613131b1b31b11b31b8b313131e1676761166bc1b31bc6fd17f6fd1806fd1811faff8a61fd1843b311b337b31b31b37b3b37b37,0x17b611b1b13f8b131b31e1bafd1861b3bafd1871b31b11b31bf1b11fb0f6c11b1b11b16fd18a1b16bc1b13b31b13b31b1b31b13fb11b13fd18c1b11b11b11b11,0x31613131b11b11b1b313131e16b76b361166fb26fd18e1b1fd18f61b131b313b3b3b7b3b71b1b113fb3131b31e2b1b111b3b33bc1fd13e3b81bc3b81b33b31b8,0x1b1b13b81fd1913b81fb41b11bf1b81b113f1b1f4331b8313b81b11b31b1b313f8c1f8d31fd0b71e0fd0b7343431133fd1953f8e1f5dfd19831f6d3b811b83b8,0x4b8414c613b8131fd19a1e2fd19bfd19c11b1b11b1b1fd19d1b1b1bc1b1b1b31b1b1fd19e1b11b31b11b8b1b1f6e1b11b11b11b11b1f2e1b1b11b1b11b1fd16d,0x1e1b1b1fd1a01b1e01b11e0b1f0fb2b2fb5ba11baf0ff6ff0ffd1a31b1fb6b11b1b211b2fd1a5b2f4cb21b1b11baf4d1ba1fb71e2b1b113e173733f5c3e0f8cb,0x1b1fd1a0b1b13f5e3f6ef5ea3a337373e2fd1aa3fd1ab3bc3f343bc3f4e3f70fb83af7137b73fd1b0fd1b17f72fd1b377fd1b43b33fd13c7b3a7c6a3f8ffd1b6,0x3fd1b7fb93b8fd1b9fd1ba3b33b83b3fd1bbfba3a3ab1e0af90f91aafd1bfb1f073bfaf73bff923b11b1b11b1b1fd1c21b1b1bc1b1b1b31b1b1fd1c31b11b1b3,0xf931b11b1b8fd1c5b1b1f601b11b11b11b11b11b11b11b11b11e0f8d1b1e2fbb1e1f1db2b2fbcba11baf1dfd1c9f1dfd1ca1b1fbdb11b1b211b2fbeb2fd1cdb2,0x1b1b11baf951ba1f741e2b1b113f5ef603bc3fd1d03f353bc3fd13c7b33b37fbf3b83b33b33b8b1e03b1abf3bfab133f333f5b37fd162373fd16e3e1b1b13f5e,0xb1b1fbbafd0bc3a3fd0bc37373e2fd1d23f963fd1d4fd1d53afd1d637b73fd1d7fd1d87fd1d9fd1da7a7c6a3fd1dbfd1dc3fd1ddfd1de3a3aafc0f39a1313131,0x31e23131b1b11b11b11b1b1373731133fd1e13f751b1bf31b11b13bf3bc1b13113fd1e37f9771b17b1bf11b13b33bf1b13fc1131fc21e2b11b31b81b11b1b111,0xb13bf3bf1b11b1b17b14fd1e77fd13c4b14b3b34bcbc4b84b34b34b8fc3f464f3afc4f984fd1edf3fb14bffd1eebf4b147f6674d5744747b34fb57fbc7f3f7fd,0x12474bc4b34bcb34b84e0b84d5d54d5fd1ef4d5d5fd1f0fd1f14d5f3fd544f0e4fc54f0efd1f34f0e4f0ef3f4f0e44fc6b34b3f764b34b3f3ffc7f77f3f13161,0x3131e2b11b31b11fc813131e164646bcb31bc6b36b8b36d56d51d5d561d531133b31b31b33b3b34b3414b611bcbc3f29131b31e13fc91b33fd1fb1b31b11b31b,0xf1b11fd1fcf471bcd5d5bcfd163dcdcfd16ffd17bfd180fb2fd195f6ffd1aafd1c9fd1d2f4fb1f50f34f78b1f79f99f10fd1e1fd12af10bcdcbcd5bcd5bcf64b,0xcbcd5bcbcd5fcdd5d5fcdbcd5d5fd204fd205bcd5f10d5f9adcfd207dcfd208dcf7adcf9bfd20bdcb3fd20cf98dcb3f10dcfd20ddcfcafd20ffd210fd211f7bf,0xd213fd214b8fd215fd13efd216b3f64b8fd217b3fd218f7cf10f9cfd21bf10bce0f10fd21cfd21df10f10b1fd21ebffd21fbff10b1fd220b1fd221fd222fd223,0xf35fd224b1d5fcdd5fd225f46f0ab3f0ab3fd226fd227f2db8fd228b3fd229b3fd22ab8bce0f40b1fd22bbffd22cbff40b1bcd5d5bcfd164f0af0afd170fd17c,0xfd181fd18ef8efd1a3fd1abfd1caf96f40f75fd12ff40bcd5f0abcd5fd1efbcd5bcf2dbcbcd5fcdbcbcd5bcd5d5bcf40d5fd22df0afd22ef0afd22ff0afd230f,0xaf40f0afd231f40fd232fd233fd234fd235f9efd237f40fd238fd239f40f40fd23afd23bf40b1d5f53b1bcd5b1f02b1fd171b1fafb1f5db1f70b1fd1d4b1f07,0xb1bfb1fd117b1fd117b1b1bffd13fbbbfb1b1bffd23cbffd23dbcd5f02bcd5fd1f0bcd5bcfd11ebcd5fd204bcd5d5b1bcb1bcbcb1f07b1f07b1e0fd23ef02fd2,0x3ff02fd240f02fd241f02b1f07bbbfbbbfb1f02bffd242bbb3bbbfbfb3fd243fd244f9ffd246fd247fd248b1f07bbbfbbbfb1f07bfb8bffd13ebbb3bbb8bfb3b,0xffd249b1f07bbbfbbbfb1f07bffd24abbbfbbbfbffd24bbce1d5f54d5bcd5facf02f02fd172faef8afd18ffd198fb6fb8fbdfd1d5fd24cfd24dbffd117fd24ef,0xd24fbcd5f02bcd5fd1f1bcd5bcfd11ebcd5fd205bcd5d5f07e0fd250f02fd251f02fd252f02fd253f02fd254bfbff02fd255fd256fd257fd258fd259fd25afce,0xfd25cbfbffd25dfd25efd25fbfbffa0b1e1f07f07d5b1f07b1f07b1f07b1f07b1f07b1f07b1d5b1bcb1f84b1fd173b1fd184b1f6db1f71b1fd1d6bcf84bcd5bc,0xd5bcfd138bcd5bcd5fd261f84fa1f84fd263f84fcff84fd265fd266fd267fd268fd269fd26a3e2b13b33b13b8b7343e0b333b8b23b23a3a33bc3b33bc3b83434,0x3e2f9a3fd22d3fd23efd2503afd2614b3b33b3b33b8b2b33b8b2b33b1ab33b8ab14b3b34b33b3b34b34a4b6a3b8b23b2b33a3aafd26bfd26ca1b11b81b31b11b,0xc6b81b36bc4b3b31b3b31b34b81b34b81b11b81b31b11b716141b711b311b81b71b71e164b364fc561166fd2076fd22e1fd23ffd25161fa14b31b34b3e04b3b3,0xfd26d414b614b8141b31e2fd26efd26f1cdf57f4bcdfd270b1fd271fd272fd273b1fd274fd13cf0eb3b3f0eb8b3b3b8fd1a5fd1b0fd1b1fbefd1d7fd1d8f06fd,0x1e3fd132f06cdbcfd275fd276cdbcfd277f46cdb3f0eb3f0efd1f3b8b3b3b8cdfd208cdfd22fcdfd240fd252cdf06fd263f0efd278f0eb8b8b3e1b8b8b3e0f06,0xb1fd279bffd27abff06b1b3e3f0ef0efd278b3b3f06b3f0eb3b8b8fd27bfd27cb3b8b8b3fd27db8b3b8b3f06fd27efd27ff06fd280b1fd281fd282fd283fd13c,0xfd284b1f03bcfd285fd286fd287f98f03bcf0efd278f0eb8b8b3fd288b3f63b3b3b8fd28ab8fd28bb3e0f51b1fd28cbffd28dbff51b1f03f42f2bf03f0eb3b3f,0xeb8b3b3b8f4cf72fd1b3fd1cdfd1d9fd1daf51f97fd133f51f03b3b3f0eb8b3b3b8f03f7af03fd230f03fd241fd253f03f51fcfb3b3f0eb3fd26db3f0efd278,0xb3e1f0ef51b3f0eb3b8b8fd28efd28fb3b8b8b3fd290b8b3b8b3f51fd291fd292f51b1b1b6fd293bbbfb1b1bbbccefd294bbbfcebcb1e0bbb8b6b3bbb3b6b8bb,0xbfb6fd295bbbfb6fd296bbb3b3b1c6b1ceb1b6b1c6b1b6b1c6b1c6b1c6b1b1bfb1b1f07ceb6cef0eceb6ceb8cefd20dcefd231b1bbbfbbb1f07b6e1f0eb6f0eb,0x6b1b1bbb3b1b3b1b8fd297b6b8b6fd298b1b8bbbbb8b1b1f07bbbbbfb13e1b73433b13fd2993b13b83b83f8b3fb33b8ba3ba3a3a334343bc3fd13e3bc3b83b83,0xf293de3b83fca3fd2323fd243fd2553afd2653b84b3b8f0e4b8b8fd29a3b33b84b84b83b8e04b8b84a4b8a3b8b8b3e03b1abf3b8ab1b3b3fd29b3b8b3b3fd29c,0xfd29d3b8afd29e3b8af09afd29ffd2a0adef58f69defd166b8b8fd174b8fd2a1fd2a2b8f4df8ff95fd1dbf09fc1fd134f09deb8b8fc6b8fd2a3deb8defd20fde,0xfd233f09fd244fd256def09fd266b8b8fd2a4b8fd2a5b8fd27bfd27cb8fd28efd28fb8f09b8fd297b8fd29cfd29dfd2a6b8fd2a7b8f09f09fd2a8fd2a9f091f5,0x9161b21b21e2fd1b61fd1dc1b11b31b11fd2aa1e16b26b361166fd2106fd2346bc1b31bc6fd2ab1f9ffd25761fd267b211b2b3b2b3b2b2b31b31b3b2b31b2b61,0xb3b3fd29bb3b31b31b3b3fd2a61e1b3b8b31fd2acfd2ad11b11b31bf1b13b13fd2ae3b83b13bc3fd13e3b83bc3b84b33b34b83b8b8fd2afb3e03b1abf3b8ab13,0xe1b7343e2ba3ba3a3a334343e2fd2113fd2353fd246fd2583afd2683443b8b84b8b84a4b8a3b8b3e1fd11d3a3aafd2b0fd2b1a1b11b3fd2b2fd2b31b31b3b1fd,0x2b41bc6fd2b51b36bc1b3b2b31b3b2b31b3e1b81b11bf1b31b11f4a161b21b21f891b31b31fd19a1fd1b71fd1dd1e16b26b36cf1b31b36f2d6f7b6f9e1fd247f,0xd25961fd269b2b31b31b3b2b3b3b2b3b21b2b61b3b3fd29cfd29d1b3e0fd11d1f171b31fd2b61b31fd2b7fd2b81b3fd2b9fd2bab3fd2bbfd2bcb3fd2bdb3cfb3,0xe1fd29cfd29dfd2afb3fd2beb3f17cff67f37cffadb3b3fd175fb7fb9f74fd1def17fc2fd135f17cfb3b3f76cffd213cffd237cffd248fd25acff17fd26afd27,0xdb3fd290b3f17b3fd298b3f17fd2bffd2c0f171a161a1a1e2a1a1e2b1b3fd13f1b31b11fd2c1b3fd2c26b26b361166f9c6fd2381bbbf61f076bc1b31bc6fd2c3,0xa11ab3b2b3b21b2bb1ab31b31b3ab3afd29e1a1b31b3b11b31b11b1b11bbbb1afd2c41b31b3afd2c51b8b31b11fd2c61b81b13bc1fd13e3b81bc3b81b33b31b8,0x1b1b13b81fd2c73b81fd2c81b3b3131313131e23131e1343431133fd21b3fd2391bbbf31f073113b84b841b84bbb813b8131fd2b61b11b31b3b11bbbb1b1f2ab,0x1ceb1f48b1f88b1fb0b1fd19bb1f90b1fc0b1e3bffd13fbbbfb1b1bffd2c9bffd2cacef48cefc7cefd1fccefd12bcefd21ccefd23ab1bbbfbbb1f07cebcbbbfb,0xbbccefd2cbfd26bf48fd26ef48fd27ef48fd291f48b1bbbbb1bffd2ccbbb3bbbfbfb3fd29ffd2a8fd2acfd2b0fd2b7fd2bfb1bbbbb1bfb8bffd2cdbbb3bbb8bf,0xb3bffd2ceb1f07b1bbbfb1e2bbbfbfb1b1bffd2cfbbbfb1b1bbbccefd2d0bbbfcebcbbbfbfb3bbb3bffd2d1bbb8bfb3bbb3bfb8b1e0bbbfbfb1f36b1ceb1f65b,0x1fd177b1f6cb1fd19cb1f91b1f39b1f07b1b1bfb1cef65cef77cef47cefd12ccefd21dcefd23bb1bbbfbbb1f07fd26cf65fd26ff65fd27ff65fd292f65b1f07b,0xbbbbfb1fd2a0fd2a9fd2adfd2b1fd2b8fd2c0b1bbbbb1e0bbbfb1f07b1]) c l8 n8
  have n9:35=r_d_9.length:=rfl
  have l10:=lSF2 r_d_10 35 r_x_9 (dH r_P 64 63 [0xd5f52f1bd5f2ef0ef0ef33f66f53f54f41f55f49f34f85f07f56fd13ff07d5f0ed5f35d5f57d5fd13ed5f42d5f58f07f59f4ad5f07f67f2af0ef36f0ef2ff0ef,0x5af0ef07f0ef68f07f43f5bf4bf2bf69f37f07f38fd160f07f07f86fd162f07]) c l9 n9
  exact lSr2 r_B l10

def T_raw:=6192467149693399088
def wit:Circuit:=⟨[⟨.and,[0,3]⟩,⟨.not,[6]⟩,⟨.and,[7,4]⟩,⟨.or,[1,5]⟩,⟨.and,[8,9]⟩,⟨.and,[10,3]⟩,⟨.or,[11,2]⟩,⟨.or,[0,1]⟩,⟨.and,[13,9]⟩,⟨.or,[14,4]⟩,⟨.not,[15]⟩,⟨.or,[10,16]⟩,⟨.and,[17,12]⟩],18⟩
theorem wit_legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxHeartbeats 0 in
theorem wit_ok:∀ x:Fin 6 → Bool,wit.eval (List.ofFn x)=fO T_raw x:=wOK wit_legal (by decide +kernel)
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) 13:=⟨wit,wit_legal,by decide,wit_ok⟩
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) t):13 ≤ t:=by
  by_contra! hlt;exact tS2 (T:=T_raw) (Tp:=r_T) (V:=13) (p0:=4) (p1:=20) (p2:=52) (p3:=61) (by decide +kernel) (by decide +kernel) r_B (by change Lw true r_R r_T 11;exact r_L) h hlt
end PEqualNP.Outside.V_meta_127144__k13
theorem PEqualNP.Outside.V_meta_127144__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6192467149693399088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6192467149693399088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127144__k13.upper, PEqualNP.Outside.V_meta_127144__k13.lower⟩
