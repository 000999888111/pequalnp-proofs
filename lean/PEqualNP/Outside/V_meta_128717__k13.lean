import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128717__k13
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


def WD:=[[0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xcccccccccccccccc,0xaaaaaaaaaaaaaaaa,0xffff0000ffff0000,0xffffffff00000000,0xffff000000000000,4294901760,0xff00ff0000000000,0xff000000ff000000,4042322160,0xf0f0f0f000000000,0xcccccccc0000cccc,0xf0f0f000f0f0f0,0xff00ff00000000,0xcccccccc88888888],[0xcccc0000cccc,0xcccccccc00000000,0x8888888888888888,0x30303030f0f0f0f0,4278255360,0xffffffffffff0000,0xffff00000000,0xf000f0f0f0f0f0,0xff000000ff0000,0xa0a0a0a0a0a0a0a0,0xffaa0000ffaa0000,0x5555555500000000,0xffffffffaaaaaaaa,0x4444444444444444,0xaaaaaaaaffffaaaa,0xf0f00000f0f00000],[0xaaaa0000aaaa0000,0xffffffffff00ff00,0xc0c0c0c0c0c0c0c0,3435973836,0xcccc0000cccc0000,0xf000f000f000f0,0x5555000055550000,0xf0f00000f0f0,0x3030303030303030,0x5050505050505050,0xffff0000ff000000,0xaaaaaaaa0000aaaa,0xcccccc00cccccc,0xff00ff00ff0000,0x2222222222222222,0xcc00cc00cc00cc00],[0xff000000ffff0000,0xff00ff00ff000000,0xeeeeeeeeeeeeeeee,0xffffaaaaffffaaaa,0xf0f0f0f00000f0f0,0xaaaaaaaa00000000,0xaaaa0000aaaa,0xaa00aa00aa00aa00,0xaaaaffffaaaaaaaa,0xaa00aa00aa00aa,0xff003300ff003300,0xffffffff0000f0f0,0xf000f000f000f000,0xffaaffaaffaaffaa,0xff000000ff00,0xffffff00000000],[0xff00ffccff00ffcc,0xa0a0a0a0a0a0a0a,0xffffffff0000,2863311530,0xf0f0000ffff0000,0xffffffff0000cccc,0xffaaffaaaaaaaaaa,0x3333000033330000,0x44cccc0044cccc,0xfff0fff0ff00ff00,0xcc00cc00cc00cc,0xff00fff0ff00fff0,0xffff333300000000,0xaaaa0000aaaaaaaa,0xffffff00ffffff00,0x5500550055005500],[0xffaaff00ffaaff00,0xff0000ffff0000,0xffff0000aaaa0000,4042260480,0xffffffff0000aaaa,0xffffffffff000000,0xffffffffa0a0a0a0,0xcccccc0000cccc,0xffffff0000000000,0xffff000000ff0000,0xffa0ffa0ffa0ffa0,0x5555ffff0000aaaa,0xffffffff88888888,4294967040,0xffaaaaaaffaaaaaa,0xffffff00ff00ff00],[0x4444cccc4444cccc,0xff00ffff00ff00,0xaaaa0000ffff0000,0xff00ff00ffffff00,0xc0c0cccc0000cccc,0xffaaffaa00000000,0xffffffff00f000f0,0xf0f0f0f0f0f0,0xccccccccffffcccc,0xfcfcfcfcfcfcfcfc,0xffffffffffaa0000,0x5555ffff00000000,0xffccffccff00ff00,0xee00ee00ee00ee00,0xff000f00ff000f00,0xffffffffaaaa0000],[0x33330000ffff0000,0xfffff0f0ffff0000,0xff00ff00ffff0000,0xffffffff00ff0000,0x8888cccc8888cccc,0xb0b0b0b0b0b0b0b0,0x50f0f00050f0f0,0xffccff0000cccc,0xcccccccc00008888,0xff0f0000ff0f0000,0xcccccccc0000c0c0,0xcccccccccccc,0xff00ffff00000000,0xf0f0f0f000f000f0,0xffc0ffc0ffc0ffc0,0x7777000077770000],[0xffccccccff000000,0xffff0000aaaa,0xaaaaaa00aaaaaa,0xaa00aaaaaaaaaa,0xffffccccffff0000,0xcccccccc0c0ccccc,0xeecceecceecceecc,0x50f050f050f050f0,0x3f003f003f003f00,0xc0c0c0c0c0c0c0c,0xffaaffaaffaaaaaa,0xff55ff5500000000,0xffaa0000ffaa,0xffff0000fffff0f0,0xffff00000f0f0000,0xf0f0000000000000],[0xff00ff00fff0fff0,0xdcdcdcdcdcdcdcdc,0x5f005f005f005f00,0x3300330033003300,0x7070707070707070,0x3030f0f03030f0f0,0x5050f0f05050f0f0,0x4444cccc0000cccc,0xf000f00ff00ff00,0x55ffff00000000,0x5f5f5f5f00000000,0xfafafafaaaaaaaaa,0x55550000ffff0000,0xffff0f0f00000000,0xff00ff00ffccffcc,0x33003300ff003300],[0xff00ff00ff00,0xffffffff00aa00aa,16711680,0xff00ff000000ff00,0xe0e0e0e0e0e0e0e0,0xcf00cf00cf00cf00,0xd0d0d0d0d0d0d0d0,0xecececececececec,0xcccc8888cccc8888,0x30f030f030f030f0,0xc0c0f0f0c0c0f0f0,0xffccff00ffccff00,0x3300330077007700,0xffaaffaaff00ff00,0xffff555500000000,0xff0fff0f00000000],[0xff00ff00aa00aa,0xffff5555ffff0000,0xffffffffff003300,0xffccff00000000,0xf0f0f0f0f0f00000,0xffff0000ff00,0xffff0000ff00ff00,0xf0f0f0f000f0f0f0,0xf0f0f0f0a0a0a0a0,4278190080,0xaf00af00af00af00,0xeeee0000eeee0000,0x4c4c4c4c4c4c4c4c,0xffccccccff888888,0xffff8888ffff8888,0x7777777700000000],[0xffeeccccffeecccc,4294945450,0xffcc0000ff000000,0x33003300ff00ff00,0xc0cccc00c0cccc,0xfffffffff0f00000,0xaaaaaaaa0a0aaaaa,0xfff0f0f0ff000000,0xff00ff000f000f00,0xffff00ffffff0000,0xffffffffaa00aa00,0xffff0000ffffcccc,0xffff000033330000,0xf0f0f0f0f000f000,0x8a8a8a8a8a8a8a8a,0xa0f0a0f0a0f0a0f0],[0xaaaaeeeeaaaaeeee,0x8c8c8c8c8c8c8c8c,0x44cc44cc44cc44cc,0xfaf0faf0faf0faf0,0xf000f000f000f00,0x2a2a2a2a2a2a2a2a,0x3300ff003300ff00,0xff22ff22ff22ff22,0xcc88cc88cc88cc88,0xfcf0fcf0fcf0fcf0,0xffffff00aaaaaa,0xffaa0000ff000000,0x30303000f0f0f0,0xff00ffcc0000cccc,0xff88ff88ff88ff88,0xcccccccc80808080],[0x3030303070707070,0xff00ff00ffaaffaa,0xffff3333ff003300,0xff30ff30fff0fff0,0x30003000f000f0,0xf0ffff00000000,0xffff000000f00000,0xf000f00000000000,0xfff00000ff000000,0xf0f00000f0f0f0f0,0xaaaaaa0000aaaa,0xcccccccccccc0000,0xffaaaaaaffffaaaa,0xf0f0f00000f0f0,0xa0a0a0a0f0f0f0f0,3435921408],[0xf000f0f0f000f0f0,0xaaaaaaaafafaaaaa,0xff000000000000,0xff00ffffff00ff00,0xfafafafafafafafa,0xbabababababababa,0xee00ee00ee00ee,0xeeeeaaaaeeeeaaaa,0xeaeaeaeaeaeaeaea,0xf2f2f2f2f2f2f2f2,0xc4c4c4c4c4c4c4c4,0x8080808080808080,0xff44ff44ff44ff44,0xff330000ff330000,0x8a0a8a0a8a0a8a0a,0xff88ff8800000000],[0xfffaf0f0ffaa0000,0x50505000505050,0xffaaff0000000000,0x4444cccc00008888,0xffaaff00aaaa0000,0xffaaaaaaff000000,0xccfcfcfc00f0f0f0,0xff00ffffffff0000,0xffff000088880000,0xff888888ff888888,0xffff0000a0a00000,0xff550000ff550000,0xf0f0fafa0000aaaa,0xffccffccff88ff88,0x88888888cccccccc,0x5050f0f00000f0f0],[0xffffffff00f0f0f0,0xff0f0f0f00000000,0xcc00cc00ffffcc00,0xaaaaaaaa00008888,0xff00ff000000cc00,0x30003000f000f000,0xcf00cf000f000f00,0x30300000f0f00000,0xccccffffcccc,0xccffcccc00ff0000,0xffffffffff0f0000,0xaaaaaaaa0000a0a0,0xff00ff000000f000,0xfff0ff0000f0f0,0xfffff0f00000f0f0,0xf0f0fff00000ff00],[0xfaaafaaaaaaaaaaa,0xf0f000000000,15790320,0xaaaaaaaa0a0a0a0a,0xffffaaaaaaaaaaaa,0xf000f000f0f0f0,0xcccccccc00cccccc,0xffffa0a0ffffa0a0,0xffff0000ffffaaaa,4289396650,0xffffaaaa00000000,0xaaaaffff00000000,0xffff000055550000,0xff55ff55ff00ff00,0xffffffffcc00cc00,0x33ff33ff00000000],[0xff33ff3300000000,0xcccc000000000000,0xffffffff0000ff00,0xfffffffff000f000,4026593280,0xcc00cccccc00cccc,0xcccccccccc00cc00,0xcccccccc00cc00cc,0xff000000ff00ff00,0x3232323232323232,0x5454545454545454,0x1010101010101010,0x2020202020202020,0xbbaabbaabbaabbaa,0xaaa0aaa0aaa0aaa,0xfcccfcccfcccfccc],[0x3030707030307070,0x3300770033007700,0x7700770077007700,0xeeaaeeaaeeaaeeaa,0xcececececececece,0xfc00fc00fc00fc00,0xdd00dd00dd00dd00,0xcfcccfcccfcccfcc,0xa2a2a2a2a2a2a2a2,0xf00ff000f00ff00,0xcc44cc44cc44cc44,0x3f3f00003f3f0000,0x3030000030300000,0x8888aaaa8888aaaa,0xeca0eca0eca0eca0,0x22aa22aa22aa22aa],[0xffe0ffe0ffe0ffe0,0x1010f0f01010f0f0,0xffeeff00ffeeff00,0xbbbb0000bbbb0000,0xffcf0000ff0f0000,0x30ff0000f0ff0000,0xff303030fff0f0f0,0xc0cccc0000cccc,0xff00ff0000ff0000,0xff88ff8888888888,0xffa0ffa000000000,0x50f0f0f0f0f0f0,0x50005050505050,0x55550000ffffaaaa,0xff00ff000000aa00,0xff00ffaa0000aaaa],[0xffffccccffff8888,0x5555f5f50000f0f0,0xcfcf00000f0f0000,0xc0c0c000c0c0c0,0xc000c0c0c0c0c0,0xccccff00ffcc,0xccff000000ff0000,52982716625136,0xffff3030fffff0f0,0xff00fff00000f0f0,0x5555000055555050,0xff00ff000000f0,0xffa0ffa0ff00ff00,0xcccccccc8c8c8c8c,0xffaaffaaafaaafaa,0xaafafafaaafafafa],[0xcc0c0c0ccc0c0c0c,0xffffff00ff0000,0xff00ffffff000000,0xffccffccff00ffcc,0xffccccccffffcccc,0xffaaff00ff00ff00,0xffaaaaaaaaaaaaaa,0xffaaffaaffaa0000,0xaaaaaaaa00aaaaaa,0xaaaaaaaaaa00aaaa,0x30303030f0f03030,0x5f5f00005f5f0000,0xffff0000aa000000,0xfaf0faf0aa00aa00,0xf0a00000f0a00000,0xffaa000000000000],[4289331200,0xffffffff0000ffaa,0xffff005500000000,0x550000ffff0000,0xffff000000aa0000,0xf0faf0fa00aa00aa,0xaaffaaff00000000,0xfafaf0f0aaaa0000,0xff00aa00ff00aa,0xf0f05050f0f05050,0xff00ffaaff00ffaa,0xa0a0f0f0a0a0f0f0,0x50505050f0f0f0f0,0xffffaaaaffff0000,0x3333000077770000,0xf0f05050f0f0],[0xf0f0f0f050505050,0xffffffff00cc00cc,0x3030f0f0f0f0f0f0,0xffffffffcccc0000,0x3333ffff00000000,0xff00ffcc00000000,4278255564,0xcccc00000000,52428,0xff000000ffcc0000,0xff00ff0033003300,0xaaaaaaaafafafafa,0xf00000f0f00000,0xff00fff000000000,4278255600,0xa0a0a0a000000000],[0x5050505000000000,0xf000f000f0f0f0f0,0xf000f000000000,0xf0f0f000000000,0xf0f0f00ffffff00,0xf0fff0f000ff0000,1347440720,61680,0xff000000fff00000,15728880,0xf0f000f0f0f000f0,0xffff00ff00000000,0xffaaffffaaaaaaaa,0xcc00cccccccccc,0xff0f00000f0f0000,0xffffff00ffff0000],[0xcccc0000cccccccc,0xf0f000f0f0f0,0xffff0000ffffff00,0xcc00cc00cccccccc,0xaaaa000000000000,0xff00000000000000,2863267840,0xcccccccc8888cccc,1431633920,0xcccccccccc00cccc,0x7050705070507050,0x3222322232223222,0xddccddccddccddcc,0xff30ff30ff30ff30,0x88aa88aa88aa88aa,0xc0f0c0f0c0f0c0f0],[0xfaaafaaafaaafaaa,0x6666666666666666,0x2222eeee2222eeee,0xececa0a0ececa0a0,0xeeccaa00eeccaa00,0x7575303075753030,0x7755330077553300,0xaa00ee00aa00ee00,0xeeee0000eeee,0x4040404040404040,0x4444000044440000,75058848482372,0xcfcf0000cfcf0000,0xf500f500f500f500,0xf3f0f3f0f3f0f3f0,0xb3b3a0a0b3b3a0a0],[0xfcfc0000fcfc0000,0xc0ccccc0c0ccccc,0xc0c0ccccc0c0cccc,0xf0f00000f0f0000,0xf4f4f4f4f4f4f4f4,0xc8c8c8c8c8c8c8c8,0xa8a8a8a8a8a8a8a8,0x8080f0f08080f0f0,0xb0b00000b0b00000,0x30b030b030b030b0,0xffc0fff0ffc0fff0,0x3322332233223322,0xcceecceecceeccee,0xaa88aa88aa88aa88,0xaa22aa22aa22aa22,0xbbbbaaaabbbbaaaa],[0xffccffccffccffcc,0x80cc80cc80cc80cc,0xa0eca0eca0eca0ec,0xc8c0c8c0c8c0c8c0,0xf8f8f8f8f8f8f8f8,0x808080808080808,0xccc0ccc0ccc0ccc,0xa0aaa0aaa0aaa0aa,0xc0ccc0ccc0ccc0cc,0x7f7f00007f7f0000,0x7070f0f07070f0f0,0x8888000088880000,0xdddd0000dddd0000,0x2222aaaa2222aaaa,0x88ddffff88888888,0xffccccccff808080],[0xbaba3030fafa7070,0xbbaa3300ffaa7700,0xffccccccff008888,0xbbaabbaa77007700,0xffcfccccff8f8888,0xff303330fff03330,0xffccffff00ffcc,0xf0ff0f0ffff0000,0x55505500505050,0xffaaffaaaaffaaaa,0x40cccc4040cccc,0xcccccccc00cccc,0xffffff00888888,0x88ffffff88888888,0xffffff00a0a0a0,0xffaaffaa0000f0a0],[0xffaafffa0000f0f0,5304560,0xfffffffff0a00000,0xffffffff0050f0f0,0xf0f0f0f0f0a00000,0xff00ff00aa0000,0xf0f0f0f00050f0f0,0xf0a0f0affaa0f0a,0xaa00aaffffaaaa,0xffffff00aa0000,0x1111333300002222,0x5050f0f00000a0a0,0x5500ff000000aa00,0xfcfcfcfcf0f0f8f8,0xffffff0000aaaa,0xff88ffcc8888cccc],[0x8888ccccff88ffcc,0xcfcf00008f8f0000,0xffcc0000ff880000,0xccff000088ff0000,0xccfcccfc88f888f8,0xccffcccc88ff8888,0x3333333377007700,0xf0ffff00a0aaaa,0xffff0000ffaaff00,0xffaaff00ffff0000,0xcccc0000ff00ff00,0xff00ff00cccc0000,0xf00030f0f0f0f0,0xffff3333ff00ff00,0xff00ff0000cccc,0x55445500004444],[0xcfff00000fff0000,0xff300000fff00000,0x20aa20aaa0aaa0aa,0x8a8aaaaa0a0aaaaa,0xaaaa2020aaaaa0a0,0xff00ff30ff00fff0,0xff00cf00ff000f00,0x30f0f000f0f0f0,0xffcc0000ff00ff00,13421772,0xff00ff00ffcc0000,0xfcccfcccf000fccc,0xccfcccfc00f0ccfc,0xff00ff00f0f00000,0xffaafffaaaaaaaaa,0x55505500005050],[0xaaaaa0a00000a0a0,0x4040cccc0000cccc,0xff0ff000ffff0000,0xfff00f00ff00ff00,0xfff00000ff00ff00,0xfffff0f0ff000000,0xff0fff00ffff0000,0xffff0000ff0ff000,0xff00ff00fff00f00,0xcccccc000ccccc,0xff00ff00fff00000,0xffff0000ff0fff00,0xaaaaaaffffaaaa,0xffffffff00a0a0a0,0xff5f5f5f00000000,0xaafafafa00000000],[0xcc8c8c8ccc8c8c8c,0x55f5f5f500000000,0x33f3f3f300000000,0xcc0c0c0ccccccccc,0xaaaaaaaa00a0a0a0,0x5555555500505050,0xcccccccc00c0c0c0,0xcccccccccc0c0c0c,0xfff0ff00f0f0f0,0xffccccccff00cccc,0xccffcccc00ffcccc,0xaafa0000fafa0000,0xcc8ccc8c8c8c8c8c,0xffaf0000afaf0000,0x55f50000f5f50000,0x33f30000f3f30000],[0xcc0ccccc0c0ccccc,0xaaaa00a0aaaaa0a0,0x5555005055555050,0xc0ccccc0c0cccc,0xcc00cc0000cc00cc,0xffff00ffffffff00,0xff00000000ff0000,0xffaaffaaffffaaaa,0xaa00aa0000aaaa,0x33333333ff003300,0xccccccccff00ffcc,0xffff00ff00ff00,0xaaaaaaaaf0f0aaaa,0xccccccccff00cccc,0xcccccccc00ffcccc,0xbbaabbaaffaabbaa],[0x8a8a8a8a0a0a8a8a,0x88aa88aa00aa88aa,0xccc0ccc0cc00ccc0,0xafaaafaaffaaafaa,0xff00ff0000ffff00,0xff880000ff880000,4287168392,0xffff888800000000,4294936712,0x7777000000000000,2004287488,0xff00ff0088008800,0x88880000ffff0000,0x88888888ff88ff88,0xffff888888888888,0x88888888ffff8888],[0xff44ff4400000000,4282711876,0xffff444400000000,4294919236,0xffffffffbbbb0000,0x4444ffff00000000,0xffa00000ffa00000,4288741280,0xffffa0a000000000,4294942880,0x5f5f000000000000,1600061440,0xa0a00000ffff0000,0xffa0a0a0ffa0a0a0,0xffa0ffa0a0a0a0a0,0xa0a0a0a0ffa0ffa0],[0xffffa0a0a0a0a0a0,0xa0a0a0a0ffffa0a0,0xff50ff5000000000,4283498320,0xffff505000000000,4294922320,0x4040cccc4040cccc,0xffffffffafaf0000,0x5050ffff00000000,0x50f050f000000000,1357926640,0xffffaa0000000000,4294945280,0x55ff000000000000,1442775040,0xcccccccc88008800],[0xf0f0f0f0a000a000,0xa000a000f0f0f0f0,0xaa000000ffff0000,0xeecceeccaa00aa00,0xaa00aa00eecceecc,0xaa00aa00faf0faf0,0xffffaa00aa00aa00,0xaa00aa00ffffaa00,0xf0a0f0a000000000,4037079200,0xffaa0f0affaa0f0a,0xf0a0f0affaaffaa,0xffaaffaa0f0a0f0a,0x500050f0f0f0f0,0xffffffaaffff0000,0xf0f0f0f000500050],[0xffff000000550000,0xffaaffaaffaa,0xffaaffaa0000ffaa,0xffaa0000ffaaffaa,0xf050f05000000000,4031836240,0xffff00aa00000000,4294901930,0xff55000000000000,4283760640,0xcccccccc00880088,0xf0f0f0f000a000a0,0xa000a0f0f0f0f0,0xaa0000ffff0000,0xcceeccee00aa00aa,0xaa00aacceeccee],[0xaa00aaf0faf0fa,0xffff00aa00aa00aa,0xaa00aaffff00aa,0x5f0f00005f0f0000,0xffffffffa0f0a0f0,0x5f0f5f0f00000000,0xffff550000000000,4294923520,0xffffffffaaff0000,0x5500ffff00000000,0xffff000055000000,0x55000000ffff0000,0x5050f0f000000000,1347481840,4289396480,0xcccccccc88880000],[0xf0f0f0f0a0a00000,0xff00ff00aa000000,0xa0a00000f0f0f0f0,0xeeeeccccaaaa0000,0xaaaa0000eeeecccc,0xaaaa0000fafaf0f0,0xaaaa0000ffaaff00,0xff0faa0aff0faa0a,0xf0f0a0a000000000,4042301600,0xf0f0a0affffaaaa,0xffffaaaa0f0f0a0a,0xffffffff00ff00aa,0xff00ff5500000000,0xff00aaffffaaaa,0xffffaaaaff00aa00],[0xffffaaaa00ff00aa,0xff00aa00ffffaaaa,0xaaaaffffaaaa,88308569927920,0xf0f0f0f000005050,0xf0f0505000000000,4042281040,0xff00ffaa00000000,4278255530,0x3333333300002222,0xf0f0f0f00000a0a0,0xa0a0f0f0f0f0,0xcccceeee0000aaaa,0xaaaacccceeee,0xaaaaf0f0fafa,0xaaaaff00ffaa],[0xffffffff8888cccc,0x7777333300000000,0xffffffffa0a0f0f0,0x5f5f0f0f00000000,0xff55ff0000000000,4283825920,0xff0fff0faa0aaa0a,0xf0f00000a0a00000,0xffff0f0faaaa0a0a,0xf0f00005f5f0000,0xffffff00aaaaaa00,0xffff00ffaaaa00aa,0xff00ffffaa00aaaa,0xff000000ff550000,0xff000000ffaa0000,0xff000000ffaaaaaa],[0x7777000033330000,0xa0a00000f0f00000,0x5f5f00000f0f0000,0xff550000ff000000,0xeeeeccccffffcccc,0x55f555f500f000f0,0xff555555ff000000,0xaaaaaa00ffffff00,0x5555ff550000ff00,0x55ff555500ff0000,0xffffcc0000000000,4294953984,0xffffffff33ff0000,0xcc00ffff00000000,0xffff0000cc000000,0xcc000000ffff0000],[0xffffcc00cc00cc00,0xffff00cc00000000,4294901964,0xffffffffff330000,0xccffff00000000,0xffff000000cc0000,0xcc0000ffff0000,0xffccff0000000000,4291624704,0x5555555500004444,0xff00ff000000cc,0xffffff33ff00ff00,0xcc00ff00ff00,0xffffcccc0000cccc,0x20202020a0a0a0a0,0x8a8a8a8a0a0a0a0a],[0x33333300ffffff00,0xccccffcc0000ff00,0xaa00aa88aa88aa,0xff0000ccff0000,0xaaaa0000aaaa8888,0xff000000ffcccccc,0xffffff0033333300,0xff00ccccffcc,0xff0000ccffcccc,0xfffff00000000000,4294963200,0xffffffff0fff0000,0xf000ffff00000000,0xffff0000f0000000,0xf0000000ffff0000,0xfffff000f000f000],[0xffff00f000000000,4294902000,0xff0f000000000000,4279173120,0xffff000000f0,0xf00000ffff0000,0xffff00f000f000f0,0xff0fff0fff0f0000,0xf000f0ffff00f0,0xf0ffff00f000f0,0xfaaaaaaafaaaaaaa,0xccccccc0ccccccc,0xfff0ff0000000000,4293984000,0xff00ff00f00000,0xf0f00000f0000000],[0xf0f0000000f00000,0xf0000000f0f00000,0x5555555500005050,0xffff0f0fff000f00,0xf0f0ff00fff0,0x5f005f00ff00ff00,0xfafa0000aaaa0000,0xafaf0000ffff0000,0xaaa0aaaaaaaaaaa,0xfff0000ffff0000,0xff0f0000ffff0000,0xf0ff000000ff0000,0xaaaafafaaaaaaaaa,0xaaaa0a0aaaaaaaaa,0xff00fff0ff00ff00,0xff000f00ff00ff00],[0xf0f0f00000000000,0xf0f000f000000000,0xf000f0f000000000,0xffff0000afaf0000,0xffff00000fff0000,0xffff0000ff0f0000,0xaa00aaa0aaa0aa,0xff0000f0ff0000,0xaaaa0000aaaaa0a0,0xff00ff00ff00fff0,0xff00ff00ff000f00,0xff000000fff0f0f0,4042321920,0xffffff000f0f0f00,0xff00f0f0fff0,4042260720],[0xff0000f0fff0f0,4026593520,0xa0a0a000a0a0a0,0xaa0a0a0aaa0a0a0a,0xcccccccccc000000,0xf0f0f0f0f0000000,0xf0000000f0f0f0f0,0xffff0000ffff00,0xffff00ffff000000,0xff00ffffff00,0xffffff000000ff00,0xf0f0f0f0f0,0xcccccccc000000cc,0xf0f0f0f0000000f0,0xcccccccc0000cc00,0xf0f0f0f00000f000],[0xf000f0f0f0f0,0xf0f0f0f000f00000,0xaa0000aaaaaaaa,0xf00000f0f0f0f0,0xffffff0000ff0000,0xa000a0a0a0a0a0,0xaafaaafafafafafa,0xaa0aaa0a0a0a0a0a,0xcc0ccc0c0c0c0c0c,0xffff00f0fffff0f0,0xf00000f0f0,0xf000f0f00000f0f0,0xff00ffffff0000,0xffffff00ff00,0xcccc00cccccc,0xf0f0000ff0f0000],[0xf0f0f000f0f0,0x4444cccccccccccc,0x5050f0f0f0f0f0f0,0x5500ff00ff00ff00,0xaaaaaaaaaaaaaa,0xcccccccccccccc,0xf0f0f0f0f0f0f0,0xcccccc00cc00cc00,0xf0f0f000f000f000,0xcccccccc4444cccc,0xaaaaaaaaeeeeaaaa,0xaaaaaaaa2222aaaa,0xeeeeeeeeaaaaeeee,0x4444444400004444,0xcc00cc000000cc00,0xfafafafaaaaafafa],[0xfff0fff0ff00fff0,0xf000f00ff000f00,0xaaaaaaaaffaaaaaa,0xcc00cc00cccccc00,0xaaaaaaaaaaffaaaa,0xffff4444ffff4444,0xffffffff44444444,0xbbbbbbbb00000000,0xff50ff50ff50ff50,0xffff5050ffff5050,0xafaf0000afaf0000,0xffffffff50505050,0xafafafaf00000000,0xffffaa00ffffaa00,0x55ff000055ff0000,0x55ff55ff00000000],[0xf0a0f0a0f0a0f0a0,0xf050f050f050f050,0xffff00aaffff00aa,0x88cc88cc88cc88cc,0xffff5500ffff5500,0xaaff0000aaff0000,0xffffffff55005500,0xf0f0a0a0f0f0a0a0,0xcccc4444cccc4444,0xff55ff00ff55ff00,0xffffffff55550000,0x44444444cccccccc,0xcccccccc44444444,0xffffcc00ffffcc00,0x33ff000033ff0000,0xffff00ccffff00cc],[0xfffff000fffff000,0xfff00000fff0000,0xfff0fff00000000,0xffff00f0ffff00f0,0xf0000000f0000000,0xfff0ff00fff0ff00,0xf0000000f00000,0xf0fffff00000000,0xa0a0a0aaaaaaaaa,2694881440,0xcccccc00cccccc00,0xf0f0f000f0f0f000,0xffffffffffffff00,0xff00000000,0xcccc00cccccc00cc,0xaaaaaaaaaaaa],[0x5555000000000000]]
def WP:=[[19,18,16,17,20,0,21,6,7,5,4,3,2,23,22,26],[25,24,28,8,27,29,30,32,31,34,36,35,33,38,39,40],[37,41,43,45,42,48,50,46,51,47,52,55,49,56,54,53],[57,44,58,60,61,59,62,63,65,64,68,70,71,69,66,73],[72,67,78,79,74,81,82,83,76,84,87,88,77,90,97,98],[93,99,95,103,105,92,86,104,109,80,94,96,112,114,89,113],[117,91,110,111,119,115,106,107,75,123,101,125,128,120,121,132],[134,126,135,116,122,136,85,124,138,139,141,133,143,118,145,146],[147,129,140,151,152,153,154,100,155,137,148,149,130,156,159,161],[162,163,164,142,165,166,102,167,168,169,170,172,175,176,157,158],[178,179,180,182,150,184,185,188,189,144,171,173,192,194,195,196],[197,198,200,201,181,183,204,186,187,207,208,209,191,210,211,174],[212,214,216,199,131,160,221,222,202,224,203,225,226,227,228,229],[230,232,233,234,205,235,236,237,239,240,127,190,244,245,246,213],[247,248,249,250,251,217,252,253,218,254,255,219,220,256,257,258],[260,261,262,223,263,264,265,266,231,267,268,269,270,271,272,273],[274,275,276,277,279,238,206,108,280,281,282]]
def s0T:=0xaeecaeecaeecaeec
def s0R:=[0,1,2,3]
def s0E:=[(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s0B:bOK s0T s0R s0E=true:=by decide +kernel
def s0Z:List SD:=[]
def s0C:List (Nat×List (Nat×Nat×Nat)):=[]
def s0t:Tb:=(s0C.map (mC true s0Z),[],[[]],[2,3,5,6,7,9,10,11,13,15],[0,1,4,8,12,14])
def s0C1:=t16 s0t.cuts
def s0K1:=t16 (s0t.kws.map mK)
def s0P:List (List Nat):=[]
def s0d4:=mD WD WP 5 5 [4661]
set_option maxHeartbeats 0 in
theorem s0L:Lw true s0R s0T 5:=by
  have z:∀ s∈s0Z,SP true s0R s0T s:=zN
  have tp:TP true s0R s0T s0t:=mTP2 z
  have c:=mDC2 s0B tp 0 63 10 6 64 0x41041041041041 0xfffffffffffffff [4,8,32,64,128,512,1024,2048,8192,32768] [1,2,16,256,4096,16384] s0C1 s0K1
  have l4:=lSF2 s0d4 0 [] (dH s0P 0 0 []) c (LN0 true s0T 3)
  exact lSr2 s0B l4

def s1T:=0x2c2c2c2c2c2c2c2c
def s1R:=[0,1,2]
def s1E:=[(0,4,5),(1,0,2),(2,1,5)]
theorem s1B:bOK s1T s1R s1E=true:=by decide +kernel
def s1Z:List SD:=[]
def s1C:List (Nat×List (Nat×Nat×Nat)):=[]
def s1t:Tb:=(s1C.map (mC true s1Z),[],[[]],[2,3,5],[0,1,4,6,7])
def s1C1:=t16 s1t.cuts
def s1K1:=t16 (s1t.kws.map mK)
def s1P:=[[0,1,2,3]]
def s1d1:=mD WD WP 6 10 [134878286885]
def s1x1:=t16 s1d1
def s1d2:=mD WD WP 11 19 [0x1f0325db1b0c6b1d5b1]
def s1x2:=t16 s1d2
def s1d3:=mD WD WP 4 4 [293]
set_option maxHeartbeats 0 in
theorem s1L:Lw true s1R s1T 4:=by
  have z:∀ s∈s1Z,SP true s1R s1T s:=zN
  have tp:TP true s1R s1T s1t:=mTP2 z
  have c:=mDC2 s1B tp 0 31 3 5 32 1057 32767 [4,8,32] [1,2,16,64,128] s1C1 s1K1
  have l1:=lSF2 s1d1 0 [] (dH s1P 0 0 []) c (LN0 true s1T 0)
  have n1:2=s1d1.length:=by decide +kernel
  have l2:=lSF2 s1d2 2 s1x1 (dH s1P 2 2 [1]) c l1 n1
  have n2:4=s1d2.length:=by decide +kernel
  have l3:=lSF2 s1d3 4 s1x2 (dH s1P 4 4 [291]) c l2 n2
  exact lSr2 s1B l3

def s2T:=0x9898989898989898
def s2R:=[0,1,2]
def s2E:=[(0,2,3),(1,1,3),(2,0,4)]
theorem s2B:bOK s2T s2R s2E=true:=by decide +kernel
def s2Z:List SD:=[]
def s2C:List (Nat×List (Nat×Nat×Nat)):=[]
def s2t:Tb:=(s2C.map (mC true s2Z),[],[[]],[3,4,7],[0,1,2,5,6])
def s2C1:=t16 s2t.cuts
def s2K1:=t16 (s2t.kws.map mK)
def s2P:=[[0,1,2,3]]
def s2d1:=mD WD WP 6 14 [0xfd14905fd14a15]
def s2x1:=t16 s2d1
def s2d2:=mD WD WP 16 22 [0x1fb55d501501f335d2015]
def s2x2:=t16 s2d2
def s2d3:=mD WD WP 4 4 [293]
set_option maxHeartbeats 0 in
theorem s2L:Lw true s2R s2T 4:=by
  have z:∀ s∈s2Z,SP true s2R s2T s:=zN
  have tp:TP true s2R s2T s2t:=mTP2 z
  have c:=mDC2 s2B tp 0 31 3 5 32 1057 32767 [8,16,128] [1,2,4,32,64] s2C1 s2K1
  have l1:=lSF2 s2d1 0 [] (dH s2P 0 0 []) c (LN0 true s2T 0)
  have n1:2=s2d1.length:=by decide +kernel
  have l2:=lSF2 s2d2 2 s2x1 (dH s2P 2 2 [1]) c l1 n1
  have n2:4=s2d2.length:=by decide +kernel
  have l3:=lSF2 s2d3 4 s2x2 (dH s2P 4 4 [291]) c l2 n2
  exact lSr2 s2B l3

def s3T:=0xa8eca8eca8eca8ec
def s3R:=[0,1,2,3]
def s3E:=[(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem s3B:bOK s3T s3R s3E=true:=by decide +kernel
def s3Z:List SD:=[]
def s3C:List (Nat×List (Nat×Nat×Nat)):=[]
def s3t:Tb:=(s3C.map (mC true s3Z),[],[[]],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
def s3C1:=t16 s3t.cuts
def s3K1:=t16 (s3t.kws.map mK)
def s3P:List (List Nat):=[]
def s3d3:=mD WD WP 5 5 [4661]
set_option maxHeartbeats 0 in
theorem s3L:Lw true s3R s3T 4:=by
  have z:∀ s∈s3Z,SP true s3R s3T s:=zN
  have tp:TP true s3R s3T s3t:=mTP2 z
  have c:=mDC2 s3B tp 0 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [4,8,32,64,128,2048,8192,32768] [1,2,16,256,512,1024,4096,16384] s3C1 s3K1
  have l3:=lSF2 s3d3 0 [] (dH s3P 0 0 []) c (LN0 true s3T 2)
  exact lSr2 s3B l3

def s4T:=0xacacacacacacacac
def s4R:=[0,1,2]
def s4E:=[(0,4,5),(1,0,2),(2,1,5)]
theorem s4B:bOK s4T s4R s4E=true:=by decide +kernel
def s4Z:List SD:=[]
def s4C:List (Nat×List (Nat×Nat×Nat)):=[]
def s4t:Tb:=(s4C.map (mC true s4Z),[],[[]],[2,3,5,7],[0,1,4,6])
def s4C1:=t16 s4t.cuts
def s4K1:=t16 (s4t.kws.map mK)
def s4P:List (List Nat):=[]
def s4d2:=mD WD WP 4 4 [293]
set_option maxHeartbeats 0 in
theorem s4L:Lw true s4R s4T 3:=by
  have z:∀ s∈s4Z,SP true s4R s4T s:=zN
  have tp:TP true s4R s4T s4t:=mTP2 z
  have c:=mDC2 s4B tp 0 15 4 4 16 4369 65535 [4,8,32,128] [1,2,16,64] s4C1 s4K1
  have l2:=lSF2 s4d2 0 [] (dH s4P 0 0 []) c (LN0 true s4T 1)
  exact lSr2 s4B l2

def s5T:=0x2e2e2e2e2e2e2e2e
def s5R:=[0,1,2]
def s5E:=[(0,0,1),(1,0,2),(2,2,6)]
theorem s5B:bOK s5T s5R s5E=true:=by decide +kernel
def s5Z:List SD:=[]
def s5C:List (Nat×List (Nat×Nat×Nat)):=[]
def s5t:Tb:=(s5C.map (mC true s5Z),[],[[]],[1,2,3,5],[0,4,6,7])
def s5C1:=t16 s5t.cuts
def s5K1:=t16 (s5t.kws.map mK)
def s5P:List (List Nat):=[]
def s5d2:=mD WD WP 4 4 [293]
set_option maxHeartbeats 0 in
theorem s5L:Lw true s5R s5T 3:=by
  have z:∀ s∈s5Z,SP true s5R s5T s:=zN
  have tp:TP true s5R s5T s5t:=mTP2 z
  have c:=mDC2 s5B tp 0 15 4 4 16 4369 65535 [2,4,8,32] [1,16,64,128] s5C1 s5K1
  have l2:=lSF2 s5d2 0 [] (dH s5P 0 0 []) c (LN0 true s5T 1)
  exact lSr2 s5B l2

def s6T:=0x9a9a9a9a9a9a9a9a
def s6R:=[0,1,2]
def s6E:=[(0,0,1),(1,4,6),(2,0,4)]
theorem s6B:bOK s6T s6R s6E=true:=by decide +kernel
def s6Z:List SD:=[]
def s6C:List (Nat×List (Nat×Nat×Nat)):=[]
def s6t:Tb:=(s6C.map (mC true s6Z),[],[[]],[1,3,4,7],[0,2,5,6])
def s6C1:=t16 s6t.cuts
def s6K1:=t16 (s6t.kws.map mK)
def s6P:=[[0,1,2,3,4]]
def s6d1:=mD WD WP 3 4 [53765]
def s6x1:=t16 s6d1
def s6d2:=mD WD WP 19 25 [0xcb2501f335d2015d2025d205]
def s6x2:=t16 s6d2
def s6d3:=mD WD WP 4 4 [293]
set_option maxHeartbeats 0 in
theorem s6L:Lw true s6R s6T 4:=by
  have z:∀ s∈s6Z,SP true s6R s6T s:=zN
  have tp:TP true s6R s6T s6t:=mTP2 z
  have c:=mDC2 s6B tp 0 15 4 4 16 4369 65535 [2,8,16,128] [1,4,32,64] s6C1 s6K1
  have l1:=lSF2 s6d1 0 [] (dH s6P 0 0 []) c (LN0 true s6T 0)
  have n1:1=s6d1.length:=by decide +kernel
  have l2:=lSF2 s6d2 1 s6x1 (dH s6P 2 2 [0]) c l1 n1
  have n2:5=s6d2.length:=by decide +kernel
  have l3:=lSF2 s6d3 5 s6x2 (dH s6P 5 5 [4660]) c l2 n2
  exact lSr2 s6B l3

def s7T:=0x9ad89ad89ad89ad8
def s7R:=[0,1,2,3]
def s7E:=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s7B:bOK s7T s7R s7E=true:=by decide +kernel
def s7Z:=[(13107,4,[3,2,0],false),(65280,4,[0,1,2],false),(255,3,[1,2,0],false),(61680,4,[3,0,1],true)]
def s7C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(0,[(0,2,0)]),(3,[]),(3,[(3,1,0)]),(0,[(3,1,0)]),(3,[(0,2,0)]),(1,[(3,1,2)])]
def s7t:Tb:=(s7C.map (mC true s7Z),[],[[]],[3,4,6,7,9,11,12,15],[0,1,2,5,8,10,13,14])
def s7C1:=t16 s7t.cuts
def s7K1:=t16 (s7t.kws.map mK)
def s7P:=[[1,0,2,4,9,11,12,15,10,13,14,20,16,17,18,25],[26,8,3,5,6,7,19,21,22,23,24,27,28,29,30,31],[32,33,34,35,36,37,38,39,40,41]]
def s7d3:=mD WD WP 39 65 [0xdb0f3025dbfb6235db0f7925d5f55015d5f8c135d501f795fd1ca0135fd1cb02a]
def s7x3:=t16 s7d3
def s7d4:=mD WD WP 148 122 [0xdb0f0323501f67afd14b01a01f30f032501f309fb701f03afd14c0123501f68adbd20adbf56b001f7aad5c6019c6012f2b5f55c60125f55b001f54235d2d5019,0xd501f0d901f6929f4801a01fd1ccafb801a0fb6b0f8c0b0d2012fd1cd5d201f7925b10fd14d1235fd1ce0b00fd1cfb0012fd1d09fd14e0129012fd14f9]
def s7x4:=t16 s7d4
def s7d5:=mD WD WP 26 46 [0x1f03235db01ac6b1d5b1f01b1f17b1d2b1f56b101f0da]
def s7x5:=t16 s7d5
def s7d6:=mD WD WP 5 5 [4661]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7L:Lw true s7R s7T 7:=by
  have z:∀ s∈s7Z,SP true s7R s7T s:=zS 0 s7B s1B s1L (zS 8 s7B s6B s6L (zS 0 s7B s4B s4L (zS 4 s7B s1B s1L (zN))))
  have tp:TP true s7R s7T s7t:=mTP2 z
  have c:=mDC2 s7B tp 9 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [8,16,64,128,512,2048,4096,32768] [1,2,4,32,256,1024,8192,16384] s7C1 s7K1
  have l3:=lSF2 s7d3 0 [] (dH s7P 0 0 []) c (LN0 true s7T 2)
  have n3:8=s7d3.length:=by decide +kernel
  have l4:=lSF2 s7d4 8 s7x3 (dH s7P 48 54 [0x140240b74202385016206b8619a022831920b95baa2e103711b120]) c l3 n3
  have n4:33=s7d4.length:=by decide +kernel
  have l5:=lSF2 s7d5 33 s7x4 (dH s7P 175 94 [0x1141e1483356290a0021141733b12002141e0b21b3331bb71b032bc0e0bd2be3e0b0331bf51b032002b03e1b4b53001c021232c120e122020e01c221232c3202,0xe12027c45c531e02c60e0c72c81b23b41311b613b62c92ca01232cb1e0b3021011202cccd23b5201ce12020020e12]) c l4 n4
  have n5:9=s7d5.length:=by decide +kernel
  have l6:=lSF2 s7d6 9 s7x5 (dH s7P 24 26 [0x14815336900a1317101b1b2003]) c l5 n5
  exact lSr2 s7B l6

def s8T:=0x98b8dcf898b8dcf8
def s8R:=[0,1,2,3,4]
def s8E:=[(0,2,3),(1,1,3),(2,0,4),(3,2,10),(4,6,22)]
theorem s8B:bOK s8T s8R s8E=true:=by decide +kernel
def s8Z:=[(4042260480,4,[3,1,0],true),(4278190080,4,[0,1,2],false),(16711680,3,[0,2,1],false),(1426085120,3,[2,1,4],false),(65535,5,[1,2,0,3],false),(2863289685,5,[1,2,0,3],false),(4042264335,7,[1,0,2,3],false),(4026593280,4,[4,0,1],true)]
def s8C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[(3,1,2),(3,4,3)]),(1,[(3,1,2)]),(6,[(0,0,2),(3,4,3)]),(6,[(2,0,1)]),(6,[(1,0,1)]),(7,[]),(6,[(3,1,2)]),(7,[(3,1,0)]),(6,[(0,0,2)]),(7,[(0,2,0)])]
def s8t:Tb:=(s8C.map (mC true s8Z),[],[[]],[3,4,5,6,7,10,11,12,14,15,19,20,21,23,27,28,31],[0,1,2,8,9,13,16,17,18,22,24,25,26,29,30])
def s8C1:=t16 s8t.cuts
def s8K1:=t16 (s8t.kws.map mK)
def s8P:=[[0,1,2,3,4,23,16,24,29,11,19,20,21,22,25,26],[27,17,18,28,30,31,32,33,34,35,36,37,38,39,43,47],[48,49,50,53,72,40,41,42,7,44,45,46,52,55,5,51],[54,56,9,10,12,58,59,63,64,67,68,69,70,14,77,80],[82,6,8,57,60,61,62,65,66,13,71,73,74,75,76,78],[79,81,83,15,84]]
def s8d3:=mD WD WP 5 13 [0xfd150fd151015]
def s8x3:=t16 s8d3
def s8d4:=mD WD WP 210 97 [0xf570cf135bcf570afd1520cf125fd1d112345be1f3029bef8d1abe1fb9235bef8e1ac81f302450f6af03235f340b0d301f3025fd1d2012350cf1f302501f30f8,0xf9fb701ac81fb9235c8f340ac8f8e1ac80f6aac8f542345c8f8d129c8f4813901fd1d32350cff54af900cfa0f8dcf125f480cf13501fd1d429fd1500f6a19fd1,0x510f6a125f340cb235d2f340ad31fbaaf49d30125fd1d501235d31fd153af6bd3019fd1d60129f6b0cf19fd1d70f8e125]
def s8x4:=t16 s8d4
def s8d5_0:=mD WD WP 325 112 [0xf57012345f57019fd1520129be1f03239d5be1abe0cf1235bcbe0ac81f03234501f0323f065d301f032350cfb0bc0b001f672345fd14b01a01f30f032701f309,0xfb701f03a01f8ff03235fd1d801a01f682345dbc81adb0cf1235bcdb0afd1d90123450f40b0fd1dac801235fd1dbb1c8c612345c8d5b0c8f01b0c8f17b0c8012,0x3f065c8d301235c80cfabcc80a01f7a2345f7b01ac60cf123501f542345f9001ad50f8d127b1d2d50139d50cf123501f692345f9101af48019f010cf1235f17b,0x10f6aaf340b0d30cbb0d2d30ad30dcaf56d30a01fba2345d20cb19f490cb127f490a0fb61239d201fd1dc235d20cf1901fd1532345f6b019]
def s8d5_1:=mD WD WP 29 42 [0xdccf12350fd14d12345f560cf123501fb990f8e1a]
def s8d5:=(s8d5_0++s8d5_1)
def s8x5:=t16 s8d5
def s8d6:=mD WD WP 62 92 [0xbe01234501f03adb01ac8b1c6b1d5b1f01b1f17b10123f065d3012350cb12345d20b00dcb0f560b00cf1235bc0b0]
def s8x6:=t16 s8d6
def s8d7:=mD WD WP 6 6 [74565]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8L:Lw true s8R s8T 8:=by
  have z:∀ s∈s8Z,SP true s8R s8T s:=zS 20 s8B s1B s1L (zS 24 s8B s2B s2L (zS 16 s8B s4B s4L (zS 8 s8B s5B s5L (zS 0 s8B s0B s0L (zE 0 4 s8B s0B s0L (zE 2 4 s8B s7B s7L (zS 12 s8B s1B s1L (zN))))))))
  have tp:TP true s8R s8T s8t:=mTP2 z
  have c:=mDC2 s8B tp 16 32767 17 15 32768 (oL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) [8,16,32,64,128,1024,2048,4096,16384,32768,524288,1048576,2097152,8388608,134217728,268435456,2147483648] [1,2,4,256,512,8192,65536,131072,262144,4194304,16777216,33554432,67108864,536870912,1073741824] s8C1 s8K1
  have l3:=lSF2 s8d3 0 [] (dH s8P 0 0 []) c (LN0 true s8T 2)
  have n3:1=s8d3.length:=by decide +kernel
  have l4:=lSF2 s8d4 1 s8x3 (dH s8P 5 5 [4710]) c l3 n3
  have n4:41=s8d4.length:=by decide +kernel
  have l5_0:=lSF2 s8d5_0 41 s8x4 (dH s8P 206 25 [0x336b623b72ab0b1004061b7b24050b61207b32140b440b51b881d321120471b92b072b582e1ba10b9ba42112ad3b812040bbbc4bdbe0bfc0c1140be40bc40bb0,0x4bd0214040c24bf0ca403cb1b1c02f0622cc23cdcacb1cc124040323c1322323c32e0ce40c344b3be0e0cf1d000110044b4bcc4c5c4c631c7d44c5d130c8d54c,0x60cd12c7f0720400d122c8d22]) c l4 n4
  have l5_1:=lSF2 s8d5_1 41 s8x4 (dH s8P 21 27 [0xd2041b2bb440e15bd001144d61]) c l4 n4
  have l5:=(LNa l5_0 l5_1)
  have n5:69=s8d5.length:=by decide +kernel
  have l6:=lSF2 s8d6 69 s8x5 (dH s8P 468 16 [0x3e0d7330e036b6231e032b7330e03443a3e0b03e1b1b23a35d757b333b4b5b8008b92ba1bb112bc440bd0043e0d8300be2112330e03443e0bf33c0c15d833c20,0xca2112cb440cc004353bfc3cecfd0c4c5c6c7003d43d13021120e23043c30e0303c80e0c2d58d230291e0d62f080e1b0ce30e1d90dadb003112f092f0a220e0,0x29f0b21e00e02143cf1e021321dc1121e1232320032110013d021e1312dd121373c40e11e1040e21e10f0c0ef104e2f0d40044141443b33c5300d93113de00df,0xf0011f01f0e0103f0f3c20de00c90291e0f102f110e4c9f0203f128300c9021120e2f13040da0dfc90e0f0300cd002f1432211f0011220e029f15211001e12f0,0x41212f162311200921e00e0214121f0121e0f051121144f174e0b1b4c0c6c800dbdc11dd0e040404e014144f0200f03f0411f05f18010e0f190e240e5b2b5c1c,0x70e11e10e11e10e1]) c l5 n5
  have n6:16=s8d6.length:=by decide +kernel
  have l7:=lSF2 s8d7 16 s8x6 (dH s8P 41 53 [0x6b6b7ab000b1b211540704b3b400b5b81184b900ba49010e21001]) c l6 n6
  exact lSr2 s8B l7

def s9T:=0x88b088b088b088b0
def s9R:=[0,1,2,3]
def s9E:=[(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
theorem s9B:bOK s9T s9R s9E=true:=by decide +kernel
def s9Z:=[(43690,3,[1,2,3],false),(61680,3,[3,1,0],true)]
def s9C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s9t:Tb:=(s9C.map (mC true s9Z),[],[[]],[4,5,7,11,15],[0,1,2,3,6,8,9,10,12,13,14])
def s9C1:=t16 s9t.cuts
def s9K1:=t16 (s9t.kws.map mK)
def s9P:=[[2,0,1,3]]
def s9d3:=mD WD WP 9 11 [0xbe1235d401a]
def s9x3:=t16 s9d3
def s9d4:=mD WD WP 5 5 [4661]
set_option maxHeartbeats 0 in
theorem s9L:Lw true s9R s9T 5:=by
  have z:∀ s∈s9Z,SP true s9R s9T s:=zS 1 s9B s4B s4L (zS 4 s9B s5B s5L (zN))
  have tp:TP true s9R s9T s9t:=mTP2 z
  have c:=mDC2 s9B tp 2 2047 5 11 2048 17600780175361 0x7fffffffffffff [16,32,128,2048,32768] [1,2,4,8,64,256,512,1024,4096,8192,16384] s9C1 s9K1
  have l3:=lSF2 s9d3 0 [] (dH s9P 0 0 []) c (LN0 true s9T 2)
  have n3:2=s9d3.length:=by decide +kernel
  have l4:=lSF2 s9d4 2 s9x3 (dH s9P 4 4 [291]) c l3 n3
  exact lSr2 s9B l4

def s10T:=0x88ba88ba88ba88ba
def s10R:=[0,1,2,3]
def s10E:=[(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
theorem s10B:bOK s10T s10R s10E=true:=by decide +kernel
def s10Z:List SD:=[]
def s10C:List (Nat×List (Nat×Nat×Nat)):=[]
def s10t:Tb:=(s10C.map (mC true s10Z),[],[[]],[1,3,4,5,7,11,15],[0,2,6,8,9,10,12,13,14])
def s10C1:=t16 s10t.cuts
def s10K1:=t16 (s10t.kws.map mK)
def s10P:List (List Nat):=[]
def s10d3:=mD WD WP 5 5 [4661]
set_option maxHeartbeats 0 in
theorem s10L:Lw true s10R s10T 4:=by
  have z:∀ s∈s10Z,SP true s10R s10T s:=zN
  have tp:TP true s10R s10T s10t:=mTP2 z
  have c:=mDC2 s10B tp 0 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) [2,8,16,32,128,2048,32768] [1,4,64,256,512,1024,4096,8192,16384] s10C1 s10K1
  have l3:=lSF2 s10d3 0 [] (dH s10P 0 0 []) c (LN0 true s10T 2)
  exact lSr2 s10B l3

def s11T:=0x88a8dcf888a8dcf8
def s11R:=[0,1,2,3,4]
def s11E:=[(0,2,3),(1,1,3),(2,0,4),(3,2,10),(4,4,20)]
theorem s11B:bOK s11T s11R s11E=true:=by decide +kernel
def s11Z:=[(16711935,4,[0,2,1,4],false),(4278255360,4,[1,0,2,4],false),(2863289685,5,[1,2,0,3],false),(65535,5,[1,2,0,3],false),(808464432,3,[3,4,0],true)]
def s11C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s11t:Tb:=(s11C.map (mC true s11Z),[],[[]],[3,4,5,6,7,10,11,12,14,15,19,21,23,27,31],[0,1,2,8,9,13,16,17,18,20,22,24,25,26,28,29,30])
def s11C1:=t16 s11t.cuts
def s11K1:=t16 (s11t.kws.map mK)
def s11P:=[[3,0,1,4,2,5,6,7,8,9]]
def s11d4:=mD WD WP 6 8 [257172293]
def s11x4:=t16 s11d4
def s11d5:=mD WD WP 21 30 [0x1f032345db01ac6b1d5b10123f065]
def s11x5:=t16 s11d5
def s11d6:=mD WD WP 6 6 [74565]
set_option maxHeartbeats 0 in
theorem s11L:Lw true s11R s11T 7:=by
  have z:∀ s∈s11Z,SP true s11R s11T s:=zS 0 s11B s3B s3L (zS 8 s11B s10B s10L (zE 0 4 s11B s0B s0L (zS 0 s11B s0B s0L (zS 4 s11B s4B s4L (zN)))))
  have tp:TP true s11R s11T s11t:=mTP2 z
  have c:=mDC2 s11B tp 5 131071 15 17 131072 (oL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) [8,16,32,64,128,1024,2048,4096,16384,32768,524288,2097152,8388608,134217728,2147483648] [1,2,4,256,512,8192,65536,131072,262144,1048576,4194304,16777216,33554432,67108864,268435456,536870912,1073741824] s11C1 s11K1
  have l4:=lSF2 s11d4 0 [] (dH s11P 0 0 []) c (LN0 true s11T 3)
  have n4:1=s11d4.length:=by decide +kernel
  have l5:=lSF2 s11d5 1 s11x4 (dH s11P 12 12 [20067166396740]) c l4 n4
  have n5:5=s11d5.length:=by decide +kernel
  have l6:=lSF2 s11d6 5 s11x5 (dH s11P 35 39 [0x3563733812210094e03e112210e112210e11212]) c l5 n5
  exact lSr2 s11B l6

def s12T:=0x2828282828282828
def s12R:=[0,1,2]
def s12E:=[(0,2,3),(1,1,3),(2,1,5)]
theorem s12B:bOK s12T s12R s12E=true:=by decide +kernel
def s12Z:List SD:=[]
def s12C:List (Nat×List (Nat×Nat×Nat)):=[]
def s12t:Tb:=(s12C.map (mC true s12Z),[],[[]],[3,5],[0,1,2,4,6,7])
def s12C1:=t16 s12t.cuts
def s12K1:=t16 (s12t.kws.map mK)
def s12P:=[[0,1,2,3]]
def s12d1:=mD WD WP 6 11 [0xbec65f0adb5]
def s12x1:=t16 s12d1
def s12d2:=mD WD WP 12 19 [0xbe025dbb1c6015f0ab1]
def s12x2:=t16 s12d2
def s12d3:=mD WD WP 4 4 [293]
set_option maxHeartbeats 0 in
theorem s12L:Lw true s12R s12T 4:=by
  have z:∀ s∈s12Z,SP true s12R s12T s:=zN
  have tp:TP true s12R s12T s12t:=mTP2 z
  have c:=mDC2 s12B tp 0 63 2 6 64 65 4095 [8,32] [1,2,4,16,64,128] s12C1 s12K1
  have l1:=lSF2 s12d1 0 [] (dH s12P 0 0 []) c (LN0 true s12T 0)
  have n1:2=s12d1.length:=by decide +kernel
  have l2:=lSF2 s12d2 2 s12x1 (dH s12P 4 4 [257]) c l1 n1
  have n2:4=s12d2.length:=by decide +kernel
  have l3:=lSF2 s12d3 4 s12x2 (dH s12P 4 4 [291]) c l2 n2
  exact lSr2 s12B l3

def s13T:=0x98f898f898f898f8
def s13R:=[0,1,2,3]
def s13E:=[(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
theorem s13B:bOK s13T s13R s13E=true:=by decide +kernel
def s13Z:=[(61680,4,[3,0,1],true)]
def s13C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s13t:Tb:=(s13C.map (mC true s13Z),[],[[]],[3,4,5,6,7,11,12,15],[0,1,2,8,9,10,13,14])
def s13C1:=t16 s13t.cuts
def s13K1:=t16 (s13t.kws.map mK)
def s13P:=[[0]]
def s13d4:=mD WD WP 5 5 [4661]
set_option maxHeartbeats 0 in
theorem s13L:Lw true s13R s13T 5:=by
  have z:∀ s∈s13Z,SP true s13R s13T s:=zS 4 s13B s12B s12L (zN)
  have tp:TP true s13R s13T s13t:=mTP2 z
  have c:=mDC2 s13B tp 1 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [8,16,32,64,128,2048,4096,32768] [1,2,4,256,512,1024,8192,16384] s13C1 s13K1
  have l4:=lSF2 s13d4 0 [] (dH s13P 2 2 [0]) c (LN0 true s13T 3)
  exact lSr2 s13B l4

def s14T:=0x88b0f8f088b0f8f0
def s14R:=[0,1,2,3,4]
def s14E:=[(0,10,11),(1,9,11),(2,0,4),(3,3,11),(4,6,22)]
theorem s14B:bOK s14T s14R s14E=true:=by decide +kernel
def s14Z:=[(2863267840,3,[1,2,3],false),(4294901760,5,[0,1,2,3],false),(3435973836,4,[0,2,3,4],false),(4042260480,3,[3,1,0],true),(2857740885,5,[0,1,2,4],false)]
def s14C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(0,0,1)]),(2,[]),(1,[(2,2,3)]),(3,[]),(4,[]),(1,[])]
def s14t:Tb:=(s14C.map (mC true s14Z),[],[[]],[4,5,6,7,11,12,13,14,15,20,21,23,27,31],[0,1,2,3,8,9,10,16,17,18,19,22,24,25,26,28,29,30])
def s14C1:=t16 s14t.cuts
def s14K1:=t16 (s14t.kws.map mK)
def s14P:=[[0,2,4,1,7,6,9,10,11,12,13,8,14,15,3,5],[16,17]]
def s14d3:=mD WD WP 5 8 [3190773829]
def s14x3:=t16 s14d3
def s14d4:=mD WD WP 47 69 [0xf4101235f41beb0becb2345f12beb0be1ce235c8dc2345c81ce235012f5845f490129]
def s14x4:=t16 s14d4
def s14d5:=mD WD WP 39 60 [0xbe012345beb0c8b1c60b1f01b10cbb00dcb0f120b001f0dad401a01ce235]
def s14x5:=t16 s14d5
def s14d6:=mD WD WP 6 6 [74565]
set_option maxHeartbeats 0 in
theorem s14L:Lw true s14R s14T 7:=by
  have z:∀ s∈s14Z,SP true s14R s14T s:=zS 17 s14B s4B s4L (zS 16 s14B s9B s9L (zS 2 s14B s3B s3L (zS 20 s14B s5B s5L (zE 0 3 s14B s13B s13L (zN)))))
  have tp:TP true s14R s14T s14t:=mTP2 z
  have c:=mDC2 s14B tp 7 262143 14 18 262144 (oL [0x40001000040001,281476050456576,4398063288384,0x40001000040001]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) [16,32,64,128,2048,4096,8192,16384,32768,1048576,2097152,8388608,134217728,2147483648] [1,2,4,8,256,512,1024,65536,131072,262144,524288,4194304,16777216,33554432,67108864,268435456,536870912,1073741824] s14C1 s14K1
  have l3:=lSF2 s14d3 0 [] (dH s14P 0 0 []) c (LN0 true s14T 2)
  have n3:1=s14d3.length:=by decide +kernel
  have l4:=lSF2 s14d4 1 s14x3 (dH s14P 2 2 [68]) c l3 n3
  have n4:9=s14d4.length:=by decide +kernel
  have l5:=lSF2 s14d5 9 s14x4 (dH s14P 32 37 [0x40e03b061173383030091a06b1b297b38a00]) c l4 n4
  have n5:11=s14d5.length:=by decide +kernel
  have l6:=lSF2 s14d6 11 s14x5 (dH s14P 41 48 [0x4b00106702080b40e29121a1b115001b22b522b600525005]) c l5 n5
  exact lSr2 s14B l6

def s15T:=0x88fa88fa88fa88fa
def s15R:=[0,1,2,3]
def s15E:=[(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
theorem s15B:bOK s15T s15R s15E=true:=by decide +kernel
def s15Z:List SD:=[]
def s15C:List (Nat×List (Nat×Nat×Nat)):=[]
def s15t:Tb:=(s15C.map (mC true s15Z),[],[[]],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
def s15C1:=t16 s15t.cuts
def s15K1:=t16 (s15t.kws.map mK)
def s15P:List (List Nat):=[]
def s15d3:=mD WD WP 5 5 [4661]
set_option maxHeartbeats 0 in
theorem s15L:Lw true s15R s15T 4:=by
  have z:∀ s∈s15Z,SP true s15R s15T s:=zN
  have tp:TP true s15R s15T s15t:=mTP2 z
  have c:=mDC2 s15B tp 0 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [2,8,16,32,64,128,2048,32768] [1,4,256,512,1024,4096,8192,16384] s15C1 s15K1
  have l3:=lSF2 s15d3 0 [] (dH s15P 0 0 []) c (LN0 true s15T 2)
  exact lSr2 s15B l3

def s16T:=0xacecacecacecacec
def s16R:=[0,1,2,3]
def s16E:=[(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
theorem s16B:bOK s16T s16R s16E=true:=by decide +kernel
def s16Z:List SD:=[]
def s16C:List (Nat×List (Nat×Nat×Nat)):=[]
def s16t:Tb:=(s16C.map (mC true s16Z),[],[[]],[2,3,5,6,7,10,11,13,15],[0,1,4,8,9,12,14])
def s16C1:=t16 s16t.cuts
def s16K1:=t16 (s16t.kws.map mK)
def s16P:List (List Nat):=[]
def s16d3:=mD WD WP 5 5 [4661]
set_option maxHeartbeats 0 in
theorem s16L:Lw true s16R s16T 4:=by
  have z:∀ s∈s16Z,SP true s16R s16T s:=zN
  have tp:TP true s16R s16T s16t:=mTP2 z
  have c:=mDC2 s16B tp 0 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) [4,8,32,64,128,1024,2048,8192,32768] [1,2,16,256,512,4096,16384] s16C1 s16K1
  have l3:=lSF2 s16d3 0 [] (dH s16P 0 0 []) c (LN0 true s16T 2)
  exact lSr2 s16B l3

def s17T:=0x6a6a6a6a6a6a6a6a
def s17R:=[0,1,2]
def s17E:=[(0,0,1),(1,4,6),(2,2,6)]
theorem s17B:bOK s17T s17R s17E=true:=by decide +kernel
def s17Z:List SD:=[]
def s17C:List (Nat×List (Nat×Nat×Nat)):=[]
def s17t:Tb:=(s17C.map (mC true s17Z),[],[[]],[1,3,5,6],[0,2,4,7])
def s17C1:=t16 s17t.cuts
def s17K1:=t16 (s17t.kws.map mK)
def s17P:=[[0,1,2,3,4]]
def s17d1:=mD WD WP 3 4 [3253]
def s17x1:=t16 s17d1
def s17d2:=mD WD WP 19 25 [0xcb150cb250cb5f4a015d2025]
def s17x2:=t16 s17d2
def s17d3:=mD WD WP 4 4 [293]
set_option maxHeartbeats 0 in
theorem s17L:Lw true s17R s17T 4:=by
  have z:∀ s∈s17Z,SP true s17R s17T s:=zN
  have tp:TP true s17R s17T s17t:=mTP2 z
  have c:=mDC2 s17B tp 0 15 4 4 16 4369 65535 [2,8,32,64] [1,4,16,128] s17C1 s17K1
  have l1:=lSF2 s17d1 0 [] (dH s17P 0 0 []) c (LN0 true s17T 0)
  have n1:1=s17d1.length:=by decide +kernel
  have l2:=lSF2 s17d2 1 s17x1 (dH s17P 2 2 [0]) c l1 n1
  have n2:5=s17d2.length:=by decide +kernel
  have l3:=lSF2 s17d3 5 s17x2 (dH s17P 5 5 [4660]) c l2 n2
  exact lSr2 s17B l3

def s18T:=0x3e3e3e3e3e3e3e3e
def s18R:=[0,1,2]
def s18E:=[(0,0,1),(1,0,2),(2,0,4)]
theorem s18B:bOK s18T s18R s18E=true:=by decide +kernel
def s18Z:List SD:=[]
def s18C:List (Nat×List (Nat×Nat×Nat)):=[]
def s18t:Tb:=(s18C.map (mC true s18Z),[],[[]],[1,2,3,4,5],[0,6,7])
def s18C1:=t16 s18t.cuts
def s18K1:=t16 (s18t.kws.map mK)
def s18P:=[[0,1,2,3]]
def s18d1:=mD WD WP 6 12 [34889626899493]
def s18x1:=t16 s18d1
def s18d2:=mD WD WP 15 23 [0x1f0325db1b012fb55f0a125]
def s18x2:=t16 s18d2
def s18d3:=mD WD WP 4 4 [293]
set_option maxHeartbeats 0 in
theorem s18L:Lw true s18R s18T 4:=by
  have z:∀ s∈s18Z,SP true s18R s18T s:=zN
  have tp:TP true s18R s18T s18t:=mTP2 z
  have c:=mDC2 s18B tp 0 7 5 3 8 4681 32767 [2,4,8,16,32] [1,64,128] s18C1 s18K1
  have l1:=lSF2 s18d1 0 [] (dH s18P 0 0 []) c (LN0 true s18T 0)
  have n1:2=s18d1.length:=by decide +kernel
  have l2:=lSF2 s18d2 2 s18x1 (dH s18P 2 2 [1]) c l1 n1
  have n2:4=s18d2.length:=by decide +kernel
  have l3:=lSF2 s18d3 4 s18x2 (dH s18P 4 4 [291]) c l2 n2
  exact lSr2 s18B l3

def s19T:=0x1a1a1a1a1a1a1a1a
def s19R:=[0,1,2]
def s19E:=[(0,0,1),(1,4,6),(2,0,4)]
theorem s19B:bOK s19T s19R s19E=true:=by decide +kernel
def s19Z:List SD:=[]
def s19C:List (Nat×List (Nat×Nat×Nat)):=[]
def s19t:Tb:=(s19C.map (mC true s19Z),[],[[]],[1,3,4],[0,2,5,6,7])
def s19C1:=t16 s19t.cuts
def s19K1:=t16 (s19t.kws.map mK)
def s19P:=[[0,1,2,3]]
def s19d1:=mD WD WP 6 10 [65504524837]
def s19x1:=t16 s19d1
def s19d2:=mD WD WP 13 21 [0xf0325c80b00cbb0d20b0]
def s19x2:=t16 s19d2
def s19d3:=mD WD WP 4 4 [293]
set_option maxHeartbeats 0 in
theorem s19L:Lw true s19R s19T 4:=by
  have z:∀ s∈s19Z,SP true s19R s19T s:=zN
  have tp:TP true s19R s19T s19t:=mTP2 z
  have c:=mDC2 s19B tp 0 31 3 5 32 1057 32767 [2,8,16] [1,4,32,64,128] s19C1 s19K1
  have l1:=lSF2 s19d1 0 [] (dH s19P 0 0 []) c (LN0 true s19T 0)
  have n1:2=s19d1.length:=by decide +kernel
  have l2:=lSF2 s19d2 2 s19x1 (dH s19P 2 2 [1]) c l1 n1
  have n2:4=s19d2.length:=by decide +kernel
  have l3:=lSF2 s19d3 4 s19x2 (dH s19P 4 4 [291]) c l2 n2
  exact lSr2 s19B l3

def s20T:=0x1afc1afc1afc1afc
def s20R:=[0,1,2,3]
def s20E:=[(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem s20B:bOK s20T s20R s20E=true:=by decide +kernel
def s20Z:=[(13107,4,[2,0,3],false),(21845,3,[2,1,3],false),(3855,3,[0,1,3],false),(43690,4,[1,2,3],false),(65280,4,[0,1,2],false),(52275,4,[0,2,1],false),(61455,4,[1,0,2],false)]
def s20C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,1,2)]),(0,[(3,1,2)]),(1,[]),(2,[]),(3,[(1,0,1)]),(3,[(1,2,0)]),(4,[]),(4,[(3,1,2)]),(3,[]),(0,[]),(5,[]),(6,[])]
def s20t:Tb:=(s20C.map (mC true s20Z),[],[[]],[2,3,4,5,6,7,9,11,12],[0,1,8,10,13,14,15])
def s20C1:=t16 s20t.cuts
def s20K1:=t16 (s20t.kws.map mK)
def s20P:=[[2,0,6,3,8,4,1,9,7,5,12,14,15,13,17,20],[21,10,16,18,19,22,30,31,32,33,34,35,36,39,11,23],[24,25,26,27,28,29,37,38,40,41,42,43]]
def s20d3:=mD WD WP 20 40 [0xf692f9235f01f30f6925f0112fd1555f011f7925]
def s20x3:=t16 s20d3
def s20d4:=mD WD WP 143 114 [0x12fbb3501fd1562901f7aa0b0f5501b0c601f33901fd15429012fd1dd9f0a01f339f0ad201901f69290b0012f92af011f6929f01b0f91f01b0f0112f92af48f,0x1129f0112f339d2f01129f1712f339d2f17129f5602f33901f0daf9301a012fd155901f7929f93d2019012fd1de9012fd14f901fd157290b0]
def s20x4:=t16 s20d4
def s20d5:=mD WD WP 36 61 [0xdb01235c6b1f0ab1f01b1f01b0f17b1012f33ad20129f56b101f0daf9301a]
def s20x5:=t16 s20d5
def s20d6:=mD WD WP 5 5 [4661]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20L:Lw true s20R s20T 7:=by
  have z:∀ s∈s20Z,SP true s20R s20T s:=zS 0 s20B s17B s17L (zS 0 s20B s5B s5L (zS 0 s20B s4B s4L (zS 1 s20B s18B s18L (zS 8 s20B s19B s19L (zE 1 3 s20B s1B s1L (zE 2 3 s20B s19B s19L (zN)))))))
  have tp:TP true s20R s20T s20t:=mTP2 z
  have c:=mDC2 s20B tp 12 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) [4,8,16,32,64,128,512,2048,4096] [1,2,256,1024,8192,16384,32768] s20C1 s20K1
  have l3:=lSF2 s20d3 0 [] (dH s20P 1 1 [1]) c (LN0 true s20T 2)
  have n3:4=s20d3.length:=by decide +kernel
  have l4:=lSF2 s20d4 4 s20x3 (dH s20P 54 62 [0x60300560160151e10190099101e4a009b21101e106a01b022b1131b0b18188]) c l3 n3
  have n4:32=s20d4.length:=by decide +kernel
  have l5:=lSF2 s20d5 32 s20x4 (dH s20P 249 47 [0x11050a03020b2100140040010b0b1001703020b7030e04b33001b80105020b940e1304b4b50010bac400170c50305140104040200241e0c6c701c80c90ca2421,0xbb1bc112112e2645654542426bd6be6262e255b3b40505bbbd1313e07bf11c0c1cb22b605303711323cc3b5bcbe1313883c20550223cdb631122bf7121205032,0x21ce13c03e12323305501c3cfd0b6c317223322c1c23232]) c l4 n4
  have n5:11=s20d5.length:=by decide +kernel
  have l6:=lSF2 s20d6 11 s20x5 (dH s20P 26 36 [0x74a4b24b04b1b7224b37b87b9722b4b522ba]) c l5 n5
  exact lSr2 s20B l6

def s21T:=0xabccabccabccabcc
def s21R:=[0,1,2,3]
def s21E:=[(0,10,11),(1,0,2),(2,8,12),(3,0,8)]
theorem s21B:bOK s21T s21R s21E=true:=by decide +kernel
def s21Z:=[(21845,4,[1,2,3],false)]
def s21C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s21t:Tb:=(s21C.map (mC true s21Z),[],[[]],[2,3,6,7,8,9,11,13,15],[0,1,4,5,10,12,14])
def s21C1:=t16 s21t.cuts
def s21K1:=t16 (s21t.kws.map mK)
def s21P:=[[0]]
def s21d4:=mD WD WP 5 5 [4661]
set_option maxHeartbeats 0 in
theorem s21L:Lw true s21R s21T 5:=by
  have z:∀ s∈s21Z,SP true s21R s21T s:=zS 0 s21B s19B s19L (zN)
  have tp:TP true s21R s21T s21t:=mTP2 z
  have c:=mDC2 s21B tp 1 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) [4,8,64,128,256,512,2048,8192,32768] [1,2,16,32,1024,4096,16384] s21C1 s21K1
  have l4:=lSF2 s21d4 0 [] (dH s21P 2 3 [229]) c (LN0 true s21T 3)
  exact lSr2 s21B l4

def s22T:=0xa8acfcfca8acfcfc
def s22R:=[0,1,2,3,4]
def s22E:=[(0,20,21),(1,0,2),(2,0,4),(3,18,26),(4,4,20)]
theorem s22B:bOK s22T s22R s22E=true:=by decide +kernel
def s22Z:=[(3435934515,5,[0,2,3,1],false)]
def s22C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s22t:Tb:=(s22C.map (mC true s22Z),[],[[]],[2,3,4,5,6,7,10,11,12,13,14,15,18,19,21,23,27,29,31],[0,1,8,9,16,17,20,22,24,25,26,28,30])
def s22C1:=t16 s22t.cuts
def s22K1:=t16 (s22t.kws.map mK)
def s22P:=[[0]]
def s22d4:=mD WD WP 6 6 [74565]
set_option maxHeartbeats 0 in
theorem s22L:Lw true s22R s22T 5:=by
  have z:∀ s∈s22Z,SP true s22R s22T s:=zE 1 4 s22B s21B s21L (zN)
  have tp:TP true s22R s22T s22t:=mTP2 z
  have c:=mDC2 s22B tp 1 8191 19 13 8192 (oL [4504149450301441,0x200100080040020,563018681287680,0x40020010008004]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,127]) [4,8,16,32,64,128,1024,2048,4096,8192,16384,32768,262144,524288,2097152,8388608,134217728,536870912,2147483648] [1,2,256,512,65536,131072,1048576,4194304,16777216,33554432,67108864,268435456,1073741824] s22C1 s22K1
  have l4:=lSF2 s22d4 0 [] (dH s22P 1 1 [0]) c (LN0 true s22T 3)
  exact lSr2 s22B l4

def s23T:=0xaad8faf8aad8faf8
def s23R:=[0,1,2,3,4]
def s23E:=[(0,2,3),(1,1,3),(2,0,4),(3,1,9),(4,5,21)]
theorem s23B:bOK s23T s23R s23E=true:=by decide +kernel
def s23Z:=[(858993459,5,[0,3,2,4],false)]
def s23C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s23t:Tb:=(s23C.map (mC true s23Z),[],[[]],[3,4,5,6,7,9,11,12,13,14,15,19,20,22,23,25,27,29,31],[0,1,2,8,10,16,17,18,21,24,26,28,30])
def s23C1:=t16 s23t.cuts
def s23K1:=t16 (s23t.kws.map mK)
def s23P:=[[0]]
def s23d5:=mD WD WP 6 6 [74565]
set_option maxHeartbeats 0 in
theorem s23L:Lw true s23R s23T 6:=by
  have z:∀ s∈s23Z,SP true s23R s23T s:=zS 0 s23B s13B s13L (zN)
  have tp:TP true s23R s23T s23t:=mTP2 z
  have c:=mDC2 s23B tp 1 8191 19 13 8192 (oL [4504149450301441,0x200100080040020,563018681287680,0x40020010008004]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,127]) [8,16,32,64,128,512,2048,4096,8192,16384,32768,524288,1048576,4194304,8388608,33554432,134217728,536870912,2147483648] [1,2,4,256,1024,65536,131072,262144,2097152,16777216,67108864,268435456,1073741824] s23C1 s23K1
  have l5:=lSF2 s23d5 0 [] (dH s23P 2 3 [227]) c (LN0 true s23T 4)
  exact lSr2 s23B l5

def s24T:=0x2ea02ea02ea02ea
def s24R:=[0,1,2,3]
def s24E:=[(0,0,1),(1,4,6),(2,2,6),(3,3,11)]
theorem s24B:bOK s24T s24R s24E=true:=by decide +kernel
def s24Z:List SD:=[]
def s24C:List (Nat×List (Nat×Nat×Nat)):=[]
def s24t:Tb:=(s24C.map (mC true s24Z),[],[[]],[1,3,5,6,7,9],[0,2,4,8,10,11,12,13,14,15])
def s24C1:=t16 s24t.cuts
def s24K1:=t16 (s24t.kws.map mK)
def s24P:List (List Nat):=[]
def s24d4:=mD WD WP 5 5 [4661]
set_option maxHeartbeats 0 in
theorem s24L:Lw true s24R s24T 5:=by
  have z:∀ s∈s24Z,SP true s24R s24T s:=zN
  have tp:TP true s24R s24T s24t:=mTP2 z
  have c:=mDC2 s24B tp 0 1023 6 10 1024 0x4010040100401 0xfffffffffffffff [2,8,32,64,128,512] [1,4,16,256,1024,2048,4096,8192,16384,32768] s24C1 s24K1
  have l4:=lSF2 s24d4 0 [] (dH s24P 0 0 []) c (LN0 true s24T 3)
  exact lSr2 s24B l4

def s25T:=0x6e6e6e6e6e6e6e6e
def s25R:=[0,1,2]
def s25E:=[(0,0,1),(1,0,2),(2,3,7)]
theorem s25B:bOK s25T s25R s25E=true:=by decide +kernel
def s25Z:List SD:=[]
def s25C:List (Nat×List (Nat×Nat×Nat)):=[]
def s25t:Tb:=(s25C.map (mC true s25Z),[],[[]],[1,2,3,5,6],[0,4,7])
def s25C1:=t16 s25t.cuts
def s25K1:=t16 (s25t.kws.map mK)
def s25P:=[[0,1,2,3]]
def s25d1:=mD WD WP 6 12 [0xfbc5fd15815]
def s25x1:=t16 s25d1
def s25d2:=mD WD WP 12 21 [0xc6015f0ab10cbb0f4a0b0]
def s25x2:=t16 s25d2
def s25d3:=mD WD WP 4 4 [293]
set_option maxHeartbeats 0 in
theorem s25L:Lw true s25R s25T 4:=by
  have z:∀ s∈s25Z,SP true s25R s25T s:=zN
  have tp:TP true s25R s25T s25t:=mTP2 z
  have c:=mDC2 s25B tp 0 7 5 3 8 4681 32767 [2,4,8,32,64] [1,16,128] s25C1 s25K1
  have l1:=lSF2 s25d1 0 [] (dH s25P 0 0 []) c (LN0 true s25T 0)
  have n1:2=s25d1.length:=by decide +kernel
  have l2:=lSF2 s25d2 2 s25x1 (dH s25P 2 2 [1]) c l1 n1
  have n2:4=s25d2.length:=by decide +kernel
  have l3:=lSF2 s25d3 4 s25x2 (dH s25P 4 4 [291]) c l2 n2
  exact lSr2 s25B l3

def s26T:=0x2ac82ac82ac82ac8
def s26R:=[0,1,2,3]
def s26E:=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s26B:bOK s26T s26R s26E=true:=by decide +kernel
def s26Z:=[(43690,4,[1,3,2],false),(61680,4,[0,1,3],false),(52428,3,[0,2,3],false)]
def s26C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,0,2)]),(1,[]),(2,[]),(0,[])]
def s26t:Tb:=(s26C.map (mC true s26Z),[],[[]],[3,6,7,9,11,13],[0,1,2,4,5,8,10,12,14,15])
def s26C1:=t16 s26t.cuts
def s26K1:=t16 (s26t.kws.map mK)
def s26P:=[[1,0,2,5,3,4,6]]
def s26d3:=mD WD WP 9 15 [0xf94cb135f120cba]
def s26x3:=t16 s26d3
def s26d4:=mD WD WP 13 18 [0xcb1350dc12af120b0]
def s26x4:=t16 s26d4
def s26d5:=mD WD WP 5 5 [4661]
set_option maxHeartbeats 0 in
theorem s26L:Lw true s26R s26T 6:=by
  have z:∀ s∈s26Z,SP true s26R s26T s:=zS 1 s26B s25B s25L (zS 4 s26B s1B s1L (zS 2 s26B s5B s5L (zN)))
  have tp:TP true s26R s26T s26t:=mTP2 z
  have c:=mDC2 s26B tp 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff [8,64,128,512,2048,8192] [1,2,4,16,32,256,1024,4096,16384,32768] s26C1 s26K1
  have l3:=lSF2 s26d3 0 [] (dH s26P 0 0 []) c (LN0 true s26T 2)
  have n3:2=s26d3.length:=by decide +kernel
  have l4:=lSF2 s26d4 2 s26x3 (dH s26P 9 9 [5654970931]) c l3 n3
  have n4:3=s26d4.length:=by decide +kernel
  have l5:=lSF2 s26d5 3 s26x4 (dH s26P 22 24 [0x412101014141050e132620e1]) c l4 n4
  exact lSr2 s26B l5

def s27T:=0x8380dfc08380dfc0
def s27R:=[0,1,2,3,4]
def s27E:=[(0,12,13),(1,4,6),(2,2,6),(3,0,8),(4,6,22)]
theorem s27B:bOK s27T s27R s27E=true:=by decide +kernel
def s27Z:=[(2852170240,4,[4,2,1],true),(4042322160,4,[1,0,3,4],false),(1431655765,5,[3,1,2,4],false),(43690,3,[1,3,2],false),(2863267840,4,[1,2,3],false),(4278255360,6,[4,2,0,1],true),(3435973836,4,[2,0,3,4],false)]
def s27C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[(3,0,2)]),(4,[(3,1,2)]),(5,[(0,2,1)]),(4,[]),(6,[]),(5,[(0,3,1)]),(5,[(1,3,1)]),(5,[(2,3,1)]),(5,[(3,3,1)]),(5,[(0,3,0)]),(5,[(3,3,0)]),(5,[(0,1,0)]),(5,[(3,1,0)]),(5,[])]
def s27t:Tb:=(s27C.map (mC true s27Z),[],[[]],[6,7,8,9,10,11,12,14,15,23,24,25,31],[0,1,2,3,4,5,13,16,17,18,19,20,21,22,26,27,28,29,30])
def s27C1:=t16 s27t.cuts
def s27K1:=t16 (s27t.kws.map mK)
def s27P:=[[0,1,3,2,8,7,4,9,18,19,20,22,23,24,6,17],[21,25,27,26,28,11,12,30,5,10,29,31,13,32,33,14],[34,15,35,36,16]]
def s27d4:=mD WD WP 37 65 [0xf49c61245f59c6139f95c6129fd1df1239fd159c6129f49d5b0f950cbad2f950a]
def s27x4:=t16 s27d4
def s27d5:=mD WD WP 88 14 [0xc6cb12345d2c6b0c6cfb0f0fc6b0c61cead5cb1ad2d5b0f490cb127f490a0cbcf239f0f0cba012fd1e035d20cf2345f5901af9501270f7c1239fd1e10b0fd159,324423875957305]
def s27x5:=t16 s27d5
def s27d6:=mD WD WP 37 58 [0xc612345d5b10cbb1012f339f4a0129d2b10cfb0f0f0b001ceafd1e301a]
def s27x6:=t16 s27d6
def s27d7:=mD WD WP 6 6 [74565]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27L:Lw true s27R s27T 8:=by
  have z:∀ s∈s27Z,SP true s27R s27T s:=zS 9 s27B s1B s1L (zS 4 s27B s10B s10L (zS 0 s27B s24B s24L (zS 1 s27B s4B s4L (zS 17 s27B s2B s2L (zS 8 s27B s26B s26L (zS 2 s27B s15B s15L (zN)))))))
  have tp:TP true s27R s27T s27t:=mTP2 z
  have c:=mDC2 s27B tp 18 524287 13 19 524288 (oL [0x200004000080001,0x40000800010000,0x8000100002000,281475513582592]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,127]) [64,128,256,512,1024,2048,4096,16384,32768,8388608,16777216,33554432,2147483648] [1,2,4,8,16,32,8192,65536,131072,262144,524288,1048576,2097152,4194304,67108864,134217728,268435456,536870912,1073741824] s27C1 s27K1
  have l4:=lSF2 s27d4 0 [] (dH s27P 0 0 []) c (LN0 true s27T 3)
  have n4:8=s27d4.length:=by decide +kernel
  have l5:=lSF2 s27d5 8 s27x4 (dH s27P 40 52 [0x81190ab530b00b108b111b21e122b69a2e0b2b6263003b022bd]) c l4 n4
  have n5:19=s27d5.length:=by decide +kernel
  have l6:=lSF2 s27d6 19 s27x5 (dH s27P 273 78 [0x3e10e030303e58119b300b3a55b5b3001b0151b30b30e430e5b111b20e126620e121610e130308b11144770e0b67b82662411477b7b977113130101041e041e0,0xbe00112bf11651e00e0133171e000ba16121e141ba130031147400bb26629b24141bb4bc43030a2e16211c0220e02c1c222b7bc52e1525320e023326211c3200,0xc422b52b9422523030b0224c522526220e02c6c71e022125110e0133141c81e000c91211221e02]) c l5 n5
  have n6:10=s27d6.length:=by decide +kernel
  have l7:=lSF2 s27d7 10 s27x6 (dH s27P 40 53 [0x30303803090e13030ab5b0b1b400b4b255b6b400b4b855b7b4050]) c l6 n6
  exact lSr2 s27B l7

def s28T:=0x8282828282828282
def s28R:=[0,1,2]
def s28E:=[(0,0,1),(1,1,3),(2,1,5)]
theorem s28B:bOK s28T s28R s28E=true:=by decide +kernel
def s28Z:List SD:=[]
def s28C:List (Nat×List (Nat×Nat×Nat)):=[]
def s28t:Tb:=(s28C.map (mC true s28Z),[],[[]],[1,7],[0,2,3,4,5,6])
def s28C1:=t16 s28t.cuts
def s28K1:=t16 (s28t.kws.map mK)
def s28P:=[[0,1,2,3]]
def s28d1:=mD WD WP 6 11 [0xf0abe5dbc65]
def s28x1:=t16 s28d1
def s28d2:=mD WD WP 12 19 [0xbe025dbb1c6015f0ab1]
def s28x2:=t16 s28d2
def s28d3:=mD WD WP 4 4 [293]
set_option maxHeartbeats 0 in
theorem s28L:Lw true s28R s28T 4:=by
  have z:∀ s∈s28Z,SP true s28R s28T s:=zN
  have tp:TP true s28R s28T s28t:=mTP2 z
  have c:=mDC2 s28B tp 0 63 2 6 64 65 4095 [2,128] [1,4,8,16,32,64] s28C1 s28K1
  have l1:=lSF2 s28d1 0 [] (dH s28P 0 0 []) c (LN0 true s28T 0)
  have n1:2=s28d1.length:=by decide +kernel
  have l2:=lSF2 s28d2 2 s28x1 (dH s28P 4 4 [272]) c l1 n1
  have n2:4=s28d2.length:=by decide +kernel
  have l3:=lSF2 s28d3 4 s28x2 (dH s28P 4 4 [291]) c l2 n2
  exact lSr2 s28B l3

def s29T:=0x8890889088908890
def s29R:=[0,1,2,3]
def s29E:=[(0,4,5),(1,4,6),(2,0,4),(3,3,11)]
theorem s29B:bOK s29T s29R s29E=true:=by decide +kernel
def s29Z:=[(61680,4,[3,0,1],true),(43605,4,[0,1,2],false),(255,4,[2,0,1],false),(52275,4,[0,1,2],false)]
def s29C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s29t:Tb:=(s29C.map (mC true s29Z),[],[[]],[4,7,11,15],[0,1,2,3,5,6,8,9,10,12,13,14])
def s29C1:=t16 s29t.cuts
def s29K1:=t16 (s29t.kws.map mK)
def s29P:=[[0,2,1,4,5,6,3,7]]
def s29d3:=mD WD WP 13 20 [0xbef0323501f68a0f401a]
def s29x3:=t16 s29d3
def s29d4:=mD WD WP 16 22 [0xbe0123501f03adb01ac8b1]
def s29x4:=t16 s29d4
def s29d5:=mD WD WP 5 5 [4661]
set_option maxHeartbeats 0 in
theorem s29L:Lw true s29R s29T 6:=by
  have z:∀ s∈s29Z,SP true s29R s29T s:=zS 4 s29B s18B s18L (zE 0 3 s29B s2B s2L (zS 0 s29B s28B s28L (zE 1 3 s29B s2B s2L (zN))))
  have tp:TP true s29R s29T s29t:=mTP2 z
  have c:=mDC2 s29B tp 4 4095 4 12 4096 68736258049 0xffffffffffff [16,128,2048,32768] [1,2,4,8,32,64,256,512,1024,4096,8192,16384] s29C1 s29K1
  have l3:=lSF2 s29d3 0 [] (dH s29P 0 0 []) c (LN0 true s29T 2)
  have n3:3=s29d3.length:=by decide +kernel
  have l4:=lSF2 s29d4 3 s29x3 (dH s29P 10 10 [219112605026]) c l3 n3
  have n4:4=s29d4.length:=by decide +kernel
  have l5:=lSF2 s29d5 4 s29x4 (dH s29P 18 22 [0x34570e111220e11e10e110]) c l4 n4
  exact lSr2 s29B l5

def s30T:=0x9890989098909890
def s30R:=[0,1,2,3]
def s30E:=[(0,4,5),(1,4,6),(2,0,4),(3,3,11)]
theorem s30B:bOK s30T s30R s30E=true:=by decide +kernel
def s30Z:=[(65280,4,[0,1,2],false),(255,4,[2,0,1],false)]
def s30C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,0,2),(3,1,3)]),(0,[(1,1,2),(3,0,3)]),(1,[]),(0,[]),(1,[(0,1,0)]),(0,[(1,0,2)]),(1,[(3,1,0)]),(0,[(3,0,2)]),(1,[(0,2,0)]),(0,[(1,1,2)]),(1,[(3,2,0)]),(0,[(3,1,2)])]
def s30t:Tb:=(s30C.map (mC true s30Z),[],[[]],[4,7,11,12,15],[0,1,2,3,5,6,8,9,10,13,14])
def s30C1:=t16 s30t.cuts
def s30K1:=t16 (s30t.kws.map mK)
def s30P:=[[2,3,12,13,14,15,16,17,18,19,20,0,1,4,5,6],[7,8,9,10,11,21,22,23]]
def s30d3:=mD WD WP 33 65 [0xbef0323501fbba01f68a01fd1e4a0f401a0fd1e52afd1490b0fd1e61b0fd14ab1]
def s30x3:=t16 s30d3
def s30d4:=mD WD WP 45 67 [0xbe0123501f03adb01ac8b1c6b1012fb59f0a0129d5b10cbb0012f339f4a0129d2b1]
def s30x4:=t16 s30d4
def s30d5:=mD WD WP 5 5 [4661]
set_option maxHeartbeats 0 in
theorem s30L:Lw true s30R s30T 6:=by
  have z:∀ s∈s30Z,SP true s30R s30T s:=zS 8 s30B s2B s2L (zS 0 s30B s28B s28L (zN))
  have tp:TP true s30R s30T s30t:=mTP2 z
  have c:=mDC2 s30B tp 12 2047 5 11 2048 17600780175361 0x7fffffffffffff [16,128,2048,4096,32768] [1,2,4,8,32,64,256,512,1024,8192,16384] s30C1 s30K1
  have l3:=lSF2 s30d3 0 [] (dH s30P 2 4 [45233]) c (LN0 true s30T 2)
  have n3:9=s30d3.length:=by decide +kernel
  have l4:=lSF2 s30d4 9 s30x3 (dH s30P 42 50 [0x122013410561010b278b3010110b4b510b69ab7010110b8b9]) c l3 n3
  have n4:12=s30d4.length:=by decide +kernel
  have l5:=lSF2 s30d5 12 s30x4 (dH s30P 24 31 [0x234567890e110ababbbc0e110e010e0]) c l4 n4
  exact lSr2 s30B l5

def s31T:=0x8890b8b08890b8b0
def s31R:=[0,1,2,3,4]
def s31E:=[(0,6,7),(1,4,6),(2,0,4),(3,3,11),(4,5,21)]
theorem s31B:bOK s31T s31R s31E=true:=by decide +kernel
def s31Z:=[(15728880,4,[4,1,0],true),(65280,3,[0,2,1],false),(4294901760,6,[0,1,2,3],false),(2576980377,4,[0,2,3,4],false),(2863289685,6,[0,1,2,3],false),(4042260480,4,[3,0,1],true),(2863311530,4,[1,2,3,4],false)]
def s31C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(2,[(0,0,1),(1,0,1)]),(4,[(0,0,1)]),(5,[]),(2,[(2,0,1),(3,4,2)]),(2,[(2,0,1),(1,4,3)]),(0,[(3,1,0)]),(2,[(3,0,1),(3,4,2)]),(6,[]),(2,[(3,0,1),(1,4,3)]),(2,[(0,0,1)]),(2,[(0,0,2),(1,4,3)]),(2,[(0,1,2),(1,4,3)]),(2,[(2,0,1)]),(2,[(1,0,1)]),(4,[]),(2,[(3,0,1)]),(2,[(1,0,3)]),(2,[(2,0,3)]),(2,[(1,1,3)]),(2,[(2,1,3)])]
def s31t:Tb:=(s31C.map (mC true s31Z),[],[[]],[4,5,7,11,12,13,15,20,23,27,31],[0,1,2,3,6,8,9,10,14,16,17,18,19,21,22,24,25,26,28,29,30])
def s31C1:=t16 s31t.cuts
def s31K1:=t16 (s31t.kws.map mK)
def s31P:=[[0,1,2,11,6,9,24,3,13,37,25,27,10,30,31,32],[33,34,35,38,26,28,29,36,16,71,5,41,19,79,8,12],[15,39,17,40,46,47,48,49,18,53,54,55,56,61,62,65],[76,80,4,7,14,42,43,44,45,50,51,52,57,58,59,60],[63,64,66,67,20,68,69,21,70,72,73,74,75,77,78,81],[22,82,83,23,84,85,86,87]]
def s31d3:=mD WD WP 5 9 [56571669317]
def s31x3:=t16 s31d3
def s31d4:=mD WD WP 88 18 [0xbe12fbd45fd1e701235be12f2b45d2bec6390f401ce350fd1e8f4019f0f0b0c812f2b45f0f0f7a235f0ff7b0ad201f2b45d50f7c135fd1e901345d201f589d20,0xf7c1350f7c12fd1ea5]
def s31x4:=t16 s31d4
def s31d5:=mD WD WP 316 120 [0xdbbe12345fbe0b0f57b1f41be01235f41b0be1f032345bec61ad5beb0be123f117f04be1237be0cbad2be0af0fbe01235be01ce9f0f01f03901f67234501f03c,0xe235fd14c01234501f68adb012fbd7b1db01fd15629db0cb237dbd20adbf0f01235db01ce90f40123450f4019012fbf9c8c61239f04c8b0f0fc801235c801ce9,0x1f7a2345f7b01ac6012f2b7b1d2c60139f0fc60123501f542345f9001af0fd5012350f9612345fd1eb0b001fd1eca0fd15a1af940b0d20cb190cb12f5870b0f,0xd15b0cb1235fd15b0af0f0cbb0f8c012345fd15cd201235fd15cb0d2f0fb1fd1ed012345fd1eeb10123fc05f0f0fd1ef1235f0ffd15d0af0f0f7cab1]
def s31x5:=t16 s31d5
def s31d6:=mD WD WP 61 88 [0xbe01234501f03adb01ac8b1c6b1d5b10123f117f04012370cbb0d20b00123fd1f07f1201237f0f0123501cea]
def s31x6:=t16 s31d6
def s31d7:=mD WD WP 6 6 [74565]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31L:Lw true s31R s31T 8:=by
  have z:∀ s∈s31Z,SP true s31R s31T s:=zS 4 s31B s1B s1L (zS 8 s31B s4B s4L (zS 16 s31B s29B s29L (zE 0 1 s31B s16B s16L (zE 0 4 s31B s30B s30L (zS 20 s31B s18B s18L (zS 1 s31B s3B s3L (zN)))))))
  have tp:TP true s31R s31T s31t:=mTP2 z
  have c:=mDC2 s31B tp 24 2097151 11 21 2097152 (oL [4398048608257,35184388866056,281475110928448,1073742336]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffffff]) [16,32,128,2048,4096,8192,32768,1048576,8388608,134217728,2147483648] [1,2,4,8,64,256,512,1024,16384,65536,131072,262144,524288,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824] s31C1 s31K1
  have l3:=lSF2 s31d3 0 [] (dH s31P 0 0 []) c (LN0 true s31T 2)
  have n3:1=s31d3.length:=by decide +kernel
  have l4:=lSF2 s31d4 1 s31x3 (dH s31P 4 4 [26118]) c l3 n3
  have n4:16=s31d4.length:=by decide +kernel
  have l5:=lSF2 s31d5 16 s31x4 (dH s31P 177 95 [0x6102112e011a7d70b9b0bf00b0bf411010d86067c311c31e00e0151012bab137bbb1b1b2c411c400b3084b215410ba100b4b121b50b9b30e0b6d910011b1b6b,0xb4b51500121b72101123010bc12110990c510900c510021521144152124b8141412b81211551e054b72211c654b811]) c l4 n4
  have n5:64=s31d5.length:=by decide +kernel
  have l6:=lSF2 s31d6 64 s31x5 (dH s31P 382 43 [0x6bd33a00b90110182e0b01ba3bb63b2b3b4b58bfb6b78bc983bb3e1bd3c7b8c600301101221c8c76833c000da0db1dc1dd0012216377c9cabdcbccbd3e08330e,0x3dedf031f001300132e031cd3377ce33cfc13c1d0d1c100af01c0f02300f030f040e11221b2ce0e030e0d24d30e13f053f0630e21221b3330e24d400b430010,0xe11f0711f08f0910e61e0cd1e021001f0a1f0b0e1101e1b5cf010010f0c10e21a3f0d3b6c900be00f0e0f0f0e1142e0f101f110e0be004d500c033f1200be0e2,0xf131c224221b7cad20be0e24d60e21f141130010e0f1510e61e331f160e3101e021e0f17100100f1810e211f191f1a2e01c241f1bf1c1e1bcb8cbd0d344d4511,0x5d544d6511551149c8ccd114410e514e01c20e620e6]) c l5 n5
  have n6:14=s31d6.length:=by decide +kernel
  have l7:=lSF2 s31d7 14 s31x6 (dH s31P 37 51 [0x6ab9b0ba00bb0b2b302e1b400b50b6b702e2bc0e12902200202]) c l6 n6
  exact lSr2 s31B l7

def s32T:=0x8e8e8e8e8e8e8e8e
def s32R:=[0,1,2]
def s32E:=[(0,0,1),(1,0,2),(2,1,5)]
theorem s32B:bOK s32T s32R s32E=true:=by decide +kernel
def s32Z:List SD:=[]
def s32C:List (Nat×List (Nat×Nat×Nat)):=[]
def s32t:Tb:=(s32C.map (mC true s32Z),[],[[]],[1,2,3,7],[0,4,5,6])
def s32C1:=t16 s32t.cuts
def s32K1:=t16 (s32t.kws.map mK)
def s32P:List (List Nat):=[]
def s32d3:=mD WD WP 4 4 [293]
set_option maxHeartbeats 0 in
theorem s32L:Lw true s32R s32T 4:=by
  have z:∀ s∈s32Z,SP true s32R s32T s:=zN
  have tp:TP true s32R s32T s32t:=mTP2 z
  have c:=mDC2 s32B tp 0 15 4 4 16 4369 65535 [2,4,8,128] [1,16,32,64] s32C1 s32K1
  have l3:=lSF2 s32d3 0 [] (dH s32P 0 0 []) c (LN0 true s32T 2)
  exact lSr2 s32B l3

def s33T:=0x82ca82ca82ca82ca
def s33R:=[0,1,2,3]
def s33E:=[(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
theorem s33B:bOK s33T s33R s33E=true:=by decide +kernel
def s33Z:=[(65280,4,[0,1,2],false),(255,3,[1,0,2],false),(43690,4,[3,2,1],true),(52428,4,[0,2,3],false)]
def s33C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(0,[(0,0,1)]),(2,[(2,2,0)]),(2,[(3,1,0)]),(0,[(2,0,2)]),(0,[(2,0,1)]),(2,[(0,2,0)]),(0,[(0,0,2)])]
def s33t:Tb:=(s33C.map (mC true s33Z),[],[[]],[1,3,6,7,9,15],[0,2,4,5,8,10,11,12,13,14])
def s33C1:=t16 s33t.cuts
def s33K1:=t16 (s33t.kws.map mK)
def s33P:=[[0,1,3,2,11,12,13,18,15,19,4,16,17,21,23,9],[37,5,14,7,20,22,24,25,8,26,10,28,29,30,31,32],[38,39,6,27,33,34,35,36,40,41,42,43,44,45,46,47],[48,49,50]]
def s33d2:=mD WD WP 8 17 [0xcbfd15e5fc1cbdc5]
def s33x2:=t16 s33d2
def s33d3:=mD WD WP 69 125 [0xf0abecb35f12f0abe25f0af551afd1f10b0c60cbdc501fd15e25fd1f201a0fbcdcaf0a0cbdc50fd1f32350cbf97a0cbdcf975f6b0cbdc5fc11235fc1dc125]
def s33x3:=t16 s33d3
def s33d4:=mD WD WP 181 52 [0xfbe01235012fd1f49fd1f50129f57b1f0abeb0be0cbaf12be025f0ac61235f7b0b0c6012f2b5f55c60125f55b0c60cb135f4ac60ac60dc125f12c60a0fbc1235,0xf0af01b0f0a0cb19f0af4a0af0a0dc125f12f0a0af9101235012f929f480129f94b1f4a0cba0cbdca0cbdc25fd15801235fd15fb1012f979f6b0129fd15f0dc1,0x250dc12f975f6b0dc125fd14e01235fd1f6b1fd1f7b10fd1f8b0]
def s33x4:=t16 s33d4
def s33d5:=mD WD WP 39 63 [0xbe01235c6b1f0ab1f01b10cbb0f4a0b00dcb00dc125f120b001f0d235f9301a]
def s33x5:=t16 s33d5
def s33d6:=mD WD WP 5 5 [4661]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33L:Lw true s33R s33T 7:=by
  have z:∀ s∈s33Z,SP true s33R s33T s:=zS 8 s33B s28B s28L (zS 0 s33B s4B s4L (zS 1 s33B s1B s1L (zS 2 s33B s32B s32L (zN))))
  have tp:TP true s33R s33T s33t:=mTP2 z
  have c:=mDC2 s33B tp 11 1023 6 10 1024 0x4010040100401 0xfffffffffffffff [2,8,64,128,512,32768] [1,4,16,32,256,1024,2048,4096,8192,16384] s33C1 s33K1
  have l2:=lSF2 s33d2 0 [] (dH s33P 0 0 []) c (LN0 true s33T 1)
  have n2:2=s33d2.length:=by decide +kernel
  have l3:=lSF2 s33d3 2 s33x2 (dH s33P 4 4 [17493]) c l2 n2
  have n3:15=s33d3.length:=by decide +kernel
  have l4:=lSF2 s33d4 15 s33x3 (dH s33P 93 114 [0x1310224534a1aa22b6506101061b711c76338b018b1070b84932279501b9210e1b2890022bab301e0bdb2013bb1e0bdba02b4bc021b301101]) c l3 n3
  have n4:40=s33d4.length:=by decide +kernel
  have l5:=lSF2 s33d5 40 s33x4 (dH s33P 229 51 [0x23e0456b71001332338b02e1ab1734229331b90e0b21ba3373b3bbbcbebfbf73622c83310018373e0c03c1c2c3c4b8b800121c91ca1cb103c00e01101043cc3b,0x2b3c1b52e0100122b522c5c622633cdb52e01001bbc2b52e213ce11001001cf1d010c520e2110011b4d112e1bcb4c3b40e01d21d32c62e10e320e12b12e1beb,0x6c4b62e113d411012d5110e010e11131d6121d70010011010e0]) c l4 n4
  have n5:11=s33d5.length:=by decide +kernel
  have l6:=lSF2 s33d6 11 s33x5 (dH s33P 26 31 [0x43235363b700382b02b170092b900b2]) c l5 n5
  exact lSr2 s33B l6

def s34T:=0x8780f7a08780f7a0
def s34R:=[0,1,2,3,4]
def s34E:=[(0,4,5),(1,9,11),(2,1,5),(3,0,8),(4,5,21)]
theorem s34B:bOK s34T s34R s34E=true:=by decide +kernel
def s34Z:=[(2852170240,4,[4,1,2],true),(3422604288,4,[4,0,2],true),(2863267840,4,[1,2,3],false),(3425946675,7,[1,2,0,4],false)]
def s34C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s34t:Tb:=(s34C.map (mC true s34Z),[],[[]],[5,7,8,9,10,12,13,14,15,23,24,25,26,31],[0,1,2,3,4,6,11,16,17,18,19,20,21,22,27,28,29,30])
def s34C1:=t16 s34t.cuts
def s34K1:=t16 (s34t.kws.map mK)
def s34P:=[[0,1,2,3]]
def s34d6:=mD WD WP 6 6 [74565]
set_option maxHeartbeats 0 in
theorem s34L:Lw true s34R s34T 7:=by
  have z:∀ s∈s34Z,SP true s34R s34T s:=zS 9 s34B s1B s1L (zS 10 s34B s1B s1L (zS 17 s34B s2B s2L (zE 1 3 s34B s33B s33L (zN))))
  have tp:TP true s34R s34T s34t:=mTP2 z
  have c:=mDC2 s34B tp 4 262143 14 18 262144 (oL [0x40001000040001,281476050456576,4398063288384,0x40001000040001]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) [32,128,256,512,1024,4096,8192,16384,32768,8388608,16777216,33554432,67108864,2147483648] [1,2,4,8,16,64,2048,65536,131072,262144,524288,1048576,2097152,4194304,134217728,268435456,536870912,1073741824] s34C1 s34K1
  have l6:=lSF2 s34d6 0 [] (dH s34P 16 25 [0xef001e10e11e10e1232e10e1]) c (LN0 true s34T 5)
  exact lSr2 s34B l6

def s35T:=0x88a2ccaa88a2ccaa
def s35R:=[0,1,2,3,4]
def s35E:=[(0,0,1),(1,8,10),(2,19,23),(3,1,9),(4,3,19)]
theorem s35B:bOK s35T s35R s35E=true:=by decide +kernel
def s35Z:=[(252645135,7,[0,1,3,4],false)]
def s35C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s35t:Tb:=(s35C.map (mC true s35Z),[],[[]],[1,3,5,7,10,11,14,15,17,21,23,27,31],[0,2,4,6,8,9,12,13,16,18,19,20,22,24,25,26,28,29,30])
def s35C1:=t16 s35t.cuts
def s35K1:=t16 (s35t.kws.map mK)
def s35P:=[[0]]
def s35d7:=mD WD WP 6 6 [74565]
set_option maxHeartbeats 0 in
theorem s35L:Lw true s35R s35T 8:=by
  have z:∀ s∈s35Z,SP true s35R s35T s:=zS 0 s35B s33B s33L (zN)
  have tp:TP true s35R s35T s35t:=mTP2 z
  have c:=mDC2 s35B tp 1 524287 13 19 524288 (oL [0x200004000080001,0x40000800010000,0x8000100002000,281475513582592]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,127]) [2,8,32,128,1024,2048,16384,32768,131072,2097152,8388608,134217728,2147483648] [1,4,16,64,256,512,4096,8192,65536,262144,524288,1048576,4194304,16777216,33554432,67108864,268435456,536870912,1073741824] s35C1 s35K1
  have l7:=lSF2 s35d7 0 [] (dH s35P 2 5 [61186]) c (LN0 true s35T 6)
  exact lSr2 s35B l7

def s36T:=0x8898b8b88898b8b8
def s36R:=[0,1,2,3,4]
def s36E:=[(0,2,3),(1,1,3),(2,0,4),(3,20,28),(4,5,21)]
theorem s36B:bOK s36T s36R s36E=true:=by decide +kernel
def s36Z:=[(15728880,4,[4,1,0],true)]
def s36C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s36t:Tb:=(s36C.map (mC true s36Z),[],[[]],[3,4,5,7,11,12,13,15,19,20,23,27,31],[0,1,2,6,8,9,10,14,16,17,18,21,22,24,25,26,28,29,30])
def s36C1:=t16 s36t.cuts
def s36K1:=t16 (s36t.kws.map mK)
def s36P:=[[0]]
def s36d5:=mD WD WP 6 6 [74565]
set_option maxHeartbeats 0 in
theorem s36L:Lw true s36R s36T 6:=by
  have z:∀ s∈s36Z,SP true s36R s36T s:=zS 4 s36B s1B s1L (zN)
  have tp:TP true s36R s36T s36t:=mTP2 z
  have c:=mDC2 s36B tp 1 524287 13 19 524288 (oL [0x200004000080001,0x40000800010000,0x8000100002000,281475513582592]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,127]) [8,16,32,128,2048,4096,8192,32768,524288,1048576,8388608,134217728,2147483648] [1,2,4,64,256,512,1024,16384,65536,131072,262144,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824] s36C1 s36K1
  have l5:=lSF2 s36d5 0 [] (dH s36P 2 3 [235]) c (LN0 true s36T 4)
  exact lSr2 s36B l5

def s37T:=0x88a8dcf088a8dcf0
def s37R:=[0,1,2,3,4]
def s37E:=[(0,12,13),(1,8,10),(2,0,4),(3,2,10),(4,3,19)]
theorem s37B:bOK s37T s37R s37E=true:=by decide +kernel
def s37Z:=[(808464432,3,[3,4,0],true),(43690,3,[1,2,3],false),(202116108,3,[0,3,4],false),(13369548,3,[0,2,4],false),(4278255360,4,[1,0,2,4],false)]
def s37C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s37t:Tb:=(s37C.map (mC true s37Z),[],[[]],[4,5,6,7,10,11,12,14,15,19,21,23,27,31],[0,1,2,3,8,9,13,16,17,18,20,22,24,25,26,28,29,30])
def s37C1:=t16 s37t.cuts
def s37K1:=t16 (s37t.kws.map mK)
def s37P:=[[0,1,2,3,4]]
def s37d6:=mD WD WP 6 6 [74565]
set_option maxHeartbeats 0 in
theorem s37L:Lw true s37R s37T 7:=by
  have z:∀ s∈s37Z,SP true s37R s37T s:=zS 4 s37B s4B s4L (zS 1 s37B s4B s4L (zS 2 s37B s4B s4L (zS 2 s37B s4B s4L (zS 8 s37B s10B s10L (zN)))))
  have tp:TP true s37R s37T s37t:=mTP2 z
  have c:=mDC2 s37B tp 5 262143 14 18 262144 (oL [0x40001000040001,281476050456576,4398063288384,0x40001000040001]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) [16,32,64,128,1024,2048,4096,16384,32768,524288,2097152,8388608,134217728,2147483648] [1,2,4,8,256,512,8192,65536,131072,262144,1048576,4194304,16777216,33554432,67108864,268435456,536870912,1073741824] s37C1 s37K1
  have l6:=lSF2 s37d6 0 [] (dH s37P 34 36 [0x12020013141e20e22020201202010201431]) c (LN0 true s37T 5)
  exact lSr2 s37B l6

def s38T:=0x98f098f098f098f0
def s38R:=[0,1,2,3]
def s38E:=[(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
theorem s38B:bOK s38T s38R s38E=true:=by decide +kernel
def s38Z:=[(43690,3,[1,2,3],false),(52428,3,[0,2,3],false),(61680,4,[3,0,1],true),(65280,4,[0,1,2],false)]
def s38C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s38t:Tb:=(s38C.map (mC true s38Z),[],[[]],[4,5,6,7,11,12,15],[0,1,2,3,8,9,10,13,14])
def s38C1:=t16 s38t.cuts
def s38K1:=t16 (s38t.kws.map mK)
def s38P:=[[2,3,0,1,4]]
def s38d4:=mD WD WP 6 7 [199234101]
def s38x4:=t16 s38d4
def s38d5:=mD WD WP 5 5 [4661]
set_option maxHeartbeats 0 in
theorem s38L:Lw true s38R s38T 6:=by
  have z:∀ s∈s38Z,SP true s38R s38T s:=zS 1 s38B s4B s4L (zS 2 s38B s4B s4L (zS 4 s38B s12B s12L (zS 8 s38B s2B s2L (zN))))
  have tp:TP true s38R s38T s38t:=mTP2 z
  have c:=mDC2 s38B tp 4 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) [16,32,64,128,2048,4096,32768] [1,2,4,8,256,512,1024,8192,16384] s38C1 s38K1
  have l4:=lSF2 s38d4 0 [] (dH s38P 1 1 [2]) c (LN0 true s38T 3)
  have n4:1=s38d4.length:=by decide +kernel
  have l5:=lSF2 s38d5 1 s38x4 (dH s38P 26 27 [0x4232020211212103031131310e1]) c l4 n4
  exact lSr2 s38B l5

def s39T:=0x8898f8f08898f8f0
def s39R:=[0,1,2,3,4]
def s39E:=[(0,10,11),(1,9,11),(2,0,4),(3,3,11),(4,3,19)]
theorem s39B:bOK s39T s39R s39E=true:=by decide +kernel
def s39Z:=[(16711935,6,[0,1,2,4],false),(2857740885,5,[0,1,2,4],false),(4042260480,4,[3,0,1],true),(2576980377,5,[0,2,3,4],false),(11141290,3,[1,2,4],false),(13369548,3,[0,2,4],false)]
def s39C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,1,3)]),(0,[(0,0,3)]),(1,[]),(2,[]),(3,[]),(4,[]),(0,[(0,0,3),(3,4,2)]),(2,[(1,1,0)]),(0,[(0,1,3),(3,4,2)]),(2,[(1,2,0)]),(0,[(0,0,1)]),(5,[]),(0,[(0,0,2)]),(0,[(0,1,2)]),(0,[])]
def s39t:Tb:=(s39C.map (mC true s39Z),[],[[]],[4,5,6,7,11,12,13,14,15,19,20,23,27,31],[0,1,2,3,8,9,10,16,17,18,21,22,24,25,26,28,29,30])
def s39C1:=t16 s39t.cuts
def s39K1:=t16 (s39t.kws.map mK)
def s39P:=[[3,0,4,5,11,1,17,15,10,14,16,2,19,20,21,22],[23,24,18,25,26,33,34,27,28,29,30,31,32,7,35,9],[13,38,39,12,6,8,36,37,40,41,42,43,44,45,46,47],[48,49,50,51,52,53,54,55,56,57,58,59]]
def s39d3:=mD WD WP 13 28 [0xbe2fd16045fd161be3abe2fd162a]
def s39x3:=t16 s39d3
def s39d4:=mD WD WP 103 44 [0xfd1f901235fd1fa01345bef672abef8fb0be12f2b9f5abe139be12f209be02f589f59be039be02f7d9012fd1609fd1610139012fd1629db02f589dbf59039db0,0x2f7d9c812f2b9c8f5a139c812f209f5a01af5901f7d9]
def s39x4:=t16 s39d4
def s39d5:=mD WD WP 175 37 [0xfbe012345f57b1fd1fbb1f41b1bef03abec61b0d5beb0becab0d3beb0be0cbad2be0abe0cfaf0fbe0a01f67a01f8fa01f68a012fbd701fd1fc239db0cbadb0cf,0xa0f401a012fbf70fd1631239c8c6b0c8cab0f7b0b0c6012f2b7b1f9001239f21b1f5aca019f5ab0ca012f209b1f3401239f94b10cb12f5870b0f8c01239fd1fd,0xb1f590cf19f590a0cf12f7d90b0fd15d01239]
def s39x5:=t16 s39d5
def s39d6:=mD WD WP 37 60 [0xbe01234501f03adb01ac8b1c6b1d5b1cab1d3b10cbb0d20b00cfb0f0f0b0]
def s39x6:=t16 s39d6
def s39d7:=mD WD WP 6 6 [74565]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39L:Lw true s39R s39T 8:=by
  have z:∀ s∈s39Z,SP true s39R s39T s:=zS 0 s39B s38B s38L (zE 0 3 s39B s13B s13L (zS 20 s39B s18B s18L (zE 0 1 s39B s0B s0L (zS 1 s39B s4B s4L (zS 2 s39B s4B s4L (zN))))))
  have tp:TP true s39R s39T s39t:=mTP2 z
  have c:=mDC2 s39B tp 15 262143 14 18 262144 (oL [0x40001000040001,281476050456576,4398063288384,0x40001000040001]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) [16,32,64,128,2048,4096,8192,16384,32768,524288,1048576,8388608,134217728,2147483648] [1,2,4,8,256,512,1024,65536,131072,262144,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824] s39C1 s39K1
  have l3:=lSF2 s39d3 0 [] (dH s39P 0 0 []) c (LN0 true s39T 2)
  have n3:3=s39d3.length:=by decide +kernel
  have l4:=lSF2 s39d4 3 s39x3 (dH s39P 8 8 [2053613077]) c l3 n3
  have n4:21=s39d4.length:=by decide +kernel
  have l5:=lSF2 s39d5 21 s39x4 (dH s39P 91 7 [0xb01070ab012263e0b7302b1302b2b3302b4302b5b636b81b70b9bc122bd1bebf22c05c1ba1b1c00bbc900b2c1c2bb1b3ba55c2c21b4bd0c3ca00b5bec4c31b6b,252822724]) c l4 n4
  have n5:45=s39d5.length:=by decide +kernel
  have l6:=lSF2 s39d6 45 s39x5 (dH s39P 281 115 [0x2e1700a18b01600b734b122b2b388b4b5b6b888b9bc34b12e3bd0031331be0032823200bf124c0b0211200c12e1ba4e0bb42328200c3123cb2211200cc2e1c63,0xe0c7300742cd301cec8cfb0c8110e1b2c60e0300243d03013310e1b3330e4642d10e2d20d31d45d5551130b4c700550e030e1243d60e1133135b53003e00e073,0xd72b6ba00401d8c5d9c5c5110e44233da004014410e1b8440e263db2b9bb0e4dc0dd1de1df1e140e0110e0400233f000e3144141bc4004e00e0]) c l5 n5
  have n6:12=s39d6.length:=by decide +kernel
  have l7:=lSF2 s39d7 12 s39x6 (dH s39P 38 48 [0x7a6b7b100b21991b300b4b500b61991b800b910910e11019]) c l6 n6
  exact lSr2 s39B l7

def rT:=0xffba333000f07070
def rR:=[0,1,2,3,4,5]
def rE:=[(0,6,7),(1,5,7),(2,0,4),(3,20,28),(4,7,23),(5,6,38)]
theorem rB:bOK rT rR rE=true:=by decide +kernel
def rZ:=[(0x2222222222222222,5,[5,2,3,4],false),(0x5050000050500000,4,[1,3,5],true),(0x4400440044004400,4,[4,5,2],false),(0xaa00aa00aa00aa,4,[4,2,5,1],false),(0xaaaaaaaa55555555,8,[4,0,2,3,1],false),(93458488382720,3,[2,5,1],false),(0x5000500050005000,4,[1,4,5],true),(0xaaaa5555aaaa5555,8,[0,5,2,3,1],false),(0xf0f0f0f00000000,4,[4,3,0,1],false),(2694881440,3,[3,1,4],true),(0xcc00cc00cc00cc,5,[4,0,2,5],false),(0xaaaaaaaaaaaaaaaa,7,[4,5,2,3,1],false),(0xff00ff00ff00ff,7,[4,0,2,5,1],false),(0x5555555500000000,4,[3,4,2,1],false),(0x4444000044440000,4,[3,5,2],false),(0xff000000ff0000,4,[0,2,5,1],false),(0xc0c0c0c0c0c0c0c0,7,[3,0,5,4],true),(0xff00ff0000ff00ff,5,[4,2,3,0,1],false),(0xc000c000c000c0,3,[5,0,4],true),(0x1111000011110000,3,[5,2,3],false),(0xffff00000000ffff,6,[4,3,2,0,1],false),(0xaa55aa55aa55aa55,8,[4,5,0,2,1],false),(0xf00ff00ff00ff00f,8,[5,4,2,0,1],false),(3233857728,3,[3,0,4],true),(0xa000a000a000a000,3,[1,4,5],true),(0x5555555555555555,7,[3,4,5,2,1],false),(0xcc000000cc0000,3,[0,2,5],false),(0xf0f00f0ff0f00f0f,8,[2,5,0,3,1],false),(0xff0000ffff0000ff,6,[5,3,2,0,1],false),(0x9999999999999999,7,[4,5,2,3,0],false),(0xcc33cc33cc33cc33,8,[4,5,2,0,1],false)]
def rC:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[(0,0,1),(1,0,1),(0,3,6)]),(2,[(2,2,0)]),(4,[(2,0,1)]),(4,[(3,0,1)]),(5,[]),(6,[]),(7,[(1,0,1)]),(7,[(3,0,1)]),(8,[]),(9,[]),(10,[]),(7,[(0,4,1),(3,5,2)]),(4,[(0,4,1),(2,3,0)]),(6,[(2,0,1)]),(11,[(2,2,0),(1,5,1)]),(12,[(0,1,0),(2,4,5)]),(1,[(2,0,1)]),(10,[(0,1,0)]),(7,[(1,0,1),(3,3,5)]),(13,[]),(6,[(0,0,2)]),(1,[(3,0,2)]),(12,[(2,1,0),(3,5,3)]),(1,[(0,0,2)]),(11,[(2,2,3),(1,5,1)]),(14,[]),(15,[]),(16,[(2,0,2)]),(16,[(0,3,2)]),(16,[(2,3,2)]),(16,[(3,0,3)]),(16,[(0,0,3)]),(17,[]),(16,[(0,0,3),(2,4,2)]),(12,[(0,4,3),(3,5,2)]),(2,[(2,2,1)]),(16,[(0,0,3),(3,4,2)]),(16,[(0,0,3),(1,2,4)]),(14,[(3,1,2)]),(18,[]),(12,[(2,0,3),(3,5,4)]),(6,[(1,0,1)]),(11,[(2,0,1),(1,5,4)]),(4,[(2,0,1),(3,5,4)]),(16,[(2,3,2),(1,4,1)]),(19,[]),(4,[(1,0,1),(3,3,5)]),(20,[(0,1,0)]),(20,[(3,1,0)]),(11,[(1,0,1),(3,3,5)]),(21,[(2,0,1),(3,5,4)]),(22,[(2,2,0)]),(16,[(1,1,2)]),(4,[(0,0,1)]),(23,[]),(22,[(2,2,1)]),(24,[]),(25,[(0,4,2)]),(12,[(0,1,2),(1,5,3)]),(12,[(0,1,2),(3,5,3)]),(12,[(0,1,2)]),(11,[(0,2,0)]),(11,[(2,2,0)]),(12,[(0,1,0)]),(12,[(0,1,3)]),(16,[(1,1,0),(0,4,3)]),(11,[(1,4,0)]),(7,[(2,4,0)]),(11,[(2,0,1)]),(11,[(1,0,1)]),(16,[(2,1,0),(1,1,2)]),(16,[(0,1,3),(1,1,2)]),(16,[(0,1,3),(1,4,2)]),(26,[]),(4,[(0,3,1)]),(4,[(0,3,0)]),(12,[(2,1,3)]),(12,[(0,0,3)]),(12,[(2,0,3)]),(16,[(3,1,2),(3,4,3)]),(16,[(0,0,2)]),(16,[]),(16,[(0,0,2),(3,4,3)]),(16,[(1,0,2),(0,3,4)]),(16,[(2,0,2),(3,4,3)]),(16,[(3,0,2),(3,4,3)]),(16,[(1,0,2)]),(16,[(1,3,2)]),(16,[(3,2,0),(3,0,3)]),(16,[(0,0,3),(2,1,4)]),(16,[(3,0,3),(1,4,2)]),(12,[]),(22,[(0,2,0)]),(22,[(3,1,0)]),(20,[]),(27,[(3,3,1)]),(27,[(0,0,1)]),(4,[(2,1,2)]),(12,[(0,2,3)]),(27,[(2,0,1)]),(4,[(1,1,2)]),(12,[(2,2,3)]),(10,[(2,2,3)]),(28,[]),(21,[]),(12,[(2,0,3),(3,5,1)]),(29,[]),(7,[(0,0,1)]),(25,[]),(11,[]),(16,[(3,1,2)]),(16,[(0,1,3)]),(16,[(2,1,2)]),(16,[(0,1,2)]),(16,[(2,1,0)]),(16,[(0,1,0)]),(16,[(1,1,0)]),(12,[(2,1,0)]),(16,[(1,1,3)]),(4,[]),(16,[(2,1,3)]),(7,[]),(12,[(0,2,0)]),(16,[(3,0,2)]),(16,[(3,3,2)]),(27,[]),(30,[]),(16,[(1,0,3)]),(16,[(2,0,3)]),(27,[(0,0,3)]),(27,[(2,0,3)]),(16,[(0,0,3),(1,1,4)]),(16,[(0,0,3),(3,0,2)]),(16,[(3,0,3),(0,0,2)]),(16,[(0,0,2),(1,1,4)]),(16,[(0,0,2),(2,1,4)]),(16,[(1,3,2),(0,0,4)]),(16,[(1,3,2),(3,0,4)]),(4,[(1,0,1)]),(16,[(2,3,2),(3,4,1)]),(16,[(3,3,2),(3,4,1)]),(22,[])]
def rt:Tb:=(rC.map (mC true rZ),[],[[]],[4,5,6,12,13,14,20,21,22,23,36,37,40,41,44,45,49,51,52,53,55,56,57,58,59,60,61,62,63],[0,1,2,3,7,8,9,10,11,15,16,17,18,19,24,25,26,27,28,29,30,31,32,33,34,35,38,39,42,43,46,47,48,50,54])
def rC1:=t16 rt.cuts
def rK1:=t16 (rt.kws.map mK)
def rP:=[[1,0,2,8,12,9,13,3,14,29,31,30,95,33,23,27],[113,5,32,85,112,58,49,35,6,39,81,56,60,10,98,43],[82,38,17,48,7,84,20,34,72,77,61,108,42,105,44,114],[102,24,55,67,90,11,91,59,41,65,127,19,73,129,66,100],[115,128,130,118,145,15,180,96,121,146,167,25,182,68,18,152],[153,156,157,159,161,179,181,183,69,691,1441,1472,151,158,160,164],[165,166,169,173,175,185,37,192,447,99,525,720,119,124,126,131],[132,154,155,168,170,172,177,178,186,188,194,198,199,200,219,242],[360,361,370,372,377,86,418,87,88,423,452,459,475,517,609,619],[627,673,692,700,701,717,718,764,134,147,148,149,162,163,171,176],[184,36,189,217,218,228,241,251,265,266,267,270,271,272,276,311],[323,351,352,365,366,375,396,400,401,411,412,419,425,427,430,435],[449,450,451,453,455,476,493,496,497,507,518,530,547,549,553,574],[607,635,638,646,653,654,676,721,724,1065,1572,150,174,187,193,195],[46,196,197,206,207,221,226,227,236,240,243,244,245,250,252,253],[254,255,261,264,268,78,273,274,282,290,291,298,300,301,303,304],[305,307,310,315,317,318,322,326,329,331,339]]
def rd4:=mD WD WP 6 10 [802050671717]
def rx4:=t16 rd4
def rd5:=mD WD WP 294 16 [0xba01fc2465fd1fe123c97f1023c96f5b5f351b0023fd1ff465f35c61f36c97f10023fc37bd2b5f2047ba1f2046d65f9812f20465fc4ba1aba01fc59fc6f2c2b5,0x37f07fc6f2c29baf2c1347c3b1fd200bd2afd201b1ca23f999bacabd39bd23fc79c3cabd39023fd2029f6cbd2f6d9bd23f9a9fd203bd239bd23fc89f0223f999,0x23fd2049c3f5c039c003fd2059bcc003fd1647bcc0fd165037bc03fd16647bcf9b039bcf13c0037bcc003d77f37c00347baf37019012f9cd77fd20601247bb0,0x1fd1169b4d80f239c30f3839fd167f5d029fd2070f38237f0bd80afd208babb147babbf05a12fd168fd2099fd20ac3039fd20bf24029f18b1f18023fc97f0b12,0xddf4b7b72ddf4b47]
def rx5:=t16 rd5
def rd6_0:=mD WD WP 443 36 [0xba01fca465012b5fc29123f254fcb8c3f4101348123c946fcc5123c970bd23b3470bd23fcd465fd20c01237baf7e019be123c96f395f5ebe123c965d3123fd16,0x948c3d3be137c7123fce7bac7be1370c123fce7be023f6e7babe0c137fd20d0129bcc3c809bcf13c80238012b5fd16a48123c946f5b5123c970f9d23fcf4650f,0x9d2b537d802346f5b5fd20e0123465c30134f5b5d8f5f023465f10c623c98f35c61ac6123c96f395f3a23f1146f4c5f0cf1023c965f0c123c96f3950123c96f2,0xd50123fd20f465d0f10023c980123fd21048f100b92370123fc37f100b923c980123c9fc38b4f1002348fd2110123c98b4f100ab4f35019023f7f46f395f10f3,0x5023465f1002346f395f10f5e023465f10023c96c55c2f10023c965fd16b0134801df23c97023c9f7f6f395f5e023c9f7f65f10f35023c98f10023c96f395f10,0xf5e023c9650123c96fd2125f35012f36c965]
def rd6_1:=mD WD WP 373 102 [0x123c96fd2135fd16b013c96501fd2142a012ddc96f395fd215012901fd21623c965fd217012348bd23fd11b7bd23f4d9fd2181239f04f9ebdb0f04bdb9af04b,0xd23b37f21b92f6f37baf2109f08f2102ac3f2109bd23f20912b5f2046d65ba01f20465012b5fc59d802346f9f5fd2190123465f2ebdaf80f2e12345d8f2e0234,0x65baf2e019fc6f2c29fd21ab1fd21bf2c1b0fd21cb1f2c1b9af2c12b59f2c12b538f07f2c129f2c12b6347f2c123b37f9ecabd237f6cb1cabdb9acabd2b59cab,0xd2b538f07cabd29cabd2b6347cabd23b37baca1346d65f98ca123465123fc746d65c3ca139fc4baca13465fd16cc3b0bffd16d1290f3afd21d346f4c50f3a2b6,0x3480f3a2fd16e34650f3a23b370f3a2b5370f3a2b69d802346f4c5f08012348fd21e0123465d80234fa08ba01ac712fd11c348]
def rd6_2:=mD WD WP 397 104 [0xf00bac713465c7123fd16f7f00c3c71370123fd21f7c3f340137fd2200129bd23f6d7123f9a46d65012b6f9a465f60bd237c3f6001af6cf02bd29f02bd2b5912,0x3fc846d65f98f021234650123f997ba0bd137c3b10bdfd22129f9ef6c0a023fd11d4fd17080bd2b5fd11d480bd23fd22270bdfd223237c4f6c0bd270bdfd2242,0x370bd23f4e70bd234f4250bd23f81450bd2f264650bd2f3690bd234f2d50bd234f705f0e0bd234650bd23f9970b0ba0bd39bb0bd2b590bd234f1c5f1d0bd2345,0xbdfd22523465c40bd2b67c30bd37f130bd2ab20bd2b6345fd2260bd234650bd23d770bd23f197bf0bd23b3450bd2de34650bd2dd7d90bd29fd22701239012f3,0x6f148baf710147ba013f147f43ba0137f43bb012b57c3013f1448f430123d780123fd22848f43012de38012ddf148ba01fd0f147]
def rd6_3:=mD WD WP 407 31 [0xbafd11e013465bb012b5fd0c18012de37f5cfd11f02348f5c0f0daf5c0b9af5c02b690123fd2297c3f220137d4fd171b0d4c70134f2d5bac70134fd1205bac70,0x13fd12145babbc701465f0b0dc1238ccfd122123480fd122b7af0bf12012380fd22a12348012fd22b90b72b69f240cf1270cf12b6d78012f1e46f725f73012f1,0xe465ba019012f1e46f2f5f08012f1e465c3019fd22cb1f7301234f3b501234f1af725012f094fd0f265bc012f09d78f37012f0948012f094f3bf725f73012f09,0x4f3b5012f094f1af725f73012f094f1a5b2012f09b365b2cc12f0948b20b7a01234fd22d8fd123b72348fd12312fd124a0b7b0f0801234f3b5fd22e0123465ba,0x134f1a801234f1af2f5bcfd125c003465bcc003fd0f37bcfa1c0037bcc00fd1269bcfd127c009bcc00fd1729bcc00b59bcc4c009bcc00b69bcc00346d15bfbc,0xc003465bcbbb0bcc003b37b2bcc0037]
def rd6_4:=mD WD WP 380 118 [0xbc02b6f3c465bc023f6e7bcba0c1370c123f9c7bcc30c137bcf130c1238bc0c123d78f370c12348bcfd173ba09bcbabb017bcba013b38f37012b548012f9c46d,0x15bcfd174c303465012b64fd0f28bcf2401248bc012b6d78fd175bb01248bff37b0fd22ff371237f18f370afd128cc1afd1280b7acd023f6e7c001b5f3c7c001,0x3f827c001fd17637c4c0f83017f9b0c1137c0013f6e7c001fd12937c001fd2309fd177013fd0f37c001b59c0013fd2317c0013fd1647fa10134fd1788fd232c0,0x1348c0fd1650b0c4c001fd1267c0fd233137c0fd234b0c001fd2359c001fd2369013fd1669f9b0139f44c0b0bbc001b59c00134f1c5f1dc001345c4c001b6465,0xf45c0137f13c00b0b2c001b6345c0013d7465c0013f197bfc0013b345c001de3465c001dd7d9c0019c0da139c0f15b00123f82f4f7fd2370c11348]
def rd6_5:=mD WD WP 364 105 [0x12b6f824650123fd23870123d7f4f8c3f3101348fd239023f6e7f9b01abb01290c11fd116370b0babb0c119ba01f8470123fd23a90b72fd23b37f85ba09f850,0x2346fd12a5f85fa2023465bafa2019012b6fa37f0512346f425d401fd179465b4d4fd17a139b4d4f05a0b7fd23c29123f1b46fa45012fd23d3465f86f50290f5,0x2b6af16123f1b712f26f277d802f269f0801b012f26f1b712f26fd23e9cc12f2690b7b0cc12f3690b7b0fd12bf3d239fd12b12fd12ca0f3db0fd17b0f3d290f,0x3d23b370f3d2b537c40f3d290f3d2b69bb0f3d29123f2746f2d5d80239f08012348123f1b468d80234f7065d0d8023b38fd12d012b548fd23ffd12d1237fd240,0x123b3fd12e812f6ffd17c48fd2410b9239b401b5f237b40f38b937b4d80ab4013fd0d77b401fd12f3712fd130f237f0e12fd13039]
def rd6_6:=mD WD WP 357 100 [0xc3f0e0134650f38fa5290123fd24270123fa6f46801fa73f23480123fd2437d80b92f23712f279d802a12f1ba012b6fa690123fd2447fd1670b9237f5d0f38a0,0x123d7f46801234fd2458fd131f0e0f38238c2b10f382b6348bf0f38290123fd2467f0e123f1b7fd132013fd0d77bb0129f180b9237fd133fd17da0123fd24790,0x123fd2487b4fd24902370123fd24a70f502f8737f16123fd17e70123fd24b7b4f18023712f274f288d912f27471df23afd24c1237f44b7b0f29d80b0d8023b36,0xc55d8d902465d8da239d80dfb0b2c2d80238d8f152348ba0134fd24d5ba013fd24e45ba0fd24f13465babb0fd17f17ba0fd250137bafd2510abafd252b0babb0,0xfd18017ba0fd253137bafd254abafd255b0ba0fd256aba013fa37ba0fd2571347babbfd258017c2babbaf3eba0137bad9017]
def rd6_7:=mD WD WP 327 48 [0xbacc13465badab0ba0b7b0ba0b79ba01f2a9baf05139baf15b0f0512346f2f5d9f08012465fa8f081237f18f080af08da1af080b7abbfd1810127bbf0512b57b,0xb012fd1827f0b012b5380b723fd25948c20b72b5380b7234f1c80123fc948012fd16870b723f479c4cc12b67c40b7af0bc4012380b7fd25a2348c4f610b72712,0xf1b4f2881f7423f1b47d9129b2f3223ab2b7b01dfb0f45b7237c30fd25b1ac30fd25cac3013fd25d7c3fd25e0137c3fd25fb0c30fd260ac3fd261ac3fd262b0f,0xd263c30ac3d9019c3cc139c3dab0c30b7b0c30b79c3f051ac3f15b0f24012d79f75f240127f240fd264af240124fd2658f24012fd26648ccf322b637ccb7b0cc,0x123f517dab72b637da123f5170f32b00b7b00b72b6fd1837]
def rd6_8:=mD WD WP 366 108 [0x123f51fd267465fd268123f5170fa9123d780b7b0fd2690b723480b723d78f750b7237f05123f7647f05123d77f15123f767f051f3f237f240124faa8f24012d,0xe48bff18bb0270b7fd26a237f18bb02f09723fabfd1847fac123fab9fa8f18237c2fa812de37f1802def0948f18fac0237c2f1802de38f0512de348012de3fc9,0x8d9012f5148bbf610b72712fd1854fd134812fd1864f287fd26b01247f0b0123f287f62f0b01238ccf322348dab7b0d9012ddb37f0b012dd3812ddf4bb36c55f,0xb012ddb365f0b012dd8f0bd901237f0bd9012b38f0bd90128d912f4b47fd135d901912ddc9f4b6c5512ddfd187f4b465cc12dd70b7b0d9cc129d90b7acc1f88,0x39f61dab72afd26c1adaf50b0dafd136b0da1f88a0b7b1f86b729fd188b10b7fd26db00b7f889f610b72f2a9fd189b72370b7fd26eb0]
def rd6_9:=mD WD WP 36 81 [0xb2fd26fb723465fd270b0fd18af610b0fd271b7af15b10fd272dfb0fd2731b001f88f2a7012fd2749]
def rd6:=(((rd6_0++rd6_1)++(rd6_2++(rd6_3++rd6_4)))++((rd6_5++rd6_6)++(rd6_7++(rd6_8++rd6_9))))
def rx6:=t16 rd6
def rd7_0:=mD WD WP 387 58 [0x12b5fca465bf01290123fd27570123fc27fd27601237123f114fcb8c712390c1b001234fd2778fd278012348fd279b1fd27ab1f41012b69bff410127123f114,0x6fcc5d312390c1b00bdb0012b5a012b69012fd27b90123b370123b34b8b2012370123fcd4680123fcd465fd27c01237f7e012b59f7e0123b345b2f7e01238be1,0x23c9465be123c98be123f2547d3be12b637bfd3be127bef22ac7be12b59be0c1a0123fce8babe0137f08be01290123fd1698c3be0137fd27d012901234fd27e8,0xfd27f0123480123fd2807fd2810123701234fd2828fd283012348012346fd2845fd2850123465c8123f4d7c8f2e1237bcc802b69bfbcc8027bac8017c8012346,0xf2f5c3c8013465f13c80129c80123f198b2c80b7238012b5f2b8bf0129]
def rd7_1:=mD WD WP 376 72 [0x123fd2864650123fd16a7fd28701237123f114fd1378c7123901234fd2888fd289012348fd28ab1fd28bb1bffd18bb1123f1146f5b5d312390f9db00f9d2346,0x5012b5346f5b5012b634b8bf01290123b37b2012370123fcf4680123fcf465fd28c01237f5f012b59f5f012b6345bff5f0127f5f0123b38b2f5f01238c6123c9,0x465c6123c98c6123f2547bfd3c61237c6f22ac7c612b590123fd28d8d8c60237bac60190123fd28e7c3c60137fd28f012901234fd2908fd291012348c60b7a01,0x23fd2927fd2930123701234fd2948fd295012348fd2960a012346fd2975fd2980123465d5123f4d7d5f2e1237bad5019c3b1f13d50129d50123f198f29d50138,0xfd2990129fd29ab1b4f4801901234fd29b8fd29c012348fd29db1fd29eb10c112346fad5]
def rd7_2:=mD WD WP 413 112 [0xfd29f12346fad501fd2a0234650123b346fad50123fd18c70123fd18c465fd2a101237fd2a2b101fd2a3ac0f01019fd2a4012901b92fd18d901afd2a5012901,0x234fd2a68fd2a7012348f010b7a123f1146f4c5f00123f25465123f114fd1388f0c123c948f0c123c980f96123b347b20f96123801fd18e901fd2a8afd2a901a,0x1ce23c9801ce23f25480123fd2aa80123f1146f2d5d00123c965d00123f2548fd2ab0123801b923c9701b923c9b8f5201b923801b923f2545fd13901b923801,0x23fd2ac465b40123c97b40123c9b8b4f5201238b40123f2545b4fd13901238023c9f7f465f10023c97f100237f350123c99f35012380123fd18f70123c946f39,0x501237fd1900123465f5e0123c97f5e012380123c9b380123c96c55b20123c965c2b1023c9f7f8f10023c9701fd18eb0f3501a0123fd18f7]
def rd7_3:=mD WD WP 421 29 [0x123c96f395fd1900123c965f5eb1012346fd191501234fd19265f520123b38b2f5201238f5201236fd1915f520123fd19265fd2ad0123480123f254fd2ae8fd,0x1930123f254b8fd193012380123f2546c55b20123f2546501fd2af2380123fd2b07fd2b1012370123fd187701df23f1170123fd2b280123fd2b3701fd2b4237f,0xd2b501a01234fd2b68fd2b7012348123fd11b46d650123fd2b8465fd2b9012370c112346fd0b150fd2bab001fd2bb234650123b346fd0b150123b34b8b201237,0x123fd1944680123fd194465123f4d46d65123f4d4f0665fd2bc012348fd2bdb10123f4db345b20123f4d8f80f04123465f04bdb0f04bdaf041b92346d65f041,0xf7723465f04123b346d6501fd2be23465f04c0019fd2bf012901b92fd195901af041b92f6f9fd2c0012701234fd2c18fd2c2012348f040b7afd2c301a012346f,0xd2c45fd2c50123465d0fb8019b4b1]
def rd7_4:=mD WD WP 399 82 [0x1234fd2c665fd2c7012348012346fd2c85fd2c901234650123fd2ca7fd2cb012370fd19612346c55f17012346f2d5f1701df23465f210b99b4f210af2102b59,0xf2102b69bff21029f21023b37b2f210237fd2cc01afd2cdb1b4f5a019123f204f068123f2046d65012b5f20465bf01290123fc57fd2ce012370c112346f9f50f,0xd2cfb001fd2d023465012b5346f9f5012b69012fd2d190123b370123b34b8b2012370123f14468f2e12346d65fd2d20123465f2e1234f068f2e012b5348f2e01,0x23b345b2f2e01238f80ca123465f2cb0cabdb1cabdaca1b92346d65ca1f7723465ca12b5346d65ca12b538f07ca129ca12b6347ca123b3701fd2d323465c0ca0,0x19fd2d4012901b92fd197901aca1b92f6f9fd2d50127d8ca0abaca019f08ca01290123fc78c3ca0137]
def rd7_5:=mD WD WP 407 9 [0xfd2d60123465ca0b7a123f6d4f068fd16d12348bff021234f067f80f021234b801f0d234fd13a80123fd2d74b801234f066f425b4d40134f066501fd2d8234b8,0xfd2d901afd2dab101234fd2db8ba0134f06801234f066f2f5012346fd2dc50123fd2dd465fd198012b67c30134f068fd2de01234801234fd2df801f3f234f068,0x1234fd2e0b8bf01234fd13a8012fd2e134b8fd2e20129fd2e3b101fd2e4ac71fd199a01fd2e5afd2e601a012b6fd19a70123fd2e77fd2e8012370c112346f4c,0x50f3ab00f3aa0f3a23465fd2e902346f4c501fd2ea23465012b5346f4c5012b69012b634b8bf0129012fd16e34680123b37fd2eb0123465012b534fa08012b63,0x4fa05bf0129f00c71b923465f00c712b57f00c712b53b8f00f07c7127f00c712b6348f00c7123b3801fd2ec238f00c0019fd2ed012901b92fd11c901afd2ee01,11257567242]
def rd7_6:=mD WD WP 398 93 [0xf00ba013465f00f0801290123fd16f8f00c30137fd2ef0129f000b7a012346fd2f05fd2f10123465f34012b69bff340127012346fd2f25fd2f30123465d4fd19,0xb0190123fd2f47fd2f5012370fd13b12346d15bf0fd13b123465f0cbfd3ad3012346f425b4d4d3013465bab0d3012346f2f5d3012346f895c4d3012b6465c3d3,0x138d301f3f29fd19c01b97123f6d46d65012b6f6d4650123f9a70123b3fd19d8f6012346d65f60012b63465bff600127f600123b3b8f02bd12348f02bdaf021,0xf77b0f0212b5346d65c0f020134650123fc87d8f020237baf02019c3b1f020b729fd19e01a0bd12b590bd12b67bf0bd1270bd123b38b20bd1238f9e0bd90bd23,0xfd11d7f6c0bd2370bd234fd1708fd19e0bd23480bdf0dad40bda0bdcead00bda0bdb9ab40bda0bd2b590bd234f1f8]
def rd7_7:=mD WD WP 461 2 [0xf070bd23465c4b10bd2b690bd2346d15bf0bd23465bbb10bd23b370bd2346c55b20bd23465c2b101f0d23f1470123f4e46d6501234f42b80123f81480123fd2f,0x646501fd2f723701ce23f148012f2646d65012f36901234f2d801234f70801234fd2f865d00123f148f0e012346d6501b923f14465b401f7738b40123f147fd2,0xf90123801f772b59ba01346d65f980123465bb012b546d65f71012b5465012b53f148f43012b53801234f1cd65f1d01234801234fd2fa6501234fd2fb8f07012,0x3f1480123fd2fc48c4012b646d65c30137f13012ab2012b634b8012b63f14465f43012346d150123d746d650123f197bff71012465bf0123b34d65bf0123f144,0x65012de346d65f43bb0123465012fd2fd7f71012346c55c2f710123465012dd46d65d901290123f146c55b20123f1465b2f4301238fd19f0123f1448fd19f012,56]
def rd7_8:=mD WD WP 391 109 [0xb401fd1a03465012b5fd0f17bf0129012fd2fe37b20123fd1388bf0123fd13c48b20123fd13cb8f0cc001348012fd2ff9f0cd8029f0cba019f0cc3b0f0c0b729,0xfd30001afd11e012b59fd3010127fd302b1d4fae019fae01b99fae012b59012b6fd13d80123fd3037c20123fd13d7012b53fd0c1b8bb0123470123b38f220fd3,0x42348f5cf220af5cb0fd11ff2201b0fd11fb0f2201f0daf2201b99f22012b53b8f07f220127f22012b6348f220123b3b8c2f2201238fd305012348c70123f4e,0x7c701234f425c70123f8145d0d4c7013465b4b1fd1710127c7012f267c7012f367c701234f2d5c701234f705f0ec701234650123fd3068bac701237bac7017bb,0xc7012b57fd30701238c701234f1c5f1dc7012345fd3080123465fd309b1c4c7012b67c3c70138f13c70129b2c7012b6345c70123d7465]
def rd7_9:=mD WD WP 466 58 [0xc701f3f23465c70123f198bfc70123b345c7012de3465c7012dd8d9c70127c701df23701234fd30ab8fd30b012348012346fd30c50fd30d1234650123b346fd1,0x3e5c2012370123fd30e4650fd30f1237fd13f012346c55b2fd13f01234650123b34fd310b8b20dc123b3b80dc123b36c55b2ccdc123465b2dab0b20fd122ab20,0xdcb79b2c20dc123b801234fd311b8fd312012348bc023fc07012346fd3135fd31401234650123b346fd1a150123fd315465bc023fd1407fd31601237b20123fd,0x1407f120123b36c55b2c2f120123650123fd3174b8fd31801237fd1a2019bf0fd14112abb012346fd1a350b723465faf012b6afd1a4012346d15ba0cf134650c,0xf12346f2f5f080cf123465c30cf17f130cf12380cf12b646d150cf123d765bfbb0cf1248012f09f1e80123f1e46f3b50123f1e4f1a65012f1e46f3b5012f1e4f,0x1a65012b5f1e48012b69bf01290123fd1a57fd1a601237012fd1a5f1e7]
def rd7_10:=mD WD WP 438 7 [0xfd1a6012f1e465012f1eb37b2012f1e7012f09346f3b5012f0934f1a65bc012346f725bcf730123465bc012f0946d15bcbb012f09465012f0946f3b5012f094f,0x1a65bc012f0946f725bcf73012f09465012f09b38b2012f097fd1a7012346d1501234f1a6f3b5fd12312348fd319b10c1b00b7b0012b5ac40129012b69bb0129,0x12fd1249fd31a01290123b37fd1a8bb0123465012b534f1ab8c4012901234f1afd31bb8fd31c01234f1ab801234f1a6d15bf01234f1a65b2b1bcc0034b8bc02,0x3f3c9bcf310237bc0c12b59bcc40c127bc0c12b67bc0c12346d15bfbc0c123465bcbbb0bc0c123b38b2bc0c1238bcba017bc012346f2f5bcf080123465bcbb01,0x2b58bc012b53b3b8b2bcc40123b80123f9c4b8bcc30137bcf1301238bc012b646d15bc01234fd0f265b1bc0123d748bc0123d7b8fd175012348bfbcbb0127bcf,57676344]
def rd7_11:=mD WD WP 396 99 [0xf370123465bc012de90123b34fd31db8b2bc0123b3b8b2fd12801234b8b2bcccab2bc0b790c1234fb0b8cd0c12b5348cdc40c127fd125c00c117fa1b1fd127b1,0xc0013f3c8c0f830137c00134f4f8c0f3101348c00c11b59c4c00c117c00c11346d15bfc00c113465b2b1fd31ec009c0fd31fb0fd125c0b0c0013fd0f37fa1c00,0x137c001fd1269fd127c0019c00134fd1788fd177c001348c001fd1729c001b59c00134f1f8f07c001348c4b1c001b69c001346d15bfc0013465bbb1c0013b37c,0x1346c55b2c0013465c2b10123f3c4f4f80c112b5f3c4b80c1123f828012b5f3c8012b690123f8270123f3c46c55c20123f3c4650c11fd176238f83f31019c4,0xf830c112801234f4f6d15bb01234f4f650123b38f310b72348f31012b69bff310127f310123b3b8c2f3101238f44c112348]
def rd7_12:=mD WD WP 442 3 [0xc1123f6e4650b0ba0c11370c112346f2f5bb0c112b5465fd320012380c11234f1c5f1d0c1123465f1d0c11234501fd321234650c112346fd14250c11fd12923,0x4650b00c112346f895c40c112b6465f45c11238c30c119f130c1129b20c112b63450c1123d74650c1123f198bf0c1123b345bfb20c1123b80c112de34650c112,0xdd8d90c1127b2ccc11237b2dab0b1b20c1b7af15c119cd012b5f847cd012fd1a938012b5f848bf0129012fd1a9370123f8446c55cdfd322123465cdfd3230b0c,0xdc4012fd1aa8cdfd324123801234fb06d15b20123fb065bf0123fb1480123fb16c55b20123fb165012fd325348cdf44129cdba019cdbb012b5701234fd326b8c,0xd01234f1c5cdf1d012345fd3270123465fd328b1cdc4012b67cdf451238cdc3019cdf130129cdb2012b6345cd0123d7465cd0123f198cdbf0123b345cd012de3,1125]
def rd7_13:=mD WD WP 397 85 [0xcd012dd465cdd90127cdda1237cdf15b001234fd3298fd32a012348012346fd32b501fd32c234650123b346fd1435c2012370123fd32d46501fd32e2370123b3,0x4fd32f8cc1f0d234b80b7b0f051b001234fd3308fd331012348f85023f4e7f850237ba013f4e9012b69bb01290123fd33270123f4e46fd12a501237fd3330123,0x465fa20123f4e7fa201238012b646f425bb01290123b39c2012370123fa370123fa3465fd334012346f425c3013f81465b4b1fd33501237d401346f2d5d0d401,0xb6465d0d4bb017d0d4013b38d0c2d40138b4c301348b4d40fd1abab4d401f878b4d40134f638b1b4d4013f6448b4d401b68b4d4bb017b4d4013b37b4c2d40138,0x1234fd336b8f29d4013480123fd3377fd33801237d4ccb0d40b7ad401df9fd3390129d4f05b0d401fa79]
def rd7_14:=mD WD WP 369 53 [0x1ce2fd33a3465fd33b0ce29ba01ce90123fd33c7fd33d0123701fb2ce9f2901af2901f539f0e01f53238012b6346fa45bb0129fd33e0124650123b36fa45fb31,0xce234650f50b001cedf9f16fb3129f16f86b0f160f50ab1f1601dfaf160123f648f16012b6348f160123b3b81ce23f2748d80ce237f0801b001ce23f478c401c,0xe2b681ce23f1b8fd1ac01237c301ce901fd33f2901ce23d7801fd340234801ce23f19801fd3412348f2901ce3b38cc1ce23480b7b0012b5f267012b69bf01290,0x123fd1ad7fd1ae01237012fd1adf267fd1ae0129012f26b37b2012f267012f36b37b2012f367fd12b12346f2d5fd342b10f3db00f3d23465012b5346f2d5c401,0x29012b69bb0129012fd12c9fd17b01290123b370123b38c201237]
def rd7_15:=mD WD WP 415 15 [0x12b534f7065c40129d0123f274b8d0d80237d0f0801ad0bb012b58d0012b53b3b8d0c401270123fd1794b8d0123f1b7d0c3013701234fd3438d00123d748d00,0x123d7b8fd344012348d001f3f9d00123f198fd12d012348d0012de90123b34fd12eb80123b38d00123b3f288d0f620123b3b8d0cc1234b8d00b7a01b92fd17c7,0xfd34501b927fd1af12f6f37f0e0b101b92fd34670fd3471b927f0efd1b0019b401b93f238b4019b4f5d01b937b401b934f46b8b4f0e01b934b8b401b9b57b401,0xb934f1fb8b4f0701b934b8b4c4b01b92fd1307fd3481b929c301b99fd34901b92901fa52f238f0e01fa52370123f234f46b8fd1310123f234b801b92b5701b92,0x3fa68012b5f238012b690123fa670123f2346c55c20123f2346501fd1b1b93801b923fd34a7fd1b201234f46b801b92fd34b34b8f5d01f5327f5df0e019c4f5d,7760967937145144]
def rd7_16:=mD WD WP 369 70 [0x1f5323f466501234f466d15bb01234f46650123b38fd34c1b92348fd34db101fa7b9901b92fd34e701b92fd34f7f0e0f38b9237b1f0e0f38ab1f0e012b6abff,0xe0127f0e0123b3b8c2f0e012381b923f2748f441b9237d80b001b923fd0d7701afd1b301237ba01b99bb01b92b5701fd350238fd1b401b9afd1b401901b9234,0xf1c5f1d01b9234501b92fd12f346501a01fd3512901b92fd1b5901a01fd35229c401b92b671b923f1b8f451b9237f130b1b201b92b634501b923d746501b923f,0x198bf01b923b34501b92de346501b92dd8d901b927cc1b9237dab10b7b0f051b0f15b1b40fd17dab40123fd3537fd1b6fd1331238b401f3f9b40123fd3547fd1,0x44012f8a8fd1440123f647fd1b70123f8a8b4012b57b4012fd1b838012b5f8a8bf0129]
def rd7_17:=mD WD WP 397 108 [0x12fd1b834650123f8a46c55b401f8b3465b40123fd3557fd1b901234f63b8f16012f8734b8b4123fd17e8b4fd3561237b4fd3570b0b4c4012f878b4fb31238b,0x4f86b0b40f50ab401df9f160123f638b4fd35812348b4fd17ab001234f636d15b20123f6365b401f74348b4012fd3597b4012fd35a7bf0123f6470123f646c55,0xb20123f6465012fd35b348fd1320129b4123f277b4f441237b4d80ab4ba019b4bb012b57fd35c0123801234fd35d8b401234f1c5b4f1d012345fd35e0123465f,0xd35fb1b401fd1ba9fd3600129fd361b1b4c4012b67b4123f1b8b4f451237b4f130b0b4b2012b6345b40123d7465b40123f198b4bf0123b345b4012de3465b401,0x2dd8b4d90127b4cc1237b4dab0b40b7ab4f051ab4f15b0123f27b37123f2746c55b2123f27465c2b1f44123b37b2f441237d80123b37]
def rd7_18:=mD WD WP 405 85 [0xb2d80123465d8023b38d802346c55b2d8023465c2b1012346fd12050123fd121465babb0127ba0123b37fd362ba0138ba0fd17fafc4ba0abafd363b0fd173bab,0xba0fd180afd1b3ba0aba01346fd1205fd132ba013465ba013fd1217babb017ba013b39ba01346c55b2ba013465c2b1012346f8950123f474650fd36412346f2,0xf501fd36523465bb01246f2f50123b390123b34b8b201237c201234680123d770123d746501fd366237f08012346c55f08012de3465b1f080123b345b2f08012,0x3465b2f08012345fd367012465012b54f1c7bb0124fd3688bb012b546c55c2bb012b5465f3e012b538f29b1012b54f28b8012b53b36c55fd1810123465d9012b,0x57cc12b537dab10b7b10b7a01dfb0012b5f2a8b2c2012b538f0512b534b8f15b10123fd1827c40124f1c8]
def rd7_19:=mD WD WP 403 109 [0xfd3690123465f1d0123b37cc1234f1fb80b7b001234fd36a8b201234f1c8f1db1f1d01234b8fd36bb1d9012701234f1c7f1d0fd36c1234801fd36d90fd36e123,0x46fd142501fd36f23465fd37001ac40124fd1bb8f07cc12348f070b7a0fd145123b37b20fd145123801fb22b6801fb223b37fb4012346c5501fd37123465012b,0x646f895bb0129d9b10123b390123b34b8b201237f65012b6465c4123fd1bc7123f479fd372123f477fd373012370123f47b345b20123f47465b20123f4745c40,0x124fd37465c4012b6b348b2c4012b68c4bb01246c55c2c4bb012465f3ec401238f29b1c40123b36c55c4cc123465c40b7b0c40b79c401dfab2c2c40123b8c4f0,0x51234b8123f1bb37123f1b46c55b2123f1b465c2b1f45123b37b2f451237b2fd1bd0b00123fd1be8fd375c30137c30fd376afd16cc30a]
def rd7_20:=mD WD WP 384 62 [0xc3fd377013465fd174c3b0c30fd378afd1acc30ac30134fd3798fd37ac301348c3013fd1be7c3013b37c301346c55b2c3013465c2b10123b3fd1bf801fd37b23,0x48f130123b38c2f1301238bb012346c5501f8b2b6465f2401246d15f24012465012b6d746d15012b6d7465f75012b646d15012b64f286501f742b6348fd37c01,0x27d9012b67b2cc12b637b1b2dab1b1b20f32b0b20b7a0b71a0b7a01dfb0b20123f518b1f0512b637f15b1012b6fd10370fd146123b37b20fd146123801f8b23b,0x38c201f8b238bb012d78f3e012346d15c2b1fd37d01234650fa912346d150123d746c550123d78cc12346d150b7b10b7ab20123d765b2f7501238c2f0512346d,0x15b1c2f15b10fd1c0b0c20123f764650123f7646d150123f76465c20123d77]
def rd7_21:=mD WD WP 396 104 [0xfd37e0123d7465fd1c1b1fd1c1012380fd147123b37b20fd1471238fd37f0abb01f3f2701f3f23b37c201f3f238b20123fd1c2b8fd380012348bb012f1970123,0xf196c55b20123f1965bbf2401248bfbb0124faa8bfbb012de4b80123b3f768bff3e01238bfd90128bfcc1237bfdab0bf0b7b0bf0b79bf012f2a7bff051237bff,0x15b0b20fd1c3b00123b3faab8bb123fab48f18bb023712de3fab7fa812de3702de3fd1847f18012de37f180af18029fac012deafac0127012de346c55012de3b,0x365c2012de348c2012de3b8bb0123f51480123f5146c55bb0fa9123465bb01f749bb012dd46c55bbd90127bbcc123465bb0b7b0bb0b79bb01dfabbf0519fd381,0x23b37fd38201a012fd1859fd3830129fd1c41234fd1348fd1a2013b348f3e01234f288f3ef6201234b8b2f3eb0f2901234f28b8]
def rd7_22:=mD WD WP 380 44 [0xf29f620123465123fd186b38fd3841239fd3850b0fd38601a012fd1c54f2880fd387123b34801fd388ac201234f28b80123b3f286c55012347f62fb4012465f6,0x20123b36c55cc123b3465dab10b7b10b7a01dfb0b20123b3c55b2cc123b365b2dab0b20f32ab20b71ab20b7901dfa0123b36c55b2cc123465b2dab0b20b7ab20,0x123b38f05123b348f15b1012dd9d90129f0b01239f0b01238f0b0123b345f0b0123801f7423b365012dd3b36c55012dd7d901239d90127f0b01239f0b0123b36,0x5f0b01236c55f0b012365123f4b46c55fd1350139d9012dd46512ddf4b46c55fd13501dd9b2012dd465b2d90127cc12346c550b7b00123f2a9b2cc1234b8b20b,0x7ab20fd38923465fd1c60b7adacc1a0ccf32a0cc1dfa]
def rd7_23:=mD WD WP 303 21 [0xb2ccf3223465b1b2ccb71b0b2ccb79b1f16cc1b0cc1dfaf78cc1acc123f2a7f65cc1237cc12f669c2cc129b20fd1c7b0b20fd1c79fd1c80f32ada0b7afafda1a,0xb2daf32ab1b2dab71b0b2dab79dab71adab7af16da1b0da1dfaf78da1ada12f669b2fd38a129b2fd38bb0f780b7b00b7123f2a8f650b712380b712f667f160b7,0x270b7dfaf780b7a0b723f2a7f650b72370b72f669b20b7fd38c29b2fd38d0b79b20fd38eab2f610afd18ab00b723fd1837f610b7237c2b1b2fb31ab2f86b0b20,0xf50a01df23f2a701df2f663801df2fd38f701df23fd3908fd39101df238c201df23b8b2fd39212348b2fd188b0b20fd136b0b20fd1369b201f889f78012f2a7b,0x20fd3931237c20123f2a8]
def rd7_24:=mD WD WP 48 96 [0xb2fd394123465b2fd189b0b20fd1c9b0b20fd1c99f65012f667b2f051237b2f15b0f05123fd1037f0512fd14837f15b1]
def rd7:=((((rd7_0++(rd7_1++rd7_2))++(rd7_3++(rd7_4++rd7_5)))++((rd7_6++(rd7_7++rd7_8))++(rd7_9++(rd7_10++rd7_11))))++(((rd7_12++(rd7_13++rd7_14))++(rd7_15++(rd7_16++rd7_17)))++((rd7_18++(rd7_19++rd7_20))++((rd7_21++rd7_22)++(rd7_23++rd7_24)))))
def rx7:=t16 rd7
def rd8_0:=mD WD WP 380 43 [0x123fca46501234fcb8f41012348012346fcc5f7e0123465be123f117d3be1237c7b1be0c1abe012b59be012b67bfbe0127be0123b38b2be012380123fbf8012,0x34fd39580fd16312348012346fd39650fd397123465f04c8b0c8cab0c8f02b0bcc80ac8012b59c8012b67bfc80127c80123b38b2c8012380123f2b801234fd13,0x78fd18b012348012346f5b5f5f0123465c6123f117d3c61237c7b1c6012b59c6012b67bfc60127c60123b38b2c6012380123fd398801234fd39980fd39a12348,0x12346fd39b50fd39c123465f04d5b0d5cab0d5f02b0d5012b59d5012b67bfd50127d50123b38b2d501238f91b0f48b101234fd39d8fd39e012348012346fad5,0xfd39f0123465f010c1b0cdf010af0101b99b4f01019]
def rd8_1:=mD WD WP 387 54 [0xf010123b3465b2f0101238f00123f118f0cb10f96123701fd3a0a01ce23f117d001a01b9ab401a0123c980123c98f52012347f52012380123f2547fd13901237,0x123f11b370123f1146c55b20123f11465c2b10fd15a123801fd3a1a01234fd3a280123fd11b48012346fd0b150123f4d465f041234f068f0412346d65f040c1,0x123465cdf040af0401b99b4f04019f040123b38b2f0401238fd3a3b0fb8b101234fd3a480fd3a512348012346fd3a650fd196123465f1701cead0f17019f1701,0xb99b4f17019f170123b38f17012346c55b2f170123465c2b1f21b0f210af5a01b00123f207012346f9f5f2e0123465ca1234f068ca12346d65ca0c1123465cdc,0xa0aca01b99b4ca019ca012b57ca012b53b8f07ca0127ca012b6348]
def rd8_2:=mD WD WP 386 60 [0xbfca0123465ca0123b38b2ca01238f021234f06b80f6a1234801f0d234f068d401a01fd3a7234b801b9234f068b401a012b59c40129fd19801234b8012b634f0,0x6801234f066d15bf01234f0665bbb10123b37b20123701234fd13ab8f800123480fd3a8b001fd199a0123fd19a7012346f4c501234fa065f00c712348f000c1b,0xcdf000af0001b99b4f00019f00012b57f00012b53b8f00f070127f00012b6348bff000127f000123b38b2f0001238f34b0fd19bb10123fd3a97012346fd3aa5,0xfd13b123465f0cd3b0d301f0dad4d3019d301b99b4d3019d3012b57c4d30127d3012b67d3012346d15bfd30123465bbb1d30123b38b2d301238fd3abb0fd19c,0xb10123f6d701234fd19d8f60012348f0212346d65f020c1123465cdf020a]
def rd8_3:=mD WD WP 374 23 [0xf0201b923465b4f02019f02012b57f02012b67bff020127f020123b38b2f02012380bda0bda01f0d2346d65d401a01cead001a01b9ab401a01f7723465012b53,0x46d6501234f1f8f07012348c4b1012b69012346d6d15bf012346d65bbb1f7101234650123b346d65012346d6c55b2012346d65c2b10123f14465f43012370fd3,0xacb001fd1a0a0123fd0f1701234fd13880123fd13c48f0c0c11237f0ccd0af0c01b99f0cb4019f0c012b57f0c012b67f0cbf0127f0c0123b38f0cb201238fd11,0xeb0faeb10123fd13d701234fd0c18f22012348c701f0dad4c7019c701ce9d0c7019c701b99b4c7019c7012b57c701234f1fb8f07c701234b8c4b1c7012b67c70,0x12346d15bfc70123465bbb1]
def rd8_4:=mD WD WP 399 46 [0xc70123b3465c7012346c55b2c70123465c2b101234fd3adb8fd3ae012348012346fd13e5fd13f01234650dc123b370dc12346c55b20dc123465c2b101234fd3a,0xfb80123fc048012346fd1a150123fd140465bcf120237f120123b37f12012346c55b2f120123465c2b1bc0cf90123f7d70fd1411237012346fd1a35faf012346,0x5fd1a4b10cf12b59c40cf1270cf12b670cf12346d15bf0cf123465bbb10cf123b38b20cf1238bc0123f1e8bc0127012390129bc012f0939bc012f098b1fd1a70,0x1239bc012346f3b5b1fd1a80123465bc01234f1a8b1bc0c12348bc012b59bcc40127bc012b67bc012346d15bfbc0123465bcbbb0bc0123b38b2bc01238cd0c19,0xc00c119c00a0c1123f3c90b0f830c112370c11234f4fb8]
def rd8_5:=mD WD WP 399 59 [0x1234f4f65f310c112348f310a0c112b590c11234f1fb8f070c11234b8c4b10c112b670c112346d15bf0c1123465bbb10c1123b380c112346c55b20c1123465c,0x2b1cd0123f848b1cd012fd1aa37cd01234fb0b8b1cd0123fb148b1cd012b537cd01234f1fb8cdf0701234b8cdc4b0cd012b67cd012346d15cdbf0123465cdbbb,0xcd0123b38cd012346c55cdb20123465cdc2b001234fd3b0b8fd3b1012348012346fd1435fd3b20123465bb01f0d2701f0d23b3701f0d2346c55b201f0d23465,0xc2b101234fd3b3b80123f4e48012346f4250123f81465d0d40137b4b1d4012b67d4bb0127d40123b37d4012346c55b2d40123465c2b101fd3b4ce90123fd3b58,0xfd3b601ce23701f53a01f539012346fa45f1601ce23465f16019fd3b7b1]
def rd8_6:=mD WD WP 384 49 [0x1ce2b53465c401ce2701ce2b6701ce2346d15bf01ce23465bbb101ce23b3801ce23b3b8b201ce2348c201ce23b80123f26480129012f369012346f2d501234f,0x7065d0012b5348d0c40127d0012b67d0012346d15bfd00123465d0bbb0d00123b38d00123b3b8b2d0012348d0c20123b8fd1af01b9234801b92f6f7fd3b801b9,0x27fd1b0b1b401b9701fa5b92901b923f23801afd1b201b9237f5db101f53a01b9234f46b801afd13101b92348f0eb1f0e01901b92b5901b9234f1fb8f0701b92,0x34b8c4b101b92b6701b92346d15bf01b923465bbb101b923b3801b92346c55b201b923465c2b1fd3b9b4019b40fd1abafd1b6b40ab4fd133b0fd144b4b0b4012,0x3f8a8b1fd1b9b401237b4012f877f16b40127b401234f63b8]
def rd8_7:=mD WD WP 386 36 [0x1234f6365fd1b7b4012348b40123f648b1b4012b537b401234f1fb8b4f0701234b8b4c4b0b4012b67b4012346d15b4bf0123465b4bbb0b40123b38b4012346c,0x55b4b20123465b4c2b0123f278f441239d80b1d80aba01b0ba019c4012a012346f2f5f080123465012b54f1f8bb012b548012b53b37012b5346c55b2012b5346,0x5c2b10fd3ba12701fd3bbac40124f1f80123b39b20123701234f1c801234f1cb8012346fd3bc5f1d01234f1f65f1d01234b8fd3bdb10fd3beb001fd1baa01234,0xf1f8012346fd142501234fd1bb65f07c401248f070123b37b2f07012380fd145a01fb2afb401ac4012346f895b1f650123465c40123f477b1c4012b67c4bb012,0x7c40123b37c4012346c55b2c40123465c2b1]
def rd8_8:=mD WD WP 380 32 [0x123f1b465f451239fd1bd0b1c3b1c301901234fd1bf7f13012348bbb1012b646d15012b63b3465012b6346c55b2012b63465c2b10fd14612701f8babb01246d1,0x50123b39012346d1c55b2012346d15c2b10123d770123d7465f75012346d15f7501234650fd147b001f3fa01234fd1c280123f1948012346d15bfbb012465bf0,0x123b37bf012346c55bfb20123465bfc2b00fd1c3a01fd1b1abb01234faa8b1bb012de348b1bb0123b37bb012346c55b2bb0123465c2b1fd1c40123b380123b34,0xfd134b8fd3bf0123b34b8fd3c0b10fd141b0f3e0b0f3e0123801f5323b37f2901af2901238012fd1c53b370123b34f28b801237f620123b348fb4b1b2b1b2012,0x3b3b8b2012348c20123b37c20123b345]
def rd8_9:=mD WD WP 280 11 [0xc201234650123b346c550123b34b80123b3680fa912346501f74a012dd346c55012dd7012dd465d9012346c55d90123465d901246c55d9012465b2012346c55b,0x201234b8c2012368fd1c6b20123465b20ccab2b0b1fd1c8b20b1b2dab0b2daab1fafb20b1b20f329b20b71ab20b790b71a0b7af16b201b0b201df9b1f78b201a,0xb20123f2a8b1f65b201237b2012f6670123b38012346c55b2c20123465b2c2012345b2c2012365c2f0512348b1c2f15b1b10fd1c0b101fa7ac20123fd1037b1c,2204120467511]
def rd8:=(((rd8_0++rd8_1)++(rd8_2++(rd8_3++rd8_4)))++((rd8_5++rd8_6)++(rd8_7++(rd8_8++rd8_9))))
def rx8:=t16 rd8
def rd9:=mD WD WP 178 120 [0xbe0123465c8b1c6b1d5b1f01b10123f117f0401237f17b1cab101234f068f00012348d3b1f02b1012346d65f0c0123465c7b10dcb0f120b00cfb0bc0b00c1b0c,0xd0b001f0dad401a01cead001a01b9ab401a012b5901234f1f8f07012348c4b1012b69012346d15bf0123465bbb10123b37012346c55b20123465c2b1]
def rx9:=t16 rd9
def rd10:=mD WD WP 7 7 [1193061]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem rL:Lw true rR rT 11:=by
  have z:∀ s∈rZ,SP true rR rT s:=zS 1 rB s0B s0L (zS 20 rB s1B s1L (zS 10 rB s2B s2L (zS 1 rB s3B s3L (zE 0 5 rB s8B s8L (zS 8 rB s5B s5L (zS 12 rB s1B s1L (zE 0 4 rB s8B s8L (zS 32 rB s3B s3L (zS 5 rB s4B s4L (zS 2 rB s9B s9L (zS 1 rB s11B s11L (zS 0 rB s14B s14L (zS 32 rB s15B s15L (zS 18 rB s2B s2L (zS 16 rB s16B s16L (zS 6 rB s20B s20L (zE 3 5 rB s22B s22L (zS 6 rB s5B s5L (zS 16 rB s4B s4L (zE 4 5 rB s23B s23L (zE 0 3 rB s27B s27L (zE 2 3 rB s31B s31L (zS 6 rB s4B s4L (zS 13 rB s5B s5L (zS 0 rB s34B s34L (zS 18 rB s4B s4L (zE 2 4 rB s35B s35L (zE 3 4 rB s36B s36L (zE 0 1 rB s37B s37L (zE 1 3 rB s39B s39L (zN)))))))))))))))))))))))))))))))
  have tp:TP true rR rT rt:=mTP2 z
  have c:=mDC2 rB tp 146 34359738367 29 35 34359738368 (oL [34359738369,35184372089856,0x80000000100000,1073741824,1099511627808,0x4000000008000,33554432,34359738369,35184372089856,0x80000000100000,1073741824,1099511627808,0x4000000008000,33554432,34359738369,35184372089856,1048576]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fffffffffffff]) [16,32,64,4096,8192,16384,1048576,2097152,4194304,8388608,68719476736,137438953472,1099511627776,2199023255552,17592186044416,35184372088832,562949953421312,0x8000000000000,4503599627370496,9007199254740992,0x80000000000000,72057594037927936,0x200000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000] [1,2,4,8,128,256,512,1024,2048,32768,65536,131072,262144,524288,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648,4294967296,8589934592,17179869184,34359738368,274877906944,549755813888,4398046511104,8796093022208,70368744177664,0x800000000000,281474976710656,0x4000000000000,0x40000000000000] rC1 rK1
  have l4:=lSF2 rd4 0 [] (dH rP 0 0 []) c (LN0 true rT 3)
  have n4:1=rd4.length:=by decide +kernel
  have l5:=lSF2 rd5 1 rx4 (dH rP 10 20 [0x11f0ef0e027f0e2fd004]) c l4 n4
  have n5:56=rd5.length:=by decide +kernel
  have l6_0:=lSF2 rd6_0 56 rx5 (dH rP 229 56 [0xf0eb6f0e001bd1c933021e121e125533c2da1121017b6c211202f5e1127e00154001c93302f5f161125f605511226233c2da00216122fa016418201205e065,0x4e01e221132f5f233110f2100b6b6f60b6b6336c2002f0afd010fd0101e02c7321e22c21002f1301250022f0000122f00cb31122f00f14310f140120213b6081,0xf001f001212f0021202712fd015212212f00312f0021210020070f21]) c l5 n5
  have l6_1:=lSF2 rd6_1 56 rx5 (dH rP 252 108 [0xf130112036363363e0107020fd0162013071e02e176e011227b3226b3722760e1b6f00b630d62e1f152e0b3211212622f15f36f3700f160e0b600f360b60b60f,0x17b6f17002211226b3002107b6121e1b3d62211b32f22f181e02e0007b31210f230f2227e022722770e17202f182020f1970f612f622712f15f241d6f2572217,0x1212e17727e02772727272e2f262d6f0f7216f36f23f25011f37f262f19f0f0f16d61f1022d61221122f381d64122d641820121fd01a]) c l5 n5
  have l6_2:=lSF2 rd6_2 56 rx5 (dH rP 207 31 [0xf2320f192f27262e0b462f39211f390c9020402e111665f632f27f3a2f28164f3afd0040fd004112216272127212fa1172e0fd01c24d6442e16442e0b42477b4,0x747e0f13b3b3f134e1b44e06b4b4644f10177f247f287474477f2574774242e0626b4242e1b421d64477f0f74721b4212211229177b3747e0b442e0b42412700,0x700b6707730e17007744117007007b6]) c l5 n5
  have l6_3:=lSF2 rd6_3 56 rx5 (dH rP 90 10 [0xb671e0313b4f2910178f2900321013b4421210e0b6b0b63002201e20911b421e120117b61f64b4f3baa1b4b4f3cb71b4b2ccf1af0b1b4bcc7a1b4b4f1bf11b4f,120714916276]) c l5 n5
  have l6_4:=lSF2 rd6_4 56 rx5 (dH rP 138 107 [0x132f0b3f0b4af1b33f112f1c2383f65b63f65f66f2a68f66f3df66f2af3df3d011221132261104a1a11f2b04ae01c64bc61beb414a1f3bb4e01f3cb4e1bebeb4,0xb4c64c6c6b4b4fd028f1a4e1ddf0b44b4b4bc4b4b4d1beb4b45b4b4a1f1bbea1f11a11bea1c64c6c6b4b4d14bebeb4e1be4b4b4f2b4]) c l5 n5
  have l6_5:=lSF2 rd6_5 56 rx5 (dH rP 114 26 [0x4420c644c44c4fa2fa24007b61003bc3bcb6e1c43cb604b0474e0b0447e02510e013b44211220287707d3b434e1b3b4404b441b3fd02d1b441b3b4412bd10182,0x1c7122154071366f3e11f3e081]) c l5 n5
  have l6_6:=lSF2 rd6_6 56 rx5 (dH rP 112 36 [0x8f6713f670f3e7562e08c7f3e562fd0befd0bf13b4f6702102d3d666b41e00010e013481152027f2c822cb27f2c32cb3c7cb300b60e144b64b630e04b670e14b,0x64774c44e2344340b6fa3f3fb6b6700b6730]) c l5 n5
  have l6_7:=lSF2 rd6_7 56 rx5 (dH rP 92 1 [0x773004b630344334007b60e17f3f0e1b60b0b60f3f00609f2c0434100fa42130b4311fa5221fd02f278fa6622fa7fa53c8413c84100fd02f3b44100fa524134,1]) c l5 n5
  have l6_8:=lSF2 rd6_8 56 rx5 (dH rP 87 7 [0x7010433622f40f402e072bb221bb2d32f4110912f410fd0320360e346004f420fd0330f42004fd0340e0fd0350e04740fd0350e0707707d3b3b44e073fd03634,53756724]) c l5 n5
  have l6_9:=lSF2 rd6_9 56 rx5 (dH rP 13 14 [7179674078753651]) c l5 n5
  have l6:=(LNa (LNa (LNa l6_0 l6_1) (LNa l6_2 (LNa l6_3 l6_4))) (LNa (LNa l6_5 l6_6) (LNa l6_7 (LNa l6_8 l6_9))))
  have n6:585=rd6.length:=by decide +kernel
  have l7_0:=lSF2 rd7_0 585 rx6 (dH rP 1334 78 [0x30e212131220e03f0e0e120b3300f5e20011558233226201310010012e01312020e410102203436300161021121252505056d702121261f5e2e062300322011,0x12215005211230032e11e220e0120101e00c211f5f1e0031121e101e00c2101e2900110bd1e0b41b41e0b4a11b41e32441144010112120e1727201010e231e0,0x132e0310e172270110e030e1bd440e011012210e1722730e131e00e0132e03110e1722730e07030100f607003031e021e125501221fa0f211e0bd1e0bdbd11,0x33001101101e001e0001e061e160e31e0b3b31141e04a1e221224e0b41e0b3b31141e04c01e52124e17272f144f1544b41e002021704747f3672301027042102,0x704227010fd0390660330e130e0fd03911f1460030e33001331301001130e1bd4430e110f15010303010112120e372723030011003031e000132e03110e17227,0x301001307b3677210210f37101010e0300110030e130e01331130e01e0013c21e101e1fa01121e420e52002113ba30301e551e3c21e2f211ea21e52202030505,0x5022002e13f163f171e051bdbd11f5f11bd1e5200550022331101f2210f18012113c21e201011bd131e0002211001e0b33030b313f231210f197f611122f621,0x6f24020e12001310010e2f2312e0172f6120e2101011034360c440c40e3700b6f0e00780e240f370b600b60e1f19f24b68b61f25610112e052e001810212f222,0xba12126252505021218228300321125645c45e07e05575b05f60545678575e0f185ba660110122150052112300312210030e310130ba1212660e172720101011,0x31e000132e0310e1722701101001090e130e1b3e0017020122121229707057d7055212172e070032233011012217005211270032e155223301011212e00e32,0xe301010e24110e012e14110e12e10110e020e142200220e0101101040402e1331010220c911200100140042e110012e0b4330072e172002272e00e3112279006,0x92e0620062002262e00022110e169221100f260f0f211027b6b677b607e0007e200b67b67b6070b677b67b67007b612120107647767e057e2b07be74767e0877,0xbe7678f2612210121f0f1212012119311920030e223220e03dc0e1204300f382005542332242e0]) c l6 n6
  have l7_1:=lSF2 rd7_1 585 rx6 (dH rP 1414 8 [0x1310010012e013120e230e5220343630016102112125250505602020240f382e042300322011012215005200230032e1110011002020e020c200620e032200d,0xa0e0da0c2001100110e0bd010112120e372720e631e00012210e172270e330e1bd0e011012211001722730e331e00e0132e031e0001722730e07003161125511,0x2e062e0f27f392e0bd2e0bdbd22330e2200bd0e0bd0e11611600116c10060e26b3b36242424c012141642e044141464c124264f6344b4221e9cf11cf1e2cf1,0xef40422646464e1f3a2b426242644660202f28f3a20433747fa1fd03e7230060202e0626625e06f2952423322fd03e2e00420554233022002e0c1244242e030e,0x130e06e00e13e00e330033003e00e330e1bd4430e1bd60f6390e030301010012120e372723030e33031e000132e03110e1722730e230746772602f640433fd03,0xf020202e0406025e06524233fd03f2e00055423342e00e530e33e00e130e033003e00e01e103c20e420f2702310120030e420021136303011201e2020202c202,0x202f39022101212121221f3b2121220203055f3c0505022002e13f1a361e12bdbd22622bd22110560550022331101c103c2001e10e1bd03300221100113030b3,0x136021040e12001310010e26121210e0170e634361e321e02e23232f282f64112112212104117104110e3b60b600b6dc00780e2404b60e144b6252e101610212,0x62612125210501702020fd0402243003200254117174115e165675575656554f295545e0654011012211001200230030220e030e3101306121200101072720e6,0x31e0001221100172270e730e1431e43e643411311331310170e010012120e470e0212100220e611012210e121120e7220e01011212960e572725501010e24110,0xe0142e04110e172270110e050e14490055001ef210ed53530e210112120e17272001010e1c9110e012210e1722710010e370e370e270e070e011220e66060e46,0xe022110e170e27070e3707070e070e250e0707070e1775750050707507e05757e257575757757571001011010010e13040e2403004060e14011012214012210,0xe44011012214012210e350040e140022770e240540e05001010012120e172720e631e00012210e172270e330e311012210e1122130e131e00e0132e03110e112,556851522]) c l6 n6
  have l7_2:=lSF2 rd7_2 585 rx6 (dH rP 1665 38 [0x422101015012124072270e640e03010112120e3727230e33011012214072270e640540031e00e0132e03110e1722730e2301e521e22140041e1300320024646,0xc61e4c6d1f0ad1644611c61b41e640041e130030220b300101050012120e2b312210e611012210e112210e6be030e010112120e112120e631e00012210e11221,0xe53031e23b434113e243b31131221f0b1120055002e2c2c22e0bdbd2e0bdbd2200110011252bdbd22112bdbd221155002e1331e10e32020e020c200bd20e031,0xe10e03c20e420112310120e32002113c93030112011020e05020202c20221e101212121221f1b2121220203050505022002e13f1136121212122121013100112,0x32131230e230343400300141051121245750e0473003550110122145700730035e10de010e0210030de0101233007020301e0003030e0303612de303030090e2,0x1f03100100f03012120b601010e65110e01644660f130112f1c0f651410e02101012010e122007d8050f1c060900f030f0309f2a0b60066212f120f3d06b0046,0x1101221511570073003011056551065afa22d83f3e43300356016105215565651212f1df6765752e067d83fd0be630e0560e310112126072270e1605616515,0x565651165522601e00056055001e1452256550161051656512125e0151707030031001013643300365afd0bf0450216110122165722736f2c300565565655bef,0x1dfa35e0f3f60050e211012216072270e0be0560e05161e065225e065565655be550e01e001e14522500454552f1d21382212e0132e01fd04623af1d339932e5,0x1e23fa43ba221139391e2221e131e331e23fd0471133c7fa633c7f2a332323232113fa73f403f413f421ef61c722c73c7cb3fa2c7fd0bfc73232f002f0023cb3,0xcb010e010013f035f1dfa630330110122130e510e05114e10e0b60e244036360131031336312321312303043fd0c903670307303bd3c963c2c210fa4fa70233c,0x9331010010112124040040202434341c21010433031e0300132e0311300470073e0c23410c21001dac9dabaf403e10c911da001221400402201600c91133ba6e,0xdac9e06636363636330131032163e0121234306072373d82313133134330e0900c20c20010e0219f4110120e170d80020266da0300311302132e0311300fd0c,0xa72273bd1e033003cd3cd33cd3e36001e000212010e22070c2030600da0609f42004422121f1d212121fd04622122121221fd0462212e13fd02df1d32e1f1dfd,0x2df1dfd02d2e91e03fd0cb3fd0cc2e11ef0021e2f3b1e9fd0471e2f1b1c722c73c7fd0cd3f67c7fa3c73232f002f0023fa83fa93de013103213533de3123213,0x123e05720e13fd0d0360330365021f031101221330e12fd0d17d8006fd0d2f2c65f03b65f3cb65f035f035f1dfd0cdb6b630035f3f6636360131032133631232,0x13123e003563fd0d3036723273d803e0da3633]) c l6 n6
  have l7_3:=lSF2 rd7_3 585 rx6 (dH rP 1344 99 [0xf16f01f1af01c2e0f1101c210c221fd0cbfa81212fd0d40f2c07fd0d5d8202fd0d623636da633031e0302132e0311300fd0d772073e0c23cd3cd33cd3e36061e,0xda021221600602276c233f176e0dada66fd0ccfa96636360e01013131212320e133727230e13101010e010112120e372723301010310030e3330010112120e1,0x72720030031e00e0132e03110e172270e030e03030e010131131212320e13372720e23030e010112120e17272330e01101221457007300310015e045e0445b01,0x2f12260bd120bdbd360311bd001221300470073310013cd3cd33bdbd36b012f12260bd1221f01bdbd30010112124570073003011054010112123040347070330,0x110430110122140037007331311301103663090e21f01100100f01012120e8f01110e011c231600127411fd0d8fd0ca03cd3cd330301013e0cd3121240307070,0x331311bd100136060e060e01016006012120e76110e01311c9060170e0112127071170e611012217071170e470e010112120e172720e631e00012210e172270e,0x597f6877001102007070e170e470e0170e01007012120e1717170e171e00e0172e07110e1711770e142e01010112127072270ea40030e32230e330033002230e,0x330e3307010112120e372727070e33ba7f6977006711227b30e26b30e190e211220e170f430e66011012217072270eb40540e131e000132e03110e1722770e39,0xe1b30307030060060030e5220e5330030e033002200300900b30e230f4300110077001e10e2600211221e0292ba1e0fd04a1201011212121212121212172127,0x271e02cf727f682cf727f691d61fd0dc12171b41bb1b3127227b4d6b4d6faab3b3d672727272fd0deb3b3b4faa0e2110e061e1770e2b3076fd0de01ec2214007,0x1e1300720024664c61e4bed1f0ad16446be1e0c61e1be1beb412101e540071e130070220112112120e070e01010012120e371170e670e1171012210e171170e6,0x70e170070e210112120e171710e671e00012210e171170e670e07007031e23b434113e243b3113131e1313011012e131e00e03110e12034360e3220201014141,0x212e0551010240202030302201101221150041120023003225e0401e00110e070040e2b60b603041e0511770e16505e1455]) c l6 n6
  have l7_4:=lSF2 rd7_4 585 rx6 (dH rP 1330 117 [0x10112120e12e101010e24110e012e14110e12e10110e020e1101121250502402020331010220c91e02001221500520021001223301012212123050350202e00,0x11043031e020012e1311300502202210012236bd820412120112012120327121201fd0df10e01b3052250e5b3012210110b3052250e4be05b30e012e01312e00,0x201310e010e43fd0e00e4203b33fd0e10e02f00230121201f001020150505f00fab052f002300322f002e0f002122101105005f002300322f002e0121201010e,0x332323030e230132e0311031e00e4322330e030e14110e0122140722710010e040110122140722710010e050e1400220e240540e020e82b01100620e032c1fac,0x225255002f6a2e0b3c12211212622c120e220e030e4f6a0232e00e13fd0e50e120b3320e0fd0e620055b32332e25b02b32e062e1501610216226221212e05250,0x5056d70552020260fd0e62e062300bd22011012215005200230032e3552204221221010112124072270e64c202fd0e7047c21fd0e8727bd0042bd004227030e0,0x30e33003e00e2130e330122110e2ba6fd0e96e2b30e211012214072270e640540221100c90bd0090e76fd0ea01b3c97727da022fd0eb0fad60e010e23060e030,0xe330e130e03e00b30e190e1bd0bd00110e1110030110e06fd0ea001fd0ed22fd0ee1fd0ef00b3fae22b3110c9e00010121212101212125020e2f6b0b30f44faf,0xfb02fb12b32fd0f60b3021122122112ba1e0fd04b01011212121212121212e01bbcf21cf2d62d622fac2cf21e02cfb32b3fd0e91d61fd0f7121fd0f81b41bb,0x1b312d622d6b4d6b4d6fd0f9b3b3d6fb2f6c2b4fb32fb42b32fb5b3b3b4f6bfd0f90e45011061e10e2b35010f6af4421fb20fb61fd1000022171212e27faf272,0xe07f6c22770057007e02720e22002007fb027fb3220e1fd1010fb1fb40fd10227016fd0f6fb5001e7201e12212140042e11e120024646be1f0a11be1a1e1c6be,0xbec61164461e1f0a11beb41bebe2101e22101e040042e11e102201121121212b300fd04c0e010112120e2b3722710010e1fd0df040e1161012210e1722710010,0xe260e1600511281e7212c72c72e1112fd0e72fd0eb21e021123c722cb30c4400fd1030e0b60e1b6800b6fd0e000b6fd0e500780e040fad0b60e1fb60b6070d8b,0x6300bdc901028fd0e12e0501d81021b02fd1012121252505020202d82e0b31001200256455fd1045e18855befab7557e054565be7b057fd102577]) c l6 n6
  have l7_5:=lSF2 rd7_5 585 rx6 (dH rP 1264 1 [0x110122150052002100102202e05b02b32e031131fd0461e13b4343e111343b31131e03113e02e00e8620e1110e0310010e9110010101212101012120ed62fb7,0x20e1c1fb71e20e11130e0110075732001010012120e0101001010620e13436fd01c01031317010112123072270e431e00012213072270e330e14011012210110,0x72270e211030e1601011212010172720e1100100b600370e57300b670077300303001033212101011212507072e17121213e0070220171020112127050212122,0x7003223327272772171212207070e02247767e0b07e167ce7787e15767477001710122130077117300721127737372e101011212305012126220201471311301,0x11212307071717330701221c101310212e232612123050122120027116031e00012210e172270110011030e160e011012213072270e11001040340010160e14,0x12123072270e2110040404220e111020011040e010112124072270110e34110e0142e04114072270110e050e14040e0b002022050b0052b32002e072e1420161,0x20112125050202022700322011012215005220e04270032242e1042212210402e212f0bb3b3f0a242424cf12141fd106442e14e3fd1074fb82424b4f6d14122,0x1e9cf11cf1e2cf1ef60422d64d64d64e1f6e2b42f6f242f6d44b42e0412e092e042e34e42e34f10944f1022010150e1412124072270ea40c20202fb9f6e2044f,0xd10d747f70b0720bd02fba2f6f204224270b00202e0b02fba22fd1072050b0052420022b02e04204202200420e022002e0b0244242e0bd02fb822024270bd0f6,0xd90103011012214072270eb40540e0c202f710f727b376b36fd01a00602e00506052620020e02fd01a2e06200220062002e1f6bfbb0f44c1b313210fbc027faf,0x27e022002722770e1721107fb00e22e000fb1fd1130fba0120f737fd0f6bd10301e422121e4221e040042e11e120024664f0a1e2f0abef0ac61164461be1bef0,0xa1e0be1b41bebe1e540042e11e10220110e010150e1fbb12120e372270110e311012210e172270110e3be001e1212c72c72e1112fb92f711e2221e0213c722cb,3]) c l6 n6
  have l7_6:=lSF2 rd7_6 585 rx6 (dH rP 1383 51 [0xbc040e0b60b60b6070e040f720e0b6b60e3fbcb6070b0b6300f7006fd10d6012e001b010212b02fd113121250502020227113200256545e085be7557e054565,0xe077b05f737701101221500520027113022022b3231e23b4343e111343b31331e031331001e541e340e172720e11e70e172270e11e001e0fd1151710210fd116,0x1fd1177121270e01014114121242040010107272040e51101221100172270e5b61e00110e4700404b6020e0170e01007012120e1212100220e411012210e1211,0x20e322c1737fb7011010fd01c07007007070e170707070e07070070e170731010100101010e2764767e187fd1167e257476f187e1b07610105400140e0400400,0x2e10e12e0c1fd1182200550e162c12fd119211bd20e12e05060206262e00506052620022fbd227020e01310010e12fd11902212e0131220e53dc0ea2fbd22034,0x7c9030e130e13020011bd0e19cdfd11b990060cd0e3210bd072bd00fd11c70030320e3130e030060e030060e02112212e091e24010112121212121212121bb21,0x262422fd1182cf22cfb42b4fd11b1e1614121fd11d1b41bb1412422646464e1fd11e2b42624264460e150e01e30e24fd11f0fd04f21fd11e041fd12004646414,0x1e26be6c66d16d11e2be1141b416be020e01310010e12fd11f02212120e9f1220e11471e6212c72c72e232311211211210c440040e2b60b60b6070e270b60e04,0xf12b65645545e085be75575b05fd11c775665745731e23b4343e51e131131131e331e230047227112002131e0221fd1211727121297c0fbe1212121212c0fb,0xf12122112212110120121261219011221091e241c041e072274b44fd12424e01e0fd0dcfd0f7141141e0fd125b4114c044c044121e12121e1212fd1261422611,0xfd1272fd1282b4262421e271c0217674117b47fd129227617fd0f81fd11d11fd12512117fc01e0b4b411b4c01e2b411b4fd1261e1b41b41f1046467272116442,0x1e1b41466472271124461bbbb1bb11b411217127cf177d67471d617227e0d67d6747442277421121fd12b21272e0b42fc1224fc2224fd12e2e0c124d642242d6,0x4e122121deb4e0441b414b44e07227464e2b44e1241e042cf1bb4144742fc3247fc4464e0fc54e0fd132f03b4e044b44e1b44421216faafd0f96441c01244722,0x74b44fc64e3241e042cf16414472274646446b3b36446464e2217127cf1772fb2f6c27fd11e71fd1347fd1351717fd1277767c047fc77b47e02274762b4727f7,0x42e0b422cf121212c1121bb42262b42e17226fd138224fd1392]) c l6 n6
  have l7_7:=lSF2 rd7_7 585 rx6 (dH rP 1268 117 [0x271e072cf1bb71767477227476772b4fb327b47722b422cf121121fd13a2126242e0724262e0c12c12fc02d62e0b4fc82217127cf177fb4726271c012767c047,0xfd13c774667e0b47fc9227fc824726fca2e0c12422cf12121121fd13f4224242e1fd14022b472271e072cf127174747e0b47fd1412277b372427447224fcb422,0xcf121121c02126242e0b42f75272e062642f742e146fd0de26cf12161fb56e01c012f1464646446672726fcb4466b4446f01b3b3b44424cf12141141bb4e174f,0xd1442724fd145b44e064e0241e042cf149944114e172274644cdb3b3cd4e0944fca4e0b44261e062cf1bb2146647227446e0b4b46e04464b44757370221fc127,0xc42311fcc302e0fd01c02042424fc222554242e100202200262424fd12e2254552e3010112127151541010300320020101121230722730e211007001e0003003,0xe020e340424fc32e20e12e10e370e370797fc477878070e17e107fd1470e4f130e3404e094fc54404004040e560e340494fd132440e41011212010172721010,0xe2110e27fd1470640030e1210110fc6b230e33411401e04006b3b36446455440e3300110132e031e0001722730e4105c0176472704074e077477fb670407e0fb,0xe7fc777b678747787e1fd14837fcd0707fd14a007001710711272214007011021126007e0fd1007fd1207fd0502f74243fce220027202027171212e07e057fd1,0x4822471771007737e047fcd0e121e02472372730e270200171017007e0970e07fd14a0e1477fce20e360626fd138220e1220e240e420e1424fd1392200220020,0x10112120e120e012121010e310112120e371711010e2110e070330e02e101b010212b02c11212505010102271132002fc820254577477fd1027747e1fbf7fd1,0x3c778787e1fd14c77b057012112fc983b020fca0100fd14c7002037c1020bf01fd14d0012fd1402bf201103fd14d01fd1418830110721175732e070fcb0fd14e,0x207010221f752311f703fd14f0f7002628010fd14ffce017102012212e01712705001102270062e0007720702122770e370797fd14477878070e17e10e07fd15,0xe52e20e240424fd1452e20e7110070fd1500e1da0303113e147701e030033004041e004400770e23cd0040103030110122130722710010e2300]) c l6 n6
  have l7_8:=lSF2 rd7_8 585 rx6 (dH rP 1200 92 [0x40e11040050e14040540e130e223220e03fd1510e12043007200554233227201310e010012e013120e5207c2360230030e0330030e030e1bd3010030300330e,0x11030030e04e21e2464646461e041bebe141e0b4164013100120e3612120e971161e1212c72c72e23231e222121e004040e0b60b600b6fd15100780e2700b60e,0x344b654545e065675575656775e06577431e234343e51e033131e8300472271102201e0ba17271221bafd152031e000132e031130722730e2300110122110017,0x22730e451e0711be5005e0475470e05451014100441441be4550076472710ba10402e071712172727e0272e072272e0701702012722721212705001012272e00,0x47012020717101001717197070e17076027fcf0fd154200c5fcf821e1007760e13231c81321e03f103fd0533223112b332393fd0461331b33313e0b31321e631,0x3b43fd1553e1113b33b331e03113e1b31ef21fd15633b43b4b43fd157b3b3b43e1fd1583b333b33b40014fd053fd155300110122130722710010e230e044072f,0xd1567537274afd1570e11007303312121322737371771731717137e00e17673031e107030700332207007072fd1580fd1590272100fd15a7073e2410131003e0,0x63613316311770e0c201e00110703da0b3b30e2600c900110122151171001300302202e05621b3130310221742e0552e45fd01c2006242e0556522020202e050,0x40262567fd15b0fd15c70e01b311012210110722710010e290e1400fd15b60402e10e12e10e420e020e04007078790e17e10e470070e170e0740f13b30e4f130,0xe5f13b3b30fd15c6040690e760e240010011021b37b3701707017b37b31212704001017b3211204701b341010b3670044707c4474707fd15dfd15e7e0b67fd15,0x27e200300f1977fbc07047f76b33fcf32f76011012210e1122110010e220e1b3020602200220e520e260e5402200220e020e211012210e1711710010e270e170,0x1101221500510013117022022b32b320754747567e087ba7e2b07fd15a75ba77f737e041001102001b313b33102]) c l6 n6
  have l7_9:=lSF2 rd7_9 585 rx6 (dH rP 969 31 [0x12125421212b331021010fd15431022170787b30e17e10e470070e170e07002e20402e10e820e240010100401001010012120e12e101010e211012e1410e12e1,0x110e3101101040402402020331010220161020110014004200210012233b0412bf010112123040342e3011043013102012212e131130042e310012236c5826b,0x1221e046f7721fd16131c811322bb2bbfd161212fd16231bb1fd1623123f77010112120e172723301010e2110132e0310e172270110e033001e02212113cb2e,0x1113bb3cb01011010404004020243310103301101001400402201001338bb33bb0101121230403472723e10110431e22118ca2e133110110132e031300472273,0x310013e061221bbfd163fd1630101121229505056d70212192e0300322011012215005211230032e11e5433636434e11ef40b71e43e163433436fd16454fd165,0x1ef21433b43b4434e13e1d3343343b472d3fd16513b24fd164b6bc4308bc30707b6b6007b6b67b6b6343ceb600b6e0833ce141902196146465757b0875578864,0x4688b0832e073223387736fd167f452232342e4432232f452fd1671e4001e301121e3281e30120e5110e18f468fd16a0e1b02b020118282b048272828272826b,0x1e0001e591e390e3b0e02820e31e601e30e382b02b0b00e31101310e010012e01312e0020e23fd16b0e4203fd16c3f780e02b0230018102011212505058f790,0x52823003227224011012215005823003226201610201121252505056d702121261b02e06270032233011012215005221e04270032242e03301b0102011212505,0x5b0fd16f052b02300322b02e0b0233]) c l6 n6
  have l7_10:=lSF2 rd7_10 585 rx6 (dH rP 884 109 [0x11012215005b02300322b02e033010112120e33232303e00e230031e00e0132e03110e1322330e03e00e010011914fd1707272727210197272fd17167272f46,0x84fd1711212121201212fd16a8fd17061212121f4718fd17301f4812218101e0001e3091e191e390e3fd175fd176727f480e31e001e4091e40e37f4772f7afd1,0x780e311f46fd175f7a121f4718fd17301f4812fd16afd176fd17818bf00101003bf12120e37bf72f490e2f4900fd17a1e00e019282fd17b110e17c527f490e0c,0x50e23c50c5f490e0c125428fd17c0141e201e241414fd17d212420e3fd17e2420e31e2001e041e34e1040747c10060401e04cf1e241494e0b42b41e24fd17d1e,0x5414e4d33434b4343b41e0007913044fd18072727204b024280c13821027d304fd18127b026324fd17e7d324772c13240630e03fd1812810910fd1827272fd18,0x36722826b06820062727662b0fd17c72109100301eda1e7fd184fd185fd186fd187fd188b4b4fd189ab4b8b81e9fd18ab4b4fd18bf7bfd18dfd18efd18ff7cb4,0xf7db41e221e1c721132fd1922329213b71e03113b422112b43e0b4321b4fd18afd19313b4fd1948312fd18b23d3fd19511b4f7b91fd192b4fd196b4fd1973fd1,0x8d8fd198b424fd18efd1991312fd18f23b2f7c123b71b4f103f7d0bc0b60e2300b6fd16b00780e040fd182fd19a80e0bc0e13300b60fd19480b68f7ef7f0fd16,0xc84fd183121212021212f788fd180612fd19d223f7e393f7f282c5301011212fd19588f4a404071b017818b0fd19e87003211246645775b087b05f795878e064,0x46fd19f88f2688b08e0fd1968e0337b08786632328f0ff4a833fd1978fd19e62fd1a0fd1a1f4b2f472121200101f4c2e0121240401f4712122fd1a0220201471,0x2bf21232e032442e1fd173224422f4c2e032e0fd1982f4b20110122140047b01e08770031221f4d88f80f804fd1a1fd1a42e0f4801121]) c l6 n6
  have l7_11:=lSF2 rd7_11 585 rx6 (dH rP 1215 38 [0x2001fd1a5110fd1a6112e01400412e0f481120026117fd0592e0fd1992fd0592fd19d22fd1a422c51021063e0103913f491f4e09fd1a8033f4e0913fd17afd1a,0x81b423fd17b1b4cf1e6f104e11144240ba11b3f81164ba10d9ae0651bbdba1b26646461e9be1e0fd1aabe66f82bed1be644646461a661e7c6d1c6fd1ac64461e,0x3a1a1c6fd1ad661d16646461e4b41e2b4a1e0d11c6bec6be116e04464646e01e2b21a1e1c6bebec61164461b21e16606f831bb1fd1af1c6fd1aac6a11fd1b0be,0x1a10befd1ad5abe51bbd1a10b21141e2464646464e11e041bebe141b41e041e041e26be6c66d16d164461e0be14b414e011be1a41464d14fd1b14e2c644afd18,0x44e0c646e1fd1b255616116161a6abefd18544f84be44fd1b46d1664464e011be1a41464d14fd1b54e0a4e0a4e0c6fd1b6455befd1864466464c6616166fd1b7,0x11a16bafd187446d16fd1b86446c6fd1b94e31e04befd1ba14aa44114be4c6464e2d144b2fd188446fd1b64d146e2fd1bb16161b4b4161ac666be4e164464e01,0x1be1a4144befd1bc44c6fd1bd464e0b24e0afd1b24e1d1b4b44466464d161611a6a1616b7fd1896be6c64464464e06c6fd1be4c6f2d6f84c6c61c61bec6fd1c0,0x1bebe1abca1c61abce0fd18ac6e0cc6446c6d1c6e0f854646be1f0a1b4b41a1ac6d1c6beccbec6c6be6f864be4f8764664f0a11be1aa1c6bcc6be6446bebeb4b,0x4c6e0d14664be11be1ccae0be11bebec6bc6446befd1b9cce0fd18bc6bec6d1f4fbe465546a6446e016166f881661a16baf7b446d16fd1c666c6f4fc64466f89,0x4e3be141befd18d141ac64e064fd1c844d14e411be1a41464d14fd1c94e3be4afd18e44c64fd1ca44664611616aa6611446d16f506644befd18ff85be64c6446,0x46446e01611a6a1616b7f7cb766bec666fd1ca4466d14464e3be141b4b4141ac64fd1cc44be4fd1cdd14e064e61e04befd1ce14aa44114be4c6464e3b2f7d4b2,0xf894e0d144664661e066fd1cf1a616be6c6446644b4b464d141282fd1d00800215fd1aa11715f821817fd1d03216fd1d11312122121312e03e00032e03600821,0x6121e02fd1925652623322fd1d222701012212e013223303053dc0010122fd1d22e034768280021228020fd1d31212f4dfd1acb03217202931271e02fd05cfd1,0xadfd1d408020200c58200110060e131e1313b4343e111343b213113bbd32bb327213b2fd1d572029343e041013130331313366bb661133b4bb440e0202e0b32b,0xbbb0e0bbfd05dfd1c02e1300322bb22b422b32]) c l6 n6
  have l7_12:=lSF2 rd7_12 585 rx6 (dH rP 992 118 [0xf81ddfd1af7216f83f6280101dd812821fd1d628fd1938f8140dd04fd1d7f2d001018fd1d8211224724c4fd1d9fd1da4f83f2dc444bc8c4c40707f248447b6b6,0x73003b6b68fd194b644b68f51dd482188285f85fd1d83f51011010014004122110012002bb22b492e2626e1f86220020e02622b422629220442e5424bbbb4f87,0x2200422b401011010334003711710012002330482fd05efd1b02101011212fd05e24004100131172e1b02542212b025f4f2e0cc0202e062660e066f882e13003,0x22622b42262566a46a644665757664475576b06fd1d5668fd1968446193121f4afd1c63836fd19722f893b25fd1c81813fd1d4321fd198f4dfd1c91212b0321f,0xd1ca2e14125f5019132c5210707b38e04e0bb0e0bb4fd1cc7887900988448e0b48448e0992e30202e0424bb0e0bb4fd1cd300322422b4224229c81c84192bb04,0x202e0424bb0e0bb4fd1ce2e1300322422b42242e01bb92b240202e062660e066fd1cf2e1300322622b42262117141817ba3122132e012131223353f8a0032e0,0x430072115542332272013102012212e0131230500110227436223ba82fd1dd00212101e001ba12121013121e021212b03112121011cf101ba121210131221e12,0x2c119bf02040144110040e244302bb23114e100bb43e113313401e03343e00010112821ba2ba840400110211272260220b32b300fd05d2e1300322b32e04e107,0x704874b6f8ab64783003b6b64e2b6b64e084010110104040921212101002202262bbba22002e19220e02e0424422002e04011010014003711710010220332001,0xb011012214004100131172e1ba22cc022062b300ba2e130032262e0445457754675574b04ba4e3841212b0322b22bf19133438191331813ba31221]) c l6 n6
  have l7_13:=lSF2 rd7_13 585 rx6 (dH rP 1208 52 [0x770484004784740094488448484942e1022042400430032242e002204240042e130032242e2022062b300ba2e130032e162e0010112120e372720e611012210,0xe172270e450e0101121250504574070503e007033016105011212500570077003e055330b0c15bf001013312123f4c305035020233bf3e004704301310301123,0x21312300502203370043477171191773007003747407707431311fd1de14334b43b4434e2334e00101191770e47c176007076010112120e37272330e61101221,0xe172270e333003bc2e1bc2121223cb3c73bc3fd1df3e0bc33232e0c43223fd1e03fd1e11ef41c722c73c7cb3bcc7bcc73232c42c423cb3cb0bc00b60400707b,0x6b63b638bc3fd1dfb63bc7b600b6b6c43b6b6343fd1e2c4c422c4e10c40c407b04c484b04b0c4e12e144002e0c42e03223353b13353224301011232131270343,0x803470703e06ddfd1e040233601011212404044040202433202033031e0300132e03117300348730e0373e04434fd028fd1e1fd1e23301101221400402202002,0x33443366466464e172e10fd1e342e0424f0c2e15e14633220fd061fd1e42360fd1e3304301011212304034707033fd1e33e002204330045e1445757466446647,0x575e064645e446505e1011012213004700733200234004e0fd15c44b24e27487440044004500448744b0fd1e544554e0b04e0b0e0b6b64e0b6b1b6b64b6e0534,0x400b6e03b6e0434433443440033430e150e440e040e2300445e0775464675574646556405e044747556455464466456e005fd1e60e0c40070660e0405604475e,0x64554644665e1645545ca645e005e046046b760fd1e7501011212343070707063303002204387373470e0533b73003e0443010112120e3480e140e4440e1243,0x201101221300770073003200244311319317700300334347007334e0331131fd1e831343e44343343e04e0334837003343734700404334011012210e962230e3,0x660110199170e46fd1e4c1670e3fd1e766940e170e14470e3544]) c l6 n6
  have l7_14:=lSF2 rd7_14 585 rx6 (dH rP 1218 36 [0x10130031107030e03030e230181331313473373e043443e14b60010070e230e1300b670e0b60e130304330010112120e4602e100220e411012210e12e10e3220,0x1020e230020e04330e01030e030e03030030e030e0133b73e200330013ba3400fd1e90043725fd1ea48230e12e10e52e10ef602e10ef2060c33031011013007,0x30e03030e23031311b413343e443443e1400130030e130e1330e113c8c83311347337330034301332e03bbfd1eb30322330e030331e033fd1eb3b22343e4434,0x1ef21433b43b4434e13e1fd1ec343343b43e10013e100343e240010030722fd1ecfd1ea72f8b0043e240e410120070203110e03030e2303018133cb21213e0cb,0x72273e0cb3cbc73e3cb200303de07030032740e01212b0b07227de11de556fd1e9f8b65b0b05dede66011012213470073320023e04e0004074004575748ca475,0x57554e30101121235022033047043223f4c352202020430330430e010112123470073302203343347703070430330430e0131030112321312350220337004340,0xe731011013007030e03030e23031311b413343e443443e14003fd1ee0e32e23fd1ef2e00e23dc0e420343f8c0e02b023002b0f8d0202e250505b0d7052423003,0x22722402202e1500542300322420161020112125250505602020240b02e04270032233011012215005220e04270032242e03302b0fd1f20202e250505b0d7052,0x42300322b02e0423302202e150054230032242e0330e132920e33232303e00e230030fd1f30e1332e039fd1f40e1322330e03e00e0bf0e49898900bf0e37bf75,0xbf40e240040fd1f50e14488449fd1f60e17c55740e0c500440e3419494fd1f724242040e3fd1f824240e140e4f130e1c841414194c8c84e1040747c14004640,0x404c8004b3b34fd1f714141b24b24942b24e4fd1f944fd1fa44b44f8e4e0b44b2441ef414b44b44b44b44e1fd1fcb4b4fd1fdfd1fe44fd1fff8e44b4fd200007,0x9fd201fd1fc20404fd20275757204b0242b00c1fd1fd20820fd203027fd1fe2044f2e275b026fd1ff24245fd1f87fd1f98044247b072c1fd1fa2424506f8e90e,0x130464464e064e130e7404f040464e0040e3]) c l6 n6
  have l7_15:=lSF2 rd7_15 585 rx6 (dH rP 887 77 [0x609fd20404757546722426468212010e12fd1ee007801130e0fd20006030e1f0306018212112337cb2fd1ef2cb78c7c7cbfd201cbfd2049cbc7c73e0c7c73c7c,0x7f52cb0505f8c8fd202606f8f2543609f520456bf34460010112124b04b0fd1e540b003b00b0b070b00740b0b04470032002661221b0de7b02f8d2b078b011f0,0x3556fd203b06b0e055b0f03b0664e087345775484ce745d7547554e10034434401011212b6b63050040202545202004702bf53224f4c3352e045544b6b600450,0xe011012214003740e047700302204e1873744755440034434e133744784b0443e000344005001fd207110122150030522f2e00200260075b65b6f8f5546652c5,0xf0309bb06300300fd20866ba334e030e14003011319010e13fd1f3007fd1f50e0404030e14031131b24133443fd1f434d3fd1f64b44e1b443e044344004fd209,0xe142bb24052250e54072720e142bb240e640110e06fd06505fd2090e2410c01011030e3310afd20a0e1300ba12556065e1be55a55fd20b565607500afd20c06,0x46b3af2ffd20e4fd20b0640fd20f4051814e1115745fd21054784b04fd2115e04450e142bb24072270e54055014475044575748ba4745d75474b04f905520053,0x83454fd210554ba45d745d733558fd213fd214fd2110f90d52fd2150dd002c12fd2162d5fd2176fd218fd20b34740dd07fd21530423fd2192e43fd21a223353d,0xc005fd20b32e0360e126fd21b2e15e06d75256423322fd21c227010122121230305300202e0fd21c2e00470d52dd002c125fd2162d5020fd21d2e00142504552,0x2455afd21e2d7704034fd2140502b03fd217757002038fd21f5754200143004464b743e044300]) c l6 n6
  have l7_16:=lSF2 rd7_16 585 rx6 (dH rP 900 41 [0x4bb4040fd06700fd2200dd020200c582690e140e1301011914407c1470e540e242bb24052250e5409400140e040fd21640e040e342bb24052250e540e248bb44,0x7d5470e540ab43fd22231311b21b2e0fd20cb2fd21333fd21f3b4b43b4e0b2fd20cb431133b223b43b23e4b43b23b23b23f911ef21b233b43b4b43b2b4b2b43,0xe1fd2243f9233b43b42fd2240fd2260772fd22700f907003032f923e0400133003e0ba33430e040e0ba0e03baf910e1121266762fd2192678311330030e06606,0x50e1bb2bb2b3072270e5b301818bcbc2121f2fbc7fd2182fd21a2d5783cbcb3c7e0bcf2fc7fd20e7040101121240dd04fd2280ddfd20e0202d5f932002047001,0x10122144042240020024e4844704e207074b6bcb674b6dcb647300300440e0f9334010112124072270e711012210e172270e96bb60220e660e64bb402200fd20,0xf0010112120e2fd20f72270e810112123072270e442010112125050700730070220b0501410501121245750e047700355b020e0121266762fd21b267861156b0,0x6fd2275e0665650e162bb26072270e560200538500dd03fd2203040503b03560afd22a70402c50e1d5048bb4407d5470e440040e025250e142bb240e64001311,0x914e0733730030e0440e242bb24052250e5405531311b2144b24e033d33b4434e301011916607c1670e560e262bb26052250e560441e046fd22b164144764746,0x46446b3b36446464e20e13040fd0684e0bbfd22b40e250e011051747447b0455a405445044382050344545f0c335575fd22c2d2fd22d403474006076360afd22,0xe0432e13223353dc0032e04300725542f0c332272]) c l6 n6
  have l7_17:=lSF2 rd7_17 585 rx6 (dH rP 1140 116 [0x13102012212e01312303053002202270062236d22fd22f0020212452245e04554550452f0c704034fd22c2c1758fd230fd22d75fd2310416816675575116fd2,0x316b06556ba6d26556650e1b32266072270e4be0560e150263542031101641447337300300646440040e1422bb4052250e440540e031131b2414e033fd2303b4,0x4344b24b24e2001343e044300a45544004e004e0040f040e130e2b32266052250e6be0560e0100116916076c170e4d10fd1e660e02c1bf02040440040f040e24,0x30e01040e040e040540e040e2422bb4052250e440540e4484bb407d2470e3d20040440e1fd23270e460c3303e440013300330e01016fd028121240604606d266,0x2202002700601101221440422400200244dd4dd4e2122166722731133003006fd06a6d26006650e1b322bbb3072270e4be05b30e018812112f2fbc72273cbcb,0x3c7c7bcfd06abce0d2f2fc7c7bc4e0874407704b6b6bc74b6dcb6478300300a40054e4c43404011012214072270e4501011212050e372720e7bb660220e2be05,0xe84bb40220e240405011012210e172270e811012213072270e74770e240540e05001611012215005700730072002550110122145750e04770035e1452450122,0x1667227211bdf8b6b06556ba6d26556650e1b32266072270e4be0560e15036355042bf70403438205034006036360afd233040e1484bb407d2470e3d20040440,0xe225520e1422bb40e4500440e031101641447337300300646440040e1422bb4052250e440540e05531131b2414e033d33b44344b244b2b24e2011016916076c1,0x70e4d10fd1e760e4b32266052250e6be0560e01212306036723fd234738231313e10e063010120e17080020fd235c203101060e13013282311300fd236722733,0x1e0bd3bd33003e000612010e2207001e003c20e0300da0e160e132920e3727230e230030fd2370e1332e039fd2380e1722730e030e1181331212]) c l6 n6
  have l7_18:=lSF2 rd7_18 585 rx6 (dH rP 1486 67 [0x1831121221033bf181321213c7fd23933f5272723e0cb3fd23a339cb1218cbcb2121cbc7cbc7cbb07cb8272cbfd23b3fd23a3cbe03313883311231e032fd23c3,0xc73fd23d72273e0cb3c53e4f9418212cb1e0cb2fd23fcbc7c7cb7227cbcb339cbe03cb3f944b304010141f2b4f2b414121242f2b4e480704e074070403403040,0x44010146121264704e0804e1707030034405050332244b650b600554b65b654b65b63543454502f2b5300304034070e0b60b600b6dc00780e34fd240004fd241,0x40e2b60e144b64070e17e0c47c47b670077b6007fd2427477fd243007e0b67fd2440e17e087705073dc7474074007e0fd1037477470e040e3b60b60b6070e240,0xfd2450b6c4b6e007704804b6bcb6478b60034e2b6b64e08e0fd19a4e1b6b64b64b6bc80707447b607300b6c444fd2468fd2474407704b6b6fd24804b6dcb6478,0xb60034e7f2b44f2b4e6fd15d04fd2497074fd24ac44c44fd24bb64b6484474807b64bc34fd24c0304bc4e107704b6b6fd24d04b6dcb6478b600344dd44dd4ed0,0x7074fd15ec4b64b6c44748b6704044300344b6fd24ebc4b60b6fd2434b64b6b6fd247b65434e1b6e63b638e0b6e23b63b64b6f763b6f7eb6f51b64b6343fd24f,0xbfb6c4433407073e0b6fd250b63f7f7b67b633bf3e00e0430e040040e1ce00b64470800b60fd251040e130b6434037fd252730fd25333b68b63fd254fd25573,0xb6fd256b6378330e044330040bc040e0fd2570e0fd2580b60ce0b6070e030040e0ce00b0b0fd24f0e0401011212505042e14020203e007022016102011212505,0x20202270032233dd4241801011212440220300304704e18484044332233bf30b03077bf3e1b0003e173373370041433004fd259b332040bf237034201012212,0x12e03050350202e0bf2e00470430101121264e002203003700464e0028fd25a630266fd25b8fd25c733013102012212e01312305002202270062236601076003,0x367373e0b06fd25d8fd25e033b03e177330e392230e5fd06b3fd06b30ef6092920e9bf0e09bf22990bf0e120bfe10e32e03232822352243c54f9500fd2602f53,0xfd24f312172719913b7fd25075572760b7fd23904023fd2342e032233002232360e1609fd23a04463fd262011012210ec6227990e1b0f9500220e120e027003,0xfd2350e32e23fd23b20e23fd251020343fd25a307171722177197c8171737707c847fd2520e2737476700773003d00e32e23fd23c2e00e23fd2530e220343fd2,0x5d0e02fd06d23019121727191339b2fd254313133fd2381331fd2632213133d33b43b243fd25533b43e243fd25e3e1d333fd264fd2360b2fd23d75572704032e,0x13223353fd2560032e0430072fd2620fd26463609f94044301710e010e119791717970e27fd2570e2707fd259760e077fd260003c20e52e23fd23f2e10e33fd2,0x580e4203b3360e02b020301b010e0199121290edb0f530e1247200202e1002e10e7]) c l6 n6
  have l7_19:=lSF2 rd7_19 585 rx6 (dH rP 1016 21 [0x11012210e172270ea300310110190e170e030e060403131131b2433b43e5fd26534301013012120e372720e7602fd2650030e211012210e12e10e52200220e0,0x11012214072270e84050040e22e10e52e10ef602e10ea101001212e00e52e30e5212204010112124072270e64231010112123072270e6304011012213072270e,0x640340303e1220e611713010e270e030370e070311313b4143b43e2b4343e5b40121212121221210b0522050407554054045220754303fd266bf201011212457,0x730030220545445b0b3b04e02e10b04872e0424fd2675e13e12e24240202e250503e003022b030c3303422b03e1b0003e2223e0200214330042e252c5fd267,0x2bf24c525422122125252e011b0272b0262e05b02e1b0b02121265657272e207c2c9b0226b02612e15050202022300322330110122145700730032002545e044,0x563362332201026003e0622fd268fd266bd003e2223b033b03002e08282b0220e382b00e127fd26922fd26afd06b40b00f53fd06bf9500c12001812281332642,0x2830046bff543113193130040077343639007070fd269318211931283931131fd26c313b4343e243fd2683fd26d3b43e1fd26a32b02430280f5464b001101991,0xe3706b0c1600990070e0b0c11212656566726fd26e768261c916bd6c9b06e01212fd26f5b057b08272b0fd270f01b0bd121b06b06c96bdb01fd271282fd2721,0x1f8b55f5572272cd1e0bde066b0b0cdcd6b0b06122165567227c9c91e0da6c26b06e3b060e332920e3727230e230030f430e1332e039fd2740e1722730e230e0,0x122112210101123213127034380334370703e0006775e065675575656554f29554d74775e165447e057e0c47c4787e2fd2757b075747757e087fd2767e2b07fd,0x27775747747e0fd104747]) c l6 n6
  have l7_20:=lSF2 rd7_20 585 rx6 (dH rP 1163 40 [0x7757475e085be75575b05fd2785456564457754675574b04c454e18448e0fd19f4466464857574475576b06fd2796456445775484fd27a75574654e1b04e1004,0xb046e056f967576fd27cc46687575446546445775484ce745d754784654e0004e0b04466464b057576868c46fd27d67575446456564644575768ba675754466b,0x44645445757ce4487485754f97b04e064e254547fd27f745fd280448844fd281fd2827557464e1b045664567fd283765fd284686ba755744664464b04690077,0x60e130101121233740e047700350053e1443430137303e0ba7373366b06e0ba77334400c582652254455754542e362e65225fd28522f98422662f6622fd287,0x4554f66fd288f66fd28922462e2525262624264252fd1672fd1a126242454545456446fd2852bfbf22f45f4bbfbf4e1bfe12e14744bff9826fd26e2256523362,0xe0bf227fd26f07030720401101221300437030073007200243e1436252427242202b0fd2700202e250505b0f970300322332fd28afd28bfd28c74cd3c8401717,0x7f431771917707c847fd27f0747e0003737fd269747e02f99f9a42bd00402fbabd0202e850505fd06dfd2800525542300322fd06d2e042fd28a2d3fd28f42fd2,0x713b24fd28bf992fd29044fd2723b24191912271919b2fd28131d313d3fd27411b219fd291d34b4d3b24d3fd282b44e13b4b43e0d3fd26a3443f550704027044,0xfd28cf9afd28ffd2904426cd0e11fd29210fd2930112124e00400c502024c5fd06b442002200266017102011917707067fd2830767e000b0767b076776b0026d,0x202e2505056fd28405262300322b02e06262e00506052620022722712122112122121054054c120504542e2bf2e1353522434328121919c12bf01101221400,0x37007700302203463431218fd2940bf20c3322fd2944e3224200c343e0131131940307473e10307712181319fd29593131131fd2964334343e3fd2973e1fd298,0x43233223e0fd295fd297343223021233443e1030030e03e09fd29800220e032fd29901011919c10c107676e0fd29a0c1077c1fd29b121919fd299fd29b240620,0x10112124040440202662002022044fd29a24403]) c l6 n6
  have l7_21:=lSF2 rd7_21 585 rx6 (dH rP 995 122 [0x2bf2e01232bf0253e0011012213305224002002044055b6e1334545121221121831210110132e0311730034870073304303f2b3343c435e24453322545405405,0x44fd29c5050354e0044007740e0300110122133740e047700305503e1443e2834343322434e17487400b043e447337031733443e10242e65252fd29d2fd29e26,0x55332e1fd29d3e0fd29e3e0622fd29f240192191274202202e1500530032e077117197170047e0003737e0402202e150054230032e35542e01271194131131fd,0x2a0414e2d33b443e043345542fd26733227201101971700fd29c7e000b07c17e06b0b002202e150056230032e162e0121221210e1220030e13122125252e0113,0x232327523232e16221fd1a6122f5621122c72c72e03232d3c7232e1fd29f123fd2a2131235fd2a337227220227c2362232362312e43f9b23050022022300fd25,0xb223fd2a5223fd2a22e33afd05932e1321223938223ba22c51212e23fd2a6213123f9b1223c7fd2a733223223bb3fd25c223fd2a81ef41c722c73c7bb3fd22ac,0x7fd233c73232d32d323bb3bb02c5fd2a35fd059fd2a7330110122133052240020024004b6b63354e0c209bb06c523633223e04201323033233236fd2a92fd266,0xda09bb03266226fd2aa22336fd2a5bafd2a844004062822f0100c5fd2ab02619219120040442c5423fd2ab80113193130043e0003773343e0737419211931283,0x1131b2313b4343e4d33fd2ac43e342004042830110196160066c1600fd2a97766fd260c17676121201010e3323230e230e83292323230e230060e13fd2ad0e36,0x32920e3323230e23072720e132920e330e230e33fd2ad0e2c9c90c9360e336433431311b73b71313e7634332ba1219191312373110211991326702040]) c l6 n6
  have l7_22:=lSF2 rd7_22 585 rx6 (dH rP 1104 77 [0x702037031813366336733fd2ae738331c913bd3c936330e132920e3727230e230181331313663367373e16363e064334373738ba37373e16343e1fd2ae3e7fd2,0xaf36121221057054c122bf020bf0fd2b0bf240bf00233fd2af773e06fd2b101313319133040347373e00e0430e432920e332323030e230101231913ba31311b2,0x13ba33b443343e6b434330e23043030330030e0303e2433134343e24330e43e0ba343323434ba13e0ba343e1134343360403364e00e560c330e1139c83311300,0x4733733003004301332e039f1e0e1322330e030e0331e033f1e39234343e443e043e240010e2101001916960e57c1766b060e260e432920e3323230e230bf0e6,0x989890990bf0e57bf7bf0bfbf340e240232303e00e132920e330e23060030e040300c31e00e012210e1722740e260ee9009e20e5fd26200f54b03b03060e0400,0xc30e030e439930e13e20e0c30e09e10e1b033b00ef6093390ef104030404006004f57fd2b5fd2b60e0900400f570e0fd2b70fd2b840f57fd2b9f570e2fd2ba0f,0xd2bb3060e0fd2b7fd2ba036c3440e133060669ba640406fd2b0fd2b1600c30e260e290090e1fd2b50fd2b800fd2b90fd2bb4006c360c3fd03399c34004fd033c,0x3fd033c3004606060e260604064004f779fd1639644640404040644610180e370800b00f58f010f01101060e1cd0e040040e1ce0084470800b00f59040e140e2,0x98890e7844700b0f580e192920e2b0f590e224320f570090080b00e3b00f58fd2be0fd2bf0070fd2b60e1c50e04004b00e2ce00844b00f59040e140040fd2c00,0xe14488449fd2c10e17c54740e0c50e09404004340e02332030fd2c20e1332e039fd2c30e130e03e00e2310110190e170fd2c00030fd2c2040e130313149141b2,0x4e1d34fd2c13434fd2c33434b4433c520c5002003e003010e13e093e0414334031e00e0132e03110e1322330e030e033f1e3bbfd06e34343e440319010e23070,0x1101c20132290e132230e530e03e09393fa5343e643b332293f10343223322324320101010130]) c l6 n6
  have l7_23:=lSF2 rd7_23 585 rx6 (dH rP 1280 42 [0x3323c8134343e443e04393fa53fa5343e643b349c84c83393993c8449433c839434e13e1fd28a3433439e01c83e0f1e3c8c834343e443e041ef21433c83c8434,0xe13e1fd28b343343c30e0139c833113473373300340131331914337337300344003e14e1772179c87711770c8074fd2c47e037473e110113194340303e243003,0x7043e0d0139c8331130043e244301717713177030737e000373037337001e003bd19010e23070e03da0e541912011931331e033fd06f13923311343473373e0c,0x23e0433c839fd06e34343223e14331b2313b4343e211314313bb3bb3b4343e643b333c839f1e30043223e1433c839f1e34343223e143e042ef613f10434e12e5,0x343f1012393e0139234343e443e0409093939334004bb22fd06d300320024b4b44bb3393b4b43bb4493bb3bb3b4343e643b34b4b44bb33fd2c53b4b43bb44943,0x3b43b4434e13e1f99343343b430c8332e03bbfd2c730322330e030e442bb230422fd06d0e630e044033d0332e03bbfd2c8330e034fd2c93e2443340303e0bb23,0x2403043e100320023e043c3331e0030139c83311343473373e0c23e04031e00e0132e03110e1322330e030e01921931b2fd2ca2c5121913191981931fd295131,0x2371319331e033fd2cb3b2a343e443431311b214b2433433d33b4434e13e14e1331e033fd2cc3f5a2334b2334f5b3e24433431313fd2cf131b243433b43e243e,0x1d3343e01e033f303f9c834343e1fd2973443313113193d3433b443e4d3343e143c31bb9311b23b291bb91bbfd16283b2391fd2c58fd2cfd3fd2d23b231e241f,0xd2d341e0433d33b4434e11e041e0f9db4114b24e01e631321433b41133fd2913e2b23431e2d31fd2d5314b4b44113b4b43944b21e0f9d1311d3fd26dd3fd2ac3,0xb41e0b43fd2d61b2b414b4b44b433d34433b4bbb4944fd264b43434331e00e013c8c83311300473373300300403010e1332e039fd2cb0e1322330e030e0331e0,0x33fd2c713b22331134343e443e042c57020340702037033010fd2d7b2427303fd2d802047440e4440e1404331e003013883311343473373e0c23e0403010e133,0x2e039fd2cc0e1722730e030e01bb12311831331e033fd2c813823311343473373e043e04337fd2c4733fd2c9338833fd2caf5b3434733fd2d933783e0443e143,0xe44fd2d933fd2da3e047312122121c122c5020c560]) c l6 n6
  have l7_24:=lSF2 rd7_24 585 rx6 (dH rP 220 17 [0x231e0020132e0311353472273e0c23e0403010e1332e039f300e1322330e030e01212211221231e0322132e031135343223e143e043e2433fd2da3e04220cd1e,0xe019e1c3110e17c1c1760e49900b0b060e1bd0bd0e1332e039fd2d60e1322330e4303030e31019919190e7660e16c1760101001917970e97c17600760e5929,0x2990eb322600660c3]) c l6 n6
  have l7:=(LNa (LNa (LNa (LNa l7_0 (LNa l7_1 l7_2)) (LNa l7_3 (LNa l7_4 l7_5))) (LNa (LNa l7_6 (LNa l7_7 l7_8)) (LNa l7_9 (LNa l7_10 l7_11)))) (LNa (LNa (LNa l7_12 (LNa l7_13 l7_14)) (LNa l7_15 (LNa l7_16 l7_17))) (LNa (LNa l7_18 (LNa l7_19 l7_20)) (LNa (LNa l7_21 l7_22) (LNa l7_23 l7_24)))))
  have n7:1546=rd7.length:=by decide +kernel
  have l8_0:=lSF2 rd8_0 1546 rx7 (dH rP 4381 11 [0x1e101010010010011001101010101101211211211221122101212122502202500220e350501e02f0e002e3f5e22f5f0e12e0f602e0fa0223030110110010101f,0x210010e010010e1a1100110e0101f1410101212110110110011021f1521290ef7080e22b02b021e00e2f360e0f370e11e100110e02110e680e02001e00f160e0,0xf17001e10101010100100101011010121211011012120edf222f1820e11e1010101f230b910b9101f1900b91001bd00c0a110011bd10121212101211f612112c,0x11f62b5221122c05020e240404c0004c000f24002f25242f268224822f0ff3804f270f39f63004f17001e0001e100112e1116d40e16d4682e1b386f160e1b3f,0x3a1e40101010101010010011012121210121121125020e26060f2800262b326fa10b3f2901e551e221e2f211e2f231ef80220201e20e250501012002e211f64f,0x3b1e3f3c1e130301e801e201e201e201e501e301e2f191ef2090edf1a2f0b20e11ea01e221e5f1b1101e5d41e3f141e2bd1ef20d45020e2ba0b30f11002ba2b3,0x2ba0b301e4b51e6b81e3f151e3f611eda1e2cf11cf1e2cf1ef202d6226b46b46e2f1c2b4262b326b3b360e020e110103f65101078002f0e00280e2f240f28020,0xe21310e0120e020e0f1112e01312e0f1c20e23f2a0e2203b33f3d0e0282e352512128fa21212782e2b02f222f25262e152018102012e0f1a2ba121262505058f,0x3e0528230032282e08221182f67728211081e020012e181150058230032e45252e0f5e2e082b02f18242b32e152e1f0b2b3b3282e00e060e230310103fd0be10,0x103f160e3f0ff38006fa1090e130e1101310e0ba1212660e3323230e23001130fd0bf30f17011031e00e0132e03110e1322330e390e23030e34f2700b3f29090,0xe130e1b3e030e01e1212121121120112011212121211212112112112211221221921212e35202e0035535e11e0292e6920202e0f2c2e0fa32239391e10101012,0x100110110e11100110a00101b5101012121101101100110212120ef3020e220e22e21e00e2f3f0e0fa40e111001e3010101010110110101e00e022121b9220,0xe12f052e51e02e0fa62e0fa7101212121100110212122020e2f050f05022002e330301e12121212e012212192211211b52021120112a12121212121211211211,0x22112e346464e12fd074202e002ed644629202e001e02011201e02112121212121212121121e12e1112e00202fd0752e8020291e12121212122192112112e296,0x96e22e569962e012202100a0201e0020e0902202f401001b501221221221001021221b521012121210010212122020e2f080f0802002e290902e01001b501221,0x2121001021221b5212e0a021200a0200220221e002202f411012121210010212122020e2f050f05022002e390902e01001b5012212121001021221b521220210,0xa020022022020e091e1012121210010212122020e260602002e260901e1b91ef6001e901191e701e291e101e201101e201e10edf422fd0c920e122007002171,0x2e01712e392e08720202e07272020272017102212e372712e01712e000707abc7fd0ca0e2227fd0cb76200272e272721712e01712e472727272e272017102212,0xe072712122f42707a67fd0cc07272700fd0cd2272e0727112e3711071e02021221700a72700fa82e37272e272727272e272e17272fd0c972e066006006633913,0x126216123230036e106096e090621016196e012621612006060667272690e0660311922322cd110cd1e0902192e0fa911b200b27227660099004004cd3393003,0xbd4490909b29cd9e1cd00600602020e32002002100210e22022002e312e012e0002e3502202500210e35050e12fd0d0002e3fd0d122fd0d20e12e0fd0d32e0fd,0xd4223030e8fd0d50eba010e010e3fd0d60e12e10e210e010262920ec10e880e2262b020e5fd0d70e0fd0d80e21010e010e0201010e480e020e3f680e0f690ef,0xa02e10e162920ef0062f4320e22020e22fd0dc0b920b90e0faa00b9400bdbd00c0a4100bd1bd4002e290026242c01fd0defd0df224122c0a5020e24c004c004c,0x4100fd0e00026fd0e124fab2c182248226fac04f6a0fd0e5fd0e6004f690e4416100612e141410e14b5682e1486f680e14fd0e70e12020e22020e34006400,0x2e2900262425020e24d404d40fd0e80026fd0e924fd0ea26fd0eb04fad011201e202202e200fd0d502002fd0dc022101212121e20121212202021010e35050e1,0x2002e4fd0edfd0ee102122fd0ef12123030e11e200100100120e11b5010011001e20e9faa0e010101212101012120ed62fae20e16b5c01e20010412212b31b50,0x1b3f6b0e011201e2020200fd0d60da004bd0bd410121212101212125020e24040f4400262426040e12020e33faf0e178002fd0d000280e2fd0e00fd0e80e213b,0x50e0120e020e0f4412e013fb02e00e23fb10e22034360e02fd0402e5702026fd0f60202782e2626226fd0e1226fd0e92522016b502012e06261212505056fd0f,0x705242300322fd0402e04220042fd0f872820e041b51200122150054230032e672e0fd0d12e082b02f43224fab224fd0ea252e2fae2442e00e06060e03030e13,0xfd0f90e13f680e36fac006fd0eb0e130e11013b50e0612120e3323230e230e130fb230f690e131b510e0132e031f6c0e1322330e39090e03030e34f6a004fad0,0xe130e1430e01e1010101101100110011010101011010121211001102101012120ef401e00e32e10e6fb30e0fb40e31e1010101500100110110e11100110a0010,0x1b51010151510101100110219190ef5050e250e225e11e00e2fb50e0fb60e111001e3010101010110110101e0002a00101fd1000e820e051e00e0fd1010e0fd1,0x210101315101019190ec50e153530e11e10101015001001010e011011fd0680e01100110a1010151510101416110011020ef805e1050e220e91e00011001e30,0x1010101010101101e10200110e820e050e51e10101515101014160ef005e10e410010e31e00e8fd1031b51e00e11501001001001001b5010101212101012120e,0xd72720e41b51e00e110101001001001b5010e010e650e01e00e2fd10410101212101012120ea50e152520e41b51e00e110101001001001b5010010e550e61e10,0x101212101012120ed52520e37020e01710e01710e070e020e350e057070e31710e0170e050e07127a1712570e27fb70e22074760e02757e02252217107017107,0x7227757575752725017107017757571212707057fd1060757e000fd10722752572711700700711071e0700122170057e000fb8227e022522722775757575272,0x57757577225006060e060301310e01610e46060e260e1101610e0612120e26f6d0e0727240e2403110e3411041e00e0142a24110e1722740e24040e04030e2bd,0x40e2cd0e1440e01eb01e021e021e021e001e021e021e021eb21ef0021101e42020e2f310f3102002e29090e11010e010e02010e110e020e8f6e0e0f6f0eb50e,0xd2e20e1f31242050ebfb90e252520ebb10e910e010e52e10e210e010292920ef3080e280e010282820e5fd10d0e0f700e21010e010e02010e610e020e3f710e0,0xf720efa02e10e192920ea80e182820e22020e22b10b120e3400bd004100bd14002e29002fbb242fbc12241225020e240404fd113004f6f008002882482882241,0x22f73040fd115fd116004f720e4616100612e1b316f6e0e16fd117612e1886f710e1b3fd1180e12020e22020e36006ba002e2900262b325020e2606080026828,0x8260b3021e121fd1190101e4262f311129292fbb261e521e20011f31fbd12121013121221121e32fd11b1e1001e401f31121210131221e22a24112929242b311,0x21e120e0a0f310e1fd11cfd11d0e14f6e0e250e2406010105001212b3072270e5b30e160fd11e40f6f0e11101221b3072270e6a0f310e0a0e0fb9050e2406050,0xe0be05b30e0]) c l7 n7
  have l8_1:=lSF2 rd8_1 1546 rx7 (dH rP 4420 71 [0xe09090e230e13fd11f0e13f710e2f7306030e010112120e3727230e230e130fd12030f720e131b510e0132e031fd1210e1722730e39090e230e240b3030030e,0x112011020e0502202e21e002fbe022101212121e2012121220202110e25050e122002e5c2c2102122fbf12123030112011020e0502202e200fd1240201e1012,0x12121e2012121220202110e25050e12002e4fd125fd126102122bd121230301ef2101e021e021e021e001e021e021e021e221121e92e2fd078595fd0785fd078,0x52e5fd1279fd12891e100110011011011010101010101e022112210121212101212121e055220e15fd1290e15e0fc05e0fd12b5e002e00e25050500252526040,0xde010100210e230300de01012fd07833900702003fd1290110110e23030e830fc10e2fc234330e021011012010e122007b10e11101105fd12e0e0fc306090e2,0x50500f03095590b60e750fc40e2fc5545605601610521550505e065651212fd07855a65752e067b145fc051151165fd13230030050500560e05fc6fd134050fd,0x135556fc7554f74550216110122165722745fd12b51151165fd13830030056550505e065655befd07855a5e00506005005fd139fd13a050fc8556fd13c554fc9,0x51f641e0b50fd0ed101b501010011b5b100c2110211b502c2c21101b50fd1251101212121122fcaa11fd13ffd1402211021122121250203fd12900fd141fcb0e,0xfc1050fc405fc60fd139038220e13d8020d822d82d821e03f75fd144fd1453fccfd147fd1483fcd0fd14a3fce0fd14c1f3b1e0b52fd0ee121b5212121b52c21,0x21b52fd12611212121212fd14d1fd14e212125225fd14f5fd1505fd1345fd13a5d82d82d82d82fd151fd152fcffd154001e100110200110e820e081e00e0fd15,0x50e0fd1561e101010101001100110101101012121100110212120eef0d0e22b02b020fd1570e0fd1580e011012010e220f0d0fd1590fd15a1e10101010101011,0x12121212125020fd1350fc80f0d2f0d21f3c1e0b52fd0ef121b521212011b5b120bd1121b52fbf1211b52bd1e0212121211221122121211211252256fc0506f,0xd15b50fc25fc556fc756fd13c56822f12820f122f122622f12226f75fd15c060fd15dfd15e1e06f76f776201e120112e1114fd12b50504fd161482e00684fcc6,0x406fd1621e421212121212121121e021212121212112112522545454f7454fc95fd0502fd0502622422644636360303e0013103213363fd1273391212603030,0x603600723273b1233f7513133fd16313133fcd030fd15736363e00e0630090e2b00b000f010010100219e110120e770b100202f010fd14a0e2f7644f01f010fd,0x1641010e0101060e130031e0302132e0311300fd165722733fcc31131133fd16633003cd3cd0303e2cd3fd1283394030e033fce030fd1583f7734bd3006001e0,0x212010e22070e11101106fd1670e03060e2606006096690e560fd14c0e26e0c90e061ef2101e021e021e021e001e021e021e021e221121e201e42020e2f080,0xf0802002e29090e510e010ef1010e01020e12e10e1f082420e150e010e8f450e0f460e320ea72720ef7010e010e52e10e210e010292920ef70208010e0272720,0xe5fd16a0e0fd16b0e490ea10e1b1010e7fd16c0e42e1010e01020e192920ef3080e210e2272720e1f780e0f790e42020e22020e37007007100714002e29002fd,0x16f242fd17012271227020e24004004fd171007f4600700272272278217822f47fd17304f480fd175fd176007f790e3b9202f400b90e0fd10302020071f7a00b,0x9b17100fd1780b90e07f7a00fba7ba002e27122b3122900262b3270207f45006f490e36006007822782170027227227f780e1b3fd17a0e06fd17b0b3fd17c010,0x10e11e00ebfd17810101212101019110112120e7110e88110072720e5100fd17d112010e11e00b90e0fd16c0b9707f7a7b9b510121212101212121fd17eb5fd,0x17f11b51b57020e2fd1800b30c1fd18111b5070027272781182fd1820b30b51010e221e121fd1830101e4262f081129292fd16f261e0b51101e0cf112121e121,0x21e10011f08fd18412121013121221121e32fd1851e1001101e0b51e101f08121210131221e22a24112929242b3112121e12121e020e0a0f080e1fd186fd1870,0xe14f450e250e24060f0801fd188b50e010e2500fd18001212b3072270e5b30e160fd18940f460e31b31b501221b3072270e6a0f080e250e24060f080e2500b30,0xbe05b30e39090e230e13fd18a0e13f780e3f47fd173006fd17b090e23013b50e0100fd182012120e3727230e230e130fd18b30f790e131b510e0132e031f7b0,0xe1722730e39090e230e34f4800b3fd17c090e2300b3030e01eb01e051e021e021e001e081e081e081eb21ef0021121e52e235535e12e53939001e100112e11e2,0xe12e30e12fd18d2e0fd18e2e0fd18f1e1011011012021010101011012121210121212e002020050f7c05055f7d02002e230301e101010120010110110011001,0x101011010121210101100110212120ef3020e220e22e21e00e2fd1920e0fd1930e111001e3010101010110110101e02e111220e1250e12e11e02e0fd1942e0fd,0x19510121212101212122020e2505022002e330301e12121212e0121212112112011201e02121212121212121122112e335535e125202e002ec02234362fd1962,0x2e001e02011201e321212121212121121e12e1112e002025202e60202fd1971e1212121212121212e235535e12e73fd1983630de3931010e01012020e7de343,0x10103001012007020e03030e2300110220e111011012010e12200780e0fd199065095950e2b60f7c0e3b0545050e0b60e160556565141252161252500500600,0x5654501010505121265752e067830030e056041152252261101101221657227300300556565e00a055f7d006005654505055be55600533636360030013123213,0x12323003636303030101121230603672327382330e0630b009e10e7b044fd1981010e01012020b00e010110120e170800202060e130311322322311031e03021,0x32e0311300fd19a7227330033cd3934003003003bd343030330060110220e111001e000212010e22070e036069690e7c96e0060e461eb01e021e021e021e001e,0x21e021e021ef9001e021e021e021e001e021e021e022020e2f050f0502002e290901e201212121012121201010101010101015020e2f7e0f7f0fd19d002fd19,0xe2fd19f2fd1a00fd1a10e11010e010e02010e150e020e010e4f4b0e0f800efa02e10e1f052420e120e8fd1a40e252520e222022020e050020020021002100fd1,0xa502002fd1a602e0002e312e012e0002e3502202500220e35050e122f4e002e4fd1a82e0b5b50e020212f812e0fd1aa22303002020e22020e3400bd004100bd1,0x4002e29002f82242fd1ac12241225020e240404fd1ad004f8000f83002fd1af242fd1b08224822fd1b1fd1b204f840fd1b4b500c210e46fd1b51c910b90b9612,0xe1b316f4b0e16fd1b6682e1b38c910e1b3b50e1b9202f410b90e0fd104020200fd1b70da0e06fd1b500c9c9ba002e2900262b325020e26060fd1b800262b326f,0xd1b90b3fd1ba010e010e4fd1a50e01e00e0c20e2fd1b710101212101019110112120e7110e8110b02b020e5100fd1bb112b901b90e22fd1a60b921e00b9b30b3,0xfd1b5b3b9b5fd1bc10121212101212121fd1bdb5fd1be11b51b55020e2f2d0b30b5fd1c011b50f85f8600f872f4f2b32b5112f880b30b51010e221e121fd1c60,0x101e121a1e1262f052e1112f82261e0b51101e0cf1121e021121e10011f05f89121210131212211211221e12fd1c81e1001101e0b51e101f0512121013122112,0x1a1e12a242e111242b31121e021121e02e00e1aa00f05f7e0e1fd1c9fd1ca0e14f4b0e25050e04060f0501f50b50e010e3f2d01212b3052250e5b3050e160fd1,0xcc40f800e31b31b501221b3052250e7aa00f05f7f0e0a0e0fd1a405050e04060f050e3b300be05b30e050e228002fd19d0e53b50e0171002f4e00280e0f830fd,0x1b8020e013b50e010e120f85012e013fd1cd2e10020e23fd1ce0e6203b33fd1cf0e22d8230300220220220e222d8b5022102e002e00202022022020e05021d80,0x221020202f8602e0002e2d82e87055d802002005050e17d87d82d82e10e21010e820ef1020e920e9f870e42e50e52e682e0fd19e25250202d8fd1d00202782e2,0x72fd1af262e0501d8b502012b022f4f2121250505d8fd1d1052b3230032e0d8d82e1b32]) c l7 n7
  have l8_2:=lSF2 rd8_2 1546 rx7 (dH rP 4017 95 [0x200b32fd1d272820e011012215005b3230032e482e0fd19f25252e0fd1a82e0827242b32e052b022b32e0b32e00e19b7009fd1a00e23030e13b50e01310e1fd1,0xb1fd1b2006fd1b9090e013b50e010e1f88012120e332323030e230e130b53110e131b510e0132e031fd1d30e1322330e49b2009fd1a10e23030e14f8400b3fd1,0xba090e3b30303030e010010e3fd1d40e9fd1d51e10101212101019110112120e7110e811062fd1d620e5100fd1d71ef5091191e291e701e091e021e081e001e0,0x21e091e091e701e59ce020e2fd07a0fd07a03002ce2ce2303001710e0170e571212ce00220e470801101170575750020e270027500fd1d80400110122120e420,0x201101120fd1d92fd1da2620e5c1200220e7f512002620030301e10011001101101101b5001001010e0101b51100110210101319101014161e0080e020e8f8a0,0xe0fd1dd0ef2063430e210160e561212fd07a00a6072270e140f8a01101160fd1de0e560d5005006040061e00e012216072270e140fd1dd01101160fd1df0060e,0x560d1fd07a00a0f510e160e0d200500604001710e0170e57127917123730020e27fd1e00e6202027fd1e1760e027002730023030e11211012210e32020d02b02,0x620e5c12e00020e320e02002b02003030e01e100112e111220e1251e0220e1282e0fd1e22e0fd1e31e101010110110101010110121221221012121220020e350,0x5020e122fd1e42e1303001710701772b027e0671212ce272707067fd1e507667757e000377871171177fd1e6227b07782727fd1e42672e067672e23232c10201,0x1212e11212355350202e262e33020343c132fd1e71212e012172071e07001221700fd1e87e000377871171177fd1e922772b027e0fd1d67ce27247757272722,0x622fd1ea74720012110122120052e00032e11121123fd1eb272e2323262e15235533223b12e5622363630e1101310e46121230030e7727230033030fd1ec0e33,0x3030031e00e0132923110e172273030fd07b0030e5cd30030e130030030e030301e10101010101010011001101101e001913191013119211321916fd1d8030e,0x23f8a006f8b00606030033832383263fd1ea33b7003b2003003001e0001b51b5110fd1d70116232113fd1dd0e14fd1ee383232383b20e13b71e4010101b50fd1,0x7d10fd1bb101b50fd1d711011bd10141319101314164030e24040300363433003001ef4021121e221e701e021e021e021e001e021e021e021e701e42020e2f32,0xf3202002e29090e510e010e550ebfd1ef010e01020e22e20e1f322420e150e020e410e0f8c0e0f8d0ef2052520e22020e32002002100210e22022002e512e01,0x2e0002e3002002500220e35050e1220e02022fd1f22e3801020b52e0fd1f32e0fd1f422303002020e22fbe0b920b90e0c200b9400bdbd00b9b94100bd1bd4002,0xe29002fd1f522422fd1f61fd1f7fd1f8224122fd1f9a5020e24004004fd1fa004f8d00f8e002fd1fcfd1fd24fd1fe2fd1ff8224822fd20000400fd200b7014b2,0xe32020e22020e3610061006006ba002e290026122b3122622b3225020e26f8c006fd20100600600fd2020026822b38226fd2032b3fd20426b700b3b201600b3,0xe2c9dac9fd1bc1120110da0e0fd1ef02021e00c9bd0bdda1e201c912212c91c901c9c20e010121212101212125020e2f520b30f8ffd20700fd2082fd2092b32,0xfd20a0b3021e121fd20b0101e421a1262f322e1112fd1f5261e4221e021e20011f32fd20c121210131212211211221e12f2f1e1001e0b51e001e001f32121210,0x131221e22a242e111242b31221e021e12e00e0a0f320e1fd20efd20f0e14f8c0e25050e0406010150e3f521212b3052250e5b3050e160fd21040f8d0e1b31b51,0xe01221b3052250e6a0f320e25050e040650e3b30be05b30e050e12020e23d002020e0f8e0fd202013c20e0120e020e1f8f12e013fd2112e10020e23f900e620,0x3b33fd2130e22b02303002202020e122f0d022022020202020e221f0dc2022102202202202fd2072002e2f0d2e87055f0d02002005050e17f0d7f0d2f0d2e10e,0x1b50e010eb20e81010e920eb20e5fd2080e12e50e52e85250202b0fd2140202782e0fd1f22e082722fd1fcfd1fd226fd20301b0b502012e2b02fd20912125050,0x5b0fd215052b3230032e0b0f0d2e1b32200b32fd21672820e0b31b5120012215005b3230032e65252e27224fd1fe22b3fd2042e2b02b322b32e00e09090e2303,0x3fd07b0e0fd2000630e11013c90e2fd20a12120e332323030e23030fd1ec031c210e0132e031fd2170e1322330e39090e23030e040b330e3b3303030e01eb01,0xe001e021e081e001e001e0fd2181e0fd2191ef9001191e501e290edfd21a2fd21b20e31e1001102001e20e020e080e8fd21c0e0fd21d1e101101101010101010,0x110101519101014160e1fd21e0ec65450e1101e0200101001101100110011010e0101b50011010121211001102101012120ef201e00e32e10e6fd21f0e0fd220,0xe31e10101010101010110110011001e0010191910101416110011020ef606446080e220eb1e000110b50e01e001e090010100101010e01011b5001e10200110,0xe820e080e51e10101919101019160ed6fd221fd22260e6fd1d51100110ed1e5010100120e11bd010010101212101012120ed62f9120e370201710e01710e4702,0xe070700701010e370121220e475750020752110e32110110122120e42fd22426002020e150e0fd21e2020e03030020e3c1020e3f92620060601410e01610e46,0x50e060400601610e010e36012126072270e5604110e36110e01611012216072270e56060e26050e06040060e3600d10f9260e27020e21710e01210e070e020e,0x227070070e01710e010e17012791712370e27fd2260e2207fd227760e02732110e3211021e00e012210e3202fd22826002020e220e020e23030020e3c1022002,0xe0f9327e022fd21a75761710701710707227227676f1a76701710701272b0761212707067fd22a0767e0003227f93267232e235352e3343fd22112102012102,0x2e052322c12010112125020262e130207271170070071101101221700fd22b7e0003227e022fd21b7574722722747fd222f0b7fae7272b07f91722621120020,0x211021e0200122120052e00032732e235352e336362e052322625232e16003030e230301310e01310e230e030e160e01310e010e16012120e3727230e230311,0xe3bd11031e00e0132923110e1722730e23030e23030e0bd0e030e190e3cd030e01eb01e021e021e021e001e021e021e021efe001e522020e2ba0ba02002e290,0x90e11010e010e02010e150e020e810e0a0efb02e20e162420e120e5fd22c0e552520e222022020e050020020021002100fd1d402002fd22d02e0002e512e012e,0x2e3002002500220e35050e120e122fd22e2e2fd22f0e12e0b52e08213030ef4010e010e52e10e210e010292920ef7080e22b02b020e1fd2300e2b50e0b201,0xe11010e0b9010e02010e680e020e310e0b20e490ef20fd2310e42e10e192920edfd2322fd23320fd2340e112010e22fd22d0b920b90e0fd2311e0bde1101212,0x12101212121fd235b5fd23611b51b55020e240404fd23711b50fd2380026242b51126040b51010e221e121a0101e121a1e126262e29291e2b51101e0cf112112,0x1121e200116fd2391212101312122112112212d41101e0b51e101ba121210131221e22a242e29291e121121121e12e0]) c l7 n7
  have l8_3:=lSF2 rd8_3 1546 rx7 (dH rP 4211 65 [0xe0a0ba0e16a0e01410e0a0e0fd22c05050e2606016b50e010e240012126052250e5605560d40e0141b5012216052250e6a0ba0e25050e26060e240e0be0560e,0x550e02020e53fd23a0e17802020e27020e013b50e010e120fd2380012e013fd23b2e00e23fd23c0e2203b3360e02f122e552502026b50201712e0fd22e2e082,0xb02fd232272e05016b502016226221212e0505056fd23d0525562300322f122e062b32d00110122150056230032e65252e2b02fd233272e05fd1d62242e15562,0xe00e09090e23030e13b50e01310e0fd2300e0fd23406060e013b50e010e060012120e3323230e23030fd07d031b510e0132e031f940e1322330e39090e23030e,0x2bd090e240030e01ef60fd17e11fd1bd1e2fd2351e701e0c01e021e081e001e0fd23f1e0c01e021e0c01e0c01e0c01e0c01e0c01e0c01e0c01e0c0c022c0c099,0xc0e2fd240292fd2412fd2422fd2439fd24491e1cf1c01cf1b5cffd17f1cffd1be1cf1b5cffd2361cf1b51c01fd2451fd2461fd2471fd2481fd2491f621c0fd24,0xac0fd24bc0fd24cc0fd24dc0fd24ec0fd24fc0fd250fd251fd252fd253fd254fd255fd256fd257fd258fd259fd25afd25b017107b9177570507e01212c07fd24,0xa27278220070057575778711711775022050707577827275fd25c070e111012212700200fd25d224fd25e224f952e11121124fd2602e0c102042424fd24b2e30,0x2545450504224b12e23030e1101de0e34041012c04fd24c4494a007020e0404004f530110110e8f333434004fd2620e61e000b912010e12fd263007fd2640e1,0x4fd265004fd2660e11101104fd267f030e340494fd24d44949040e5b05454004fd2680e51016fd180f2d60404641212c04fd24e44a4a447227400fd2690e3440,0x4040d5545fd26a040e141e040b9122144722740060e31141144a6b3b3604046464c04fd24f44a4a644004e0f540404ad2545fd26c040e01e1001100110110110,0x1b50fd18110fd1c0101b50fd237101b5116211421014151c0101c014161e0485252684f530e16fd26d4a4c00e15050e240c04f540fd26e00565456040017107b,0x91772f85f86270fd23807e0127c0171297fd2407fd25027278707c047fd26f0e0fd26e070e022747677871171177fd27020027fd2717782727fd27237f550707,0xfd2740020e2b9101010e0c10c110122c1fd2512e20e520e0202e10e46fd275004fd27600c1fd2770110110e41e000b912010e270e04060e11101107fd27870e0,0xf870e270797fd252272780e320727207fd2790e420b91211012212005002724262e1112112c1fd27a2e0c1020c12c12e0c1fd2532e20050502020f9622c1b12e,0x23030e117107b9177f4f72627e01212fd2417fd25427278707c047fd27c0745567757e000fd27d2e27f96247272726f97fd27f77b02e2c12e042402b91012124,0xfd2552e212125e2020242e04b12e4343fd280fd281020227242b1121020121071e070b9122170047e000fd2822e00021171177d077b372427e0fd2427fd25627,0x27855477572247782727fd283fd2844fd28577b02e00b912110122120052e000f982726d02e062e062626fd2572e2525e1fd2712e142e1363fd2872e001e1201,0x12e1112e0020251e02e00202fd2882e0d020281e12121211211212121211212121212121212252e135535e12fd2722e5fd28323fd2893fd28a6fd18206b91016,0x1f8860606e0121296fd2436fd2586696b740404400606072726fd284bf363440e34403030e0f010e340400b91010194fd2594494910120e5b044fd28970fd28b,0x20fd28c040e04f990e64040b91010e0101041e040b9142c0241140047227460e31131144b9cdb3b3cd040bde049fd2444fd25a4494b2004040f974c5343400,0x434f9a0304fd28f0e11e000b912010e22070e0606fd07d60e3c90c996fd25b669690e3b066fd28a0e040e31e1010101010011001101101101011019131911921,0x13210131919fd25c0303f5300fd290fd2910e0fd26200fd2680fd26a0fd26c0383238323f5500fd2793fd27f3fd28531e03b7fd1b4b90e130f993f9a0e0101b5,0x110e0110200110e820e081e00e0b90e0b71e1010101b500100110110e0101c910101919101019190ecfd2740e1b0fd280b0fd2870e1fd28f01ef4021121e221e,0x701e021e021e021e001e021e021e021e221e301e221e02020e260602002e26090e510e010e550ebbd010e01020e12e10e162420e150e020e8a0e010ebfd2920e,0x252520e22020e32002002100210e22022002e312e012e0002e3502202500220e35050e12fd293002e3fd29422fd2950e12e08212b5223030e8fd1240ebb9010e,0x10e3bd0e12e10e210e010262920ef9080e2262b020e4fd29600b7010b50ee10e010eb2e1010e01020e162920ef5080e220e162fd29720e1b70e010e3fd29802,0x121c01e121a126262e26261e622121e400114fd299121210131212211211221e021a0101e021121a1e124242e29291e2b51e001e00141212101312122121e32e,0xe060604c00e25050e24010150e3412124052250e540550e14a0e01410e06060e0a0e0fd29205050e24041fd06810e012214052250e350e34040540e0550e02,0x20e53fd29a0e178002fd29300280e27013b50e0120e020e2fd04f12e013fd29b2e00e23fd29c0e22034360e02fd0502e552526d02e262627016bd02012e062e,0x61212e0505056fd29d0525542300322fd0502e04202024b50201712e45252e0fd2942e082b02fd29727041b51200122150054230032e2f912e04225542e00e0,0x6060e230303fd07d0e2630e11013bd0e2612120e3323230e230e23b50e01310e09090e23030e0fd2960e0fd29804031b510e0132e031fd29e0e1322330e030e3,0xbd30e01eb01e0d41e021e081e001e0fd29f1e021e0b91ef51d4d422bad499babab3b3bafd2a0292ba2b32bab3b39001e1001162421e2485252684f560e16fd2a,0x20e14a4b91e101101101010101010110d414d4151ba101ba141650d45fd2a30e24f9b040d4fd2a500565456040121e02e012152112112011201121b522121b52,0x21121212121122112212121212e35202e0035535e11e02e2fd2a62e2fd2a720202e0d02e08203b33fd2a81e10101010101101100110011010110101919110110,0x110011021b3190ef30fd2a90e280e22b0b3b3fd2aa1e00fd2ab0e2b90e0b20e11b51b5110c20119fd2ac2a321fd2ad1fd2ae3f560e1fd2affd2b0383232381e0,0xe13b2b3b91f1b1e0b50f6b101b50101011b50c21101b50bd1101913191101131b319fd2b1030e2fd2b20b303f1e00f573fd2b53b333fd2b6030fd2b77e022d4,0x17177517177870057227700fd2b100570101577507051212e000700575750220752112b3fd2b82e111011012212700200fd2b922b3fd2ba226fd2bb42e255050,0xc15fd2a32e13003002e05c12040220025f585f596240de99d41010e0101b30f560e1de33f330e4de010100b910e24001012007020e060b30e2600110b3fd2be0,0xe11100da1011012010e12fd2bf007fd2c00e1b3fd2c1006fd2c2409e10e1b055b00e490e240e0f580e160446a6ba14166a1010e0460a064f9b655d5600fd2b20,0xba6016106fd0651446f5204041212667227600fd2c30e0660e140bd141101221667227b300600446b36b34004655b3600b300b36446b304046ba6f5960067e0,0x22fd2a0700fd2a517177fd2c41717787227e00fd2a9073f1e00f117f447017107b91272f8ffd207070fd04f127d4171297707d4fd2c57fd2c60e2227b3762002,0x7fd2c7c102e10e12e10e11010e0101b30fd2c80e020e21010c10010120e120e020e16fd2c900b3fd2ca001107fd2cb0e111011012010e270e0b3067072290e17,0x2270e270f570e070e3fd208070e1202112b3fd2cc2e111021e020b91221200500272b326c12e250052e13003002e05c120c102e0002020f5a27e022ba7576171,0x77d0121020772fd2a627787b07fd2b522ba767017107b917fd20927261212707d467f5b076557e000fd2cf227f5a26726f3042e25e12e13b3c1322b32d02e05c,0x122422010112125020262e1f9c02072e101101221700fd2d27e000fd2d3227e022b3757472277b37b322b37477b32724557226f9db321126b1200211021e020f,0xba122120052e000fd2d52762e25e12e262b13fd2aa632e2562262252fd2c72e16]) c l7 n7
  have l8_4:=lSF2 rd8_4 1546 rx7 (dH rP 4203 5 [0x6e096ba6006633bf13166b91010e0360fd2ab063fd2b600ba6e0016106c916fd20a06061212966060660072726f9d6bd0e0660409b39b30e1b0b3f01b30e3b30,0xfd07d090e240e010100bd110120e170fd2d60020fd2d7060e1bd0e2b31e0bd0bd1b32d42b311b300fd2d872276600bd4bdb3bdb3bd004bd3bdb3bd00300b3cd4,0x4cdb30bd0bdb3900f30b360060110c9b90e111001e000fd03912010e22070e06c90c99c990e1c9fd2a8c9b00e2c90fd2b70e060e2c90e461e101010101010100,0x11001101011001001221221101101100110212120ef3020e220e22e21e00e2fd2d90e0fd2da00201e120112022112e00202cc2e002e11e02e0fd2db2e0fd2dc1,0xe1212121212121212112121221221121121212e23993cce12e739391e121212121212121212011201e0212121212121121121122112e34f4c4f4c4e12d9202e0,0x2ef00fd2dd44fd2de2fd2df202e001e0201e120112e1112e00202df2e80202fd2e01e421212121212121211df212212121212112112e2df6df6e22e76fd2e1f,0xd2e260606212133b700b7991312fd2e321bf123230036fd2ddbf6b7b793391212b75b75b7b77272fd2e4b29e0fd2e5fd2e4909092121b0940049e0009b044fd2,0xe1191200101292bb9e0b091212db595798272929fd2e59e1b292fd2e61e0fd2e722311fd2e822322c51e0b22e0fd2e911b255b27227fd2e4b7990cd0cd334004,0x993003c544fd2e2b2b29339fd2e499fd2ea291e092201192202091e0221955f0672279e0b70606b09b000f069e00096fd2deb06bb9e0b09f069e1fd2ea1e1010,0x10101001001001100110101101012121101101100110212120ef702080e2282821e00e2fd2eb0e0fd2ec001e1212121212011201122122121211212128128112,0x8118b122112811fd2ed21212522538508bc303593bc5bc53822302232232282821e0388fd2ee388fd2ef39391e121212121212121212011201e021212121212,0x112112112211225225454545454a504850828282242288224822fd2f044ce8fd2f14048801e421212121201120112121212112121212112211221281fd2f2211,0x2112522568506ca50ca5ce565656822882282826228226880608fd2f31e06cefd2f461e1b11ef1081121ecb81191e4fd2ed1e2fd2f21ed82283c7cb3b8c7b8c7,0x323282823cb3cb03303b7300b73313133813133830033fd2f03621213393123213123e05b733b732323e093fd2f5330990b0940049e0009bb44ce19180010189,0x82121b09e0cbcb1212db595898282923fd2f539e03e011338338311231e0322132e0311353b23223e1903303b230043e0003343fd2f43393e3fd2f6011988080,0x911291e09221221955f06822899330660b09bb00ce9e00096cebb6b09e0cbcbf069393fd2f61e4a1e901efd001191e201e290edb03b030e11e12121212120112,0x11212121211212112112112211221221921212e35202e0035535e11e0292e6920202e0fd2f72e0fd2f82239391ef110a1e1b7fd2f91e021e0811b21191e7b71,0xe4b733636936e13e163fd2fa339361e141b31b31b31b31b31b3141b3011401e091419191919114119114211924db4ce49494e2db4049409e1ce44fd2fb984248,0x9299449e14042901e5b51e2b91e0f5c1e001e0b21e021e0811b71191ef21433b239434e13e1fd2fd3433439601e160119262116960606f066892629862906099,0x1e4616191919191616116191919199199119116ce6f0669696e29e16fd2fece669e16070701310391220030091713391212e0732923782239391239131238200,0x2303abc3fd2ff0e09300223fd3003fd3012002833901102112392e11e02292211200cc00232ce2ce02020030092e23292239392e000200392020ce2932727018,0x10891b08ca55ce1719891818787227226cefd2fd6121228b02808aca8fd30208ca883809083fd303228ce2fd30482e201013235342e3343fd2fe1212e0121329,0x22321212d90202fd3042e132fd3050202982011071189978e01e0221800a8830032e0727b084554722722fd2fa44ce28b02822fd30601102112392e11e022120,0xdf2e0003282e132353df2e33fd2fb362232df232e1fd306030301010030093e11313391312323e199336912391312900330b703932323e10e0930031e030931,0x133932231e03292311300b23223e00e0303e00030043e549339e000393e10091e40101e42fd307128101fd3081fd3091e8011291e3291e40120e5110e1b02b02,0xe1b02b021eb01e0011fd307bc1101e0fd30a1e0fd30b1ef9001191e601e290edb02b020e11e1010100110011001100110101010110121122112211221122101,0x21212250022002500220e350501e02fd30c0e12e0fd30d2e0fd30e2e080e12e0fd30f2e0fd3102230301e1010101010101010110121212101212125020e2cc0c,0xc0fd30c002fd3112fd3122fd3130fd31401e40101221e12fd3071e101fd3151fd3161e4001e3011891e3891e40180e5110e18fd3178fd3180e18fd3198fd31a1,0xeb01e0011fd307cc1101e0fd31b1e0fd31c1eb01eb01191e601e290ed8fd31d8fd31e0e11e1010101b10b11010101011bc018bc18bc1b181018181880bc0e2bc,0xbc0800b18b18b1fd31f0fd32001e2b51e2b91e40a1e10f021e12f071e18b111011b71ef7001e90ed6fd321b060e11e401011fd308fd30a11fd315fd31b101e3,0xfd3221fd322b71e2001e3091e101e191e3990e382820e31e301010101010101101100fd323b9110011fd324b510141919101911fd3254119b211fd326f5c4211,0x92b24040e24b204b204b2004b200fd32700fd328fd32944fd32afd32b84248fd32c2fd32d00400fd32db7004b2001ee01e001e12f071e18b111011b21ef3190e,0xdb044fd32e0e11e401011fd309fd30b11fd316fd31c101fd322b21e0fd3221e9091e101e3991e190e382820e31e30101010101010011001101101e0b7019b719,0x19101911921162119116b70b70e26b7006b7006b706b70fd32f00fd33068fd3312fd3328626fd333fd33466b700fd335b200600fd335001eaf5c1e6b81e5a1e0,0xfd3251eff0b8fd33611fd3371e7fd338119b8b4b8b4e2b8b4b8b4fd339b4b4fd33afd33bfd33cfd33dfd33efd33fb4fd340b40e230e222002fd30c00780e0fd3,0x270fd32f0e01810e010e112891812839380020fd33980e28fd3410e4208fd3428fd3430e028fd344fd34500280e220e322002b10e0fd3280fd33001102112e09,0x10e3202b02b00e1229220020fd33a20e120e0b020fd3462772b08b055ca171b08fd3471818787b02fd30d2878226fd329b068f4201810801ca81289181288b02,0x28fd33b88080ca8fd34808ca8e10e08b0fd349228b02fd34a82e23245542e2fd3192b122fd32144fd3331212e0121fd34b2fd34c220101d92e032e0fd33c2121,0x21229d90202fd34a2e1fd34d2fd34e02020827118b0fd34f78e011011018292811800a8e000b02e0772b0845547b02fd30e287822b044fd3348fd0c9a8e0b022,0x8fd33d8822fd350121fd3512fd3521212e432f2e55df2e2fd31a2b1226fd32afd32e601102112e091200df2e000fd3532822df2e032e0fd33e2df2fd3442e1fd,0x3500e230e33fd31300bffd31f0fd354b20e0fd32d060e01010033131212390090fd33f90e38282fd3450fd3550e2fd3550fd3560b70fd3571e00e019292fd358,0x110e18228fd3550e530e33fd31400c5fd3200e040fd3350e3330090fd34090e0fd346fd3550e01e6a1e2b81e3fd3591e2a1ef21a464646464e1fd35abbbbfd35,0xb644664461e2a1a1e1b81fd35c6fd35d6fd35e6bb6e21efe0fd35f1e0fd3601e0fd3611e0fd36211a1e3b81e2b81e1fd363bbbbfd3646fd365fd36666bbfd367,0x6fd36811fd3691aa1fd36afd36bfd36cfd36dfd36efd36ffd370fd371aab8b81e1fbd1fd1841f891fd20c1fd2391fd29911a1a1ab81fd336a1a1afd372fd373f,0xd374fd375fd376fd377fd378fd379fd37afd37bfd37cfd37d1ed5511d9fd35f1e321281fd37e1312121e3211211d922611fd37f262fd38029262821e12121211,0x21120112011212121211212112112112211221221fd33721212e35202e0035535e11e02fd3812e2fd3822e2fd38320202e0a2e08223fd3843fd3851e12121e18,0x66a11898fd38622861e9aa11afd3601e021e1b01fd3871218118118118fd388661eb0011dbfd3611fd37e1b01e3919b219191b41e2b4a1e2911db6968282116e,39714]) c l7 n7
  have l8_5:=lSF2 rd8_5 1546 rx7 (dH rP 4192 32 [0x1e101010101010100110011010110010019191101101100110219190ef7080e22b0fd389b0fd38a1e00fd38b0e2a0e0b2001e19101b21a1e1b266b282281129b,0x261e7b2b211b2fd362131fd3871e091e191b21b21e1b21166301e130119b20321fd38c1f5c3b2b2030b2b2383232381e032903b2b2a1e1313131313131313119,0x191319119b211fd33831919b233b23993b2e13e1fd38d3fd38e33fd38f939fd3900707f1c8218128fd391122fd35a8bcbc0bc0fd363bcfd372171fd3928fd393,0x1818787fd37f2fd3812878300322bc8128a18128e0fd33928fd35a2868abc8fd3946bc8e0226fd3958629828fd3960202e1121bb2bbbb0e0bbf34fd3732e1300,0x3121200101bb2fd39722bb22b41212e0bb2f34226292e18226fd39822fd399fd39a221120113bbfd39b08031e0221866f3588226fd39c860707b4822bb8bbbb0,0xe0bbf35fd3747227300322bb88b428bb2822921122112fd39dfd39e2e11e022a2211262cc2e082fd39f260202e0fd35b2cccc050fd364ccfd3752e2fd3882b13,0x322cc2e1fd33a22fd35b22cc2e09fd3a02272766216126fd3a112268665ca566fd37617166a1212e0762fd38226786b06fd38d2266126a16128fd33b26626e,0xa66fd3a26e38696fd3a3228fd3a026626fd3a42e4121424d95e0fd3654fd3772e13fd389fd321322828422fd33c22421212d9226262e1fd3a5229822112e112,0x21866a66898fd3a62e0727b38224e0a5a5fd3664fd3787227fd2fab0b0fd38e22448fd33d2442aa6226fd3a7fd3a8211221126a2e11e022a221126262e092fd3,0xa9262e362665e066fd3792e262b13fd38a6322622fd33e226262fd3962e160606e021216b7660b7066fd37a633bf13166a101232360fd38b063fd38f6e1126a1,0x612b7fd33f96e92826fd3a76b26696e00909b3b321214e0bb0e0bb4fd37bb0fd384bbb09009e0b29b244b4b49449124a1412db69689fd3aa2829fd3ab9696e0b,0x292fd3ac1e0fd3ad2fd3ae9e01b22a2fd3af11b266b2822866990cd0bdb3b34e0b20b20fd3674fd37cc533c530039944b2fd3409449b2b2fd3a4fd3a86996261,0xe062fd3b001166a02061e062a26116e22286966060c96e09660e066fd37d6fd3856b0660e069fd3906e1b4b496e4961e451ba1e321281ba13121ea242422a11f,0xd3b1224fd3b229282421e121212121201120112121212112121121121122112212121212252e25202e0035535e11e02fd3b32e5fd3b422fd3b520202e082e0a2,0x23fd3b63ba1e4c41ba1221e021e1b01ba121e28fd3b71e784a484411898fd3b884228fd3b9441e3fd359101ba1ba1b01e3919b71919fd3ba1eb94e094a828211,0x44b72491e10101010101010e0b91100110b5010110101919110110110011021fd35991990ef9080e22b0fd3bbb0ba1e00e1fd3bc00b70e0a001e4b71b7131ba1,0x901e091e191eab74a4a44828211b7429441e131313131301130113131313119191319119011321191131919b733b73b7b70b7b7303b799b73b7e1383238323e1,0xba3fd3bd31e03b7b7a329039fd3be3fd3bf90770fd35a8bc00bc171ba8fd3c01818787fd3b12fd3b3287830032e018128fd3c1122128a181288fd35a2284a8a4,0x8fd3c28bc8e022844ba29828fd3c30220bb2bb00f342e13003121200101bb2fd3c42e01211212bb2e0422a292e1822bafd3c5224fd3c62101bb3fd3c713180e0,0x770bb8bb00f35722730032e011212214a848822844ba22bb2288229121ba2fd3c81212e00220fd35b2cc00cc2e2fd3b92b130032e011212212a242e08242ba22,0xfd35b2e1cc2e09fd3c92277266ba55ba2e07227fd2fdb0b0ba2e018128fd3ca122121262264a8a48fd3cb844c4c444898fd3cc228fd3c92442bafd3cd2e14245,0x542e242b13fd3bb43221212e012142a212142e01212122a4224242e1fd3ce2294217144a1212e1772484554742fd3b424784b04fd3bd2e0112142a24114e2849,0x4fd3cf2e14224e1224fd3d048282e162ba55ba2e13bafd32e32e011212212a242e092fd3d12862e042fd3c32e14066066b700b7bf33ba9e03003992121121269,0x964a4a44b7b78282bafd3d0449e04490b3404940044fd3b64b0440e049fd3be4414120010144a212144941412124a4e184fd3d22424fd3d394e094e013144a10,0x12320b3404b24004433c5340fd3bc043fd3bf44241e042fd3d4142a24114e22284b74e194e0fd3cd4e094b79b7066066bb00bab0babbb09009e0291e092fd3d5,0x12214a948228449b769964494940ef1010e010e55e10e210e010298980e150ef2050e250e225e10e5fd3d60e0fd3d70e131310031523251320e1550e13235358,0x355fd3d8355fd3d905050e23030e2505500553353003cc8cc850030e05005050503500535b1353530305ef3005150515e5d98d98d9448515251525ef10052505,0xe3b15e5a5250525fd3da44fd3db5fd3dc505e0058550515150515252515250505e0052525e20505fd3dd5585efa0df8df864465ef6064462e55e02502052525e,0x82e252525252525252552525252df2df26242e15b15e5b15e6644606060707b79b79b72b7233007385fd3de57bf853530036fd3dabf60330404044727266440,0xe0440e649bb4ce00240e44e17080e35050040e24470800205040e140047fd3df7405442824b2fd3e03784553554784004742524784b70e0cd0449b2433003003,0x4e103304e00040e0fd3e10e05020ce0e1550e1780e22070e0b70e1b09bb9b00e46fd3dbb0600b00e0660e040ef3010e010e52e1090e210e010292920ef902080,0xe22b02b020e5fd3e20e0fd3e30e02020e2202003100310200200fd25d0fd2b9bc002e23122bcabc1fd3e4fd3e5223bc00bc2bc2bc25002003800bce0fd3e6b10,0xe0bc0bc0bcfd0850bc0bc038220e1302022c4fd3e72c42fd3e82e03fd3e9fd3eafd3eb3fd3ecfd3edfd3ee30302e25252e2fd1da2fd22424fd25e2b3fd2ba204,0x120b314252e2a2a2aa24a2a1224122522545454a54a54a504850c42c42c4fd3ef22422fd3f0c48fd3ef204822aafd3f144fd3f2fd3f3fd3f4404fd3ecfd3f502,0xe55252e20412061262624f9526fd2bb4252e261224122ca2ca26ca24ca252254850ca4cafd3f6b15045454ca5ca4cafd3f7568224820c42c426224226fd3e940,0x604fd3f82e0644604f5ddcb108b6dc0e2b60ce08b6dc0b0f5d805504fd3f90f5d40b6b60b6e10e0b6dc0dc03dcfd085b64b640b60b60b60b60e240f58b6e1300,0xb6b8b64b6300b6b0fd3fab64b6fd3fb3fd3fc030fd3fd54fd3fed7b1485d75fd3ff454a4b8485d75d2fd40084fd401fd4024f5dfd4035e5aa5abe5aa5d75d75d,0x74d754d7fd3f75a5be5e2f515f92545f59be55ab8ab8ab844ad25d25d2fd404545fd405fd40644fd4072e5588c4ab12f0cc42c4fd3e724fd3ef2f0c42e252526,0xb12b162626242642526282ca2ca26242450caa4b15045ca4fd3fa545ca4fd40456b16b12e064462e1a2e002e752e2fd3e82e0fd3f02ec0202e5ca2efa035e0fd,0x3fb35e1fd405534360330393b73b70023233fd40823233fd3e930033fd3f136030332b723003303543fd40903343fd3fcb7fd406323263e00e0430e2494bb40e,0x44e12020e340fd40a0e1db00240e340e0500f5d04480b100202040e13032233fd40b33fd3ec322033fd40c3302332e03b2fd40d3305034fd40e332e033b1330e,0x330393b23400300334343003e04e0330040e1c4fd40f0e1220e0fd4100e02020f060e050e0fd41102080e030e1bb99bbb00e46fd3f2fd0616b00e4fd3fd0fd4,0x7660e04003fd4120e5393abc3fd4133300330230fd4140030534340e230e23030e44330ed10e010e92e1010e01020e12e10ef7020e42e10e6fd4150e0fd4160,0xe7393cc30830fd4170030bc34340e1300200dc30e53030e44330e639b73300330b230fd4183e20b20e13030e330e4300606003100310e23030e240631b72b713,0x24004b733b7300364464fd419b7383232383fd41ab20e04030e24040300363433030ef6010e010e1dbe10e1db44db010e01020ef80fd41b44fd41c080b10e220,0xfd41d00fd41e0e5a0e5b20030fd41f0e1339a33b2fd42030b730fd4213e20b70e33003003030e030e730e03fd4221b5310fd4230b931b2b22a32b2fd4241fd42,0x54fd426b2383232383fd427b70e1b20b20e23030e240b34004b233b23003b244b24030e240403003fd4283433f9e030c30e01010e01020e010e820e080e7b70e,0xf60f06baf06ba0e164460ef0064460e3]) c l7 n7
  have l8_6:=lSF2 rd8_6 1546 rx7 (dH rP 3764 95 [0xe33fd42a0e33002393abc3fd42b3390e0780e1220e070e020e23030e33fd4140e630343fd42c0e03f33330e2393cc2020e33080e230fd4170030343fd42d0e1,0x30023930e030e020e23030e430e0fd42e33027270def33fd42f0f330deca2ca2ca9ca9b0b03780f3303f33fd430070478242f0c7556fd41bfd428640ca04f33f,0xd4310445b0b05443003e0f33fd42e3443662323030332d92d9339353223e143433fd43202032203053e05030343e2433fd43303030430de40494a73840070043,0xfd43440044ca340e043fd43533272742a2447227554e15b0454334e00330393df23230020033fd43630053e00033ca232332df23533b123223e1fd41c365353e,0x54360e9300339b73300300303003b70e13b20e230e030e53fd4180e2f0403e200330e230e16060e63030303040630034004b733b73b7b7364460f04b73030300,0xb7a3f9e00300fd41e3f9e004030300b74fd4370040403e163430e130fd4380e1339a33b2fd43930b20e330b70e230fd4213e20b70e33003003030e030e030e43,0xefa0b70efa0f069f06964460e8c30e6644602020e3220022002100210e22022002e712e012e0002e350022002500220e35050e12fd43a0e12e0fd43b2e0fd43,0xc2e080e12e0fd43d2e0fd43e22303002020e22020e2fd2630fd2bfcc002e29002cc2cc25020e2cc0cc0fd43a002fd43f2fd4402fd4410fd442008090e2b1b10b,0x180e2fd2640fd2c0bc008e29008bc8bc880bcbcb10e2bc0bc0800b18b18b1fd4430fd444009090e2fc30fd1990e24fd2650b3fd2c100fd445b94100b31fd446b,0x54004b29b299009b2b244b29b21fd447fd448424192b2a40b24fd3f90e24b204b204b2004b200fd44900fd44afd44b44fd44cfd44d84248fd44e2fd44ffd4500,0x400fd451fd44fb7fd450004b200b2a0e16060e26060e341006104fd26606fd2c24004b79b799009614241626b744b764040e24b7004b7004b704b70fd45200f,0xd4536842486264466b7004b20060040e72090e055002fd43a00780e0fd4490fd45200b0fd4540e39e2b0fd4559e00e2b0f5d0e130e450b044fd4560e05b0fd45,0x7fd458005bc0e22090e122005b10e0fd44a0fd4530e15959b60dc0e450545b05990e1b60e250e0b05fd45902772b022ceb0ca070b0b0fd45a0b00b0787b02fd4,0x3b2b078556fd44bb060f03b0fd45b0b00b0b09bb940b004b0fd45c04b04b0fd3fab055b044b000b055b0b05445662552422d933552e045b1554e105052202045,0xfd45d0505bb559b6b635535050545e144fd45e5fd45f050504570044fd46074840e0f0340494a440e044fd4614b0440e04b0fd462552772422a44742fd43c247,0x8554e1b04455b04554e0020f2e5fd46305052e0552f2e22df33552e0f2e5b1556fd44cf2e60550595bb5005e100fd4645b05b65b6fd3fb3553fd4575e14660e2,0x9090e13fd44100bffd4430fd465b20e0fd44f060e59e2009030e3f040e0b05b05fd45800fd45940e240e59090f04b70f04f040f04e0b2fd46604fd4500f04406,0x60e2606060604064004b79b7969b76644640b74fd3fc040040040406fd467fd468664460e040b7040fd4690e14499449fd46a0e1455b040b70e49090e13fd44,0x200c5fd4440e0404030e140e4a0ef60fd4510efa0b70ef209e164460e1fd3fd0e264460e0a0ba04100fd22c005fd46b005fd46c0e24d404fd46d0e142bb24052,0x250e540c0604fd46d01414e16fd188f506e01c016c066a660e07557600fd46e0040400660d5556fd46f006640e26060610e25050e2406060e24fd0650050e166,0x2bb26052250e560464a4ba0e044f9b455d5400fd4700e114104fd0651ba14e07557400fd4710e0440464646464ae0464646464aab36b364664b36b36b36b3664,0x464aaba4ab8ab8ab8ab8a64464fd472fd4734d7fd4744fd4754fd4764aafd477fd478fd479fd47a64466446064fd47b04fd47c457574aba448ba455244fd47d4,0xa400fd47e5e04e05fd47f54784b04fd4805e04452525e00505d92d92d95d955afd4725fd47345fd47f5225a583fd481fd48235e205055fd4725e0fd483565fd4,0x8400565402ec02120212ef1012e012e852e25202e0035535e1fd47352e1fd4852e2fd4862e2fd48720202e0a2e08203fd4883fd48905505a5ba54855fd48a5e0,0xfd48b54ca252542ba245d7552245d73fd48c435e1450660ae15524004e0d500fd48d0546575766a8a8aafd474a478545d7fd48eb0b0fd48f55445afd4745d5,0xfd49066060406044ab744b7b740e044fd491455d54b20e04e033fd48e40fd492043fd41a0e0440e6bb9bb9db0db00afd4750b0fd481fd48cb040fd4920e1b20b,0x20e7fd4750d500500606040ef2010e010e59e1090e210e01029e10ef9080e22b0fd493b0fd4940e1fd4950e2a0e0b20e2fd4960e0fd4970a0ba04b700fd49800,0x5fd49900d5fd49a0e04b70e149bb4404fd4824b00e140fd0670e1400660b2b2ae0fd49bb2fd49c0e04004d555d54400460fd46e0fd471b2e3fd476b2fd48033f,0xd48f43fd41a040fd06700440b2fd4760660031310031b2b22a32b2fd49d1fd49e3b20e1b2b2383232383fd41ab70e13b2b2a0b20b20e23030e2fd2690fd2c3b2,0xb2b233b23b200b23b2e20300b200b20b20b203003fd49f3fd4a033fd4a1030fd4a2070706d5fd4a30d5fd4a4655bc2bc2bcabcabcd5fd4a5abcbcfd477bc47,0x8fd4a6d5fd4a74d5fd4a8d5787fd4832fd4852d57830030040bca4d5fd4a90e1bcfd4770e05564465005d5fd4aa0e5bb2bb2f3400afd478052250e140fd4ab0e,0x3fd4ac0fd4ad0e5fd478050e050e16fd4ae004fd4af0e3a0f350e1fd4b0fd4b10e14fd4b20e2bc0e04060e3bb2bb2fd479072270e5fd4790e05005505a5cc252,0x5fd4b3fd4b425254fd4b55005005bc54560505cc2cc25ccfd47a5e02e0fd4905b130030e25fd47a05050fd4b652727066fd4b706fd4b865562ba26aba6e04786,0x6a522070762fd48626786b06fd49f55406a46fd47d044566544600fd4b955d5fd4b654456fd4ba2525050542d92d955a4552253fd493435545a55455050545e1,0xfd4bb0504506404a4a5e0400446400fd4bc5527275542a24472274b04fd4a05e04454554fd4bd405505a5ba25256a200548550a055fd48a5e000fd4be5625256,0x2ba265e02e065b13fd494635e365fd4aa5e140606060669b766ab76b76e133bf43b766a0e3360fd495063fd4a100406a46fd491044066065d556fd4bd440e044,0xe649bb4db00a404fd4884b00e340b20040e2d50fd4bf0050fd4c0040e140046fd4c1440fd4c244aa44b2fd4c30e04004455d5460e0cd0bd49b244b24e033c53,0x30e0440fd4ba440040e0fd4c40e0fd4c50a0ba0e16a0e14b70e0a0e0fd498050d50e060e169bb6606fd4896b00e260fd4a20e360e140410e060600fd292050,0x50e24c040fd0680e142264052250e350e14040540e040fd0684110e116b31667557b30060044b36446b344b36b364004b3556b300600466ba6fd3ff60060e046,0x44aa44c0fd4c644f54455d2400fd4c70e141140fd4c816414475574006006b3b3644646440046010e140fd4c8b32266052250e6a0ba0e25050e2406060e1400b,0xe0560e055206404a4a44fd4c946400fd4ca5e1775484a4e05fd4cb54784b04fd4cc55a4a44554e02552ba2266545fd4cb522565836fd4cd35505055beba55a5e,0x1d7505a55d7065e2fd4ce554fd4cf00560452ea02120212ee12e012e852e25202e0035535e12e1fd4d02e5fd4d122fd4d220202e08202a223fd4d33654805505,0xa5d955fd4d45e000fd4d554a2552422d945e02245f0c3fd4d6435e045545e0455775ba686e0552478545f0cfd4d76b0655066fd4d806fd4d966ba6aba6406a46,0xfd3fe0464d2fd400655644600fd4da6405d2fd4db440e146fd4dc440fd4dd44aa44b2fd4de44fd4df455d2460e1b3404b24b24e033fd4d740fd4e0043fd42700,0xb24b244004e00e1bb69660b06fd4d6640fd4e00e160b70e1fd4e10e1fd4e20d1ba00a0fd4010e360e0d20050e046040]) c l7 n7
  have l8_7:=lSF2 rd8_7 1546 rx7 (dH rP 3968 39 [0xef10b9010e010b50e59e10e210e010269960e1fd4020ef6080e226fd4e3b060e4fd4e400b70e0a0e04b20e2a0db00fd4e5005fd4e600d2fd4e70e04b20e1494,0xbb404fd4cd4b00e140f040e040440e0400660b76b76e0fd4cc3360e043fd427040f040e06066b76ab766fd403404044600665d254464004406060e2303003100,0x310e2606b700b7b733b731b72b713230036b7b76b70303b7006b70e0b700b70606038323832300363fd4e833fd427b23b76a0e130fd4e93fd4ea00770bc22bcf,0xd477bc4786d2fd4eb4d2fd4ec6787fd4ce2fd4d02d27830030e06d2fd4ed0d2fd4ee655bce0abcabcd2fd4efabcbc40bca4d2fd4f000bcbcd20fd47700bc0055,0x64465005d2fd4f10e1bb22bbfd478052250e140fd4f20e360fd4f30e4bef3400a050e1fd4780e050e050e16fd4f4004fd4f50e160fd4f640fd4f70e4bb22bbfd,0x479072270e8a0f350e0a0e0fd4f80bc0e04060e0d10d2fd4790e25052265fd4f945fd4fa5220550cc22ccfd47a5e02e0fd4db5b130030e05505a5cc5005005bc,0x54565cc5cc05cc50fd47a0055050fd4fb52772ba226e05e0478242f0c7fd4286b0655066fd4fc06fd4fd6556ba6aba6406a46fd3fe0464d2fd404655644600fd,0x4fe55d2fd4fb54456fd4ff2552422d945e02e045b13fd4e3435545802052245a050554d955a5545e2fd4d40505a545e1fd5000504547844a5220702772422a44,0x742fd4d124784b04fd4e85506404a4a440a044fd4c946400fd5015e1a4a445544554fd502465ca2552ba2266545b12522536f2e35505505a5ba55d7050a5e100,0xfd503565be5e1fd40565e0fd4f15e140660b7696e0bf3360e043f9e040f0430e06066b76ab76b766fd406404044600665d256fd502440e0440e2494bb404fd4d,0x34b00e240fd4e90040b20e340a0e24db00a0440e2fd4e50e1ad20fd5040050fd505040e14043b244a0e4b340494b24e033c5340fd4e4043fd4ea0e046fd50644,0xfd50744aa44b2fd508440a044fd4df455d24600b244b2b244004fd4ff4400460b70e1bb69660b06fd061640c30e7fd5090e0fd50a0a0ba0e250d20e060d10fd,0x4070060e34181818181e281818188b1b18b511b5fd42afd087fd454fd087fd4a3fd087fd4edfd087811b18b18b18b18b1b5b51c2c21b51b51fd50bfd50cfd50d,0xfd50e02020e22020e2b90b9fd05d002e29002fd3912fd3c125020e2fd4a40fd4ee080028282fd50f0fd51001eb01e081e121e18bc1e001e081e081e081ef9081,0xe081e18bc1e181e081e081e081e088228bc99bce282828282fd5119fd51291e281818bc18b118181818fb01bc181b11fd1cd1fd2111fd23b1fd29b18bcb18fd4,0x2bbcfd455bcfd4a5bcfd4efbc8b18b18b18b1fd513fd514fd515fd51600c414100418242bc14880e2528bc8bc520e1bcbc4fd4a84fd5174fd4ec4fd518080bc0,0xfb10bc0bc0fb705050e240fd2c54bc080bc488558bc008bc4485800bcbc5dc0080fd4140bc0f5d0bc4fd4a90bc4fd4f00bc80058b1545fd519fd51a040fd51bf,0xd51cfd51dfd51efd51f88fd5208bcbcdc8b1dcbcf5dfd3e6fd521fd522fd523fd524f2a88fd0ca8b1b18fd1cefd1e0f90fd226fd23cfd26ffd29cfd2c68e1fd2,0xff8fd3418fd3948fd3c288b18b18b1b18b1fd525fd526fd527fd528fd52900212100212e21220e1250e02282e0fd52a2e0fd52b02020e22020e22022002e5002,0xe30020e35050220e0202b12e13030b388fd0cb4ddb348b1b38b3fd1e1b3fd227b344b3b304140b3148dd48e1fd3008fd3428fd395448fd52c14241824dd484dd,0x4dd4e2fd52d404fd4ec408b18b188b1448b1fd52e88b1b14240b12fd52efd52ffd53044fd531fd532fd533fd5344042fd532048860616160618262ba16fd4a86,0x606fd53560b12628862fd536060fd537fd538688f3d686e286b16fd1cf6fd2136e2fd028668e2fd3018fd343868ba686b16fd42c6fd4566e28b18b168b18866,0xfd539fd536fd53afd53b60e7b10ef103298b120e6892920e1b10ed200b10fd53c3b13b10e5fd53d0e12e382822502053fd53eb12302038e02e252523b12b1322,0x32232fd2712fd2c7fd08825232b18b1232fd3442fd3962fd3c323b15b1b1fd519b1fd525335fd4573fd4aa5fd4f152e03b1fd52e3b1b13fd53f3fd540033fd50,0xb03fd50f307073e093b7fd5113fd51333932fd54123fd345303b7fd51a3fd5260e030fd54203fd4580073833fd5347382323e1fd52ffd530336fd539723fd543,0x73823003bf3e00e0fd54430e0b0fd50c0e79e2b0fd5149e10020e2b0fd5270e6b00b044fd536b00fd5450e0b0b0fd53f7080020fd5460fd5440e130037fd5477,0x30fd548332823fd549fd54a300fd54b37833fd538322378732fd54c2378330e033fd50d03fd5103e193b2fd5123fd515339303b243fd5280e23e14fd53133fd5,0x3afd53b3003c53300fd54d0e0fd54e0e0fd54f02090e2b0fd5500e020e070e0300b0fd50e0e39e2b0fd5169e10e3b0fd5290e4b006fd532b060e0b0b0fd5400e,0xfd54d1ef0101e021e021e021e001e021e021e021e221121e201e42020e2f340f3402002e29090e510e010ee10e01020e12e10e1f342420e150e020e8fd4ab0e,0xfd4f20e320ec52520e52e10e220020a2e10eff02e20ef40fd5510e9329290090e7323230e0303030fd5520e33060fd5530030fd5540e1332e039fd5550e1322,0x33030fd5560e33090090e130e030e030e0fd557040e82e2002e00e720e02e20fd551220e5fd5580fd5590e2fd5580e12020e22020e361006106fd27506fd2c9b,0xa002e290026122ba1226fd3982bafd3c525020e26fd4ab006fd55a006fd4ae06fd4f40bffd53d002fd5516822bf822622bf226b700fd557b200600fd5570efa0,0x10e010e12e10e12e1010e01020ef602e1020fd55b0e5fd5590e22e10e12e10e1fd5580fd55c0e52002e00e320e020220e1fd5580e5b314100412e1fd55d14fd4,0xf20e14fd55e482e1c584b20e1fd553b70e12020e22020e24fd2760b3fd2ca4002e29002fd399fd39a24fd3c625020e24fd4af04fd4f50c5002c522422fd55300,0x40e31b5010e0d001020e010e720e2fd55c0ef602e10e12e10ef002e10e11ef0101e081e021e081e001e021e081e081e681101e48020e2f350f35030028282303,0xe510e010ee10e01020e183380e1f354480e180e020e8fd4b20e0fd4f70e080ebfd4f80e283430ef5010e010e52e10e210e0102e20ef3020e3202e10e5fd55c0,0xe0fd5590e08090e23030e240b300310031400483383003fd39c448fd55f13231824030e240404fd560003fd4f7003003883483383238323003003b7003b20e36,0x60e23030e33100310606ba008833830033182ba13268ba68030e23fd4b2006fd5610060603b1003fd562383238326838833b7003b20030030e4fd06bfd53c0e,0x320eefd5620e12e10e2802b02b00ef6092920ee3030e2303fd5560e03030e3329230e47272003030e23030fd552030fd5630e13328239fd5640e1722730e5303,0xe230e03030e13030e01ef2101e021e12cc1e121e001e021e021e021e221e021e621e22e2cc595cc5cc52e5fd5659fd56690202005100510e22020e250551225,0x1225002e2cc002cc242e155252cc0e2580e15e0fd4b55e0fd4fa5e0002e00e0fd4170e05505050025fd5672525fd56804020212120212e212e0020252e2fd538,0x22fd52b2ef6135535e12e53fd569362e65252e0b02e3b02b0fd52b0202e5550502e0b0b02e2b0b102e13e00302e45252e2b02fd228242b3204120b314252e2ce,0x2b02fd39f242ce12241225225454545454fd56a504fd4fa50b02b02b0fd56b22422fd56cb08fd56b204822fd56dfd55bfd56efd56f44fd570b0b0b14048b002e,0x10221b521220d0212e0a2e11f072e0020252e2fd53422fd52a2ef6135535e12e2fd5712e1343c32e65252e0b0fd52a2b02e0b02e002b0fd57202e7550502b0b1,0x220202e0b0b02e1300322332e25252e2061fd573b520fd574b96126262626ba252e26122ba122ce2b0262ba252256fd4b5506fd57550fd42d5b0565656822b08,0x20b02b02622b02268b0060b0b12e06fd576b0fd577fd57862e6f0c525fd567b0fd579b18e02b0fd56b2fd571b02e25252b1b12b182b02f932f962f5afd089252,0x822822ce2b02fd3a02fd3c92850b1ccb1b150fd42e5b05fd4b65fd4fb58b0080b02e0fd57ab0fd57bb02e1fd55b2e002ea522b12e0fd56c2ed0202e10202e1b1,0x2efa035535e13fd57c3fd57d0330393fd565300fd5680023233b12323383e1fd56efd56f336fd57603033932fd57e20030fd57f03fd459323233b123030fd57a,0x3e00e0fd58030e29e10e3b00fd56944b0b00fd5500e19e0090020e3b00e0b0fd57c80b1002020fd5800e13032233b1338322033fd5813302332e03fd582fd583,0x300fd584332e033b1330e0330393fd5663004003e14fd57033fd577fd578393fd346003030fd57b3300fd5850b0fd5450e0fd5860e0202090e420e080e030e19,0xe10e3b006b0c36990e1b00e0b0fd57d0e0fd585]) c l7 n7
  have l8_8:=lSF2 rd8_8 1546 rx7 (dH rP 3991 128 [0x181818181e281818188b1b18b511b5fd42ffd08afd45bfd08afd4b7fd08afd4fcfd08a811b18b18b18b18b1b51b51b51bd1fd587fd588fd589fd58a02020e220,0x20e2b90b9fd08b002e29002fd3a12fd3ca25020e2fd4b80fd4fd080028282fd58b0fd58c01eb01e081e021e081e001e081e021e081efb081181e588228cac4bb,0xc4bac4bac482828282babbfd58dbb5061415041624261488485052684fd43060406fd58e52504a4ca56565fd0f75ca5ca5fd1065e265654564ca585ca488558c,0xa8ca86446585ca5d7584fd4315ca4fd45c5ca4fd47d5ca4fd3fe5ca858565456446fd58ffd590fd591fd592fd59388fd5948cad78fd595fd596fd597fd598d7c,0xafd3fefd3f6f3e88fd0cc8b1b18fd1d1fd1e5fd215fd22afd23dfd27cfd29df5b8e1fd3028fd3488fd3a28fd3cb88b18b18b18b1fd599fd59afd59bfd59c0ef1,0x10e010e58e1090e210e010298980ef3080e480b10e2208b18b10e1fd59d0e2fd55c0e0b20030313130318232b013fd430b0030b0fd59e3830323838832b003b,0x2b0fd52b383fd0cd3f4a3fd1073e6fd27d3fd2cff4a8f4a883383fd3038b0fd3493fd3a38fd3cc883383b0b03fd4b9f4afd4fef4a38338383833fd59fb03b0fd,0x5a020212120212e212e0020252e30202fd5382282ef3152e135535e12b12e7b13f1f362e252526b12b16262624262e142526282fd3042fd34a26242e245b14b1,0x5454545455fd5a222f0c56b16b12e0b1b1fd5a3fd5a46446fd5a5fd5a622fd571fd5a7488066fd58706fd58b627276e09ba662ba26ba606b766fd59906e05656,0xe2bf73866fd55c700232360fd59d063fd59f33726fd5a87682bffd57a36636c566b06e00f01b0fd5880b00b02727b09bb9ce2b0240b004b0fd59a044fd5a95b0,0x544b000b0b0f1fb0b0fd5aab0e044b07b08272b0fd5abb06b06e0c5b02fd5ac7fd5ad7fd5ae2fd5affd2fdfd5b0282fd5b1fd5b2fd5b3fd42855fd5b4fd5b5c5,0xfd5b6478242fd571766b0b00cdc5fd5890c5fd58cbdf97f30c59fd58d9fd3a4fd3cd40c5b24c5fd59b044fd4bafd4ff443003e0c5fd57b34436b0b06267fd5b7,0x762fd5b8622ba655607066fd52b020678762fd5b926786b066066fd58a060c969bb6606066fd59c06e2b0660e06b0fd5a066b0e06e2b061ef2101e021e021e02,0x1e001e021e021e021e221121e221e221e02e1d95bb5d95d952e5fd5babbfd5bbbb2e2051205125252e25252525512251225252e2d92d92d9242e1552e1505fd4,0x3250505e0a5e085052e15e6fd4d4552525fd5a22525fd5bc44fd5bd2ef00b12e0a2ef2135535e1252e134362fd5be2e2b122323030332fd5bf2fd5ba33935433,0x4fd5bc0303232363e4f2033fd5c1343e0030bf3040b3242b3bb449fd5c224240404545b04e0f1f484b1242423434fd5c34fd5c404040f204e03344b120040024,0x2233fd5c53322332e03fd5c6fd5c73534332e033b13e0433802032233b10303fd5bb3394030343e4433fd5c80303fd5c9432fd5cac1fd5cbc1fd5cc22fd32122,0xfd5cd455482284433fd5cefd5cffd5d00606bb9bb944fd5bd0fd0610b06b06e03434fd5d10c30b0b02ef2035533552252e4fd5a52e1fd5be22343f20320432e3,0x3bf2e35252e203120312232232fd2812f9cf4c252e23122fd5d21223fd3052fd34dfd34e2fd3a52fd3ce252253fd43250fd5d3fd5d4303fd4335fd45efd45f3f,0xd4bb5fd500538223022322322bffd5a62bf2fd5be2e03b7fd533b138fd5d103fd5c3fd5c43fd5c8fd5d12e553532e3f2034332fd534220202e43550202e0fd5a,0x72e14330202e0b020e01010e01020e010e820e080e3b10e0b70ef802e1090e192920ef102b02b020e1fd5c901ef2101e081e021e081e001e081e081e021e281e,0x281181e281e08228ae582828282fd5d5bbfd5d6bb585a50c4150415e6fd1e85fd22b545fd2d24182a14245548558a8a8a448488485052884fd434c4040c4fd5d,0x74a4a5250585e0845a4fd461545a4fd4c9585858b1545fd5d8fd5d944fd5da0ef1010e010e58e10e210e010298980ef5080e280e228b18b10e4fd5db00b70e0f,0xd55900383fa83f4d3fb83e203130313e2fd2823fd2d3f4d8f4d883383182b013238b03fd3a68fd3cf883383fd434b00b0fd5dc303fd435b0b0fd4623fd4bcf4d,0xfd501f4d383038323833838b1383fd5dd3883b7b0fd52a32b003b0fd5de3fd5dfb02ef3002120212ee12e012e335535e125202e002e3b12e4343f202fd534202,0xe00282f66b1fd5e0fd5a4264242284b1554fd5d84b1b14b1fd5dd2e95252fd5e12fd5e26882e2525262624264252fd3062fd350262424545454564460660bf99,0xfd5d5bf00fd5d966bffd5e3fd5d03003e02727fd284f9dfd2fa2fd5e42fd3a7fd3d0454544fd4bdfd5027272633644b0e044b00b340494bb40044b0440e04b0f,0xd5de4474820070044fd52a2727ce242454544b047482724fd5e5b04e0b04e073844fd5597002320b340494fd5d640044c5340fd5db043fd5df33247fd5e6742f,0xd5e7442824fd5e8fd5e94554742fd5ea24784bf4e0b3fd3a84e1334e0b04b0b0fd5c10660b099bbb000fd5da66b000b0b0f202b07fd5eb7b02fd5ecb022ce455,0x4722744b0bf446b0b06b04b041ef0101e021e021e021e001e021e021e021e221121e92e2df5bb5ba5ba52e5babbfd5edbb2e2051205125252e25252525512251,0x2252252e3df2df26242e1552e1505fd43650505e08505a5e02e15e3fd48a5e22525252644602202e20052e300323fd5382b02e752355332e23b12e5fd5e12236,0x3f1f360ef3010e010e52e10e210e010292920ef8020080e320fd55bb02b020e1fd5ee0e2b10e0b2002e65252302e232e1c5223fd5ef2e83fd5f0235535232b12,0xe43f1f3632e4fd5e2362e25252031fd5f1b520fd5f2b9312e332232f982fd2d5fd0592523122fd5f3afd5f41fd5f5fd5f62e332fd3532fd3a92fd3d123fd4365,0xfd5f7fd5f830522535fd4643fd4be5fd5035382e1302e038fd5f903b2fd537b1322322c52c523fd5fafd5f93fd5fbfd5fc0330393ba30063323233b12003383,0x30fd5ee033fd5fa36232332ba263356336323233b123e263e0636330f01f010bb99bb4004e0fd56900fd5f9b0b0fd5fdfd5fefd5b62626fd5ff2fd32e244fd60,0x5f2e5fd53ffd57cb04b048fd601b1282fd60223636e03e1fd5aa233fd6033322332e03fd604fd605353fd60633b123223e1f1f03bd0393fd5ed30043e00033c,0x543e343e0602066b106062e066fd6076622622ba6556e02e068b16f1f3306c90696bb60066f20660e06fd5fbfd5fc6e3fd540fd57d66b0636360e19b7009fd60,0x80e0b70e0fd609003fd60a003fd60b03100fd23406fd1b9060e03fd60c0e36032920e3323230e2303303fd60c01313e261913366330603630607373e40e23030,0x630360e26060e23030310e260630e33c90e0632920e3323230e2303e093ba30063e10e033fd2b60e03636013103c93363191330603673733bd0e06300303313,0x13b7330b7036fd60d3e3233fd38f36993b71313e1663363e463633066033b700b7bf33ba992300309b76e09191b7b733131993b73366b7e3bafd60efd60fbaba,0xfd6109e0baba91eb01e0b71e021e081e001e0b71e021e0b71ef90b711b71e5b71e2b7e399b7e2fd54199fd57ebafd5bffd5e4bab79fd61090303030339b733b7,0xb73363e10e033fd4a10e13b743fd4190343e30e04300660b769633bf3360e043f9e040b73006e106066b76b7b763343fd419003b743fd437436e0fd611fd6126,0x440e0440e0614100416242614fd419b7486242684b20e16b70e14a4b7060600b700f6d06060e240640b704b7e300b7644640b74fd40900fd4180e0b74fd49104,0xb7fd54200fd57f64466040033fd61303fd61433737393b7ba3fd615338ba3303b763fd61603663363e1233fd59f36fd53933fd6177383e16363e12323030332,0xfd60e2fd61833935fd61133fd467fd61903033fd61732323e163e283fd61a30303fd61b3363bf02ef1002120212ee12e012e7355325202e005e12fd5432e5fd5,0xa82e2fd534202e003fd61c3fd61a2fd55c2e08200330bf393bf003e22300303bf3e173738fd60f33c4fd61233fd4687383e0fd61d3363e1b03fd61e330330393,0xba30063e1833fd5fa36fd576232332ba2356336323233fd61d3e063633033fd61f330fd620339b733fd621fd622300fd6233e10e130bd3e29fd61033bafd3553,0x30403643e60e14f9f06c333fd62533fd6263bafd6273fd628fd6293f9e434fd62a3e2b2b7a4f9ffd62b363636343e64364664fd2e433ba3baba3644643363643,0x4e13e163436c3c3003fd62c1b5310fd62d0b9319b22a32b2fd62e1f5c3b20e14b2383232383fd62fb70e19090e23030e240bd4004b23393003b24494030e2404,0x3003c53433fd62f0e1c30e0fd6300e0fd63109090e230bf00fd62b0e5699669960e76fd61ab0663b0360c30e16c30ef20b7a0ef90933939930ef003e10e2c30]) c l7 n7
  have l8_9:=lSF2 rd8_9 1546 rx7 (dH rP 2908 53 [0xe11b5010e0b901020e010e820e080e2b70ef609e10e169960ef006f20b060e3c30ed9e2009e30090edb0fd61cb0fd569fd54400fd580b03b03bf0fd6320030f,0xd63340e0fd6340fd63504f9f0e230efb0933939930ef603e10e8f9f00fd6360fd6370e16060e2606060604060e14004fd2e59fd2f5969ba66446900940404040,0x40400fd63800f0406fd61bfd61e66446fd639fd63a00fd63bfd63c0e0fd63dfd63efd63ffd6404fd62ff9f1ef2101e091e021e081e001e021e091e021e291e30,0x1e291e0ce0db0e2db0db09009cefd5c2cefd5ff9090e510e010ee10e01020e1db9db90e1db4490e180e020e8a0e0b20edfd4e50e2fd5a944fd6000fd6380e3b0,0xfd6410e99e60080e2b0fd6420ecb044f1fb0020e1b044fd6010e3b00fd6430fd6390e1c50e8fd6440ef509e10e19449090e280e1fd6450ef30b044fd6010fd64,0x30fd55b00fd63a0e5fd646008090e2b1b10b180e2fd28b0fd2d6fd08c008e29008fd3aa8fd3d2880b1e00e2fd4bf0fd5040800b18b18b1fd6320fd6460e29e10,0xe7f1f44b0b0080e59e20020e9b044fd602b00fd6430e4fd63b0e130e0212100212e21220e1250e0220e1282e0fd52a2e0802020e32200220e22022002e7002e3,0x500220e350502fd5460e12e0fd5ab2e0fd5e5223030e29e10e5fd60244b00fd6430b10efe09449090e220ef00fd63c0e5fd647002202e2005200fd5462fd56d2,0xfd5ab02020e6fd28c0fd2d7fd08d0029002fd3ab2fd3d320e1fd4c00fd5050fd6330fd6470040fd6480e14499449fd6490e14fd64a4b040fd62b0e5944990090,0xe5b0343c50fd6460030fd64704f9f0e2c300fd64b0e039939fd64c0e13e10f9f00b20a0ef6093390ef32fd62b0e0a0ef609e164460ef0064460e4c3003100fd6,0x2d009b2009fd64d0e230300fd29804f8430fd08e0e1332e039fd64e0e1322330e030e030fd08e31130fd64f0e0139fd6503311300fd651733733003e0c83cd3c,0x8343e643b3393cd30043e200bd003bd30063fd62dfd64fb931c8fd652c8fd6533c8fd654fd6551fd6563fd6574c83c84fd6583fd6593fd65a3fd65b3fd65c3fd,0x625fd61f4fd64bfd6483c83cd3c8343e643b34c8c84fd2e633c83c8fd3573fd3ac44c8433c83c8434e13e1fd5ac3433fd6254fd64bc3e01e1b51c81b51b51b51,0xc21b51b511c81c81c81c81c81c81c81c8fd3dfc8fd40cc8fd438c8fd469c8fd4c1c8fd506c8fd547fd554fd563fd581fd5adfd5c5fd5e6fd603fd61ffd648fd6,0x2cfd65d0e033fd62c339b233fd65efd65f30043e3f9a0e131130fd06f139fd660331130047337330030043010e030fd64f30fd06f332e039fd6610e1322330e3,0x9090e23030e240bd09090e23030e240bd30e03fd62cfd64fb53fd6629fd6632fd66432fd665fd666fd667fd6683fd6690e14fd66a3fd66b32323fd66c3fd626f,0xd6200e19090e23030e240bd4004fd2e73393003fd3ad4494030e240403003fd5ae3433fd6260e1c302020e22020e2b90bdfd08f002e29002fd3ae2fd3d425020,0xe2fd4c20fd5070fd548002fd5af2fd5e72fd6200fd62d0332033fd66d330fd66e3b2fd62e30043e3fd3bf349331e033fd66239b2331134343e443e04323fd652,0xfd650fd6533fd6603fd6632fd664b2fd62eb2f5c3b24a3a4b2383232383fd627b749939393b2343e643b349b24b23393993b2449433b239434e13e1fd5b03433,0xfd62749e0c39fd6541e0fd6659fd667992311b29b239b2e2fd66ffd670fd671fd672fd628fd621990cd0cd3b23fa9334004c533c53003b24094b2b24fd2e933b,0x23b2fd3583fd3af44b2fd62899c33fd64e3fd6551fd656313fd666fd661fd668b2e0a3fd6734b23b24fd6743fd6753fd6763fd6773fd6783fd629fd6224fd64c,0xfd6493fd6793fd67a3b2343e643b34b2b24fd67b33fd67c3b2fd3583fd3af44b2433b23b2434e13e1fd5b13433fd6294fd64cc3e01ef4101e0b21e021e081e00,0x1e0b21e0b21e021e0b21e0b21e0b21e0b21e0b21e0b21e0b21e0b2e399b2e2fd54999fd582fd5b2fd5c6fd5e8fd604fd6219b291e1f6c1b21fd1211f7b1fd1d3,0x1fd2171f941fd29e11b21fd67d1fd67e1fd67f1b21fd38c1fd3261b2fd3e0b2fd40db2fd439b2fd46ab2fd4c3b2fd508b2fd54afd555fd564fd583fd5b3fd5c7,0xfd5e9fd605fd622fd649fd62efd6800e133fd681330fd682339b233b2fd683343e3fd4ea0e133fd657330fd66933b2b233b2fd67330b2034fd4263e3f9e00300,0x404fd651fd658440fd66a44b2b244b2fd6740e034fd426030b24fd6844fd6854fd623fd62a0e0cd0449b2433433c5300344003e14e00040b20b200fd68610041,0xe2fd1650fd19a0e240fd2d841b22b21424004b2e200b2b244b24fd426b248fd687242fd68884b70e1b2b24a4b20e140b24fd40e00fd4210e0b240b24fd4df0f,0xd54b00fd584fd5b444fd606fd623fd62a040fd689332033fd68a330fd68b339b233fd68cfd68d330b2034fd68e3e1fd5df34fd531337fd659733fd66b338833f,0xd66ffd675343433fd68f33783e0443e14233fd65a3322332e03fd670fd676353fd68433fd68f3223e083e0fd64a0303fd6903394340303e243003c5043e1c32e,0xa02120212ee12e012e852e25202e0035535e12e1fd54c2e5fd5ea22fd53820202e08202fd559223fd64a3fd691338033fd692330fd693339b233fd694fd69530,0x43e1fd5c834fd570233fd65b3322332e03fd671fd6773534332233fd6963e0443e14337fd65c733fd66c338833fd672fd6783c43fd6853323783e0fd6963e0b,0x303c5339403043e1003c5303e143e0c306060e2303003100310e2606b7009b73393192b7132300369b76b70303b7006b70e0b700b70606038323832300363b,0xf33fd62fb20e2fd62b3fd62f0ef7010e010e19e10e19449010e01020ef60b044f1f080b10e220fd55b00fd62b0e5b20c30fd6350c30fd65d0e19e2c39fd6800e,0x1b0fd691c3b060e3fd6970e0fd69809090e230c50e030e59009e20e5fd54d00fd585b03b0306c30e1c30fd63700c30e039939c30e13e10c30ef8193390edfd03,0x3c3c3fd64006c340c349c34c3c34c3004fd6894c34c30e2c300c309090e2c30c36c3fd62f06060e260604064004fd2ea9fd2f6964464040404064460e0b90109,0xe010e8fd6990e0fd69a0e2fd6300ef609e10e169960ef006fd5cab060e3c31e101010101010101011019191910191919fd3e10fd4100e2fd4c40fd5090fd54e,0xfd586fd5b7fd5cbfd5ebfd607fd6300fd6970e1b50e020e090e820e0fd69b0e2fd6310ef609e10e169960ef006fd5ccb060e3c302020e22020e2b90b9fd090,0x2e29002fd3b02fd3d525020e2fd4c50fd50a0fd54f002fd5b82fd5ec2fd6310fd69801ef0101e091e021e081e001e021e021e091e701e59ce0f060e2ba0ba0,0x9009bafd5cdceba9090e510e010ee10e01020e29f069f0690e164460e180e020e8b70e0a0e3fd4110e5fd4980e564460e4fd6990e0202090e7b00b080e030e19,0xe30e9660e16f20b060e0c302020e2202002100210e22022002e512e012e0002e3002002500220e35050e120e122fd5b92e280e12e0fd52b2e08223030e1fd69a,0xe0fd69b08090e2b020e0b00e3bf0e19e30eb6f20b0600660e0c3]) c l7 n7
  have l8:=(LNa (LNa (LNa l8_0 l8_1) (LNa l8_2 (LNa l8_3 l8_4))) (LNa (LNa l8_5 l8_6) (LNa l8_7 (LNa l8_8 l8_9))))
  have n8:628=rd8.length:=by decide +kernel
  have l9:=lSF2 rd9 628 rx8 (dH rP 4027 34 [0x1aa1b9b81b80a1a0b81b12f0e1d02b11b90f5e1b90f5f1b9b9f601b9b9fa01b8a1a1b901a0a101f210b910b9101f140b9101f151012121210121f36212b85020,0xe2b80b80f37002f162f172f220f1801aa1b9b81b82a1a2b81b12f231b52b11b52f191b52f611b52f621b52f241b91a1b8a21a2a121b52f2512f26121b52f0f12,0x1b51212121212b81f3821212b822ab899ab8ab8af27292f392f632f3a9f2890aa0b82a0a2b80b9b80b12fa10d02b10b90f290b90f640b9b9f3b0b9b9f3c02020,0xb8a0a0b902f1a0b920b90e0f0b0b9b90b9f1ba002e29002b82b825020e2b80b80f11002f1c2f652f2a0f3d01aa1b81a1a1b80b9b81b10fa21b50b11b50f3e1b5,0xf671b50fd0be1b50fd0bf1e10b91a0b8a01b50f2c10fa3101b50f3f101b5101a151a101a1a1a5050e2b80b80fa4005fa65fa75f400f4100b1d00b12a0a2f420,0xb10a0a0fd0c92b1b10b10fd0ca0b10fd0cb0b1b1fd0cc0b1b1fd0cd02020e12b9b10b12b10e2b90b9f31002e29002fa82fa925020e2fd0d00fd0d1080028282f,0xd0d20fd0d301f211e0b52f1a121b52b9b12d01b11b1b121b52fd0d4121b52fd0d51121212121fd0d61a1b51a1212121252255fd0d71a1b55afd0d85f685f695f,0x4352d0d0b12b12b12b12b5b5fd0dcfaa1b5e0fd0defd0df1b5b5fd0e01b5b5fd0e11b5fabfacf6afd0e50b1b10d02a0a2fd0e60d00a0a0fd0e72d0b50d00fd0e,0x80d00fd0e90d0d0fd0ea0d0d0fd0eb0b9202f250b90e0f2c0b12d02d0b100fad0b900b9fd0ed0b9b9f08002e29002fd0ee2fd0ef25020e2fae0f6b0b1002b12b,0x12f440faf01b1b51b11a1a1fb01b12a1a2fb12b1b11b12fd0f61b12fd0f71b12fd0f81b12fd0f91e121212b11b12d0b12121212112121212121212125225fb25,0xf6c5fb35fb4582828282fb5fb6fd100fd1010b9b90b92b9ab80a2b9fd102fd1030b90a0a0fd1040b12fb70d02b10b9b50b9b9fd1060b9b9fd1070b9202f260b9,0xe0fa302020b9fb80b90b90b9f6d0b9b9f05002e29002f6e2f6f25020e2fb90fd10d0f70f7100f722fbb2fbc2fd1130f7301e1010101b50fad10b9fb80b91b51,0xb5b50fd115101b51019191910191fd1161a1b51a1919fd1170fd1180e3fd1191a1b50afbd0fd11b0fd11c00fd11db5b11b51b1b5fd11efd11ffd120fd121fbe0,0xb9b9fbf0fd1240b5fd1251b5b5fd1261b50b9b90b92a0a2fd1270b90a0a0fd1280b12fd1290d02b10b9b50b9b9fc00b9b9fd12b02020e22fd0d40b920b90b90c,0x2c20b9b90b9fc1f32002e29002fc22fd12e25020e2fc30fc40fc5fd13200fc62fd1342fd1352fc70f7401b5b51b51a1a1fd1381b50a1a0fd1391b10fd13a1b50,0xb10b9b91b50fc81b50fd13c1f141e0b50f0b101b501010b91b50c2c201b50fc911019191910191919fca0fd13f0e2fd1400fd1410fcb00f75fd144fd145fccfd,0x147fd1480fcd00b9b90b92a0a2fd14a0b90a0a0fce0b12fd14c0d02b10b90fd14d0b90fd14eb9b9b50b9202f0f0b90e0f3f020200fd1150b90b9b9fd14f0b9e0,0xfd075002e29002fd1502fd15125020e2fd1520fcf0fd154002fd1552fd1562fd1570fd15801e1b91c01b91b5b9fd0ed1b9f6d1b91b5b9b9fd14fb9b91b51b5b5,0x1c01c01c01c01c01c01c01c01fd159b5fd15a1a1b51ab5b8fd15bc0fd15cc0fd15dc0fd15ec0f76c0f77c0b5fd1611a1b5c0afd162fd163fd164fd165fd166fd,0x167f45f46b5b11b51b1b5fd16afd16bfd16cf78f79b5fd16f1b51b5b5fd170b9e00b9b90b92a0a2fd1710b90a0a0f470b12fd1730d02b10b90f480b90fd175b9,0xb9b502020e22fd0d50b920b90e0fc90b9e0bde0fd074002e29002fd1762f7a25020e2fd1780f490fd17a002fd17b2fd17c2fd17d0fd17e01b5b51b51a1a1fd17,0xf1b5b5a1ab5fd1801b1b5fd1811b5b5b11b5b5fd1821b5b5fd183b9e01f151e0b5b9f1b1b91b5b91b91b91b5b9fc11b9b91b5bde01d41d41d41d41d41d41d41d,0x4fd184d4fd185d4fd186d4fd187d4fd188d4fd189d4fd18afd18bf7bfd18dfd18efd18ff7cf7dfd192fd193fd194fd1951b11b51b91b11e12121212121212121,0x1b1b81b82a1a2b82aa1b12fd1961b12fd1971b12fd1981b12fd1991b8212b82ab81b12a121212128228b8ab8ab8ab8a82828282fd19af7ef7ffd19d1d01b51b5,0x1b91b1b81b85a1a5b82aa1f078fd19e1f078fd19f1f078fd1a01f078fd1a11e1212121212121212112121b12a2ab812b81f4b212125225b85b85b85b85828282,0x82f80fd1a4fd1a5fd1a61b91b51b91b51e191919191919191911f4eb81b89a1a9b81b19fd1a81f079b19aa1f819fd1aa1f829fd1ac191919199ab81f4e9a1919,0xb8ab8ab899ab8ab8afd1ad99f83fd1affd1b0fd1b1fd1b2f849fd1b491b91b51b51b91f4eb81b80a1a0b81b1fd1b5fd1b6fd1b7fd1b81f07fd1b9fd1bab1fd1b,0xb0aa1fd1bcfd1bdfd1be1f2dfd1c0f8511b811f3801010101010101011b8019b819b81f4b91f4e0a9ab81f86919b8b80b80e2b80b80f8700f4ff88fd1c6f89fd,0x1c8fd1c90fd1ca01b91b51b91b51f3611b81b81a1fa81fd0ee1f6e1fc21fd1501fd17611f50b81b8ab8ab81ab8fd1ccb8fd1cd1b1fd1cefd1cf1f07fd1d0b11f,0x81fd1d1fd1d21fd1bcfd1d3fd1d4ae01b8a1ab81a1a1ab81f86ae0b81f50aab8ab8ab8ab8ab8ab8afd1d5fd1d6fd1d7fd1d8fd1d9fd1daf51f8afd1ddfd1defd,0x1dffd1e01b91b51b51b91f50b81b8aa1ab8b81b1fd1e1fd1e21f07fd1e3b11f82fd1e4fd1e51f2dfd1e6fd1e7ae01e1b81a1fa91fd0ef1f6f1fd12e1fd1511f7,0xa11a1a1a1a1a1a1f50ae1b8b8ab8ab8ab8ab8ab8afd1e8fd1e9fd1eafd1ebfd1ecf8bfd1eefd1eff8cf8dfd1f2fd1f3585b85b15b55b95b15e6fd1175fca5fd1,0x5b5fd1848b85a5b88aa5588558b88b88b88b885b1b85aa8b15fd1f48b15fd1f58b15fd1f68b15fd1f75ab85b15ab85b85b85b8585858b1585fd1f8fd1f9fd1fa,0xf8efd1fc2d02b52b52b92b82a2a2b85b1b82aa2f09f09fd1fd2f02f09fd1fe2f09f09fd1ff2f09f09fd2002e25252e2fd1182fd13f2fd15c2fd185a252e2b82b,0x82b82b825b12a5ad7b85b8b8fd2015b85b8b8fd2025b12b12b1fd2032b12fd204f52f8ffd207fd2080a0b80b90b50b90b50e2fd0d80fb20e2fd15d0fd186b8b8,0xa0b8ae000ab8ab8ab800ab8ab8a0f02b8fd209b10fd20afd20bf090b10aafd20cf2f0fd20efd20ffd2100fd211b80b800ab80f020ab80b80f9000fd213fd214,0xfd215fd216fd217fd218fd2190fd21a0fd21b0b90b50b50b90b89a0a9b80f02b80b1f02f02fd21cfd21d0f02e0b1fd21e0aa0f02f02fd21f0f02f02fd2200909,0xe2f680f6c0e2fd15e0fd187a009b89b899009b89b89b80b8b8fd20100f020a0ab8b80b80fd22100fd222f91fd224f92fd226fd227fd2280f930fd22ab8aab8f,0xd22bb9fd22cb5fd22db9fd22eb5b8aab8fd0d0f69faefb3fb9fbdfc3fd140fd152f76fd178fd188b8b8aab8b8ae3b8ab8ab8ab8ab8ab8ab8fd22fb8fd230b1fd,0x231fd232fd233f09fd234b1fd235f2ffd236fd237fd238f02fd239fd23aae0b8ab8ab8ab8ae0b8b8fd22faafd23bfd23cfd23df94fd23ffd240fd241fd242fd2,0x43fd244fd245fd246fd247b9fd248b5fd249b5fd24ab9b8b8ae1b8e0fd22fb8fd24bb1fd24cfd24dfd24ef09fd24fb1fd250fd210fd251fd252fd253f02fd254,0xfd255ae0b8aab8b8aab8fd0d1f43f6bfb4fd10dfd11bfc4fd141fcff77f49fd189aab8aab8b8ab8ab8ab8ab8ab8ab8ab8b8fd202ab8ab8ab8fd22fae1b8fd256,0xfd257fd258fd259fd25afd25bfd25cfd25dfd25ef95fd260f53f3788f27f11bcbcfa48b1b1b5b1fd262b1b9b1fd2638b18b1b18f70f71fd11cfc5fd132fcbfd1,0x54fd162fd17afd18abc8bc88b18ab1b88fd264b1fd2658a88bc88bcfd1ad8f878fd1d58fd1e888b1bcab1b8b1fd266b1fd2678a8bcbcb18bcf90bcfd221bcfd2,0x3bbcfd256bc8b1e1fd2688b1b1fd2698b1b1fd26ab1b1f548b1e08b1b18b1fd26cfd26dfd26efd26ffd27002020e22020e2b90b50d00b50fd1630fd18bf34002,0xe290022fd2710a0f072afd1d62fd1e925020e3fd2720a0f020afd23c0fd2570b1b1f540b12f552fd268f55b12b120b1b1fd2740fd2750fd276fd2770fd278fd2,0x79fd27a0f960b10b50b10b90b18a0a8fd27c0b10a0a0fd27d8b1b10b1f970b1b1fd27f0b1b1fd28008090e2b1080f7200fc600fd1640f7bf35008e29008fd1d7,0x8fd1ea880b10e2fd23d0fd25808b10b1e0fd2818b18b1fd2820fd28302d02b52b52b92f072a2a2fd2842f095a2a5fd2852f55f97b1e02f98fd287fd2882fd289,0xfd28afd28b2e25252e2fd11d2f752fd1652fd18dcc252e0cc22ccf832f4f2fd1d82fd1eb252cc25ccfd2135fd2225f945fd2595b1b12f55b1b1fd281b1fd28c2,0xb12f99f9afd28ffd290fd291f1688f39f1ccacafa68b1b1b5b1fd292b1b9b1fd2938b18b1b18fbbfd11ffd134fd144fd155fd166fd17bfd18eca8ca88b18a8fd,0x2948a8e1fd1af8f888fd1d98fd1ec88b1caab1b8b1fd295b1fd2968a8b1cab1fd2038fd214caf91cafd23fcafd25aca8b1b18b1b1fd2978b1b1fd298b1b1fd29,0x98b1b18b1fd28cb1b1fd29a8b1e0fd29bfd29cfd29dfd29e2e25252e2fd1202fd1452fd1672fd18f2b92b52d02b5d9252e2fd1b02fd1c62fd1da2f8b22fd29f2,0xa2f072a5225fd2155fd2245fd2405fd25b55fd2a02a2f095ab12b12b1b1fd29ab1b12f562fd299f56fd2a2fd2a3f9bfd2a5fd2a6fd2a72fd2782fd289fd2a8fd,0x2a9b1e08b1b1b58b1b1b98b18a8a8fd2aa8b1aa8ab1fd2ab8b1b18b1b1fd2ac8b1b1fd2adb1b1fd2aef1788f63f65aafa78b1b18fbcfd121fd135fccfd156f45,0xfd17cf7ca8a8e2fd1b18f898f518fd1ee88ab18fd216af92afd241afd25ca8b18b18b1e2fd2affd2b0fd2b1fd2b2f1e2d02b52b52b92f072a2a2f572f095a2a5,0xfd2b52f56fd2ae2f98fd2b6fd2b72f96fd2b8fd2b9b1e02e25252e2fbe2fd1472f462f7ddf252e2fd1b22fd1c82f8a2fd1ef25fd1f822fd2045fd2175fd2265f,0xd2425fd25d5b1fd26c2b12f99b1b12f56b1b1fd2affd2bafd2bbf58f59f22b7b7f3af2ab7b7f40fd0d2fabf44fb5fd2beb9fd2bfb5fd2c0b9fd2c1b5fd113fbf,0xfc7fd148fd157fd16bfd17dfd192b7e1fd19ab7f80b7fd2c2f81b7afd2c3fd2c4b7af84b7fd1c9b7fd1ddb7f8cb7fd1f9b7f52b7fd2c5f2fb7afd2c6fd2c7b7a,0xfd218fd219b7fd227fd228b7fd243b7fd25eb7fd2c8b1fd2c9fd2cafd2cbb1fd2ccf98fd26dfd274fd282f9afd29bfd2a2fd2b0fd2baf5af5bfd2cff30f9cfd2,0xd2fd2d3f9dfd2d5f5af5bf30f9c09090e2fac0fb60e2fd16c0fd1930b90b50b90b5db009f7e9fd1a499009fd1de9f8d99fd2d60a0f2d9afd1fa0f8f0e2fd2440,0xf9500fd2d70a0f020afd26e00fd28ffd29cfd2a3fd2b1fd2bbfd2d8b1fd2d9fd2da0fd2780b1fd2dbfd2dcfd2ddfd2defd2d3f9dfd2d5fd2dffd2e00fd2e10fd,0x2d2fd2e1fd2dffd2cffd2e0fd2e2b9fd2e3fd2e4b5fd2e5fd2e6b5fd2e7fd2e8b9fd2e9fd2eaf82b2fd2ebab8b2afd2ecfd2edfd2eefd2effd2f0fd210b2ab2a,0xfd2f1fd2f2fd2f3b1fd2f4fd2f5fd2f6fd289fd2f7b1f5af5bfd2f8fd2dffd2e0fd2f9f18b2b2f28f3db2b2f41fd0d3f6afaffd100f73fd124f74fcdfd158f78,0xfd17efd194b2e1f7fb2fd1a5b2fd1b4b2fd1cab2fd1dfb2fd1f2b2f8eb2fd207b2fd21ab2f93b2fd245b2fd260b2fd26ffd275fd283fd290fd29df9bfd2b2f58,0xf5af5bfd2dffd2e0fd2fafd2fbf5c0b90fd2fdb5fd2fe0b50fd2ffb9fd3000fd1bc9a0a9fd3010f020a0a0fd3020b1fd303fd3040f96fd305b10fd2e1fd2f9f3,0xf9cfd2f809090e2fd0e50fd1010e2f790fd195f06009fd19d9fd1a699009fd1e09fd1f39fd1fc0fd20800fd21b00fd22a0fd2460f530fd27000fd291fd29efd,0x2a5f1ef59f30f9c0fd2e1fd2fafd2fbf5c]) c l8 n8
  have n9:40=rd9.length:=by decide +kernel
  have l10:=lSF2 rd10 40 rx9 (dH rP 58 28 [0xf0eb8b8f5ef5fb8b8f60fa0f21f14f15f36f37f16f17f22f18f23f19b8e1f61b8f62b8f24b8f25b8f26b8f0fb8f38b8f27b8f39b8f63b8f3ab8f28b8fa1f29f6,0x4f3bf3cf1af0bf1bf11f1cf65f2a]) c l9 n9
  exact lSr2 rB l10

def T_raw:=18427097106607009904
def wit:Circuit:=⟨[⟨.and,[0,4]⟩,⟨.or,[6,3]⟩,⟨.and,[7,5]⟩,⟨.and,[3,4]⟩,⟨.not,[9]⟩,⟨.and,[2,10]⟩,⟨.or,[11,8]⟩,⟨.or,[6,9]⟩,⟨.or,[0,5]⟩,⟨.and,[1,14]⟩,⟨.not,[15]⟩,⟨.or,[16,13]⟩,⟨.and,[17,12]⟩],18⟩
theorem wit_legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxHeartbeats 0 in
theorem wit_ok:∀ x:Fin 6 → Bool,wit.eval (List.ofFn x)=fO T_raw x:=wOK wit_legal (by decide +kernel)
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) 13:=⟨wit,wit_legal,by decide,wit_ok⟩
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) t):13 ≤ t:=by
  by_contra! hlt;exact tS2 (T:=T_raw) (Tp:=rT) (V:=13) (p0:=4) (p1:=7) (p2:=23) (p3:=31) (by decide +kernel) (by decide +kernel) rB (by change Lw true rR rT 11;exact rL) h hlt
end PEqualNP.Outside.V_meta_128717__k13
theorem PEqualNP.Outside.V_meta_128717__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18427097106607009904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18427097106607009904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_128717__k13.upper, PEqualNP.Outside.V_meta_128717__k13.lower⟩
