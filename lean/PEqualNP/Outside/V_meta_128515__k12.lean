import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128515__k12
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
private lemma fq (gs:List Gate) :
    gs.countP el + gs.countP (fun q => !el q)=gs.length:=by
  induction gs with
  | nil=>exact rfl
  | cons g gs ih =>
    rw [List.countP_cons,List.countP_cons]
    cases el g <;> simp only [Bool.false_eq_true,Bool.not_false,Bool.not_true,ite_true,ite_false,List.length_cons] <;> omega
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
theorem zN {P:SD→Prop}:∀ s∈([] : List SD),P s:=fun _ h=>by cases h
theorem zC {P:SD→Prop} {a:SD} {l:List SD} (ha:P a) (hl:∀ s∈l,P s):∀ s∈a::l,P s:=fun _ h=>Or.elim (List.mem_cons.mp h) (fun e=>e ▸ ha) (hl _)
theorem zS {u R T E R' E' G d L vs flip l} (w:Nat) (_hB:bOK T R E=true) (hB':bOK G R' E'=true) (hL:Lw u R' G L) (hl:∀ s∈l,SP u R T s) (h:hU u R T R' G d vs w flip=true:=by decide +kernel):∀ s∈(d,L,vs,flip)::l,SP u R T s:=zC (mS (w:=w) _hB hB' hL h) hl
theorem mTP2 {u R T} {Z:List SD} {C:List (Nat×List (Nat×Nat×Nat))} {mts xts:List Nat} (hZ:∀ s∈Z,SP u R T s) (hC:C.all (fun c=>Nat.blt c.1 Z.length)=true:=by decide +kernel) (hp:gp T (C.map (mC u Z),[],[[]],mts,xts)=true:=by decide +kernel):TP u R T (C.map (mC u Z),[],[[]],mts,xts):=mTP (cG hZ hC) hp
theorem mDC2 {u R T E t} (hB:bOK T R E=true) (ht:TP u R T t) (n0 blkM M N pow2N repM allM:Nat) (PM QM:List Nat) (C16:List (List fB)) (K16:List (List KwM)) (h1:C16=t16 t.cuts:=by rfl) (h2:K16=t16 (t.kws.map mK):=by rfl) (hc:jX t n0 n0 blkM M N pow2N repM allM PM QM=true:=by decide +kernel):DC u R T E t n0 n0 blkM M N pow2N repM allM PM QM C16 K16:=h1 ▸ h2 ▸ mDC hB ht hc
theorem lSF2 {u R T E t k next n0 n1 blkM M N pow2N repM allM PM QM cuts kwms} (Wpart:List (List Nat)) (nl:Nat) (nx:List (List (List Nat))) (hs:List Nat) (hC:DC u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms) (hI:LN u T k next) (hnl:nl=next.length:=by rfl) (hnx:nx=t16 next:=by rfl) (h:fw u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs=true:=by decide +kernel):LN u T (k+1) Wpart:=lSF hs hC hI hnl hnx h
theorem lSr2 {u R T E K W'} (hB:bOK T R E=true) (hI:LN u T K W') (h:W'.contains (R.map xN)=true:=by decide +kernel):Lw u R T (K+1):=lSr hB hI h
theorem zE {u R T E R' E' G d L vs flip l} (src dst:Nat) (_hB:bOK T R E=true) (hB':bOK G R' E'=true) (hL:Lw u R' G L) (hl:∀ s∈l,SP u R T s) (h:gl u R T R' G d vs src dst flip=true:=by decide +kernel):∀ s∈(d,L,vs,flip)::l,SP u R T s:=zC (mEq (src:=src) (dst:=dst) _hB hB' hL h) hl


def y0:=0xf0f0f0f0f0f0f0f0
def y1:=0xaaaaaaaaaaaaaaaa
def y2:=0xffff0000ffff0000
def y3:=0xcccccccccccccccc
def y4:=0xffffffff00000000
def y5:=0xff00ff00ff00ff00
def y6:=0xffffff00ffffff00
def y7:=0xffffffffcccccccc
def y8:=0x3333000033330000
def y9:=0xf000f000f000f0
def ya:=0xa0a0a0a0a0a0a0a
def yb:=0xffffffffffff0000
def yc:=0xffffccccffffcccc
def yd:=0xaa00aa00aa00aa
def ye:=0x2222222222222222
def yf:=0xf0f0f000f0f0f000
def yg:=0xf0f00000f0f0
def yh:=4294901760
def yi:=0x8888888888888888
def yj:=0xaaaa0000aaaa
def yk:=0xfffff0f0fffff0f0
def yl:=0xffffffff88888888
def ym:=0xa0a0a0a0a0a0a0a0
def yn:=0xffff0000cccc
def yo:=0xcccc0000cccc0000
def yp:=0xff000000ff00
def yq:=4042322160
def yr:=0x2222aaaa2222aaaa
def yt:=0xfcfcfcfcfcfcfcfc
def yu:=0xfff0fff0fff0fff0
def yv:=0x3300330033003300
def yw:=0xaaaa0000aaaa0000
def yx:=0xffff0000cccc0000
def yy:=0xcccc0000cccc
def yz:=0xff00ff00cc00cc
def yA:=0xf0f00000f0f00000
def yB:=0xc0c0c0c0c0c0c0c
def yC:=3435973836
def yD:=0xf0f00000f0f0000
def yE:=0x3333333333330000
def yF:=0x3030303030303030
def yG:=0xff000000ff0000
def yH:=0xccccccccffffcccc
def yI:=0xffff00f0ffff00f0
def yJ:=0xffffffffcccc0000
def yK:=4294954188
def yL:=0xff33ff00ff33ff00
def yM:=0xffccffccffccffcc
def yN:=0xf0f0f0f0f0f00000
def yO:=0xc0c0c0c0c0c0c0c0
def yP:=0xaaaaaaaa88888888
def yQ:=0xaa00aa00aa00aa00
def yR:=0xf0f0f0f0c0c0c0c0
def yS:=0xa000a000a000a
def yT:=0xffffff00cccccc00
def yU:=0xffffffff33330000
def yV:=0xccccfcfcccccfcfc
def yW:=0x8a8a8a8a8a8a8a8a
def yX:=0xf0f0f0f0c0c0c0c
def yY:=0xa0aaaaa0a0aaaaa
def yZ:=0x5050505050505050
def y00:=2863311530
def y01:=0xfcfcccccfcfccccc
def y02:=0xffffaaaaffffaaaa
def y03:=0xff000000ff000000
def y04:=0xffff00008888
def y05:=0xffffffff0000aaaa
def y06:=0xaaaaaaaa0000aaaa
def y07:=0xeeeeeeeeeeeeeeee
def y08:=0xfafafafafafafafa
def y09:=0xff550000ff550000
def y0a:=0xffff3300ffff3300
def y0b:=0xa000a000a000a0
def y0c:=0xf030f000f030f000
def y0d:=0xfcfcf0f0fcfcf0f0
def y0e:=858980352
def y0f:=0xffffffffffffcccc
def y0g:=0x8888aaaa8888aaaa
def y0h:=0xf0f0f0f00000f0f0
def y0i:=0xcc00cc00cc00cc
def y0j:=0xffff00aaffff00aa
def y0k:=0xffff8888ffff8888
def y0l:=0x3030f0f03030f0f0
def y0m:=0xffffffff0000cccc
def y0n:=0xffaaffaaffaaffaa
def y0o:=0xf000f000f000f000
def y0p:=0xaa000000aa0000
def y0q:=0xaaaaaa00aaaaaa
def y0r:=0xf0f0c0c0f0f0c0c0
def y0s:=0xf000f000f030f030
def y0t:=0xffffffffaaaa0000
def y0u:=0xfcfc0000fcfc
def y0v:=0xaaaaaaaaaaaa0000
def y0w:=0xf000f000f000f00
def y0x:=0xff00aa00ff00aa
def y0y:=0xecececececececec
def y0z:=0xfff00000fff00000
def y0A:=0xfff00000fff0
def y0B:=0xff00f000ff00f0
def y0C:=0xaaaaa0a0aaaaa0a0
def y0D:=0xffff000088880000
def y0E:=0xff0fff0fcc0ccc0c
def y0F:=0xfffff0f0ccccc0c0
def y0G:=0xff00ff00ffffff00
def y0H:=0xfcfc0000fcfc0000
def y0I:=0xf0c0f0c0f0c0f0c
def y0J:=0x3333303033333030
def y0K:=0xa0a0aaa0a0a0aaa
def y0L:=0xffff0f0fcccc0c0c
def y0M:=0xf5f5f500f5f5f500
def y0N:=0xf3f3f0f0f3f3f0f0
def y0O:=0xaaaaaaaa22222222
def y0P:=0xffff00ffffff00cc
def y0Q:=0xffff0000ffffcccc
def y0R:=0xf0000000f0
def y0S:=0xffffffff0f0f0000
def y0T:=0xf0f0a0a0f0f0a0a0
def y0U:=0x2a2a2a2a2a2a2a2a
def y0V:=0xa8a8a8a8a8a8a8a8
def y0W:=0xffff0000ffff00
def y0X:=0xcccccc00cccccc00
def y0Y:=0xccccc0c0ccccc0c0
def y0Z:=0xffff0a0affff0a0a
def y10:=730144440490
def y11:=0xff00ff00880088
def y12:=0xf0f0f0f080808080
def y13:=0xf0f0f0f0c0c00000
def y14:=0xf0f0fff0c0c0ccc
def y15:=0x7777000077770000
def y16:=0xffff5555cccc4444
def y17:=0xfcfcfc00fcfcfc00
def y18:=0xcccccccc0000cccc
def y19:=0xf0ff0f00f0ff0f0
def y1a:=0xf0f0f0f0f0f0000
def y1b:=0xa0a0a0a0a0aaaaa
def y1c:=0xf0f0f0f0fffff0f0
def y1d:=0x3f3f00003f3f0000
def y1e:=0xc0c0f0f0c0c0f0f0
def y1f:=0xcccceeeecccceeee
def y1g:=0xffffc0c0ffffc0c0
def y1h:=0xffffffff0c0c0c0c
def y1i:=0xaaaa8888aaaa8888
def y1j:=0xfffffffff0f0f0f0
def y1k:=0x4444444444444444
def y1l:=0xf2f2f2f2f2f2f2f2
def y1m:=0xa2a2a2a2a2a2a2a2
def y1n:=0xaaa0aaa0aaa0aaa
def y1o:=0xd0d0d0d0d0d0d0d0
def y1p:=0x4c4c4c4c4c4c4c4c
def y1q:=0xcccccc00cccccc
def y1r:=0xaaaaaa00aaaaaa00
def y1s:=0xffaaff00ffaaff00
def y1t:=0xa2a0a2a0a2a0a2a
def y1u:=0xf0c0f0c0f0c0f0c0
def y1v:=0xf0faf0faf0faf0fa
def y1w:=0xf0f0f000f0f0f00
def y1x:=0xa0a0aaaaa0a0aaaa
def y1y:=0xff0fff00ff0fff00
def y1z:=0xffffa0a0ffffa0a0
def y1A:=0xfff500a0fff500a0
def y1B:=0x33a033a033a033a0
def y1C:=0xffffff0088888800
def y1D:=0xffffff0fffffcc0c
def y1E:=0x88888888ffff8888
def y1F:=0x3333cccc3333cccc
def y1G:=0x3333ffff3333cccc
def y1H:=0xfafafaaafafafaaa
def y1I:=0xfffff0f0ffffc0c0
def y1J:=0xf000f0ffff00f0
def y1K:=0xf000f000f0f0f000
def y1L:=0xffff2222ffff2222
def y1M:=0xffffffff22222222
def y1N:=0xffff000033330000
def y1O:=0xffff0c0cffff0c0c
def y1P:=0xaaaa2222aaaa2222
def y1Q:=0xffff0000fffff0f0
def y1R:=0xfff0ff00fff0ff00
def y1S:=0xaaaa0a0aaaaa0a0a
def y1T:=0xcfcfcccccfcfcccc
def y1U:=0xccccccccfcfcfcfc
def y1V:=0xb0b0b0b0b0b0b0b0
def y1W:=0xeaeaeaeaeaeaeaea
def y1X:=0xcececececececece
def y1Y:=0xfc00fc00fc00fc
def y1Z:=0xc4c4c4c4c4c4c4c4
def y20:=0x5f005f005f005f00
def y21:=0xfa00fa00fa00fa
def y22:=0xff00aa00ff00aa00
def y23:=0xcc00cc00cc00cc00
def y24:=0x55ff000055ff0000
def y25:=0xffaaaaaaffaaaaaa
def y26:=0xffccccccffcccccc
def y27:=0x3333330033333300
def y28:=0x5555550055555500
def y29:=0xaa00aaaaaa00aaaa
def y2a:=0x5f4c5f4c5f4c5f4c
def y2b:=0xff0aff0aff0aff0a
def y2c:=0xaa88aa88aa88aa88
def y2d:=0xf0000000f0000
def y2e:=0xf0fff0f0f0fff0f0
def y2f:=0xf5f50000f5f50000
def y2g:=0xffffccfcffffccfc
def y2h:=0xccfc0000ccfc
def y2i:=0xccffccfcccffccfc
def y2j:=0xff0fcc0cff0fcc0c
def y2k:=0xffffffccffffffcc
def y2l:=0xccfcccfcccfcccfc
def y2m:=0xff00cc00ff00cc
def y2n:=52982716575792
def y2o:=0xaf00af00af00af00
def y2p:=0xaaaaffaaaaaaffaa
def y2q:=0xaaaa00aaaaaa00aa
def y2r:=0x330033aa330033aa
def y2s:=0x330a330a330a330a
def y2t:=0xf0f000a0f0f000a
def y2u:=0xfff5f0f0fff5f0f0
def y2v:=0xaa00a000aa00a0
def y2w:=0xff55f050ff55f050
def y2x:=0x3f0f33003f0f3300
def y2y:=0xf0f0fff08080888
def y2z:=0xffff00ffffff0088
def y2A:=0xf000f000f070f070
def y2B:=0xfffff000fffff030
def y2C:=0xf0f0f000f0f0f030
def y2D:=0xf0f00f00f0f00f0
def y2E:=0xffff0f0f88880808
def y2F:=0xbbbb8888bbbb8888
def y2G:=0x8888f8f88888f8f8
def y2H:=0x7777777777770000
def y2I:=0x3f3f3f3f3f3f0000
def y2J:=0x3333ff003333ff00
def y2K:=0x202aaaa0202aaaa
def y2L:=0xfcfcfcfcfcfc0000
def y2M:=0xf3f3f300f3f3f300
def y2N:=0xf3f3f3f3f3f30000
def y2O:=0xf0f0f0f030300000
def y2P:=0x33f300f033f300f0
def y2Q:=0xff000000cc
def y2R:=0xffff00f0cccc00c0
def y2S:=0xffffffffcccc0c0c
def y2T:=0xffff0f0fffff0c0c
def y2U:=0xfcfcfcccfcfcfccc
def y2V:=0xdddd0000dddd0000
def y2W:=0xffffffffc0c0c0c0
def y2X:=0xeeeecccceeeecccc
def y2Y:=0xfffffffff0f00000
def y2Z:=0xffffffff0000f0f0
def y30:=0x3333000033332222
def y31:=4244438268
def y32:=0xf3f30000f3f30000
def y33:=0xffff3030ffff3030
def y34:=0xfffffcfcfffffcfc
def y35:=0xf0f0f0f0f0f0c0c0
def y36:=0xfafaaaaafafaaaaa
def y37:=4294963440
def y38:=0xcccccccccccc0000
def y39:=0xffaa0000ffaa
def y3a:=0xf4f4f4f4f4f4f4f4
def y3b:=0xc8c8c8c8c8c8c8c8
def y3c:=0x3232323232323232
def y3d:=0x5454545454545454
def y3e:=0xe0e0e0e0e0e0e0e0
def y3f:=0xdcdcdcdcdcdcdcdc
def y3g:=0x5550555055505550
def y3h:=0x44cc44cc44cc44cc
def y3i:=0xaa000000aa000000
def y3j:=0x5500ff005500ff00
def y3k:=0xfcccfcccfcccfccc
def y3l:=0xf200f200f200f2
def y3m:=0xec00ec00ec00ec
def y3n:=0xa0eca0eca0eca0ec
def y3o:=0xff22ff22ff22ff22
def y3p:=0xffa0ffa0ffa0ffa0
def y3q:=0xf050f050f050f050
def y3r:=0xff30ff30ff30ff30
def y3s:=0xaaa0aaa0aaa0aaa0
def y3t:=0xaa0aaa0aaa0aaa0a
def y3u:=0xff000a00ff000a
def y3v:=0xfafaf0f0fafaf0f0
def y3w:=0xcccc4444cccc4444
def y3x:=0xf0f0fafaf0f0fafa
def y3y:=0xfffffff0fffffff0
def y3z:=0xfa00fa00fa00fa00
def y3A:=0xa0a0ffa0a0a0ffa0
def y3B:=0xffffa0f0ffffa0f0
def y3C:=0xa0a0f0a0a0a0f0a0
def y3D:=0xa000a000a000a000
def y3E:=0x50f050f050f050f0
def y3F:=0xa0f0a0f0a0f0a0f0
def y3G:=93458488382720
def y3H:=0xf0000000f000
def y3I:=0xf0f000f0f0f000f0
def y3J:=0x5500550055005500
def y3K:=0x33aa330033aa3300
def y3L:=0xffaaffa0ffaaffa0
def y3M:=0xa0a0aff080808cc
def y3N:=0xf0f0fff0f0f0ccc
def y3O:=0x333300ff333300cc
def y3P:=0xf0333330f0
def y3Q:=0xf0f000f0f3f300c0
def y3R:=0xf0f0f0faf2f2f2fa
def y3S:=0xfffff000fcfcf030
def y3T:=0xffff0a0acccc0808
def y3U:=0xfcfcfc0cfcfcfc0c
def y3V:=0xfcfcfcfccccccccc
def y3W:=0xf0f0fcccf0f0fccc
def y3X:=0xf3f3f0f0f3f3c0c0
def y3Y:=0xff00f000cc00c0
def y3Z:=0xf0f0f000f3f3f300
def y40:=730717102762
def y41:=0xfffffff0fcfcfcf0
def y42:=0xf00f0000f00f0
def y43:=0xffff0cccffff0ccc
def y44:=0xf8f88888f8f88888
def y45:=0xffff00002222
def y46:=0x3333020233330202
def y47:=0xfdfdccccfdfdcccc
def y48:=0xf5f5f5f5c4c4c4c4
def y49:=0xf5f5f5f5f5f50000
def y4a:=0xa0a0a0affff0a0a
def y4b:=0x3333333322220000
def y4c:=0x5555ffff4444cccc
def y4d:=0xff00ff000000aa
def y4e:=0x3333333300002222
def y4f:=0xffffccccddddcccc
def y4g:=0xc0c0c0c0ffffc0c0
def y4h:=0xfcfc0c0cfcfc0c0c
def y4i:=0xfc000000fc
def y4j:=0xfcfcfcfc0000fcfc
def y4k:=0xffffff0cffffff0c
def y4l:=0xc0c0c0cffff0c0c
def y4m:=0xffffffffcfcf0000
def y4n:=0x3000f0003000f0
def y4o:=0xaaaa8a8aaaaa8a8a
def y4p:=0xffffffff0f0f0c0c
def y4q:=0xaaaaaaaaaaaa8888
def y4r:=0xf0f0f0f0f0f0c0c
def y4s:=0xf0f0f0f000003030
def y4t:=0xa0a8a8a0a0a8a8a
def y4u:=0x33330000ffffcccc
def y4v:=0xffffaaaaffff8888
def y4w:=0xf0fffff0c0ccccc
def y4x:=0xf0f0ffffc0c0cccc
def y4y:=0xa0a0a0a8a8a8a8a
def y4z:=0xf0f00000fcfccccc
def y4A:=0xf0f0ccccfcfc
def y4B:=0xcc00fc00cc00fc
def y4C:=0xffffff00f0f0f000
def y4D:=0xffffccccfcfccccc
def y4E:=0xccccffffccccfcfc
def y4F:=0xcccc0000fcfc
def y4G:=0x3333000033333030
def y4H:=0xffffcccccfcfcccc
def y4I:=0xc0c0ccc0c0c0ccc
def y4J:=0xa0a0a0aaaaa0a0a
def y4K:=0x7070707070707070
def y4L:=0xa0a00000a0a00000
def y4M:=0xa0a00000a0a0
def y4N:=0x5f5f00005f5f0000
def y4O:=0xffffffffa0a0a0a0
def y4P:=0xffffffff0a0a0a0a
def y4Q:=0x5050f0f05050f0f0
def y4R:=0xf0f05050f0f05050
def y4S:=0xcccccccceeeeeeee
def y4T:=0xf0f0f0f050505050
def y4U:=0xffff0000ffffaaaa
def y4V:=0xffff000055550000
def y4W:=0xcfcf0000cfcf0000
def y4X:=0xffffffff30303030
def y4Y:=37529424241186
def y4Z:=0xf0f0c0c0f0f0c0c
def y50:=0xf0f03030f0f03030
def y51:=0xf0f0f0f030303030
def y52:=0xc0ccccc0c0ccccc
def y53:=0xcccc0c0ccccc0c0c
def y54:=0xaaaaaaaaa0a0a0a0
def y55:=0x3333333330303030
def y56:=0xffff0000f0f00000
def y57:=0xffff0000f0f0
def y58:=0xaaaaaaaa0a0a0a0a
def y59:=0xffff00000f0f0000
def qC:=[y0,y5]
def q0o:=[y07,y0]
def q0s:=[y3,y0]
def qa:=[y0,y2,y4]
def qb:=y1::q0s
def qd:=[y0,y5,y2]
def qg:=[y5,y2,y4]
def qr:=[y2,y4,y7]
def qx:=[y0,y5,y4]
def qW:=[y0,y2,yl]
def qZ:=[y0,y5,yM]
def q0n:=[y3,y5,y2]
def q0t:=y3::qC
def q0:=y0::qg
def q3:=y1::q0t
def q9:=y0::qr
def qc:=[y0,y2,y6,y4]
def qm:=[y1,y3,y0,y2]
def qq:=[y0,y5,y2,y7]
def qw:=[y0,y5,y2,yl]
def qB:=[y0,yL,y2,y4]
def qM:=[y3,y0,y2,y6]
def qO:=[y5,y2,y4,yb]
def qP:=y3::qd
def q07:=[y1,y3,y2,y4]
def q0d:=[y5,y2,yk,y4]
def q0f:=[y0,y5,y2,yk]
def q0g:=[y0,y2,yc,y4]
def q0q:=[yd,yv,y0,y2]
def q0z:=[y0,yx,y2,y4]
def q0F:=y5::qr
def q0J:=[y0,y2,y6,yl]
def q2:=y1::qP
def q5:=y0::q0F
def q6:=y1::y3::qa
def q8:=[y0,y5,y2,yc,y4]
def qf:=[y0,y2,y6,y4,y7]
def qh:=[y3,y0,y5,y2,y6]
def qj:=y3::q0
def qk:=[y0,y5,y2,y7,yb]
def qn:=y1::q0
def qp:=[y0,y5,yx,y2,y4]
def qs:=[y3,y0,y6,y4,yb]
def qA:=[y0,y5,y2,y4,yU]
def qH:=[y1,y3,y0,y08,y5]
def qJ:=[y1,y3,y0,y5,yu]
def qL:=[y1,y0,y5,y2,yc]
def qR:=[y0,y5,y2,y4,y0f]
def qS:=[y3,yf,y0,y4,yb]
def qT:=[y1,y3,y0,y6,y4]
def qX:=[y0,y5,y2,y4,yl]
def q01:=y1::y3::qx
def q02:=y1::y3::y0o::qC
def q03:=[y0,y5,y2,y0k,y4]
def q06:=[y3,y0,y0G,y2,y4]
def q0b:=[y1,y3,y0,y5,y0n]
def q0c:=y8::y1::qa
def q0e:=[y3,y0,y5,y2,y02]
def q0p:=[y1,y3,y0,yu,y2]
def q0u:=[y1,y3,y0,y5,y6]
def q0v:=[y1,y3,y5,y2,yk]
def q0w:=y1::q9
def q0x:=[y0,y5,y2,y0L,y4]
def q0y:=y8::y1::qx
def q0C:=y1::y3::qg
def q0E:=[y0,y2,yI,y4,y7]
def q1:=y1::qj
def q4:=y1::y3::qc
def q7:=y3::y0::qO
def qe:=y1::y3::yf::qa
def ql:=y1::y3::q0f
def qt:=[y1,y3,y0,y2,yT,y4]
def qu:=[y1,y3,y0,y2,yI,y4]
def qD:=[y1,y3,y0,y5,y2,yb]
def qI:=y1::q5
def qK:=[y1,y3,y0,y5,yu,y2]
def qN:=[y3,y0,y5,y2,y4,y05]
def qQ:=y3::yN::q0
def qU:=[y1,y3,y0,y2,y4,yb]
def q00:=y1::y3::q9
def q05:=[y3,y0,y2,y6,y4,y05]
def q08:=[y1,y3,y0,yk,y6,y4]
def q09:=[y1,y3,y0,yc,y6,y4]
def q0i:=y9::q6
def q0D:=[y1,y3,y0,y5,y1y,y2]
def q0G:=y1::y3::yH::qa
def q0I:=y1::y3::yV::qa
def qi:=y1::y3::q8
def qo:=y1::y3::q5
def qv:=y1::y3::yA::q0
def qy:=y1::q7
def qz:=y1::y3::yH::q0
def qE:=[y1,y3,y0,y2,y6,y4,yb]
def qF:=y9::y1::y3::q0g
def qG:=y1::y3::y0::q0d
def qV:=[y1,y3,y0,y5,y2,y4,y0t]
def qY:=[y1,y3,y0,y2,yc,y6,y4]
def q04:=y1::y3::y0h::q0
def q0a:=y1::y3::y0::yt::qg
def q0h:=[y1,y3,y0,y5,y2,y0Z,y4]
def q0j:=[y1,y3,y0,y5,y2,y4,y2Y]
def q0k:=[y1,y3,y0,y5,y2,y4,y2Z]
def q0l:=[y1,y3,y0,y5,y2,y4,y0m]
def q0m:=[y1,y3,y0,y5,y2,y4,y1j]
def q0r:=[y1,y3,y0,y5,y2,y4,yJ]
def q0A:=y1::y3::qp
def q0B:=y1::y3::qf
def q0H:=y1::y3::yR::q0
def s0_T:=0x2e2e2e2e2e2e2e2e
def s0_R:=[0,1,2]
def s0_E:=[(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s0_B:bOK s0_T s0_R s0_E=true:=by decide +kernel
def s0_Z:List SD:=[]
def s0_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s0_t:Tb:=(s0_C.map (mC true s0_Z),[],[[]],[1,2,3,5],[0,4,6,7])
def s0_PM:=[2,4,8,32]
def s0_QM:=[1,16,64,128]
def s0_C16:=t16 s0_t.cuts
def s0_K16:=t16 (s0_t.kws.map mK)
def s0_P:List (List Nat):=[]
def s0_d_2:=[qb]
set_option maxHeartbeats 0 in
theorem s0_L:Lw true s0_R s0_T 3:=by
  have z:∀ s∈s0_Z,SP true s0_R s0_T s:=zN
  have tp:TP true s0_R s0_T s0_t:=mTP2 z
  have c:=mDC2 s0_B tp 0 15 4 4 16 4369 65535 s0_PM s0_QM s0_C16 s0_K16
  have l2:=lSF2 s0_d_2 0 [] (dH s0_P 0 0 []) c (LN0 true s0_T 1)
  exact lSr2 s0_B l2

def s1_T:=0x1a1a1a1a1a1a1a1a
def s1_R:=[0,1,2]
def s1_E:=[(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B:bOK s1_T s1_R s1_E=true:=by decide +kernel
def s1_Z:List SD:=[]
def s1_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s1_t:Tb:=(s1_C.map (mC true s1_Z),[],[[]],[1,3,4],[0,2,5,6,7])
def s1_PM:=[2,8,16]
def s1_QM:=[1,4,32,64,128]
def s1_C16:=t16 s1_t.cuts
def s1_K16:=t16 (s1_t.kws.map mK)
def s1_P:=[[0,1,2,3]]
def s1_d_1:=[[y1,y1V],[y1W,y0]]
def s1_x_1:=t16 s1_d_1
def s1_d_2:=[y1::q0o,[y1k,y1,y0],[y1,yO,y0],[yF,y1,y0]]
def s1_x_2:=t16 s1_d_2
def s1_d_3:=[qb]
set_option maxHeartbeats 0 in
theorem s1_L:Lw true s1_R s1_T 4:=by
  have z:∀ s∈s1_Z,SP true s1_R s1_T s:=zN
  have tp:TP true s1_R s1_T s1_t:=mTP2 z
  have c:=mDC2 s1_B tp 0 31 3 5 32 1057 32767 s1_PM s1_QM s1_C16 s1_K16
  have l1:=lSF2 s1_d_1 0 [] (dH s1_P 0 0 []) c (LN0 true s1_T 0)
  have n1:2=s1_d_1.length:=rfl
  have l2:=lSF2 s1_d_2 2 s1_x_1 (dH s1_P 2 2 [1]) c l1 n1
  have n2:4=s1_d_2.length:=rfl
  have l3:=lSF2 s1_d_3 4 s1_x_2 (dH s1_P 4 4 [291]) c l2 n2
  exact lSr2 s1_B l3

def s2_T:=0x3e3e3e3e3e3e3e3e
def s2_R:=[0,1,2]
def s2_E:=[(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B:bOK s2_T s2_R s2_E=true:=by decide +kernel
def s2_Z:List SD:=[]
def s2_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s2_t:Tb:=(s2_C.map (mC true s2_Z),[],[[]],[1,2,3,4,5],[0,6,7])
def s2_PM:=[2,4,8,16,32]
def s2_QM:=[1,64,128]
def s2_C16:=t16 s2_t.cuts
def s2_K16:=t16 (s2_t.kws.map mK)
def s2_P:=[[0,1,2,3]]
def s2_d_1:=[[y3,y1l],[y1X,y0]]
def s2_x_1:=t16 s2_d_1
def s2_d_2:=[y3::q0o,ye::q0s,[y3,y0,y08],ya::q0s]
def s2_x_2:=t16 s2_d_2
def s2_d_3:=[qb]
set_option maxHeartbeats 0 in
theorem s2_L:Lw true s2_R s2_T 4:=by
  have z:∀ s∈s2_Z,SP true s2_R s2_T s:=zN
  have tp:TP true s2_R s2_T s2_t:=mTP2 z
  have c:=mDC2 s2_B tp 0 7 5 3 8 4681 32767 s2_PM s2_QM s2_C16 s2_K16
  have l1:=lSF2 s2_d_1 0 [] (dH s2_P 0 0 []) c (LN0 true s2_T 0)
  have n1:2=s2_d_1.length:=rfl
  have l2:=lSF2 s2_d_2 2 s2_x_1 (dH s2_P 2 2 [1]) c l1 n1
  have n2:4=s2_d_2.length:=rfl
  have l3:=lSF2 s2_d_3 4 s2_x_2 (dH s2_P 4 4 [291]) c l2 n2
  exact lSr2 s2_B l3

def s3_T:=0x25e025e025e025e
def s3_R:=[0,1,2,3]
def s3_E:=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s3_B:bOK s3_T s3_R s3_E=true:=by decide +kernel
def s3_Z:=[(3855,3,[0,1,3],false),(13107,4,[0,3,2],false),(255,4,[1,0,2],false)]
def s3_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[(1,0,2)]),(2,[])]
def s3_t:Tb:=(s3_C.map (mC true s3_Z),[],[[]],[1,2,3,4,6,9],[0,5,7,8,10,11,12,13,14,15])
def s3_PM:=[2,4,8,16,64,512]
def s3_QM:=[1,32,128,256,1024,2048,4096,8192,16384,32768]
def s3_C16:=t16 s3_t.cuts
def s3_K16:=t16 (s3_t.kws.map mK)
def s3_P:=[[1,0,2,4,3,5,6]]
def s3_d_3:=[[ya,y1,yt,y5],[y1Y,y1,y0,yt]]
def s3_x_3:=t16 s3_d_3
def s3_d_4:=[qH,ya::q3,[y1,y0,yt,y5]]
def s3_x_4:=t16 s3_d_4
def s3_d_5:=[q3]
set_option maxHeartbeats 0 in
theorem s3_L:Lw true s3_R s3_T 6:=by
  have z:∀ s∈s3_Z,SP true s3_R s3_T s:=zS 0 s3_B s0_B s0_L (zS 0 s3_B s1_B s1_L (zS 0 s3_B s2_B s2_L (zN)))
  have tp:TP true s3_R s3_T s3_t:=mTP2 z
  have c:=mDC2 s3_B tp 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s3_PM s3_QM s3_C16 s3_K16
  have l3:=lSF2 s3_d_3 0 [] (dH s3_P 0 0 []) c (LN0 true s3_T 2)
  have n3:2=s3_d_3.length:=rfl
  have l4:=lSF2 s3_d_4 2 s3_x_3 (dH s3_P 9 9 [13204726053]) c l3 n3
  have n4:3=s3_d_4.length:=rfl
  have l5:=lSF2 s3_d_5 3 s3_x_4 (dH s3_P 22 24 [0xe1135124421060010e11412]) c l4 n4
  exact lSr2 s3_B l5

def s4_T:=0xeac8eac8eac8eac8
def s4_R:=[0,1,2,3]
def s4_E:=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s4_B:bOK s4_T s4_R s4_E=true:=by decide +kernel
def s4_Z:List SD:=[]
def s4_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s4_t:Tb:=(s4_C.map (mC true s4_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
def s4_PM:=[8,64,128,512,2048,8192,16384,32768]
def s4_QM:=[1,2,4,16,32,256,1024,4096]
def s4_C16:=t16 s4_t.cuts
def s4_K16:=t16 (s4_t.kws.map mK)
def s4_P:List (List Nat):=[]
def s4_d_3:=[q3]
set_option maxHeartbeats 0 in
theorem s4_L:Lw true s4_R s4_T 4:=by
  have z:∀ s∈s4_Z,SP true s4_R s4_T s:=zN
  have tp:TP true s4_R s4_T s4_t:=mTP2 z
  have c:=mDC2 s4_B tp 0 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) s4_PM s4_QM s4_C16 s4_K16
  have l3:=lSF2 s4_d_3 0 [] (dH s4_P 0 0 []) c (LN0 true s4_T 2)
  exact lSr2 s4_B l3

def s5_T:=0x6e6e6e6e6e6e6e6e
def s5_R:=[0,1,2]
def s5_E:=[(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s5_B:bOK s5_T s5_R s5_E=true:=by decide +kernel
def s5_Z:List SD:=[]
def s5_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s5_t:Tb:=(s5_C.map (mC true s5_Z),[],[[]],[1,2,3,5,6],[0,4,7])
def s5_PM:=[2,4,8,32,64]
def s5_QM:=[1,16,128]
def s5_C16:=t16 s5_t.cuts
def s5_K16:=t16 (s5_t.kws.map mK)
def s5_P:=[[0,1,2,3]]
def s5_d_1:=[[y1,y1Z],[y1m,y3]]
def s5_x_1:=t16 s5_d_1
def s5_d_2:=[[ym,y1,y3],[ya,y1,y3],[y1,yO,y3],[yB,y1,y3]]
def s5_x_2:=t16 s5_d_2
def s5_d_3:=[qb]
set_option maxHeartbeats 0 in
theorem s5_L:Lw true s5_R s5_T 4:=by
  have z:∀ s∈s5_Z,SP true s5_R s5_T s:=zN
  have tp:TP true s5_R s5_T s5_t:=mTP2 z
  have c:=mDC2 s5_B tp 0 7 5 3 8 4681 32767 s5_PM s5_QM s5_C16 s5_K16
  have l1:=lSF2 s5_d_1 0 [] (dH s5_P 0 0 []) c (LN0 true s5_T 0)
  have n1:2=s5_d_1.length:=rfl
  have l2:=lSF2 s5_d_2 2 s5_x_1 (dH s5_P 2 2 [1]) c l1 n1
  have n2:4=s5_d_2.length:=rfl
  have l3:=lSF2 s5_d_3 4 s5_x_2 (dH s5_P 4 4 [291]) c l2 n2
  exact lSr2 s5_B l3

def s6_T:=0x1e1e1e1e1e1e1e1e
def s6_R:=[0,1,2]
def s6_E:=[(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B:bOK s6_T s6_R s6_E=true:=by decide +kernel
def s6_Z:List SD:=[]
def s6_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s6_t:Tb:=(s6_C.map (mC true s6_Z),[],[[]],[1,2,3,4],[0,5,6,7])
def s6_PM:=[2,4,8,16]
def s6_QM:=[1,32,64,128]
def s6_C16:=t16 s6_t.cuts
def s6_K16:=t16 (s6_t.kws.map mK)
def s6_P:=[[0,1,2,3,4]]
def s6_d_1:=[q0o]
def s6_x_1:=t16 s6_d_1
def s6_d_2:=[y1::q0o,y3::q0o,q0o,ye::q0s,[y1k,y1,y0]]
def s6_x_2:=t16 s6_d_2
def s6_d_3:=[qb]
set_option maxHeartbeats 0 in
theorem s6_L:Lw true s6_R s6_T 4:=by
  have z:∀ s∈s6_Z,SP true s6_R s6_T s:=zN
  have tp:TP true s6_R s6_T s6_t:=mTP2 z
  have c:=mDC2 s6_B tp 0 15 4 4 16 4369 65535 s6_PM s6_QM s6_C16 s6_K16
  have l1:=lSF2 s6_d_1 0 [] (dH s6_P 0 0 []) c (LN0 true s6_T 0)
  have n1:1=s6_d_1.length:=rfl
  have l2:=lSF2 s6_d_2 1 s6_x_1 (dH s6_P 2 2 [0]) c l1 n1
  have n2:5=s6_d_2.length:=rfl
  have l3:=lSF2 s6_d_3 5 s6_x_2 (dH s6_P 5 5 [4660]) c l2 n2
  exact lSr2 s6_B l3

def s7_T:=0x7fa07fa07fa07fa
def s7_R:=[0,1,2,3]
def s7_E:=[(0,0,1),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B:bOK s7_T s7_R s7_E=true:=by decide +kernel
def s7_Z:=[(13107,4,[0,2,3],false),(52428,4,[0,2,3],false),(3855,4,[0,3,1],false),(43605,4,[2,1,0],false)]
def s7_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(0,[(1,0,2)]),(2,[]),(3,[])]
def s7_t:Tb:=(s7_C.map (mC true s7_Z),[],[[]],[1,3,4,5,6,7,8,9,10],[0,2,11,12,13,14,15])
def s7_PM:=[2,8,16,32,64,128,256,512,1024]
def s7_QM:=[1,4,2048,4096,8192,16384,32768]
def s7_C16:=t16 s7_t.cuts
def s7_K16:=t16 (s7_t.kws.map mK)
def s7_P:=[[0,3,1,4,2,5,6]]
def s7_d_4:=[yQ::q3,q0b]
def s7_x_4:=t16 s7_d_4
def s7_d_5:=[q3]
set_option maxHeartbeats 0 in
theorem s7_L:Lw true s7_R s7_T 6:=by
  have z:∀ s∈s7_Z,SP true s7_R s7_T s:=zS 0 s7_B s2_B s2_L (zS 2 s7_B s6_B s6_L (zS 0 s7_B s5_B s5_L (zE 0 3 s7_B s1_B s1_L (zN))))
  have tp:TP true s7_R s7_T s7_t:=mTP2 z
  have c:=mDC2 s7_B tp 5 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) s7_PM s7_QM s7_C16 s7_K16
  have l4:=lSF2 s7_d_4 0 [] (dH s7_P 5 5 [9218]) c (LN0 true s7_T 3)
  have n4:2=s7_d_4.length:=rfl
  have l5:=lSF2 s7_d_5 2 s7_x_4 (dH s7_P 18 22 [0xe1201e356330020e521e1]) c l4 n4
  exact lSr2 s7_B l5

def s8_T:=0x606060606060606
def s8_R:=[0,1,2]
def s8_E:=[(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s8_B:bOK s8_T s8_R s8_E=true:=by decide +kernel
def s8_Z:List SD:=[]
def s8_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s8_t:Tb:=(s8_C.map (mC true s8_Z),[],[[]],[1,2],[0,3,4,5,6,7])
def s8_PM:=[2,4]
def s8_QM:=[1,8,16,32,64,128]
def s8_C16:=t16 s8_t.cuts
def s8_K16:=t16 (s8_t.kws.map mK)
def s8_P:=[[0,1,2,3]]
def s8_d_1:=[[y08,yt],[ya,yB]]
def s8_x_1:=t16 s8_d_1
def s8_d_2:=[[y3,y0,y08],ya::q0s,[y1,y0,yt],[yB,y1,y0]]
def s8_x_2:=t16 s8_d_2
def s8_d_3:=[qb]
set_option maxHeartbeats 0 in
theorem s8_L:Lw true s8_R s8_T 4:=by
  have z:∀ s∈s8_Z,SP true s8_R s8_T s:=zN
  have tp:TP true s8_R s8_T s8_t:=mTP2 z
  have c:=mDC2 s8_B tp 0 63 2 6 64 65 4095 s8_PM s8_QM s8_C16 s8_K16
  have l1:=lSF2 s8_d_1 0 [] (dH s8_P 0 0 []) c (LN0 true s8_T 0)
  have n1:2=s8_d_1.length:=rfl
  have l2:=lSF2 s8_d_2 2 s8_x_1 (dH s8_P 4 4 [257]) c l1 n1
  have n2:4=s8_d_2.length:=rfl
  have l3:=lSF2 s8_d_3 4 s8_x_2 (dH s8_P 4 4 [291]) c l2 n2
  exact lSr2 s8_B l3

def s9_T:=0x25a025a025a025a
def s9_R:=[0,1,2,3]
def s9_E:=[(0,0,1),(1,9,11),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s9_B:bOK s9_T s9_R s9_E=true:=by decide +kernel
def s9_Z:=[(52428,4,[0,2,3],false),(13107,4,[0,3,2],false),(43605,4,[2,1,0],false)]
def s9_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(0,[(1,0,2)]),(1,[(1,0,1)]),(1,[(0,2,1)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(1,[(2,2,1)])]
def s9_t:Tb:=(s9_C.map (mC true s9_Z),[],[[]],[1,3,4,6,9],[0,2,5,7,8,10,11,12,13,14,15])
def s9_PM:=[2,8,16,64,512]
def s9_QM:=[1,4,32,128,256,1024,2048,4096,8192,16384,32768]
def s9_C16:=t16 s9_t.cuts
def s9_K16:=t16 (s9_t.kws.map mK)
def s9_P:=[[0,1,2,11,9,10,12,3,4,5,6,7,8,13,14,15],[16,17,18]]
def s9_d_3:=[y20::qb,y21::qb,[ya,yZ,y3,y5],y1n::q0t]
def s9_x_3:=t16 s9_d_3
def s9_d_4:=[ym::q3,qH,ya::q3,yZ::q3,yQ::q3,q0b,q02,qJ,y9::q3,y0w::q3]
def s9_x_4:=t16 s9_d_4
def s9_d_5:=[q3]
set_option maxHeartbeats 0 in
theorem s9_L:Lw true s9_R s9_T 6:=by
  have z:∀ s∈s9_Z,SP true s9_R s9_T s:=zS 2 s9_B s8_B s8_L (zS 0 s9_B s1_B s1_L (zE 0 3 s9_B s1_B s1_L (zN)))
  have tp:TP true s9_R s9_T s9_t:=mTP2 z
  have c:=mDC2 s9_B tp 9 2047 5 11 2048 17600780175361 0x7fffffffffffff s9_PM s9_QM s9_C16 s9_K16
  have l3:=lSF2 s9_d_3 0 [] (dH s9_P 0 0 []) c (LN0 true s9_T 2)
  have n3:4=s9_d_3.length:=rfl
  have l4:=lSF2 s9_d_4 4 s9_x_3 (dH s9_P 34 36 [0x124102510301310781026019a1001b0b110]) c l3 n3
  have n4:10=s9_d_4.length:=rfl
  have l5:=lSF2 s9_d_5 10 s9_x_4 (dH s9_P 24 33 [0x10e14536b2b3220e110010e1b4b5b6b7]) c l4 n4
  exact lSr2 s9_B l5

def s10_T:=0x3f5f2a003f5f2a
def s10_R:=[0,1,2,3,4]
def s10_E:=[(0,0,1),(1,5,7),(2,3,7),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s10_B:bOK s10_T s10_R s10_E=true:=by decide +kernel
def s10_Z:=[(1145324612,4,[3,2,4],false),(2863311530,4,[2,3,4,1],true),(50529027,4,[0,3,4],false),(202116108,4,[0,3,4],false),(61680,4,[3,1,0],false),(3435973836,6,[3,0,4,2],false),(13107,4,[0,3,2],false),(1347440720,4,[3,1,4],false),(858993459,6,[0,2,4,3],false),(2857740885,6,[4,1,0,2],false)]
def s10_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,1,2)]),(1,[]),(2,[]),(2,[(1,0,2)]),(3,[(1,0,2)]),(4,[]),(5,[(1,1,2),(2,0,2)]),(6,[]),(0,[]),(7,[]),(8,[(1,0,3)]),(9,[]),(5,[(1,1,2)]),(5,[(1,0,2)]),(5,[(2,0,2)]),(8,[]),(5,[])]
def s10_t:Tb:=(s10_C.map (mC true s10_Z),[],[[]],[1,3,5,8,9,10,11,12,14,16,17,18,19,20,21],[0,2,4,6,7,13,15,22,23,24,25,26,27,28,29,30,31])
def s10_PM:=[2,8,32,256,512,1024,2048,4096,16384,65536,131072,262144,524288,1048576,2097152]
def s10_QM:=[1,4,16,64,128,8192,32768,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s10_C16:=t16 s10_t.cuts
def s10_K16:=t16 (s10_t.kws.map mK)
def s10_P:=[[5,0,1,2,8,3,7,4,17,18,21,19,20,24,6,11],[12,22,14,15,16,9,10,23,13]]
def s10_d_3:=[[yp,y0x,y3,y0T]]
def s10_x_3:=t16 s10_d_3
def s10_d_4:=[yp::y0x::qb,[yp,y3,y0T,y5,y02],[y0x,y3,y0T,y5,y2],[yp,y3,y0,y22,y02],[yp,y0x,y3,y0,y02]]
def s10_x_4:=t16 s10_d_4
def s10_d_5:=[y39::q2,[yp,y1,y3,y0,y5,y02],y0x::q2,[y3,y0T,y5,y2,y02],[yp,y3,y0,y5,y02],[y3,y0,y22,y5,y2,y02],y0x::q0e,yp::q0u]
def s10_x_5:=t16 s10_d_5
def s10_d_6:=[[y1,y3,y0,y5,y0n,y2],y1::q0e,q0e,yj::qP,y1::qh,yp::q2]
def s10_x_6:=t16 s10_d_6
def s10_d_7:=[q2]
set_option maxHeartbeats 0 in
theorem s10_L:Lw true s10_R s10_T 8:=by
  have z:∀ s∈s10_Z,SP true s10_R s10_T s:=zS 2 s10_B s1_B s1_L (zS 1 s10_B s4_B s4_L (zS 0 s10_B s2_B s2_L (zS 2 s10_B s2_B s2_L (zS 4 s10_B s1_B s1_L (zS 2 s10_B s3_B s3_L (zS 0 s10_B s5_B s5_L (zS 4 s10_B s1_B s1_L (zS 0 s10_B s7_B s7_L (zE 0 3 s10_B s9_B s9_L (zN))))))))))
  have tp:TP true s10_R s10_T s10_t:=mTP2 z
  have c:=mDC2 s10_B tp 17 131071 15 17 131072 (oL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) s10_PM s10_QM s10_C16 s10_K16
  have l3:=lSF2 s10_d_3 0 [] (dH s10_P 0 0 []) c (LN0 true s10_T 2)
  have n3:1=s10_d_3.length:=rfl
  have l4:=lSF2 s10_d_4 1 s10_x_3 (dH s10_P 5 5 [98696]) c l3 n3
  have n4:5=s10_d_4.length:=rfl
  have l5:=lSF2 s10_d_5 5 s10_x_4 (dH s10_P 53 62 [0x12118231185575225e02092b011b360e11400b366b390b1a7501b15740b0a1]) c l4 n4
  have n5:8=s10_d_5.length:=rfl
  have l6:=lSF2 s10_d_6 8 s10_x_5 (dH s10_P 201 100 [0x421412e14ba44bb31213220110282527252024242101042e0004632312124003232202009b422b011505e0057b5567575756227b550505005005b1220e3a0b62,0x2bc0041e20101414040e0101061466101010eb121200bd631313030e0b20e1b212213b714163e000300b2090a0e1b760b200]) c l5 n5
  have n6:6=s10_d_6.length:=rfl
  have l7:=lSF2 s10_d_7 6 s10_x_6 (dH s10_P 45 54 [0x34433003484b409b04b103b83e0b934b93b843630303030300ab60]) c l6 n6
  exact lSr2 s10_B l7

def s11_T:=0x1818181818181818
def s11_R:=[0,1,2]
def s11_E:=[(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s11_B:bOK s11_T s11_R s11_E=true:=by decide +kernel
def s11_Z:List SD:=[]
def s11_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s11_t:Tb:=(s11_C.map (mC true s11_Z),[],[[]],[3,4],[0,1,2,5,6,7])
def s11_PM:=[8,16]
def s11_QM:=[1,2,4,32,64,128]
def s11_C16:=t16 s11_t.cuts
def s11_K16:=t16 (s11_t.kws.map mK)
def s11_P:=[[0,9,1,2,3,4,5,6,7,8,10,11,14,12,13]]
def s11_d_2:=[yi::q0o,[y1,y3,y1l],[y1,y3,y1o],[y1,y3,y3a],[y1,y1V,y3],[y1,y0y,y0],[y1p,y1,y0],[y1,y3b,y0],[y3c,y1,y0],[ya,yZ,y3],[y3,y1W,y0],y0U::q0s,y0V::q0s,y3d::q0s,[yB,yF,y1]]
def s11_x_2:=t16 s11_d_2
def s11_d_3:=[yi::qb,y1::y3::q0o,ye::qb,y1k::qb,ym::qb,[y1,y3,y0,y08],ya::qb,yZ::qb,y1::yO::q0s,[y1,y3,y0,yt],yB::qb,yF::qb]
def s11_x_3:=t16 s11_d_3
def s11_d_4:=[qb]
set_option maxHeartbeats 0 in
theorem s11_L:Lw true s11_R s11_T 5:=by
  have z:∀ s∈s11_Z,SP true s11_R s11_T s:=zN
  have tp:TP true s11_R s11_T s11_t:=mTP2 z
  have c:=mDC2 s11_B tp 0 63 2 6 64 65 4095 s11_PM s11_QM s11_C16 s11_K16
  have l2:=lSF2 s11_d_2 0 [] (dH s11_P 0 0 []) c (LN0 true s11_T 1)
  have n2:15=s11_d_2.length:=rfl
  have l3:=lSF2 s11_d_3 15 s11_x_2 (dH s11_P 18 23 [0x2345678911ab0b2b3b1b1]) c l2 n2
  have n3:12=s11_d_3.length:=rfl
  have l4:=lSF2 s11_d_4 12 s11_x_3 (dH s11_P 12 13 [38780996754096]) c l3 n3
  exact lSr2 s11_B l4

def s12_T:=0x2c2c2c2c2c2c2c2c
def s12_R:=[0,1,2]
def s12_E:=[(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s12_B:bOK s12_T s12_R s12_E=true:=by decide +kernel
def s12_Z:List SD:=[]
def s12_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s12_t:Tb:=(s12_C.map (mC true s12_Z),[],[[]],[2,3,5],[0,1,4,6,7])
def s12_PM:=[4,8,32]
def s12_QM:=[1,2,16,64,128]
def s12_C16:=t16 s12_t.cuts
def s12_K16:=t16 (s12_t.kws.map mK)
def s12_P:=[[0,1,2,3]]
def s12_d_1:=[[y3,y3e],[y3f,y0]]
def s12_x_1:=t16 s12_d_1
def s12_d_2:=[y3::q0o,ye::q0s,ym::q0s,yZ::q0s]
def s12_x_2:=t16 s12_d_2
def s12_d_3:=[qb]
set_option maxHeartbeats 0 in
theorem s12_L:Lw true s12_R s12_T 4:=by
  have z:∀ s∈s12_Z,SP true s12_R s12_T s:=zN
  have tp:TP true s12_R s12_T s12_t:=mTP2 z
  have c:=mDC2 s12_B tp 0 31 3 5 32 1057 32767 s12_PM s12_QM s12_C16 s12_K16
  have l1:=lSF2 s12_d_1 0 [] (dH s12_P 0 0 []) c (LN0 true s12_T 0)
  have n1:2=s12_d_1.length:=rfl
  have l2:=lSF2 s12_d_2 2 s12_x_1 (dH s12_P 2 2 [1]) c l1 n1
  have n2:4=s12_d_2.length:=rfl
  have l3:=lSF2 s12_d_3 4 s12_x_2 (dH s12_P 4 4 [291]) c l2 n2
  exact lSr2 s12_B l3

def s13_T:=0x2828282828282828
def s13_R:=[0,1,2]
def s13_E:=[(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s13_B:bOK s13_T s13_R s13_E=true:=by decide +kernel
def s13_Z:List SD:=[]
def s13_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s13_t:Tb:=(s13_C.map (mC true s13_Z),[],[[]],[3,5],[0,1,2,4,6,7])
def s13_PM:=[8,32]
def s13_QM:=[1,2,4,16,64,128]
def s13_C16:=t16 s13_t.cuts
def s13_K16:=t16 (s13_t.kws.map mK)
def s13_P:=[[0,1,2,3]]
def s13_d_1:=[[yi,ym],[ya,ye]]
def s13_x_1:=t16 s13_d_1
def s13_d_2:=[[yi,y1,y0],[ye,y1,y0],[ym,y1,y3],[ya,y1,y3]]
def s13_x_2:=t16 s13_d_2
def s13_d_3:=[qb]
set_option maxHeartbeats 0 in
theorem s13_L:Lw true s13_R s13_T 4:=by
  have z:∀ s∈s13_Z,SP true s13_R s13_T s:=zN
  have tp:TP true s13_R s13_T s13_t:=mTP2 z
  have c:=mDC2 s13_B tp 0 63 2 6 64 65 4095 s13_PM s13_QM s13_C16 s13_K16
  have l1:=lSF2 s13_d_1 0 [] (dH s13_P 0 0 []) c (LN0 true s13_T 0)
  have n1:2=s13_d_1.length:=rfl
  have l2:=lSF2 s13_d_2 2 s13_x_1 (dH s13_P 4 4 [257]) c l1 n1
  have n2:4=s13_d_2.length:=rfl
  have l3:=lSF2 s13_d_3 4 s13_x_2 (dH s13_P 4 4 [291]) c l2 n2
  exact lSr2 s13_B l3

def s14_T:=0x2c802c802c802c8
def s14_R:=[0,1,2,3]
def s14_E:=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s14_B:bOK s14_T s14_R s14_E=true:=by decide +kernel
def s14_Z:=[(43690,4,[1,2,3],false),(43605,5,[1,2,0],false),(50115,4,[0,1,3],false),(3855,4,[0,1,3],false)]
def s14_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(3,0,2)]),(2,[]),(3,[])]
def s14_t:Tb:=(s14_C.map (mC true s14_Z),[],[[]],[3,6,7,9],[0,1,2,4,5,8,10,11,12,13,14,15])
def s14_PM:=[8,64,128,512]
def s14_QM:=[1,2,4,16,32,256,1024,2048,4096,8192,16384,32768]
def s14_C16:=t16 s14_t.cuts
def s14_K16:=t16 (s14_t.kws.map mK)
def s14_P:=[[0,3,2,5,1,4,6,7]]
def s14_d_3:=[[y0I,y1,y3,y5],[y0i,yv,y1,y0]]
def s14_x_3:=t16 s14_d_3
def s14_d_4:=[y1::y23::q0t,y1::y3::qZ,y0i::q3,yv::q3]
def s14_x_4:=t16 s14_d_4
def s14_d_5:=[q3]
set_option maxHeartbeats 0 in
theorem s14_L:Lw true s14_R s14_T 6:=by
  have z:∀ s∈s14_Z,SP true s14_R s14_T s:=zS 1 s14_B s1_B s1_L (zE 0 3 s14_B s11_B s11_L (zE 1 2 s14_B s12_B s12_L (zS 0 s14_B s13_B s13_L (zN))))
  have tp:TP true s14_R s14_T s14_t:=mTP2 z
  have c:=mDC2 s14_B tp 4 4095 4 12 4096 68736258049 0xffffffffffff s14_PM s14_QM s14_C16 s14_K16
  have l3:=lSF2 s14_d_3 0 [] (dH s14_P 0 0 []) c (LN0 true s14_T 2)
  have n3:2=s14_d_3.length:=rfl
  have l4:=lSF2 s14_d_4 2 s14_x_3 (dH s14_P 10 10 [17737721139]) c l3 n3
  have n4:4=s14_d_4.length:=rfl
  have l5:=lSF2 s14_d_5 4 s14_x_4 (dH s14_P 15 18 [0xe510e2112253671e1]) c l4 n4
  exact lSr2 s14_B l5

def s15_T:=0x2ee02ee02ee02ee0
def s15_R:=[0,1,2,3]
def s15_E:=[(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s15_B:bOK s15_T s15_R s15_E=true:=by decide +kernel
def s15_Z:=[(43690,4,[2,3,1],false),(21845,4,[1,2,3],false),(61680,3,[0,1,3],false),(50115,4,[0,1,3],false),(65280,3,[0,1,2],false),(52275,4,[0,1,2],false)]
def s15_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(0,[(0,2,0)]),(0,[(0,2,1)]),(2,[]),(3,[]),(4,[]),(5,[])]
def s15_t:Tb:=(s15_C.map (mC true s15_Z),[],[[]],[5,6,7,9,10,11,13],[0,1,2,3,4,8,12,14,15])
def s15_PM:=[32,64,128,512,1024,2048,8192]
def s15_QM:=[1,2,4,8,16,256,4096,16384,32768]
def s15_C16:=t16 s15_t.cuts
def s15_K16:=t16 (s15_t.kws.map mK)
def s15_P:=[[0,4,1,6,2,3,8,5,9,7,10]]
def s15_d_4:=[y1::yO::q0t,y1::y23::q0t,q02]
def s15_x_4:=t16 s15_d_4
def s15_d_5:=[q3]
set_option maxHeartbeats 0 in
theorem s15_L:Lw true s15_R s15_T 6:=by
  have z:∀ s∈s15_Z,SP true s15_R s15_T s:=zS 1 s15_B s5_B s5_L (zS 0 s15_B s13_B s13_L (zS 4 s15_B s0_B s0_L (zE 1 2 s15_B s12_B s12_L (zS 8 s15_B s0_B s0_L (zE 1 3 s15_B s12_B s12_L (zN))))))
  have tp:TP true s15_R s15_T s15_t:=mTP2 z
  have c:=mDC2 s15_B tp 8 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) s15_PM s15_QM s15_C16 s15_K16
  have l4:=lSF2 s15_d_4 0 [] (dH s15_P 7 7 [2359889]) c (LN0 true s15_T 3)
  have n4:3=s15_d_4.length:=rfl
  have l5:=lSF2 s15_d_5 3 s15_x_4 (dH s15_P 17 19 [0xe120e661178339a131]) c l4 n4
  exact lSr2 s15_B l5

def s16_T:=0x7a007a007a007a0
def s16_R:=[0,1,2,3]
def s16_E:=[(0,4,5),(1,9,11),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B:bOK s16_T s16_R s16_E=true:=by decide +kernel
def s16_Z:=[(52428,5,[0,2,3],false)]
def s16_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s16_t:Tb:=(s16_C.map (mC true s16_Z),[],[[]],[5,7,8,9,10],[0,1,2,3,4,6,11,12,13,14,15])
def s16_PM:=[32,128,256,512,1024]
def s16_QM:=[1,2,4,8,16,64,2048,4096,8192,16384,32768]
def s16_C16:=t16 s16_t.cuts
def s16_K16:=t16 (s16_t.kws.map mK)
def s16_P:=[[0]]
def s16_d_5:=[q3]
set_option maxHeartbeats 0 in
theorem s16_L:Lw true s16_R s16_T 6:=by
  have z:∀ s∈s16_Z,SP true s16_R s16_T s:=zS 2 s16_B s11_B s11_L (zN)
  have tp:TP true s16_R s16_T s16_t:=mTP2 z
  have c:=mDC2 s16_B tp 1 2047 5 11 2048 17600780175361 0x7fffffffffffff s16_PM s16_QM s16_C16 s16_K16
  have l5:=lSF2 s16_d_5 0 [] (dH s16_P 2 5 [61376]) c (LN0 true s16_T 4)
  exact lSr2 s16_B l5

def s17_T:=0xae00ae00ae00ae0
def s17_R:=[0,1,2,3]
def s17_E:=[(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s17_B:bOK s17_T s17_R s17_E=true:=by decide +kernel
def s17_Z:=[(52428,4,[0,2,3],false),(13107,4,[0,2,3],false),(43605,4,[1,0,2],false)]
def s17_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(1,[(0,0,1)]),(0,[(1,0,1)]),(2,[]),(0,[(2,0,1)]),(1,[(2,0,1)]),(0,[(0,0,2)]),(1,[(0,0,2)])]
def s17_t:Tb:=(s17_C.map (mC true s17_Z),[],[[]],[5,6,7,9,11],[0,1,2,3,4,8,10,12,13,14,15])
def s17_PM:=[32,64,128,512,2048]
def s17_QM:=[1,2,4,8,16,256,1024,4096,8192,16384,32768]
def s17_C16:=t16 s17_t.cuts
def s17_K16:=t16 (s17_t.kws.map mK)
def s17_P:=[[0,1,4,12,9,10,11,2,3,5,6,7,8,13,14,15],[16,17,18]]
def s17_d_3:=[y21::qb,y1n::q0t,y3g::q0t,[y9,y0w,y1,y3]]
def s17_x_3:=t16 s17_d_3
def s17_d_4:=[ym::q3,qH,ya::q3,yZ::q3,yQ::q3,q0b,q02,qJ,y9::q3,y0w::q3]
def s17_x_4:=t16 s17_d_4
def s17_d_5:=[q3]
set_option maxHeartbeats 0 in
theorem s17_L:Lw true s17_R s17_T 6:=by
  have z:∀ s∈s17_Z,SP true s17_R s17_T s:=zS 2 s17_B s12_B s12_L (zS 0 s17_B s13_B s13_L (zE 0 3 s17_B s12_B s12_L (zN)))
  have tp:TP true s17_R s17_T s17_t:=mTP2 z
  have c:=mDC2 s17_B tp 9 2047 5 11 2048 17600780175361 0x7fffffffffffff s17_PM s17_QM s17_C16 s17_K16
  have l3:=lSF2 s17_d_3 0 [] (dH s17_P 0 0 []) c (LN0 true s17_T 2)
  have n3:4=s17_d_3.length:=rfl
  have l4:=lSF2 s17_d_4 4 s17_x_3 (dH s17_P 34 36 [0x1781024019a1001b0b10125012610103013]) c l3 n3
  have n4:10=s17_d_4.length:=rfl
  have l5:=lSF2 s17_d_5 10 s17_x_4 (dH s17_P 21 29 [0xe214563b2b322010e510b4b5b6b7]) c l4 n4
  exact lSr2 s17_B l5

def s18_T:=0x2aee00002aee00
def s18_R:=[0,1,2,3,4]
def s18_E:=[(0,8,9),(1,8,10),(2,19,23),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s18_B:bOK s18_T s18_R s18_E=true:=by decide +kernel
def s18_Z:=[(2863289685,6,[1,2,3,0],false),(2290649224,4,[3,2,4],false),(4042322160,6,[0,3,1,4],false),(50529027,4,[0,3,4],false),(252645135,6,[0,1,3,4],false)]
def s18_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(2,3,2),(2,2,3)]),(0,[]),(1,[]),(2,[(0,0,1),(3,4,2)]),(3,[]),(0,[(2,3,2)]),(3,[(0,0,1)]),(3,[(2,0,1)]),(3,[(0,0,2)]),(2,[(0,1,3),(1,0,4)]),(4,[(0,2,3),(1,0,4)]),(4,[(0,2,3),(2,0,4)]),(2,[(0,1,3),(2,0,4)]),(2,[(0,1,3),(1,2,4)]),(4,[(0,2,3),(1,1,4)]),(2,[(0,1,3),(2,2,4)]),(2,[(2,1,3),(3,1,3)]),(0,[(0,2,3)]),(4,[(1,2,3),(0,0,4)]),(2,[(1,1,3),(0,0,4)]),(0,[(2,2,3)]),(4,[(1,2,3),(3,0,4)]),(2,[(1,1,3),(3,0,4)]),(2,[(1,1,3),(0,2,4)]),(4,[(1,2,3),(3,1,4)]),(2,[(1,1,3),(3,2,4)]),(4,[(2,2,3),(3,2,3)]),(2,[(0,0,1)]),(4,[(0,0,2)]),(4,[(2,0,2)]),(2,[(2,0,1)]),(4,[(0,0,3)]),(2,[(0,0,3)]),(4,[(0,2,3)]),(2,[(0,1,3)]),(4,[(2,2,3)]),(4,[(3,2,3)]),(4,[(1,2,3)]),(2,[(1,1,3)]),(2,[(2,1,3)]),(2,[(3,1,3)]),(4,[]),(2,[])]
def s18_t:Tb:=(s18_C.map (mC true s18_Z),[],[[]],[9,10,11,13,14,15,17,19,21],[0,1,2,3,4,5,6,7,8,12,16,18,20,22,23,24,25,26,27,28,29,30,31])
def s18_PM:=[512,1024,2048,8192,16384,32768,131072,524288,2097152]
def s18_QM:=[1,2,4,8,16,32,64,128,256,4096,65536,262144,1048576,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s18_C16:=t16 s18_t.cuts
def s18_K16:=t16 (s18_t.kws.map mK)
def s18_P:=[[2,4,1,3,27,16,45,43,33,35,36,37,11,12,49,26],[44,47,48,50,34,38,39,40,5,46,52,53,56,64,65,72],[73,41,42,54,55,20,57,59,28,29,30,31,32,0,17,58],[66,67,74,75,76,6,7,8,9,10,13,14,15,18,19,21],[22,23,24,25,51,60,61,62,63,68,69,70,71,77]]
def s18_d_4:=[yp::y24::qb,yp::yQ::yw::q0s,yp::y0p::qb,[y1q,y0,y5,y25,y2],[y0q,y0,y5,y26,y2],y0q::y1q::qd,[yp,y0q,y3,y0,y2],y0q::qM,yp::yG::qb,y0W::q3,y0W::qm,y1r::y0X::qd,y27::y1r::qd,y28::y0X::qd,yp::y0W::qb,yG::y0W::qb,yp::y29::qb]
def s18_x_4:=t16 s18_d_4
def s18_d_5:=[yd::yQ::qP,y3h::yQ::y1::qd,y3i::q2,y24::q2,yQ::yw::qP,yQ::y1::qM,yp::yQ::qm,y0p::q2,[y1,y3,y0,y5,y09,y2],yd::y1::qM,yp::yd::qm,[y1,y3,y0,y5,y1s,y2],y3j::q2,[yw,y1,y3,y0,y03,y5],yp::yw::q3,[y3,y0,y03,y5,y25,y2],y0q::q2,[y0q,y3,y0,y03,y5,y2],y0q::qP,[y1,y0,y03,y5,y26,y2],[y1q,y1,y0,y03,y5,y2],[yp,y1,y3,y0,y03,y2],[yG,y1,y3,y0,y03,y5],[y1,y3,y0,y03,y5,y6],[y1,y3,y0,y03,y2,y6],y1r::qh,y28::qh,[y1,y0X,y0,y5,y2,y6],[y27,y1,y0,y5,y2,y6],yp::q0u,yG::y1::qM,yp::yG::q3,yp::yG::qm,yp::yG::qb,y29::q2]
def s18_x_5:=t16 s18_d_5
def s18_d_6:=[yQ::q2,yd::q2,yw::q2,[y1,y3,y0,y03,y5,y2],y1::qh,yp::q2,yG::q2]
def s18_x_6:=t16 s18_d_6
def s18_d_7:=[q2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_L:Lw true s18_R s18_T 8:=by
  have z:∀ s∈s18_Z,SP true s18_R s18_T s:=zE 0 4 s18_B s16_B s16_L (zS 3 s18_B s1_B s1_L (zS 4 s18_B s14_B s14_L (zS 0 s18_B s13_B s13_L (zS 0 s18_B s17_B s17_L (zN)))))
  have tp:TP true s18_R s18_T s18_t:=mTP2 z
  have c:=mDC2 s18_B tp 43 8388607 9 23 8388608 (oL [70368752566273,0x80000100000200,2199023517696,16]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,134217727]) s18_PM s18_QM s18_C16 s18_K16
  have l4:=lSF2 s18_d_4 0 [] (dH s18_P 1 2 [210]) c (LN0 true s18_T 3)
  have n4:17=s18_d_4.length:=rfl
  have l5:=lSF2 s18_d_5 17 s18_x_4 (dH s18_P 140 89 [0x20031bd0131132720b50da27b5136bd013122db6d2210132312dc6b50bedddebd13b1b22b6b7b2b1b3b1b2b1b2b2b1b1b2b8b30b6dff0010beb7f0112b3525d3,0xbfb8c00c8c9f02f03ca2c10f04f05c8c101f061c90f07f082ca525bf5b4c0b45cbd45b46ccb45b45b450131cc]) c l4 n4
  have n5:35=s18_d_5.length:=rfl
  have l6:=lSF2 s18_d_6 35 s18_x_5 (dH s18_P 250 119 [0x70e3b50114343cd1100622be0e170b60e24cdcd4b7b370e2ce113cf34100b822f090e170e1bd0e1cfcececfbfc0220e1d0113d13416c8b8c9220e1b602e10e1d,0x1d0d0d1c1cb8b962d42ccf0af0b2c1d38b910f0c01f0d1013b941813b988b9c29c3ad5d6c2c3b0bab7bf2f0e2020f0f0b0ba1f101010f110bab0b0ba1b01313b,0xa4d5d6c4c5ac59c4200210011bb343911c28c4b09bbb3c0cbca9bbbb99bbc2c4d7d8d9b822f121001a113bc341c5b0c38abcabcbcaabcc3c5d7d8d9]) c l5 n5
  have n6:7=s18_d_6.length:=rfl
  have l7:=lSF2 s18_d_7 7 s18_x_6 (dH s18_P 46 60 [0xe11c604c7070b5060221c601c701010101014c71c641c6414c7beb6b7b3]) c l6 n6
  exact lSr2 s18_B l7

def s19_T:=0xa33aa000a33aa
def s19_R:=[0,1,2,3,4]
def s19_E:=[(0,0,1),(1,8,10),(2,17,21),(3,0,8),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s19_B:bOK s19_T s19_R s19_E=true:=by decide +kernel
def s19_Z:=[(2576980377,6,[0,2,3,4],false)]
def s19_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s19_t:Tb:=(s19_C.map (mC true s19_Z),[],[[]],[1,3,5,7,8,9,12,13,17,19],[0,2,4,6,10,11,14,15,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
def s19_PM:=[2,8,32,128,256,512,4096,8192,131072,524288]
def s19_QM:=[1,4,16,64,1024,2048,16384,32768,65536,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s19_C16:=t16 s19_t.cuts
def s19_K16:=t16 (s19_t.kws.map mK)
def s19_P:=[[0]]
def s19_d_5:=[q2]
set_option maxHeartbeats 0 in
theorem s19_L:Lw true s19_R s19_T 6:=by
  have z:∀ s∈s19_Z,SP true s19_R s19_T s:=zE 0 1 s19_B s9_B s9_L (zN)
  have tp:TP true s19_R s19_T s19_t:=mTP2 z
  have c:=mDC2 s19_B tp 1 4194303 10 22 4194304 (oL [17592190238721,0x4000010000040,72057611217801216,262144]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) s19_PM s19_QM s19_C16 s19_K16
  have l5:=lSF2 s19_d_5 0 [] (dH s19_P 2 3 [233]) c (LN0 true s19_T 4)
  exact lSr2 s19_B l5

def s20_T:=0x3ec03ec03ec03ec
def s20_R:=[0,1,2,3]
def s20_E:=[(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s20_B:bOK s20_T s20_R s20_E=true:=by decide +kernel
def s20_Z:=[(21845,4,[1,2,3],false),(43690,4,[1,2,3],false),(13107,4,[0,3,2],false)]
def s20_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,1,2),(1,0,3)]),(1,[]),(0,[]),(0,[(0,1,2)]),(2,[]),(0,[(3,1,2)])]
def s20_t:Tb:=(s20_C.map (mC true s20_Z),[],[[]],[2,3,5,6,7,8,9],[0,1,4,10,11,12,13,14,15])
def s20_PM:=[4,8,32,64,128,256,512]
def s20_QM:=[1,2,16,1024,2048,4096,8192,16384,32768]
def s20_C16:=t16 s20_t.cuts
def s20_K16:=t16 (s20_t.kws.map mK)
def s20_P:=[[1,4,2,6,0,3,5,7,8,9]]
def s20_d_3:=[[y1,y0,y3k,y5]]
def s20_x_3:=t16 s20_d_3
def s20_d_4:=[q02,qJ,y9::q3,y0w::q3]
def s20_x_4:=t16 s20_d_4
def s20_d_5:=[q3]
set_option maxHeartbeats 0 in
theorem s20_L:Lw true s20_R s20_T 6:=by
  have z:∀ s∈s20_Z,SP true s20_R s20_T s:=zS 0 s20_B s1_B s1_L (zS 1 s20_B s6_B s6_L (zS 0 s20_B s12_B s12_L (zN)))
  have tp:TP true s20_R s20_T s20_t:=mTP2 z
  have c:=mDC2 s20_B tp 6 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) s20_PM s20_QM s20_C16 s20_K16
  have l3:=lSF2 s20_d_3 0 [] (dH s20_P 1 1 [4]) c (LN0 true s20_T 2)
  have n3:1=s20_d_3.length:=rfl
  have l4:=lSF2 s20_d_4 1 s20_x_3 (dH s20_P 12 12 [2555807662118]) c l3 n3
  have n4:4=s20_d_4.length:=rfl
  have l5:=lSF2 s20_d_5 4 s20_x_4 (dH s20_P 16 19 [0xe120020e5201e73789]) c l4 n4
  exact lSr2 s20_B l5

def s21_T:=0xe8e8e8e8e8e8e8e8
def s21_R:=[0,1,2]
def s21_E:=[(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s21_B:bOK s21_T s21_R s21_E=true:=by decide +kernel
def s21_Z:List SD:=[]
def s21_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s21_t:Tb:=(s21_C.map (mC true s21_Z),[],[[]],[3,5,6,7],[0,1,2,4])
def s21_PM:=[8,32,64,128]
def s21_QM:=[1,2,4,16]
def s21_C16:=t16 s21_t.cuts
def s21_K16:=t16 (s21_t.kws.map mK)
def s21_P:List (List Nat):=[]
def s21_d_3:=[qb]
set_option maxHeartbeats 0 in
theorem s21_L:Lw true s21_R s21_T 4:=by
  have z:∀ s∈s21_Z,SP true s21_R s21_T s:=zN
  have tp:TP true s21_R s21_T s21_t:=mTP2 z
  have c:=mDC2 s21_B tp 0 15 4 4 16 4369 65535 s21_PM s21_QM s21_C16 s21_K16
  have l3:=lSF2 s21_d_3 0 [] (dH s21_P 0 0 []) c (LN0 true s21_T 2)
  exact lSr2 s21_B l3

def s22_T:=0xae80ae80ae80ae8
def s22_R:=[0,1,2,3]
def s22_E:=[(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s22_B:bOK s22_T s22_R s22_E=true:=by decide +kernel
def s22_Z:=[(43690,4,[1,2,3],false),(255,4,[0,1,2],false),(13107,4,[0,2,3],false),(52428,3,[0,2,3],false),(43605,4,[1,0,2],false)]
def s22_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(2,[(2,0,1)]),(0,[(1,1,0)]),(2,[(2,0,2)]),(0,[(2,0,2)]),(2,[(0,0,2)]),(0,[(1,0,2)]),(4,[]),(2,[(0,0,1)])]
def s22_t:Tb:=(s22_C.map (mC true s22_Z),[],[[]],[3,5,6,7,9,11],[0,1,2,4,8,10,12,13,14,15])
def s22_PM:=[8,32,64,128,512,2048]
def s22_QM:=[1,2,4,16,256,1024,4096,8192,16384,32768]
def s22_C16:=t16 s22_t.cuts
def s22_K16:=t16 (s22_t.kws.map mK)
def s22_P:=[[1,2,3,0,16,13,21,10,12,19,20,22,15,18,6,24],[9,48,4,14,17,7,23,25,26,8,11,27,28,29,30,33],[34,40,44,5,31,32,35,36,37,38,39,41,42,43,45,46],[47,49]]
def s22_d_2:=[[y9,y2a,y1],[y9,y1t,yM]]
def s22_x_2:=t16 s22_d_2
def s22_d_3:=[y3l::qb,ya::y0y::qC,y3m::y1::qC,y2a::y1::qC,[y9,ym,y1,yM],y3n::y1::qC,[y1,y0,y2b,yM],[yd,y0i,ya,y0],[yd,y9,ya,y3],[y9,ya,y1,yM],[y9,y0I,y1,y3],y1t::q0t,[y9,y1,y1u,yM],[y9,y0I,y1,yM],y1t::qZ]
def s22_x_3:=t16 s22_d_3
def s22_d_4:=[[y1,y3,y0,y1l,y5],y1::y3::y1o::qC,[y1,y3,y0,y5,y3o],ya::ye::q0t,ya::ym::q0t,ym::y1::y0y::qC,y1::y0y::qC,y1p::ym::y1::qC,[y1,y3,y0,y5,y3p],ym::y1::qZ,y0i::ym::y1::qC,[ym,y1,y3,y5,yu],[y9,ym,y1,y3,y5],[y1,y3,y0,y5,y2b],yd::ya::q0t,ya::y1::qZ,y0i::ya::y1::qC,[ya,y1,y3,y5,yu],[y9,ya,y1,y3,y5],[y1,y3,y0,y1v,y5],y1::y3::y3q::qC,[yd,y0i,y1,y0],yd::y9::qb,y0V::q3,y1Y::q3,yW::q3,[y1,y3,y0,y5,y3r],y2c::q3,[y9,y1,y3,y0,yM],y1::y3::y1u::qC,y0I::q3,y2c::y1::qZ,[y9,y1,y0,yM],y1::y1u::qZ,y0I::y1::qZ,y3s::q3,[y9,y1,y3,y0,yu],y3t::q3]
def s22_x_4:=t16 s22_d_4
def s22_d_5:=[ye::q3,ym::q3,ya::q3,yd::q3,[y1,y3,y0,yt,y5],yF::q3,y1::y3::qZ,y1::qZ,y0i::y1::qC,qJ,y9::q3]
def s22_x_5:=t16 s22_d_5
def s22_d_6:=[q3]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_L:Lw true s22_R s22_T 7:=by
  have z:∀ s∈s22_Z,SP true s22_R s22_T s:=zS 1 s22_B s2_B s2_L (zS 0 s22_B s21_B s21_L (zS 0 s22_B s13_B s13_L (zS 2 s22_B s0_B s0_L (zE 0 3 s22_B s12_B s12_L (zN)))))
  have tp:TP true s22_R s22_T s22_t:=mTP2 z
  have c:=mDC2 s22_B tp 12 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s22_PM s22_QM s22_C16 s22_K16
  have l2:=lSF2 s22_d_2 0 [] (dH s22_P 0 0 []) c (LN0 true s22_T 1)
  have n2:2=s22_d_2.length:=rfl
  have l3:=lSF2 s22_d_3 2 s22_x_2 (dH s22_P 4 4 [34901]) c l2 n2
  have n3:15=s22_d_3.length:=rfl
  have l4:=lSF2 s22_d_4 15 s22_x_3 (dH s22_P 94 117 [0x3081201b73551c852e0b82212b14b91334b209ab206903a61230b3200b3b3ba93a2022002be11b03bb0201b02be001146b4bcb5bd01b4210bc213]) c l3 n3
  have n4:38=s22_d_4.length:=rfl
  have l5:=lSF2 s22_d_5 38 s22_x_4 (dH s22_P 231 49 [0x13e028250b82013e1b11221431b92b22911330a703343bfbf6b0bbb4431221330bc703b143e1bdb7b7c0c1c2c30312217c97ca3e0bd03e000b30c40c521cb323,0x1e021221e002cc0233cd21e00ce20121211211221cf3231212001010e1c6d022d1016b5c0b50e1d222b50e1c70d322d4001e6010b0bac1ba0e1c40e2bbc2d537,0x300121200b60e1b6733d6122100b60b4c30c5c60c70e0b600]) c l4 n4
  have n5:11=s22_d_5.length:=rfl
  have l6:=lSF2 s22_d_6 11 s22_x_5 (dH s22_P 26 31 [0x138353b8303b13141b90b291a006b00]) c l5 n5
  exact lSr2 s22_B l6

def s23_T:=0x2eeae0002eeae0
def s23_R:=[0,1,2,3,4]
def s23_E:=[(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s23_B:bOK s23_T s23_R s23_E=true:=by decide +kernel
def s23_Z:=[(252645135,6,[0,1,4,3],false),(572662306,4,[2,3,4],false),(11141290,4,[2,4,1],false),(202116108,4,[0,4,3],false),(16711680,3,[0,1,2],false),(65535,4,[0,2,1,3],false),(5570645,4,[1,2,4],false),(2290649224,4,[2,3,4],false),(50529027,4,[0,3,4],false),(16711935,6,[0,1,2,4],false),(15728880,3,[0,1,4],false),(1145324612,4,[2,3,4],false),(3435973836,6,[0,2,3,4],false),(2863311530,6,[2,1,3,4],false),(3425946675,7,[0,2,1,4],false)]
def s23_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,0,2),(3,3,4)]),(1,[(2,0,2),(1,1,3)]),(2,[]),(1,[(1,0,1)]),(3,[]),(4,[]),(5,[]),(0,[(3,3,2),(2,3,2)]),(1,[]),(0,[(3,0,1)]),(2,[(0,0,2)]),(6,[]),(3,[(1,0,1)]),(0,[(1,0,2)]),(1,[(2,0,2)]),(0,[(3,0,2)]),(0,[(2,0,3)]),(7,[]),(0,[(0,0,2)]),(1,[(1,2,0)]),(0,[(2,0,2),(3,4,1)]),(8,[]),(3,[(2,0,1)]),(9,[(2,1,2)]),(10,[]),(9,[(3,1,3)]),(0,[(3,3,2)]),(9,[(0,2,3)]),(0,[(1,3,2)]),(0,[(2,3,2)]),(11,[]),(12,[]),(13,[]),(0,[(2,0,2)]),(14,[]),(9,[(0,1,3)]),(9,[]),(0,[]),(13,[(1,0,3)]),(13,[(3,0,3)]),(12,[(1,2,3)]),(12,[(3,2,3)])]
def s23_t:Tb:=(s23_C.map (mC true s23_Z),[],[[]],[5,6,7,9,11,13,14,15,17,18,19,21],[0,1,2,3,4,8,10,12,16,20,22,23,24,25,26,27,28,29,30,31])
def s23_PM:=[32,64,128,512,2048,8192,16384,32768,131072,262144,524288,2097152]
def s23_QM:=[1,2,4,8,16,256,1024,4096,65536,1048576,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s23_C16:=t16 s23_t.cuts
def s23_K16:=t16 (s23_t.kws.map mK)
def s23_P:=[[2,4,5,3,8,11,6,24,0,21,36,17,31,37,19,32],[43,45,42,48,26,28,46,47,50,53,54,56,9,16,44,49],[51,52,55,72,80,1,13,23,27,30,34,64,67,38,39,40],[10,15,18,57,59,60,61,76,7,12,14,20,22,25,29,33],[58,35,62,63,65,66,68,69,70,71,73,74,75,77,78,79],[81,41]]
def s23_d_4:=[[yd,y1,y3,y0z,yk],[y0A,yG,yB,y1,y3]]
def s23_x_4:=t16 s23_d_4
def s23_d_5:=[y3u::qm,[yd,y1,y3,yu,y2,yk],[yd,y1,y3,y0,y0z,y2],y2d::yd::qm,yd::y0B::qm,[yd,y1,y3,y0,y2e,y2],[yG,yB,y1,y3,yu,y2],y0A::yB::y1::q0n,[y1,y0Y,y5,yu,y2],[y1,y3,y5,y0z,yk],[yG,y1,y3,y0,y0z,yu],[y0A,yG,y1,y3,y0,yu],y0A::yG::qb,y0C::y1::y0Y::qd,yG::y1w::qm]
def s23_x_5:=t16 s23_d_5
def s23_d_6:=[y1::y1Z::qd,[y1,y3,y0,y5,y2,y0Z],[y1,y3,y0,y2f,y5,y2],yd::q0p,yd::ql,yd::yD::q2,yd::yG::qm,[y1,y3,y0,y3v,y5,y2],yw::ql,y1::y3w::qd,[y1,y3,y0,y3x,y5,y2],yj::yD::q2,[yB,y1,y3,y5,yu,y2],yB::q0v,yB::y1::qh,yG::yB::q2,yr::qP,y1::yo::qh,[y1,y3,y5,yu,y2,yk],yG::q0p,[y1,y3,y0,y5,y0z,yu,y2],[y1,y3,y0,y5,y0z,y2],[y1,y3,y0,y5,y2,y3y],y0A::qK,y0A::q2,y2d::q2,y0C::ql,y1::y0Y::q0f,y1::y0Y::qd,y0J::y1::q0f,yD::q0v,y0B::q2,yD::y1x::q2,q0D,yD::y1::qh,y1::y0X::qh,y1w::y1::qh,y1w::q2,yG::y1::qM,[y1,y3,y0,y2e,y5,y2]]
def s23_x_6:=t16 s23_d_6
def s23_d_7:=[yi::q2,ya::q2,yd::q2,yw::q2,yj::q2,yB::q2,y1::yo::qP,yy::q2,qK,ql,yD::q2,y1::qh,yG::q2]
def s23_x_7:=t16 s23_d_7
def s23_d_8:=[q2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_L:Lw true s23_R s23_T 9:=by
  have z:∀ s∈s23_Z,SP true s23_R s23_T s:=zS 0 s23_B s17_B s17_L (zS 1 s23_B s2_B s2_L (zS 1 s23_B s5_B s5_L (zS 2 s23_B s12_B s12_L (zS 16 s23_B s0_B s0_L (zS 0 s23_B s4_B s4_L (zS 0 s23_B s13_B s13_L (zS 3 s23_B s6_B s6_L (zS 0 s23_B s13_B s13_L (zS 0 s23_B s15_B s15_L (zS 4 s23_B s0_B s0_L (zS 2 s23_B s1_B s1_L (zS 2 s23_B s20_B s20_L (zS 1 s23_B s7_B s7_L (zE 1 3 s23_B s22_B s22_L (zN)))))))))))))))
  have tp:TP true s23_R s23_T s23_t:=mTP2 z
  have c:=mDC2 s23_B tp 42 1048575 12 20 1048576 (oL [1099512676353,1099512676353,1099512676353,1099512676353]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s23_PM s23_QM s23_C16 s23_K16
  have l4:=lSF2 s23_d_4 0 [] (dH s23_P 0 0 []) c (LN0 true s23_T 3)
  have n4:2=s23_d_4.length:=rfl
  have l5:=lSF2 s23_d_5 2 s23_x_4 (dH s23_P 30 44 [0x8ca03b70e0b78831cab5cab53e3112e0b72262e1ddb5]) c l4 n4
  have n5:15=s23_d_5.length:=rfl
  have l6:=lSF2 s23_d_6 15 s23_x_5 (dH s23_P 735 80 [0x3313431343434343433431343434341c11c11c11c1d55d55de5521080cbdf31312cb80800202022b72280106531318080d660560660e01800880e150e050e153,0xe100b5c2c3b650204b0b50bb6050050b60e020e150020e1233bcb60e025e0028d7b3313166556605500180d64b03343434343234343233434343232342552f00,0x2292e1f015e1068313122552205508001cb192003303300330013e71e0ccb87c41e0b361e061e1b3e01e07711313171311371b83343344343434363433434343,0x434365e16996655605f0262b50011b3b332bd321122020272c522020021155118228822110e155b9b80022c62be2bf01708c6276cdc360503131806082072c52,0x60108cd6e052502020ba73241312172e4101062be27200531138008021182022f03c4272e1bf600531132267667b622022c7ce99c7323b3b31e022121292e211,0x33434313432343432334313432323119bd19212192e11e024ce22b021e1212e2116b3221e1022115002311382682201802bbb9772e006650503131778287226e,0x11008cd123822c050053113220768100877227c00e2522c00050202bcb973241312162e282200180]) c l5 n5
  have n6:40=s23_d_6.length:=rfl
  have l7:=lSF2 s23_d_7 40 s23_x_6 (dH s23_P 908 79 [0x3110e0314b0341100453400344b0344b000131001040e240403131013031310510191905051e044151b111454b70e25e1005e0b55e0c3401e00110e110e15050,0x141141014041410510171705050e140e010e010e050e350e050ef30504b04c20e1404b04b000b60e0c2bbc2bc0e2b85e064516144615c465510055650e240405,0x50e4b455004b04b0054064b044605506bdd7605065e024551b121454c5215c625510025250e240ce4505050e05050550e1b44b04b0054044224b00550f0422b,0xe02023430303131e230113410341134113e11131434343434331e331313131e0bf1e2c71e0ccc0ccd834304b4344f05303343341343434364344334431493411,0x304cf34401e03413193131e0b1341e091919166d9f0663430303434431493411302cf34201e03e113432343443243313131b1341341e1b1191212192e1501010,0x50e0a00b605500550050501b211bf1011901941194119191010110e217da1b271e00aa0adbf07f087d0f09f0a7d1911917712d2bb2bd22d2f0b52025d201b21,0x1c712191912194f0cf0d112411f0eb117da1b2211b2117c87b2c82e202d0202f0f1e065d3060f105641e1947c8b2607f116d1701e0911917717d3bc76d3be61e,0x1919161911717117c811b26dc7650505050e2502055002500bad4c0ba0aa0d922d4f1242124d410aba0ba22dcba12d021f13f1400a002c92ac90e0650e125642,0x16124612f156d1212c9a0e0505050500a00b806020b9f16d8b90aa062260adbb90a6226002c900a]) c l6 n6
  have n7:13=s23_d_7.length:=rfl
  have l8:=lSF2 s23_d_8 13 s23_x_7 (dH s23_P 40 74 [0xb7b1b1b4b2b4b5b4ab4c3b4b6b4bbb4b2b1bcb1ab1cfb1b8b1c4b1abdb2ab2c5b2c6abeabf]) c l7 n7
  exact lSr2 s23_B l8

def s24_T:=0xa8eca800a8eca8
def s24_R:=[0,1,2,3,4]
def s24_E:=[(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s24_B:bOK s24_T s24_R s24_E=true:=by decide +kernel
def s24_Z:=[(2863289685,6,[1,2,0,3],false)]
def s24_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s24_t:Tb:=(s24_C.map (mC true s24_Z),[],[[]],[3,5,7,10,11,13,14,15,19,21,23],[0,1,2,4,6,8,9,12,16,17,18,20,22,24,25,26,27,28,29,30,31])
def s24_PM:=[8,32,128,1024,2048,8192,16384,32768,524288,2097152,8388608]
def s24_QM:=[1,2,4,16,64,256,512,4096,65536,131072,262144,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s24_C16:=t16 s24_t.cuts
def s24_K16:=t16 (s24_t.kws.map mK)
def s24_P:=[[0]]
def s24_d_5:=[q2]
set_option maxHeartbeats 0 in
theorem s24_L:Lw true s24_R s24_T 6:=by
  have z:∀ s∈s24_Z,SP true s24_R s24_T s:=zE 0 4 s24_B s17_B s17_L (zN)
  have tp:TP true s24_R s24_T s24_t:=mTP2 z
  have c:=mDC2 s24_B tp 1 2097151 11 21 2097152 (oL [4398048608257,35184388866056,281475110928448,1073742336]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffffff]) s24_PM s24_QM s24_C16 s24_K16
  have l5:=lSF2 s24_d_5 0 [] (dH s24_P 2 3 [227]) c (LN0 true s24_T 4)
  exact lSr2 s24_B l5

def s25_T:=0xac80ac80ac80ac8
def s25_R:=[0,1,2,3]
def s25_E:=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s25_B:bOK s25_T s25_R s25_E=true:=by decide +kernel
def s25_Z:=[(43690,3,[1,3,2],false),(52428,3,[0,2,3],false)]
def s25_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s25_t:Tb:=(s25_C.map (mC true s25_Z),[],[[]],[3,6,7,9,11],[0,1,2,4,5,8,10,12,13,14,15])
def s25_PM:=[8,64,128,512,2048]
def s25_QM:=[1,2,4,16,32,256,1024,4096,8192,16384,32768]
def s25_C16:=t16 s25_t.cuts
def s25_K16:=t16 (s25_t.kws.map mK)
def s25_P:=[[0,2,1,3]]
def s25_d_3:=[ya::q0t,y0i::y1::qC]
def s25_x_3:=t16 s25_d_3
def s25_d_4:=[q3]
set_option maxHeartbeats 0 in
theorem s25_L:Lw true s25_R s25_T 5:=by
  have z:∀ s∈s25_Z,SP true s25_R s25_T s:=zS 1 s25_B s0_B s0_L (zS 2 s25_B s0_B s0_L (zN))
  have tp:TP true s25_R s25_T s25_t:=mTP2 z
  have c:=mDC2 s25_B tp 2 2047 5 11 2048 17600780175361 0x7fffffffffffff s25_PM s25_QM s25_C16 s25_K16
  have l3:=lSF2 s25_d_3 0 [] (dH s25_P 0 0 []) c (LN0 true s25_T 2)
  have n3:2=s25_d_3.length:=rfl
  have l4:=lSF2 s25_d_4 2 s25_x_3 (dH s25_P 4 4 [291]) c l3 n3
  exact lSr2 s25_B l4

def s26_T:=0xea8a8000ea8a8
def s26_R:=[0,1,2,3,4]
def s26_E:=[(0,2,3),(1,1,3),(2,1,5),(3,17,25),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s26_B:bOK s26_T s26_R s26_E=true:=by decide +kernel
def s26_Z:=[(16711935,7,[0,1,4,2],false)]
def s26_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s26_t:Tb:=(s26_C.map (mC true s26_Z),[],[[]],[3,5,7,11,13,15,17,18,19],[0,1,2,4,6,8,9,10,12,14,16,20,21,22,23,24,25,26,27,28,29,30,31])
def s26_PM:=[8,32,128,2048,8192,32768,131072,262144,524288]
def s26_QM:=[1,2,4,16,64,256,512,1024,4096,16384,65536,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s26_C16:=t16 s26_t.cuts
def s26_K16:=t16 (s26_t.kws.map mK)
def s26_P:=[[0]]
def s26_d_7:=[q2]
set_option maxHeartbeats 0 in
theorem s26_L:Lw true s26_R s26_T 8:=by
  have z:∀ s∈s26_Z,SP true s26_R s26_T s:=zS 0 s26_B s22_B s22_L (zN)
  have tp:TP true s26_R s26_T s26_t:=mTP2 z
  have c:=mDC2 s26_B tp 1 8388607 9 23 8388608 (oL [70368752566273,0x80000100000200,2199023517696,16]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,134217727]) s26_PM s26_QM s26_C16 s26_K16
  have l7:=lSF2 s26_d_7 0 [] (dH s26_P 2 5 [61377]) c (LN0 true s26_T 6)
  exact lSr2 s26_B l7

def s27_T:=0x3a803a803a803a8
def s27_R:=[0,1,2,3]
def s27_E:=[(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s27_B:bOK s27_T s27_R s27_E=true:=by decide +kernel
def s27_Z:=[(43690,4,[1,2,3],false)]
def s27_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s27_t:Tb:=(s27_C.map (mC true s27_Z),[],[[]],[3,5,7,8,9],[0,1,2,4,6,10,11,12,13,14,15])
def s27_PM:=[8,32,128,256,512]
def s27_QM:=[1,2,4,16,64,1024,2048,4096,8192,16384,32768]
def s27_C16:=t16 s27_t.cuts
def s27_K16:=t16 (s27_t.kws.map mK)
def s27_P:=[[0]]
def s27_d_4:=[q3]
set_option maxHeartbeats 0 in
theorem s27_L:Lw true s27_R s27_T 5:=by
  have z:∀ s∈s27_Z,SP true s27_R s27_T s:=zS 1 s27_B s6_B s6_L (zN)
  have tp:TP true s27_R s27_T s27_t:=mTP2 z
  have c:=mDC2 s27_B tp 1 2047 5 11 2048 17600780175361 0x7fffffffffffff s27_PM s27_QM s27_C16 s27_K16
  have l4:=lSF2 s27_d_4 0 [] (dH s27_P 2 3 [228]) c (LN0 true s27_T 3)
  exact lSr2 s27_B l4

def s28_T:=0x242024202420242
def s28_R:=[0,1,2,3]
def s28_E:=[(0,0,1),(1,1,3),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s28_B:bOK s28_T s28_R s28_E=true:=by decide +kernel
def s28_Z:=[(255,5,[1,2,0],false)]
def s28_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s28_t:Tb:=(s28_C.map (mC true s28_Z),[],[[]],[1,6,9],[0,2,3,4,5,7,8,10,11,12,13,14,15])
def s28_PM:=[2,64,512]
def s28_QM:=[1,4,8,16,32,128,256,1024,2048,4096,8192,16384,32768]
def s28_C16:=t16 s28_t.cuts
def s28_K16:=t16 (s28_t.kws.map mK)
def s28_P:=[[0]]
def s28_d_5:=[q3]
set_option maxHeartbeats 0 in
theorem s28_L:Lw true s28_R s28_T 6:=by
  have z:∀ s∈s28_Z,SP true s28_R s28_T s:=zS 0 s28_B s11_B s11_L (zN)
  have tp:TP true s28_R s28_T s28_t:=mTP2 z
  have c:=mDC2 s28_B tp 1 8191 3 13 8192 67117057 549755813887 s28_PM s28_QM s28_C16 s28_K16
  have l5:=lSF2 s28_d_5 0 [] (dH s28_P 2 5 [61376]) c (LN0 true s28_T 4)
  exact lSr2 s28_B l5

def s29_T:=0xa30a8000a30a8
def s29_R:=[0,1,2,3,4]
def s29_E:=[(0,2,3),(1,1,3),(2,1,5),(3,3,11),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s29_B:bOK s29_T s29_R s29_E=true:=by decide +kernel
def s29_Z:=[(4027576335,5,[0,1,4,2],false),(3342387,4,[0,2,4],false),(2863311530,6,[2,1,4,3],false),(11141290,4,[1,2,4],false),(65535,5,[0,2,3,1],false),(61680,3,[0,3,1],false),(858993459,6,[0,2,3,4],false),(2863289685,6,[0,2,3,1],false)]
def s29_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(2,0,3),(1,1,2)]),(1,[]),(0,[(1,1,2)]),(2,[(1,1,2)]),(3,[(1,0,2)]),(4,[(2,0,2)]),(0,[(2,0,3)]),(2,[(1,1,2),(2,0,2)]),(5,[]),(6,[(1,1,3)]),(4,[(2,1,3)]),(2,[(1,1,2),(3,3,4)]),(2,[(2,0,3),(1,4,1)]),(7,[(2,0,1)]),(3,[]),(4,[]),(0,[]),(2,[(1,0,2)]),(6,[(2,1,3)]),(2,[(2,0,2)]),(2,[]),(6,[])]
def s29_t:Tb:=(s29_C.map (mC true s29_Z),[],[[]],[3,5,7,12,13,17,19],[0,1,2,4,6,8,9,10,11,14,15,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
def s29_PM:=[8,32,128,4096,8192,131072,524288]
def s29_QM:=[1,2,4,16,64,256,512,1024,2048,16384,32768,65536,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s29_C16:=t16 s29_t.cuts
def s29_K16:=t16 (s29_t.kws.map mK)
def s29_P:=[[1,8,3,5,4,22,23,14,15,24,25,26,27,28,2,31],[7,20,6,29,33,35,36,37,16,21,0,30,32,38,39,13],[17,19,34,9,40,18,10,11,12]]
def s29_d_3:=[[yd,y0,y2,y2g],[yg,yd,y9,yc],[yd,yf,y0,yc],[y2h,yd,y0,y2],[yd,y2i,y0,y2],[yg,y1,y5,y2j],[y0K,y0,y5,yc]]
def s29_x_3:=t16 s29_d_3
def s29_d_4:=[[yd,y9,y0,y2,yc],[yg,yd,y0,y5,yc],[yd,y0,yc,y6],[yd,y0,y2,yc,y2k],[yd,y2l,y0,y2],[yd,y3,y0,y2,yI],[yd,y9,y3,y2,yk],[yg,yd,y9,y3,y2],[yd,y0B,y3,y0,y2],[yg,yd,y3,y0,y6],[yd,y3,yf,y0,y2],[y1,y0,y5,y2,y2g],[y1,y0,y5,y2j,y2],[yg,y9,y1,y5,yc],[yg,y1,y0r,y5,yc],[y1,yf,y0,y5,yc],[y2m,y1,y0,yc,y6],y2h::y1::qd,y1::y2i::qd]
def s29_x_4:=t16 s29_d_4
def s29_d_5:=[[yd,y0,y5,y2,yc],[yd,y9,y3,y0,y2],yd::y3::q0f,yg::yd::qP,yd::qM,y9::qL,[yg,y1,y0,y5,yc],[y1,y0r,y0,y5,y2,yc],y2n::qL,[y1,y0,y5,yc,y6],[y1,y0,y5,y2,yc,y2k],y2m::qL,y1::y2l::qd,[y1,y3,y0,y5,y2,yI],y9::q0v,yg::y9::y1::q0n,y0B::q2,yg::q0u,y1::y3::yf::qd]
def s29_x_5:=t16 s29_d_5
def s29_d_6:=[yd::qP,qL,qK,y9::q2,ql,yg::q2,y1::qh]
def s29_x_6:=t16 s29_d_6
def s29_d_7:=[q2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_L:Lw true s29_R s29_T 8:=by
  have z:∀ s∈s29_Z,SP true s29_R s29_T s:=zE 2 3 s29_B s27_B s27_L (zS 0 s29_B s13_B s13_L (zS 1 s29_B s3_B s3_L (zS 1 s29_B s2_B s2_L (zS 0 s29_B s25_B s25_L (zS 4 s29_B s0_B s0_L (zS 0 s29_B s14_B s14_L (zE 0 4 s29_B s28_B s28_L (zN))))))))
  have tp:TP true s29_R s29_T s29_t:=mTP2 z
  have c:=mDC2 s29_B tp 22 33554431 7 25 33554432 (oL [0x4000002000001,1099511660544,1073741856]) (oL [0xfffffffffffffff,0xfffffffffffffff,0x7fffffffffffff]) s29_PM s29_QM s29_C16 s29_K16
  have l3:=lSF2 s29_d_3 0 [] (dH s29_P 0 0 []) c (LN0 true s29_T 2)
  have n3:7=s29_d_3.length:=rfl
  have l4:=lSF2 s29_d_4 7 s29_x_3 (dH s29_P 24 33 [0xbf56bf69bf05a56b095b10b16b29b3ab0]) c l3 n3
  have n4:19=s29_d_4.length:=rfl
  have l5:=lSF2 s29_d_5 19 s29_x_4 (dH s29_P 129 54 [0x2044053603900a0e02244b70b00e1b1b70050b2b8b20c00b76b8b444220390e13b4c1b700b3b3b9c75bab5b5331b300b5e061babb130bbc8cb004094410bcb30,0xc20300a0e0ccc200cd0b0b9c3b1b90b20b8bac90c00b412c4c1bc3]) c l4 n4
  have n5:19=s29_d_5.length:=rfl
  have l6:=lSF2 s29_d_6 19 s29_x_5 (dH s29_P 207 4 [0xe1747402034740e950e46039a300b00e02e102e0502e701b103811b23b81c0108b40380c10b90e272120e310e010e0110110311372270bd0c70e3103babd300,0x70600b100100bbbcc51c59c521211010c81bb1313e0010c211c422101ca03301bd011c61c6a1c6ca1b21e0bc3113c310070b072c4208b40e3108c3c91bd10e03,768]) c l5 n5
  have n6:7=s29_d_6.length:=rfl
  have l7:=lSF2 s29_d_7 7 s29_x_6 (dH s29_P 41 54 [0x2b60b62b6202b675082b620be0be0e2be60be809a08b0b180b208]) c l6 n6
  exact lSr2 s29_B l7

def s30_T:=0x2ec02ec02ec02ec
def s30_R:=[0,1,2,3]
def s30_E:=[(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s30_B:bOK s30_T s30_R s30_E=true:=by decide +kernel
def s30_Z:=[(43690,4,[1,2,3],false),(13107,4,[0,2,3],false),(3855,4,[0,1,3],false)]
def s30_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s30_t:Tb:=(s30_C.map (mC true s30_Z),[],[[]],[2,3,5,6,7,9],[0,1,4,8,10,11,12,13,14,15])
def s30_PM:=[4,8,32,64,128,512]
def s30_QM:=[1,2,16,256,1024,2048,4096,8192,16384,32768]
def s30_C16:=t16 s30_t.cuts
def s30_K16:=t16 (s30_t.kws.map mK)
def s30_P:=[[0,1,2]]
def s30_d_5:=[q3]
set_option maxHeartbeats 0 in
theorem s30_L:Lw true s30_R s30_T 6:=by
  have z:∀ s∈s30_Z,SP true s30_R s30_T s:=zS 1 s30_B s6_B s6_L (zS 0 s30_B s13_B s13_L (zS 0 s30_B s12_B s12_L (zN)))
  have tp:TP true s30_R s30_T s30_t:=mTP2 z
  have c:=mDC2 s30_B tp 3 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s30_PM s30_QM s30_C16 s30_K16
  have l5:=lSF2 s30_d_5 0 [] (dH s30_P 9 13 [0xe110e81e72e1]) c (LN0 true s30_T 4)
  exact lSr2 s30_B l5

def s31_T:=0xa7270000a7270
def s31_R:=[0,1,2,3,4]
def s31_E:=[(0,6,7),(1,5,7),(2,0,4),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s31_B:bOK s31_T s31_R s31_E=true:=by decide +kernel
def s31_Z:=[(16711935,6,[0,1,4,2],false),(572662306,4,[2,3,4],false),(3435973836,6,[2,0,4,3],false),(168430090,4,[4,1,3],false),(11141290,4,[4,1,2],false),(65280,3,[2,0,1],false),(50529027,4,[0,3,4],false),(858993459,6,[0,2,3,4],false)]
def s31_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[(2,1,3),(2,1,2)]),(3,[]),(4,[]),(5,[]),(2,[(2,1,3)]),(2,[(2,1,2)]),(2,[(1,0,3)]),(6,[]),(2,[(1,0,2)]),(7,[]),(2,[])]
def s31_t:Tb:=(s31_C.map (mC true s31_Z),[],[[]],[4,5,6,9,12,13,14,17,19],[0,1,2,3,7,8,10,11,15,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
def s31_PM:=[16,32,64,512,4096,8192,16384,131072,524288]
def s31_QM:=[1,2,4,8,128,256,1024,2048,32768,65536,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s31_C16:=t16 s31_t.cuts
def s31_K16:=t16 (s31_t.kws.map mK)
def s31_P:=[[3,1,0,5,4,6,2,8,13,9,14,7,11,12,10,15],[16,17,18]]
def s31_d_5:=[[yj,yd,y3,y0,y2],[y1,y3,yu,y2,yk]]
def s31_x_5:=t16 s31_d_5
def s31_d_6:=[yd::qm,yw::q2,yj::q2,q0p,ql,yD::q2]
def s31_x_6:=t16 s31_d_6
def s31_d_7:=[q2]
set_option maxHeartbeats 0 in
theorem s31_L:Lw true s31_R s31_T 8:=by
  have z:∀ s∈s31_Z,SP true s31_R s31_T s:=zS 0 s31_B s16_B s16_L (zS 1 s31_B s6_B s6_L (zS 2 s31_B s28_B s28_L (zS 1 s31_B s1_B s1_L (zS 1 s31_B s1_B s1_L (zS 8 s31_B s0_B s0_L (zS 0 s31_B s13_B s13_L (zS 0 s31_B s30_B s30_L (zN))))))))
  have tp:TP true s31_R s31_T s31_t:=mTP2 z
  have c:=mDC2 s31_B tp 13 8388607 9 23 8388608 (oL [70368752566273,0x80000100000200,2199023517696,16]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,134217727]) s31_PM s31_QM s31_C16 s31_K16
  have l5:=lSF2 s31_d_5 0 [] (dH s31_P 20 22 [0x2216110044610e53e32200]) c (LN0 true s31_T 4)
  have n5:2=s31_d_5.length:=rfl
  have l6:=lSF2 s31_d_6 2 s31_x_5 (dH s31_P 138 42 [0x2e01e10e34e11eb81e451e00e13113151e10e124421e531310e131e2b01510e124421e201e04831e0b010efc079337737e0932e000a0e03e10e4101b39161603,0xa0e230323230e0110136563113023320e3330e0300]) c l5 n5
  have n6:6=s31_d_6.length:=rfl
  have l7:=lSF2 s31_d_7 6 s31_x_6 (dH s31_P 41 53 [0x1b111b2101012e182a1b4115102e115b21b1522b52e00b60b72e1]) c l6 n6
  exact lSr2 s31_B l7

def s32_T:=0x6a6a6a6a6a6a6a6a
def s32_R:=[0,1,2]
def s32_E:=[(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s32_B:bOK s32_T s32_R s32_E=true:=by decide +kernel
def s32_Z:List SD:=[]
def s32_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s32_t:Tb:=(s32_C.map (mC true s32_Z),[],[[]],[1,3,5,6],[0,2,4,7])
def s32_PM:=[2,8,32,64]
def s32_QM:=[1,4,16,128]
def s32_C16:=t16 s32_t.cuts
def s32_K16:=t16 (s32_t.kws.map mK)
def s32_P:=[[0,1,2,3,4]]
def s32_d_1:=[[y1,yO]]
def s32_x_1:=t16 s32_d_1
def s32_d_2:=[[y1,yO,y3],[y1,yO,y0],[y1,yO],[yB,y1,y3],[yF,y1,y0]]
def s32_x_2:=t16 s32_d_2
def s32_d_3:=[qb]
set_option maxHeartbeats 0 in
theorem s32_L:Lw true s32_R s32_T 4:=by
  have z:∀ s∈s32_Z,SP true s32_R s32_T s:=zN
  have tp:TP true s32_R s32_T s32_t:=mTP2 z
  have c:=mDC2 s32_B tp 0 15 4 4 16 4369 65535 s32_PM s32_QM s32_C16 s32_K16
  have l1:=lSF2 s32_d_1 0 [] (dH s32_P 0 0 []) c (LN0 true s32_T 0)
  have n1:1=s32_d_1.length:=rfl
  have l2:=lSF2 s32_d_2 1 s32_x_1 (dH s32_P 2 2 [0]) c l1 n1
  have n2:5=s32_d_2.length:=rfl
  have l3:=lSF2 s32_d_3 5 s32_x_2 (dH s32_P 5 5 [4660]) c l2 n2
  exact lSr2 s32_B l3

def s33_T:=0x24a024a024a024a
def s33_R:=[0,1,2,3]
def s33_E:=[(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s33_B:bOK s33_T s33_R s33_E=true:=by decide +kernel
def s33_Z:=[(52428,4,[0,2,3],false),(43605,5,[1,2,0],false),(50115,4,[0,3,1],false),(255,4,[1,0,2],false)]
def s33_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(1,[(3,1,2)]),(2,[]),(1,[(2,1,2)]),(3,[])]
def s33_t:Tb:=(s33_C.map (mC true s33_Z),[],[[]],[1,3,6,9],[0,2,4,5,7,8,10,11,12,13,14,15])
def s33_PM:=[2,8,64,512]
def s33_QM:=[1,4,16,32,128,256,1024,2048,4096,8192,16384,32768]
def s33_C16:=t16 s33_t.cuts
def s33_K16:=t16 (s33_t.kws.map mK)
def s33_P:=[[0,1,5,7,6,2,3,4,8,9]]
def s33_d_3:=[y1p::y1::qC,[ya,yZ,y3,y5]]
def s33_x_3:=t16 s33_d_3
def s33_d_4:=[ym::q3,qH,ya::q3,yZ::q3]
def s33_x_4:=t16 s33_d_4
def s33_d_5:=[q3]
set_option maxHeartbeats 0 in
theorem s33_L:Lw true s33_R s33_T 6:=by
  have z:∀ s∈s33_Z,SP true s33_R s33_T s:=zS 2 s33_B s8_B s8_L (zE 0 3 s33_B s11_B s11_L (zE 1 2 s33_B s1_B s1_L (zS 0 s33_B s12_B s12_L (zN))))
  have tp:TP true s33_R s33_T s33_t:=mTP2 z
  have c:=mDC2 s33_B tp 6 4095 4 12 4096 68736258049 0xffffffffffff s33_PM s33_QM s33_C16 s33_K16
  have l3:=lSF2 s33_d_3 0 [] (dH s33_P 0 0 []) c (LN0 true s33_T 2)
  have n3:2=s33_d_3.length:=rfl
  have l4:=lSF2 s33_d_4 2 s33_x_3 (dH s33_P 10 10 [17538488115]) c l3 n3
  have n4:4=s33_d_4.length:=rfl
  have l5:=lSF2 s33_d_5 4 s33_x_4 (dH s33_P 12 16 [0xe143891e10e72e1]) c l4 n4
  exact lSr2 s33_B l5

def s34_T:=0x1af01af01af01af0
def s34_R:=[0,1,2,3]
def s34_E:=[(0,8,9),(1,12,14),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s34_B:bOK s34_T s34_R s34_E=true:=by decide +kernel
def s34_Z:=[(52428,4,[0,2,3],false),(13107,4,[2,0,3],false),(65280,4,[0,1,2],false)]
def s34_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,0,1),(0,3,2)]),(0,[]),(1,[]),(0,[(1,0,1)]),(2,[]),(0,[(2,0,1)])]
def s34_t:Tb:=(s34_C.map (mC true s34_Z),[],[[]],[4,5,6,7,9,11,12],[0,1,2,3,8,10,13,14,15])
def s34_PM:=[16,32,64,128,512,2048,4096]
def s34_QM:=[1,2,4,8,256,1024,8192,16384,32768]
def s34_C16:=t16 s34_t.cuts
def s34_K16:=t16 (s34_t.kws.map mK)
def s34_P:=[[1,4,2,6,0,3,5,7,8,9]]
def s34_d_3:=[[y1,y3,y0,y3z]]
def s34_x_3:=t16 s34_d_3
def s34_d_4:=[ym::q3,qH,ya::q3,yZ::q3]
def s34_x_4:=t16 s34_d_4
def s34_d_5:=[q3]
set_option maxHeartbeats 0 in
theorem s34_L:Lw true s34_R s34_T 6:=by
  have z:∀ s∈s34_Z,SP true s34_R s34_T s:=zS 2 s34_B s12_B s12_L (zS 0 s34_B s32_B s32_L (zS 8 s34_B s1_B s1_L (zN)))
  have tp:TP true s34_R s34_T s34_t:=mTP2 z
  have c:=mDC2 s34_B tp 6 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) s34_PM s34_QM s34_C16 s34_K16
  have l3:=lSF2 s34_d_3 0 [] (dH s34_P 1 1 [4]) c (LN0 true s34_T 2)
  have n3:1=s34_d_3.length:=rfl
  have l4:=lSF2 s34_d_4 1 s34_x_3 (dH s34_P 12 12 [2551261963808]) c l3 n3
  have n4:4=s34_d_4.length:=rfl
  have l5:=lSF2 s34_d_5 4 s34_x_4 (dH s34_P 18 23 [0xe2237891e3020e220e11e1]) c l4 n4
  exact lSr2 s34_B l5

def s35_T:=0x6aa06aa06aa06aa
def s35_R:=[0,1,2,3]
def s35_E:=[(0,0,1),(1,8,10),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s35_B:bOK s35_T s35_R s35_E=true:=by decide +kernel
def s35_Z:=[(52428,4,[0,2,3],false),(3855,4,[0,1,3],false),(65280,4,[0,1,2],false)]
def s35_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s35_t:Tb:=(s35_C.map (mC true s35_Z),[],[[]],[1,3,5,7,9,10],[0,2,4,6,8,11,12,13,14,15])
def s35_PM:=[2,8,32,128,512,1024]
def s35_QM:=[1,4,16,64,256,2048,4096,8192,16384,32768]
def s35_C16:=t16 s35_t.cuts
def s35_K16:=t16 (s35_t.kws.map mK)
def s35_P:=[[0,1,2]]
def s35_d_5:=[q3]
set_option maxHeartbeats 0 in
theorem s35_L:Lw true s35_R s35_T 6:=by
  have z:∀ s∈s35_Z,SP true s35_R s35_T s:=zS 2 s35_B s1_B s1_L (zS 0 s35_B s32_B s32_L (zS 8 s35_B s8_B s8_L (zN)))
  have tp:TP true s35_R s35_T s35_t:=mTP2 z
  have c:=mDC2 s35_B tp 3 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s35_PM s35_QM s35_C16 s35_K16
  have l5:=lSF2 s35_d_5 0 [] (dH s35_P 17 23 [0xe11e12e10e110020e11e22]) c (LN0 true s35_T 4)
  exact lSr2 s35_B l5

def s36_T:=0x2a5a2a002a5a2a
def s36_R:=[0,1,2,3,4]
def s36_E:=[(0,0,1),(1,5,7),(2,3,7),(3,4,12),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s36_B:bOK s36_T s36_R s36_E=true:=by decide +kernel
def s36_Z:=[(855651072,4,[0,2,4],false),(3422604288,4,[0,2,4],false),(2863289685,6,[2,1,3,0],false),(13107,4,[0,2,3],false),(3435973836,6,[0,3,2,4],false),(808464432,4,[0,4,3],false),(2863311530,4,[2,3,4,1],true),(61680,4,[3,1,0],false),(65535,6,[3,1,0,2],false),(858993459,6,[0,2,4,3],false)]
def s36_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,2,0)]),(1,[]),(2,[]),(3,[]),(2,[(2,2,3)]),(4,[(0,0,2),(3,4,1)]),(5,[(1,0,1)]),(4,[(0,0,2),(1,4,3)]),(6,[]),(7,[]),(0,[]),(8,[(0,2,0)]),(0,[(3,2,1)]),(5,[]),(4,[(0,0,2)]),(4,[(3,0,2)]),(8,[(3,2,0)]),(9,[]),(4,[]),(8,[])]
def s36_t:Tb:=(s36_C.map (mC true s36_Z),[],[[]],[1,3,5,9,11,12,14,17,19,21],[0,2,4,6,7,8,10,13,15,16,18,20,22,23,24,25,26,27,28,29,30,31])
def s36_PM:=[2,8,32,512,2048,4096,16384,131072,524288,2097152]
def s36_QM:=[1,4,16,64,128,256,1024,8192,32768,65536,262144,1048576,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s36_C16:=t16 s36_t.cuts
def s36_K16:=t16 (s36_t.kws.map mK)
def s36_P:=[[1,0,9,3,8,6,10,2,20,23,21,22,24,13,4,25],[14,17,18,19,11,26,28,29,5,7,12,15,27,30,16,31],[32,33,34,35,36]]
def s36_d_4:=[y3A::q3,yp::y1::y2o::q0s,yp::yQ::y2p::q0s,yp::yQ::y2q::q0s,[y1,y3,y0,y5,y3B],[yp,y3C,y1,y3,y5]]
def s36_x_4:=t16 s36_d_4
def s36_d_5:=[y3D::q2,y20::q2,[ym,y1,y3,y0,y5,y1z],[ym,y1,y3,y0o,y5,y2],yp::ym::q3,y1::y2o::qP,yp::yZ::q3,y3E::q2,[yQ,y1,y3,y0o,y0,y2],yp::yQ::qb,y3F::q2,y1n::q2,yp::y1::y2p::q0t,y3G::yp::q3,yp::y2q::q3,y3H::yp::q3,yp::y1::y3::y3I::qC]
def s36_x_5:=t16 s36_d_5
def s36_d_6:=[ym::q2,yZ::q2,yQ::q2,y3J::q2,y1::y3::y0o::qd,yp::q3]
def s36_x_6:=t16 s36_d_6
def s36_d_7:=[q2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_L:Lw true s36_R s36_T 8:=by
  have z:∀ s∈s36_Z,SP true s36_R s36_T s:=zS 8 s36_B s8_B s8_L (zS 10 s36_B s8_B s8_L (zE 0 4 s36_B s16_B s16_L (zS 0 s36_B s32_B s32_L (zS 2 s36_B s33_B s33_L (zS 4 s36_B s1_B s1_L (zS 1 s36_B s4_B s4_L (zS 4 s36_B s1_B s1_L (zS 0 s36_B s34_B s34_L (zS 0 s36_B s35_B s35_L (zN))))))))))
  have tp:TP true s36_R s36_T s36_t:=mTP2 z
  have c:=mDC2 s36_B tp 20 4194303 10 22 4194304 (oL [17592190238721,0x4000010000040,72057611217801216,262144]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) s36_PM s36_QM s36_C16 s36_K16
  have l4:=lSF2 s36_d_4 0 [] (dH s36_P 1 1 [1]) c (LN0 true s36_T 3)
  have n4:6=s36_d_4.length:=rfl
  have l5:=lSF2 s36_d_5 6 s36_x_4 (dH s36_P 75 85 [0x173013b3bd5be311428b31001a011a105633b09061106606010b1310b010b423101b91103190122bf210]) c l4 n4
  have n5:17=s36_d_5.length:=rfl
  have l6:=lSF2 s36_d_6 17 s36_x_5 (dH s36_P 211 127 [0x55b2130b500144811a3b07e0233b2b5455422b5b292e1b155140e041342411b472474e054522c0b22ba1e00e1613855c140377360011460e0bb0e1b9bc1e00e1,0x413455c2407c34740410160e26084c4492bb010e0163012610e011503223011502200b3c5c6c710e016c822c9030160e01b122ba0bc11001601001101010110]) c l5 n5
  have n6:6=s36_d_6.length:=rfl
  have l7:=lSF2 s36_d_7 6 s36_x_6 (dH s36_P 48 60 [0x3b600b73822ab00093b8773b6030b700b70b603030b100232233b80b8b40]) c l6 n6
  exact lSr2 s36_B l7

def s37_T:=0x35a035a035a035a
def s37_R:=[0,1,2,3]
def s37_E:=[(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s37_B:bOK s37_T s37_R s37_E=true:=by decide +kernel
def s37_Z:=[(52428,4,[0,2,3],false),(13107,4,[0,3,2],false),(21845,4,[2,1,3],false),(43605,4,[2,1,0],false),(3855,3,[0,3,1],false)]
def s37_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,0,2),(1,1,2)]),(1,[(1,0,1)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(2,[]),(0,[(1,1,2)]),(3,[]),(0,[]),(1,[]),(4,[])]
def s37_t:Tb:=(s37_C.map (mC true s37_Z),[],[[]],[1,3,4,6,8,9],[0,2,5,7,10,11,12,13,14,15])
def s37_PM:=[2,8,16,64,256,512]
def s37_QM:=[1,4,32,128,1024,2048,4096,8192,16384,32768]
def s37_C16:=t16 s37_t.cuts
def s37_K16:=t16 (s37_t.kws.map mK)
def s37_P:=[[1,2,4,10,11,7,8,9,0,3,5,6,12]]
def s37_d_3:=[[y3,y0,y0n,yu],[y0w,y3,y0,y0n]]
def s37_x_3:=t16 s37_d_3
def s37_d_4:=[[y3,y0,y5,y0n],qJ,y0w::q3]
def s37_x_4:=t16 s37_d_4
def s37_d_5:=[q3]
set_option maxHeartbeats 0 in
theorem s37_L:Lw true s37_R s37_T 6:=by
  have z:∀ s∈s37_Z,SP true s37_R s37_T s:=zS 2 s37_B s8_B s8_L (zS 0 s37_B s6_B s6_L (zS 0 s37_B s1_B s1_L (zE 0 3 s37_B s1_B s1_L (zS 0 s37_B s0_B s0_L (zN)))))
  have tp:TP true s37_R s37_T s37_t:=mTP2 z
  have c:=mDC2 s37_B tp 10 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s37_PM s37_QM s37_C16 s37_K16
  have l3:=lSF2 s37_d_3 0 [] (dH s37_P 3 3 [2048]) c (LN0 true s37_T 2)
  have n3:2=s37_d_3.length:=rfl
  have l4:=lSF2 s37_d_4 2 s37_x_3 (dH s37_P 19 21 [0x10e210134923a01b02014]) c l3 n3
  have n4:3=s37_d_4.length:=rfl
  have l5:=lSF2 s37_d_5 3 s37_x_4 (dH s37_P 25 28 [0x1102e332e0015061061015747b1]) c l4 n4
  exact lSr2 s37_B l5

def s38_T:=0xa33a0000a33a0
def s38_R:=[0,1,2,3,4]
def s38_E:=[(0,4,5),(1,8,10),(2,1,5),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s38_B:bOK s38_T s38_R s38_E=true:=by decide +kernel
def s38_Z:=[(572662306,4,[2,3,4],false),(13369548,4,[0,2,4],false),(168430090,4,[4,1,3],false),(2863311530,6,[2,1,4,3],false),(858993459,6,[0,3,2,4],false),(61680,3,[0,3,1],false)]
def s38_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,1,0)]),(1,[(0,0,1),(0,0,2)]),(0,[(3,1,0)]),(1,[(2,0,1),(2,0,2)]),(1,[(0,0,2)]),(2,[(3,1,2)]),(1,[(2,0,1)]),(1,[(0,0,1)]),(0,[(2,1,0)]),(2,[(0,1,2)]),(1,[(2,0,2)]),(0,[]),(2,[]),(3,[(1,0,3)]),(4,[(2,0,1),(0,4,2)]),(4,[(2,0,1),(2,4,2)]),(3,[(1,3,2)]),(3,[(3,3,2)]),(1,[]),(4,[(2,0,1),(1,1,3)]),(3,[(3,1,3),(1,4,2)]),(3,[(1,0,3),(1,3,2)]),(4,[(1,2,1),(1,1,3)]),(5,[]),(4,[(1,2,3),(0,0,4)]),(4,[(2,0,1)]),(3,[(3,1,3)]),(3,[(1,1,2)]),(4,[(1,2,1)]),(4,[(2,2,1)]),(4,[(1,2,3)]),(4,[(3,2,3)]),(4,[(1,1,3)]),(3,[]),(4,[])]
def s38_t:Tb:=(s38_C.map (mC true s38_Z),[],[[]],[5,7,8,9,12,13,17,19],[0,1,2,3,4,6,10,11,14,15,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
def s38_PM:=[32,128,256,512,4096,8192,131072,524288]
def s38_QM:=[1,2,4,8,16,64,1024,2048,16384,32768,65536,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s38_C16:=t16 s38_t.cuts
def s38_K16:=t16 (s38_t.kws.map mK)
def s38_P:=[[4,18,12,0,11,23,5,2,6,7,35,13,36,37,39,40],[16,38,41,42,52,17,43,44,45,48,50,27,33,46,49,53],[54,26,1,47,51,3,10,15,55,56,19,20,22,14,58,59],[60,21,25,28,32,34,8,9,57,61,62,24,29,30,31]]
def s38_d_1:=[[y1A,y0a]]
def s38_x_1:=t16 s38_d_1
def s38_d_2:=[[y0p,y1B,y2],[yv,y1A,y2],[y1B,y09,y2],[y0b,y09,y0a],[yS,y0j,y0a],[yS,y2r,y2]]
def s38_x_2:=t16 s38_d_2
def s38_d_3:=[[y0b,y0p,yv,y2],[y3,y5,y1A,y2],[y0b,yv,y09,y2],[yd,y1B,y2],[y0b,yd,y2,y0a],[yS,yv,y2,y0j],[yS,y3,y0j,y6],[y10,yS,yv,y2],[yS,yd,y2s,y2],[yd,y2s,y2],[yS,yd,y2,y0a],[yd,y3K,y0,y2],[yd,y0,y0j,y0a],[yd,y2t,yv,y2],[yd,y2r,y0,y2],[yd,y0,y09,y0a],[yd,yv,y2u,y2],[y2v,yv,y0,y2],[yv,y0,y2w,y2],[yd,y2x,y0,y2]]
def s38_x_3:=t16 s38_d_3
def s38_d_4:=[y0b::y0p::q0n,[y0b,y3,y5,y09,y2],[y0b,yd,yv,y2],[y0b,yd,y3,y2,y6],[yd,yv,y0,y1v,y2],yS::q0q,[yS,y3,y5,y2,y0j],y10::yS::q0n,[yS,yd,yv,y2],[yS,yd,y3,y2,y6],y0p::q0q,[yd,yv,y0,y2,y0j],yd::y2t::q0n,[yd,y3,y0,y0j,y6],y10::q0q,[yd,yv,y0,y09,y2],[yd,y3,y5,y2u,y2],[yd,y3,y0,y09,y6],[yd,y0,y2,y0a],[yd,yv,y0,y2,yk],[yd,yD,yv,y0,y2],y2v::qP,[y3,y0,y5,y2w,y2],[yd,y3,y0,y1y,y2],yv::y0C::qd,[y0B,yv,y1,y0,y2],y2x::y1::qd,[y3,y0,y5,y3L,y2]]
def s38_x_4:=t16 s38_d_4
def s38_d_5:=[y0b::yd::q0n,[yd,y3,y0,y1v,y5,y2],yS::yd::qP,yS::yd::q0n,y0p::yd::qP,[yd,y3,y0,y5,y2,y0j],y10::yd::qP,[yd,y3,y0,y5,y09,y2],q0q,yd::y3::q0f,yd::yD::qP,yd::qM,[y1,y0,y5,y2,y0a],yv::y1::q0f,yD::yv::y1::qd,[y1,y3,yu,y2,y6],y0C::qP,y0B::q2,q0D]
def s38_x_5:=t16 s38_d_5
def s38_d_6:=[yd::qP,yv::y1::qd,qL,qK,[y1,y3,y5,yu,y2],y9::y1::q0n,ql,yD::q2,y1::qh,yG::q2]
def s38_x_6:=t16 s38_d_6
def s38_d_7:=[q2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_L:Lw true s38_R s38_T 8:=by
  have z:∀ s∈s38_Z,SP true s38_R s38_T s:=zS 1 s38_B s6_B s6_L (zS 2 s38_B s13_B s13_L (zS 1 s38_B s1_B s1_L (zS 1 s38_B s37_B s37_L (zS 0 s38_B s30_B s30_L (zS 4 s38_B s0_B s0_L (zN))))))
  have tp:TP true s38_R s38_T s38_t:=mTP2 z
  have c:=mDC2 s38_B tp 35 16777215 8 24 16777216 (oL [281474993487873,68719480832,281474993487873]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) s38_PM s38_QM s38_C16 s38_K16
  have l1:=lSF2 s38_d_1 0 [] (dH s38_P 0 0 []) c (LN0 true s38_T 0)
  have n1:1=s38_d_1.length:=rfl
  have l2:=lSF2 s38_d_2 1 s38_x_1 (dH s38_P 7 8 [976930723]) c l1 n1
  have n2:6=s38_d_2.length:=rfl
  have l3:=lSF2 s38_d_3 6 s38_x_2 (dH s38_P 27 42 [0xac7b1b2b17b633ab2b67b1b33b4ca3b33b37b43b60]) c l2 n2
  have n3:20=s38_d_3.length:=rfl
  have l4:=lSF2 s38_d_4 20 s38_x_3 (dH s38_P 88 7 [0xac7c7b1b276869b677ab2b39799db8dc36b1b4b7b8caca66bb8bc3e0b4b8bd8b788c2a0b4c8306be7beb70c3b8cbb240bfc96c900b3bdc8bf3400b9c4c50b9c4,12171717]) c l3 n3
  have n4:28=s38_d_4.length:=rfl
  have l5:=lSF2 s38_d_5 28 s38_x_4 (dH s38_P 197 21 [0x289229b09d277ab19e1b29d2b69b380462b4298cc2828cc33b7b88e1bb8ccbc804b5abd00b7c2042c8be3004bab8c3cbcbb1bf04c9240b94e06b2b3b4bb6bdc2,0xc3bf01106101c40116c56cdceddc504d30cd1cfb6bcbeb934011cf0cf001100d0d011d01c4110e0300c5d460d5de0cdd6d6d11011d10d1155260025dfcef00d4,0x5e0225ce3037d55d33057]) c l4 n4
  have n5:19=s38_d_5.length:=rfl
  have l6:=lSF2 s38_d_6 19 s38_x_5 (dH s38_P 426 126 [0x40104d72ab1b2b624e0b3b4b7b8404001010011bb4014d700112102bc2bd01c201106101101106104401c80116c666c6601611c61bb0c66c660116106be6c301,0x1c0c045c04041e005c04c0c04100401e105e110010110110100104e023232123233030113540301e05606220e0252566515e13e103b0b013b0b03b0b03b03b0,0x33103013d803013013d802e001bf0115e1627762702072e0b062627e107221727277107017017f01001012e0bc25c932324f02be55303052626525050b966233,0x235010534520c450662e0bdf03c35e026562b5e21c2b53b5311011d903d940301151bf1165650105ba500ba33ba3101053465565b500bae01e001150110501]) c l5 n5
  have n6:10=s38_d_6.length:=rfl
  have l7:=lSF2 s38_d_7 10 s38_x_6 (dH s38_P 48 66 [0x4e12c142c1414c1c1a4c14c1441424da141b141b24da12b6b32b412b72b81bb1bc]) c l6 n6
  exact lSr2 s38_B l7

def r_T:=0x2020afa32320888
def r_R:=[0,1,2,3,4,5]
def r_E:=[(0,2,3),(1,1,3),(2,11,15),(3,7,15),(4,1,17),(5,1,33)]
set_option maxHeartbeats 0 in
theorem r_B:bOK r_T r_R r_E=true:=by decide +kernel
def r_Z:=[(0xaa00aa00aa00aa00,6,[4,5,1,2],false),(0x50005000500050,4,[5,1,4],false),(0xa000a000a000a,4,[5,1,4],false),(56294136348672,3,[0,2,3],false),(0xaaaaaaaaaaaaaaaa,8,[5,3,2,4,1],false),(0x3300000033000000,3,[0,2,5],false),(4278255360,6,[0,4,2,1],false),(0x2020202020202020,4,[4,3,5],false),(0x33003300000000,3,[0,2,4],false),(2694881440,4,[4,3,1],false),(0x33003300330033,6,[0,2,4,5],false),(4294967295,8,[0,2,3,4,1],false),(0xffffffff00000000,6,[0,3,1,2,4],false),(0xcccc00000000,3,[0,2,3],false),(0x1010101010101010,4,[4,3,5],false),(983055,4,[0,1,4],false),(0xff000000ff,4,[0,5,2,1],false),(16711935,6,[0,2,4,1],false),(0x33000000330000,3,[0,2,5],false),(0xff00ff00ff00ff,9,[0,2,5,1,4],false),(251662080,4,[0,1,4],false),(0xffff0000ffff,6,[0,5,1,2,3],false),(0xa000a000a000a00,4,[5,1,4],false),(0xf000f000f000f0,6,[0,5,1,4],false),(2852170240,4,[4,2,1],false),(0x3300330033003300,5,[0,4,2,5],false),(0xc3c3c3c3c3c3c3c3,8,[0,5,4,3,1],false),(0xff00ff00ff00ff00,8,[0,5,4,2,1],false),(0x9999999999999999,8,[2,3,0,5,4],false),(0xaaaaaaaa00000000,4,[2,4,1,3],true),(0xaaaaaaaa55555555,8,[0,3,2,4,1],false),(0xf0f0f0f00f0f0f0f,8,[0,3,1,2,4],false)]
def r_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,2,1),(3,3,4)]),(1,[(0,1,2)]),(2,[(1,1,0)]),(0,[(1,2,1),(3,2,0)]),(1,[(3,1,2)]),(3,[]),(4,[(1,4,0),(3,4,3),(0,2,5),(3,3,5)]),(5,[]),(6,[(0,3,1),(2,0,4)]),(7,[]),(8,[]),(9,[(1,1,0)]),(7,[(1,1,0)]),(1,[(1,1,0)]),(6,[(1,3,1),(3,2,4)]),(6,[(2,3,1),(3,3,1)]),(4,[(1,4,3),(1,1,3),(0,2,6)]),(0,[]),(4,[(3,4,3),(1,4,0),(3,3,6)]),(10,[(3,2,3)]),(11,[(0,0,4),(3,4,3),(3,3,5)]),(4,[(1,4,0),(1,1,3),(0,2,6)]),(0,[(1,2,1)]),(7,[(3,1,2)]),(11,[(0,0,4),(2,0,1)]),(4,[(1,4,0),(3,4,3),(0,2,5)]),(4,[(1,4,0),(3,4,3),(0,3,5)]),(10,[(0,2,3)]),(9,[]),(4,[(1,4,0),(0,2,5),(3,3,5)]),(11,[(0,0,4),(3,3,5)]),(12,[(2,0,3)]),(0,[(2,0,2)]),(13,[]),(1,[]),(14,[(1,1,0)]),(2,[]),(2,[(1,2,0)]),(4,[(1,1,3),(0,2,5),(2,3,0)]),(15,[]),(16,[]),(9,[(3,1,2)]),(11,[(0,4,3),(1,2,3),(0,1,6)]),(1,[(0,1,2),(1,3,0)]),(7,[(2,1,0)]),(14,[]),(11,[(0,4,3),(1,4,3),(3,5,6)]),(6,[(2,1,3)]),(6,[(0,1,3)]),(11,[(1,4,3),(1,2,3),(0,1,6)]),(17,[(2,3,2)]),(6,[(3,1,3)]),(17,[(3,3,2)]),(18,[]),(19,[(3,3,4),(1,3,2),(2,1,2),(3,4,6)]),(11,[(3,4,3),(3,3,4),(1,6,5)]),(12,[(2,3,1)]),(20,[]),(19,[(0,1,4),(1,1,4),(3,5,6)]),(4,[(1,4,3),(3,4,3)]),(4,[(1,4,3),(1,1,3)]),(19,[(0,0,3),(3,5,4),(1,3,2)]),(11,[(0,0,4),(3,5,3)]),(4,[(3,4,3),(1,4,0)]),(19,[(0,0,3),(1,5,2),(3,3,4)]),(11,[(0,0,4),(3,4,3)]),(21,[(2,3,4)]),(11,[(0,0,4),(1,2,3)]),(4,[(1,4,0),(3,3,5)]),(4,[(1,4,0),(0,2,5)]),(11,[(0,0,4)]),(22,[(1,1,0)]),(12,[]),(10,[]),(4,[(1,4,0),(0,3,5)]),(4,[(3,4,3),(1,5,0)]),(4,[(3,4,3),(2,5,0)]),(4,[(1,4,0),(1,3,0)]),(23,[]),(4,[(1,3,0),(3,4,5)]),(4,[(2,3,0),(1,5,4)]),(19,[(2,0,3),(3,5,4),(1,3,2)]),(22,[]),(19,[(2,0,3),(3,3,4)]),(19,[(2,0,3),(3,3,4),(1,6,2)]),(11,[(2,0,4),(3,4,3)]),(19,[(2,0,3),(3,3,4),(2,6,2)]),(19,[(2,0,3),(1,3,2),(1,4,2)]),(19,[(2,0,3),(1,3,2),(0,4,6)]),(0,[(2,2,1)]),(19,[(2,0,3),(1,4,2),(3,3,6)]),(11,[(1,4,3)]),(6,[(1,1,3)]),(14,[(3,1,2)]),(0,[(1,0,1)]),(11,[(0,0,3),(1,2,3)]),(0,[(1,2,0)]),(23,[(1,3,1)]),(21,[]),(17,[(2,0,2)]),(0,[(2,0,1)]),(19,[(2,0,4),(1,3,2),(3,5,6)]),(22,[(1,2,0)]),(24,[]),(19,[(2,0,2),(1,5,4),(3,3,6)]),(11,[(0,4,3),(2,0,5)]),(25,[]),(11,[(0,4,3)]),(19,[(0,3,4),(1,5,2),(0,1,6)]),(11,[(0,4,3),(1,4,3)]),(23,[(1,2,1)]),(26,[(1,4,1)]),(19,[(3,3,4),(1,3,2)]),(11,[(3,4,3)]),(11,[(2,4,3),(3,4,3)]),(11,[(0,4,3),(3,3,4)]),(27,[(3,4,2)]),(11,[(2,1,2),(1,5,3)]),(28,[(3,2,4)]),(11,[(1,4,3),(3,4,3)]),(19,[(1,3,4),(3,3,4),(2,5,2)]),(23,[(1,2,3)]),(11,[(1,4,3),(3,3,4)]),(19,[(1,3,4),(0,1,4)]),(26,[(2,2,4)]),(28,[(1,1,4)]),(23,[(2,2,3)]),(27,[(1,4,2)]),(23,[(3,2,3)]),(19,[(3,3,4),(1,3,2),(2,1,2)]),(19,[(3,3,4),(1,3,2),(0,4,6)]),(11,[(3,4,3),(0,3,4)]),(19,[(3,3,4),(1,3,2),(3,4,6)]),(23,[(2,2,1)]),(29,[]),(11,[(2,1,2),(3,5,4)]),(19,[(1,3,2),(2,1,2),(3,4,5)]),(11,[(1,2,3),(0,1,5)]),(11,[(1,2,3),(0,5,4)]),(27,[(1,4,1)]),(11,[(3,2,4),(3,5,1)]),(11,[(3,2,4),(1,5,3)]),(19,[(1,3,2),(1,4,2),(0,1,6)]),(27,[(3,3,2)]),(19,[(1,4,2)]),(19,[(2,4,2)]),(19,[(0,1,4),(1,0,5)]),(19,[(0,1,4),(2,0,5)]),(19,[(0,1,4),(1,3,5)]),(19,[(2,3,4),(0,1,4)]),(19,[(1,4,2),(0,0,5),(0,1,5)]),(28,[]),(4,[(1,4,3)]),(11,[(0,0,4),(1,5,3)]),(4,[(1,4,0)]),(4,[(3,4,3)]),(11,[(2,1,2)]),(11,[(1,2,3)]),(4,[(1,3,0)]),(4,[(2,3,0)]),(19,[(2,0,3),(1,5,4)]),(19,[(2,0,3),(3,5,4)]),(19,[(2,0,3),(1,5,2)]),(28,[(1,2,3)]),(19,[(2,0,3),(1,3,2)]),(11,[(2,0,4)]),(19,[(2,0,3),(1,4,2)]),(19,[(2,0,3),(2,4,2)]),(19,[(0,0,1),(1,5,3)]),(19,[(0,0,1),(1,5,4)]),(19,[(0,0,1),(1,3,4)]),(19,[(0,0,1),(3,3,4)]),(27,[(1,2,1)]),(19,[(2,0,1),(2,4,2)]),(27,[(2,2,1)]),(19,[(0,0,4),(1,5,3)]),(19,[(0,0,4),(1,5,2)]),(11,[(0,0,3)]),(19,[(3,0,4)]),(19,[(0,0,4),(1,4,2)]),(19,[(2,0,4),(1,5,3)]),(19,[(2,0,4),(3,5,1)]),(11,[(2,0,3)]),(19,[(2,0,4),(1,5,2)]),(11,[(2,0,3),(1,4,3)]),(19,[(2,0,4),(1,3,2)]),(30,[(1,1,3)]),(19,[(2,0,4),(2,4,2)]),(19,[(2,0,2),(1,5,3)]),(19,[(2,0,2),(3,5,1)]),(19,[(2,0,2),(1,5,4)]),(26,[]),(27,[(1,4,3)]),(19,[(3,3,1),(3,5,0)]),(19,[(3,3,1),(1,5,4)]),(11,[(2,4,3)]),(19,[(3,3,4)]),(19,[(1,3,4),(3,3,4)]),(19,[(1,3,4),(0,1,5)]),(19,[(1,3,4),(2,1,2)]),(19,[(1,3,4),(2,4,2)]),(19,[(1,3,4),(1,5,2)]),(19,[(1,3,4),(2,5,2)]),(19,[(3,3,4),(1,5,2)]),(19,[(3,3,4),(2,5,2)]),(27,[(1,3,2)]),(19,[(3,3,4),(2,1,2)]),(19,[(1,3,2),(0,0,5)]),(19,[(1,3,2),(2,1,2)]),(11,[(3,2,4)]),(19,[(1,3,2),(1,4,2)]),(19,[(1,3,2),(0,4,5)]),(19,[(1,3,2),(3,4,5)]),(19,[(2,1,4),(1,5,3)]),(19,[(0,1,4)]),(19,[(2,1,2),(1,5,3)]),(19,[(2,1,2),(1,5,4)]),(19,[(2,1,2),(1,4,2)]),(19,[(0,2,4)]),(19,[(1,4,2),(0,0,5)]),(19,[(1,4,2),(3,3,5)]),(19,[(1,4,2),(0,1,5)]),(19,[(1,4,2),(3,1,5)]),(19,[(1,4,2),(2,4,2)]),(19,[(2,4,2),(3,5,0)]),(19,[(2,4,2),(1,5,3)]),(11,[]),(4,[]),(19,[(2,0,3)]),(30,[]),(19,[(0,0,1)]),(27,[]),(19,[(0,0,4)]),(19,[(2,0,4)]),(19,[(2,0,2)]),(19,[(2,1,3)]),(19,[(1,3,4)]),(19,[(1,3,2)]),(19,[(2,1,4)]),(31,[]),(19,[(2,1,2)]),(19,[])]
def r_t:Tb:=(r_C.map (mC true r_Z),[],[[]],[3,7,11,17,20,21,25,28,29,33,35,36,37,38,39,41,43,49,57],[0,1,2,4,5,6,8,9,10,12,13,14,15,16,18,19,22,23,24,26,27,30,31,32,34,40,42,44,45,46,47,48,50,51,52,53,54,55,56,58,59,60,61,62,63])
def r_PM:=[8,128,2048,131072,1048576,2097152,33554432,268435456,536870912,8589934592,34359738368,68719476736,137438953472,274877906944,549755813888,2199023255552,8796093022208,562949953421312,0x200000000000000]
def r_QM:=[1,2,4,16,32,64,256,512,1024,4096,8192,16384,32768,65536,262144,524288,4194304,8388608,16777216,67108864,134217728,1073741824,2147483648,4294967296,17179869184,1099511627776,4398046511104,17592186044416,35184372088832,70368744177664,0x800000000000,281474976710656,0x4000000000000,0x8000000000000,4503599627370496,9007199254740992,0x40000000000000,0x80000000000000,72057594037927936,0x400000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def r_C16:=t16 r_t.cuts
def r_K16:=t16 (r_t.kws.map mK)
def r_P:=[[5,9,7,1,2,28,34,33,36,17,11,73,0,12,39,10],[4,72,19,57,78,45,98,24,47,22,70,8,13,40,3,35],[56,144,37,82,48,32,92,31,23,66,106,145,127,91,139,110],[51,191,53,231,226,27,113,227,15,52,116,71,100,154,94,151],[152,157,174,242,16,107,118,156,158,172,195,277,114,264,41,134],[245,247,254,268,50,275,155,246,248,249,252,255,257,260,262,265],[266,267,270,274,276,278,279,280,281,63,301,304,359,112,408,159],[177,243,244,250,259,261,263,273,282,286,314,315,326,103,348,375],[380,407,414,147,182,229,18,251,253,256,269,272,283,285,74,83],[300,303,313,317,323,335,341,342,344,356,358,360,365,121,123,385],[397,409,412,418,421,422,470,148,533,258,44,288,291,80,295,297],[299,302,309,310,312,316,318,93,321,96,325,327,328,330,331,332],[334,337,343,105,345,352,355,357,361,366,367,369,371,376,379,382],[125,391,393,394,416,419,423,432,433,439,441,448,449,452,457,472],[165,548,214,271,284,68,287,289,296,305,306,319,97,324,329,336],[339,340,346,347,350,351,354,370,372,374,378,383,384,386,387,388],[389,395,396,398,399,400,403,406,410,413,415]]
def r_d_4:=[[yr,yf,y0,y7,yb]]
def r_x_4:=t16 r_d_4
def r_d_5:=[y04::ya::y8::qx,y2y::q6,[ya,y8,y0,yL,y2,yl],ya::y8::q0J,y11::ya::y8::qW,[ya,y8,y0,y5,y0D,yl],[y04,ya,y8,y0,y5,yl],[ya,y3,y0,y2,y1C,yl],[ya,y3,y0,y2,y2z,yl],y8::y1::y0c::qW,[y9,y8,y1,y0,y0D,yl],y04::y8::y1::y12::qC,y8::y1::yf::qW,y8::y1::y2A::qW,y2y::y1::y3::qW,[ya,yi,y0,y2,yT,y4],y3M::q6,[yr,y1,y0,y6,y7,yb],yr::yf::q9,[yr,y0,y6,y7,yb],yr::yN::qq,yr::qS,[y1,y0d,y6,y7,yb],[y1,y3,yf,y13,y2,yJ],[y1,yo,y0,y1D,y4,y7],y14::y1::yo::qa,[y1,yo,yf,y0,y7,yb],y3N::q6,[yy,yE,y1,yf,y0,y4],[yn,y8,y1,y0c,y0,y4],[yn,y8,y1,y0,y0E,y4],[yq,yn,y9,y8,y1,y0],y14::q0c,[yn,y8,y1,yf,y0,y4],[y8,y1,y0,y2B,y4,y7],[yn,y8,y1,y0s,y0,y4],[yn,y3O,y1,y0,y4],[yn,y8,y1,y2C,y0,y4],[y1,y3,y0,yx,y1D,y4],[y1,y3,yf,y2,y0F,y4],y3P::q6,y1::y3::y3Q::qa,[y1,y3,y3R,y2,yT,y4],[y1,y3,y0,y2,y3S,y4],[y0K,y2D,y3,y2,y4]]
def r_x_5:=t16 r_d_5
def r_d_6_0:=[ya::y8::q03,[ya,y3,y0,y2,y0k,y6,y4],[y1,y3,yf,y0,y2,y0k,y4],y9::y15::q0w,ya::y8::qX,[ya,y3,y0,y2,y6,y4,yl],y04::ya::qj,[y9,y8,y1,y0,y2,y4,yl],y04::q0y,[y1,y3,y0,y5,y2,y2E,y4],[y1,y3,yf,y0,y2,y4,yl],[y1,y3,y0,y2,y1C,y4],ya::y8::qw,ya::y3::q0J,y11::ya::y3::qW,[ya,y3,y0,y5,y0D,y2,yl],y04::ya::y3::qw,[y8,y1,y0,yL,y2,yl],y9::y8::y1::qW,y8::y1::y12::qw,y8::y1::q0J,y11::y8::y1::qW,[y8,y1,y0,y5,y0D,yl],[y04,y8,y1,y0,y5,yl],[y9,y1,y3,y0,y0D,y2,yl],y1::yV::qw,[y1,y3,y0,y5,y2,y2E,yl],y04::y1::y3::y12::qd,y1::y3::yf::qW,[y1,y3,y0,y2,y1C,yl],y1::y3::y2A::qW,[y1,y3,y0,y2,y2z,yl],ya::y8::y2F::q0,ya::y8::yi::qB,ya::yi::qA,y0e::ya::yi::q0,ya::y8::yi::qc,ya::yi::qf,yz::ya::yi::q9,ya::yi::qk,ya::yi::qp,ya::yE::yi::q0,ya::y1E::qj,y8::yi::y1::y0c::qa,y0e::y9::yi::y1::qa,y8::yi::y1::yf::qa,y9::yi::y1::q0z,y2G::qI,yi::y1::q0x,yi::y1::yf::q9,[yi,y1,y0,y2,yT,y4],y2H::y1::qq,y9::y1E::q6,[yj,ye,y8,y0,y6,y4],ye::y2I::qn,[ye,y1,y0,y2,y6,yJ],ye::y2J::y1::qa,ye::y8::y1::y0c::qa,[y9,ye,y1,y0,y2,y4,yU],y0e::y9::ye::y1::qa,ye::y8::y1::yf::qa,[y9,ye,y1,y0,y2,y7,yb],y9::ye::y1::q0z,ye::y1::q0x]
def r_d_6_1:=[ye::y1::yf::q9,[ye,y1,y0,y2,yT,y4],ye::y1::y0s::q9,y9::ye::yE::y1::qa,yn::y8::ym::y1::qx,[y1,y3,y0,y5,y2,y3T,y4],ya::q05,[yj,y3,y0,y0M,y2,y4],yj::ya::qs,[yh,yj,ya,y3,y0,y6,y4],[y1,y3,y0,y0M,y2,yc,y4],yn::ya::q0y,y1::y3::y0::y0M::qr,ya::qt,[y1,y3,y0,y0M,y2,y4,yb],ya::y06::q06,[y1,y3,yf,y0,y2,y4,y0t],yw::y1::qS,[y1,y3,yf,y0,y2,y4,y05],yK::yj::qT,[yj,y8,y1,y0,y6,y4,y7],[yz,y1,y3,y0,y2,y16,y4],[y1,y3,y0,y2,y16,y6,y4],yj::qt,yj::y1::qS,[yh,yj,y1,y3,yf,y0,y4],[yj,y1,y3,yH,y0,y6,y4],y2K::q5,[y1,y0,y0H,y5,y7,yb],y1::y0::y17::qr,[y1,y0,y2L,y5,y2,y7],[yC,y1,y0,y17,y2,y4],[yg,y1,y3,y3U,y2,y4],[yg,y1,y3,y17,y2,y4],y1::y0::y2M::qr,[y1,y0,y2N,y5,y2,y7],yr::y1::qf,yz::yr::q0w,yr::y1::qk,yr::y1::qs,y9::yr::q9,yg::yr::q5,yq::yr::qq,yr::yR::q5,yr::qf,yz::yr::q9,yr::qk,yr::y3::yf::qa,yr::qs,yr::qQ,[y1,y0d,y2,y6,y4,y7],yz::y1::y0d::qr,[y1,y0d,y5,y2,y7,yb],[y1,y3,y0d,y6,y4,yb],[y0l,y1,y3,y2,yI,y4],[y1,y3,y0,y2,yI,y4,yJ],[y1,y3,yf,y0,y2,y4,yJ],[y1,y3,y0,y2,yI,yJ],[y1,y13,y0,y3V,y5,y2,yJ],[y1,y3,y13,y0,y2,y6,yJ],[y1,y3,yf,y0,y2,yJ],y9::y1F::y1::qa,yK::y9::y1::yo::qa,yK::yg::y1::yo::qx]
def r_d_6_2:=[y1G::qn,y1::yo::q0E,y1::yo::y0::y0E::qr,y2J::q0w,y1::yo::yf::q9,[y1,yo,y0,y6,y7,yb],y1::yo::yN::qq,yn::q0y,y1::yo::qS,yK::y9::q0c,[y9,y1,y3,y0,yx,yc,y4],yK::qu,yK::q08,[y3,yf,y0,y1H,y2,yc,y4],y0K::y3::yf::q0g,[y1,y3,yf,y0,y2,y4,y0f],yK::qe,[y9,y8,y1,y0,y2,y4,y0m],[y1,y3,y0,y2,yI,y4,y0m],[y1,y3,yf,y0,y2,y4,y0m],[y1,y3,yf,y0,y3W,y2,y4],yy::y1::qS,[yh,yy,y1,y3,yf,y0,y4],[yy,yE,y1,y0,y6,y4],y0g::y1::y0::yL::qr,y0g::y1::qf,yz::y0g::q0w,y1::y0::y0N::yL::qr,[y1,y3,y0c,y0N,y2,y4],[y1,y3,y0c,y0,y2,y4,yU],y8::yP::y1::qB,y8::y1::y0c::q9,[yn,y8,y1,y0,yL,y4],y8::y0O::y1::qB,yC::y8::y1::y0c::qa,y8::y1::y2O::qq,[y1,y3,yf,y0,y2,y4,yU],yz::y8::yP::y1::qa,[y8,yP,y1,y0,y5,yx,y4],yn::y8::yP::y1::qx,y8::yP::y1::qc,y8::y2P::q0w,y8::y1::q0E,y8::y1::y0::y0E::qr,[yq,y9,y8,y1,y0,y2,y7],[y9,y8,y1,y0,yx,y4,y7],[yn,y9,y8,y1,y0,y4,y7],[yn,y9,y8,y1,y0,y4],[y8,y1,y0,yk,y6,y4,y7],yq::yn::y8::y1::qC,y1::y0::y3X::q0F,yn::y8::y1::yR::qx,yz::yX::q0c,yn::yX::q0y,y8::y1::yf::q9,[yn,y8,y1,y0,y6,y4],y8::y1::y0s::q9,[yn,yz,y8,y1,y0,y4],y8::y1::yN::qq,yn::y1G::y1::qx,y8::y1G::y1::qx,[y2Q,yn,y8,y1,y0,y4],y8::y0O::y1::qc,yC::y8::y1::yf::qa]
def r_d_6_3:=[yP::qt,[yP,y1,y3,y0,y2,y0P,y4],[y1,y3,y0,y2,y2R,y4,y7],[y1,y3,y0,y2,y2R,y4],[y1,y3,y0,y2,y1D,y4,y7],[y1,y3,y0,y0E,yx,y2,y4],[yn,y1,y3,y0,y0E,y2,y4],yq::yn::y9::qm,[y1,y3,yf,y2,yk,y4,y7],[y1,y3,y0,y2,y0F,y6,y4],[y1,y3,y0,y2,yk,yT,y4],[yz,y1,y3,y0,y2,y0F,y4],[y3Y,y1,y3,y0,y2,y0F,y4],[y1,y3,y0,y5,y2,y0L,y2S],[y1,y3,y0,y5,yx,y1I,y4],[y1,y3,y0,y5,yx,y2T,y4],y1::y3::y3Z::q9,yX::y1::y3::yf::qr,yX::qt,[yX,y1,y3,y0s,y2,y4],[yX,y1,y3,y0,y2,y0P,y4],y14::q00,y14::q6,[y1,y3,yf,y0,y2,y7,yb],yn::qe,[y1,y3,y0,y2,yT,yb],y40::qt,[y1,y3,y0,y2,yT,y41,y4],[y1,y3,y0,y2,y2B,y4,y7],y1::y3::y0s::q0z,yn::y1::y3::y0s::qa,[y1,y3,y0,yx,y0P,y4],[yn,y1,y3,y0,y0P,y4],yn::y1::y3::y2C::qa,[y1,y3,yf,y0,y2,y0Q,y4],[y1,y3,yH,y0,y2,yI,y4],yq::y9::yE::qm,y1J::q0G,y1J::y1::y18::y3::qa,y42::y19::q07,[y3,yf,y1H,y2,yk,y4],[y0K,y3,yf,y2,yk,y4],[y1,y3,yf,y2U,y2,yk,y4],[y1,y3,yH,y0,yk,y6,y4],yg::y2D::q07,y0R::y19::q07,[y1,y3,yf,y0,y2,y43,y4],yE::qe,[y1a,y1,y3,yf,y2,y4,yb],y1::y3::yH::yf::qa,y1b::yE::qj,y06::y1::y3::y1K::qa,[y1,y3,y1K,y1c,y2,y4]]
def r_d_6:=((r_d_6_0++r_d_6_1)++(r_d_6_2++r_d_6_3))
def r_x_6:=t16 r_d_6
def r_d_7_0:=[ya::y3::q03,y8::y1::q03,[y9,y1,y3,y0,y2,y0k,y4],[y1,y3,y0,y2,y0k,y6,y4],y15::qI,y9::y15::q6,ya::y3::qX,y8::y1::qX,[y9,y1,y3,y0,y2,y4,yl],yg::y1::y3::qX,[y1,y3,y0,y2,y6,y4,yl],y04::q1,ya::y3::qw,y8::y1::qw,y9::y1::y3::qW,y1::y3::yA::qw,yg::y1::y3::qw,y1::y3::y12::qw,y1::y3::q0J,y11::y1::y3::qW,[y1,y3,y0,y5,y0D,y2,yl],y04::y1::y3::qw,ya::y8::yi::q0,ya::yi::q5,ya::yi::y3::qc,ya::yi::q7,yh::ya::yi::qj,yF::yi::y1::y0::qO,yh::yF::yi::qn,y8::y1::y2F::q0,y8::yi::y1::qB,yi::y1::qA,y0e::yi::qn,y9::y8::yi::y1::qa,y8::yi::y1::qc,y9::yi::q0w,yg::yi::qI,yq::yi::y1::qq,yi::y1::yR::q5,yi::y1::qf,yz::yi::q0w,yi::y1::qk,yi::y1::qp,yh::y9::yi::q6,y1::y3::y0::y44::qg,y2G::q1,yi::y1::yV::q0,yi::qe,y2H::q1,yE::yi::qn,y1E::q1,[y8,y1,y0,y5,y2,y1L,y4],[y1,y3,y0,y2,y1L,y6,y4],y1::y2V::q5,[y8,y1,y0,y5,y2,y4,y1M],[y1,y3,y0,y2,y6,y4,y1M],y45::q1,yj::ye::y8::q0,yj::ye::q5,yj::ye::y3::qc,ye::y1d::qn,[ye,y1,y0,y5,y2,y4,y2W],ye::y1::yO::y0::qO,yh::ye::y1::yO::q0]
def r_d_7_1:=[ye::y0l::y1::qg,[ye,y1,y0,y5,y2,y4,yJ],[ye,y1,y0,y5,y2,yJ],ye::y1::yo::qc,ye::y8::y1::y1e::q0,ye::y8::y1::qB,ye::y1::qA,y0e::ye::qn,y9::ye::q0c,yg::ye::y8::qn,ye::y8::y1::qc,y9::ye::q0w,yg::ye::qI,yq::ye::y1::qq,ye::y1::yR::q5,ye::y1::qf,yz::ye::q0w,ye::y1::qk,ye::y1::qp,[ye,y1,y0,y5,y1N,y2,y4],yC::ye::y1::qc,y9::ye::qU,yh::y9::ye::q6,ye::y1::yV::q0,ye::qe,ye::yE::qn,y1::y3::y0y::qc,yY::qj,[y1,y3,y0,y2,y1z,y6,y4],y8::ym::y1::q8,ym::qY,ym::y1::y3::qR,yK::ym::q1,y8::ym::y1::y3::qB,ym::y1::y3::qA,y0e::ym::q1,y8::ym::qI,y8::ym::q4,ym::y1::y3::qk,ym::q0A,yn::ym::q1,yE::ym::q1,yh::ym::qD,ym::qz,y46::q1,[y1,y3,y0,y5,y2,y0Z,y4,y7],yh::q0h,y1::y3::y0::y47::qg,ya::qN,yj::ya::y3::qc,yj::ya::q7,yh::yj::ya::qj,y00::ya::y3::qc,ya::y8::y1::q8,ya::qY,ya::y1::y3::qR,yK::ya::q1,ya::y8::y1::y3::qB,ya::y1::y3::qA,y0e::ya::q1,ya::y8::qI,ya::y8::q4,y1::y3::y0::y48::q0F,ya::q0B]
def r_d_7_2:=[yz::ya::q00,ya::y1::y3::qk,ya::q0A,yn::ya::q1,[y1,y3,y0,y0M,y2,y4],ya::qE,yh::ya::q4,y1::y3::y0::y49::qO,ya::yE::q1,ya::y1::y3::yN::qO,yh::ya::qD,yh::y4a::q1,yh::ya::y06::qj,ya::qz,yh::ya::y1::q06,y1::y3::y2X::qc,[y1,y3,y0,y1s,y2,y4,y0t],y4b::q1,[y9,y1,y3,y0,y2,y4,y0t],yg::qV,[y1,y3,y0,y2,y6,y4,y0t],yw::q09,y4c::q1,y9::yw::qU,[yg,yw,y1,y3,y0,y5,y4,yb],yw::qe,yw::y1::qs,y1::y1f::q8,y1::y1f::q5,y1::y3::y1f::qc,yj::y1::q05,[yj,y4d,y1,y3,y0,y2,y4,y05],y4e::q1,[y9,y1,y3,y0,y2,y4,y05],yg::y1::qN,y1::q05,yj::q09,yK::yj::q1,yj::y8::qI,yj::y8::qT,[y1,y3,y0,y5,y2,y16,y4,y7],[y1,y3,y0,y5,y2,y16,y4],yj::q0B,yj::yz::q00,yh::yj::q0i,yj::q0j,[yj,y1,y3,yA,y0,y5,y4,yb],yj::q0k,yh::yj::yg::q01,yq::yj::qD,yj::qe,yj::y1::qs,yh::yj::qT,yj::qz,y30::q1,y30::qn,[y1,y3,y0,y5,y2,y4f,y4],y00::qe,y0U::qy,yh::y0U::q1,[y9,y1,y3,y0,y2,y1g,y4],[y1,y3,y0,y2,y1g,y6,y4],[y1,y3,y0,y1g,y6,y4],y9::y1d::q6]
def r_d_7_3:=[y1d::qT,y2I::q1,y1::y4g::qj,y0V::q4,[y1,y3,y0,y0H,y5,yc,y4],[y0u,y1,y3,y0,y5,yc,y4],y0u::y8::q01,yg::y1::yt::q0F,y1::yR::yt::q0F,y1::y0::y0H::q0F,[y1,y0,yt,y2,y6,y4,y7],yz::y1::y0::yt::qr,[y1,y0,yt,y5,y2,y7,yb],yC::yg::y1::yt::qg,yC::y1::y0::y0H::qg,[yC,y1,y0,yt,y2,y6,y4],yg::y1::y3::y4h::qg,[y0R,yg,y1,y3,yt,y2,y4],[yg,y1,y3,yt,y2,y6,y4],y2K::qj,[y1,y3,y0,y0H,y5,y4,yb],y4i::y0u::q6,y0u::q4,[y0u,y1,y3,y0,y5,y4,yb],yh::y0u::q01,y31::q4,[y1,y3,y0,y17,y2,y4],y1::y3::y0::y2L::qg,y1::y3::y0h::yt::qg,y1::y3::y0::y4j::qg,y1m::q4,[y1,y3,y0,y2,y1O,y6,y4],[y1,y3,y0,y2,y1O,y4k,y4],y1::y0::y32::q0F,[y1,y3,y0,y2,y6,y4,y1h],[y1,y3,y0,y2,y6,y1h],yB::y1::qf,yz::yB::q0w,yB::y1::qk,[y1,y3,y0,y2M,y2,y4],y1::y3::y0::y2N::qg,yB::y1::y3::yN::qg,y4l::q1,yW::qy,yh::yW::q1,yW::y3::q8,y8::yW::qj,yW::y3::q5,y9::yW::y3::qa,yW::y3::qc,yW::q7,yh::yW::qj,[y1,y3,y0,y2,y33,y6,y4],[y1,y3,y0,y5,y2,y4m],[yF,y1,y3,y2,yk,y6,y4],yr::qI,yr::q4,yr::qy,yr::q5,y9::yr::y3::qa,yg::yr::qj,yq::yr::qj,yr::y3::qc,yr::q7]
def r_d_7_4:=[y1::y0d::q0F,[y1,y3,y0d,y2,y6,y4],y1::y3::y0d::qO,y9::y0l::q07,y4n::y0l::q07,[y0l,y1,y3,y2,y6,y4],y0l::y1::y3::qO,[y9,y1,y3,y0,y2,y4,yJ],yg::q0r,[y1,y3,y0,y2,y6,y4,yJ],[y9,y1,y3,y0,y2,yJ],[yg,y1,y3,y0,y5,y2,yJ],[y1,y3,y13,y0,y5,y2,yJ],[y1,y3,y0,y2,y6,yJ],y1F::y1::q8,y1F::qn,y9::y1::yo::q0g,[yg,y1,yo,y0,y5,yc,y4],y1::yo::qR,yK::y1::yo::q0,y9::y1::yo::q9,yg::y1::yo::q5,yq::y1::yo::qq,y1::yo::yR::q5,y1::yo::qf,yz::y1::yo::q9,y1::yo::qk,yn::y1::yo::q0,[y1,yo,y3,y0,y2,yI,y4],y1::yo::y3::yf::qa,y1::yo::qs,y1::yo::qQ,y8::y1i::qn,y1i::q4,y9::y8::y1::q0g,y8::y1::qR,yK::y8::qn,[y9,y1,y3,y0,y2,yc,y4,y7],y1::y3::yR::q8,[y1,y3,y0,y5,yx,yc,y4],[yn,y1,y3,y0,y5,yc,y4],[y1,y3,y0,y2,yI,yc,y4],y9::y1::y3::yA::q0g,y9::y1::y3::y0r::q0g,yq::qF,yh::qF,[y9,y1,y3,y0,y2,y4,y0f],yK::qF,yK::q0i,yY::y3::q8,y0J::y1::q8,y1::y3::y0r::q0d,[y1,y3,y0,yc,yk,y6,y4],yK::qG,y1::yV::q8,yK::yg::q1,[y1,y3,y0,y5,y2,yc,y0S],yD::q09,[y1,y3,y0r,y5,y2,y34,y4],y4o::y3::q8,[y1,y3,y0,y5,y2,yc,y4p],y1::y3::yf::q0g,[y1,y3,y0,y2,y6,y4,y0f],yK::q4]
def r_d_7_5:=[yE::y1::q8,y1::y3::yN::q8,y1::y3::y0h::q8,y4q::y3::q8,y1::y3::y35::q8,[y1,y3,y35,y5,y2,yc,y4],[y4r,y1,y3,y5,y2,yc,y4],y1::y3::y4s::q8,y8::y1P::qn,y1P::q4,y4t::qj,[y8,y1,y0,y5,y2,y4,y0m],[y9,y1,y3,y0,y2,y4,y0m],yg::q0l,[y1,y3,y0,y2,y6,y4,y0m],yy::y9::q0c,yy::qu,yh::yy::q0i,yy::y1::yV::q0,yh::yy::yg::q01,yy::qe,yy::y1::qs,yh::yy::qT,yy::yE::qn,yy::y1::qQ,yy::q04,y0g::y1::y3::qB,y8::y0g::qI,y0g::qI,y0g::q4,[y1,y3,y0,y0N,yL,y2,y4],y8::y1::y0::y0N::q0F,y8::y1::y1e::q5,[y1,y3,y0,yL,y2,y4,yU],y8::y1::y0::yL::qr,yC::y8::y1::qB,y8::y1::y3::y0c::qa,[y8,y1,y0,y5,y2,yU,y7],y8::y1::y3::y2O::q0,[y9,y1,y3,y0,y2,y4,yU],[y1,y3,y0,y2,y6,y4,yU],y0e::q0i,y9::y8::q00,y8::q0H,yn::y8::q01,y8::yP::qI,y8::yP::qn,y9::y8::q0w,[y8,y1,y0,y5,y2,yk,y4,y7],yg::y8::qI,yq::y8::y1::qq,y8::y1::yR::q5,yX::y8::qI,y8::y1::qf,yz::y8::q0w,y8::y1::qk,[y8,y1,y0,y5,yx,y4,y7],yn::y8::qn,[yn,y8,y1,y0,y5,y4,y7],yn::q0y,y8::y4u::qn,y8::y0O::qn,[y8,y1,y0,y5,y2,y0Q,y4],yC::y9::q0c]
def r_d_7_6:=[yC::y8::y1::qc,y8::y2P::q6,y8::qu,yq::y9::y8::q6,y8::q08,y8::qe,y8::y1::qQ,yP::q0B,yz::yP::q6,yP::q0A,yn::yP::q1,[y1,y3,y0,y5,y2,y4v,y4],yP::q4,y1::y3::q0E,y1::y3::y0::y0E::qr,[yq,y9,y1,y3,y0,y2,y7],[y9,y1,y3,y0,y2,y7,yb],y9::y1::y3::y0::yx::qr,y9::y1::y3::q0z,yn::y9::q00,yn::q0i,yY::y3::q5,y1::y0::y01::q0F,y4w::q1,y0J::qI,[y1,y3,y0,y2,yk,y6,y4,y7],[yz,y1,y3,y0,y2,yk,y4,y7],[y1,y3,y0,y5,y2,y0F,y4,y7],[y1,y3,y0,y5,y2,y0F,y4],y1::yV::q5,[y1,y3,y0,y5,y2,y0L,y4,y7],y1::y3::q0x,y1::y3::y0::y4x::qg,yD::y1::y3::yR::qg,[y1,y3,y0,y5,y2,y1Q,y7],[yq,y1,y3,y0,y2,y6,y7],yq::yn::q2,[y1,y3,y0,y5,y2,y1I,y4,y7],y1::y3::yR::qp,yn::q0H,[y1,y3,y0,y5,y2,y1I,y4],[y1,y3,yR,y0,y5,y2,yb],[y1,y3,y0,y5,y2,y2T,y4,y7],yX::q0B,yz::yX::q6,yX::q0A,yn::yX::q1,y1::y3::yf::q9,[y1,y3,y0,y2,y6,y7,yb],yn::q4,[y1,y3,y0,y2,yT,y4,y7],qt,y1::y3::y0s::q9,[y1,y3,y0,y2,y0P,y4,y7],yz::y1::y3::q0z,yn::yz::q6,y1::y3::yN::qq,y2Q::yn::q6,y0O::q4,y4y::qj,[y9,y1,y3,y0,y2,y0Q,y4],[y1,y3,y0,y2,y0Q,y6,y4],[y9,y1,y3,y0,y1N,y2,y4],yC::qu]
def r_d_7_7:=[y1::y3::y4z::q0,yC::y1::y0::y01::qg,y4A::q1,yC::y1::yV::q0,yC::qe,[y1,y3,y0,y2,yI,y4,yb],yh::qu,y9::yY::y3::qa,[y9,y1,y3,y0,y01,y2,y4],y9::q0I,[yq,y9,y1,y3,y0,y2,yb],y9::y0v::qU,y9::yE::q6,[yh,y9,y1,y3,y0,y2,yb],yh::y1J::q6,yh::y9::y06::q6,yh::y9::q0G,y9::q0G,yh::y9::y1::y18::y3::qa,y3::y0::y36::y01::qg,yY::qy,yY::y3::y0::y01::qg,[yY,y3,y0,y1R,y2,y4],yY::y3::qc,yY::q7,yg::y1::y3::y01::qg,[y1,y3,y0,y01,y1R,y2,y4],y1::y3::y01::q0d,[y1,y3,y0,y01,y2,y6,y4],y19::q0C,y0C::q4,y0J::q4,[y1,y3,yf,y2,yk,y4],[y1,y3,y0,yk,y6,y4,yb],yh::q08,y37::q4,y1::y3::yN::q0d,y1::y3::yH::y0::q0d,y1S::qy,yh::y1S::q1,y0R::q0I,y4B::q0I,y1::y3::yV::qc,[yg,y1,y3,y0,y5,y2,y2S],[yg,y1,y3,yf,y2,y4],y0R::yg::yD::q07,yg::y19::q0C,yg::y1::y3::y1T::qg,yg::qz,y1x::q4,y1::y3::y1T::qc,[y1,y3,y0,y2,y6,y4,y0S],[y1,y3,y0,y2,y6,y0S],yD::y1::qs,[y1,y3,y0,y2,y4C,y4],[y1,y3,y0,y5,y2,y4D,y4],y1::y3::y4E::q0,y4F::q1,y1::y3::y1U::qc,[y1,y3,y1U,y0,y5,y2,yb],y4G::q1,[y1,y3,y0,y2,y1Q,y6,y4],[y1,y3,y0,y5,y2,y4H,y4],[yq,y1,y3,y0,y2,y6,yb]]
def r_d_7_8:=[yq::yE::q2,[y3,yf,y0,y1H,y2,y4],y0K::y3::yf::qa,[y1,y3,yf,y0,y2U,y2,y4],y4I::qe,[y1,y3,yf,y0,y2,y4,yb],yh::qe,y0v::qE,y0v::q4,yE::q4,y1a::qE,y06::q4,y1::y3::yH::qc,yE::y0v::q1,y0v::y1::qQ,y1::y38::qQ,yE::y1::qQ,y1a::yE::q1,y1b::qy,y1b::q7,y1b::qj,[y1,y3,yH,y0,y5,y2,yb],[y1,y3,y0h,y0,y5,y2,yb],y06::qz,y06::q04,y06::y1::q06,y1::y3::yH::y0::y1c::qg,y1::y3::yH::y0h::q0,[y1,y3,yH,y0,y0G,y2,y4],y1::y18::y3::y0h::q0,[y1,y3,y0,y1c,y0G,y2,y4],yh::y4J::q1,yh::y1::y3::y1K::qa]
def r_d_7:=(((r_d_7_0++r_d_7_1)++(r_d_7_2++r_d_7_3))++((r_d_7_4++r_d_7_5)++(r_d_7_6++(r_d_7_7++r_d_7_8))))
def r_x_7:=t16 r_d_7
def r_d_8_0:=[y4K::q1,y1::y3::q03,y15::q1,y1::y3::qX,y1::y3::qw,ya::yi::qj,yF::yi::qn,y8::yi::qn,yi::qI,y9::yi::q6,yi::qv,yg::yi::q1,yq::yi::q1,yi::q4,yi::qy,yh::yi::q1,y1::y3::y1o::q0,[y1,y3,y0,y5,y2,y1L,y4],y1::y3::y2V::q0,[y1,y3,y0,y5,y2,y4,y1M],yj::ye::qj,ye::y1::yO::q0,ye::yF::qn,ye::y1::yo::q0,ye::qi,ye::y8::q1,ye::y8::qn,ye::qo,ye::qI,yC::ye::qn,y9::ye::q6,ye::qv,yg::ye::q1,yq::ye::q1,ye::q4,ye::qy,yh::ye::q1,y1::y3::y0y::q0,y4L::q1,[y1,y3,y0,y5,y2,y1z,y4],y4M::q1,y4N::q1,[y1,y3,y0,y5,y2,y4,y4O],ym::qi,y8::ym::q1,ym::qo,y9::ym::q6,ym::q4,ym::qy,yh::ym::q1,y1::y3::y1X::q0,q0h,y1::y3::y0::y2f::qg,[y1,y3,y0,y5,y2,y4,y4P],yj::ya::qj,y00::ya::qj,ya::qi,ya::y8::q1,ya::qo,ya::q4,ya::qy,yh::ya::q1,yj::yw::qj,y1::y3::y2X::q0]
def r_d_8_1:=[y4Q::q1,[yw,y1,y3,y0,y1s,y2,y4],yw::qV,qV,yw::qi,yw::qo,y9::yw::q6,yw::y1::y3::yA::qx,yg::yw::q1,yg::yw::q01,yq::yw::q1,yw::q4,yw::qy,y1::y3::y1f::q0,y1::y3::y4R::q0,yj::y1::qN,y1::qN,yj::qi,yj::y8::q1,yj::qo,yj::q0i,yj::qv,yj::y1::y3::yA::qx,yj::yg::q1,yj::yg::q01,yq::yj::q1,yj::q4,yj::qy,yh::yj::q1,y1::y3::y4S::q0,y1::y3::y4T::q0,[y1,y3,y0,y5,y2,y4U,y4],[y1,y3,y0,y5,y4V,y2,y4],y00::qi,y00::y8::q1,y00::q0i,y00::qv,y00::yg::q1,y00::yq::q2,y00::q4,y0U::q1,[y1,y3,y0,y5,y2,y1g,y4],y1d::q1,[y1,y3,y0,y5,y2,y4,y2W],y9::y1::yO::y3::qa,y1::yO::y3::qc,y1::yO::q7,yh::y1::yO::qj,y0V::q1,[y1,y3,y0,yt,y5,y2,yc,y4],y8::q0a,y1::y3::y0::yt::q0F,y1::y0::yt::q0F,yC::y1::y0::yt::qg,yg::y1::y3::yt::qg,y1::y3::y0::y0H::qg,y0u::q1,y31::q1,[y1,y3,y0,yt,y2,y6,y4],y1::y3::y0::yt::qO,yh::q0a,y1m::q1,[y1,y3,y0,y5,y2,y1O,y4],y1::y3::y0::y32::qg]
def r_d_8_2:=[[y1,y3,y0,y5,y2,y4,y1h],[y1,y3,y0,y5,y2,y1h],yB::qI,yB::q4,yB::qy,yh::yB::q1,yW::q1,yW::qj,[y1,y3,y0,y5,y2,y33,y4],y1::y3::y4W::q0,[y1,y3,y0,y5,y2,y4,y4X],yF::qi,yF::y8::q1,yF::qo,y9::yF::q6,yF::y1::y3::q0d,yg::yF::q0C,yF::q4,yF::qy,yh::yF::q1,yr::q1,yr::qj,y1::y3::y0d::qg,y0l::q1,y0l::q0C,q0r,[y1,y3,y0,y5,y2,yJ],y1::yo::q8,y1::yo::q5,y9::y1::yo::y3::qa,yg::y1::yo::qj,yq::y1::yo::qj,y1::yo::y3::qc,y1::yo::q7,y1i::qi,y1i::q1,y4Y::qi,y8::qi,y8::y1::q8,[y1,y3,y0,y5,y2,yc,y4,y7],qF,y1::y3::yA::q8,[y1,y3,y0,y5,y2,yc,yk,y4],yg::qi,yD::qi,y1::y3::y0r::q8,y1::y3::y0r::q0,[y1,y3,y0,y5,y2,yc,y34,y4],y2n::qi,y4Z::qi,[y1,y3,y0,y5,y2,yc,y4,y1j],yq::qi,qY,[y1,y3,y0,y5,y2,yc,y4,yb],yh::qi,[y1,y3,y0,y5,y2,yc,y4,y0f],y1::y3::qR,yK::qi,yK::q1,y1P::q1,y1::y3::y50::q0,q0l,yy::y8::qn,yy::q0i]
def r_d_8_3:=[yy::qv,yy::yg::q1,yq::yy::q1,yy::q4,yy::qy,yh::yy::q1,y8::y0g::q1,y0g::q1,y8::y1::y3::y0::y0N::qg,y8::y1::y1e::qj,y1::y1e::qj,y8::y1::y3::qB,y8::y1::y3::qA,y1::y3::qA,y0e::q1,y8::qo,y8::qI,yC::y8::qn,y9::y8::q6,y8::qG,yg::y8::q1,y8::q0m,yq::y8::q1,y8::q4,y8::qy,yP::qo,yP::q1,y9::q00,y1::y3::yA::q5,[y1,y3,y0,y5,y2,yk,y4,y7],yg::qo,yD::qo,yq::y1::y3::qq,y1::y3::yR::q5,q0H,yX::qo,q0B,yz::q00,y1::y3::qk,y1::y3::y0::y5::yx::qr,q0A,yn::qo,yn::q1,y0O::q1,y1::y3::y51::q0,[y1,y3,y0,y5,y2,y0Q,y4],[y1,y3,y0,y5,y1N,y2,y4],yC::q0i,yC::qv,yC::yg::q1,yC::q4,qu,y9::y1::y3::yA::qa,yg::q0i,yq::q0i,y9::qU,yh::q0i,y3::yA::y0::y36::qg,yY::q1,yY::y3::yA::q0,yY::qj,y1::y3::yA::y0::y01::qg,y1::y3::y0::y01::qg,y52::qv]
def r_d_8_4:=[yg::y1::y3::yA::qg,[y1,y3,yA,y0,y1R,y2,y4],q0j,y1::y3::yA::q0d,y1::y3::yA::qc,y1::y3::yA::y0::qO,y0C::q1,y0J::q1,[y1,y3,y0,y2,yk,y6,y4],[y1,y3,y0,y5,y2,yk,y4,yb],yh::qG,y37::q1,y1S::q1,yg::y1::y3::yV::q0,y1::y3::yV::q0,yg::y1::y53::qj,y0R::yg::q6,q0k,yg::yD::q0C,yg::q4,yg::qy,yh::yg::q1,y1x::q1,y1::y3::y1T::q0,[y1,y3,y0,y5,y2,y4,y0S],[y1,y3,y0,y5,y2,y0S],yD::q4,yD::qy,y54::q1,y55::q1,[y1,y3,y0,y2,y6,y4,y1j],[y1,y3,y0,y5,y56,y2,y4],y57::q1,y58::q1,y1::y3::y1U::q0,[y1,y3,y0,y5,y2,y1Q,y4],[y1,y3,y0,y5,y59,y2,y4],yq::q4,yq::qD,qe,qE,yh::q4,y0v::qy,y0v::q1,y1::y38::q7,yE::qy,yE::q1,y1::y3::yN::y0::qO,y1::qQ,y1a::qy,yh::qD,yh::y06::q1,y06::q1,yh::qz,qz,yh::y1::y18::qj,yh::y1::y3::y0::y1c::qg,yh::q04,q04,yh::y1::q06]
def r_d_8:=((r_d_8_0++r_d_8_1)++(r_d_8_2++(r_d_8_3++r_d_8_4)))
def r_x_8:=t16 r_d_8
def r_d_9:=[yi::q1,ye::q1,ym::q1,ya::q1,yw::q1,yj::q1,y00::q1,y1::yO::qj,q0a,yB::q1,yF::q1,y1::yo::qj,qi,yy::q1,y8::q1,qo,yC::q1,q0i,qv,qG,yg::q1,yD::q1,q0m,yq::q1,q4,qy,yh::q1]
def r_x_9:=t16 r_d_9
def r_d_10:=[q1]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem r_L:Lw true r_R r_T 11:=by
  have z:∀ s∈r_Z,SP true r_R r_T s:=zS 9 r_B s3_B s3_L (zS 4 r_B s1_B s1_L (zS 1 r_B s2_B s2_L (zS 32 r_B s0_B s0_L (zS 1 r_B s10_B s10_L (zS 24 r_B s0_B s0_L (zS 8 r_B s14_B s14_L (zS 5 r_B s1_B s1_L (zS 32 r_B s0_B s0_L (zS 5 r_B s1_B s1_L (zS 0 r_B s15_B s15_L (zS 0 r_B s18_B s18_L (zS 32 r_B s19_B s19_L (zS 34 r_B s0_B s0_L (zS 4 r_B s1_B s1_L (zS 0 r_B s13_B s13_L (zS 0 r_B s4_B s4_L (zS 0 r_B s17_B s17_L (zS 16 r_B s0_B s0_L (zS 0 r_B s23_B s23_L (zS 8 r_B s13_B s13_L (zS 0 r_B s24_B s24_L (zS 9 r_B s2_B s2_L (zS 4 r_B s20_B s20_L (zS 9 r_B s1_B s1_L (zS 8 r_B s25_B s25_L (zE 1 2 r_B s26_B s26_L (zS 8 r_B s29_B s29_L (zE 0 1 r_B s31_B s31_L (zS 33 r_B s4_B s4_L (zE 0 5 r_B s36_B s36_L (zE 2 5 r_B s38_B s38_L (zN))))))))))))))))))))))))))))))))
  have tp:TP true r_R r_T r_t:=mTP2 z
  have c:=mDC2 r_B tp 242 35184372088831 19 45 35184372088832 (oL [35184372088833,1073741824,32768,35184372088833,1073741824,32768,35184372088833,1073741824,32768,35184372088833,1073741824,32768,35184372088833,1073741824]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) r_PM r_QM r_C16 r_K16
  have l4:=lSF2 r_d_4 0 [] (dH r_P 0 0 []) c (LN0 true r_T 3)
  have n4:1=r_d_4.length:=rfl
  have l5:=lSF2 r_d_5 1 r_x_4 (dH r_P 50 85 [0xb1344c3b50fd006c3b52b14c0f08f082001b4f08c0a200b2c1c1f08afd00edd2dd22dd22dd20dd02dd4b1]) c l4 n4
  have n5:45=r_d_5.length:=rfl
  have l6_0:=lSF2 r_d_6_0 45 r_x_5 (dH r_P 347 93 [0x3af094224c1f08993f0820e7f4bf08b72fd0140b133fd0154f364b24a44030e0b1c3c3b5b5f37b513b5b5f15b5b5f1cf16f1db1b144b2f15b2be4433f1ebe4e1,0xf38be33b1b1cdf1cbecdf1634be3bc13bef1db5c300c3f37f4cc3c3b50c300b5c3e1b5b5c3c3b523c3b5f1f220c3b5fd019b5c3f4d0e0c3b7c3f15c3c3b5b5f1,0x7c3b5c30e0c30c3c3f200c3c3b500c3f1c0e1c30e0fd01af16daf1f0edf4bf1db72f4d0e03b1f1f4e023c3442442b13253fd01dfd01ef4d044b14fd0154b1b2f,0x17b1b1234f4e244b2bef1e00440300b1b14e1b4f204b4b1b1243b44b4bef380e020044b1b10e03f3743f15f214141cc44f4ccab534f17cab524aafd0154e00be,0xbef21440e0b10b1b420e3b13b5e02b5b1b5b52327b5b50022b2b2b7b7b5b52b50b5442b544b5b1434b5b511b114]) c l5 n5
  have l6_1:=lSF2 r_d_6_1 45 r_x_5 (dH r_P 355 6 [0xa4e100be74477beb14e0b1b134a66a644c4c48c422b70dd644f6e44f2144a20b4c74aac74fd0264a4ab5b1732a4c744a00c1e10e1c10e7550e7ae07aa7a7a7c0,0x7aab2552275117e1b2a2e162b32e072720aa0020e3b42040e4c0f390c0101f39f39c01c1c022c0c11c0c012e1b4c0202100c020e2110e3b4c0c00e0c0f22c0c0,0xc000f3a0e220e1c0b40020c000c0c00e31b4202f23020f3a0e220e3a6b2e1f22b22e0322c0c0f3bc200f3a0e1f3b2c0020230013f23b40ae100b400f120e22,0xe1f13b40020b400cdf130e31b42025020f120e220e5f120e1a2a02023004e1332244fd02ab24a2fd02bf6f2b72e01ba0b2c47020f24b2e0c4b2b2c2b22e3f24,11673890]) c l5 n5
  have l6_2:=lSF2 r_d_6_2 45 r_x_5 (dH r_P 256 61 [0xe7b4202fd02e0e0c1c1bdb3c1e0b3f25020e0b2b5b5c90e4f22ae0f26fd02af1800f390f3a0af120e020e1f18200f23155b40e3b72dd0f3baaf18fd02a0b4b2,0xc46424f4ffd0314aa4b42c034f19d54aaf27d50e0720f272dd0c0e0dec0b2c4b1b1c2224c022bd4b2c3deb3dedebdfa80e22fa82dd02e0c3d72bd4ac3003b5c3,0xb52e1c922c1b3f502c1af3c22f502e4b7ddf3cde0dd0e3fd036f3cc00b72dd0de02b70ddae0def28bdf1a00b5b50e02f1a2dd0f13b3f29debdf100e32f10dd02,0x2c3d70020e8b42fd0370e120e7b42fd03702020f2a2f2b002002dd03b52e0]) c l5 n5
  have l6_3:=lSF2 r_d_6_3 45 r_x_5 (dH r_P 204 52 [0x703c1e1442b122f25f2c2beb1be3f2cc5c5b33b1f5023af3cb3f2d2f2d22dab132daf3db1332424b344be40b3cdb4c0b444b4b42f510b34b1422b1b1f26f28,0x44f182c7c74b2a3242f1ad507020020c7c7020e0c2fa9b84f2922b4da2f524b4b332f10d50b40e1b1002d5020b33242f2bd5a2242622aa6a8ab1b144ae14486f,0x3e44b3600b4fd03a2262e042622b2423af272bdc742ab4e1a4c0]) c l5 n5
  have l6:=(LNa (LNa l6_0 l6_1) (LNa l6_2 l6_3))
  have n6:245=r_d_6.length:=by decide +kernel
  have l7_0:=lSF2 r_d_7_0 245 r_x_6 (dH r_P 1869 105 [0x1e3441e0f081e04f081144f3669933cccc0e31fd03bf08b5e1d7200b5b5002e0122b13b1322113e0b13b12e312b1224343e0c02c5200fd03cf36020b12b10e39,0xb10e02200220f3720e020b1b120e2c110e9c1c3c3fd03df15fd03e0e0c3c30e5b1326b129321223b1b13b12e0433433c02c523322f1521e13434e01f1c1e241,0x1434344f1663be3becc99cc9bcccccbcccf1d330e7f2ef1cb5c3b5c3b5b5fd040f1efd041b50b500b5c3b5c30e7f38b5b51beb416beb13b13b1be93b1366113b,0x13b13b13b11f1e212121b1c04343434352c52ce2c52331670b4be404bc404f4c42bef16beb10b1beb10b10e0be0e3b10f1fbefd04300b2800a0b40e5beb10b1b,0xe0f4db10b109003b1b130e0bc0e0433403b7b10b1930e21300faaf1d0e1f3800b72fd01e0e4343431133133134343434433431131e2f17114131331343434343,0x3bef2036be36be3bef4ef21ccccf6eb5c3c3b50b5b52b5c3f39c3b5fd0400110e1b5c3f2eb5f17c3e2b5c3b5c3b5c3b5c3b5fd040c3c3f22b50b52b5f3ab50b5,0xb5c3f23b5fd040c3b5fd040c3b5c3f3b0f120e0f24b1b11b1b1beb13b133b71b136b1be3b1be3b1363b13b13b1131b13b13b13b13b14334212e0f2221b114343,0x4343f252c523b141346b144334004004434b1beb143b733404044304340044034b11b1436442f2644014e03b7b14b1be3e0404f18443324224e033024423b141,0x346b144fd0454433414bf0414141f3a414e03b7b14b1be34240334e003043f0044f00b6f4f0b1b2b1b2b1beb2f20b10b12b1e2beb10b10b20b20b00e0f230beb,0x1b12be00b100220bef27b1b1beb2f0000b22b7b70e1befa8b10b1beb1e22b10b1beb4b1b4f50b12f3cb1be0b4b7b70b1beb1beb1bebef4eb10b12b1beb10b10c,0xd0cd0b00e0f3b00beb10bd0220f0000cd0e1f53f213b13b10e5f12daf2543433b10be30b7b10e93b1b130e0bf0e01433403b7b10b1be30e1faaf6e0e1f2400b7,0x2f4f0e644b5e3f28b544f1ab513f29f10b5b5f08b5b5f1cf17b5e1f2ab51e34e11e2a114e1f2bc1e1f2cf2dbcf3df1011b2b2b8b2e7aab2e1f36b29b2b2f16f2,0xb2e2f2ab29f2bb2e033738cccc3f2d1f5183fa931f10937cc5041344034f0035b5e10e1b5b5fd03bf280b500d720e1b1b102b5b50e2ca0e1f3900caf1af5220,0xb5070e1fd04bf290b1b10b42fd0410440e7b1b1440e4700fd04cf10b4f3e0e1b52b5e222b5b1b144232f3eb5b52b5b5f1ef22b5e100b1b1020e02b70e0cab50b,0x50e0f2300caf2ab5e1fab2b5b5c111c1b41c1beb1b1bec11e2f15c011c051a11b1e14e122f70f3e22fac01c1b4be440fd122554054e0b1b14e0b1b1044004e00,0xe14e20044050551c1fd045b4be4e2f000bea0e1be0e1bd00bef2bb1e1f71befd0430800b40e1b1b1be0fd1240e1beb400b1b1b400bef130e4bd00bef2cb1e1f0,0xf000e5750e6fd125fd04df2d0b1b10b42c70440e1b1b10e510e070e3f53f3db1b1daf70440e510e3323fd126c532f3ec5500113b10130b133440010b1440e1,0x434311003b1b1300330e33b1b13024b1433423b7b12b193e020200c03344fac212e0b5b54e1b5b52b5b57f26b5b5b12b5b1b5b544b523b500b5b52b5b2b24e08,0xb244b2ab9ab248b2f37b2c2ab2f1ff27b2b2ab34b2b24b26b2b29b2b24e1b2fabf71b22e03228b23b1b13b10e043343b1b130e030010e0300fd12500b42fd03e,0xe5b10b144b530e070e1b600fd04ff51b42fd0410e03b1b130010e0b143343b1b13003030e2100f72fa90e1b4fd1260e12e3bab5e112e0b5b57200b22b2b10b1,0x2e102b1022922b222ab22e372b1b12c00020010b00010010010e6bc001e00e1fd0510e9b5e1110e1b5b5b20b2b10b10e070e0b100b2e000a0b40e1c2b10b1003,0xb1b130e3143343b1b130e130e2120e1b5e021b52b5e32b52327b5e22f73b5b572c11b00011c1e27c1c101101e1c1e57c122c1722772e0b2b00e022022926702b,0x202e072e1f73227272623327b5e32b1b1b5447b543772b5e044b57c8b5b5001e4c144b1b1114e17c1e1775774474fad434347f003]) c l6 n6
  have l7_1:=lSF2 r_d_7_1 245 r_x_6 (dH r_P 1164 17 [0x31343113e213131313443314413434141413e2413ba4343438c838737387e1001e471e1b1b11e34477b77b7b07e31eff0ba1ef10b7b0f74b7b07b77b7b07e100,0xb2b22200b1b29b2b122b2e1c8b2cab2f54f54b27f74b2e1337744b54f004b5cab2292b100b222b2002b1b127f00b5b5b2b27722f75cacab5001122b1b1fd054f,0x55fd0557447e1117e011b177b1b17447e30077fd056f2f7e1b5cab5e0cab521b5b1b5e02b5b51b52b1b1b54413f55f2f2b53b5ca44b5b2292b100b222b2002b1,0xb1278b2b27cab077b52b52f73b5b5f76cab5b51c1c11c1beb1b1bec11e1c11c011c0c0b11e1c1b1b1c1b1b114e1f565f30f2f1e0c1c1be447fae4c141144b1b1,0x44b1b1544104e000a44c1c14e1174471c154c1c1be4e2f0000aa00bebec0b2b2c0c0b1b2be9be7b1b17b1b1befafbef00787c1c17e1b1b1be7fd133bebeb2b2b,0xefd1347beb1b1c1c100f13700c0cdcdc0c0b19be9be7b1b17b1b1bef007f007e2cdcd005500bc7711712277b1b1fd057f56c77447e1b1b17e155171170011b17,0x17b177fd058f30447e41e07e2001e1b122b11212ba11447e1117e1aab1b1b2e07b2fd059b2be00aa007b2c0c022b2b2b7b73231f561f77393113131f2fb5b54b,0x1b52144b5b52b51b5b5b1b122b544b573b577b5b57b5b2b24e0b2644b2ab9ab2486b26b2ab26ab244b2b26b2e064e1b2f76fafb29b2b23b288b21010b100220e,0xb1b1044b537722fd05af77fd0557e0ae0b1ab1b2ae40b10220c4b1b1ac000c0aa7634343e64343434433437030e53633634343434336b836030350e1ae02ab1,0x2b1220202a2a2b10a2e3a2b1b12c00023200220303134433931030202330314331039310a01f780202f6f205001413130349313023a39f783013e01303b1b134,0xe033432b19b123b70230c0002b5b5442e17212e007beb44244fd13740424abdb43b13b1004e10e14343113b1b130e030e35e144cc5115544f796cc99cc9cc541,0x3366b860b2b26e1ae09f796779906609969f57c4c46e0933f3ff400cc433883f3fa930f405aabdac0b2ae36a9ae3c0aac0ae1332c23b50202202f7ac46a2b40d,0x23434344339344334cbb402202c2b2c43f1a2b40bd3434f29434334434393bdb4f1001bdde0bdc1a1b5f580220022c2a6f6ff2ac44bc0b4be4434f000abef7b0,0xbda008f2bb26afb09]) c l6 n6
  have l7_2:=lSF2 r_d_7_2 245 r_x_6 (dH r_P 1326 96 [0xb4be3070bdcd00f00f2cbef7c9052b40c744f2d441c9da3434f3d4334931344334a392b70f19f58b24b24e0f0944f094494849499f574a4a44aa448b24b2f7ab,0x2c2af7bb2a4944944a4a4a4a48b04b7a484aafd140c2a022fd1400bda008f3fa68a080aa6b30abdc2f40cc4ccbc0334342b40bd43f51b404054cc3c7032b43f0,0x4c7bdb4304f7d303434cbb4340f000aaf7d3bdb4070b12b10e470a070e0b10b1b170e1c4c4063e0b13b10e36e006303003e0b13b10e1b103e0b1b130043343b,0x1b130e330e0b4baba0e0b4b46f03b13b13e1b13b1ba52ba2ba5543435c512b1233b4f030540414606b10b10e3fd142f03fd05f0800a0b40e1b10c20c2b10b10e,0x200b20e1f7eb1b10e0707c4c403003b1b130e0bc003433403b7b10b193b10e330c100bae00e0fb12f03af033469b2c46b2468b9a64846ab9a64844afd1426a9,0x6f09f094964c4c49946334648e06f59c20200a00f030e1b1b10e1f59f03fd05f080c2063003030202020130ba2e37c10c3c33311002c02c02bcbc3c0bae07e0c,0x3c3772e4ca2b10b12e1722a270b1202b1b12200c0c42e10c02b1bbfd063220c033b1b130043343b1b130e330e2b4ba0e156b4b46f01b1c593b1366553e0b13b1,0xba52ba2ba434322c0b1523356b4f0140b1a424f01f79606b10b10e3fb2f01800a0b40e0b100b30b3b10b1090e2220b220b12092e1c4c40b1b102e3c42c42232f,0x7f3a03270f7f210bdb5b502f412e100b50b50b22e00b10b122c42e1bbb52b52f73cac422f412c4270c0fd065f80bc03c17c17baba003b13b10bc3c0baba4343f,0x81fd0653b13b1020b122c0003700bd200f817f4122bbfb32700bd200f8037a32f012053031c834532303ac83223235f01503e1fd06669b2c46b24a6446ab9a64,0x844afb26a9696f09996f096449c4c42242334242886f82f830e1a2e3c02b122922f03f3f2e0b1b12e2f822fd066fd06682e13bb2aab1b1f84bb88bbfd063220e,0x1aab4c2c0c077f01f40c2c2f83f01703a30f8423b1b1300433430b19b103b70030e2b5ab500b5b55b520b50e55250e0b520b50b5b52b52f420b5fd06800b50e2,0xb5e62b50b50b5ab55b5b55b50b52b5a5b505b5b52f42b5fd0680b50b520e13b13b10e1554343003b13b10030e2aab2a6a4a644aab9aa486a6a44a6aa9ae044a9,0xaa3a84a84a34344343344343b832142428b13b133b13b12e3324e034344c02b3202200b12b10e82200220820e020e2b1b120e2b2b20b2e10220c422b2c400b20,0xb2b00b2b80e22020e222088228b2800b20b8202b70e1b3002b1326b129321424283b1b1332e04334e0c02b32b5b52244]) c l6 n6
  have l7_3:=lSF2 r_d_7_3 245 r_x_6 (dH r_P 1990 46 [0x2020e22022b7b70e2b0b2b2c80b2e1c422b2c400b20b20b202020e188228b2800b2b30023b1b1330e043343b1b130e040e040fadb42c70e03b13b10e0343343,0xb1b13004040e2b4b30e1aa0ab2b1aa0b102206b1b1ac000c0ab2ae5330033010e711330e422022032013322120330272200223322332e07b5b51200b3b311447,0x7c1c14455005e047722772e14400b3b377441155005e047e057e051100c10fd14d0c101105005510e050e8bc0e250e1f850e3ae100a7ae27aa00ab8f5aae0c0a,0xc0a7bdac0c1c17a7a77ab2b3b37e1f13cdc1c1f137cdcd0077f137b37e0007c07c077bd7c07e1cdcd55440055225755445e00f855057bf5bc57fb4557e2b877a,0xa112125002e1121200220e510ba01101001e00eaaab2ab2ae00022aa00ab8f86aac0c0b7b700202e00e12040e52e0b9fd152226262e0b9226244b32e00e12e17,0x227720072fb52e137303e61303035033137030e3fd14d0ba03633630363530336bb36030350e33300f850e35e00330e722b72b92262b1b172e2a272e072c072e,0x1a272b1b1702202a002e1b7b12b192200c072e1ab92e172e2c023221332e152553352aa337733772277c0c0550b1b1a0e2a0c00e2b1b1a00a0e0aa0a0b400b2a,0xb2ae26a6a7a6ae2b2aab2b27b27b27b27a7f5ab2f86ac29ab89a7ab9b8fb5ae27c2b06b7aa77aa77a3b13b10e070475fb455434355223b1b130223c000377440,0x4455008832550e17e053b13b107045543435573b7b17b1930320c00037e050e0b1b20ae0b102206b1b1ac000c000aa22ae333020b12b10e5200220b920e0200,0xb19b102b70e220b12b10e5200220b920e02b702b70e2c10c10110551050eb20e5a00aab10b10e5ae000ac000a0b40e5a002ab10b10e0ab20ae10220622aa00a0,0xa0b20e22020e2220b8b922b9aa00a2b7b70e1a0020a0a0e2b8fb60e1bd0e0ae10a00b40e020e3b3b40020b400f13070e3bd0e0cdf130b30e55050e7f5b44b425,0x4040e320e4ab20ae1622a0220a00a0a0b202020e3fb60b00c29229a0220a00a02b02b70a0020e13b13b140e2f5b004343b42503b1b130e030010e030e254407,0x400480e1b600580e53b1b130e04433430b19b103b7003030e210e1b450e2bc3434343434433443b8334341e071711434377373b8115775344371433437b8b877,0x36115775b5e1171171e077114434341e071e0515114e03437e0b337673b37b87e3113e14343361436483434334343e2434343443341e5434343435b3b35b2e68,0xb27b28b28b27b28b2e27b27b27b27b27b277b28b288b288b28b27b26e07e1b377b37c73434771717b3b3c77434377373b37575e07734431771433437b3b87736,0x5577b3b3775775b2b12b1220202b22b2200b22e372b1b12c000201e101e501101001010101010e51e3011010010c2bbb4bb0b400b40e1b2b2a2b2020e02e0b22,0x2002e2722001100c011c0c11e2b4c0c0101c10c010101c01c1001e2f5cc1e1f87f5df88110e0b1b20b2aab20b1206b1b1b2c000c00b2b20b2e10220622b2c000,0xc0b2b2f5cb2e033f89bb3b1313031f5df891e1b4c0c0101c10c0010c01c1001b4b0c0c0fb7101fb80c0f8800f43c0fd15d0010c0fb9b4b00c00b00c0b0b4b000,0xc0fba00f8a00f880e2113e123233b712362cf3232331323e2231313c023312e21fb721c01323c0313c02ce231230220e023b72e0cf3e0200c0332e1fb8212033,0x2e0bb31030e2c032030e13e100f4300110330e3b2b20b2e10220622b2c000c00b20b200b000b0020200fb90b000220c2fd16122cfb2c000c02b7b700fbb0bb0,0xc0002303100f8a0e3b4202f880f8b30320fbb0030320e5]) c l6 n6
  have l7_4:=lSF2 r_d_7_4 245 r_x_6 (dH r_P 1620 28 [0x1e1b41c1101c10a01011c1001b451c1510150a5005150010b0f5eb4b00b40b00b45b4b000b4f8c00f5f0050e2110ab20ae10220622aa00a0a0b200b000b00202,0xf5e0b000220c2b922b9aa00a2b7b700f310bb0a002303100f5f0e3b420250530320f310030320e5414144b714e224242f6048248484e214242414141214114,0x142414142e2121b32b324b714e224242f6048248484e214242414141214114142414142e2121b32b32b2e10b2b20022088228b2800b20b0b2b2c800220c422b2,0xc400b20e22020e12b7b70e1b3002b42c70404107c44040e540420e5b41f8dc92c92c9b13b131e33b13b12121212c01e14343c92c52c92bd2e0b4c9200c9404c9,0x7c400b26b10b10e5fd16ac9c900b2800a0b40e5c2002c2b10b10021212e11b7122fd16b2cf22c52cf21e121e2221e221212e21211221e2ce2c5221210220e02,0x2b72e0cf2e100f0a2112e0120210221e4baba1e001fd16cf0a01e04100b422b402201e2001f61fd06cc7b30b0b2b2f740b2e10220c422b2c400b20b20b20e220,0x20e2220c2f8e22cfb2f6100b22b7b70e1c20020e4220d72020220e1220e5202020202020e51e1b72210220ba001b7b022f8f10220fd02e00102bb2b00b70020e,0x12e012e1332e3f8f2212e1fd1702200220022332e512002f900030ba30e8fbcb4202fd06d0e8330edb4fd1700f900e1c11d411b41f91c922c9fbd1e1fb711331,0x151e0bdc011c051d5112e3fd06fb4c920fb8552210e050e0120e410f43330150e5110e5fd15d5055b4c910e1f5c0fb90b2c400af5e0e2c9f320e1bd00fbec9c9,0xb400f440e420e3c9b40020b40e0f870fba0cdf7c00f13f8c0e5bd00c900cd0e5f5d0f8a0105f5f0e7dbb4202f92020f440e220e33300bc0ebf1100b72fd073,0xe239293262332e136328f602e1df22f8dfd16b22b3fd0752e1f912f6f2b72e0b24b29b2b2fd1614b2e0c4b2e14b2c2b9ab2484b2ab9ab248b2c2ab2fd16af8e,0xb2b2ab3c2b2b2c2b2b2fbeb22e3fd02ab2fbfc200f890fbb070e0af310e020e1bd0e1f440e3fbf2c902020e04f8b1c4453454b84b6570f92b40b50b50b503b5b,0x50b50b5e00b5b50b5b50b5020e0b10a060e0b10b1b180e3660e4f7e66332e0c22e31b5b52e0f930e3bcb50f0bb50d72fd0770e6f110e1b5b50e7fd078f930e12,0xf62bdf4525c552bd27b72424040e2daf450ef00100f11b72fd07a0e232392e5f622b0283232e2323b32fd17d2b02f621ba112324424ac5af622d52b422b1293b,0x1326326b13b1212e1cbc54283432122c52c0f9322b133b13b1b132cbbd24334522c022b4b4fd17dcbfd170f93c5cb2234340e3baba4343003730e52200320133,0x1203302e270e230200224400b22e202b002e0b2020e0b22e002b802232f9422b022033b307f94b4cbb5b52e002020140d7240402e474a0470b4cbf903130e411,0x313003730e5b20e020e0f630e270b2e0030e0202fd07c0022020034342e3ba24343223232e072723130e41103130e13730e4fc0fc1f09f09c4c46464b2c2b2c,0x2e022f632b02b24f634b2b222b24a4afd031fd031b2b2af64fc2a0260f95b10b1090e220020f642cb080b800a0b9020020b0b10b1090e0b1b160e2a080e2b1b1,0xb30e0f7f0e2700f940fc2cb0b400]) c l6 n6
  have l7_5:=lSF2 r_d_7_5 245 r_x_6 (dH r_P 1343 80 [0xe5102d72fd0770e61ba4240d74070b724340403230e4f0bba20323ba0e03230e4b724243d72424004240e3d724240e04240e4213230013230e63230e41ba704,0x34040b6b32b52b57b513b5b52b50b52b5e07b5770e0b1b20b2aab2022b17b1b1b2c000c00022b2e07b27b2b2337734343e64343434433431131e531331343434,0x34336b836737367e10e61b5b5b0fc3f110e120e7f1100b41fc4d522b1d593b13c56113b13b11fc32e012c011434322c0252e070b4d520404a420b26b10b10e07,0xe3fc5d5d50800a0b40e42b30b3b10b1090022f8fb5b522fc32e112e1dd239232e03382e03322fc42b32e3f6f2b72e0cbfd07e2d5b5b522442e172e00012e05d,0x5b244b2e04fd186b244aa4b2f63afc5b2ab2c4b2e2c22e3d5b2f96fd1880700a0020e5bd020e3f97f962d502020e5da0e0700a0070e07fd188d500fbc070e5b4,0x202f11020f970e1470440b651c4b445345470b420e022b12b22c42b1b120b120200c022cac42200f982c42230f98c12e00bdb5b52001100c0c1c1c0bcc1ac1c1,0xc3c3c1e1fc6c1c3c3c1fc72e10e022b12a260b1202b1b12200c022ca60022fc626233b2b12b1220202f65200b22fc8220022b0b12b1920220c0002230f65c1,0x2e0debdbd02102debd20207c4b10b10e5fc92bd0b800b200202b10b10e6f98f6500bd0e7bdc3c3fca0fd191bdbd0e0c3c30e5fd1920e2fcb0e2220020e1fd194,0x200c444c4c2d142c2b0b224b742b2fc8b2248b2b2b3fc9c2b3f52f75c2c2cacac2c2b2c2b2c2fd191fd19422c22b02b222bdbd0220e6c3c3d72fd1950e0c3c30,0xe5423424b841ba70fd195d72b422b13b132f553b13b12e3bdc543432e3bd207026b10b10e520fcc2bd0800a020e3202b10b100b1c5363bdb193b1b13c5cb4334,0xc5c922b4b4cebdf3ef2f22d4be2fd08022c02bd212ce2420440b84b657b720eef4b70070702020e1b72f1100c10bc0c300b5b5f46f33f662b5b50fcab513b5b5,0x2b5b50f2eb5c3b5e00c30b5c3b5e1fcdb5c1fd19bd4bdc1bddef67bdc3c3bdfcec1c11e1c022c0c02255c3c3b5b5bdf4722fcf22f99fd1a1220fd06f2f68debd,0x2bd01debd2002200500c3c30bdc3c30e2c110e65b5b5fd081f470e7f9afd1a4005debdbd00f6901bdde0bd0a0f6af9b0fc6a0e1bdb00e5bd0f41c3c3fcd0f680,0xfd1a8bdbd00bd0e3fd1a9c3c30e3bdfd1aa00c3c3bd00fc7f130e8bdc3c3f460bd00f6a0e3fd1ab0e0220e6f0ac3c3d72fd1ac0e2c3c30ecfd01af330fd082fc,0xffd0830e1fd0820e3f110e1fbcb5b50e8220d720220f110020fd1a920fd0840ef40f4bf6600f4bfd084f99f110f6900f9b02b70fd0840020fd1ab0e0fd1adfd1,0xae202020202fd08402fd1af0e3202020202fd19202fd0840e1f78f4bf58f4bb722f4bdd00ddb7fd08422fd1a1b7ddf1100f9adddd0020e5b5b50e1d72002b52b,0x5fcbb513b5b52b50b52b50b5e0f9cb50e3102b5b5d720e522b5b52e0bd22fd0852e0122122122c02]) c l6 n6
  have l7_6:=lSF2 r_d_7_6 245 r_x_6 (dH r_P 1899 51 [0xe0f9c0e2220e12b70e0220f9d202e0932ca322ce332e0bd2ce2ce2e0b5b52e1fd19b23293228332e2cfb32ce2b5b52e1f672ce2ce2e0424a64c5af47220b202,0xe3bbb5b5b22e000f68200b22e2b0226446c2f6342c2b0a24b742ab9a248b2b2afccc2afabf76c2c2cacac4c4c2c2b2c2b2c2fd1a8f9d22c22b02b2b222b2bdbd,0x423424b841ba70fd1acd70c00b1b170e0fd1b2beb1b4b1b4e0bef7cfd1b3be0e0bec0b1b3cdcdb30220c0be0be0b1b1be7bef7c00b100b1f7cf46f00f000313b,0x1f14007133f33be3130b1303bc33be200f6622663030326b13b10220212b12262434366223b13b133c000b10e0bec0b16aa60220beb1b1bec0be0be0b1b1be7b,0xe600bebeb100b1c4fcdbebe6be6633c1c1bebe3939c1c1f91f67d4d42b32b3e3b4d4d48383bebe22ce2ce2d4e0fd1b4fd1b53d43d4622c1c1bebe3be3bec1e1f,0xbdfcecfb3c5b3e0b4b3d4c5b33b33fd1b6d4c5bee09c5fd087f9ec5c5fd1b8c5c5b1e14e024424434114e1d44433c564e133441f471a4331c5f9f2e0b42e0c5b,0x1b12f56b1b152e152e1c7c7442c52e112122d4bec9f9e1c0fcf122c5e0dadab13ce6b1c993cec9f70f303b13b1252c0f45ce4343c5bdc0ce112e1c9c92bed451,0x22c92fd1b8f9922c52b193236b13b1b132e052e043342e012c02b72e3fd1a1d5f9f2d50c1443434c10e6b3b34e03430e0b330603b30b80e6c14410b3b3004e00,0x40e6bc40e1b30e53b1b130e04433403b7b10b19330e3400b3b344001e00e0c022c0c0321e1331e1337722772e3af6807fd1ba22bbb0bebd0fd1bb002fd1bc2be,0xb43707bd0fd1bd00250c0b4bed4fd1bd103113b13b11e1013c011004343fd1bbd43d4b7b13b1fd1be9020422c0003c1c144b5b51077002c02c02bcbc4c0b3b34,0xe177227227b82e370c0beb4b3b8044fd122fae3b13b1770bc4c0b3b300434344b8b33b1b893b3b7b122020322c0fd1bf01044013b13b10110e1bc30e343431e0,0x3b7b10b19340e210e030e0500440e08004400b60e0150880e45b1b1a0e210e1524e100b1b1004400b1b10e2bd00b1b10e1b00760a0e17004400a0440e4f193,0x300500330e5f9afd088f9f007070b8b4be82fa021010037dac94143fa0014b8415b654034044b857f69b7220f190b63b13b1220232824040428343022b82232b,0x7b13b12944c0003c7e17c7bf5bc755700c7c700c7b6c7c700c7b6b8c75e01070beb462fa1204b30040c0befd1c20bd8afd1c30e0fa2b8b1b4cdb0b1cd9b4cdb4,0xb4cdfd1c5fd1c6b8cdb1b1cd0cdc00e1220c0cd0b60cdc0b1b1cde0f6a00cd0cd0c9da3b334fa1003b3b8313043a303b82b7200f19f9bf71fafb3b3fd015fd01,0x5446464b3b3aafbefd1a8b2ab2ae0bebeb0b4b3b34b38b34b3fd1c7fd1c8fd1bab34b3fd0894b34b38a4afd1c3b9fa3b3c2f64c2fd1cab2b20702b1b170e0f44,0xe020e320fa32b80b80020e320fd1cb00b1b100b0002b1b10e1bd0e02020e12b7b10b190e6fd1a902fd1ca2d50020e070befd1b200be70e170e3b3b3fd08a0b8,0xfa20e6bebe090e0fd124be7fd1330b8befb0be0befb30c2befd1ccbebd00be07070e27070e2fd1bcb80c28fd1cdb88c2bd00bd0c2b00dab700fd1cb00fd08a,0xc20d30bebeb4fd134b4b444f7c4b44b4b4b3b4b4fd1aab4e4befd1ceb4e04b4b7b44b4b4b04b4fd08c4b44b48b44cdb4fd1c5b4b3fd1cfb4b4fd1d0b4b4070be,0xfd1b300970e1b40e3b3b4fd08d0b800fd1c60b40e1fd1d10e1fd1d2b40b40b00020b700c9fd1cfb1b40b0b1090b40fd1d10e070b1f7cb170e5cdb30e3b60e5b1,0x9002b7b12b1b10e1bd0e02020e42fd1d020fd1d20e3fd1abd50e044b1414b14e10414404f92fd1ac5544b1b1244144fd08e44244b6b844b820b7202fd1d320fd,0x1d22b1b10e1bd0e02020e8fd1afd50e3b1b20b2aab202206b1b1b2c000b1002200b2f9cb2fd059b2b23e04343e64343434433431131e53133134343434336b83,0x663cc355cccc52122b13b13123b13b12e312e343432e0c5c02c52020b12b10e3bd0e2200200220fd1d420e020e0b1b120e121b1326b12932e013b13b112e4434,0x322c02bd22bd39232e03382e23322d42f6ff6f2e5b3b32b72e0]) c l6 n6
  have l7_7:=lSF2 r_d_7_7 245 r_x_6 (dH r_P 1734 36 [0x3b13b1010e040e143343b1b130e0340e0110e1440e4110110e53b1b130240433423b7b12b1930320400c0211212e0b5b522442e27211022002c012e0b244b2aa,0x4b3b244b2ab9ab248b2fd1d4b2c2b2b3b2e0c4b2b2b3b2aab2f9dab2b2a2e3b3b232392e3b32b32fb1fb183232e0b32e4323ce239932fd1d5ce28338b3e222b3,0xe0b4b3e022b33e14343366436483434334343e2434343443341ba1ba1b315434343435b3b3581b13b13f628113b13b14e11ceb314343221223c0b3b3c044b129,0x3b132b72122b5b53b13b14e122b324334232e0b32c05c755c7aa5c73151b4b4fb1c7335533c5f6bc7335aab123b13b132b4223b1b132243342e1c02bd22f7722,0xbd2bdf6bc52e0c7c7525212b42e1b3b393f01c53c5fd1d7c5fa4b333b3e0c5c5b3b4ceb3b3c5ceb33f01b135fd1d7cbc5c522b13b13b4b4fd1d5cb3b13b1bdc5,0xcecec5c54334522c022c5c022fa42cb2c54401440e14140110e0b11b1014b1b140e8bc3b1343434e03434e20e14343880037030e030e4474e604646404470447,0x40e54844844640404648b846040480e27706e108606868600807070e27070e26808868868006e10e1b300b30c734340e3b3b3c70434300303b30e520202e000,0x2440e6b17b10c44e30e14a4088b20e04b1b140ec20e03020022020b17b10c4070e270e0a20b20e0880e2b1b170e28611607706fd03a22fd1d960220500501106,0x2210220500102020e62bb2fd03a050020e1220ab20aa0b1022b16b1b1ac000c0aa22b2b2ae133aab2b1b12e0b220e02202b1b12c00022b2a2e072b22e1ab226a,0xfd1da6fd1dba622aa2f092af09ae12fd1dc282e6fd1ba2a822ab9fd08fb9ab38a288a2c22ab32a2b3a2e0002e100a2e0ae02e2c62e0c02e1bd2e23a2fd1ddbba,0xab3ab3b322ae070e1ac2ae0c2d0ab4c0c00b1b1a0e2a0c00e2b1b1a00a0e0aa0a0b4005852e0002203002242842440e070337fd1ddb4cb2b43434434334b1343,0xb83bdb44422b7282e082b16b1c424e122b324a242e2b32c02b22e1b7282e072b17b12e0722722b2272e272c0272b17b172e172e1722a0e022022b7b12b192200,0xc02b282e04e22404e1b74e0cf442404fd1bf4e124e3024e0f094f094424244949428b948848b32484e08484884284848448242e2b32b34284884848b32b32e1c,0xefd1de2262cefd1df262e144ceb3002126022022fd03a2e0fd1df2e1005228202442e00202e00010e2400704a40b4cbbb50e0ab20aa2b10b1206b1b1ac000c0a,0xb2aa006ab2b2ae133aa0b20b1b2b100a0e17020b20e2b1b170e3b2b206a00aab10b10e5ae000ac000a0b40e5a00aab10b10e0ab20ae10a606a6aa00a0a0b20e2,0x7070e2ab80c2b9ab8b9aa00a6e00e1a00a0a0e020b30e1bd0e3ae00a0a0a30e0ab20ae10a606a6aa00a0a0b20e27070e2ab30b39ab39aab300ab30b3b006b70e,0x1a00a3b13b10e1114343003b13b10030e2b5b53b13b10e0120e2433403b7b10b193030e31210e03b1b13004043343b1b130e5b420e0b1ab10e0a0e0a0c00e2b1,0xb1a0e1aa0b40e250bc0e1b450e13b1b1300433430b19b103b70040e35a0e2520e0b12b10e620220a20e020e0b1b120e253b13b1a0e2554343003b13b10040e7b,0xd0e2c20e1b90fd06660e2a0c7c700a00b400]) c l6 n6
  have l7_8:=lSF2 r_d_7_8 245 r_x_6 (dH r_P 864 14 [0xe0bd3300330e0700b4f6b0048b244aa4b2944b29b2fc0b2c2ab3b2a49948948fd09248a484a44f094f0944afd1da48a48a4ab3994994a4a4ab3b3a646449944,0x94486464646448c444664c4fc1c4c2c4b3c4b349948f4846648848b346fd1db48648646b3e28e16464b24b24e2c2c2b3b388b2b2f6c84a4afd1dc88b3c2f63fd,0x95aab3b3ab244b244b284aa4af63b2c2ab3b2ab2c4b2b24b2b24e0b2c2b3b22e18b3228b2b3b3f03b3f59f826464fbff96fa3b3b2f64b2fd1e122b32c62ac7c,0x74b34aa22ac7b3fd089c7b34b38a4afd1e2b9b3ac2ae0b3c26446b2fd1e3c2b24c2b3b9ab3484c2ab9ab348aac2b3e0fd026fd026c2f83c2fd188b3e0c2d0b4a,0xb3b3ac2b3ab3b3ac2b3a02b120e27706aa6022b16b1b18c000b10022006e1337b1b10e070a0e1bd0e02b1b10e37020e1f970020fd1e12bd002022b30bd82fd1e,0x20e37706aa60b1206b1b1c2c000b17766006c20066330b17b10f840e470e0a0700bd0e2b1b170e1fd1dd0fd1e3cb0b40030b1303700353b154533fd096c71c44,0x53454b6570b6b44034045fd04ffd1e470b6bdb403034702b40bd30b40bc3b1343434ccc73434ccb3c4ccccfd1e4b3b3c7cc4343b8b33cc3b3b35cc5e0cccc343,0x43e6434343443343663c4bac4ba5cccc53633634343434336b83663cc355cccc50e470e1b420e1c7c77e100c7c700bcbfc7c700c7b6b8c755703b13030353b15,0x453f143f010e0770b3aab3b4b1b1b40b120c000b177f01f7db4b40e1fd1e5f016307030334b4cb70430440b4cb0b17b10e0b40e2a070b1b1b40e5b4cb0e14534,0x5470b42ae0b1ab1a70a0700ab4fd1e6ab40e1ab4d0b1ab19b40220c000c0a334b1343b830bdb4b444fd1e5b4e14b4b4d0b4b44b74b4afd1e6b4b448b4ab4e2b3,0xb4c2d0b4e5b3b4]) c l6 n6
  have l7:=(LNa (LNa (LNa l7_0 l7_1) (LNa l7_2 l7_3)) (LNa (LNa l7_4 l7_5) (LNa l7_6 (LNa l7_7 l7_8))))
  have n7:545=r_d_7.length:=by decide +kernel
  have l8_0:=lSF2 r_d_8_0 545 r_x_7 (dH r_P 5668 55 [0x3131131311f04413141313113b7313931483148314bc314831343431313113e3434343441331431131e531b7b033131431483434336b836636355b3b3501b01b,0x11f051f081b72210622600621260160010101020201b00010f3601b090b0010b0f360e1b7b022f371022008212801fd09900102f152b000b7292b709b70020,0x110e2bc0b60b60bc06210126010b00b001082101280b72bb99092b0b7b00110bc0b60b60bc01101e1b7221062260600101010202010010e0f1c0b00b7b022f16,0x10220fd03e00102bb2b00b70020e211011f021f1d1b41be10160bc60106116601061101010b40b40b00e0f1e010b6010bf010bf010bcb4b01bef38101f4c0bcb,0xf010b611b680108110bef1fb4b00b4b70be0b7b4beb4b7b6b0090b7b49b690bf0b60b60bf0bb0b60b60f4d01e5f021f171b71be161616161e3b71b71b0b01b0f,0x201b61bfb7b01bef4e1f211f6e1f391b61b7bef22b7b0beb7b0beb7bef3af23b6b6f3b3311f04313131e031e031133133131313131e13131331133931331f083,0x11311f1df1731e2331131131e2f1211f241e03133131313131339f253693939bcf26f18bc1e03411941314113443481411411481311331313e31313113113313,0x13e34343434313313431483434336c836636355f4ff2750fa8b0b52101b508b5b528b52f500b5b001100f3c0f280b5b0f54b5e60f36b5b00b50b0f1ef20b5b00,0xb0b5b5f1bb5f12b5e32b50b50b51b5b0b5b5f1ab50b52b5fd041b50b5b52f29b5b00b50b520e11b0f020150510b40b40b00e0f1c0bc0b000bfbcbf05511f021f,0x241b41c1101c10c101011c101011b4b01c1f10101f2a0bcbf00f2b1f2c800810bef2db4b00b40be0b4beb4b000b4f3d00f5100bf0fa900f28001131393931331,0x3392323391236293232331121131313131312f37312f1631e0f38f4e31e05f0c1e0312133131332313131213311212e0f1a21f1021e0323131352f5220144341,0xf3e301048410446040e4f210e0b340043101306011330410e048440e223029003b7330e11130030043122fab42823132112236022f7022010023b72e093e02,0xbc214e021b9224842242e3f4cf6e225b3422411334224822f2a21203302243100540803130110036401040800132030e133014e01044b4040e4b60e0540041,0x133440e1f2b00110330e2b2b090990b8b2b90b0b2b80b00f150b00bb092909290bd0b0f1ff220b00b0bdf06b299b2b009b2b29b2f25b20220922b2900b20b0b2,0xb2c80b00e0f2909202900f2d0b0002209fac229b2fd04300b22b790e19002070e050b302020e4b60e0bf30100b630100fd12250e0f0df26306031010f4f0e1f,0x510e110e1f71b42bf083030030320e63100fd12400b603131030010e0f28003383029003b70e270e050b30b40b40e4b60e0bf50e0f34f180f270e1b4f520e334,0x3431313131313313e343434344131314143134131131e53113139313b7413641364136413bc313313434348343136b836636355b3b3521121e2221e0221e1212,0x1e421212e2121221fd125211212121192121e0221e0221e02121e422fd1262fd0a022b7212129627226172721bc211b621011001e4b001e601e2bb0100101010,0x1010101010100100100f7301001e001e001e09901e0b7b0016010b6010bc1e3011010010c2bb6bb0600fd0a10e21101e5011011001e10101e001010101010e0f,0xad00100101010101e401101001e00101e00fd059f74b4fd0a20b400b41b70101190e2bb01010fd12a0613361b03136312632613e52113736199336363e362131,0x1bb313126331632232ba2e0f7527f552ba7363363763263637332f2f3623232727231e2331313e313131313413413e6413643434411344341141f7641f564113,0x133134343434336c836636355f30fae531e093141311331131313e213131313411413141134434814114114813e6413643434313313431483434336c83673735,0x577531e23e6113ba13113ba131e0931e03e6113ba13131e03131e0faf31e031e0f541e0fd133fd1341e1313313131313133b0f773b07373b07e1001e3b722101,0x212101306121326101700101102230613101e3717f5471e1313773939115775306121326101001e3b7221012121017001321e0236711331379e0736115775b50,0xb0110221b5b51b5ca1b51e071e07171177b511f1b9b5f0b11b5b0b0b5e611fd125b5f0b11b51fadb5f0b1b51f1b1e0b5f0b78b5b5f788b5cafd137cab5f541e0,0x77f797f577b5e61f1bb5f751b51b51b5f54b5b5f3fb57b5f40b5fd055b57b5b5caf7ab5f54cab5cab5ca7e1001e3b41be10170bc10101e03bcbc1013061e10b0,0x1101711376131e5be1c117171e25151e231377bebe376939797e31e0b0bf115151c11c11c1fd0a31c11f73c1bc11c111bcc1bc11c111bf91e1c11c11c11f02c1,0xf551c111c111c1fd0a311c111f02c1fd0a41c1f58171f7b15fa515fb01fd14081781c1bef7dc1fd0a4bec1bebec1bebec1fd0a4bec1befd14257f5975fa57fb2,0x77f5771ef90f7f11f021ebba1e2bc1edba1ef10b7b0f41b7b07b77b755775393131393e11313391936993939331e231313131361136113511361131e33e21136,0x13131e0331e4f3f11f581e131313135f80f81500443461e03761414114417401705001044031e0376131376141e14844177171379e0736335775113173774361,0xe04116363113181fb31e17163698993e05775224e0114422462215161244232326411481f40f7b1e07331c864361e0411a35311341e04181513993757533004e,0x114417401703a50306104401733441715fb01e153317e05b2b09b299b2b8b2b9b2b9b2b87bbb2fd1267f95b2bb99b29e0b297bdb2f747f95b2bdb2b0b29b299,0xb2e19b299f2fb29b29b29b29b2b2c8b2e0c8b2f777b27f7ab299b299b27f7db2f4177b2c8b29f82b299b2c8b27b29697e19e10055755b3b422b40220bc00bc37,0x61013061710550223131f307e2f59771717177f83fd0a6f80fa5783737739397575e077036711011736371e07367117e0f5717338379e073655770055755b3b4,0xbd7b40770bc00bc055077fae7e2fd0a7f817757751eff151e9b71e091e0ba1e0ba1e0bc1e051ed7b8f846fd0a87a55aa55a366f48310ba36013663b736993936,0xb7b00113bc0b3360bc34343e64343434433437030e53633634343434336b836030350e121121e4221e0221e12121e421212e612121212121e0221e1221e12121,0xe422f852fd0a922b7212129a252261a2521bc211521366312ba36213663b739393b72113bc6b3365bc3434336363e34343434433432232e2b325363363434343,0x4332b8362323252b3201e001e00101010101e001e001e09901e0b7b00160105010bc01101e501e101001010101010e51e301e1010010c2bb6bb0a00a0e21101e,0x7011011001e10101e0010101010e3100101010101e4011011001e10101e00b3b8b4b30b400b41b71b0010119190e2b301010b3051e0011011b72210220306121,0x326101ba001e234341e0f5a1f5a114343fb4fd0aa393911af86fd152a0362110112363443f5a143343fb59e0fd0ab3611afb6f5ba11011011b72210220ba001b,0x5b51e2f5a11f5c1e0f87fd0ab110115110511b41be101b30bc10101e03b361013061e64434341e0f5c1e0a1a114e0343b8b3bebe3b36939b89f5d5f89f86f5bf,0xb711393131393313394343391436493434331131e031e031136113611351135113434311313134343434431341e6483431431453a55aab89b2b8af84b2b8ab0a,0x996b8af856b8abb99a9e0a9abdab8ab8abdb2ab2aa99ab8a99a9a9a9ae2b2aab2b2fb4b2f87b29b29ab8b2a8a8a98a99ae2969ab8b8aa99a55057055b422b402,0x20bc00bc3b361013061515e13434f5d51f861fb85e14b3834351b8b339395af43ae05f43036511011b33634431fd15df5b143343b89e0b336aaf435e0057055b,0x45b3b405b30bc00bc5e3b8b3af435a1e041141411f0441414114e51411ba414141e041e1441141e5414141414149414b7114811481148114bc41441441414141,0x48c8487474557752414e6664264464146415454412442242e2148412fb92fba2548448442141148414841414142c84824b749894b78b049424221152f8a25bc4,0x88b64bc0414e36418468f48414e1064866bb454044104410fd161014847040e54841484148448441140140414b748994948b7b00114bc0b6480bc48c84804045,0xe2414e60454a540544541454141044b4040e3b60050148410545445441404014114bc41454148c8480404b44b7494b74900b6005054848050113366f4836363,0x16311363633663393931e036fbb36531ba36139933633636e0366bb3535133139131ba1ba1ba15363363663663535339f8b36939395f5ef8c53355bf353bc31a,0x311353533553393933a536a1e0313139933533535353bca53a5bc133139131ba1ba151a3533535353a53a5339f5f369393aa55a1101101e12d121b7b00220301,0x428321408100d21e4ba1ba3ba64341e0ba1e0f311f31114343f60f62393911af8dfd16aa3014283214081101101e12df21b7b00220100bd31414ba36f3114334,0x3fd16b9e0fd0803611afd16cf61ab51f12b51e3ba1ba1ba1f3111f8e1e0f8ffd0801e0051e0501e1bed311b4b00fba10140b604bcbf3114083014fd170811f24,0x1e4ba1ba411543ba64341e2f8e1e0a1a114e0343f90d4bebe3d46939fbc9f915fbdf8df61fd17511ab89ab0b2c8ab9b2b0a99ab98c8ab98c8a9e2a9989fbeabd,0xac8ab9abdb2f25ab2a9ab8a9a9e0a99f8ba9a9e0ae09af5fab2aab2b2f60b2f8fb29b29af90b2a8a8a98a99ae2969af44f92aa99a55075055b452f0e25b4c602,0x20bc50b605bcbf3514083014fd1798f265e3b85f5e5534513cc64f9151f8d1fbf5e14f93834351f44fb139395af45ae05f45031fd17d4804853135414f94361f,0xc0f61143343fc19e0fd0ad36aaf455e0075055b45bdf0755b4d00f8a50bc00bcf185e3b85f8c5e1f92fd0adaf455a39e032303e5299303630ba360336363e063,0x360993030033732030e5363363063263630332bb36030320e26116006117601e2616101f056ba06001066010107070ba0e0bb0e281101780b779097b7090b001,0x10bc0b60ba0bc6ba16ba101ba0ba0010f7ef646fd0af0600f7e0e1]) c l7 n7
  have l8_1:=lSF2 r_d_8_1 545 r_x_7 (dH r_P 5741 50 [0x363131364136483136636b7b03936993b7413148394bc36483bc3434363363e3434343443634836131ba1ba1b31536336348343648343636b836636355b3b353,0x69360ba360ba36363636369b0099360fc2360bd39303e59e036093039033739030e5363393063663630339936030390e260e2506006fc200b4fd0b0003063060,0xe0bc50e03e00310e366066063030030390e33305705e1b456b405605600656601065105070b40b40e3b600f35010b6010fc3b4fd0b056fc4b405fc505f3500b6,0x5b680108510f03fd186b4fd0b00b400b4b4b7090b7b490bb00b60090bf010bc066020e210ba002d100b7b00e110e110e03130e4baba0ba0373f7e0f96003930e,0x7ba00b00e0fd0a30010b300bed300b4b00e2b60e0bf30600b630600fd1880c110e1130603109c10e6baba0baba083030e0be306039090e539396b939e0393e11,0x3933969369939393369316ba3611363131361e0356fc4365531313e11193611313113311ba1ba1ba1566366353535f97ce536630303098931413361313633633,0x630303434341836413e64344004433437030e14863484364040363363434330351e031130770e063698993e050052e0ba624114462b82648445fc56542326477,0x1ba1ba6640833036c8c836e05f98bb51e0341413484148636448348453663631331313e06336363534343e643443634836131ba1536336343433635436005408,0x3531030e2539030e133050e14104406b80048440e0b60e054004330055440330e29bb90b00f640bb0b00b86b90b96b809e0bb9fd0b20bd0fd1860bb0bd09909,0xe5bb09e3009070700f9600bb09090e2c86c8c809fc69e1c800696900fc70bb09009020e250b3002f0e00b4c60e5550e030310e3fd0b3f970f98f3508303f030f,0xc70030390e526116226117621e2ca2217221617126621212e3f652ba227fc82ba7281121782b729292b72121292b02bc7b62ba7bc6ba22ba17221ba17122fc92,0xfd0b4262727272343436316366f483136363663e3434343441363148433436131ba1ba1b3153663b739393b7483941314bc36483bc366fd0b533636436483434,0x336b836636355b3b350e07706556b466b4553563065e0bc776605503e0131baba2ba2ba6e2363fca6366232fd19192252bb233057055f345fbb5b456b4056056,0x656601065105070b40b40e3b600f49010b6010fd192b4fd0b756fcbb405fd19405005b680108510f01fd195b4fd0b70b400b4b4b7b6b0090b7b49b6900b600,0xf490bc010bf090660e022f65220b0212ba2e3301221326209200d222baba0210306231092e3ba2ba2832322fcc223232e0fd0b8252f462e0100b50b02b52f0b0,0x212ba2e400bd03620193228332322922362252bb2b52b52f75baba02102e1f332ba2ba2e0f6622bb20e0ba7fc87ba0b0b311b3b4bebeb411bcba0b60babcbf3b,0xa6ba0b6306bafcdfd19bc17c17f55baba0110113131c1c1baf332525e0bae38383f67fd0b9223fd0b96232fce922bb2bb2e039393939369312ba362136313136,0x211356fcb3655339339232339623629323233193623393633621e09313123312e2ba25663263535352f4720e07701e041144664e050057731893661663064402,0xba281ba1ba2238292636335fcf856632428336c8c836e05f99bb53663631e1331313e3635348364341893641336363e34344814433436131ba15486348436484,0x536336343433635346229321241262e1421b922484224e02fd19425321922362e262362e093e02fd1a1252266326442e462428332322c8326252f68232989314,0x13663232336131363e26353481413642424863644834845348364336363e343443634832232ba2536336343433232436a55468a3535191536258255322382253,0x30e077041144664e03a50306a5755044033ba5e0445335c86f9a59bb92b02fc92f952b02b86b92b96b8299292929292bdfcafd1952fd0baf42bd29e0f2f29e1f,0x8b99bb29e3229e3262c422fcc22f662e2f672f42c8c822c869fd1a42299c86c86269bb2f69bbf6a292920e0220252b32e50b602bcbf32bc20130622922f0df5e,0x250326231292e3d72f992f49f9a832322f69223232252e1bb25e031132f9bbb283383bb292bb3655220e0770b355b3b4bdbdb455bc00bc77f34f8c0550fd0bb,0xf47bbf68f01bbf6abbbb5225f490511500511abc01e2b41510150a0101106501010b40b40e35050051101a50b7b4909b4b70ba050ba050101090bcb451551015,0xa500510f42f42b4fd0bc0b400b40e134343bc315355bf3135353553e343434344136314548335436131ba1ba151a3553b739393b7453645364bc394131356fd,0xbd3353543548343545336b8366353aa55a0a50aa5a5a522a05225005212bc01a00a0a0502020e215b005010fd1a85fd1a90e155225a022005212501a5005a02,0xf422fd0be00b7292b709a0020650050500bc01090bc0a50ae15a5a0bca1a50105a550a00a0a050707010fd1aa01050e555a55a05a1a5010a50a00a0b759595b7,0x5b0090c2bb6bb0a00a0560bc09010bc0050500ba0e210ba020b70e130600530600500baba3130e010e4baba0373ba0e03930e43060053060050bab50b00b50f0,0xb0010ba020b70e331030e0338309900360e3b5b5baba0010e4bae00e03939393935931a536113531313536a536a51e03393391393395936993a3933131339353,0x3131351e1913311ba1ba151a5353a53a53a55a050e1346005306045410445040e1443109306055330440e3530990036330e15530034400346a55366a45e02562,0x451b915484224622544351916360770e063698993e0a00a553354455755033044b86309593141355305360335131353e20536034514135404045534434040343,0x4335353e343443343b4030e1353353434336c8360abd90b00f420f950b00b8ab90b9ab80bb0f420fd0ba0bb09a909a90990a90aa9af5fa0a909a9aabd09a990a,0x70e29090e2ab809fd1aba99aac800c8a9690e1a00a31131413141313131313b7313931364136413bc413641314341313e01331363341364341364433431131e,0x53133134343434336c836636355fd1acfd1ad501101e1b7221022006212601b300101b001b00202010010010b0010b00e1b7b022fd1ae1082280082128018001,0x2b8fd1aff9c2b00b80b7292b709b70020110e2bc0b60b60bc06210126010b00b001082101280b72bb99092b0b7b00110bc0b60b60bc0b011f7601e1b7221022,0xb300101010202010010e2b7b022f9d1082280800102b8bbfd1b22b00b8b70020e2b011f5601e1b418101ba0501011b360106110150510b40b40e210010010bf,0x10bcb4b318b310180580081880108110b3b8b4b30b40b30b4b3b4b7b3b0090b7b49b3900b600b30b30b60b60b30114e214649414264214b7142b94824645414,0x14141214114e214241414211411412fd1ae412f9d411b341151e021412e21214241414152b320b8b29b2c8090b0b2b2c80b2e10220c422b2c400b20b8b0b2b8b,0x80b80b8fd1aff9c0b80b8bbfd1b20b829092b80bd0b80b80bdb2b0b80b8b2b80e22020e222088228b2800b22b7b70e1b300205fd1ac00f3064040e0702020e4b,0x60e0bf40100b640100fd1b3050e5b42c70408041010040420e644604100fd1b400b60410e14104402b8004b70e25fd1ad00fae0e070b40b40e6500b4b30e3311,0x31e031e0313131313b7313931361136113bc113511311311331313e31313131e0331131131e351e03133131313131336fd1b5366353aa55a1e131310101e3717,0x7100112210d6313011b7b0212d1110fd1b6212f9e010f6c321128301700177373b811a77a3113711231321d601823103121d637b8fd0c0773611a77ab5b51e10,0x101e0711711710011221b7b0212df110bb212fd1b807001771e73131010151e171c117171e2a1a001e071e07d63131e0b4b011bed3101701bcbf010b6117bf30,0x11083117e0537673b87fd0c0757e11e451151c11c11c11c11a11a11c11c11155c151c1515155f9f1a51a5155fd1ba15515c151c1515fd1bb1515a5bc1a51bc55,0xbfbf1551bcc1b8fd1bcc1d47a5d4c1a5c1d47c1b8fd1bda5fd1be5a57e11ef8051ef11fd1bf1e9fa01e2bc1e1b7b8fa1b7b07a5b7aa55a2126212e01b9fd1c2b,0x92b922fd1c32211272521121e1622176226151511882e67f9f2fd1bf56b922b917bb221b9515122fa22b925272527201101e10611bb966bbfd1c501616106166,0x50010101010f6c0108070700fd1b600bb00fd1bb0fa000811b9b0b98bb016b916b91011b9b9bb0150010b7c2bb99096b9b7b00110bc0b60b60bc0c2bb6b9050,0x500fd1c60bb026112176212d62821281121782b9b7b0292fd1c7992b72112bc7b62b65bc21121e16221762261515121212e3f9e22fd1b827256b922b9172121,0x1515122fd1c82b92527252fa37fd1ca2051101a501050801051101abc0b7b4909b4b70b6050b60501101101e1b41510150a5005101010b40b40e3b6005b45155,0x10150a010110b8fd1cbb4b90b400b400b6005b2ab2ae3fd1b5a9ab9a97a6a6a6ae2b2b0b8ab0b2b8b2b8b8b27b27b27b27a7fd1bcb2fa1aab0b07ab9b8fa2ab8,0xb9ab8b9ae27bbab97fd1c8ab9e0fd0c0fd1cca9b8b999ab9abdab9afd1cbabd6e0a77aa77a5e1313105057575fd1be5517170055225e03535b4c6252f0eb450f,0xd1c6252fa305bcbf050b6bc57fd1cd30150b635177373b85a7ae057311317715531375fd1ce05b653103175fd1cf37b8fd0c07736aa75e2050575e0005e075b4,0xd055bdf07b450bb557fd1ca0bc00bc77a75a31131e031e0313131313b7313931361136113bc113511311311331313e3113613131e0331131131e351e03133131,0x313131336fd1d0366353aa55a01101e1b722106226006212601500101b001b00202010010010b0010b00e1b7b022b9102120108212801500102fd1d12b000b72,0x9fd1d292b7b0b009b70020110e2bc0b60b60bc01101e106212601b722106226050010101010b0010b00202010010e0fd1d30b0008212801b7b022b9102120150,0x10b72bb99092b0b7b00110bc0b60b60bc02bb2b00b70020e1]) c l7 n7
  have l8_2:=lSF2 r_d_8_2 545 r_x_7 (dH r_P 5044 49 [0x1101e1b41510150a5010511a501051101010b40b40e210b60105010bf010bcb4515510150a5010511abc0105110b8fd1d4b4b00b4b70b60b7b45b4b7090b7b4,0x9050b60b605050b60b60501e7b716161615151e3b71b71b01b01b615b7b016b91b91b915151b7b0fd1d5b7b0b0b7b6b755b6b650510151550b450b45050e0fd1,0xd30bc05005bcbf05b31e1b41c1101c10a01011c1001b451c1510150a500515500510b8f6bb4b00b40b00b45b4b000b4fd1d700fa40050e2110b0a909afd1d00b,0x8b8ab0b90b00fd1d10b00bb0b02b099092b0cffd1d90bd0b0fd1d4fd1d50b00b0bdf060ab20ae10220622aa00a0b8ab0b2b0b80e220200f6b0b000220b8b922b,0x9aa00a2b7b70e1a00205050e05002f0e002c60e4b60e0bf30100b630100fd1da30310e0500fa40e3b425050fd1db303010030320e63100fd1dc00b603131030e,0x2335302cf003b70e25050e0500b4f0700b4d00e4b60e0bf0e0500b450e331131413141313131313139313b7314831483148314bc314131413131313136313631,0x3641364136413641433431131e53133134343434336c836636355fd1ddfd1de51e6616181818181e2b8161fd1df1fd1e01fd1e11b36fd0c116fd1e2181818181,0x6b8fd1e36fd0c1b86b36b3b3fd1e4fd1e5b321121e22211221e02121e421212e31221212121212121e0221e1221e12121e422fd1e62fd0c222b7212129827228,0x172721bc211b62101e1001e201e60110100101010101010101010010010e21e101e1b001e09901e0b7b00180101b6fd1e70101bcbf1e301e2bb010010c2bb8bb,0x800b30e21e101e501101001e00101e001101101010e3100101010101e4011011001e10101e00b3b8b4b30b400b41b70101190e2b301010b3081e1f051e0fd1d,0xf1100b7221012121014081214281017001e14140101e271711224081410177474b8115775408121428101e1f1b1e0fd1e01100b7221012121017001144171421,0xe024847b8b87748115775110101171171e022771e0f021e0fd1e111500b41be10170bc10101e04bcbc1014081e24414140101171e05151e074e078141e07e0b3,0x47874b37b87e311494141464e21641148146b9486464541411941411fd1e21e0411481148114511481e141144144141414141441eb41148141415b3b351e7221,0x1bb221e621e12122112211221e22e612212212122fd1e82b92212e015272281527212124481b041484e21284281484484211474844844818b94e2821411bb414,0x1284184e2784284847442242e272742b848242427272b2b8b2b899b29b2b8c8fd1e3b2b8b9b2b8b87b8b2fd1e67b8b2bb7b8b2979b2b87bdb2b87b8b2bdb2c8b,0x2b2c8b2e27b2c4b2c4b2c4b2c4b27b2b2b8b2b8b2b0b8b27b27b27b27b27b277b2fd1e88b8b288b288b28b27b28e07e1b377b3775f0d57fd1ddfd1e45500b422,0xb402207bcbf070b6bc478101408171f4f764740505771717b3b322c77414177474b37575e07704871101174874461771471e074847b3b87748557e15f3457fd1,0xdefd1e55500b4b37b40770bc00bcf2770505b3b37e1577531131e031e0313131313b7313931361139113bc11361131e031e0313131313b731363136113611361,0x1361e033131131e3fd1e91e03133131313131336fd1ea3663636bbfd1ebbbf881e5b716161616161e3b71b71b01b01b0fd1ec1b0b0b7b016fd1ed1bb1fd1ee1f,0x881fd1ef1b7b0fd1f0b7b0b0b7b0b7b0bbfd1f1bbf881e5b716161615151e3b71b71b01b01b0fd1f21b05b7b016b91b91b915151b7b0fd1f3b7b0b0b7b0b755f,0xd1f4bb54141414141e041e041141b7b041419941481148114bc11481e14114414141414e11414141441e24141141e541b7b041418fd1f5414811481148114811,0x48b84884848b3e11e5b7b018fd1f61818181811b011faf1b7181ba1ba1b31ba11b71b71b01b01b01b3b7b8fd1f7b7b0b8b7b3b7b3b3fd1f8bbb30b011fd13301,0xe1b41ba101ba0baba010ba11ba601061101010b40b40e210b6010b0010bf010bcb4b01c9fd1f9101fd1fa0c9f0a010b611b680108110c9fd1fbb4b00b4b70b60,0xb7b4b0b4b7090b7b490bb0b60b60f0a0bb0bf0b60bc01e0b011fd1341e2b71ba1ba1ba1ba1ba1e3b71b71b01b01b61b0b7b01b0fd1fc1bb1fd1fd1fd1fe1b61b,0x7b0fd1ffb7b0b0b7b6b7b0bbb6b6f0a01b01b001e1b722102200ba22ba0ba00101b001b002b002b00b0bb0b0fd200fd20100b000b0b7b022fd20210bb22fd203,0x220fd06d00102bb2b000220b70020110e3fd2040fd20500b01b01fd1e9b0fd1ec01e1b41ba101ba0ba01011baba00ba101b05fd1f2051b00b4b00b4b00b0f3,0x20bc0b000b0bcbf0b0f0fb4b01c9fd206101fd2070c9f0a00fd2081fd2090010c9fd20ab4b00b40b00b4b0b4b000b4fd20b00fd20c00f0a00fd20400fd20d011,0x212121261b92919212e11b7122fd20e2cf22c92c921e191e0fd1ed2121e121e2221e221121e1b921e1fd1f521df21e0fd1f9fd1fc21e05f0c212121fd2022121,0x21fd20621e0221e2c92ce2212122d60220e022b72e0cf2e100c9242812fd1ee42112e0421b92248422b822482e1fd1fafd1fd225b32e1fd20322fd2072120210,0x2e0bb01014010054080010e21020b40e440510fd1ef40110e04015004840b4b800480e2b60e050e3fd20800110010e3b0b29b09b2fd1eab0fd1f0090b0b2b2f7,0x70b2e10220c422b2c400b20b0b00b8b2b0b9fd1f30b0b2b0b8fd1f70b0bb2b0cffd0c40bd0b0fd1fbfd1ff0b00b0bdf060b20b20b0bb0b00b0020200fd20a0b0,0x220c2fd20f22cfb2c900b22b7b700fd2100bb0c2002050f0dfd1eb0fd1f1007c40010e15fd1f400b3fd1f8002f0e002c60e2b60e0bf00db0e3fd20c0e2fd20,0x40010b4202f0a0fd21100120fd2100020020e620e210ba020b70e310e3baba0010f053060e6fd212baba03ba3003f7e30e4366310ba3601363131363b739393b,0x7390b031013bc0b6360bc31ba360336363e31f0536036031f05033136030ba0e0fd2120e13633630363630336fd21336030360e322f65212ba2e312212007306,0x210f0b2e3f0bba2ba323223232e0727202020202002d1002b00010e277002200707020200b000b00e1d720220e1220e010e2202020202bb02bb0b0b00b0b090e,0x1f5afd03bf31fd03bc222c202200fd21222f0b0fd07700fd03bc2fd0c522fd214c202200220fd07700fd07702bb2bb00220c20020b0b00e3f6d0fd2160070170,0x1ba00170e4f320e3b0fd2170170d20fd2180010e0beb4002b70b00020d10e3fd2190e1fd21a00bf0e0b60e0bf00b600b600bc00212ba2e1b0e022fd21b2d122,0x92629262cb2cb21121e1ba221ba6212611ba1ba1212121fd202212fd2142dffd2142fd2172cbfd21c221fd21d8212811cb1fd21e1211cb2fd21f2cb52fd220fd,0x221fd22225010f05ba0fd22300ba04740e3bb0e22002d100b7b00e110e1f63fd21c10e04140e04740e4323112212e502b02022fa612102010fd225323010022f,0xd226223232e0b02e1d12e102b0231031228a2fd2272d2002212ba022fd228220b00022b02e0d12e040122142820b0200d2ba264242e1fd2032e1d72021040824,0x10b9224242e052fd229201010e22002d100b7b00e1d60e0fd22a0e0d23130e41100100313f620fd22b003730e51ba004ba40ea2020b70e310e1fd0c6fd21d001,0xfd22c4080e24b840e5414464146414e504848404410f6c014841d604848040e54884b749494b7480b041014bc0b3480bc48448441fd22548048041b348b8480,0x40480e1323112212e5fa61210fd22c230100223232e0b02e1d12e1f9e228a2727002e01f0522bafd22d22fd228002e312212007ba4242e3d72408210fd07c224,0x242e0727201010e22002d100b7b00e380e0fd22e0e0d23130e6110e030110fd07c0e13f6230e4313010010e711031310e010e03730b70b00020d10e9b3031031,0xb30e010ba0e2d2020b70e14080054080050e0474ba0e6fd0c7fd21e4140e010e04740e5b60e050770fb4fd03cf60fd03c0f9622fcc00fd213292f9509f7e22,0xfd03ccb00fd03c07070b0bb0b00bb0bbbb0d1202d10e22fd22620fd22b0b82b92b80b9d1fd22f22d1d1cb00cb0b0b02b0b00e2d129092b00bd0fd2300fd2310b,0xdcb0020220ba0010e7b00e1fd232d720220d20fd2330010e022020020e7bf0e0b60e0bf00b600100bc0e010ba0e210fd234002d100b7b00e1f0f0e0570e4fd0c,0x8fd21f0570e17b40e9220ba0fd2350010f050e3f6d00fd232d720220d20fd2360fd2370010fd2380e022020b00020d10e1fd21a00d200b60e0bc0e0770f86f14,0xf8df14b422b40220b600b6b66b6f040106b61b69070702020fd2040e0f6d0e2dbb6b4fd0c922fd220b40220b6d200b6e08b6d60108b61b6b902fd2302fd0c90b,0x40022b7b6b0090b729b690e2f0fb60b6b6010ba0e210fd239020b70e3bc0e0770e4fd21600fd0cafd2210770e17b40e5b600d206b6101b66010d20b60108b610,0x1b680b7b4909b4b70bf0b0010bc0b6b60770fd152f14fd16af14b4cbcbb40f14f460b600b607070b40b40fd2050e0fd21600b600d2b4fd0cacbcbfd222b40fd2,0x27fd2290b600b60cbfd231b4fd0ca0b400b400b600d231131e031e0313131313b7313931391136113bc1136113113113e6113613131133131131e2fd23a1e131,0x33131313131336fd23b36737367e11414414119411fd23c414e51414141441e24141e1441141e54114b7414941481148114bc114811414414411481414148b84,0x8747487e101101e1b41ba101ba0ba01011ba601061101010b40b40b00e0fd23d010010010bf010bcb4b01d5fd23e101fd23f0f19f0f00b61b680108110d5fd24,0xb4b00b40b60b4b0b4b7b6b0090b7b49b6900b600f0f0bc0b60bf0f0f0110b0bbfd2010b0101fd23a010102020b0bb00fd23d0b000202020202bb02b00110e11,0xe1b72210220ba001b7b022fd24110220f1100102bb2b00b70020bb0e0f112126212921e021e021121e021e021d1211fd23e211521212e11b7122fd2422cf22d5,0x2d521121e2221e22121212121fd24121211221e2d52fd2432]) c l7 n7
  have l8_3:=lSF2 r_d_8_3 545 r_x_7 (dH r_P 5700 60 [0x4410e1d6410447040e410110ba0010e62002cf00b4b70e31e00e54122b9021248244122421b9224842242e0fd23f252121022fd24422010022b72e0cf2e100f,0x1912e41202102e0fd24540100540800101010e21020b40e44410041044b4040e2b60e0510e4110010e3b0b2909b2fd23b0b0b00b8b2b90b0b2b80b0d10b02909,0x2cf0bd0fd2400b00bd0b2b20b2e10220c422b2c400b20b20b20b00b00b0bb0b0202cf0e2220cffd24622cfb2d500b22b7b700fd2470fd2480d500205070e0507,0x2020e2b60e0bf00100b600100bfc40010e510e1fd249b4202f0f0fd24a00120fd2470020020e7d2010c40e210fd24b002cf00b4b70e25070e05070b40b40e7b,0x4fd2430fd245b40fd2480e3221036201bb22ba332322fd24c223622bb2bb200b50b02b52f0b0212ba2e10220200bdb52b52f0bbaba002e1fd24d2ba2e0366312,0xba3621363131363b739393b73121392b03bc6b6366bc31ba362336363e36231bb3131233132232e2bafd24e2baba3633636323636332fd24f3623232bb2bb232,0x132201bb0312e08322fd250223622a2bb2b5b51221220202e2fd251200120022b02e0df20220bd002e0ba442e0122048201bb422b8224822b32bb221ba22f780,0x220e022b02e0df20220200bd2e3fd2522d72002246414641284184e684248484412d6482148848b7b04948994b74121482b04bc8b3488bc41d624842242e2b32,0xb348448448241bb414142b84824242b32b320bb29092fd24c0bbd10b82fd2500bb2b82b0e00b0b00bd0fd2530bb0bd0f50ca7fd1370fb5cafd16bcaca22ca022,0xbd00ca070702020b00bb0b0bb00fd2540fd2550c2fd25622dfc20220bd00bd02bb2b00c20020e22020e0202002fd253002fd0cb0e1bb00b60e0bc07ba0010e3,0xfd2570e2f6d00b00d72db0fd2580010020020e6f3c77f790fb6fd04bfd16cfd04bb422b40220bd00bdb660106b61070702020e3b600db010b6010dbb4fd0cb22,0xfd259b40220bddb00b6bdb680108b6102fd25a2fd0cb0b40022b7090b7290bb00b600b00bf010bc0b6b606b6101b660b6d208b6101b680b7b4b69909b4b6b7b0,0xb6bb0b6b60f2877f570f5bfd04cf61fd04cb4bdbdb40fd04cbb0bd00bd07070b40b40e5b4fd0ccbdbdfd25bb40bbbb0bd00bd0c2bbb4bb0b400b400b600bb01,0xba0e010b300bed300b4b00e2b60e0bf00bc00b600b600bf077001ba0010707070700b00e4b00e0b0fd25cdb0fd25d0010e02b70b00020df0e1bb0e1fd25e0e0,0xfd0a3f2e0fd24dfd24e0fd251505fd2520bdfd2540def320b0b00bc0fd25700dbbc0bc0f6d00dbbfbff5cf2ef8ef2edebdbdde0f2ef330bd0f2e0bdf2efd25ff,0xd26000f0bf2edef32bdbdfd261de0fd262fd2630bddb00fd264bdfd26500fd2660bdfd267def320bd0f320bdf32def3200bdfd26800fd26900db0fd26a0f6d00,0xfd26bfd26cfd26d0b0b00b0fd26e0b0101fd26f0101020200fd2700b000b0f320ba202ba02101202fd25502b00110bc0e0bc1e1b72210220ba001b7b022fd271,0x10220bd00102fd2722b00b70020e12926fd273b929df926212ca2e1b0e022fd2742df22bd2bdba621e0262fd214d1ce821e028211bd52fd259cefd25b252f1a1,0x1f3f21e1ba221ba1ba12121212fd21421fd2412fd25cfd2612fd271bdce221bd1fd2751bd2ce232132201bb30312322fd0cd22362e1d6a2bb2b5b512212e3020,0x2fd2622121020e022fd2762e1b02e1df22bd002e01212ba0220e022b02e0df2e100bd6442e0048201b94422b822482252bb22f40ba2e4fd2632d720210223103,0xe033130bdb800360e5b303103100b3b5b510010e71e00e010e0b70b00020df0e3408005408005010ba0e2bd020b70e444600410440bdb800480e2b60e0507ba,0xe4fd26400fd0cefd2750010e3bb29092fd24f0bbd10b82b90b92b80b0b02b0e00bd0fd25a0bb0bd0f29ca7f7a0f87caf8fca0bb22f660ca22cabd00ca07070b,0xbb0b0bb020200fd2670fd272002fd27620bbc2fd27722dfc2bd00bd2b0b00e1c200202020e0202002f0e002c60e1bf0e0b60e0f0a07ba0010e3fd2690e2f6d,0xb00d72db0fd2780010020020e7c10bf7c1bcbc0b311b3b4bebeb40f14ba0bcba0b601e3c17c17fd0a3baba0010b60110b63061c1c1bafd25f1bc1bce0bae23,0xba3fd279fd0cfbebe3b66be3beb6fd27ab6bffd27bb6b6fd27c11366316ba3bc11363131363b739393b7366fd27d366bb3966bfb031e131ba361336363e36131,0xf02311bf361e03313be131baba1bafd2601ba1bc3633636363bc635633befd27e36be3be3bebcbfbfbcbe11be1cfd4be1d4b3b0b0bed4fd27fbed3d4bebeb3be,0xbe5be9d39c56be9d46fd280b91f1011f581e2ba1ba1511511ba611ba61e151511fd206fd2171fd25cfd261115115e2b31b315f0c15fd2811b3811b38115c5fd2,0x82c55f0cfd283fd284c5fd220c5fd25bfd285fd2861e007010f02ba0fd28700ba4464040e0fd28800b0050e7b300bed300b4b00e2b60e0bf40800b640800fd28,0x9b3b310e04e0080410b90e0b340804b30b80e51e53131e051e0fd26201b01011fd28a212a1a1e0010e01e0313fd28bd4b41b011be1d3223d46232fd28cfd0cdb,0x3122bb2bb21bcbf010b611fd28dfd28e30110b631122b311ba0b37fd28f7b30b000b3b4b0beb3bed3b4114bcbf040b6bc4b38b30b6408b3fd290fd291f2af7bb,0xaba44646475f9f57fd207fd2632525e0b3b301104e0141b8b3224b38242b8b822bb2bb2e001010050e0500100bed300b4b00e2b60e0bf30100b630100fd29201,0x1303110e61100101010fd293303010e0530603b80fd08f0e5441414410540514bfbf44be4be440fd2944b604101405b6b00f2b41fb04e604ba4ba6406441505,0x44b4040fd2080e0fd2640554fd0d044fd281441404b601411b64b8fd2954fd0d004b604b4b600b600fd296f2cfd140b31ba1fd045b344ba4ba407b3bf055bc75,0xfd1ba57fd209fd2651515e000b3b4b0beb3bed3b40fd297b304bcbf0401e2b3b3004040b610b64081b8b3e04b38b34b3b8b8b6b3fd298b6b6fd2991e08418446,0x4146414484484e184845454418bf8bf1154bc41d65154848141fd2181fd25d1b31548848b7b04948994b7488fd29a488bb4bc8b341e048448448141fd29341b3,0x48148b848848455b3fd29bb35b31e2051e0bc0e011bed311b4b00fd29c10110b601bcbf1b381e33131e051e0fd2661e0a1a11001010b6130110b6fd29dd4b653,0xb66b83b8b6fd29eb65fd29fb6b6fd2a0110f2dbe7f7d0b8bef90be0bef670bee1bd0be0bebefd279fd27e090f95be907fd1bc0f6b70fd20a0e0fd2670d3be07d,0x30b0bd0b00bd0bdbd0fd28bb80b8fd2a1bebed3b8bdf0600fd295bdb8b80b90b8fd29db9b0e000fd2a200f060bb0fd2300bb0fd2a3bd0be0bebed3d3fd2a4fd2,0xa5090d3be9d390b0b0beb4beb40b4b40bed3b4beb4fd2a60b4fd2a7bed30b4be00beb4b4b0b6b00f3dbe7fd1420b8befbcbe0befce0bd0be0bebeb6fd27a090b,0x6be907fd1bd0fd1d770fd20b0e0fd2680b0bd0b60bd0bdbd0fd28cb80bdfd0d100b6bdb8b80b60b8b6fd29e00b600fd0d10fd2a80b60b60fd2a90b6b60f5177f,0x590f5dfd04df91fd04db422b40220b600b6b6010b6107fd1be0fa4702020fd20c0e0fd2690bfbf01b60010b6b4fd0d222fd282b40220b6fd29b00b6e0fd2aa00,0xb6b602fd2a22fd0d20b4b6002b620be02be0bbb600b60b60bfbf0b6b6b00010b60701ba00f53fd27b00f5370e0b00e1bc0e1fd26a0e3fd0d3fd28301b30f0a0f,0xd29800fd29f0be0d3b40b00e1f0ada0fd0d300c90fd2a80e2b60e0bf00f0f00b60e1b600b60e1fa977fb20f89f53fbdf53dac9c9da06f531bb6010f53bb0c900,0xc907070da0da010bf010bc00fd21900bb0e1dafd0d3c9c9fd284da08bb1bb8010bbbb0c900c90b7c29bb9dab7bbb0090c2bbdabb0da00c90b6b60bc0bbb6b001,0xbbbc00bbb60b60bbba010e1bf0e0b0b30100b4b000bed30e2bf0e010e0bb070faafd27c00faa70e2fd26c0e3fd0d4fd285f0f0fd29900fd2a00e02b70fd0d40,0x20fd2a900b60e2b600b60026012106010f0fbfbf0bc0fd20d1280121082fd0d4b7b0092fd2ab990b70b6b60bc0b6010bc0770fb7faafd175faab722b70220f1,0x900f19070702020fd20d0fd21a00fd25efd26bfd26d0e1b7fd0d422fd286b70220f19f0f00fd296f1902fd2a32fd0d40b700200b60b6031131e031e031313131,0x3b731393136113611391136113113113e611361311361133131131e2fd26f1e13133131313131336fd2ac36636355b6b65114114414119411fd2ad41414414e2,0x1414141441e4bf4141e3441141e74114b7414941481148114bc11481141b7b04414141148141148148b848848455b3b3501101e1b72210ba22ba006212601ba0,0x10101020201b00010fd27001b0bf0b0010b0fd27000b000b0b7b022fd2ae1022008212801d200102fd2af2b000b7292b709b700201100b60b600bc0b60b60bc,0xb011f7f01e1b7221062126010ba22ba0ba00101010202010b0010b0010010e2b7b022fd2b01082128010220bd0010b729bb92b7b0b00902bb2b00b70020110b,0xc0b60b60bc00b60b602126212921e021e021121e021e0212fd2ae212fd2b011d3212122cf2211b7122fd2b12cf22b32521e121e2221e2211211212e0fd27121e,0x251221e252c5204410e04100fd2b200104841044b3040e41010110ba0010e0fd2b3001010e52002cf00b4b70e31e00e34122fd2b4021248244122421b9224842,0x242e2b32121022fd2b522010022b72e0cf2e100bc211221fd1bf2e45120210220b0b2909b2fd2ac0bdbd0b8b2b90b0b2b80b00fd2af0b00bb0b029092cf0b0d3,0xb0b2b2f410b2e10220c422b2c400b20b2fa10b0b20b00e0fd2720b0202cf0bd0b00b0bd0220b8fd2b622cfb2bd00b22b7b70e1bd00269696969696969696969,0xb966b9fd20efd21bfd242fd274b966b9fd075fd27ffd2b1fd075b9b96b9b966b966b06b96b969e0fd075fd2b7fd2b8fd075b96b964e264149468b94989464884,0x66b9b9486646451414464189468fd2b9414844846646645454418fd2ba114841141fd21c1ce1b3154881e0458b3485511b9481141415b3b35489946486b04946,0x414146412fd2bb4821488211458b348554e2242488426b9b9482646452414e2664264545441b92482e2b3254821e0b9414152b32494546494541414541a54811,0x45548a548a51e04e264148546b94864564a514144544545454a54a5441141fd21e1fd27515fd2811a54141451e15a5fd2bc5a5252f032e1b3c6c622fd2b72f0e,0x22b3252926292625f8025e1f97225e2fd2bd6212651252b32e2c5fd28225f0c212fd220212fd2beb32255f0c55fd2bc5b382128515f0c5c5fd2bf25255c5d0fd,0x2bfb39f07fd2c06b9c56b3f0799c565151fd2c16c51fd2c2fd2c3c5fd25bfd2c41b385151b385e0c5fd2bfc6b355f01b3f07b3f07b3d0d0b3f07fd2b8b3f07ce,0x5b3b35f525f815e2ce5f475e2b355b3cefd21ffd243ce5c5c55b35b35e4c5fd2bf5f0c5410fd2c50148410408441847040e5488488f4848489949488fd092011,0x450b348054e28448411bb480140414e1084884540448b848040450e136631483641363131363b739393b7314139483bc48364bc3648364836363636363636363,0x648364836483648433436131ba1ba1ba153633634343434336c836636355fd2c6bb5047448894e50646646404480fd2c70ba48470447040e548846488fd2c848,0x486f48066480b3480b348448466bb4806404648b848040480e168686e6868686886686b8ba6bafd223babbb3fd287bab36f4866fd2b96868686866b8fd2c96f4,0x8b86b36b3b3fd2cabbb3010fd2c580fd2c7004740804800484e10e28fd2cb001008fd2cc008f6c0e341408810e047040e81101e106117601818101ba0b300108,0x101808807070bb0e0bb00fd2880fd2b30081178018f6c18fd2ba101fd2cd8fd2cb080010b779097b70b90b001010bc0b60b60bc0b8fd2ce8f6c0800b30e24414,0x400f6c410447040e610110ba0010410048440e22002cf00b4b70e31e00e2]) c l7 n7
  have l8_4:=lSF2 r_d_8_4 545 r_x_7 (dH r_P 5372 45 [0x4e2240488948448428b940480474e08484e2084284840440fd2cb04842040e544844808b9404042b848040420e2474484989488fd2c8494e50848848404480fd,0x2cc0cf48470447040e5488488b008b9480b3480b348448488bb4808404848b848040480e25705e1b458b405fcf05005b3601065105070b40b40e3b600b3010b6,0x10b3b4b358b3b40580580085880108510b3b8b4b30b400b4b4b7090b7b490b300b600b30bf010bc088011001bb6bb0622102201221500100fd2cd00bb02020e,0x22020e22bb06b9011b9bbb9fd2cf0e22bb2b902b92e0b950022880e1500207700b889b898c8b8fd2c9098e10c88c8c80c28b88b30080b80fd2ce0b00b807070e,0x27070e18b8b80b8b9c2b8b8b90bd0b80b80bdb8b8bb8b80b888b888c2800b38e00e1b300b3050f0dfd2c60fd2ca00f9964040ea2002f0e00b4c60e1bf0e0b60e,0x5b3b350e0c70404100404b30e531131e031e0313131313b7313931391136113bc1135113131331313e3113613131133131131e5313313113113131336fd2d03,0x66353aa55a1121e02121e121e0212b72129212b02128211bc211b62121e121e22211221e22112112e3fa621221fd28a21e1221e0221e222fd2d12b9252725272,0x2ab22ae1622aafd2d0292b9a9622ae22ab92b2fd1e822fd22622fd2762b02b92b02fd2d12e2fd28b2ab8b8bb2b8ab9ab9b9b8b9fd0cdfd2d222b9ab9ae12b8b8,0x266a2fd2d3bbfd2d422b9c6c6292b9992b0abd2b9afd2d52bda2b8252253231220202e4525020e05e02fd2d63232122fd2d32e1c62e1f0e3232e1a2e2bcbf020,0xb62e0bf3012083215231132fd2d7bb253353bb2fd0cd2bb36aab35b3225e2705075e0050e0b8bbfd2d4bbb8b45d05b4bd5f07b35a22abc00bc051101a501050b,0x601051101abc0b7b4909b4b70bf05080bc01101101e1b41510150a5005101010b40b40e3b6005b4515510150a010110b8fd2d5b4b90b400b400b600536631483,0x641363131363b736993936b7b0394831413bc48364bc364348363e06336363348364348364433436131ba1ba1ba153633634343434336c836636355fd2d8fd2d,0x9521284284282e012722fd0d52e0fd2da2e172b3282464824e022482e1b32421b922482482e0b842e2b32582e012e1f7011fb3226117621e282217221b317128,0x828121822b82b82e0fd2282fd244227fd28f2fd2b57281121782fd0d5b7b0292fd2db992b721212b92b02bc7b62b67bc8fd0d522fd2bb17221817122fd2dc2fd,0xd5282727272212122d640124280022b72e0cf2e100b3241421124e021b92248422b822482e3b3fd2dd225b3422482e1b3212021022488b04e2242488fd2de28,0xb9b9484848494948482fd2da482cf48828b9488b3488b32484e2884284848448fd1c32482e2b32b34828e0fd2df4848b32b3205705e1b458b405fd1a105005b3,0x601065105070b40b40e610b6010b3b4b358b3b40580580085880108510b3b8b4b30b40b30b4b3b4b7b3b0090b7b49b3900b600b30bc010bf0b3088b9fd2e0b9f,0xd2cf212602202b922fd2df22112005010100fd2e10b9002b906b908800b900b9011062210220500102020e62bb2b9050020e12b889298c82b82fd2dc2b82b08b,0x8b82b8b928b8b02928992b82bdb3b82b8b3bd28c828e1c8c822c88b8228b38b882b8fa228b82e6b82b38b82b8e0bb88b8fd2de228b8b88b38b3288b32b82b32b,0x82252fd2d80220e022c62e0f0e2e20b602bcbf42bc20140822bff98264242e7b320250c7c74282412b9224242252e1b325e064462fd2e2bb241144b82b82b348,0x5522b355fd2d90770e0b3b4d0b3e0f07b455bc00bcbbf6877bbfd245b3b30550b8b3522531131e031e0313131313b7313931361139113bc11351131131133131,0x3e3613113131133131131e5313313113113131336fd2e3366353aa55a01e1001e201e6011010010110110110101010e0bb0e21e001e00119011b7010b0010801,0xb6010bc1e301e0fd2e1010010b9fd2e46b9050050e21101e1b41510150a5010511a501051101010b40b40e210b60105010b60105b4515510150a5010511abc0,0x105110b8fd2e5b4b90b450b606b45b4b7090b7b49050b60b605050bf080bc01e7616161615151e3b9161fd22a1bb1b6156b916b91b91b9151516b9fd2e66b9b9,0x5b6655b6b650b9a909afd2e30b00fd2e40b90b0ab9b90b8b8c2b9fd08ffa70bd0b9fd2e5fd2e60b90b9bdf060ab20ae10a606a6aa00a0a0b200fd22b00bb0707,0xe2b8ab9b8b8bbc2b9ab8b9aa00a6e000fd2e70bb0a00a05050e22002f0e00b4c60e2b60e0bf00b330310e3550050505303b80fd2e700303b80e531131e031e0,0x313131313b731393136113611391135113131331313e3131311351133131131e5313313131311311336b8366353aa55a1101e00101e101e0011b70119010b301,0xb3010bc01080101e101e50110100101101101010e3b30101e301101100110b3b8b4b30b400b40e2ab20ae10a606a6aa00aab8090b9a90a0b20e27070e2b80b9,0xb00b80ab30b3b3ab3b3aab8bd0b8abdabdbd6e00e2b80b90b90b8a00ab3b8b3fd2e8090b8b39b390b8b801101e1616106116601061660500101010707010fd2,0xe9010b30e56b316b310811b3801011b30150010b7b39b396b7b3b0090b3b86b3050050110bc0b3080bc00b30b3026012106010fd2ea0b301280121082b3b7b00,0x92b3990b70110bc0b3080bc01101e162210622605001010102020e56b322b310212015b300b3102b82b30500200b30b30355314835413bc3131353b739393b73,0x548354839453141364345353e05335363345364345354433436131ba1ba151a3533534343434336c8366353aa55a01100511a501e2b41510150a001085051015,0xb40b40e35050051101abc0b7b4909b4b70bb050fd2eb050101050bcb4515510150a0010b8fd2ecb4fd0d70b400b400fd2ed0050a50ae1522a022005212501a0,0xa0a0502020e2105010fd2ee00fd294005e0225a05225005212bc01a00a02fd2ef2fd0d800b7292b709a0020850050500bc01050bc0a50ae15a5a05a1a5010a5,0xa00a0a050707010fd2f001050e555a55a0bca1a50105a550a00a0b759595b75b0090c2bb8bb0a00a0580bc055b90105bc00bb505050b8a909ac80b80fd2ec0b,0x80b0abdbd0b80fd2ef0b80bb0b8a909ab80b8b80a70ae10ac80b8abdaab800c8a0a070e270700fd29500b80a8088a88aabd0b8ab8bd8e000fd2f100b8a00a050,0x500fd2ed0b605bfbf0b40b40b605005bb0b601005b6b905705e1b45c7b405f9a0b66006505070b40b40e3b600fd2f2b4fd0d95c7fd2bcb405c70c7b601051b60,0xb8fd2f1b4fd0d90b400b4055fac9f82989fd2f38fd2f49899899fc69fd1a49b39fd1ab98fd2f5fd2f688b9b98fd20ffd22ffd246fd277b3fd2a1fd2b6b39e08f,0xa7c68b0b98b38b38b9fd2d28fd2deb98fd089b38b3fd089b3fd2f7fd2f8b30770b8f03f44b80fc722f690f0322f03bd00bdfd2f9fd2fa090fd0baf03907070fd,0x21000fd2470020200fd2a200f060b00fd2300b00fd2fb02fd2d320fd2e7b8fd2f722f0eb8bdf0600fd2f1bdb8b80b90b8fd2fcb92c6c60bbbd0bb0bd0bde0f06,0xf0e22c6090b0290bbbb0bbbb909bbfd2fd0b00fd2fe0bb0b00b8bbb90b9b8b80bdbdc2bbf07fd0da0bbc60770b8f01f92b80bbe0f6a0c2bdbdc2bd00bd0707,0xbb00fd248007070e2bbfd2d4b80bbc2fd2f8bdbdf07c2bd00bdc2bbd00bd0bb0bbbdc200bd0e0770b355b3b422b40220bc00bc55100220050b63065b6f35c4b,0x6c4fd2fffd0dbfd2bdf35b6fd3003b63fd2f9fd0db3b63f03f355b65e0b6b6366316ba3661363131363b739393b7396bf3bc51396b6365136535ba3e65f0d365,0x35b636563363663c4bac4ba5bac45363363636356356336fd2fa36636355b6b65057007c40010e050702020e4b60e0bf00db0e1b60e1b60010b42f0a0fd30100,0x10020020e57050e070502020e4bf0e0b60e0107fd2ff00fd04f0e1b60e2b600b6b42db0fd30200fd3030020020e5760171060b6b6780171082b709290b70b00b,0xf0bc010bc0b60b6010f7177f830fb8fd04ffbffd04fb422b40220bd00bd0707020200fd2320fd2490e0b60b60b4fd0dc22fd2beb40220bddb00fd2f2bd02fd2f,0xb2fd0dc0b40020e1b35b3f0dfd304b3fd3055b3f93fd3004b64070700b6b3fd301b6b6fd30200b422b40220c7bcbf0c70b6bc551b3b4fd0ddb3b422c70c70b65,0xb64085b8b34b34b3b35b65e0b3b68484464189468fd30641484484e284845454418d681484855fd1db44884fd211fd233fd24afd2785b3fd2aab35b34884b74,0x9494b7488bf4bc514bc8b34851488fd0dd4484845fd2d648545b348548b848848455b3b35e20750e0b452f0e25b4c60220bc50b605bcbf5b3855313100b651b6,0x1fd3035b4fd0de5b4225050b6530150b6fd2fcfb13b83b85ab6ae05b60b60b600fd3070b600b6b60b6fd30802b60b4b60bfbf0bfbf90770f43f14f45f14b422b,0x40220b600b6070702020e5b4fd0df22fd2bfb40220b600b602bb2bb020020bfbf551036505b6c4fd309b6c4b633fd30a3b6f01fd30bb6b63655b6b60e0770b35,0x5b3b4bdbdb405bb0bc00bc77f14f940e1fd0e0fd2c1bbbb5b6bb5366316ba3661363131363b739393b73bc51396bf396b6365135ba365336363e36535bb35b63,0x6563363663c4bac4ba5bac453633636363535336fd2fd36636355b6b650f720fd30900b600b60e010fd30c0fd30d00b4fd30e00b4fd0e10e1fd3070570e55070,0xb40b40e5b4fd2c20e477006717601fd15df72fc0f72b4f72cbb40f72f9b0d200f720b6b607070b40b40bb0e0bb00b60b60087101780b7b4909b4b70bf0b0010b,0xc010b60b60bcb4fd0e1cbcbfd2c3b40fd2d7fd2e20d200d20cbfd2feb4fd0e10b400b400fd30700d2010c400d20010e0b6010fd30f002cf00b4b70e2570e1507,0xb40b40e9b4fd2c40e331131fd30cb6105b60315b3583b6b8fd310b8b636aab65e57050700550e15b4d055bdf07b405b30bc00bcbbbbab65ab644fd30ab6fd30,0xdb6fd30f551048505b64b8b3b8b3b34855b6b3fd308b35fd3115f14b30707e000b3b4d0b3e0f07b405b30bc00bcb3b30e1b8b35b6b358484464146414484484e,0x184845454418d6814845fd1ce5484884bbfd234fd24bbb5b3b3548848b7b04948994b74bc51488bf4bc8b3485148448448545bb45b348548b848848455b3fd30,0x8b35b30b6b6909b6fd30b0b60fd30e0b60cf0b8b6fd3100b6b8b8b4b6d0b00bdbd0b6b60770b8f01fc1b8b4bdbdb40bbbb0bd00bd07070b40b40e5b4fd312bdb,0xdf07b40bbb80bd00bd0c2bbb4bb0b400b40bd0b60bbbd]) c l7 n7
  have l8:=(LNa (LNa l8_0 l8_1) (LNa l8_2 (LNa l8_3 l8_4)))
  have n8:316=r_d_8.length:=by decide +kernel
  have l9:=lSF2 r_d_9 316 r_x_8 (dH r_P 2752 31 [0x1b0f041991b01b91b01f081b09919b7b01b0b0f361b0b0f371bfb0b0f15f1c1b0bfb0bfd919b01b01911dc1f1619191616161611b01e0f1d191b71b0b01b0f1e,0x1b0f381b0bfb7b019f4c1f1f1f4d1bf1f171b79f20b7b09b79b79bff4ef21bf1b0b01991f041b91b91f6e6b019e01b06f041f396f041f226bf1f3a6f041bf1b0,0x1919b01e1919161dc6f23161611f3b1e0f1219161f24f251f26f181f4ff271fa8fa56fd0e419f501f3c1f281fa51f1a169f296fd0e496969fa5f10f2afa51b9b,0x91b01f2b1f041b01996b019e01b06f2c1f2d6f3d1f515bf1fa95f4a1bf1e29b91b919919161615151e39161f521f3e1fab156fd0e619f7018181515169fac6fd,0xe6959695fd122f7151b9dc1b01fd1241b91b01991b09b99d8196b9b0c61b98fd1251b98fd1261bf5f731b95bf1f161e0dc1b91919b991b99b9161dc6fad151d,0xc5f741e39161fd12a1f751f55156b919b918181515169f2f6b9959695f76f5656f30dc6b0bafae6f04bab06f2c6b96b96faf6b09fd1339d8996fd0e8b0c69e06,0xbffd134f776f4af35bf69696969e4dc6f30996969ba66ba6996baf78babbbafd137baf356fd0e899f796bbf576f3ff406f356f7a669f586fd0e896969bbf7bbb,0xf356f30dc6b0bafb06f04bab06f3d6b96b96fd1406b09e16b09e06bff7dfd1426f4af49bf69dc6f23969dc6fad9e26f309e1dc6969ba66ba6996baf59bafb2ba,0xf7fbaf496fd0e999f416f80f816fb3f826f496f83669f846fd0e996969f49fd14df85f495bfbf6b05f5a6f045b05f4a5b95b95fb46b09e15b06f4a5f866f4a5f,0xd1529e0696959dc5f749e269695bf9e1bfba55ba6996bafb5bafb65b6ba56fd0ea99f5b5f5c5f8755d955f5d569f896fd0ea959695b6b651b0191fb7191b011f,0x3b1e2b7181ba1ba1b31ba11b0b01b0d61b0b7919b7b01b0b0fb81b0b0f431bfb3fd15d1b0b3bf1b0b91b01b01b71b71b01b01b01b3b7b018fb9181818181b7b8,0xfbab7b0b8b7b3b7b3b3f8afd161b31e6fbb191b9196161616151511b0b91b01b91d6b91b0161f8b1f5e1f8cf5f1f3151b0b06b916b91b91b9b9f60151516b9b0,0xc6196b99d81b0b9f8d1b9b9fd16a1b95bf1b95fd16b1bf6b9fd16c6b9b95b9655f61f8e51b019191f8f1b0b01b0b91b0b7b09d819b7b0b0c61b0b0fd1701b0b0,0xf901bf5b0fbcf911b05b0bfd91e5b7161616151511b01b01b0b91b71b71b01b01b0fbd1b05b7b016b91b91b915151b7b0fd175b7b0b0b7b0b755fbef4451f041,0xd69dc191d6f92fd1791b9b91b0b08b019891b08d61fbf8d61f938bf1f458d61bf1f1d11f121e28181ba1ba1b31ba11b01b91b0b91b8181fd17d1f941fc01b38f,0xd0eb18fc1181f648fc2181818b8fc38fd0ebb88b38b3b3fc4fc5b31b019b0dc1fd186b0f96191b011f241e2b71ba1ba1ba1ba1ba11b0b01b01b0b9fd1881b01b,0xf97f981b0b7b09d819b7b0b0c6b0b0fd0c41bfb0b0fc6fc71b0e0bfd91e2b71b7b0b0f651b0e01b0fc81b0b0b7b01b0fc91bb1fca1f0a1fd1911b7b0fd192b7,0xb0b0b7b0b7b0bbfcbbbf0ab0f05f25b0f52f05fd12af05b0d1d1b0f78f05f59f05fd194fd195f059fccf04f059d2f05fb5d2b0f8bb0fd17db0e3f65b0b0f46f3,0x3f46fd0c4f33b0f66b0d2b0fd0ecd1d1fcdb0fd19bf67fcef47fcff99fd1a1b9f68d6f9ab9d2fd1a4f69d2b0d1f6ab0fd0ecd1b0b0d19b0b0d19b0d1b0d2b0e0,0xd2f9bfd1a8d2d2bffd1a9fd1aafd1abfd1acd2bf1b019191fd1ad1b0b01b01b91b01fd1ae1b0b7919b7b0e0fd0ec1bfb0fd1af1b0b0bf1e5b71ba1ba1ba1ba1b,0xa1e3b71b71b0e2f9c1b01b0b7b01b0f9d1fd1b21fd1b31f0f1fd1b41b7b0fd1b5b7b0b0b7b0b7b0f0ffd1b6f9ef0fbbf04f1b9bb9fd1b8f9ff46f33fd0ecbbd6,0xfd1bab9bbb9fd1bbfd1bcb0b0dffd1bd9d8bb9b0fd0c4b0c6b0e0bbbffd1befd1bfbbfa0dbbfb0f1ef1bf26f18b0f3ef1bf75f1bb0dfdfb0bbf1bfb2bbdbf1bf,0xb6dbb0f5eb0f94b0e3f46f33b0b0f9cb0fa1fd1c2b0fd1c3dbb0fd0c4dfdffa2b0bbfd1c5fd1c6bbdbfd1c7fd1c8dbb0dffa3b0fd0c4bbb0dfb0dbbbfd1cabbd,0xbb0f38f02f4ff27b0fabf02f55f02b0d3d3b0fd137f02f7ff02bfb6f02b6bff02fd1cbfd1ccb69b6f04f029b0f8cf5fb0fbdfc0b0e2fc8f66b0fa1fd1c2bfb0b,0xfb6b0bfe2b0fd0edd3d3fd1cdb0fd1cefd1cffd1d0fd1d1bfd9b6b6fd1d2bffd1d3fd1d4b6b9b6d6fd1d5b9b0d3f6bb0fd0edd3bfb6d3b6bfd3b0b0fd0edc6b6,0x9b6b0d39fd1d7d8bfb6fa4b6bfd9fd1d9fd1dab6fd1aab6fa0fd1dbfd1dcb6b0b01b019191fd1dd1bfbf1b01b91b01fd1de1b0b7919b7b01b0b0fd1df1b0b0fd,0x1e0b6b0d91b011fa81e2b71ba1ba1ba1ba1ba1e0f311b011b71b71b0b01b0fd1c31bfb6b0bfb0bfb7b01b0fd1e11fd1e21fd1e31bf1b61b7b0fd1e4b7b0b0b7b,0x6b7bfbfb6b6bf9e2b99b9b9c6c69b9fd1e59d8b99b99b9f4c9f509f709b99f799f419f0c9f5b9fb9b9b9fc1fc9fcdf9dfa2f0cfd1cdfd1e1f0cfd1e6b9fd1e7b,0x9f0cb9fd1e8b9f0cfd1e9fd1eaf0cf1f8f3c88f2c89fd1ebdc8fd1ecfd1edfd1ee898e5bbf578f80f818b38f5c88b0fd1effd1f0fd1f1b08d68b9b988b8b88bb,0xfd19bfd1b2bbb3fd1cefd1e2b38fd1f2fd0ee8b08fd1f39d8898fa7b0c6b9e08bfb3fd1f48fd0efb3bf8fa788fd1e68b9b9fd1f58fd1f2b9b98b38b38b8fd1f6,0x8fa7b88b38b3b3fd1f7bbb31e5616161611fd1f8191b9195151e0b911f641b9161f671fd1c51b01b91b01fd1f91fd1cf156b916b91b9b9fd1f5b9b91b91b9b95,0x1516b9fd1fa6b9b96b0b9c6191b069b9d85b965b9fd0eeb95fd1fbfd1fc55bf1b95fd1fd1bf8f3d89898fd1fe8b0fd1fffd2008d6fd201b08fd1f2fa78fd0eeb,0xc6898fd2029d88b0b9e08bfb3fd2038fd0efb3bff4d8f288e6f3ff408fb3f828b38f8788b9f60b98fc28b8b88fcafcefd1b3fd1c6b3fd1d0fd1e3b38fd0ee88,0xfd1e788fd1f2b9e1fd2048b38b38b8fd2058fd0eeb88b38b3b3fd206fd207b31b919191fd2081b01fd2091b91b01b9b91b06b99d8196b9b0c6b9b9fa71bf5b9f,0xd20afd20b1b95b9bfd91e5616161615151e3b9161f471bb1fd1d1156b916b91b9b91b9e0fd20451516b9fd20c6b9b95b9655fd20dbb51e56161616151511fd20,0xe191b9191e2b8161fd1a41fd1c71b6151b01b91b01fd20f6b916b91b31b315b9bf5b91bf1bfbf6b8fd2106b9b85b3656b0b9c6191b069b9d85b6b65b3fd2111b,0x91b9b3fd2125d9b95f4a59595fd2138b05fd2148d65b05bfbf8b059895b08fd0ef5f6d8fd0ef5fd2165b9b9f175f1a5e28585f7a5f8355d955f5d585588b8b88,0xfd191f69fd1b4fd1c85b6fd1d2b65d98fd0f058fd1e8585855bf5b95b9bf8b8fd2178fd0f0b85b3855b6fd218b65d9f209f299fac9f2f9f589f849e2f069f899,0xfbafd16cfd175fc3fd192f6afd1b5fa3d899d8f06f6bfd1e4f06fd1f6fd1fafd205fd20cd8fd21999d8d8f06fd210fd217f06c6e0f06fd21afd21bf06f069d89,0xf4ef0df10f0dfd122f0df76f0dc6e1f7bf0dfd14df0dbfb6b6bffd21cfd21db69b6f4af0d9f8af61fbefc4c6e1fcbf9bfd1b6fd1cabfb6fa4b6bfd9fd21eb0b6,0xfd1aab6b0fd21ffd220c6e1fd1e9c6fd1f7fd1fbfd206fd20dbfd9b6b6fd218bffd221fd222b6b9b6fd0effd223b9c6c6fd21ac6e0bfb6b6bfc6b0b69b6b0c69,0xbfd9bfb6fa6bfe2b6d0fa6b6f4af349b69fd225fd226b6b0fd227fd228b6fa0fd229b0b6fd0effd22ab9b6b9fd22bfd22cb6b0d0fd22d9d8b69d0d0b0c6bfe0b,0x6fa6c6f21f34f2af34f71f34f56f34d0e1bbf34f85bbbfb6b6bffd161f8ef44fc5d0e1bbfd1a8f9ebbbfb6b6bfd0e1fd1ead0bbfd1fcfd207bbbfb6b6bfbbd0f,0xd21bd0d0bbbfb6b6bfe0b6fa6bfd9bf]) c l8 n8
  have n9:27=r_d_9.length:=rfl
  have l10:=lSF2 r_d_10 27 r_x_9 (dH r_P 64 33 [0xf08dcf36dcf37dcf15dcc6dcd8c6f1cdcf16dcd9dcf1dd9f1ef38f4cf1fc6d8d8c6f4df17f20f4ed9f21f6ed9c6fd0f1d8d8f39c6f22f3af23f3bd9f12f24d9c,0x6d8f25c6fd0f1d8c6d8c6d9d9f26f18d9]) c l9 n9
  exact lSr2 r_B l10

def T_raw:=18302053865980032887
def wit:Circuit:=⟨[⟨.or,[0,2]⟩,⟨.or,[4,5]⟩,⟨.and,[6,7]⟩,⟨.and,[0,1]⟩,⟨.or,[9,8]⟩,⟨.not,[10]⟩,⟨.and,[2,3]⟩,⟨.or,[12,4]⟩,⟨.and,[2,5]⟩,⟨.or,[1,14]⟩,⟨.and,[15,13]⟩,⟨.or,[16,11]⟩],17⟩
theorem wit_legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxHeartbeats 0 in
theorem wit_ok:∀ x:Fin 6 → Bool,wit.eval (List.ofFn x)=fO T_raw x:=wOK wit_legal (by decide +kernel)
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) 12:=⟨wit,wit_legal,by decide,wit_ok⟩
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) t):12 ≤ t:=by
  by_contra! hlt;exact tS1 (T:=T_raw) (Tp:=r_T) (V:=12) (p0:=0) (p1:=36) (by decide +kernel) (by decide +kernel) r_B (by change Lw true r_R r_T 11;exact r_L) h hlt
end PEqualNP.Outside.V_meta_128515__k12
theorem PEqualNP.Outside.V_meta_128515__k12 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18302053865980032887 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18302053865980032887 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_128515__k12.upper, PEqualNP.Outside.V_meta_128515__k12.lower⟩
