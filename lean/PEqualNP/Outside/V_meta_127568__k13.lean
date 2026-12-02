import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127568__k13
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
def y2:=0xff00ff00ff00ff00
def y3:=0xcccccccccccccccc
def y4:=0xaaaaaaaaaaaaaaaa
def y5:=0xffffffff00000000
def y6:=0xaa00aa00aa00aa00
def y7:=0xcccc0000cccc0000
def y8:=0xff000000ff000000
def y9:=0x55ff000055ff0000
def ya:=0xf000f000f000f000
def yb:=0xffffaa00ffffaa00
def yc:=0xff000000ff0000
def yd:=0xffffffffaa00aa00
def ye:=0xcc00cc00cc00cc00
def yf:=0xfaf0faf0faf0faf0
def yg:=0xfff0fff0fff0fff0
def yh:=0xfff0f0f0fff0f0f0
def yi:=0xc0c0c0c0c0c0c0c0
def yj:=0xfff00000fff00000
def yk:=0xffffffffff000000
def yl:=0xaaaa0000aaaa0000
def ym:=0xa0a0a0a0a0a0a0a0
def yn:=0xcc000000cc000000
def yo:=0x3333000033330000
def yp:=0x3300ff003300ff00
def yq:=0x5500550055005500
def yr:=0xcccc8800cccc8800
def yt:=0xffccff00ffccff00
def yu:=0xf0f00000f0f00000
def yv:=0xaa000000aa000000
def yw:=0xff000000ff00
def yx:=0x50f050f050f050f0
def yy:=0x44cc44cc44cc44cc
def yz:=0xff00aa00ff00aa00
def yA:=0xeeeecccceeeecccc
def yB:=0xcc00cc00cc00cc
def yC:=0x55ff55ff00000000
def yD:=0xecececececececec
def yE:=0x8888888888888888
def yF:=0xfcfcf0f0fcfcf0f0
def yG:=0xf0f0f000f0f0f0
def yH:=0xfffff0f0fffff0f0
def yI:=0xc0c0c0c0c0c0c0c
def yJ:=0xcccc0000cccc
def yK:=0x30f030f030f030f0
def yL:=0xaaaa0000aaaa
def yM:=0xcccc00cccccc00cc
def yN:=0xaa00aa00aa00aa
def yO:=0xf000f000f000f0
def yP:=4294901760
def yQ:=0xffaaffaaffaaffaa
def yR:=0xf0f00000f0f0000
def yS:=0x8888000088880000
def yT:=0xffffffffffff0000
def yU:=0xffffffffff00ff00
def yV:=0xffffff00000000
def yW:=0xf000f000f000f00
def yX:=0xccc0ccc0ccc0ccc
def yY:=0x3030303030303030
def yZ:=0xeeccaa00eeccaa00
def y00:=0xaa00aaaaaa00aaaa
def y01:=0x2222aaaa2222aaaa
def y02:=0x3030f0f03030f0f0
def y03:=0xcccccc00cccccc
def y04:=0xfafafafafafafafa
def y05:=0xfaaafaaafaaafaaa
def y06:=0x5050f0f05050f0f0
def y07:=0x44cc000044cc0000
def y08:=0x8800880088008800
def y09:=0x8800000088000000
def y0a:=0xffffff00ffffff00
def y0b:=0xaaaaaa00aaaaaa
def y0c:=4244435184
def y0d:=0xfcf0fcf0fcf0fcf0
def y0e:=0x33ff000033ff0000
def y0f:=0x7700ff007700ff00
def y0g:=0xffffffffcccc0000
def y0h:=0xcccc4444cccc4444
def y0i:=0x77ff000077ff0000
def y0j:=0xa0a0a0a0a0a0a0a
def y0k:=0x2a2a2a2a2a2a2a2a
def y0l:=0xaaa0aaa0aaa0aaa
def y0m:=0xc000c000c000c000
def y0n:=0xff005500ff005500
def y0o:=0xdd005500dd005500
def y0p:=0xffff0000ffff00
def y0q:=0xeaeaeaeaeaeaeaea
def y0r:=0x5050505050505050
def y0s:=0xfcfcfcfcfcfcfcfc
def y0t:=0x22aa22aa22aa22aa
def y0u:=0xfaf00000faf00000
def y0v:=0xfff050f0fff050f0
def y0w:=0xeeeeeeeeeeeeeeee
def y0x:=0xff330000ff330000
def y0y:=0xfff0aa00fff0aa00
def y0z:=0xfffffffffff00000
def y0A:=0xaa88aa00aa88aa00
def y0B:=0xffff0000aa000000
def y0C:=0x2200aa002200aa00
def y0D:=0x55ff55ff55ff0000
def y0E:=0xfaf00000faf0
def y0F:=0xcc000000cc0000
def y0G:=0xcccccc00cccccc00
def y0H:=0xbb330000bb330000
def y0I:=0xffff0000aa00
def y0J:=0xaa22aa22aa22aa22
def y0K:=0x3f003f003f003f00
def y0L:=0x77ff55ff33330000
def y0M:=0xffaa0000ffaa00
def y0N:=4294963440
def y0O:=0xfff00000fff0
def y0P:=0x30f0f0f030f0f0f0
def y0Q:=0xcf0f0000cf0f0000
def y0R:=0x55ff50f055ff50f0
def y0S:=0x2222222222222222
def y0T:=0xf0000000f0000000
def y0U:=0xf0f0f0f0f0f0000
def y0V:=0xff003300ff003300
def y0W:=0xaaaaaaaaaa00aa00
def y0X:=0xaaaaaa00aaaaaa00
def y0Y:=0xf300f300f300f300
def y0Z:=0xa000a000a000a000
def y10:=0x3300330033003300
def y11:=0xeeeeaaaaeeeeaaaa
def y12:=0xa0a00000a0a00000
def y13:=0xfff00000fff0000
def y14:=0xfcf0f0f0fcf0f0f0
def y15:=0xfff0faf0fff0faf0
def y16:=0xaaffffffaa00aa00
def y17:=0x55cc550055cc5500
def y18:=0x3333aa003333aa00
def y19:=0xaa000000aa00
def y1a:=0x4444444444444444
def y1b:=0xeecceecceecceecc
def y1c:=0xc0c00000c0c00000
def y1d:=0xf00ff000f00ff00
def y1e:=0xffffffffff00aa00
def y1f:=0x8800cccc8800cccc
def y1g:=0x3330fff03330fff0
def y1h:=0xe0e0e0e0e0e0e0e0
def y1i:=0xc8c8c8c8c8c8c8c8
def y1j:=0xfcccfcccfcccfccc
def y1k:=0xffffffffcc000000
def y1l:=0xffff0000ff000000
def y1m:=0xcccc44cccccc44cc
def y1n:=0xaaa0aaa0aaa0aaa0
def y1o:=0x5000500050005000
def y1p:=0xbabababababababa
def y1q:=0xc0c0ccccc0c0cccc
def y1r:=0x77ffaa0077ffaa00
def y1s:=0x44cccccc44cccccc
def y1t:=0xf5fff0f0f5fff0f0
def y1u:=0xff00f000ff00f0
def y1v:=0xff00ff00ff0000
def y1w:=0xccc00000ccc00000
def y1x:=0x88aa00aa88aa00aa
def y1y:=0xeccceccceccceccc
def y1z:=0xafaf0000afaf0000
def y1A:=0xf030f030f030f030
def y1B:=0xcc0ccc0ccc0ccc0c
def y1C:=0xcc88cc88cc88cc88
def y1D:=0xba00ba00ba00ba00
def y1E:=0xb0a0b0a0b0a0b0a0
def y1F:=0xbbaabbaabbaabbaa
def y1G:=0x54fc50f054fc50f0
def y1H:=0xfffff0f0aa00a000
def y1I:=0xf0000000f0000
def y1J:=0xf0fff0f0f0fff0f0
def y1K:=0x55ff550055ff5500
def y1L:=0xaaffaa00aaffaa00
def y1M:=0x33ffffff00000000
def y1N:=0x4c4c4c4c4c4c4c4c
def y1O:=0xc0f0c0f0c0f0c0f0
def y1P:=0xaaaaaaa0aaaaaaa
def y1Q:=0xeeeeececeeeeecec
def y1R:=0x1010303010103030
def y1S:=0x3f3f00003f3f0000
def y1T:=0xc0ccc0ccc0ccc0cc
def y1U:=0xfa00fa00fa00fa
def y1V:=0xf0a0f0a0f0a0f0a
def y1W:=0xccc0ccc0ccc0ccc0
def y1X:=0xfff0ff00fff0ff00
def y1Y:=0xcc00cccccc00cccc
def y1Z:=0xe2eae2eae2eae2ea
def y20:=0xffff55ffff000000
def y21:=0x33ffffff33330000
def y22:=0xaaa00000aaa00000
def y23:=0xfffffffffaf00000
def y24:=0xffcc0000ffcc0000
def y25:=0x3333ffff33330000
def y26:=0xaa00eeccaa00eecc
def y27:=0x55f050f055f050f0
def y28:=0x3333220033332200
def y29:=0x55dd000055dd0000
def y2a:=0xaa22aaaaaa22aaaa
def y2b:=0x5550555055505550
def y2c:=2863311530
def y2d:=0xf4f4f4f4f4f4f4f4
def y2e:=0xa8a8a8a8a8a8a8a8
def y2f:=0x8a8a8a8a8a8a8a8a
def y2g:=0x3222322232223222
def y2h:=0xcfffcccccfffcccc
def y2i:=0x5f5f00005f5f0000
def y2j:=0xfafaf0f0fafaf0f0
def y2k:=0xafff0000afff0000
def y2l:=0xcc0c0c0ccc0c0c0c
def y2m:=0x3f2a3f2a3f2a3f2a
def y2n:=0xeeaaeeaaeeaaeeaa
def y2o:=0xc000f0f0c000f0f0
def y2p:=0xfaf0faf0faf00000
def y2q:=4127191280
def y2r:=0xf0f0f0f050f0000
def y2s:=0xaaaaa000aaaaa
def y2t:=0xaa00aa00ffffaa00
def y2u:=0xffffff0000aa00
def y2v:=0x22aaaaaa22aaaaaa
def y2w:=0x50f0000050f0000
def y2x:=0xffffffff55ff0000
def y2y:=1442775040
def y2z:=0xffffaa22ffffaa22
def y2A:=0xffccffccffccffcc
def y2B:=0xff0cff0cff0cff0c
def y2C:=0xd0d0d0d0d0d0d0d0
def y2D:=0x3232323232323232
def y2E:=0x5454545454545454
def y2F:=0x5f005f005f005f00
def y2G:=0xefefccccefefcccc
def y2H:=0x5555f0f05555f0f0
def y2I:=0xececccccececcccc
def y2J:=0xa0000000a0000000
def y2K:=0xaaaaa0a0aaaaa0a0
def y2L:=0xf0303030f0303030
def y2M:=0xffc0ffc0ffc0ffc0
def y2N:=0xaf00af00af00af00
def y2O:=0xa0f0a0f0a0f0a0f0
def y2P:=0xf3330000f3330000
def y2Q:=0xf030f0f0f030f0f0
def y2R:=0xfcccf000fcccf000
def y2S:=0xf000f0f0f000f0f0
def y2T:=0xee00ee00ee00ee00
def y2U:=0xfafaaaaafafaaaaa
def y2V:=0xaf0faf0fab03aa00
def y2W:=0xff000500ff000500
def y2X:=0xcccc040ccccc040c
def y2Y:=0xaa00fff0aa00fff0
def y2Z:=0xcccc000ccccc000c
def y30:=0xff000000ff005500
def y31:=0xcccc0000cccc44cc
def y32:=0xccccc000ccccc
def y33:=0x33ccff0033ccff00
def y34:=0xfc00f000fc00f0
def y35:=0x7744ff007744ff00
def y36:=0x5577000055770000
def y37:=0xccff0000ccff00
def y38:=0x88cc00cc88cc00cc
def y39:=0xfff05550fff05550
def y3a:=0xff00ffccff00ffcc
def y3b:=0x55f055f055f055f0
def y3c:=0x3333ff003333ff00
def y3d:=0xffffffffff330000
def y3e:=0xaaffaaaaaaffaaaa
def y3f:=0x5555000055ff0000
def y3g:=0xff550000ff550000
def y3h:=0xb0b0b0b0b0b0b0b0
def y3i:=0xf2f2f2f2f2f2f2f2
def y3j:=0xcececececececece
def y3k:=0xdcdcdcdcdcdcdcdc
def y3l:=0xfefefcfcfefefcfc
def y3m:=0xe0e0c0c0e0e0c0c0
def y3n:=0x5000f0005000f000
def y3o:=0xfaaaf000faaaf000
def y3p:=0xfaaa0000faaa0000
def y3q:=0xf0fcf0fcf0fcf0fc
def y3r:=0xf400f400f400f4
def y3s:=0xff44ff44ff44ff44
def y3t:=0xf040f040f040f04
def y3u:=0xcf00cf00cf00cf00
def y3v:=0xff0f0000ff0f0000
def y3w:=0xccc0c0c0ccc0c0c
def y3x:=0x3f00ff003f00ff00
def y3y:=0x3000f0003000f000
def y3z:=0xc0f000f0c0f000f0
def y3A:=0xccfc00f0ccfc00f0
def y3B:=0xcf000f00cf000f00
def y3C:=0xffff30f0ffff30f0
def y3D:=0xc000c000c000c00
def y3E:=0xf0ff0000f0ff0000
def y3F:=0xba00ba00ba00ba
def y3G:=0xb0a0b0a0b0a0b0a
def y3H:=0xfcfcccccfcfccccc
def y3I:=0xfcfcf0f0a800a000
def y3J:=0x77ccff0077ccff00
def y3K:=0xfcfcf8f0fcfcf8f0
def y3L:=0x70f050f03030000
def y3M:=0x55ffffff55ff0000
def y3N:=0x77ff220077ff2200
def y3O:=0x88ff880088ff8800
def y3P:=0x500ff000500ff00
def y3Q:=0xddff0000ddff0000
def y3R:=0xfff03330fff03330
def y3S:=1442795760
def y3T:=0x55ff55ff55000000
def y3U:=0x50f050f050f0000
def y3V:=0x55ffff0055ffff00
def y3W:=0xffaaaa00ffaaaa
def y3X:=0xf0faf000f0faf0
def y3Y:=0xfff055f0fff055f0
def y3Z:=0xffff0000ff00
def y40:=0xccff0000ccff0000
def y41:=0x3333ffff3300ff00
def y42:=0xccccffccccccffcc
def y43:=0xccffff00000000
def y44:=0x33ffff0033ffff00
def y45:=0x5500ff005500ff00
def y46:=0xc4c4c4c4c4c4c4c4
def y47:=0xa2a2a2a2a2a2a2a2
def y48:=0x3000300030003000
def y49:=0x8080808080808080
def y4a:=0xaaaaa8a8aaaaa8a8
def y4b:=0xceeeccccceeecccc
def y4c:=0x5000f0f05000f0f0
def y4d:=0xefffccccefffcccc
def y4e:=0xeeee0000eeee0000
def y4f:=0xecec0000ecec0000
def y4g:=0x1313000013130000
def y4h:=0xe000e000e000e000
def y4i:=0xa000aaaaa000aaaa
def y4j:=0xe0e0c0c0e0e0c0c
def y4k:=0xaaa00000aaa0000
def y4l:=0xa0a0f0f0a0a0f0f0
def y4m:=0x5555000055550000
def y4n:=0xe0e0a0a0e0e0a0a0
def y4o:=0xe0e0a0a0e0e0a0a
def y4p:=0xf0ccfc00f0ccfc
def y4q:=0xc888c888c888c888
def y4r:=0xc0c0c000c0c0c0
def y4s:=0xffc8ffc8ffc8ffc8
def y4t:=0xfcf8fcf8fcf8fcf8
def y4u:=0xccc8ccc8ccc8ccc8
def y4v:=0xc000c000c000c
def y4w:=0xfffafffafffafffa
def y4x:=0xc0ff0000c0ff0000
def y4y:=0xea00ea00ea00ea
def y4z:=0xc000c000c000c0
def y4A:=0xf0c0f0c0f0c0f0c0
def y4B:=0xf0f00000f0f0
def y4C:=0xf0c0f000f0c0f000
def y4D:=0xccccccc0ccccccc
def y4E:=0xc000ccccc000cccc
def y4F:=0xc0cccc00c0cccc
def y4G:=0xf3fff0f0f3fff0f0
def y4H:=0x3fff00003fff0000
def y4I:=0x2a2a22222a2a2222
def y4J:=0xcf0fcc00cf0fcc00
def y4K:=0xf3ff0000f3ff0000
def y4L:=0xc0ccccc0c0ccccc
def y4M:=0xf000ff00f000ff00
def y4N:=0xa0aaaaa0a0aaaaa
def y4O:=0xba30ba30ba30ba30
def y4P:=0xb3a0b3a0b3a0b3a0
def y4Q:=0x4500450045004500
def y4R:=0x4050405040504050
def y4S:=0xfcfcf0f0fcf00000
def y4T:=0xffffffffffffaa00
def y4U:=0x5500000055ff0000
def y4V:=0xfffffffffff0aa00
def y4W:=0x22ffaa0022ffaa00
def y4X:=0xdd000000dd000000
def y4Y:=0xcc000000cccc44cc
def y4Z:=0x88000000cccc0000
def y50:=0x77f0fff077f0fff0
def y51:=0xddf055f0ddf055f0
def y52:=0x55ff55ff55f00000
def y53:=0x30f0f0f03030000
def y54:=0xcc000000cccc0000
def y55:=0x880c8c0c880c8c0c
def y56:=0x8800880088cccccc
def y57:=0xaa000000aaff0000
def y58:=0x77ffaaaa77ffaaaa
def y59:=0x7770fff07770fff0
def y5a:=0xddd05550ddd05550
def y5b:=0x22ffaaaa22ffaaaa
def y5c:=0x88cc880088cc8800
def y5d:=0xcd000500cd000500
def y5e:=0x55fff0f055fff0f0
def y5f:=0x55ff55ff44cc0000
def y5g:=0xfff000f0fff000f0
def y5h:=0xaa00f0f0aa00f0f0
def y5i:=0xfffc0000fffc0000
def y5j:=0xfff0f0f0ff000000
def y5k:=0xaaccaa00aaccaa00
def y5l:=0xff002200ff0022
def y5m:=0xccaaee00ccaaee
def y5n:=0xfaf0faf0aa00aa00
def y5o:=0xfff0f5f0fff0f5f0
def y5p:=0xffffffffff005500
def y5q:=0xffff5555ff005500
def y5r:=0x3230faf03230faf0
def y5s:=0xaa00ff00aa00ff00
def y5t:=0x3333ffff2200aa00
def y5u:=0xaf0faa00af0faa00
def y5v:=0x7733550077335500
def y5w:=0x2222aa222222aa22
def y5x:=0xdd550000dd550000
def y5y:=0x8800aaaa8800aaaa
def y5z:=0xff00ff00cc0000
def y5A:=0xffffaaaaffffaa00
def y5B:=0x4444cccc4444cccc
def y5C:=0xffff8800ffff8800
def y5D:=0xffff00ccffff00cc
def y5E:=0xcc440000cc440000
def y5F:=0xcc44cc44cc44cc44
def y5G:=0xccee00aaccee00aa
def y5H:=0xcc004400cc004400
def y5I:=0x3300bb003300bb00
def y5J:=0xff00ffaaff00ffaa
def y5K:=0xff88ff00ff88ff00
def y5L:=0xff22ffaaff22ffaa
def y5M:=0xccccc0c0ccccc0c0
def y5N:=0x3333330033333300
def y5O:=0x5555550055555500
def y5P:=0x44cc444444cc4444
def y5Q:=0xf0000000f000000
def y5R:=0xb300b300b300b300
def y5S:=0xcae0cae0cae0cae
def y5T:=0xd050d050d050d050
def y5U:=0x7070707070707070
def y5V:=0x7700770077007700
def y5W:=0xaa88aa88aa88aa88
def y5X:=0x88aa88aa88aa88aa
def y5Y:=0xe0e0e0e0e0e0e0e
def y5Z:=0x8c8c8c8c8c8c8c8c
def y60:=0xaeaeaeaeaeaeaeae
def y61:=0xf3130000f3130000
def y62:=0xefffececefffecec
def y63:=0xe000ecece000ecec
def y64:=0x5ffff0f05ffff0f0
def y65:=0x5e5efcfc5e5efcfc
def y66:=0x5454fcfc5454fcfc
def y67:=0x50f0f0f050f0f0f0
def y68:=0x5afaf0f05afaf0f0
def y69:=0xefffecfcefffecfc
def y6a:=0xfcecfcecfcecfcec
def y6b:=0xcec0cec0cec0cec
def y6c:=0x5a0a5a0a5a0a5a0a
def y6d:=0xafffa0a0afffa0a0
def y6e:=0xeccccccceccccccc
def y6f:=0x5fff50f05fff50f0
def y6g:=0x50f0f00050f0f0
def y6h:=0xafffa0f0afffa0f0
def y6i:=0x3000303030003030
def y6j:=37529424241186
def y6k:=0xa000f000a000f000
def y6l:=0x5fff00005fff0000
def y6m:=0xf5550000f5550000
def y6n:=0xfafa0000fafa
def y6o:=0xffffaaaaffffaaaa
def y6p:=0x50445400504454
def y6q:=0xffc0c0c0ffc0c0c0
def y6r:=0xcfcf0000cfcf0000
def y6s:=0xc0c0f0f0c0c0f0f0
def y6t:=0xc0eac0eac0eac0ea
def y6u:=0xf400f400f400f400
def y6v:=0xfff4fff4fff4fff4
def y6w:=0xf040f040f040f040
def y6x:=0xf444f444f444f444
def y6y:=0x44f444f444f444f4
def y6z:=0x4f444f444f444f44
def y6A:=0xc800c800c800c8
def y6B:=0x32fa32fa32fa32fa
def y6C:=0xafa0afa0afa0afa
def y6D:=0xcc04cc04cc04cc04
def y6E:=0xc080c080c080c08
def y6F:=0xfaa0faa0faa0faa
def y6G:=0xc0c4c0c4c0c4c0c4
def y6H:=0x404040404040404
def y6I:=0x44004400440044
def y6J:=0xc444c444c444c444
def y6K:=0xc0d50000c0d50000
def y6L:=0x3fc03fc03fc03fc0
def y6M:=0xccf0ccf0ccf0ccf0
def y6N:=0xf0300000f0300000
def y6O:=0xc0f00000c0f00000
def y6P:=0x3322332233223322
def y6Q:=0x3c3cfcfc3c3cfcfc
def y6R:=0xf3c0f300f3c0f300
def y6S:=0xfc30fcf0fc30fcf0
def y6T:=0xc000c0c0c000c0c0
def y6U:=0xc0f0f000c0f0f0
def y6V:=0xcccc0c0ccccc0c0c
def y6W:=0x30f0303030f03030
def y6X:=0xe2ea0000e2ea0000
def y6Y:=0xe2ea0000e2ea
def y6Z:=0xe2eaeeeee2eaeeee
def y70:=0xfcf00000fcf00000
def y71:=0x30f0000030f00000
def y72:=0xfcf0cc00fcf0cc00
def y73:=0xc0cc00ccc0cc00cc
def y74:=0xccc0c0c0ccc0c0c0
def y75:=0xf3f30000f3f30000
def y76:=0xfa0afaaafa0afaaa
def y77:=0x1a1a1a1a1a1a1a1a
def y78:=0x11aa11aa11aa11aa
def y79:=0x1f001f001f001f00
def y7a:=0x10f010f010f010f0
def y7b:=0xefaaefaaefaaefaa
def y7c:=0xeafaeafaeafaeafa
def y7d:=0x1010101010101010
def y7e:=0x1100110011001100
def y7f:=0x7700aa007700aa00
def y7g:=0x50fffff0000aa00
def y7h:=0xcc0c040ccc0c040c
def y7i:=0xccc040c0ccc040c0
def y7j:=0xc8c0c000c8c0c
def y7k:=0xffffffff3333aa00
def y7l:=4244437232
def y7m:=0xfaa00000faa00
def y7n:=0xddcc5500ddcc5500
def y7o:=0xaa0000ffaa00
def y7p:=0xccccaa00ccccaa00
def y7q:=0x3300770033007700
def y7r:=0xffffffffcccc8800
def y7s:=0xffff55ffff005500
def y7t:=0xaa00ffffaa000000
def y7u:=0xffcccc00ffcccc
def y7v:=0x880c880c880c880c
def y7w:=0x8c0c88008c0c8800
def y7x:=0x88008800cccc8800
def y7y:=0x33aaffaa33aaffaa
def y7z:=4244436212
def y7A:=0x7777ffff7700ff00
def y7B:=0x33fff0f033fff0f0
def y7C:=0x33ffffff3300ff00
def y7D:=0x33ffffff33ff0000
def y7E:=0xccf000f0ccf000f0
def y7F:=0xcc000000cc00ff00
def y7G:=0xcc0000cccc0000cc
def y7H:=4244435196
def y7I:=0xcccc8888cccc8800
def y7J:=0xffff44ccffff44cc
def y7K:=0x88cccc0088cccc
def y7L:=0xaaccee00aaccee
def y7M:=0xbb003300bb003300
def y7N:=0xfcfcf4f4fcfcf4f4
def y7O:=0xffccff44ffccff44
def y7P:=0xcc004400cc0044
def y7Q:=0xffffffffcccc4444
def y7R:=0xcc88cc00cc88cc
def y7S:=0xf8f8f0f0f8f8f0f0
def y7T:=0xfffcfff0fffcfff0
def y7U:=0x5544550055445500
def y7V:=0xf0c0f000f0c0f00
def y7W:=0xaaaaaaaa88880000
def y7X:=0xccccff00ccccff00
def y7Y:=0xcc444444cc444444
def y7Z:=0x8888880088888800
def y80:=0x8888008888880088
def y81:=0xfcfcf0fcfcfcf0fc
def y82:=0xffffffffcccc00cc
def y83:=0xffff00aaffff00aa
def y84:=0xffaaff00ffaaff00
def y85:=0xffffcc00ffffcc00
def y86:=0xcc000000cc00
def y87:=0xaaaa2222aaaa2222
def y88:=0xfffffff0fffffff0
def y89:=0x3333303033333030
def y8a:=0xff0fff00ff0fff00
def y8b:=0xf0f0f000f0f0f00
def y8c:=0xaaaa00aaaaaa00aa
def y8d:=0xaaaaaaaaaaaa0000
def y8e:=0xaaaaaaaa0000aaaa
def y8f:=0xff00ff00ffffff00
def qa:=[y0,y2]
def qR:=[y3,y0]
def q36:=[y4,y3]
def q4:=[y2,y1,y5]
def q7:=[y0,y2,y1]
def q8:=[y0,y1,y5]
def qb:=[yg,y1,y5]
def qg:=y4::qR
def qk:=y3::qa
def qm:=[yh,y1,y5]
def qn:=[y2,y1,yd]
def qv:=[y3,y0,y1]
def qz:=[yh,y1,yk]
def qF:=[y8,y1,y5]
def qS:=[y0,y8,y5]
def q0f:=[ya,y0,y1]
def q0s:=y7::qa
def q0B:=[y4,y3,ya]
def q0K:=[y0v,y1,y5]
def q0Q:=[y1,yb,y5]
def q11:=[y3,ya,y2]
def q13:=[y3,ya,y0]
def q16:=[y2,yb,y5]
def q1g:=y4::qa
def q1j:=[y4,y3,y2]
def q1k:=[y4,yA,ya]
def q1Y:=[y0,y2,y5]
def q25:=[y2,y1,y1k]
def q2r:=[y3,y0w,y0]
def q2T:=[y4,yD,ya]
def q2W:=[y0,y05,y1]
def q2X:=[y7,y0,y5]
def q3a:=[ye,y0,y1]
def q0:=y0::q4
def q1:=y3::q7
def q2:=y4::qk
def q6:=y0::qF
def qf:=y7::q1Y
def qi:=y0::q16
def qr:=y4::q13
def qu:=y0::qb
def qD:=yf::q4
def qE:=y7::q8
def qH:=[y3,y0,y8,y1]
def qJ:=[y0,y8,y1,yk]
def qQ:=y0::qn
def qT:=y3::q1Y
def qU:=[y0,y8,y1,yd]
def qV:=[y4,y3,ya,y1]
def qY:=y3::q8
def q04:=[y3,y0,y2,yQ]
def q0i:=[y3,y0,yj,y5]
def q0m:=yi::q3a
def q0n:=[y4,yD,ya,y1]
def q0o:=[y7,y0,yg,y5]
def q0p:=[y2,y1,y5,yd]
def q0u:=y3::q4
def q0v:=y4::yD::qa
def q0y:=[y4,yi,y3,y2]
def q0C:=[y3,y0,y04,y2]
def q0D:=[y0,yg,yb,y5]
def q0F:=[y0,y2,y1,yk]
def q0J:=yf::qn
def q0O:=y7::q7
def q10:=[y0,yt,y1,y5]
def q12:=[y0,y8,y2,y1]
def q14:=y3::y0q::qa
def q1c:=[y3,y0,y0d,y1]
def q1d:=[yf,y8,y1,yd]
def q1e:=[y4,y3,y0,y0s]
def q1f:=[y0,yg,y1,yd]
def q1l:=[yh,y1,y5,yk]
def q1A:=[yf,y8,yb,y5]
def q1B:=[y7,y0,y8,y1]
def q1E:=[y4,yA,ya,y0]
def q1F:=y2::qz
def q1N:=y4::qv
def q20:=y4::q0s
def q22:=y4::y0w::qa
def q23:=[y7,y0,yj,y5]
def q24:=[y7,y0,yb,y5]
def q2c:=[y3,y0,yb,y5]
def q2d:=[y3,yf,y8,y5]
def q2e:=[y8,yh,yb,y5]
def q2f:=[y3,y8,yh,y5]
def q2h:=[y2,y0B,y1,y5]
def q2i:=[y2,y0B,y1,yd]
def q2j:=y7::q4
def q2n:=[y0,y0s,y2,y1]
def q2p:=[y3,yf,y1,y5]
def q2q:=[y3,y0,y1,yd]
def q2A:=[y4,ye,y7,y0]
def q2E:=[y3,ya,yu,y2]
def q2F:=yf::qF
def q2S:=y4::yi::qR
def q2U:=y4::ye::qR
def q2Y:=[yf,y2W,y1,y5]
def q2Z:=[y0,y30,y1,yd]
def q31:=[y0,y0n,y1,y5]
def q3c:=[y7,y0,yz,y5]
def q3d:=[yf,y2,y1,y23]
def q3f:=[y6,y0,y8,y1]
def q3g:=[y8,y1,y5,yd]
def q3h:=[y4,y3,y0,y04]
def q3r:=y4::y1b::qa
def q3s:=[y4,y3,y2,y1]
def q3v:=y3::y0Q::qa
def q3y:=[y0,y8,yb,yd]
def q3z:=[y0,y8,yb,yk]
def q3:=y3::q0
def q5:=y7::q0
def q9:=y0::y8::q4
def qc:=y0::y2::q0Q
def qd:=y4::q1
def qe:=[y0,y2,yt,y1,y5]
def ql:=y0::y2::qb
def qo:=[y0,y2,y1,y5,yU]
def qp:=y4::y3::q0f
def qq:=y6::qY
def qs:=y3::q12
def qt:=y6::y3::qS
def qx:=[y0,y2,y1,y0a,y5]
def qy:=[y0,y2,y1,y5,y0g]
def qB:=[y7,y0,y2,yj,y5]
def qC:=y6::q23
def qG:=[y0,y2,yj,y1,y5]
def qI:=y3::ya::q7
def qK:=y0::yF::q4
def qL:=[y3,y0,yj,y1,y5]
def qO:=[y0,y2,y1,yH,y5]
def qP:=y4::y3::yu::qa
def qW:=[y3,y0,y2,yQ,y1]
def qX:=[y0,y8,y2,y1,yk]
def q01:=y4::y3::ya::qa
def q03:=[y3,y0,y8,yb,y5]
def q07:=y4::y7::qk
def q08:=yf::y2::q0Q
def q0a:=[y0,y2,y0x,y1,y5]
def q0b:=[y0,y2,y1,y5,yT]
def q0c:=y4::ye::qv
def q0e:=y8::y2::qm
def q0g:=yl::y4::yA::qa
def q0h:=[y0,y2,y1,yb,yd]
def q0j:=y4::q0
def q0k:=y3::y8::qm
def q0q:=y0::y0n::q4
def q0r:=y3::ya::q2W
def q0z:=y3::y0q::q7
def q0A:=y9::y6::q2X
def q0E:=[y0,y2,y1l,y1,y5]
def q0I:=y7::qi
def q0L:=y6::qE
def q0M:=[y0,y8,yt,y1,y5]
def q0T:=y6::y3::qF
def q0Z:=[y7,y0,yz,yb,y5]
def q15:=y6::y7::qS
def q1i:=y6::q0
def q1m:=[y4,y3,y0,y8,y2]
def q1n:=y4::yi::qk
def q1r:=[y3,y0,y0V,y1,y5]
def q1u:=y7::y3::y11::qa
def q1v:=[y4,y3,ya,y2,y1]
def q1w:=[yr,y0,yz,y1,y5]
def q1x:=[y9,y6,y3,y8,y5]
def q1z:=[y0,y2,y1,y2z,y5]
def q1C:=[y0,y2,y3g,y1,y5]
def q1H:=[y3,y0,y2,yj,y5]
def q1J:=y6::q0u
def q1L:=y4::ye::qk
def q1M:=y4::yD::q7
def q1O:=y6::y3::qm
def q1P:=y6::y3::qz
def q1Q:=y7::y8::qm
def q1W:=y3::y8::q4
def q1Z:=[y3,y0,y04,y2,y1]
def q21:=y4::ye::q0s
def q26:=y4::q0u
def q27:=y0h::q0
def q28:=y0::y8::q16
def q2b:=yZ::q0
def q2g:=y4::qf
def q2k:=[y7,y0,y2,y0x,y5]
def q2o:=[y3,y0,y0d,y2,y1]
def q2s:=[y4,y3,ya,y1,yH]
def q2t:=[y3,yu,y0,y2,yQ]
def q2u:=[y3,y0,y3a,y1,y5]
def q2w:=[y4,yi,y3,y2,y1]
def q2B:=[y4,y3,yu,y2,y1]
def q2G:=[y6,y7,yf,y8,y5]
def q2H:=[y7,y0,y2,yb,yd]
def q2I:=[y9,y6,y3,y0,y8]
def q2J:=[y9,y6,y7,y2,y5]
def q2N:=y0G::q0
def q2V:=y4::yA::q7
def q30:=[y3,y0,y8,yz,y5]
def q3e:=[y9,y6,y3,y0,y5]
def q3j:=y4::qY
def q3k:=[y7,y0,y2,yt,y5]
def q3l:=[y7,y0,y2,yg,y5]
def q3m:=y3::qu
def q3n:=[y0,y8,yz,y1,y5]
def q3t:=y4::q0O
def q3x:=y6::y3::q0K
def q3A:=y3::q0J
def qh:=y4::q3
def qj:=y4::q5
def qw:=y6::q3
def qA:=y6::y3::q6
def qM:=y6::q5
def qZ:=y6::y7::q6
def q00:=y6::q3m
def q02:=[y4,y3,y0,y8,y2,y5]
def q05:=y4::y3::yu::q7
def q06:=y4::yi::q1
def q0d:=y6::y7::qu
def q0t:=y3::qc
def q0w:=y6::y3::q2F
def q0x:=[y4,y7,y0,y8,y2,y5]
def q0G:=y4::ye::q1
def q0N:=y7::y0o::q0
def q0P:=y9::y6::qf
def q0R:=y6::y3::qQ
def q0S:=y6::y3::qD
def q0U:=y4::y3::q6
def q0V:=y4::yM::q0
def q0X:=[y3,y0,y8,y1,y0a,y5]
def q0Y:=[y6,y3,y0,y8,y5,yT]
def q17:=y6::y7::qD
def q18:=y6::y7::qQ
def q1h:=[y4,y3,yu,y0,y2,y1X]
def q1o:=y4::y7::q1
def q1p:=[y6,y3,y0,y1J,y1,y5]
def q1q:=y6::y3::qU
def q1s:=y4::y7::q6
def q1y:=[y3,y0,y2,y39,y1,y5]
def q1D:=[y6,y3,yg,y1,yH,y5]
def q1G:=[y9,y6,y3,y0,yg,y5]
def q1I:=y6::y4::y3::qS
def q1K:=y4::y3::y2::qm
def q1R:=y4::y3::qD
def q1S:=y4::y3::qQ
def q1T:=y9::y6::qT
def q1U:=y6::y3::qJ
def q1X:=y3::q9
def q29:=y00::q3
def q2a:=y4::qs
def q2v:=y4::qI
def q2x:=y4::y3::y2L::q7
def q2z:=y4::ye::y3::q0f
def q2C:=y4::y3::y0T::q7
def q2D:=y4::y3::y2S::q7
def q2K:=y3::y0::yg::q0Q
def q2L:=y3::y0::y8::q0Q
def q2M:=y3::y0::yz::q0Q
def q2P:=y7::q3
def q2Q:=y3::y0::y0V::q4
def q35:=yC::y6::q1
def q37:=[y3,ya,y0,y05,y2,y1]
def q38:=[y4,y3,y0,y0Y,y2,y1]
def q39:=[y4,y3,y0,y2,y3v,y1]
def q3b:=[y4,y3,y0,y3E,y2,y1]
def q3i:=[y4,y3,y0,y2,y0x,y1]
def q3o:=y4::y7::y2::qm
def q3q:=y3::qx
def q3u:=[y4,y3,y0,y2,yg,y1]
def q3w:=[y4,y3,ya,yu,y2,y1]
def qN:=y4::q1X
def q09:=y4::q2P
def q0l:=y4::y7::q9
def q0H:=y4::y3::ql
def q0W:=y4::ye::q3
def q19:=y4::y3::qo
def q1a:=y4::yn::q5
def q1b:=[y4,y3,y0,y8,y2,y5,yT]
def q1t:=y4::y7::qe
def q1V:=y4::y7::ql
def q2l:=[y4,y7,y0,y2,y5K,y1,y5]
def q2m:=[y4,y7,y0,y2,y5L,y1,y5]
def q2y:=y4::y0m::yi::q1
def q2O:=y9::qw
def q2R:=[y4,y3,y0,y2,y1,y5,yk]
def q32:=y6::y3::ql
def q33:=y6::y3::qo
def q34:=y4::y3::qG
def q3p:=y6::qh
def s0_T:=0xaac8aac8aac8aac8
def s0_R:=[0,1,2,3]
def s0_E:=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s0_B:bOK s0_T s0_R s0_E=true:=by decide +kernel
def s0_Z:List SD:=[]
def s0_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s0_t:Tb:=(s0_C.map (mC true s0_Z),[],[[]],[3,6,7,9,11,13,15],[0,1,2,4,5,8,10,12,14])
def s0_PM:=[8,64,128,512,2048,8192,32768]
def s0_QM:=[1,2,4,16,32,256,1024,4096,16384]
def s0_C16:=t16 s0_t.cuts
def s0_K16:=t16 (s0_t.kws.map mK)
def s0_P:List (List Nat):=[]
def s0_d_3:=[q2]
set_option maxHeartbeats 0 in
theorem s0_L:Lw true s0_R s0_T 4:=by
  have z:∀ s∈s0_Z,SP true s0_R s0_T s:=zN
  have tp:TP true s0_R s0_T s0_t:=mTP2 z
  have c:=mDC2 s0_B tp 0 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) s0_PM s0_QM s0_C16 s0_K16
  have l3:=lSF2 s0_d_3 0 [] (dH s0_P 0 0 []) c (LN0 true s0_T 2)
  exact lSr2 s0_B l3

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
def s1_d_1:=[[y4,y3h],[y0q,y0]]
def s1_x_1:=t16 s1_d_1
def s1_d_2:=[[y4,y0w,y0],[y1a,y4,y0],[y4,yi,y0],[yY,y4,y0]]
def s1_x_2:=t16 s1_d_2
def s1_d_3:=[qg]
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

def s2_T:=0x6a6a6a6a6a6a6a6a
def s2_R:=[0,1,2]
def s2_E:=[(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s2_B:bOK s2_T s2_R s2_E=true:=by decide +kernel
def s2_Z:List SD:=[]
def s2_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s2_t:Tb:=(s2_C.map (mC true s2_Z),[],[[]],[1,3,5,6],[0,2,4,7])
def s2_PM:=[2,8,32,64]
def s2_QM:=[1,4,16,128]
def s2_C16:=t16 s2_t.cuts
def s2_K16:=t16 (s2_t.kws.map mK)
def s2_P:=[[0,1,2,3,4]]
def s2_d_1:=[[y4,yi]]
def s2_x_1:=t16 s2_d_1
def s2_d_2:=[[y4,yi,y3],[y4,yi,y0],[y4,yi],yI::q36,[yY,y4,y0]]
def s2_x_2:=t16 s2_d_2
def s2_d_3:=[qg]
set_option maxHeartbeats 0 in
theorem s2_L:Lw true s2_R s2_T 4:=by
  have z:∀ s∈s2_Z,SP true s2_R s2_T s:=zN
  have tp:TP true s2_R s2_T s2_t:=mTP2 z
  have c:=mDC2 s2_B tp 0 15 4 4 16 4369 65535 s2_PM s2_QM s2_C16 s2_K16
  have l1:=lSF2 s2_d_1 0 [] (dH s2_P 0 0 []) c (LN0 true s2_T 0)
  have n1:1=s2_d_1.length:=rfl
  have l2:=lSF2 s2_d_2 1 s2_x_1 (dH s2_P 2 2 [0]) c l1 n1
  have n2:5=s2_d_2.length:=rfl
  have l3:=lSF2 s2_d_3 5 s2_x_2 (dH s2_P 5 5 [4660]) c l2 n2
  exact lSr2 s2_B l3

def s3_T:=0x6e6e6e6e6e6e6e6e
def s3_R:=[0,1,2]
def s3_E:=[(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s3_B:bOK s3_T s3_R s3_E=true:=by decide +kernel
def s3_Z:List SD:=[]
def s3_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s3_t:Tb:=(s3_C.map (mC true s3_Z),[],[[]],[1,2,3,5,6],[0,4,7])
def s3_PM:=[2,4,8,32,64]
def s3_QM:=[1,16,128]
def s3_C16:=t16 s3_t.cuts
def s3_K16:=t16 (s3_t.kws.map mK)
def s3_P:=[[0,1,2,3]]
def s3_d_1:=[[y4,y46],[y47,y3]]
def s3_x_1:=t16 s3_d_1
def s3_d_2:=[ym::q36,y0j::q36,[y4,yi,y3],yI::q36]
def s3_x_2:=t16 s3_d_2
def s3_d_3:=[qg]
set_option maxHeartbeats 0 in
theorem s3_L:Lw true s3_R s3_T 4:=by
  have z:∀ s∈s3_Z,SP true s3_R s3_T s:=zN
  have tp:TP true s3_R s3_T s3_t:=mTP2 z
  have c:=mDC2 s3_B tp 0 7 5 3 8 4681 32767 s3_PM s3_QM s3_C16 s3_K16
  have l1:=lSF2 s3_d_1 0 [] (dH s3_P 0 0 []) c (LN0 true s3_T 0)
  have n1:2=s3_d_1.length:=rfl
  have l2:=lSF2 s3_d_2 2 s3_x_1 (dH s3_P 2 2 [1]) c l1 n1
  have n2:4=s3_d_2.length:=rfl
  have l3:=lSF2 s3_d_3 4 s3_x_2 (dH s3_P 4 4 [291]) c l2 n2
  exact lSr2 s3_B l3

def s4_T:=0x3e3e3e3e3e3e3e3e
def s4_R:=[0,1,2]
def s4_E:=[(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B:bOK s4_T s4_R s4_E=true:=by decide +kernel
def s4_Z:List SD:=[]
def s4_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s4_t:Tb:=(s4_C.map (mC true s4_Z),[],[[]],[1,2,3,4,5],[0,6,7])
def s4_PM:=[2,4,8,16,32]
def s4_QM:=[1,64,128]
def s4_C16:=t16 s4_t.cuts
def s4_K16:=t16 (s4_t.kws.map mK)
def s4_P:=[[0,1,2,3]]
def s4_d_1:=[[y3,y3i],[y3j,y0]]
def s4_x_1:=t16 s4_d_1
def s4_d_2:=[q2r,y0S::qR,[y3,y0,y04],y0j::qR]
def s4_x_2:=t16 s4_d_2
def s4_d_3:=[qg]
set_option maxHeartbeats 0 in
theorem s4_L:Lw true s4_R s4_T 4:=by
  have z:∀ s∈s4_Z,SP true s4_R s4_T s:=zN
  have tp:TP true s4_R s4_T s4_t:=mTP2 z
  have c:=mDC2 s4_B tp 0 7 5 3 8 4681 32767 s4_PM s4_QM s4_C16 s4_K16
  have l1:=lSF2 s4_d_1 0 [] (dH s4_P 0 0 []) c (LN0 true s4_T 0)
  have n1:2=s4_d_1.length:=rfl
  have l2:=lSF2 s4_d_2 2 s4_x_1 (dH s4_P 2 2 [1]) c l1 n1
  have n2:4=s4_d_2.length:=rfl
  have l3:=lSF2 s4_d_3 4 s4_x_2 (dH s4_P 4 4 [291]) c l2 n2
  exact lSr2 s4_B l3

def s5_T:=0x2c2c2c2c2c2c2c2c
def s5_R:=[0,1,2]
def s5_E:=[(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B:bOK s5_T s5_R s5_E=true:=by decide +kernel
def s5_Z:List SD:=[]
def s5_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s5_t:Tb:=(s5_C.map (mC true s5_Z),[],[[]],[2,3,5],[0,1,4,6,7])
def s5_PM:=[4,8,32]
def s5_QM:=[1,2,16,64,128]
def s5_C16:=t16 s5_t.cuts
def s5_K16:=t16 (s5_t.kws.map mK)
def s5_P:=[[0,1,2,3]]
def s5_d_1:=[[y3,y1h],[y3k,y0]]
def s5_x_1:=t16 s5_d_1
def s5_d_2:=[q2r,y0S::qR,ym::qR,y0r::qR]
def s5_x_2:=t16 s5_d_2
def s5_d_3:=[qg]
set_option maxHeartbeats 0 in
theorem s5_L:Lw true s5_R s5_T 4:=by
  have z:∀ s∈s5_Z,SP true s5_R s5_T s:=zN
  have tp:TP true s5_R s5_T s5_t:=mTP2 z
  have c:=mDC2 s5_B tp 0 31 3 5 32 1057 32767 s5_PM s5_QM s5_C16 s5_K16
  have l1:=lSF2 s5_d_1 0 [] (dH s5_P 0 0 []) c (LN0 true s5_T 0)
  have n1:2=s5_d_1.length:=rfl
  have l2:=lSF2 s5_d_2 2 s5_x_1 (dH s5_P 2 2 [1]) c l1 n1
  have n2:4=s5_d_2.length:=rfl
  have l3:=lSF2 s5_d_3 4 s5_x_2 (dH s5_P 4 4 [291]) c l2 n2
  exact lSr2 s5_B l3

def s6_T:=0x3cec3cec3cec3cec
def s6_R:=[0,1,2,3]
def s6_E:=[(0,4,5),(1,0,2),(2,1,5),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s6_B:bOK s6_T s6_R s6_E=true:=by decide +kernel
def s6_Z:=[(39321,4,[0,2,3],false),(21845,4,[1,2,3],false),(43690,4,[1,2,3],false),(61680,4,[0,1,3],false),(52275,4,[0,1,2],false)]
def s6_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[(0,0,2)]),(2,[]),(3,[]),(4,[])]
def s6_t:Tb:=(s6_C.map (mC true s6_Z),[],[[]],[2,3,5,6,7,10,11,12,13],[0,1,4,8,9,14,15])
def s6_PM:=[4,8,32,64,128,1024,2048,4096,8192]
def s6_QM:=[1,2,16,256,512,16384,32768]
def s6_C16:=t16 s6_t.cuts
def s6_K16:=t16 (s6_t.kws.map mK)
def s6_P:=[[1,4,0,3,2,5,6,7]]
def s6_d_4:=[q1L,[y4,y3,y0,y2,y2A]]
def s6_x_4:=t16 s6_d_4
def s6_d_5:=[q2]
set_option maxHeartbeats 0 in
theorem s6_L:Lw true s6_R s6_T 6:=by
  have z:∀ s∈s6_Z,SP true s6_R s6_T s:=zE 0 1 s6_B s2_B s2_L (zS 0 s6_B s2_B s2_L (zS 1 s6_B s3_B s3_L (zS 4 s6_B s4_B s4_L (zE 1 3 s6_B s5_B s5_L (zN)))))
  have tp:TP true s6_R s6_T s6_t:=mTP2 z
  have c:=mDC2 s6_B tp 6 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) s6_PM s6_QM s6_C16 s6_K16
  have l4:=lSF2 s6_d_4 0 [] (dH s6_P 5 5 [132162]) c (LN0 true s6_T 3)
  have n4:2=s6_d_4.length:=rfl
  have l5:=lSF2 s6_d_5 2 s6_x_4 (dH s6_P 21 26 [0x32e00e230030e01e167551e3]) c l4 n4
  exact lSr2 s6_B l5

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
def s7_d_2:=[qg]
set_option maxHeartbeats 0 in
theorem s7_L:Lw true s7_R s7_T 3:=by
  have z:∀ s∈s7_Z,SP true s7_R s7_T s:=zN
  have tp:TP true s7_R s7_T s7_t:=mTP2 z
  have c:=mDC2 s7_B tp 0 15 4 4 16 4369 65535 s7_PM s7_QM s7_C16 s7_K16
  have l2:=lSF2 s7_d_2 0 [] (dH s7_P 0 0 []) c (LN0 true s7_T 1)
  exact lSr2 s7_B l2

def s8_T:=0xacacacacacacacac
def s8_R:=[0,1,2]
def s8_E:=[(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s8_B:bOK s8_T s8_R s8_E=true:=by decide +kernel
def s8_Z:List SD:=[]
def s8_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s8_t:Tb:=(s8_C.map (mC true s8_Z),[],[[]],[2,3,5,7],[0,1,4,6])
def s8_PM:=[4,8,32,128]
def s8_QM:=[1,2,16,64]
def s8_C16:=t16 s8_t.cuts
def s8_K16:=t16 (s8_t.kws.map mK)
def s8_P:List (List Nat):=[]
def s8_d_2:=[qg]
set_option maxHeartbeats 0 in
theorem s8_L:Lw true s8_R s8_T 3:=by
  have z:∀ s∈s8_Z,SP true s8_R s8_T s:=zN
  have tp:TP true s8_R s8_T s8_t:=mTP2 z
  have c:=mDC2 s8_B tp 0 15 4 4 16 4369 65535 s8_PM s8_QM s8_C16 s8_K16
  have l2:=lSF2 s8_d_2 0 [] (dH s8_P 0 0 []) c (LN0 true s8_T 1)
  exact lSr2 s8_B l2

def s9_T:=0xbf80bf80bf80bf8
def s9_R:=[0,1,2,3]
def s9_E:=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s9_B:bOK s9_T s9_R s9_E=true:=by decide +kernel
def s9_Z:=[(21845,4,[2,1,3],false),(43690,4,[1,2,3],false),(52428,3,[0,2,3],false),(52275,4,[0,2,1],false),(3855,3,[0,3,1],false)]
def s9_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(2,1,0),(3,3,2)]),(1,[(2,0,1),(1,3,2)]),(1,[(1,0,1)]),(0,[(1,1,0)]),(0,[(2,1,0)]),(2,[]),(3,[]),(1,[(2,0,1)]),(0,[(0,1,2)]),(0,[]),(1,[]),(4,[])]
def s9_t:Tb:=(s9_C.map (mC true s9_Z),[],[[]],[3,4,5,6,7,8,9,11],[0,1,2,10,12,13,14,15])
def s9_PM:=[8,16,32,64,128,256,512,2048]
def s9_QM:=[1,2,4,1024,4096,8192,16384,32768]
def s9_C16:=t16 s9_t.cuts
def s9_K16:=t16 (s9_t.kws.map mK)
def s9_P:=[[2,3,5,4,7,11,0,6,12,13,14,9,10,1,8,15],[16,17]]
def s9_d_3:=[[y4,y3,y0,y0Y],[yI,y4,y0,y2B],[yI,y4,y0,y0Y]]
def s9_x_3:=t16 s9_d_3
def s9_d_4:=[[y4,y0,y0s,y2],yI::q2,yI::q1g,q1L,[y4,y3,y0,y2,yg],yW::q2]
def s9_x_4:=t16 s9_d_4
def s9_d_5:=[q2]
set_option maxHeartbeats 0 in
theorem s9_L:Lw true s9_R s9_T 6:=by
  have z:∀ s∈s9_Z,SP true s9_R s9_T s:=zS 0 s9_B s1_B s1_L (zS 1 s9_B s4_B s4_L (zS 2 s9_B s7_B s7_L (zE 1 3 s9_B s5_B s5_L (zS 0 s9_B s8_B s8_L (zN)))))
  have tp:TP true s9_R s9_T s9_t:=mTP2 z
  have c:=mDC2 s9_B tp 12 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) s9_PM s9_QM s9_C16 s9_K16
  have l3:=lSF2 s9_d_3 0 [] (dH s9_P 3 4 [27430]) c (LN0 true s9_T 2)
  have n3:3=s9_d_3.length:=rfl
  have l4:=lSF2 s9_d_4 3 s9_x_3 (dH s9_P 22 23 [0x11032107834234209a43b3]) c l3 n3
  have n4:6=s9_d_4.length:=rfl
  have l5:=lSF2 s9_d_5 6 s9_x_4 (dH s9_P 30 37 [0x1b0010b110b11b0010105289a2b42725b55b6]) c l4 n4
  exact lSr2 s9_B l5

def s10_T:=0xbf8faf80bf8faf8
def s10_R:=[0,1,2,3,4]
def s10_E:=[(0,2,3),(1,1,3),(2,0,4),(3,1,9),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s10_B:bOK s10_T s10_R s10_E=true:=by decide +kernel
def s10_Z:=[(252645135,4,[0,3,4,1],false),(1426085120,4,[2,1,4],false),(858993459,6,[0,2,3,4],false),(2863267840,4,[1,2,3],false),(3422604288,3,[0,2,4],false),(4294901760,6,[0,1,2,3],false),(3284386755,6,[0,1,3,4],false)]
def s10_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(1,1,0)]),(2,[(1,0,1)]),(3,[(1,0,1)]),(2,[(1,0,1),(0,2,3)]),(1,[]),(3,[]),(2,[(2,0,1)]),(4,[]),(2,[(3,1,2),(0,2,3)]),(5,[(3,2,3)]),(5,[(0,2,3)]),(5,[(2,0,2)]),(5,[(1,1,2)]),(6,[]),(2,[(0,1,2)]),(2,[(3,1,2)]),(2,[(0,2,3)]),(2,[]),(5,[])]
def s10_t:Tb:=(s10_C.map (mC true s10_Z),[],[[]],[3,4,5,6,7,9,11,12,13,14,15,19,20,21,22,23,24,25,27],[0,1,2,8,10,16,17,18,26,28,29,30,31])
def s10_PM:=[8,16,32,64,128,512,2048,4096,8192,16384,32768,524288,1048576,2097152,4194304,8388608,16777216,33554432,134217728]
def s10_QM:=[1,2,4,256,1024,65536,131072,262144,67108864,268435456,536870912,1073741824,2147483648]
def s10_C16:=t16 s10_t.cuts
def s10_K16:=t16 (s10_t.kws.map mK)
def s10_P:=[[1,5,0,2,3,6,8,4,20,21,22,7,23,24,25,10],[13,19,14,18,11,26,17,9,12,15,16,27,28,29,30]]
def s10_d_3:=[[yW,y04,y0s,y8]]
def s10_x_3:=t16 s10_d_3
def s10_d_4:=[[yW,y04,y0s,y2,y1],[y0,y04,y0s,y8,y2],[yW,y3,y0,y04,y8],[yW,y4,y0,y0s,y8],[yW,y4,y3,y8,yh],[yG,yW,y4,y3,y8]]
def s10_x_4:=t16 s10_d_4
def s10_d_5:=[[y0,y04,y0s,y2,y1],yW::q1Z,[y3,y0,y04,y8,y2],y0j::q2n,yW::y4::q2n,[y4,y0,y0s,y8,y2],[yW,y4,y3,y0,y8],[y4,y3,y0T,y0,y8,y2],[y4,y3,y0,y8,y2,yh],yG::q1m,y5Q::q1m]
def s10_x_5:=t16 s10_d_5
def s10_d_6:=[q1Z,y0j::q1,y4::q2n,q2v,yW::qd,q1m]
def s10_x_6:=t16 s10_d_6
def s10_d_7:=[qd]
set_option maxHeartbeats 0 in
theorem s10_L:Lw true s10_R s10_T 8:=by
  have z:∀ s∈s10_Z,SP true s10_R s10_T s:=zS 0 s10_B s0_B s0_L (zS 8 s10_B s1_B s1_L (zS 0 s10_B s6_B s6_L (zS 17 s10_B s4_B s4_L (zS 10 s10_B s7_B s7_L (zS 16 s10_B s9_B s9_L (zE 1 2 s10_B s6_B s6_L (zN)))))))
  have tp:TP true s10_R s10_T s10_t:=mTP2 z
  have c:=mDC2 s10_B tp 20 8191 19 13 8192 (oL [4504149450301441,0x200100080040020,563018681287680,0x40020010008004]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,127]) s10_PM s10_QM s10_C16 s10_K16
  have l3:=lSF2 s10_d_3 0 [] (dH s10_P 0 0 []) c (LN0 true s10_T 2)
  have n3:1=s10_d_3.length:=rfl
  have l4:=lSF2 s10_d_4 1 s10_x_3 (dH s10_P 2 3 [2273]) c l3 n3
  have n4:6=s10_d_4.length:=rfl
  have l5:=lSF2 s10_d_5 6 s10_x_4 (dH s10_P 73 87 [0x20232824948a97e0001a514402002b0008b190e0770b10640e0660054a1b1bcb2b35067b4b204506705b3b9]) c l4 n4
  have n5:11=s10_d_5.length:=rfl
  have l6:=lSF2 s10_d_6 11 s10_x_5 (dH s10_P 219 4 [0x2383323e91e0212924255414e25a44510101e030e2110112b0b1b0b021001b055b02021252bd1101102480b1204040e24043e0202b2242b56006b5446b5b304b,0x5024250212e162b73232e01be2e01242b9202211044036630022b444b491b2bf20201b4ba11010701a011010101001076b37bb6767670101bbc0c1c2c310101b,41297]) c l5 n5
  have n6:6=s10_d_6.length:=rfl
  have l7:=lSF2 s10_d_7 6 s10_x_6 (dH s10_P 43 56 [0x35131581951e25153b8a3b7b7313b8353b8b111b2b655b6b6b315b61]) c l6 n6
  exact lSr2 s10_B l7

def s11_T:=0x2828282828282828
def s11_R:=[0,1,2]
def s11_E:=[(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s11_B:bOK s11_T s11_R s11_E=true:=by decide +kernel
def s11_Z:List SD:=[]
def s11_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s11_t:Tb:=(s11_C.map (mC true s11_Z),[],[[]],[3,5],[0,1,2,4,6,7])
def s11_PM:=[8,32]
def s11_QM:=[1,2,4,16,64,128]
def s11_C16:=t16 s11_t.cuts
def s11_K16:=t16 (s11_t.kws.map mK)
def s11_P:=[[0,1,2,3]]
def s11_d_1:=[[yE,ym],[y0j,y0S]]
def s11_x_1:=t16 s11_d_1
def s11_d_2:=[[yE,y4,y0],[y0S,y4,y0],ym::q36,y0j::q36]
def s11_x_2:=t16 s11_d_2
def s11_d_3:=[qg]
set_option maxHeartbeats 0 in
theorem s11_L:Lw true s11_R s11_T 4:=by
  have z:∀ s∈s11_Z,SP true s11_R s11_T s:=zN
  have tp:TP true s11_R s11_T s11_t:=mTP2 z
  have c:=mDC2 s11_B tp 0 63 2 6 64 65 4095 s11_PM s11_QM s11_C16 s11_K16
  have l1:=lSF2 s11_d_1 0 [] (dH s11_P 0 0 []) c (LN0 true s11_T 0)
  have n1:2=s11_d_1.length:=rfl
  have l2:=lSF2 s11_d_2 2 s11_x_1 (dH s11_P 4 4 [257]) c l1 n1
  have n2:4=s11_d_2.length:=rfl
  have l3:=lSF2 s11_d_3 4 s11_x_2 (dH s11_P 4 4 [291]) c l2 n2
  exact lSr2 s11_B l3

def s12_T:=0x1818181818181818
def s12_R:=[0,1,2]
def s12_E:=[(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s12_B:bOK s12_T s12_R s12_E=true:=by decide +kernel
def s12_Z:List SD:=[]
def s12_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s12_t:Tb:=(s12_C.map (mC true s12_Z),[],[[]],[3,4],[0,1,2,5,6,7])
def s12_PM:=[8,16]
def s12_QM:=[1,2,4,32,64,128]
def s12_C16:=t16 s12_t.cuts
def s12_K16:=t16 (s12_t.kws.map mK)
def s12_P:=[[0,9,1,2,3,4,5,6,7,8,10,11,14,12,13]]
def s12_d_2:=[[yE,y0w,y0],[y4,y3,y3i],[y4,y3,y2C],[y4,y3,y2d],[y4,y3h,y3],[y4,yD,y0],[y1N,y4,y0],[y4,y1i,y0],[y2D,y4,y0],[y0j,y0r,y3],[y3,y0q,y0],y0k::qR,y2e::qR,y2E::qR,[yI,yY,y4]]
def s12_x_2:=t16 s12_d_2
def s12_d_3:=[yE::qg,y4::q2r,y0S::qg,y1a::qg,ym::qg,q3h,y0j::qg,y0r::qg,q2S,q1e,yI::qg,yY::qg]
def s12_x_3:=t16 s12_d_3
def s12_d_4:=[qg]
set_option maxHeartbeats 0 in
theorem s12_L:Lw true s12_R s12_T 5:=by
  have z:∀ s∈s12_Z,SP true s12_R s12_T s:=zN
  have tp:TP true s12_R s12_T s12_t:=mTP2 z
  have c:=mDC2 s12_B tp 0 63 2 6 64 65 4095 s12_PM s12_QM s12_C16 s12_K16
  have l2:=lSF2 s12_d_2 0 [] (dH s12_P 0 0 []) c (LN0 true s12_T 1)
  have n2:15=s12_d_2.length:=rfl
  have l3:=lSF2 s12_d_3 15 s12_x_2 (dH s12_P 18 23 [0x2345678911ab0b2b3b1b1]) c l2 n2
  have n3:12=s12_d_3.length:=rfl
  have l4:=lSF2 s12_d_4 12 s12_x_3 (dH s12_P 12 13 [38780996754096]) c l3 n3
  exact lSr2 s12_B l4

def s13_T:=0x18a818a818a818a8
def s13_R:=[0,1,2,3]
def s13_E:=[(0,2,3),(1,1,3),(2,1,5),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s13_B:bOK s13_T s13_R s13_E=true:=by decide +kernel
def s13_Z:=[(39321,4,[0,2,3],false),(13107,4,[2,0,3],false),(61680,4,[0,1,3],false),(65280,5,[0,1,2],false),(43690,3,[1,2,3],false)]
def s13_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,1,2)]),(1,[(0,1,0),(0,0,2)]),(0,[]),(2,[(1,0,1)]),(3,[(2,0,1),(3,3,2)]),(1,[]),(3,[(0,0,2),(1,3,1)]),(1,[(0,1,0)]),(3,[]),(1,[(0,0,2)]),(3,[(3,0,2)]),(3,[(0,0,2)]),(3,[(0,1,2)]),(2,[(3,1,2)]),(4,[]),(3,[(1,0,1)]),(3,[(2,0,1)]),(2,[]),(1,[(3,1,0)]),(3,[(3,1,2)])]
def s13_t:Tb:=(s13_C.map (mC true s13_Z),[],[[]],[3,5,7,11,12],[0,1,2,4,6,8,9,10,13,14,15])
def s13_PM:=[8,32,128,2048,4096]
def s13_QM:=[1,2,4,16,64,256,512,1024,8192,16384,32768]
def s13_C16:=t16 s13_t.cuts
def s13_K16:=t16 (s13_t.kws.map mK)
def s13_P:=[[3,2,5,8,0,17,4,14,9,21,11,20,23,24,10,22],[25,29,1,7,26,27,28,30,32,16,19,31,15,33,6,12],[13,18,34,35,36,37,38,39]]
def s13_d_2:=[[yD,ya,y05],[y0l,yD,ya]]
def s13_x_2:=t16 s13_d_2
def s13_d_3:=[[y4,y3,y1h,ya],[y0S,yY,y4,ya],ym::q2T,[y4,y3,yD,ya],q2T,[y1N,ym,y4,ya],[ym,y3,ya,y05],[y0l,ym,y3,ya],y2f::q0B,[yY,y4,ya,y1j],[y4,y1y,ya,y0],[y2g,y4,ya,y0],y0l::y1o::qR]
def s13_x_3:=t16 s13_d_3
def s13_d_4:=[y4::y3::y1h::qa,[y4,y3,y0w,ya,y0],y4::y3::y2C::qa,y0S::yY::q1g,y0S::qr,ym::q0v,y4::y3::yD::qa,q0v,y1N::ym::q1g,yY::ym::q1j,ym::q0B,y4::y3::y3k::qa,y2f::q2,yY::q0B,y0Z::qr,[y4,y3,ya,y0,y05],y0l::qr,y1o::qr,[y4,y3,ya,y0,y1j],y48::qr]
def s13_x_4:=t16 s13_d_4
def s13_d_5:=[y4::y3::y0w::qa,y0S::q2,ym::q2,y0r::q2,yY::q2,qr]
def s13_x_5:=t16 s13_d_5
def s13_d_6:=[q2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_L:Lw true s13_R s13_T 7:=by
  have z:∀ s∈s13_Z,SP true s13_R s13_T s:=zE 0 1 s13_B s2_B s2_L (zS 0 s13_B s11_B s11_L (zS 4 s13_B s1_B s1_L (zS 8 s13_B s12_B s12_L (zS 1 s13_B s7_B s7_L (zN)))))
  have tp:TP true s13_R s13_T s13_t:=mTP2 z
  have c:=mDC2 s13_B tp 20 2047 5 11 2048 17600780175361 0x7fffffffffffff s13_PM s13_QM s13_C16 s13_K16
  have l2:=lSF2 s13_d_2 0 [] (dH s13_P 1 1 [4]) c (LN0 true s13_T 1)
  have n2:2=s13_d_2.length:=rfl
  have l3:=lSF2 s13_d_3 2 s13_x_2 (dH s13_P 8 12 [85946746473337]) c l2 n2
  have n3:13=s13_d_3.length:=rfl
  have l4:=lSF2 s13_d_4 13 s13_x_3 (dH s13_P 71 100 [0x1b00b006094492b441b1140c3b2001b51b800b4b1b24b536b7b7b9ba0bb4bb003689b68bc8b3b98c03060bdbaabdb606c4c5]) c l3 n3
  have n4:20=s13_d_4.length:=rfl
  have l5:=lSF2 s13_d_5 20 s13_x_4 (dH s13_P 138 51 [0x221e300b0007c16679c11212101b4161be11442b12beb2be002b5b9ba1bb227b3a66ab8b870075b65abcaa001c0727ab366b3c6770705b3177bd0022bf66bf2b,0x1b6520205bfc25589b28c7c8c9ca5bc00558cb8cc80505c23e0]) c l4 n4
  have n5:6=s13_d_5.length:=rfl
  have l6:=lSF2 s13_d_6 6 s13_x_5 (dH s13_P 22 29 [0x2b092b455b13e1252b223233b53e1]) c l5 n5
  exact lSr2 s13_B l6

def s14_T:=0x6ac86ac86ac86ac8
def s14_R:=[0,1,2,3]
def s14_E:=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s14_B:bOK s14_T s14_R s14_E=true:=by decide +kernel
def s14_Z:=[(52428,4,[0,2,3],false),(65280,4,[0,1,2],false),(43690,4,[1,3,2],false),(61680,4,[1,0,3],false)]
def s14_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(0,1,2)]),(2,[]),(3,[(0,1,2)]),(1,[]),(0,[(0,0,2)]),(3,[]),(2,[(0,0,2)]),(1,[(2,1,2)]),(3,[(2,1,2)]),(0,[(2,0,2)]),(2,[(2,0,2)]),(2,[(0,2,1)]),(0,[(0,1,2)])]
def s14_t:Tb:=(s14_C.map (mC true s14_Z),[],[[]],[3,6,7,9,11,13,14],[0,1,2,4,5,8,10,12,15])
def s14_PM:=[8,64,128,512,2048,8192,16384]
def s14_QM:=[1,2,4,16,32,256,1024,4096,32768]
def s14_C16:=t16 s14_t.cuts
def s14_K16:=t16 (s14_t.kws.map mK)
def s14_P:=[[0,2,1,3,4,6,5,7,8,14,16,23,20,9,17,18],[21,22,28,15,19,25,24,26,29,43,27,30,31,36,37,38],[39,40,41,45,32,33,34,35,10,42,44,46,47,48,49,11],[50,51,52,12,53,13]]
def s14_d_3:=[[yE,y6,yi,y2],[yy,yE,y6,y0],[yE,y6,yi,y0],[yE,y6,yi],[y0k,yE,yi,y2],y4::y5R::qR,[y1N,y4,yi,y2],[yy,y4,yi,y2],y0t::y6::qR,y0l::y6::qR,[yy,y6,y4,yi],y0k::y6::qR,[y0k,y6,yi,y3],y5S::q36,[yX,y4,yi,y2],[y4,y3,y5T,y2]]
def s14_x_3:=t16 s14_d_3
def s14_d_4:=[y49::q2,y5U::q2,y08::q2,y5V::q2,yE::y6::qk,yE::y6::qR,yE::y4::yi::qa,[yE,y4,yi,y2],y1N::q2,y0Z::q2,y2F::q2,ym::q0y,yy::q2,yx::q2,y6::q0y,yI::y6::q1j,y6::q2U,y6::qr,y08::y6::qg,yy::y6::qg,y0Z::y6::qg,yx::y6::qg,y6::q2S,[y6,y4,yi,y3],yI::y6::q36,yN::q2S,[yN,y4,yi,y3],yN::yI::q36,y0k::q2,y4::y0m::qk,y0K::q2,y4::yi::q11,y49::q0y,y0k::q0y,[y4,y0m,yi,y3,y2],y0K::q0y,y0t::q2,yK::q2,y0l::q2,yX::q2]
def s14_x_4:=t16 s14_d_4
def s14_d_5:=[yE::q2,ym::q2,y6::q2,y6::qg,yN::qg,q1n,q0y,yI::q1j,q1L,q01]
def s14_x_5:=t16 s14_d_5
def s14_d_6:=[q2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_L:Lw true s14_R s14_T 7:=by
  have z:∀ s∈s14_Z,SP true s14_R s14_T s:=zS 2 s14_B s3_B s3_L (zS 8 s14_B s2_B s2_L (zS 1 s14_B s3_B s3_L (zS 4 s14_B s2_B s2_L (zN))))
  have tp:TP true s14_R s14_T s14_t:=mTP2 z
  have c:=mDC2 s14_B tp 14 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) s14_PM s14_QM s14_C16 s14_K16
  have l3:=lSF2 s14_d_3 0 [] (dH s14_P 12 12 [2281201410851]) c (LN0 true s14_T 2)
  have n3:16=s14_d_3.length:=rfl
  have l4:=lSF2 s14_d_4 16 s14_x_3 (dH s14_P 135 47 [0x294211336b86ab36613a0053227b479b37702b9b10b111b5210b592e0800b611b03b6621b8bbb031331baa3e0226bb7bc76b3663e468866b2262e177b288b2b,0xf8e03b220ba20e0b72b1730b4bcb720223bd2b622b003b7]) c l3 n3
  have n4:40=s14_d_4.length:=rfl
  have l5:=lSF2 s14_d_5 40 s14_x_4 (dH s14_P 237 57 [0x10933b8a22b30e011b4b9110b1b50031900b611b022bb1131e0ba522a00bcb033bf11b4113121241b7bdc0446c1343141c966cacb33cc1b91e531c2c333c46,0x14124242442441e5c5c6b2b2c7cd91ce1b10ba557c2c530e0be22cf0e035002c8225d07d170b50e1b7c322c67050d222d30e12035350503553550e1bdc488c7d,0x40e1a1d51c0420be33d60e320b01d715d8c14be0d90c854da223e0223]) c l4 n4
  have n5:10=s14_d_5.length:=rfl
  have l6:=lSF2 s14_d_6 10 s14_x_5 (dH s14_P 28 36 [0x9001b8151ab314b41b9b105b50b6040b0445]) c l5 n5
  exact lSr2 s14_B l6

def s15_T:=0x1ab81ab81ab81ab8
def s15_R:=[0,1,2,3]
def s15_E:=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s15_B:bOK s15_T s15_R s15_E=true:=by decide +kernel
def s15_Z:=[(13107,4,[2,0,3],false),(43690,4,[1,2,3],false),(39321,4,[0,2,3],false),(255,3,[0,2,1],false),(65280,4,[0,1,2],false),(61680,3,[3,1,0],true),(61455,5,[0,1,2],false)]
def s15_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,1,2)]),(1,[]),(1,[(1,0,1)]),(2,[]),(1,[(1,2,0)]),(3,[]),(4,[(1,0,1)]),(0,[(2,1,2)]),(4,[(3,1,2)]),(5,[]),(0,[]),(4,[]),(6,[(3,1,2)]),(6,[])]
def s15_t:Tb:=(s15_C.map (mC true s15_Z),[],[[]],[3,4,5,7,9,11,12],[0,1,2,6,8,10,13,14,15])
def s15_PM:=[8,16,32,128,512,2048,4096]
def s15_QM:=[1,2,4,64,256,1024,8192,16384,32768]
def s15_C16:=t16 s15_t.cuts
def s15_K16:=t16 (s15_t.kws.map mK)
def s15_P:=[[1,0,5,9,11,6,3,10,2,4,14,15,7,16,17,8],[20,21,23,18,19,22,32,33,34,35,37,39,24,25,26,27],[28,29,30,31,36,38,12,40,41,42,43,13]]
def s15_d_3:=[[yx,y4,y1b,y0],[y6,y5W,y1b,y0],y2e::y6::qR,y2f::y6::qR]
def s15_x_3:=t16 s15_d_3
def s15_d_4:=[y4::y3::y2C::qa,y0S::yY::q1g,ym::q0v,y4::y3::yD::qa,q0v,y1N::ym::q1g,[ym,y4,y3,y0s,y2],yY::ym::q1j,y4::y3::y3j::qa,y0j::yY::q1j,y4::y3::y1b::qa,q3r,yx::q2,[y6,y4,y3,y1b,y0],[y6,y4,y1b,y0],[yy,y6,y4,y0],[y6,y4,y3,y0,yf],yx::y6::qg,y6::q1e,yY::y6::qg,yN::q1e,yN::yY::qg,y2e::q2,[y4,y3,ya,y0s,y2],y2f::q2,yY::y4::q11,y5X::q2,y4::y1O::qk,y0l::q2,[y4,y3,y0,y1j,y2]]
def s15_x_4:=t16 s15_d_4
def s15_d_5:=[y0S::q2,ym::q2,y0j::q2,y6::q2,y6::qg,yN::qg,[y4,y3,y0,y0s,y2],yY::q2,y10::q2,q01]
def s15_x_5:=t16 s15_d_5
def s15_d_6:=[q2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_L:Lw true s15_R s15_T 7:=by
  have z:∀ s∈s15_Z,SP true s15_R s15_T s:=zS 0 s15_B s2_B s2_L (zS 1 s15_B s4_B s4_L (zE 0 1 s15_B s3_B s3_L (zS 0 s15_B s8_B s8_L (zS 8 s15_B s1_B s1_L (zS 4 s15_B s8_B s8_L (zE 2 3 s15_B s12_B s12_L (zN)))))))
  have tp:TP true s15_R s15_T s15_t:=mTP2 z
  have c:=mDC2 s15_B tp 14 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) s15_PM s15_QM s15_C16 s15_K16
  have l3:=lSF2 s15_d_3 0 [] (dH s15_P 1 1 [1]) c (LN0 true s15_T 2)
  have n3:4=s15_d_3.length:=rfl
  have l4:=lSF2 s15_d_4 4 s15_x_3 (dH s15_P 47 59 [0x18e01e3619e012501e229112ab01191e12b12a1b200b318b2b31b40202]) c l3 n3
  have n4:30=s15_d_4.length:=rfl
  have l5:=lSF2 s15_d_5 30 s15_x_4 (dH s15_P 224 19 [0x1100636a65621001007b0301b2b3b86b9170025520030e0b5b6301ba6100255230e23b72012c1c26217232c300110e0240141224420401c4c521c62c72c81100,0x110e11bb1bc040545b154540e5b1bdb1be88b53c9060bbbd13137311bf32552600ca331125527b0b6b7bcbe1313b4b4c0cb600cc25232cd112412122420ce024,0x1cf12bfc042252232e0]) c l4 n4
  have n5:10=s15_d_5.length:=rfl
  have l6:=lSF2 s15_d_6 10 s15_x_5 (dH s15_P 26 36 [0x70a0b00b20b3b804b907b57b6747bab744d0]) c l5 n5
  exact lSr2 s15_B l6

def s16_T:=0x6868686868686868
def s16_R:=[0,1,2]
def s16_E:=[(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s16_B:bOK s16_T s16_R s16_E=true:=by decide +kernel
def s16_Z:List SD:=[]
def s16_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s16_t:Tb:=(s16_C.map (mC true s16_Z),[],[[]],[3,5,6],[0,1,2,4,7])
def s16_PM:=[8,32,64]
def s16_QM:=[1,2,4,16,128]
def s16_C16:=t16 s16_t.cuts
def s16_K16:=t16 (s16_t.kws.map mK)
def s16_P:=[[0,1,2,3,6,4,5,7,8,9,10,11]]
def s16_d_1:=[[yE,y1h],[ym,y1i],[y2e,yi]]
def s16_x_1:=t16 s16_d_1
def s16_d_2:=[[yE,y0w,y0],[y4,y3,y1h],y5Y::q36,[ym,y3,y04],[y4,y1i,y0],[y2D,y4,y0],[y4,yi,y0s],y2e::qR,y2E::qR]
def s16_x_2:=t16 s16_d_2
def s16_d_3:=[yE::qg,y4::q2r,y0S::qg,y1a::qg,ym::qg,q3h,y0j::qg,y0r::qg,q2S,q1e,yI::qg,yY::qg]
def s16_x_3:=t16 s16_d_3
def s16_d_4:=[qg]
set_option maxHeartbeats 0 in
theorem s16_L:Lw true s16_R s16_T 5:=by
  have z:∀ s∈s16_Z,SP true s16_R s16_T s:=zN
  have tp:TP true s16_R s16_T s16_t:=mTP2 z
  have c:=mDC2 s16_B tp 0 31 3 5 32 1057 32767 s16_PM s16_QM s16_C16 s16_K16
  have l1:=lSF2 s16_d_1 0 [] (dH s16_P 0 0 []) c (LN0 true s16_T 0)
  have n1:3=s16_d_1.length:=rfl
  have l2:=lSF2 s16_d_2 3 s16_x_1 (dH s16_P 6 6 [4386]) c l1 n1
  have n2:9=s16_d_2.length:=rfl
  have l3:=lSF2 s16_d_3 9 s16_x_2 (dH s16_P 12 12 [78170703748]) c l2 n2
  have n3:12=s16_d_3.length:=rfl
  have l4:=lSF2 s16_d_4 12 s16_x_3 (dH s16_P 12 13 [20020528192176]) c l3 n3
  exact lSr2 s16_B l4

def s17_T:=0x1aa81aa81aa81aa8
def s17_R:=[0,1,2,3]
def s17_E:=[(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s17_B:bOK s17_T s17_R s17_E=true:=by decide +kernel
def s17_Z:=[(13107,5,[0,2,3],false),(61455,5,[0,1,2],false),(39321,4,[0,2,3],false),(61680,4,[0,1,3],false),(43690,4,[1,2,3],false),(65280,4,[0,1,2],false)]
def s17_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(0,0,2),(1,3,1)]),(2,[]),(1,[]),(3,[]),(0,[(0,0,1)]),(4,[]),(5,[]),(0,[(0,0,2)]),(0,[(0,1,2)])]
def s17_t:Tb:=(s17_C.map (mC true s17_Z),[],[[]],[3,5,7,9,11,12],[0,1,2,4,6,8,10,13,14,15])
def s17_PM:=[8,32,128,512,2048,4096]
def s17_QM:=[1,2,4,16,64,256,1024,8192,16384,32768]
def s17_C16:=t16 s17_t.cuts
def s17_K16:=t16 (s17_t.kws.map mK)
def s17_P:=[[0,3,4,6,7,10,11,12,9,2,5,8,1,14,18,13],[15,16,17,19]]
def s17_d_3:=[[y4,yD,ya,y2],[y4,y1b,ya,y0]]
def s17_x_3:=t16 s17_d_3
def s17_d_4:=[ym::q0v,q0v,y0Z::q2,y2F::q2,ym::y4::q11,y6::q3r,q3r,yx::q2,y6::qr,y0l::q2]
def s17_x_4:=t16 s17_d_4
def s17_d_5:=[ym::q2,y6::q2,q01]
def s17_x_5:=t16 s17_d_5
def s17_d_6:=[q2]
set_option maxHeartbeats 0 in
theorem s17_L:Lw true s17_R s17_T 7:=by
  have z:∀ s∈s17_Z,SP true s17_R s17_T s:=zS 0 s17_B s16_B s16_L (zE 2 3 s17_B s12_B s12_L (zE 0 1 s17_B s2_B s2_L (zS 4 s17_B s1_B s1_L (zS 1 s17_B s4_B s4_L (zS 8 s17_B s1_B s1_L (zN))))))
  have tp:TP true s17_R s17_T s17_t:=mTP2 z
  have c:=mDC2 s17_B tp 10 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s17_PM s17_QM s17_C16 s17_K16
  have l3:=lSF2 s17_d_3 0 [] (dH s17_P 0 0 []) c (LN0 true s17_T 2)
  have n3:2=s17_d_3.length:=rfl
  have l4:=lSF2 s17_d_4 2 s17_x_3 (dH s17_P 14 16 [0x5b19051106b1611]) c l3 n3
  have n4:10=s17_d_4.length:=rfl
  have l5:=lSF2 s17_d_5 10 s17_x_4 (dH s17_P 63 78 [0x2205a69a0032711b42e032ab22430b5b0b69b000711b73e1434b0b3473b83b22b34080828481e6]) c l4 n4
  have n5:3=s17_d_5.length:=rfl
  have l6:=lSF2 s17_d_6 3 s17_x_5 (dH s17_P 16 18 [0xe1522363430e57211]) c l5 n5
  exact lSr2 s17_B l6

def s18_T:=0x7e7e7e7e7e7e7e7e
def s18_R:=[0,1,2]
def s18_E:=[(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s18_B:bOK s18_T s18_R s18_E=true:=by decide +kernel
def s18_Z:List SD:=[]
def s18_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s18_t:Tb:=(s18_C.map (mC true s18_Z),[],[[]],[1,2,3,4,5,6],[0,7])
def s18_PM:=[2,4,8,16,32,64]
def s18_QM:=[1,128]
def s18_C16:=t16 s18_t.cuts
def s18_K16:=t16 (s18_t.kws.map mK)
def s18_P:=[[0,5,10,1,2,3,4,6,7,8,9,11,12,13,14]]
def s18_d_2:=[[yE,y0w,y0],[y4,y3,y3i],[y4,y3,y2C],[y4,y3,y2d],[y4,y3h,y3],[ym,y3,y04],[y4,y3j,y0],[y4,y46,y0],[y4,y3k,y0],[y5Z,y4,y0],[y4,yi,y0s],y60::qR,y47::qR,y1p::qR,y2f::qR]
def s18_x_2:=t16 s18_d_2
def s18_d_3:=[yE::qg,y4::q2r,y0S::qg,y1a::qg,ym::qg,q3h,y0j::qg,y0r::qg,q2S,q1e,yI::qg,yY::qg]
def s18_x_3:=t16 s18_d_3
def s18_d_4:=[qg]
set_option maxHeartbeats 0 in
theorem s18_L:Lw true s18_R s18_T 5:=by
  have z:∀ s∈s18_Z,SP true s18_R s18_T s:=zN
  have tp:TP true s18_R s18_T s18_t:=mTP2 z
  have c:=mDC2 s18_B tp 0 3 6 2 4 1365 4095 s18_PM s18_QM s18_C16 s18_K16
  have l2:=lSF2 s18_d_2 0 [] (dH s18_P 0 0 []) c (LN0 true s18_T 1)
  have n2:15=s18_d_2.length:=rfl
  have l3:=lSF2 s18_d_3 15 s18_x_2 (dH s18_P 18 22 [0x345611789a22b0b1b2b3]) c l2 n2
  have n3:12=s18_d_3.length:=rfl
  have l4:=lSF2 s18_d_4 12 s18_x_3 (dH s18_P 12 13 [57544366727856]) c l3 n3
  exact lSr2 s18_B l4

def s19_T:=0x2aa82aa82aa82aa8
def s19_R:=[0,1,2,3]
def s19_E:=[(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s19_B:bOK s19_T s19_R s19_E=true:=by decide +kernel
def s19_Z:=[(43690,5,[1,2,3],false)]
def s19_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s19_t:Tb:=(s19_C.map (mC true s19_Z),[],[[]],[3,5,7,9,11,13],[0,1,2,4,6,8,10,12,14,15])
def s19_PM:=[8,32,128,512,2048,8192]
def s19_QM:=[1,2,4,16,64,256,1024,4096,16384,32768]
def s19_C16:=t16 s19_t.cuts
def s19_K16:=t16 (s19_t.kws.map mK)
def s19_P:=[[0]]
def s19_d_5:=[q2]
set_option maxHeartbeats 0 in
theorem s19_L:Lw true s19_R s19_T 6:=by
  have z:∀ s∈s19_Z,SP true s19_R s19_T s:=zS 1 s19_B s18_B s18_L (zN)
  have tp:TP true s19_R s19_T s19_t:=mTP2 z
  have c:=mDC2 s19_B tp 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s19_PM s19_QM s19_C16 s19_K16
  have l5:=lSF2 s19_d_5 0 [] (dH s19_P 2 5 [61376]) c (LN0 true s19_T 4)
  exact lSr2 s19_B l5

def s20_T:=0x2ac82ac82ac82ac8
def s20_R:=[0,1,2,3]
def s20_E:=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s20_B:bOK s20_T s20_R s20_E=true:=by decide +kernel
def s20_Z:=[(43690,4,[1,3,2],false),(61680,4,[0,1,3],false),(52428,3,[0,2,3],false)]
def s20_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,0,2)]),(1,[]),(2,[]),(0,[])]
def s20_t:Tb:=(s20_C.map (mC true s20_Z),[],[[]],[3,6,7,9,11,13],[0,1,2,4,5,8,10,12,14,15])
def s20_PM:=[8,64,128,512,2048,8192]
def s20_QM:=[1,2,4,16,32,256,1024,4096,16384,32768]
def s20_C16:=t16 s20_t.cuts
def s20_K16:=t16 (s20_t.kws.map mK)
def s20_P:=[[1,0,2,5,3,4,6]]
def s20_d_3:=[[y0k,yi,y3,y2],[yB,y4,yi,y2]]
def s20_x_3:=t16 s20_d_3
def s20_d_4:=[q0y,q1L,yB::q2]
def s20_x_4:=t16 s20_d_4
def s20_d_5:=[q2]
set_option maxHeartbeats 0 in
theorem s20_L:Lw true s20_R s20_T 6:=by
  have z:∀ s∈s20_Z,SP true s20_R s20_T s:=zS 1 s20_B s3_B s3_L (zS 4 s20_B s5_B s5_L (zS 2 s20_B s7_B s7_L (zN)))
  have tp:TP true s20_R s20_T s20_t:=mTP2 z
  have c:=mDC2 s20_B tp 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s20_PM s20_QM s20_C16 s20_K16
  have l3:=lSF2 s20_d_3 0 [] (dH s20_P 0 0 []) c (LN0 true s20_T 2)
  have n3:2=s20_d_3.length:=rfl
  have l4:=lSF2 s20_d_4 2 s20_x_3 (dH s20_P 9 9 [5654970931]) c l3 n3
  have n4:3=s20_d_4.length:=rfl
  have l5:=lSF2 s20_d_5 3 s20_x_4 (dH s20_P 22 24 [0x412101014141050e132620e1]) c l4 n4
  exact lSr2 s20_B l5

def s21_T:=0x1aaab8a81aaab8a8
def s21_R:=[0,1,2,3,4]
def s21_E:=[(0,2,3),(1,1,3),(2,1,5),(3,4,12),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s21_B:bOK s21_T s21_R s21_E=true:=by decide +kernel
def s21_Z:=[(858980352,4,[0,2,3],false),(4042260480,4,[0,1,3],false),(4042264335,7,[0,1,2,3],false),(858993459,7,[0,2,3,4],false),(2852170240,4,[1,2,4],false),(4027576335,7,[0,1,2,4],false),(4278190080,4,[0,1,2],false),(65280,3,[0,2,1],false),(808464432,4,[0,3,4],false),(4278190335,7,[0,1,2,3],false),(3425946675,6,[0,1,2,4],false),(4026593280,3,[4,1,0],true),(4278255360,7,[0,1,2,4],false),(572662306,4,[2,4,3],false),(3435934515,6,[0,2,3,1],false)]
def s21_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,1,2)]),(1,[(1,0,1)]),(2,[(0,0,2),(1,4,1),(0,2,3)]),(3,[(0,0,1),(0,0,3),(0,1,2)]),(4,[(1,1,0)]),(5,[(0,0,3),(1,4,1),(3,4,2)]),(6,[(1,0,1)]),(2,[(0,2,3),(0,0,4),(3,5,2)]),(3,[(0,0,3),(3,4,1),(0,1,2)]),(3,[(0,0,3),(1,4,1),(0,1,2)]),(7,[]),(2,[(0,2,3),(1,0,4),(3,1,5)]),(2,[(0,2,3),(3,0,4),(2,0,4)]),(5,[(0,0,2),(1,4,1)]),(2,[(0,0,2),(1,4,1)]),(0,[]),(3,[(0,0,1),(0,0,3)]),(3,[(0,0,1),(0,1,2)]),(1,[]),(1,[(3,0,1)]),(8,[(0,0,2)]),(2,[(0,0,2),(0,2,3)]),(5,[(0,0,3)]),(4,[]),(3,[(0,0,1),(2,0,3),(0,1,2)]),(3,[(0,0,1),(0,1,2),(1,0,5)]),(3,[(0,0,1),(0,1,2),(2,0,5)]),(5,[(0,0,2),(2,0,2)]),(5,[(0,0,3),(1,4,1)]),(5,[(0,0,3),(3,4,2)]),(9,[(0,0,3),(1,4,1)]),(3,[(0,0,3),(0,1,2)]),(10,[(0,2,1)]),(2,[(0,2,3),(0,0,4)]),(2,[(0,2,3),(3,0,4)]),(11,[]),(6,[]),(3,[(0,0,3),(3,4,1)]),(12,[(0,0,3),(1,4,1),(3,4,2)]),(4,[(1,2,0)]),(3,[(3,0,3),(3,4,1),(0,1,2)]),(3,[(0,1,2),(0,0,4)]),(2,[(0,2,3),(0,0,4),(1,5,1)]),(13,[(0,0,2)]),(2,[(0,2,3),(1,0,4),(0,5,2)]),(14,[(0,1,2)]),(2,[(0,2,3),(3,0,4),(3,5,2)]),(2,[(0,2,3),(2,0,4)]),(2,[(0,2,3),(3,4,2),(3,5,0)]),(1,[(2,2,1)]),(2,[(0,2,3),(3,4,2),(1,5,1)]),(12,[(0,0,2),(1,4,1)]),(3,[(0,0,1)]),(3,[(0,0,1),(0,4,3)]),(14,[]),(3,[(0,0,1),(3,4,3)]),(2,[(0,0,2)]),(3,[(0,0,1),(2,0,3)]),(12,[(0,0,2)]),(3,[(2,0,1),(0,1,2)]),(3,[(3,0,1),(3,4,3)]),(3,[(0,0,3)]),(12,[(0,0,3),(1,4,1)]),(12,[(0,0,3),(3,4,2)]),(9,[(0,0,3)]),(3,[(0,0,3),(0,1,3)]),(3,[(0,0,3),(0,4,1)]),(12,[(0,0,3),(1,4,2)]),(3,[(2,0,3),(0,1,2)]),(3,[(3,0,3),(3,4,1)]),(2,[(0,2,3),(1,0,4)]),(3,[(0,1,2),(2,0,4)]),(3,[(0,1,2),(0,4,3)]),(2,[(0,2,3)]),(3,[(0,1,2),(3,4,3)]),(2,[(0,2,3),(3,4,2)]),(12,[(3,2,3)]),(3,[(1,0,1)]),(5,[]),(2,[]),(3,[(2,0,1)]),(12,[(2,0,2)]),(3,[(3,0,1)]),(12,[(0,0,3)]),(3,[(2,0,3)]),(9,[]),(12,[(2,0,3)]),(3,[(3,0,3)]),(3,[(0,1,2)]),(3,[(0,1,3)]),(12,[(0,2,3)]),(3,[]),(12,[])]
def s21_t:Tb:=(s21_C.map (mC true s21_Z),[],[[]],[3,5,7,11,12,13,15,17,19,21,23,25,27,28],[0,1,2,4,6,8,9,10,14,16,18,20,22,24,26,29,30,31])
def s21_PM:=[8,32,128,2048,4096,8192,32768,131072,524288,2097152,8388608,33554432,134217728,268435456]
def s21_QM:=[1,2,4,16,64,256,512,1024,16384,65536,262144,1048576,4194304,16777216,67108864,536870912,1073741824,2147483648]
def s21_C16:=t16 s21_t.cuts
def s21_K16:=t16 (s21_t.kws.map mK)
def s21_P:=[[18,0,1,23,4,10,15,3,35,16,6,17,20,22,52,58],[13,61,36,43,14,37,8,31,56,96,21,99,100,39,41,2],[93,5,115,116,95,98,102,28,51,62,94,103,105,110,112,101],[88,97,9,109,111,114,124,128,34,134,54,83,91,104,107,113],[118,121,122,29,126,127,130,131,33,135,141,145,63,78,117,119],[120,123,125,129,132,133,140,72,84,89,106,108,26,30,136,137],[138,139,142,143,144,146,148,149,150,156,158,159,160,164,167,170],[57,66,79,80,92,7,24,32,38,147,151,152,153,154,161,162],[166,168,169,171,53,64,67,68,69,71,73,74,82,86,90,11],[155,157,40,163,165,47,172,55,59,60,65,175,177,183,184,185],[189,85,87,12,19,25,27,42,44,45,46,48,49,50,173,174],[176,70,178,179,180,181,182,186,187,188,75,76,190,191,77,81]]
def s21_d_3:=[[yL,y0l,yD,ya],[y4,yD,ya,y61],[y1P,yD,ya,y1],[y4,y62,ya,y1],[y4,y63,ya,y1],[y06,y4,y2G,ya],y2H::q1k,[y1P,yA,ya,y0],y64::q0B,[y06,y4,y2h,ya],[y65,y4,yA,y2],y06::q1k,[yl,y4a,yA,ya],y66::q1k,y67::q1k,y68::q0B,[y06,y4,y4b,ya],[y4c,y4,y4d,ya],[y4,y69,ya,y1],[y4,y4e,y1Q,ya]]
def s21_x_3:=t16 s21_d_3
def s21_d_4_0:=[y12::q0n,y2i::q0n,ym::yl::q2T,yL::ym::q2T,[ym,yD,ya,y05,y1],[y0l,ym,yD,ya,y1],yl::q0n,[yl,y4,yD,ya,y0],yl::q2T,yL::q2T,[y4,y4f,yD,ya,y1],y4g::q0n,y0l::q0n,[y4,y4h,yD,ya,y1],[y4,yD,ya,y6a,y1],y6b::q0n,[y4,yD,y0T,ya,y1],y13::q0n,[ym,y4,y2I,ya,y1],[ym,y4,yA,ya,y1],[y06,ym,y4,yA,y2],ym::yl::q1k,[y0l,ym,yl,y3,ya],[yL,y0l,ym,y3,ya],[y6c,ym,y3,ya,y1],[y1P,ym,y3,ya,y1],[y4,y6d,y3,ya,y1],[ym,y4,y2h,ya,y1],[y0j,y06,y4,yA,y2],y0j::yl::q1k,[y0j,y4,y1y,ya,y1],y06::y4::y2G::qa,[y4,y1z,y2G,ya,y0],[y06,y4,y1z,y3,ya],[y06,y4,yA,ya,y1],[yl,y4,yA,ya,yH],y2H::y4::yA::qa,[y1R,y4,yA,ya,y1],[y1R,y4,yA,yu,y2],[y4,yA,y0T,ya,y0],y13::y06::q0B,y1P::yl::q13,y4i::yl::q13,[yl,y4,y2h,ya,y0],y2H::yl::q0B,[y12,y4,yA,y3l,y2],[y1R,y12,y4,yA,y2],y12::q1E,[yl,y4,yA,ya,y2j],y06::yl::q1k,[y06,y4,y3m,yA,y2],[y4j,y06,y4,yA,y2],y06::q1E,y06::q1k,yl::y4a::yA::qa,[yl,y4,yA,ya,y3l],y1R::yl::q1k,y2J::q1E,y3n::q1E,[yl,y4,y2I,ya,y0],[y06,y4,y3,ya,y3o],y4k::y06::q0B,[yl,y4,y6e,ya,y0],[y2J,y4,y3,y0,y3o]]
def s21_d_4_1:=[[yl,y4,y4b,ya,y0],[yl,y4,y1y,ya,y0],[yL,y4,y1y,ya,y0],[y4,y1y,ya,y1,yH],y6f::qV,[y2g,y4,y0T,y0,y1],[y6g,y4,y3,ya,y3p],[y4,y2k,y3,ya,yH],[y4,y2k,y4d,ya,y0],[y4c,y4,y2k,y3,ya],y1P::y1o::qv,[y4,y6h,y3,ya,y1],[y6i,y4,y2h,ya,y1],[y2K,y4,y1Q,ya,y1],[y4,y1Q,ya,y1],y4::y4e::y1Q::qa]
def s21_d_4:=(s21_d_4_0++s21_d_4_1)
def s21_x_4:=t16 s21_d_4
def s21_d_5_0:=[y12::q1M,y2i::q1M,ym::yl::q0v,yL::ym::q0v,ym::y4::yD::q0f,ym::q0n,yl::q1M,yl::q0v,yL::q0v,y4::y4f::yD::q7,y4g::q1M,y4::yD::q0f,q0n,ym::y4::y2I::q7,y06::ym::q3s,y12::ym::qV,y2i::ym::qV,ym::q2V,ym::yl::qV,ym::q0g,y06::ym::yl::q1j,ym::yl::qr,ym::yl::q0B,yL::ym::q0B,[ym,y3,ya,y05,y1],y0l::ym::qV,[y0l,ym,y3,ya,y1],[ym,y4,y3,y0T,ya,y1],y13::ym::qV,y0j::q0g,y0j::y06::yl::q1j,y0j::yl::q0B,y0j::y0Z::qV,y4::y1z::y2G::qa,y06::y4::y1z::qk,y4::y1z::q13,y06::q2V,yL::q0g,yL::yl::yA::qa,yl::y4::yA::q0f,[yl,y4,yA,y0,y2,yH],yL::y4::yA::qa,y4::y3m::yA::q7,y1R::q2V,y4::yA::q0f,y4::yA::yu::qa,y06::yl::qV,y06::qV,y2J::qp,y3n::qp,[yl,y4,y3,y0T,ya,y0],y13::yl::qr,[yl,y4,y3,ya,yH],y2H::yl::q2,y12::y4::yA::qa,[yl,y4,yA,y0,y2j,y2],y06::q0g,y06::y4::yA::qa,y6j::q0g,yl::y4::y3m::yA::qa,[yl,y4,yA,y0,y3l,y2],y4j::q0g,y1R::q0g,yl::q1E]
def s21_d_5_1:=[yl::y4::y2I::qa,y12::yl::qr,[yl,y4,y3,ya,y2j],y06::yl::qr,y06::yl::q0B,y2J::yl::qr,[yl,y4,y3,ya,y0,y3o],y4k::yl::qr,y3n::yl::qr,y0Z::yl::qr,y0l::yl::qr,yL::y0Z::qr,yL::y0l::qr,y4l::qV,y6k::qp,y0Z::y4::y1y::q0f,y4::y1y::q0f,y6l::qp,y0Z::q2s,y2g::y4::q0f,y4::y3::y0T::q2W,[y4,y3,ya,y0,y3p,y1],[y4,y3,ya,y0,y3p],[y4,y3,ya,y0,y6m,y1],y4::y2k::y3::q0f,y4::y2k::q13,[y1o,y4,y3,y0T,y0,y1],y13::y1o::q1N,y1o::q2s,y1P::qp,y4i::qp,y4::y2h::q0f,y2K::qV,y2K::y4::y1Q::q7,y4::y1Q::q7]
def s21_d_5:=(s21_d_5_0++s21_d_5_1)
def s21_x_5:=t16 s21_d_5
def s21_d_6:=[ym::q1M,q1M,y12::ym::qd,y12::qd,y2i::ym::qd,y2i::qd,ym::yl::qd,ym::yl::q2,yL::ym::q2,ym::qp,ym::qV,y2D::y4::q7,y6n::q2,y0j::yl::q2,y0j::qV,y4::y1z::q1,y4::y1z::qk,y0r::qp,yl::q2V,q2V,y06::yl::qd,y06::qd,yL::yl::q2,yL::yl::qk,yl::qp,yl::qP,[yl,y4,y3,y0,y2,yH],q0g,y12::yl::q2,[yl,y4,y3,y0,y2j,y2],y06::yl::q2,yl::qr,[yL,y4,y3,y0,y0n],yL::qr,y4l::qd,y4m::qp,y0Z::qp,y4::q0r,y0l::qp,y1o::qp,y4::y3::y0T::q0f,y13::qp,q2s,y2K::qd]
def s21_x_6:=t16 s21_d_6
def s21_d_7:=[ym::qd,y4::q1Z,y0j::qd,y0r::qd,yl::qd,yl::q2,[y4,y3,y0,y2,y1,y6o],yL::qd,yL::q2,y4m::qd,qp,q05,[y4,y3,y0,y2,y1,yH]]
def s21_x_7:=t16 s21_d_7
def s21_d_8:=[qd]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_L:Lw true s21_R s21_T 9:=by
  have z:∀ s∈s21_Z,SP true s21_R s21_T s:=zS 16 s21_B s2_B s2_L (zS 20 s21_B s1_B s1_L (zE 2 4 s21_B s13_B s13_L (zS 0 s21_B s14_B s14_L (zS 9 s21_B s4_B s4_L (zE 2 3 s21_B s15_B s15_L (zS 24 s21_B s1_B s1_L (zS 8 s21_B s8_B s8_L (zS 4 s21_B s3_B s3_L (zE 3 4 s21_B s17_B s17_L (zE 1 3 s21_B s19_B s19_L (zS 12 s21_B s8_B s8_L (zS 8 s21_B s15_B s15_L (zS 1 s21_B s3_B s3_L (zE 1 4 s21_B s20_B s20_L (zN)))))))))))))))
  have tp:TP true s21_R s21_T s21_t:=mTP2 z
  have c:=mDC2 s21_B tp 93 262143 14 18 262144 (oL [0x40001000040001,281476050456576,4398063288384,0x40001000040001]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) s21_PM s21_QM s21_C16 s21_K16
  have l3:=lSF2 s21_d_3 0 [] (dH s21_P 0 0 []) c (LN0 true s21_T 2)
  have n3:20=s21_d_3.length:=rfl
  have l4_0:=lSF2 s21_d_4_0 20 s21_x_3 (dH s21_P 65 108 [0x12112e0c41772c4224c5c52cf4c9bed621e0c4c5c9bebe1c6c4cae01c0c012c1af3acbc1cbc0d07c6c6d0c61c4d1bbd1d7c1c65f3ad8]) c l3 n3
  have l4_1:=lSF2 s21_d_4_1 20 s21_x_3 (dH s21_P 17 31 [0xd81f54d2d2f68d9c41e1c41d31c41d3]) c l3 n3
  have l4:=(LNa l4_0 l4_1)
  have n4:80=s21_d_4.length:=by decide +kernel
  have l5_0:=lSF2 s21_d_5_0 80 s21_x_4 (dH s21_P 449 101 [0x1c5cf7c91be142e077b5b544c522cfd6cac9be212c022b9697c14d444242e24cb22d0f02b5224c12b022442e2b0427b54d14c0d422cb4f1ff03f204d022f02d8,0x22d221d9112d97c501cf2f6952d311c011d37052b9b1f04da7f04c170bf100c97d477b2400da7e03c711070022bef3bcbf3bf3b343c8d6f6af133e0f213e042d,0x13e0c7c87233caf21f6b3f21f21d83a513f05f14b5f157d251b955ccf06f07f08f06bf107b104422f07b144f16b1525b15db55f175dbf0971bf0f17b10f090b1,0x4425f0a55f2212522112212f0a2dcc4f18dccc525292e2af2221225225f0bf0cd32cc22f0bbc2c62f1922121c452522f0c2252e111f0abb011bbbbb54011f09b,0xb0bbbb0f1af3c1f08f0d53ddf19380deb73f0ef2371bff1a11dc1f0dddf241bf1e051f18f24225b15ba55f25f26f1b55baf0fcc55f272b97955f3df3df04f06f,0x28f29f10f3df2ac6c695f22157f28f25baf3ec2f2bcc5955ccf29b1f26f2c2277f2df3ff1bf0ff27f10f2adaf07f2bf2cc6c6]) c l4 n4
  have l5_1:=lSF2 s21_d_5_1 80 s21_x_4 (dH s21_P 231 21 [0x2257f4052f407bbf1b022f0fd7f0dddbb0bf1d7d755f1000d71bfbbbbb2400f27bbf2abbbbf41f42def557f08f2df2ef0df2ef41d74f0ef567d7b2f425f3fddf,0x2f7440c7f3014423c872f57f57b5411bf0414b5f16f2ff30c34e0f31f6c13f3af311f0d1f43b883e344f4488f54f445812a8f6d33718b8448f582a8f6e11f08f,0x32f6f7133f59b8f32f45b8b8441f33dd411f32f46dd1a21f33f05def5a1b511f0ef70f158f23f711f47558e0181f7211f341f481185bf1e288bf1e1bf11b922f,0x3421b92f5b22af482e1a2]) c l4 n4
  have l5:=(LNa l5_0 l5_1)
  have n5:99=s21_d_5.length:=by decide +kernel
  have l6:=lSF2 s21_d_6 99 s21_x_5 (dH s21_P 1548 38 [0x2299644cd44cdc522cf4224c9beb34d6cdcab5b5b3424cd224e2c0c122d44b3224cd44cdcb22d0cdf02cdd124b52b52e1cd22412f1f9f03c5f4905f202215f49,0xdf5516505445e100f490505051cff5c50d821401df5141205445e100f5c05505e0612c0656b95d290f030d95bdb95007c99c1997944344300d39bdf047740049,0x9da3c7331010090e1221bef35d4f35f351644344342240f3503c800221d6b0f02b0b01b0c3b2b5330011088020203da07b07b0b5b50e47b0cab0d1b0b07b0b4b,0x4b2b5b53f200101d87b0b07b43f13f05f143d9c700c837b07b07b07b0f1500f06344b10220344b10220032204e2032204002402e202241641691e2212141a146,0x10224e2121614160024025bd65097b10744004340b2b222f07b10f1604400b103db0e1b020f5d20e13221212b13b8b1f173830db2200b18b1f5d022002205412,0x540415dfdf5516512054454450050550b955454594064b14343404e25f5ef095b1f5e505f0a5445b100b1b14433dc4430221b8313b2b5c33b0b00010130dc383,0x202300b8440022566522f185aa5e0c22f0b2f0c55b695f1955f1ab95e2b6c226d222c2c2aac25b622de5f0e22f23ceaace5df2295cef242acc22f2522b92ace2,0x2f22a246b95f18ba550f265512461baba155f1144f114011f0a53f030ba00ba0f11f1b0050057667b90606643463f4a1f0b6de661602203443166102203aa300,0x6691e22121a61a616f0c51652205aa512161a16002a021e0f19bcf24bcbc1b0f0f88f2700202f260f1b30d900101030bc707bc55f2800f29001f1001bf0225f5,0xff255e12052452025542020470750f5f5b954450511f1a600b7b7f2a6bd46476760b7f100055b26b246463f0bf0cde9e05f3ef2b5f2cf2d5ce5e0ceb6c2f3f9d,0x3c2f07c2c255c2f40f41f42f55ce55cecef2e55cccc5e00075f36f5655795ba5445505f36f3e5e00bd55f36f36f2f522f2bb150bd50ba0f4bf4bbd0bd464707b,0x1550f4bf300e0b2b240430e0b944bd7baba755f1144f1100f2cbaf2dbaba5050f04f16f31f11f43f08f080e07bcf2ebc7bcf44f58f32f59f2f0f300f31f4373b,0xc7f453f333dac700db37bc7bc70bc7b1bcb2e066f4a116161120162a6316610220b7aa312161a16002a0200b21e20010011211213b81f463f4730c822001f4c1,0xf4c12010f4c03094121f4df4d1443443511544300f4d03f3400551e0b831383f480020230f3430b23031010b84411881f5bc3f73f3cc31b03e2f0f11f743883b,0x4f17f45f46c3e1b5b5f60f0d383e08f133e38b813b031b83f754483f618b23b22b52308f763f77f78131038c31f4e813e0b5b52820b2811f798338f058f1488f,0x33f478f4e8f4e338f5a331b8313c33b4b4331013f7af7b3e083e1b8b844f62f63f64ddf0f3f7c3f61f62f150f2801f1c1f3cf1cf1c0f1c0f1c11b70b78055011,0x801f4f10833f7d18f50f7e881b011b51e0280b2808f63f060f2908f500f505581010101f7f1e1f6088f641f101e2f651ef10f4f1e2f801e4f816f8266169224b,0x744b7bd591b9141122bd16160b7f650e0b9b76]) c l5 n5
  have n6:44=s21_d_6.length:=rfl
  have l7:=lSF2 s21_d_7 44 s21_x_6 (dH s21_P 923 73 [0xe096b3c5b3cfb3b39b36b33e0b4b43e0b2b4b4c9be0606d6ca93b39030e03e3c0c100d4390b39b3b3939b3909b3b4cbb4d003b40b40e1b4003b143403020404,0x304e10322040220060b320260f830f02b1443022020e12402e2403f1220403b420200f3726206d120022400b3260f38200620020e03b420e0f12f1220262620b,0x13f38b100200303e10f1f220e02020f38b13b1f380220e0f84f03200202e10220400463f51433633b343434b24343036f374633f20d8343433400304e1334034,0xb800f513443b800f513d24430e234046e056b6d9b6d35df6b66b35be0050f04da5f0053535f0053363b66c000335536366c76c853606b6655b6596b6695b6f00,0xf1355b205f056f146bd5bd5f00535f4a53c7c8f1d9b6f15b69b6f06f07bdf16f0033f0093b69c13f1f3e29b69b6939b6f00db3b2e014610224e2636164643612,0x1614161e26161616002402211220161620a11443161643166f1d66b6161616161620162016a63b416a6b7f66166166102203aa36c76c81663612161a16161616,0x16002a0220161620ab71616a3c7c8b66e206063f526b7f1763f1d6d4003e2606f1d636f1df52f0903f520466463f6743664300403f0a4343434353b6b6643434,0x4e25346636606f67644356653dc443056655454b0d5d5b0f18f0bf0cf19cbd000f03d2f13db00f09dcb0d5b0d5b00d5b0d5d5b00b0d5b2e0f1a00de00f0e0f4,0xf06f1ef1e65be2020530220f5355f535f0522055620265df62020f1e655f1e52025f1e2665f53205b22020e125022062620522516610220b7aab76f14116e0f2,0x316166312161a161e2616161600b7f0e2a0202061626206ab7116aab76f121616a36b4166]) c l6 n6
  have n7:13=s21_d_7.length:=rfl
  have l8:=lSF2 s21_d_8 13 s21_x_7 (dH s21_P 44 105 [0xb3f01f01b3c5cfc9bef39b4b4f39d6cac0c1d4cbb3f01b3f01b3b4b3f01b3f01b3f01f39d0b4b4f12f12f02d1f37f37f39b4f66b4]) c l7 n7
  exact lSr2 s21_B l8

def s22_T:=0xeac8eac8eac8eac8
def s22_R:=[0,1,2,3]
def s22_E:=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s22_B:bOK s22_T s22_R s22_E=true:=by decide +kernel
def s22_Z:List SD:=[]
def s22_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s22_t:Tb:=(s22_C.map (mC true s22_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
def s22_PM:=[8,64,128,512,2048,8192,16384,32768]
def s22_QM:=[1,2,4,16,32,256,1024,4096]
def s22_C16:=t16 s22_t.cuts
def s22_K16:=t16 (s22_t.kws.map mK)
def s22_P:List (List Nat):=[]
def s22_d_3:=[q2]
set_option maxHeartbeats 0 in
theorem s22_L:Lw true s22_R s22_T 4:=by
  have z:∀ s∈s22_Z,SP true s22_R s22_T s:=zN
  have tp:TP true s22_R s22_T s22_t:=mTP2 z
  have c:=mDC2 s22_B tp 0 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) s22_PM s22_QM s22_C16 s22_K16
  have l3:=lSF2 s22_d_3 0 [] (dH s22_P 0 0 []) c (LN0 true s22_T 2)
  exact lSr2 s22_B l3

def s23_T:=0xe8e8e8e8e8e8e8e8
def s23_R:=[0,1,2]
def s23_E:=[(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s23_B:bOK s23_T s23_R s23_E=true:=by decide +kernel
def s23_Z:List SD:=[]
def s23_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s23_t:Tb:=(s23_C.map (mC true s23_Z),[],[[]],[3,5,6,7],[0,1,2,4])
def s23_PM:=[8,32,64,128]
def s23_QM:=[1,2,4,16]
def s23_C16:=t16 s23_t.cuts
def s23_K16:=t16 (s23_t.kws.map mK)
def s23_P:List (List Nat):=[]
def s23_d_3:=[qg]
set_option maxHeartbeats 0 in
theorem s23_L:Lw true s23_R s23_T 4:=by
  have z:∀ s∈s23_Z,SP true s23_R s23_T s:=zN
  have tp:TP true s23_R s23_T s23_t:=mTP2 z
  have c:=mDC2 s23_B tp 0 15 4 4 16 4369 65535 s23_PM s23_QM s23_C16 s23_K16
  have l3:=lSF2 s23_d_3 0 [] (dH s23_P 0 0 []) c (LN0 true s23_T 2)
  exact lSr2 s23_B l3

def s24_T:=0x6ae86ae86ae86ae8
def s24_R:=[0,1,2,3]
def s24_E:=[(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s24_B:bOK s24_T s24_R s24_E=true:=by decide +kernel
def s24_Z:=[(43690,5,[1,2,3],false),(61680,4,[0,1,3],false),(52428,4,[0,2,3],false),(255,4,[0,1,2],false),(52275,5,[0,1,2],false),(61455,5,[0,1,2],false)]
def s24_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,0,1)]),(1,[]),(2,[]),(3,[]),(4,[]),(4,[(0,1,2)]),(5,[(0,1,2)]),(0,[]),(5,[])]
def s24_t:Tb:=(s24_C.map (mC true s24_Z),[],[[]],[3,5,6,7,9,11,13,14],[0,1,2,4,8,10,12,15])
def s24_PM:=[8,32,64,128,512,2048,8192,16384]
def s24_QM:=[1,2,4,16,256,1024,4096,32768]
def s24_C16:=t16 s24_t.cuts
def s24_K16:=t16 (s24_t.kws.map mK)
def s24_P:=[[0,1,2,3,7,4,5,6,9,8]]
def s24_d_5:=[q1n]
def s24_x_5:=t16 s24_d_5
def s24_d_6:=[q2]
set_option maxHeartbeats 0 in
theorem s24_L:Lw true s24_R s24_T 7:=by
  have z:∀ s∈s24_Z,SP true s24_R s24_T s:=zS 1 s24_B s18_B s18_L (zS 4 s24_B s3_B s3_L (zS 2 s24_B s3_B s3_L (zS 0 s24_B s23_B s23_L (zE 1 3 s24_B s16_B s16_L (zE 2 3 s24_B s16_B s16_L (zN))))))
  have tp:TP true s24_R s24_T s24_t:=mTP2 z
  have c:=mDC2 s24_B tp 9 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) s24_PM s24_QM s24_C16 s24_K16
  have l5:=lSF2 s24_d_5 0 [] (dH s24_P 17 19 [0xe7112135531e122617]) c (LN0 true s24_T 4)
  have n5:1=s24_d_5.length:=rfl
  have l6:=lSF2 s24_d_6 1 s24_x_5 (dH s24_P 26 26 [0x40204010340440811232523191]) c l5 n5
  exact lSr2 s24_B l6

def s25_T:=0x2ce82ce82ce82ce8
def s25_R:=[0,1,2,3]
def s25_E:=[(0,2,3),(1,1,3),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s25_B:bOK s25_T s25_R s25_E=true:=by decide +kernel
def s25_Z:=[(21845,4,[1,2,3],false),(43690,4,[1,2,3],false),(61680,3,[0,1,3],false),(52428,4,[0,2,3],false),(255,4,[0,1,2],false),(65280,4,[0,1,2],false)]
def s25_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(0,[(0,0,1)]),(2,[]),(3,[]),(4,[]),(5,[]),(0,[(2,0,1)]),(0,[(0,0,2)]),(1,[(0,0,2)]),(0,[(2,0,2)]),(1,[(2,0,2)])]
def s25_t:Tb:=(s25_C.map (mC true s25_Z),[],[[]],[3,5,6,7,10,11,13],[0,1,2,4,8,9,12,14,15])
def s25_PM:=[8,32,64,128,1024,2048,8192]
def s25_QM:=[1,2,4,16,256,512,4096,16384,32768]
def s25_C16:=t16 s25_t.cuts
def s25_K16:=t16 (s25_t.kws.map mK)
def s25_P:=[[4,5,6,3,0,1,12,13,2,8,9,10,11,7,14,15]]
def s25_d_4:=[yi::q14,y0k::yi::qk]
def s25_x_4:=t16 s25_d_4
def s25_d_5:=[q1n,yI::q2,q2U,yB::qg]
def s25_x_5:=t16 s25_d_5
def s25_d_6:=[q2]
set_option maxHeartbeats 0 in
theorem s25_L:Lw true s25_R s25_T 7:=by
  have z:∀ s∈s25_Z,SP true s25_R s25_T s:=zS 0 s25_B s11_B s11_L (zS 1 s25_B s3_B s3_L (zS 4 s25_B s7_B s7_L (zS 2 s25_B s4_B s4_L (zS 0 s25_B s23_B s23_L (zS 8 s25_B s5_B s5_L (zN))))))
  have tp:TP true s25_R s25_T s25_t:=mTP2 z
  have c:=mDC2 s25_B tp 12 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) s25_PM s25_QM s25_C16 s25_K16
  have l4:=lSF2 s25_d_4 0 [] (dH s25_P 2 2 [69]) c (LN0 true s25_T 3)
  have n4:2=s25_d_4.length:=rfl
  have l5:=lSF2 s25_d_5 2 s25_x_4 (dH s25_P 71 87 [0x4565474588330012210330e04554303e0231b23e003001e30e19a9a0101e10e12e10102e10e1b0b1b0b10e1]) c l4 n4
  have n5:4=s25_d_5.length:=rfl
  have l6:=lSF2 s25_d_6 4 s25_x_5 (dH s25_P 26 28 [0x45454545454560701b302b401221]) c l5 n5
  exact lSr2 s25_B l6

def s26_T:=0x3cecf8e83cecf8e8
def s26_R:=[0,1,2,3,4]
def s26_E:=[(0,2,3),(1,1,3),(2,1,5),(3,4,12),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s26_B:bOK s26_T s26_R s26_E=true:=by decide +kernel
def s26_Z:=[(4042260480,4,[0,1,3],false),(255,4,[0,1,2],false),(1431655765,7,[1,2,3,4],false),(4278255360,6,[0,2,1,4],false),(2852170240,4,[1,2,4],false),(1426085120,4,[2,1,4],false),(1145324612,4,[2,4,3],false),(1431633920,4,[1,2,3],false),(1347440720,4,[1,3,4],false),(2863267840,4,[1,2,3],false),(3422604288,4,[0,2,4],false),(4294901760,6,[0,1,2,3],false),(2857740885,7,[1,0,2,4],false),(2863289685,7,[2,0,1,3],false),(4042264335,7,[0,2,1,3],false),(3425946675,7,[0,1,2,4],false)]
def s26_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,0,1)]),(1,[]),(2,[(2,0,3),(2,1,2),(1,4,5)]),(3,[(2,2,3),(2,4,0)]),(4,[(0,0,2)]),(0,[(1,2,0)]),(5,[]),(0,[(2,0,1)]),(2,[(0,0,3)]),(6,[(0,0,2)]),(7,[]),(4,[]),(8,[(0,0,2)]),(9,[]),(3,[(2,2,3)]),(10,[]),(0,[]),(2,[(0,1,2)]),(10,[(1,0,1)]),(11,[(2,1,3),(3,4,2)]),(3,[(2,1,3),(3,4,2)]),(2,[(0,0,1)]),(12,[(0,0,2)]),(2,[(0,0,1),(0,4,2)]),(2,[(0,0,1),(3,4,2)]),(13,[(0,2,0)]),(2,[(0,0,1),(0,4,3)]),(2,[(0,0,1),(3,4,3)]),(2,[(0,0,1),(0,0,3)]),(11,[]),(14,[(0,2,1)]),(2,[(0,0,1),(2,0,3)]),(2,[(0,0,1),(0,1,2)]),(3,[]),(15,[(0,1,2)]),(2,[(0,0,1),(2,1,2)]),(6,[]),(2,[(0,0,3),(3,4,1)]),(2,[(0,0,3),(2,1,2)]),(2,[(2,0,3),(0,1,2)]),(2,[(0,1,2),(2,0,4)]),(2,[(0,2,3),(2,0,4)]),(11,[(2,1,3)]),(2,[(0,2,3),(2,1,4)]),(3,[(2,1,3)]),(15,[]),(14,[]),(2,[(2,0,1)]),(13,[]),(12,[]),(2,[])]
def s26_t:Tb:=(s26_C.map (mC true s26_Z),[],[[]],[3,5,6,7,11,12,13,14,15,18,19,21,22,23,26,27,28,29],[0,1,2,4,8,9,10,16,17,20,24,25,30,31])
def s26_PM:=[8,32,64,128,2048,4096,8192,16384,32768,262144,524288,2097152,4194304,8388608,67108864,134217728,268435456,536870912]
def s26_QM:=[1,2,4,16,256,512,1024,65536,131072,1048576,16777216,33554432,1073741824,2147483648]
def s26_C16:=t16 s26_t.cuts
def s26_K16:=t16 (s26_t.kws.map mK)
def s26_P:=[[1,0,15,9,16,4,6,11,8,12,10,2,14,29,13,33],[21,17,3,5,58,59,61,62,51,52,53,54,55,57,56,60],[18,63,65,36,64,66,69,70,74,77,78,50,22,67,68,71],[72,73,75,76,79,80,82,48,25,28,30,32,34,39,81,83],[84,85,86,45,46,49,7,19,20,23,24,26,27,31,35,37],[38,40,41,42,43,44,47]]
def s26_d_4:=[[y7,y3,y0q,ya,y0],[y02,yi,y3,y11,y2],yX::yi::q2W,[yI,y02,y3,y11,y2],yX::yY::q2W,[y02,y3,y4n,y11,y2],[y4o,y02,y3,y11,y2],[yO,y02,y3,y11,y0],[yJ,yX,y3,y0,y05],y6p::y4p::qR,yX::y4q::q2W,yX::y2g::q2W]
def s26_x_4:=t16 s26_d_4
def s26_d_5:=[y0m::q0z,y0K::q0z,y1c::q0z,y1S::q0z,yi::y7::q14,yJ::yi::q14,yi::y3::y0q::q0f,[yO,yi,y3,y0q,y0,y1],y7::q14,y3::y0q::q0f,yX::y4::yi::q7,y02::q2w,yi::q1u,[y02,y4,yi,y7,y3,y2],y4::yi::y7::q13,yi::q0r,yX::y4::yi::q0f,[y4,y3,y0,y2,y6q,y1],y4r::qd,yI::q1u,[yI,y02,y4,y7,y3,y2],yY::q0r,yX::yY::y4::q0f,y02::y3::y11::qa,y7::y3::y4n::y11::qa,y4o::q1u,[yO,y7,y3,y11,y0],yO::y02::y4::y7::qR,[yJ,y3,ya,y0,y05],yJ::yX::qr,y4p::qg,yX::y3::q2W,y4q::q0r,y2g::q0r,q2x,y4::y2l::q1]
def s26_x_5:=t16 s26_d_5
def s26_d_6:=[yi::q0z,q0z,q2y,y0K::q06,y4::y1c::yi::q1,y1S::q06,y4::yi::y7::q1,y4::yi::y7::qk,yJ::q1n,y4::yi::qI,y4::yi::y3::q0f,yO::y4::yi::qv,y4::yi::qs,y2E::q1,[y4,y3,y0,y0Y,y1],yI::q07,y4::y3::y6r::qa,yY::qp,y02::qd,yO::y4::y7::qv,q1u,[y4,y7,y3,y0,yF,y2],y02::q07,y4::y7::q13,yO::y4::y7::qR,yJ::q01,yJ::qr,yJ::yO::qg,y4::y6s::q1,yX::qd,q0r,[y4,y3,ya,y0,y1j,y1],yX::qp,y4::y1T::q1,y03::qd,yG::qd]
def s26_x_6:=t16 s26_d_6
def s26_d_7:=[q06,y4::y3::q2n,yI::qd,yY::qd,q0G,q1o,q07,yJ::q2,yo::qd,q2v,qp,yO::q1N,yW::qd,q05,q2a]
def s26_x_7:=t16 s26_d_7
def s26_d_8:=[qd]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_L:Lw true s26_R s26_T 9:=by
  have z:∀ s∈s26_Z,SP true s26_R s26_T s:=zS 20 s26_B s4_B s4_L (zS 0 s26_B s23_B s23_L (zS 0 s26_B s14_B s14_L (zS 8 s26_B s6_B s6_L (zS 9 s26_B s3_B s3_L (zS 8 s26_B s2_B s2_L (zS 2 s26_B s3_B s3_L (zS 16 s26_B s2_B s2_L (zS 4 s26_B s3_B s3_L (zS 17 s26_B s3_B s3_L (zS 10 s26_B s4_B s4_L (zS 16 s26_B s6_B s6_L (zE 0 3 s26_B s24_B s24_L (zE 0 4 s26_B s24_B s24_L (zE 2 4 s26_B s25_B s25_L (zE 1 3 s26_B s25_B s25_L (zN))))))))))))))))
  have tp:TP true s26_R s26_T s26_t:=mTP2 z
  have c:=mDC2 s26_B tp 51 16383 18 14 16384 (oL [72061992352890881,4503874522055680,281492157628480,0x400100040010004]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) s26_PM s26_QM s26_C16 s26_K16
  have l4:=lSF2 s26_d_4 0 [] (dH s26_P 10 16 [0x10e2b0b0b75b8b80]) c (LN0 true s26_T 3)
  have n4:12=s26_d_4.length:=rfl
  have l5:=lSF2 s26_d_5 12 s26_x_4 (dH s26_P 166 102 [0x6f0b18b063b0115a5511bd513bd1767151e00159be0bebd330573bf1bf5b05b010b3050c00c070b80c10c11b3880e1bec0c3c20e0b9008c3818050c250e01105,0xb90b900b800ba0b8030bab0e1c4b0b1b1b724114b0e211b0211200576b600bfc1bbbc0e0ba006b8c5bbb60b80bc11f0c10f0d]) c l4 n4
  have n5:36=s26_d_5.length:=rfl
  have l6:=lSF2 s26_d_6 36 s26_x_5 (dH s26_P 981 117 [0x11b5b56c5c5bd55bebf11c0c511c5c1c3c2b97517b511c57557b3ba11b3b37115e271157c41571e27115d1b5bdf0eb7bb220b7bef0f02ddb5bff1011bc401c0f,0x1104b38ddb50a110aa04bc485c1ba8de85c6de990b2a09933055042dfc93993c721410424424b0b3c3b3b0f12ab311330b7b7031134276d1b506b7006602bb26,0x7c2c46f00b67caf0033110b460330110f01d23113c7422b72b702e0422b05b97b0f1365112201102112e076d1b50d3cb060a0535351135e211321137553b3211,0xb33741571e271153e21190e411041130e31140e01061e2011085580b2a0923309525900cc9e0119d4933922993e10e339390e5a023930ed206336110b4603403,0x141300d53e1d63131332244b055b0113a0e49110e040bc4040e040090e02b70e12500507b00600590110114002121400940e0b30080e2cd0e38558c6c8ccc80e,0x1d75d850e5ce0e08585110e190900df9b23a30e290e29020855890a33b20e3f140cd0e040900c9d40e0cf0e43e10e339390040edc73930025e102250252520e1,0x5ce9f1509595959524b1090cf29920014101b1100b30b3b00a00b130032003b100b71e00b10b1114130e01441041e13e10f02d93f020311403da04113b1e01b1,0x4b1f031b1b7b1141b02421e1b0b1b7b0b7b1b7b1e04b02b02b01142112b05b0523110e411033020200b055b000b7116130e311020bb2030e220020e1db0cab8b,0x8d5f0477f050e1d90e0700b60e3b6b87b80e763630e030f0130e230020300b41610e01314067760030611b40110f160db0e0300d2d60e0da002b05b051121130,0xe2110110e0202b055b000cb11f061b10e41b11a0b10f1700b10e2b100b1f180e0b055b0cb33f07001e0406004110e0f19040f1a0040e040040011]) c l5 n5
  have n6:36=s26_d_6.length:=rfl
  have l7:=lSF2 s26_d_7 36 s26_x_6 (dH s26_P 813 13 [0xb56b57bdbeb56b58b57b522b5b544b5b522b5b544b54e02e0bf02626c00c104a4ac30224e02e3c2b924ba2c4bb22bc4e2c62423e211936281716372c93232311,0x4224123232e0323221123142241221e2220f0816226b410120f091a12ab21021121697179644b512210246b416440c7101a1a10929c89119929f1b9114e012e0,0x42e14ca1142441241e241123637373632e1b5302636203022ab23a220d23e243c83232343c82232e0423232232232d32e14e12e10e070600676767670020e660,0xe020e020e82e1020e620e220e980dc0608008e50e48080e1a0e040e0cb0e8c22420e2200b20b20e3cc0e1b20b20e88d48808e50880b2e00d50d60e1b92ca2022,0xcd22d70ae1b2b28a4a4ab1b2ab2b2ab3ab3ab3ab3ab3ab3ba2422b1b12d8ceb1b1cf40e070e0600a0e040e0d90e883e2b33b30e523230e620e220e667670e0,0x70f0a06080067670e0b60b60e620da00c42420e0b40b40e3d80e060e9400b40b40ebb6e10b6f03b6b60b644b604400dbf040bb44d30cd44ce0b4e00e24406e22,0x62b4b4b664b46b4b4676767676767bc242ccd724cf24e1100710061002100f051060e0b610101010676761170e211041120e31140e0100401e10110ab3ab3001,0x71600a11b30e21410e112140041140e3114010a0010e01010e1104114010100110676767670e070dc06080e1b30e270e0c62420e020f060e1b40e4b20e140f07,0xe3b40e0b20ed]) c l6 n6
  have n7:15=s26_d_7.length:=rfl
  have l8:=lSF2 s26_d_8 15 s26_x_7 (dH s26_P 44 83 [0x8d08d08d08d08b48f0a8b28dcbdbebfc0c1b4b4f08c3c2b2b2b9bac4bbb4b4bcc6c9b2b2f09c7b2b2b4]) c l7 n7
  exact lSr2 s26_B l8

def s27_T:=0x9898989898989898
def s27_R:=[0,1,2]
def s27_E:=[(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s27_B:bOK s27_T s27_R s27_E=true:=by decide +kernel
def s27_Z:List SD:=[]
def s27_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s27_t:Tb:=(s27_C.map (mC true s27_Z),[],[[]],[3,4,7],[0,1,2,5,6])
def s27_PM:=[8,16,128]
def s27_QM:=[1,2,4,32,64]
def s27_C16:=t16 s27_t.cuts
def s27_K16:=t16 (s27_t.kws.map mK)
def s27_P:=[[0,1,2,3]]
def s27_d_1:=[[y2D,y4],[y2E,y3]]
def s27_x_1:=t16 s27_d_1
def s27_d_2:=[[y4,y3,y04],y0r::q36,[y4,y3,y0s],yY::q36]
def s27_x_2:=t16 s27_d_2
def s27_d_3:=[qg]
set_option maxHeartbeats 0 in
theorem s27_L:Lw true s27_R s27_T 4:=by
  have z:∀ s∈s27_Z,SP true s27_R s27_T s:=zN
  have tp:TP true s27_R s27_T s27_t:=mTP2 z
  have c:=mDC2 s27_B tp 0 31 3 5 32 1057 32767 s27_PM s27_QM s27_C16 s27_K16
  have l1:=lSF2 s27_d_1 0 [] (dH s27_P 0 0 []) c (LN0 true s27_T 0)
  have n1:2=s27_d_1.length:=rfl
  have l2:=lSF2 s27_d_2 2 s27_x_1 (dH s27_P 2 2 [1]) c l1 n1
  have n2:4=s27_d_2.length:=rfl
  have l3:=lSF2 s27_d_3 4 s27_x_2 (dH s27_P 4 4 [291]) c l2 n2
  exact lSr2 s27_B l3

def s28_T:=0x3cd83cd83cd83cd8
def s28_R:=[0,1,2,3]
def s28_E:=[(0,2,3),(1,1,3),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s28_B:bOK s28_T s28_R s28_E=true:=by decide +kernel
def s28_Z:=[(43690,4,[1,2,3],false),(52428,4,[0,2,3],false),(255,3,[1,2,0],false),(21845,4,[2,1,3],false),(61680,4,[1,3,0],true),(52275,4,[1,0,2],false)]
def s28_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(2,0,2)]),(0,[(0,1,2)]),(2,[]),(0,[(2,1,2)]),(3,[]),(3,[(0,1,2)]),(3,[(2,1,2)]),(1,[(1,0,2)]),(4,[(1,2,1)]),(4,[(2,2,1)]),(5,[]),(4,[]),(1,[])]
def s28_t:Tb:=(s28_C.map (mC true s28_Z),[],[[]],[3,4,6,7,10,11,12,13],[0,1,2,5,8,9,14,15])
def s28_PM:=[8,16,64,128,1024,2048,4096,8192]
def s28_QM:=[1,2,4,32,256,512,16384,32768]
def s28_C16:=t16 s28_t.cuts
def s28_K16:=t16 (s28_t.kws.map mK)
def s28_P:=[[3,0,5,1,9,4,2,6,7,12,14,15,11,8,16,17],[18,19,20,13,10,21,22,23,28,30,31,24,25,26,27,29],[32,33]]
def s28_d_3:=[y2m::qk,y6t::qk]
def s28_x_3:=t16 s28_d_3
def s28_d_4:=[yi::q04,yB::q04,[y3,ya,y0,yQ],yO::q04,[yO,y3,y0,yQ],yN::yi::qk,yN::ye::qR,yN::yB::qk,yN::yB::qR,yN::yO::qk,yi::q14,y0k::yi::qk,[y4,y3,y0,y2,y2M],yK::q2,yO::q2U,y4::y3::y1A::qa,yB::qr,yB::yO::qg,yX::q2,y4::y1B::qk]
def s28_x_4:=t16 s28_d_4
def s28_d_5:=[q04,yN::qk,q1n,q1L,yB::q2,q01,yO::q2]
def s28_x_5:=t16 s28_d_5
def s28_d_6:=[q2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_L:Lw true s28_R s28_T 7:=by
  have z:∀ s∈s28_Z,SP true s28_R s28_T s:=zS 1 s28_B s2_B s2_L (zS 2 s28_B s4_B s4_L (zS 0 s28_B s8_B s8_L (zS 0 s28_B s2_B s2_L (zS 4 s28_B s27_B s27_L (zE 1 3 s28_B s1_B s1_L (zN))))))
  have tp:TP true s28_R s28_T s28_t:=mTP2 z
  have c:=mDC2 s28_B tp 14 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) s28_PM s28_QM s28_C16 s28_K16
  have l3:=lSF2 s28_d_3 0 [] (dH s28_P 0 0 []) c (LN0 true s28_T 2)
  have n3:2=s28_d_3.length:=rfl
  have l4:=lSF2 s28_d_4 2 s28_x_3 (dH s28_P 41 45 [0x1a3660506e00065e3b027073770301138e00352112583]) c l3 n3
  have n4:20=s28_d_4.length:=rfl
  have l5:=lSF2 s28_d_5 20 s28_x_4 (dH s28_P 164 83 [0xab24b20b2b001e30b34b4b501e2212332e41e0b63b930b73babb30b9bc021c012c121ab644330c2b10344301012021770070b70b1040c33e00030bd211200b14,0x4c4338b08babb0330bebf010120216e00b30603c530be090040e02112b133c600445b4b5bc5bdbf0440]) c l4 n4
  have n5:7=s28_d_5.length:=rfl
  have l6:=lSF2 s28_d_6 7 s28_x_5 (dH s28_P 26 35 [0x2121212121a2b01b399b8b4b8b5b8b69b79]) c l5 n5
  exact lSr2 s28_B l6

def s29_T:=0x3cc83cc83cc83cc8
def s29_R:=[0,1,2,3]
def s29_E:=[(0,2,3),(1,1,3),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s29_B:bOK s29_T s29_R s29_E=true:=by decide +kernel
def s29_Z:=[(43690,4,[1,2,3],false),(21845,5,[1,2,3],false),(61455,4,[0,2,1],false),(52428,4,[0,2,3],false)]
def s29_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)]),(1,[]),(2,[(2,0,1)]),(1,[(0,1,2),(1,1,2),(0,0,4)]),(3,[(2,0,1)]),(3,[(2,0,2)]),(3,[(1,0,1)]),(1,[(2,1,2)]),(2,[(1,0,1)]),(1,[(0,1,2)]),(3,[(1,0,2)]),(1,[(3,1,2)]),(2,[]),(1,[(0,1,2),(1,1,2)]),(1,[(1,1,2),(0,0,3)]),(0,[]),(3,[]),(1,[(0,0,1)]),(1,[(2,0,1)]),(1,[(0,0,2)]),(1,[(2,0,2)]),(1,[(1,1,2)])]
def s29_t:Tb:=(s29_C.map (mC true s29_Z),[],[[]],[3,6,7,10,11,12,13],[0,1,2,4,5,8,9,14,15])
def s29_PM:=[8,64,128,1024,2048,4096,8192]
def s29_QM:=[1,2,4,16,32,256,512,16384,32768]
def s29_C16:=t16 s29_t.cuts
def s29_K16:=t16 (s29_t.kws.map mK)
def s29_P:=[[0,3,6,14,17,18,1,2,4,9,10,25,11,13,27,8],[12,68,26,28,29,30,34,23,24,37,39,44,48,50,52,55],[56,63,71,73,15,7,31,33,40,42,45,47,49,53,57,59],[60,61,62,64,66,70,76,32,35,36,38,41,43,46,51,58],[65,67,72,74,75,77,19,20,21,22,54,69,80,81,82,5],[16,78,79,83,84,85,86]]
def s29_d_2:=[[y3,ya,y4s],[y1i,ye,ya],[y1U,y3,y3q],[yi,y1C,ya],[y1V,y3,y2B],[y3,ya,y4t],[y4u,ya,yg]]
def s29_x_2:=t16 s29_d_2
def s29_d_3:=[[y3,y0,y6u,y2d],[y3,y0,y2,y6v],[y3r,y3,y0,y2d],y3r::qk,y3r::qR,[y3,y6w,y2,y3s],y3t::qk,[y3t,y3,y2,y3s],[y3t,y3,y2],[y3,y0,y6x,y2],[y1a,y3,ya,yg],y6y::qk,y6z::qk,yI::y1i::qa,[y3,y0,y2,y4s],y6A::qk,y1i::ye::qa,y1i::q11,[yW,y1i,y3,y2],y6B::qk,[ye,y3,ya,y04],y1U::ye::qR,[y3,y3q,y04,y2],[y3,y1A,y04,y2],[yB,y3,ya,y04],yB::y1U::qR,[y3,ya,y04,yg],y6C::q11,y1U::q11,[y1U,y3,y0,yg],y6D::qk,y2m::qk,yi::y1C::qa,[yi,y3,ya,yQ],[y1V,yi,y3,y2],[y3,y0,y2B,yQ],[y3,y0,y0Y,yQ],y6E::qk,[yI,y3,ya,yQ],[yI,y1V,y3,y2],yB::y1C::qa,[y3,y0,y4t,y2],y1C::q13,yO::y1C::qR,[y3,ya,yQ,yg],y6F::q13,y1V::q13,[y1V,y3,y2,yg],y6G::qk,y4v::q0B,[y3,ya,y05,yg],[y3,ya,yg,y4w],[y4,y1W,y3,ya],[y4u,y0,y2,yg]]
def s29_x_3:=t16 s29_d_3
def s29_d_4:=[[y3,y0,y2d,y2],[y3,y0,y2,y3s],y1a::y3::ya::qa,[y1a,y3,y0,y2,yg],yO::y1a::qk,yW::y1a::qk,yi::q0C,yI::q0C,y1i::qk,ye::q0C,yB::q0C,[y3,ya,y0,y04,y2],[y3,ya,y04,y2],[y3,y0,y04,y2,yg],yO::q0C,yW::q0C,[yW,y3,y04,y2],y1U::qk,yi::q04,yI::q04,ye::q04,yB::q04,y1C::qk,[y3,ya,y0,y2,yQ],[y3,ya,y0,yQ],[y3,y0,y2,yQ,yg],yO::q04,[yO,y3,y0,yQ],yW::q04,y1V::qk,yi::q14,yI::y4::yi::qa,y4::y0m::qk,[y4,y3,y0,y2,y2M],y0K::q2,y4::yi::q11,yW::q0y,y6H::yI::qk,[y4,y3,y0,y2,y2B],y4v::q2,[y4,y3,y0,y0Y,y2],yI::y4::q11,yI::yW::q1j,ye::y3::y2n::qa,yB::y4::ye::qa,[y4,y3,y0,y0d,y2],yK::q2,y4::ye::q13,yO::q2U,y6I::yB::qk,[y4,y3,y0,y3q,y2],y4::y3::y1A::qa,yB::qr,yB::yO::qg,[y3,ya,y0,y05,y2],yX::q2,[y4,y3,ya,y0,yg],[y4,y3,ya,y2,yg],[y4,y3,ya,yg],[y3,y0,y2,yg,y4w],y4::y1W::qk,y4::y1B::qk,y4::y1T::qk]
def s29_x_4:=t16 s29_d_4
def s29_d_5:=[y1a::qk,q0C,q04,q1n,yI::q2,q1L,yB::q2,q01,[y4,y3,y0,y2,yg],yO::q2,yW::q2]
def s29_x_5:=t16 s29_d_5
def s29_d_6:=[q2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_L:Lw true s29_R s29_T 7:=by
  have z:∀ s∈s29_Z,SP true s29_R s29_T s:=zS 1 s29_B s2_B s2_L (zS 0 s29_B s16_B s16_L (zE 2 3 s29_B s5_B s5_L (zS 2 s29_B s4_B s4_L (zN))))
  have tp:TP true s29_R s29_T s29_t:=mTP2 z
  have c:=mDC2 s29_B tp 24 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) s29_PM s29_QM s29_C16 s29_K16
  have l2:=lSF2 s29_d_2 0 [] (dH s29_P 2 3 [227]) c (LN0 true s29_T 1)
  have n2:7=s29_d_2.length:=rfl
  have l3:=lSF2 s29_d_3 7 s29_x_2 (dH s29_P 51 70 [0x676700670bd10b0bdb00b01b70b700700b30b3b8110b80b9b9b30060e0ba80f14ba76]) c l2 n2
  have n3:54=s29_d_3.length:=rfl
  have l4:=lSF2 s29_d_4 54 s29_x_3 (dH s29_P 301 68 [0x221100bdb0b7b3b8caca11b9b0bacbdc00cc0e0bbb00bbdd06de07210be0011dfbfb4becdb4f00ce0f01cdc0cff02d0bf0c1d19c2a0f000c0c1f030a70e0c30c,0x27d2010b1601a877a71a0ce7e18bff0f91e0c300cfd1c3d2880c4c5d3f04d4d5d60d7c6ca10d800f05d611c5b5b5d8d9f06b2b6a0d3d7d90a6f100e2dab6c760,0x101a8a066961f066e0860b17d6f0700b21e0daf04c6dac78810010132010d323271be2d410210c801d50c8d7272100132010c023261d8caf0210201d00c8c126,0x210f08010c2c908b6c908c9bbf08c90f090c90dbc888f0af097c76d2101f15db1010]) c l3 n3
  have n4:63=s29_d_4.length:=rfl
  have l5:=lSF2 s29_d_5 63 s29_x_4 (dH s29_P 318 128 [0x1e004bd04404b004452525252b7b3b8b9bab4cbb44dc004b4ccb4bbb41e0dddebedfbfcd4044f000ceb5f01b5c0b5cfb54f02004b5d0c1d1c2f03c340404d21e,0x10f0f41f0b1055baf0bcef0bc4522c5d33f0425c42d4d5f0c110d6041c45223d7c6d855cbf0cf01f0cc4225f05d910f0641f0d1055ccf0dc0f0db65c5f103da2,0xe05b62c7f07f0e110c8041b653f08c6f092255bbf0ecff0eb6225dbf0ab1b710f1641b1100dddeb100d0c1b10c52f172d4f05c7db393b2f11f12f1333bcb3beb,0xcd1bc10f1841bc10f192c62f11f12f1333b239313040911322f1a3b13bc9b8df96c2f0396f07f0a338813040b211322f1b3bc3b1b2b97bfcdb27c3b2d5d93388]) c l4 n4
  have n5:11=s29_d_5.length:=rfl
  have l6:=lSF2 s29_d_6 11 s29_x_5 (dH s29_P 23 37 [0x1e2bd11b01e2b71e0b35b85b95ba5cbdcccbb]) c l5 n5
  exact lSr2 s29_B l6

def s30_T:=0x6eea6eea6eea6eea
def s30_R:=[0,1,2,3]
def s30_E:=[(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s30_B:bOK s30_T s30_R s30_E=true:=by decide +kernel
def s30_Z:=[(61680,4,[0,1,3],false),(42405,4,[0,1,3],false),(52428,5,[0,2,3],false),(65280,4,[0,1,2],false),(43605,4,[0,1,2],false)]
def s30_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(2,0,2),(3,3,1)]),(0,[(0,0,2)]),(1,[]),(2,[(3,0,1),(3,3,2)]),(3,[]),(2,[(3,0,2),(3,3,1)]),(0,[(2,0,2)]),(2,[(0,0,1)]),(0,[]),(3,[(0,0,2)]),(2,[(3,0,1)]),(2,[(0,0,2)]),(4,[]),(2,[(3,0,2)]),(2,[(0,1,2)]),(2,[])]
def s30_t:Tb:=(s30_C.map (mC true s30_Z),[],[[]],[1,3,5,6,7,9,10,11,13,14],[0,2,4,8,12,15])
def s30_PM:=[2,8,32,64,128,512,1024,2048,8192,16384]
def s30_QM:=[1,4,16,256,4096,32768]
def s30_C16:=t16 s30_t.cuts
def s30_K16:=t16 (s30_t.kws.map mK)
def s30_P:=[[4,1,2,3,7,8,15,12,16,11,5,10,13,14,20,17],[18,19,24,0,6,9,21,22,23,25,26]]
def s30_d_3:=[y4::y6J::qa]
def s30_x_3:=t16 s30_d_3
def s30_d_4:=[y0Z::q2,y2F::q2,y4::y2N::qk,y4::y2N::qR,y0r::y4::q11,yx::q2,y2O::q2,y2O::q1j,yq::qr,[y4,y3,y0,y05,y2],y0l::q2]
def s30_x_4:=t16 s30_d_4
def s30_d_5:=[ym::q2,y0r::q2,y6::q2,yq::q2,q01]
def s30_x_5:=t16 s30_d_5
def s30_d_6:=[q2]
set_option maxHeartbeats 0 in
theorem s30_L:Lw true s30_R s30_T 7:=by
  have z:∀ s∈s30_Z,SP true s30_R s30_T s:=zS 4 s30_B s3_B s3_L (zE 0 2 s30_B s2_B s2_L (zS 2 s30_B s18_B s18_L (zS 8 s30_B s3_B s3_L (zE 0 3 s30_B s2_B s2_L (zN)))))
  have tp:TP true s30_R s30_T s30_t:=mTP2 z
  have c:=mDC2 s30_B tp 16 63 10 6 64 0x41041041041041 0xfffffffffffffff s30_PM s30_QM s30_C16 s30_K16
  have l3:=lSF2 s30_d_3 0 [] (dH s30_P 1 2 [184]) c (LN0 true s30_T 2)
  have n3:1=s30_d_3.length:=rfl
  have l4:=lSF2 s30_d_4 1 s30_x_3 (dH s30_P 17 20 [0x123e01001ae1113801b9]) c l3 n3
  have n4:11=s30_d_4.length:=rfl
  have l5:=lSF2 s30_d_5 11 s30_x_4 (dH s30_P 111 14 [0x11433422800b451124e15ba11232b024220022b5b62121b05b0b0b35009339811bb70e179e001100733b1271517bcbd7070e0b1e00b708bebf25b30b7b23b23b,0x25b20e01e00e01]) c l4 n4
  have n5:5=s30_d_5.length:=rfl
  have l6:=lSF2 s30_d_6 5 s30_x_5 (dH s30_P 28 32 [0x6446855b4b500b6664564660064b3005]) c l5 n5
  exact lSr2 s30_B l6

def s31_T:=0x3cd8fcc83cd8fcc8
def s31_R:=[0,1,2,3,4]
def s31_E:=[(0,2,3),(1,1,3),(2,2,6),(3,2,10),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s31_B:bOK s31_T s31_R s31_E=true:=by decide +kernel
def s31_Z:=[(2852170240,4,[1,2,4],false),(4294901760,7,[0,1,2,3],false),(2694881440,4,[1,3,4],false),(16711935,4,[1,2,4,0],false),(2857740885,7,[2,0,1,4],false),(21845,4,[1,2,3],false),(4042260480,4,[1,3,0],true),(1431655765,7,[2,1,3,4],false),(4278190335,7,[0,1,2,3],false),(3435921408,4,[0,2,3],false),(3435934515,7,[0,1,2,3],false),(1347440720,5,[1,3,4],false),(2576980377,7,[0,2,3,4],false)]
def s31_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(1,0,3),(0,1,2),(3,5,4)]),(2,[]),(3,[]),(4,[(3,2,1),(0,0,3)]),(5,[]),(6,[(1,2,1)]),(7,[(0,1,2),(0,0,3)]),(7,[(0,1,0),(2,4,2)]),(1,[(0,1,2),(1,0,4)]),(8,[(0,1,2),(3,4,3)]),(7,[(0,1,2),(3,4,0),(0,0,3)]),(0,[(0,1,2)]),(7,[(1,1,2),(0,0,4),(0,0,3)]),(9,[]),(0,[(2,1,2)]),(9,[(1,0,2)]),(7,[(3,1,0)]),(7,[(3,1,2)]),(1,[(1,0,3),(0,1,3)]),(7,[(0,1,2)]),(10,[(1,0,3)]),(1,[(1,0,3),(0,1,4)]),(4,[(3,0,1)]),(1,[(1,0,3),(0,2,3)]),(11,[]),(1,[(1,0,3),(2,2,3)]),(9,[(1,0,1)]),(7,[(0,1,0),(0,4,2)]),(11,[(2,0,1)]),(7,[(0,1,2),(3,4,0)]),(11,[(0,0,1)]),(7,[(0,1,0),(1,4,2)]),(8,[(0,1,2)]),(7,[(0,1,0),(3,4,2)]),(11,[(3,0,1)]),(1,[(0,1,3),(1,0,4)]),(1,[(0,1,3),(3,4,2)]),(7,[(1,1,2),(0,0,4)]),(11,[(1,0,1)]),(1,[(2,1,3),(3,4,2)]),(6,[]),(1,[(0,2,3),(1,0,4)]),(1,[(0,2,3),(2,1,4)]),(1,[(1,0,3)]),(12,[]),(1,[(0,1,2)]),(1,[(0,1,3)]),(8,[]),(1,[(2,1,3)]),(4,[]),(10,[]),(1,[(0,2,3)]),(1,[(2,2,3)]),(7,[]),(1,[])]
def s31_t:Tb:=(s31_C.map (mC true s31_Z),[],[[]],[3,6,7,10,11,12,13,14,15,19,20,22,23,26,27,28,29],[0,1,2,4,5,8,9,16,17,18,21,24,25,30,31])
def s31_PM:=[8,64,128,1024,2048,4096,8192,16384,32768,524288,1048576,4194304,8388608,67108864,134217728,268435456,536870912]
def s31_QM:=[1,2,4,16,32,256,512,65536,131072,262144,2097152,16777216,33554432,1073741824,2147483648]
def s31_C16:=t16 s31_t.cuts
def s31_K16:=t16 (s31_t.kws.map mK)
def s31_P:=[[0,2,3,14,5,25,1,12,9,31,6,29,8,17,16,44],[7,19,24,59,62,57,58,61,63,4,60,68,35,41,56,20],[64,65,30,18,26,70,73,74,39,79,83,50,55,10,21,22],[66,69,33,71,75,76,77,80,81,82,43,85,45,46,47,52],[54,11,27,67,72,36,78,84,48,49,86,51,88,53,13,15],[23,28,32,34,37,38,40,42,87,89,90,91,92,93]]
def s31_d_4:=[y2m::y6K::qk,[yK,y3,yu,y2,yQ],[y3,ya,y0,y2P,yQ],y4x::q14,y4y::y0K::qv,y6L::q1N,[yK,y3,y2n,yu,y2],[y3,y0,y2P,y05,y2]]
def s31_x_4:=t16 s31_d_4
def s31_d_5:=[y2m::yi::q1,y2m::q1,yK::qW,ye::q2t,y1O::qW,y10::q2t,yX::qW,[y3,ya,y0,y1j,yQ,y1],[yX,y3,ya,y0,yQ,y1],y0m::q0z,y0K::q0z,y4y::yi::q1,yK::q2w,[y4,y0m,y3,y0,y2M,y1],[y4,yi,y3,y1A,y2,y1],y4z::y0K::q1N,y4::yi::y4x::qk,yB::y0K::q1N,yK::y3::y2n::q7,ye::y3::y2n::yu::qa,[yK,y4,ye,y3,yu,y2],[yK,y4,y3,yu,y2],[y4,ye,y3,y6M,y0,y1],[y4,y3,y4A,yu,y2],y4::y3::y6N::y1A::qa,y4::y6O::y1O::qk,[y3,y0,y05,y1j,y2,y1],[yX,y3,y0,y05,y2,y1],[y4,y3,ya,y0,y2P,y2],[yX,y4,y3,y0,y2P,y2]]
def s31_x_5:=t16 s31_d_5
def s31_d_6:=[yi::qW,yY::qW,ye::qW,y10::qW,y1C::qW,y6P::qW,[y3,ya,y0,y2,yQ,y1],[y3,ya,y0,yQ,y1],[yO,y3,y0,yQ,y1],q2t,yi::q0z,q2y,y4::y0m::q1,[y4,yi,y3,y0,y2,y2M,y1],y4z::q06,y0K::q06,y0K::qd,y4::yi::ye::q1,yB::q06,y4::y3::y3u::q7,ye::y3::y2n::q7,yK::q0G,yK::qd,q2z,yO::q0c,y4::ye::y3::yu::qa,y4::y3::y4A::q7,[y4,y3,yu,y0,y2,y2A],y4::y3::y1A::q7,yB::qp,yB::qP,y4::y1O::q1,y10::qP,q37,[y4,y3,ya,y0,y1j,y2,y1],yX::q2v,yX::qd,y4::y1B::q1]
def s31_x_6:=t16 s31_d_6
def s31_d_7:=[qW,q06,yY::qd,q0G,[y4,y3,y0,y2,y2A,y1],yB::qd,y10::qd,q2v,yO::qd,qP]
def s31_x_7:=t16 s31_d_7
def s31_d_8:=[qd]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_L:Lw true s31_R s31_T 9:=by
  have z:∀ s∈s31_Z,SP true s31_R s31_T s:=zS 9 s31_B s3_B s3_L (zS 16 s31_B s28_B s28_L (zS 5 s31_B s3_B s3_L (zS 0 s31_B s0_B s0_L (zE 0 3 s31_B s24_B s24_L (zS 0 s31_B s23_B s23_L (zS 20 s31_B s27_B s27_L (zS 0 s31_B s24_B s24_L (zE 3 4 s31_B s29_B s29_L (zS 18 s31_B s4_B s4_L (zE 1 4 s31_B s29_B s29_L (zS 4 s31_B s18_B s18_L (zE 0 1 s31_B s30_B s30_L (zN)))))))))))))
  have tp:TP true s31_R s31_T s31_t:=mTP2 z
  have c:=mDC2 s31_B tp 56 32767 17 15 32768 (oL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) s31_PM s31_QM s31_C16 s31_K16
  have l4:=lSF2 s31_d_4 0 [] (dH s31_P 0 0 []) c (LN0 true s31_T 3)
  have n4:8=s31_d_4.length:=rfl
  have l5:=lSF2 s31_d_5 8 s31_x_4 (dH s31_P 78 114 [0xe06c31e0602ba1babe0462a4b51642abbb10b18b8bfb100bf0bc0e0bcd2b84d202b9be1b91b9f06a6baf067f137737a66f146321abdbd4bb6]) c l4 n4
  have n5:30=s31_d_5.length:=rfl
  have l6:=lSF2 s31_d_6 30 s31_x_5 (dH s31_P 819 42 [0x11b312002110e0c31ba46641e0b31e3b11e0b31200210014664b31e6b2100211bb2020c826640e0220b8b60e1211bf2020c4226b6624d320e020bcb30020e01e,0x10e1b304664110e2b3d4d410101100d40e01e10e1b304b36b66b34d31100b30e0b3b31001e0002b3b922002001020f1526640e3100110020202bdc521e2001b7,0xaab70e01512a2b710e11e5010e410e71e10e1c9aac90e31e30e14aa41e1b877bc1e2b614a4a1ecbe1e0b114f071c600d58e11e0f071f081e0b1c6f160b0c0d62,0x202042402e0b02c72e0664990f171b1d6021b129ca8d70b10d81b108f09d5f182d8220e0244100120032e16862442e0cb2c1e02d20b51b12001021c001021ca8,0xd70b00cb32020424022010132200c72e0664299300204211cc202b32f0a0e020020d9f0a120ccc72e0da400401102e00024664bbc7c09229f19db9902120220e,0x121e0221e023232200990f0b30020e090e0119941d914b541b8b5774aa4991e0da9db3e0773e0990e2f1a40e213123e00e4466400cd3ce337741be137e037334,0xa4acd7ce17171770e521b01cab00e3dc446f1b68400b0b00e020cd10e1b0003300b0b0be1147b547ac2a744711b07e33733b074040bfc110012e0002dd446368,0x43e122c13431e03447743ac2a344311c13b5bcbe3737332decf220e0204102a2f1c0e21e000100decdbd2e0b010310b7f0ccfb0c52e0400422011010014df686,0xf0044b9b0e022dfdfb0b00e5211c70e14664990099]) c l5 n5
  have n6:38=s31_d_6.length:=rfl
  have l7:=lSF2 s31_d_7 38 s31_x_6 (dH s31_P 562 20 [0xc311babb00b8bf00bcb4b6b6d3b9bd00c511001b4c61b6b410b2b2b40b60b40b60b1410d5f01b145b210b11b11e2b11c3b151b11b11e13e0f08c0d60ca0d8f09,0xf0248e1f024131e033cb3cc338835151551851f0288d7341010341e03353e00303d9343838343131e2b21bab2b213131331e0313e551513513313e12400daf01,0xb54c4b200b50b50b50b50e0bb0c40b50b50e12c09121dbf0b233243828f034cb393030e023e22ce00dc2f03dd33f0392020ef903e1030e3303e10e2de0e213cf,0x3e10e540e080e9c40e010e0f0c0e48b40e14f0d0ef00cc3b030e2303e10f000e1f0ef0f33f0eb00e124030d000334b20e02331213f1d23c424338b428334f103,0x30c80c80e0b80c8030303e1230e0303e120023f113e1202050502400f1ed0545b20010010e11b9bd050150b702c0f1f3f20f212351152ce00f002f04b7b7f04,0xe01e024b7828f044010e011551b7512020e930e0f220050e380e040e9c50e551150dc0e1f12c9c9f120e2105515510e141414141e241c64514c2c245115ddcf,0xf0ff115b454c24c25151]) c l6 n6
  have n7:10=s31_d_7.length:=rfl
  have l8:=lSF2 s31_d_8 10 s31_x_7 (dH s31_P 44 86 [0xb2f05b2f01b25b25b2f05c3b2d0d0b2b4b2f05ba55bbb8bfbcb9d1b4b4f10bd5c55d1c65b4d15d1b4b4f0d]) c l7 n7
  exact lSr2 s31_B l8

def s32_T:=0xeacaeacaeacaeaca
def s32_R:=[0,1,2,3]
def s32_E:=[(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s32_B:bOK s32_T s32_R s32_E=true:=by decide +kernel
def s32_Z:List SD:=[]
def s32_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s32_t:Tb:=(s32_C.map (mC true s32_Z),[],[[]],[1,3,6,7,9,11,13,14,15],[0,2,4,5,8,10,12])
def s32_PM:=[2,8,64,128,512,2048,8192,16384,32768]
def s32_QM:=[1,4,16,32,256,1024,4096]
def s32_C16:=t16 s32_t.cuts
def s32_K16:=t16 (s32_t.kws.map mK)
def s32_P:List (List Nat):=[]
def s32_d_3:=[q2]
set_option maxHeartbeats 0 in
theorem s32_L:Lw true s32_R s32_T 4:=by
  have z:∀ s∈s32_Z,SP true s32_R s32_T s:=zN
  have tp:TP true s32_R s32_T s32_t:=mTP2 z
  have c:=mDC2 s32_B tp 0 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) s32_PM s32_QM s32_C16 s32_K16
  have l3:=lSF2 s32_d_3 0 [] (dH s32_P 0 0 []) c (LN0 true s32_T 2)
  exact lSr2 s32_B l3

def s33_T:=0xeacaeac8eacaeac8
def s33_R:=[0,1,2,3,4]
def s33_E:=[(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s33_B:bOK s33_T s33_R s33_E=true:=by decide +kernel
def s33_Z:=[(16711935,4,[1,0,4,2],false),(65535,4,[0,1,2,3],false),(4294901760,4,[0,1,2,3],false)]
def s33_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s33_t:Tb:=(s33_C.map (mC true s33_Z),[],[[]],[3,6,7,9,11,13,14,15,17,19,22,23,25,27,29,30,31],[0,1,2,4,5,8,10,12,16,18,20,21,24,26,28])
def s33_PM:=[8,64,128,512,2048,8192,16384,32768,131072,524288,4194304,8388608,33554432,134217728,536870912,1073741824,2147483648]
def s33_QM:=[1,2,4,16,32,256,1024,4096,65536,262144,1048576,2097152,16777216,67108864,268435456]
def s33_C16:=t16 s33_t.cuts
def s33_K16:=t16 (s33_t.kws.map mK)
def s33_P:=[[0,1,2,3,4]]
def s33_d_4:=[yN::q1N,[y4,y3,y0,y2A,y1]]
def s33_x_4:=t16 s33_d_4
def s33_d_5:=[qd]
set_option maxHeartbeats 0 in
theorem s33_L:Lw true s33_R s33_T 6:=by
  have z:∀ s∈s33_Z,SP true s33_R s33_T s:=zS 0 s33_B s0_B s0_L (zS 0 s33_B s22_B s22_L (zS 16 s33_B s32_B s32_L (zN)))
  have tp:TP true s33_R s33_T s33_t:=mTP2 z
  have c:=mDC2 s33_B tp 3 32767 17 15 32768 (oL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) s33_PM s33_QM s33_C16 s33_K16
  have l4:=lSF2 s33_d_4 0 [] (dH s33_P 0 0 []) c (LN0 true s33_T 3)
  have n4:2=s33_d_4.length:=rfl
  have l5:=lSF2 s33_d_5 2 s33_x_4 (dH s33_P 12 12 [3376920207616]) c l4 n4
  exact lSr2 s33_B l5

def s34_T:=0x8b808b808b808b8
def s34_R:=[0,1,2,3]
def s34_E:=[(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s34_B:bOK s34_T s34_R s34_E=true:=by decide +kernel
def s34_Z:=[(43605,5,[0,1,2],false)]
def s34_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s34_t:Tb:=(s34_C.map (mC true s34_Z),[],[[]],[3,4,5,7,11],[0,1,2,6,8,9,10,12,13,14,15])
def s34_PM:=[8,16,32,128,2048]
def s34_QM:=[1,2,4,64,256,512,1024,4096,8192,16384,32768]
def s34_C16:=t16 s34_t.cuts
def s34_K16:=t16 (s34_t.kws.map mK)
def s34_P:=[[0]]
def s34_d_4:=[q2]
set_option maxHeartbeats 0 in
theorem s34_L:Lw true s34_R s34_T 5:=by
  have z:∀ s∈s34_Z,SP true s34_R s34_T s:=zE 0 3 s34_B s12_B s12_L (zN)
  have tp:TP true s34_R s34_T s34_t:=mTP2 z
  have c:=mDC2 s34_B tp 1 2047 5 11 2048 17600780175361 0x7fffffffffffff s34_PM s34_QM s34_C16 s34_K16
  have l4:=lSF2 s34_d_4 0 [] (dH s34_P 2 3 [225]) c (LN0 true s34_T 3)
  exact lSr2 s34_B l4

def s35_T:=0x2ce02ce02ce02ce0
def s35_R:=[0,1,2,3]
def s35_E:=[(0,4,5),(1,4,6),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s35_B:bOK s35_T s35_R s35_E=true:=by decide +kernel
def s35_Z:=[(43690,4,[2,1,3],false),(21845,4,[1,2,3],false),(65280,4,[0,1,2],false),(52275,4,[0,1,2],false),(61680,3,[0,1,3],false)]
def s35_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,1,2)]),(1,[(0,0,1),(0,0,2)]),(1,[]),(1,[(0,0,1)]),(2,[]),(3,[]),(1,[(0,0,2)]),(0,[]),(4,[])]
def s35_t:Tb:=(s35_C.map (mC true s35_Z),[],[[]],[5,6,7,10,11,13],[0,1,2,3,4,8,9,12,14,15])
def s35_PM:=[32,64,128,1024,2048,8192]
def s35_QM:=[1,2,4,8,16,256,512,4096,16384,32768]
def s35_C16:=t16 s35_t.cuts
def s35_K16:=t16 (s35_t.kws.map mK)
def s35_P:=[[0,4,2,9,10,6,7,8,1,3,5,11]]
def s35_d_3:=[[y4,yi,ye,y0],[yY,y4,ye,y0]]
def s35_x_3:=t16 s35_d_3
def s35_d_4:=[q1n,yY::q2,q2U]
def s35_x_4:=t16 s35_d_4
def s35_d_5:=[q2]
set_option maxHeartbeats 0 in
theorem s35_L:Lw true s35_R s35_T 6:=by
  have z:∀ s∈s35_Z,SP true s35_R s35_T s:=zS 1 s35_B s2_B s2_L (zS 0 s35_B s11_B s11_L (zS 8 s35_B s5_B s5_L (zE 1 3 s35_B s5_B s5_L (zS 4 s35_B s7_B s7_L (zN)))))
  have tp:TP true s35_R s35_T s35_t:=mTP2 z
  have c:=mDC2 s35_B tp 9 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s35_PM s35_QM s35_C16 s35_K16
  have l3:=lSF2 s35_d_3 0 [] (dH s35_P 3 3 [128]) c (LN0 true s35_T 2)
  have n3:2=s35_d_3.length:=rfl
  have l4:=lSF2 s35_d_4 2 s35_x_3 (dH s35_P 21 22 [0x293201a4050e050501134]) c l3 n3
  have n4:3=s35_d_4.length:=rfl
  have l5:=lSF2 s35_d_5 3 s35_x_4 (dH s35_P 24 26 [0x206220220206202037741b01e5]) c l4 n4
  exact lSr2 s35_B l5

def s36_T:=0x8b8f8a808b8f8a8
def s36_R:=[0,1,2,3,4]
def s36_E:=[(0,2,3),(1,1,3),(2,1,5),(3,4,12),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s36_B:bOK s36_T s36_R s36_E=true:=by decide +kernel
def s36_Z:=[(808464432,4,[0,3,4],false),(16711935,4,[0,2,4,1],false),(65535,4,[0,2,3,1],false),(1347440720,4,[3,1,4],false),(2857740885,7,[0,1,2,4],false),(3425946675,7,[0,2,1,4],false),(16711680,3,[0,2,1],false),(2852170240,3,[1,2,4],false),(4294901760,5,[0,1,2,3],false),(286331153,4,[2,3,4],false),(2863289685,6,[1,2,0,3],false),(3435934515,6,[0,2,3,1],false)]
def s36_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(4,[(0,2,0)]),(5,[(0,1,2)]),(7,[]),(8,[(2,2,3)]),(8,[]),(4,[(0,0,3)]),(9,[]),(10,[]),(11,[])]
def s36_t:Tb:=(s36_C.map (mC true s36_Z),[],[[]],[3,5,7,11,12,13,14,15,19,20,21,23,27],[0,1,2,4,6,8,9,10,16,17,18,22,24,25,26,28,29,30,31])
def s36_PM:=[8,32,128,2048,4096,8192,16384,32768,524288,1048576,2097152,8388608,134217728]
def s36_QM:=[1,2,4,16,64,256,512,1024,65536,131072,262144,4194304,16777216,33554432,67108864,268435456,536870912,1073741824,2147483648]
def s36_C16:=t16 s36_t.cuts
def s36_K16:=t16 (s36_t.kws.map mK)
def s36_P:=[[0,3,1,2,6,11,9,16,4,5,17,10,18,19,20,21],[7,8,12,13,14,15,22,23,24]]
def s36_d_5:=[yO::qV,yO::y4::qH,[yO,y4,y3,y0,y3v,y1],q1h,y1d::qP,yG::qd]
def s36_x_5:=t16 s36_d_5
def s36_d_6:=[q2v,qp,yO::qd,yO::q1N,q05,qP,y4B::q2,q2a,yc::qd]
def s36_x_6:=t16 s36_d_6
def s36_d_7:=[qd]
set_option maxHeartbeats 0 in
theorem s36_L:Lw true s36_R s36_T 8:=by
  have z:∀ s∈s36_Z,SP true s36_R s36_T s:=zS 4 s36_B s4_B s4_L (zS 0 s36_B s0_B s0_L (zS 0 s36_B s22_B s22_L (zS 4 s36_B s1_B s1_L (zE 0 3 s36_B s13_B s13_L (zE 1 3 s36_B s25_B s25_L (zS 16 s36_B s8_B s8_L (zS 9 s36_B s7_B s7_L (zS 16 s36_B s34_B s34_L (zS 0 s36_B s11_B s11_L (zE 0 4 s36_B s35_B s35_L (zE 1 4 s36_B s20_B s20_L (zN))))))))))))
  have tp:TP true s36_R s36_T s36_t:=mTP2 z
  have c:=mDC2 s36_B tp 16 524287 13 19 524288 (oL [0x200004000080001,0x40000800010000,0x8000100002000,281475513582592]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,127]) s36_PM s36_QM s36_C16 s36_K16
  have l5:=lSF2 s36_d_5 0 [] (dH s36_P 8 11 [967139450915]) c (LN0 true s36_T 4)
  have n5:6=s36_d_5.length:=rfl
  have l6:=lSF2 s36_d_6 6 s36_x_5 (dH s36_P 216 3 [0x21281212211200290e720e024230e0270e024240e121b51120e11e100b60eb7024240e31e10e120e034431e10e2270e2a6b061e10e2706b06b10e51e10eb3113,0x31130e53026320e435035530e131130e11e10ea503b23b30e31e10050e1504e10e51e10eb2812b724309024320b402a342e03232234310430300434226446342,803]) c l5 n5
  have n6:9=s36_d_6.length:=rfl
  have l7:=lSF2 s36_d_7 9 s36_x_6 (dH s36_P 41 52 [0xb81010011818151b90e2909050ba7a0b1b20b3b405bb0bc55bd]) c l6 n6
  exact lSr2 s36_B l7

def s37_T:=0x3cecfca03cecfca0
def s37_R:=[0,1,2,3,4]
def s37_E:=[(0,4,5),(1,8,10),(2,1,5),(3,2,10),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s37_B:bOK s37_T s37_R s37_E=true:=by decide +kernel
def s37_Z:=[(1431655765,7,[1,3,2,4],false),(2863311530,7,[2,1,3,4],false),(3233857728,4,[0,3,4],false),(4042260480,4,[0,1,3],false),(3435934515,6,[0,1,2,3],false),(2852170240,4,[1,2,4],false),(2290649224,5,[2,3,4],false),(65535,4,[2,3,1,0],false),(4294901760,6,[0,1,2,3],false),(4042264335,7,[0,2,1,3],false)]
def s37_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(2,0,2),(0,0,3),(3,5,2),(1,4,6)]),(0,[(0,0,1),(0,0,3),(0,2,1)]),(1,[(0,1,2),(0,1,3)]),(1,[(0,1,2),(0,1,3),(3,5,0),(1,6,4)]),(2,[]),(3,[]),(0,[(0,0,1),(0,0,3),(1,5,1),(0,2,6)]),(1,[(0,1,2),(0,1,3),(2,0,2),(1,6,5)]),(1,[(2,1,0),(3,4,2),(0,1,3)]),(0,[(2,0,2),(3,4,1),(0,0,3)]),(4,[(1,1,3)]),(4,[(3,1,3)]),(0,[(2,0,2),(0,0,3),(3,5,2)]),(1,[(2,1,0),(0,1,3),(3,5,0)]),(4,[(2,1,3)]),(1,[(0,1,2),(0,4,0),(3,5,1)]),(1,[(0,1,2),(0,4,0),(0,1,3)]),(1,[(0,1,2),(3,4,0),(0,1,3)]),(1,[(0,1,2),(0,4,3),(3,5,1)]),(1,[(0,1,2),(0,4,3),(0,1,3)]),(1,[(0,1,2),(0,1,3),(3,5,2)]),(4,[(0,1,3)]),(1,[(0,1,2),(3,4,3),(0,1,3)]),(1,[(0,1,2),(0,1,3),(0,0,3)]),(1,[(0,1,2),(0,1,3),(0,2,3)]),(1,[(0,1,2),(0,1,3),(1,4,5)]),(0,[(0,0,1),(0,0,3),(1,4,5)]),(0,[(0,0,1),(0,0,3),(1,5,1)]),(1,[(0,1,2),(0,1,3),(0,5,0)]),(5,[(0,0,2)]),(1,[(0,1,2),(0,1,3),(3,5,0)]),(6,[(3,1,2)]),(0,[(0,0,1),(0,0,3),(3,5,1)]),(1,[(0,1,2),(0,1,3),(0,0,2)]),(0,[(0,0,1),(0,0,3),(2,2,1)]),(0,[(0,0,1),(0,2,1),(2,0,5)]),(1,[(0,1,3),(3,4,0),(3,5,2)]),(0,[(0,0,3),(3,4,1),(0,2,1)]),(1,[(0,1,3),(0,2,3),(2,1,5)]),(0,[(0,0,3),(0,1,3),(2,0,5)]),(7,[]),(5,[(2,1,2)]),(0,[(0,0,3),(3,1,3),(3,5,0)]),(0,[(0,0,3),(3,1,3),(3,5,2)]),(0,[(0,0,3),(3,4,2),(3,5,0)]),(1,[(0,1,3),(3,4,0),(3,5,1)]),(0,[(0,0,3),(0,4,1),(1,4,1)]),(5,[(2,0,2)]),(6,[(0,2,1),(1,2,1)]),(0,[(0,0,3),(1,4,1),(0,2,1)]),(0,[(0,0,3),(1,4,1),(0,2,5)]),(0,[(0,0,3),(2,4,1),(3,5,2)]),(6,[(2,2,1),(3,3,0)]),(6,[(3,2,1),(3,3,0)]),(1,[(0,1,3),(0,0,2),(2,1,5)]),(0,[(0,0,3),(0,2,1),(2,0,5)]),(0,[(0,0,3),(2,2,1),(3,5,0)]),(0,[(0,1,3),(2,0,4),(3,5,2)]),(1,[(0,1,0),(0,4,2)]),(0,[(0,0,2),(0,4,1)]),(1,[(0,1,0),(0,4,3)]),(0,[(0,0,2),(0,4,3)]),(1,[(2,1,0),(3,4,2)]),(0,[(2,0,2),(3,4,1)]),(4,[]),(1,[(2,1,0),(0,1,3)]),(0,[(2,0,2),(0,0,3)]),(0,[(0,0,1)]),(1,[(0,1,2),(0,4,0)]),(1,[(0,1,2),(3,4,0)]),(0,[(0,0,1),(3,4,2)]),(1,[(0,1,2),(0,4,3)]),(0,[(0,0,1),(0,4,3)]),(6,[(2,1,2)]),(8,[(0,1,3)]),(1,[(0,2,3),(2,1,4)]),(0,[(0,0,1),(3,4,3)]),(0,[(0,0,1),(0,0,3)]),(5,[]),(0,[(0,2,1)]),(0,[(0,0,1),(0,2,1)]),(1,[(0,1,2),(0,0,2)]),(0,[(0,0,1),(2,2,1)]),(1,[(0,0,3)]),(0,[(0,2,3)]),(1,[(0,1,2),(0,0,3)]),(0,[(0,1,3)]),(1,[(0,1,2),(0,2,3)]),(0,[(2,0,1),(3,4,2)]),(8,[(2,1,3),(3,4,2)]),(0,[(2,0,1),(3,4,3)]),(0,[(2,0,1),(0,2,1)]),(1,[(2,1,2),(0,0,3)]),(1,[(0,1,3),(3,4,0)]),(0,[(0,0,3),(3,4,2)]),(0,[(0,0,3),(1,4,1)]),(0,[(0,0,3),(3,4,1)]),(0,[(0,0,3),(0,2,1)]),(1,[(0,1,3),(0,0,3)]),(0,[(0,0,3),(0,2,3)]),(5,[(0,1,2)]),(0,[(0,0,3),(0,1,3)]),(1,[(0,1,3),(0,2,3)]),(6,[(0,1,2)]),(0,[(0,0,3),(3,1,3)]),(1,[(0,1,3),(0,4,0)]),(0,[(0,0,3),(0,4,2)]),(0,[(0,0,3),(0,4,1)]),(6,[(1,2,1)]),(0,[(0,0,3),(2,4,1)]),(1,[(0,1,3),(0,0,2)]),(0,[(0,0,3),(2,2,1)]),(0,[(2,0,3)]),(1,[(2,1,3),(0,0,2)]),(0,[(2,0,3),(0,2,1)]),(0,[(0,2,1),(0,0,4)]),(1,[(0,0,2),(2,1,4)]),(0,[(0,2,1),(2,0,4)]),(1,[(0,0,2),(0,4,3)]),(0,[(0,2,1),(0,4,3)]),(1,[(0,0,2),(3,4,3)]),(0,[(0,2,1),(3,4,3)]),(0,[(0,2,1),(0,1,3)]),(0,[(2,2,1),(3,4,0)]),(0,[(0,1,3),(2,0,4)]),(1,[(0,2,3),(2,0,4)]),(0,[(0,1,3),(2,2,4)]),(0,[(3,1,3),(3,4,0)]),(0,[(3,1,3),(3,4,2)]),(1,[(0,1,0)]),(0,[(0,0,2)]),(1,[(2,1,0)]),(0,[(2,0,2)]),(1,[(0,1,2)]),(6,[]),(0,[(2,0,1)]),(8,[(2,1,3)]),(0,[(0,0,3)]),(8,[]),(1,[(0,0,2)]),(0,[(2,2,1)]),(9,[]),(0,[(3,2,1)]),(1,[(3,0,2)]),(1,[(0,2,3)]),(0,[(3,1,3)]),(0,[]),(1,[])]
def s37_t:Tb:=(s37_C.map (mC true s37_Z),[],[[]],[5,7,10,11,12,13,14,15,18,19,21,22,23,26,27,28,29],[0,1,2,3,4,6,8,9,16,17,20,24,25,30,31])
def s37_PM:=[32,128,1024,2048,4096,8192,16384,32768,262144,524288,2097152,4194304,8388608,67108864,134217728,268435456,536870912]
def s37_QM:=[1,2,4,8,16,64,256,512,65536,131072,1048576,16777216,33554432,1073741824,2147483648]
def s37_C16:=t16 s37_t.cuts
def s37_K16:=t16 (s37_t.kws.map mK)
def s37_P:=[[4,5,29,2,40,78,1,31,59,134,67,66,83,73,79,47],[64,74,75,148,149,21,103,138,8,9,86,151,158,14,166,150],[165,112,11,152,153,154,77,96,156,159,160,20,161,163,173,10],[155,162,27,170,171,172,174,175,178,179,93,94,137,157,164,167],[32,168,177,80,97,33,169,176,55,58,63,69,71,180,181,182],[183,184,187,189,190,196,198,199,200,205,133,12,13,38,39,41],[52,54,70,72,76,81,185,188,95,191,192,193,195,197,100,201],[202,203,207,208,110,113,114,117,119,224,121,124,125,126,139,142],[144,15,25,34,36,37,43,51,56,62,65,82,84,186,91,194],[101,102,204,206,209,107,211,108,212,217,218,220,221,223,116,118],[120,228,141,146,147,0,3,6,7,16,17,18,19,22,23,24],[26,28,30,35,42,44,45,46,48,49,50,53,57,60,61,68],[85,87,88,89,90,92,98,99,104,105,106,210,213,214,215,109],[216,219,222,111,115,225,226,122,123,227,229,230,127,231,232,128],[233,129,130,131,132,135,136,140,143,145]]
def s37_d_3:=[[y02,y4,y0Y,yt],[y4,y2l,y0,yt],[yI,y0P,y4,yt],[yX,y02,y4,yt]]
def s37_x_3:=t16 s37_d_3
def s37_d_4:=[[y02,y4,y7,y0Y,y2],[y4,y7,y0,y0Y,yt],[yp,y4,y7,y0,y0Y],[y02,y6Q,y4,y7,y2],[yI,y02,y4,y2,yt],[y0F,yI,y02,y4,y2],y4::y2l::q0s,[yI,y0P,y4,y7,y2],[yI,y4,yn,y0,yt],[y4,y7,y0,y6R,y2],y3w::q20,[yI,y4,y7,y2Q,y2],[yK,y4,ye,y7,ya],[y4,ye,y0,y2R,y1],[yp,y4,ye,y0G,y0],y3x::q2A,[y4,y7,y0,y6S,y2],y3y::q2A,[y02,y4,ye,y7,ya],[y4,ye,y7,y4C,y0],[y4,y3z,ye,y7,y0],[y4,ye,y7,y0,y2R],[y4,ye,y7,y3A,y0],[yX,y02,y4,y2,y1],[y4,y3,y3B,y0,yt],[y02,y4,y3,ya,yt],[yX,y02,y4,y7,y2],[y0P,y4,y3,y0,yt],[yX,y4,y7,y0,yt],[y3w,y4,y7,y2Q,y2],[yX,yp,y4,y7,y0],[yp,y4,y1B,y7,y0]]
def s37_x_4:=t16 s37_d_4
def s37_d_5_0:=[yX::y4::y0m::q7,[yK,y4,y0m,y3,y2,y1],y3x::qd,y4r::qd,y4::y6T::q1,[y4,y7,y0,y0Y,y2],[yI,y02,y4,y7,y2],yI::y4::yn::q0s,[yI,y4,y7,y0,y2,yt],y0F::yI::q20,yI::yp::q20,yX::y4::ye::q7,y4::y0m::ye::q0s,yK::q21,[yK,y4,ye,y3,ya,y1],yK::q1v,yK::q2B,y03::y4::ye::q7,y4::yn::ye::q0s,y0P::qd,y0e::q21,y4::y2o::q1,[y4,ye,y7,y0,yt,y1],[yp,y4,ye,y7,y0,y1],y4::ye::y7::q0f,[yO,y4,ye,y7,y0,y1],y4::ye::y7::yu::qa,[y4,ye,y7,y0,y8,y2],y4::ye::y7::y0G::qa,y4::y1c::ye::q0s,y02::q21,[y4,ye,y7,y0,yt],yp::q21,yp::q2A,y4::ye::y7::ya::qa,[y4,ye,y7,ya,y0],yO::q2A,yX::y4::ye::q0f,y6U::qd,y3y::qd,y4::y3::y3B::q7,y02::q1v,yc::y02::q2,y4::y3z::q1,yp::qp,yO::yp::q1N,[y4,y3,y0,y2R,y2,y1],yX::q3t,y4::y3::y3A::q7,y4::y1B::q0O,y03::q20,yG::q07,y4::y1Y::q0s,y4::y7::y3::y2S::qa,y3x::q07,[y4,y1c,y3,y0,y2,yt],y02::y4::y7::y6V::qa,y3y::q07,y4::y7::y3::y3B::qa,[y02,y4,y3,y0,y2,yt],y0F::y02::q2,y02::y4::y7::q11,y0P::q07,[y4,yn,y3,y0,yt]]
def s37_d_5_1:=[[y4,y7,y3,ya,y0,yt],y4::y7::y3::y4C::qa,y4::y7::y3::y2Q::qa,[y4,y7,y3,y2Q,y2],y4::y3z::y7::qk,yp::y4::y7::q13,yO::yp::y4::y7::qR,[y4,y7,y3,y0,y2R,y2],yX::y4::y7::ya::qa,yX::q20,y4::y7::y3::y3A::qa,y4::y1B::q0s,yG::q1v,y4D::qd,y4::y4E::q1,y4F::qd,y4::y1Y::y3::yu::qa,q2x,y4::y2l::q1,y6W::qd,y4::yn::y1Y::qk,y3w::qd]
def s37_d_5:=(s37_d_5_0++s37_d_5_1)
def s37_x_5:=t16 s37_d_5
def s37_d_6:=[y4::y0m::q1,y4::y1c::q1,y4::yi::qs,yc::q06,q38,yI::q20,y4::y0m::ye::q1,yK::q0G,yK::qd,y4::yn::ye::q1,y4::yn::q1,y0e::q0G,y0e::qd,y4::ye::q0O,q21,y4::ye::qI,q2z,yO::q0c,y4::ye::y3::yu::q7,y4::ye::qs,y4::y3::y1A::q7,q3i,yB::qp,yB::q05,y02::q1o,y02::qd,[y4,y7,y3,y0,y2,yt,y1],yp::q1o,yp::qd,y4::y7::qI,yO::q1o,y4::y7::y3::yu::qa,[y4,y7,y3,y0,y8,y2],yc::q07,y4::y1c::y7::qk,y02::q07,y4::yn::y7::qk,[y4,y7,y3,y0,y2,yt],y0F::q07,yp::q07,y4::y7::y3::ya::qa,yO::q07,yJ::q01,yJ::yO::q2,y4::y0m::qI,yX::q2v,yX::qd,y4::y3::y0T::ya::q7,q2C,y13::q2v,y13::qd,y4::y3::ya::q12,y4::y1B::q1,q39,yc::qP,y03::q2a,y03::qd,yG::q2a,yG::qd,y4::y1Y::q1,q2D]
def s37_x_6:=t16 s37_d_6
def s37_d_7:=[q06,yI::qd,q0G,yB::qd,q1o,q07,yJ::q2,q2v,q3u,yO::qd,yW::qd,q05,q2a,yc::qd]
def s37_x_7:=t16 s37_d_7
def s37_d_8:=[qd]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_L:Lw true s37_R s37_T 9:=by
  have z:∀ s∈s37_Z,SP true s37_R s37_T s:=zS 0 s37_B s14_B s14_L (zS 1 s37_B s30_B s30_L (zS 6 s37_B s4_B s4_L (zS 20 s37_B s4_B s4_L (zE 1 4 s37_B s6_B s6_L (zS 9 s37_B s3_B s3_L (zS 3 s37_B s18_B s18_L (zS 0 s37_B s22_B s22_L (zS 16 s37_B s6_B s6_L (zE 2 4 s37_B s29_B s29_L (zN))))))))))
  have tp:TP true s37_R s37_T s37_t:=mTP2 z
  have c:=mDC2 s37_B tp 148 32767 17 15 32768 (oL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) s37_PM s37_QM s37_C16 s37_K16
  have l3:=lSF2 s37_d_3 0 [] (dH s37_P 0 0 []) c (LN0 true s37_T 2)
  have n3:4=s37_d_3.length:=rfl
  have l4:=lSF2 s37_d_4 4 s37_x_3 (dH s37_P 28 48 [0xb8b8f6ab8b9c4b9c463f6b030613f6c33f6d3c01c0b9c4c0]) c l3 n3
  have n4:32=s37_d_4.length:=rfl
  have l5_0:=lSF2 s37_d_5_0 32 s37_x_4 (dH s37_P 363 62 [0x66360bdbe00bdbebdbe0b8d4c7b9c40e4c00e0b8f20f2100f21f20f21f20c8c9ca0bdbe0d5cdd4b90f02bdbec8cdc10bdbe0cec2c90c7c4bdbe6f4636f6e0e06,0x30e0f6fcf6cf6616f7036f711d0ba63f7203e06101d1311f731e0036f74110f47f7536f47ba1d6d7036f76112d21063f03bac52f7710c32d72d7d72323d7372d,0x2f0423610d0f05c722d03e0f05602d7c5f06d0f05d0f05f05d0d62366f0a60e02f0a6f0a66f0a36e30110e5cff0bc50c3202323300d82262f482f48001100f4,0x6f780361036f49062d9101630f4a36d1011d9630211260e011f22f23f23f22f22f2344630caf2424f792e060e06024f4b0c136010d241f7af7b0e03601c536f4,0x90daba0d4da0c81d30c2c962d3dbc3630cadcd524f7c2e04b44dc42f7dcd22]) c l4 n4
  have l5_1:=lSF2 s37_d_5_1 32 s37_x_4 (dH s37_P 112 47 [0xf7e4d3f0c136f7f01f0463f4c20c1f25ce24f4c2e04b424f25f07226301f80f0610f4addde13601f0b00f26f0df0d110e1f26f0d00f26f0d0dbf0cdd26301d82,0xf4d2f4d00221100602de6610404040f81036ca00b4362c1]) c l4 n4
  have l5:=(LNa l5_0 l5_1)
  have n5:86=s37_d_5.length:=by decide +kernel
  have l6:=lSF2 s37_d_6 86 s37_x_5 (dH s37_P 1510 92 [0x63f0e3688300f0e8b80b90e04114006343648300f82f831040422c40e5147840c00200c8410063f4e36f0f83f4ef0f0e41c90e71e30e5b50e8c9bebdf4fbeb0b,0xd0e3bebdf4fbeb0bd0e2cad5cdf02c10e13af0e8f840ce00b9cfa30e0f10f27f10b90d1d6f27683f103360e1b90e2411400f10f270e1d20f0303af11f28f111c,0x5b2b64c363436483f28f11f11f284b7400f044b2474ba221207f2974c2f0663362007400f0b011044f2977f297c24b64b63cb3cbcb3e1cb36363b61e020e1c3b,0x61ba11f06d822d900dad3db0b60dc2b626336cb36336cb36cb363363e16cb33c3f0cb5ba12cf0e1d10e0f0700ddc32de2f12f13f14f1502f1605b33af08f2af0,0x80e2d20ce5f145f2af083f2a3f08360f086050e6d61100f2b00daf150050535330e1505f500020e0110d3f1600b1f51f8541140f0314dbb7bf3af864010140c5,0xdc636350f8700550e520e24114020f88f895e063635540b704ba40f52010102e150e211257f53250f530e320211441f8ab030010e1dff00401140f00683df336,0xe110140f1722f2c0e6dff000e3f18010e01f192f2d3b042b2d810d44201103b02100110b2cc44d9c7446b23e0cc681001f1700f2e440211b200ccb2b2ccb2e0,0xc7f2ff3042245b33b0f094f544f170f185f2f0f31da1411411b032f1a240f3221142f502f30d31e044636300f8bf8c10e84f3340e2110e0db010412144f55f56,0x634364b03f56f551140402204252411404bb4f1b0dcbb40f1c0116336220e024220e027f1d200f341124f8d2e0114f1922421122634364b034400f8ef8f00101,0x40422f3510e14f36400f070f006b03df3360e4f570b540f1e22f58dff0000dff001040e0f37f380e1cadd0f590634364b0344f5abbbbf5a224bbf1b400f904b2,0xbaba42f5b24bbd5c3bb2f2df2d2e0632362b03d4d4f36f3742f5b22b22f5ccdf5c2de22b52b501020f5d2f9102022623e026b02427f1d220e02f92f932e04f94,0x2e0c2c24f3822427f02226b23e0cc6b022c7110b200b5f1e00f9544b2ccccb2b2ccc7c74242b2c1b2f12f13b2b2f5ef5ff39f0963f3936f09b0360f0960f39f0,0x9104f964f1e0f59f5df5e0e2f60f610e1f14f150020e22026b0323362f97240e220f6220e02f980022102f5f0e02f160020e0101e3c67f3a7c6f3bc67f3a0f3b,0xf3af3b0e3b40e2b401e2001e0b4b4c67b477b40e1b40e2b4b400b40e05b3f0e8f990d200b80e0f63f3cf3cb80f2bf606336b80e6411400f63f3c00ce00f31f,0x61005b3f64f3df3d1f3e11416343648311f64f3d40f9a04141e041e14110f65f3ff3f4116336400f9b100101e10041e0f65f3f41e041e0b7bff9c5b31010140f,0x3e1163536f9d8302005520e230e041140e020f32f62001155634364831240f9e04110101e00101101e02214f6610e0410041e1f33f3341e041e0021b7f404c24,0xb4633644c000f9f1001b420c2004f40b7b7f40c5bbbb4f1bc2c2b4b4bfb70f41f42411f24f42683f41336c000fa04110011001e0f41f42f1c1f3e1e3f246363f,0xa177522c800fa23110fa340ba0072274f1dbabaf66b65b66363f4b1fa41155c80fa501f25f3412101101001121e1]) c l5 n5
  have n6:61=s37_d_6.length:=rfl
  have l7:=lSF2 s37_d_7 61 s37_x_6 (dH s37_P 867 76 [0x8030e030e787fa68fa7781170e4b80e050e0b90e010ef90c411c00e13b103008a0e650e0c80e010e010e7f0f7fa8f0ffa971e10ea1c90ea1e1a833f1fb1a8aa,0x337303aa303f1fa33f1ff1faa33a3a35e0cab80e1d5cd0e0f02c1b61b61cecf0e35e00099d1d60b6909d2f0305c50c30b60f04b6b652823232855a250e15f060,0xe02551215f0b70025faa002522759252752520e1550e159909905d80250d90fab0525248339b1b08f01a337303b0f013039b039b0f0134b0331b0331e04b90e1,0xdad34c1db545dcf0c0e210109d109090011b51b500f070dd01de001bc004f121bc1bc4f13b039b0f0137303b0f013039b039b0f013b5e0f1400f15f16f2bf52f,0x170090c909d60909f2c0f180171b5e0910011b51b57007c6c60079c679c6c670e19090f190f2e0b3005b3853f43b1b38b3a53b3e100b35f4355f435b35b3115f,0x2fb800f30f540e3d2f0305d80f07f2c01f1905e00e0f31f1a1e1f32f1b005e0001010f1c1e150e7225252080a030e030b11e10ef6050e9501e1010e0100258a2,0x3253b128250e15f1d55b30e0251e15f3450025fac002522525251120e15c50250ddf1801f2e0550e15101051e120e13b103008a0eab30e11bc0e11f670e2f440,0xf440e255fad5f4451e10ef2050e11e1b100b118131e03110011b1e1f51b11e2b900110e3c30d901de01101e1f1a1e05110e01010e01e0001e2f35bfb7bfb7bfb,0xf11b7f4548b73f45b1bf8bfa435b7f455bfb74114c411bb4c1bb0f36f5740f0455bb4f1211bc44f1a10f1ef5810f1c151e5455151e045282323282570205f372,0x510105f381e045bf72725fae11252252524112c011752274f1311bc751211f3511bc1451e051]) c l6 n6
  have n7:14=s37_d_7.length:=rfl
  have l8:=lSF2 s37_d_8 14 s37_x_7 (dH s37_P 46 84 [0xab1ab1af68b1ab1f69ab1f69af68b1ab1ab1b89b99c49c09c8c99bcca9d5cdf02c1cebcbcf67cfbcbcd1]) c l7 n7
  exact lSr2 s37_B l8

def s38_T:=0x2eea2eea2eea2eea
def s38_R:=[0,1,2,3]
def s38_E:=[(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s38_B:bOK s38_T s38_R s38_E=true:=by decide +kernel
def s38_Z:=[(61680,3,[0,1,3],false),(21845,4,[1,2,3],false),(52428,4,[0,2,3],false),(65280,3,[0,1,2],false)]
def s38_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s38_t:Tb:=(s38_C.map (mC true s38_Z),[],[[]],[1,3,5,6,7,9,10,11,13],[0,2,4,8,12,14,15])
def s38_PM:=[2,8,32,64,128,512,1024,2048,8192]
def s38_QM:=[1,4,16,256,4096,16384,32768]
def s38_C16:=t16 s38_t.cuts
def s38_K16:=t16 (s38_t.kws.map mK)
def s38_P:=[[1,2,0,4,3]]
def s38_d_4:=[q01]
def s38_x_4:=t16 s38_d_4
def s38_d_5:=[q2]
set_option maxHeartbeats 0 in
theorem s38_L:Lw true s38_R s38_T 6:=by
  have z:∀ s∈s38_Z,SP true s38_R s38_T s:=zS 4 s38_B s7_B s7_L (zS 0 s38_B s11_B s11_L (zS 2 s38_B s4_B s4_L (zS 8 s38_B s7_B s7_L (zN))))
  have tp:TP true s38_R s38_T s38_t:=mTP2 z
  have c:=mDC2 s38_B tp 4 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) s38_PM s38_QM s38_C16 s38_K16
  have l4:=lSF2 s38_d_4 0 [] (dH s38_P 1 1 [2]) c (LN0 true s38_T 3)
  have n4:1=s38_d_4.length:=rfl
  have l5:=lSF2 s38_d_5 1 s38_x_4 (dH s38_P 16 19 [0xe2220e211221e53242]) c l4 n4
  exact lSr2 s38_B l5

def s39_T:=0x2cec2cec2cec2cec
def s39_R:=[0,1,2,3]
def s39_E:=[(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s39_B:bOK s39_T s39_R s39_E=true:=by decide +kernel
def s39_Z:=[(43690,4,[1,2,3],false)]
def s39_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s39_t:Tb:=(s39_C.map (mC true s39_Z),[],[[]],[2,3,5,6,7,10,11,13],[0,1,4,8,9,12,14,15])
def s39_PM:=[4,8,32,64,128,1024,2048,8192]
def s39_QM:=[1,2,16,256,512,4096,16384,32768]
def s39_C16:=t16 s39_t.cuts
def s39_K16:=t16 (s39_t.kws.map mK)
def s39_P:=[[0]]
def s39_d_4:=[q2]
set_option maxHeartbeats 0 in
theorem s39_L:Lw true s39_R s39_T 5:=by
  have z:∀ s∈s39_Z,SP true s39_R s39_T s:=zS 1 s39_B s3_B s3_L (zN)
  have tp:TP true s39_R s39_T s39_t:=mTP2 z
  have c:=mDC2 s39_B tp 1 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) s39_PM s39_QM s39_C16 s39_K16
  have l4:=lSF2 s39_d_4 0 [] (dH s39_P 2 3 [229]) c (LN0 true s39_T 3)
  exact lSr2 s39_B l4

def s40_T:=0x2eeaece02eeaece0
def s40_R:=[0,1,2,3,4]
def s40_E:=[(0,4,5),(1,4,6),(2,1,5),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s40_B:bOK s40_T s40_R s40_E=true:=by decide +kernel
def s40_Z:=[(4294901760,6,[0,1,2,3],false),(2290649224,5,[2,3,4],false),(2852170240,5,[1,2,4],false),(1145324612,4,[2,3,4],false),(4278190080,3,[0,1,2],false),(4027576335,6,[0,2,1,4],false),(3284386755,5,[0,1,4,3],false),(16711935,4,[0,2,1,4],false),(4026593280,3,[0,1,4],false),(4042264335,6,[0,1,2,3],false),(1431633920,4,[1,2,3],false),(65535,4,[1,2,0,3],false),(4042260480,3,[0,1,3],false),(3435921408,4,[0,2,3],false)]
def s40_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,1,2),(0,1,3),(2,0,5),(1,6,4)]),(1,[(2,1,0),(3,3,2)]),(2,[]),(2,[(0,0,1),(1,0,1)]),(0,[(0,1,2),(2,0,4),(0,1,3)]),(1,[(3,0,1)]),(3,[]),(0,[(0,1,2),(0,1,3),(2,0,5)]),(1,[(3,1,0),(3,3,2)]),(2,[(3,0,1),(3,3,2)]),(1,[(3,1,2),(1,3,0)]),(1,[(3,1,2),(3,3,0)]),(2,[(3,0,2),(3,3,1)]),(2,[(3,1,2),(3,3,0)]),(1,[(3,2,0)]),(2,[(0,0,1)]),(1,[(3,1,0)]),(1,[(0,0,2)]),(0,[(0,1,2),(0,1,3)]),(1,[(3,0,2)]),(2,[(2,0,1)]),(4,[]),(5,[(0,2,1)]),(1,[(1,1,0)]),(6,[(0,1,3)]),(2,[(3,0,1)]),(5,[(0,2,1),(3,4,1)]),(1,[(0,1,2)]),(2,[(0,0,2)]),(1,[(3,1,2)]),(2,[(3,0,2)]),(1,[(1,2,0)]),(7,[]),(0,[(0,1,3),(2,0,4)]),(1,[(3,1,0),(1,3,2)]),(5,[(3,1,3)]),(8,[]),(5,[(2,1,2)]),(1,[(3,0,2),(1,3,1)]),(0,[(1,0,2)]),(9,[]),(2,[(3,2,1)]),(0,[(3,0,2)]),(3,[(0,0,2)]),(2,[(0,1,2)]),(0,[(0,1,2),(2,0,4)]),(10,[]),(1,[]),(0,[(0,1,2),(3,4,1)]),(11,[]),(12,[]),(0,[(0,1,2)]),(5,[]),(0,[(0,1,3)]),(1,[(0,0,1)]),(9,[(0,1,3)]),(13,[]),(0,[(0,2,3)]),(0,[])]
def s40_t:Tb:=(s40_C.map (mC true s40_Z),[],[[]],[5,6,7,10,11,13,14,15,17,19,21,22,23,25,26,27,29],[0,1,2,3,4,8,9,12,16,18,20,24,28,30,31])
def s40_PM:=[32,64,128,1024,2048,8192,16384,32768,131072,524288,2097152,4194304,8388608,33554432,67108864,134217728,536870912]
def s40_QM:=[1,2,4,8,16,256,512,4096,65536,262144,1048576,16777216,268435456,1073741824,2147483648]
def s40_C16:=t16 s40_t.cuts
def s40_K16:=t16 (s40_t.kws.map mK)
def s40_P:=[[2,6,5,1,32,36,18,21,22,17,19,39,49,15,47,27],[46,44,50,40,16,23,8,53,20,14,29,51,4,56,68,28],[52,58,25,59,66,60,61,62,64,70,33,77,54,55,9,65],[30,75,82,85,89,45,63,67,69,71,72,73,74,31,76,79],[37,83,86,78,80,81,84,90,104,108,109,112,120,3,13,87],[88,43,92,102,105,107,110,114,122,0,7,12,24,41,48,91],[93,94,95,96,97,98,101,103,106,111,113,115,116,117,118,119],[121,124,125,130,57,26,34,35,42,99,100,123,129,135,136,139],[142,145,149,150,153,10,11,38,126,127,128,131,132,133,134,137],[138,140,141,143,144,146,147,148,151,152,154,155,156]]
def s40_d_3:=[[ye,y1Z,y0d,y1],[yK,ye,y1Z,y1],[ye,y6X,y1Z,y0],[y6Y,ye,y1Z,y0],[ye,y6Z,y0,y1]]
def s40_x_3:=t16 s40_d_3
def s40_d_4:=[[y0k,ye,y1W,y0,y1],[y0k,yi,ye,y0d,y1],[y0k,yK,yi,ye,y1],[yG,y4,yi,ye,y1],[yi,ye,y1Z,y0,y1],[ye,y1Z,y0,y1],[y0t,yi,ye,y0d,y1],[y0t,yK,yi,ye,y1],[yK,y4,yi,y1W,y1],[yK,y4,yi,y0d,y1],[y4,yi,ye,y0Q,y0],[yK,y4,yi,ye,y3C],[yK,y4,yi,ye,y0Q],[y0P,y4,yi,ye,y1],[y4,yi,ye,y4G,y1],[y4,y2o,yi,ye,y1],y0t::q3v,[yW,y4,y3,y0Q,y0],[y03,yR,y4,ye,y0],[y4,ye,y2L,y0,y1],[y0t,ye,y3,y0Q,y0],y0t::y1q::q3a,[y4H,y4,y3,y0d,y1],[y4,y3,y0Q,y0,y0d],[yR,y4,yn,y3,y0d],[y4,y2o,y3,y0d,y1],[y0e,y4,y3,yu,y0d],[y4,y1q,ye,y0d,y1],[y3D,y4,y3,y0Q,y0],[y4F,y4,ye,y0Q,y0],[yK,y4,y1q,ye,y1],y4I::y1q::q3a]
def s40_x_4:=t16 s40_d_4
def s40_d_5_0:=[yI::y0k::yi::q7,y0k::y0m::q1,y0k::y0K::q1,y0k::y1c::q1,y0k::y1S::q1,y0k::yi::ye::q7,y0k::q0m,y0k::qI,yW::y0k::q1,y4::y0m::q0m,y0K::y4::q0m,y4::y1c::q0m,y1S::y4::q0m,y0t::yi::ye::q7,[y4,yi,ye,y0d,y2,y1],[yK,y4,yi,ye,y2,y1],y4::yi::ye::q0f,[y4,yi,ye,y0,y8,y1],y0t::q0m,[y4,yi,ye,y1W,y0,y1],[y4,yi,ye,y0,y0d,y1],[y4,yi,ye,y0d,y1],yK::y4::q0m,[yK,y4,yi,ye,y1],y4::yi::yn::q3a,y0e::y4::q0m,[y4,yi,ye,yu,y0,y1],yR::y4::q0m,[y4,yi,y3,y2,yh,y1],yG::q2w,yG::yI::q3s,y0t::q2o,y0t::yK::q1,y0t::y0e::q1,y4::ye::q3v,[yK,y4,y3,y0,y2,y3C],yK::y4::q3v,y4::q3v,yK::q2B,yR::yK::q3s,y0P::qd,y4::y2o::q1,yW::y0e::q1N,yX::y4::q3a,y13::q0c,y4::y1T::q3a,[y4,ye,y3,y0,y3E,y1],y4::y3::y4J::q7,y4::y1q::ye::q7,[yR,y4,ye,y3,y0,y8],y03::y4::q3a,[y4,ye,y3,y0,yh,y1],yG::q0c,y0t::ye::q1c,y0t::yK::ye::qv,y0t::y0e::ye::qv,[y0t,ye,y3,yu,y0,y1],yR::y0t::ye::qv,y4H::q0c,y4::y0m::q1c,[y4,y0m,y3,y0d,y1],yK::y4::q1c,y4::yn::q1c,y0e::y4::q1c]
def s40_d_5_1:=[[y4,ye,y1W,y0,y0d,y1],[y4,ye,y3,yu,y0d,y1],[yR,y4,ye,y3,y0d,y1],[y4,ye,y3,y0,y70,y1],[y4,ye,y3,y0,y4K,y1],[y4,ye,y3,y0,y4K],y3D::y0e::q1N,y71::q0c,[yK,y4,ye,y3,y0,y3C],[yK,y4,ye,y3,y0Q,y0],[y4,ye,y3,y0Q,y0,y1],[y4,ye,y3,y0Q,y0],[yK,y4,ye,y3,yu,y1],[yR,yK,y4,ye,y3,y1],[y4,ye,y3,y0,y14,y1],y0P::q0c,yR::y4::yn::ye::qR,[y4,ye,y3,y0,y4G,y1],y4::y2o::ye::qv,[y0e,y4,ye,y3,yu,y0],[y4,ye,y3,y0,y72,y1],[y4,ye,y3,y4J,y0,y1],y4::y1q::q3a,y4D::qd,y4::y4E::q1,y4::y0m::y1T::qv,y4::y1T::qH,y03::yW::q1N,y4::y73::q1,y4I::y1q::q1,y03::yR::q2,q2x,y4::y74::q1,y4::y2l::q1]
def s40_d_5:=(s40_d_5_0++s40_d_5_1)
def s40_x_5:=t16 s40_d_5
def s40_d_6_0:=[[y4,y3,y0,y2j,y2,y1],y06::qd,yl::qP,y0k::yi::q1,y0k::q1,yI::y4::yi::q7,q2y,y4::y0m::q1,y0K::q06,y0K::qd,y4::y1c::yi::q1,y4::y1c::q1,y1S::q06,y1S::qd,y4::yi::ye::q7,y4::q0m,y4::yi::qI,yW::q06,y4::yi::y3::yu::q7,yR::q06,y4::yi::qs,q38,[y4,y3,y0,y75,y2,y1],yI::q2a,y0t::ye::q1,y0t::q1,y4::ye::q2o,y4::q2o,yK::q0G,yK::qd,y4::yn::q1,y0e::q0G,y0e::qd,q2z,yW::q0c,y4::ye::y3::yu::q7,yR::q0G,y4::ye::qH,y0t::ye::qv,y4::y0m::ye::qv,y4::ye::q1c,y3D::q0c,yK::q0c,y4::yn::ye::qv,y0e::q0c,[y4,ye,y3,yu,y0,y1],yR::q0c,[yB,y4,y3,yu,y0,y1],yB::yR::q1N,y4::y7::qI,yW::q1o,yR::q07,yX::qd,q2C,y13::qd,y4::y3::ya::yu::q7,y4::y1T::q1,q3b,yW::y4::qH,y4L::qd,y1d::qd,y4::y1q::q1,y4::y3::y4M::q7,yR::q1m]
def s40_d_6_1:=[y03::qd,[y4,y3,y0,y2,yh,y1],yG::qd]
def s40_d_6:=(s40_d_6_0++s40_d_6_1)
def s40_x_6:=t16 s40_d_6
def s40_d_7:=[ym::qd,y0j::qd,yl::qd,q06,yI::qd,q0G,q0c,yB::q1N,q1o,q2v,yW::qd,q05,yR::qd,q2a]
def s40_x_7:=t16 s40_d_7
def s40_d_8:=[qd]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_L:Lw true s40_R s40_T 9:=by
  have z:∀ s∈s40_Z,SP true s40_R s40_T s:=zS 16 s40_B s38_B s38_L (zS 3 s40_B s18_B s18_L (zS 9 s40_B s18_B s18_L (zS 2 s40_B s3_B s3_L (zS 24 s40_B s7_B s7_L (zE 2 3 s40_B s20_B s20_L (zE 1 2 s40_B s39_B s39_L (zS 0 s40_B s22_B s22_L (zS 12 s40_B s7_B s7_L (zE 2 4 s40_B s35_B s35_L (zS 16 s40_B s11_B s11_L (zS 0 s40_B s22_B s22_L (zS 20 s40_B s7_B s7_L (zS 18 s40_B s4_B s4_L (zN))))))))))))))
  have tp:TP true s40_R s40_T s40_t:=mTP2 z
  have c:=mDC2 s40_B tp 59 32767 17 15 32768 (oL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) s40_PM s40_QM s40_C16 s40_K16
  have l3:=lSF2 s40_d_3 0 [] (dH s40_P 2 4 [61923]) c (LN0 true s40_T 2)
  have n3:5=s40_d_3.length:=rfl
  have l4:=lSF2 s40_d_4 5 s40_x_3 (dH s40_P 31 63 [0x3f12c130c8ca21cbccf1ef1ec8caf1fbbd3c1f4a1f4bf20dbd3f20bbc13f13]) c l3 n3
  have n4:32=s40_d_4.length:=rfl
  have l5_0:=lSF2 s40_d_5_0 32 s40_x_4 (dH s40_P 251 11 [0x20be20b2b2220b2121c8b222cacbc1c121b20b9b22219be6c12a6bd00f1260e020078cc61dbcd1122110022d4c9f1ff1f0c821b20dc83ba2c3bacabad4112f21,0xb9c3c1c1036ddb9c7c3f3a1123c38cec16c1deb9cbb9c9dcf3ab42187c48df6f00f01bfd569c16f02c1a83cc0422cfd62bbd6d3f3bbb6d3bbe0d3f03664bb0f2,0x63e00e0bd4e0f3c33243023843bb0f130e05d03e007f08b44b47747d0883670cc4d40202cff04c92f09f0af05f21b244f12f12454f054f0a8f2183d7c3c74c4,0xf06f0b6d5d8]) c l4 n4
  have l5_1:=lSF2 s40_d_5_1 32 s40_x_4 (dH s40_P 111 46 [0xba8c7834d88f076f0634334384836bb7f3bbbced7d3bb6de37bbf04bbbbd3bbd7f14bbf15ddbb6d96883673bbdfbbd0f0613f00b2336f0bf013d8f4c30bb3a0f,0xc3af090023f07d9c1c134313577343f0cd0f083373186]) c l4 n4
  have l5:=(LNa l5_0 l5_1)
  have n5:98=s40_d_5.length:=by decide +kernel
  have l6_0:=lSF2 s40_d_6_0 98 s40_x_5 (dH s40_P 1587 97 [0x1e2f021e0313f021e03131e35e0b0b8554008f020065be35513311331e0400436be01e3f22f22f3df3db0909053f165b85f169939f163f169e2b0beb6b622021,0xc8122cab2b2cbccdadadb21c821cdd411dada1221221e82121121121212c9b2b2dcb5dadab5b5b2dab22202285b3c811225f2321b2ca05b9b24c313b2014134b,0xd4b942466b14b2b280822cb4b2dd2332233230024b2466b1224b24b2219ccbeb7bec0b1cec013901b11399b19b1be4004b1a99c066b1662adbb1c0dec01331a3,0x3a366aa224004b19ae1b16c06b1c00b20cd0b2df1e0212b20e0822c3b20b200ddf0058f0122d6b2b2866f03b26b2120b301d42012b31d021121121212c3f080b,0x2082e0ce66dec3f04f098f0ad7f0666f0bd86e1f070c9b20030425d6ba820dc8089b592be3b0b12b7d8bec0f026ab5b1b0f070b54774047b1f03f14f15c01313,0x55b23bd34bd0203bd882466513139e03939e2292beb835b8b8540045a558774405d950e22001004f0c4f24204cf4f17df10e2240044040e41e10e21e3212010e,0x112120e1b5cfcfb50e1baf0c48b9f000254820031313ba5baba050303bae02854c588b75ba220803b8665b75ba023002bcf25b9f2444f01c744133103304b23c,0x700b922b1f266b06f27b1f28b9e1c7c7f05c7f29f2a13b401413b4b477458f3e4c44bfb4b4c44bcb16e03002bff1744d54413310330b155f3f3600bf224b4bfe,0x1d5f2bb1bcd56d56040e030300424228345c584434d14f183d6d100466f2c03302e13842232382f0d00866f19040e1884f054f2b829b54b74b1b7f29b0b1b640,0x48f2d542f1a8004ab55f2ab1b05f0ebc040e03030e1b74b42726634664f03b4b437b47f0f34f1bf2e8bcf0e0e521e70e04f104f2f4cf4f1c1d021211212f30c,0xfcff311340141344b2b2824d1f184b9466f32b2b24f33f3484c3d1baf10baba13135ba4f33f348f11b9f11f35f1dbaf04f09baba0f400303ba228f36f37f4d66,0xd2223038218482f0d8ba886bc68f4ef4f2422bd2884f054f41821331f11bac7003b932044f38f506bc6f51f52f53b9f2fb9b9c7b94f114f05b9f0ad7b9b9f42f,0x4313b401413b44b4e1664b4f0f4f548f554bfc4b4f3544664f06b4bcf441331660330f38f56d2f574b4bff1cbfbfd5bff1df414646f0bbfe0f45bc9f30991313,0x99b694f584f38f36f42bcf459393d896bed2abc66d213318f59d24aa323d2af4666d29af31aa5af37f43f44bcf07ae0d26bc6b690b60b613139e03937be5a577,0x505055a551331a33a7759aa57574554b0b18c28b14011a223b1a33b1b0f02b0ab1e0c2b1c2aa13314b20320523bd00bd566b155d1bdf18bde051313b6b643f5a,0x34b6774e05b64551331533f5b06a08004e0f2c5b1f395f3c554e006055042323822003f5cb232002b166b1252b2f0d22c5b2f47b21313b6b6b13b73f19b63390,0xbe0554004884e0f470047b0644664004f4847b7755001331b19be3294004a329e0b79e0b19b7f23f23b71331433f5d600b044800b8b6b64b64b6554b613a01f5,0xe13f13f135a2a634004932aa5af1af46aab1a66131354435345056088400558455b57750e055005b1f49f0e5575755b05]) c l5 n5
  have l6_1:=lSF2 s40_d_6_1 98 s40_x_5 (dH s40_P 93 127 [0x13317b4757f5f76370070320b47b47f0f7e2f487f49771313f145f1b7f603737787e106006be01331733f6174670077b0076be700f227f15d9f2e7e0b77e057]) c l5 n5
  have l6:=(LNa l6_0 l6_1)
  have n6:67=s40_d_6.length:=by decide +kernel
  have l7:=lSF2 s40_d_7 67 s40_x_6 (dH s40_P 759 69 [0x10112e1110e81e0b01e0b50e510e410e1112112010e112120e1b5e10e210112e1110e81e0b01e0b50e110010ea112112010e112120e1b55b550e210112e11e2,0xc81e0ca0ec10010e91001212010e11121120e1b5cbb0b0b5b50e31120b3011ccdb202e111211212121212b3cdb32e0d4c9b20b20dcc3ddcec0b0c0b0dedf22b3,0xb3cd22b3b3f00f012b2b32b3b32b32d6b2b2f03d0c0e1f08f04b2c0b211202011b3cdb32e05c5bd0bd05f095b8b7b05b0b7f0a2e111211212121212b3cd2e1b3,0xe02bdb32b32b325bdbd5b75c2b7c25d7bdb7bd0e5f06f0b0ef904c9d8f074c5f14f150204d9bcb04b0f0cf24b3f002b32b30e52b32b320f170e2f25f26bcbcf2,0x70f280e0bc0010b31f29020020010101010e1f2af3ef3ff2bf18bcbcf2cb3f012b32b3b32b32f0dbcbcf190e3b30ef20b32b32b32b32f2dc2c2f1a112011202e,0x112121212112112b0e0b1cec2c2b1b8c2c2b1d9c40c40c2c22e0b32b32b3b32c4b32e0b0e022f0ec4c4f0fb1b0c2b0b1f1bb1c4b0c40ef604c9525f2e42d655d,0x10f170e1f0ed1f39d10e1c504f105b04b05f2f0e3c5f1c5f3950e98c52e1c5f300e1c508b8b7b08b0b7f310edf032520f250e1f0f2b720c50e2b75b750f320e1,0x9e1b5190b5190b59b59b69b69b5cb9b0c69b1ce92b7f3392d09b79f26f0d9b6f2d9b19b09b0e0b1f10b60b60b7f34b8e0f1cb6b6b7b0c6b0e0b8b8b1b0b0b651,0xa0a0b815b8a2a2b8f115b0b05b850505f35b8b8c6ae1b5a5ab5a5ab5ab0af08a5af27f19a5f1aab1f1bab0c6a5e1b8b85b0b0b8b0b1f1d5b0c650ef80f04b4d7,0xb44d9727f40b420f280e1b177b44f107f367f374b80e2f32b17c67b1f1d0b00e5b000]) c l6 n6
  have n7:14=s40_d_7.length:=rfl
  have l8:=lSF2 s40_d_8 14 s40_x_7 (dH s40_P 39 66 [0xb30b30c80ca0e2cb0c60ccb3dbb3cdd400c9b3dcb3c6b3c300ddcec6c6dedf0c60]) c l7 n7
  exact lSr2 s40_B l8

def s41_T:=0x1ab01ab01ab01ab0
def s41_R:=[0,1,2,3]
def s41_E:=[(0,6,7),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s41_B:bOK s41_T s41_R s41_E=true:=by decide +kernel
def s41_Z:=[(13107,4,[2,0,3],false),(52428,4,[0,2,3],false),(65280,4,[0,1,2],false),(43605,4,[0,1,2],false),(61680,3,[3,1,0],true)]
def s41_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,1,2)]),(1,[(0,0,1),(0,0,2)]),(1,[]),(1,[(0,0,1)]),(2,[]),(3,[]),(1,[(0,0,2)]),(0,[]),(4,[])]
def s41_t:Tb:=(s41_C.map (mC true s41_Z),[],[[]],[4,5,7,9,11,12],[0,1,2,3,6,8,10,13,14,15])
def s41_PM:=[16,32,128,512,2048,4096]
def s41_QM:=[1,2,4,8,64,256,1024,8192,16384,32768]
def s41_C16:=t16 s41_t.cuts
def s41_K16:=t16 (s41_t.kws.map mK)
def s41_P:=[[0,4,2,9,10,6,7,8,1,3,5,11]]
def s41_d_3:=[ym::y6::qR,y0r::y6::qR]
def s41_x_3:=t16 s41_d_3
def s41_d_4:=[ym::q2,y0r::q2,y6::qg]
def s41_x_4:=t16 s41_d_4
def s41_d_5:=[q2]
set_option maxHeartbeats 0 in
theorem s41_L:Lw true s41_R s41_T 6:=by
  have z:∀ s∈s41_Z,SP true s41_R s41_T s:=zS 0 s41_B s2_B s2_L (zS 2 s41_B s11_B s11_L (zS 8 s41_B s1_B s1_L (zE 0 3 s41_B s1_B s1_L (zS 4 s41_B s8_B s8_L (zN)))))
  have tp:TP true s41_R s41_T s41_t:=mTP2 z
  have c:=mDC2 s41_B tp 9 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s41_PM s41_QM s41_C16 s41_K16
  have l3:=lSF2 s41_d_3 0 [] (dH s41_P 3 3 [128]) c (LN0 true s41_T 2)
  have n3:2=s41_d_3.length:=rfl
  have l4:=lSF2 s41_d_4 2 s41_x_3 (dH s41_P 21 22 [0x2039021a41150050e03405]) c l3 n3
  have n4:3=s41_d_4.length:=rfl
  have l5:=lSF2 s41_d_5 3 s41_x_4 (dH s41_P 25 29 [0x2e00637741b01e106202202021e1]) c l4 n4
  exact lSr2 s41_B l5

def s42_T:=0xbf8fb880bf8fb88
def s42_R:=[0,1,2,3,4]
def s42_E:=[(0,2,3),(1,1,3),(2,10,14),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s42_B:bOK s42_T s42_R s42_E=true:=by decide +kernel
def s42_Z:=[(3233857728,4,[0,3,4],false),(572662306,4,[3,2,4],false),(3855,3,[0,3,1],false),(2694881440,4,[1,3,4],false),(1431633920,4,[2,1,3],false),(1431655765,6,[2,1,3,4],false),(3435973836,6,[0,2,3,4],false),(4294901760,6,[0,1,2,3],false)]
def s42_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(0,1,2)]),(2,[]),(1,[]),(3,[]),(4,[]),(5,[(0,0,3)]),(5,[]),(6,[]),(7,[])]
def s42_t:Tb:=(s42_C.map (mC true s42_Z),[],[[]],[3,7,8,9,11,12,13,14,15,19,20,21,22,23,24,25,27],[0,1,2,4,5,6,10,16,17,18,26,28,29,30,31])
def s42_PM:=[8,128,256,512,2048,4096,8192,16384,32768,524288,1048576,2097152,4194304,8388608,16777216,33554432,134217728]
def s42_QM:=[1,2,4,16,32,64,1024,65536,131072,262144,67108864,268435456,536870912,1073741824,2147483648]
def s42_C16:=t16 s42_t.cuts
def s42_K16:=t16 (s42_t.kws.map mK)
def s42_P:=[[0,2,1,3,5,4,9,10,11,12,6,13,7,8]]
def s42_d_5:=[y4::q2E,y4L::y4::yu::qa,q1h,y1d::qP]
def s42_x_5:=t16 s42_d_5
def s42_d_6:=[q2v,yO::qd,qP]
def s42_x_6:=t16 s42_d_6
def s42_d_7:=[qd]
set_option maxHeartbeats 0 in
theorem s42_L:Lw true s42_R s42_T 8:=by
  have z:∀ s∈s42_Z,SP true s42_R s42_T s:=zS 6 s42_B s4_B s4_L (zS 1 s42_B s2_B s2_L (zS 0 s42_B s8_B s8_L (zS 5 s42_B s4_B s4_L (zS 16 s42_B s1_B s1_L (zS 0 s42_B s41_B s41_L (zS 2 s42_B s38_B s38_L (zS 16 s42_B s9_B s9_L (zN))))))))
  have tp:TP true s42_R s42_T s42_t:=mTP2 z
  have c:=mDC2 s42_B tp 10 32767 17 15 32768 (oL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) s42_PM s42_QM s42_C16 s42_K16
  have l5:=lSF2 s42_d_5 0 [] (dH s42_P 43 45 [0x21212110e0120100110011220020210210101e00101]) c (LN0 true s42_T 4)
  have n5:4=s42_d_5.length:=rfl
  have l6:=lSF2 s42_d_6 4 s42_x_5 (dH s42_P 74 88 [0x121351420e2130e010e01e100100170012250e110e01e10e110e81255a20e2252520e180e940191b0070e1]) c l5 n5
  have n6:3=s42_d_6.length:=rfl
  have l7:=lSF2 s42_d_7 3 s42_x_6 (dH s42_P 42 45 [0x3b1003b25003434343430e13030303070806904606446]) c l6 n6
  exact lSr2 s42_B l7

def s43_T:=0xaf8fa880af8fa88
def s43_R:=[0,1,2,3,4]
def s43_E:=[(0,2,3),(1,1,3),(2,8,12),(3,1,9),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s43_B:bOK s43_T s43_R s43_E=true:=by decide +kernel
def s43_Z:=[(3435973836,6,[0,2,3,4],false),(2694881440,4,[1,3,4],false),(286331153,4,[2,3,4],false),(3422604288,3,[0,2,4],false),(2863267840,4,[1,2,3],false),(858993459,6,[0,2,3,4],false),(65535,4,[0,3,2,1],false)]
def s43_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,1,2),(0,1,3),(2,0,5),(1,6,4)]),(1,[]),(0,[(0,1,2),(2,0,4),(0,1,3)]),(0,[(0,1,2),(0,1,3),(2,0,5)]),(0,[(0,1,2),(2,0,4)]),(2,[]),(0,[(0,1,2),(0,1,3)]),(3,[]),(4,[]),(5,[(0,1,2),(0,1,3)]),(5,[(0,1,3),(2,0,4)]),(0,[(0,1,3),(2,0,4)]),(2,[(0,0,2)]),(6,[]),(0,[(0,1,2)]),(5,[(0,1,2)]),(0,[(2,1,2)]),(0,[(0,1,3)]),(5,[(0,1,3)]),(0,[(2,1,3)]),(5,[(2,1,3)]),(0,[(0,2,3)]),(5,[(0,2,3)]),(5,[]),(0,[])]
def s43_t:Tb:=(s43_C.map (mC true s43_Z),[],[[]],[3,7,9,11,12,13,14,15,19,20,21,22,23,25,27],[0,1,2,4,5,6,8,10,16,17,18,24,26,28,29,30,31])
def s43_PM:=[8,128,512,2048,4096,8192,16384,32768,524288,1048576,2097152,4194304,8388608,33554432,134217728]
def s43_QM:=[1,2,4,16,32,64,256,1024,65536,131072,262144,16777216,67108864,268435456,536870912,1073741824,2147483648]
def s43_C16:=t16 s43_t.cuts
def s43_K16:=t16 (s43_t.kws.map mK)
def s43_P:=[[1,8,5,7,13,4,6,9,14,2,25,26,27,19,28,10],[11,17,18,15,29,30,31,23,24,0,3,12,16,20,21,22],[32,33]]
def s43_d_3:=[[y3,yu,y76,y2]]
def s43_x_3:=t16 s43_d_3
def s43_d_4:=[y0l::q2E,y4N::q2E,[y4,y3,ya,yu,y1X],[y1d,y4,y3,ya,yu]]
def s43_x_4:=t16 s43_d_4
def s43_d_5:=[y0l::qI,q3w,y4::q2E,y1d::qd,y4N::y3::yu::qa,q1h,y1d::qP,yG::qd,q2D]
def s43_x_5:=t16 s43_d_5
def s43_d_6:=[q2v,yO::qd,q05,qP,y4B::q2,q2a,yc::qd]
def s43_x_6:=t16 s43_d_6
def s43_d_7:=[qd]
set_option maxHeartbeats 0 in
theorem s43_L:Lw true s43_R s43_T 8:=by
  have z:∀ s∈s43_Z,SP true s43_R s43_T s:=zS 2 s43_B s38_B s38_L (zS 5 s43_B s4_B s4_L (zS 0 s43_B s11_B s11_L (zS 10 s43_B s7_B s7_L (zS 17 s43_B s4_B s4_L (zS 0 s43_B s35_B s35_L (zS 0 s43_B s22_B s22_L (zN)))))))
  have tp:TP true s43_R s43_T s43_t:=mTP2 z
  have c:=mDC2 s43_B tp 25 131071 15 17 131072 (oL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) s43_PM s43_QM s43_C16 s43_K16
  have l3:=lSF2 s43_d_3 0 [] (dH s43_P 1 2 [190]) c (LN0 true s43_T 2)
  have n3:1=s43_d_3.length:=rfl
  have l4:=lSF2 s43_d_4 1 s43_x_3 (dH s43_P 6 7 [10141593]) c l3 n3
  have n4:4=s43_d_4.length:=rfl
  have l5:=lSF2 s43_d_5 4 s43_x_4 (dH s43_P 63 78 [0x525a06310e2a00b0006767966791100b1b3520b4b50e0c0b5b4b5b410b00674b1106710b30404]) c l4 n4
  have n5:9=s43_d_5.length:=rfl
  have l6:=lSF2 s43_d_6 9 s43_x_5 (dH s43_P 187 109 [0xe4a20e025882b825588b8530e0411400300b0b10e3255230e031340e133c13e00e9420e425482425b6b7761610433b300b00e111041140e7b90e876b67b760e,0x176b67b760104ba4bb0b10e51e10101e10ef00b2e1c2b20e111202025482425c3c440c5041e03e011320022552300c63e0113e0413e01]) c l5 n5
  have n6:7=s43_d_6.length:=rfl
  have l7:=lSF2 s43_d_7 7 s43_x_6 (dH s43_P 43 54 [0x2bc02bd0e220202020200828bd2bc82128a0b00b1b301b90ba11bb]) c l6 n6
  exact lSr2 s43_B l7

def s44_T:=0x1aa01aa01aa01aa0
def s44_R:=[0,1,2,3]
def s44_E:=[(0,4,5),(1,12,14),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s44_B:bOK s44_T s44_R s44_E=true:=by decide +kernel
def s44_Z:=[(52428,4,[0,2,3],false),(61680,4,[0,1,3],false),(65280,4,[0,1,2],false),(13107,5,[0,2,3],false)]
def s44_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,0,1),(0,0,2)]),(1,[(0,1,2),(1,0,3)]),(2,[(0,1,2),(1,0,3)]),(1,[]),(1,[(1,0,1)]),(0,[(2,0,1)]),(0,[(0,0,1)]),(1,[(2,1,0),(3,3,2)]),(2,[(1,0,1)]),(0,[(2,0,2)]),(2,[(2,1,0),(3,3,2)]),(3,[(1,1,0),(0,3,2)]),(3,[(1,2,0),(0,3,1)]),(3,[(2,0,1)]),(3,[(2,0,2)]),(0,[(0,0,2)]),(3,[(0,0,1)]),(1,[(3,0,1)]),(3,[(0,0,2)]),(2,[(3,0,1)]),(3,[(1,1,0)]),(1,[(0,1,2)]),(3,[(1,2,0)]),(2,[(0,1,2)]),(2,[(3,1,2)]),(0,[]),(3,[(3,0,1)]),(2,[]),(3,[(3,0,2)]),(1,[(3,1,2)]),(3,[(0,1,2)]),(3,[])]
def s44_t:Tb:=(s44_C.map (mC true s44_Z),[],[[]],[5,7,9,11,12],[0,1,2,3,4,6,8,10,13,14,15])
def s44_PM:=[32,128,512,2048,4096]
def s44_QM:=[1,2,4,8,16,64,256,1024,8192,16384,32768]
def s44_C16:=t16 s44_t.cuts
def s44_K16:=t16 (s44_t.kws.map mK)
def s44_P:=[[3,5,8,11,13,25,27,6,4,15,7,0,32,33,34,36],[40,41,42,38,43,44,10,35,39,45,46,47,18,56,37,17],[49,51,19,57,1,16,50,53,21,23,24,52,54,55,58,59],[62,26,28,31,2,48,60,61,63,64,65,66,67,29,30,9],[12,14,20,22,68,69]]
def s44_d_1:=[[y3F,y77],[y3G,y78]]
def s44_x_1:=t16 s44_d_1
def s44_d_2:=[[y1h,y05,y2],[y2T,y0,y05],[ym,y4O,y2],[y6,y4P,y0],[y4Q,ym,y2],[ym,y4,y1D],[ym,y1D,y1p],[ym,y1D,y2],[ym,y1D],[y3F,ym,y1p],[y4R,y6,y0],[y6,y4,y1E],[y6,y1E,y1F],[y6,y1E,y0],[y6,y1E],[y3G,y6,y1F]]
def s44_x_2:=t16 s44_d_2
def s44_d_3:=[[y0r,y4,y1h,y2],[yq,y4,y2T,y0],y4::y4h::qa,y79::q1g,[y4,y1h,ya,y2],y7a::q1g,[y4,y2T,ya,y0],[y0w,y0,y05,y2],y0l::y0w::qa,[yY,ym,y6,y2],[y10,ym,y6,y0],[ym,y6,y3,ya],[yY,yq,ym,y2],[ym,y4,y1p,y2],[ym,y1p,y2],[ym,y4,y3u,y2],y4::y4P::qa,[y10,y4,y2N,y0],[y10,y0r,y6,y0],y4R::q1g,y4::y4O::qa,[y6,y4,y1F,y0],[y6,y1F,y0],[y6,y4,y1O,y0],[yY,y2O,y4,y2],y4Q::q1g,[y4,y1D,y1p,y0],y4::y1D::qa,[y4,y1D,y0],[y3F,y4,y1p,y0],y4::y7b::qa,[y4,y1E,y1F,y2],y4::y1E::qa,[y4,y1E,y2],[y3G,y4,y1F,y2],y4::y7c::qa]
def s44_x_3:=t16 s44_d_3
def s44_d_4:=[ym::q22,y0r::q22,y6::q22,yq::q22,y4::y1h::qa,y4::y2T::qa,y4::y0w::ya::qa,ym::q0v,y0r::ym::q1j,y0Z::q2,y2F::q2,ym::y6::qk,yq::ym::qk,[yY,ym,y4,y2],y10::ym::q1g,ym::y4::q11,y7d::y0r::q1g,y1o::q2,y4::y2N::qk,y0r::y6::qk,y0r::yq::qk,y10::y0r::q1g,y6::q3r,yx::q2,yq::y6::qg,yY::y6::q1g,[y10,y6,y4,y0],y6::qr,y7e::yq::q1g,y2O::q2,yY::yq::q1g,y4::y1p::qa,y4::y3u::qa,y4::y1F::qa,y4::y1O::qa,[y4,y3,y0,y05,y2],y0l::q2,y48::y4::ya::qa]
def s44_x_4:=t16 s44_d_4
def s44_d_5:=[q22,ym::q2,y0r::q2,y6::q2,yq::q2,yY::q1g,y10::q1g,q01]
def s44_x_5:=t16 s44_d_5
def s44_d_6:=[q2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s44_L:Lw true s44_R s44_T 7:=by
  have z:∀ s∈s44_Z,SP true s44_R s44_T s:=zS 2 s44_B s11_B s11_L (zS 4 s44_B s1_B s1_L (zS 8 s44_B s1_B s1_L (zS 0 s44_B s16_B s16_L (zN))))
  have tp:TP true s44_R s44_T s44_t:=mTP2 z
  have c:=mDC2 s44_B tp 32 2047 5 11 2048 17600780175361 0x7fffffffffffff s44_PM s44_QM s44_C16 s44_K16
  have l1:=lSF2 s44_d_1 0 [] (dH s44_P 0 0 []) c (LN0 true s44_T 0)
  have n1:2=s44_d_1.length:=rfl
  have l2:=lSF2 s44_d_2 2 s44_x_1 (dH s44_P 10 20 [0xb0b0c9b0b0b1d9b0b0b2]) c l1 n1
  have n2:16=s44_d_2.length:=rfl
  have l3:=lSF2 s44_d_3 16 s44_x_2 (dH s44_P 71 126 [0xc9b1b2b1c9b2b3b0bcb00b0b48c381b8bdb5b6b4b4bc7ab77ab7b3a2b92f04babebfc0b7b7bbbbab4b83abdc3ab5ae0b6bbc9baf05bbbeb9bbbfbbbb7c0ad9]) c l2 n2
  have n3:36=s44_d_3.length:=rfl
  have l4:=lSF2 s44_d_4 36 s44_x_3 (dH s44_P 197 41 [0x4738b1f06931b2838b118b3bcb48232b2b3c311b82bdb5b31b4b88370713310b6b7b9ba7ca47e0bebf7e0c000b6bada17b722b973c4b173113c5cb0201c62c5c,0xb393109d019b64c14939ccd19e0d222b7cb00b993c7b2913c21c80c2ba81bec4bfc4c4f0744c43d3d4dbdcc8d5c8c0cd3411cdcd11ccc7d1c7c7dddedff00c6f,0x844c73f01c6d2ce1134cecebd312013b53cecdcf]) c l3 n3
  have n4:38=s44_d_4.length:=rfl
  have l5:=lSF2 s44_d_5 38 s44_x_4 (dH s44_P 224 71 [0x4e0b188b2b322bc5b488155c31215b8828003bd151ca34b50b622b7b1ca0e0b5b9ba0070becabfc00e0d6341da153b50c522cbb2d6b50e0c6d000d6cc223d115,0x1c134b600d2c26b3c1b9c6622c2c1c8c1996d3d4622d7341db153c500dcc2c1bcd7bad0c2262d7d56615dd15504015cf15de0be0e1c8cfcfd50e115df1551551,0x5f004e0bff02f02cc6d3226e0226b8f03b6f01f09c5c00d463f034131f0a5006620e320]) c l4 n4
  have n5:8=s44_d_5.length:=rfl
  have l6:=lSF2 s44_d_6 8 s44_x_5 (dH s44_P 30 41 [0x45b154d8b200b3bc66b44d8005c34d8545b8bd060]) c l5 n5
  exact lSr2 s44_B l6

def s45_T:=0xbf8fa880bf8fa88
def s45_R:=[0,1,2,3,4]
def s45_E:=[(0,2,3),(1,1,3),(2,8,12),(3,1,9),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s45_B:bOK s45_T s45_R s45_E=true:=by decide +kernel
def s45_Z:=[(252645135,4,[0,3,4,1],false),(252641280,3,[0,3,1],false),(2863267840,4,[1,2,3],false),(2694881440,4,[1,3,4],false),(3422604288,3,[0,2,4],false),(65535,4,[0,3,2,1],false),(3435973836,6,[0,2,3,4],false),(286331153,5,[2,3,4],false),(572662306,4,[3,2,4],false),(1431655765,7,[2,1,3,4],false),(1426085120,4,[2,1,4],false),(4294901760,6,[0,1,2,3],false),(3233857728,4,[0,3,4],false),(858993459,7,[0,3,2,4],false),(2779096485,7,[0,1,3,4],false)]
def s45_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(3,[(1,0,2)]),(5,[]),(6,[(0,1,2),(1,0,4)]),(7,[(0,0,1)]),(8,[]),(3,[(1,0,1)]),(9,[(0,0,2),(1,1,4)]),(6,[(0,1,2)]),(9,[(0,0,3),(3,4,2)]),(6,[(0,1,2),(0,1,3)]),(6,[(0,1,2),(3,1,3)]),(9,[(0,2,3)]),(6,[(0,2,3)]),(7,[(0,1,2)]),(7,[(1,0,1),(0,3,2)]),(10,[]),(6,[(3,1,2),(3,4,3)]),(11,[(3,2,3)]),(11,[(1,2,3)]),(9,[(3,0,2),(0,0,3)]),(12,[]),(13,[(3,2,1),(0,2,3)]),(13,[(0,2,3),(1,0,4)]),(9,[(0,0,3),(1,1,4)]),(13,[(0,2,3),(1,4,1)]),(13,[(0,2,3),(3,4,1)]),(14,[]),(9,[(0,0,2)]),(6,[]),(13,[(0,2,1)]),(11,[]),(13,[(2,2,1)]),(9,[(0,0,3)]),(13,[(0,2,3)]),(13,[(3,1,3)]),(9,[])]
def s45_t:Tb:=(s45_C.map (mC true s45_Z),[],[[]],[3,7,9,11,12,13,14,15,19,20,21,22,23,24,25,27],[0,1,2,4,5,6,8,10,16,17,18,26,28,29,30,31])
def s45_PM:=[8,128,512,2048,4096,8192,16384,32768,524288,1048576,2097152,4194304,8388608,16777216,33554432,134217728]
def s45_QM:=[1,2,4,16,32,64,256,1024,65536,131072,262144,67108864,268435456,536870912,1073741824,2147483648]
def s45_C16:=t16 s45_t.cuts
def s45_K16:=t16 (s45_t.kws.map mK)
def s45_P:=[[3,0,1,2,4,6,8,20,25,12,16,34,13,33,35,43],[17,18,22,7,42,45,46,47,5,41,14,26,44,48,40,9],[31,32,10,15,19,23,28,52,53,59,39,11,21,24,27,29],[30,49,50,36,51,54,37,55,38,56,57,58,60,61,62,63],[64]]
def s45_d_5:=[[y0,y05,y1j,y2,y1],[y4,y3,ya,yu,y8,y2],[yW,y4,y3,yu,y8,y2],yG::yW::q3s,[y0,y2U,y3H,y2,y1],[y3,y0,y2U,y2,y1X,y1],[y1d,y3,y0,y2U,y2,y1],[y1d,y4,y0,y3H,y2,y1]]
def s45_x_5:=t16 s45_d_5
def s45_d_6:=[q37,[y4,ya,y0,y1j,y2,y1],q2C,y13::qd,q3w,yR::q1v,y4::y3::ya::q12,[y4,y3,y0,y2,yj,y1],[y4,y3,y0,y2,yj],q39,q3b,yW::q2B,yW::q2a,[y3,yu,y0,y2U,y2,y1],[y4,yu,y0,y3H,y2,y1],[y4,y3,yu,y0,y2,y1X,y1],y1d::q05,y1d::qd,[y4,y3,yu,y0,y8,y2],y4::y3::y4M::q7,[y4,y3,y0,y8,y2,yh,y1],yG::q2a,yG::qd,q2D]
def s45_x_6:=t16 s45_d_6
def s45_d_7:=[q2v,q3u,yO::qd,yW::qd,q05,yR::qd,q2a,yc::qd]
def s45_x_7:=t16 s45_d_7
def s45_d_8:=[qd]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s45_L:Lw true s45_R s45_T 9:=by
  have z:∀ s∈s45_Z,SP true s45_R s45_T s:=zS 0 s45_B s0_B s0_L (zS 16 s45_B s8_B s8_L (zS 17 s45_B s4_B s4_L (zS 5 s45_B s4_B s4_L (zS 10 s45_B s7_B s7_L (zS 0 s45_B s22_B s22_L (zS 2 s45_B s38_B s38_L (zS 0 s45_B s16_B s16_L (zS 1 s45_B s2_B s2_L (zS 0 s45_B s44_B s44_L (zS 8 s45_B s1_B s1_L (zS 16 s45_B s9_B s9_L (zS 6 s45_B s4_B s4_L (zS 0 s45_B s29_B s29_L (zE 0 2 s45_B s17_B s17_L (zN)))))))))))))))
  have tp:TP true s45_R s45_T s45_t:=mTP2 z
  have c:=mDC2 s45_B tp 41 65535 16 16 65536 (oL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,65535]) s45_PM s45_QM s45_C16 s45_K16
  have l5:=lSF2 s45_d_5 0 [] (dH s45_P 15 16 [0x12330041bd521150]) c (LN0 true s45_T 4)
  have n5:8=s45_d_5.length:=rfl
  have l6:=lSF2 s45_d_6 8 s45_x_5 (dH s45_P 487 64 [0x1b81be61c41b8b81e006101212101e021c71be61d01e1661c71212141e02b8b81313616114196161e1b11252325242122102321e1523131e1201e1bfbf2bf113,0x1e00121e041e02b92e10113232e1c8c820223ab5b613103501b903030e1546454c94701010e2342154740ef404e154c94070e554745223522427121211322024,0x110303005464d151010e0123b1005b7330ca1102020d2008c0b784400b4b70321350c1b471d31bac41c41251e0361bb1bc123110121123521bd1bacb1cb1812b,0xd1e086141c2121812112bd52bb74d411b111050241002bcb1c2d51e05633664461001e00220115e13e155bf53305040547450550b9b42e030224296262881221,0x2012e6505153043155131614161e001312121c11213611461e13101212411272]) c l5 n5
  have n6:24=s45_d_6.length:=rfl
  have l7:=lSF2 s45_d_7 24 s45_x_6 (dH s45_P 537 6 [0x60601603bec566c6a131001606062201699b9b266b0b019100169969962291770e01b423132c100717001ba212bbbc2270ec30e030e54e1060e2984ca40070e9,0x70747400c2d603003b300160313761649194617c60e01723132d770401001704072201001447448d8224170e17121272240e03030e290e060e2c60e03030d90e,0xf2087788b7b780e370cc0e1cd7b77b13b131633dac5b16dba13133013b13b133202301689dcb2c06ddb0191001c08c085282581331b4de717dff002001ba010c,0xc20313205ce22b350023e020e02900262330027002f0120b303032330230303322320028e152252bb020020232035225a3a3a3a35633a633a3a3e2b6b5b6b556,0xb59b6659b6b5b6b553355b4f020f03f0450bc77cd5ce33b353e0577373e057463e176464949464770407f053e057a734373737343e2cf4cf4e25334744753355,7594099]) c l6 n6
  have n7:8=s45_d_7.length:=rfl
  have l8:=lSF2 s45_d_8 8 s45_x_7 (dH s45_P 40 72 [0xab2ab0ac3ac5ac3ac3ab3ac3b0b2b0b2b0b2b0b2b0b2b0b2beb9b4c1bab3b3bbbcb3b3c2]) c l7 n7
  exact lSr2 s45_B l8

def s46_T:=0x8f8f8f808f8f8f8
def s46_R:=[0,1,2,3,4]
def s46_E:=[(0,2,3),(1,1,3),(2,0,4),(3,20,28),(4,12,28)]
set_option maxHeartbeats 0 in
theorem s46_B:bOK s46_T s46_R s46_E=true:=by decide +kernel
def s46_Z:=[(2852170240,3,[1,2,4],false)]
def s46_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s46_t:Tb:=(s46_C.map (mC true s46_Z),[],[[]],[3,4,5,6,7,11,12,13,14,15,19,20,21,22,23,27],[0,1,2,8,9,10,16,17,18,24,25,26,28,29,30,31])
def s46_PM:=[8,16,32,64,128,2048,4096,8192,16384,32768,524288,1048576,2097152,4194304,8388608,134217728]
def s46_QM:=[1,2,4,256,512,1024,65536,131072,262144,16777216,33554432,67108864,268435456,536870912,1073741824,2147483648]
def s46_C16:=t16 s46_t.cuts
def s46_K16:=t16 (s46_t.kws.map mK)
def s46_P:=[[0]]
def s46_d_4:=[qd]
set_option maxHeartbeats 0 in
theorem s46_L:Lw true s46_R s46_T 5:=by
  have z:∀ s∈s46_Z,SP true s46_R s46_T s:=zS 9 s46_B s7_B s7_L (zN)
  have tp:TP true s46_R s46_T s46_t:=mTP2 z
  have c:=mDC2 s46_B tp 1 65535 16 16 65536 (oL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,65535]) s46_PM s46_QM s46_C16 s46_K16
  have l4:=lSF2 s46_d_4 0 [] (dH s46_P 2 2 [0]) c (LN0 true s46_T 3)
  exact lSr2 s46_B l4

def r_T:=0x77f0faf077fcaa00
def r_R:=[0,1,2,3,4,5]
def r_E:=[(0,8,9),(1,16,18),(2,16,20),(3,1,9),(4,2,18),(5,4,36)]
set_option maxHeartbeats 0 in
theorem r_B:bOK r_T r_R r_E=true:=by decide +kernel
def r_Z:=[(0xaaaaaaaaaaaaaaaa,8,[2,5,3,4,1],false),(0xa0a00000a0a0000,4,[3,5,1],false),(0xf00ff00ff00ff00f,9,[2,5,4,1,0],false),(2863267840,4,[2,1,3],false),(3233857728,4,[4,0,3],false),(0xc000c000c000c000,4,[5,0,4],false),(251662080,4,[0,4,1],false),(0x8888888888888888,6,[2,5,3,4],false),(0xcc00cc0000000000,4,[2,0,4],false),(0x808080808080808,4,[3,5,4],false),(0x88008800880088,3,[2,4,5],false),(0x1111111111111111,4,[2,4,3,5],false),(252645135,7,[3,4,1,0],false),(252641280,4,[1,3,0],false),(0xff00ff0000ff00ff,9,[2,3,4,1,0],false),(0xa5a5a5a5a5a5a5a5,9,[5,0,4,3,1],false),(0xf000f0000000000,4,[0,4,1],false),(0xcccc000000000000,3,[2,3,0],false),(0x4444444444444444,4,[4,2,5,3],false),(0x55005500550055,4,[2,4,1,5],false),(0x5555555555555555,6,[4,2,5,3,1],false),(2694881440,4,[3,4,1],false),(0xaaaa5555aaaa5555,8,[2,5,0,3,1],false),(0xc3c3c3c3c3c3c3c3,9,[5,3,1,4,0],false),(0xcccccccc33333333,9,[2,3,4,0,1],false),(0xcccccccccccccccc,8,[2,5,3,4,0],false),(4026593280,4,[0,4,1],false),(0xcc33cc33cc33cc33,8,[2,5,1,4,0],false),(0xc0c0c0c0c0c0c0c,6,[3,5,4,0],false),(2863311530,6,[2,3,4,1],false),(0x44004400440044,3,[2,4,5],false),(0xaa55aa55aa55aa55,8,[2,5,0,4,1],false),(0xc0c00000c0c0000,3,[0,5,3],true),(0x8080808080808080,4,[5,3,4],false),(0x9999999999999999,9,[2,5,3,4,0],false),(0xcccccccc00000000,6,[2,3,0,4],false),(0xc0c0c0c00000000,4,[3,0,4],false),(0xcccc3333cccc3333,8,[2,5,3,1,0],false),(858993459,4,[3,4,2,0],false),(0xaaaa000000000000,3,[2,3,1],false),(0xff0000ffff0000ff,5,[2,5,3,0,1],false)]
def r_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,2,0),(1,2,1),(0,4,3),(3,2,3)]),(1,[]),(2,[(0,4,0),(1,5,2),(0,3,2),(0,5,7),(3,8,6)]),(3,[(1,2,0)]),(1,[(3,0,1)]),(2,[(0,4,0),(1,5,2),(0,3,2),(0,0,6),(1,8,1)]),(4,[(0,1,2)]),(5,[(3,1,0)]),(6,[(0,2,1)]),(2,[(0,4,0),(0,3,2),(0,0,2),(1,7,1),(3,5,8)]),(2,[(0,4,0),(3,5,2),(0,3,2)]),(0,[(0,4,3),(3,5,2),(3,2,3)]),(0,[(3,2,1),(3,4,3),(1,6,5),(2,7,0)]),(1,[(2,2,1)]),(7,[]),(8,[]),(1,[(1,0,1)]),(2,[(0,4,0),(0,3,2),(0,0,2),(1,7,1)]),(2,[(0,4,0),(0,5,2),(0,3,2)]),(7,[(3,2,3)]),(2,[(0,4,0),(0,5,3),(3,6,2),(0,3,2)]),(9,[]),(2,[(0,4,0),(0,5,3),(1,5,2),(0,3,2)]),(2,[(0,4,0),(0,5,3),(0,3,2),(1,5,7)]),(7,[(0,2,3)]),(10,[]),(2,[(0,4,0),(3,5,3),(1,5,2),(0,3,2)]),(2,[(0,4,0),(3,5,2),(1,5,1),(0,3,2)]),(0,[(1,2,0),(3,2,3),(0,4,3)]),(11,[]),(6,[]),(8,[(1,1,0)]),(8,[(3,1,0),(1,3,2)]),(12,[(0,3,0),(0,2,1),(0,0,1)]),(0,[(3,2,3),(1,2,1),(0,4,3)]),(2,[(0,4,0),(1,5,2),(1,5,1),(0,3,2)]),(2,[(0,4,0),(1,5,2),(1,5,1),(0,3,6)]),(2,[(0,4,0),(1,5,2),(0,3,2),(0,5,7)]),(2,[(0,4,0),(1,5,2),(0,3,2),(3,5,7)]),(2,[(0,4,0),(1,5,2),(0,3,2),(0,0,6)]),(12,[(0,3,0),(1,4,1),(0,2,1),(0,0,5)]),(3,[]),(2,[(0,4,0),(1,5,2),(0,3,6),(0,0,2)]),(12,[(0,3,0),(1,4,1),(0,2,5),(0,0,1)]),(2,[(0,4,0),(1,5,2),(0,0,6),(1,7,1)]),(0,[(1,2,0),(3,2,3)]),(0,[(1,2,0),(1,2,1),(3,2,3)]),(12,[(0,3,0),(3,4,1),(0,2,1)]),(12,[(0,3,0),(3,4,1),(0,0,1)]),(2,[(0,4,0),(3,5,2),(1,5,1),(0,0,2)]),(2,[(0,4,0),(3,5,2),(3,5,1),(0,3,2)]),(2,[(0,4,0),(3,5,2),(0,3,2),(1,5,7)]),(2,[(0,4,0),(3,5,2),(0,3,2),(2,5,7)]),(12,[(0,3,0),(3,2,1)]),(2,[(0,4,0),(1,5,1),(0,3,2),(0,0,2)]),(13,[(0,2,1)]),(14,[(0,4,1),(0,3,2),(0,1,2),(1,0,7)]),(15,[(0,1,3),(1,5,0),(0,4,2),(0,3,2)]),(2,[(0,4,0),(1,5,1),(3,2,6),(3,7,3)]),(12,[(0,3,0),(0,0,1)]),(2,[(0,4,0),(0,3,2),(0,5,6),(1,5,6)]),(5,[(1,2,0)]),(8,[(1,0,2)]),(2,[(0,4,0),(0,3,2),(1,2,1),(3,5,7)]),(2,[(0,4,0),(0,0,2),(1,6,1),(3,5,7)]),(16,[(0,2,1)]),(7,[(1,2,3)]),(17,[]),(2,[(0,4,3),(0,4,0),(0,3,2)]),(2,[(0,4,0),(1,5,2),(0,0,2)]),(12,[(0,3,0),(0,2,1)]),(0,[(1,2,0),(1,2,1),(0,4,3)]),(18,[]),(15,[(0,1,3),(1,5,0),(0,3,2)]),(19,[]),(20,[(3,3,0)]),(0,[(1,0,2),(0,5,3),(1,6,1)]),(0,[(0,4,3),(3,2,3)]),(0,[(0,4,3),(0,5,2)]),(14,[(0,4,1),(3,5,2),(0,3,2)]),(0,[(0,4,3),(1,5,2),(3,2,3)]),(2,[(0,4,0),(1,5,1),(0,3,2)]),(21,[]),(4,[]),(20,[(1,1,3)]),(22,[(0,4,2),(3,5,3)]),(21,[(0,2,1)]),(0,[(0,4,3),(2,5,2)]),(2,[(0,4,0),(0,3,2),(0,4,6)]),(2,[(0,4,0),(0,3,2),(2,4,6)]),(2,[(0,4,0),(0,3,2),(0,0,2)]),(14,[(0,4,1),(0,3,2),(0,1,2)]),(2,[(0,4,0),(0,5,2)]),(15,[(0,1,3),(0,3,2),(1,2,0)]),(15,[(0,1,3),(0,3,2),(2,2,0)]),(2,[(0,4,0),(0,5,3),(3,6,2)]),(23,[(0,4,1),(0,5,2),(3,6,3),(0,1,3)]),(24,[(0,3,1),(0,5,4),(3,6,2),(0,1,2)]),(2,[(0,4,0),(0,5,3),(1,5,2)]),(2,[(0,4,0),(0,5,3),(0,3,2)]),(5,[]),(2,[(0,4,0),(3,5,3),(0,6,2)]),(25,[(0,4,2),(1,5,3)]),(2,[(0,4,0),(3,5,3),(1,5,2)]),(2,[(0,4,0),(3,5,3),(0,3,2)]),(2,[(0,4,0),(1,5,2),(0,3,2)]),(2,[(0,4,0),(1,5,2),(0,3,6)]),(2,[(0,4,0),(3,5,2),(1,5,1)]),(2,[(0,4,0),(3,5,2),(2,0,2)]),(2,[(0,4,0),(1,5,1),(2,0,2)]),(2,[(0,4,0),(0,3,2),(3,6,0)]),(0,[(0,4,3),(1,0,2)]),(12,[(0,3,0)]),(26,[(0,2,1)]),(2,[(0,4,0),(0,3,2),(0,6,0)]),(14,[(0,4,1),(1,5,0),(0,3,2)]),(2,[(0,4,0),(0,0,2),(1,6,1)]),(24,[(0,3,1),(1,5,0),(0,1,2)]),(26,[]),(22,[(0,2,3),(1,5,0)]),(8,[(3,1,0)]),(12,[(0,3,0),(3,4,1)]),(12,[(0,3,0),(0,4,1)]),(0,[(3,2,3),(1,2,1)]),(22,[(0,2,3),(3,5,2)]),(0,[(1,2,1),(0,4,3)]),(2,[(0,4,0),(1,5,2),(1,5,1)]),(14,[(0,4,1),(1,5,2),(0,3,2)]),(14,[(0,4,1),(1,5,2),(0,3,6)]),(2,[(0,4,0),(1,5,2),(0,0,6)]),(2,[(0,4,0),(3,5,2),(3,6,3)]),(2,[(0,4,0),(3,5,2),(3,5,1)]),(25,[(0,4,2),(0,2,3)]),(2,[(0,4,0),(3,5,2),(2,3,2)]),(2,[(0,4,0),(3,5,2),(3,3,2)]),(2,[(0,4,0),(3,5,2),(0,0,2)]),(23,[(0,4,1),(3,5,3),(0,1,3)]),(24,[(0,3,1),(3,5,2),(0,1,2)]),(2,[(0,4,0),(1,5,1),(2,3,2)]),(2,[(0,4,0),(1,5,1),(3,3,2)]),(2,[(0,4,0),(1,5,1),(3,5,0)]),(2,[(0,4,0),(1,5,1),(0,0,2)]),(23,[(0,4,1),(1,5,0),(0,1,3)]),(5,[(1,1,0)]),(14,[(0,4,1),(0,1,2),(1,0,6)]),(2,[(0,4,0),(1,5,1),(3,2,6)]),(2,[(0,4,0),(3,5,1),(0,3,2)]),(25,[(0,4,2),(3,5,1)]),(2,[(0,4,0),(0,3,2),(1,5,6)]),(2,[(0,4,0),(0,3,2),(0,5,6)]),(2,[(0,4,0),(0,3,2),(2,5,6)]),(2,[(0,4,0),(0,3,2),(3,5,6)]),(27,[(0,4,2),(0,2,3)]),(12,[(0,3,0),(0,2,1),(3,5,0)]),(2,[(0,4,0),(0,3,2),(1,6,1)]),(28,[(0,3,0)]),(15,[(0,1,3),(0,4,2),(0,3,2)]),(2,[(0,4,0),(0,3,2),(1,2,1)]),(2,[(0,4,0),(0,3,2),(2,2,1)]),(2,[(0,4,0),(2,3,2),(1,6,5)]),(23,[(0,4,1),(0,1,3),(1,6,0)]),(2,[(0,4,0),(2,0,2)]),(2,[(0,4,0),(2,0,2),(3,6,3)]),(24,[(0,3,1),(0,1,2),(0,4,6),(1,0,6)]),(29,[(2,0,1)]),(24,[(0,3,1),(0,1,2),(1,0,6)]),(2,[(0,4,0),(1,2,1),(3,5,6)]),(30,[]),(27,[(1,4,3),(0,2,5)]),(2,[(0,3,2),(0,5,0)]),(14,[(0,3,2),(0,5,1)]),(7,[(1,3,0),(2,4,1)]),(12,[(0,2,1),(0,0,1)]),(31,[(3,2,3),(0,4,3)]),(32,[]),(2,[(0,3,2),(0,0,2),(1,6,1)]),(14,[(0,3,2),(0,1,2),(1,0,6)]),(12,[(3,2,1),(0,0,1)]),(12,[(0,0,1)]),(20,[]),(23,[(0,4,2),(0,5,1),(3,6,3)]),(27,[(0,4,2),(3,5,3)]),(24,[(0,3,4),(0,5,1),(3,6,2)]),(23,[(0,4,2),(0,5,3),(3,6,1)]),(0,[(0,4,3),(3,5,2)]),(24,[(0,3,4),(0,5,2),(3,6,1)]),(27,[(0,4,2),(1,5,3)]),(22,[(0,2,4)]),(33,[]),(23,[(0,4,2),(0,4,1),(0,1,3)]),(24,[(0,3,4),(0,3,1),(0,1,2)]),(23,[(0,4,2),(2,4,3),(3,6,1)]),(24,[(0,3,4),(2,3,2),(3,6,1)]),(34,[(0,2,3),(2,4,5)]),(35,[]),(0,[(0,4,3),(1,5,2)]),(25,[(0,4,2)]),(34,[(0,4,2),(1,5,0),(1,5,1)]),(0,[(1,2,0),(1,2,1)]),(16,[]),(36,[]),(37,[(0,4,2)]),(22,[(0,2,3)]),(2,[(0,4,0),(3,5,2)]),(0,[(3,2,3)]),(25,[(0,4,2),(3,5,3)]),(31,[(0,4,3)]),(14,[(0,4,1),(3,5,2)]),(31,[(1,2,1),(3,4,3)]),(2,[(0,4,0),(1,5,1)]),(0,[(1,2,1),(0,3,5)]),(2,[(0,4,0),(0,4,2)]),(2,[(0,4,0),(2,4,2),(3,6,3)]),(22,[(2,2,3)]),(0,[(0,4,3)]),(0,[(0,2,3)]),(38,[]),(15,[(0,4,2),(3,5,3)]),(12,[(0,2,1),(3,4,0)]),(15,[(0,4,2),(1,5,0)]),(2,[(0,3,2),(0,0,2)]),(14,[(0,3,2),(0,1,2)]),(31,[(0,4,3),(0,2,3)]),(2,[(0,4,0),(0,3,2)]),(14,[(0,4,1),(0,3,2)]),(2,[(0,4,0),(0,0,2)]),(14,[(0,4,1),(0,1,2)]),(0,[(0,2,3),(1,5,1)]),(2,[(2,0,2),(3,5,3)]),(14,[(2,1,2),(3,5,3)]),(23,[(0,4,1),(0,5,2),(3,6,3)]),(24,[(0,3,1),(0,5,4),(3,6,2)]),(23,[(0,4,1),(0,5,2),(1,5,3)]),(24,[(0,3,1),(0,5,4),(1,5,2)]),(23,[(0,4,1),(0,5,2),(0,1,3)]),(24,[(0,3,1),(0,5,4),(0,1,2)]),(2,[(0,4,0),(0,5,3)]),(2,[(0,4,0),(3,5,3)]),(2,[(0,4,0),(1,5,2)]),(0,[(1,0,2)]),(14,[(0,4,1),(1,5,0)]),(24,[(0,3,1),(1,5,0)]),(0,[(3,2,0)]),(2,[(0,4,0),(0,5,2),(1,5,2)]),(29,[]),(0,[(1,2,1)]),(14,[(0,4,1),(1,5,2)]),(23,[(0,4,1),(1,5,3),(0,1,3)]),(24,[(0,3,1),(1,5,2),(0,1,2)]),(2,[(0,4,0),(2,5,2),(3,6,3)]),(23,[(0,4,1),(3,5,3)]),(24,[(0,3,1),(3,5,2)]),(23,[(0,4,1),(1,5,0)]),(2,[(0,4,0),(3,5,1)]),(23,[(0,4,1),(0,2,3),(0,1,3)]),(24,[(0,3,1),(0,4,2),(0,1,2)]),(2,[(0,4,0),(2,3,2)]),(2,[(0,4,0),(3,3,2)]),(27,[(0,4,2)]),(2,[(0,4,0),(3,5,0)]),(12,[(0,3,0),(3,4,0)]),(23,[(0,4,1),(0,1,3)]),(23,[(0,4,1),(0,5,2)]),(23,[(0,4,1),(0,1,3),(0,2,6)]),(24,[(0,3,1),(0,1,2),(0,4,6)]),(15,[(0,1,3),(0,3,2)]),(24,[(0,3,1),(0,1,2)]),(2,[(0,4,0),(1,2,1)]),(2,[(0,4,0),(2,2,1)]),(24,[(0,3,1),(0,5,4)]),(2,[(2,4,0),(0,3,2)]),(23,[(3,4,1),(0,2,3)]),(24,[(3,3,1),(0,4,2)]),(2,[(3,4,0),(0,3,2)]),(14,[(3,4,1),(0,3,2)]),(37,[(2,3,2)]),(2,[(2,4,2),(3,5,3)]),(14,[(2,4,2),(3,5,3)]),(28,[]),(31,[(1,2,3)]),(27,[(0,2,3)]),(25,[(0,2,3)]),(23,[(0,2,3),(2,4,5),(3,6,1)]),(24,[(0,4,2),(2,3,5),(3,6,1)]),(27,[(2,2,3)]),(31,[(0,2,3)]),(12,[(0,2,1),(0,4,0)]),(35,[(0,2,3)]),(2,[(0,3,2),(0,4,5)]),(14,[(0,3,2),(0,4,5)]),(7,[(1,2,1)]),(27,[(2,4,3),(3,5,2)]),(2,[(0,3,2),(2,4,5)]),(12,[(0,2,1)]),(23,[(0,2,3),(3,5,1)]),(28,[(0,2,0)]),(14,[(0,3,2),(3,0,2)]),(23,[(0,2,3),(2,1,3)]),(23,[(0,2,3),(1,3,0)]),(23,[(0,2,3),(2,3,0)]),(27,[(0,2,3),(3,5,2)]),(2,[(0,3,2),(3,5,0)]),(2,[(0,3,2),(1,5,1)]),(15,[(0,4,2),(0,3,2)]),(2,[(0,3,2),(1,2,1)]),(2,[(0,3,2),(2,2,1)]),(39,[]),(15,[(2,3,2),(3,5,4)]),(2,[(0,0,2),(1,5,1)]),(23,[(0,1,3),(1,5,0)]),(14,[(0,1,2),(1,0,5)]),(24,[(0,1,2),(0,4,5),(1,0,5)]),(23,[(0,1,3),(0,2,5),(1,5,0)]),(24,[(0,1,2),(1,0,5)]),(40,[]),(15,[]),(23,[(0,4,2),(0,5,3)]),(24,[(0,3,4),(0,5,2)]),(23,[(0,4,2),(0,4,1)]),(24,[(0,3,4),(0,3,1)]),(23,[(0,4,2),(2,4,3)]),(24,[(0,3,4),(2,3,2)]),(23,[(0,4,2),(0,1,3)]),(24,[(0,3,4),(0,1,2)]),(22,[]),(37,[]),(31,[]),(12,[(0,3,0),(0,3,1)]),(2,[(0,4,0),(2,4,2)]),(12,[(0,2,0)]),(15,[(0,4,2)]),(14,[(0,3,2)]),(15,[(0,1,3),(0,4,2)]),(2,[(2,3,2)]),(15,[(3,4,2)]),(12,[(3,2,1)]),(14,[(1,0,2)]),(23,[(0,4,1)]),(2,[(0,4,0)]),(14,[(3,0,2)]),(15,[(0,3,2)]),(14,[(0,1,2)]),(14,[(0,4,1)]),(2,[(2,0,2)]),(14,[(2,1,2)]),(15,[(1,2,0)]),(24,[(0,3,1)]),(15,[(2,2,0)]),(12,[(0,3,0),(0,4,2)]),(12,[(0,3,0),(3,4,2)]),(23,[(0,4,1),(1,5,3)]),(24,[(0,3,1),(1,5,2)]),(2,[(0,4,0),(2,5,2)]),(23,[(0,4,1),(0,2,3)]),(24,[(0,3,1),(0,4,2)]),(2,[(3,4,0)]),(2,[(2,4,0)]),(12,[(3,3,0),(0,2,1)]),(23,[(3,4,1)]),(12,[(3,3,0)]),(14,[(3,4,1)]),(24,[(3,3,1)]),(2,[(0,4,2)]),(14,[(0,4,2)]),(23,[(2,4,3),(3,5,2)]),(24,[(2,3,2),(3,5,4)]),(12,[(2,3,1),(3,4,2)]),(23,[(2,4,3),(3,5,1)]),(24,[(2,3,2),(3,5,1)]),(12,[(2,3,1),(3,4,0)]),(2,[(2,4,2)]),(14,[(2,4,2)]),(25,[(2,2,3)]),(23,[(0,2,1),(0,5,3)]),(24,[(0,4,1),(0,5,2)]),(23,[(0,2,3)]),(27,[]),(23,[(0,2,3),(2,4,5)]),(24,[(0,4,2),(2,3,5)]),(24,[(0,4,2),(3,5,1)]),(23,[(0,2,3),(0,1,3)]),(24,[(0,4,2),(0,1,2)]),(2,[(0,3,2)]),(12,[(0,2,1),(0,3,4)]),(24,[(0,4,2)]),(15,[(2,4,2)]),(2,[(3,3,2)]),(12,[]),(15,[(2,3,2)]),(23,[(2,2,3)]),(2,[(0,0,2)]),(23,[(0,1,3)]),(12,[(0,0,1),(2,3,4)]),(23,[(0,1,3),(0,2,5)]),(24,[(0,1,2),(0,4,5)]),(24,[(0,1,2)]),(2,[(1,2,1)]),(2,[(2,2,1)]),(23,[(2,1,3),(3,5,2)]),(24,[(2,1,2),(3,5,4)]),(12,[(2,0,1),(3,4,2)]),(23,[(0,4,2)]),(24,[(0,3,4)]),(14,[]),(0,[]),(15,[(0,1,3)]),(23,[(0,4,3)]),(24,[(0,3,2)]),(12,[(0,3,1)]),(25,[]),(23,[(2,4,3)]),(24,[(2,3,2)]),(12,[(2,3,1)]),(23,[]),(23,[(0,2,1)]),(24,[(0,4,1)]),(2,[]),(23,[(2,1,3)]),(24,[(2,1,2)]),(12,[(2,0,1)]),(24,[])]
def r_t:Tb:=(r_C.map (mC true r_Z),[],[[]],[9,11,13,15,18,19,20,21,22,23,24,25,26,28,29,30,36,37,38,39,41,43,44,45,46,47,52,53,54,55,56,57,58,60,61,62],[0,1,2,3,4,5,6,7,8,10,12,14,16,17,27,31,32,33,34,35,40,42,48,49,50,51,59,63])
def r_PM:=[512,2048,8192,32768,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,268435456,536870912,1073741824,68719476736,137438953472,274877906944,549755813888,2199023255552,8796093022208,17592186044416,35184372088832,70368744177664,0x800000000000,4503599627370496,9007199254740992,0x40000000000000,0x80000000000000,72057594037927936,0x200000000000000,0x400000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000]
def r_QM:=[1,2,4,8,16,32,64,128,256,1024,4096,16384,65536,131072,134217728,2147483648,4294967296,8589934592,17179869184,34359738368,1099511627776,4398046511104,281474976710656,562949953421312,0x4000000000000,0x8000000000000,0x800000000000000,0x8000000000000000]
def r_C16:=t16 r_t.cuts
def r_K16:=t16 (r_t.kws.map mK)
def r_P:=[[1,15,25,29,6,7,14,8,3,41,30,100,179,67,82,112],[16,59,24,83,194,74,31,70,21,19,10,62,178,75,118,33],[65,121,204,61,281,53,86,293,48,196,55,84,77,206,13,280],[325,216,102,78,244,132,215,188,214,92,47,205,387,326,278,45],[199,90,174,66,122,201,17,184,4,372,155,409,87,172,195,167],[202,72,169,91,170,324,123,223,27,81,225,404,286,226,315,18],[28,147,426,338,425,474,502,116,258,376,423,424,34,439,503,422],[427,113,571,187,224,333,440,461,464,480,111,583,239,271,438,447],[448,450,481,482,483,497,512,572,125,584,618,203,847,421,433,435],[436,441,443,449,455,460,462,471,476,479,484,486,488,498,550,660],[143,220,722,375,434,442,444,446,456,465,467,468,477,478,489,105],[106,505,513,534,551,569,576,601,668,675,175,245,896,1019,1198,287],[330,342,428,429,430,432,445,457,463,466,485,487,490,437,459,493],[518,522,529,535,537,545,546,556,560,567,575,585,590,599,610,628],[632,653,665,674,679,834,209,1199,335,0,431,470,472,73,453,491],[494,504,514,516,517,519,520,521,525,526,527,532,536,547,552,554],[561,562,573,578,579,592,596,600,606,609,613]]
def r_d_3:=[[y1G,y7,y0y,y5],[y9,y7,y15,y1e],[y6,y7,y3I,yj],[y0L,y2V,y8,y1],[y6,y7,y4S,yj]]
def r_x_3:=t16 r_d_3
def r_d_4_0:=[[y9,y6,y7,yh,y5],[y0L,y4,y2V,y2,y1],[y0c,y0f,y6,y0,y1],[y0c,y6,y0o,y0,y1],y0i::yZ::qS,[y9,y7,yf,yz,y5],[yc,y9,y7,yf,yd],[y9,y7,yf,y8,yd],[y16,y7,yf,y8,y1],[y6,y7,y2p,y8,y5],[y16,y3,yf,y8,y4T],[y4U,y16,y3,yf,y8],[y9,y6,y7,y0v,y5],[y6,y7,y0v,y1,yd],[y6,y7,y0v,y1,yk],[y6,y7,y0,y0y,yd],[y9,y7,y0,yz,yd],[y6,yr,y0,yj,yd],yc::y1r::q2X,[y6,y7,yh,yb,yk],y1r::q3c,y7f::y1r::q2X,y1r::q0o,[y09,yF,yg,yb,y5],[y0c,y09,y0,y2,yb],y3J::qi,[y09,y7,y0,y0y,y5],[y07,y7,y0,y0y,y5],[y1G,y7,yg,yb,y5],[y6,y7,yF,y0y,y5],[y6,y7,y0,y0y,y4V],[y9,y7,yz,y15,y5],[y9,y7,y0,yz,y1e],[y6,y7,y15,yb,y1e],[y6,yr,y15,y1,y1e],[y6,yr,y3K,yj,y5],[y6,yr,y0,yj,y0z],y6::yr::qz,[y9,y3,y15,y1,y1e],y4W::y9::q2X,[y9,y7,yz,yh,y5],[y9,y7,y0,yz,yk],[y9,y6,y7,yh,yk],[yV,y9,y6,y7,yh],[y9,y4X,yZ,y0,y5],[y6,y7,y3I,yg,y1],[y6,y7,yF,yj,yd],[y6,y7,yg,y1,y1H],[y6,y3,yj,y1,y1H],[y6,y4Y,yh,y1,yd],[y6,y7,yh,y1,y20],[y0L,y6,y2V,y2,y1],[y0L,y2V,y2,y1],[y3L,y0L,y6,y8,y1],[y0L,y4Z,y6,y0,y8],[y50,y6,yF,y1,y5],[y6,y51,yF,y1,y5],[y1G,y6,y7,yj,y5],[y6,y7,yF,yj,y0z],[y6,y7,y0,y0y,y0z],[y52,y6,y7,y0,yj],[y6,y16,y7,yh,y1],y6::y7::qz,[y53,y21,y6,y8,y1]]
def r_d_4_1:=[[y21,y6,y54,y0,y8],y55::y6::qz,y56::y6::qz,[y57,y6,y3,yh,yk],[y0D,y16,y3,y0,y8],[y4,y7,y4S,y2,yj]]
def r_d_4:=(r_d_4_0++r_d_4_1)
def r_x_4:=t16 r_d_4
def r_d_5_0:=[y4::y7::q1d,[yc,y4,y7,yf,y1,yd],[y9,y4,y7,y0,yg,yd],y2q::y9::q20,[y2r,y9,y4,y7,y2,y5],y9::q15,y9::y6::q0o,yW::q0A,y9::y6::q0i,y9::q1O,y58::q5,y9::y58::qf,y9::y7::y0o::q1Y,y0c::y9::q20,[y6,y4,y7,y0,yj,yd],[y3L,y0L,y6,y4,y2,y1],y0c::y09::y4::q7,y3J::q0j,y0f::q2b,y0f::y6::q10,[y0f,y6,y0,yF,y1,y5],[y0f,y6,y0,y1,y5,y0g],y0c::yS::y6::q7,y17::yS::q0,y59::q0L,yS::qC,y6::y0o::q10,[y6,y0o,y0,yF,y1,y5],[y6,y0o,y0,y1,y5,y0g],y0c::y01::y6::q7,y01::y17::q0,y6::y7::y5a::q8,y01::qC,y5b::q0L,y6::y22::q23,y2s::qC,[y6,y4,y7,y0,yj,y0z],yv::y6::y7::qm,y0b::y6::y7::qm,y6::y4::y7::qz,[yv,y6,y3,yh,y5,yT],[yP,yv,y6,y3,yh,y5],y3M::qt,[y0b,y6,y3,yh,y5,yT],[yP,y0b,y6,y3,yh,y5],y0i::q0I,y0i::q03,y0i::q2b,y07::y0i::y6::qS,yc::y0i::y6::q2X,y0i::q15,y0i::y6::q0o,y0i::y6::q0i,y3N::q0I,y3N::yr::q0,yc::y08::q24,y08::y7::q0D,y08::q0Z,y08::q1w,y08::yZ::qu,y08::yZ::q6,yc::y08::yZ::q8,y08::qC,y3O::q0L]
def r_d_5_1:=[y5c::y3O::y6::q8,y07::y6::q0i,y0H::q0I,yc::y0H::q2c,y0H::yr::qi,y0H::y3::q0D,yc::y6::y0H::q2X,y6::y0H::q0o,yc::yy::q24,yy::y7::q0D,yy::q0Z,yy::q1w,y0M::yy::qY,yy::qC,[y9,y7,y0,yf,y2,yd],[y9,y3,y0,yf,y8,yd],y6::y7::y5d::q8,y9::y7::yf::q16,y9::y3::q1A,y6::y7::q1A,[yc,y6,y7,yf,yb,y5],[y6,y7,yf,yz,yb,y5],y6::yr::q1A,[y6,yr,yf,yz,y1,y5],[yc,y6,yr,yf,y1,y5],y6::yr::q2F,[y9,y3,yf,yz,y1,y5],[yc,y9,y3,yf,y1,yd],[yc,y9,y6,y7,yf,y5],[y9,y7,yf,y2,y5,yd],[y9,y3,yf,y8,y5,yd],y9::y7::q0J,[y9,y7,yf,y2,yd],yo::y9::q0J,[y9,y3,y0u,yf,y2,yd],[y0E,y9,y3,yf,y2,yd],y9::y3::q1d,[y9,y3,yf,y8,yd],[y9,y3,yf,y2,y0B,yd],[y0I,y9,y3,yf,y2,yd],y9::q2G,y6::y7::q1d,[yc,y6,y7,yf,y1,yd],[y7g,y6,y3,yf,y2,y1],[yC,y6,y7,yf,y8,y1],[y0L,y6,yf,y2,y1],[y6,y7,y5d,yf,y1,y5],y6::y7::q3d,y6::y7::q2Y,y0E::q2G,[y6,y7,yf,y8,y1,yk],[yV,y6,y7,yf,y8,y1],[y6,y7,yf,y8,y5,yT],yP::q2G,y6::y7::q2F,y6::y7::y2p::q4,[y3P,y6,y3,yf,y1,y23],y6::y2X::q2Y,y6::y2X::q2F,y6::y7h::q2F,[y16,y3,yf,y8,y1],y6::y3::y2p::qF,y0D::y6::q2d,y6::y2t::q2d]
def r_d_5_2:=[[y6,y3,y0v,yb,y5],[yc,yx,y9,y6,y7,y5],[yx,y9,y6,y7,y8,y5],y9::q3x,[y9,y6,y3,y0v,y5],[yx,y6,y7,y8,y1,yd],[y6,y3,y0v,y1,yd],y6::y7::y3::q0K,y6::y7::y2::q0K,y6::y7::y8::q0K,y6::y7::q0K,[yx,y6,y7,y8,y1,yk],yo::y6::q0K,[y6,y3,y0v,y1,yk],[y6,y3,y0v,y15,y1,y5],y6::y7i::y3::q0K,y7j::q3x,q3x,yc::y1s::q2c,y1s::y3::q0D,yv::qC,y5e::y6::y3::qb,y9::q2H,y9::y3::q3y,y9::y6::yr::qS,y18::y9::qf,y9::y3::q2e,y9::y3::q3z,y6::y7::q3y,[yc,y6,y7,y0,yb,yd],[y6,y7,y0,yg,yb,yd],[y6,y7,y0,yz,yb,yd],y6::yr::q3y,[y6,yr,y0,yz,y1,yd],[yc,y6,yr,y0,y1,yd],y6::yr::q1f,y6::yr::qU,[y6,y3,y0,yj,yb,yd],[y6,y3,y0,y0y,y1,yd],[y9,y3,y0,yz,y1,yd],y1r::q5,yc::y09::q24,y18::y07::q0,yc::y07::q24,yc::y18::y6::q2X,y6::y7::q2e,y0M::q15,y6::y7::q3z,yc::q0A,y0f::q0I,y1r::q0I,y1r::qf,y09::y0::yF::q16,[y09,y0,y2,yt,yb,y5],[y09,y0,y2,yb,y5,y0g],y09::y7::q0D,y09::q0Z,yp::y07::qi,y18::y07::qi,y07::y7::q0D,y07::q0Z,y1G::q0I,[y6,y7,yF,yg,yb,y5],[y0c,y6,y7,y0,y2,yb]]
def r_d_5_3:=[y17::q0I,[y6,y7,y0,y2,yb,y7k],y18::y6::q0o,y5f::q0I,[y6,y7,y0,y2,y0y,y5],[y6,y7,y0,y0y,yg,y5],[y6,y7,y0,y0y,y5],[y9,y7,y0,yz,y2,y5],yc::y6::q3c,y9::y6::q3c,y9::q3c,[y6,y7,yz,y15,yb,y5],[y6,y7,y0,yz,yb,y1e],y6::yr::q0i,y07::q1w,yc::y6::yr::qS,y6::yr::q2e,y0M::y6::yr::qS,y6::yr::q3z,[y6,yr,yz,y15,y1,y5],[y6,yr,y0,yz,y1,y1e],y6::yr::y3K::qb,y7l::y6::yr::q7,y17::yr::q0,[y6,yr,y0,y2,yj,y5],[y6,yr,y0,yj,yg,y5],[y6,yr,y0,yj,y5],y6::yr::y8::qm,y6::yr::qJ,y7m::y6::q0i,[y6,y3,y0,yj,yb,y0z],[y6,y3,y0,y0y,y1,y4V],y0M::q1O,[y6,y3,yh,y1,yb,yk],[y0M,y6,y3,y0,y1,yk],[y0M,y6,y3,yh,yb,y5],[y0M,y6,y3,y0,yb,yk],[y9,y3,yz,y15,y1,y5],[y6,y3,y15,y1,yb,y1e],[y9,y3,y0,yz,y1,y1e],y9::y3::yZ::qS,y1f::y6::q0i,[y9,y6,y7,y1t,yg,y5],y1u::q0A,y2q::y9::y6::q0s,[y9,y6,y3,y1t,yj,y5],y2q::q2I,y1I::q0A,y9::y6::y0G::qS,y0p::q3e,[yc,y9,y6,yM,y0,y5],[y9,y6,y7,y0,y1J,y5],[yc,y9,y6,y7,y0,yd],[yc,y9,yC,y6,y7,y0],[yc,y9,y7,yZ,y0,y5],yc::y0C::y9::q2X,y2r::q2J,y1v::q0A,y2r::q1x,[y9,y6,y7,y0,y8,yd],[y9,y6,y7,y0,yg,yd],[y9,y6,y3,y0,yj,yd],[y9,yC,y6,y7,y0,y8],y9::y0L::y6::q7]
def r_d_5_4:=[y9::y7::yZ::qS,y0C::y9::y7::qS,[y9,y6,y7,yg,yH,y5],y9::qC,y0N::y9::y6::q0s,[y9,y7,y0,y8,yz,y5],[y9,y6,y7,y8,yh,y5],[yG,y9,y6,y7,y8,y5],[y9,y6,y7,y0,y8,yk],[yV,y9,y6,y7,y0,y8],y0U::q2J,y9::y3Q::yZ::q1Y,[y9,y6,y7,y4X,y0,y5],yp::y9::yZ::q1Y,[y9,y7,yZ,y0,yg,y5],y9::y1r::qf,y0C::y9::q0o,[y9,y6,y7,yF,yg,y5],y0c::y9::y6::q0s,y17::y9::qf,y6::y2Y::qf,y6::y2Y::q0o,[y9,y6,y3,y0,y3R,y5],[yo,y9,y6,y0,yj,y5],[y9,y6,yM,y0,yg,y5],[y9,y6,y3,y0,y5g,y5],y6::y5h::y3::qb,[y9,y6,y3,yj,yH,y5],[y9,y3,y0,yj,y0y,y5],[y9,y6,y3,y0,yj,y0z],[y9,y6,y2Z,y0,yg,y5],y0N::q2I,y9::y3::yz::qm,[y9,y3,y0,yz,y1,yk],y9::q1P,[yV,y9,y6,y3,yh,y1],y0U::q1x,[y6,y7,yF,yg,y1,yd],[y6,y7,y0,y3I,y2,y1],[y6,y7,yg,y1,yH,yd],[y6,y7,y0,yj,y1,yd],[y6,y7,y0,yj,yd],[y6,y7,y0,y2,y1,y1H],[y6,y7,y8,yh,y1,yd],[yG,y6,y7,y8,y1,yd],y6::y7::qU,y6::y7::q2Z,[y0R,y6,y3,yg,y1,yd],[y6,y3,yj,y1,yH,yd],[y6,y3,yg,y1,y1H],[y6,y3,y0,y8,y1,y1H],[y2u,y6,y3,yh,y1,yd],[y2u,y6,y3,yh,y1],y6::y4Y::qU,y6::y31::qU,y6::y31::q2Z,[y6,y7,y0,y2,y1,y20],[y6,y7,y0,y8,y1,y20],[yC,y6,y7,y8,yh,y1],[y3L,y0L,y6,y2,y1],y0L::y4Z::y6::q7,y0L::q3f,[yc,y0L,y6,y0,y1],[y6,y3,yh,y1,y20]]
def r_d_5_5:=[[y6,y3,yZ,y0,yj,y5],y6::y1w::q23,y32::qC,y6::yn::y7::qm,y03::y6::y7::qm,y6::y7::y3::qz,y09::yZ::qu,y09::yZ::q6,yc::y09::yZ::q8,y09::y6::yF::qb,y0c::y09::y6::q7,y3J::q1i,y17::y09::q0,y50::q0L,y09::qC,[y6,y7,yZ,y0,yj,y5],y0C::y6::yF::qb,y0c::y0C::y6::q7,y0C::y17::q0,y6::y7::y51::q8,y0C::qC,y4W::q0L,y07::qC,y1G::y6::y7::qb,[y6,y7,yF,yj,y1,y5],[y6,y7,yF,yj,y5],y0c::y6::q1B,y6::yn::q23,y17::y7n::q0,yp::qC,y1g::qC,y0R::y6::y7::qb,[y6,y7,y0,yj,y1,y0z],[y6,y7,y0,yj,y0y,y5],[y6,y7,y0,yj,y5i,y5],[y6,y7,y0,yj,y0z],qC,y6::y7::q1F,y6::y7::yz::qm,[y6,y7,y0,yz,y1,yk],y6::y7::y24::qm,[yV,y6,y7,y0,y24,y1],y6::y7::y0::qz,y6::y7::y8::qz,y6::y7::q1l,y6::y7::qz,[yV,y6,y7,y8,yh,y1],[yV,y6,y7,yh,y1],[y6,y7,y8,yh,y5,yT],[yP,y6,y7,y8,yh,y5],[yG,y6,y7,y8,y1,yk],y6::y16::q1B,y0D::q15,y25::q15,y9::y1K::qf,y6::q1Q,y6::y7::qJ,y6::y26::q0i,yJ::q1P,yo::y6::qz,y21::q3f,[y3S,y0R,y6,y3,yg,y1],[y0R,y6,y3,yj,y1,y5],[y6,y3,yj,y1,yH,y0z]]
def r_d_5_6:=[[y6,y3,y0,y0y,y1,y0z],[y52,y6,y3,y0,yj,y1],y6::yM::qm,y0D::q30,y55::y6::y8::qm,y27::q1P,[y27,y6,y3,y1,y5,yk],[y27,y6,y3,y1,yk],[yP,y27,y6,y3,y8,y5],y3T::q1P,y6::y3::y5j::qz,[y6,y16,y3,yh,y1],y0D::y6::q2f,y6::y2t::q2f,y56::y6::qJ,[y57,y6,y3,y0,y8,yk],[y6,y16,y3,y0,y8,y4T],[y4U,y6,y16,y3,y0,y8],[y3U,y0D,y6,y3,y8,y5],y7o::qt,q1P,yN::y4::y7::qz,yq::y7::y14::q25,y33::yq::qE,y5k::y7::q6,yq::y7::q1F,y5l::y0J::yr::q8,y0f::y7::y0o::q8,y34::y0f::y4::q8,y0c::y0f::y4::q7,y35::y0A::q0,y0i::y7::y0o::q1Y,y0c::y4::y0o::q7,y0c::y2v::y4::q7,y0c::y1x::y4::q7,[y4,y7,yF,y2,yj,y0z],y36::y0A::y7::qS,y0A::q1Q,yV::y0A::q1B,y37::y4::y7::qm,[y9,y4,y7,y2,yh,y5],[y9,y4,y7,y0,y2,yk],y4::y7::q1F,[y53,y21,y4,y8,y2,y1],[y21,y4,y54,y0,y8,y2],y0p::y4::y3::qz]
def r_d_5:=((r_d_5_0++(r_d_5_1++r_d_5_2))++((r_d_5_3++r_d_5_4)++(r_d_5_5++r_d_5_6)))
def r_x_5:=t16 r_d_5
def r_d_6_0:=[y07::y0i::q0j,y0i::qj,y0i::q2g,yc::y0f::q3j,yE::q2b,yE::qZ,yc::yE::q0L,y5m::yE::q0,yE::q0N,yE::y4::q0M,y4::y0H::q5,y4::y0H::qf,[y9,y4,y7,y0,yf,y2,y5],[y9,y4,y3,y0,y0u,y2,y5],y4::y7::y0::q0J,y4::y3::y0::y0u::qn,y4::y3::y0::q1d,y4::y7::yf::q16,y4::yr::qD,y4::y3::y0u::yf::q16,y4::y3::q1A,y9::y4::y7::qD,[y9,y4,y7,yf,y2,y5],yo::y9::y4::qD,[y9,y4,y3,y0u,yf,y2,y5],[y0E,y9,y4,y3,yf,y2,y5],y4::y7::yf::q0p,y4::y3::yf::q3g,y4::y3::yf::q2h,y4::y7::q0J,yo::y4::q0J,y4::y3::y0u::q0J,y0E::y4::q3A,y4::y3::y5n::q0J,y4::y3::q1d,[yc,y4,y3,yf,y1,yd],y4::y3::yf::q2i,y0I::y4::q3A,[yC,y4,y7,yf,y2,y1],y6::y4::y7::q2F,[yc,y6,y4,y7,yf,y1,y5],y6::y4::y3::q3d,[y6,y4,y3,yf,y8,y5,yT],yP::y6::y4::q2d,y0D::q1R,y6::y4::y3::y2p::q4,[yx,y9,y4,y7,y2,y5],yx::y4::y7::qn,y6::y4::y3::q0K,y9::q2g,y4::q2H,y4::yr::qQ,yy::q0t,y6::q0I,y18::q2g,[y9,y4,y7,y0,y2,y5,yd],[y9,y4,y3,y0,y2,y0B,y5],y9::y4::y7::qQ,[y9,y4,y7,y0,y2,yd],yo::y9::y4::qQ,y9::y4::y3::q1f,[y9,y4,y3,y0,y2,y0B,yd],[y0I,y9,y4,y3,y0,y2,yd],y9::yC::q20]
def r_d_6_1:=[y9::y6::y4::y7::qS,y9::y6::y4::q0o,y9::y6::y4::q0i,y9::y00::q5,y9::y00::qf,yo::y9::y00::q0,[y9,y4,y7,y0,y1t,y2,y5],y2q::y9::qd,y2w::y9::q2g,[y9,y4,y7,y0,y2,y5,y2x],y2r::y9::q26,y2y::y9::q2g,y9::qM,q0P,yo::y9::q1i,y9::q00,yW::y9::qq,y9::qA,y9::qt,y01::y9::q5,y9::q0x,y9::y4::y7::y3Q::q1Y,y01::y9::qf,[y9,y4,y7,y0,yF,y2,y5],y9::y4::q3k,yp::y9::q2g,[y9,y4,y7,y0,y2,y5,y0g],y9::y4::q3l,[y9,y4,y7,y0,y2,y5,yU],y9::y4::q1H,y9::y3V::y4::qT,y9::y4::yM::q1Y,[y9,y4,y3,y0,y2,y1l,y5],y6::y4::y7::q1f,y6::y4::y7::qU,[yc,y6,y4,y7,y0,y1,yd],[y6,y4,y3,y0,yj,y1,yd],y0R::q1S,[y6,y4,y3,y0,y2,y1,y1H],y0L::y6::y4::q7,y38::q1i,yc::y6::y0h::qY,y6::y0h::ql,y6::y0h::qu,yc::y6::q27,yc::y6::y0h::q8,y6::y0h::qo,y6::y7::q0q,y6::y3::y0::y0n::qb,yc::y6::y3::q31,[y6,y3,y0,y0n,y1,y5,yU],y6::y7::q31,yo::y6::q31,[y6,y3,y0,y0n,y5o,y1,y5],[y6,y3,y0,y0n,y1,y5,y5p],y6::q1y,[y6,y3,y0,y39,y1,y5],yc::y3W::qq,[y6,y3,y0,y2,y1,y5q,y5],y0f::qj,y09::y4::qK,y09::y4::qe,yS::q2b,y4::q0N]
def r_d_6_2:=[yp::y07::q0j,y0f::qM,y0f::q0L,yS::y6::qK,yS::y6::qe,yS::y6::qy,yS::q0d,yS::qZ,yc::yS::q0L,y6::q0N,y6::y7::y0o::q8,y01::y6::qK,y01::y6::qe,y01::y6::qy,y01::q0d,y01::qZ,yc::y01::q0L,y1G::qj,y0c::y6::q3t,y17::qj,y6::y4::qB,y6::y4::q23,yc::y6::y4::y7::qS,yv::qZ,y0b::qZ,y6::y4::q1Q,y6::y4::y7::qJ,yc::y6::y00::qE,y6::y22::qL,y2s::y6::qL,[y6,y4,y3,y0,yj,y1,y0z],y3S::y0R::qd,yv::y6::y3::y0::qm,yv::q1O,yv::q0Y,yP::yv::qt,y0b::y6::y3::y0::qm,y0b::q1O,y0b::q0Y,yP::y0b::qt,y6::y4::y3::y0::qz,y6::y4::y3::q1l,y6::y4::y3::qz,[y6,y4,y3,y8,yh,y5,yT],yP::y6::y4::q2f,y0D::q1I,y3U::y0D::q26,y0i::q0t,y07::y0i::q1i,yc::y0i::qq,y0i::qM,y0i::y6::qf,y0i::q00,y0i::qA,y0i::qt,y3N::q0t,y08::y7::qc,y08::q0I,y08::yr::qc,y08::q2K,y08::q2L,yc::y08::y3::y0::q0Q,y08::q2M,y08::q2b]
def r_d_6_3:=[y08::q0d,y08::qZ,yc::y08::q0L,y08::y6::qL,y3O::qq,y07::q0t,y07::q00,y07::qA,yc::y07::qq,y0H::q0t,y0H::y3::qi,y6::y0H::q5,y6::y0H::qf,y6::y0H::q3m,yc::y6::y0H::qY,yy::y3::q08,yy::q3A,yy::yx::y3::y2::q0Q,[yc,yy,yx,y6,y3,y1,y5],yy::y3::q0h,[yy,yC,y3,y0,y2,y1,yb],yy::ye::qc,yy::y7::qc,yy::q0I,yy::yr::qc,yy::q2K,yy::q2L,yc::yy::y3::y0::q0Q,yy::q2M,y19::yy::q3m,y19::yc::yy::qY,yc::yy::yC::y6::qv,yy::q0d,yy::qZ,yc::yy::q0L,yy::y6::qL,yy::y6::y1L::qY,y6::y7::y0::yf::q16,y6::yr::y0::qD,y6::y3::y0::y0u::q16,y6::y3::y0::q1A,y9::y3::y0::q0J,[y9,y6,y7,y0,yf,y2,y5],[y9,y6,y3,y0,y0u,y2,y5],y0E::q1T,[y9,y6,y3,y0,yf,y8,y5],y6::y7::y0::q0J,y6::y3::y0::y0u::qn,y0E::q0R,y6::y3::y0::q1d,y5r::qM,y6::y7::y0::y0u::q4,y6::y7::y0::q2F,[y6,y3,y0,y0u,y2,y1,y23],[y6,y3,y0,yf,y8,y1,yk],y9::y3::q08,y6::y7::q08,y6::y7::yf::q16,yo::y6::q08,y6::yr::q08,y6::yr::qD,y28::y6::q08,y6::y3::y0u::yf::q16,y0E::y6::y3::yf::q16]
def r_d_6_4:=[y6::y3::yf::y8::q0Q,y6::y3::q1A,yc::y6::y3::yf::q0Q,y6::y3::yf::yz::q0Q,yc::y9::y6::q2p,y9::y3::yf::q0p,y9::q3A,y9::q17,[y9,y6,y7,yf,y2,y5],yo::y9::y6::qD,[y9,y6,y3,y0u,yf,y2,y5],[y0E,y9,y6,y3,yf,y2,y5],y9::q0w,y9::y6::q2d,y6::y7::yf::q0p,y6::y3::yf::q3g,y6::y3::yf::q2h,y0I::q0S,y6::y7::q0J,yo::y6::q0J,y6::y3::y0u::q0J,y0E::y6::q3A,y6::y3::y5n::q0J,y6::y3::q1d,[yc,y6,y3,yf,y1,yd],y6::y3::yf::q2i,y0I::y6::q3A,[yC,y6,y7,yf,y2,y1],[yo,yC,y6,yf,y2,y1],[yC,y6,y3,yf,y8,y1],y6::y7::y3::q2F,y5r::q17,yp::q17,[y6,y7,yf,y2,y1,y5,y0g],y6::y7::y0u::qD,y0E::q17,y6::y7::yf::y8::q4,y6::y7::q2F,yw::q17,[yc,y6,y7,yf,y1,y5],[y6,y7,yf,y2,y1,y5,yT],yP::q17,q17,[y6,y3,yf,y0V,y1,y5],yJ::q0w,yo::y6::q2F,y0E::y6::y3::y0u::q4,[y3P,y6,y3,y0u,yf,y1,y5],y3P::y6::q2p,y6::y3::y0u::q3d,y6::y3::q3d,y0E::y6::y2X::qD,y6::y2X::qD,y0E::y6::y3::q2Y,y6::y3::q2Y,y0E::q0w,y3X::q1J,y3X::q0w,y3X::q0T,[y6,y3,yf,y8,y1,y5,yk],[y6,y3,yf,y8,y1,yk],[yV,y6,y3,yf,y8,y1],[y6,y3,yf,y8,y1,y5,yT],[y6,y3,yf,y8,y5,yT]]
def r_d_6_5:=[yP::q0w,yP::y6::q2d,y6::yM::qD,q0w,y6::y1L::q2p,y0D::q0S,y6::y3::y2p::q4,y6::y2t::y3::qD,yx::y6::y7::q16,yx::y6::yr::q4,[yx,y6,y3,y8,yb,y5],[yc,yx,y9,y6,y3,y1,y5],yx::y9::y6::q2j,yx::q2J,yo::yx::y9::y6::q4,yx::y9::q0T,yx::q1x,yx::y6::y7::qn,yo::yx::y6::qn,[yx,y6,y3,y8,y1,yd],yx::y6::y7::y3::qF,[yc,yx,y6,y7,y3,y1,y5],yp::yx::y6::q2j,yx::y6::y7::y8::q4,yx::y6::y7::qF,[yc,yx,y6,y7,y1,y5],yx::y6::q2j,[yx,y6,y3,y0V,y1,y5],yo::yx::y6::qF,[yc,yo,yx,y6,y1,y5],y6::y3::y2::q0K,y6::y3::y8::q0K,q3x,[yx,y6,y3,y8,y1,yk],yx::y6::yM::q4,yx::q0T,y1s::q0t,y1s::y3::qi,y1s::q00,yc::y1s::qq,yv::q0I,yo::yv::qi,yc::yv::y3::qi,yc::yv::q2c,yv::yr::qi,y28::yv::qi,[yv,y3,y0,y2,yg,yb,y5],yv::y3::q0D,[yv,y3,y0,y2,yb,y5,yU],yv::q0d,yc::yv::q0L,yo::yv::y6::qu,yc::yo::yv::y6::q8,yv::q1D,yv::y6::qL,y1I::yv::qq,y5e::qw,y1u::yv::qq,y0N::yv::y6::q1,y3V::qw,y1K::yv::q3,yv::q1p,y3M::qw,y0U::yv::q1J]
def r_d_6_6:=[y1v::yv::qq,y9::y3::q0h,y9::y6::q0I,y9::y6::yr::q0,y9::y6::q03,y1f::q0t,y9::y7::y3::qi,y9::q0I,y9::y3::q28,y9::q03,[y6,y7,y0,y2,yb,y5,yd],y6::yr::y0::q0p,[y6,y3,y0,y8,yb,y5,yd],[y6,y3,y0,y2,y0B,yb,y5],y6::y7::q0h,y6::q2H,yo::y6::q0h,y6::yr::q0h,y6::yr::qQ,y28::y6::q0h,[y6,y3,y0,yg,y1,yb,yd],[y6,y3,y0,y8,y1,yb,yd],y6::y3::q3y,[yc,y6,y3,y0,y1,yb,yd],[y6,y3,y0,yz,y1,yb,yd],[y6,y3,y0,y2,y0B,yb,yd],[y0I,y6,y3,y0,y2,yb,yd],[yC,y6,y7,y0,y2,yb],yC::y6::yr::q7,[yC,y6,y3,y0,y8,yb],y6::y7::q03,yc::y6::y7::q2c,y6::y7::y3::q0D,[y6,y7,y3,y0,yz,yb,y5],y09::y7::qc,y07::y7::qc,y18::qM,y18::q1i,y6::y7::q28,[y6,y7,y0,y8,yb,y5],yc::y6::q0I,yc::y6::q24,yc::q0L,y09::q0I,y07::q0I,y6::y7::y0::yF::q16,[y6,y7,y0,y2,yt,yb,y5],yp::y6::q0I,y18::y6::q0I,y18::y6::qf,y18::y6::qi,[y6,y7,y0,y2,yb,y5,y0g],[y6,y7,y0,y2,yg,yb,y5],y6::y7::q0D,y6::y7::y0::yz::q16,y6::q0Z,[y6,y7,y0,y2,yb,y5,yU],[y6,y3,y0,y0V,yb,y5],y6::y7p::q0,[yo,y6,y0,y8,yb,y5],y6::yr::q03,[y6,yr,y3,y0,yz,y1,y5],yc::y6::yr::qY,y6::yr::q3m]
def r_d_6_7:=[y6::yr::y3::q6,y07::yr::qc,y6::yr::q28,[y6,yr,y0,y8,yb,y5],y6::yr::y0::yz::q4,y6::q1w,yc::y6::yr::q0,yc::y6::yr::q8,y6::yr::y0::y3K::q4,y6::yr::qe,y7q::y6::yr::q0,[y6,yr,y0,y2,y1,y5,y7r],y6::yr::ql,y6::yr::qu,y6::yr::q9,y6::yr::q6,y6::yr::qo,y28::y9::q1i,[y28,y6,y0,y8,yb,y5],[y6,y3,y0,y8,yg,yb,y5],[y6,y3,y0,y2,yj,yb,y5],[y6,y3,y0,y2,y0y,y1,y5],[y6,y3,y0,yj,yg,yb,y5],[y6,y3,y0,yj,yb,y5],y6::y3::y0::y0y::qb,[y6,y3,y0,y0y,y1,y5],y0M::qw,yc::y6::q03,y0M::y6::y3::qi,[y6,y3,y0,y8,yb,y5,yU],y6::y3::y8::yh::q0Q,y0M::qA,y0M::qq,[y6,y3,y0,y8,y1,yb,yk],y6::y3::y0::q2e,y6::y3::q2e,[yG,y6,y3,y8,yb,y5],y0M::y6::q03,y0M::qt,y0M::y6::q2c,[y6,y3,y0,y8,yb,y5,yk],y6::y3::q3z,[yV,y6,y3,y0,y8,yb],y6::yM::qi,y6::y3::yz::y15::q0Q,[y6,y3,y0,yz,y1,yb,y1e],[y6,y3,y0,y2,y1l,yb,y5],y6::y1m::q3m,yc::y6::y1m::qY,y6::y1m::ql,y6::y1m::qu,yc::y6::y1m::q0,yc::y6::y1m::q8,y6::y1m::qo,[y6,y3,y0,y2,y3Y,y1,y5],y6::y3::y0::y3Y::qb,[y6,y3,y0,y3Y,y1,y5],yc::y0M::qq,[y6,y3,y0,y2,y1,y7s,y5],y9::y3::q2b,y07::y9::qt,yc::y1f::qq,y9::y6::q2u,y9::y1f::qt]
def r_d_6_8:=[y1f::q00,y1f::qA,[y9,y6,y7,y0,y1t,y2,y5],y9::y6::y3::y1t::qb,y1u::y9::qq,y2q::y9::y6::q1,[y9,y6,y3,y0,y1t,y8,y5],y1I::y9::qq,y2w::q0P,y2w::y9::qt,[y9,y6,y7,y0,y2,y0a,y5],y9::y6::q2N,[y9,y6,y3,y0,y8,y0a,y5],yc::q0P,yc::y9::qt,yw::yc::q3e,y9::q1p,yc::y9::y6::q2q,yc::y9::yC::y6::qv,[yc,y9,y6,y7,y3,y0,y5],yc::y9::q0L,yc::q0A,yJ::yc::q3e,yc::yo::y9::y6::q8,y9::y6::y5s::qf,[y9,y6,y7,y0,y2,y5,y2x],y2r::y9::q1J,[y9,y6,y3,y0,y8,y5,y2x],y1v::y9::qq,[y9,y6,y3,y0,y2,y0B,y5],y2y::q0P,y2y::y9::qt,[y9,y6,y7,y0,y2,y5,yd],[y9,y6,y3,y0,y8,y5,yd],y0I::q1T,y9::q18,[y9,y6,y7,y0,y2,yd],yo::y9::y6::qQ,y9::y6::y3::q1f,y9::q1q,[y9,y6,y3,y0,y8,yd],[y9,y6,y3,y0,y2,y0B,yd],[y0I,y9,y6,y3,y0,y2,yd],y9::yC::y6::q0O,y9::yC::y6::q0s,yo::y9::yC::y6::q7,y9::yC::y6::qH,[y9,yC,y6,y3,y0,y8],y9::y6::y7::y3::qS,[y9,y6,y7,y3,y0,yg,y5],y9::y7::q2b,y0C::y9::q5,y9::q0d,[y9,y6,y7,y0,y2,yH,y5],yR::q0P,[y9,y6,y7,y0,y8,y2,y5],y9::qZ,y9::q15,yw::q0P,[y9,y6,y7,y0,y2,y5,yT],yP::q0P,y9::y6::y7::y3Q::q1Y,y9::y7::yZ::q1Y,y0C::y9::qf]
def r_d_6_9:=[[y9,y6,y7,y0,yF,y2,y5],y9::y6::q3k,yp::q0P,[y9,y6,y7,y0,y2,y5,y0g],y9::y6::q3l,y9::y6::q0o,[y9,y6,y7,y0,y2,y5,yU],y9::y6::q1r,yJ::y9::qt,[y9,y6,y3,y0,y0V,y5],yJ::q1G,yo::y9::y6::qu,yo::y9::y6::q6,yo::y9::y6::qS,y6::y2Y::q3,[y9,y6,y3,y0,y8,yg,y5],yw::q1G,y9::y6::q1H,y0O::q1T,y6::y2Y::q3m,y9::q1D,[y9,y6,y3,y0,yj,yg,y5],y9::y6::qL,y9::y6::q0i,y0O::q1G,y6::y5h::q3,[y9,y6,y3,y0,y8,yH,y5],y0N::y9::y6::q1,yR::y9::qt,[y9,y6,y3,y0,y8,y5,yU],y9::y3::q3n,y9::y6::q0k,yG::y9::q0T,y9::q1U,yV::y9::y6::qH,y9::q0Y,yP::y9::qt,y9::q30,[y9,y6,y3,y0,y8,yh,y5],y9::y6::q2f,yG::q1x,[y9,y6,y3,y0,y8,y5,yk],[y9,y6,y3,y0,y8,yk],yV::q2I,y9::y6::yM::q0,y9::y3V::y6::qT,y9::y6::yM::q1Y,[y9,y6,y3,y0,y2,y1l,y5],y3Z::q1T,y6::y7t::q3,y0U::y9::q1J,y5t::qM,y6::y7::y0::q3g,y6::y7::y0::q2h,[y6,y3,y8,yh,y1,y5,yd],y6::y7::y3::qU,y6::y7::y0::yF::qn,yp::q18,y5t::q18,y6::y7::q1f,[y6,y7,y0,y2,y1,yH,yd],yR::q18,y6::y7::y0::y8::qn,y6::y7::qU]
def r_d_6_10:=[yw::q18,[yc,y6,y7,y0,y1,yd],y6::y7::y0::q2i,y0I::q18,q18,[y6,y3,y0,y0V,y1,yd],yJ::q1q,yo::y6::qU,y3b::y6::q2q,[y6,y3,yg,y1,yH,yd],[y6,y3,y0,yj,y1,yd],y0R::q0R,[y6,y3,y0,y8,y1,yH,yd],[y6,y3,y0,y2,y1,y1H],y6::y5u::y3::qQ,yR::q1q,y2u::y6::q1,[y6,y3,y0,y8,yh,y1,yd],[y6,y3,y8,yh,y1,yd],[yG,y6,y3,y8,y1,yd],y2u::q1q,y2u::y6::qH,y0I::q1q,y6::yM::qQ,q1q,y6::y1L::q2q,[y0I,y6,y3,y0,y2,y0B,y1],y0I::y6::y31::qQ,y6::y31::qQ,y0I::y6::y3::q2Z,y6::y3::q2Z,yC::y6::y7::qH,yc::yC::y6::y7::qv,yp::yC::y6::q0O,yC::y6::y7::q12,yC::y6::q1B,[yc,yC,y6,y7,y0,y1],yC::y6::q0O,[yC,y6,y3,y0,y0V,y1],y0L::y6::q7,yo::yC::q3f,[yc,yo,yC,y6,y0,y1],[y6,y3,y0,y2,y1,y20],[y6,y3,y0,y8,y1,y20],[yC,y6,y3,y8,yh,y1],yC::y6::yM::q7,yC::y6::qH,y6::ye::y7::q6,y6::y7::q0a,y6::q2k,y6::y3::yZ::qu,y6::y3::yZ::q6,yc::y6::y3::yZ::q8,yp::qM,y6::y7::qL,y6::y7::q0i,y6::yn::y7::q6,y03::qZ,y6::y7::q0k,yG::y6::y7::y3::qF,y6::y7::y3::qJ,yV::y6::y7::qH,y6::y7::y3::q6,y09::q2b]
def r_d_6_11:=[y09::y6::qK,y09::y6::qe,y09::y6::qy,y09::q0d,y09::qZ,yc::y09::q0L,yp::y6::q2b,y6::y7::yZ::qu,y6::y7::yZ::q6,yc::y6::y7::yZ::q8,y0C::y6::qK,y0C::y6::qe,y0C::y6::qy,y0C::q0d,y0C::qZ,yc::y0C::q0L,yp::y07::q1i,y07::q0d,y07::qZ,yc::y07::q0L,y1G::qM,y6::y7::yF::qb,y0c::y6::q0O,y6::y7::y0::yF::qF,y6::yn::y7::qu,yc::y6::yn::qE,y17::qM,y17::q5,y6::y7::q0M,y5k::q5,yp::q0d,yp::qZ,yc::yp::q0L,y5f::qM,[y6,y7,y0,y8,y1,y5,y0g],y1g::qM,y6::y7::y0::y8::qb,y6::y7::qG,y6::qB,y0O::y6::qf,y6::y1w::y7::qu,y1g::q0d,[y6,y7,yg,y1,yH,y5],y6::y7::y0::yj::qb,[y6,y7,y0,yj,yg,y5],[y6,y7,y0,yj,y1,y5],qC,y0O::y6::q0o,y1I::q0L,y0R::qM,y1u::q0L,y0N::y6::q0O,y6::y7::q0e,yG::y6::y7::y8::q4,y6::y7::qX,yV::y6::y7::q12,yc::qZ,yc::q15,[y6,y7,y0,y8,y1,y5,yU],y6::y7::q3n,[y6,y7,y0,y8,y24,y1,y5],y6::y7::y0::y8::qm,y6::q1Q,yG::y6::y7::qF]
def r_d_6_12:=[[y6,y7,y0,y8,y1,y5,yk],y6::y7::qJ,yV::y6::q1B,[y6,y7,y0,y8,y5,yT],yP::q15,y1K::qM,y1K::q5,y3c::qM,y3c::q1i,y6::y7::q9,qZ,yc::y6::y7::y40::q8,[y6,y7,y0,y1J,y1,y5],y41::qM,y6::y7::q0E,y0D::qM,y25::qM,y25::q1i,y0U::y6::q2j,y1v::q0L,y6::y26::q3m,y6::y26::y3::q6,yc::y6::y26::qY,q0d,[y6,y3,y0,y3R,y1,y5],yJ::y6::q0i,yJ::y6::q0k,yJ::q1U,y7u::qq,[yo,y6,y0,yj,y1,y5],yo::y6::y8::qm,yG::yo::y6::qF,yo::y6::qJ,yV::yo::q3f,yo::y6::q6,y6::yM::qu,[y6,y3,y0,y5g,y1,y5],y7v::y6::qu,y0R::y6::y3::qb,[y6,y3,yj,y1,yH,y5],[y6,y3,y0,yj,y0y,y1,y5],y6::y1w::qL,y32::y6::qL,[y6,y3,y0,yj,y1,y0z],y6::y2Z::qu,y6::qL,y3S::y0R::y6::q1,y0R::qA,[y6,y3,y0,y8,y1,yH,yk],y0N::y6::qH,y7w::q1i,yR::q1U,yw::q1O,y6::y3::q1F,y6::yM::q6,y1K::qA,y6::y0G::q6,y0p::qA,y0p::qq,y6::y3::yz::qm,[yG,y6,y3,yz,y1,y5],[y6,y3,y0,yz,y1,y5,yk],[y6,y3,y0,yz,y1,yk],[y6,y3,y0,y8,yz,y5,yT]]
def r_d_6_13:=[yP::y6::q30,y6::yn::y3::qm,y03::q1O,y6::y3::y0::y8::qz,y6::y3::y0::qz,y27::y6::q0k,y27::q0T,y6::y3::y8::q1l,y6::y3::y8::qz,y6::y3::q1l,q1P,[yV,y6,y3,y8,yh,y1],[yV,y6,y3,yh,y1],[y6,y3,y8,yh,y1,y5,yT],[y6,y3,y8,yh,y5,yT],yP::y6::q0k,yP::y6::q2f,[yG,y6,y3,y8,y1,yk],y3T::q1U,y3T::y6::qH,y6::y16::qH,y0D::qA,y0U::q0T,y0D::qt,y6::y2t::y3::qS,y6::y42::q6,yc::y6::yM::q8,y6::q0k,yG::q0T,q1U,yV::y6::qH,yc::y5c::y6::q8,y3U::y0D::q1J,y7x::q1i,y7y::qj,yN::y4::q23,yN::y4::q1Q,yN::y4::y7::qJ,yN::y4::y3::qz,yq::yn::q5,yp::yq::ye::qE,yq::y7::q0a,yq::q2k,yB::yp::yq::qE,y03::yq::q5,y0c::yq::q0O,yq::yn::y7::y14::q4,y0P::yq::yn::q2j,yp::yq::yn::qE,yp::yq::q5,yq::yn::y7::y0::q25,y1M::yq::yn::q0O,yq::yn::y7::q10,yq::y7::q0M,y0F::yp::yq::qE,yp::yq::y7::q6,yc::yp::yq::qE,y1g::yq::q5,yq::qB,yq::y7::q0e,yq::y7::qX,y41::yq::q5,y5v::q9,yq::y3::q1F]
def r_d_6_14:=[y5w::y38::q0,yl::q0N,y7z::y4::y0h::q7,yc::y00::q27,yv::y7::q0q,y22::q1y,y3W::q29,y4::y7::y5x::q0,y4::y3::y14::q25,y5y::q5,yp::y0e::y4::q2X,y29::qj,y29::y3::q1z,y0J::y7::q1z,y0J::yr::q1z,y0J::yr::q0,[y5l,y0J,y3,y0,y1,y2z,y5],y29::y0J::q5,yp::y0J::q5,yw::y0J::q5,[y4,yn,y0,y2,y1,y3d],[y4,y7,y0,y2,y0x,y1,y3d],[y43,y4,y7,y0,y2,y0x,y1],[yp,y4,y7,y0,y0x,y5],[y4,y7,y0,y2,y0x,y3d],[y43,y4,y7,y0,y2,y0x],yS::y4::qe,y37::q0U,y4::y1w::qB,y32::y4::qB,y4::yn::y7::y2::qm,yG::y4::yn::q2j,y4::yn::y7::q0F,y03::q3o,y03::yG::y4::q2j,y03::y4::y7::q0F,y4::y7::y3::q1F,yS::q0N,y01::y0f::q5,y0C::y0f::q5,y0f::y4::qe,y0f::y4::qK,y0F::y0f::q0j,y0f::y4::qy,y0f::q1s,yc::y0f::y4::qE,y0c::yS::q3t,y34::yS::q0j,y0c::yS::y4::q7,y35::qj,y35::yS::q0j,y35::y4::qe,yS::y0A::qe,yS::y4::q0M,yc::yS::y4::q10,y59::qj,yS::y4::qB,y7A::qj,y09::q0N,y0F::y4::y0o::q0,y4::y0o::qK,y4::y0o::qe,y4::y0o::qy,y34::y01::q0j]
def r_d_6_15:=[y0c::y01::y4::q7,y5z::y01::q0j,y4::y7::y5a::q0,y01::y4::qB,y5b::qj,y0c::y4::yn::q0O,y2v::y4::qK,y4::yn::y0::yF::q25,y0c::y4::yn::q7,y1x::y4::qK,y0c::yp::y4::q7,[y4,y7,yF,y2,yj,y1,y5],[y4,y7,yF,y2,yj,y5],y0c::y4::y7::q12,y2v::y4::qe,y2v::y4::qy,y4::y7::y0::y14::q25,yp::y4::y7::y14::q4,y4::y7::y14::q25,[y1M,y4,y7,y14,y2,y1],y0P::y0e::y4::q2j,[y0P,y0e,y4,y7,y2,y5],y0P::y4::y7::q25,yp::y1M::q3t,y0e::y1M::q3t,y0e::y1M::q20,y33::qj,y33::y4::qE,y33::y4::yn::q0,y4::yn::qB,y0O::y4::yn::qf,y7B::qj,y0N::y4::yn::q0O,y44::qj,y7C::qj,y7D::qj,y25::y4::yn::q0,y0U::y4::yn::q2j,y0A::q1s,yc::y0A::y4::qE,y36::y0A::q3k,y0A::q0I,y36::y0A::q5,y36::y0A::qf,y0A::y7::q9,y0A::y7::q6,yc::y0A::qE,y1x::y4::qe,y37::qj,y4::y7::y8::yt::qm,y37::q1s,[yV,y4,y7,y0,y8,yt,y1],y29::y2a::q5,yp::y2a::q5,yw::y2a::q5,y1x::y4::qy,y1x::q1s,yc::y1x::y4::qE,y4::y7::y7E::q0,yp::y4::qB,yc::yp::y4::y7::qS,yp::y4::q1Q,yV::yp::y4::q1B,yp::y00::q5]
def r_d_6_16:=[yc::y44::y4::qE,yc::yp::y3e::qE,yc::yp::y00::qE,y1g::y1n::q5,y1n::y7::qG,y1n::qB,y0O::y1n::qf,y2b::y1w::q5,y1g::y2b::q5,y2b::qB,y0O::y4::y1w::qf,y1g::y4::qB,[y4,y7,y0,y2,yj,y1,y0z],y22::y4::qB,y2s::y4::qB,[y4,y7,y0,y2,yj,y5i,y5],[y4,y7,y0,y2,yj,y0z],y4::qB,yv::q3o,yv::y4::y7::q0F,y0b::q3o,y0b::y4::y7::q0F,y4::y7::y2::y24::qm,[yV,y4,y7,y0,y2,y24,y1],y4::y7::y0::q1F,y4::y7::y8::q1F,y4::y7::y2::q1l,y4::y7::q1F,[yV,y4,y7,y8,y2,yh,y1],[yV,y4,y7,y2,yh,y1],[y4,y7,y8,y2,yh,y5,yT],[yP,y4,y7,y8,y2,yh,y5],[yG,y4,y7,y8,y2,y1,yk],[yG,y4,y7,y2,y1,yk],y00::y7::q9,y0p::q0x,y0p::q2g,y0W::y7::q9,y25::q0x,y4::y7::q0e,y4::y7::qX,y3e::yn::q5,y00::y7::y40::q0,yc::y9::y00::qf,y3f::q2g,[y0W,y7,y0,y2,y5A,y5],y3f::y0W::qf,y4::y7F::q5,yJ::y4::y3::q1F,yo::y4::q1F,y21::y4::q12,y1n::y2Z::q0,[y4,y3,y2,yj,y1,yH,y0z],[y22,y4,y3,y0,y2,y1,y0z],[y2s,y4,y3,y0,y2,y1,y0z],y9::q1K,[yv,y4,y3,y2,yh,y5,yT],[yP,yv,y4,y3,y2,yh,y5],y9::y4::y3::q0F,y3M::q02,[y0b,y4,y3,y2,yh,y5,yT],[yP,y0b,y4,y3,y2,yh,y5],y44::q0U,y0p::y4::yn::qY]
def r_d_6_17:=[y03::y0p::q3j,[y4,y3,y8,yh,y1,y0a,yk],y4::y3::y2::y5j::qz,y0X::q0k,y0p::y4::q0k,y0p::y4::y3::qm,y4::yM::y2::qm,y4::yM::q0F,y0X::y3::qJ,y0p::y4::y3::qJ,[y0p,y4,y3,y0,y1,yk],y0p::y4::y7G::qY,y0p::y4::yM::q1Y,y7H::y4::yM::q7,y00::yM::q0,y0W::yM::q0,y0p::y00::qY,y0W::y7I::q0]
def r_d_6:=((((r_d_6_0++r_d_6_1)++(r_d_6_2++r_d_6_3))++((r_d_6_4++r_d_6_5)++(r_d_6_6++(r_d_6_7++r_d_6_8))))++(((r_d_6_9++r_d_6_10)++(r_d_6_11++r_d_6_12))++((r_d_6_13++r_d_6_14)++(r_d_6_15++(r_d_6_16++r_d_6_17)))))
def r_x_6:=t16 r_d_6
def r_d_7_0:=[y0i::qh,y08::qj,y0f::qh,yB::yS::q0j,yc::yS::qh,yE::q0t,yE::qM,yE::qA,yc::yE::qq,yE::y3::q0q,yL::yB::yE::q0,yL::yc::yE::q3,yE::y4::q0a,y01::yE::q5,yE::q1t,yE::y4::qe,yp::yE::qj,yE::q0l,yc::yE::qj,y03::yE::q0j,yE::y4::q2N,yE::q0V,yy::q1R,yy::yx::q26,yy::y4::q0t,yy::y9::qh,yy::q1S,yy::yC::qd,yc::yy::y6::q3j,y07::qh,y4::y0H::q3,yL::yy::q3,yy::y4::ye::q0,yy::qj,y9::y4::y3::y0::qD,y4::y3::y0::q0J,y6::y4::y7::y0::qD,y6::y4::y3::y0::y0u::q4,y6::y4::y3::y0::q2F,y4::y3::q08,y9::q1R,y4::y3::yf::q0p,y4::q3A,[yC,y4,y3,yf,y2,y1],y6::y4::y7::qD,yo::y6::y4::qD,y6::y4::y3::y0u::qD,y0E::y6::q1R,y6::y4::y3::q2F,yc::y6::y4::q2p,[y6,y4,y3,yf,y2,y1,y5,yT],yP::y6::q1R,yx::y9::q26,yx::y4::y3::qn,yx::y6::y4::q2j,yo::yx::y6::y4::q4,yx::y6::y4::y3::qF,[yc,yx,y6,y4,y3,y1,y5],y1s::qh,yv::qj,yo::yv::q0j,yv::q0H,yc::yv::qh,yv::q19]
def r_d_7_1:=[y4::y3::q0h,y6::y4::q0I,y6::y4::yr::q0,y6::y4::q03,y6::q0t,y4::ye::q0t,yB::y4::q0t,y4::y7::y3::qi,y4::q0I,y4::y3::q28,y9::y4::y3::y0::q0p,y9::q1S,y9::yC::qd,y9::y6::qj,y9::y6::q2g,yo::y9::y6::q0j,y9::y6::y4::q3m,y9::y6::q0U,y9::q1I,y9::q29,y07::y9::qh,y9::y1f::qh,y1f::qh,y9::y4::y3::y0::y1t::q4,y2w::y9::qh,[y9,y4,y3,y0,y2,y1,y5,y2x],y2y::y9::qh,q2O,y9::q0W,yB::y9::qh,y9::q09,y9::y4::y7::qT,y9::qj,y9::q2g,yJ::y9::y4::qT,yo::y9::q0j,y9::q0H,y9::qN,y9::q02,yw::y9::y4::qT,y9::q19,y6::y4::y7::y0::q0p,y6::y4::y3::y0::q3g,y6::y4::y3::y0::q2h,y6::y4::y7::qQ,yo::y6::y4::qQ,y6::y4::y3::q1f,[y6,y4,y3,y0,y2,y1,yH,yd],yR::y6::q1S,y6::y4::y3::qU,yc::y6::y4::q2q,y6::y4::y3::y0::q2i,y0I::y6::q1S,yC::y6::q3t,yo::yC::y6::y4::q7,yC::y6::y4::qH,yc::yC::y6::q1N,y5B::qw,y45::qw,y45::qq,y6::yl::q5,yo::y6::yl::q0,y6::yl::y3::ql,y6::yl::q3m]
def r_d_7_2:=[y6::yl::y3::q6,yc::y6::yl::q3,yc::y6::yl::qY,y6::yl::y3::qo,y6::y0h::q3,y6::q27,y6::y3::q0q,y6::y3::q31,yL::qM,yL::yo::q1i,yL::q32,yL::q00,yL::yc::qw,yL::yc::qq,yL::q33,y2c::qM,y2c::qA,y4::y3::q2b,y6::y4::y7::y3::q6,yc::y6::y4::y7::qY,y09::qj,y4::y7::q2b,y0C::qj,y07::qj,yS::qM,y01::qM,y6::y4::y7::qK,y6::q1t,yp::y6::qj,y6::y4::y7::qy,y6::q1V,y6::y4::y7::qu,y6::q0l,y6::q1s,yc::y6::qj,yc::y6::y4::qE,y6::y4::y7::qo,y26::qh,y6::y4::q2u,y6::y4::q1r,yo::y6::y4::q6,yc::yo::y6::y4::q8,y6::y4::y3::y0::y8::qb,y6::q34,y6::y4::qL,y0R::q3p,y0R::qh,y1u::y6::q3j,y0N::y6::qd,yc::y6::q0U,yc::q1I,[y6,y4,y3,y0,y8,y1,y5,yU],yv::qA,y0b::qA,y6::y4::y3::y0::y8::qm,y6::y4::q0k,yG::y6::y4::y3::qF,[y6,y4,y3,y0,y8,y1,y5,yk],y6::y4::y3::qJ,yV::y6::y4::qH,[y6,y4,y3,y0,y8,y5,yT],yP::q1I,y6::y4::q2N,y6::q0V]
def r_d_7_3:=[yc::y6::y00::qY,y6::y4::y3::q0E,y0D::q3p,y0D::qh,y0U::y6::q26,y1v::y6::q3j,[y6,y3,y0,y2,y1,y5C,y5],y0i::qw,y08::q0t,y08::qM,y08::q00,y08::qA,yc::y08::qq,y07::qw,[y6,y3,y0,y2,y1,y7J,y5],y6::y0H::q3,yy::q0S,yy::yx::q1J,yy::y6::q0t,yy::q0t,y19::yy::q3,yy::q2O,yy::q0R,yy::q35,yy::y6::ye::q0,yy::qM,yy::q00,yy::qA,yc::yy::qq,y6::y3::y0::q08,y9::y6::y3::y0::qD,y6::y3::y0::q0J,y6::y7::y0::qD,y6::y3::y0::y0u::q4,y0E::qw,y6::y3::y0::q2F,y6::y3::q08,y9::q0S,y6::y3::yf::q0p,y6::q3A,[yC,y6,y3,yf,y2,y1],y6::y7::y3::qD,q17,yJ::q0S,yo::y6::qD,y6::y3::y0u::qD,y0E::q0S,y6::y3::yf::y8::q4,q0w,yw::q0S,yc::y6::q2p,[y6,y3,yf,y2,y1,y5,yT],yP::q0S,yx::y6::y3::y2::q0Q,yx::y9::q1J,yx::y6::y3::qn,yx::y6::ye::q0u,yx::y6::y7::q0u,yx::y6::q2j,yJ::yx::q1J,yo::yx::y6::q4,yx::y6::q1W,yx::q0T,yw::yx::q1J]
def r_d_7_4:=[[yc,yx,y6,y3,y1,y5],y1s::qw,yv::q0t,yv::y3::qi,yv::qM,yo::yv::q1i,yv::q32,yv::q00,yv::y6::y3::qO,yR::yv::qw,yv::y6::q3q,yc::yv::qw,yc::yv::qq,yv::q33,yv::y6::y3::q0b,yP::yv::qw,y9::y6::q0t,y9::q0t,[y6,y3,y0,y2,y1,yb,y5,yd],y6::y3::q0h,[yC,y6,y3,y0,y2,y1,yb],y6::ye::q0t,yB::y6::q0t,y6::y7::q0t,y6::y7::y3::qi,y6::y7::qc,y6::q0I,yJ::y6::y3::qi,yo::y6::qc,y6::yr::q0t,y6::yr::q3,y6::yr::qc,y6::yr::q0,y28::y6::qc,y6::y3::y0::y2::yg::q0Q,y6::q2K,y6::y3::y0::y8::y2::q0Q,y6::y3::q28,y6::q2L,y6::q03,yw::y6::y3::qi,yc::y6::q0t,yc::y6::y3::y0::q0Q,y6::y3::y0::yz::y2::q0Q,y6::q2M,yc::qq,[y6,y3,y0,y2,y1,yb,y5,yU],y6::y1m::q3,y6::y1m::q0,y19::qM,y19::yo::q1i,y19::q32,y19::q00,y19::yc::qw,y19::yc::qq,y19::q33,y07::q2O,y9::y1f::qw,y1f::qw,y9::y6::y3::y0::y1t::q4,y2w::q2O,y9::y6::q3q,yc::q2O,yc::y9::qq]
def r_d_7_5:=[y9::y6::y5s::q3,[y9,y6,y3,y0,y2,y1,y5,y2x],y2y::q2O,y9::y6::y3::y0::q0p,y9::q0R,y9::q35,y9::y6::ye::q3,yB::q2O,y9::y6::q2P,y9::y6::y7::qT,y9::qM,q0P,yJ::q2O,yJ::q1T,yo::y9::q1i,y9::q32,y9::q00,y9::y6::y3::qO,yR::q2O,y9::y6::q1X,[y9,y6,y3,y0,y8,y2,y5],y9::qA,y9::qt,yw::q2O,yw::q1T,y9::q33,y9::y6::y3::q0b,yP::q2O,y6::y7::y0::q0p,y6::y3::y0::q3g,y6::y3::y0::q2h,y0I::qw,y6::y7::y3::qQ,q18,yJ::q0R,yo::y6::qQ,y6::y3::q1f,[y6,y3,y0,y2,y1,yH,yd],yR::q0R,y6::y3::y0::y8::qn,q1q,yw::q0R,yc::y6::q2q,y6::y3::y0::q2i,y0I::q0R,yC::y6::ye::q1,yC::y6::y7::q1,yC::y6::q0O,yJ::q35,yo::yC::y6::q7,yC::y6::qs,yC::y6::qH,yw::q35,yc::yC::y6::qv,y6::yn::q3,y6::ye::q5,y6::ye::y3::q6,[y6,y3,y0,y2,y1,y5D,y5],y6::y3::q0a,yB::qM,yB::qA,y6::y3::q2b,yp::y6::q2P,yp::qw]
def r_d_7_6:=[y6::y7::q3m,y6::y7::q1X,y6::y7::y3::q6,yw::y6::q2P,yc::y6::y7::qY,y09::qM,y6::y7::q2b,y0C::qM,y07::qM,y6::y7::qK,y6::yn::q5,y6::y7::qe,y0F::qM,yp::qM,y6::y7::qy,y6::y7::ql,q0d,y6::y7::qO,yR::qM,y6::y7::q9,qZ,y6::y7::qx,yw::qM,yc::qM,yc::q0L,y6::y7::qo,y6::y7::q0b,yP::qM,y6::y26::q3,qM,y6::q2u,y6::q2Q,y6::q1r,yJ::q00,yJ::y6::q1X,yJ::qA,yJ::yc::qq,yo::y6::qu,yo::y6::q9,yo::y6::q6,yw::yo::q1i,yc::yo::y6::q8,y3b::qw,y6::y3::y0::y8::qb,yw::q00,y6::y3::qG,y0O::qw,y3b::q00,y3b::qq,q1D,y6::y3::y0::yj::qb,y6::qL,y0O::q00,y1I::qq,y0R::qw,[y6,y3,y0,y8,y1,yH,y5],y1u::qq,y0N::y6::q1,y6::y5u::q3,yR::qA,y03::qw,y6::y3::q0e,yG::y6::q1W,yw::qA]
def r_d_7_7:=[yw::qw,y6::y3::qX,yV::y6::qs,y6::q0X,yc::qA,yc::qt,[y6,y3,y0,y8,y1,y5,yU],y6::y3::q3n,y6::yn::y3::q6,y03::qA,y6::y3::y0::y8::qm,y6::q0k,yG::q0T,[y6,y3,y0,y8,y1,y5,yk],q1U,yV::y6::qH,[y6,y3,y0,y8,y1,y5,yT],q0Y,yP::qA,yP::qt,y1K::qw,y1K::q3,y6::q2N,yw::y6::y42::q0,yw::y6::yM::q0,y6::yM::q3,y6::yM::q0,y6::q1X,qA,yw::yc::qq,y6::y1L::q3,yc::y6::y1L::qY,yc::y1L::qY,y6::y1L::qY,q1p,y6::y3::q0E,y3Z::qw,y0D::qw,y0U::q1J,y1v::qq,y6::y2t::q3,y4::y5E::q3,y4::y5F::q5,y7K::qh,y4::y7::y3::q1C,y4::y7::q1C,yo::y4::q1C,y4::y3::y5G::q0,yN::y4::y7::y3::q6,y4::y7::y5G::q0,y4::y5E::q5,yN::yp::qj,yN::y4::y7::qu,yN::q0l,yN::q1s,yN::yc::y4::qE,y7L::qh,yN::y4::q1r,yN::yo::y4::q6,yN::y4::qL,yN::y4::q0k,yN::yG::y4::y3::qF,yN::y4::y3::qJ,yN::yV::y4::qH]
def r_d_7_8:=[yN::q0V,yq::yn::q3,yq::ye::q5,yq::y3::q0a,yB::yq::q5,yq::yn::q2P,yp::yq::q2P,yp::yq::q3,yq::y7::q1X,yq::y7::qK,yq::yn::q5,yq::y7::qe,y0F::yq::q5,yp::yq::q5,yq::y7::qy,yq::y7::ql,yq::y7::q9,yc::yq::q5,yq::y7::qo,yq::q2Q,y5v::q0,yo::yq::q9,yq::y3::qG,y0N::yq::q1,y03::yq::q3,yq::y3::q0e,yG::yq::q1W,yq::y3::qX,yV::yq::qs,yq::q2N,yq::yM::q3,yq::yM::q0,yq::y3::q0E,y0U::yq::q0u,y4::y7M::q3,y38::qh,y38::q0j,y0e::yl::qh,yl::y4::y3::qe,y01::yl::q5,yl::q1t,yp::yl::qj,yc::y00::yl::q3,y4::y5H::q3,y5I::qh,y4::ye::q27,yB::y4::q27,yc::y4::y0h::q3,y4::y0h::y0::y7N::q4,y4::y5H::q27,[y4,y0h,y0,y2,y7O,y1,y5],y7P::y4::q27,y5I::y4::q27,[y4,y0h,y0,y2,y1,y5,y7Q],y4::y0h::ql,y4::y0h::q9,yc::y4::q27,y4::y0h::qo,[y4,y7,y0,y2,y5J,y1,y5],yv::y3::q0q,y7R::qh,y4::y7::y3::q0q,y4::y7::q0q,yo::y4::q0q]
def r_d_7_9:=[[y4,y3,y0,y0n,y2,y5o,y1,y5],y4::y3::y0::y0n::y2::qb,yc::y4::y3::q0q,[y4,y3,y0,y0n,y2,y1,y5,y5p],[y4,y3,y0,y0n,y2,y1,y5,yU],yL::y0e::qh,y5m::qh,y4::q1y,yc::y3W::qh,yL::yc::q29,[y4,y3,y0,y2,y1,y5q,y5],[y4,ye,y3,y0,y2,y1,y5C,y5],y0i::q0W,y4::y3::y5x::q0,y0t::qj,y03::y4::ye::q0,y03::y4::yn::q0,y4::yn::y3::y14::q4,y0P::y4::yn::q0u,yp::y4::yn::qY,y4::yn::y3::y0::q25,y1M::y4::yn::q1,q1a,y4::ye::yM::q0,y5y::q3,y0e::qj,y0e::q2g,y4::ye::y7::q10,yp::y4::ye::q5,yp::y4::ye::qE,y4::ye::y7::q9,yw::y4::ye::q5,y29::qh,y0J::qj,y0J::y3::q1z,y29::y0J::q3,y0J::q5,y0J::q1X,yw::y0J::q3,y4::yn::q0a,y4::y7::q0a,y4::q2k,[y4,y3,y0,y2,y0x,y1,y3d],y43::q3i,yB::y01::q0j,yB::yp::qj,yB::yp::y4::qE,yw::yB::qj,y0f::q09,yS::y4::y3::qe,y4::y7::y3::y0o::q0,y4::y3::y0o::q0,yc::y01::qh,y03::qj,y4::yn::y3::q10,y0A::q2P,q1t,y4::y3::q0M,y2a::q2P,y4::y1Y::q5,yp::q0V,yp::qj,yp::q0U,yc::yp::q3j]
def r_d_7_10:=[y1g::qh,y4::y7::y3::qG,y4::y7::q1H,y0O::y4::y7::qT,y4::yn::y7::q9,y03::q0l,y4::y7::y3::q0e,yG::y4::y7::q1W,y4::y7::y3::qX,yV::y4::y7::qs,y0X::q2P,y00::q2P,y01::yS::q5,yS::y4::y7::y0::y7S::q4,yS::q2l,q2l,y0f::yS::qj,y0f::qj,yS::y4::y7::qK,yS::y4::qK,yS::q1t,yS::y4::qe,y0F::yS::q0j,yp::yS::qj,yS::y4::qy,yS::q1V,yS::q0l,yc::yS::qj,yS::y4::y7::qo,y01::q2m,q2m,y01::y4::q0N,y4::q0N,y01::y4::qK,y01::y4::qe,y0F::y01::q0j,y01::y4::qy,y01::q1V,y01::q0l,yc::y01::qj,y4::yn::y7::qK,y4::yn::qK,yp::y4::qK,y4::y7::yF::y2::qb,yR::y4::y7::yF::q4,[y4,y7,y0,y2,y7T,y1,y5],y34::qj,[y0c,y4,y7,y0,yF,y2,y1],y0c::q3t,y4::y7::y0::yF::y8::q4,y2v::qj,y4::yn::y7::y0::y14::q4,y4::yn::y7::y14::q4,y0P::y4::yn::q2j,yp::q1a,yp::y4::yn::qE,y0e::q1a,y0e::y4::yn::qf,y4::yn::y7::y0::q25,y1M::y4::yn::q0O,y4::yn::y7::qe,y4::yn::y7::q10,y4::yn::qe,y4::yn::qy]
def r_d_7_11:=[y4::yn::y7::ql,y4::yn::y7::qO,yR::q1a,y4::yn::y7::qx,yw::q1a,yc::q1a,y4::yn::y7::qo,y4::yn::y7::q0b,yP::q1a,y0A::q1t,y0A::qj,y0A::y7::qe,y0A::q5,y7U::y7::qe,yp::y4::qe,y7V::qj,[y4,y7,y0,y8,y2,yt,y1,y5],y4::y7::q0M,yc::y4::y7::q10,y2a::qj,y2a::q5,y0F::yp::qj,y0F::yp::y4::qE,yw::y0F::qj,yp::y1x::qj,y1x::qj,yp::y4::qy,yp::q1V,yp::q0l,yp::q1s,yc::yp::qj,yc::yp::y4::qE,y7W::qj,[y4,y7,y0,y8,y2,y1,y5,y0g],y5z::qj,y1n::y7::ql,y2b::y7::ql,y4::y1w::y7::ql,y1g::q1V,y1g::qj,[y4,y7,y2,yg,y1,yH,y5],y4::y7::y0::y8::y2::qb,y4::y7::y0::y2::yj::qb,[y4,y7,y0,y2,yj,yg,y5],y4::y7::qG,y4::qB,y0O::y4::q3l,y0O::q2g,y1I::qj,y1u::qj,y0N::q3t,yv::q0l,y0b::q0l,y0b::qj,[y4,y7,y0,y8,y2,y24,y1,y5],y4::y7::y0::q0e,y4::y7::q0e,yG::y4::y7::y8::q4,yc::q0l,yc::q0x,yc::qj,[y4,y7,y0,y8,y2,y1,y5,yk],y4::y7::qX,yV::y4::y7::q12]
def r_d_7_12:=[[y4,y7,y0,y8,y2,y0a,y5],[y4,y7,y0,y8,y2,y1,y5,yU],[y4,y7,y0,y8,y2,y5,yT],yP::q0x,y0X::q5,y3c::qj,y3c::q0j,y4::y7::y7X::q0,q0l,yw::yc::q2g,yc::y3e::q5,yc::y00::qj,yc::y00::q5,y00::qj,y00::q5,yc::y4::y7::y40::q0,y4::y7::y0::y1J::q4,y0W::qj,y0W::q5,y41::qj,y4::y7::q0E,y25::qj,y0U::y4::q2j,y1v::qj,[y4,y3,y0,y2,y3R,y1,y5],yJ::y4::q1H,yJ::y4::y3::q0e,yJ::y4::y3::qX,yJ::q29,yo::y4::qG,y0b::yo::q0j,yo::y4::q0e,yG::yo::y4::y8::q4,yo::y4::qX,yV::yo::y4::q12,yo::y0X::q0,yo::y00::q0j,yo::y00::q0,y1n::y3::qG,y0O::y1n::q3,y2b::y3::qG,[y4,y3,y2,yj,y1,yH,y5],y0b::q0H,y4::yM::ql,y22::q34,y2s::q34,y4::y1w::y3::qG,y32::q34,[y4,y3,y0,y2,yj,y1,y0z],y4::y2Z::ql,y0N::y4::y5M::q7,[y4,y3,y0,y8,y2,y1,yH,yk],y0N::q2a,yR::y4::y3::qX,yv::y4::y3::y0::y2::qm,yv::q1K,yG::yv::q26,yv::q2R,yv::y4::y3::q0F,yV::yv::qd,yv::q1b,yP::yv::q02,y0b::y4::y3::y0::y2::qm,y0b::q1K]
def r_d_7_13:=[y0b::yG::q26,y0b::yc::qh,y0b::q2R,y0b::y4::y3::q0F,y0b::yV::qd,y0b::q1b,yP::y0b::q02,y4::y7Y::q3,y0b::q19,y4::yn::y3::y2::qm,yG::y4::yn::q0u,y4::yn::y3::q0F,yV::y4::yn::q1,y4::yn::q0X,y03::q1K,y03::yG::q26,y03::y4::y3::q0F,y03::yV::qd,y03::y4::q0X,y4::y3::y0::y8::q1F,y4::y3::y0::q1F,yw::y4::q0k,y4::y3::y8::y2::q1l,y4::y3::y8::q1F,y4::y3::y2::q1l,y4::y3::q1F,[yV,y4,y3,y8,y2,yh,y1],[yV,y4,y3,y2,yh,y1],[y4,y3,y8,yh,y1,y0a,y5],[y4,y3,y8,y2,yh,y1,y5,yT],[y4,y3,y8,y2,yh,y5,yT],yP::y4::y3::q0e,[yP,y4,y3,y8,y2,yh,y5],[yG,y4,y3,y8,y2,y1,yk],[yG,y4,y3,y2,y1,yk],y4::yM::q9,yw::yc::y4::y3::qS,yw::y4::y3::qJ,y00::q1X,[y4,y3,y0,y8,y1,y0a,yk],y0X::q1X,y4::y0G::q9,y0p::qN,y0p::qh,y0p::q02,y0p::y4::qT,y0X::y3::q6,y0p::q0U,y0p::q3j,y0W::q1X,y0U::y4::q1W,y0X::q2N,y5N::y0X::q0,yc::y0X::qY,y5O::q2N,y7Z::y4::q2N,yw::yc::y4::yM::q1Y,y80::q0V,y5w::q0V,y4::yM::y0::y81::q4,y4::yn::yM::q0,[y4,yM,y0,y2,y1,y5,y82],yc::q0V,y4::yM::qo]
def r_d_7_14:=[yw::q29,yw::y0p::y4::qT,yc::y0p::q3j,yw::yc::y00::qY,yw::y0W::q3,yc::yv::q29,yc::y9::q29,y5P::qh,y5P::q29,y3f::qh,[y0W,y3,y0,y2,y1,y5A,y5],y3f::y0W::q3]
def r_d_7:=(((r_d_7_0++(r_d_7_1++r_d_7_2))++((r_d_7_3++r_d_7_4)++(r_d_7_5++r_d_7_6)))++(((r_d_7_7++r_d_7_8)++(r_d_7_9++r_d_7_10))++((r_d_7_11++r_d_7_12)++(r_d_7_13++r_d_7_14))))
def r_x_7:=t16 r_d_7
def r_d_8_0:=[y08::qh,yS::qh,yE::qw,yL::yE::q3,yB::yE::q0j,yE::qj,yE::qN,yE::y4::q3q,yw::yE::qh,yc::yE::qh,yy::q3p,yy::qh,y6::y4::y3::y0::qD,y6::q1R,yx::y6::q26,yv::qh,y6::y4::q0t,y4::q0t,y9::q3p,y9::qh,y6::y4::y3::y0::q0p,y6::q1S,yC::y6::qd,y6::yl::q3,yL::qw,y2c::qw,y6::q0W,yB::q3p,y6::q09,y6::qj,yJ::q3p,yo::y6::q0j,y6::q0H,y6::y4::q3m,y6::y4::y3::qO,yR::q3p,y6::qN,y6::q0U,y6::y4::q3q,yw::q3p,yc::q3p,yc::y6::q3j,y6::q19,y6::y4::y3::q0b,yP::q3p,y08::qw,yy::qw,y6::y3::y0::qD,q0S,yx::q1J,yv::qw,y6::q0t,y19::qw,q2O,y6::y3::y0::q0p,q0R,q35,y6::ye::q3,yB::qw,y6::q2P,qM,yJ::qw,yo::q1i,q32]
def r_d_8_1:=[q00,y6::y3::qO,yR::qw,y6::q1X,qA,y6::q3q,yw::qw,yc::qw,yc::qq,q33,y6::y3::q0b,yP::qw,qw,y4::y5F::q3,[y4,y3,y0,y2,y1,y83,y5],y4::y3::q1C,yN::q09,yN::qj,yJ::yN::qh,yN::yo::q0j,yN::y4::q3m,yN::qN,yN::q0U,yw::yN::qh,yN::yc::q3j,yq::ye::q3,yB::yq::q3,yq::q2P,yq::q5,yJ::yq::q3,yo::yq::q0,yq::y3::ql,yq::y3::qO,yR::yq::q3,yq::q1X,yq::q3q,yw::yq::q3,yc::yq::q3,yq::y3::qo,yq::y3::q0b,yP::yq::q3,y5B::qh,[y4,y3,y0,y2,y84,y1,y5],y45::qh,yl::q0W,yB::yl::qh,yl::q09,yl::qj,yo::yl::q0j,yl::q0H,yl::qN,yc::yl::qh,yl::q19,y4::y0h::q3,y4::q27,[y4,y3,y0,y2,y5J,y1,y5],y4::y3::q0q,yL::q0W,yL::yB::qh,yL::q09,yL::qj,yL::yo::q0j,yL::q0H,yL::qN]
def r_d_8_2:=[yL::yc::qh,yL::q19,y2c::qj,y2c::qN,y08::q0W,y0t::qh,y4::yn::ye::q3,y4::yn::q3,[y4,y3,y0,y2,y1,y85,y5],y86::q0W,y0e::qh,y4::ye::q5,y4::ye::q1X,yw::q0W,y0J::qh,y0J::q3,[y4,y3,y0,y2,y1,y5D,y5],y4::y3::q0a,yB::qj,yB::qN,yw::yB::qh,yS::q09,y01::q09,y01::qh,y4::y7::y3::qK,y4::yn::q2P,y4::y7::y3::qe,y4::y3::qe,y0F::q09,yp::q09,yp::qh,y4::y7::y3::ql,y4::y7::y3::qO,yR::q09,y4::y7::q1X,y4::y7::q3q,yw::q09,yc::q09,yS::qj,y01::qj,y4::y7::qK,q1a,q1t,y0F::qj,yp::qj,y4::y7::qy,q1V,y4::y7::qO,yR::qj,q0l,y4::y7::qx,yw::qj,yc::qj,y4::y7::qo,y4::y7::q0b,yP::qj,y87::qh,qj,[y4,y3,y0,y2,y3a,y1,y5],y4::q2Q,yJ::q0H,yJ::qN,yJ::yc::qh,yo::y4::ql]
def r_d_8_3:=[yo::y4::qO,yR::yo::q0j,yo::y4::q9,yo::y4::qx,yw::yo::q0j,yc::yo::q0j,y1n::y3::ql,y2b::y3::ql,[y4,y3,y2,yg,y1,yH,y5],y4::y3::y0::y8::y2::qb,yw::q0H,y4::y3::y0::y2::yj::qb,q34,[y4,y3,y0,y2,y1,y88,y5],y0O::q0H,y0O::qh,y1I::qh,y4::y5M::qO,y89::y4::qO,[yR,y4,y3,y2,y1,yH,y5],[y4,y3,y0,y8,y2,y1,yH,y5],y1u::qh,[y0N,y4,y3,y0,y2,y1,yH],y0N::qd,[y4,y3,y0,y2,y8a,y1,y5],yR::qN,yv::qN,y0b::qN,y0b::qh,y4::yn::q1X,y03::qN,y03::qh,y4::y3::y0::q0e,y4::y3::q0e,yG::y4::q1W,yw::qN,yw::q0U,yw::qh,yc::qN,yc::q02,yc::qh,[y4,y3,y0,y8,y2,y1,y5,yk],y4::y3::qX,yV::q2a,[y4,y3,y0,y8,y2,y1,y0a,y5],[y4,y3,y0,y8,y2,y0a,y5],y4::q0X,[y4,y3,y0,y8,y2,y1,y5,yU],[y4,y3,y0,y8,y2,y1,y5,yT],q1b,yP::qN,yP::q02,y0X::qh,y0X::q3q,y0X::q3,y5O::q3q,y4::y0G::q3,y4::y0G::qx,y4::q2N,y5N::y4::qx,y8b::qh,[yw,y4,y3,y0,y2,y0a,y5],[yc,y4,y3,y0,y1,y0a,y5],y8c::qh]
def r_d_8_4:=[yw::y4::y42::q0,yw::y4::yM::q3,yw::q0V,y4::yM::q3,q0V,qN,y4::q3q,yw::yc::qh,yw::yc::y4::qT,yw::yc::q3j,yw::q19,[yw,y4,y3,y0,y2,y5,yT],yP::yw::y4::qT,yc::y3e::q3,yc::y00::qh,yc::q29,y00::qh,q29,y4::y1Y::q3,y4::y3::y0::y1J::q4,y0W::qh,y0W::q3,y4::y3::q0E,y3Z::qh,y8d::qh,y0U::q26,y1v::qh,y8e::qh,[y4,y3,y0,y2,y8f,y1,y5]]
def r_d_8:=((r_d_8_0++r_d_8_1)++(r_d_8_2++(r_d_8_3++r_d_8_4)))
def r_x_8:=t16 r_d_8
def r_d_9:=[yE::qh,q3p,qw,yN::qh,yq::q3,yl::qh,yL::qh,y2c::qh,q0W,yB::qh,q09,qj,yJ::qh,yo::q0j,q0H,y4::y3::qO,yR::qh,qN,y4::q3q,yw::qh,yc::qh,q19,y4::y3::q0b,yP::qh]
def r_x_9:=t16 r_d_9
def r_d_10:=[qh]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem r_L:Lw true r_R r_T 11:=by
  have z:∀ s∈r_Z,SP true r_R r_T s:=zS 1 r_B s10_B s10_L (zS 17 r_B s1_B s1_L (zE 2 3 r_B s21_B s21_L (zS 17 r_B s4_B s4_L (zS 6 r_B s2_B s2_L (zS 14 r_B s4_B s4_L (zS 8 r_B s3_B s3_L (zS 3 r_B s9_B s9_L (zS 42 r_B s4_B s4_L (zS 3 r_B s1_B s1_L (zS 3 r_B s8_B s8_L (zS 0 r_B s22_B s22_L (zS 0 r_B s14_B s14_L (zS 16 r_B s3_B s3_L (zE 3 5 r_B s26_B s26_L (zE 0 2 r_B s31_B s31_L (zS 40 r_B s3_B s3_L (zS 50 r_B s7_B s7_L (zS 2 r_B s32_B s32_L (zS 0 r_B s0_B s0_L (zS 0 r_B s33_B s33_L (zS 5 r_B s3_B s3_L (zE 0 4 r_B s36_B s36_L (zE 1 2 r_B s37_B s37_L (zE 1 5 r_B s40_B s40_L (zS 2 r_B s42_B s42_L (zS 12 r_B s3_B s3_L (zE 1 3 r_B s43_B s43_L (zS 2 r_B s41_B s41_L (zS 1 r_B s6_B s6_L (zS 2 r_B s8_B s8_L (zE 0 3 r_B s10_B s10_L (zS 18 r_B s8_B s8_L (zS 7 r_B s4_B s4_L (zE 0 1 r_B s45_B s45_L (zS 34 r_B s38_B s38_L (zS 34 r_B s11_B s11_L (zE 1 4 r_B s42_B s42_L (zS 0 r_B s22_B s22_L (zS 49 r_B s7_B s7_L (zE 3 4 r_B s46_B s46_L (zN)))))))))))))))))))))))))))))))))))))))))
  have tp:TP true r_R r_T r_t:=mTP2 z
  have c:=mDC2 r_B tp 421 268435455 36 28 268435456 (oL [72057594306363393,4503599644147712,281474977759232,17592186109952,1099511631872,68719476992,4294967312,72057594306363393,4503599644147712,281474977759232,17592186109952,1099511631872,68719476992,4294967312,72057594306363393,4503599644147712,1048576]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffffff]) r_PM r_QM r_C16 r_K16
  have l3:=lSF2 r_d_3 0 [] (dH r_P 0 0 []) c (LN0 true r_T 2)
  have n3:5=r_d_3.length:=rfl
  have l4_0:=lSF2 r_d_4_0 5 r_x_3 (dH r_P 34 82 [0xfae0faefd002fd002f52f528f0dfd005faee08faef2ff2f84e1f305f3047448f52f29f0d4f0dfd0094]) c l3 n3
  have l4_1:=lSF2 r_d_4_1 5 r_x_3 (dH r_P 4 6 [7622441]) c l3 n3
  have l4:=(LNa l4_0 l4_1)
  have n4:70=r_d_4.length:=by decide +kernel
  have l5_0:=lSF2 r_d_5_0 70 r_x_4 (dH r_P 51 108 [0xfaefae0bf0bffd00b4f344fd00cf2ff2fd36406f30f304014b5f0b0bff248e0bef29e0befd014bdbebdbefd016f29fd0170400bd14bd]) c l4 n4
  have l5_1:=lSF2 r_d_5_1 70 r_x_4 (dH r_P 82 28 [0xb725454bd6fd01a2bdf1df1df250f250e0f252f350f35f87f35faef35f1dfaef1d232f872f1d2e132f25f87bff87f1df35484e324884825f0b0f0bf8880f8980,0xf8900faff8af8822b52af890bbe0]) c l4 n4
  have l5_2:=lSF2 r_d_5_2 70 r_x_4 (dH r_P 132 16 [0x20280e080f5300f53200fd020fd02022f694b52288f692fd020fd0202f5480e0f53f69820c4008f542e00280e022808f0bb52e08f542fd020a0e12280e084001,0x4008f313fd023f55f31fd023fd024f43fd024f43f554f31f1df32f3255f3b8f3b00f56f32f6af32f57fd002f6bf8bf6cf57f6bf44f56fd025f6c24f4562fd026,0xf58f6bf588f46f8b]) c l4 n4
  have l5_3:=lSF2 r_d_5_3 70 r_x_4 (dH r_P 99 122 [0x2240f44f45fd0270e0f55fd028f460fd027008fd1c3fd0280f250f319bff250f3190f25fd1c68f318fd1c620f5988f598f6dfd02a0f43fd02bf6d0fd02a008f8,0xcfd02bfd1ca8fd1caf8cf0dfd1c3fd02c0f3bfd1ca280f25f042fd02efd1c6f592f31fd02e0dfcd0e0b5f358f5af32f87f31f1db5f1dfd0319fd032852]) c l4 n4
  have l5_4:=lSF2 r_d_5_4 70 r_x_4 (dH r_P 159 66 [0xfd0330fd034bfdf0e0bff3c0f5b90f3cf8df3dbf0f5bf8d9f3df6ef6e0bff32fd00bf5740df4500cd0f3cf5bf8df3df8ef6ff8ecaf1df70f1dc4fd036c4f55b5,0x44f6fc4fd036c41e0cff70fd0388fd039f1de0b58afd1d5b5448f704fd1d54e0fb04848e3f0d8288fb01fd03afd03af5cf5c84e0fb1fd1d94e5fd00c5f2a574c,0xa52fd1db12cff2a449fd1db2e082242424554488445215cf55cf2b52e08f5c2b6a]) c l4 n4
  have l5_5:=lSF2 r_d_5_5 70 r_x_4 (dH r_P 219 120 [0x40145fd0388022f29fd03cf5df6bf2ff8bf6cbdf5d40bd14f44400f714f3045f714400414f5a40f4508f58f72084f72f460f6f4004748c448f5e4e101404080,0xf0bc400fd027040f3efd02814e004f0bc4f3eb51f47f5ec44f0bf0bc44114e00e01440400814c80f3c00fd0388f5b8f0b44f0bc41c88c0c00f0bb5f3bf8dfd03,0x8822f0bc4c0c8f0bf488e3f0d8f3d4848c08c48c0f0bf88b5f48001fd03f14f0b8f0bf0b2e0f0b2e0b528cff5f441f8f2e0822424241188b50800ab6]) c l4 n4
  have l5_6:=lSF2 r_d_5_6 70 r_x_4 (dH r_P 77 23 [0xf0df3e4f0df47fd0400e02280e08100f6042f60b5b5f0bb5e0f0db5b5482f90b6f618e04b5f4840c0c09f90119f61fafcd9f8a0bbf0bb528f0b2f0bf0bf2ff30,0xf5ef91bff0bc54f5f7f8f44]) c l4 n4
  have l5:=(LNa (LNa l5_0 (LNa l5_1 l5_2)) (LNa (LNa l5_3 l5_4) (LNa l5_5 l5_6)))
  have n5:430=r_d_5.length:=by decide +kernel
  have l6_0:=lSF2 r_d_6_0 430 r_x_5 (dH r_P 359 23 [0x2310be3be300be33be336633f083f08b2b206b7b20fd04460beb20b70e022b73b70b700b73018b72b732b70022f25bf0fd039121821303030e020e03030e032,0xfd045020e42028083f25f25334f253bff25bff25f253bf503bc32b6bbbb023e0fd0393fd0473fd0473bc22f52f342e0322bb2e0f162bb42bb32bb82323bb234,0x22fb22e0ba2ba2f5222b52bb28bbe122bbe0ac2fd02ebbaf34bb342323bb28e138384800f520e1f34f25b5bbafd04cbb08bb500800bb80e53bdbd0330b5e33b5,0x372b520e12282020ba0ba0e28080e18036403bf03b53b5e03b52b5e03b53b51124363e00e0bf03320e3200223020f31301f31f3131133f3133f313f31f2ff1d3,0x11fd02ef2f1393349393e19]) c l5 n5
  have l6_1:=lSF2 r_d_6_1 430 r_x_5 (dH r_P 292 62 [0xbf00f2ff250e115be3bf039f305f30030f295f29030e0f27d100640d133bf30033bfe000240e0bfcd00bf0e2f272bf0e05112e002e3d80e0f27bf0fd04f91b,0xe403f8a3003f5349f695fd0503030fd00b100bfbf0300cd00302200b5f2ffd047b5f54f52b5b5f1eb5f34b5f31b5f5421b581b3b3b5b58b5b34142414f16caf5,0x54455224b842caca882889ca442855829929244292e10020e42e00e2bad00e1d0d0cf0e0ba0e080e0ba0e1ba0c200c2c29008040530e13e0b70e2b7e00b7b720,0xe12e00e140e0b30e1d0d0cf0e480e0580e030f92f433e0f323f0833b2b2030]) c l5 n5
  have l6_2:=lSF2 r_d_6_2 430 r_x_5 (dH r_P 447 44 [0xf4300f32fd055f3b300f3b344663e5f56322f6a3f560cbf57f3bf11b2f6a940f8bbdcbf6cb26b7b20fd05867beb200f530f443e0003e3d83f453b7b7f58344d8,0x10f45cbf46f440f11f5804fd1c4cbfb3d8fd059d8170081cbb81f92b2b8d3d3f69f57f46d3070f11f11b80e01707070cb0e0f54c4f6c0fb30e2f590f6d04010c,0xb0cb008f8cc400f0600f27f18c40f24f930f240f930f5a8b5b5f5a0e0d1400cd14f59f24f6dbab5f8cb381b5b304400de40024420e02bf82c0de2284f2402002,0xe0f242dedefd05d01acd0f3ca1fd05ea1a9f5b0440e15f2424420042500282c08202e1f932f3df6ef3df6eb62c82b5b62c02ba0c002e0b5282e1ba2c82ba2ba2,0xba2c02f5a2f3cf3d88f5bf6e105824f8ef6fbe0f7023befd1d56250fb06060f70f8e3f5cfb0f8e0bf304befb03e1bebe33fb1fd0144040bd0fb1fd1d91060bef,0x6f2f5c2fd05ff6f022fd1d5205112e6fd0602e0fd0612e2f2afd1dbbe3f8e2f5d63e2f083f2a3322f71fd016f72f5d3fd1db34f5ed0f714bdf6f1fd062c26c2f,0x5d52bef72f5e6fd0623e2f083f7033f3efd017f47f48]) c l5 n5
  have l6_3:=lSF2 r_d_6_3 430 r_x_5 (dH r_P 373 46 [0x40bd0fb114f3ef714f490f060060f5cf18c4f476fd063f5f0b000fb017f48f5d400bd0fd1d914bdf49400f8f144661c2e01c21b0f5f1e0243be40f60be2fd06,0x53f902f61b72e100232e1f732f9122f616f9020172fb46262432e0b7b7220422fd1ec24f9104014fd1ec5f61017fb42432e132e0324232e03232442bb2bd3bd2,0x132243225263f9062f946322300346d762e1fb5fd01afd1eff94f73d73fd1f0f914fb5bd12fd067f4a6f615f942be6fd1effd1f06fd0674f4a50fd1ecfb5f620,0x26fd0680fb4f94f600bdf624b00f74fd0160e0f75fd0240e3aafd1f3fd06bf1dfd1f4dffd1f3bfe00e032fd06ccdfd1f4c5fd1f3f1ef1d1b521b519a13212fd0,0x6db6fd1f44e1bf0d8fd06ebf0017f06044c4c400f060c81b54b6c8f0bc8b524f2bf33f043f2b2fb6f76f3fb0330e1bff2b3322f740fd1faf76332e05334fd1fb,0xfd1fcfd1fd0e133bf4f750fd1fefd1fd332e0520023240]) c l5 n5
  have l6_4:=lSF2 r_d_6_4 430 r_x_5 (dH r_P 589 37 [0x2f33fb62fd1fe20c22200202f3322fd1fb2202c222bbbb22c2f76fd1fd52f04fd1fafd1fc2025002f4bf7744fb7fd20333ab4fd02e2f4b2e04b43fb8fb93f95f,0xd06bf1dfbafbb2fbcf962f4bfd20bfd20c0b0f2bfb8fbdf77f2b334f25f773e0dff25f253fb7fb933bfe005f9524fba232fbbfd06c05f04f332fbcfbd2bff332,0x25bbbb2cd2e0fd203f962e3fb7bcfd203b64bbe124434223e0c53fd0473e0fb8fb93bc22f1ef1dfbefbf2e032e0ca2e0f954e12bb2afbabb2bbfd210b4223bb2,0xfbbfd06d4a4bb2bb2e0b62e4fbcf962b6fbe242f1e242bb22bbe0c24422bbbbaac2f4b5afbfbb24fd20bb4223bb2fd20cbc3bc37788334e08f97f3644fd2124e,0x234224884825b622b622b6b62a2822f972424285524bffd072fd06ebf0fc0bcf064bff060f78bf0fd073bcb000f3f0fb6fbdfbef97224f06bf00f06f78b0b0f9,0x8fc1f99fd21a5f060e04b0f0600f76f77fbff36554fd21cb0f99fd073b0fd21a0e13bf334e00f06b000202e1324025f06502e0f062200202e1424005522bbbb4,0x5fd21d820e040e322800bbfd21d4c5c8fd04cbbbbafc0bb44bbbbf2cbb4b0fd21e0e23e1bf440fd21fb02fd21e50e0202e1f0624200252e0fd21f5f78020e52,0xe00e12fd2204020e1240e02e00020220cff2cb6bbe052b62e3f982c82f2c2f0b2bb2b6bbbbb62f9a2e0b6b62b6b62a282244fc12424282af99bbfd07520f9bb0,0xabb00bbb6bbfc2bbe1c30bbb6bbe0b6aabbbb]) c l5 n5
  have l6_5:=lSF2 r_d_6_5 430 r_x_5 (dH r_P 652 103 [0xfd21abb8bbfd224bbb65bbbbaabbb6c3cfb6bbbbb60e12e1bf4b002b000202e1f062424005522bbbb50c2b00e1c280e040e24054bbfc2a0e0bbc3fd21cbbe10b,0xbc8f9bbbe0c3bbbb344fd224030e13300303320e130e3330e220e02fd0770020220020220cf002f630e0f79f63dfbfdf3dfdf003bd0f6333003e00e02fc30e2f,0x792cd22cdcd2fd229220e07cdcd202e1c53c53c5c5b5b5337722fc4c5ca2e1322ca2ca2b5b52ca2fd078b622b6b62fd22b2e0b52e0afc422a22c5c5f9c2b0fd2,0x2d0c5770f060e0fd22efd22f0e4f79fc4c42070f9dc40c40e1700b00e0f63c57b000bf0e4337bd0e120e42e00e32e00220202fc50e22e10220cf0e120e0b0e00,0xb0cf05fd078cf00402e5fd22d22a00200a8a28aa2200202e5fd22e2002a82b6fc6228b6e02e2fd07740e020fd0770fc3fd2298b6fd22b28b6fd2342fd2352f9c,0xfd22f002fc582b68b600a8b6b6880b68b60b622b6b62fc62e0b52e1f9d22a2ab6a020e42270e220e02b60e22e00070220a23f9eb7220032e032fd23822f9efd2,0x38f9e3e00e0303320e22e002e00e020220e320e120c2f9ec20c20c29003e00e0303320e22e002e00e020220e22d0fd238d00e0d00d0cf0e020e08008400bf140,0xf7a00b00d1170400140e0501900c6c080f24f09400cd140f7af240040140e141c60401404140e55001740e014004004cd040140]) c l5 n5
  have l6_6:=lSF2 r_d_6_6 430 r_x_5 (dH r_P 505 78 [0x5017021f37f4cf1b00f2b00f3792d1d100bffc7f330f4c9fc72c223be233be330e1bf0fd23e0e0d10d10e1220e0f9f0fd07c0f7b9e11101093f372fd241fc8f,0x4d13e1b5b53f373922fc9fd023fd244fc8332e01331fd245fd246f4033b5b53911f4efd024fa0f40332e01d0fc9f4e44afd24afd24b4f4cfd2412fa01fd07ec2,0x2e0f4c29fd2452e1c2221122c2fc8f4012f1bfd244fd2462fd07e212923219393e2883922cfcf9e0313e08874cfcf9e022922192e0992e191f74c2f5df945d0f,0x71fb54bd2f72fd1efbe6f74f8efd24d22fa1d8f906fd24ffcaf11640172fd24f2fd23e2fd2512200202e00e220220e3f740fd07f97fb60e0f270fd2419200fd2,0x52f740e1fd2530fcb90100d10e1d10fa1fcaf760d10fc89fd2510e270b000d117503e2fd0553fa2fcc33f7c3fd25a322fd25b3fd25cfd025fd25dfa133003d76,0x3fcd3fd25ffd260fd026fcefcaf7c3fa3fd2639fd264fd25afcf03fcdd73fd26692fd25ffd23e2fd25126642002e23220022fd2672e102e00e020220e1fd25b3,0xfd2680fd016fd2690fd25cfd260f740e0bf0fc9cffd2630fd26700fd0160e08f4f0fd26b0e1d1f740fd07f9d1fd25dfcefd1fa0e0d10d1fd2449200fd270f740,0xe1d10fd27190982e0020220e13e00e2330e32e002e00202e0020220126bef5efd1f0f7540fd272]) c l5 n5
  have l6_7:=lSF2 r_d_6_7 430 r_x_5 (dH r_P 442 72 [0x2f75f73d73fd2730fa4fd1fb0fc70fd245920fd2750e0fd2760fd2779090f750fd0809f5efd273fd1fc0e2fd24690e0fa5f750e1fd27990fa40e1fa40fd1fd0,0xf40900fd27a9fd27bfd27c0fd024fd27d0f750e0f4ecffd27a0e1fd0240e08fd27e0fd27f00f750fd0809fa4fd1fe0e1fc7fa0900200fd280f750e1fa40fd281,0x9098bf002202e00202e0020220100fd27d05fd269400140fd27e44fd0450cd0fd24acffd2720fd27f00fd0450e38fd2820fd283cf010f4f4014bdbdfd0810e2f,0xd24bcfbd0fd26b0e0fd08140e2800fd284cf0e120fa450021500f9ffd2522fd2802fd285fd2868050e0fd07cfd2532fd2850fd28790e520c2f4ac20e0c20c290,0xf7b8fcb2fd2811fd286fd287020202f9f2e1fd2752002fd28822c0c002fd0770e2220220020220cffd07cfd2762fd2880fd28990500112e002e40c20c20c290,0x911012e0f7b22fd2772e1fd28929112e0992192e0992e192e00e020220e42f04fd270fa52205fd28b82f1b8fd271fd2792fd28b2100502d00e1d0d0cf0e020e,0x80e020e120c200c2c29008020e242d00e1d0d0cf0e220e080e0205800303fa6fa660032]) c l5 n5
  have l6_8:=lSF2 r_d_6_8 430 r_x_5 (dH r_P 353 32 [0xbdfd28e062befd082fd28f0fd290dffd291004fd28f0c6fd292002fd290b55fd291fd293cdfd29300cd40f6400f6400d12d100bffd295fd2952fd2960e1fd29,0x6fd29700400fd298b5b52f4bfa7882fd29a05500f270e3fd298f640015fd29bf7df77f63fa7fd29a2d10e02d10e19dffd29d9fd29e85fd29dfd29f1cdfd29f00,0x2fd29e09e01fb7df1101fd203cd32b51fb8f37fd2a0fa7f37311f31fa73e0fd1f3fb9f1d33f313dffd2a1f1d3b51f9524ab54fd06bfd2a1fa8b51fbcf1bf4c2f,0xd2a02fd06bf4c21e12fd1f4f962e2cd2e11fd20b32fd20c879f7efd29a93349fd29adf3df3e39dfdffd2a43852285992f7e2fd083cd19225cd22cd2e511fa62b,0xebf440300fd2a5fd29bfd24d0fd2a6f7d40e1fa9dffd2a8f64fa9bffd290dffd2a900bff6407d1bfdffd04fdf0e22bfd100da10e1d1711fd2a5fd2a6fbdf79d1,0xfd2aad100fd2a0f7ebffd2abbffd2acbffd2adfd2ae0f270dffd2affd04ffd29e7903461fd2b003fd2b1d1fd2b030bffd050fd29b3e0fd2b230fd2b3fd0333fd,0x2b4fcc3e2f5333fd00bf7dfd2b5fd034]) c l5 n5
  have l6_9:=lSF2 r_d_6_9 430 r_x_5 (dH r_P 376 25 [0x4fd2b6dffd2b75fd050fd2b830fd2b2fd00b10fd2b90bf0044fd28fdf0e0f64fd2bafd2b3fd2b5bfdf00fd2a1dffd2b6dfbfbfdfdf90e032f270fd085002e1bf,0xfd2bb0bf40e0fd2bcf270e2fd0862e30e05112e002e300fd2b90fd2bdcd502320040fd2ba00f09fa9fd2c0bfc640440e3fd2a8fd2bcbffd2c0cd00f60fd28efd,0x29244cd0411fd087cdfd2c10fa8cdfd087cde0fd2c2cdfd2c3cd4400f09fd0882cdfd2c400fd2a9fd2c40e0150e0fd2aa2fd2c50fd2c690e05f24fd2c50f9f2f,0xd2ab2fd2c7fd2c8bf0e2fd2ac2b51fd2c6f7b2fd2ad2fd2c787992fd2ae2fd2c81fd0892cdfd2c9129210202e4002e10cdf9f2bf2452c0c02e8cd2e2cdcd20e0,0x7cdcd202e11105cdf7b21e12e6cde02e0cdcd292272e30e0bf2fd2970e2fd2972e10022fd2bd25023200100fd2affd2c911c4f1e11011b64c0242c008c0e11f1,0xefd2cafd2cb11f1ec5b51fc9fd2a144fd2cac544f1d1fd2ccc51e0fd2cdfd2ce11cafd2ccf1e1fd2cf1f1d1f1ec5191fbefc4f4db5fd241fd2a0c4c411f1efd2,0xd0f1efd2d1f1dc4c411f18911]) c l5 n5
  have l6_10:=lSF2 r_d_6_10 430 r_x_5 (dH r_P 751 92 [0x1f181b5c511f18fbfc5fc8fa7771e1f1833b5133771e0f1df1812e0b52e01314411f181fd08a1e0f18112e0b52e0142fd08b241e0211441b5b54b54b5b5d04fd,0x8c4b5f0d4b51b5b511b544fd2d488fd2cc4e1fd2d54e1f1e44a44c0fd2d644fd08db6fd24bb5fd24afa8441fd2cdfd2ce114fd08df1eb644fd2d5b6411441cf,0x112b5141c3fd2d4fd08e14afd2d71c3f09b5b5a4fd2cff654c0fd2d6c04f09c3fd2d7c3c331224e124191211228822119112212b64b3cf2e6b62424fd2d022b6,0x2c022c0fd09022fd2d8fd2d9c0c0b62fb22e0b6b62f1e2b52e0afd2d122a22c5c51fd2da11fd2d81e02e091e092e08221192cf2fd2d9221e0fd2db11fd09122b,0x5122771e02212e0b52e01f18142f1e241e021e1c2b5e088b5144b5e01e1fd2dc33b513e01e1fd03afd2db11fd2dc11fd0912e0b52e01f18142f1e241e0211245,0xfd2dd7f3677c4f18c4c4fd2dec4e0f97c4989f7e224fd2dffd092c447e188447c47177f3679fd29a5571773788334e1c4711232e082232442541142f264ca44f,0xd2e04e05442494fd2e124fd2124caca299292fd2a4544544ca4942fd2e2525fd2e329fd2e22e2c41122992e0822424245588445259fd2e35e27115cf22b5b522,0x11fd2dd2a22a2a2e0b52212fd2de2b62fd2e42e0a2ab6ab622b68b62fd2e48242b6b622882e2424fd2df22a557177278822747727112a22aa2e0822c42424245,0x5001b000271727b7766177204772717f3e040fd2e5f47fa6020fd094f48040e044c4fd2e5f60f4944f624c4bd014004e0c44e10440fd2e64fd2e74e3c44414f0,0x601f18c4fd07202fd2e92454fd0724fd2e942fd2ea4421fd2ea4e124143e2f323f703e02fd2ebfd03cfd2ecfd2ed]) c l5 n5
  have l6_11:=lSF2 r_d_6_11 430 r_x_5 (dH r_P 640 24 [0xf56f7cfd2eefd2eff3bfd2f0fd2f1fd25af6a7fd25b40fd2f2fb114fd2ebfd25cfd2eefd2f3f0606f5cf18c4fd2ecd8fd0956b00fb017fd2edfa130fd2b2fd2,0xebfd2b34004fd2f4fd2ecfd2a5201fd094fd2edfd29b050f454fd2f5fd2f6f4405fd2f7f581740fd2f80414fd2b5fd2f5fd2f9f0600d80daf18c4fd2a6fd096f,0xd2fab000117f7dfd2f0fcd40fd1ecfd260fd2fb2f112fd097fb4fca0071b0fa3fd2fcfd2eefd2f54fd2fc00fd263fd2b6fd2ca4004e30048bc484fd2fdfd2fe4,0x4f361e044fd2effd2f6b0c5d3d3fd264fd2b7114e1fd2ff14c4c40c4fd2ff40514b0fd300b00517500fd2f1fd2f7b07fcffd2b817f11fd2f1007755b07733003,0x37755fd09874b0fd3020dafd06efd099577fd26811fd09a1010404014c40bf700c400717f06700fd269017b07fd30077fd302740404f067e0c4700477417fd2b,0x900400b00e01700404144fd2e604404fd3030e0fa90fd304fd2cc840f0f0ca40e040bf0e2808bc0040471400447f4f0e0144744fd2e644fd303474e10014e2f0,0x60e0f7a00fd2a8fd2cdc4fd2fd0400f06bf0e4c400840fd305c44010fd2f3fd2f4fd2f9fd2fb04f0640c4f7afd306fd26b0e041fd2ce14c404fd2fe40c4fd2e6,0xfd3074e011404f060c440c4404c441fd30814c4fd2ba0040e04c440e014400408004040c4400f64144040e180e0bf71b00fd3040e3b000fd290174091b00e1fd,0x2a940e4fd30af36b0bfc577fd30ac5711f367705b001700da70e177b07d101775b0717b071700fd2aafd30b0f060d1fd30c907f18c41fd30d7fd30e7004c4c4f,0xd30f4c40f24fd30b00f060fd252fd2abfd2d0fd2dffd072fd30db042200b0b08fd310fd311fd312fd038fd3138fd314f06c4fd315fd316fd09c0e1f06bf0e2fd,0x2acfd2d1c42070fd317c40c4]) c l5 n5
  have l6_12:=lSF2 r_d_6_12 430 r_x_5 (dH r_P 866 110 [0xfd311c41107f98f9dfd30cb5fcbfd2adf18911fd30ffd310fd312fd317f0bc4c411c4c411fd318c4e1f18c4c4fc1c4989fd2aefd30e4224fd313fd314c447e1f,0x990e01c40fd319c41fd31a00fd315fd09d0e3c4001c4701091c4100c4700fd21ac4901c41c44fd316fd09ec44001c400bfb000d11700d10507040020e12170e1,0xbf0177f060e1f27f18c4100f06bf0e170f18c401da5540e1fd298c5440040e14407110b000bf701fd3194641fd31a004e00e0140e3140e0b00e2fd2af1940e67,0xb000fd29e1750e0fd31e0e12fd09f0040e1bf144040040e0840c40040e1fd2bb140e4800fd31e004c40e044040e014400814f065fd31f8f181fd31f0e320021,0x2004e0040c44e00e1fd2bc140440e484014042242422f062e100202e1005582c0fd3202284c0c000200242e00220e02e10220cf1e0f18112e0b52212c82fd320,0x221121e092fd3212e11e0922442c42e0822424241e201120e121202400501201b00e1fd2bd1720e170e0800b60e1cd1a0e0b640e280e014e004bd0040e214040,0xe040e44400484fd32280e1fd2d44fd30444fd323440e0fd2c00fd323fd2d580e140a0afd32480e08b60e1fd2c1fd306fd081040fd325cf041440414fd2e6440f,0xd2e74f2cb6fd325b5fd283fd2c21fd3261fd305fd308114f2cf2cb644fd324b64114e11440e1fd2c31440e140e080040e1cd1440c40e0440e48401404e0c5b51,0xc3fd3220e02a1b0004fd0a01c8ab61919110b00e1fd2c40e0b040e15030e030e0330e1f0b1c8020f240044002fd0a1040b60e08080e02280e082e7fd30a22c8f,0xbf0b2c82c82c82fd03820e12e00e02fd0a20070220100200b0b00e1fd2951a0e0b0b000501a015b001a0e3b000fd2961a002200220e02fd2c52e0424fd30b2e,0x440e0200582c0fd090228402f040e22400bdbd0e1220e12208f2ca02e1b5b52fd2c62e099fd30c2c82f2c2f0b112e0a0fd328c3091a07]) c l5 n5
  have l6_13:=lSF2 r_d_6_13 430 r_x_5 (dH r_P 814 82 [0x9959c3a1a2e002e8b05582c0fd09022842b0fd07222fd0a3c0c002e20442500282c082e5b02fd2e92c0c02b6f0b42c8f0bb6c8b5b3b3b62c82fd30fc8f0bf0bb,0x6c8b6c8b6c8b6c811b6a2fd3290b60f240e1fd32a4020e12b60ea2e1424002042fd32bfd32c224fd0a40fd32d22b68c0c0b652ebfd31022b62c82b64c0c8f2cf,0xd32b2c02b62c008fd311c0b62c02c04c04b6c8c0b6b6408b6c0c0b6b60502e4c8f2cf0bfd32afd32c2fd2862fd2c72c0fd0902fd32eb3c82c82fd2eafd3122fd,0x31f2fd320c02c02f2cc8b6c8fd32fc8b6b6fd090c0c8b62e0b6b62f2cb6b622882e2424fd31322a2a84fd3308448448448484884884e584fd0a4288fd2c84e2f,0xd314884e0884fd315c0fd0a52c08ab6ac0f3c0c30c0b6c0fd331c0c0b6c0e0008c0b684aac8b6b6ab6c02858fd316c0c08c0fd332c08b6458c0b6f5b8c3fd32d,0xc0b6c0c0aa8c0b68b6c02e0b6b62f2c2b52e1fd31722a2ab6a1fd333b5ab6fd33491fd32e81e1298282992e1988288292b32b322112a2b6f9a2e1f1bb5b52b5b,0x52f1b12b5fd335fd33644fd318242fd330242a0b0002020e01fd3191fd0a610b00e0a40e2fd2c9190050190100cdfd33707cd1e0fc2cdfd32801e1cd11fd331c,0xd1cd1cd11fd224cf1e19919fd3381019fd332cf91191120e12120e024005012010e170b000fd2971700f24200202e2424f062005582b6f2c2284b6b620e1240e,0x2e00070220a2e0b52212f181b62f2c2f0b1121e02e0a1e0a2e082244c424242477f8f10e1101500b00e0190e054bbfd33733137413e088131cf91911970c4cb,0xcb00817f06fd33a8f18fd33a22f2cfd33a2d8051801018b7e077200172071d3e11e05505fd33bcbcbb0c5701fd33bc5181cb71fd33c5fd098fd33c2050e17c4,0xcb075cb00817f060fd33e8f18fd33eb586b76b71b70b7002b00e35081e12890e05012e1f2c22fd33e2]) c l5 n5
  have l6_14:=lSF2 r_d_6_14 430 r_x_5 (dH r_P 199 110 [0x220e3b2d3e0f16d3f14b2d340e52232be366be35e311551174be2674fd0a8fd33f00746fd33f5522112e01e02191e1818772211221211c821e17e217e02840,0xb0fd2e6b804177fd2e7fd072bd5f178b0b8b0c57f19b51b802fd2e90711fd2ea20fd340b700fd34000f32fd340fd05530f3b0f56fd341faaf4338f6a03fd00bf,0xd0abd3b20fd341cbd3b2d3f92faafd0abd3f57d3e000fd343fd3430b2b20060f8bb8076f6c60e0fd340fd344d803f450fd345f443f5880]) c l5 n5
  have l6_15:=lSF2 r_d_6_15 430 r_x_5 (dH r_P 246 44 [0xb2d3b2d3b2fd3454d3f46d3e000fd1c40fb360e0d8bc7b8d35b2fd346c57f36711f92fd34611b0c5b2155fd34711b2fd347b2141e0b21fd2fd08bccbb0fd2fec,0xbcb00b87b88f12b88fd348b8b87fd2ff14b2b8d333fd33b22b833cb4403053b03003b033c533c522383811841e233fd33c511b07517fd300b8051775b8018005,0x8181b80505588100b8581140180b85180fd050560e13f083b2e0f08fd349fd0adf0831532660b07177b2fd34911fd34af077e1b2fd34b11007b2b2fd0ad55075,0xfd34ab0fd34c0fd34cfd34b75fd00b0b0bffd3027708]) c l5 n5
  have l6_16:=lSF2 r_d_6_16 430 r_x_5 (dH r_P 322 65 [0x400bf717b87c47c400b877400b87e01704b80e0b841840e37c4b8074b80081744b818040fd303b87fd305f7fc58b8017f59f6dfd30774b8b8017f8c1fd30811,0xb5b5fd348c511c8f7ff7fc5f0b1e17707c400b8074b8008170bffd0b08f24f7fb5fd04f80f93fd30d4fd30e4fd30fc5c51fd310b5c88fd311c0c00f5afd30afd,0x312fd33afd33e22c8c8f7fc5c0c8f7ffd313f0d8e2f36fd3148848b88fd315c08f128fd316c0f7ffd317f0db5b5c5b52b50b0017b001757707b20b07171fd31a,0x4e0f060f7f8f18f7fb58d8051850d193643e093300393b539e13143e09330bf058f7ffd31f2e2f7f2e1fd32022fd0b1fd35041421fd351282822fd3212e042b8,0xca2ca4881e088130e2fd324ac1c8850bfbf8f3c8f5b1fd04fcdf3df6e0b0b0018]) c l5 n5
  have l6_17:=lSF2 r_d_6_17 430 r_x_5 (dH r_P 66 107 [0xbafd352fd32f00bab00e150ba80fd35280e22fd0a20e281e1b51bab51188fd352b58b51701d3e01d311d340e030e13317740e13b574]) c l5 n5
  have l6:=(LNa (LNa (LNa (LNa l6_0 l6_1) (LNa l6_2 l6_3)) (LNa (LNa l6_4 l6_5) (LNa l6_6 (LNa l6_7 l6_8)))) (LNa (LNa (LNa l6_9 l6_10) (LNa l6_11 l6_12)) (LNa (LNa l6_13 l6_14) (LNa l6_15 (LNa l6_16 l6_17)))))
  have n6:1106=r_d_6.length:=by decide +kernel
  have l7_0:=lSF2 r_d_7_0 1106 r_x_6 (dH r_P 1989 22 [0x5be00b111f52be0be00be044060062b78118b1bee1b1befd0b4befd0b5bef34f2fbee0fd0b62216330e03303b8f17bf30066330e03f34f2f831f191389633663,0xb031166112202002024420e04402b76006811822b12e0ba2fd0b72e1f0c22fd0b92f3020e026003cb3663f14f143362332663663565b703365f30c2be00d7f08,0x30b10e160e0f08fd0ba30f380e14069920e06060e136e076636e00e163036776e036006e0761733f293e10030f3803e0b33116611dcfd044f27f352b7110e0b7,0xfb2026b726b76ba00b7a11b7b72e06b76002002e0b7fd0bdb72f27b7b7fd0be42dc2411221151665610011441b711550e0550c200be71171c2e0001c21b0f351,0xe000256b762b7bab7b7fd0bf4b7624b72f38b7b7fd0c00e332fd0c1236e053226e00e03b33663f14b2336e036e0b7506336112b7200b70f14b72b70b7020b7f1,0x4b32661e121b912110e063003f880036003636e1b23b2366b23f13f080706f08f08b2301551e0661f13f081e00010f08b21b311f891661106603012203636b70,0x3f2761f89dc0b997673031600bef35be1b70e02b700223661b71e12b73b72b7b7350e915510e18118005010e211001e00e927720e18118002020e26600115400,0x22b0220442045230028238242432e132332e0320bdbd07bd002bda2bd077030027237bde72bdbd32bd3bd0d702be006b133163366be004b102616331e421b523,0xb51e13b5b521e121e02311231e131e128218548822a22f0d44f0d84523882132324242e03223265001c215be003113be044005502b78118bebe3bebe33be3beb,0x70b70b720b7b72b7b7f162b70b700b7044005402be821e028a2b7b7faff8ab7b7322364643226636003f16363651650565565563211656516636621760036ce3,0x20e0230b830077032002faff8a81186e033663226650440e2f04c6f53f690f65b33a232afb21b31b51b5ab4b3b1b3b4432323131f54f652e0bbbb2b4b3b4b3b4,0xbbbbb3211b5f55b5b5b3b411af92c30bf0e0f53f54bc3b03bc30700cbbf00b30e3f69f55b3303002001a0e0f92b62fb22b601004400b10b10b10e0b10e1b00e1,0x30f430030f320040b8f3b0b400420f560020f040050e080805f0400b13b03443004b40052e08bbbb8b1f04b1f043f043b1f04b13f6af573f6bf8bf6c22bbe0ab,0xbbbb1b3342324b43bbb00504f44bb32323434b3bbbbb3b3408f45bb2bb2bb2508b3bbbbb3f580bb02e0b12e0fd0c53b1232fb22b12e0fd0c63b1232fd0c63b12,0x32b43232e23f46232fd1c332322bbbb2fd1c4b3fb3b3fd1c6bbbbb32f59bb2bbf6d2bb2bbf8cbbbbfd1ca88b388b384b384b3848485828e128483b3848a2b485,0x8b38e14e154543f93884b85458b388428853e30e2330f4303f6af5783f44f46338f933e2b03bc0b030f3ff3f3f3f3f3f3f3f3bc22cb0f5af3c42424242232255,0xe2200f6b82bbfd1c3228b8f1644205502dcf162f16242bb4402b02b40e0f3bf8bfd1c4b33232b3de0f5bb30b402322323de200f6cfb3800220022f040020f56,0x22f45f592e3ba2fb22202202f04ba2ba2b62ba2f5a242f04002f0422f8df3d005f040f0450c20422550e1c2bbf6dbbc2c255f04c255ac2f04c2f04abbbbaf3c,0xb00bb8200f6e0323232f8eb3f8d2b028bb832230bb88f3d0edb10a3bdbd30e1207c5c57c60e230f6f0020b5b5b4b5b5b4b52b4b53b4b5ab4b52b4b5e2c5b5c52,0xb52b52b4b52b5f05b5e13b4b53b5a2e13f70b5b52fd0c832322b5b5a2ab5af05b5c5b503f3f0e5703e10e430f6f73c5f70337bc3030e070e47030bd0e2bde200,0xbdbd0bdbd02b80e320e422cafd0c822caca0020e4ca0ca0e120e42fd1d50020e62e102020020e4a0b60e020220b60e170e2a200f040e370e0c2ac20c20e270a0,0xe0b700b72b704400450be00b78118b7b72b7b732b73b7303663030f170e330d1831f1913890330e0b704b74b70b7b70b7b720020b80e320821e028920e040014,0xd030e0350017c225717830]) c l6 n6
  have l7_1:=lSF2 r_d_7_1 1106 r_x_6 (dH r_P 1707 57 [0xb2b5b1b5e0b1b5b51b51b51b5b5b2b53b5f5cb5b53b5fb11b51b51b5e12b5e02b5f1b1b51b5e0b2b5b211b5303e1030f430e330d1839f5c33893030e430e4303,0x20e2303e1030f320e7839fb133893030e430e43030e42020f560e1202e0020e22020e29090e020202201d7d7b10e020b100c60b1930f2a0030f0a004060e320,0xf150060600501004010d703520600533560d7025006fd0ba35335603b10e03f380e230e22e00e23f083f080e140689380e0f380e6f2a0ef003b23b20fd1db089,0x380ef0089980e12002b10e02f150e1220020e220220050011a11a8010c6c6f5df7101f1bb5b5b1113113b5b3b3b5b5112e0a11b4f1bb1b1f1b3f1b3b1b1c63f7,0x2f5e3f3ef47fd06b22f48f4989185988b13a3443f0d44f0d8852e09e3c69393939f5f39220700300f6a0300f72903d13d1f8fd10e03d1d13660d13e303f53f57,0xbf30f6f0033f5df5e339f5f3e2d13df0d130d1d13d13dff60bf30500100f6b020f3e90f16f162500140e1f47f040d0d0f60f900100ba0e3ba2ba2f8f2f5000ba,0x22ba01e02e202e3cd2ba2e2cd2ba2e20035530550e05ba337117c6030303f61f733f91baba40b12be3be334be33be20310053be04406006b700be81183bebe3b,0xe3be33bebe35040fb49fd1ec00b1f69540f941918fb50fd1ef80b1f71119fd1f00034430440e2c7516224114b1c6002020b1c63f4af623f00c6bf2f2bf332c75,0x5063520350060b10255331be64b736630b1be00bebe3be66423be4be463bee03be0be03be00220be303be3be3be3be0e1f610d236630e53081180fb6f4a0e1d,0x10e0be0e2f7600d1909030d103f733fd1fa6be630fb4f940e0d1d19fb5fd1f0930d13fd1fb0e23f62030d130300fd1fc303fd1fd3fd1fe3fd1ff390f4b0bf0df,0x99f77fd04f9020e0bed1020344304be4be0bebe0d1bebe0e1f91010e5208118f000e220540e3c6c60f4bfb7010e3b1f2b2baf762f500fd0cf9002ba0e052005,0x2112e3f332e300220fd2030e42fb8020ba0011205178050c60f77fb90f44c59f5d31989311bc3070f459e0b6112b6010b31101f58f090a089f7119930301e03e,0x1b53f54f4633b5f70b5b533b5f5cb53f72f5e3993e2f4d3c5b511b5f4df4d3f4d3f4d311bc11f95f1efbafbb1e631e1b52f65fd1c322b5fd0c8b512b5b5f3e21,0x9ca2f1621e0b51fd0d0f162f1621e2221e2b5b3d0b5b4b51d0f47441441a24fd0c642a1144b51f1bd0b3d0b31e04f95121b3b411fbc1b3b52b5b5f968b532323,0x1b321fd20b12b5b3b5322321b3b5f0db5112f92f592e1f1bb5b52b5b52292112b62fb222b522b52f1bba2ba2ba112fba2b32fab2211221e0b511b5f1b1e0b311,0x211c2c3f6dc2c2b5b5a1e2ac3c2ac2f1bc2f1b1e1fbb1f8cf052b2b5ab2f489fd0d23232b5b4b5232231312fd1cab5b5f498b593f4d797393773e1f0d3bcf933,0x3f0dbc883389839f5f3e17937877899393922bcbc9929fd20c2242424242231e0414955f0d24b842f0dca882889ca4428558299292442992a2292922992e3988,0x2882e2a2b62282282992929242b3242a885a8958a442211517ae055c2a88c255975579e30502060e25020e210430e43e00e820046002fbd0e220e210420e42e4,0xe789280060ef702e100b10e5b189b12890e782380e930e273e00e43e1060e230070e2701060e2664006606620e25f160e4f16f1690e120050e24010e547d005,0x3040bad0005b30e1d0d0b3d0040e140e0ab30040e24010e1ba0e0800]) c l6 n6
  have l7_2:=lSF2 r_d_7_2 1106 r_x_6 (dH r_P 1977 111 [0x20e21ba0e6baba9ba010e220010e2a010e1bafd0d300ba0ba9090500200c2050ba0050e2c200ba0c20e25c20e2c2c29c2050e47010e0598917305025213663e0,0x3e10e04402552600441140630363630063636dcf14f14fbe3e10b1b130b10e030b10b1b13b1b139b10f16303f163f163bc00663f16390fbffd2100bafd0d40,0xe2cf09baf1500f97fd2129fd213ba990902e30e32e0fd0d52e04242b72b7fc0204040fd215020010054114200f782f98292b7b720b1b120b12260e020b10b1b1,0x2b1b129b10b7302b72b73fc100b7f993b73b70fd21a40240e2cf092b600f7812fd21b299090e03d20030660e37d200fc0fc10e01073e00e2303360e36dd00110,0x20e351002f990e01046e0066f160e2f160f1690e154fbf47050fd215040fd21c0ba010d0004400dcfd2100e040e24400b3fd21d0e0104b30e1d0d0cf0e0ba0e,0x800255f97050f780ba0fd21edb010c2005100fbefd2120e41070e1ba0c200c2c290055fd2135f9817050fd21f81839787131309101877819100900330033813,0x8661c59119121e109101891829100900bab6609ba19914bab3b641e091133f293313105033f083f0803040433f083f080440055060048118b2e020ba0ba0f270,0xda00b7dc0b2b20c20c20f35010be13e103b8f17bf3003f0c3f34f2f831f1913893e0d8d83f9a3f9b3b7b7d63e0fc23e1d207033f133b23e0b23f080b23007706,0x30e03668118b2b23e103b8f17bf3003d8630e0366831f1913893e0f0c3b2b23b2322b23b2b2730033d2330b83007703faff8a81183e2f11f1133fd225bebe3e0,0xd27330e0b03033773f63f796e0711733fc23e10030f3803e0fc33fd229366fc43fd22bfd058f9cfd22d3e0d27330e0b03033773fd22efd22f600ce71173e3003,0xe0fb6fd1fb33f9d3fc5366fc63fd233fd059fd234fd235f9ab2b803b2bffd2360fd1fcb2bcfc3f9d30300cb9f9ef9bb2b07f11b2fd1fd17fd229fc5f13307030,0x33003b2fd225fd0d9f07b2fd1feb2fd0daf0cd6b2fd0dbc59fd1ff19311d6fc4fc693010b80e0f4b17b070703070bff7a0700cb0e3f60f95bcfd22b0fd2330e,0x1f3f0e0bc0040e44010cb0400bf0e08cb0fd23a00f660e3f76fd0dd930300fd0de0f1c0f399f37fd0de0b2b2f5a0e6f8ffba9f9c0fd2340e2f4c00fc70e4c409,0xb700fd23ef1c0e1f370f9f90907003b000d117070d1d1f370070e2f7b00f37070b2b2f3c0e2d1fbb9fd22d0fd2350e8d1701010b079f7717891730703010e1b,0xe44be0e98118be030e2501130e2131050e210050e47010e410b7b720e62e0b7010e220020e43010e4b7b7100b7b70b7b71020e62e00e120020e4901002dc0010,0x22010050e210010115001101150b00e0190e51010e112d00d00b60104014b30e3fb71a0103030f7a20011a10b30e1f90fbcb6dc040e2fd24100fc80e44010dc0,0xfd23a0e0b3b30e4840fc9b601050010e0a1b30f9690b30e1b00134430e1b30e798a1fd24411800b00e3b3b30e350e210e150b30b30e11a1040e64010e018991e,0x810045014410b30b30e71040e450eb100ba0e1c20c20ba2ba2f371b001a0051510011552e0012155175572e171172212b09a91b6010b3a1100211202b0f1f22,0xb60e02f2bf33221f2212ab62e1f15002002e0f4c2de2de2f242c222f40f4e0012211202fb20e01002a112e102e1fc72fa02fd24a2e0c222fd24bfd24c0b62ba,0x2de0fa00ba0fb20e04fd24d42e2b30e0202002e6de02b322fd24a02b3ba2ba2ba2ba2b62ba22424fd23e2002b082fa1fd24f228b3fcafd25120e52b320e62e10,0x2020020e4a0b60e020220b699b6112ba010fa191101e02e1fd0e3b5b52b5b52e1112b62ba22b522b52fd0e3ba2ba2ba112f9f2fd24d2fd24f2211291122a2292,0x992992e39882882e2a2b6228228299292449242b3242a10f8d0e0190fd2521010e2f400fd24b01010e21100fca0e219a01089181e1910011f3db690191e1a9b6,0xaf4e9fd24c91e1fd251b60019501551030b00e781e138a1050e450e47010e4702e1020fd0e40e820fb8821fd0e512892020e470e47010e4]) c l6 n6
  have l7_3:=lSF2 r_d_7_3 1106 r_x_6 (dH r_P 2791 91 [0xe3a11ba00c2a001a15510550c200c77117f7b1b0a09089fb91a93030011050010b3002f6e0190fd2520e110114410e1fd2530b30e698a1e0810e11001100101,0x10e4b3b30e45014410e381e19891040e050e44010e450e210e11050b00e01e1a1050e67010e0b10e020600c6b1930f0a0030f0a004060e320f15006060050100,0x40104fcb0c6b166fd25530f004630440be660fd256516224114b1e1bebe2fcb2b1e0f00fd0e6f00fd0b53fa2fcc3f00f00fd0e7f7cfd05f2fd25afd25b2fd256,0xb1d7b1b1f08f082b1b12fcbb1fd25cb1b1d7fd0e8d7fd0ba3fd25dfcd3d7fd25f44d76d7fd0e9fd260fd0622fce2fa36fd26366fa322663e0f0a03303b0f1cbf,0x30bc6e0330f0a03fa2fcc731f39137bc33fd2643e1663fd25dfcd3e1b03116611fcffd063fd266fd26744d0404e1d00abd4bdd000f7c41414e4d04d0bd4fd260,0xd014e2fcf4e3f0f44fd2684112202b0f1f220b6262606b76220f1502fd25afd25b221f2212ab62112e0626262fce2e2fd0ea22fd26622fd0eb42fd0ec2411221,0xe0c2fd2691c211441255c210c25b05c20ac200fd25671e1c27a155c2e0fa3c21c21b0fd2671e03e1044005562241143e1bebef4f3e1f003f00fd26bfd065fd26,0xcfd26d20e1220062e00e020b1004060e520db0050600401026260242e1b7b72fd26efd26f2e3024620440254023421e024a2e0fd270fd27122fd27222fd27344,0x22344224523232423424242b022fa422bbfd2752232e032442b00230bdbd22077230027237b0223f0f22bd2bde0fd2762e2322fd277023006b1fa4fd27622fa5,0xfd279336261b1d700f4f22fd26efd26ff4f46d76fd27ad73fd27bfd27c3d7fd27d44d7fd27efd0672fd27f2fd2806fd28166fd2802e24642e3d72e10032e032f,0xd28222fd283360422d7636132112132321e132321e121e02f65fd2752e01fa5221e031e12214214e022744724523232112324242e1fd2792e032442fd2845565,0x652556552321125652266fd27a2126621122166323b10230b030077ce32002fd270fd27171172323e0663fd27bfd27c3e12266fd285fd068fd286fd28744d040,0x44004e0fd26b00fd2724e1d04e1f0fbd4fd27efd28214e0fd2854e1f0f44fd2884112202b0002e0fd26c002a112212122626262fd27f2e3fd286242fd0ed2411,0x221151501fd28911441255c210550fd26d00fd2737117c2515b0fd277fd280fd2831fd284fd28710b1fd28afd28b4fd0eefd045a4a400fd28c0a004fa6b35a44,0xa004a05c6fd28efd28ff50bfc60fd290fd291fd292f65f652a2b4ab4aab3b3b1fd28e4432323131fd293f652e04bbfabbb42f1eb4c3b4c3b4bbbbc3241e042f1,0xef64c3fd295c3b411afd296c330bfbc0bc0e1fd28afd28ffd293bc3b03bc3b03fd29744bfbfbc4b0f1cbf4bfbfbcb0bcb0bce247bc0e1fd29800b07117fa7b0b,0xf092a0e1fd28cfd290f64c33434fd298b004b0de0f094e1b0f094c3b02b0510e14e0fd29a1e0c34af1fb00a020046003f0a0e0de0e251002db0e0104b00e1fd,0x291fd29590e0b0fd0a10e5202b60b600b30fa6fd292fd296b6b62b02b01b01fa7b02e04b04b6424b6b0b6b0b6e124b040e1f1f00b0a11a55fd29bb6e0b1fa40e,0x12b1b12f7db1f7db1b13fd29dfd29e3fd29f3fd2a0fd2a1434fa8b0fd0ee0f7efd2a4b44a42fd2a5fd2a62fa92fd2a8f41525fa9b0224bbbb4f7db13443a44b4,0xf042f045fd2a95b02e04bbbb4c6c6f04f042f7d2b1b1fd2aafd2abb1b13fd2acfd2ad3fd2aef50bffd2affd2b02fd2b1fd2b22fd2a9bbbbaab3bbb1fd2aa242b,0x44b444fd2b3bb32323434e0b4bbbbb4b44a4fd2b4bb2bb2bb2524b4bbbbb4fd2b5bbbbfd2b62e0b12e0fd275b4e02b1fd0c62b1b12b1fd2abb4e03232e23fd2b,0x7232fd2b832322bbfabbb2f1efd2b9c3fd2bac3fd2bbbbbbb42fd2bcbb2bbfd2bd2bb2bbfd2bebbbbfd2bfb4b4b144b444b44e25424b44b42442ae02b3b32b12,0xb14e154543fd2c0434fd2c1544544c34c342fd2c2525c32323e3bc3b03e444b025524e0bb343b03b03b03b04b034b0b03b03bc44fd2c3b03e1bce0f3fe03fd29,0xdfd29e3fd2acfd2ad3fd2b3fd2b73bcfd2c03b03fd2c43b03fd2c5b0e03fd2c63bcb0b0f1cbfe0fd2c7b0fd2c8b0bcb0f36bcfd2c9fd2cab0fd2cbb0fd2ccbcb,0xf36bcbcfd2cdfd2cebc233233f1c344b0235b0532fd2d04e0bb340e13e244b040fd2d1b042b042b04e2545b0b0f1c44b044b0cae02dcb02fd29f2fd2ae4bbfd,0x2b824fd2c1544544b04b04e22f67525b045244bbbb42b42af09b0b3b3f7efd2affd2b9c33434fd2c7b0fd2d3b02b05de5fd2d42fd0a14e0fd2d6bbfd2d7bbc34,0xb44e0b0fd2d34c3b0f1fb02b4a23b04b04fd2d83fd2d9fd2d3b02b05de5fd2da2f1f4e0bbbb40e1fd2a4fd2b0fd2bac3fd2c8b04b0fd0a100fd2d344b0fd2dcb,0x2a2e84242e1fd2c92242deb02fd0a142b0b62e05542bbfd0f0224b45b025b0b02b02b6bbbb2e1b6e022f4122f042fd2a5fd2a62fd2b1fd2b22fd2b4fd2bc2b6,0xfd2c2b02b02e2fd2c3fd2ca2fd2d12f67b62fd07522b04f1fdefd2defd2df24f1fb0fd2dcb0b6b0c3b6b0e02fd2e0fd2e12b6fd2e2b6fd2e3fd2e4fd2e5fd2e6,0xb62e34b0422fd2e7244b022f1f554bb240e12e1fd2cb2b00255b0bbbbb0b0fd2e95e34545b0b0f1f5a5ac255b0ae0c2fa9c2fd2a9abbfd2bdbbac35e1b0fd2cc,0x5b05b0a5bb5b05b05a5bb5abbbba0e1bbb42bb2fd2eafd2cdbbe03bbfd0f1434bbb040bbc8c3bbfd2eb4bb4bbb0bbfd2e3fd2e4bbe12bbfd0f0525bbb0b44bb4,0xe0bbbb2fd2ecbb23443bb44c3255244bbbbaa88bbb4fd2cebb48b4bbbbfd2e5fd2e6bbbb4bbb440b10e7b1fd2760020b100c60b1cf30fd2ed0030fd2ee00bd0f,0xf20fd2ef0020fd0f20070a0070cf00c60b0c6b1c6e3003bdbd30e1fd2f07a2e07c5c57002020b1c63fd2f1fd2f23fd2f32fd2f4fd2f52fd2f0b4b4b132b423b,0x42ab4a2b4ab4ab4ac5ac52e2b1f052b12b1ae02e13fd2f6232fd2f732322fd2f8a2af052a2af05c5c5f05550a0223a2e0bd022bdbd2277bdbd200b07a27bd77b,0xd32232abc30bc030bc03bcbc2323e2003e1002772bdbd7c537377f0fbd00bdf0ff0f7c537fd2f9fd2fabcbcf1c0bcbc03bc07bc07bc0e27073e10e030fd2ed0f,0xd2f1fd2f27c5fd2f637bc377fd2fbf0ff0fca7c537fd2fcfd2fd007fd2fe7e20cf0e330203bc007a002fd3000e0cf07030e43e000bd0e1bdcabdca0bd2f0fbd2,0xf0fbd2bd2f0ff0fbcbdcaf0fbdcae1b00caca02ca0e2ca0ca0e0200fd2f32cafd2f72caca2fd30100b0fd3022ca2caca0ca0a22a0a2fd30302a20a02e00e12e2,0xbd2bd2e1fd2fc2007e02af05227a7007aa2a2ae0b6b6f1f02b60b6b60b6b6fd304fd3050b62b60e2a0a2e3fd0f20e020fd2ef0fd2f4fd2f52b6fd2f82ab62e1f,0xd2f9fd2fd002fd301a2b62ae02b6fd3062ab6a0b6cfb60e320200bdf0f002fd30702b60e0a07020e42e00e1700a]) c l6 n6
  have l7_4:=lSF2 r_d_7_4 1106 r_x_6 (dH r_P 2008 63 [0x7a7a0e17a7ae0b67e1aab00aa0aa0e2707c2b0c2fd277c200fd2f07af05a7afd2fafd2fe00b0fd3027aa770a00462e004400452300241142e1b7b72fd309fd3,0xa2e332fd30b22fd30cb1fd309b10e0b10b10fd0d5b1930fd30d0020fd30e0e520e0fd30f0fd31020f150e190902b12e0fd30a0b1b120b10e0b1b1fd0d52b1b1,0x29b102302e13fd311002fd31232320fd313fd31402fd0f30e2cf092f1500fd30ffd3102fd315299090e0336303b0f1cbf30bc0e03f4af62731f39137bc3e1003,0xfd30d03e022fd316f24f4cfd3174242e13220e024b0420ca0e02f00421e024ca220020fd30e02e0fd31822fd3194700140fd313f2400d044fd30b0d04e0d00a,0xe0d0c64d01e0d044d0d000d00fd3140d0e0fd316fd318f24f24fd31af09e0fd31bfd31c400c6f054032fd31a2fd31ef09fd31f4040e0f24fd31c400f0540500,0xfd3201700fd32132c20057017fd30f20e3fd322fd31c2200c255fd30c0c25b05c20ac2c77c21e0c27ac2e00fd3100c2e0fd317fd319579179fd3159c3001ac60,0x32f09fd324f402fd3251a1492c3a01a9f4e002f7d00b10fd3269fd327fd328f00fd329c7c72f4ffd32a0e1b10b1c606fd32b0fd32c0e3fd32d0fd32e00c70c70,0xe1b19fd32ffd3301fd331d91fd3320a11aa010b1fa5b1b1b5b52b1b12fd326b1fd326993fd333fd3343fd3353fd336fd337131fd3381fd339fd07eac3ac32fd3,0x3afd33b2fd33c2fd33df80121fd33c122fd33efd33fb411a9b19e14149b1fd279b1cf8829b129c6939fd3403939fd3414349f26cfcf747429faa2929d95259a2,0x2d70fd27a2206005335265f08025006fd0ba2335265b1f4ffd25dfd27b3fd32b200d73006fd343fd3446123b123e0fcd3e1fd27c33003fd32b33002e10d7303d,0x73d734004d763d739fd345f74fd346fd344fd347fd348fd29d0e030fd30d0fd3270fd32cf4a0fd3339d70fd3490fd34a0e7fd34b0fd34c00fd34d0fd34ed20d2,0x70f5100909070103fd3503e0fd3510fd28afd29e30fd2ed0e0fd327f62fd32c3fd32ffd33439fd3400fd352303fd3533fd354fd355fd356fd3573fd358390f,0xd359fd35a0f74f740e2cf09fd35bfd35c00fd34dfd34e9fd35dfd07f99090e12b103f2a0e02fd35e0e163e00e030330040e2d7e00f2ad70fd35fd79fd29f0e02,0xfd30e00f000fd33590e320fd3600060600501004010d7f4ffd25ffd27d330430e0d7fd361fd362fd3636343e400330e04406556600441140d7303d73d7300d7,0x3d739fd364f75fd365fd363fd25ffd366fd2a00e030fd31100fd3280fd336930f2a00d7060e3fd3670fd36800fd3690fd36a00fd36b0fd36c0090903e10fd28b,0xfd2a130fd2ee0e0300fd3283fd330fd33739fd3410fd36d303fd36e3fd36f3bc00d763fd370390fd371fd3720f75f750e2cf09fd373fd37400fd36bfd36c9fd3,0x75fd08099090d7d700d70f2ad70f0ad79fa80e020fd31200f000fd33890e320fd37700606005010040100fd313fd359fd3714fd04547fd3780b3005fd3790fd3,0x7a004fd260fd27efd0ee0e0d00fd31400c60fd339cffd3450fd35a00fd3640fd372004040fd0450e2400a008fd37b0fd37c00fd37d0fd37e00404004010e12fd,0x32dfd34b2fd3731fd0ee0fd37ffd0f6900f8120012e3b10e12fd32d2e5fd3672e00fd37802002fd3812e05005f8112fd3822911fcefd27ffd2a50e2200fd3290,0xfd32ef2b0fd33a9fd3430fd34c0020fd360fd3650fd3740010da0fd383fd0ee0e7f810fd3840fd385fd3869009090a0102e10fa6fd2a620fd2ef2200fd329f33,0xfd32e2fd331fd33b29faa02fd0f702e1fd361fd368002fd37792fd0f820fd387fd3880fd38920e2cf09fd38afd38bfd38c2fd38dfd38e29fd38f901910e12b10,0xe02fd39002f150e162e00e020220e350010260fd30ffd34dfd36b5f810c70e3f810f15c706fa3fd280fa90c20fd31000c70fd33c9fd3440fd34e00fd3630fd36,0xc005010e37010e02c7fd35bfd3696fd0ee0205fd0f6920e0c7fd263fd281fd2a80e020f1500c70c7fd33d9fd3460fd35c00fd3620fd36a006060fd391fd0ee0e,0x320f1500c701fd3929009090e15e105454011b65757155105b050ac200c771e07a05501f51005175150e25057010fd3158fd35dfd3755fd382d95fd393017d90,0x5024262e3002e10e044024526004411402302e130023232fd39422fd3952e10b1b120b10e020b10b1b12b1b129b102302e13bc002632320fd396fd39702fd0f9,0xe2cf092f1500fd398fd3992fd39a2990900303fd35f0e0f1c0e0bc0fc0fc100f2a001f39007bc3e00e2303320e32fd34a020e0b00e0ca02f990e111004ca2e0,0x2e00e220220e14fd39647fd215fd39b14020d0004400fd394fd3970e040e0a0fd39cfd39d0e1110044d0fd282d00e2d00d0cf0e020e0800fd37f5fd39857f78,0x170020fd39efd3850c2005100fd395fd3990e0b00e0a0e111007a0e120c2fd283c20e0c20c29005fd39a57f9817fd39f84fd3a02f4ff003befd26d3fd3a14fd3,0x2a3f00befd3a2fd3a3be233fd3a4630433044063510be66200b141143e1bebefd32a3e0f003f0033f00f003fd3a5fd082fd3a6fd3a2c64005fd3a7fd3a80fd3a,0x9c6fd3aafd3ab0e0fd3acfd2904c605fd3adfd3ae0060c7fd3affd3b0f00fd3b1c7200200c7fd3b2fd3b3fd3b40e3fd3b5fd3acfd3b3f2bf3300fd26d55fd3a2,0x550c2c27117fd2a9fd2f0c20c20fd3b6fd3b7fd3b8fd3b9fd3bafd3bbfd3bc]) c l6 n6
  have l7_5:=lSF2 r_d_7_5 1106 r_x_6 (dH r_P 2357 3 [0xe0c70e022fd3bd291c614fd3bec6fd3bffd3c09fd3c149fd3c2911c6fd3c3fd3c491a11a401afd2aac6fd3c5fd3c6fd3c2fd3c7fd326b13113ac3c3af1b2f1b,0x1fd3b6112e0a11b4b1fd28efd2abfd06bb1f1bf1b2fd3262b1c6c63fd3c8fd3c93fd3cafd3cbfd06b2fd3ccfd3cd2fd3b6fd3cefd3cf4c61499344374479295f,0xd3b75a2e0c6b1c6e1b1c69929293fd3d0fd3d13fd3d2c6c62fd3d3fd3d42fd3b70556356522325606be225365323642366301fd3a0b1fd32bf003f00fd3d5fd3,0xb8fd32b3b166423f004f00463befd3b82323e4bebe3e1223f003df3f003f003f003dffd3d6bf003ce630b0b00e2fd3b97f51d2337117fd3d7fd3d8fd2acfd2f1,0x3fd3270fd32c30fd3c8fd3d0f00f00fd3d9bfdffd3dadffd3dbfd3dcfd3ddfd3defd3affd3dffd3b2fd3b9fd3badffd3e0fd3e1dffd327fd32cf2a3fd3e2ce,0xf0063dffd3a7fd3addfd1d1fd3affd3b2fd3bafd3bddffd3befd3c3df33fd3e33fd3e433fd28ffd2adbfdffd2f2d1e03fd3c5fd3c93dffd3d13fd3e53df3fd3e,0x63fd3e73fd3e83dfdffd3e9fd3eabfe0dfe2fd3ebfd04fdf2f4afd3a3fd3ec0e03fd3edfd3bb2e133f622332fd3ee00440fd3bb330033fd3effd0854f004f00e,0x1f4af62f00f000e0440e2fd3bc516224114fd2aefd2f3002020fd3cafd3d2fd3f0fd0862fd3f1fd3f22fd3bc47005b3004fd3f30fd3e9bffd3f4fd3f5fd3f6fd,0x3f700fd26b44fd3a50fd3a84e0c60a0e1fd3ac44fd3f8d0d04114f50c600d00d00fd3cbc6fd3d6fd3d9fd3eafd3effd3f0bfbffd3f9c6e0fd3faf82fd3fcfd3f,0xdfd3ac0400f09fd3dafd0faf00fd3f9fd3fff50fd3a9c6fd4004040e0bffd3ac40e0fd3dbfd4010520012c70fd32d2fd3dc2f50c6fd0cfc6fd3b12fd3b3fd32d,0x2c616522fd3b15fd3b3512112ef10fd3f4cd2e3fd4022cd00fd26c11fd3a60b0b00e1c7112e0a11afd2b1fd2f4c7fd403c7002fd3290fd32e20fd07cfd3ccfd3,0xd3fd3d5fd3ddfd3de2fd3ed2fd3f1fd3f2f50fd404f50fd405bfcdfd3ffcdfd401fd3b3c7fd406fd407cdfd408fd409cdfd329fd32ef15fd3a122fd3a4cdfd3a,0xbfd3aecd2f2bb6fd3b312cdfd3c01fd3c41cd2e2fd292fd2b22cdfd2f522fd40a2fd07c22fd3c6fd3cd2cdfd3d4cd2fd0882e2cd2fd08922fd40bfd40ccdfd40,0xd2cde12fd40efd40f2cdfd410fd32000f00fd411f2b0e2fd3df22fd3b42fd4120202e2fd41322f330e1fd3b4511220022fd3f529517905d99fd3ebfd402fd414,0xfd41500a1f09fd3e0fd0fbf00c6fd417fd408fd0cffd3c11a1499011afd3e1fd409fd2b3c591fd32ffd3c5371bc7bc7711311bc311fd4181c5c511c5010c5fd4,0x191e3707bc11bcfd41a01011fd2b4b6d99fd331fd3c6211b61b6a1fd4191e64fd41bfabb64b611b6010b611211b62109b61e3b6f2201e2011fd2b5f09912a04f,0xd332fd3c21f091414fd41a11f090404f0911504f221e041e1f0901e0f090a020046001f0a0e351001db0e111004fd2b60e1fd3c71900110e3110e0123233113e,0x113e01313c33a1e73131e431e5f1efd41c13e2fd293fd2b73c5fd2f6f4de03fd333fd3343fd3c8fd3c9bce03fd41d3c5311fd41e1e0311fd41fc51fd4201c5f1,0xec5fd421c5fd422c511c5fd423fd4241fd4251fd4261e1fd42711fd428233231f393c33a1e231fd42a1e333b513e0131e1fd08afd42b1eef391e32f65fd2b82c,0xafd2f71fd0d012fd3352fd3ca1ca1e3fd08bcaf65caf651e2fd42c1ea441a4fab4ab41fd42d1d0fd339d0fd3cb4e81fd420414114144f1e1a4fd42eab4411414,0x11fd42f414114141e1c3b4b5b52c32fd43044fd421f653c3fd0fc131c314c0fd42ec04ab4ac3b4c3fd431c32c3fab121c31aac3f05fd4321c311c32fd433c323,0x113c3b442f1e14112aac311f05c3b4b5b544fd422f6544ac3ab4b4c3fd434c32e412e01e6fd42312c32faba2b42211221e521fd4351121e621122fd296fd2bc2,0xb6fd2f822f8022f1b2fd33afd33b2fd3ccfd3cdb6e11fd08e12121fd41cfd4241fd42b1fd42c1e12fd436fabfd437fabb6fd4382f1eb6fd431b6fd434b611f05,0x1e021f221fd439fd43af221e1fd43b2e11e221fd43c2c32a21f221e322b512e01fd42511221e4fd43e1e3f051e2f221e5ac3fd2bdc2af05c2fd33cc2fd3b61a1,0xe3fd4261e5ac3ac31e5fd2bef05fd0d212b42afd33efd3cef091e2fd42711f05ac3ac3f091e2f221e0fd43f1e1fd43f2b4a21e2fd4401fd441ac3c3a1e2fd442,0x1f2211fd43f1fd2bff05b51fd33ffd3cf91fd4281e1fd0911f05fd43b1e0fd43f1e24542532542525225e1445442525e04554354425114bc437bc732323e593e,0x174472552447bc37377f264934f26f2644fd444fd445bcbcf397bcbc73bc7e69793e17bcfd2c037bc9e039fd3403fd3d0fd3d17bc37377fd446f26f26ca77bc7,0x7bc797cffd447fd448797fd4494934233233bc7447235a532fd44b441193e0883e0449449944f26cafd44c4ca4ca42f2642f264e2545f26f26bc1e04e2542494,0x924fd2c14caca299292fd3d2544544ca4942fd44d525fd44e112a4a2fd44f42a22aa2aa2e84242e1fd4472742c372a42aa2e05e0a25aab6b6f22a2b62b6b6ae1,0x2b6fd450ab62a9b6a9b62e2b6fd2c22ab622d922929faa2fd3d3fd3d4a2b62e2fd444fd448292fd44d2b64fd451fd0fdab624a9acfae04a242e34f26422fd452,0x744722b655112ae022882292a2255a5757aa95e34545aab61e075a5aa75577a7ac255fd28475c357ac299fd3b75e1fd445fd449595fd44e7575262012e0b7122,0x1221024de420a215541e124a13177131e122131603e1663313351105701bf06635005117117551553551e0b0fd4541211012e06622121101202516041250051e,0x4b04124fd4541e042b02455121120e1220061210e010f0a004060e55010b6005060e0140102122b71260622121e22014161fd455fd4561e02040412b65041255,0x115541e124a11766773f0a07307707e1007fd455fd4567e12237673317e0375577fd09871b71102101210021e121226622122441fd098142b02455121133fd26,0x43e4f083fd3a03e1f0a40433d73d70440655060044114fd457fd094fd458fd45950763213312602074421f0a0440214006411412e1122121b01717fd45a1e122,480]) c l6 n6
  have l7_6:=lSF2 r_d_7_6 1106 r_x_6 (dH r_P 2903 111 [0xd0fd457d0fd26bfcf44fd2854bc00fd345fd3d6140e04e1bc0a4e704404e2004e7bc4e0fd45bfd45c44165421123636fd454dafd098da1b0bc1bc12fd4582fd2,0x6cfd266dadafd286fd2c3fd2f960fd343fd3d5fd41cfd4440e0b0b002da1e1a11a0dafd0fe0fd45ddafd45eda1001dadac4dafd0ffc44fd45ff1cfd4604c4c41,0x1fd461fd4621150603da10051517171441dac2fd459c2fd26dfd26711fd287b0fd2fafd344fd3b81fd4450e055055711701b0050051171173e103b0f1cbf30bc,0x3f63f793fa2fcc731f39137bc33fd4643e2d83fd347fd3503e1fd4653fd466322fd4673fd468fd095fd469fd46a33fd4643e4f133e0fd3d7fd3e33e2fd46b3d7,0xb0303770330f2a03667117fd46cfd094fd46dfd46e3e103b0f1cbf30bc3fd22efd22f630f2a03cece731f39137bc3e4f0c3e0fd3d8fd3e433fd46f3fd470322,0xfd4713fd472fd096fd473fd4743e10b030077d23fd270fd27171173e4f113fd348fd3513e2fd4753f00fd476fd097fd477fd478fd465fd46fb0bc3b0bffd4790,0xfd352fd3e5fd41dbc3030e0b0b044334b0fd47abc4bcb0bcbcb077bfbc006bc7bc1b01fd47b7fd47cb03e003e2d83e17703b0f1cbf30bc3fd45a1e0731f3913,0x7bcb0337731e1fd47dfd072fd45dfd47efd466fd470b07f137fd47f7fd480fd353fd3e61737e0fd45a755770707e0fd4817e0ce007e33fd4827307707e0fd455,0xfd4567e13e07373317e0375577fd09873d203770b0bf033600ce7117fd46bfd475fd2c5fd2fbf0cf0cfd354fd3e7fd41efd446b0b037371e1fd483fd06efd484,0xfd485fd099fd099fd467fd471fd2c6c591fd358fd3e81bc311fd4861e13717e01c51c5010c5fd4871e1717bc1bc06011b070e2fd359fd3e917b07fd47d77fd48,0x3377fd4884407047bf77b07e000fd48900747747fd48afd48b070fd48c7e2fd468fd46cfd472fd47604f1c40bc0e0fd3160fd35a0fd3d9fd3ea41fd42014bc04,0xfd47a40bcfd48d44fd48e4e11144bfbf00fd48f0bc00bc404bcfd490fd491fd492fd49300fd4944fd4954e2010b00e1fd3da300fd496fd421940f0f0ca0b0fd4,0x8f0e7b00f1c0070fd4970e0907bc001fd4980bf0b003060e1bfbf007fd4950e07010b00e1fd3dbfd422cfb0040e590e0cffd2c9fd2fc3d20e1fd34bfd3dcfd42,0x3fd4473ce76fd45dfd481fd098fd484110b0fd499f1c0fd49abcbf0fd4890f0677007e0fd49b1f391fd49c7bc7007fd49dfd49ec4fd49ff18c411fd469fd46df,0xd473fd4770fa7fd2caf060fd2fdf4cfd4a0d20e0f4c0fd34c0fd3ddfd3dec4fd419fd424f18c4fd4480fd47cfd0fe0fd45dfd4a1fd098dae1c4fd487fd0ffc40,0xfd4a2f1cfd4a3f1c0fd4a4f06bf0c400c400c40c4fd49dfd49ef51c4fd4a5fd4a6f18c4fd4a7c40fd4a89fd4a90b00e1fd3affd4aa0fd4ab1750fd4ac0fd4ad0,0xe370e070f510070700d2030110e2f83fac0e0107fd2cb0e1fd3dffd425910e470010e07ce730770e07f837e1b0700fd34dfd3b217fd47e77fd4855507077fd49,0xdfd49e0707e10e07fd4b07fd47e07fd4b17fd4950fd49dfd49efac7e1fd46afd46efd474fd4780b0fd2ccb00fd2fefd3170fd34e0fd3b9fd3ba71fd42617fd44,0x90b0b001e071170e27077010b0797fd35dfd3eb179795517377fd4b27e10707fd49f7e417fd4b307077fd2cd0e1fd3e019300fd4b41091fd4b50ca0e5bc0e1fd,0x4b710fd4a8001e00f390070fd4b8070e11019131967091017717700fd2cecf009fd3e1191e091cf9cf0019fd4a9117007003e10e13e0443044063510e1200c64,0x1143f0afd4b9fd09ffd4bafd4bb3e10bcf1cbf0bc0e030f2a0f4af6271f3917bc0bc30377fd45a6e0711707bc07bf0e2707f83fac007f517e2010155105b050a,0xe0300fd3a371e07a05505e11f0a005175150540540e25051b60051757570102e060e1221214141e1f0a10404010200100541142001e221120b0fd2d020fd300,0x2260e020fd35e0fd3ecfd3ee21fd42a19fd44b013021213f0a001da1e10b040240e21092b60011211990100fd4b90d004bc0e344004fd4bd0e040440e1fd3ef1,0x40040040e0840fd4be00f8350102b001910fd4ba020dafac0e2110e010afd2d10e1fd3edfd42b900100fd4bffd1000e110fd4c090101da0fd4bb0c201f510e41,0x70e110b000fd3bb1900504e304e004e4bc4e304e00ca0e0fd31800fd3f04414e30040ca004404e0fd4c2004e4040114141e3f83112e060e12212042b002ca40,0x102005541e124ca50051e62da12da0b0101212dadafac11da11da0b0f6720fd3012260e020fd3600fd3f1fd3f221fd42c19fd44d0b04fd4c3fd1010fd4c4240e,0x21091e021fd4c519fd4c6901e0001fd4ad06020e21da0e01041e001120e12120e150015e10e15454011da5151511511055011f5151151105b050fd302fd31900,0xfd3bc1e2fd44e0e25051010040046001f2d00a0e5440e410414410b00b00e741e1a4a14140e41fd08c0e010e14114b0ad0b30e1fd378fd3f41a14141e1fd4891,0x4b040aa421b0a11005541e1a44b6001e40b30d00044001fd4c80e24001b60e0104b00e1fd3f51a0e010e080e01b0a002fd37a00fd379fd3f61a141414141fd4,0x8afd48b11040404b0de0a44b0a41e0b6b65110e1b65005114114e11e1a4a110fd3f3020046001f0a0e351001b60e0104b00e1fd3f71a10fd48c0e55001004400,0x4fd4ca00a0e040e3404e204040e541414e50e04fd08c0e040e14e10040ef60bd44bd00fd1030fd1030e541fd42d14fd1040e74e10e8fd0a40e14e10e0fd31a00,0xfd3f940404fd4cb84fd42e484e3fd48f004e10044844844fd4cc004e3de004e084480a48080844b4084044ad0fd37d0e1fd37bfd3fa14e7fd490fd4914404e00,0xaa4e3a4e0004e01414e2004e6fd26844fd28804f1f40b6fd31bfd4cdfd37e0e0fd31b0fd37c0f82fd3fc41fd42f14b60440fd4ce4fd4cf4fd45bfd45cfd492fd,0x49300fd4be4fd4c24e1044f1fde0b644004fd4cc0b6040b6404b64e11fd4d014b6401e000fd3f80d00044004fd4d100a0e04004b60e040440e1fd3fd1440fd49,0x40e040040e080040040e04e6b64e504e00afd31c00fd3ac4414e004404fd495004e30040a004404e0040e03443c60a4b040e2b0516c6002c34a1fd4d3114b04b,0x4c60e1fd430c3fd496b04b0fd4cbb04c6b0fd4d4b0b00e1fd3ff200fd4d4fd431900b00fd1050010da0b040e550a0afd4d590e090ab6001fd4d60e1544504e1,0x51001b64754144104b040afd31e00fd3a941e04a04401fd49700414e10e2404401014c3114e2044014541004144104b040b40e0fd31f00fd400044054541fd4,0x9800410440440e11fd4d6005140b0e00b00e3fd433cf03fd10600460e4a06600440e24010e5cf0020b00b0010e12400140e0a010b00e1fd401fd434cf0e0b040,0xe4950fd4d8cf0cf0662210440014521da500141142122b7122121e13112212ea4242e1fd4992e0fd0a12aa5542c0fd4da224c32b02b65b025b0b02b02b6c0c02,0xe0aa2de0a02e00e12e2bd2bd2e1fd49a2007e02af05227a7007aa2a2ae00202001da002fd4db0e2160e010a20e12e00e02fd0a100102201]) c l6 n6
  have l7_7:=lSF2 r_d_7_7 1106 r_x_6 (dH r_P 2503 123 [0x6020046001f0a0e21b60e010420e12120e350012e4122121e5fd49b12c82fd4daa2f052211221e021a1121e62e0a1e02aa21a2e84242e1fd49c2742c372a42a,0xa2e07e0a27aab00e1fd3b1fd4dc01a0010fd4dd0010da0b0b00e350fd4de0fd4df1a0e011010e11e10a101e1b0ac2c7002f812fd3b31a15151fd49dfd49e5151,0x105b0b00aa5757571e1a7a711711f155e511b6571517155175b057a2e171e07a5e11515751575b07a5757571e07ab0ad99fd382fd4021a91fd49f1e24b0b0a4a,0x1010a5541a4a91e2ab6051510112e3f150e32e0fd403fd40a2e06262121fd4a020b32fd4e002fd4e120b02f1f02b62002c722fd4e2fd4e3229d920f150211221,0xf2212ab6fd4e4fd4e52e002e2b72e302b0f1f220b61e2221f2212ab62fd1071221fd45d22fd108b02fd4e6221122110b72e102b001e0002a112e3b72e2112fd4,0x5e2b02fd4e7221122112b02b6deb3002b000fd387fd40bfd436b6b62b02b04b04b01b01fd4a2b002b60b6b642422b6b0b6b0b6e100554fd4e8b6fd4e9b6b644b,0x6001a11ab6b62e2de2fd4e02fd0772b32b0f1f2fd4eafd4eb2fd383fd3882fd404fd40c2fd41bfd4372b6fd4512fd4e6242fd4e724b02b02fd45ffd4a32fd4bf,0x2fd4c3b62fd0a52b6e0b0e024fd4ecfd4edfd4eefd4ef2fd090b6fd4f04fd4f1f1fb0b6b0b6b0c3b6b6fd4f2fd4f3fd4f4fd4f5b60b6fd1090b6202b60b6e1f1,0xfde0e2a0a2e3fd4e10e020fd3890fd405fd40d2b6fd4382ab62e1fd460fd4a4002fd4c4a2b62ae02b6fd4f62ab6a0b6cfb60fd2e0b6fd4e29fd38dfd40e211b6,0x2109fd4a51e6b6fd4ecfd4eeb6e011b6010b611211b61b6a1b61e3b6b601e201121122fd29bfd2e12b6fd30622fd4e322fd0e32fd386fd38e2fd406fd40f21f2,0x21fd4f7fd4f8b61fd0a012121fd461fd4a61fd4c01fd4c51e12fd4e8fd4e9fd4edfd4efb6fd4f62f2cb6fd4d5b6fd4d8b611f051e0b6e0f221e1b62b6fd4f9ab,0x62a2b62b6b6ae1b6b6f22a9b6a9b62e2b6fd2e22ab622d922929fd38f2fd407fd410a2b62e04224fd462fd4a7292fd4c62b64fd4f0fd4f1ab624a9acfae0fd2e,0x30e0f4000fd40819200fd4fa10fd4a800101e10fd10a0010da0fd4f2fd10b0e7b60e1fd4fb1019a0a010110e0101e10b6fd2e4b60b6f40fd4e4001e2b610101f,0xd4fc01101e900110b6fd4f30b6b601101b6010e01e3b61a1e29121e1091019121a00fd2e5cf90f4e99fd4091919fd4a91e24fd4f4fd10ccf4a9acf001e091011,0x1e0fd4fd1eab61e7ab6fd2e6b6ab6f4efd4e5991e2b61e9ab6fd4f5ab6b61b61e6b60014410440e2151c6002411415510b05b05a0a00fd32100c771e1a7afd4,0xaa11a1fd4dc1e05510550e1516c700fd321711705505e11fd4ab0051751505050e250511001575757010155105b050a0e0300fd3b071e07a05505e11bc005675,0x1505105a0e25051fd4dd005175757010060201f0a0e21da0e01041120e12120e3500102020160e22fd4db0e010720e12e00e3700126262112e00022120e04401,0x45160044114013017713001711712212e10b0fd2e720fd3070e020fd3900fd411fd41371fd43c17fd452023027723bc0016711707fd4c807fd0a20e27072fd4d,0xb007fd4ff7e20102e060e1221214141e1f831042de02a40102005541e124a50051e521120b6f1f20b62260e020f150f2bf3321f221ab601b602121dafac001da,0x1e10b64f1fde0b6240e210a1e021f221ab6a01e0001fd4df0c70c20051001fd4ff0e41070e110b000fd3b41a005015510b00b00e781e1a8a01f2d00460e5510e,0x440101e10e310f150e181181e10e110f15811815510b00b00e581e1a8a01fd50400510e67010e1105e10e21087580efa085180ea10c211fd28900fd2e90e681f,0xd43e1890efe081180e94e104e00a0e044afd32200fd3b544f054e004404e2fd4b1004e60a0e0404044a004e6040b0a912d909fd393fd4141a1414fd4b311a040,0x4a11b6b65041b6551e15541e1a01e0a0d9020046001f0a0e351001b60e0104b00e1fd4151a0e35001001441c60a4fd5054b00e21516c6002c64a1e04fd2eac60,0xe11e1c6fd4b41e1c61c61fd4fafd4fc1e1c6140f054b004040440440e2404014410e0fd32400fd41741e04b454541fd4b700414e11fd4fb005145144010e15e1,0x545405101011b65757155105b050afd32500fd3c171e07a05501fd4b8005175150e250570101e1fd2eccf88991e1991fd10d4146104406550a004410194a911,0xcf9119fd4fd1e09b70b70b71e02104401001558118137731e060606616350e05701306006350051181185e311b700b72104400550500181181131165436361d2,0xe4367610e9770811801014141101e00ed550811801212020110204047137731e0044010016004811821da211b03e00303fd0ad77b23771e10b230300b260068,0x118b2b230303e0d8770b830300b21e08118b03771e1d8fd45a70bc070e670e0cb050070e0870fd50800f830fd0deb00177fd0de0facb2b20e3100fd509fd10e0,0xe170fd50a9010e270f51b270e070e070070e050e214410e9811810e010da110e91e00da0e2110110e02b00050120110b60e110fd5080e0b3b30e48501a0122f1,0xf0e120202525fd5092005582c0fd50b228b3c0c020b60e42b30e170220a12f221b5b51b5b5fd50a1c82fd50b221121e022b68e12a1e0a881192a2b32277]) c l6 n6
  have l7_8:=lSF2 r_d_7_8 1106 r_x_6 (dH r_P 1699 41 [0x70f0a72720e7877870e7b70b71b7b7121025b35200215581e128a1b077d81e00606e11d850e05701cb066d8500511811855155fd50d551e0b7b710b70b7e01e0,0x2010101fd50efd50f1105050505e281e128a1176ce770e07d807707e1007fd50efd50f87786e07e0fd51075e0fd511b005191215076021fd50dfd51010220075,0x520e0550215006811812211b01717f0c1e021da165512d86fd51161b00190e6bc00cb0e0b0b0500cbcb0e1cbb077cb0e1cb891cb1fd51280d80d8e033770fd51,0x3cbf42cbfd51400fd515f0c1e08fd5171fd1101fd51889b0b0fd51977fd5151e1f13e07f137fd482fd5197e0f0c7550707e0fd51a7600787787f11fd4807d807,0x707e0fd50efd50f8778f11f1137e0fd51b7550f0cf0c0770cbcb0fd515d860068118f0ce0fd45ab0b0fd5157fd51b71e1fd51cfd51d9e011901091e19818e019,0x10c51e0717916060110e27bc07bccb0f4277fd51e50e17070e080070fd51f0e287780e4f83fac00d8676fd51afd51c10e0fd520fd1110e5708fd5211fd11219,0x890e070170fd4ab767d80e37087780e07f51007fd51d5070e09e077197bc5517fd11077fd5227707077878e0179070770e41da1515110e981180e06606e2006e,0x2010b00e2109fd523001e2901010fd523005151e10110e21da0e12b00e35081e12890e05010e01b60e3151510fd51f0e1b3b30e580e255081e1a8a010e118580,0xe118580ed10e55e10ef10b7b702105500550500181181b7b71e0fd5111220202e0f1f2e0525fd52020e25582c0fd524228b35005c0c00e02b30e42b6002bd2bd,0xe17072af05227a0e070a12b52b5221f22221e1fd5211b5c82fd524b52f052b51e021a11b51e02a1e1a228282e0b62e012192f0da2b3f0d2a2887e08870e910e,0x95e10e385180ed85780ea10e315510e181180e117710e181180e9f0a0e927720e381180ed87780e119910909e01515910505b5105085e101e1b501e0b50efa01,0xe55e10e385180e185180e520e0b744b70e78118b7b70e420e4b74520e181180e120e42e10e182380e2fd5250e12e10e382380e2fbd0efc089280e1500b7030b,0xe3f135604030e33003fd5260e0330e030e2b236093f1356070b230600630050030e2b70b702b72b704402210058118b73b723b7b732002024420e04402b74006,0x81182e0f072e1b222b22b2606036350e0530cb3066300fd1138b2385535536511660e036b1320e0230cb3066300f148b238663623327503564b73663fbe5b20e,0x3f160e030e0f14b20e030b2bab2f14b20e1b289b2e0fd527830303ba330cb303b2300fd1138b238f1433ba3e0b7f143f16b2f16f143b2b1030b203ba3b2e0750,0xb20cb33b2b260068b2b28330e033b1330cb303b2300f148b2383e0f113e0ba753003b2b20cbb203360068b2b28f16bab2f073b23bab22b2e199f1693030f14b2,0x113838e00b20cbbab2b2f146060330e0fbffd2100e0cbb10e23b23b20e2ba0ba0e080e38b2b280e2baf15003636b2b20e1bafd1140e3ba08ba9fd11599890e0b,0xa090e2fd5280b136630e3ba089980f97fd2120e1b2b200ba0e0fd2139b5b53b2b103090753b23b2b5b50b20cb98b28e0b5b590909b207d20e07d20e47b237765,0xea87782e10e32fd0d522fd52920e3b7b70e02b72b70440045050018118b7b72b72b73b7ba0f380031656b223636b7f3800fd5290e3fc0fc10e13676b2b2b70e,0x881180e0b74b74b7e10b7b7020e32f990eb811800]) c l6 n6
  have l7_9:=lSF2 r_d_7_9 1106 r_x_6 (dH r_P 1662 54 [0xfd21aba00400fd215ba00400ba0e0f780501fd21bba02185f98ba0718b75fd1130303b7b70e02b7e00e02b70440045050018118b7b7fd0c1b7b72b73b72b73b,0x7dc00fd21cfd21d0e0fd52a0e434340e680e5811800fd52b0e15fd21efd52b5fd5280e1b29fd21f9e03b2030909934340404b5b505081050b5b5011020600533,0x55005635fd0b5223b70b7011b7b710101b011d81e004401001558118551e0670030b8106006100d88118165e31e0505255155251e021e22551e00237e02112e5,0x112e8b00225542c0fd52d224b323223223b02b32320202e4b072c5f05227a7732231102e3112e0332232e1112122c8fd52d22c5f0521e021a131131e32328282,0xe1724b3427a221123773230303d87703b8f17bf3003b21e0831f191389b0337731e1201011250e05701201125005118118551552651e05151b1355b01655163b,0xe3b11e15515b05e015151fd52e5151151e05e2b05b051515151515151e30e013fd52e5750030b8106006138118113be3be55155b25511b05b0515151e1511511,0x5105615e61513be3be355be11551e3355b015151fd52f1e15e11515151511355711355115531557706353fd50d171e0b26063113113311b2fd52fb231e1fd454,0x300601651b0f031d6060350015be00b111be00be044005502b78118b1bee1b1f11be7730030b8300770300f1181183636763737763636761766d7d7002b12fd,0x531b1fd531fd532d73fd533fd534434d7674746fd1176565fd5351224114fd531d7344374476556224114b1be2fd5312b1fd536f003e17b0373bc77603fd5323,0xfd53671177b037377fd5376e07117e3b07b07e1d47fd5387e3117262621b610141411d41742b072a4215541e124a51251126621146421d474472155411400fd5,0x381122551e02e51101e022b027e321fd5391211f14f14fd455fd50e30303b73b72b2b22327010110b80b87b07b007072727e08fd53a1b91fd53b8971173b73b7,0x7b7372fd45677b7fd50f2b72b771177b03727d472fd53c2d407167117e3b0727e12727e31fd53d17fd53e21e02e11e02fd5391e3fd53afd53d1e12c8a21e721a,0x112a1e1a2e28282e1824292fd53bfd53e22747427847e1233260e03cb3663f14b233622563636c9f0cfd5377223fd510273b23e0223322b2fd53c7711c950fd5,0x38020051007602ba323e02230306bab7f88d8031050b223030b7e120b70b70b72b1b7b7bab7b70b70b720b7fd11ab72d8b7b7fd11b044022100581184b756033,0x60b255c23003710e0230b830077071002d4d481183e0fd51123321e1313e01fd11c5513131131773e2113603e0175571551557117713717715135117117b21f1,0x3b27737d20707037e0b27550707e0b2760078778f891ba1fd11d1e0d41e1b21b0afd5401551a003be3e011360317557155155711771371771513511711730101,0x1350e057013060063500511811855155355112002770b02022100b281182e0b02727b21e02b23003770b8bf03360068118fd45af0cb2b037371e1b2b22e110e0,0x210022f072e1b222b22211221e0b211717112b2c27b2001b0b21e0]) c l6 n6
  have l7_10:=lSF2 r_d_7_10 1106 r_x_6 (dH r_P 1508 109 [0x30030744b20e04401001400681181e0b877b21e2fd45bb3016443636001b8f1219dc010dc1fd45c1100b844f1255616441101b801771fd54141fd5424167117b,0x8f121e0b80400460e410e255110e117718118fd45df6606b21fd0dd9d47d4f17f21f19d6062fd45e212fd546fd547fd548d6fd45f2b854b02f17b8fd546b820f,0xd549b8b8fd4602bd7bda2f21bdfd547bd2fd0c8bcfd4611e22f191fd54811fd549fd0c891fd4622a74a2d6b8d6b82b8bc0e560e615515081180e117710e05018,0x118003be3e011360be30e055015515571170130177150051171170e23fd54a0e13fd54b6e0b23b2366b23030bd30037f0cf083303f13037e037d20707037070b,0x2550707e0d4760078778730f130fd54b33233fd54c30f0c0030fd54d7b2f0c0e0b8bf03360068118f0cfd54b3f63f793f0cf0cfd055fd54efd0b73fd54d3fd54,0xf22fd550fd0b9fd551fd5520bd0b239fd553b20e2f9afd54ebd0e0fc30e13cb0e1cbcbfd55400cbe1fd555f0cf08b2b2303b2b2f9bfd54df0cfd558f08f08fd2,0x29f13fd55900f130b2b2cbcb33fd55afd55b66f84f8430e033003cb33f133f14d63e3fd54fbebe3f11f113f1330f132b29d6fd550d698e1fc49e000f849cbcbf,0x849f84d6996633b80377fd55cbdfd22b30cbcb3fd55d03676d4fd551b703f9c63fd55afd1200fd1219767303367fd552befd22dd1fd55bfd12217377fd55e30f,0x84f84337d8330b20337e037d2070707b23070550707e0c90078778fd54a73e00303b2fd54ad83fd55f030d803fd22efd22f3d8fd526d830d807fd1230fd561fd,0x11ab2fd562fd123b2b7b7fd563fd11b0b8bf033d80018118b200b20e4b2fd56100b20e0f9d0e13cb0e1b2b2fd56400b2e1fd565b2f13b2e0fd562b200b2051fc,0x5f13b200b2e1cb33b2b266b2b23e00e03cb33b23f14b23e1fd123513f113f11b29b2fd563118b29880090fc69e0b2009b29b2cbb29b2fd566996633b80377fd5,0x67fd23330cbb23fd56806f116d8b2b230fd23463b2fd1240b297d8760336b2701fd235d1b2b8075b2bc3b2b2d6fd56af9afd56bb0b00b0f210077b2b255fd56c,0xf3633b0b0f21b0f36b077c91b01b01fd56db2fd56e0b2b2007b200b2b04b2b0e0b2b0b0b2e27b27b21b21b21fd56fb2b2cbcb00cbb0fd47acbcbb8b800b0b03b,0x83b844b8b0b8bfb8b8f173bf00b88ccb8800b8fd570fd571b8b8bcbc30e030e2b800b20e0b00e0b0b240b20e0b289b280b2cbb27737d20707077b27447e46607,0x77897e0b98770e073d2770e07307707e000c98778fd554fd5647e1b27557e1b2e19cbb2cbd3b2d3b0cbb2d3b2d3e0b0b244b8b2b8b0b2b2b011b2b2d3d311d,0x3d3b81b2d3b2d3c5b91d3b91e2d3d3b2fd553fd555d3b2fd565d3e2f9efd47bd31d3fd512d3e2b2b8d3fd56afd56d11b2fd56f1e0d31d3c5d3e1fd572d3d31fd,0x47cb04b2b80f12f66b27bff1209fd572b2bc3370030b830300d8100d881183e0d83d8fd56b3fd5733b7b7fd57433bff2105fd575b8b03b073e2fd5133e0f2103,0xfd1263b0b033d6fd57733b8fd578b033b03322d63f213f17f21330303fd514773f073fd579fd57a73c5fd57b337bc377322c5373fd5157fd126f071b2fd0dab2,0x3b230b23e3b2fd52f33b2322b23d83715b0fd579b21fd57d51e03053513be3be1155335b053b0fd57a31fd52f1e231fd57e551553113e2fd5171133fd575fd57,0x733c5fd57b3b21e03d69fd56c331131e1d63f19d6338383fd5187e03b8fd578337bc3fd0da3fd57dfd57ef3633773223fd5193d8b07fd57f5177b253b2773e0b,0x2fd5801e033b233b21177f9bfd5737e1b07b27fd5817fd11c5517e4d47e0d47e0d6fd57411d6c5b21e081d689771c51c51177d61d61e0]) c l6 n6
  have l7_11:=lSF2 r_d_7_11 1106 r_x_6 (dH r_P 1514 105 [0xfd47d3d8b80f07517b07e0fd582fd583b805fd584b28fd127d6fd585bf01031b805fd1289b03d8b005fd586185261fd12901b28d83677fd47eb00b2517753d8b,0x7517fd0da177fd12a0118fd58811fd589f21fd58a181811fd12b011811f13b20b2f08fd559b277f137703300b8300770630e036681183e17b037377fd0ad3b2,0x3f13711711fd58bfd58cfd559b277f1370b2fd58d37e0b27557e3b27b27b27e23e17b0373bc77fd0ad03b2fd58e3fd58ffd59071177b237377b21e07117e3b27,0xb07e1fd591fd5927b27fd5937e2117b2f1377f137d2b27e0b27550707e0b2760078778b2fd594b27b27057e6b27b27e0300707bf0770770b80078778cbcb77b2,0x7e04477fd481fd51afd591075d4b25b07fd59517e007fd55ab2fd58bb2fd592b2b23d471b2b211fd596f0777fd597b277b2fd5987007117e23700707b2fd55bb,0x2fd58c7fd59377b2fd050b275570707730030b8300770300f1181183e17f1137377f113f113f117117113e17b0373bc77f1103f113fd59971177b037377fd59a,0x1e07117e3b07b07e1d47fd59b7e3117fd57ff0cfd59a23fd51b3753b2fd5803e2b2fd53c7711fd59550fd59b2503b2fd5943303700b830300f0c600681183e0f,0xcb23fd56e3fd594322fd59c3fd59dfd59eb2fd59cb21e081b2887b2191e0c51c5b21e1771b21b21e00bff17fd483fd0d9f0cb077fd5a0b26030d4fd484fd51c,0xb27b2fd12cfd12df07b2fd0dab2fd5a1b2fd59db2e00e03b200b2b2f073b23fd12c22b2b2fd5a2f07f07b2fd5a1b2b2fd5a3b2b2fd586f0cfd5a47750fd485fd,0x51d775fd5a1b2fd5a5b2fd5a6fd5a77373fd5a1b2b2fd59e7710b20fd00bfd00bb2b01e303800b830377fd112630e036601103e09931e1fd48711b21fd12ec51,0x9d6167101770e073d2779987307707e10e07c9c98778d6fd5667e1b275577b87bc7bc0e2b87377fd5a8440707e0b87e0007fd5a9fd5aa070fd5ab7e20e47bc07,0xbcb80fd5ac77fd5ad40e17070e080070fd5ae0e28778fd48d3fd5acb80b2417b877fd541fd5af0bf340fd48efd5a8fd5adb877fd5b0b23003770b8bf0b200316,0x60b20068118fd488fd51eb2b8771e1b2b20b0fd48f00b80e040f030f0300b00e0b80e0b80f170e2808cc00fd489fd12f0b807017f120fd490fd5a90b80b87017,0x7b87cb7fd49177cb7fd5aa0707fd5aeb8774fd54177fd5b00707b87e20e217e20fd48afd4920e7fd5700367610e0f66f170e5f120080e1f12007708fd5b11b,0x91f12897010fd55d0fd5680e2f7afd23afd48bfd49307fd5080fd51ffd5b20fd5b3070100b8fd571b80f12fd58277fd5a0fd541fd5b46716711707070b8f660f,0x12b80f12707f12f127007e21fd5b517f12040e07f120e07fd4940e07fd5ab0e2b80fd5af77b20e0707080087780e310ef30fd48c0e9fd58377b281180e587780,0xe270d2767370e070f12877807fd49500b8040e180e270d27b2730e7877807fd497007b250e618180e118180eafd4980e9fd58511b2010eaf660e0f76fd0dd903,0xf4cfd5b70fd5b890e030fc7fd5b90fd5ba93076630e981183030e0b70fd4a1d46b21fd5bbf0777b2fd5bcb207fd4a200bff12f120fd5bdb8f120fd5b70fd5b90,0xfd23efd499fd4a3fd509fd520f17fd5bbb0b8fd596fd5a2220e2b0b08fd5befd5bffd5c0fd0b0fd5c18fd5c2b000b0f66f12fd5c3fd5c40e0f66f170e4fd49af,0xd4a400f21f077bdf07f0720e0707fd5c5c5fd5c6c5f127bc0e070c50fd5c70fd49d5b000170077d470e47700f377fd49e7e057fd5a1b0700170e270d276730e3,0x70877807f510e17b25070e0fd4a5fd5bfc591981107fd5b8b5fd5bab5f9ffd49bfd4a6fd50afd521f19b211b2b211b5fd5bdfd5befd5c0b5fd5c5fd5c6f7fc5c,0x5b5b5119e01b5b51e09e0fd0ddf199e08989fd49cfd4a799d6fd5bc7b8fd598fd5a322f0db8fd5c1fd5c2f0df12bcb877887e0887]) c l6 n6
  have l7_12:=lSF2 r_d_7_12 1106 r_x_6 (dH r_P 1657 76 [0x70e0757b220b00e2fd5c80fd5c9177007fd49ffd5ca0b071781070e01fd4a8001e0b291fd5cb00fd5c3fd1300e3f120e1819897011071091008997887780e1,0x91fd4a91e2b219c5fd5c4fd131c5c50e181980e6bc0ef00377b201081180ef0087780ebb27731060e081180e1fd4ac0e4277210811820e827720e381180e2fd4,0xad0efc087780e61f380e210e415515081180e167760e050681180e150010e2f83fac003676b2b210e0f66f170e5708fd0dd1f1919890e070107fd5c90e050707,0xb270e17e007b270d2767d80e37087780e07f510e17fd5a65070e170e2d1f7b7d1d10e07fd5cf730770e07fd5c77e1f7b7f5100d1fd5d07fd5a75570707036630,0xe930d181183030e23070e1d10e07010103e10b0303bc70e030d10f61f7371170b030377fd5a41e0711707070e2707fd5c7007e30106fd5cf773d4fd4b0750b25,0xe27fd4b1007b2bf7400770e87897e0b98773e10bc300780330e039fd5d1031f4d1b503e17937377939397b511b57bc113e17bc373bc779039fd5d23fd132fd5,0xd371b917bc7b237377b21e07117e397cf7e1fd5ca797e31173003770b8b20b278360068118fd4b2fd522b2b0771e1fd4b393030367611b290b20b877b5b50708,0x7e10b21f191b50b51b91b50e7b277f194060e08b26e0980e1fd4b50e4fd58911b2409891b21b980e1fd5cb0b29040ef90fd4b70e9fd58a11b201081180e18118,0xe670d27b2730e870877807fd4b80e17b25070e07701fd4bd0e314140e680e5811801f120050041001fd4be0044b80081b8f665fd4bf0fd5d58fd0dd1fd4c0fd,0x5d5b58030301d20e25010e01070e030050011011414110f121101fd4c20e5b8b80e580e254081e1b889014b7b7420ea81180b7b70b7b720e0224242e1f662e00,0x2022fd4c3220e25582c0fd5d6228b85005c0c00e02b802bd2bd2e10220e22fd4c40e12022fd0b1fd0c822caca0e020fd0b11e6fd0dd112b52b521fd4c511b5c8,0x2fd5d6b52fd0c82b51e021911b51e092fd5d7221e19224242e19282822fd4c622f0d42b8f0d2ca4881e08810e210e15e10108115810e260efc085180e1414150,0x1101150ea81180e11050e2101051151105505e111d251151105501650e0f1600f911e105050e2505100515151010b3ab61b6003b300b3b314141fd5a9fd5aa1,0x10e04b3b30a44b3a41e0500554e01e1a4a110b3030041001fd5d80e25010e0104b30e1b310fd5ab0e25010e21b60e3141410fd5ae0e1b3b30e580e254081e1a8,0xa010b0fd4cc0e6540a0afd5d980e08c10040e3d030e17fd4c80e07fd1330e22037720e27070e080e38778b300b31afd24103fd5b2bafd5dab30fc830fd5b3baf,0xd5dbb3fd4ceb30441a13fd541b81b8440fd4cf31fd542b81b8fc91fd4d011fd5dab5fd5dbb51e2fd5b1fd5b511b5c8fd134fd134b5c1c8c8fd5d9c1c81e7a1a1,0x10e07fd4d10e07fd5d80e2b80377b20e27070e080e387780e148480e198580eab00e954540ef00fd4d5fd1351c8b5a8c1118991e0810e31fd4d60014140e1b0b,0x30e550e15211b51b5fd4d8c8b5f0d04400f054de2e04420e22f5082c0fd136228b322de2e0bafd5b7200fd5ddfd5de02b300202bdbd2002072c5f05227a20e2c,0x3a211a82e0112b52c8fd13422b5c1b5b52fd0cf2992e0bafd5b8292fd0e329e02e0442f0d24b342f0da88292e0992c3001afd5e00f40fd5dd9a19c3a01a9f4ef,0xd5de0440e3fa0302e04420e025b320042500282c082e1fd24a22ba2ba2fd5b9200fd5e1fd5e2]) c l6 n6
  have l7_13:=lSF2 r_d_7_13 1106 r_x_6 (dH r_P 1690 1 [0xe1202bdbd20e572c570e12020e8503c2a1128010302e0112b52c8b5b51121b5b51a112e2ba2ba2fd5ba282182e0442f0d44f0d887278822929e02e1929200fd,0x24bfd5e19901fd24cfd5e2b70b70b7b72b72b70440b700210058118b73b723b7b7317805030202022fd4e62e4b0bd5582c0fd136228b32e0b0f1722fd137b02c,0xc0b02b82f2120202e4b072c5f05227a77f2122c52b52b51121b52c8fd13422b5c121e021b81fd13811f191e32d61d628282e1f0d24b342f0da22112f3677d62,0xbab005fd5e318b0fd5e42002e004520442500282c082e1fd4e72e1b02fd5462b02c0c002b002002e00770700272c572fd1272e3fd54722b5b5221b52c8b51e92,0x1e2fd5481e082182882e0f0d44f0d847278822d61d62e3d62f14b0fd5e5fd4e82c12b54ba2c82fd24dc8fd4e9c8c8bab5c8b5c82c82c81c81fd5bdc82c8c82e0,0xc1c8c1c8c1c8c0c821b511b5b51c111a0e22b30e1220e1202808fd4eca22c38c0e052e3fd4ed2e3fd5be2e1c1c12c82c3b32fd5e622c0c8fa1c0fd4eec0c0ba2,0xc02ba0c00fd5bfc0c02c02c04c042c82c82508c3c8c0c8c3408c3c0c0c3b00502e4fd24ffd4dafd4ef22fd50b2fd524ba2c82ba2ba2ba2c02e2c82c82fd549fd,0x5c02fd5d52fd5d6c02c022c82c82c82c82c82c8fd134c8c1c8fd5e7c8c0c8fd136c0c8c32c3c32fd134c3c3282822fd4f02e0424fd5c12882aa2a28828e24b38,0x4b38a82848488b388b328482b3c3fd4f182b38b3ba848e22424e2b8fd5c2884b8248a288ab38840e1fd5e800b0b00e350fd5e90fd5eafd5e6800fd4f2fd5c3c0,0xfd13920c08a0c1ac0fd5ddfd5e1fcac0fd4f3c0e50e18c0c38b3aac8c855c8c8c0ac0c02858e0fd4f4fd5c4c00c088c08b0b3588558c0c0fd5defd5e2fd251c0,0xfd4f5c0e188aa8c0c38c3c02c1c12fd1342b52b522fd4f62e3fd5c52b5b52a2aa2b5b52c5ab5e22c1b5c1c1b5ab52b5e2c5b5c52b52b52f05b52b5f05b5e1bab,0x5c5b52e1fd0c8fd5c6b5b52fd0c8f052c522b5b5a2ab5ac1b5ab50e22fd4db002271220e12fd0e40e370821fd0e512890e0701010e250100112012b5e11e2b5b,0x52b51188113ba00ba1b6002ba1515fd5c7105bab00aa5005571e1a7a500511b51fd5ed11b51e0fd5e6b511fd5ee1fd5ef88b510e21b60e315151e10e1bab00e7,0x5081e1a8a0e05018118010e21fd4dd001515110050e0b0b00e55081e1a8a0e05010e050fd4de0fd5c81b00051a010e114410e950e210811801fd4df0e61e20fd,0x5c9005010e510e25081187010e2151120201e0515052b002a50071e127aba00ba15510550e05171171050e2110501701005505e175150505050575750ef60ba1,0xf1410e3811800fd5e80e91081fd5ed1890e510e4fd5e41fd5e510e1fd5e9fd5ea0e1108fd5ee1fd5ef19890e1fd13a11fd5f00e581180ef8081180e93ba39b61,0xb610baba121414fd5ca174bab07aa41a915541e1a4a51951e10e2aa0e51fd4fb0014140e15081e19890e05010e610ed5e10e385180ef0085780e95e10e381580,0xe260efc085780e615e10e21087580ef8085180ef7010e95e10e385180ed85780e150e415510e18118005010e211001107fd5f10e050707007e0020e427720e18,0x118002020e222002320e427720e1811820e020e22200230e320e020e0220e02200b227720e1289121fd5f282020227702b0fd0e42200221e0821fd0e51289232,0x77231e0221120101e12818e0010c51e07179010110e270fd5f372730e370877807fd4ff0e17b2005070e0771737fd5f407070751737727707077878e01790707,7]) c l6 n6
  have l7_14:=lSF2 r_d_7_14 1106 r_x_6 (dH r_P 319 35 [0xba030051001fd5f30e210e01070e2ba0e35001050e351001fd5f10e2101070e11e00e510fd5f51e10e11081180e210e01fd5f50c20e510e03ba931141491fd5,0xf4744791554114009ba1b5919551e00057017c2200ba0c7c7fd5d055001e03104400550be00b78118be51511be31131553105500551300f167117351511be311,0x315900b111344304400850330110c69393939fd5d139ba9b2b20039b139c69b2b539fd5d23939fd5f6434917474ba9ba9d2595913341149934437447955ba334,0x114c693939b1c63fd132fd5d33fd132baba]) c l6 n6
  have l7:=(LNa (LNa (LNa l7_0 (LNa l7_1 l7_2)) (LNa (LNa l7_3 l7_4) (LNa l7_5 l7_6))) (LNa (LNa (LNa l7_7 l7_8) (LNa l7_9 l7_10)) (LNa (LNa l7_11 l7_12) (LNa l7_13 l7_14))))
  have n7:908=r_d_7.length:=by decide +kernel
  have l8_0:=lSF2 r_d_8_0 908 r_x_7 (dH r_P 5996 124 [0x6166b16bd0b0b1b3f232b3bdb10b46e02b1b1020b1f522a1b11b911b1b1ab46e8b16e5b16e6fd1066e2f2d66f346e5fd10d6bd112bdb0bdb0bd11b02121e2d61,0x1d66b160e2b1b33b3003b1ba131baf2f6e03ab11319a60060e36b106060060b10606006e0fd13c06e1f3066dd006e3fd13d60dc0ba0e2dc09ba00f299f84ba99,0x906b16e216e4a6e0b06e0b16e116e2b16e0b16e0a6e016e6b1bdb0b12bdb16e02b1f272b1b121b11b1b16e1fd13e6e2f2d66f356e5fd13f6bd1dc12dcbdb0bd,0xb0bd11b02f87121f881e1d911d906e1066b106e0066b10e2b1ba0baf8906609090e16606b16e2b10606e406e0fd14006e1faf66f38006e3fd14160dc0ba0e2b2,0x9ba00f8a9b2b2990906e306f2d6e00606f2d12b31b3bd6e01f2d212f5311b91b916e5f2d6e4f306eaf2d6e5faf6e2bd112bdb0bdb0bd11b02121e2d611d66e1,0xdd6e10e46e0fd0d9006f346e0d26e0dd060e06e296e0b96e00066f690e36f3506060060f38060600dcb33b303f54f553f2df926e03b9b93b990dc0dc0e2dc09f,0x4300f329b9b999090110e0b7ba0b72b16b76b72b16b76211b7ba00b7a11b70110b70b76b72b10b72f87b7e0bab7fd142b76b76b72f3b6b72f43b7b7fd1430b32,0xdc02bd20011221b9129d91001e050e415510e130b10e36068118005010e2b10e1600110010f5600606110e110e010e01010e2660e12b100b10e060e066002f6a,0xe2b70e010910e421120e18118001020e222002900100151e0665661beb1110601beb111f2d616610b310e01b71e1550e05501551f2900be71170550be1f8811,0xbef8a1b011f321e10106e016160660626b126023006e0300231121626b16e1bd2b0f5722bdf6b662f8b2f6c221f4412d6f4566b16e0b163636e016e036363616,0x2636dc22f586e10606ce6ce6b16bd02b33b3bd0606e33f4620302fd1c33a1e12a6eace6e5fd1c46e7fb36e2fd1c66e5bd112bdb0bdb0bd11b02121e2d611d655,0xb044b020b424b3b40b40e2b100f594b1b3f6db3b34b3b044b33ab424b034b02ab43b3b40461410a60550b3b3b1b3b1b34b3b3432323636f8cb02e04b3b3de42b,0x3b4b3b4b3e2641b30e1fd1ca00b3a11af93b02b0b02b12b82b82f57b4e12f04f042b1b1f5a2b1b1f3c2b3b1b1f5bf8d2b1b3b1b3f3d2b12b02b02f413b12b03b,0x2b42f04b02b02f04f41f413b12f413b12f413b42f413b12b43232e23f6e232f8e32322b3b3de2f04f6fb3f70b3e22fd1d5b02b0fb02b02b3b3f5cfb1b3b4b4b,0x1f410a0b40a0b40bdb40bdb40ab402b40e2a0a2aa2b1bde12f6b0e02b10e1b1fd1d92ab4b1b4f2a2b4ab4ab4bdb10f0fbdf0f0fd0f200a2a00fd0f2fd0f20b10,0xfd0f20b10fd0f23a0b43b40a2bd2bd3fd1db00bdf5d3bd3bd2f7100af722a2aa0b402b1b12b1b76b762f5e00b1b1b3f232b30b10b40e0b1b1c72ab1b11b9219b,0x1ab4b70b70e22b1020db00db0b1030300b7302b72b73f3e00b7f473b73b70f48020e2f0909200f492f5f299090b10b1f08f08f8b0b10f5a0e320b10e1b10c78b,0x19f8f9989b10d70e4b10e2b10e0b10e0b1006001006909030f600030f90006060e320f61006060010c700a0100f270e6f730e4f1a0e5f1a0ecf91f08fb4f080f,0xd1ec0f940e3d50d50e260689980ef30fb50e46060e21089980e5a0e010e2b111c706c706b13b136630b3b30e2c71c7622a11ab1e0bebef6c0b1f59f3cb1b10fd,0x1d9002b1b1020b19b1fd1effd1f0b1b19f4ab1c7b1c7c6c7b1c60c7b10c7c73b1b1c73b1b1c7c6c7b1c63f62fd1f33fd1f4fd1f5f502f2bf332c7b110c70e0b1,0xfb6b1f02f76f46be6be6fd1fafd1fb00fd1fcb3fd1fdb30e3c71c76b1e09afd1fe1fd1ff19abe0be0e2b1f4b0b10c70b10c70b1fd0d5090900befd0fa0f77bef,0xb7befd203fb8fb9f9500fbabefbb9befd0fbbe0fbc0f500e2c609f96fd20b00fd20cc79fbdfd0cf990901e3ab1b3f5bb3b4ab491b199fd1ef21b41e0b41b4a1a,0x1e1ab4b4a1e091d9b1d9b1d931b41e321b431b40161e0016fbe1e36161b3b411b4010b3fbf1e26101b411b4fd2100101e22b11e12f442b4b1b1f6df8d2b1b4b1,0xb4f2a2f1bf1b2b1b1f8f2b1b1fd1f0b4e12b11e12f803b42f803b12b41f1b1e02f1bf80f803b12f803b12f803b11e12b43131e23f97131fd2121e121fd21312f,0xabb4fc0b4fd215b411f052f78121f981e1fc111f99b4b4b1b93a2b42a3b432b423b4ae12aa2a9a92aa2b12b82b82f452ab3b1b3f3d2b3ab4ab42992b19929b1f,0x4a2b12f262f262d93a2b43b42a29a2a29d9d93b12d93b12d93232e23fd21a232fd21b2ab3a2b3a9ab32fd21ca2afd21d3b10b10f1a0b103136630b1b130b10e0,0x30b10f1a00b1b13b1b139b13b106e00fd21e0a0b00b00a3b10013100fd21ffd2200663a01310a063036363f9a006f9b36360fc2fd2240bafd0d30e2fd14709ba,0xfd22500f63f799fc3ba990900b13b1b1f02013b1b10b16b16ce063b1fd229fc40a0b00b00a0b1bab11f0201bab1fd22bf9c0660a91019a3b1663fd1c40b1b130,0xb10e03b10b10b1b1fd0d53b1b139b1063036363fd22d006fd22e36360fd22ff9d0bafd1480e2cf09baf1500fc5fc69fd233ba990901e1b4b41e1a116e11e2b01,0xe0a1e7d91e0d91e0d96e016613b3b13ab46e0393b11e3b41161616161fd234616116161e2b3a9ab31e2fd2351e9556e1566560606656526fb3bd25b052bdf036,0x62f912f771e221fd14961b105665106e055635566556e036361616160120662001e2636616366112216e056160650616b11602106610021e15526f2d56566725,0xb0527a662fb42fb771e127a66f2d5651675576556e03636761716e03612211623b133fd23623b133f4636f346e336fd1c603b8f85330f0300330fd1ec03fd203,0xfb8331b9139cc63b106e03b106e1f3506ce66ce06dd3636061066363636160e0b330211266311a063036366006e03636dcdcf9efd2383d2d23f7a3fd23a3f373,0xf4c00f8cf6ef85f853f170fd1db0cc0e03f3e0f600f9400f62fd1f3fb9f9539fbef97b9fd14b3f199fd21a9cc3fc70dd3fd23e0dd0bc0dd0fd14c0bc00dd3d20,0xd2d20f9a0dd0fd22d0dd3bc0dd3fd2340bc0f9f303f7b3fd2416e03fc8390fc9fd2440f1cf1c0e2bc09fd245fd24600f40f4e9fa0f3999090e23fd24a0e12b1,0xb100600600b106dd0e31fd24b002fd24c0e010a106e1030f3a0e830fba831b913896060e410e43010e060e26e70606e006606e3dd6e41600b0f8eb8fd14e2b,0x80f5d0f030e02f470e1fd1f4fbb291fd2121b9119fd21b9fad0ca060b0060066100660f9b060fd22e066ca06610601dc02dc0e21092fd24d001fa11e19010551,0x4410b34b34a0a0e2f4800fbc41e1a4a1441724b0427a05115101b331b4046141016fc2b3fd22fb3411414141616fc9101041b321b3a1100fd24f0014114fca00,0x1e5d044dc004b340b40b40e0d000fd1f541fd21314b3bddc04e00b30a0f044f41040f04ab3b3004e000b360fd2240b30f9d0b34401e00404404e1dcfd244004d,0xc4e2b3b300b30b400b3404b3b3fd251004b34e201050b044b00b30b30e720b10e3fd2520fd2538fc09fd1509989b0040e450e6b100600b00064090e030fd1510,0x6060b3b30e720f280010fcb0e0ab4001fd255002b30e1b3b30e2b000600600b13060e12b3001b30e0a01050b044b00b30b30e74fd215b3fd153b3b34b3b0040,0xe450e440b30e790011211202b0fd154220c122b16260e5220fb502f96fd20b221fd15512ac12112a2ba2e0b102622b102601db21fd11d02dbba2ba2a11226262,0xb72b7fd24520b32f2802b420fd24f020011221f8612ab41001fd256fa22fcc29112fd11ddb2b7b720f93fd1d520f71226db60e120f610e0f2bf332fbff7829fd,0x21cb7f870dab7da0db0b60db0fd1090b62f7c00db2fd25a00f1560fd2250db0f150f159b60db9fd2350b60b7fd10502b72b7f9efd24600b7fd24d9b7fd10ab70,0xfd25bb3fd25cf280fd25d2b30e2b609fd256fa2c72fcdfd25f29fd26090fce9fa305015510b00b00e7c70c781e1a8a1050e450e6b10060010067010e010fd263,0x6060e310e010c7001010e2660e12b100b100600600b10066002fd2640e22db0e010a102112020fd1570e820fd20c821fd15812892010e410e4a010e410010e,0x51e00650613b116610a10e0121e15515510b05b05a0a00f4900c771e1a7a1551755705115101c7f63c7fc5c771171e1f401010a1fd256fa20101e10e0110c70,0x6010c2fcf1e10ab31b30fd256fa2db1e4c211f580b0fb0c20f72c20e1c7a1f981afd21dbef8801e00c70a0b00b00a0f790c70fc60c7aa01e00a01b00fd238f4e,0x1fa11e10e210aa0105515517b05b05a7a91f5f99fbd71e1a7a9191551755715591d9fc3d9fd233d971e127a31b4056151016fa0116161aa1010afcc1e5afd2,0x660101e001e10f5c0fd1590e781e198920b10e3fd2670fd2681010e410e41010e0b1006001006001e00fd15a006060e3b40e1fd26910fce001e00f860010f4f0,0x10e1101e08991e08291e10610613b1166109101e2a001e30fb1b3fd15bb3b40b400900981e19891e1a9b4a011019e21e1911b30019fa31e00016e02b1ce2ab0b,0x1b0fd1512def0fb1ab46e12b1b1fd26b2b1b1fd26c2a1b11f8611b1b1ab46b16e02b12b0b12f0fb16e02b1fd26d2b1b121b11b1b136ce3fd106616ce1f2d63fd,0x26e636ce16ce1fd10d621fd26f12fd0ecf0fb0f0fb0f0f11b02fd270121fd2711e1fd15c11fd15c6e02b1b13a2b03b02a6e1112ce3fd2722fd2733f0a2fa43a1,0xe12a2b16e0b162b0fd2752f0ffd2766e02fd277fa52fd279fd27a21fd27b1fd15dfd27c36361fd27d616ce3fd27e636ce161621fd27f12fd0edf0fb0f0fb0f0f,0x11b02fd280121fd2811e1fd15d11fd15db044b0ab4a4deab4ab4ae0b3e0b1fd282b1fd2834b4fd284b44b44b04b04b04b04b0464b0465454b0fd2854b04b04e2,0xdede5b044b0f285de44dedeab44b0ab44b04b44b04b44b05b0441b4514466b0fd2864b0b0fd2874b04a41414ab0fd2885b05b045a44b4b44b1b0b0fd275b4e0f,0x41e0b1fd289b1fd28ab4fd28bfd28cb1b4fa6b0e5fd28efd28fb0fd290b0fd291b4b0fd0f1b0e0f28dee0fd292b0fd293b0b4b0c3b0f64fd295b0fd296b0fd29,0x7b4b0c3b0b4fd298fa7b4e0f28ab4b4ab4b4aab4aab4ab4ab4ae1b1f0ff0ffd276fd0f2e0b1fd29ab1fd29bab4f7db4ab4fd29daaf0ffd29efd29ff0ffd2a0f0,0xffd2a1ab4b4afa8f7eafd2a4afd2a5ae2b4b4a2b1b12b126262fd2a62ab1b1b0f282def09b1ab42b1fd21ffd220b1b1f4b2ab1b11f8621f09b1ab42e2b1b12f0,0x9b12b1dbb1b1fa9fd2a82b1e02b1b12f09b13232e23fd2a9232fd2aa32322fd2abfd2acde2def09fd2adf09fd2aef09e12f7cfd2af2fd2b0fd2b12fd2b22f09f,0x9fd2b3fd2b4f09b1fd26dd7d7fd277fa50fd282fd289b10fd29a0e0b1b1fa9fd2a80b1fd2b5fd2b6fd2b5f4bfd2b69fd2b7fd2b8b19fd2b90d7fd15e0fd2bad,0x7fd2bbd7fd2bcfd2bdfd2befd2bf00fd2c0d7fd2c1fd2c2fd2c3fd2c4fd2c5060f0ad76fd2c6ce9d7fd15f90fd2c7fd2c80fd0eefd0ee0e2a0b00a0b00cf09fd,0x2c9fd2cafd2cbfd2cc00fd2cdfd2cefd2cffd2d0f02fd2d1f020106fd2ce1fd2cff679fd2d3fd0f690b1b190909a01910a2b1b10b12b16ce062b1fd2d4fd2d50,0xa0b1b0f280de0b1ab42b1fd22bf9c0b1f730a9b11f86019b1ab42b12e0fd2790b1b120b10e02b10b1e0fd0d52b1b129b102302e13fd2d6002fd2d732320fd2d8,0xfd2d902fd1600e2cf092f1500fd2dafd2db2fd2dc299090fd2b5fd2b6f73fd2ddfd272f006f006fd2defd2dfc6afd2e0b0fd2e1b0c6ac7c766fd2e21fd2e3fd2,0xe41f67fd2e5f02b1e0c6afd2e61fd2e71c6ab1f00b1fd27ac6fd283fd28ab1c6fd29bc7e0b1b1fd2b5fd2b6b1b1fd0d5c6fd2e8fd2e9b1c6fd2eac6f00fd0fac,0x6fd2ebf00fd2ecf00fd2edfd2eefd2effd2f0f00fd2f1fd2f2f00fd2f3c6f00fd0fbc6c6fd2f4fd2f5c6f50f50c6fd2f6c6fd2f7c6e1fd2f8fd2f9fd2fafd2fb,0xfd2e2fd2fcfd2fdfd2e3fd2e4c6fd2fefd0cfc6c6fd2fffd300c61e1ab4fd28bb4ab41d91b1fd2b7b1fd2e81b41e1b41b41a1e7fd3011ec61e061e2b4ab4ab41,0xb41e2b41a1e2b01fd3021ee61e0b41e2b41fd3031e2fd3041e0b111fd27bb4fd284fd28cb1b4f7df80e0b1fd2b8b1fd2e9b4e11fd0fc1e2fd305fd3061fd3071,0xfd3081e1b41fd3091f05fabb4fd30ab4fd30bb411f05fd30cfd30d1fd30e1fd30f1e1fd31011fd311b4b4f86ab4b4ab4b4ae6b4ab4b1f26f26fd27cab4fa6b4a,0xb4d9e0b1fd2b9b1fd2eaab4b4afd312aaf26fd313fd314f26fd315f26fd316aab4aab4ab4ab4fd317fd318afd319afd31a1b15156e015151fd27d25b05afd29d,0x6e02fd2ba2fd2eb1e2fd3125115a515de515661fd31b511f0a51e051e0515515b0556151561fd31c5151151e05e0155b0a5a515151fd31d515115151e16e1511,0x515a515a566511fd31e511fd31f517151711f2d551175b057a6e02fd2bb2fd2ec71e07a5e21565611fd32051517515e0155a757575751fd3215151757571173b,0x13fd3223b13fd2723fd26e6ce6ce3fd27e3b0fd28e3bcfd29e6e03fd2bcfd2bd3fd2edfd2ee31fd3051bcfd3133f0ace3ab0b03b0bca3fd31b1e1fd323fd3246,0xe03a1e1bca3bc6ce3fd1616bc1fd31c6ce1fd3206ce66ce3f0a66cece1bc6ce1fd1626bcbc1fd3251b0f1cbcb0bcb0bc11bcfd326fd3271fd3281fd3291e1bc1,0x1bcfd32afd32bfd32cfd32dbcfd285fd28ff1cbcfd29fd2e0fd2a9fd2befd2bffd2d6fd2effd2f0bcfd301fd306f39bcfd314bcfd32efd161bcfd32ffd330fd3,0x31fd332cee0bcfd333fd162bcbcfd334fd335bcf1cf1cbcfd336bcfd337bce1fd338fd339fd33afd33bfd33cfd33dbcfd33ef39bcbcfd33ffd340bc0b13fd341,0xf0a3b13f0acefaa0a0b00b00a0f0a1f0a1fd34301f0af0afd344fd3450660a11019a36630b0fd29030fd2a00e030fd2c00fd2f1fd2f231fd30719fd31506301,0x6163f0a06e0ce161601fd3460b0fd1000e2109fd347fd348001fd3491e190106cece6cece6b06ca6161cecefaa61ce61cecab0fd291b0cafd2a16e0fd2aafd2c,0x1fd2d7fd2f3ca1fd3081cafd316ca1fd34a1b0fd101cab0cab0ca11cafd34bfd34c1fd34d1fd34e1e1ca11ca144174b047a1b311f511fd163fd2abfd2c7fd2d8,0xfd2f441e04a4e15144514e014641461fd33441414e15a151441de4a174b07a4414e0151e0fd350511fd35151445171441fd352411fd35341414141414114]) c l7 n7
  have l8_1:=lSF2 r_d_8_1 908 r_x_7 (dH r_P 4576 40 [0xfd26f44fd27fa4f284ab4fd354fd355fd163fd2acfd2c8fd2d9fd2f541fd30914b44e5fd325fd3354fd3464fd34a4e2dedea4fd356ab444b44e0b4fd357fd358,0x4fd3594fd35a4e2114b044b004b040b40e0fd2ad00fd2f6b0b10b00deb0fd35b4b4fd30ab44b404405454b0fd336004b04b0b0fd151060b046b0ce4e1044b0fd,0x3560b0440ab40a0b00b0b00404b0fd35c005b05b0b0f28010de51b0fd35d45a40aa40904b0ab4014b01fd35e0a4de0fd35f4b00b14b006460b00b0b044dede01,0x441fd35a0b00aa4a01410ab044b004b040b40e0fd2ae00fd2f74b4fd30bb44b404405454b0fd337004b04e10440440a0b00ab40b4404b0b0fd360005b045a440,0xcf021122b0f642afa82b12f022b1262dbdb2fd2c9fd2ca2fd2f8fd2f921fd30c1afd317a1b012fd31b162fd361161fd31d1da1fd3211dafd326fd3381fd3471f,0xd34b1e12ab0b0fd362f28aafd363b42de2b61fd3501b62f1fab0ab0a11a2fd364fd3651e02a1fd3661f8611afd367ab411fd3682fd36411fd369fd36a1b61fd3,0x6b1f221b6a1e1afd270dadafd280b6fd288fd295f1fb6f7ef7cfd36cf02f15f156f7cfd2cbfd2ccf15fd2fafd2fbb6fd302fd30df22b6fd318b6dafd105b6fd3,0x6ddafd36edafd327fd339dafd348dafd34cb6dafd10ab6b6fd36ff28fd370f28b6fd371f1fdeb6fd35cb6fd360b6e1fd369fd36af67b6fd372fd373f22b6fd37,0x4b6fd375fd376fd377fd378b6155105b050a0e0fd2af00fd2e21fd3791fd37a71e07a05505e11fd33a0051511fd37b0601561ce751505105a0e2a01010a05051,0x1fd3680151511f6775750fd36517010710171010b12f02062b10f0a1fd37c6ce062fd37dfd37efd37f0a0b00de0a2fd364f81fd3810110a1101aa21120b0fd29,0x620fd2a40e020fd2cd0fd2fcfd2fd21fd30e1afd31901b001e1fd328fd33b001fd34d1e101fd35102fd0a10e210a2fd36401e0fd3821e1a01e0011fd383f1a51,0x565651515a515a51e1f8151715171155175b057a1c71fd2b0fd2cefd2dafd2e371e07a5e215151511fd33c515175155a51515a7575757511fd369fd36a51e0fd,0x382715171517117fd384fd385fd3861e2afd3871fd35aafd369fd36afd3811e1fd27111fd281ab0fd297b0afd2a5fd2b1fd2cffd2dbfd2e4a1fd30f1afd31aa1,0xb01fd329fd33d1fd3491fd34e1e1ab0ab0a11aa11a155175b057a1d91fd2b2fd2d3fd2dcfd2fe71e07a1d91d95e51fd33e515175155156515655155a75757a57,0x155a51515a1fd36b5151711715151171e07a1fd38851511fd38971e30b4fd298b40b40e0fd2b300fd2ff1e2b41b101011fd38a01101e2fd33f001e8fd15a0601,0x161ce01101b40e21101b40a1b401010b01fd38b11fd375fd376001e9f860101e1fd38c1b41e0010a1e4fd38d1e0b11e06161e2b01e0a1e7a1e4ab4fa7b4ab419,0x1fd2b499fd3001e2b41e6fd3401eab4a9acf1b41e3fd377fd3781ebb41b166ceab0f28deab46e0b1f73b1f4ba1f861ab4a6b061616cefaa6ce6ce1616a1b41ad,0xeab0ab0a11af81fd3811fd3651f671e1a11a6650566066556e055661556e751650515b350565650561fd38e501051e051e0515565b05e065156fd38f56566566,0x15e2bd5bd51515151515151e10e6f020ef801e10e4d50d50e260681180ef80100c10e360681180e4100a0e0100b7010e22f02010d22b1002b10e0b100b10a010,0x1b001e12fd38e162fd39016fd391fd392001fd3931e1010200b0b3002b30e210a2c1160e120101e62a1e1ae001e0016ce51e03fd39451e03fd38e76d26e0766,0x16fd38f0b810e0100fd3911e16060606010060e055015515571170630177650056676171b0fd39513d2ddfaa7d23fd3967d23fd397007f857d20e27d20e1d2fd,0x392797b97b9793030e23d20e1fd0ad0e170100b030377fd3986e0711707fd39907fd10e0e2707fd39afd39b007fd39c7e2010e21fd39d0e1510e26d20e351001,0xfd39e0e010710ce6e10e7811810e250e256565656616ce005b8510e2510e11fd39351e051e050606605505e166d25665660e1610e160e1606005105b00e25051,0xfd39f00511515101011b3b45e100515010e255616500157571050e0f0400a110050010e1701005505e11fd399005175155a100b30a00150511fd3a0005175757,0x1012f811e10210e310021e1202021fd11d00115151e1fd39a1052b002a50102005571e127a50051e52fd11ddbfd3811e10210e110e121e1b7010e220020e3a0,0x1001b002121fd395fd39b001fd39f1e10b0b3fd3a1fd1640fd3a22b30e210a1e021fd3a31afd3a4a01e0001db0e356001fd3a50e21db0e010710fd3651e10e78,0x11810e65001556160e111c7f675e105505010e01157575010e0115e105a51011db57571050e6701005501fd39c005175150e250570106056506e05656e0556e0,0x16e551650515b3505661fd3a6501051e051e0515565b0556651566fd3a75656656615e2bd5bd51515151515151e1616ce516505a51505665110501fd3a851715,0x17165656675576616e176675e215656e0fd3a956567565e27575757515157575711700660066006600660e166ce0e26060e2b0b3b0b300fd3aafd3a61e1fd3ab,0xfd3ac6e09a1e19a006e0f42006fd3a76e0fd3a966060e06e296e0fd11066010b00e2109fd3ad001e290100d2d20d2d20e1d2d2faa0e29090fd3aef420fd3affd,0x3b0fd3b1fd3b26e09fd3b3fd11090fd3b40fd1110e2fd16509fd3b500fd3b69fd3b7fd11299090e86d20e810e0fd3b80e310e0a0e9ce0e96e10e26086680ed81,0x180e26e0fd3b9660606606e3d26e30e166ce0e2606010b00e2109fd3ba001e2901005101b30a00f0401b31b41b31b40e210705505e215651561fd3b400517515,0x100515a100b30a00150510e0100575751fd3bb0e151715171517010ecb00ef205e10e4b00fd1660e2606859800b30ef40b00e2185a80e6ad90e11fd3bc0e8b,0x30e060e3b30e010e3a0e010ebb00e95e10e3a5b350ed90e1a5a50e21db0b7db0e32db002db2dbf81fd38100db00db010a01b002fd3a6162fd3bd161e1fd3adfd,0x3b5001fd3ba1e100b0b3fd3befd16300fd3bffd1672b301020e210a0e01e02a1fd3c01fd16811afd3c1ad9010e01e3a01e00ea10e4f1a0e55e10e410fd3c20e2,0x60685180ef3010e31085780e510e010eb660e1fd3c3fd3c40e7db0e310e0a0e9fd3650eb1e10e381180ee1081180e11011c7fd37a51565651005a510e211db51,0x71517105101c70e11c71f670e210705505e11fd3b60051751505050e2505110e0107575701015151d975571d919e17a1e071d91b45e51fd3b751517515515651,0x565e175757a57155051505a1515711715151171e07a1fd3c55051107110e910ef401e10e381e18010fd1690e26060eefd1670e4fd3c6010e181e081010e21001,0xe510e089810011861681008911001181e08181a0e1110190e11910e280801101e290011811801010e310081100118118810e110e760e810e0fd3c70e810e0a0,0xe8fd21e0ef006e10e386680ed89980eb10e5f1a0e460e95e1010e260e385180ef3010e485780e610e010eb60e3660e1fd3c8fd3c90e7b10e810e0a0e7fd21ffd,0x2200ef102e10e382980ef0089280e13632b10503510206556bd55bd255266311a606036e036360b33066300fd3ca8f8438636636366353120050023b1660e036,0xb1360b33066300f148f14383636f3056566755725526671176636e03636e0360e0660e1660e16dd0e1660e43010e03010e33b10e230e83fd3cb3ba6089380e13,0x6360e060686380e1dd0e060e8f3e0e0d20e390e090e3fd3cc0e3f9a0ef103fd3cd3fd3ce06089380ed89980e260e260e260e16e106086e0860e9f470e010e390,0xe010e4f9b0efd089980e3dc040e1b30e0af480500b3b10e1410e24010e1fc2fd2240e0b3b10e636360e2ba0ba0e080e38b3b3800ba010e32b10e1110e020e010,0xe2a010e3bab100bafd2250e336360e1bafd16a0e3ba08ba9fd16b99890e0ba095010e3f490b10e2fd3cf0b136630e3ba0899800f29050e2f490e050e270100f6,0x3f790e1c70e1ba0e099f845597557f5f559e07b51e0b57a3f84b1050351090fc39e2b5b53f84b103090993636b5b50b30b398ba8e0b5b590909ba66006600660,0x660e36fd22906060e16060e3b2b33b3003fd3d0b2131b2fd3d1660e1663ab21319a006e0fd16c006fd3d26e0fd3d36e0dd0e16e096e0fd16d660dc0f140e2b2,0x9f1400fd3d49b2b299090b10b10e2b1fc40b10dd0e190900fd3d5fd16c0fd3d6fd3d7fd3d8fd3d9dddd00669fd3dafd16d90fd3db0fd1140e2fd16e09fd3dc0,0xfd3dd9fd3defd115990901050e21b11f02051011b11f02005100160e1701005505e215651561fd3df0051751505050051005a0e25050e010e1575751c10e151,0x715171517010b7f890b70db0e12b1fd3e0002b100db62b1fd22bf9c02b10db0f1a0e0f3890900b7fd16f02fd3d0b762fd3e1b762b72b7fd3e2fd3e300b7fd3e4,0x9b7fd170b700fd3e5b3002b30fd3e6020e2fd171090e02c10e1fd3e712afd3e81219a20e1fd3e72fd3e92990903602035105032fd3d06656536fd3d2bd55bd25,0x5266311a63b106060663636e0360b33066300fd3ea8b238636636366305032fd3eb02035136e056536fd3d375572552667117660e036b1360b33066300f148b2,0x3866faf663636e036e0360e0660e1660e16dd0e210fd3e20e010903b10e36f380e230e83b23b26089380e136360e060686380e2660e8fd3df0e0fd3e30e390e0,0x90f380e6fd22d0ef103b23b206089380ed89980e36dd0eb10e0fd3e40e310e090e260e16e106086e0860e2fd22e0efd089980e54100dcfd3db0e0b30e0a050fd,0x3e60e1410e1b3fd3ec0e0104dc0e1fd22ff9d0e0b3b10e636360e2ba0ba0e080e38b2b280e11c900f14fd3dc0e2bac70e010e020e010aba00bab10e3baf150e3,0x36360e1bafd1720e3ba08ba9fd17399890e0ba09]) c l7 n7
  have l8_2:=lSF2 r_d_8_2 908 r_x_7 (dH r_P 5128 84 [0xfd3eddb0e15100fd3d4fd3dd0e450e0fd3e70e01070e2fd3ee0b136630e3ba08998f8a00fc5fc60e5ba0e09e15159b2fd3de7557955fd3e999791e097a09095,0x10509b2fd3efb29fd2339e2b5b53b2b103090993636b5b50b20b398b28e0b5b590909b28991b9891b98900891b9001f19891b989890e1890e03030e23fd23401,0x90e1890e190b230311b26e08118010c50e21089001811880801a1e109101e08991e08291e200900303091fd2351e00011616910b3bab30bab4ba001181e1989,0x1001e05566026fb3bd25b052bdf036e02fd3f02fd3f11e221fd149656651655166316f2dbd121662121e2636616366161656505656505b351505650565651105,0x1fd3f251e051e066556e055661556e75565b05e065156fd3f35656656615e2bd5bd51515151515151e12626211b71121021fd3f4bd25b052bdf0321f0e551e2,0x21fd14911d42121e0511251e431e131e02b1b702b1b70b711b73b73b72fd31b11b7fd3a63b73b7311b72fd3f5c920b0fd3f6b3f3a2b3f21fd3f70b42fd3f8f0e,0x1e02a1fd3f91b911d6fd3faab431c93fd1751e0c91d413f82131c911c91fd17612112f21b0f21b0d611b02121e2d611d60e610ef605e1010e410d50e26068518,0xef3010e260e2185180e510e0100266221c921fd3fcbd55bd21c9551e120101e101201125005118118131e131e051e0065011b1fd3fd51150516651505b35150,0x5650515611c951e051e1551b055be115511fd3cabefd3eabe1e15515b05e0151511fd3fefd3ff51151151e05e2b05b05151511511515151e13f34601fd3f3603,0x63636363fd31c616fd3a7363636163f8211d5d53011d4301f683f17106e03f821103011fd3fefd3ff191b91f19193b0b03b0f0331fd4001e0fd401fd4026e031,0xe1d6b011b0f03b0f03b0d611b0fd4031fd4041e2d611d62010262621fd31d1e1012012c9516100516112501051e4b0151612fd3f451e1fd4031e0bd52b0bd2f0,0x3521551e221fd149512511266201015605021c91156521fd3fcbd55bd21551e120101e1012011250e051181181b01e1fd4041e122551e0616e106e1bd0b0b32b,0x3bd06e402b1b1020b1fd4052a1e1aa6e6a6e0b06e0b16e016e0b16e0b16e0a6e016e8fd4066e5bd112bdb0bdb0bd11a2121e2a11ab166ceab0b0ab1b416e0b1f,0xd407b1fd408a11aa6b061616cefd4096ce6ce1616a11aab0ab0a11afd40a1fd40b1e2a11a0e6fd31e0ef601e10d50e4d50d50e260681180ef7010c10e2681180,0xe4100a0e0100b7f5311c9b7ab7b0b72fd31f11b7fd3a82b1b702b1b70f14b7f14b7a11b7a1b011f2e1e0f2d2c9fd40c102c916c96c9c9fd40dfd40e1c9c91c91,0xe1211220b0b3a02b3ab0ab0a11a2c116201621121e62a1fd40f1b911afd410ab4a1e1a7d26d40dd703d4fd406fd4097d43d4d5d5703d4f82707f687f42707667,0xd4e0070d4d4fd40dfd40e797b97b9793f3063fd411676373fd320776fd3a9363676177b0373d47d47fd412fd413fd11c6e07117e3b07b07e1d47fd4147e31171,0x10db012fd40a11021012d51e00021e121262621fd3211e02d4515161e1d41752b072a5215571e127a51251121c926621156521d4755721557117110e012fd40b,0x1102101e0002811821e4fd4141122551e0360e4b830311fd4156e0311906e03b10606036630e0dc303fd4163ba663d639063036366006e03636360e66e036dd0,0xb830311fd4176006311963b1006e1f690606dd36360e0b2303b23b2663b239063036366006e036366b160e26e0b16dd00f07b33b3003b1ba131bafd418660e16,0x63ab21319a660060060e16b106060b10e06606006e0fd17906e1fd41166dd006e3fd17a60dc0ba0e2b209ba00fd4199b2b299090dc0b20dc0b203030b0b00030,0xf0334b30e1b055b24e0b2b2430ccb23b8f4203b2cc6b260e3b0b2b0b24004b2b8b2e133b8b0b2e1b011b26006b29cc1b21b9930303b73b73e2fd3aa1e033fd41,0xa03b8f68330f033b21e0331b9139cc3e0b03f2131fd41b132fd3f811311d63c93c93c93d41c931c9c93d63d6fd416f08b2f08f5411f131131fd41c01016b2175,0x5731fd41b1511b21f0e55711771b0711fd400717d41e0d567607061651b25117117010b811b2160061e2f555511755711551e0b11f0250511016fd3cbf08b2f0,0x871175e21155151511d556505611fd41d51517515e3051505a7575757551e0fd41e51517575165010567151715171171106013fd41f13c911fd4200b8101e0c9,0xc91e13be3be311311317557115131fd11c55711771371771513511711730031e0b200b266b266b23d50b8b203360069119ba2b22f92b2b2f0cfd323fd3abb2b2,0xf07b2b0b232fd3f8131fd11c11b211b2f07b2f07b23fd401fd402b23fd412fd413b21b2b21b2f0eb2e32b120202b1201f0e6162fd421d5d520b0b32b3f0702fd,0x3f8c9161020b262a1e1b2a2112ba2ba22fd324112fd3acba2b22ba112b01f0eb0fd12611f0e1f0e1fd11cfd11c1b2fd4221b21f0e11f0e1fd17b12112f07b2b2,0xb0f0711b02fd423121fd4241e1b211b2dc0dc0dc010b8f3fdc1fd3251131f85010160e0b84b34f030a155131f68141141b21fd4254e011401b801771e0f68676,0x17f4261640041171170101b81b8f0311001fd426fd427010fd4281e20e5b00e8b055b240bd0bd89980e1b0b2b0b20e040b830cc0e36068998b80e4b00010e090,0x9cc001b90e33b30e1660e13f420e1660e2b8010e09010e6b00e1b20b30e1b055b0404b8b840e1b0b8b0b80e040b89b8b890e290b8ba0ba0f430c903030f9efd3,0x26fd327fd395fd3ad0e0b0b0032c96c961e06162b21fd41e1b22fd42311a11a0c9fd17c03fd429f826c963fd42afd41a6d46fd403c9d4d41001c9c99c9fd17d9,0xb8fd42bfd17e0fd42cf03b8f12f1200119fd42d1b91fd42e9cc1001e00e510e2fd42f0e160e3155150b20f0e81180e117710e050110d50e360681180e110e01,0xe01010e3110e1660e13d50e2c90e01090e5fd3280e421121081180e1fd404b2fd414b20e010f0e89980e11001e006013fd43051e06656613c971d416676611f,0xd4200b810e01c91e1f290fd4190f32010fd2381fd32911bebe0e055011515b21fd42455711701b001771500511711710103fd431dd0e2fd432f853fd0d9003f7,0xafd433fd4343d2fd435fd4366e139d6b93b99900dd3fd4310e33fc7030dd00dd0f38030300fd437fd4383fd13c03fd439fd43a3fd43bfd43c6e03d6fd43d3fd1,0x3d90fd43e0fd1200e2fd17f09fd43f00fd4409fd441fd121990903fd431dd0e2f07f853fd0d9003f37fd442fd4433d2fd444fd445660e1b2dd39b2b93b9993fd,0x4310e1dd0e13fd23e030dd0fd3cc0e0dd30300b2fd4463fd17903b2fd4473fd448b26e03b2fd4493fd17a90fd44a0fd1240e2b209fd44b00fd44c9b2b299090f,0xd437fd4380b2fd4460e2cbf8500b2fd0d900f9ffd32e0b00fd3ae0e1bc0b200cc0b8f420e2fd44dfd44eb2b0b2fd44fb2b8b8b2e1b8f42f420b8fd4500ccb80c,0xc0e0fd4510ccb20bcccb0fd17eb2fd452b0fd453b2f17b2cc0e1b26b2cc9ccb2b9b2fd454b9fd455b29fd45600b0bcb2b2bcb20b203f7a303fd457303e2d83d8,0x3fd32fd83d8fd3af3d83d83d83d83d4d430fd458fd459f68f683f17f21fd45a0ccfd45bfd45cfd422fd45dfd45efd3fefd3ff39d6fd45fb9fd14b3f19d6fd460,0x9cc3fd44dfd44e3fd175f21fd461fd462fd4633d4fd45bfd45cc9e03d6fd4643fd176d6f21fd465f17f17f21fd466f21fd467d6f21f21d6fd429fd468fd469fd,0x46ad6fd46bf19f19d6fd46cfd46dd6fd439fd43ab2b2fd447f137b0b07f7bfd33077f13fd3b0fd46efd46ffd470fd471707d2f130fd472ddfd3cdb2b2f137117,0x7b2b07fd461fd462fd4637d4b2fd473b2fd422fd4731e07117e307fd452707fd4747b27b07e2d4d4fd475fd4767b27fd4777e1b2d570b2076797b97b97971177,0xd23d40dd703d4fd478fd4793d4f82707f687f42707d4fd41dd4d4fd40dfd40e797b97b9793fd43b33fd44837f11373fd33177f11fd3b13f113f1171177b0373d,0x47d4fd47afd47bfd11c1e07117e3b07b07e1d47fd47c7e3117b2f37f0c0b20fd47dfd47eb2fd473fd41db20f07fd17eb2f17f070fd45bfd45cf82b26b20b20b2,0xd5b29b2b9b2f19b29fd43cb2b2f0cf07f0cfd0d9f07fd241fd332f0cfd398f0cfd3b2fd3ceb2b2f0cfd0dab2b2f0cf07b2fd44ff07fd126b2fd45bfd45cb2fd4,0x73fd47afd47bfd11cb2f0ef0eb2b2fd47fb2fd17bb2f07fd480f07fd12df07b2b2f07f07b2b2fd0dafd481fd482b2b2fd483fd484fd0dab2b2fd0dab2e1d6fd4,0x3d9b2fd4499c59fd0db9fc8fd333119fd3b39e2119b9fd485101b990c5b2f07c5d6fd46411b2fd47f1e09cc91b99e2c511c5c599f0791b919ccc501b910c5ccf,0xd486191e0b911cc1fd14b1b91f191fd4879cc11b99b2cc1016901b9b9fd43e0fd44a0e0f3f00f3ffc9fd244fd334fd33507fd3990fd3b4cbf85fd488f85007d2,0xfd489dd0e170100b8fd450b80ccfd46577fd480fd48af687fd4527f42fd48bfd48c1e0711700cc007f177f17f1700fd48d0cc00cc707cc0e0fd48e007e2fd4,0x8ffd490fd491fd4920e0fd4930fd4947fd495797b97b9797010e7fd3360ef60fd466b2b0b20b800f030f03899800fd48d0ef40fd17e0e2fd49689980e490e09c,0xc0e19fd4970e8f420e060e3f170e0fd4950e390e0b90e8fd3370ebfd4510e0fd467b0b0f070b809f07cc90ed90e19b0f3690e1cc0fd43f0fd44b0e2fd498f3e0,0xfd499fd49a00fd245fd246fd338fd3390fd39afd39b0fd3b50e190900fd456fd17c0fd429f82fd49bd5d4e06fd429fd475fd476d4fd481fd482c9e09fd486fd,0x17d900fd49cfd17efd49dfd17e00fd49eccf66f170fd48e0f660f1200f1200f12090e0fd49ffd4a0fd4a199fd4a2fd4a3b9fd14bfd0ddf199fd4a49cc0fd4a50,0xe0fd49ffd4a09fd4a6fd0dd990fd4a79fd4a80e7fd33a0eafd4a90e4dd0e5fd46877b20100fd4aa0fd4ab81180ef30fd4a50e3fd4a1087780e590e090e9fd4ac,0xf2e0e7fd4ad0e390e090e6fd33b0edfd469b2fd47cb20f0e089980ef10f83089980e1907d20fac0dd00fd4b0fd4b1fd4b2fd4b37d4fd4b4d576fd46af82007fd,0x4b57fd4950e2fd49ffd4a0fd4ad797b97b979fd4400fd44c0e2f40f4efd33cfd33d07fd39c0fd3b600d100d170100b0b00fd46a7fd4777fd483fd4841e071170,0x7070e2707fd49ffd4a00e0f8307e2010fd4419b2979b07fa0fd33e779fd3b79e171f4d17f4db9fd4b6b9fd4b7707b990b9dd7b2b07fd46b77b21e071b917ccb2,0xfd1807b97b9b2fd4b87e297b07cc77b97707b9707ccfd4a67977cc97f197979971b917ccb2fd4b9707b9907f19f190e6fd33f0ef80fd46c11b20108911b980fd,0x4ba0fad0ef10cc0e4fd4bb0fd4a70e181b91890fd14b0e2fd4bc0090e590890e1891b989168900891b9001f19891b9898990e09090e29fd34001090090098080,0xb2cc0fd46d11b21e081b9189010c500900cc0010089fd4a800918118890e190e160e060e8b10e010e8a0e010e060e6b10ef006e10e386680ed89980e1dd0dd0,0xe2ddfaa0d20d20e190900ccf420f82fd41dd4fd4226e09b9b990cc0f170e2bc09fd4ad00fd4a19b9f19990901050e21fd24b1fd343051011b11f02005100160e,0x170100550515515515651561d50051751505050051005a0e25050e010e1575751c10e151715171517010b7010e22b1002b1002fd24cfd344fd34501fd39e0fd3,0xb80e1901001b002c9162c9161c911d41c9d5001f0a1e100b0b3002b301020e21090e02c10e1112a1e19a20e11e29010e31cc0e25010e1410e11fd4bd0e01040e,0x1fd3460e01fd1810e216160040e11010e080010fd4be0e281180e2c9fd4ad0e21101020e010a0e2fd347fd3480036360010e0fd4bff3a0e5108fd4c01b91989,0xe010101c90e21fd4a10e25010e01070e210fd4c116610e310811801fd3490e35010e040101104140145145146414641e0cc44144100b800dc1dc1fd34a05101,0x1dc1fd14e004100160e14010e0100414b8100b80f0300140410e0100545141fd4c20e141414141414010]) c l7 n7
  have l8_3:=lSF2 r_d_8_3 908 r_x_7 (dH r_P 4195 49 [0xe2b80e145450b800b80cc84b84890e2b00ef40b80ef40b00e2185980e69fad0e11b90e060e0b80ebb80e010e390e010e4b800b80e045450b8044b844b80e2b0,0xefa090e145b840e110c90b7c90b010162c9162c911c911c9e0fd4ad11c911c90e12f47002fd4c3002fd24dfd34bfd34c01fd39f0fd3ba0e19010e0b0b8fd4c4,0xfd18200fd4c5f032b801020e21090e01e0291fd4c61b9119fd4c79fad010e01e3901e00e310e15e1010010f2e8115810e210e8fd4c80e460ef7010e31085180e,0x510e010e1f0efd4ab0ef00c90e310e090e2f0e0e11e10f0e081f0e1890e2fd34d0efb01081180e110565151565101060011fd4c9fd4ca005b8510e211c951e05,0x1e05010110550551551e0fd4a15115110e11fa11fd34e051010e1101005050e2505110e01015151010144174b347a1b31b4551e1b316b3e14114e25454414141,0x411fd48841414e15a151414a174b37a4414e0151e051545741fd4cb411fd4cc4141414141411404101b30a00f040015101b31b41b31b40e21040440545441464,0x1461fd48900414e100100414a100b30a00140410e0100545741fd4cd0e141414141414010b3040b3b3b0fd35605b30b3e0040b30e3f0400f0480805454e2b8fd,0x48d004b84b3004b384480e0b00055b0b300b35b385a8b3b3fd4ce00b34b34b3b3f3a00b34b384480aa80808b3af0108b30a22f480fd4cf0fd24f1fd35011ba1f,0xd1540101db14141e1fd48e104b0b30aa4010121b0a110e25541e1a4a00500511c1001e40e341001fd4d000a0e0b300101c10e01040e01fd3510e01fd1840e21e,0x30e21010e080e150e2811801b3ab31fd35711b30b30b31fd4cb0101fd4cd14141e2fd48ffd49011010104b3b30aa4a14b3b3a41e050e1550e04e01e1a4a40104,0x1e5dc010e2fcafd251fd352fd35801fd3a00fd3bbfd4d1b100fd4d2b10e3a01001b301e1fd4d3f6816fd4d4fd18516fd426fd427fd491fd49200fd4be1fd4c21,0xe1010a00b3b3fd186f3a00c1b3b300b3fd4ce0c10b30c110ac1e0110e1c10101e6aa1fd4d51b911ac1ab4a01e00e710e8f230e460e554540e410d50e26068448,0xef201085780e61b40e11b90e541001fd4d600a0e0b30050101c10e01040e01fd3590e01fd4cc0e21e20fd4930e210100b30e080e050e14018118010e9660e1d,0x5d50e810e0c10e310e0a0e6fd3530ed1e10fd4280fd4940e281180ef10181180e1104101060011b3f234146464141a0e011c1414141411040e21b31fd35a0510,0x10e14010044054541fd49500414e1040400b30a0014041100545744010e7b00ef6054540e4b806844800b30ef40b00e2b085980e69cc0e19fd4d70e745450e4b,0x80cc84480e2b00ef40b30ef40b00e2185980e69fad0e11b90ebb30e460e6b00ed54540e984480e585980e69f010e7b0fd35c0e3b04b0400b00fd1870010c900b,0xb30e1b00e650a0a8fd4d89fd15099890e0520010e090ac1001fd4d905101060011b1f0251565651005a510e2510e11c1517151711050e21fcb1fd35d051010e,0x1701005505e11fd4960051751505105a0e250510e1575757010e248480e198580e290b40e6b00ef2054540e4b80fd4d70e210b900b30ef00b00e210e010091e1,0x9101e2009dc010e2fd255fd35e010fd3bc0e21b301e1b9fd497001b9010b30e1fd4d90010e610e4f020e460e95e1010f2e0e26060e375150ef701010e475750,0xe610e010e7b0010e12b30e1110e020e010e2a010e3b0fd36000b04b040e1b0b30e6900504fd4dac3fd153c3c34b30e050c32e011202b0fd154220c10e32f96fd,0x20b221fd15512ac102db22b1022f7c2e0ba2b72b7fd49820fd4db2fd4dc02fd4dd2002f4922fd4defd4df229fd4e02002fd4e1fd4e22e011202ba0e521db2100,0x2a112e2b1002fd0d522fd25a22ba22b72b7fd49920fd4e32fd4e402fd4e52002fd4e622fd4e7fd4e8229fd4e92002fd4eafd4eb2b1b12b1b76b762fd4ec002b3,0x3b30e3262db310e12db3a21312ab7b10b70fd0c10e12b1020db0b10e0fd0d530300b7302b72b73fd49a00b7fd4c33b73b70fd4cf020e2fd18809200fd4e62fd4,0xed29909020202b72b722fd36d2e102b0fd186220c111622fd4231e0221fd15512ac12fd18912c922fd3f5122fd42922fd18a2b02fd4eef212fd4ef2e011221fd,0x4f012d6fd4f11fd4f221e02002e002b0011601121002a112e1b72b722fd36e2e1fd3f5112fd11322fd42a22b02fd4f3fd1272fd4f42e011221fd4f512d6fd4f6,0x1fd4f721e02b1b70b702b12fd3f5c9302b33b3202016162c91e00302c93a1e12ab7f3b11fd0c1b73b73b72fd36111b7fd3bd3b73b7311b731311fd3f41e0c93f,0xd41a131fd1131e12112fd127b0fd127b0d611b02121e2d611d6ba2ba2fd4db0fd4e30fd25bb0fd36fb0b0ba0ba0b02b02b04b04b01b01fd49cb002c10c1c142b,0x32b0b02e0c1b0c1b0c3b0c3b00e2554fd4f8c3fd4f9c3c34b321005005c1001a11ac3c32e2fd4dc2b32fd4e42b32fd25cfd362fd37022fd3a12fd3beba2ba2ba,0x2ba2ba2ba22fd4ee2b82fd4f32b82e1b02b02fd42bfd49d2fd4bf2fd4c4c32fd13922fd4fafd157c1e0b4b0e02b3fd4fbfd4fcfd4fdfd4fe2fd136c3fd4ffb3f,0xd5002b02b0e0fd5012fd4fab0b02b02b0fd186b0c1b0c3b0c3b0c3fd502fd503fd504fd505c30e22c10c1e1fd186f3a0a020e2a0a20202fd4dd002fd4e5002fd,0x25dfd363fd37102fd3a20fd3bf0e1a0ba02fd4ef2bd2fd4f42bd2e1fd42cfd49e002fd4c5a2c120e0ae02ac1fd506c1fd5072c1ac1ab40a0e0aa2a2aa0c1e00e,0x41c9002fd5080e31010a0e22fd3640e221212e10e12fd1570e5101821fd15812890e010fd5098928010ef00c160efd02e10e3829800fd4fa0e9fd509089fd50a,0x2890e190ea660e1d5d50e7c10e310e0a0e6fd3650ed1e10e381180ee1081180e110110db01bafd50b1e10a10e11e1f490fd4e60fd2561fd36911ba2ba215151f,0xd49ffd4a05151105b0b00aa575750e071e1a7a50110fd50971175115115e511c16511571517155175572e11fa21fd36a551e071175e11515e2751575b07a5e27,0x5751fd509171e07a75755101060011b1f0251565651005a510e211c1517151711050e21c71f67051010e1701005505e11fd4a10051751505050e2505110e0107,0x5757010fd4de9fd4e79fcd1fd37211ba112ba0101e1fd4a21e6ac3fd4fbfd4fdac1c1c3c111c1010b091e021c11e0c11c1a1a1191e401c11e3c1c101e2011211,0x2ba2ba22fd4df2fd0e32fd4e82fd0e32fd25ffd366fd37311fd3a32fd3c0ba2ba2ba112c11fd13512fd4f0112fd4f51e3fd42dfd4a31fd4c01fd4c61e12c1fd4,0xf8fd4f9fd4fcfd4fec1c1fd506fd5072fd1342112c1fd4d8c1fd4dac111f052fd50afd1581e0c1e0b411fd50c2fd50a1e3fd1551e1c1a229a2c12c1c1ae1c1c1,0xfd155b92aa2a9c1a9c12e1a2ba22fd4e0292fd4e9292fd260fd367fd37422fd3a42fd3c19292a2c322fd4f12b82fd4f62b82e1fd42efd4a4292fd4c72ac3b3fd,0x4fffd500aac1b42b32aa2a9ac3299ae2929aa0e21fd3680e8fd50d0e1db15151e20fd4a50050110fd50e0010c900b0b00ef0050fd50f0fd51081e1a8a0e05011,0x811800701010101050e22020110501010e01701005501515e310051751505b00a505050e25050e01fd5111fd51271e07a5117575701710ef20fd5130eafd4f2,0x1fd4f710e9811800fd5010ed100fd5140fd51581fd50c1890e8f5f9fd4ed9fcc1fd36b1e02ba1fd5160101db1515fd4a61e275b0b07aa51aa1010a915571e1a7,0xa91951951e7ac10511510110e21fd3750e71e20fd4a700101e10fd18b0010c900fd502fd18c0e9c10e1fd517001081e1989a0a0e21e1001010110e0101010e2f,0xd4e10fd4ea01fce1fd376011011010e31101ed00110c3fd5030c1c3010101101c1010e010e01e3c11b41a1e50101e30091e109101e08991e082a181918191a00,0x909091fd377119e11e29fd4a81e20b3fd504fd18d0c1b4b3a9ac30e11181e1989101091101101edc1b41ef10a9c3afd4e29fd4eb91fa31fd3781ef70ac3fd505,0xac1c31e2c11e291e4c11e20e1b10e060e860e010e8a0e010e0b10e010e8b10e010e8a0e010e31e10e381180ef0081180ea10e860e55e10e410fd5180e210fd51,0x985180ef3010e310fd51a85780e510e0100b1010e2b1b401060e1a01001b001e1fd42ffd4a9001fd4c81e1010a0e210afd50dfd513001fd51a1e1a010eb10e4f,0x1a0e55e10e410fd51b0e260685180ef3010e31085780e510e01001b10051001f5600510e31105010e11010e3515b30056515156160e1561151e05100515b0005,0x15151511d50e151e051e05105050e2505100515151010e710e8fd5180e4fd51b0e55e10e410685180ef3010e31085780e510e0100fd51c010e2fd263fd37b010,0xfd3c20e1a01001b001e1d5dd00161e1010a0e210afd50e001e2a010e65e10e410d581580e210e8fd5190e460ef7010e31085780e510e010e8b30e060e3a0e010,0xe8a0e010e8a0ed54540e34e10010eba0e145740ef2010e060ea10ef005e10e385180ea1085780e110e315e10e210010687580ecfd51a0ef7085180ef90b10e06,0xe8b10e060e8a0e010e8b10ef002e10e382380ef0089280e1]) c l7 n7
  have l8_4:=lSF2 r_d_8_4 908 r_x_7 (dH r_P 2122 8 [0xe7f0ed50e7c90e310e090f0e0e6fd37c0ed1e10e381180ee1081180e110e3160e11f0e0e520e01090e520e421120e181180e12e10e182980010010e7f0e60e7,0xfd5080e390e090e6fd37d0ed2e10e382980eefd51d089280e1902b1002b1002f6a001f0e0e32fd37e010fd3c30e13010e32b33b3002c916162f0e360e1163a1e,0x12a001f0e3fd18e001fd3fc1f0e1d41d43d50e11f0a191f0e1fd18f1901020e21092001e29010fd51e0fd51f0e2fd264fd37f0fd3a50fd3c40e190900fd520fd,0x18e0fd521f0ed4fd421d5dd00f0a69fd522fd18f90fd4d00fd0e40e2fd19009fd50800fd5239fd524fd0e599090b7010e22b1002b1002dbf81fd38101db0db0e,0x1a01001b002c9162c9161e1c9fd4ad001c91e100b0b3fd186f3a00c1b42b301020e210a0e01e02a1fd1551b911ac1ab4010e01e3a01e00e710e8f1a0e460e55e,0x10e410d50e260685180ef3010e31085780e510e010e01fd5100e351001fd5230e210e01070e210fd5251e10e310811801fd3820e61e20f83005010e510fd5090,0xe0811870101fd5261fd5120e25101fd51d0e11fd509101075010115e10550e15715171050e2110501701005505e1751505050505757500fd527fd5150efa0fd5,0x281e10e2fd509081180ef8081180e99e11151591fd52475579155b57a1e1791c11e0b591fd5290101091e2b51010a95511818e01e1b590501510110ed10e410e,0x5b40e610ed1e181e180ef4081e0810e31001081a800818180810181e080e5110190e11910180811010e2110101808001101e181180101001008811811c7f0251,0x565651005a510e211db517151711c70510e21c71f67051010e1701005505e11fac0051751505050e2505110e01075757010e151e00c7501e20a10e01ba1e1551,0x5510550c21c750e1f4900c7711715517557c21fcf51511fd3cfc7fd3eec77117fd4b01101011c7651515151515a515a51e1fd50b51715171155175571fcf1f67,0x551e0fd52ac7fd3eefd52b71175e51fd4b151517515e2757575751151e0fd528757571171e03b116163fd52c00b0b33b30036110e13b10e1b1c73a1e1aabeb10,0x1e00c70a0b00b00a3b101e00c70b10c70b10f153a01e00a01301e13fd4b2001fd4c91e1010a0e210aba001e2a010b111fd52dab0b0ab1b411c76b1c7b1fb6a11,0xaa1b01e2fd430fd4b31fd4c11fd4ca1e1a11aab0ab0a11afd50b1fd5251e2a11a1b15051101551355be1155113be3be1e151150515b350565150561c9501051e,0x51e0515515b05e015151fd4205151151e05e2a5a51515151515151e1b3040e27a004b300ab3afd38705a0a0e1401004404a464b3465454b8fd4b5004b84e211,0x410140a0e0b304040e1514a7a0e14b34aab4414a1b94aa005457440101e03b116163b930b3b33b3a0361e1903b19030b1fd52e361b11b911ab403b11e13b93a,0x9b03b0aa3b41e19d23b19d93b19d93a1f1b1e0ab4ab43131e23fd4b6131b91e1a11aa9ab3a11aba191e2a11ab111b9ab0b0ab4b411d26b1fd52fb1fd530a1b91,0xab4a1b01e2b9fd4b71b91b91e1a11aab0ab0a11afd5161fd5291e2a11ab9119a9b0afd266fd388119fd3c5fd132b190b2b1909e1a11aa1b01e2b2b916b2b916b,0x2fd4b9191b91e1a11aa0b2b3a0b0b3a9ab0ac111c1ac1c1119011c11191e6aa1b91b911ac10a1b91e0ac10e9660e1b9d50e810e0c10e310e0a0e6fd3890ed1e1,0xe381180ee181180e110e2b10e060e8b10e010e860e010e8b10eb10e21e10e381180ed81180e5b3010b3010e29010dc010fd269fd38b010fd3c60e190101e1b9,0xfd4bb001b91e1fd517001e290105101060011b1f0251565651005a510e251010b40011c1517151711050e21f4f1fd38c051010e1701005505e11fd4bc0051751,0x505050e2505110e010575171570108118916863b9009b389008911819fd1688a0e18986810e13b101090e13b10109090e0980181001301e13900198118010ba0,0xe210890018118808018587858118581891f02808180168e55e611f2e8681561619885185185e2081805a78858a571851e1988151851718819b48081081818081,2173180042]) c l7 n7
  have l8:=(LNa (LNa l8_0 l8_1) (LNa l8_2 (LNa l8_3 l8_4)))
  have n8:285=r_d_8.length:=by decide +kernel
  have l9:=lSF2 r_d_9 285 r_x_8 (dH r_P 2314 68 [0x6e4b46e0f236e0f526e0f026e0f346e0f1a6e0b46e0b96ebf2f6e5f306e6fd1916e2f2966f276e5fd1926bddcbddcbddcbddcbddcbddcf35f87f88f89d9b9b9d,0x9d9b9b9d9b1f02f02b1f526e1faff8ab4b4f53f69f23f23b1f23b4f54b4f016e0b1f55f92f43b1f1af32f3bb4b4f56f6ab9fd193b1b9b4f57b4f016f2f6ce6ce,0x6f20b4b46f20b1fd1956b466f20b1f0266f02f02b1f6b6f20b1f8b6f20b4b46f20b1f6c6b4b46fd1516f446f456f58f466fd1c36fd1c4b46fd15a6b4fb3fd1c6,0xb4f28f28b4f59b4f6db4e1f8cfd1caf93f5af3cf5bb4f8df86b4b4f3df6eb4f8ececef6fb4f70fd1d5f28b4fb0f02e0f5cfb1fd1d9f2ab4fd1dbf5df86b4f71b,0x4cefd151b4f72cef5ecef3ef47cef48cef49b4cefd15ab4b4f5ff8fb4f28f28b4f60b4f90b4e1f61f73f91fb4fd1ecf94b4fb5f86b4b4fd1effd1f0b4b1f02f2,0xf4a1f026e11f621b4af231f23ab46e01f02f02fd1f31f1af02fd1f41b41b91b91b46e1a6b06b1f026e1d2b16b16a616a6b061616fd1f5f2b6f336fb61616a1f,0x761afd164ab0ab0a11afd1fafd1fb1fd1fc1fd1fd1e1a11a66f0266f026f026f02e0f4a6f026f026d96d9fd1676fd1666fd1fe6fd1ff6f4bf776fb76fd203d96,0xfd1696fd167fb8fd163fd163fd167fb9fd167f95d9fd167fd167d9fbafbbfbcf96d9fd20bfd168d9d9fd20cfbdd90f1af1ab1f3406e00fbe0b40f230f230b4b1,0xf550fbfb1f020fd2100669b40b99b90b46060e2b1f6b0b10f2006f200f1a06909006fd1960f976fd2126fd213fc0006fd21596fd19760f780fd16a0e2fd19809,0xf9800fc19f99fd16b990900f1af200f1a6f1a6f1006f1af1afd21afd21b0b40f230f230b40f1af1afd21c0f1af1afd21d0660b49b90b99b46f30060f200e1b1f,0x8b0b10f200f1a0606f38909006fd19a0fd21e6fd21f6fd220f9a006f9b96fd19b60fc20fd1720e2fd19c09fd22400fd2259f63fd173990909b4b41b96e11b91b,0x49d91b99b41b91d91b91d91b99d91b99d96e4b36b36b1f6c616d996969b46e1b4b46b361616b9f79696b91616b411b3b499b39119fc3191e29119fd229f52661,0xfc46e3f036b06f44f72616fd1fef976fd21e6fd1496161f2ef2eb0b41fd19db0f3a1b46e0fd22bf9c1fd22dfd22ed51fd22f1b41b91b91b4b06f10b0fd19e6e0,0xf101f2e66f10f9d6f106f1016f101fd19f6b011b0f03b0f03b0f0311b0fc51fc61e2fd14911fd1491f026f2e6f2066f2ef2efd233fd2341f2ef101b4afd19d1f,0xd151ab46e01f2ef2efd2351d5f2efd2361b41b91b91b46f2966f106a6b06f45f5e616fd1fffd2126fd21f6a616a6b061f2e6e1f2df10f9e6f106f101616a11aa,0xb0ab0a11afd2381f7a1e2a11afd23af3466f37f4c6e0f276dd6f106ddf036f856f58f3e6fd1f56f4bfd2136fd2206cc6b96d5e0f03b4fc7fd19df68fd151f03b,0x4fd23ef9cf9ff7bfd241f2efc8fc96e0ccb4b9e1ccb4f03cc6f10f03f686ccf10f9d6f10f10f9e6f1066f10d5d566d5d5b9cc6f10b9fd1806ccf03fd244f03fd,0x17ef03fd245f03fd246f03b9b9ccf40f4efa0fd24accb9b9ccccb9b9ccfd24bddfd24cddccddf85ddf46f47ddf2bddf77fc0ddf9addccddf79ddccfd24df68cc,0xfa1fd24ffcafd251d5e0ccfd252fd180ccccfd253ccfd17eccfcbccfd255cce1fd256fa2fccf7cccfd25afd14bccccfd25bfd25ccc0f1a06060fd25dd5d5f10f,0xcd0b40fd19d0d50b40d5d5fd25f0d5d5fd2600660b49b90b99b46060e2fd1c3f480f330fb70e1909006f030f106f106d5d506e0f0a96b960fce0f3a0e2b909fa,0x300fd2639b9b99909066d566d56f036f036d56d5e0fcd6b9d56b9d5f036fd14e6fd1c4f496fb66fd203fd2156f9b6fad6b96f03fd264f03fd182f03fcff03fd2,0x66f03b9b9fadfd267fd268fd269f4ffadb9b9fadfadb9b9faddc11b3ab3f41b3af41fb3fd1c6f5ff8f11f76b3fb8b3f23fd26bf23161f23b36fd26cf20f78b3f,0xc2b3a11aa1b31e3fd19d161fd15116fd244fd2531fce1fd2641e1ab4f011b4af3aaf3af3aab3fd26daf01b3af0111af011b4b4fd26e1fd26f1e2fd270fd2711f,0xd272fd273fa41fd2751b41b91b91b4a11adc0b80e2f59f600b00fb90e2f23060f230690900b3b30b0b8b0b8fd245fcb00b8fcfb8fd19dfd276fd19d060d5b86f,0xd277f109b8b890b3fd26d0f01b30b4f010b40fa50f01fa50b309fd27900b0b0fd1a00fd2720f3ab0fd27a9b0c390b4b490909f01b4f010b99fd27bb9fd27c0b4,0xf2306060f23b3fd15106b360fd19d0fa5f01b3f3a0fd27db3fd2750fd1a00b4b4b3b40b9b3b90b4dc0b80e2f6df900b00f950e1b30b300b3b30b0b8b0b8fd24,0x6fd25500b8fd266b3b8b8b30b30b30b40fa50b4f010f01b30b3f01fd27e00b0b3b0c3b3b30f010f35dbc9dbc1dbfd154c1fd27ff55db6fd280fd281db6f8cfd1,0xcaf61f73dbfd1fafd1fbdbfbaf98dbfd224dbc1dbfc3c1c1c9fd187c1fd282f9cc96fd283fd284c96fc5c9fd238c9f40fd256c9fa3c9fd267c1c9fd18bc1c1b4,0xfd285fd1a0fd286fd1a0c1b4fd287f01fd186f3ac1fd26ec1fd186c1fd279c1fd27ec1e1fd288fd289fd28afd28bfd28cfa6c1b4fd28efd28fb9fd193fd155b9,0xc1fd290b4f01fd291fd292fd293fd288fd289fd28bfd28cc1f64fd155c1c1fd295fd296fd297fd298c1f87010e2f93f91010fbb0e2fa7fd29afd29b060f1a06f,0x7df20a01001b001e1f4efa2001fd2681fd29dfd29efd29f060d516fd2a0f101e1010a0e2b40fd2720b40fd2a1010afd291fd292fd2930fa81f7e1fa6f7e1e10f,0xd28afa8a0101b40b91b90b40f1a06060fd2a40d5f0efd2a56f1006fd2a6fa9fd2a8fd2a90b40fd1a00f3a0b4fd288fd289fd2aa0fa8fd2ab0b49b90b99b4f880,0xf0e0e2f5afb40fd1fc0fbc0e190900f0efd1a10fc6f0ef7af0efa0fcc00f0efd2699f0efd1a290fd26f0fd1570e2fd1a309fd288fd2890fa8fd2acfd2adfd2ae,0x9fd2affd158990fd2b09fd2b101f02c7fd2b26f2016fd2b3fd2b4fd2b5fd2b61f2e16161fd2b71b4afd2b81fd275ab41f7efd2abfd28bfd28cfd2aa1b41b91b9,0x1b4f8911c7ab0b0af3cf5bfd1ecf9411fd1fdc7f96fc1c7fd225c7a11aa1b01e2fd24af7c1fd2631f4f1e1a11aab0ab0a11afd28bfd28c1f7efd2acfd2adfd2a,0xe1e1a11ab911b9ab0b0af8dfb511d9fd20bf99d9f63d9a1b91af80b9fd2b9b9fd2ba161b9b96b9f20a1b01e2b9fd25a1b91b91e2b9161b916a11aab0ab0af011,0x1b9aab41b91b4af01f641fd2af11f01b41b91b41b4b4a1b91af01b9fd2bb1b91b9b9fd2bc1b9e0010e2f3dfd1ef010fd20c0e190100fd2bd060b90601b901e1b,0x9fd25b001b91b911b911b9b9fd1a4060b916b9f10010f050e21b909f010b4b9f010b90b40f01b9fd2befd295fd29600fd2b01e0b911f011fd1930b90b91fd2bf,0x9f01b41b90b40b4b41b9b91b996169fd2c01b916161b91b49f011b99b41b91fd2c11b91fd1939b4b41b9e0119b49fd15b9f6efd1f0119fbd9e2119b41b91e2b9,0xfd25c191b91e1b411f05b499f019f0111b99fd297fd29819fd2b11e29b41b99f01b4]) c l8 n8
  have n9:24=r_d_9.length:=rfl
  have l10:=lSF2 r_d_10 24 r_x_9 (dH r_P 62 65 [0xf52f20f10f20f01f20f23f23f34f2ff20f30f20f29f27f20f35f20f01f20f87f01f01f10fd19df01f88f10f89f10faff8af10f53f10f69f01f10fd1a4f01f01f,0x54f01fd1a0f01f55f01f92f01e1f43f32f3bf56f01f6afd193f01f01f57f6bf01]) c l9 n9
  exact lSr2 r_B l10

def T_raw:=9804060478073427455
def wit:Circuit:=⟨[⟨.not,[5]⟩,⟨.and,[0,3]⟩,⟨.and,[2,5]⟩,⟨.or,[7,8]⟩,⟨.and,[1,4]⟩,⟨.and,[10,6]⟩,⟨.or,[11,9]⟩,⟨.and,[7,10]⟩,⟨.or,[2,3]⟩,⟨.and,[14,4]⟩,⟨.or,[12,15]⟩,⟨.not,[16]⟩,⟨.or,[17,13]⟩],18⟩
theorem wit_legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxHeartbeats 0 in
theorem wit_ok:∀ x:Fin 6 → Bool,wit.eval (List.ofFn x)=fO T_raw x:=wOK wit_legal (by decide +kernel)
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) 13:=⟨wit,wit_legal,by decide,wit_ok⟩
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) t):13 ≤ t:=by
  by_contra! hlt;exact tS2 (T:=T_raw) (Tp:=r_T) (V:=13) (p0:=0) (p1:=18) (p2:=50) (p3:=58) (by decide +kernel) (by decide +kernel) r_B (by change Lw true r_R r_T 11;exact r_L) h hlt
end PEqualNP.Outside.V_meta_127568__k13
theorem PEqualNP.Outside.V_meta_127568__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9804060478073427455 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9804060478073427455 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127568__k13.upper, PEqualNP.Outside.V_meta_127568__k13.lower⟩
