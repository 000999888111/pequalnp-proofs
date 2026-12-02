import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127342__k13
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


def y0:=0xaaaaaaaaaaaaaaaa
def y1:=0xff00ff00ff00ff00
def y2:=0xcccccccccccccccc
def y3:=0xffff0000ffff0000
def y4:=0xf0f0f0f0f0f0f0f0
def y5:=0xffffffff00000000
def y6:=0xa0a0a0a0a0a0a0a0
def y7:=0xffffffffff00ff00
def y8:=0xcccccccccc00cc00
def y9:=0xffccffccff00ff00
def ya:=0x5f5f00005f5f0000
def yb:=0xcccc0000cccc0000
def yc:=0xaaaa0000aaaa0000
def yd:=0x4c4c4c4c4c4c4c4c
def ye:=2863311530
def yf:=0xffccffccffccffcc
def yg:=0xaa00aa00aa00aa
def yh:=0xcccccccc00000000
def yi:=0xffffa0a0ffffa0a0
def yj:=0xff00ff00000000
def yk:=0xffffffffa0a0a0a0
def yl:=11141290
def ym:=0xcc00cc00cc00cc
def yn:=0xffa0ffa0ffa0ffa0
def yo:=0xff00ff00ffaaffaa
def yp:=0xffffffffaaaa0000
def yq:=0xfcfcfcfcfcfcfcfc
def yr:=0xa0a0a0a0a0a0a0a
def yt:=0xfff0fff0fff0fff0
def yu:=0xcccc0000cc000000
def yv:=0xc0c0c0c0c0c0c0c0
def yw:=0xff000000ff0000
def yx:=0xff000000ff000000
def yy:=0x8888888888888888
def yz:=0xcccc0000cccc
def yA:=0xffffaaaaffffaaaa
def yB:=0xaaaa0000aaaa
def yC:=0xaa00aa00aa00aa00
def yD:=0xffffffffffa0ffa0
def yE:=0x3333333333003300
def yF:=0xf000f000f000f0
def yG:=0x3333000033ff0000
def yH:=0xc0c0c0c0c0c0c0c
def yI:=0xcc00cc00cc00cc00
def yJ:=4294901760
def yK:=0xffff0000ff000000
def yL:=0xcccccccccc44cc44
def yM:=0xffffffffffaaff00
def yN:=3435973836
def yO:=9570295248191658
def yP:=0x5f5f5f5f5f005f00
def yQ:=0xfffff0f0fffff0f0
def yR:=16711680
def yS:=0xf000f000f000f00
def yT:=0x4c4c4c4c4c004c00
def yU:=0xff4cff4cff4cff4c
def yV:=0xaaaaaaaaaa00aa00
def yW:=0x3030303030303030
def yX:=0xfcf0fcf0fcf0fcf0
def yY:=0xffc0ffc0ffc0ffc0
def yZ:=0xff00ff00aa0000
def y00:=0xecececececa0eca0
def y01:=0xaaaaaa00aaaaaa
def y02:=0xffccffccff44ff44
def y03:=0xccc0ccc0ccc0ccc0
def y04:=0xffaaff00ffaaff00
def y05:=0xffffff00ffffff00
def y06:=0xb3b3b3b3b300b300
def y07:=0x4c4c00004c4c0000
def y08:=0x2222222222aa22aa
def y09:=0xcccccccc44444444
def y0a:=0xf0f00000f0f0000
def y0b:=0x4444cccc4444cccc
def y0c:=0xcc00cccccc00cccc
def y0d:=0x3333333300000000
def y0e:=0xeeeeeeeeeeeeeeee
def y0f:=0x2222222222222222
def y0g:=0xff88ff88ff88ff88
def y0h:=0x8080cccc8080cccc
def y0i:=0xf0f0f0f0f000f000
def y0j:=0x2a2a2a2a2a2a2a2a
def y0k:=0xffcc0000ff000000
def y0l:=0xcccccccccc00cccc
def y0m:=0xa8a8a8a8a8a8a8a8
def y0n:=0xf000f000f000f000
def y0o:=0xa0ffa0ffa0a0a0a0
def y0p:=0xff550000ff550000
def y0q:=0xffff000055550000
def y0r:=0xfafafafafafafafa
def y0s:=0xff00ffccff00ffcc
def y0t:=0xffccff00ffccff00
def y0u:=0xffecffecffa0ffa0
def y0v:=0x33000000ff0000
def y0w:=0xc0c0f0f0c000f0f0
def y0x:=0x7777000077770000
def y0y:=0x5f5f5f5f00000000
def y0z:=0xcccccc00cccccc
def y0A:=0xeecceecceecceecc
def y0B:=0xffffffff4c4c4c4c
def y0C:=0xcc80cccccc80cccc
def y0D:=0xffffffff00aa00aa
def y0E:=0xff00ff00a000a0
def y0F:=0x4c004c004c004c
def y0G:=0xaa00aa00aaaaaaaa
def y0H:=0x3300330033003300
def y0I:=0xcccccccc4c4c0000
def y0J:=0x5f0000005f0000
def y0K:=0xffccffccff00ffcc
def y0L:=0xcccccccc88880000
def y0M:=0xffff000000000000
def y0N:=2863267840
def y0O:=0xffffffffcccccccc
def y0P:=0xcccccccccc80cc80
def y0Q:=0x5f4c5f4c5f005f00
def y0R:=0xffffffff5f5f0000
def y0S:=0xaa88aa88aa00aa00
def y0T:=0x8888888888008800
def y0U:=0xeaeaeaeaeaeaeaea
def y0V:=0x5050505050505050
def y0W:=0xc0c0ccccc0c0cccc
def y0X:=0xffffccccffffcccc
def y0Y:=0x3f003f003f003f00
def y0Z:=0xececececa0a0a0a0
def y10:=0x22222222aaaaaaaa
def y11:=0x5555ffff5500ff00
def y12:=0xcfcf0000cf0f0000
def y13:=0xb3b3b3b3a0a0a0a0
def y14:=0xc0c0c0c0c000c000
def y15:=0x3030303030f030f0
def y16:=13369548
def y17:=0xfaf0faf0faf0faf0
def y18:=0xfcfcf0f0fcfcf0f0
def y19:=0xa0a0ffff00000000
def y1a:=0x5f005f00000000
def y1b:=0xcccccccc0000cccc
def y1c:=0x88888888aaaaaaaa
def y1d:=0xecececececececec
def y1e:=0xf0f05050f0f05050
def y1f:=0xffff3030ffff3030
def y1g:=0xcccc0000ccaa0000
def y1h:=0xccccccccccaaccaa
def y1i:=0x3333333333aa33aa
def y1j:=0xff80ffccff80ffcc
def y1k:=0xff000000ffaa0000
def y1l:=0xff00ff00ffffff00
def y1m:=0xcc80cc80cc80cc80
def y1n:=0xaaff00ffaaaa0000
def y1o:=0x4444444444444444
def y1p:=0xf2f2f2f2f2f2f2f2
def y1q:=0xaaa0aaa0aaa0aaa0
def y1r:=0xfff03330fff03330
def y1s:=0xcccc4444cccc4444
def y1t:=0x3330333033303330
def y1u:=0xff003300ff003300
def y1v:=0xf0f0f000f0f0f00
def y1w:=0xffccccccffcccccc
def y1x:=0xb3b30000b3b30000
def y1y:=0xa0ffa0a0a0ffa0a0
def y1z:=0xffcf0000ff0f0000
def y1A:=0xf0c0f0f0f000f0f0
def y1B:=0x3333333333ff3300
def y1C:=0xff44ffccff44ffcc
def y1D:=0x33330000bbbb0000
def y1E:=0xf0c0f0c0f000f000
def y1F:=0x30003000f000f0
def y1G:=0xffff00f0ffff00f0
def y1H:=0xff00f000ff00f0
def y1I:=0xf0f0fcfcf0f0fcfc
def y1J:=0xccccc0c0ccccc0c0
def y1K:=0xcccccc00cccccc00
def y1L:=0x50f050f050f050f0
def y1M:=0xaaa0aaa0aaa0aaa
def y1N:=0x30f030f030f030f0
def y1O:=0xfc00fc00fc00fc
def y1P:=0x88aa88aa88aa88aa
def y1Q:=0xff000000ff00
def y1R:=0x3333ffff33aaff00
def y1S:=0x3333333333a033a0
def y1T:=0x33003300aa0000
def y1U:=0x3333333333aa3300
def y1V:=0xb380b380b300b300
def y1W:=0x5f005f005f0a5f0a
def y1X:=0x33333333aaaa0000
def y1Y:=0xffeeffccffaaff00
def y1Z:=0xcccc0000eeaa0000
def y20:=0xb3b3a0a0b3ffa0a0
def y21:=0x7777777777007700
def y22:=0xff00ff005f0000
def y23:=0xa0a0ffffa000ff00
def y24:=0xffccffccff80ff80
def y25:=0xbbbb3333aaaa0000
def y26:=0xcccccccceeaaeeaa
def y27:=0xffff0000ff550000
def y28:=0xaaaa00aaaaaa
def y29:=0xdddd0000dd550000
def y2a:=0xcccccccccceeccee
def y2b:=0xffccff00ff00ff00
def y2c:=1280068684
def y2d:=0xff5fff00ff5fff00
def y2e:=0x5f4c5f4c5f4c5f4c
def y2f:=0xaaaaaaaaaaaa
def y2g:=0x55ff000055550000
def y2h:=0x8888000088880000
def y2i:=0xffffffff88888888
def y2j:=0xff000000ffff0000
def y2k:=0xaaaaaaaa00000000
def y2l:=0xb0b0b0b0b0b0b0b0
def y2m:=0xd0d0d0d0d0d0d0d0
def y2n:=0xcececececececece
def y2o:=0x8a8a8a8a8a8a8a8a
def y2p:=0x3232323232323232
def y2q:=0x5454545454545454
def y2r:=0xf0faf0faf0faf0fa
def y2s:=0xff00aa00ff00aa
def y2t:=0xf0f03030f0f03030
def y2u:=0xff0fff00ff0fff00
def y2v:=0xafafaaaaafafaaaa
def y2w:=0x5555000055550000
def y2x:=0x2222aaaa2222aaaa
def y2y:=0x3333000033330000
def y2z:=0x5500550055005500
def y2A:=0xccc0ccc0ccc0ccc
def y2B:=0xc0ccc0ccc0ccc0cc
def y2C:=0xfc00fc00fc00fc00
def y2D:=0xaa88aa88aa88aa88
def y2E:=0xaa88aa00aa88aa
def y2F:=0xf0fff0f0f0fff0f0
def y2G:=0x33ff000033ff0000
def y2H:=0xf0fcf0fcf0fcf0fc
def y2I:=0x4c4c00004cff00a0
def y2J:=0x4c7f00004cff0000
def y2K:=0xcc80cccccc00cc00
def y2L:=0xffa0ffffff00ff00
def y2M:=0xff5fff5fff00ff00
def y2N:=0xcccc0000cc440000
def y2O:=0x3333000033bb0000
def y2P:=0xff880000ff880000
def y2Q:=0x4c4c00005f5f0000
def y2R:=4288741280
def y2S:=0x5f5f5f5f4c4c4c4c
def y2T:=0xececa0a0ececa0a0
def y2U:=0xffffa0a0a0a0a0a0
def y2V:=0xcccccccc80808080
def y2W:=0x7777000055550000
def y2X:=0x5555000055ff0000
def y2Y:=2290649224
def y2Z:=1600061440
def y30:=3435921408
def y31:=0x33330000ffff0000
def y32:=0xf0f0f0f000000000
def y33:=0xc4c4c4c4c4c4c4c4
def y34:=0xa2a2a2a2a2a2a2a2
def y35:=0xf8f8f8f8f8f8f8f8
def y36:=0xf4f4f4f4f4f4f4f4
def y37:=0xdcdcdcdcdcdcdcdc
def y38:=0xff0aff0aff0aff0a
def y39:=0xaa0aaa0aaa0aaa0a
def y3a:=0xcfcf8a8acfcf8a8a
def y3b:=0xc0c0d0d0c0c0d0d0
def y3c:=0x3f3f30303f3f3030
def y3d:=0x3030baba3030baba
def y3e:=0xffcc0000ffcc
def y3f:=0x3333222233332222
def y3g:=0xf0f0fafaf0f0fafa
def y3h:=0xffffc0c0ffffc0c0
def y3i:=0xff0f0000ff0f0000
def y3j:=0xffc0ffccffc0ffcc
def y3k:=0xcccceeeecccceeee
def y3l:=0xf0f00000f0f0
def y3m:=0xaf00af00af00af00
def y3n:=0xa0f0a0f0a0f0a0f0
def y3o:=0x7700770077007700
def y3p:=0xff330000ff330000
def y3q:=0xa0aaa0aaa0aaa0aa
def y3r:=0xfcccfcccfcccfccc
def y3s:=0xfff0f0f0fff0f0f0
def y3t:=0xf0f0fff0f0f0fff0
def y3u:=0xffffcc00ffffcc00
def y3v:=0x3300ff003300ff00
def y3w:=0xee00ee00ee00ee00
def y3x:=0xaa000000aa000000
def y3y:=0x3333333320a020a0
def y3z:=0xffffffff5f0a5f0a
def y3A:=0x3333333322aa0000
def y3B:=0xffccffccffaaffaa
def y3C:=0xa0b3a0a0a0ffa0a0
def y3D:=0x33003300aa00aa
def y3E:=0x33003300ff0000
def y3F:=0xcccc8080ffffa0a0
def y3G:=0xee00cc00aa0000
def y3H:=0xffffffffffaa0000
def y3I:=0xa0a0a0a0a0ffa0a0
def y3J:=0xffdd0000ff550000
def y3K:=9757796340509354
def y3L:=0x5577000055ff0000
def y3M:=0xaa88aaaaaa00aaaa
def y3N:=0xff88ff88ff00ff00
def y3O:=0xff00ff00880088
def y3P:=0xff00ff00ff88ff88
def y3Q:=0x3333333313130000
def y3R:=0x7f7f33335f5f0000
def y3S:=0xffa00000ffa00000
def y3T:=0xa0a0a0a0ffffa0a0
def y3U:=0xffffffffff550000
def y3V:=0xffff000000aa0000
def y3W:=4289396480
def y3X:=0xeeeeccccaaaa0000
def y3Y:=0xaa000000aaaa0000
def y3Z:=0xff22ff22ffaaffaa
def y40:=0xdddd000055550000
def y41:=0xff00ffaaffaaffaa
def y42:=0x33bb000033bb0000
def y43:=0xcc88cc00cc88cc00
def y44:=0xcccccccc4444cccc
def y45:=0xaaaa0000aa000000
def y46:=0xcccccccccc88cc00
def y47:=0xa0a0a0a0aaa0aaa
def y48:=0xaaaaaaaaaa00aaaa
def y49:=0x80808080a0a0a0a0
def y4a:=0x7777000077ff0000
def y4b:=0xffffffffff88ff88
def y4c:=0xffff000088880000
def y4d:=0xdfdfccccdfdfcccc
def y4e:=0x5f5f000000000000
def y4f:=0xeeeecccceeeecccc
def y4g:=0x5555ffff00000000
def y4h:=0xffffffffcccc0000
def y4i:=0xffffffff00ff0000
def y4j:=0xffffff00ff00ff00
def y4k:=0xcc44cc44cc44cc44
def y4l:=0x55550000ffff0000
def y4m:=0xcc0ccc0ccc0ccc0c
def y4n:=0xa0a0a0aaaaaaaaa
def y4o:=0x4444444444cc44cc
def y4p:=0xaaaaaaaa0000aaaa
def y4q:=0xcccc00cccccc
def y4r:=0x8c8c8c8c8c8c8c8c
def y4s:=0xaeaeaeaeaeaeaeae
def y4t:=0xbabababababababa
def y4u:=0xc8c8c8c8c8c8c8c8
def y4v:=0x7070707070707070
def y4w:=0xe0e0e0e0e0e0e0e0
def y4x:=0xfc54fc54fc54fc54
def y4y:=0xcae0cae0cae0cae
def y4z:=0x3333aaaa3333aaaa
def y4A:=0xffff5050ffff5050
def y4B:=0xf0faaaa0f0faaaa
def y4C:=0xffffbabaffffbaba
def y4D:=0x8a8a00008a8a
def y4E:=0xf000fc00f000fc
def y4F:=0xfff0ff30fff0ff30
def y4G:=0xfff0fffcfff0fffc
def y4H:=0xf0003000f00030
def y4I:=0xf0ccfc00f0ccfc
def y4J:=0xaaffaaaaaaffaaaa
def y4K:=0xffafaaaaffafaaaa
def y4L:=0xc0cccc00c0cccc
def y4M:=0x3f0033003f003300
def y4N:=0xffff8888ffff8888
def y4O:=0xeeee0000eeee
def y4P:=0xcccc8888cccc8888
def y4Q:=0xcfcf0000cfcf0000
def y4R:=0xbbbbaaaabbbbaaaa
def y4S:=0xf3f3f0f0f3f3f0f0
def y4T:=0xc0c0f0f0c0c0f0f0
def y4U:=0xaafaaafaaafaaafa
def y4V:=0xa0aaaaa0a0aaaaa
def y4W:=0xfff0ff00fff0ff00
def y4X:=0xcfcfcccccfcfcccc
def y4Y:=0xf0f00000f0f00000
def y4Z:=0xc444c444c444c444
def y50:=0xa000a000a000a000
def y51:=0x5f005f005f005f00
def y52:=0xfaaafaaafaaafaaa
def y53:=0xc000c000c000c000
def y54:=0xf300f300f300f300
def y55:=0xeeaaeeaaeeaaeeaa
def y56:=0x22aa22aa22aa22aa
def y57:=0xf0505050f0505050
def y58:=0xaa0a0a0aaa0a0a0a
def y59:=0xcc000000cc000000
def y5a:=0xf0f0f000f0f0f0
def y5b:=0xff22ff22ff22ff22
def y5c:=0xf0c0f0c0f0c0f0c
def y5d:=0x5550555055505550
def y5e:=0xfff00000fff0
def y5f:=0xaaaaaa00aaaaaa00
def y5g:=0x44cc44cc44cc44cc
def y5h:=0xc0f0c0f0c0f0c0f0
def y5i:=0xaaaaa8a0aaaaa8a0
def y5j:=0xaaaa8880aaaa8880
def y5k:=0xaaa0a000aaa0a0
def y5l:=0xccc4c4c4ccc4c4c4
def y5m:=0xfcfcfc00fcfcfc
def y5n:=0xfcfcfc00fcfcfc00
def y5o:=0xfc00fcfcfc00fcfc
def y5p:=0xfcf00000fcf00000
def y5q:=0xfffffcf0fffffcf0
def y5r:=0xfcf00000fcf0
def y5s:=0x30f0000030f0000
def y5t:=0x33ff30f033ff30f0
def y5u:=0x33ff330033ff3300
def y5v:=0xccffcc00ccffcc00
def y5w:=0xff33f030ff33f030
def y5x:=0xfc00f000fc00f000
def y5y:=0x3000f0003000f00
def y5z:=0xf0c0f000f0c0f00
def y5A:=0xcfcc0f00cfcc0f00
def y5B:=0xf000f0c0f000f0c
def y5C:=0xfff0f3f0fff0f3f0
def y5D:=0xf00cfcc0f00cfcc
def y5E:=0xffffccc0ffffccc0
def y5F:=0xccc00000ccc0
def y5G:=0xcc0ccc00cc0ccc
def y5H:=0xcc00cc0ccc00cc0c
def y5I:=0xcc0ccc00cc0ccc00
def y5J:=0x88888800888888
def y5K:=0xa0a0a000a0a0a
def y5L:=0xfcfcfcf0fcfcfcf0
def y5M:=0x303030f0303030f0
def y5N:=0xffff3300ffff3300
def y5O:=0xccff0000ccff0000
def y5P:=0xff00cc00ff00cc00
def y5Q:=0xff00cc00ff00cc
def y5R:=0xff33ff00ff33ff00
def y5S:=0xcc00ff00cc00ff00
def y5T:=0xffff0f00ffff0f00
def y5U:=0xf0ff0000f0ff0000
def y5V:=0xff00f000ff00f000
def y5W:=0xf000ff00f000ff00
def y5X:=0xcccc00cccccc00cc
def y5Y:=0xeeeeee00eeeeee
def y5Z:=0xaa888888aa888888
def y60:=0xffaaaaaaffaaaaaa
def y61:=0x4c7f00204cff00a0
def y62:=0x222a2222222a2222
def y63:=0xececececececa0a0
def y64:=0xff4cff4cff00ff00
def y65:=0x7744774477cc77cc
def y66:=0x3f0c3f0c3fcc3fcc
def y67:=0x3300ffcc33ccffcc
def y68:=0xffffffffcc000000
def y69:=0xcccc4444cc444444
def y6a:=0xa2a0a0a0aaa0a0a
def y6b:=0x5577557755005500
def y6c:=0x8888ffff8800ff00
def y6d:=0xff00ff004c004c
def y6e:=0xff00ff00ff4cff4c
def y6f:=0x4ccccc004ccccc
def y6g:=0xcccccccc004c004c
def y6h:=0xcc00cc00cc4ccc4c
def y6i:=0xffffb3b3ffffa0a0
def y6j:=0xeca0ecececa0ecec
def y6k:=0xff00ff004400cc
def y6l:=0xaa880000aa000000
def y6m:=0x5544ffcc5500ff00
def y6n:=0xffffffffaa00aa00
def y6o:=0xa2a0a2a0aaa0aaa
def y6p:=0xaa8aaa8aaa0aaa0a
def y6q:=0xffffffffff000000
def y6r:=0x8888cccc8800cccc
def y6s:=0xffc0ffc0ff00ff00
def y6t:=4287168392
def y6u:=0xffffffff00880088
def y6v:=0xffffffff88880000
def y6w:=0x8080f0f08080f0f0
def y6x:=0xffffffff77770000
def y6y:=0xffff000077770000
def y6z:=8913032
def y6A:=0xffff0000a0a00000
def y6B:=0xa0a00000ffff0000
def y6C:=0x3b3b3b3b0a0a0a0a
def y6D:=0xffffffffcc44cc44
def y6E:=0x88cccc0088cccc
def y6F:=0xcccccccc00880088
def y6G:=0xffffffff4444cccc
def y6H:=0x5544ffcc5544ffcc
def y6I:=0x5555ffff4444cccc
def y6J:=0xcccc000044440000
def y6K:=0xcc00cc00cc88cc88
def y6L:=0xcccc8888cccc
def y6M:=0x80808080a0a0a0a
def y6N:=0xff0aff0affaaffaa
def y6O:=0xffffffffaa00aaaa
def y6P:=0xffffffffcc00cccc
def y6Q:=0xaaaaaaaaaa22aa22
def y6R:=0xffff0000ff330000
def y6S:=0xc0c0c0c0ccc0ccc
def y6T:=0xffaaffaaff00ffaa
def y6U:=0x88008800880088
def y6V:=0xffaaffaaff00ff00
def y6W:=0xaaaaaaaa88888888
def y6X:=0xfff0fff0ff00ff00
def y6Y:=0xaa00aaaaaa00aaaa
def y6Z:=0xf000f000f0f0f0f0
def s0_T:=0x1e1e1e1e1e1e1e1e
def s0_R:List Nat:=[0,1,2]
def s0_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B:bOK s0_T s0_R s0_E=true:=by decide +kernel
def s0_Z:List SD:=[]
theorem s0_Z_ok:∀ s∈s0_Z,SP true s0_R s0_T s:=zN
def s0_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s0_t:Tb:=(s0_C.map (mC true s0_Z),[],[[]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp:TP true s0_R s0_T s0_t:=mTP (cG s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM:List Nat:=[2,4,8,16]
def s0_QM:List Nat:=[1,32,64,128]
def s0_C16:=t16 s0_t.cuts
def s0_K16:=t16 (s0_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s0_cfg:DC true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 4369 65535 s0_PM s0_QM s0_C16 s0_K16:=mDC s0_B s0_tp (by decide +kernel)
def s0_P:List (List Nat):=[[0,1,2,3,4]]
def s0_d_1:List (List Nat):=[[y0e,y4]]
set_option maxHeartbeats 0 in
theorem s0_l_1:LN true s0_T 1 s0_d_1:=lSF (nl:=0) (nx:=[]) (dH s0_P 0 0 []) s0_cfg (LN0 true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1:=t16 s0_d_1
theorem s0_n_1:1=s0_d_1.length:=rfl
def s0_d_2:List (List Nat):=[[y0,y0e,y4],[y2,y0e,y4],[y0e,y4],[y0f,y2,y4],[y1o,y0,y4]]
set_option maxHeartbeats 0 in
theorem s0_l_2:LN true s0_T 2 s0_d_2:=lSF (nl:=1) (nx:=s0_x_1) (dH s0_P 2 2 [0]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2:=t16 s0_d_2
theorem s0_n_2:5=s0_d_2.length:=rfl
def s0_d_3:List (List Nat):=[[y0,y2,y4]]
set_option maxHeartbeats 0 in
theorem s0_l_3:LN true s0_T 3 s0_d_3:=lSF (nl:=5) (nx:=s0_x_2) (dH s0_P 5 5 [4660]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L:Lw true s0_R s0_T 4:=lSr s0_B s0_l_3 (by decide +kernel)

def s1_T:=0x1a1a1a1a1a1a1a1a
def s1_R:List Nat:=[0,1,2]
def s1_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B:bOK s1_T s1_R s1_E=true:=by decide +kernel
def s1_Z:List SD:=[]
theorem s1_Z_ok:∀ s∈s1_Z,SP true s1_R s1_T s:=zN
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
def s1_d_1:List (List Nat):=[[y0,y2l],[y0U,y4]]
set_option maxHeartbeats 0 in
theorem s1_l_1:LN true s1_T 1 s1_d_1:=lSF (nl:=0) (nx:=[]) (dH s1_P 0 0 []) s1_cfg (LN0 true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1:=t16 s1_d_1
theorem s1_n_1:2=s1_d_1.length:=rfl
def s1_d_2:List (List Nat):=[[y0,y0e,y4],[y1o,y0,y4],[y0,yv,y4],[yW,y0,y4]]
set_option maxHeartbeats 0 in
theorem s1_l_2:LN true s1_T 2 s1_d_2:=lSF (nl:=2) (nx:=s1_x_1) (dH s1_P 2 2 [1]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2:=t16 s1_d_2
theorem s1_n_2:4=s1_d_2.length:=rfl
def s1_d_3:List (List Nat):=[[y0,y2,y4]]
set_option maxHeartbeats 0 in
theorem s1_l_3:LN true s1_T 3 s1_d_3:=lSF (nl:=4) (nx:=s1_x_2) (dH s1_P 4 4 [291]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L:Lw true s1_R s1_T 4:=lSr s1_B s1_l_3 (by decide +kernel)

def s2_T:=0x6e6e6e6e6e6e6e6e
def s2_R:List Nat:=[0,1,2]
def s2_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s2_B:bOK s2_T s2_R s2_E=true:=by decide +kernel
def s2_Z:List SD:=[]
theorem s2_Z_ok:∀ s∈s2_Z,SP true s2_R s2_T s:=zN
def s2_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s2_t:Tb:=(s2_C.map (mC true s2_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s2_tp:TP true s2_R s2_T s2_t:=mTP (cG s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM:List Nat:=[2,4,8,32,64]
def s2_QM:List Nat:=[1,16,128]
def s2_C16:=t16 s2_t.cuts
def s2_K16:=t16 (s2_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s2_cfg:DC true s2_R s2_T s2_E s2_t 0 0 7 5 3 8 4681 32767 s2_PM s2_QM s2_C16 s2_K16:=mDC s2_B s2_tp (by decide +kernel)
def s2_P:List (List Nat):=[[0,1,2,3]]
def s2_d_1:List (List Nat):=[[y0,y33],[y34,y2]]
set_option maxHeartbeats 0 in
theorem s2_l_1:LN true s2_T 1 s2_d_1:=lSF (nl:=0) (nx:=[]) (dH s2_P 0 0 []) s2_cfg (LN0 true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1:=t16 s2_d_1
theorem s2_n_1:2=s2_d_1.length:=rfl
def s2_d_2:List (List Nat):=[[y6,y0,y2],[yr,y0,y2],[y0,yv,y2],[yH,y0,y2]]
set_option maxHeartbeats 0 in
theorem s2_l_2:LN true s2_T 2 s2_d_2:=lSF (nl:=2) (nx:=s2_x_1) (dH s2_P 2 2 [1]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2:=t16 s2_d_2
theorem s2_n_2:4=s2_d_2.length:=rfl
def s2_d_3:List (List Nat):=[[y0,y2,y4]]
set_option maxHeartbeats 0 in
theorem s2_l_3:LN true s2_T 3 s2_d_3:=lSF (nl:=4) (nx:=s2_x_2) (dH s2_P 4 4 [291]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L:Lw true s2_R s2_T 4:=lSr s2_B s2_l_3 (by decide +kernel)

def s3_T:=0xacacacacacacacac
def s3_R:List Nat:=[0,1,2]
def s3_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B:bOK s3_T s3_R s3_E=true:=by decide +kernel
def s3_Z:List SD:=[]
theorem s3_Z_ok:∀ s∈s3_Z,SP true s3_R s3_T s:=zN
def s3_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s3_t:Tb:=(s3_C.map (mC true s3_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s3_tp:TP true s3_R s3_T s3_t:=mTP (cG s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM:List Nat:=[4,8,32,128]
def s3_QM:List Nat:=[1,2,16,64]
def s3_C16:=t16 s3_t.cuts
def s3_K16:=t16 (s3_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s3_cfg:DC true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16:=mDC s3_B s3_tp (by decide +kernel)
def s3_P:List (List Nat):=[]
def s3_d_2:List (List Nat):=[[y0,y2,y4]]
set_option maxHeartbeats 0 in
theorem s3_l_2:LN true s3_T 2 s3_d_2:=lSF (nl:=0) (nx:=[]) (dH s3_P 0 0 []) s3_cfg (LN0 true s3_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L:Lw true s3_R s3_T 3:=lSr s3_B s3_l_2 (by decide +kernel)

def s4_T:=0x78a078a078a078a
def s4_R:List Nat:=[0,1,2,3]
def s4_E:List (Nat×Nat×Nat):=[(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s4_B:bOK s4_T s4_R s4_E=true:=by decide +kernel
def s4_Z:List SD:=[(52428,4,[0,2,3],false),(3855,4,[0,3,1],false),(43690,3,[3,2,1],true)]
set_option maxHeartbeats 0 in
theorem s4_Z_ok:∀ s∈s4_Z,SP true s4_R s4_T s:=zC (mS (w:=2) s4_B s1_B s1_L (by decide +kernel)) (zC (mS (w:=0) s4_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=1) s4_B s3_B s3_L (by decide +kernel)) (zN)))
def s4_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(0,0,2)]),(2,[]),(1,[])]
def s4_t:Tb:=(s4_C.map (mC true s4_Z),[],[[]],[1,3,7,8,9,10],[0,2,4,5,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s4_tp:TP true s4_R s4_T s4_t:=mTP (cG s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM:List Nat:=[2,8,128,256,512,1024]
def s4_QM:List Nat:=[1,4,16,32,64,2048,4096,8192,16384,32768]
def s4_C16:=t16 s4_t.cuts
def s4_K16:=t16 (s4_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s4_cfg:DC true s4_R s4_T s4_E s4_t 4 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s4_PM s4_QM s4_C16 s4_K16:=mDC s4_B s4_tp (by decide +kernel)
def s4_P:List (List Nat):=[[0,1,2,5,3,4,6]]
def s4_d_3:List (List Nat):=[[yy,y0,y35,y1],[yg,yy,y4,y1]]
set_option maxHeartbeats 0 in
theorem s4_l_3:LN true s4_T 3 s4_d_3:=lSF (nl:=0) (nx:=[]) (dH s4_P 0 0 []) s4_cfg (LN0 true s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3:=t16 s4_d_3
theorem s4_n_3:2=s4_d_3.length:=rfl
def s4_d_4:List (List Nat):=[[yy,y0,y4,y1],[yC,y0,y2,y4,y1],[yg,y0,y2,y4,y1]]
set_option maxHeartbeats 0 in
theorem s4_l_4:LN true s4_T 4 s4_d_4:=lSF (nl:=2) (nx:=s4_x_3) (dH s4_P 8 9 [85852723]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_x_4:=t16 s4_d_4
theorem s4_n_4:3=s4_d_4.length:=rfl
def s4_d_5:List (List Nat):=[[y0,y2,y4,y1]]
set_option maxHeartbeats 0 in
theorem s4_l_5:LN true s4_T 5 s4_d_5:=lSF (nl:=3) (nx:=s4_x_4) (dH s4_P 18 20 [0x50e1124132620e51414]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L:Lw true s4_R s4_T 6:=lSr s4_B s4_l_5 (by decide +kernel)

def s5_T:=0x2e2e2e2e2e2e2e2e
def s5_R:List Nat:=[0,1,2]
def s5_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s5_B:bOK s5_T s5_R s5_E=true:=by decide +kernel
def s5_Z:List SD:=[]
theorem s5_Z_ok:∀ s∈s5_Z,SP true s5_R s5_T s:=zN
def s5_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s5_t:Tb:=(s5_C.map (mC true s5_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp:TP true s5_R s5_T s5_t:=mTP (cG s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM:List Nat:=[2,4,8,32]
def s5_QM:List Nat:=[1,16,64,128]
def s5_C16:=t16 s5_t.cuts
def s5_K16:=t16 (s5_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s5_cfg:DC true s5_R s5_T s5_E s5_t 0 0 15 4 4 16 4369 65535 s5_PM s5_QM s5_C16 s5_K16:=mDC s5_B s5_tp (by decide +kernel)
def s5_P:List (List Nat):=[]
def s5_d_2:List (List Nat):=[[y0,y2,y4]]
set_option maxHeartbeats 0 in
theorem s5_l_2:LN true s5_T 2 s5_d_2:=lSF (nl:=0) (nx:=[]) (dH s5_P 0 0 []) s5_cfg (LN0 true s5_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L:Lw true s5_R s5_T 3:=lSr s5_B s5_l_2 (by decide +kernel)

def s6_T:=0x7e7e7e7e7e7e7e7e
def s6_R:List Nat:=[0,1,2]
def s6_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B:bOK s6_T s6_R s6_E=true:=by decide +kernel
def s6_Z:List SD:=[]
theorem s6_Z_ok:∀ s∈s6_Z,SP true s6_R s6_T s:=zN
def s6_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s6_t:Tb:=(s6_C.map (mC true s6_Z),[],[[]],[1,2,3,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s6_tp:TP true s6_R s6_T s6_t:=mTP (cG s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM:List Nat:=[2,4,8,16,32,64]
def s6_QM:List Nat:=[1,128]
def s6_C16:=t16 s6_t.cuts
def s6_K16:=t16 (s6_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s6_cfg:DC true s6_R s6_T s6_E s6_t 0 0 3 6 2 4 1365 4095 s6_PM s6_QM s6_C16 s6_K16:=mDC s6_B s6_tp (by decide +kernel)
def s6_P:List (List Nat):=[[0,5,10,1,2,3,4,6,7,8,9,11,12,13,14]]
def s6_d_2:List (List Nat):=[[yy,y0e,y4],[y0,y2,y1p],[y0,y2,y2m],[y0,y2,y36],[y0,y2l,y2],[y6,y2,y0r],[y0,y2n,y4],[y0,y33,y4],[y0,y37,y4],[y4r,y0,y4],[y0,yv,yq],[y4s,y2,y4],[y34,y2,y4],[y4t,y2,y4],[y2o,y2,y4]]
set_option maxHeartbeats 0 in
theorem s6_l_2:LN true s6_T 2 s6_d_2:=lSF (nl:=0) (nx:=[]) (dH s6_P 0 0 []) s6_cfg (LN0 true s6_T 1) rfl rfl (by decide +kernel)
def s6_x_2:=t16 s6_d_2
theorem s6_n_2:15=s6_d_2.length:=rfl
def s6_d_3:List (List Nat):=[[yy,y0,y2,y4],[y0,y2,y0e,y4],[y0f,y0,y2,y4],[y1o,y0,y2,y4],[y6,y0,y2,y4],[y0,y2,y4,y0r],[yr,y0,y2,y4],[y0V,y0,y2,y4],[y0,yv,y2,y4],[y0,y2,y4,yq],[yH,y0,y2,y4],[yW,y0,y2,y4]]
set_option maxHeartbeats 0 in
theorem s6_l_3:LN true s6_T 3 s6_d_3:=lSF (nl:=15) (nx:=s6_x_2) (dH s6_P 18 22 [0x345611789a22b0b1b2b3]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
def s6_x_3:=t16 s6_d_3
theorem s6_n_3:12=s6_d_3.length:=rfl
def s6_d_4:List (List Nat):=[[y0,y2,y4]]
set_option maxHeartbeats 0 in
theorem s6_l_4:LN true s6_T 4 s6_d_4:=lSF (nl:=12) (nx:=s6_x_3) (dH s6_P 12 13 [57544366727856]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L:Lw true s6_R s6_T 5:=lSr s6_B s6_l_4 (by decide +kernel)

def s7_T:=0x7ae07ae07ae07ae
def s7_R:List Nat:=[0,1,2,3]
def s7_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B:bOK s7_T s7_R s7_E=true:=by decide +kernel
def s7_Z:List SD:=[(3855,5,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem s7_Z_ok:∀ s∈s7_Z,SP true s7_R s7_T s:=zC (mS (w:=0) s7_B s6_B s6_L (by decide +kernel)) (zN)
def s7_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s7_t:Tb:=(s7_C.map (mC true s7_Z),[],[[]],[1,2,3,5,7,8,9,10],[0,4,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp:TP true s7_R s7_T s7_t:=mTP (cG s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM:List Nat:=[2,4,8,32,128,256,512,1024]
def s7_QM:List Nat:=[1,16,64,2048,4096,8192,16384,32768]
def s7_C16:=t16 s7_t.cuts
def s7_K16:=t16 (s7_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s7_cfg:DC true s7_R s7_T s7_E s7_t 1 1 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) s7_PM s7_QM s7_C16 s7_K16:=mDC s7_B s7_tp (by decide +kernel)
def s7_P:List (List Nat):=[[0]]
def s7_d_5:List (List Nat):=[[y0,y2,y4,y1]]
set_option maxHeartbeats 0 in
theorem s7_l_5:LN true s7_T 5 s7_d_5:=lSF (nl:=0) (nx:=[]) (dH s7_P 2 5 [61312]) s7_cfg (LN0 true s7_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L:Lw true s7_R s7_T 6:=lSr s7_B s7_l_5 (by decide +kernel)

def s8_T:=0x2efe2efe2efe2efe
def s8_R:List Nat:=[0,1,2,3]
def s8_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s8_B:bOK s8_T s8_R s8_E=true:=by decide +kernel
def s8_Z:List SD:=[(43605,5,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem s8_Z_ok:∀ s∈s8_Z,SP true s8_R s8_T s:=zC (mEq (src:=0) (dst:=3) s8_B s6_B s6_L (by decide +kernel)) (zN)
def s8_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s8_t:Tb:=(s8_C.map (mC true s8_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,13],[0,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp:TP true s8_R s8_T s8_t:=mTP (cG s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM:List Nat:=[2,4,8,16,32,64,128,512,1024,2048,8192]
def s8_QM:List Nat:=[1,256,4096,16384,32768]
def s8_C16:=t16 s8_t.cuts
def s8_K16:=t16 (s8_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s8_cfg:DC true s8_R s8_T s8_E s8_t 1 1 31 11 5 32 0x4210842108421 0x7fffffffffffff s8_PM s8_QM s8_C16 s8_K16:=mDC s8_B s8_tp (by decide +kernel)
def s8_P:List (List Nat):=[[0]]
def s8_d_4:List (List Nat):=[[y0,y2,y4,y1]]
set_option maxHeartbeats 0 in
theorem s8_l_4:LN true s8_T 4 s8_d_4:=lSF (nl:=0) (nx:=[]) (dH s8_P 2 3 [225]) s8_cfg (LN0 true s8_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L:Lw true s8_R s8_T 5:=lSr s8_B s8_l_4 (by decide +kernel)

def s9_T:=0x606060606060606
def s9_R:List Nat:=[0,1,2]
def s9_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s9_B:bOK s9_T s9_R s9_E=true:=by decide +kernel
def s9_Z:List SD:=[]
theorem s9_Z_ok:∀ s∈s9_Z,SP true s9_R s9_T s:=zN
def s9_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s9_t:Tb:=(s9_C.map (mC true s9_Z),[],[[]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s9_tp:TP true s9_R s9_T s9_t:=mTP (cG s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM:List Nat:=[2,4]
def s9_QM:List Nat:=[1,8,16,32,64,128]
def s9_C16:=t16 s9_t.cuts
def s9_K16:=t16 (s9_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s9_cfg:DC true s9_R s9_T s9_E s9_t 0 0 63 2 6 64 65 4095 s9_PM s9_QM s9_C16 s9_K16:=mDC s9_B s9_tp (by decide +kernel)
def s9_P:List (List Nat):=[[0,1,2,3]]
def s9_d_1:List (List Nat):=[[y0r,yq],[yr,yH]]
set_option maxHeartbeats 0 in
theorem s9_l_1:LN true s9_T 1 s9_d_1:=lSF (nl:=0) (nx:=[]) (dH s9_P 0 0 []) s9_cfg (LN0 true s9_T 0) rfl rfl (by decide +kernel)
def s9_x_1:=t16 s9_d_1
theorem s9_n_1:2=s9_d_1.length:=rfl
def s9_d_2:List (List Nat):=[[y2,y4,y0r],[yr,y2,y4],[y0,y4,yq],[yH,y0,y4]]
set_option maxHeartbeats 0 in
theorem s9_l_2:LN true s9_T 2 s9_d_2:=lSF (nl:=2) (nx:=s9_x_1) (dH s9_P 4 4 [257]) s9_cfg s9_l_1 s9_n_1 rfl (by decide +kernel)
def s9_x_2:=t16 s9_d_2
theorem s9_n_2:4=s9_d_2.length:=rfl
def s9_d_3:List (List Nat):=[[y0,y2,y4]]
set_option maxHeartbeats 0 in
theorem s9_l_3:LN true s9_T 3 s9_d_3:=lSF (nl:=4) (nx:=s9_x_2) (dH s9_P 4 4 [291]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L:Lw true s9_R s9_T 4:=lSr s9_B s9_l_3 (by decide +kernel)

def s10_T:=0x3e003e003e003e
def s10_R:List Nat:=[0,1,2,3]
def s10_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s10_B:bOK s10_T s10_R s10_E=true:=by decide +kernel
def s10_Z:List SD:=[(21845,4,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s10_Z_ok:∀ s∈s10_Z,SP true s10_R s10_T s:=zC (mS (w:=0) s10_B s9_B s9_L (by decide +kernel)) (zN)
def s10_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s10_t:Tb:=(s10_C.map (mC true s10_Z),[],[[]],[1,2,3,4,5],[0,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp:TP true s10_R s10_T s10_t:=mTP (cG s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM:List Nat:=[2,4,8,16,32]
def s10_QM:List Nat:=[1,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s10_C16:=t16 s10_t.cuts
def s10_K16:=t16 (s10_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s10_cfg:DC true s10_R s10_T s10_E s10_t 1 1 2047 5 11 2048 17600780175361 0x7fffffffffffff s10_PM s10_QM s10_C16 s10_K16:=mDC s10_B s10_tp (by decide +kernel)
def s10_P:List (List Nat):=[[0]]
def s10_d_4:List (List Nat):=[[y0,y2,y4,y1]]
set_option maxHeartbeats 0 in
theorem s10_l_4:LN true s10_T 4 s10_d_4:=lSF (nl:=0) (nx:=[]) (dH s10_P 2 3 [231]) s10_cfg (LN0 true s10_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L:Lw true s10_R s10_T 5:=lSr s10_B s10_l_4 (by decide +kernel)

def s11_T:=0x1818181818181818
def s11_R:List Nat:=[0,1,2]
def s11_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s11_B:bOK s11_T s11_R s11_E=true:=by decide +kernel
def s11_Z:List SD:=[]
theorem s11_Z_ok:∀ s∈s11_Z,SP true s11_R s11_T s:=zN
def s11_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s11_t:Tb:=(s11_C.map (mC true s11_Z),[],[[]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s11_tp:TP true s11_R s11_T s11_t:=mTP (cG s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM:List Nat:=[8,16]
def s11_QM:List Nat:=[1,2,4,32,64,128]
def s11_C16:=t16 s11_t.cuts
def s11_K16:=t16 (s11_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s11_cfg:DC true s11_R s11_T s11_E s11_t 0 0 63 2 6 64 65 4095 s11_PM s11_QM s11_C16 s11_K16:=mDC s11_B s11_tp (by decide +kernel)
def s11_P:List (List Nat):=[[0,9,1,2,3,4,5,6,7,8,10,11,14,12,13]]
def s11_d_2:List (List Nat):=[[yy,y0e,y4],[y0,y2,y1p],[y0,y2,y2m],[y0,y2,y36],[y0,y2l,y2],[y0,y1d,y4],[yd,y0,y4],[y0,y4u,y4],[y2p,y0,y4],[yr,y0V,y2],[y2,y0U,y4],[y0j,y2,y4],[y0m,y2,y4],[y2q,y2,y4],[yH,yW,y0]]
set_option maxHeartbeats 0 in
theorem s11_l_2:LN true s11_T 2 s11_d_2:=lSF (nl:=0) (nx:=[]) (dH s11_P 0 0 []) s11_cfg (LN0 true s11_T 1) rfl rfl (by decide +kernel)
def s11_x_2:=t16 s11_d_2
theorem s11_n_2:15=s11_d_2.length:=rfl
def s11_d_3:List (List Nat):=[[yy,y0,y2,y4],[y0,y2,y0e,y4],[y0f,y0,y2,y4],[y1o,y0,y2,y4],[y6,y0,y2,y4],[y0,y2,y4,y0r],[yr,y0,y2,y4],[y0V,y0,y2,y4],[y0,yv,y2,y4],[y0,y2,y4,yq],[yH,y0,y2,y4],[yW,y0,y2,y4]]
set_option maxHeartbeats 0 in
theorem s11_l_3:LN true s11_T 3 s11_d_3:=lSF (nl:=15) (nx:=s11_x_2) (dH s11_P 18 23 [0x2345678911ab0b2b3b1b1]) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
def s11_x_3:=t16 s11_d_3
theorem s11_n_3:12=s11_d_3.length:=rfl
def s11_d_4:List (List Nat):=[[y0,y2,y4]]
set_option maxHeartbeats 0 in
theorem s11_l_4:LN true s11_T 4 s11_d_4:=lSF (nl:=12) (nx:=s11_x_3) (dH s11_P 12 13 [38780996754096]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L:Lw true s11_R s11_T 5:=lSr s11_B s11_l_4 (by decide +kernel)

def s12_T:=0x38a038a038a038a
def s12_R:List Nat:=[0,1,2,3]
def s12_E:List (Nat×Nat×Nat):=[(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B:bOK s12_T s12_R s12_E=true:=by decide +kernel
def s12_Z:List SD:=[(43690,3,[3,2,1],true),(42405,5,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem s12_Z_ok:∀ s∈s12_Z,SP true s12_R s12_T s:=zC (mS (w:=1) s12_B s3_B s3_L (by decide +kernel)) (zC (mEq (src:=0) (dst:=2) s12_B s11_B s11_L (by decide +kernel)) (zN))
def s12_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s12_t:Tb:=(s12_C.map (mC true s12_Z),[],[[]],[1,3,7,8,9],[0,2,4,5,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp:TP true s12_R s12_T s12_t:=mTP (cG s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM:List Nat:=[2,8,128,256,512]
def s12_QM:List Nat:=[1,4,16,32,64,1024,2048,4096,8192,16384,32768]
def s12_C16:=t16 s12_t.cuts
def s12_K16:=t16 (s12_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s12_cfg:DC true s12_R s12_T s12_E s12_t 2 2 2047 5 11 2048 17600780175361 0x7fffffffffffff s12_PM s12_QM s12_C16 s12_K16:=mDC s12_B s12_tp (by decide +kernel)
def s12_P:List (List Nat):=[[1,0]]
def s12_d_4:List (List Nat):=[[y0,y2,y4,y1]]
set_option maxHeartbeats 0 in
theorem s12_l_4:LN true s12_T 4 s12_d_4:=lSF (nl:=0) (nx:=[]) (dH s12_P 3 4 [4320]) s12_cfg (LN0 true s12_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L:Lw true s12_R s12_T 5:=lSr s12_B s12_l_4 (by decide +kernel)

def s13_T:=0x9898989898989898
def s13_R:List Nat:=[0,1,2]
def s13_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s13_B:bOK s13_T s13_R s13_E=true:=by decide +kernel
def s13_Z:List SD:=[]
theorem s13_Z_ok:∀ s∈s13_Z,SP true s13_R s13_T s:=zN
def s13_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s13_t:Tb:=(s13_C.map (mC true s13_Z),[],[[]],[3,4,7],[0,1,2,5,6])
set_option maxHeartbeats 0 in
theorem s13_tp:TP true s13_R s13_T s13_t:=mTP (cG s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM:List Nat:=[8,16,128]
def s13_QM:List Nat:=[1,2,4,32,64]
def s13_C16:=t16 s13_t.cuts
def s13_K16:=t16 (s13_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s13_cfg:DC true s13_R s13_T s13_E s13_t 0 0 31 3 5 32 1057 32767 s13_PM s13_QM s13_C16 s13_K16:=mDC s13_B s13_tp (by decide +kernel)
def s13_P:List (List Nat):=[[0,1,2,3]]
def s13_d_1:List (List Nat):=[[y2p,y0],[y2q,y2]]
set_option maxHeartbeats 0 in
theorem s13_l_1:LN true s13_T 1 s13_d_1:=lSF (nl:=0) (nx:=[]) (dH s13_P 0 0 []) s13_cfg (LN0 true s13_T 0) rfl rfl (by decide +kernel)
def s13_x_1:=t16 s13_d_1
theorem s13_n_1:2=s13_d_1.length:=rfl
def s13_d_2:List (List Nat):=[[y0,y2,y0r],[y0V,y0,y2],[y0,y2,yq],[yW,y0,y2]]
set_option maxHeartbeats 0 in
theorem s13_l_2:LN true s13_T 2 s13_d_2:=lSF (nl:=2) (nx:=s13_x_1) (dH s13_P 2 2 [1]) s13_cfg s13_l_1 s13_n_1 rfl (by decide +kernel)
def s13_x_2:=t16 s13_d_2
theorem s13_n_2:4=s13_d_2.length:=rfl
def s13_d_3:List (List Nat):=[[y0,y2,y4]]
set_option maxHeartbeats 0 in
theorem s13_l_3:LN true s13_T 3 s13_d_3:=lSF (nl:=4) (nx:=s13_x_2) (dH s13_P 4 4 [291]) s13_cfg s13_l_2 s13_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L:Lw true s13_R s13_T 4:=lSr s13_B s13_l_3 (by decide +kernel)

def s14_T:=0xbcbcbcbcbcbcbcbc
def s14_R:List Nat:=[0,1,2]
def s14_E:List (Nat×Nat×Nat):=[(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s14_B:bOK s14_T s14_R s14_E=true:=by decide +kernel
def s14_Z:List SD:=[]
theorem s14_Z_ok:∀ s∈s14_Z,SP true s14_R s14_T s:=zN
def s14_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s14_t:Tb:=(s14_C.map (mC true s14_Z),[],[[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s14_tp:TP true s14_R s14_T s14_t:=mTP (cG s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM:List Nat:=[4,8,16,32,128]
def s14_QM:List Nat:=[1,2,64]
def s14_C16:=t16 s14_t.cuts
def s14_K16:=t16 (s14_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s14_cfg:DC true s14_R s14_T s14_E s14_t 0 0 7 5 3 8 4681 32767 s14_PM s14_QM s14_C16 s14_K16:=mDC s14_B s14_tp (by decide +kernel)
def s14_P:List (List Nat):=[[0,1,2,3]]
def s14_d_1:List (List Nat):=[[y4v,y2],[yd,y4]]
set_option maxHeartbeats 0 in
theorem s14_l_1:LN true s14_T 1 s14_d_1:=lSF (nl:=0) (nx:=[]) (dH s14_P 0 0 []) s14_cfg (LN0 true s14_T 0) rfl rfl (by decide +kernel)
def s14_x_1:=t16 s14_d_1
theorem s14_n_1:2=s14_d_1.length:=rfl
def s14_d_2:List (List Nat):=[[yy,y2,y4],[y1o,y2,y4],[y6,y2,y4],[y0V,y2,y4]]
set_option maxHeartbeats 0 in
theorem s14_l_2:LN true s14_T 2 s14_d_2:=lSF (nl:=2) (nx:=s14_x_1) (dH s14_P 2 2 [1]) s14_cfg s14_l_1 s14_n_1 rfl (by decide +kernel)
def s14_x_2:=t16 s14_d_2
theorem s14_n_2:4=s14_d_2.length:=rfl
def s14_d_3:List (List Nat):=[[y0,y2,y4]]
set_option maxHeartbeats 0 in
theorem s14_l_3:LN true s14_T 3 s14_d_3:=lSF (nl:=4) (nx:=s14_x_2) (dH s14_P 4 4 [291]) s14_cfg s14_l_2 s14_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L:Lw true s14_R s14_T 4:=lSr s14_B s14_l_3 (by decide +kernel)

def s15_T:=0x2c2c2c2c2c2c2c2c
def s15_R:List Nat:=[0,1,2]
def s15_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s15_B:bOK s15_T s15_R s15_E=true:=by decide +kernel
def s15_Z:List SD:=[]
theorem s15_Z_ok:∀ s∈s15_Z,SP true s15_R s15_T s:=zN
def s15_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s15_t:Tb:=(s15_C.map (mC true s15_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s15_tp:TP true s15_R s15_T s15_t:=mTP (cG s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM:List Nat:=[4,8,32]
def s15_QM:List Nat:=[1,2,16,64,128]
def s15_C16:=t16 s15_t.cuts
def s15_K16:=t16 (s15_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s15_cfg:DC true s15_R s15_T s15_E s15_t 0 0 31 3 5 32 1057 32767 s15_PM s15_QM s15_C16 s15_K16:=mDC s15_B s15_tp (by decide +kernel)
def s15_P:List (List Nat):=[[0,1,2,3]]
def s15_d_1:List (List Nat):=[[y2,y4w],[y37,y4]]
set_option maxHeartbeats 0 in
theorem s15_l_1:LN true s15_T 1 s15_d_1:=lSF (nl:=0) (nx:=[]) (dH s15_P 0 0 []) s15_cfg (LN0 true s15_T 0) rfl rfl (by decide +kernel)
def s15_x_1:=t16 s15_d_1
theorem s15_n_1:2=s15_d_1.length:=rfl
def s15_d_2:List (List Nat):=[[y2,y0e,y4],[y0f,y2,y4],[y6,y2,y4],[y0V,y2,y4]]
set_option maxHeartbeats 0 in
theorem s15_l_2:LN true s15_T 2 s15_d_2:=lSF (nl:=2) (nx:=s15_x_1) (dH s15_P 2 2 [1]) s15_cfg s15_l_1 s15_n_1 rfl (by decide +kernel)
def s15_x_2:=t16 s15_d_2
theorem s15_n_2:4=s15_d_2.length:=rfl
def s15_d_3:List (List Nat):=[[y0,y2,y4]]
set_option maxHeartbeats 0 in
theorem s15_l_3:LN true s15_T 3 s15_d_3:=lSF (nl:=4) (nx:=s15_x_2) (dH s15_P 4 4 [291]) s15_cfg s15_l_2 s15_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L:Lw true s15_R s15_T 4:=lSr s15_B s15_l_3 (by decide +kernel)

def s16_T:=0x3e3e3e3e3e3e3e3e
def s16_R:List Nat:=[0,1,2]
def s16_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s16_B:bOK s16_T s16_R s16_E=true:=by decide +kernel
def s16_Z:List SD:=[]
theorem s16_Z_ok:∀ s∈s16_Z,SP true s16_R s16_T s:=zN
def s16_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s16_t:Tb:=(s16_C.map (mC true s16_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s16_tp:TP true s16_R s16_T s16_t:=mTP (cG s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM:List Nat:=[2,4,8,16,32]
def s16_QM:List Nat:=[1,64,128]
def s16_C16:=t16 s16_t.cuts
def s16_K16:=t16 (s16_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s16_cfg:DC true s16_R s16_T s16_E s16_t 0 0 7 5 3 8 4681 32767 s16_PM s16_QM s16_C16 s16_K16:=mDC s16_B s16_tp (by decide +kernel)
def s16_P:List (List Nat):=[[0,1,2,3]]
def s16_d_1:List (List Nat):=[[y2,y1p],[y2n,y4]]
set_option maxHeartbeats 0 in
theorem s16_l_1:LN true s16_T 1 s16_d_1:=lSF (nl:=0) (nx:=[]) (dH s16_P 0 0 []) s16_cfg (LN0 true s16_T 0) rfl rfl (by decide +kernel)
def s16_x_1:=t16 s16_d_1
theorem s16_n_1:2=s16_d_1.length:=rfl
def s16_d_2:List (List Nat):=[[y2,y0e,y4],[y0f,y2,y4],[y2,y4,y0r],[yr,y2,y4]]
set_option maxHeartbeats 0 in
theorem s16_l_2:LN true s16_T 2 s16_d_2:=lSF (nl:=2) (nx:=s16_x_1) (dH s16_P 2 2 [1]) s16_cfg s16_l_1 s16_n_1 rfl (by decide +kernel)
def s16_x_2:=t16 s16_d_2
theorem s16_n_2:4=s16_d_2.length:=rfl
def s16_d_3:List (List Nat):=[[y0,y2,y4]]
set_option maxHeartbeats 0 in
theorem s16_l_3:LN true s16_T 3 s16_d_3:=lSF (nl:=4) (nx:=s16_x_2) (dH s16_P 4 4 [291]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L:Lw true s16_R s16_T 4:=lSr s16_B s16_l_3 (by decide +kernel)

def s17_T:=0x7a407a407a407a4
def s17_R:List Nat:=[0,1,2,3]
def s17_E:List (Nat×Nat×Nat):=[(0,2,3),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s17_B:bOK s17_T s17_R s17_E=true:=by decide +kernel
def s17_Z:List SD:=[(255,4,[0,2,1],false),(52428,4,[3,0,2],true),(13107,4,[0,3,2],false),(43690,4,[2,1,3],false),(3855,3,[3,1,0],false),(42405,4,[1,0,3],false),(43605,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem s17_Z_ok:∀ s∈s17_Z,SP true s17_R s17_T s:=zC (mS (w:=0) s17_B s13_B s13_L (by decide +kernel)) (zC (mS (w:=2) s17_B s14_B s14_L (by decide +kernel)) (zC (mS (w:=0) s17_B s15_B s15_L (by decide +kernel)) (zC (mS (w:=1) s17_B s1_B s1_L (by decide +kernel)) (zC (mS (w:=0) s17_B s5_B s5_L (by decide +kernel)) (zC (mEq (src:=0) (dst:=2) s17_B s16_B s16_L (by decide +kernel)) (zC (mEq (src:=0) (dst:=3) s17_B s9_B s9_L (by decide +kernel)) (zN)))))))
def s17_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(2,[(0,0,2)]),(5,[]),(6,[]),(2,[(2,0,1)]),(1,[(2,1,0)]),(3,[(1,1,0)]),(0,[(1,2,1)]),(3,[(2,1,0)]),(0,[(2,2,1)]),(1,[(2,2,0)])]
def s17_t:Tb:=(s17_C.map (mC true s17_Z),[],[[]],[2,5,7,8,9,10],[0,1,3,4,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp:TP true s17_R s17_T s17_t:=mTP (cG s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM:List Nat:=[4,32,128,256,512,1024]
def s17_QM:List Nat:=[1,2,8,16,64,2048,4096,8192,16384,32768]
def s17_C16:=t16 s17_t.cuts
def s17_K16:=t16 (s17_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s17_cfg:DC true s17_R s17_T s17_E s17_t 15 15 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s17_PM s17_QM s17_C16 s17_K16:=mDC s17_B s17_tp (by decide +kernel)
def s17_P:List (List Nat):=[[1,0,2,4,3,15,16,6,17,18,19,21,10,12,7,20],[22,23,11,24,13,25,5,8,9,26,27,14]]
def s17_d_3:List (List Nat):=[[y0,y4,y4x,y1],[y4y,y0,y4,y1]]
set_option maxHeartbeats 0 in
theorem s17_l_3:LN true s17_T 3 s17_d_3:=lSF (nl:=0) (nx:=[]) (dH s17_P 0 0 []) s17_cfg (LN0 true s17_T 2) rfl rfl (by decide +kernel)
def s17_x_3:=t16 s17_d_3
theorem s17_n_3:2=s17_d_3.length:=rfl
def s17_d_4:List (List Nat):=[[y0,y2,y4,y1,yn],[y0,y2,y4,y1,y38],[yg,yr,y2,y4,y1],[yr,y0,y4,yq,y1],[yr,yH,y0,y4,y1],[y0,y2,y4,y2r,y1],[yg,y0,y4,yq,y1],[yg,yH,y0,y4,y1],[yg,y0,y2,y4,yt],[y0,y4,yq,y1,yt],[yH,y0,y4,y1,yt],[y1q,y0,y2,y4,y1],[y39,y0,y2,y4,y1]]
set_option maxHeartbeats 0 in
theorem s17_l_4:LN true s17_T 4 s17_d_4:=lSF (nl:=2) (nx:=s17_x_3) (dH s17_P 8 8 [270554660]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_x_4:=t16 s17_d_4
theorem s17_n_4:13=s17_d_4.length:=rfl
def s17_d_5:List (List Nat):=[[y6,y0,y2,y4,y1],[yr,y0,y2,y4,y1],[yg,y0,y2,y4,y1],[y0,y4,yq,y1],[yH,y0,y4,y1],[y0,y2,y4,y1,yt],[yF,y0,y2,y4,y1]]
set_option maxHeartbeats 0 in
theorem s17_l_5:LN true s17_T 5 s17_d_5:=lSF (nl:=13) (nx:=s17_x_4) (dH s17_P 146 59 [0x34230e0322441531bb4e0343e04200244167134e189a112b30e0b3223b47341bc4481411b0b5bd1b613b1930e3b7b1b0b10203b83b70e12e10e02e33b2a3b9b2,0xb5b23ba3b91b6be474b8ba20201131e13344bf230e0322113133c011311]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_x_5:=t16 s17_d_5
theorem s17_n_5:7=s17_d_5.length:=rfl
def s17_d_6:List (List Nat):=[[y0,y2,y4,y1]]
set_option maxHeartbeats 0 in
theorem s17_l_6:LN true s17_T 6 s17_d_6:=lSF (nl:=7) (nx:=s17_x_5) (dH s17_P 26 28 [0x2002546414812092a010211b4b01]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L:Lw true s17_R s17_T 7:=lSr s17_B s17_l_6 (by decide +kernel)

def s18_T:=0x3f88ba003f88ba
def s18_R:List Nat:=[0,1,2,3,4]
def s18_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,0,4),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s18_B:bOK s18_T s18_R s18_E=true:=by decide +kernel
def s18_Z:List SD:=[(2779096485,6,[0,1,3,4],false),(202116108,3,[0,4,3],false),(5570645,3,[4,2,1],false),(2694881440,3,[4,3,1],true),(61680,3,[3,1,0],true),(2576980377,6,[0,2,3,4],false),(16711935,5,[0,4,2,1],false),(3435934515,5,[0,1,2,3],false),(4042264335,5,[0,1,3,2],false),(13369548,3,[0,4,2],false),(3284386755,5,[0,1,3,4],false),(2857740885,7,[1,2,0,4],false)]
set_option maxHeartbeats 0 in
theorem s18_Z_ok:∀ s∈s18_Z,SP true s18_R s18_T s:=zC (mEq (src:=0) (dst:=2) s18_B s4_B s4_L (by decide +kernel)) (zC (mS (w:=2) s18_B s5_B s5_L (by decide +kernel)) (zC (mS (w:=0) s18_B s5_B s5_L (by decide +kernel)) (zC (mS (w:=5) s18_B s3_B s3_L (by decide +kernel)) (zC (mS (w:=4) s18_B s5_B s5_L (by decide +kernel)) (zC (mEq (src:=0) (dst:=1) s18_B s7_B s7_L (by decide +kernel)) (zC (mS (w:=0) s18_B s8_B s8_L (by decide +kernel)) (zC (mEq (src:=1) (dst:=4) s18_B s10_B s10_L (by decide +kernel)) (zC (mEq (src:=2) (dst:=4) s18_B s12_B s12_L (by decide +kernel)) (zC (mS (w:=2) s18_B s5_B s5_L (by decide +kernel)) (zC (mEq (src:=1) (dst:=2) s18_B s12_B s12_L (by decide +kernel)) (zC (mEq (src:=0) (dst:=3) s18_B s17_B s17_L (by decide +kernel)) (zN))))))))))))
def s18_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,0,1),(1,4,2)]),(1,[]),(2,[]),(3,[]),(0,[(0,0,1)]),(4,[]),(5,[(2,1,2)]),(6,[(1,0,1)]),(7,[(1,0,1)]),(5,[(1,0,3)]),(0,[(2,0,3)]),(8,[(2,0,3)]),(6,[(0,3,2)]),(9,[]),(10,[]),(7,[]),(5,[]),(11,[(2,1,2)]),(11,[(2,2,3)]),(11,[(1,2,3)]),(11,[(3,2,3)]),(0,[]),(5,[(2,0,3)]),(6,[]),(11,[])]
def s18_t:Tb:=(s18_C.map (mC true s18_Z),[],[[]],[1,3,4,5,7,11,15,16,17,18,19,20,21],[0,2,6,8,9,10,12,13,14,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s18_tp:TP true s18_R s18_T s18_t:=mTP (cG s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM:List Nat:=[2,8,16,32,128,2048,32768,65536,131072,262144,524288,1048576,2097152]
def s18_QM:List Nat:=[1,4,64,256,512,1024,4096,8192,16384,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s18_C16:=t16 s18_t.cuts
def s18_K16:=t16 (s18_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s18_cfg:DC true s18_R s18_T s18_E s18_t 25 25 524287 13 19 524288 (oL [0x200004000080001,0x40000800010000,0x8000100002000,281475513582592]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,127]) s18_PM s18_QM s18_C16 s18_K16:=mDC s18_B s18_tp (by decide +kernel)
def s18_P:List (List Nat):=[[1,2,3,5,13,23,7,15,25,27,8,16,28,30,31,34],[36,19,26,32,37,69,29,33,38,40,44,45,11,53,12,21],[0,35,41,42,43,47,48,51,52,62,63,73,77,17,6,39],[46,49,56,57,58,64,65,66,68,70,71,72,74,78,82,83],[88,91,114,4,9,10,50,54,55,59,60,61,67,75,76,14],[79,81,87,89,90,92,93,96,97,80,84,85,86,94,95,18],[102,103,104,105,106,107,119,120,20,22,98,99,100,101,108,109],[110,111,112,113,115,116,117,118,121,122,123,124,125,126,127,128],[129,130,131,132,133,134,24]]
def s18_d_2:List (List Nat):=[[yf,y1r,yA]]
set_option maxHeartbeats 0 in
theorem s18_l_2:LN true s18_T 2 s18_d_2:=lSF (nl:=0) (nx:=[]) (dH s18_P 0 0 []) s18_cfg (LN0 true s18_T 1) rfl rfl (by decide +kernel)
def s18_x_2:=t16 s18_d_2
theorem s18_n_2:1=s18_d_2.length:=rfl
def s18_d_3:List (List Nat):=[[yz,y4,yY,yA],[yz,y3a,y4,y1],[yz,yf,yt,yA],[yz,y3b,y1,yA],[y2,y1,y1r,yA],[yB,y2,yY,yQ],[yB,y3c,y2,y1],[y0a,y3d,y2,y1],[yz,y0,yY,yQ],[y0,yf,y1r,y3]]
set_option maxHeartbeats 0 in
theorem s18_l_3:LN true s18_T 3 s18_d_3:=lSF (nl:=1) (nx:=s18_x_2) (dH s18_P 2 3 [2272]) s18_cfg s18_l_2 s18_n_2 rfl (by decide +kernel)
def s18_x_3:=t16 s18_d_3
theorem s18_n_3:10=s18_d_3.length:=rfl
def s18_d_4_0:List (List Nat):=[[yy,y0,y4,yY,y3],[y0,y2,y0r,yY,y3],[y2,y1e,y1,y3,yA],[y1s,y2,y4,y1,yA],[yF,y2s,y0,y2,y3],[y2,y4,yY,y3,yA],[yz,yv,y4,y1,yA],[y2,y4,y1,y1f,yA],[y2,y3a,y4,y1,y3],[yz,yW,y4,y1,yA],[yz,y4,y1,yf,yA],[y2,yf,yt,y3,yA],[y3e,y2,y4,y1,yA],[yz,ym,y4,y1,yA],[y4z,y2,y4,y1,yA],[yF,yb,y2,y1,yA],[y2,y2t,y1,y3,yA],[y2,y4,y0s,y3,yA],[yz,y3f,y4,y1,yA],[yz,y2,y1,yt,yA],[yz,yF,y2,y1,yA],[y3b,y2,y1,y3,yA],[yF,y2s,y2,y3,yA],[y1s,y2,y3g,y1,y3],[yB,y2,y1e,y1,yQ],[yB,y2,y1e,y1,y4A],[yB,y2,y4,yY,y3],[yB,y2,y4,y1,y3h],[yB,yv,y2,y1,yQ],[y3d,y2,y4,y1,y3],[yB,y2,y4,y1,y1f],[yB,y0a,yW,y2,y1],[yB,y2,yf,yt,y3],[yB,yw,y2,y4,yf],[yB,y2,y2t,y1,y3],[yB,y2,y4,y0s,y3],[yB,y2,y4,y1,y1G],[yB,yF,y2,y1,yQ],[yB,yF,y0a,y2,y1],[yB,yF,y2,y1,y1G],[yB,yF,y2,y1,y3i],[yB,y1H,y2,y4,y1],[yB,y4B,y2,y4,y1],[yB,y2,y4,y1,y2u],[y0,y2,yY,yt,y3],[y0,y03,y4,yY,y3],[yz,y0,y4,yY,y3],[y0,y2,yY,y3,yQ],[yz,y0,yv,y1,yQ],[y3c,y0,y2,y1,y3],[y2,y4,y1,y1f,y4C],[y4D,y2,y4,y1,y1f],[yz,y0,yf,yt,y3],[yz,yw,y0,y4,yf],[y0,y03,yf,yt,y3],[y4E,y0,y2,y1,y3],[y0,y2,y1,y4F,y3],[y0,y2,y0s,yt,y3],[yF,y0,y2,y0s,y3],[y0,y2,y0s,y4G,y3],[y4H,y0,y2,y0s,y3],[y0,y2,y1,y1r,y3],[y4I,y0,y2,y1,y3],[yz,y2v,y2,y4,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_4_0:LN true s18_T 4 s18_d_4_0:=lSF (nl:=10) (nx:=s18_x_3) (dH s18_P 36 60 [0xc5c50188b7b799b1bb9b11c5b2b2b3b8b8b3c52e008bcb2bcbcb3b49bbb4]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_d_4_1:List (List Nat):=[[yz,y4J,y2,y4,y1],[y0,y03,yY,yt,y3],[yF,y2v,y2,y1,y3],[yF,y0,y0W,y1,y3],[yF,y2,y1,y4K,y3],[y4L,yF,y0,y1,y3],[y0,y2,y4,y3j,y3],[y0,y0W,y4,y3j,y3],[y4M,y0,y0W,y4,y3]]
set_option maxHeartbeats 0 in
theorem s18_l_4_1:LN true s18_T 4 s18_d_4_1:=lSF (nl:=10) (nx:=s18_x_3) (dH s18_P 1 1 [0]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_d_4:List (List Nat):=(s18_d_4_0 ++ s18_d_4_1)
theorem s18_l_4:LN true s18_T 4 s18_d_4:=(LNa s18_l_4_0 s18_l_4_1)
def s18_x_4:=t16 s18_d_4
set_option maxHeartbeats 0 in
theorem s18_n_4:73=s18_d_4.length:=by decide +kernel
def s18_d_5_0:List (List Nat):=[[y0,y2,y4,y1,y3,y4N],[yy,y2,y4,y0r,y1,y3],[yy,y2,y4,y1,y3,yA],[yy,y0,yv,y4,y1,y3],[yW,yy,y0,y4,y1,y3],[yB,y2,y0e,y4,y1,y3],[y4O,y0,y2,y4,y1,y3],[y0,yv,y2,y0r,y1,y3],[y2p,y0,y4,y1,y3],[yF,y0,y2,y0r,y1,y3],[y0b,y0,y2,y4,y1,y3],[yB,y2,y4,y1,y3,yA],[yB,y2,y4,y1,yA],[y0,yb,y2,y4,y1,yA],[yz,y0,y2,y4,y1,yA],[yF,y0,y2,y1,y3,yA],[yv,y2,y4,y1,y3,yA],[yW,y2,y4,y1,y3,yA],[y2,y4,y1,yf,y3,yA],[ym,y2,y4,y1,y3,yA],[yb,y2,y4,y1,yA],[y2,y4,y1,y3,yA,y0X],[yz,y2,y4,y1,y3,yA],[yz,y2,y4,y1,yA],[y4P,y2,y4,y1,y3,yA],[y3f,y2,y4,y1,y3,yA],[y2,y1,yt,y3,yA],[yF,y2,y4,y1,y3,yA],[yF,y2,y1,y3,yA],[y2s,y2,y4,y1,y3,yA],[y0,y1s,y2,y4,y1,y3],[y0,y2,y1e,y1,y3],[yB,y2,y3k,y4,y1,y3],[yB,y1s,y2,y4,y1,y3],[yB,y2,y3g,y1,y3],[yB,y2,y1e,y4,y1,y3],[yB,y2,y1e,y1,y3],[yB,yv,y2,y4,y1,y3],[yB,yW,y2,y4,y1,y3],[yB,y2,y4,y1,yf,y3],[yB,ym,y2,y4,y1,y3],[yB,y2,y4,y1,y3,y0X],[yB,yz,y2,y4,y1,y3],[yB,y2,y1,yt,y3],[yB,yF,y2,y4,y1,y3],[yB,yF,y2,y1,y3],[yB,y2,y4,y1,yQ],[yB,y0a,y2,y4,y1],[yB,y2,y4,y1,y3,y05],[yB,y2,y4,y1,y05],[yB,yw,y2,y4,y1],[yz,y2w,y0,y2,y4,y1],[yF,y2w,y0,y2,y1,y3],[y0,y2,y4,y1,yY,y3],[y0,y2,y4,yY,y3],[y0,y2,y4,y1,y3,y3h],[yz,y0,yv,y4,y1,y3],[y0,yv,y2,y1,yt,y3],[y0,yv,y2,y1,y3,yQ],[y0,y2,y4,y1,y3,y1f],[y0,y2,y4,y1,y1f],[y0,y2,y4Q,y4,y1],[yz,yW,y0,y4,y1,y3],[y0a,yW,y0,y2,y1,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5_0:LN true s18_T 5 s18_d_5_0:=lSF (nl:=73) (nx:=s18_x_4) (dH s18_P 299 54 [0x12f08012f08821202f08b70e4232002d30291b11e0211221e1011bbb26b3b832bcb4c6b53b9bd3a3d43bea2c7c863e0ae11f09b3b4c6bdac9bfc031a2d5f093c,0x9b56223bf62e0112e0bec06ca11ca11b1009110e0cbb11cb1312331122113f0a2d6c1131911f0bc111cc1cd3c2f0c1f0d3d7d8d9a3f0ef0f1e12d8133131122f,0x1033cecf1e0631dadb112d62f0ac222ce2e0dcf1122c12e1dd22d72cf31e5221313112231d91e0a602ba0180b7c5b2cc00de00dfba0f000cd2c3b3dfd0ba10c2,0xf00f01d0b8f0d210c10f12f1300400c1330330243b4f01f142c1d7]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5_1:List (List Nat):=[[yz,y0,y4,y1,yf,y3],[y0,y2,yf,yt,y3],[yw,y0,y2,y4,yf,y3],[y3e,y0,y2,y4,y1,y3],[yz,ym,y0,y4,y1,y3],[y2x,y2,y4,y1,y3],[y0,y2,y4,y1,y0t,y3],[yF,y0,yb,y2,y1,y3],[y0,yb,y2,y4,y1,y05],[y0,y2,y1I,y1,y3],[y0,y2,y2t,y1,y3],[y0,y2,y4,y1,y0s,y3],[y0,y2,y4,y0s,y3],[yz,y0,y2,y1,yt,y3],[yz,yF,y0,y2,y1,y3],[yz,y0,y2,y4,y1,yQ],[yz,y0a,y0,y2,y4,y1],[yz,y0,y2,y4,y1,y05],[yz,yw,y0,y2,y4,y1],[y4R,y2,y4,y1,y3],[y0,y2,y4S,y1,y3],[y0,y4T,y2,y1,y3],[y0,y03,y2,y4,y1,y3],[y0,y03,y4,y1,y3],[y1t,y0,y4,y1,y3],[yF,y0,y2,yt,y3],[y0,y03,y2,y1,yt,y3],[y0,y03,y1,yt,y3],[y1t,y0,y1,yt,y3],[y0,y2,y4,y1,y3,y1G],[yF,y0,y2,y1,y3,yQ],[yF,y0a,y0,y2,y1,y3],[yF,y0,y4U,y2,y1,y3],[yF,y0,y2,y1,y3,y1G],[yF,y0,y2,y1,y3i,y3],[y4V,y2,y4,y1,y3],[y0,y2,y4,y1,y4W,y3],[y0,y1J,y2,y4,y1,y3],[y1H,y0,y2,y4,y1,y3],[y2v,y2,y4,y1,y3],[y0,y4X,y4,y1,y3],[y0,y0W,y2,y4,y1,y3],[y0,y0W,y4,y1,y3],[y0,y2,y4,y1,y2u,y3],[y0,y1K,y2,y4,y1,y3],[y0,y0c,y2,y4,y1,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5_1:LN true s18_T 5 s18_d_5_1:=lSF (nl:=73) (nx:=s18_x_4) (dH s18_P 217 69 [0x1c6d1f0210b5d800f1500d1ba07d9f02207b91bd1e021e133113d31be1232e0f1e00c7f0ef160e0f03f0420c8f0ff1ff20f0312f21bfd1f170f041c00d00f050,0x1f18f022100202300203e000310402e0324de02c3230e32320020e012320ba0f15c342e03f19c342c322324004243230032f100cef0610f1acfd30daf1b1db0,0xf22102110e110dc2e113f052f062300202f2312f142e032f14f1cf1d2f1a23dd20207]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5:List (List Nat):=(s18_d_5_0 ++ s18_d_5_1)
theorem s18_l_5:LN true s18_T 5 s18_d_5:=(LNa s18_l_5_0 s18_l_5_1)
def s18_x_5:=t16 s18_d_5
set_option maxHeartbeats 0 in
theorem s18_n_5:110=s18_d_5.length:=by decide +kernel
def s18_d_6:List (List Nat):=[[yy,y0,y2,y4,y1,y3],[y0,y2,y0e,y4,y1,y3],[y6,y0,y2,y4,y1,y3],[y0,y2,y4,y0r,y1,y3],[yc,y0,y2,y4,y1,y3],[y0,y2,y4,y1,y3,yA],[y2,y4,y1,y3,yA],[yB,y0,y2,y4,y1,y3],[yB,y2,y4,y1,y3],[y2w,y0,y2,y4,y1,y3],[y0,yv,y2,y4,y1,y3],[y0,y2,y4,yq,y1,y3],[yH,y0,y2,y4,y1,y3],[yW,y0,y2,y4,y1,y3],[y0,y2,y4,y1,yf,y3],[ym,y0,y2,y4,y1,y3],[y0,yb,y2,y4,y1,y3],[y0,y2,y4,y1,y3,y0X],[yz,y0,y2,y4,y1,y3],[y2y,y0,y2,y4,y1,y3],[y0,y2,y4,y1,yt,y3],[y0,y2,y1,yt,y3],[yF,y0,y2,y4,y1,y3],[yF,y0,y2,y1,y3],[y0,y2,y4Y,y4,y1,y3],[y0,y2,y4,y1,y3,yQ],[y3l,y0,y2,y4,y1,y3],[y0a,y0,y2,y4,y1,y3],[y0,y2,y4,y1,y3,y05],[yw,y0,y2,y4,y1,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6:LN true s18_T 6 s18_d_6:=lSF (nl:=110) (nx:=s18_x_5) (dH s18_P 896 103 [0x1202101e28131001b71e091b1bb1e20e0202b20e3104030b3020010e4101020210e02110b721010e023b82b02b00202bc112b43212d21323211f24100c6021,0x1e22131e1221192f092e262b62131b5b92e0bdd4b00202be0202121f2d11c722c86c9bf63c0d5cacb3d622f0b62cccdc223232e23b663622f0cb5f24b91e000,0xf0d012c4110d71e221b21f2e131f0a1e3b5b91311221e0d81d913f0e1f0ff101e1b5b9b6ce33cf1dadb13dcf11313ddbade133df33f001d0f0113f1222b6200b,0x2201b621e12133f132d10210b10b80c7ce0e3f02f1500150f1e030e1c300f16f030f0401002230e52002104030301020e21020202020230e12020e02c4001b,0xe240100f1ff20003f21bb0c8cf0e1400f17400f05101002c9da010e2f1804f190e3404f0630f1a01221e00220e0347311bfdb10014f1b44123b013f222bd3c,0x3e0702201f23310e03303f1c33f1d3d5dc10020e04030e140e2100470122133072f2f270f3017f31f32771500d4cacbf11f13f16f17f18f1b3003f25f26f27f,0x28f29f2a002f33001b00e2f340e0f35040103e00e03301212121223f0322400f362f370202f380105f071e0323200323212121e221212cc1dd214f19415f39f3,0xa224f3b34f2535d2f071513323202010e420f3c030b410cdba0e35f07010f2b0f2c0f3d010e15f0750f3e0f3f100d31e2bec21ded11040f1c0f2601515020c41,0xf40030330e6f4101023003002e03df1212f0423f27f420202f2b0302e0121f430e02010e430102330030e13122f44221c4220f4502f46f47221f4821002e23f,0x2f053f282f2c02031b61d0f011212f1df29f490705502021313e01e032b6231d2300f4a02203b61e0313f12f0653f2a351313]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_x_6:=t16 s18_d_6
theorem s18_n_6:30=s18_d_6.length:=rfl
def s18_d_7:List (List Nat):=[[y0,y2,y4,y1,y3]]
set_option maxHeartbeats 0 in
theorem s18_l_7:LN true s18_T 7 s18_d_7:=lSF (nl:=30) (nx:=s18_x_6) (dH s18_P 44 82 [0x8b7b0b09b1c4c45f4bd2d2bbb2b3b8bcb4c6b5b9bd5d4be5c7c8c9bf5c0d5cacb5d6f0bcccd5c25f0c]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L:Lw true s18_R s18_T 8:=lSr s18_B s18_l_7 (by decide +kernel)

def s19_T:=0x78a8a8a078a8a8a
def s19_R:List Nat:=[0,1,2,3,4]
def s19_E:List (Nat×Nat×Nat):=[(0,0,1),(1,5,7),(2,1,5),(3,16,24),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s19_B:bOK s19_T s19_R s19_E=true:=by decide +kernel
def s19_Z:List SD:=[(4278255360,6,[0,1,2,4],false)]
set_option maxHeartbeats 0 in
theorem s19_Z_ok:∀ s∈s19_Z,SP true s19_R s19_T s:=zC (mS (w:=8) s19_B s4_B s4_L (by decide +kernel)) (zN)
def s19_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s19_t:Tb:=(s19_C.map (mC true s19_Z),[],[[]],[1,3,7,9,11,15,17,19,23,24,25,26],[0,2,4,5,6,8,10,12,13,14,16,18,20,21,22,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s19_tp:TP true s19_R s19_T s19_t:=mTP (cG s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM:List Nat:=[2,8,128,512,2048,32768,131072,524288,8388608,16777216,33554432,67108864]
def s19_QM:List Nat:=[1,4,16,32,64,256,1024,4096,8192,16384,65536,262144,1048576,2097152,4194304,134217728,268435456,536870912,1073741824,2147483648]
def s19_C16:=t16 s19_t.cuts
def s19_K16:=t16 (s19_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s19_cfg:DC true s19_R s19_T s19_E s19_t 1 1 1048575 12 20 1048576 (oL [1099512676353,1099512676353,1099512676353,1099512676353]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s19_PM s19_QM s19_C16 s19_K16:=mDC s19_B s19_tp (by decide +kernel)
def s19_P:List (List Nat):=[[0]]
def s19_d_6:List (List Nat):=[[y0,y2,y4,y1,y3]]
set_option maxHeartbeats 0 in
theorem s19_l_6:LN true s19_T 6 s19_d_6:=lSF (nl:=0) (nx:=[]) (dH s19_P 2 5 [61393]) s19_cfg (LN0 true s19_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L:Lw true s19_R s19_T 7:=lSr s19_B s19_l_6 (by decide +kernel)

def s20_T:=0x88b088b088b088b0
def s20_R:List Nat:=[0,1,2,3]
def s20_E:List (Nat×Nat×Nat):=[(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s20_B:bOK s20_T s20_R s20_E=true:=by decide +kernel
def s20_Z:List SD:=[(43690,3,[1,2,3],false),(61680,3,[3,1,0],true)]
set_option maxHeartbeats 0 in
theorem s20_Z_ok:∀ s∈s20_Z,SP true s20_R s20_T s:=zC (mS (w:=1) s20_B s3_B s3_L (by decide +kernel)) (zC (mS (w:=4) s20_B s5_B s5_L (by decide +kernel)) (zN))
def s20_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s20_t:Tb:=(s20_C.map (mC true s20_Z),[],[[]],[4,5,7,11,15],[0,1,2,3,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s20_tp:TP true s20_R s20_T s20_t:=mTP (cG s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM:List Nat:=[16,32,128,2048,32768]
def s20_QM:List Nat:=[1,2,4,8,64,256,512,1024,4096,8192,16384]
def s20_C16:=t16 s20_t.cuts
def s20_K16:=t16 (s20_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s20_cfg:DC true s20_R s20_T s20_E s20_t 2 2 2047 5 11 2048 17600780175361 0x7fffffffffffff s20_PM s20_QM s20_C16 s20_K16:=mDC s20_B s20_tp (by decide +kernel)
def s20_P:List (List Nat):=[[2,0,1,3]]
def s20_d_3:List (List Nat):=[[yy,y2,y4,y1],[yF,y0,y2,y1]]
set_option maxHeartbeats 0 in
theorem s20_l_3:LN true s20_T 3 s20_d_3:=lSF (nl:=0) (nx:=[]) (dH s20_P 0 0 []) s20_cfg (LN0 true s20_T 2) rfl rfl (by decide +kernel)
def s20_x_3:=t16 s20_d_3
theorem s20_n_3:2=s20_d_3.length:=rfl
def s20_d_4:List (List Nat):=[[y0,y2,y4,y1]]
set_option maxHeartbeats 0 in
theorem s20_l_4:LN true s20_T 4 s20_d_4:=lSF (nl:=2) (nx:=s20_x_3) (dH s20_P 4 4 [291]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L:Lw true s20_R s20_T 5:=lSr s20_B s20_l_4 (by decide +kernel)

def s21_T:=0xa8eca8eca8eca8ec
def s21_R:List Nat:=[0,1,2,3]
def s21_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s21_B:bOK s21_T s21_R s21_E=true:=by decide +kernel
def s21_Z:List SD:=[]
theorem s21_Z_ok:∀ s∈s21_Z,SP true s21_R s21_T s:=zN
def s21_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s21_t:Tb:=(s21_C.map (mC true s21_Z),[],[[]],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s21_tp:TP true s21_R s21_T s21_t:=mTP (cG s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM:List Nat:=[4,8,32,64,128,2048,8192,32768]
def s21_QM:List Nat:=[1,2,16,256,512,1024,4096,16384]
def s21_C16:=t16 s21_t.cuts
def s21_K16:=t16 (s21_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s21_cfg:DC true s21_R s21_T s21_E s21_t 0 0 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) s21_PM s21_QM s21_C16 s21_K16:=mDC s21_B s21_tp (by decide +kernel)
def s21_P:List (List Nat):=[]
def s21_d_3:List (List Nat):=[[y0,y2,y4,y1]]
set_option maxHeartbeats 0 in
theorem s21_l_3:LN true s21_T 3 s21_d_3:=lSF (nl:=0) (nx:=[]) (dH s21_P 0 0 []) s21_cfg (LN0 true s21_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L:Lw true s21_R s21_T 4:=lSr s21_B s21_l_3 (by decide +kernel)

def s22_T:=0x2ac82ac82ac82ac8
def s22_R:List Nat:=[0,1,2,3]
def s22_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s22_B:bOK s22_T s22_R s22_E=true:=by decide +kernel
def s22_Z:List SD:=[(43690,4,[1,3,2],false),(61680,4,[0,1,3],false),(52428,3,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem s22_Z_ok:∀ s∈s22_Z,SP true s22_R s22_T s:=zC (mS (w:=1) s22_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=4) s22_B s15_B s15_L (by decide +kernel)) (zC (mS (w:=2) s22_B s5_B s5_L (by decide +kernel)) (zN)))
def s22_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,0,2)]),(1,[]),(2,[]),(0,[])]
def s22_t:Tb:=(s22_C.map (mC true s22_Z),[],[[]],[3,6,7,9,11,13],[0,1,2,4,5,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s22_tp:TP true s22_R s22_T s22_t:=mTP (cG s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM:List Nat:=[8,64,128,512,2048,8192]
def s22_QM:List Nat:=[1,2,4,16,32,256,1024,4096,16384,32768]
def s22_C16:=t16 s22_t.cuts
def s22_K16:=t16 (s22_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s22_cfg:DC true s22_R s22_T s22_E s22_t 4 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s22_PM s22_QM s22_C16 s22_K16:=mDC s22_B s22_tp (by decide +kernel)
def s22_P:List (List Nat):=[[1,0,2,5,3,4,6]]
def s22_d_3:List (List Nat):=[[y0j,yv,y2,y1],[ym,y0,yv,y1]]
set_option maxHeartbeats 0 in
theorem s22_l_3:LN true s22_T 3 s22_d_3:=lSF (nl:=0) (nx:=[]) (dH s22_P 0 0 []) s22_cfg (LN0 true s22_T 2) rfl rfl (by decide +kernel)
def s22_x_3:=t16 s22_d_3
theorem s22_n_3:2=s22_d_3.length:=rfl
def s22_d_4:List (List Nat):=[[y0,yv,y2,y1],[y0,yI,y2,y4,y1],[ym,y0,y2,y4,y1]]
set_option maxHeartbeats 0 in
theorem s22_l_4:LN true s22_T 4 s22_d_4:=lSF (nl:=2) (nx:=s22_x_3) (dH s22_P 9 9 [5654970931]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_x_4:=t16 s22_d_4
theorem s22_n_4:3=s22_d_4.length:=rfl
def s22_d_5:List (List Nat):=[[y0,y2,y4,y1]]
set_option maxHeartbeats 0 in
theorem s22_l_5:LN true s22_T 5 s22_d_5:=lSF (nl:=3) (nx:=s22_x_4) (dH s22_P 22 24 [0x412101014141050e132620e1]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L:Lw true s22_R s22_T 6:=lSr s22_B s22_l_5 (by decide +kernel)

def s23_T:=0x2828282828282828
def s23_R:List Nat:=[0,1,2]
def s23_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s23_B:bOK s23_T s23_R s23_E=true:=by decide +kernel
def s23_Z:List SD:=[]
theorem s23_Z_ok:∀ s∈s23_Z,SP true s23_R s23_T s:=zN
def s23_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s23_t:Tb:=(s23_C.map (mC true s23_Z),[],[[]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s23_tp:TP true s23_R s23_T s23_t:=mTP (cG s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM:List Nat:=[8,32]
def s23_QM:List Nat:=[1,2,4,16,64,128]
def s23_C16:=t16 s23_t.cuts
def s23_K16:=t16 (s23_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s23_cfg:DC true s23_R s23_T s23_E s23_t 0 0 63 2 6 64 65 4095 s23_PM s23_QM s23_C16 s23_K16:=mDC s23_B s23_tp (by decide +kernel)
def s23_P:List (List Nat):=[[0,1,2,3]]
def s23_d_1:List (List Nat):=[[yy,y6],[yr,y0f]]
set_option maxHeartbeats 0 in
theorem s23_l_1:LN true s23_T 1 s23_d_1:=lSF (nl:=0) (nx:=[]) (dH s23_P 0 0 []) s23_cfg (LN0 true s23_T 0) rfl rfl (by decide +kernel)
def s23_x_1:=t16 s23_d_1
theorem s23_n_1:2=s23_d_1.length:=rfl
def s23_d_2:List (List Nat):=[[yy,y0,y4],[y0f,y0,y4],[y6,y0,y2],[yr,y0,y2]]
set_option maxHeartbeats 0 in
theorem s23_l_2:LN true s23_T 2 s23_d_2:=lSF (nl:=2) (nx:=s23_x_1) (dH s23_P 4 4 [257]) s23_cfg s23_l_1 s23_n_1 rfl (by decide +kernel)
def s23_x_2:=t16 s23_d_2
theorem s23_n_2:4=s23_d_2.length:=rfl
def s23_d_3:List (List Nat):=[[y0,y2,y4]]
set_option maxHeartbeats 0 in
theorem s23_l_3:LN true s23_T 3 s23_d_3:=lSF (nl:=4) (nx:=s23_x_2) (dH s23_P 4 4 [291]) s23_cfg s23_l_2 s23_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L:Lw true s23_R s23_T 4:=lSr s23_B s23_l_3 (by decide +kernel)

def s24_T:=0x28ec28ec28ec28ec
def s24_R:List Nat:=[0,1,2,3]
def s24_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s24_B:bOK s24_T s24_R s24_E=true:=by decide +kernel
def s24_Z:List SD:=[(43690,4,[1,2,3],false),(61455,4,[0,1,2],false),(52275,4,[0,1,2],false),(61680,3,[0,1,3],false),(65280,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem s24_Z_ok:∀ s∈s24_Z,SP true s24_R s24_T s:=zC (mS (w:=1) s24_B s2_B s2_L (by decide +kernel)) (zC (mEq (src:=2) (dst:=3) s24_B s15_B s15_L (by decide +kernel)) (zC (mEq (src:=1) (dst:=3) s24_B s23_B s23_L (by decide +kernel)) (zC (mS (w:=4) s24_B s5_B s5_L (by decide +kernel)) (zC (mS (w:=8) s24_B s23_B s23_L (by decide +kernel)) (zN)))))
def s24_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(0,[(0,0,2)]),(3,[]),(4,[])]
def s24_t:Tb:=(s24_C.map (mC true s24_Z),[],[[]],[2,3,5,6,7,11,13],[0,1,4,8,9,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s24_tp:TP true s24_R s24_T s24_t:=mTP (cG s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM:List Nat:=[4,8,32,64,128,2048,8192]
def s24_QM:List Nat:=[1,2,16,256,512,1024,4096,16384,32768]
def s24_C16:=t16 s24_t.cuts
def s24_K16:=t16 (s24_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s24_cfg:DC true s24_R s24_T s24_E s24_t 6 6 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) s24_PM s24_QM s24_C16 s24_K16:=mDC s24_B s24_tp (by decide +kernel)
def s24_P:List (List Nat):=[[0,2,1,4,5,6,3,7,8]]
def s24_d_3:List (List Nat):=[[y0j,y2,y4,y1]]
set_option maxHeartbeats 0 in
theorem s24_l_3:LN true s24_T 3 s24_d_3:=lSF (nl:=0) (nx:=[]) (dH s24_P 0 0 []) s24_cfg (LN0 true s24_T 2) rfl rfl (by decide +kernel)
def s24_x_3:=t16 s24_d_3
theorem s24_n_3:1=s24_d_3.length:=rfl
def s24_d_4:List (List Nat):=[[y0,yv,y2,y4,y1],[yW,y0,y2,y4,y1],[y0,yI,y2,y4]]
set_option maxHeartbeats 0 in
theorem s24_l_4:LN true s24_T 4 s24_d_4:=lSF (nl:=1) (nx:=s24_x_3) (dH s24_P 8 8 [86074897]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
def s24_x_4:=t16 s24_d_4
theorem s24_n_4:3=s24_d_4.length:=rfl
def s24_d_5:List (List Nat):=[[y0,y2,y4,y1]]
set_option maxHeartbeats 0 in
theorem s24_l_5:LN true s24_T 5 s24_d_5:=lSF (nl:=3) (nx:=s24_x_4) (dH s24_P 15 17 [0xeb53374841e04322]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L:Lw true s24_R s24_T 6:=lSr s24_B s24_l_5 (by decide +kernel)

def s25_T:=0x6a6a6a6a6a6a6a6a
def s25_R:List Nat:=[0,1,2]
def s25_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s25_B:bOK s25_T s25_R s25_E=true:=by decide +kernel
def s25_Z:List SD:=[]
theorem s25_Z_ok:∀ s∈s25_Z,SP true s25_R s25_T s:=zN
def s25_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s25_t:Tb:=(s25_C.map (mC true s25_Z),[],[[]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s25_tp:TP true s25_R s25_T s25_t:=mTP (cG s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM:List Nat:=[2,8,32,64]
def s25_QM:List Nat:=[1,4,16,128]
def s25_C16:=t16 s25_t.cuts
def s25_K16:=t16 (s25_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s25_cfg:DC true s25_R s25_T s25_E s25_t 0 0 15 4 4 16 4369 65535 s25_PM s25_QM s25_C16 s25_K16:=mDC s25_B s25_tp (by decide +kernel)
def s25_P:List (List Nat):=[[0,1,2,3,4]]
def s25_d_1:List (List Nat):=[[y0,yv]]
set_option maxHeartbeats 0 in
theorem s25_l_1:LN true s25_T 1 s25_d_1:=lSF (nl:=0) (nx:=[]) (dH s25_P 0 0 []) s25_cfg (LN0 true s25_T 0) rfl rfl (by decide +kernel)
def s25_x_1:=t16 s25_d_1
theorem s25_n_1:1=s25_d_1.length:=rfl
def s25_d_2:List (List Nat):=[[y0,yv,y2],[y0,yv,y4],[y0,yv],[yH,y0,y2],[yW,y0,y4]]
set_option maxHeartbeats 0 in
theorem s25_l_2:LN true s25_T 2 s25_d_2:=lSF (nl:=1) (nx:=s25_x_1) (dH s25_P 2 2 [0]) s25_cfg s25_l_1 s25_n_1 rfl (by decide +kernel)
def s25_x_2:=t16 s25_d_2
theorem s25_n_2:5=s25_d_2.length:=rfl
def s25_d_3:List (List Nat):=[[y0,y2,y4]]
set_option maxHeartbeats 0 in
theorem s25_l_3:LN true s25_T 3 s25_d_3:=lSF (nl:=5) (nx:=s25_x_2) (dH s25_P 5 5 [4660]) s25_cfg s25_l_2 s25_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L:Lw true s25_R s25_T 4:=lSr s25_B s25_l_3 (by decide +kernel)

def s26_T:=0x6eea6eea6eea6eea
def s26_R:List Nat:=[0,1,2,3]
def s26_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s26_B:bOK s26_T s26_R s26_E=true:=by decide +kernel
def s26_Z:List SD:=[(61680,4,[0,1,3],false),(65280,4,[0,1,2],false),(52428,5,[0,2,3],false),(42405,4,[0,1,3],false),(43605,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem s26_Z_ok:∀ s∈s26_Z,SP true s26_R s26_T s:=zC (mS (w:=4) s26_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=8) s26_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=2) s26_B s6_B s6_L (by decide +kernel)) (zC (mEq (src:=0) (dst:=2) s26_B s25_B s25_L (by decide +kernel)) (zC (mEq (src:=0) (dst:=3) s26_B s25_B s25_L (by decide +kernel)) (zN)))))
def s26_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(2,0,2),(3,3,1)]),(0,[(0,0,2)]),(1,[(0,0,2)]),(2,[(3,0,1),(3,3,2)]),(2,[(3,0,2),(3,3,1)]),(0,[(2,0,2)]),(2,[(0,0,1)]),(3,[]),(0,[]),(2,[(3,0,1)]),(1,[]),(2,[(0,0,2)]),(4,[]),(2,[(3,0,2)]),(2,[(0,1,2)]),(2,[])]
def s26_t:Tb:=(s26_C.map (mC true s26_Z),[],[[]],[1,3,5,6,7,9,10,11,13,14],[0,2,4,8,12,15])
set_option maxHeartbeats 0 in
theorem s26_tp:TP true s26_R s26_T s26_t:=mTP (cG s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM:List Nat:=[2,8,32,64,128,512,1024,2048,8192,16384]
def s26_QM:List Nat:=[1,4,16,256,4096,32768]
def s26_C16:=t16 s26_t.cuts
def s26_K16:=t16 (s26_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s26_cfg:DC true s26_R s26_T s26_E s26_t 16 16 63 10 6 64 0x41041041041041 0xfffffffffffffff s26_PM s26_QM s26_C16 s26_K16:=mDC s26_B s26_tp (by decide +kernel)
def s26_P:List (List Nat):=[[1,2,3,10,6,7,8,15,12,16,11,9,13,14,4,20],[17,18,19,24,0,5,21,22,23,25,26]]
def s26_d_3:List (List Nat):=[[y0,y4Z,y4,y1]]
set_option maxHeartbeats 0 in
theorem s26_l_3:LN true s26_T 3 s26_d_3:=lSF (nl:=0) (nx:=[]) (dH s26_P 1 2 [185]) s26_cfg (LN0 true s26_T 2) rfl rfl (by decide +kernel)
def s26_x_3:=t16 s26_d_3
theorem s26_n_3:1=s26_d_3.length:=rfl
def s26_d_4:List (List Nat):=[[y50,y0,y2,y4,y1],[y51,y0,y2,y4,y1],[y0,y3m,y2,y4,y1],[y0,y3m,y2,y4],[y0V,y0,y2,y0n,y1],[y1L,y0,y2,y4,y1],[y3n,y0,y2,y4,y1],[y3n,y0,y2,y1],[y2z,y0,y2,y0n,y4],[y0,y2,y4,y52,y1],[y1M,y0,y2,y4,y1]]
set_option maxHeartbeats 0 in
theorem s26_l_4:LN true s26_T 4 s26_d_4:=lSF (nl:=1) (nx:=s26_x_3) (dH s26_P 18 22 [0x12e00110b3e01002910ba]) s26_cfg s26_l_3 s26_n_3 rfl (by decide +kernel)
def s26_x_4:=t16 s26_d_4
theorem s26_n_4:11=s26_d_4.length:=rfl
def s26_d_5:List (List Nat):=[[y6,y0,y2,y4,y1],[y0V,y0,y2,y4,y1],[yC,y0,y2,y4,y1],[y2z,y0,y2,y4,y1],[y0,y2,y0n,y4,y1]]
set_option maxHeartbeats 0 in
theorem s26_l_5:LN true s26_T 5 s26_d_5:=lSF (nl:=11) (nx:=s26_x_4) (dH s26_P 116 14 [0x422455911b560054e11100522b054551315b6b75050b06b0b0b4611a22a900bb833118ae030011822b1580608bcbd838131b1e03b839bebf56b43b8b22b22b,0x26b23110e01610]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_x_5:=t16 s26_d_5
theorem s26_n_5:5=s26_d_5.length:=rfl
def s26_d_6:List (List Nat):=[[y0,y2,y4,y1]]
set_option maxHeartbeats 0 in
theorem s26_l_6:LN true s26_T 6 s26_d_6:=lSF (nl:=5) (nx:=s26_x_5) (dH s26_P 28 32 [0x7447966b5b633b7774674774374b4636]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L:Lw true s26_R s26_T 7:=lSr s26_B s26_l_6 (by decide +kernel)

def s27_T:=0x2cf82cf82cf82cf8
def s27_R:List Nat:=[0,1,2,3]
def s27_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s27_B:bOK s27_T s27_R s27_E=true:=by decide +kernel
def s27_Z:List SD:=[(21845,4,[1,2,3],false),(43690,4,[1,2,3],false),(65280,4,[0,1,2],false),(61455,4,[0,1,2],false),(52428,4,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem s27_Z_ok:∀ s∈s27_Z,SP true s27_R s27_T s:=zC (mS (w:=0) s27_B s15_B s15_L (by decide +kernel)) (zC (mS (w:=1) s27_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=8) s27_B s15_B s15_L (by decide +kernel)) (zC (mEq (src:=2) (dst:=3) s27_B s23_B s23_L (by decide +kernel)) (zC (mS (w:=2) s27_B s16_B s16_L (by decide +kernel)) (zN)))))
def s27_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(0,[(2,0,1)]),(2,[]),(3,[]),(1,[(0,1,2)]),(4,[]),(0,[(0,0,2)]),(1,[(0,0,2)])]
def s27_t:Tb:=(s27_C.map (mC true s27_Z),[],[[]],[3,4,5,6,7,10,11,13],[0,1,2,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s27_tp:TP true s27_R s27_T s27_t:=mTP (cG s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM:List Nat:=[8,16,32,64,128,1024,2048,8192]
def s27_QM:List Nat:=[1,2,4,256,512,4096,16384,32768]
def s27_C16:=t16 s27_t.cuts
def s27_K16:=t16 (s27_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s27_cfg:DC true s27_R s27_T s27_E s27_t 9 9 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) s27_PM s27_QM s27_C16 s27_K16:=mDC s27_B s27_tp (by decide +kernel)
def s27_P:List (List Nat):=[[3,0,6,1,4,2,11,9,12,5,10,13,15,20,14,16],[17,7,8,18,19,21,22]]
def s27_d_3:List (List Nat):=[[yH,y1N,y0,y1]]
set_option maxHeartbeats 0 in
theorem s27_l_3:LN true s27_T 3 s27_d_3:=lSF (nl:=0) (nx:=[]) (dH s27_P 0 0 []) s27_cfg (LN0 true s27_T 2) rfl rfl (by decide +kernel)
def s27_x_3:=t16 s27_d_3
theorem s27_n_3:1=s27_d_3.length:=rfl
def s27_d_4:List (List Nat):=[[yv,y2,y0U,y4,y1],[y0j,yv,y2,y4,y1],[yH,y0,yv,y4,y1],[y0,y53,y2,y4,y1],[y0Y,y0,y2,y4,y1],[y0,y2,y4,y54,y1],[yH,y0,yI,y4,y1],[yI,y2,y55,y4,y1],[y56,yI,y2,y4,y1],[y0,y2,y4,yX,y1],[y1N,y0,y2,y4,y1],[y0,yI,y2,y0n,y4],[y2A,y0,y2,y4,y1],[y0,y2B,y2,y4,y1]]
set_option maxHeartbeats 0 in
theorem s27_l_4:LN true s27_T 4 s27_d_4:=lSF (nl:=1) (nx:=s27_x_3) (dH s27_P 19 19 [0x1351531057134407944]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_x_4:=t16 s27_d_4
theorem s27_n_4:14=s27_d_4.length:=rfl
def s27_d_5:List (List Nat):=[[y0,yv,y2,y4,y1],[yH,y0,y2,y4,y1],[y0,yI,y2,y4,y1],[y0,y2,y0n,y4,y1],[yS,y0,y2,y4,y1]]
set_option maxHeartbeats 0 in
theorem s27_l_5:LN true s27_T 5 s27_d_5:=lSF (nl:=14) (nx:=s27_x_4) (dH s27_P 99 121 [0x13731a1362e0800b02262133162e0400b35562e0b1213b431b513b620b7008b84b9202b10e02b2013130982ba2b20e040e14143e0411424bb004040e0]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_x_5:=t16 s27_d_5
theorem s27_n_5:5=s27_d_5.length:=rfl
def s27_d_6:List (List Nat):=[[y0,y2,y4,y1]]
set_option maxHeartbeats 0 in
theorem s27_l_6:LN true s27_T 6 s27_d_6:=lSF (nl:=5) (nx:=s27_x_5) (dH s27_P 24 25 [0x13131313131372a26002800b0]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L:Lw true s27_R s27_T 7:=lSr s27_B s27_l_6 (by decide +kernel)

def s28_T:=0x2ac8ffc82ac8ffc8
def s28_R:List Nat:=[0,1,2,3,4]
def s28_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s28_B:bOK s28_T s28_R s28_E=true:=by decide +kernel
def s28_Z:List SD:=[(3435973836,5,[0,2,3,4],false),(2694881440,4,[1,3,4],false),(4278190335,6,[0,1,2,3],false),(4294901760,6,[0,1,2,3],false),(252645135,4,[0,3,1,4],false),(1145324612,3,[2,3,4],false),(4027576335,6,[0,2,1,4],false),(2863289685,7,[3,1,0,2],false),(4042264335,7,[0,1,3,2],false)]
set_option maxHeartbeats 0 in
theorem s28_Z_ok:∀ s∈s28_Z,SP true s28_R s28_T s:=zC (mS (w:=2) s28_B s8_B s8_L (by decide +kernel)) (zC (mS (w:=5) s28_B s2_B s2_L (by decide +kernel)) (zC (mEq (src:=3) (dst:=4) s28_B s22_B s22_L (by decide +kernel)) (zC (mS (w:=16) s28_B s22_B s22_L (by decide +kernel)) (zC (mS (w:=0) s28_B s21_B s21_L (by decide +kernel)) (zC (mS (w:=2) s28_B s5_B s5_L (by decide +kernel)) (zC (mEq (src:=2) (dst:=3) s28_B s24_B s24_L (by decide +kernel)) (zC (mEq (src:=0) (dst:=4) s28_B s26_B s26_L (by decide +kernel)) (zC (mEq (src:=2) (dst:=4) s28_B s27_B s27_L (by decide +kernel)) (zN)))))))))
def s28_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(0,[(2,2,3)]),(2,[]),(3,[]),(4,[]),(5,[]),(3,[(0,0,1),(0,1,2)]),(1,[(0,1,2)]),(6,[(0,1,3)]),(1,[(2,1,2)]),(3,[(0,1,2),(2,0,4)]),(3,[(0,1,2),(1,0,4)]),(0,[(1,0,1)]),(2,[(0,1,2)]),(3,[(0,1,2),(2,1,3)]),(0,[(0,2,3)]),(3,[(2,1,2)]),(3,[(3,1,3)]),(3,[(0,0,1)]),(3,[(0,0,3)]),(7,[(0,2,0)]),(6,[]),(3,[(2,0,3)]),(3,[(0,1,2)]),(3,[(0,1,3)]),(3,[(2,1,3)]),(3,[(0,2,3)]),(8,[(0,3,2)])]
def s28_t:Tb:=(s28_C.map (mC true s28_Z),[],[[]],[3,6,7,8,9,10,11,12,13,14,15,19,22,23,25,27,29],[0,1,2,4,5,16,17,18,20,21,24,26,28,30,31])
set_option maxHeartbeats 0 in
theorem s28_tp:TP true s28_R s28_T s28_t:=mTP (cG s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM:List Nat:=[8,64,128,256,512,1024,2048,4096,8192,16384,32768,524288,4194304,8388608,33554432,134217728,536870912]
def s28_QM:List Nat:=[1,2,4,16,32,65536,131072,262144,1048576,2097152,16777216,67108864,268435456,1073741824,2147483648]
def s28_C16:=t16 s28_t.cuts
def s28_K16:=t16 (s28_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s28_cfg:DC true s28_R s28_T s28_E s28_t 29 29 32767 17 15 32768 (oL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) s28_PM s28_QM s28_C16 s28_K16:=mDC s28_B s28_tp (by decide +kernel)
def s28_P:List (List Nat):=[[1,0,6,5,8,3,4,32,16,31,29,30,7,46,17,2],[33,34,37,38,14,47,35,36,43,44,45,9,39,40,41,42],[48,49,21,22,24,25,26,28,11,12,15,50,19,20,27,10],[13,18,23,51,52,53,54]]
def s28_d_3:List (List Nat):=[[y0,yv,yx,y0g],[y0Y,y2,y0U,yx],[ym,y0j,yY,y3],[y0j,y2,yx,yY]]
set_option maxHeartbeats 0 in
theorem s28_l_3:LN true s28_T 3 s28_d_3:=lSF (nl:=0) (nx:=[]) (dH s28_P 0 0 []) s28_cfg (LN0 true s28_T 2) rfl rfl (by decide +kernel)
def s28_x_3:=t16 s28_d_3
theorem s28_n_3:4=s28_d_3.length:=rfl
def s28_d_4:List (List Nat):=[[y0,yv,y1,y0g,y3],[y0,y2,y4,yx,y0g],[y3o,y0,y2,y4,yx],[yy,y0,yv,yx,y1],[ym,y0j,y4,y1,y3],[y0j,y2,y4,yx,y1],[y0Y,y0,y2,y4,yx],[y0Y,y2,y0U,y1,y3],[ym,yv,y0U,y1,y3],[yv,y2,y0U,yx,y1],[y0j,y2,y1,yY,y3],[ym,y0j,yv,y1,y3],[y0j,yv,y2,yx,y1],[ym,y0,yv,yY,y3],[y0,yv,y2,yx,yY],[ym,y0Y,y0,yv,y3],[y0Y,y0,yv,y2,yx],[ym,y0,yv,y1,y3p],[ym,y0,yv,yx,y1],[y0z,y0,yv,yx,y1],[y0,y2,y57,yx,y1],[y58,y2,y4,yx,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_4:LN true s28_T 4 s28_d_4:=lSF (nl:=4) (nx:=s28_x_3) (dH s28_P 15 20 [0x1ae00b00b0979797b0b4]) s28_cfg s28_l_3 s28_n_3 rfl (by decide +kernel)
def s28_x_4:=t16 s28_d_4
theorem s28_n_4:22=s28_d_4.length:=rfl
def s28_d_5:List (List Nat):=[[y0,y2,y4,y1,y0g,y3],[y3o,y0,y2,y4,y1,y3],[yy,y0,yv,y1,y3],[ym,yy,y0,y4,y1,y3],[yy,y0,y2,y4,yx,y1],[yg,y0,y2,y4,yx,y1],[y0j,y2,y4,y1,y3],[y0Y,y0,y2,y4,y1,y3],[ym,y0,yv,y4,y1,y3],[y0,yv,y2,y4,yx,y1],[yv,y2,y0U,y1,y3],[y0j,yv,y2,y1,y3],[y0,yv,y2,y1,yY,y3],[y0Y,y0,yv,y2,y1,y3],[ym,y0,yv,y1,y3],[y0,yv,y2,yx,y1],[yH,y0,y2,yx,y1],[ym,y0,yI,y4,y1,y3],[y0,yI,y2,y4,yx,y1],[ym,y0,y2,y4,y1,y3p],[ym,y0,y2,y4,yx,y1],[y2A,y0,y2,y4,y1,y3],[y01,y0,y2,y4,yx,y1],[y0,y59,y2,y4,yx,y1],[y0z,y0,y2,y4,yx,y1],[y5a,y0,y2,y4,yx,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_5:LN true s28_T 5 s28_d_5:=lSF (nl:=22) (nx:=s28_x_4) (dH s28_P 136 68 [0x1ab05600391100a20220207b10b0974c0d40322302b503b6cd01bb00b54b6c0bb400303bc3ce00d5b7b8ce0e02e000c132c2c3cdc1c410bdb9b110bcbebf2200,0x11cfb2b7c2c4bebacfb8c37844bdbf8c58bab1b44b9b3b41b4b2b4ba134c6d6c54d0]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
def s28_x_5:=t16 s28_d_5
theorem s28_n_5:26=s28_d_5.length:=rfl
def s28_d_6:List (List Nat):=[[yy,y0,y2,y4,y1,y3],[yC,y0,y2,y4,y1,y3],[yg,y0,y2,y4,y1,y3],[y0,yv,y2,y4,y1,y3],[y0,yv,y2,y1,y3],[yH,y0,y2,y1,y3],[y0,yI,y2,y4,y1,y3],[ym,y0,y2,y4,y1,y3],[y0,y2,y0n,y4,y1,y3],[y0,y2,y4,yx,y1]]
set_option maxHeartbeats 0 in
theorem s28_l_6:LN true s28_T 6 s28_d_6:=lSF (nl:=26) (nx:=s28_x_5) (dH s28_P 285 125 [0x11010e12a2b0266d11e0020201091e07b5d12021120e3255d220e22020c7d22021120e220c800526e025520e02020b6d70e23bb0010e21e03c83bc366c91e000,0x11b730303030b8b930c12c20191e1202020201013c33c43b13c91e1bd1e2c9beb1b1b9b90e11010e51e10e51e5b3bfb3e12020b21300311ca55ca1e1b21baca2,0x2b213003115cb6e0c555711b7bd11b21e0cb1c6cb0e331d013030e0355d30030ccd3b5484e2c74d84c74b64b8be44bf8d98da8ba8c68cc4db4cc4c045e0]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
def s28_x_6:=t16 s28_d_6
theorem s28_n_6:10=s28_d_6.length:=rfl
def s28_d_7:List (List Nat):=[[y0,y2,y4,y1,y3]]
set_option maxHeartbeats 0 in
theorem s28_l_7:LN true s28_T 7 s28_d_7:=lSF (nl:=10) (nx:=s28_x_6) (dH s28_P 40 50 [0xa110e2b009060607b510b61bb1bc16161b70c8060606b865e0]) s28_cfg s28_l_6 s28_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L:Lw true s28_R s28_T 8:=lSr s28_B s28_l_7 (by decide +kernel)

def s29_T:=0x7ac07ac07ac07ac
def s29_R:List Nat:=[0,1,2,3]
def s29_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s29_B:bOK s29_T s29_R s29_E=true:=by decide +kernel
def s29_Z:List SD:=[(43690,4,[1,2,3],false),(52428,3,[3,2,0],true),(3855,4,[1,3,0],false),(13107,4,[0,3,2],false),(52275,5,[0,2,1],false),(42405,4,[1,0,3],false),(255,3,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem s29_Z_ok:∀ s∈s29_Z,SP true s29_R s29_T s:=zC (mS (w:=1) s29_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=2) s29_B s3_B s3_L (by decide +kernel)) (zC (mS (w:=0) s29_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=0) s29_B s15_B s15_L (by decide +kernel)) (zC (mEq (src:=1) (dst:=3) s29_B s11_B s11_L (by decide +kernel)) (zC (mEq (src:=0) (dst:=2) s29_B s16_B s16_L (by decide +kernel)) (zC (mS (w:=0) s29_B s3_B s3_L (by decide +kernel)) (zN)))))))
def s29_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,0,1)]),(1,[]),(0,[(2,0,1)]),(2,[]),(2,[(0,2,1)]),(3,[(2,0,1)]),(3,[(0,0,2)]),(4,[]),(3,[]),(5,[]),(6,[]),(0,[]),(4,[(2,0,2)])]
def s29_t:Tb:=(s29_C.map (mC true s29_Z),[],[[]],[2,3,5,7,8,9,10],[0,1,4,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s29_tp:TP true s29_R s29_T s29_t:=mTP (cG s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM:List Nat:=[4,8,32,128,256,512,1024]
def s29_QM:List Nat:=[1,2,16,64,2048,4096,8192,16384,32768]
def s29_C16:=t16 s29_t.cuts
def s29_K16:=t16 (s29_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s29_cfg:DC true s29_R s29_T s29_E s29_t 13 13 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) s29_PM s29_QM s29_C16 s29_K16:=mDC s29_B s29_tp (by decide +kernel)
def s29_P:List (List Nat):=[[0,1,3,5,8,10,2,11,4,9,16,7,13,14,6,15],[18,19,20,21,17,22,23,24,25,26,27,12,28,29,30,31],[32,33,34,35,36,37,38,39,40,41,42]]
def s29_d_3:List (List Nat):=[[y0,y17,yq,y1],[y0,y2r,yq,y1],[y0m,y35,yq,y1],[y1O,y0m,y4,y1]]
set_option maxHeartbeats 0 in
theorem s29_l_3:LN true s29_T 3 s29_d_3:=lSF (nl:=0) (nx:=[]) (dH s29_P 1 1 [0]) s29_cfg (LN0 true s29_T 2) rfl rfl (by decide +kernel)
def s29_x_3:=t16 s29_d_3
theorem s29_n_3:4=s29_d_3.length:=rfl
def s29_d_4:List (List Nat):=[[y0,y2,y4,y1p,y1],[y0,y2,y4,y1,y5b],[y0,y2,y4,y1,y38],[yg,yr,y2,y4,y1],[y0,y2,y4,y17,y1],[yC,y0,y4,yq,y1],[yH,yC,y0,y4,y1],[yC,y0,y2,y4,yf],[yC,y0,y2,y4,yt],[y0,y2,y4,y2r,y1],[yg,y0,y4,yq,y1],[yg,yH,y0,y4,y1],[yg,y0,y2,y4,yf],[yg,y0,y2,y4,yt],[yg,yS,y0,y2,y4],[y0m,y0,y2,y4,y1],[y0m,y2,y4,y1],[y1O,y0,y2,y4,y1],[y0m,y0,y4,yq,y1],[y0m,y4,yq,y1],[y2q,y4,yq,y1],[y0,y4,y2C,yq,y1],[y1O,y0,y4,yq,y1],[y2D,y0,y2,y4,y1],[y5c,y0,y2,y4,y1],[y1q,y0,y2,y4,y1],[y1q,y2,y4,y1,yt],[y1q,y2,y4,y1],[y5d,y2,y4,y1,yt],[y3q,y0,y2,y4,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_4:LN true s29_T 4 s29_d_4:=lSF (nl:=4) (nx:=s29_x_3) (dH s29_P 49 63 [0x1628b1b1200b2b220030e210b301b31b310e2b40e0b311a0e0100611a6108e0]) s29_cfg s29_l_3 s29_n_3 rfl (by decide +kernel)
def s29_x_4:=t16 s29_d_4
theorem s29_n_4:30=s29_d_4.length:=rfl
def s29_d_5:List (List Nat):=[[y0f,y0,y2,y4,y1],[yr,y0,y2,y4,y1],[yC,y0,y2,y4,y1],[yg,y0,y2,y4,y1],[y0,y2,y4,yq,y1],[y0,y4,yq,y1],[yH,y0,y4,y1],[y0,y2,y4,y1,yf],[y0,y2,y4,y1,yt],[yS,y0,y2,y4,y1]]
set_option maxHeartbeats 0 in
theorem s29_l_5:LN true s29_T 5 s29_d_5:=lSF (nl:=30) (nx:=s29_x_4) (dH s29_P 226 21 [0x13001b1121b21b010011414223113009b49520027a225731132b99200880550b5b6b75b85e031132ba9200337a5005bbbcbdc0bebf4010e0c11c201017121241,0xe0414121b01c31200200c4c5010c6b50bb02242e1c71c81366424234342626b66bc62e141b7bdc9010141b01e1211ca31b8becbcccd090ce72231312e0525229,0xcf311352e05bf2e0522]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_x_5:=t16 s29_d_5
theorem s29_n_5:10=s29_d_5.length:=rfl
def s29_d_6:List (List Nat):=[[y0,y2,y4,y1]]
set_option maxHeartbeats 0 in
theorem s29_l_6:LN true s29_T 6 s29_d_6:=lSF (nl:=10) (nx:=s29_x_5) (dH s29_P 26 37 [0x47b1427b22b47a72b9b54b624b7b0b02b82ba]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L:Lw true s29_R s29_T 7:=lSr s29_B s29_l_6 (by decide +kernel)

def s30_T:=0x7a4a4a407a4a4a4
def s30_R:List Nat:=[0,1,2,3,4]
def s30_E:List (Nat×Nat×Nat):=[(0,2,3),(1,0,2),(2,1,5),(3,16,24),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s30_B:bOK s30_T s30_R s30_E=true:=by decide +kernel
def s30_Z:List SD:=[(4278255360,7,[0,1,2,4],false)]
set_option maxHeartbeats 0 in
theorem s30_Z_ok:∀ s∈s30_Z,SP true s30_R s30_T s:=zC (mS (w:=8) s30_B s17_B s17_L (by decide +kernel)) (zN)
def s30_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s30_t:Tb:=(s30_C.map (mC true s30_Z),[],[[]],[2,5,7,10,13,15,18,21,23,24,25,26],[0,1,3,4,6,8,9,11,12,14,16,17,19,20,22,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s30_tp:TP true s30_R s30_T s30_t:=mTP (cG s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM:List Nat:=[4,32,128,1024,8192,32768,262144,2097152,8388608,16777216,33554432,67108864]
def s30_QM:List Nat:=[1,2,8,16,64,256,512,2048,4096,16384,65536,131072,524288,1048576,4194304,134217728,268435456,536870912,1073741824,2147483648]
def s30_C16:=t16 s30_t.cuts
def s30_K16:=t16 (s30_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s30_cfg:DC true s30_R s30_T s30_E s30_t 1 1 1048575 12 20 1048576 (oL [1099512676353,1099512676353,1099512676353,1099512676353]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s30_PM s30_QM s30_C16 s30_K16:=mDC s30_B s30_tp (by decide +kernel)
def s30_P:List (List Nat):=[[0]]
def s30_d_7:List (List Nat):=[[y0,y2,y4,y1,y3]]
set_option maxHeartbeats 0 in
theorem s30_l_7:LN true s30_T 7 s30_d_7:=lSF (nl:=0) (nx:=[]) (dH s30_P 2 5 [61393]) s30_cfg (LN0 true s30_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L:Lw true s30_R s30_T 8:=lSr s30_B s30_l_7 (by decide +kernel)

def s31_T:=0xaaafcec0aaafcec
def s31_R:List Nat:=[0,1,2,3,4]
def s31_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,4,12),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s31_B:bOK s31_T s31_R s31_E=true:=by decide +kernel
def s31_Z:List SD:=[(858993459,6,[0,2,3,4],false)]
set_option maxHeartbeats 0 in
theorem s31_Z_ok:∀ s∈s31_Z,SP true s31_R s31_T s:=zC (mS (w:=0) s31_B s22_B s22_L (by decide +kernel)) (zN)
def s31_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s31_t:Tb:=(s31_C.map (mC true s31_Z),[],[[]],[2,3,5,6,7,10,11,12,13,14,15,17,19,21,23,25,27],[0,1,4,8,9,16,18,20,22,24,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s31_tp:TP true s31_R s31_T s31_t:=mTP (cG s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM:List Nat:=[4,8,32,64,128,1024,2048,4096,8192,16384,32768,131072,524288,2097152,8388608,33554432,134217728]
def s31_QM:List Nat:=[1,2,16,256,512,65536,262144,1048576,4194304,16777216,67108864,268435456,536870912,1073741824,2147483648]
def s31_C16:=t16 s31_t.cuts
def s31_K16:=t16 (s31_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s31_cfg:DC true s31_R s31_T s31_E s31_t 1 1 32767 17 15 32768 (oL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) s31_PM s31_QM s31_C16 s31_K16:=mDC s31_B s31_tp (by decide +kernel)
def s31_P:List (List Nat):=[[0]]
def s31_d_6:List (List Nat):=[[y0,y2,y4,y1,y3]]
set_option maxHeartbeats 0 in
theorem s31_l_6:LN true s31_T 6 s31_d_6:=lSF (nl:=0) (nx:=[]) (dH s31_P 2 5 [61345]) s31_cfg (LN0 true s31_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L:Lw true s31_R s31_T 7:=lSr s31_B s31_l_6 (by decide +kernel)

def s32_T:=0x8888bab08888bab0
def s32_R:List Nat:=[0,1,2,3,4]
def s32_E:List (Nat×Nat×Nat):=[(0,6,7),(1,4,6),(2,0,4),(3,1,9),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s32_B:bOK s32_T s32_R s32_E=true:=by decide +kernel
def s32_Z:List SD:=[(15728880,3,[4,1,0],true),(16711935,5,[0,1,2,4],false),(11141290,3,[1,2,4],false),(4026593280,3,[4,1,0],true),(168430090,3,[1,3,4],false),(65535,4,[0,2,3,1],false)]
set_option maxHeartbeats 0 in
theorem s32_Z_ok:∀ s∈s32_Z,SP true s32_R s32_T s:=zC (mS (w:=4) s32_B s5_B s5_L (by decide +kernel)) (zC (mS (w:=0) s32_B s20_B s20_L (by decide +kernel)) (zC (mS (w:=1) s32_B s3_B s3_L (by decide +kernel)) (zC (mS (w:=12) s32_B s5_B s5_L (by decide +kernel)) (zC (mS (w:=1) s32_B s3_B s3_L (by decide +kernel)) (zC (mS (w:=0) s32_B s21_B s21_L (by decide +kernel)) (zN))))))
def s32_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(0,0,1)]),(2,[]),(3,[]),(4,[]),(5,[]),(1,[])]
def s32_t:Tb:=(s32_C.map (mC true s32_Z),[],[[]],[4,5,7,9,11,12,13,15,19,23,27,31],[0,1,2,3,6,8,10,14,16,17,18,20,21,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s32_tp:TP true s32_R s32_T s32_t:=mTP (cG s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM:List Nat:=[16,32,128,512,2048,4096,8192,32768,524288,8388608,134217728,2147483648]
def s32_QM:List Nat:=[1,2,4,8,64,256,1024,16384,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s32_C16:=t16 s32_t.cuts
def s32_K16:=t16 (s32_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s32_cfg:DC true s32_R s32_T s32_E s32_t 7 7 1048575 12 20 1048576 (oL [1099512676353,1099512676353,1099512676353,1099512676353]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s32_PM s32_QM s32_C16 s32_K16:=mDC s32_B s32_tp (by decide +kernel)
def s32_P:List (List Nat):=[[0,4,3,2,5,9,10,6,7,8,11,12,1,13,14,15],[16]]
def s32_d_4:List (List Nat):=[[y0,y3k,y4,y1,y3],[y0,y1s,y4,y1,y3],[y0,y2,y1,y0X,yQ],[y0,y2,y4,y0X,y05],[y5e,y0,y2,y4,y3],[y5f,y0,y2,y4,y3]]
set_option maxHeartbeats 0 in
theorem s32_l_4:LN true s32_T 4 s32_d_4:=lSF (nl:=0) (nx:=[]) (dH s32_P 2 2 [0]) s32_cfg (LN0 true s32_T 3) rfl rfl (by decide +kernel)
def s32_x_4:=t16 s32_d_4
theorem s32_n_4:6=s32_d_4.length:=rfl
def s32_d_5:List (List Nat):=[[yy,y0,y2,y4,y1,y3],[y0f,y0,y2,y4,y1,y3],[yg,y0,y2,y4,y3],[yB,y0,y2,y4,y1,y3],[y0,y2,y4,y1,y3,y0X],[yz,y0,y2,y4,y1,y3],[y0,y2,y4,yt,y3],[y0,y2,y1,y3,yQ],[y3l,y0,y2,y1,y3],[y0,y2,y4,y3,y05]]
set_option maxHeartbeats 0 in
theorem s32_l_5:LN true s32_T 5 s32_d_5:=lSF (nl:=6) (nx:=s32_x_4) (dH s32_P 52 59 [0xb10e1322189021560310010e010a02540020e01011001e144b0264240e1]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_x_5:=t16 s32_d_5
theorem s32_n_5:10=s32_d_5.length:=rfl
def s32_d_6:List (List Nat):=[[y0,y2,y4,y1,y3]]
set_option maxHeartbeats 0 in
theorem s32_l_6:LN true s32_T 6 s32_d_6:=lSF (nl:=10) (nx:=s32_x_5) (dH s32_P 48 53 [0x839310030733504363100102204ab0400b200710b31b4002b5072]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L:Lw true s32_R s32_T 7:=lSr s32_B s32_l_6 (by decide +kernel)

def s33_T:=0x2aec2aec2aec2aec
def s33_R:List Nat:=[0,1,2,3]
def s33_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s33_B:bOK s33_T s33_R s33_E=true:=by decide +kernel
def s33_Z:List SD:=[(43690,5,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s33_Z_ok:∀ s∈s33_Z,SP true s33_R s33_T s:=zC (mS (w:=1) s33_B s6_B s6_L (by decide +kernel)) (zN)
def s33_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s33_t:Tb:=(s33_C.map (mC true s33_Z),[],[[]],[2,3,5,6,7,9,11,13],[0,1,4,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s33_tp:TP true s33_R s33_T s33_t:=mTP (cG s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM:List Nat:=[4,8,32,64,128,512,2048,8192]
def s33_QM:List Nat:=[1,2,16,256,1024,4096,16384,32768]
def s33_C16:=t16 s33_t.cuts
def s33_K16:=t16 (s33_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s33_cfg:DC true s33_R s33_T s33_E s33_t 1 1 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) s33_PM s33_QM s33_C16 s33_K16:=mDC s33_B s33_tp (by decide +kernel)
def s33_P:List (List Nat):=[[0]]
def s33_d_5:List (List Nat):=[[y0,y2,y4,y1]]
set_option maxHeartbeats 0 in
theorem s33_l_5:LN true s33_T 5 s33_d_5:=lSF (nl:=0) (nx:=[]) (dH s33_P 2 5 [61312]) s33_cfg (LN0 true s33_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_L:Lw true s33_R s33_T 6:=lSr s33_B s33_l_5 (by decide +kernel)

def s34_T:=0x1bb81bb81bb81bb8
def s34_R:List Nat:=[0,1,2,3]
def s34_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s34_B:bOK s34_T s34_R s34_E=true:=by decide +kernel
def s34_Z:List SD:=[(13107,4,[2,3,0],false),(43690,4,[1,2,3],false),(3855,3,[0,3,1],false),(65280,3,[2,1,0],true),(61455,5,[0,1,2],false),(39321,5,[0,2,3],false),(255,3,[0,2,1],false),(61680,3,[3,1,0],true)]
set_option maxHeartbeats 0 in
theorem s34_Z_ok:∀ s∈s34_Z,SP true s34_R s34_T s:=zC (mS (w:=0) s34_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=1) s34_B s16_B s16_L (by decide +kernel)) (zC (mS (w:=0) s34_B s3_B s3_L (by decide +kernel)) (zC (mS (w:=8) s34_B s3_B s3_L (by decide +kernel)) (zC (mEq (src:=2) (dst:=3) s34_B s11_B s11_L (by decide +kernel)) (zC (mEq (src:=0) (dst:=1) s34_B s6_B s6_L (by decide +kernel)) (zC (mS (w:=0) s34_B s3_B s3_L (by decide +kernel)) (zC (mS (w:=4) s34_B s3_B s3_L (by decide +kernel)) (zN))))))))
def s34_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(0,[(0,2,0)]),(1,[]),(2,[]),(0,[(0,2,1)]),(3,[]),(4,[(2,0,2)]),(5,[]),(4,[(3,1,2)]),(6,[]),(7,[]),(1,[(1,0,1)]),(1,[(1,0,2)]),(4,[])]
def s34_t:Tb:=(s34_C.map (mC true s34_Z),[],[[]],[3,4,5,7,8,9,11,12],[0,1,2,6,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s34_tp:TP true s34_R s34_T s34_t:=mTP (cG s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM:List Nat:=[8,16,32,128,256,512,2048,4096]
def s34_QM:List Nat:=[1,2,4,64,1024,8192,16384,32768]
def s34_C16:=t16 s34_t.cuts
def s34_K16:=t16 (s34_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s34_cfg:DC true s34_R s34_T s34_E s34_t 14 14 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) s34_PM s34_QM s34_C16 s34_K16:=mDC s34_B s34_tp (by decide +kernel)
def s34_P:List (List Nat):=[[0,2,3,5,7,9,10,6,13,1,8,14,15,16,17,18],[19,20,21,4,22,23,11,12,24,25]]
def s34_d_4:List (List Nat):=[[y6,y0,y2,yq,y1],[y6,y0,y2,y1,yt],[yr,yW,y0,y2,y1],[yC,y0,y2,y4,yf],[yC,y0,y2,y4,yt],[yg,y0H,y0,y2,y4],[y0,y2,y0n,yq,y1],[y0,y2,y0n,y4,yf],[y1M,y0,y2,y4,y1],[y0,y2,y4,y3r,y1],[y1q,y0,y2,y4,y1],[y1t,y0,y2,y4,y1]]
set_option maxHeartbeats 0 in
theorem s34_l_4:LN true s34_T 4 s34_d_4:=lSF (nl:=0) (nx:=[]) (dH s34_P 16 17 [0x9120b8123374140a]) s34_cfg (LN0 true s34_T 3) rfl rfl (by decide +kernel)
def s34_x_4:=t16 s34_d_4
theorem s34_n_4:12=s34_d_4.length:=rfl
def s34_d_5:List (List Nat):=[[y6,y0,y2,y4,y1],[yr,y0,y2,y4,y1],[yC,y0,y2,y4,y1],[yg,y0,y2,y4,y1],[y0,y2,y4,yq,y1],[yW,y0,y2,y4,y1],[y0,y2,y4,y1,yf],[y0H,y0,y2,y4,y1],[y0,y2,y0n,y4,y1],[y0,y2,y4,y1,yt]]
set_option maxHeartbeats 0 in
theorem s34_l_5:LN true s34_T 5 s34_d_5:=lSF (nl:=12) (nx:=s34_x_4) (dH s34_P 218 121 [0x2102442200112325991121b02b1221044011733521e06b26731054e0500267211b81e031b35b4531043026321131e03b537bb0b06464141610e020200b665337,0x211420e023252b202002abc0b33434131310e0303b732326004114302672005b503005a21b910ba02b62b752e0723822b16b43bd131030be238237322]) s34_cfg s34_l_4 s34_n_4 rfl (by decide +kernel)
def s34_x_5:=t16 s34_d_5
theorem s34_n_5:10=s34_d_5.length:=rfl
def s34_d_6:List (List Nat):=[[y0,y2,y4,y1]]
set_option maxHeartbeats 0 in
theorem s34_l_6:LN true s34_T 6 s34_d_6:=lSF (nl:=10) (nx:=s34_x_5) (dH s34_P 24 34 [0x140b01b11b21b310b40b50b60b7b9ba88]) s34_cfg s34_l_5 s34_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_L:Lw true s34_R s34_T 7:=lSr s34_B s34_l_6 (by decide +kernel)

def s35_T:=0x1ab81ab81ab81ab8
def s35_R:List Nat:=[0,1,2,3]
def s35_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s35_B:bOK s35_T s35_R s35_E=true:=by decide +kernel
def s35_Z:List SD:=[(13107,4,[2,0,3],false),(43690,4,[1,2,3],false),(39321,4,[0,2,3],false),(255,3,[0,2,1],false),(61455,5,[0,1,2],false),(65280,4,[0,1,2],false),(61680,3,[3,1,0],true)]
set_option maxHeartbeats 0 in
theorem s35_Z_ok:∀ s∈s35_Z,SP true s35_R s35_T s:=zC (mS (w:=0) s35_B s25_B s25_L (by decide +kernel)) (zC (mS (w:=1) s35_B s16_B s16_L (by decide +kernel)) (zC (mEq (src:=0) (dst:=1) s35_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=0) s35_B s3_B s3_L (by decide +kernel)) (zC (mEq (src:=2) (dst:=3) s35_B s11_B s11_L (by decide +kernel)) (zC (mS (w:=8) s35_B s1_B s1_L (by decide +kernel)) (zC (mS (w:=4) s35_B s3_B s3_L (by decide +kernel)) (zN)))))))
def s35_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,1,2)]),(1,[]),(1,[(1,0,1)]),(2,[]),(1,[(1,2,0)]),(3,[]),(4,[(0,0,2),(1,3,1)]),(0,[(2,1,2)]),(5,[(3,1,2)]),(6,[]),(0,[]),(5,[]),(4,[(3,1,2)]),(4,[])]
def s35_t:Tb:=(s35_C.map (mC true s35_Z),[],[[]],[3,4,5,7,9,11,12],[0,1,2,6,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s35_tp:TP true s35_R s35_T s35_t:=mTP (cG s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM:List Nat:=[8,16,32,128,512,2048,4096]
def s35_QM:List Nat:=[1,2,4,64,256,1024,8192,16384,32768]
def s35_C16:=t16 s35_t.cuts
def s35_K16:=t16 (s35_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s35_cfg:DC true s35_R s35_T s35_E s35_t 14 14 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) s35_PM s35_QM s35_C16 s35_K16:=mDC s35_B s35_tp (by decide +kernel)
def s35_P:List (List Nat):=[[1,0,5,9,8,11,3,10,2,4,7,14,15,16,17,20],[21,23,18,19,22,32,33,34,35,37,39,6,24,25,26,27],[28,29,30,31,36,38,12,40,41,42,43,13]]
def s35_d_3:List (List Nat):=[[y1L,y0,y0A,y4],[yC,y2D,y0A,y4],[y0m,yC,y2,y4],[y2o,yC,y2,y4]]
set_option maxHeartbeats 0 in
theorem s35_l_3:LN true s35_T 3 s35_d_3:=lSF (nl:=0) (nx:=[]) (dH s35_P 1 1 [1]) s35_cfg (LN0 true s35_T 2) rfl rfl (by decide +kernel)
def s35_x_3:=t16 s35_d_3
theorem s35_n_3:4=s35_d_3.length:=rfl
def s35_d_4:List (List Nat):=[[y0,y2,y2m,y4,y1],[y0f,yW,y0,y4,y1],[y6,y0,y1d,y4,y1],[y0,y2,y1d,y4,y1],[y0,y1d,y4,y1],[yd,y6,y0,y4,y1],[y6,y0,y2,yq,y1],[yW,y6,y0,y2,y1],[y0,y2,y2n,y4,y1],[yr,yW,y0,y2,y1],[y0,y2,y0A,y4,y1],[y0,y0A,y4,y1],[y1L,y0,y2,y4,y1],[yC,y0,y2,y0A,y4],[yC,y0,y0A,y4],[y5g,yC,y0,y4],[yC,y0,y2,y4,y17],[y1L,yC,y0,y2,y4],[yC,y0,y2,y4,yq],[yW,yC,y0,y2,y4],[yg,y0,y2,y4,yq],[yg,yW,y0,y2,y4],[y0m,y0,y2,y4,y1],[y0,y2,y0n,yq,y1],[y2o,y0,y2,y4,y1],[yW,y0,y2,y0n,y1],[y1P,y0,y2,y4,y1],[y0,y5h,y2,y4,y1],[y1M,y0,y2,y4,y1],[y0,y2,y4,y3r,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_4:LN true s35_T 4 s35_d_4:=lSF (nl:=4) (nx:=s35_x_3) (dH s35_P 47 60 [0x18e01e3619e012c001e229112b0b11191e12a2b01b200b318b2b3140202]) s35_cfg s35_l_3 s35_n_3 rfl (by decide +kernel)
def s35_x_4:=t16 s35_d_4
theorem s35_n_4:30=s35_d_4.length:=rfl
def s35_d_5:List (List Nat):=[[y0f,y0,y2,y4,y1],[y6,y0,y2,y4,y1],[yr,y0,y2,y4,y1],[yC,y0,y2,y4,y1],[yC,y0,y2,y4],[yg,y0,y2,y4],[y0,y2,y4,yq,y1],[yW,y0,y2,y4,y1],[y0H,y0,y2,y4,y1],[y0,y2,y0n,y4,y1]]
set_option maxHeartbeats 0 in
theorem s35_l_5:LN true s35_T 5 s35_d_5:=lSF (nl:=30) (nx:=s35_x_4) (dH s35_P 224 15 [0x1100636b064621001007b1301b2b3b76b8170024420030e0b4b5301b96100244230e23b62012c1c26217232c300110e0250151225520501c4c521c62c72c8110,0x110e11ba1bb050a54a45450e5abcabd88b43c9060babc13137311be32442600ca331124427b1b5b6bbbd131344bfcb600cc24232cd112512122520ce0251cf1,0x2bebf52242232e0]) s35_cfg s35_l_4 s35_n_4 rfl (by decide +kernel)
def s35_x_5:=t16 s35_d_5
theorem s35_n_5:10=s35_d_5.length:=rfl
def s35_d_6:List (List Nat):=[[y0,y2,y4,y1]]
set_option maxHeartbeats 0 in
theorem s35_l_6:LN true s35_T 6 s35_d_6:=lSF (nl:=10) (nx:=s35_x_5) (dH s35_P 26 37 [0x70b00b10b20b3b705b807b47b5757b9b655d0]) s35_cfg s35_l_5 s35_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_L:Lw true s35_R s35_T 7:=lSr s35_B s35_l_6 (by decide +kernel)

def s36_T:=0x288028802880288
def s36_R:List Nat:=[0,1,2,3]
def s36_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,9,13),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s36_B:bOK s36_T s36_R s36_E=true:=by decide +kernel
def s36_Z:List SD:=[(43690,4,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s36_Z_ok:∀ s∈s36_Z,SP true s36_R s36_T s:=zC (mS (w:=1) s36_B s1_B s1_L (by decide +kernel)) (zN)
def s36_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s36_t:Tb:=(s36_C.map (mC true s36_Z),[],[[]],[3,7,9],[0,1,2,4,5,6,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s36_tp:TP true s36_R s36_T s36_t:=mTP (cG s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM:List Nat:=[8,128,512]
def s36_QM:List Nat:=[1,2,4,16,32,64,256,1024,2048,4096,8192,16384,32768]
def s36_C16:=t16 s36_t.cuts
def s36_K16:=t16 (s36_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s36_cfg:DC true s36_R s36_T s36_E s36_t 1 1 8191 3 13 8192 67117057 549755813887 s36_PM s36_QM s36_C16 s36_K16:=mDC s36_B s36_tp (by decide +kernel)
def s36_P:List (List Nat):=[[0]]
def s36_d_4:List (List Nat):=[[y0,y2,y4,y1]]
set_option maxHeartbeats 0 in
theorem s36_l_4:LN true s36_T 4 s36_d_4:=lSF (nl:=0) (nx:=[]) (dH s36_P 2 3 [231]) s36_cfg (LN0 true s36_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_L:Lw true s36_R s36_T 5:=lSr s36_B s36_l_4 (by decide +kernel)

def s37_T:=0x380038003800380
def s37_R:List Nat:=[0,1,2,3]
def s37_E:List (Nat×Nat×Nat):=[(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s37_B:bOK s37_T s37_R s37_E=true:=by decide +kernel
def s37_Z:List SD:=[(43690,5,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s37_Z_ok:∀ s∈s37_Z,SP true s37_R s37_T s:=zC (mS (w:=1) s37_B s11_B s11_L (by decide +kernel)) (zN)
def s37_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s37_t:Tb:=(s37_C.map (mC true s37_Z),[],[[]],[7,8,9],[0,1,2,3,4,5,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s37_tp:TP true s37_R s37_T s37_t:=mTP (cG s37_Z_ok (by decide +kernel)) (by decide +kernel)
def s37_PM:List Nat:=[128,256,512]
def s37_QM:List Nat:=[1,2,4,8,16,32,64,1024,2048,4096,8192,16384,32768]
def s37_C16:=t16 s37_t.cuts
def s37_K16:=t16 (s37_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s37_cfg:DC true s37_R s37_T s37_E s37_t 1 1 8191 3 13 8192 67117057 549755813887 s37_PM s37_QM s37_C16 s37_K16:=mDC s37_B s37_tp (by decide +kernel)
def s37_P:List (List Nat):=[[0]]
def s37_d_5:List (List Nat):=[[y0,y2,y4,y1]]
set_option maxHeartbeats 0 in
theorem s37_l_5:LN true s37_T 5 s37_d_5:=lSF (nl:=0) (nx:=[]) (dH s37_P 2 5 [61376]) s37_cfg (LN0 true s37_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_L:Lw true s37_R s37_T 6:=lSr s37_B s37_l_5 (by decide +kernel)

def s38_T:=0x38a8b80038a8b80
def s38_R:List Nat:=[0,1,2,3,4]
def s38_E:List (Nat×Nat×Nat):=[(0,6,7),(1,5,7),(2,3,7),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s38_B:bOK s38_T s38_R s38_E=true:=by decide +kernel
def s38_Z:List SD:=[(65280,3,[2,1,0],true),(252645135,6,[0,3,4,1],false),(202116108,4,[0,3,4],false),(4294901760,5,[0,1,2,3],false),(3284386755,6,[0,3,4,1],false),(11141290,3,[1,4,2],false),(252641280,3,[0,3,1],false),(2863311530,7,[1,2,3,4],false),(65535,5,[0,1,3,2],false),(2576980377,7,[0,2,3,4],false),(3425946675,5,[0,1,2,4],false),(4278190335,6,[0,1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s38_Z_ok:∀ s∈s38_Z,SP true s38_R s38_T s:=zC (mS (w:=8) s38_B s5_B s5_L (by decide +kernel)) (zC (mS (w:=0) s38_B s24_B s24_L (by decide +kernel)) (zC (mS (w:=2) s38_B s23_B s23_L (by decide +kernel)) (zC (mS (w:=16) s38_B s12_B s12_L (by decide +kernel)) (zC (mEq (src:=1) (dst:=2) s38_B s33_B s33_L (by decide +kernel)) (zC (mS (w:=1) s38_B s3_B s3_L (by decide +kernel)) (zC (mS (w:=16) s38_B s5_B s5_L (by decide +kernel)) (zC (mS (w:=1) s38_B s34_B s34_L (by decide +kernel)) (zC (mS (w:=0) s38_B s20_B s20_L (by decide +kernel)) (zC (mEq (src:=0) (dst:=1) s38_B s35_B s35_L (by decide +kernel)) (zC (mEq (src:=1) (dst:=3) s38_B s36_B s36_L (by decide +kernel)) (zC (mEq (src:=3) (dst:=4) s38_B s37_B s37_L (by decide +kernel)) (zN))))))))))))
def s38_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(0,3,1)]),(2,[]),(3,[(1,1,2)]),(4,[]),(3,[(3,1,2)]),(5,[]),(4,[(3,1,3)]),(3,[(2,0,3)]),(6,[]),(7,[(1,1,2),(0,0,4)]),(7,[(1,1,2),(0,2,3)]),(1,[(0,1,2),(2,0,4)]),(8,[(0,0,1)]),(9,[(0,2,3),(2,0,4)]),(7,[(1,0,1),(1,1,2)]),(7,[(1,0,1),(1,1,3)]),(7,[(1,0,1),(2,4,2)]),(3,[]),(7,[(2,0,1)]),(7,[(0,0,2),(1,4,1)]),(10,[]),(8,[]),(7,[(0,0,2),(1,1,2)]),(8,[(3,3,2)]),(1,[(3,1,2)]),(7,[(2,0,2),(1,4,1)]),(7,[(2,0,2),(1,1,2)]),(7,[(2,0,2),(3,1,2)]),(7,[(3,0,2),(1,4,3)]),(7,[(3,0,2),(3,4,3)]),(7,[(1,2,3)]),(9,[(1,2,3)]),(7,[(3,2,3)]),(9,[(3,2,3)]),(7,[(0,0,3),(1,4,1)]),(7,[(0,0,3),(1,4,2)]),(7,[(0,0,3),(1,1,3)]),(7,[(0,0,3),(1,2,3)]),(7,[(1,0,3),(3,2,4)]),(7,[(2,0,3),(1,4,1)]),(7,[(2,0,3),(1,4,2)]),(7,[(2,0,3),(3,1,3)]),(7,[(2,0,3),(3,2,3)]),(7,[(3,0,3),(1,4,2)]),(7,[(1,1,2),(3,0,4)]),(1,[(0,1,2)]),(7,[(1,1,2),(3,2,3)]),(7,[(3,1,2),(3,4,0)]),(7,[(3,1,2),(3,2,3)]),(7,[(1,1,3),(0,0,4)]),(7,[(1,1,3),(0,2,3)]),(7,[(1,1,3),(3,2,4)]),(7,[(3,1,3),(3,4,0)]),(7,[(3,1,3),(1,4,2)]),(7,[(0,2,3)]),(7,[(0,2,3),(2,0,4)]),(7,[(0,2,3),(1,1,4)]),(11,[]),(7,[(1,2,3),(0,0,4)]),(7,[(1,2,3),(3,1,4)]),(7,[(2,2,3),(3,4,0)]),(7,[(3,2,3),(3,4,0)]),(1,[(3,1,2),(3,4,3)]),(7,[(3,2,3),(1,4,1)]),(7,[(1,0,1)]),(7,[(0,0,2)]),(7,[(2,0,2)]),(1,[]),(7,[(1,0,2)]),(7,[(3,0,2)]),(9,[]),(7,[(0,0,3)]),(7,[(1,0,3)]),(7,[(2,0,3)]),(7,[(3,0,3)]),(7,[(1,1,2)]),(7,[(3,1,2)]),(7,[(1,1,3)]),(7,[(3,1,3)]),(7,[(2,2,3)]),(7,[])]
def s38_t:Tb:=(s38_C.map (mC true s38_Z),[],[[]],[7,8,9,11,15,17,19,23,24,25],[0,1,2,3,4,5,6,10,12,13,14,16,18,20,21,22,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s38_tp:TP true s38_R s38_T s38_t:=mTP (cG s38_Z_ok (by decide +kernel)) (by decide +kernel)
def s38_PM:List Nat:=[128,256,512,2048,32768,131072,524288,8388608,16777216,33554432]
def s38_QM:List Nat:=[1,2,4,8,16,32,64,1024,4096,8192,16384,65536,262144,1048576,2097152,4194304,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s38_C16:=t16 s38_t.cuts
def s38_K16:=t16 (s38_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s38_cfg:DC true s38_R s38_T s38_E s38_t 82 82 4194303 10 22 4194304 (oL [17592190238721,0x4000010000040,72057611217801216,262144]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) s38_PM s38_QM s38_C16 s38_K16:=mDC s38_B s38_tp (by decide +kernel)
def s38_P:List (List Nat):=[[0,2,1,6,3,18,22,9,4,10,68,19,35,20,24,25],[15,45,66,83,31,33,46,67,12,26,76,77,94,16,65,69],[82,84,85,86,8,90,70,81,88,89,40,87,93,95,55,74],[91,92,99,23,28,148,59,62,71,72,78,80,96,97,98,100],[104,105,106,107,112,115,116,117,119,122,123,130,138,139,142,144],[42,44,149,150,48,50,155,156,58,64,79,11,101,102,103,108],[109,110,111,113,114,21,118,120,121,124,126,128,36,129,132,39],[133,134,136,137,141,145,151,152,153,49,154,157,158,160,162,56],[163,57,164,166,60,73,14,17,27,125,127,131,37,38,41,135],[140,143,43,146,147,47,51,159,161,165,63,75,170,5,7,13],[29,30,32,34,52,53,54,61,167,168,169,171,172,173,174,175],[176]]
def s38_d_4:List (List Nat):=[[y01,y2,yq,yt,y3],[y0z,y0,yq,yt,y3],[y01,y2,yq,y1,yQ],[y0z,y0,yq,y1,yQ],[y0,y2,yX,y0s,y3],[y5i,y2,yX,y1,y3],[y2E,y2,y4,yt,y3],[y2E,y0a,y2,y4,y1],[y0,y03,y4,y1u,y3],[y5j,y03,y4,y1,y3],[y5k,y01,y2,y4,y1],[y01,y5l,y4,y1,y3],[y01,y1v,y2,y4,y1]]
set_option maxHeartbeats 0 in
theorem s38_l_4:LN true s38_T 4 s38_d_4:=lSF (nl:=0) (nx:=[]) (dH s38_P 2 2 [0]) s38_cfg (LN0 true s38_T 3) rfl rfl (by decide +kernel)
def s38_x_4:=t16 s38_d_4
theorem s38_n_4:13=s38_d_4.length:=rfl
def s38_d_5_0:List (List Nat):=[[y0,y03,yq,y1,yt,y3],[y0,y2,yX,y1,yt,y3],[y0,y2,yq,yx,yt,y3],[yw,y0,y2,yq,yt,y3],[y0,y2,yq,yx,y1,yQ],[y1H,y0,y2,yq,y1,y3],[y01,y2,y4,yq,y1,y3],[y0z,y0,y4,yq,y1,y3],[y0,y2,yq,y1,y3s,y3],[y5m,y0,y2,y4,y1,y3],[y0,y2,y4,y5n,y1,y3],[y0,y2,y3t,yq,y1,y3],[y0,y2,y2F,yq,y1,y3],[y0,y2,y4,y5o,y1,y3],[y01,yH,y2,y4,y1,y3],[y0z,yH,y0,y4,y1,y3],[yH,y1v,y0,y2,y1,y3],[ym,y0,y2,yX,y1,y3],[y0,yI,y2,yX,yt,y3],[y0,y2,yX,y1,y3,y3u],[y2G,y0,y2,yX,y1,y3],[y0,yI,y03,yX,y1,y3],[y0,y2,yX,y1,y3,yQ],[y0a,y0,y2,yX,y1,y3],[y0,yb,y2,yX,y1,y3],[yz,y0,y2,yX,y1,y3],[y0,y2,y5p,yX,y1,y3],[y0,y2,yX,y1,y3,y5q],[y5r,y0,y2,yX,y1,y3],[y5s,y0,y2,yX,y1,y3],[y0,y2,yX,y1,y3,y05],[yw,y0,y2,yX,y1,y3],[y1N,y2G,y0,y2,y1,y3],[y0,yI,y2,y18,y1,y3],[y0,yI,y2,y4,y0t,y3],[y0,yI,y2,y4,y0s,y3],[y5t,y0,y2,y4,y1,y3],[y0,yI,y1J,y4,y1,y3],[y0,y0W,yI,y4,y1,y3],[y5u,y0,y2,y4,y1,y3],[y0,y2,y5v,y4,y1,y3],[y0,y2,y2H,y1,y3,yQ],[ym,y0,y2,y4,y1u,y3],[y0,y2,y4,y1,y5w,y3],[yS,y0,y2,y18,y1,y3],[y0,y2,y5x,y18,y1,y3],[y5y,y0,y2,y18,y1,y3],[y5z,y0,y2,y4,y1,y3],[y3v,y0,y2,y4,y1,yQ],[y0,y2,y5A,y4,y1,y3],[y1v,y0,yb,y2,y4,y1],[y0,y2,y1I,y1,yt,y3],[yS,y0,y2,y4,y0s,y3],[y5B,y0,y2,y4,y1,y3],[y2E,y2,y4,y1,y3],[y0,y2,y4,y1,y5C,y3],[y0,y2,y4,y1u,yt,y3],[y0a,y0,y2,y4,y1u,y1],[y0,y2,y4,y1,y1r,y3],[yz,y0,y03,y4,y1,y3],[yz,yw,y0,y2,y4,yt],[y5D,y0,y2,y4,y1,y3],[yz,yw,yS,y0,y2,y4],[yz,y0,y2,y4,y2F,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_5_0:LN true s38_T 5 s38_d_5_0:=lSF (nl:=13) (nx:=s38_x_4) (dH s38_P 78 103 [0x221c5b82c6c72c5c6b8c70440e02112101844f62c83d038123184f63c82200810e0440e128433cd3c9ce330cdca417ce01082ca]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
def s38_d_5_1:List (List Nat):=[[y0,y03,yX,y1,yt,y3],[y0,y03,y4,y1,y3,y5E],[y5F,y0,y03,y4,y1,y3],[y01,y2,y4,yt,y3],[y0z,y0,y2,y4,yt,y3],[y0,y0c,y2,y4,yt,y3],[y01,yS,y2,y4,y3],[y0z,yS,y0,y2,y4,y3],[yS,y0,y0c,y2,y4,y3],[y01,y2,y4,y1,yQ],[y0z,y0,y2,y4,y1,yQ],[y5G,y0,y2,y4,y1,y3],[y0,y5H,y2,y4,y1,y3],[y0,y5I,y2,y4,y1,y3],[y5J,y01,y2,y4,y1,y3],[y5K,y01,y2,y4,y1,y3],[y01,y2,y4,y1,y05],[y0z,y0,y2,y4,y1,y05],[y1v,y0,y2,y4,yx,y1],[y0,y1K,y2,y5L,y1,y3],[y5M,y0,y1K,y2,y1,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_5_1:LN true s38_T 5 s38_d_5_1:=lSF (nl:=13) (nx:=s38_x_4) (dH s38_P 62 89 [0x1d59820ca0f20c5bd0030bd0e0b823e10033bdbdd6c9c6bde00e1c7242f64f4bd10c93033003030c1004c1024]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
def s38_d_5:List (List Nat):=(s38_d_5_0 ++ s38_d_5_1)
theorem s38_l_5:LN true s38_T 5 s38_d_5:=(LNa s38_l_5_0 s38_l_5_1)
def s38_x_5:=t16 s38_d_5
set_option maxHeartbeats 0 in
theorem s38_n_5:85=s38_d_5.length:=by decide +kernel
def s38_d_6_0:List (List Nat):=[[y0,y2,yq,y1,yt,y3],[y0,y2,yq,y1,y3,yQ],[y0,y2,y4,y2C,y1,y3],[y1O,y0,y2,y4,y1,y3],[y0,y2,y4,yq,yx,y1,y3],[y0,y2,y4,yq,y1,y3,y05],[y1Q,y0,y2,y4,yq,y1,y3],[yw,y0,y2,y4,yq,y1,y3],[yH,y0,y2,y4,yx,y1,y3],[yH,y0,y2,y4,y1,y3,y05],[y1Q,yH,y0,y2,y4,y1,y3],[yw,yH,y0,y2,y4,y1,y3],[ym,y0,yI,y2,y4,y1,y3],[ym,y0,yI,y4,y1,y3],[y0,yI,y2,y4,yX,y1,y3],[y0,yI,y2,yX,y1,y3],[y0,y2,y4,yX,y1,y3],[y0,y2,yX,y1,y3],[y1N,y0,yI,y2,y1,y3],[y0,yI,y2,y4,y1,y3,y3u],[y2G,y0,yI,y2,y4,y1,y3],[y0,yI,y4,y1,yf,y3],[y0,yI,yb,y2,y4,y1,y3],[yz,y0,yI,y2,y4,y1,y3],[y0,yI,y2,y4,y1,yt,y3],[y0,yI,y2,y4,yt,y3],[yS,y0,yI,y2,y4,y3],[y0,yI,y2,y4,y1,y3,yQ],[y0a,y0,yI,y2,y4,y1,y3],[y0,yI,y2,y4,y1,y3,y05],[yw,y0,yI,y2,y4,y1,y3],[ym,y0,y2,y4,y2H,y1,y3],[y0,y2,y4,y2H,y1,y3],[yz,ym,y0,y2,y4,y1,y3],[ym,y0,y2,y4,yt,y3],[ym,yS,y0,y2,y4,y1,y3],[ym,yS,y0,y2,y4,y3],[ym,y0,y2,y4,y1,y3,yQ],[y0,y2,y4,y1,y5N],[y0,y2,y5O,y4,y1],[y0H,y0,y2,y4,y1,y3,y05],[yw,y0H,y0,y2,y4,y1,y3],[y0,y2,y4,y18,y1,y3],[y0,y2,y18,y1,y3],[y0,y2,y4,y1,y0t,y3],[y3v,y0,y2,y4,y1,y3],[yS,y0,yb,y2,y4,y1,y3],[y0,yb,y2,y4,y1,yQ],[y0,yb,y2,y4,y1,y05],[y0,y2,y4,y5P,y1,y3],[y5Q,y0,y2,y4,y1,y3],[y0,y2,y4,y1I,y1,y3],[y0,y2,y4,y1,y0s,y3],[y0,y2,y4,y1u,y1,y3],[yz,y0,y2,y4,y1,yt,y3],[yz,yS,y0,y2,y4,y1,y3],[yz,y0a,y0,y2,y4,y1],[yz,yw,y0,y2,y4,y1],[y0,y2,y4,y1,y5R,y3],[y0,y5S,y2,y4,y1,y3],[y0,y03,y2,y4,y1,yt,y3],[y0,y03,y2,y4,y1,y3],[y0,y03,y4,y1,yt,y3],[y0,y03,y4,y1,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_6_0:LN true s38_T 6 s38_d_6_0:=lSF (nl:=85) (nx:=s38_x_5) (dH s38_P 1061 16 [0xb51b5e3221e0c51e031e0b881122c6c744c21c24c24221e041e001014810c844d0223123e42e10211223802e0322110440030f4c020201020e4f4c0101b5cd1c,0xeca2c6c801d504204d6001d1240104c12010d2c7050180b0f011f0280012f03401001081d7110103022020e03e01003282e3f043213e6d72e0113f213f22f232,0x1331f041b2123b22b23b23b2b222112e402e082b8232f052f0620010440b2b211b23b23b23e2b2b23b2b2388182231d71f071f0813b821f24f25f26f273f093f,0x282382e33e213e01e0373f291131f2173404f22f29033003311030f2a20e1540f07150f0a2f0b34600f0c3f08146b82120213d8e01d8d8002f042e01100212e0,0x1e1232e0121e03323e0123e1123223b322f05264344f2b2f0d107031f2cf06207f09704f2df0ef28b4030020011bebe3be3bebe1e02e00e1f0f1200204400640,0xf2e460f4d020e020e120e0f4d1100101013011d9d932e0b3b311001d9e0f0f246040f4e1e53e15f6544531ef2034451e10636f6601e1300301101e200101010,0xe11001b9f6740f0e3f2dbaf68501b1b11b13b136b11e221200100f2f041030030220b111b1e300b10644b108141f0a0010140f4f00f300410e2f310f310030f3,0x1f0b05001200f320e5303040102030e61300330f100e3f503050f2f23b3b36f51f51541261226f101e30e2f52f520040e410f33003e32100112121e204404403,0xf34010201020e45010101001cf73cf3cf71e020214f3514130030110f530f5300305f0c060010f36200f540e53e0933f373e200613f2e2f3823f1135f124403,0x1e03034543f3520f11400f55f391f13464f5643f36346f14117f1500227f1267114176565f5700336f5711f3a644f13f140f16f160030f16012001010120010e,0x53003030320102010e510100b82201c5220e0193939119e00028282e10010440212e300101f39090900909f5822010120e020e69e12e1900909e102282e10010,0xf59da020020220e2]) s38_cfg s38_l_5 s38_n_5 rfl (by decide +kernel)
def s38_d_6_1:List (List Nat):=[[y1t,y0,y4,y1,yt,y3],[y1t,y0,y4,y1,y3],[yS,y0,y2,y1,yt,y3],[y0,y2,y4,yx,yt,y3],[yw,y0,y2,y4,yt,y3],[yS,y0,y2B,y2,y4,y1,y3],[y0,y2B,y2,y4,y1,y3],[yS,y0,y2,y4,y1,y3,y5T],[yS,y0,y2,y4,y5U,y1,y3],[yS,y0,y2,y4,yx,y3],[yS,y0,y2,y4,y1,y3,y05],[yw,yS,y0,y2,y4,y1,y3],[yw,yS,y0,y2,y4,y3],[y0,y1J,y2,y4,y1,y3],[y0,y2,y4,yx,y1,yQ],[y0,y2,y4,y5V,y1,y3],[y1H,y0,y2,y4,y1,y3],[y0,y0W,y2,y4,y1,y3],[y0,y2,y4,y1,y2u,y3],[y0,y2,y5W,y4,y1,y3],[y1Q,y0a,y0,y2,y4,y1],[y01,y2,y4,y1,y3],[y0z,y0,y2,y4,y1,y3],[y0,y2,y4,y1,y3s,y3],[y0,y2,y4,yx,y1,y05],[y0,y1K,y2,y4,y1,y3],[y1v,y0,y2,y4,y1,y3],[y0,y5X,y2,y4,y1,y3],[y0,y2,y4,y3t,y1,y3],[y0,y0c,y2,y4,y1,y3],[y0,y2,y4,y2F,y1,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_6_1:LN true s38_T 6 s38_d_6_1:=lSF (nl:=85) (nx:=s38_x_5) (dH s38_P 655 13 [0x1e10110210b60b600b60b610e010e61e80101101e001e2b6b600b6b60b6e1010010110e2112020230300330e6f200f170f20c6bb0f180e0230bb0e7f5a0f3b0e,0x20e120e0f5ac7b40e0f13b30e2181213f193f193f19f1982210220020440113134032b34032b3300232423443e4f3c3e0f3d2323bbb33b3b43b370377b3f3eb,0x3f3f22330044b4f3eb3f3eb3f14f1a3f1a31f1af1a5412818012300302201e1f0d11466f5b6f1bf5b5c8bb6f1c22bbbb00446504403e41f4012600bb34402204,0x4030f69010f4106020e220e15d0b4050b40e173f6a3670021123003011011f2c100f6b00307f5c001070720070e520e130030330012040e530e1707020e17040,0xf423f4b3bd3f5d33003063c9d30bdcdf01bd30030c9c9030f1703f3c0c9f1bc90600f43006f4433f44002882400301106f44cef023300f18f3df1c6f456f463,0xf4636f46cabb8181330e130400220e030f4303300f4503030f470e1f1d00db3db3dbe05002f5e8e0f482e00010440770044f49337811800200204407f49f4977,0xf03f3370044f477e003f6c0050408020e950e0700307d17800140ecdc3dc3dcdc6dc00288220010110f5ff5f0e1f3bf3fb4f1ef1e3f1e36f1ec1b481816f3a0e,879617927835421]) s38_cfg s38_l_5 s38_n_5 rfl (by decide +kernel)
def s38_d_6:List (List Nat):=(s38_d_6_0 ++ s38_d_6_1)
theorem s38_l_6:LN true s38_T 6 s38_d_6:=(LNa s38_l_6_0 s38_l_6_1)
def s38_x_6:=t16 s38_d_6
set_option maxHeartbeats 0 in
theorem s38_n_6:95=s38_d_6.length:=by decide +kernel
def s38_d_7:List (List Nat):=[[y0,y2,y4,yq,y1,y3],[yH,y0,y2,y4,y1,y3],[y0,yI,y2,y4,y1,y3],[y0,y2,y4,y1,yf,y3],[ym,y0,y2,y4,y1,y3],[y0H,y0,y2,y4,y1,y3],[y0,yb,y2,y4,y1,y3],[y0,y2,y4,y1,y3,y0X],[yz,y0,y2,y4,y1,y3],[y2y,y0,y2,y4,y1,y3],[y0,y2,y4,y1,yt,y3],[yS,y0,y2,y4,y1,y3],[y0,y2,y4,y1,y3,yQ],[y0a,y0,y2,y4,y1,y3],[y0,y2,y4,yx,y1,y3],[y0,y2,y4,y1,y3,y05],[y1Q,y0,y2,y4,y1,y3],[yw,y0,y2,y4,y1,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_7:LN true s38_T 7 s38_d_7:=lSF (nl:=95) (nx:=s38_x_6) (dH s38_P 1264 110 [0x1c31e121e0c321c31e29c3b5c3b5c3c3b5c3c3b5212112e21e821c521121b821e0c61e0c71e061e0511c8d0cdce181e08112e01e181e081e081e081e0b01e121,0x12b0e722112121e521212121cad5d6d13b7393b739b7b711b7323b723e1b7b73b7b73c1d2bc22f01f02f03d7382f042a1e036f21535f22622112211f23c1d211,0xf051f0612f07f0823f242f252f263f273f091e5c4c400c4c41c40101190c4e101e3f2301e3011010011201021101100bc10e260105010bcbe909bcbcc1d2b702,0xf28f29081201106050506bc11be1bebc1bc00be0bcbebcbc01e1c1d201e0f2a01f0a010f0b0f0cf2b0f0d10e21e19b01e1cbdd1e121e2211b71e15f2c1e16f2d,0x1cb1e53cb33cb3cbcb3cbcb31e9f2a1e93f0e3f0f06696de09de11b11b1de1de00b10655de05e00266f2ef4e08162a060f2f060f4f01e3f05001e05e001100f3,0x5f3210600f100061e5f4af34f4af345f4a44551dd1dd1e291b01e751ed21e021154451f501e2f331514559495d4556127f354812455f36455f541e0d411cf1,0xcfd41d4cfd4cf5d444551e1f061f0a1551e151f371f3814517f1154545f120119011dd1e002110112010f55010f390161e5f6000f160655f6001e200101e2510,0x10110e2bf11929a2bfbf00bf9bfbf090bf990bf9bfbf021c512af07f0800f0b1f13f56f14f3a010811f58f5901f37022a02adaaada0a200220f170e0f180605,0x5063c039393c0381e1f3bf3cadaa2e036f3d535f3f6c01132a3ac023c033c03c0c03c0c0321123f241f0cf2b1f301f38122ada22a2a2a3f1bf1c3f40f41df11,0xc22c2a2dfc2dfc25df445c25df4945c2921b812af251f0d15f3214515f5c1148112a2a22522757655f42445e0f5d45455f432e00679097f1f0811017f4575506,0xf47060f5e022f1f11f152f15a2f1f00f150677f1f02112f260010617f110200a02752250600f480d33d33bb3d3306396b03d36f6d0930030635d30bbc8cabb0,0x6616f6e0130030550026f6f620630f1703f1b05f425060550660f6150506b9e17b9b97b900b90b944505b90905597d0d57f2700f0e0f1044505f70010551700f,0x1c04407205027f710f61505050650554509490f004501410f72420f734502056055f003f00373f00330030f0044507cdd6730030440300304540f4805050f1d5,0x669096ba0661016f74026f750662055066bae1b4babab4ba00ba0655ba0b4ced1b4f0900f0f0655f120b40f180f40f41055006050f1d5]) s38_cfg s38_l_6 s38_n_6 rfl (by decide +kernel)
def s38_x_7:=t16 s38_d_7
theorem s38_n_7:18=s38_d_7.length:=rfl
def s38_d_8:List (List Nat):=[[y0,y2,y4,y1,y3]]
set_option maxHeartbeats 0 in
theorem s38_l_8:LN true s38_T 8 s38_d_8:=lSF (nl:=18) (nx:=s38_x_7) (dH s38_P 42 80 [0xccb0ddb0ab0ccb0ccb0ccb0ccccb0ccccb0ac5b8ac6c7c8d0cdcecad5ad6ad1ac1ad2f01f02f03d7]) s38_cfg s38_l_7 s38_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_L:Lw true s38_R s38_T 9:=lSr s38_B s38_l_8 (by decide +kernel)

def s39_T:=0x18b818b818b818b8
def s39_R:List Nat:=[0,1,2,3]
def s39_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s39_B:bOK s39_T s39_R s39_E=true:=by decide +kernel
def s39_Z:List SD:=[(65280,5,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem s39_Z_ok:∀ s∈s39_Z,SP true s39_R s39_T s:=zC (mS (w:=8) s39_B s11_B s11_L (by decide +kernel)) (zN)
def s39_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s39_t:Tb:=(s39_C.map (mC true s39_Z),[],[[]],[3,4,5,7,11,12],[0,1,2,6,8,9,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s39_tp:TP true s39_R s39_T s39_t:=mTP (cG s39_Z_ok (by decide +kernel)) (by decide +kernel)
def s39_PM:List Nat:=[8,16,32,128,2048,4096]
def s39_QM:List Nat:=[1,2,4,64,256,512,1024,8192,16384,32768]
def s39_C16:=t16 s39_t.cuts
def s39_K16:=t16 (s39_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s39_cfg:DC true s39_R s39_T s39_E s39_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s39_PM s39_QM s39_C16 s39_K16:=mDC s39_B s39_tp (by decide +kernel)
def s39_P:List (List Nat):=[[0]]
def s39_d_5:List (List Nat):=[[y0,y2,y4,y1]]
set_option maxHeartbeats 0 in
theorem s39_l_5:LN true s39_T 5 s39_d_5:=lSF (nl:=0) (nx:=[]) (dH s39_P 2 5 [61344]) s39_cfg (LN0 true s39_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_L:Lw true s39_R s39_T 6:=lSr s39_B s39_l_5 (by decide +kernel)

def s40_T:=0x6ac06ac06ac06ac
def s40_R:List Nat:=[0,1,2,3]
def s40_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s40_B:bOK s40_T s40_R s40_E=true:=by decide +kernel
def s40_Z:List SD:=[(65280,4,[0,1,2],false),(3855,4,[1,0,3],false),(13107,4,[0,2,3],false),(52428,3,[3,2,0],true),(43690,4,[1,2,3],false),(255,3,[0,1,2],false),(52275,5,[0,2,1],false)]
set_option maxHeartbeats 0 in
theorem s40_Z_ok:∀ s∈s40_Z,SP true s40_R s40_T s:=zC (mS (w:=8) s40_B s9_B s9_L (by decide +kernel)) (zC (mS (w:=0) s40_B s25_B s25_L (by decide +kernel)) (zC (mS (w:=0) s40_B s23_B s23_L (by decide +kernel)) (zC (mS (w:=2) s40_B s3_B s3_L (by decide +kernel)) (zC (mS (w:=1) s40_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=0) s40_B s3_B s3_L (by decide +kernel)) (zC (mEq (src:=1) (dst:=3) s40_B s11_B s11_L (by decide +kernel)) (zN)))))))
def s40_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,0,2),(1,1,2)]),(1,[(0,1,2)]),(2,[(0,0,2),(0,0,1)]),(3,[]),(0,[(2,0,2)]),(4,[]),(1,[(2,1,2)]),(2,[(2,0,1),(2,0,2)]),(2,[(2,0,1)]),(4,[(2,0,1)]),(0,[(2,0,2),(2,1,2)]),(0,[(1,0,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(2,[(0,0,2)]),(4,[(1,0,1)]),(2,[(2,0,2)]),(2,[(0,0,1)]),(5,[]),(2,[]),(1,[]),(0,[]),(6,[])]
def s40_t:Tb:=(s40_C.map (mC true s40_Z),[],[[]],[2,3,5,7,9,10],[0,1,4,6,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s40_tp:TP true s40_R s40_T s40_t:=mTP (cG s40_Z_ok (by decide +kernel)) (by decide +kernel)
def s40_PM:List Nat:=[4,8,32,128,512,1024]
def s40_QM:List Nat:=[1,2,16,64,256,2048,4096,8192,16384,32768]
def s40_C16:=t16 s40_t.cuts
def s40_K16:=t16 (s40_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s40_cfg:DC true s40_R s40_T s40_E s40_t 23 23 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s40_PM s40_QM s40_C16 s40_K16:=mDC s40_B s40_tp (by decide +kernel)
def s40_P:List (List Nat):=[[1,5,3,4,6,8,19,15,20,18,21,9,12,14,13,23],[24,25,27,16,26,28,31,0,2,11,17,29,30,32,33,34],[35,36,7,10,37,38,39,40,22]]
def s40_d_3:List (List Nat):=[[yg,yr,yH],[y0,y17,yq,y1],[yC,y0,y17,yq],[y0m,yC,y2,y4],[y0m,yC,y4,yq]]
set_option maxHeartbeats 0 in
theorem s40_l_3:LN true s40_T 3 s40_d_3:=lSF (nl:=0) (nx:=[]) (dH s40_P 6 10 [810608742589]) s40_cfg (LN0 true s40_T 2) rfl rfl (by decide +kernel)
def s40_x_3:=t16 s40_d_3
theorem s40_n_3:5=s40_d_3.length:=rfl
def s40_d_4:List (List Nat):=[[y0,y2,y4,y1p,y1],[yg,yr,y2,y4],[yr,yH,y0,y1],[y0,y2,y4,y17,y1],[yC,y0,y4,yq,y1],[yH,yC,y0,y4,y1],[yC,y0,y2,y0A,y4],[yC,y0,y2,y4,y17],[yC,y0,y2,y4,yq],[yC,y0,y4,yq],[yH,yC,y0,y4],[yg,y0,y2,y4,yq],[yg,y0,y4,yq],[yg,yH,y0,y4],[y0m,y0,y2,y4,y1],[y0m,y0,y4,yq,y1],[y0,y4,y2C,yq,y1],[y3q,y0,y2,y4,y1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_l_4:LN true s40_T 4 s40_d_4:=lSF (nl:=5) (nx:=s40_x_3) (dH s40_P 92 6 [0x203e11144c74b4520055b0e0c8b40beb50b500b10b3be0e0b60b91b2b14b60070e0b770b2b0b2b20b340e0b007b8b10b147474e0b8b30b84e0b04b405b9bf707,12042041]) s40_cfg s40_l_3 s40_n_3 rfl (by decide +kernel)
def s40_x_4:=t16 s40_d_4
theorem s40_n_4:18=s40_d_4.length:=rfl
def s40_d_5:List (List Nat):=[[y0f,y0,y2,y4,y1],[yr,y0,y2,y4,y1],[yC,y0,y2,y4,y1],[yC,y0,y2,y4],[yg,y0,y2,y4],[y0,y2,y4,yq,y1],[y0,y4,yq,y1],[yH,y0,y4,y1],[yS,y0,y2,y4,y1]]
set_option maxHeartbeats 0 in
theorem s40_l_5:LN true s40_T 5 s40_d_5:=lSF (nl:=18) (nx:=s40_x_4) (dH s40_P 221 19 [0x21220b42023292212112600522511933901101313b55858b63352250b99011001313a1b7bab2ab290a091a1b2c09b20c1901e100110e0bbc2b2c301a13a3b83a,0x341e5b514c4c5b8c646227e0c9221bbc4202660e062b12529232077807ca227b7c2b1b1c576e00b108cb2b125b056e085b35608b08b60bac3b0b3c6b00b30891,0x1cc522533009a880303]) s40_cfg s40_l_4 s40_n_4 rfl (by decide +kernel)
def s40_x_5:=t16 s40_d_5
theorem s40_n_5:9=s40_d_5.length:=rfl
def s40_d_6:List (List Nat):=[[y0,y2,y4,y1]]
set_option maxHeartbeats 0 in
theorem s40_l_6:LN true s40_T 6 s40_d_6:=lSF (nl:=9) (nx:=s40_x_5) (dH s40_P 28 38 [0x61b4181b51b6b91ab716bac06c186a6cd8a8bb]) s40_cfg s40_l_5 s40_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_L:Lw true s40_R s40_T 7:=lSr s40_B s40_l_6 (by decide +kernel)

def s41_T:=0x7acaeac07acaeac
def s41_R:List Nat:=[0,1,2,3,4]
def s41_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,1,9),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s41_B:bOK s41_T s41_R s41_E=true:=by decide +kernel
def s41_Z:List SD:=[(3425946675,6,[0,2,1,4],false),(4278255360,6,[0,1,2,4],false),(3422604288,3,[4,2,0],true),(572662306,4,[2,3,4],false),(255,3,[0,1,2],false),(252645135,7,[1,3,0,4],false),(4278190335,7,[0,1,2,3],false),(858993459,6,[0,3,4,2],false),(4294901760,7,[0,1,2,3],false),(2863289685,7,[0,1,2,3],false),(3435934515,7,[0,2,1,3],false)]
set_option maxHeartbeats 0 in
theorem s41_Z_ok:∀ s∈s41_Z,SP true s41_R s41_T s:=zC (mEq (src:=1) (dst:=3) s41_B s39_B s39_L (by decide +kernel)) (zC (mS (w:=8) s41_B s7_B s7_L (by decide +kernel)) (zC (mS (w:=10) s41_B s3_B s3_L (by decide +kernel)) (zC (mS (w:=1) s41_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=0) s41_B s3_B s3_L (by decide +kernel)) (zC (mS (w:=0) s41_B s26_B s26_L (by decide +kernel)) (zC (mEq (src:=3) (dst:=4) s41_B s29_B s29_L (by decide +kernel)) (zC (mS (w:=0) s41_B s22_B s22_L (by decide +kernel)) (zC (mS (w:=16) s41_B s29_B s29_L (by decide +kernel)) (zC (mEq (src:=0) (dst:=4) s41_B s40_B s40_L (by decide +kernel)) (zC (mEq (src:=1) (dst:=4) s41_B s35_B s35_L (by decide +kernel)) (zN)))))))))))
def s41_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,2,3),(2,0,4)]),(1,[]),(0,[(0,2,3)]),(2,[]),(3,[(0,1,2)]),(4,[]),(5,[(0,2,1),(1,4,0),(0,1,3)]),(6,[(2,1,3)]),(5,[(0,2,1),(0,1,3),(2,2,5)]),(5,[(3,0,1),(3,4,2),(0,1,3)]),(6,[(1,0,3)]),(7,[(0,1,2),(2,0,4)]),(3,[]),(5,[(1,2,0),(0,1,3)]),(6,[(1,0,1)]),(5,[(2,2,0),(0,1,3)]),(6,[(2,0,1)]),(5,[(0,2,1),(1,4,0)]),(8,[(0,0,3),(1,4,1)]),(5,[(0,2,1),(3,0,1)]),(5,[(0,2,1),(0,1,3)]),(9,[(0,3,0)]),(5,[(3,0,1),(3,4,2)]),(8,[(3,1,3),(3,4,0)]),(1,[(0,1,0)]),(5,[(3,0,1),(0,1,3)]),(7,[(0,1,2)]),(6,[(2,0,3)]),(5,[(0,1,3),(0,2,4)]),(8,[(3,0,3)]),(1,[(0,0,3)]),(5,[(0,1,3),(1,2,4)]),(5,[(0,1,3),(2,2,4)]),(10,[(0,3,2),(2,0,4)]),(1,[(2,0,3)]),(5,[(0,1,3),(1,0,4)]),(6,[(1,1,3)]),(5,[(1,2,0)]),(8,[(1,0,1)]),(5,[(2,2,0)]),(0,[]),(8,[(2,0,1)]),(5,[(0,2,1)]),(8,[(0,0,3)]),(5,[(3,2,1)]),(5,[(3,0,1)]),(8,[(3,1,3)]),(5,[(0,1,3)]),(10,[(0,3,2)]),(7,[]),(5,[]),(8,[])]
def s41_t:Tb:=(s41_C.map (mC true s41_Z),[],[[]],[2,3,5,7,9,10,11,13,15,18,19,21,23,24,25,26],[0,1,4,6,8,12,14,16,17,20,22,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s41_tp:TP true s41_R s41_T s41_t:=mTP (cG s41_Z_ok (by decide +kernel)) (by decide +kernel)
def s41_PM:List Nat:=[4,8,32,128,512,1024,2048,8192,32768,262144,524288,2097152,8388608,16777216,33554432,67108864]
def s41_QM:List Nat:=[1,2,16,64,256,4096,16384,65536,131072,1048576,4194304,134217728,268435456,536870912,1073741824,2147483648]
def s41_C16:=t16 s41_t.cuts
def s41_K16:=t16 (s41_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s41_cfg:DC true s41_R s41_T s41_E s41_t 52 52 65535 16 16 65536 (oL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,65535]) s41_PM s41_QM s41_C16 s41_K16:=mDC s41_B s41_tp (by decide +kernel)
def s41_P:List (List Nat):=[[1,3,4,5,12,2,0,6,13,7,29,37,18,32,20,26],[42,47,52,17,27,40,50,53,19,23,9,54,57,25,28,31],[39,49,51,8,10,15,55,56,58,60,45,11,14,16,21,22],[59,61,62,43,44,30,63,35,38,41,46,24,33,34,36,64],[48]]
def s41_d_4:List (List Nat):=[[y01,yC,y2,y4,y1w],[y01,y1P,y2,y4,yx]]
set_option maxHeartbeats 0 in
theorem s41_l_4:LN true s41_T 4 s41_d_4:=lSF (nl:=0) (nx:=[]) (dH s41_P 1 1 [6]) s41_cfg (LN0 true s41_T 3) rfl rfl (by decide +kernel)
def s41_x_4:=t16 s41_d_4
theorem s41_n_4:2=s41_d_4.length:=rfl
def s41_d_5:List (List Nat):=[[y0,y2,y3w,y4,yx],[y5Y,y0,y2,y4,yx,y1],[yC,y0,y2,y0A,y4,yx],[y0,y2,y0A,y4,yx],[y01,yC,y0,y2,y4,yx],[y01,yC,y2,y4,yx],[yC,y0,y2,y4,yx,y1w],[y1P,y0,y2,y4,yx],[y01,y0H,y0,y2,y4,yx],[y3x,y0,y2,y4,y1,y1w],[y01,y0,y2,y4,y1,y1w],[y5Z,y0,y2,y4,yx,y1]]
set_option maxHeartbeats 0 in
theorem s41_l_5:LN true s41_T 5 s41_d_5:=lSF (nl:=2) (nx:=s41_x_4) (dH s41_P 79 94 [0x56121353302621006612561759302e0007722c8332c8c8b73c83656b76600bfbfc92112bcbf25262bc632d0b7603]) s41_cfg s41_l_4 s41_n_4 rfl (by decide +kernel)
def s41_x_5:=t16 s41_d_5
theorem s41_n_5:12=s41_d_5.length:=rfl
def s41_d_6:List (List Nat):=[[y0,y2,y3w,y4,y1,y3],[y0,y2,y0e,y4,yx,y1],[y0f,y0,y2,y4,yx,y1],[yC,y0,y2,y0A,y4,y1,y3],[y0,y2,y0A,y4,y1,y3],[y0H,yC,y0,y2,y4,y3],[yC,y0,y2,y4,yx],[y1P,y0,y2,y4,y1,y3],[y0H,y0,y2,y4,yx],[y3x,y0,y2,y4,yx,y1],[y0,y2,y4,yx,y1,y60],[y01,y0,y2,y4,yx,y1],[y0,y2,y4,yx,y1,y1w]]
set_option maxHeartbeats 0 in
theorem s41_l_6:LN true s41_T 6 s41_d_6:=lSF (nl:=12) (nx:=s41_x_5) (dH s41_P 431 36 [0x102120105141531315531311313b71121e02121e1211718131bc511b70100518d11121e0212521215501001e0212112121e0cad21352302c041010255141531,0x71b81100531911b1cb1133422322300bd3e000233233bd4bd40e02c0cb3523b3b33b37339392e2772b32732d3ccc122b3b32b372cd233b3735520027d4d47200,0x33c9b1311334bed44f00bed5bebe65565d50e065c26556596552112bf2c2232ce221c22c215e02b463c2bf33b921523c3372233a23323dac3c3d63da3c33c33e,0x2e0c4232e03d32e1c42e1121c4c4722c4c9c9b92329020203321127b2b2722b9390b9003d0d0b2b23223cc3c1b93b2b2d7f01f02ceb2e1b9b9b41d6d7cd1db1,0x121b41315115e21dc711dcf0312110105e00]) s41_cfg s41_l_5 s41_n_5 rfl (by decide +kernel)
def s41_x_6:=t16 s41_d_6
theorem s41_n_6:13=s41_d_6.length:=rfl
def s41_d_7:List (List Nat):=[[y0,y2,y0e,y4,y1,y3],[y0f,y0,y2,y4,y1,y3],[yC,y0,y2,y4,y1,y3],[y2z,y0,y2,y4,y1,y3],[y0H,y0,y2,y4,y1,y3],[y0,y2,y4,yx,y1]]
set_option maxHeartbeats 0 in
theorem s41_l_7:LN true s41_T 7 s41_d_7:=lSF (nl:=13) (nx:=s41_x_6) (dH s41_P 389 2 [0x244142424e02424112424214421b0241e2212148144b0141b71010144dd144b114811b08b08b0ddbc1d1d1124414418241c5241ba1010141de241b124241424e,0x2424112424221c5241e22121ca11c5cac5cac5dec01d2d210e034cbcc3ba4438b5b53b5b880403d83b1393d84e1b8b84b54b80e3434b134b5b54b5b80e2c13b,0x1430e2b53b1b8300d8cd0e524242424244d92448040243b1293a2e14d92424040e2324224d92440e124230e13aa30e35ba4454bad50e058bacf5babd80405ba3,0xb1593df4114bd4cf40c10e134be341cf4cf1040e231410e13bebd300dfce0e2b4bcc0b48b6b68d6d7dbd30cd0e18b6b6b4b68b4f04b4f050e2ce8b68b60e2b60,144]) s41_cfg s41_l_6 s41_n_6 rfl (by decide +kernel)
def s41_x_7:=t16 s41_d_7
theorem s41_n_7:6=s41_d_7.length:=rfl
def s41_d_8:List (List Nat):=[[y0,y2,y4,y1,y3]]
set_option maxHeartbeats 0 in
theorem s41_l_8:LN true s41_T 8 s41_d_8:=lSF (nl:=6) (nx:=s41_x_7) (dH s41_P 44 73 [0xc6b7bcc6b0bbbbb0c000cbc7aac7b0bbbbc6bbb0c600ccc6aac7b000bbb0aabbc7c10ac70]) s41_cfg s41_l_7 s41_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_L:Lw true s41_R s41_T 9:=lSr s41_B s41_l_8 (by decide +kernel)

def s42_T:=0x3888a8803888a88
def s42_R:List Nat:=[0,1,2,3,4]
def s42_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,9,13),(3,1,9),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s42_B:bOK s42_T s42_R s42_E=true:=by decide +kernel
def s42_Z:List SD:=[(252645135,6,[0,3,4,1],false)]
set_option maxHeartbeats 0 in
theorem s42_Z_ok:∀ s∈s42_Z,SP true s42_R s42_T s:=zC (mS (w:=0) s42_B s22_B s22_L (by decide +kernel)) (zN)
def s42_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s42_t:Tb:=(s42_C.map (mC true s42_Z),[],[[]],[3,7,9,11,15,19,23,24,25],[0,1,2,4,5,6,8,10,12,13,14,16,17,18,20,21,22,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s42_tp:TP true s42_R s42_T s42_t:=mTP (cG s42_Z_ok (by decide +kernel)) (by decide +kernel)
def s42_PM:List Nat:=[8,128,512,2048,32768,524288,8388608,16777216,33554432]
def s42_QM:List Nat:=[1,2,4,16,32,64,256,1024,4096,8192,16384,65536,131072,262144,1048576,2097152,4194304,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s42_C16:=t16 s42_t.cuts
def s42_K16:=t16 (s42_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s42_cfg:DC true s42_R s42_T s42_E s42_t 1 1 8388607 9 23 8388608 (oL [70368752566273,0x80000100000200,2199023517696,16]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,134217727]) s42_PM s42_QM s42_C16 s42_K16:=mDC s42_B s42_tp (by decide +kernel)
def s42_P:List (List Nat):=[[0]]
def s42_d_6:List (List Nat):=[[y0,y2,y4,y1,y3]]
set_option maxHeartbeats 0 in
theorem s42_l_6:LN true s42_T 6 s42_d_6:=lSF (nl:=0) (nx:=[]) (dH s42_P 2 5 [61377]) s42_cfg (LN0 true s42_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_L:Lw true s42_R s42_T 7:=lSr s42_B s42_l_6 (by decide +kernel)

def s43_T:=0x8e008e008e008e0
def s43_R:List Nat:=[0,1,2,3]
def s43_E:List (Nat×Nat×Nat):=[(0,4,5),(1,4,6),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s43_B:bOK s43_T s43_R s43_E=true:=by decide +kernel
def s43_Z:List SD:=[(43690,4,[1,2,3],false),(52428,4,[0,2,3],false),(43605,4,[1,0,2],false),(52275,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem s43_Z_ok:∀ s∈s43_Z,SP true s43_R s43_T s:=zC (mS (w:=1) s43_B s15_B s15_L (by decide +kernel)) (zC (mS (w:=2) s43_B s15_B s15_L (by decide +kernel)) (zC (mEq (src:=0) (dst:=3) s43_B s23_B s23_L (by decide +kernel)) (zC (mEq (src:=1) (dst:=3) s43_B s23_B s23_L (by decide +kernel)) (zN))))
def s43_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s43_t:Tb:=(s43_C.map (mC true s43_Z),[],[[]],[5,6,7,11],[0,1,2,3,4,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s43_tp:TP true s43_R s43_T s43_t:=mTP (cG s43_Z_ok (by decide +kernel)) (by decide +kernel)
def s43_PM:List Nat:=[32,64,128,2048]
def s43_QM:List Nat:=[1,2,4,8,16,256,512,1024,4096,8192,16384,32768]
def s43_C16:=t16 s43_t.cuts
def s43_K16:=t16 (s43_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s43_cfg:DC true s43_R s43_T s43_E s43_t 4 4 4095 4 12 4096 68736258049 0xffffffffffff s43_PM s43_QM s43_C16 s43_K16:=mDC s43_B s43_tp (by decide +kernel)
def s43_P:List (List Nat):=[[0,1,6,4,5,2,3,7]]
def s43_d_3:List (List Nat):=[[y1M,y2,y4,y1],[y2A,y0,y4,y1],[yF,yS,y0,y2]]
set_option maxHeartbeats 0 in
theorem s43_l_3:LN true s43_T 3 s43_d_3:=lSF (nl:=0) (nx:=[]) (dH s43_P 0 0 []) s43_cfg (LN0 true s43_T 2) rfl rfl (by decide +kernel)
def s43_x_3:=t16 s43_d_3
theorem s43_n_3:3=s43_d_3.length:=rfl
def s43_d_4:List (List Nat):=[[y0,y2,y0n,y4,y1],[y0,y2,y4,y1,yt],[yF,y0,y2,y4,y1],[yS,y0,y2,y4,y1]]
set_option maxHeartbeats 0 in
theorem s43_l_4:LN true s43_T 4 s43_d_4:=lSF (nl:=3) (nx:=s43_x_3) (dH s43_P 10 10 [13225713954]) s43_cfg s43_l_3 s43_n_3 rfl (by decide +kernel)
def s43_x_4:=t16 s43_d_4
theorem s43_n_4:4=s43_d_4.length:=rfl
def s43_d_5:List (List Nat):=[[y0,y2,y4,y1]]
set_option maxHeartbeats 0 in
theorem s43_l_5:LN true s43_T 5 s43_d_5:=lSF (nl:=4) (nx:=s43_x_4) (dH s43_P 8 10 [62577259559]) s43_cfg s43_l_4 s43_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_L:Lw true s43_R s43_T 6:=lSr s43_B s43_l_5 (by decide +kernel)

def s44_T:=0x3e88b0003e88b0
def s44_R:List Nat:=[0,1,2,3,4]
def s44_E:List (Nat×Nat×Nat):=[(0,6,7),(1,4,6),(2,0,4),(3,3,11),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s44_B:bOK s44_T s44_R s44_E=true:=by decide +kernel
def s44_Z:List SD:=[(1431633920,4,[1,2,3],false),(202116108,4,[0,4,3],false),(16711935,7,[0,4,2,1],false),(65535,5,[0,1,2,3],false),(2863311530,7,[1,2,3,4],false),(2576980377,7,[0,2,3,4],false),(252645135,6,[0,1,4,3],false)]
set_option maxHeartbeats 0 in
theorem s44_Z_ok:∀ s∈s44_Z,SP true s44_R s44_T s:=zC (mS (w:=16) s44_B s9_B s9_L (by decide +kernel)) (zC (mS (w:=2) s44_B s15_B s15_L (by decide +kernel)) (zC (mS (w:=0) s44_B s27_B s27_L (by decide +kernel)) (zC (mS (w:=0) s44_B s20_B s20_L (by decide +kernel)) (zC (mS (w:=1) s44_B s29_B s29_L (by decide +kernel)) (zC (mEq (src:=0) (dst:=1) s44_B s40_B s40_L (by decide +kernel)) (zC (mS (w:=0) s44_B s43_B s43_L (by decide +kernel)) (zN)))))))
def s44_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(2,0,1)]),(2,[(0,3,1),(2,0,4)]),(3,[]),(4,[]),(4,[(0,0,3),(1,4,1)]),(1,[]),(2,[(0,3,1),(1,4,2)]),(2,[(0,3,1),(1,2,1)]),(2,[(2,3,1),(1,4,2)]),(2,[(2,3,1),(3,2,1)]),(2,[(1,2,1),(0,3,4)]),(4,[(3,1,3),(3,4,0)]),(2,[(3,2,1),(3,4,3)]),(4,[(1,0,1)]),(2,[(1,3,2)]),(2,[(2,3,2)]),(4,[(2,0,1)]),(4,[(0,0,3)]),(2,[(0,3,1)]),(5,[]),(2,[(1,3,1)]),(2,[(2,3,1)]),(2,[(3,3,1)]),(2,[(1,2,1)]),(2,[(3,2,1)]),(4,[(3,1,3)]),(6,[]),(2,[])]
def s44_t:Tb:=(s44_C.map (mC true s44_Z),[],[[]],[4,5,7,11,15,17,18,19,20,21],[0,1,2,3,6,8,9,10,12,13,14,16,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s44_tp:TP true s44_R s44_T s44_t:=mTP (cG s44_Z_ok (by decide +kernel)) (by decide +kernel)
def s44_PM:List Nat:=[16,32,128,2048,32768,131072,262144,524288,1048576,2097152]
def s44_QM:List Nat:=[1,2,4,8,64,256,512,1024,4096,8192,16384,65536,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s44_C16:=t16 s44_t.cuts
def s44_K16:=t16 (s44_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s44_cfg:DC true s44_R s44_T s44_E s44_t 29 29 4194303 10 22 4194304 (oL [17592190238721,0x4000010000040,72057611217801216,262144]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) s44_PM s44_QM s44_C16 s44_K16:=mDC s44_B s44_tp (by decide +kernel)
def s44_P:List (List Nat):=[[0,6,1,3,2,4,15,16,14,22,28,5,10,19,9,12],[24,25,27,8,11,13,17,23,7,31,21,33,29,30,32,34],[35,18,20,26,36]]
def s44_d_6:List (List Nat):=[[y2x,y2,y4,y1,y3],[y0,y2,y4,y18,y1,y3],[y0,yb,y2,y4,y1,yQ],[y0,y2,y4,y1I,y1,y3],[yz,y0a,y0,y2,y4,y1],[y0,y1J,y2,y4,y1,y3],[y0,y0W,y2,y4,y1,y3]]
set_option maxHeartbeats 0 in
theorem s44_l_6:LN true s44_T 6 s44_d_6:=lSF (nl:=0) (nx:=[]) (dH s44_P 150 57 [0xed2e142420e12442440e230e2405053b011020233bd1334bdbd43002030e42e0002b81300b80e511323200b31004b3b340e220e0302002200b131b1b110e723,0x324b9b940e111b9100b9105051b43b43320024baba420031e0ba33ba1]) s44_cfg (LN0 true s44_T 5) rfl rfl (by decide +kernel)
def s44_x_6:=t16 s44_d_6
theorem s44_n_6:7=s44_d_6.length:=rfl
def s44_d_7:List (List Nat):=[[y0,y2,y4,yq,y1,y3],[yH,y0,y2,y4,y1,y3],[y0,yb,y2,y4,y1,y3],[y0,y2,y4,y1,y3,y0X],[yz,y0,y2,y4,y1,y3],[y2y,y0,y2,y4,y1,y3],[y0,y2,y4,y1,y3,yQ],[y0a,y0,y2,y4,y1,y3]]
set_option maxHeartbeats 0 in
theorem s44_l_7:LN true s44_T 7 s44_d_7:=lSF (nl:=7) (nx:=s44_x_6) (dH s44_P 458 56 [0x12212112102520158e5211212121e02121212211216211212114211624132010236e11025152021121e0421172413201023122121127e1bbe1212121e0212121,0x221721121217e1003535003c1330b00b00b00b00b0040300c60e13e0c23e01443b233443e01e141b24010e0334b2b21b2430be03340b20330ef10c70e452e112,0x11bf2010e33021bf2110e210e210e240e2bf0ea30e0c30e010e090e040ef301e1b319e010e21019919b30e2c00e290035230e223212321243bc23343e0020101,0x20bc0bc0e12e11212330e01021bc211200330030ef801e1b81b510be0e2c40e211b5b51b5b8010e330e340e2b50e23533003e013e0c50e0343b63e043e0010b,0x40b4010b40b10300c801e1b11b613300c031b6b61b6b1330e0103003]) s44_cfg s44_l_6 s44_n_6 rfl (by decide +kernel)
def s44_x_7:=t16 s44_d_7
theorem s44_n_7:8=s44_d_7.length:=rfl
def s44_d_8:List (List Nat):=[[y0,y2,y4,y1,y3]]
set_option maxHeartbeats 0 in
theorem s44_l_8:LN true s44_T 8 s44_d_8:=lSF (nl:=8) (nx:=s44_x_7) (dH s44_P 28 42 [0x5edb7c1c2b76aa6bec3c0c46aab7a6b7c5b7c96a6a]) s44_cfg s44_l_7 s44_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_L:Lw true s44_R s44_T 9:=lSr s44_B s44_l_8 (by decide +kernel)

def stop_T:=0x4c7f00334caa00a0
def stop_R:List Nat:=[0,1,2,3,4,5]
def stop_E:List (Nat×Nat×Nat):=[(0,4,5),(1,24,26),(2,1,5),(3,5,13),(4,1,17),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B:bOK stop_T stop_R stop_E=true:=by decide +kernel
def stop_Z:List SD:=[(0xc0c00000c0c00000,4,[3,5,0],false),(0xaaaaaaaaaaaaaaaa,8,[4,1,5,3,2],false),(252641280,3,[1,0,3],false),(0xffff00000000ffff,7,[4,1,3,0,2],false),(3435921408,4,[0,3,2],false),(730144440490,3,[2,5,1],false),(0x5050505000000000,3,[3,1,4],true),(0x505050505050505,5,[4,1,5,3],false),(0xf000f000f000f,4,[4,5,0,1],false),(0xcc000000cc0000,4,[0,5,2],false),(0xff00ff00ff00ff,8,[4,0,2,5,1],false),(0xaaaa000000000000,3,[2,3,1],true),(0xf0f00000f0f00000,7,[1,5,3,0],false),(3435973836,6,[4,0,2,3],false),(0xff0000ffff0000ff,8,[1,5,3,0,2],false),(0xaa00aa00aa00aa,5,[4,2,5,1],false),(0xcc33cc33cc33cc33,7,[4,5,0,2,1],false),(2290649224,3,[4,2,3],false),(0xa0a0a0a00000000,3,[3,1,4],true),(0xcc00cc00cc00cc,6,[4,0,2,5],false),(0xf0f0f0f0f0f0f0f,7,[4,1,5,0,3],false),(0xf0f0f0f00f0f0f0f,9,[4,1,3,2,0],false),(0x5050000050500000,3,[1,5,3],false),(3233857728,4,[4,0,3],false),(0x88008800880088,3,[4,2,5],false),(0xcccc3333cccc3333,9,[1,5,3,0,2],false),(0xcccccccc33333333,7,[4,1,3,0,2],false),(0xc000c000c000c0,4,[4,0,5],false),(0xc3c3c3c3c3c3c3c3,9,[4,1,5,3,0],false)]
set_option maxHeartbeats 0 in
theorem stop_Z_ok:∀ s∈stop_Z,SP true stop_R stop_T s:=zC (mS (w:=22) stop_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=1) stop_B s18_B s18_L (by decide +kernel)) (zC (mS (w:=16) stop_B s3_B s3_L (by decide +kernel)) (zC (mEq (src:=4) (dst:=5) stop_B s19_B s19_L (by decide +kernel)) (zC (mS (w:=18) stop_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=1) stop_B s5_B s5_L (by decide +kernel)) (zC (mS (w:=36) stop_B s5_B s5_L (by decide +kernel)) (zC (mS (w:=0) stop_B s20_B s20_L (by decide +kernel)) (zC (mS (w:=0) stop_B s21_B s21_L (by decide +kernel)) (zC (mS (w:=18) stop_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=0) stop_B s28_B s28_L (by decide +kernel)) (zC (mS (w:=49) stop_B s3_B s3_L (by decide +kernel)) (zC (mS (w:=20) stop_B s29_B s29_L (by decide +kernel)) (zC (mS (w:=2) stop_B s22_B s22_L (by decide +kernel)) (zC (mEq (src:=3) (dst:=4) stop_B s30_B s30_L (by decide +kernel)) (zC (mS (w:=1) stop_B s8_B s8_L (by decide +kernel)) (zC (mEq (src:=1) (dst:=3) stop_B s31_B s31_L (by decide +kernel)) (zC (mS (w:=3) stop_B s5_B s5_L (by decide +kernel)) (zC (mS (w:=33) stop_B s5_B s5_L (by decide +kernel)) (zC (mS (w:=2) stop_B s22_B s22_L (by decide +kernel)) (zC (mS (w:=0) stop_B s32_B s32_L (by decide +kernel)) (zC (mEq (src:=2) (dst:=5) stop_B s38_B s38_L (by decide +kernel)) (zC (mS (w:=20) stop_B s3_B s3_L (by decide +kernel)) (zC (mS (w:=6) stop_B s15_B s15_L (by decide +kernel)) (zC (mS (w:=3) stop_B s5_B s5_L (by decide +kernel)) (zC (mEq (src:=1) (dst:=4) stop_B s41_B s41_L (by decide +kernel)) (zC (mEq (src:=1) (dst:=5) stop_B s42_B s42_L (by decide +kernel)) (zC (mS (w:=6) stop_B s15_B s15_L (by decide +kernel)) (zC (mEq (src:=1) (dst:=2) stop_B s44_B s44_L (by decide +kernel)) (zN)))))))))))))))))))))))))))))
def stop_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,0,1)]),(1,[(3,4,1),(1,4,0),(1,1,3),(1,3,2),(3,5,8)]),(1,[(3,4,0),(1,3,2),(1,4,6),(0,1,6),(3,8,7)]),(2,[]),(3,[(0,3,4),(0,1,0),(1,6,2)]),(4,[(0,0,2)]),(1,[(1,3,2),(3,3,2)]),(5,[]),(6,[]),(1,[(3,4,0),(1,3,2),(3,3,2)]),(7,[(1,3,2)]),(7,[(0,1,0)]),(8,[]),(1,[(3,4,1),(1,4,0),(1,1,3),(1,3,2)]),(1,[(3,4,1),(1,4,0),(0,1,2),(1,7,3)]),(1,[(3,4,1),(1,4,0),(3,1,2),(3,7,6)]),(9,[(0,0,2)]),(1,[(3,4,1),(1,4,0),(1,3,2),(3,5,7)]),(1,[(3,4,1),(1,4,2),(0,1,2),(1,7,3)]),(1,[(3,4,1),(1,1,3),(1,3,2),(3,5,7)]),(10,[(0,1,2),(3,5,0),(1,5,3),(2,1,3)]),(11,[]),(10,[(0,1,2),(1,5,0),(3,5,3),(0,4,3)]),(12,[(3,2,1),(1,4,3)]),(7,[(3,3,2)]),(13,[(0,1,2),(3,4,0)]),(1,[(3,4,0),(1,4,2),(0,1,2),(1,7,3)]),(10,[(0,1,2),(3,5,0),(1,5,3),(0,4,3)]),(12,[(1,3,1),(0,0,1),(1,5,2)]),(14,[(0,3,4),(0,0,2),(0,0,1),(1,7,2)]),(10,[(0,1,2),(0,1,0),(1,6,3),(0,4,3)]),(1,[(1,1,3),(1,3,2)]),(1,[(0,1,2),(1,5,3)]),(13,[(0,1,2),(1,1,3)]),(10,[(0,1,2),(2,1,3)]),(10,[(0,1,2),(2,1,3),(0,4,3)]),(13,[(0,1,2),(2,1,3)]),(10,[(0,1,2),(2,1,3),(3,6,4)]),(1,[(1,3,2),(0,1,5)]),(15,[(0,3,2)]),(1,[(1,0,2),(0,1,0),(0,1,2),(1,7,3)]),(3,[(0,1,0),(1,5,2)]),(4,[]),(12,[(0,0,1),(1,4,2),(0,0,5)]),(1,[(1,3,2),(0,1,5),(1,6,3)]),(12,[(1,2,1),(0,0,4),(1,5,2)]),(1,[(1,1,3),(1,3,2),(0,1,6)]),(16,[(1,4,1)]),(9,[]),(17,[]),(18,[]),(1,[(1,3,2),(3,1,5),(2,5,6)]),(1,[(3,4,1),(1,5,3),(1,3,2)]),(19,[(0,1,2)]),(13,[(0,1,2)]),(1,[(3,4,1),(1,1,3),(1,3,2)]),(20,[(1,1,4),(1,4,2)]),(1,[(3,4,1),(0,1,2),(1,6,3)]),(12,[(3,3,0),(0,0,1),(1,5,2)]),(21,[(0,1,3),(1,5,2),(1,2,3)]),(22,[]),(12,[(1,3,2),(0,4,0)]),(20,[(3,4,0),(3,5,1)]),(12,[(2,3,1),(1,4,2)]),(7,[]),(10,[(0,1,2),(3,5,0),(2,1,3)]),(1,[(3,4,0),(1,1,3),(1,3,2)]),(1,[(3,4,0),(0,1,2),(1,6,3)]),(12,[(0,0,1),(1,4,2)]),(19,[(0,1,2),(3,4,0)]),(10,[(0,1,2),(3,5,0),(0,4,3)]),(12,[(2,3,1),(1,4,2),(1,2,1)]),(21,[(1,2,3),(0,1,5),(1,6,2)]),(10,[(0,1,2),(3,5,3),(0,4,3)]),(1,[(3,4,1),(1,5,3),(1,4,0)]),(12,[(3,3,0)]),(1,[(3,4,1),(1,5,2),(1,4,0)]),(1,[(3,4,1),(1,5,2),(3,3,6)]),(1,[(3,4,1),(1,4,0),(2,1,3)]),(1,[(3,4,1),(1,4,0),(0,1,2)]),(1,[(3,4,1),(1,4,0),(1,3,2)]),(1,[(3,4,1),(1,4,2),(0,1,2)]),(1,[(3,4,1),(1,3,2),(3,5,6)]),(12,[(1,3,2)]),(12,[(1,3,2),(0,3,0)]),(20,[(1,1,4)]),(10,[(0,1,2),(3,5,0),(1,5,3)]),(15,[]),(10,[(0,1,2),(1,5,3)]),(23,[]),(10,[(0,1,2),(3,5,3),(2,1,3)]),(10,[(0,1,2),(1,5,3),(2,1,3)]),(10,[(0,1,2),(1,5,3),(0,4,6)]),(10,[(0,1,2),(1,5,0),(1,1,3)]),(15,[(1,1,0)]),(10,[(0,1,2),(1,5,0),(2,1,3)]),(1,[(1,4,0),(1,1,3),(1,3,2)]),(1,[(1,4,0),(0,1,2),(1,6,3)]),(10,[(0,1,2),(1,5,0),(3,5,3)]),(10,[(0,1,2),(1,5,0),(0,4,3)]),(12,[(1,2,1)]),(12,[(0,3,0)]),(12,[(1,3,1)]),(12,[(3,2,1)]),(12,[(3,3,0),(1,3,1)]),(12,[(0,3,0),(1,2,1)]),(1,[(3,4,0),(3,5,2),(1,4,2)]),(1,[(3,4,0),(1,4,2),(0,1,2)]),(1,[(3,4,0),(0,1,2),(1,4,6)]),(1,[(1,4,2),(0,1,2),(1,6,3)]),(10,[(0,1,2),(1,5,3),(0,4,3)]),(12,[(2,2,3)]),(14,[(0,3,4),(0,0,2),(0,0,1)]),(14,[(0,3,4),(0,0,1),(1,6,2)]),(10,[(0,1,2),(0,4,3)]),(10,[(0,1,2),(0,1,0),(1,6,3)]),(12,[(1,3,1),(3,2,4)]),(14,[(0,3,4),(1,2,1)]),(14,[(0,3,4),(1,0,2),(1,2,1)]),(10,[(0,1,2),(0,1,0),(0,4,3)]),(1,[(3,3,2),(1,5,4)]),(1,[(1,0,2),(3,3,2)]),(24,[]),(19,[(0,1,2),(2,1,3)]),(16,[(0,2,3),(1,4,1)]),(1,[(0,1,0),(0,1,2),(1,6,3)]),(16,[(0,2,3)]),(12,[(3,0,1),(1,4,3)]),(1,[(1,3,2),(3,1,5)]),(10,[(0,1,2),(0,4,3),(2,1,6)]),(16,[(2,2,3),(1,4,1)]),(10,[(2,1,2),(0,4,3)]),(14,[(0,0,2),(0,0,1),(1,6,2)]),(1,[(1,0,2),(0,1,0),(0,1,2)]),(1,[(1,0,2),(0,1,2),(1,6,3)]),(10,[(0,1,0),(1,5,3),(0,4,3)]),(10,[(0,1,0),(1,5,3),(0,4,6)]),(10,[(0,1,0),(3,5,3),(0,4,3)]),(13,[(2,1,3)]),(10,[(2,1,3),(0,4,3)]),(13,[(0,1,3)]),(21,[(1,1,2),(1,2,3),(0,1,6)]),(16,[(0,4,0)]),(10,[(0,4,3),(0,5,0)]),(12,[(1,2,1),(0,0,4)]),(10,[(0,4,3),(2,2,5),(3,6,0)]),(10,[(0,4,3),(3,5,0),(3,6,2)]),(10,[(0,4,3),(3,5,0)]),(10,[(0,1,3),(0,4,3)]),(19,[(3,3,2),(3,4,0)]),(19,[(3,3,0),(3,4,2)]),(10,[(0,4,3),(2,0,3)]),(10,[(2,1,3),(3,5,4)]),(19,[]),(13,[]),(14,[(2,1,2)]),(14,[(1,2,1)]),(20,[(1,4,2)]),(20,[(3,4,2)]),(10,[(0,1,4),(2,5,3)]),(10,[(0,1,4),(2,1,3)]),(1,[(3,3,0),(3,5,1)]),(1,[(3,4,1),(1,5,3)]),(12,[(3,3,0),(1,4,2)]),(1,[(3,4,1),(1,5,2)]),(12,[(3,3,0),(2,3,2)]),(12,[(3,3,0),(2,3,1)]),(1,[(3,4,1),(2,1,3)]),(12,[(3,3,0),(2,0,2)]),(20,[(2,1,4)]),(1,[(3,4,1),(0,1,2)]),(1,[(3,4,1),(1,3,2)]),(12,[(3,3,0),(1,2,1)]),(21,[(0,1,3),(1,2,3)]),(20,[(0,1,0)]),(1,[(3,4,0),(3,5,1)]),(25,[(0,3,4),(3,5,0)]),(20,[(3,4,0)]),(1,[(3,4,0),(1,5,2)]),(1,[(3,4,0),(3,5,2)]),(12,[(2,3,2)]),(10,[(0,1,2),(3,5,0)]),(12,[(2,3,1)]),(12,[(1,0,2)]),(12,[(2,0,2)]),(1,[(3,4,0),(2,1,3)]),(12,[(0,0,1)]),(1,[(3,4,0),(0,1,2)]),(12,[(3,0,1)]),(1,[(3,4,0),(1,3,2)]),(1,[(3,4,0),(3,3,2)]),(12,[(2,3,2),(1,4,1)]),(12,[(2,3,1),(1,2,1)]),(21,[(1,1,2),(1,2,3)]),(21,[(0,1,3),(1,5,2)]),(10,[(0,1,2),(3,5,3)]),(21,[(1,2,3),(0,1,5)]),(12,[(1,2,1),(3,0,4)]),(12,[(1,2,1),(2,3,4)]),(25,[(0,3,4),(0,3,0)]),(16,[(2,2,3)]),(1,[(3,4,1),(2,5,3)]),(20,[(3,1,0)]),(12,[(3,3,0),(1,3,2)]),(1,[(3,4,1),(1,4,3)]),(1,[(3,4,1),(1,4,0)]),(1,[(3,4,1),(1,4,2)]),(1,[(3,4,1),(1,1,3)]),(1,[(3,4,1),(3,3,2)]),(1,[(1,4,3),(3,4,0)]),(10,[(0,1,2),(0,1,0)]),(14,[(0,3,4),(2,3,1)]),(1,[(1,4,3),(0,1,5)]),(12,[(1,3,2),(2,0,4)]),(10,[(0,1,2),(1,5,0)]),(1,[(1,4,0),(2,1,3)]),(1,[(1,4,0),(0,1,2)]),(1,[(1,4,0),(1,3,2)]),(1,[(1,4,0),(3,3,2)]),(1,[(3,4,0),(1,4,2)]),(12,[]),(1,[(3,4,0),(1,1,3)]),(1,[(1,4,2),(0,1,2)]),(1,[(1,4,2),(0,1,5)]),(14,[(0,3,4)]),(14,[(0,3,4),(0,0,2)]),(14,[(0,3,4),(0,0,1)]),(3,[(0,3,4)]),(1,[(1,1,3),(3,4,5)]),(1,[(0,1,0),(0,1,2)]),(1,[(0,1,0),(3,1,2)]),(1,[(0,1,2),(1,4,5)]),(1,[(0,1,2),(1,3,2)]),(1,[(3,1,2),(1,5,4)]),(1,[(3,3,0),(1,5,4)]),(12,[(0,2,0)]),(1,[(2,0,2),(3,5,1)]),(12,[(0,0,1),(1,2,1)]),(19,[(2,1,2)]),(26,[]),(14,[(0,0,2),(0,0,1)]),(14,[(0,0,1),(1,5,2)]),(10,[(0,4,3)]),(1,[(3,0,1),(1,5,3)]),(1,[(3,0,1),(3,3,2)]),(10,[(0,1,0),(1,5,3)]),(1,[(1,0,2),(0,1,0)]),(1,[(1,0,2),(0,1,2)]),(1,[(1,0,2),(0,1,5)]),(16,[]),(1,[(1,0,2),(3,3,5)]),(10,[(0,1,0),(2,1,3)]),(14,[(1,0,2),(1,2,1)]),(10,[(0,1,0),(3,5,3)]),(10,[(0,1,0),(0,4,3)]),(1,[(3,3,2),(1,5,0)]),(10,[(2,1,3),(0,1,3)]),(19,[(2,1,3)]),(27,[]),(12,[(0,0,1),(0,2,0)]),(20,[(1,3,4)]),(19,[(0,1,3)]),(10,[(0,4,3),(0,2,3)]),(14,[(1,2,1),(0,0,5)]),(10,[(0,4,3),(0,0,3)]),(10,[(0,4,3),(0,1,5)]),(10,[(0,4,3),(2,1,5)]),(10,[(0,4,3),(0,2,5)]),(10,[(0,4,3),(2,2,5)]),(21,[(1,2,3),(3,1,5)]),(21,[(1,2,3),(3,2,3)]),(12,[(1,2,1),(3,2,1)]),(12,[(2,0,2),(2,4,1)]),(10,[(2,0,3),(3,5,4)]),(10,[(0,2,3),(2,1,5)]),(12,[(1,2,1),(2,0,4)]),(1,[(1,1,3)]),(14,[]),(1,[(0,1,0)]),(20,[]),(3,[]),(1,[(3,1,0)]),(25,[(2,0,3)]),(1,[(1,1,2)]),(1,[(3,3,0)]),(1,[(1,3,2)]),(1,[(3,3,2)]),(1,[(2,0,2)]),(21,[(1,1,3)]),(1,[(3,4,1)]),(10,[(0,1,2)]),(21,[(1,2,3)]),(21,[(2,2,3)]),(1,[(3,4,0)]),(21,[(2,1,2)]),(1,[(2,1,3)]),(21,[(0,1,3)]),(1,[(0,1,2)]),(12,[(1,0,1)]),(12,[(2,0,1)]),(21,[(2,1,3)]),(25,[(0,3,4)]),(21,[(3,2,3)]),(1,[(1,4,1)]),(1,[(1,4,3)]),(1,[(1,4,0)]),(1,[(1,4,2)]),(1,[(3,4,2)]),(1,[(2,1,2)]),(1,[(3,1,2)]),(1,[(0,0,2)]),(10,[(2,1,2)]),(25,[(2,3,4)]),(10,[(2,1,3)]),(10,[(0,1,0)]),(14,[(0,0,2)]),(14,[(0,0,1)]),(25,[(0,3,0)]),(1,[(3,0,1)]),(1,[(1,0,3)]),(1,[(1,0,2)]),(10,[(0,1,3)]),(12,[(2,3,1),(3,4,0)]),(14,[(2,3,1)]),(12,[(2,3,0)]),(12,[(0,2,3)]),(21,[(1,3,4)]),(1,[(2,4,3),(3,5,1)]),(10,[(0,2,3)]),(12,[(2,2,1)]),(10,[(2,0,3)]),(10,[(0,0,3)]),(10,[(3,3,2)]),(1,[]),(25,[]),(21,[]),(10,[]),(1,[(0,1,4)]),(28,[]),(1,[(2,4,3)]),(1,[(0,4,2)])]
def stop_t:Tb:=(stop_C.map (mC true stop_Z),[],[[]],[5,7,17,19,21,23,26,27,30,32,33,36,37,48,49,50,51,52,53,54,58,59,62],[0,1,2,3,4,6,8,9,10,11,12,13,14,15,16,18,20,22,24,25,28,29,31,34,35,38,39,40,41,42,43,44,45,46,47,55,56,57,60,61,63])
set_option maxHeartbeats 0 in
theorem stop_tp:TP true stop_R stop_T stop_t:=mTP (cG stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM:List Nat:=[32,128,131072,524288,2097152,8388608,67108864,134217728,1073741824,4294967296,8589934592,68719476736,137438953472,281474976710656,562949953421312,0x4000000000000,0x8000000000000,4503599627370496,9007199254740992,0x40000000000000,0x400000000000000,0x800000000000000,0x4000000000000000]
def stop_QM:List Nat:=[1,2,4,8,16,64,256,512,1024,2048,4096,8192,16384,32768,65536,262144,1048576,4194304,16777216,33554432,268435456,536870912,2147483648,17179869184,34359738368,274877906944,549755813888,1099511627776,2199023255552,4398046511104,8796093022208,17592186044416,35184372088832,70368744177664,0x800000000000,0x80000000000000,72057594037927936,0x200000000000000,0x1000000000000000,0x2000000000000000,0x8000000000000000]
def stop_C16:=t16 stop_t.cuts
def stop_K16:=t16 (stop_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem stop_cfg:DC true stop_R stop_T stop_E stop_t 341 341 2199023255551 23 41 2199023255552 (oL [2199023255553,4194304,17592186044424,33554432,0x800000000040,268435456,0x4000000000200,2147483648,9007199254745088,17179869184,72057594037960704,137438953472,0x800000000040000,1099511627776,2097152,4]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,8796093022207]) stop_PM stop_QM stop_C16 stop_K16:=mDC stop_B stop_tp (by decide +kernel)
def stop_P:List (List Nat):=[[8,3,7,0,42,5,21,64,6,48,16,53,89,153,49,34],[23,54,75,154,50,100,10,12,87,220,24,32,38,25,144,60],[138,31,35,103,279,276,47,69,68,36,114,45,285,44,157,33],[182,83,290,11,140,181,286,122,258,63,39,333,184,61,158,180],[238,242,336,102,143,175,257,155,37,88,101,313,56,65,123,169],[128,131,152,85,43,210,346,344,86,183,314,156,197,214,351,367],[277,341,350,348,362,403,411,162,297,345,352,20,46,115,224,249],[261,347,353,366,387,388,41,147,177,239,278,349,359,368,423,424],[662,186,196,284,295,342,343,389,395,400,405,456,132,139,168,235],[241,358,361,363,371,380,390,391,393,394,397,398,402,406,417,428],[429,52,443,91,450,592,679,174,205,245,321,357,365,370,373,379],[381,382,383,386,396,414,416,418,419,70,422,452,561,575,188,355],[369,372,375,377,28,392,401,407,410,413,415,420,421,425,430,436],[451,471,472,473,475,476,477,494,510,514,608,680,195,280,311,330],[356,360,364,374,384,385,404,408,409,442,90,95,454,455,464,469],[478,484,501,505,511,548,117,558,591,601,628,653,683,730,176,199],[251,252,291,354,376,378,399,412,426,72,432]]
def stop_d_2:List (List Nat):=[[y1R,y6,y9]]
set_option maxHeartbeats 0 in
theorem stop_l_2:LN true stop_T 2 stop_d_2:=lSF (nl:=0) (nx:=[]) (dH stop_P 1 1 [3]) stop_cfg (LN0 true stop_T 1) rfl rfl (by decide +kernel)
def stop_x_2:=t16 stop_d_2
theorem stop_n_2:1=stop_d_2.length:=rfl
def stop_d_3:List (List Nat):=[[y2I,y0,yf,y7],[y0,y06,y9,yi],[y61,y0,y9,y5],[y2J,y0,y9,yk],[y1S,ya,y0,y9],[y6,yb,y9,yM],[yZ,y6,yb,y9],[y1T,y6,yb,y9],[y6,yu,y9,yp],[y6,yu,y9,yM],[y1U,y6,y9,y3],[y1R,y6,y8,y1],[y6,y1g,y9,y7],[y1R,y0,y4,y9]]
set_option maxHeartbeats 0 in
theorem stop_l_3:LN true stop_T 3 stop_d_3:=lSF (nl:=1) (nx:=stop_x_2) (dH stop_P 6 12 [69433312833318]) stop_cfg stop_l_2 stop_n_2 rfl (by decide +kernel)
def stop_x_3:=t16 stop_d_3
theorem stop_n_3:14=stop_d_3.length:=rfl
def stop_d_4_0:List (List Nat):=[[y0,y06,y4,y9,y3],[y2J,y0,y4,y9,y5],[yd,y0,y9,yi,y0B],[yd,y0,y9,y3,yD],[yg,yd,y9,yi,y5],[yd,y2,yo,yi,y7],[yT,y0,yf,yi,y7],[y0,y06,yf,yi,y7],[yl,yd,yf,yi,y7],[yd,y0,y9,yi,y7],[yT,y0,y9,yi,y5],[y0,y1V,y9,yi,y5],[yO,yd,y9,yi,y5],[y0,y06,yh,y1,yi],[y2I,y0,y2,y1,y5],[y2I,y0,y2,y1,y7],[y0,y06,y8,y1,yi],[yg,yd,y9,y3,yk],[yT,y0,y9,y3,yk],[y0,y1V,y9,y3,yk],[yO,yd,y9,y3,yk],[y6,y0,y06,y9,y3],[yl,yd,yf,y3,yD],[y2J,y6,y0,y9,y5],[yO,yd,y0u,y3,y5],[yg,ya,y2,y0u,y5],[ya,y0,y2,y9,yD],[yP,y0,y2,y9,yi],[yP,y0,y8,y9,yi],[yT,y0,y9,yi,y7],[ye,ya,y0C,y1,yk],[ya,y0,y2K,y1,yk],[yg,ya,y2,y9,yk],[yO,ya,y2,y9,yk],[ya,y0,y8,y9,yk],[y3y,ya,y0,y8,y1],[ya,y2,y1,yo,y3z],[y1W,ya,y2,yo,y7],[yl,ya,y2,yf,yD],[ya,y0,y00,yf,y7],[yO,ya,y2,y0u,y5],[ya,y0,y00,y9,y5],[ya,y0,y8,y9,yD],[y1S,ya,y0,y8,y1],[ya,y0,y00,y9,y7],[y6,yb,y04,y9,y5],[y6,yb,yh,y1,yM],[y6,y2,y9,y3,yM],[y6,yc,yb,y9,yp],[y6,yb,y1,y9,yp],[y6,yb,y9,yp],[y1X,y6,yb,y1,yp],[yZ,y6,yb,yh,y1],[y6,yb,y8,y1,yp],[yZ,y6,yb,y2,y7],[yZ,y6,y2,y9,y3],[y6,y8,y9,y3,yp],[y6,y2,y0k,y9,yp],[y1T,y6,y2,y9,y3],[y6,yu,y8,y1,yp],[y3A,y6,y8,y1,y3],[y6,yb,yf,y7,yM],[y6,yc,yb,y9,y7],[y6,yb,y9,y1Y,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_0:LN true stop_T 4 stop_d_4_0:=lSF (nl:=14) (nx:=stop_x_3) (dH stop_P 39 111 [0x3fd001f26f4af4af4bf4af26f4af1c3f4af1cf4af2efd002f2ef1be1f361e1fd0045f1bf28f361f36fd004fd0043f28fd0043f1bf1b3f1b]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_1:List (List Nat):=[[y6,yc,yu,y9,y5],[y6,yb,y8,y1,yM],[y6,y8,y9,y3,yM],[y6,yu,y8,y1,yM],[y1U,y6,y8,y1,y3],[y6,yc,yu,y9,y7],[y6,y8,y3B,y3,y7],[y6,y1Z,y8,y1,y5],[y6,y1Z,y8,y1,y7],[y3C,y0,yb,y9,y5],[y0,y20,y9,y3,y5],[y6,y1g,y8,y1,y5],[yT,y0,y9,y3,yD],[y1S,y6,y0,y9,y3],[yP,y0,y00,y9,y3],[y6,y1h,y9,y3,y7],[y6,y1g,y8,y1,y7],[y3D,y1i,y6,y3,y7],[y0,y20,y9,y3,y7],[y0,yb,y4,y9,yM],[yZ,y0,yb,y4,y9],[y1T,y0,yb,y4,y9],[y0,yu,y4,y9,yp],[y0,yu,y4,y9,yM],[y1U,y0,y4,y9,y3],[y1R,y0,y8,y4,y1],[y0,y1g,y4,y9,y7],[y3E,y0,yu,y4,y7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_1:LN true stop_T 4 stop_d_4_1:=lSF (nl:=14) (nx:=stop_x_3) (dH stop_P 27 77 [0xfd004f1bf27f23f2ff273f23f2733fd00433f2ef37f37f1bf36f28fd004f27fc8f23f2ffc8f37]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4:List (List Nat):=(stop_d_4_0 ++ stop_d_4_1)
theorem stop_l_4:LN true stop_T 4 stop_d_4:=(LNa stop_l_4_0 stop_l_4_1)
def stop_x_4:=t16 stop_d_4
set_option maxHeartbeats 0 in
theorem stop_n_4:92=stop_d_4.length:=by decide +kernel
def stop_d_5_0:List (List Nat):=[[y21,y0,y8,y4,y9,y3],[yd,y0,y4,y9,y3,y0B],[yg,yd,y4,y9,y3,y5],[yd,y2,y4,yo,y3,y7],[yT,y0,y4,yf,y3,y7],[y0,y06,y4,yf,y3,y7],[yl,yd,y4,yf,y3,y7],[yd,y0,y4,y9,y3,y7],[yT,y0,y4,y9,y3,y5],[y0,y1V,y4,y9,y3,y5],[yO,yd,y4,y9,y3,y5],[y0,y06,yh,y4,y1,y3],[y0,y06,y8,y4,y1,y3],[y0,y2,y4,y9,y3,yD],[ya,y0,y2,y4,y1j,y7],[ye,ya,y0C,y4,y1,y5],[ya,y0,y2K,y4,y1,y5],[yg,ya,y2,y4,y9,y5],[ya,y2,y4,yo,y7],[yl,ya,y2,y4,yf,y7],[ya,y0,y8,y4,yf,y7],[ya,y0,y2,y4,y9,y7],[yO,ya,y2,y4,y9,y5],[ya,y0,y8,y4,y9,y5],[ya,y0,y8,y4,y9,y7],[yP,y0,y2,y4,y9,y3],[y0,y00,y4,yf,y3,y7],[y0,y00,y4,y9,y3,y5],[yP,y0,y8,y4,y9,y3],[y0,y00,y4,y9,y3,y7],[yT,y0,y4,y9,y3,y7],[ym,yd,y0,yU,yi,y5],[yd,y0,y2,yU,yi,y7],[y6,y2,yU,y04,y3,y5],[y6,yc,y2,yU,y3,y7],[y6,y2,yo,yU,y3,y5],[ye,y6,y2,yU,y3,y7],[yl,y6,y2,yU,y3,y7],[y6,y0,y8,yU,y3,y7],[y07,yc,y2,y1,y5,yk],[ye,y07,y2,y1,y3,yk],[y07,y6,y2,y1,y5,yp],[ye,y1x,y2,y1,y3,yk],[yd,y0,yh,y1,yi,y0B],[yd,y6,y0,y9,y3,y0B],[yg,yd,yh,yn,y3,y5],[ye,yd,y2,y1,y3,yD],[yd,y0,yn,y9,y3,y5],[yd,y0,yh,y1,y3,yD],[yd,y2,y1,yi,y5,y0D],[yg,yd,yh,y1,yi,y5],[yd,y2,y1,yo,yi,y5],[ye,ym,yd,y1,yi,y5],[ye,yd,y2,y1,yi,y7],[yd,y0,yf,yi,y7],[yd,y0,y1,y9,yi,y5],[yd,y0,y9,yi,y5],[yd,y0,yh,y1,yi,y7],[yd,y0,y3F,y1,y5],[yT,y0,y2,y1,yi,y5],[y0,y06,y2,y1,yi,y5],[yd,y0,y8,y1,yi,y5],[yT,y0,y2,y1,yi,y7],[y0,y06,y2,y1,yi,y7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0:LN true stop_T 5 stop_d_5_0:=lSF (nl:=92) (nx:=stop_x_4) (dH stop_P 86 57 [0x382f26f26f4af26f2630fd00900bb0e03e2f26351d851f4bf4b3050f1c5f1cf2ef1bf1b5bc3e0f36f2833fd00df40f273fd00ef2ef271f23f2f11f4b1fd00ef3,0x71e1f273fc8f2711fd00fa11a13fd011f84fc813f36fd011fa5f28f70]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1:List (List Nat):=[[yl,yd,y2,y1,yi,y7],[yd,y0,y8,y1,yi,y7],[yg,yd,yh,y1,y3,yk],[yd,y2,y1,yo,y3,yk],[ye,ym,yd,y1,y3,yk],[ye,y0E,yd,y2,y1,y3],[yd,y0,y1,y9,y3,yk],[yd,y0,y9,y3,yk],[yd,y0,y8,y1,y3,yk],[y0E,yd,y0,y2,y3,y7],[yg,yd,y6,y9,y3,y5],[yd,y6,yc,yf,y3,y7],[yd,y6,y2,yo,y3,y7],[yT,y6,y0,yf,y3,y7],[y6,y0,y06,yf,y3,y7],[yd,y0,yf,y3,y7,yD],[yl,yd,y6,yf,y3,y7],[yd,y6,y0,y9,y3,y7],[yT,y6,y0,y9,y3,y5],[y6,y0,y1V,y9,y3,y5],[yd,y0,y9,y0u,y3,y5],[yO,yd,y6,y9,y3,y5],[y6,y0,y06,yh,y1,y3],[y6,y0,y06,y8,y1,y3],[yl,yd,y2,y1,y3,yD],[yd,y0,y8,y1,y3,yD],[y0h,yc,y2,y1,yn,y5],[ya,y2,y1,yn,y5,yp],[ya,y0,y0I,y1,yn,y5],[ya,y19,y0,y2,y1,yD],[y0F,yg,ya,y2,yn,y5],[yg,ya,yh,y2,yn,y5],[y1a,yg,ya,y2,yn,y5],[ye,ya,y2,y1,yn,yD],[ye,ya,y2,y1,yD],[ye,y1a,ya,y2,y1,yn],[ya,y0,y2,yn,y9,y5],[ya,y0,y2,y1,y0u,y5],[ya,y0,yh,y2,y1,yD],[ya,y0,y0P,y1,yn,y5],[yg,y6,y2,y0u,y3,y5],[yg,y6,y0C,yn,y3,y5],[yg,y0o,y2,yn,y3,y5],[ye,yP,y2,y1,yn,y3],[ye,y0o,y2,y1,yn,y3],[y6,y0,y2,y9,y3,yD],[yg,y6,y2,y9,yi,y5],[y6,y2,yo,yi,y7],[yP,y0,y2,yf,yi,y7],[yl,y6,y2,yf,yi,y7],[y6,y0,y8,yf,yi,y7],[y6,y0,y2,y9,yi,y7],[y0Q,y0,y2,y1,yi,y5],[y0Q,y0,y2,y9,yi,y5],[yO,y6,y2,y9,yi,y5],[y6,y0,y8,y9,yi,y5],[yP,y0,yh,y2,y1,yi],[yT,y0,y8,y1,yi,y5],[yP,y0,y8,y2,y1,yi],[yP,y0,y8,y1,yi],[yT,y0,y8,y1,yi,y7],[y6,y0,y8,y9,yi,y7],[y6,y0,y2,y1j,y3,y7],[y0h,y6,y2,y1,y04,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1:LN true stop_T 5 stop_d_5_1:=lSF (nl:=92) (nx:=stop_x_4) (dH stop_P 135 40 [0xf1bf40f70f27f56fd012f56f1c1f41fa61131fd012f571e1f1c1a1f2ef5623f1bf363f28fd0132f293f58f1cf40f58f29f27f1cf23f415f2ffa6fa75f71f1cf7,0x1f37f575fc8f29af70f29f58af1ca0e220f38bc201f300e0110e0f24f380f240f382f1cf243f2e0f1b060e13f36f423f40f36f27f423e0f233f37f230f420f23,0xf42fd01600606006f85fd0160f70f72f72f853a]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2:List (List Nat):=[[y0h,y6,yc,y2,y1,y7],[ya,y2,y1,y0p,y5,yk],[ya,y2,y1,yo,y3,yk],[ye,ya,yb,y2,y1,yk],[ye,yw,ya,y2,y1,yk],[yZ,ya,y6,y2,y1,y5],[ya,y6,yc,y2,yf,y7],[ya,y6,y2,yo,y3,y7],[ye,ya,y1y,y2,y1,y5],[y07,y0,y2,y1,y0R,yk],[ye,y07,ya,y2,y1,yk],[ya,y6,y0,y2,y1j,y7],[ya,y0,y0C,y1,y5,yk],[y62,ya,y6,y0C,y1,y5],[ye,ya,y6,y0C,y1,y5],[ye,y0J,ya,y2,y1,yk],[ya,y0,y0I,y2,y1,yk],[ya,y0,y0I,y1,yk],[y22,ya,y0,y2,y1,yk],[ya,y0,y0I,y63,y1,y5],[ya,y0,y2,y1,y2L,yk],[ya,y6,y0,y2K,y1,y5],[yg,ya,yh,y2,y1,yk],[ya,y2,y1,yo,y5,yk],[ya,y2,y1,yo,yk],[ye,ym,ya,y2,y1,yk],[ye,y0E,ya,y2,y1],[ya,y0,y2,y1,y9,yk],[ya,y0,y2,y9,yk],[yN,y0E,ya,y0,y2,y1],[ya,y0,y8,y2,y1,yk],[ya,y0,y8,y1,yk],[y0E,ya,y0,y2,y7],[yg,ya,y2,y0Z,y1,y5],[yg,ya,y6,y2,y9,y5],[y1W,ya,y2,y1,yo,y5],[ya,y6,y2,yo,y7],[ye,ya,y0o,y2,y1],[ya,y0,y2,yf,y7,yD],[yl,ya,y6,y2,yf,y7],[ya,y6,y0,y8,yf,y7],[ya,y6,y0,y2,y9,y7],[ya,y0,y2,y0Z,y1,y7],[ya,y0,y2,y9,y0u,y5],[yO,ya,y6,y2,y9,y5],[ya,y6,y0,y8,y9,y5],[ya,y0,y2,y00,y1,y5],[ya,y0,y8,y00,y1,y5],[ya,y23,y0,y2,y1,yD],[yl,ya,y2,y1,yD],[ya,y0,y8,y2,y1,yD],[ya,y0,y8,y1,yD],[ya,y0,y2,y00,y1,y7],[ya,y0,y8,y00,y1,y7],[ya,y6,y0,y8,y9,y7],[ya,y0o,y0G,y2,y1],[yg,y6,y2,y9,y3,yk],[yg,y6,y2,y24,y3,y5],[y0Q,y0,y2,y9,y3,yk],[yO,y6,y2,y9,y3,yk],[y6,y0,y8,y9,y3,yk],[y6,y0,y2,y24,y3,y7],[yT,y0,y8,y1,y3,yk],[y3y,y6,y0,y8,y1,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2:LN true stop_T 5 stop_d_5_2:=lSF (nl:=92) (nx:=stop_x_4) (dH stop_P 156 59 [0xa2031b5bf02360f59f59c2f591e0601101010f861f860f730e1f30e11011fd01af730c20f241e2fd01afa811f87c2f24101c2066060e0f87c20fc90fd01b1e10,0xe1f38f38f73f88fca600fca0e1f30f3001f74f24f74f5af24c2f75f24f75fa8f76f870f760e3f30f74f3000f3000f24fd01b066060e0f77fd01bfa90fd01b0f5,0xa0faa0faaf77c201f30f30f56f73f89f413f89f57fa8f41f870af41afc9]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3:List (List Nat):=[[y6,y2,yo,y2M,y3],[y6,y2,y0p,y9,y3,y5],[yg,y6,yb,y9,y3,y5],[yg,y0Q,y6,y2,y3,y5],[yg,y6,y2,y0K,y3,y5],[y6,yb,yh,y1,y04,y5],[y6,yb,y2,y1,y5,yM],[y6,y2,y04,y9,y3,y5],[y6,yh,y2,y1,y3,yM],[y6,yc,yb,yh,y1,yp],[y6,yc,yb,y0L,y1,y5],[y6,yc,y2,y9,y3,yp],[ym,y6,yb,y1,y5,yp],[y6,yb,yh,y1,yp],[y6,yb,y0L,y1,y5,yp],[y6,yb,y2,y1,yp,y7],[yZ,y6,yb,y2,y1,y5],[y6,y2,y1,y9,y3,yp],[y6,y2,y9,y3,yp],[y1X,y6,y2,y1,y3,yp],[yZ,y6,yh,y2,y1,y3],[yN,yZ,y6,y2,y1,y3],[y6,y8,y2,y1,y3,yp],[y6,y8,y1,y3,yp],[yZ,y6,y2,y3,y7],[y6,yc,yb,yf,y7],[y6,y2,yf,y3,y7,yM],[y6,yc,y8,yf,y3,y7],[y6,yc,y2,y9,y3,y7],[y6,yc,y2,yf,yK,y7],[y6,yc,yb,y1,y9,y5],[y6,yc,yb,y9,y5],[y6,yc,yb,yh,y1,y7],[y6,y25,yb,y1,y5],[y6,yc,yb,y8,y1,y5],[y6,yb,y2,y1,y7,yM],[y6,yc,yb,y8,y1,y7],[y3G,y6,y2,y1,y3,y5],[y6,y2,y9,y1Y,y3,y5],[y6,yc,y8,y9,y3,y5],[y6,yc,y2,y0k,y9,y5],[y6,yc,yu,y8,y1,y5],[y6,y8,y2,y1,y3,yM],[y6,y8,y1,y3,yM],[y6,yc,y8,y9,y3,y7],[y6,yc,yu,y8,y1,y7],[ye,y6,y2,y02,y3,y7],[y6,y2,y1,yo,y3,y3z],[y1W,y6,y2,yo,y3,y7],[y6,yb,y2,yo,y3,y7],[y6,y8,y2,yo,y3,y7],[y6,y8,yo,y3,y7],[yE,y6,yo,y3,y7],[y6,y2,y1k,yo,y3,y7],[y6,y2,y1,yo,y3,y3H],[y6,y8,y26,y1,y3,y5],[y6,y8,y26,y1,y3,y7],[ye,y6,y8,y9,y3,y7],[yl,y6,yb,yf,y3,y7],[y6,y0,yb,y9,y3,y7],[yl,y6,y2,yf,y3,yD],[y6,y0,y0P,yf,y3,y7],[yl,yP,y6,y2,yf,y3],[yP,y6,y0,y2,y9,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3:LN true stop_T 5 stop_d_5_3:=lSF (nl:=92) (nx:=stop_x_4) (dH stop_P 188 24 [0xfd01df78f39f39f78f3af3af39f4cf4c1e3f5bf5c1e0f8af39f5d15f5ef4df5df4d50f5bf3af791e3f5f551f5c11f601f3afcbf8af79f5d15f5e60e1f5f5f4,0xe60f8b0fd01e00f4d60e13e02f6123323f2a3f61f3ac62f3af2a3c62f78fd01df5bf2a1131e1fabfd01df4c1f5c11f4f533f2a3f395f2aae01f5e1f61f62f4df,0x62af2afabc0f3af5ff4fc0f60f4f6f4ef4ff3afd01ef6260e1f8cfd01efac6fad0fd01e0e0f8cf8d36facaf8df88fcad4b4d400f2bc7d40d406d4d40e1fccd4f,0x2bf8ef2b52f2a3f58f743f42]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4:List (List Nat):=[[yl,y6,yL,yf,y3,y7],[yl,y6,y2,y02,y3,y7],[y6,y2,yf,y27,y3,y7],[yl,y6,y8,yf,y3,y7],[yl,y6,y2,y9,y3,y7],[y6,y0,y00,yf,y3,y7],[y08,y6,y8,yf,y3,y7],[yO,y6,y2,y9,y3,y7],[y28,y6,y2,yf,y3,y7],[y3I,y0,y2,yf,y3,y7],[y6,y0,y0l,yf,y3,y7],[y6,y0,y2,y0K,y3,y7],[yl,y6,y2,y0t,y3,y7],[y6,y0,y8,y0t,y3,y7],[yw,y6,y0,yb,y9,y5],[yO,y6,yb,y9,y3,y5],[y6,y0,yu,y9,y3,y5],[y0v,y6,y0,yb,y9,y5],[y10,y6,y0c,y1,y3,y5],[yO,y6,y2,y0u,y3,y5],[yO,y0Q,y6,y2,y3,y5],[yO,y6,yL,y9,y3,y5],[y6,y2,y9,y3J,y3,y5],[yO,y6,y8,y9,y3,y5],[y6,y0,y00,y9,y3,y5],[y08,y6,y8,y9,y3,y5],[yG,y6,y0,y9,y3,y5],[y3K,y6,y2,y9,y3,y5],[y3C,y0,y2,y9,y3,y5],[y6,y8,y1h,y1,y3,y5],[yl,y6,y8,y9,y3,y5],[yl,yj,y6,y8,y3],[y1i,y6,y1,y3,y5],[y6,y8,y29,y1,y3,y5],[y0,y20,y8,y1,y3,y5],[yT,y0,y8,y1,y3,yD],[y6,y0,y8,y9,y3,yD],[y1S,y6,y0,y8,y1,y3],[y6,y0,y0P,y24,y3,y7],[yP,y0,y8,y00,y1,y3],[yP,y6,y0,y8,y9,y3],[y6,y2a,yo,y3,y7],[y6,yL,y2,yo,y3,y7],[y6,yL,yo,y3,y7],[yl,y6,yL,y02,y3,y7],[y6,y8,y1h,y1,y3,y7],[yl,y6,y8,y9,y3,y7],[y1i,y6,y1,y3,y7],[y08,y6,y2,y9,y3,y7],[y6,y0,y00,y9,y3,y7],[y6,y0,y8,y64,y3,y7],[yT,y6,y0,y9,y3,y7],[y6,y8,y29,y1,y3,y7],[y08,y6,y8,y9,y3,y7],[yO,y6,y8,y9,y3,y7],[y6,y0,yu,y9,y3,y7],[yG,y6,y0,y9,y3,y7],[y6,y0,y8,y2b,y3,y7],[y0,y20,y8,y1,y3,y7],[y6,y0,y8,y9,y3,y7],[y6,y0,y0l,y0K,y3,y7],[yr,y0,y8,y9,y3,y7],[yg,yc,yb,y4,y9,y5],[y0,yb,y4,y04,y9,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4:LN true stop_T 5 stop_d_5_4:=lSF (nl:=92) (nx:=stop_x_4) (dH stop_P 109 101 [0xceced4ced4cef5ace32fd01d5fd01df4ff7afd01d5f71f75d4cef76f8f3f7ad40f7bd4d4ce0ce0d4c7ce0e4ce0f8f0af63f63f77f7cafa96f7c0f7d3f7df850d,0x400d4600b4ce00cef0d00cecef90d4f2bf91d4f90f2bcee0c10e1ce0cefaaf7d3f29f72f63cedfcecef8d3f430f4333f78f44]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_5:List (List Nat):=[[y0,yb,yh,y4,y1,yM],[y0,y2,y4,y9,y3,yM],[yc,y0,yb,y4,y9,yp],[y0,yb,y4,y1,y9,yp],[y0,yb,y4,y9,yp],[y1X,y0,yb,y4,y1,yp],[yZ,y0,yb,yh,y4,y1],[y0,yb,y8,y4,y1,yp],[yZ,y0,yb,y2,y4,y7],[yZ,y0,y2,y4,y9,y3],[y0,y8,y4,y9,y3,yp],[y0,y2,y4,y0k,y9,yp],[y1T,y0,y2,y4,y9,y3],[y0,yu,y8,y4,y1,yp],[y3A,y0,y8,y4,y1,y3],[yc,yb,y2,y4,yo,y7],[y0,yb,y4,yf,y7,yM],[yl,yc,yb,y4,yf,y7],[yc,y0,yb,y4,y9,y7],[y11,y0,y2,y4,y9,y3],[y0,yb,y4,y9,y1Y,y5],[yO,yc,yb,y4,y9,y5],[yc,y0,yu,y4,y9,y5],[y0,yb,y8,y4,y1,yM],[y0,y8,y4,y9,y3,yM],[y0,yu,y8,y4,y1,yM],[y1U,y0,y8,y4,y1,y3],[y11,y0,y8,y4,y9,y3],[yc,y0,yu,y4,y9,y7],[yw,y0,yb,y4,y02,y5],[y0,yb,y4,y02,y3,y7],[y0,y8,y4,y3B,y3,y7],[y0,y1Z,y8,y4,y1,y5],[y0,y1Z,y8,y4,y1,y7],[y0,yu,y4,y9,y3,y7],[y0v,y0,yb,y4,y9,y7],[yR,y0,yb,y4,y9,y7],[y65,y0,y8,y4,y3,y7],[y66,y0,y8,y4,y3,y7],[y0,y8,y12,y4,yf,y7],[y67,y0,y8,y4,y3,y7],[y0,y0w,y8,yf,y3,y7],[y0,y2,y4,y9,y1z,y7],[y0,y2,y1A,y9,y3,y7],[y3L,y0,yb,y4,y9,y5],[yG,y0,yu,y4,y9,y5],[y0,yu,y4,y9,y3,y68],[y3M,y0,yb,y4,y9,y5],[yG,y0,yb,y4,y9,y7],[y0,y8,y12,y4,y9,y5],[y0,y0w,y8,y9,y3,y5],[yG,y0,y0w,y9,y3,y5],[yG,y0,y4,y0k,y9,y5],[y0,y8,y4,y9,y1z,y5],[y0,y8,y1A,y9,y3,y5],[y0v,y0,yu,y4,y9,y5],[y0,y69,y4,y9,y3,y5],[y6a,y0,y2,y9,y3,y5],[y0,y1g,y8,y4,y1,y5],[yJ,y0,yu,y4,y9,y7],[yR,y0,yu,y4,y9,y5],[yG,y0,y4,y9,yK,y5],[y0,yu,y8,y4,y1l,y7],[y1B,y0,yu,y4,y1,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_5:LN true stop_T 5 stop_d_5_5:=lSF (nl:=92) (nx:=stop_x_4) (dH stop_P 77 72 [0xf39f44f3af443f4cf5bf44f92fd0281f5cf891f3b433f44fcdf8af5df92f5ef893f4df79f92f5ff3bf60f3bfcbfcdf4ef3bf8bf61f443f44f2a3fabf44f3bf4f,0xf62f44f8cf64f65facf93f64fadf65f64f8d3f2bfccf8e3e8f193e1f19f7bf3b3e0f3b53]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_6:List (List Nat):=[[y0,y2N,y4,y02,y3,y7],[y2O,y0,y4,y02,y3,y7],[y0,y1h,y4,y9,y3,y7],[y0,y1g,y8,y4,y1,y7],[y3D,y1i,y0,y4,y3,y7],[y0,y2,y12,y4,y9,y7],[y0,y0w,y2,y9,y3,y7],[y0,y8,y12,y4,y9,y7],[y6b,y0,y8,y4,y9,y3],[yG,y0,yu,y4,y9,y7],[y0v,y0,yu,y4,y9,y7],[yR,y0,yu,y4,y9,y7],[y0,y0w,y8,y9,y3,y7],[yG,y0,y0w,y9,y3,y7],[yG,y0,y4,y0k,y9,y7],[yG,y0,y4,y9,yK,y7],[y0,y8,y4,y9,y1z,y7],[y0,y8,y1A,y9,y3,y7],[y3E,y1B,y0,y4,y3,y7],[y1B,y0,yu,y4,y1,y7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_6:LN true stop_T 5 stop_d_5_6:=lSF (nl:=92) (nx:=stop_x_4) (dH stop_P 19 39 [0xf90fd1af3f91fd1afd23e0d033d033d03e3d0d0]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5:List (List Nat):=((stop_d_5_0 ++ (stop_d_5_1 ++ stop_d_5_2)) ++ ((stop_d_5_3 ++ stop_d_5_4) ++ (stop_d_5_5 ++ stop_d_5_6)))
theorem stop_l_5:LN true stop_T 5 stop_d_5:=(LNa (LNa stop_l_5_0 (LNa stop_l_5_1 stop_l_5_2)) (LNa (LNa stop_l_5_3 stop_l_5_4) (LNa stop_l_5_5 stop_l_5_6)))
def stop_x_5:=t16 stop_d_5
set_option maxHeartbeats 0 in
theorem stop_n_5:404=stop_d_5.length:=by decide +kernel
def stop_d_6_0:List (List Nat):=[[y0,y8,y4,y0g,y3,y7],[y0,y2,y4,y2P,y0g,y3,y7],[y0,y2,y4,y3N,y0g,y3,y7],[y0,y2,y4,y0g,yK,y3,y7],[ye,y0x,y2,y4,y1,y3,y7],[y0x,y0,y8,y4,y1,y3,y5],[y6c,y0,y2,y4,y1,y3,y7],[yl,y0x,y2,y4,y1,y3,y7],[y0x,y0,y8,y4,y1,y3,y7],[y3O,y0,y2,y4,y3,y7],[y0,y2,y4,y3P,y3,y7],[yy,y2,y4,yo,y3,y7],[ye,yy,y0c,y4,y1,y3,y5],[y0,yL,y4,y1,y3,y7],[y21,y0,y8,y4,y1,y3],[yy,y0,y8,y4,y9,y3,y7],[ym,yd,y0,y4,yU,y3,y5],[yd,y0,y2,y4,yU,y3,y7],[y0,y2,y4,yU,y3,y5,y7],[y0,y2,y4,yU,y3,y7],[yd,y0,yh,y4,y1,y3,y0B],[yd,y2,y4,y1,y3,y5,y0D],[yg,yd,yh,y4,y1,y3,y5],[yd,y2,y4,y1,yo,y3,y5],[ye,ym,yd,y4,y1,y3,y5],[ye,yd,y2,y4,y1,y3,y7],[yd,y0,y4,yf,y3,y7],[yd,y0,y4,y1,y9,y3,y5],[yd,y0,y4,y9,y3,y5],[yd,y0,yh,y4,y1,y3,y7],[yT,y0,y2,y4,y1,y3,y5],[y0,y06,y2,y4,y1,y3,y5],[yd,y0,y8,y4,y1,y3,y5],[yT,y0,y2,y4,y1,y3,y7],[y0,y06,y2,y4,y1,y3,y7],[yl,yd,y2,y4,y1,y3,y7],[yd,y0,y8,y4,y1,y3,y7],[y0,y1m,yh,y4,y1,y3,y5],[y0,y2,y4,yn,y9,y3,y5],[y0,y2,y4,y1,y0u,y3,y5],[y0,yh,y2,y4,y1,y3,yD],[y0,y0P,y4,y1,yn,y3,y5],[y07,y0,y2,y4,y1,y5,y0R],[ye,y07,ya,y2,y4,y1,y5],[y0J,y0h,y0,y2,y4,y1,y5],[ya,y0,y2,y4,y1,y1j,y5],[ya,y0h,y0,y2,y4,y1,y7],[ya,y0,y0C,y2,y4,y1,y5],[ya,y0,y0C,y4,y1,y5],[ye,y0J,ya,y2,y4,y1,y5],[ya,y0,y0I,y2,y4,y1,y5],[ya,y0,y0I,y4,y1,y5],[y3Q,ya,y0,y4,y1,y5],[y22,ya,y0,y2,y4,y1,y5],[ya,y0,y2,y4,y1,y2L,y5],[ya,y19,y0,y2,y4,y1,y7],[ya,y2,y4,y1,y5,y0D],[yg,ya,yh,y2,y4,y1,y5],[ya,y2,y4,y1,yo,y5],[ye,ym,ya,y2,y4,y1,y5],[ye,ya,y2,y4,y1,y7],[ye,yj,ya,y2,y4,y1],[ya,y0,y2,y4,yf,y7],[ya,y0,y2,y4,y1,y9,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0:LN true stop_T 6 stop_d_6_0:=lSF (nl:=404) (nx:=stop_x_5) (dH stop_P 352 72 [0xf31cb90e11b3bb0b932b3bb0b933130e3330031880e2b3003300a00c1f0d03bf0e130e24fd0330e0fd0330f26b3d2f31dff263f662311f66f6633cbb041f4a,0x2f4b8f1cf1c8b63b0bc3e0f2ef1bb03fd037f363e2f11f283c7fd039f4bfd03a1f28151f40f2711f4a11fd039fd039f2311fd03a1e2f2830f2ff2831123e122f,0x2f16c7413842f2e3e02132f1bf37f1c8f3606cbc7f37f280311fd03b101fd03b362c25515c2ac421f84af842e6fa522f02fd03e22c2fa50151e10b90110101e0,0x11c201e10b901101e0010110210202f70c20112200bb2e4002e302200bbf562de7de77dede700f120f410f12220f120e0f12f4100220e0bbc2c20e0bb001121,0x1bff12bf1e0011f121233f11c23fd042fa633f5733f11f293fd043f5620c20cd101f2912]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1:List (List Nat):=[[ya,y0,y2,y4,y9,y5],[ya,y0,yh,y2,y4,y1,y7],[y3R,y0,y2,y4,y1,y5],[ya,y0,y8,y2,y4,y1,y5],[ya,y0,y8,y4,y1,y5],[yE,ya,y0,y4,y1,y5],[yj,ya,y0,y2,y4,y7],[ya,y23,y0,y2,y4,y1,y7],[yl,ya,y2,y4,y1,y7],[ya,y0,y8,y2,y4,y1,y7],[ya,y0,y8,y4,y1,y7],[yE,ya,y0,y4,y1,y7],[yj,ya,y0G,y2,y4,y1],[yg,y6,y2,y4,y9,y3,y5],[y6,y2,y4,yo,y3,y7],[yP,y0,y2,y4,yf,y3,y7],[yl,y6,y2,y4,yf,y3,y7],[y6,y0,y8,y4,yf,y3,y7],[y6,y0,y2,y4,y9,y3,y7],[y0,y2,y0Z,y4,y1,y3,y7],[y0Q,y0,y2,y4,y1,y3,y5],[y0,y2,y4,y9,y0u,y3,y5],[y0Q,y0,y2,y4,y9,y3,y5],[yO,y6,y2,y4,y9,y3,y5],[y6,y0,y8,y4,y9,y3,y5],[yP,y0,yh,y2,y4,y1,y3],[y2Q,y0,y2,y4,y1,y5],[y0,y2,y00,y4,y1,y3,y5],[y0,y8,y00,y4,y1,y3,y5],[yT,y0,y8,y4,y1,y3,y5],[yP,y0,y8,y2,y4,y1,y3],[yP,y0,y8,y4,y1,y3],[y0,y2,y00,y4,y1,y3,y7],[y0,y8,y00,y4,y1,y3,y7],[yT,y0,y8,y4,y1,y3,y7],[y6,y0,y8,y4,y9,y3,y7],[yd,y0,y2,yU,yn,y3,y5],[yd,y0,y2,y1,yU,yi,y5],[ym,yd,y6,y0,yU,y3,y5],[yd,y6,y0,y2,yU,y3,y7],[y6,yc,y2,y1,yU,y3,y5],[ye,y6,y2,y1,yU,y3,y5],[yw,y6,y0,y2,yU,y3,y5],[y6,y0,y2,yU,y3,y5,y7],[y6,y0,y2,yU,y3,y7],[y0F,yd,y0,y2,y1,yi,y5],[y0F,y6,yc,y2,y1,y3,y5],[ye,y0F,y6,y2,y1,y3,y5],[y07,yd,y6,yc,y2,y1,y5],[y07,y0,y2,y1,y3,y5,yk],[y07,y6,yc,y2,y1,y5],[ye,y07,y6,y2,y1,y3,y5],[y0,y1x,y2,y1,y3,y5,yk],[ye,y6,y1x,y2,y1,y3,y5],[yd,y0,y2,y1,yi,y5,y0B],[yd,y0,y2,y1,y3,y0B,yk],[yd,y6,y0,yh,y1,y3,y0B],[y6d,y6,y0,y2,y1,y3,y5],[y2c,yd,y0,y2,y1,yi,y5],[y6,y0,y2,y1,y6e,y3,y5],[yg,yd,y2,yn,y3,y5],[yd,yc,y2,y1,yn,y3,y5],[ye,yd,y2,y1,yn,y3,y5],[yd,y0,yh,y1,yn,y3,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1:LN true stop_T 6 stop_d_6_1:=lSF (nl:=404) (nx:=stop_x_5) (dH stop_P 440 4 [0x1e2fd043fd043f5811fa7c233cd1e0f293200bbf292c21e2c4ccc411ccc2c41e0cc1200112c2cc0b9b90e0b90e1b9fa7c20cc0b90e0f7ec2e000c20c25b900b9,0xe1b90e0c211331e021e00e310200bb20e2f12f41220bbfa6f120e0bb00bf0200bbf293f57f7ecc0b9b90e0b90e1b9f71f7ecc00b900f7e0ccccb900b933cc00,0xb900b90e1b900c20121e001e0bff12bff12133f4bf560f1c880e0fd047f4100bb00bb00bb0bb0bb0bb0e23f2e3c6f3833f36fa6f24f2e3f5733f283f29fd03bf,0x383383112cb31fd03b33f40319133f23f58f42f404fa7fce4f19030f381e02e01121e02101f42603064c704f40330f38fd0490e030e04b90e0b900b9f85fd049,0xb9060f248f7260306cbc7f37f59f72f59d0f71fcef85d03fd04af8651f73f862f73b0fa8f8721fc9f88f661f66f88f6611f11f66f11f11f87f66f66fca33f74,0xb0b61bc151b71f5af7515e1811d82b752e0f5ad822f762e0112e05f75f7715f77fd04cfa9717fa95faa10fd04d01601220e12bc22bcbcf78b052a5f3957f78f3,44876]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2:List (List Nat):=[[yd,y0,y2,y1,y3,y5,yD],[y2R,yd,y0,y2,y1,y3,y5],[yg,yd,y2,y1,yi,y5],[ye,yd,y2,y1,yi,y5],[yd,y0,y1,yf,yi,y5],[ym,yd,y0,y1,yi,y5],[yd,y0,yh,y1,yi,y5],[y0d,yd,y0,y1,yi,y5],[yd,y0,y2,y1,yi,y5,y7],[yd,y0,y2,y1,yi,y7],[yj,yd,y0,y2,y1,yi],[yg,yd,y2,y1,y3,y5,yk],[yd,yc,y2,y1,y3,y5,yk],[ye,yd,y2,y1,y3,yk],[ym,yd,y0,y1,y3,y5,yk],[yd,y0,yh,y1,y3,yk],[yd,y0,y2,y1,y3,yk,y7],[y0E,yd,y0,y2,y1,y3,y5],[yd,y6,y2,y1,y0p,y3,y5],[yd,y6,y2,y1,y3,y5,y0D],[yg,yd,y6,yh,y1,y3,y5],[yd,y6,y2,y1,y04,y3,y5],[yd,y6,y2,y1,y3,y5,yp],[yd,y6,yc,y1,yf,y3,y5],[ym,yd,y6,yc,y1,y3,y5],[yd,y6,yc,yb,y2,y1,y5],[yd,y6,yc,y2,y1,y3,y7],[yj,yd,y6,yc,y2,y1,y3],[yd,y6,y2,y1,yo,y3,y5],[yd,y6,y2,y1,y0q,y3,y5],[ye,ym,yd,y6,y1,y3,y5],[ye,yd,y6,y2,y1,y3,y7],[yd,y6,y0,yf,y3,y7],[yd,y6,y0,y1,y9,y3,y5],[yd,y6,y0,y9,y3,y5],[yd,y6,y0,yh,y1,y3,y7],[yT,y6,y0,y2,y1,y3,y5],[y6,y0,y06,y2,y1,y3,y5],[yd,y6,y0,y8,y1,y3,y5],[yT,y6,y0,y2,y1,y3,y7],[y6,y0,y06,y2,y1,y3,y7],[yd,y0,y2,y1,y3,y7,yD],[yl,yd,y6,y2,y1,y3,y7],[yd,y6,y0,y8,y1,y3,y7],[y0h,y0,y2,y1,yn,y3,y5],[yg,ya,y2,yn,y3,y5],[ya,yc,y2,y1,yn,y5],[ye,ya,y2,y1,yn,y3,y5],[ya,y0h,y0,y2,y1,yn,y5],[ya,y0,y2,y2d,yn,y5],[ya,y0,y2,y1,yn,y5,y0R],[ya,y19,y0,y2,y1,yn,y5],[yg,ya,y2,yn,y5],[ye,ya,y2,y1,yn,y5],[y0F,ya,y0,y2,y1,yn,y5],[ya,y0,yh,y2,y1,yn,y5],[yN,ya,y0,y2,y1,yn,y5],[ya,y0,y2,y1,yn,y5,yD],[ya,y0,y2,y1,y5,yD],[y2R,ya,y0,y2,y1,y5],[y1a,ya,y0,y2,y1,yn,y5],[y0F,yg,y6,y2,yn,y3,y5],[yg,y6,yb,y2,yn,y3,y5],[yg,y6,yh,y2,yn,y3,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2:LN true stop_T 6 stop_d_6_2:=lSF (nl:=404) (nx:=stop_x_5) (dH stop_P 612 85 [0x5f39f4c5007ae0f5b7002ae2f5cae057f8a75575115e0f5d5511f5e5bc5e0aa05e2a5e0a5f4d5e111a10055aa11f86a2ae2fd04ef5daa71e0fa91e001fd04ff5,0xc1e2f79f5f1e3f601101e007a1e2fcb1e1aa1e1a1e0f4ef8bfd050f5efd04a75f60af615530e0f73a2af2afab00ae1fd050f4f3af4da3aaf62a5e1115ab55115,0x5bf5aa5e0a5e17af8cf5a1515b3b67fac711f75f7711b6fad11f39f8d1fad71e051e001fd051f8c1e2f2bfcc1e1f4c1a7b6f8ef7af8d1f7aa0cef5b00f78f5cf,0x8cf8ffa822aaf7610175125f7b12a2155f8722aaf7b215fc9b4f8afacf6351f5dfadf63f88b4f5ef39b633bcbc22f7cf7d3e1f113f4d3f11f90f11f7bfd037fd,0x37f91f7f1c7f3a1f79f2bfd039f8f0f7f151f43f4411faa11fd039f921e0f5f1e1fcc11fd039fcd1e1f7f10fd1abf60f4c0f7f8012f4e5f8b50fd0525122fd1,0xab1c7b6f61f8e0180b62f2af7cafab80fd052021a2f7df64af65f90f93f7af63fcab4f4ff65f910f74c7f64f62f930f7f2c4fd1af12e4c42bc2e0c4c422c4bc2,0x202c42e0fd1af1e12e0d6d622fcf211220022116fd0541127c41121e02121e02c411210272fd1b1cc01127d6bcc42fd1b22e10202020202022c42c42c42bc202,0xc4bcccfd1b3bcf9400ccbc00fd1b522f1270d60f02221e3f12f12fd1b60fd1b70fd1b8f18fd1b327f94fd1b92faebcf670e060fd1b62f02fd1bccc10060fd1b2,0x1160e2fd1b70e1f670e1f1d1100110e1bc10e06bc0e1bc2700fd1b5fd1b8afd1b32e0bd0f78f94fd1bdbc]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3:List (List Nat):=[[y0J,yg,y6,y2,yn,y3,y5],[y1a,yg,y6,y2,yn,y3,y5],[yg,y6,y2,yn,y0M,y3,y5],[y6,y2,y1,yn,y3,y5,yp],[y6,yc,y1m,y2,y1,y3,y5],[y6,yc,yb,y2,y1,yn,y5],[y6,y2,y1,yn,y0q,y3,y5],[ye,y6,y1m,y2,y1,y3,y5],[ye,y6,y2,y1,y3S,y3,y5],[ye,y6,y2,y1,yn,y3,yD],[ye,y6,y2,y1,y3,yD],[ye,y1a,y6,y2,y1,yn,y3],[y6,y0,y1m,yh,y1,y3,y5],[y6,y0,y2,yn,y9,y3,y5],[y6,y0,y2,y1,y0u,y3,y5],[y6,y0,yh,y2,y1,y3,yD],[y6f,y6,y0,y2,y1,y3,y5],[y6,y0,y0C,y1,yn,y3,y5],[yP,y0,y2,y1,yn,y3,y5],[y6,y0,y0P,y1,yn,y3,y5],[y6,y0,y0P,y2,y1,y3,y5],[y6,y0,y0P,y1,y3,y5],[y6,y0,y6g,y2,y1,y3,y5],[y0o,y0,y2,y1,yn,y3,y5],[y6,y2,y1,yi,y5,y0D],[yg,y6,yh,y2,y1,yi,y5],[y6,y2,y1,yo,yi,y5],[ye,ym,y6,y2,y1,yi,y5],[ye,y6,y2,y1,yi,y7],[ye,yj,y6,y2,y1,yi],[y2e,y0,y2,y1,yi,y5],[y6,y0,y2,yf,yi,y7],[y6,y0,y2,y1,y9,yi,y5],[y6,y0,y2,y9,yi,y5],[y6,y0,yh,y2,y1,yi,y7],[y2S,y0,y2,y1,yi,y5],[y0,y13,y2,y1,yi,y5],[y6,y0,y3F,y2,y1,y5],[yP,y0,y2,y1,yi,y5],[y6,y0,y8,y2,y1,yi,y5],[y6,y0,y8,y1,yi,y5],[yE,y6,y0,y1,yi,y5],[yj,y6,y0,y2,yi,y7],[yP,y0,y2,y1,yi,y7],[yl,y6,y2,y1,yi,y7],[y6,y0,y8,y2,y1,yi,y7],[y6,y0,y8,y1,yi,y7],[yE,y6,y0,y1,yi,y7],[yj,y6,y0G,y2,y1,yi],[y6,y0,y2,y1,y1j,y3,y5],[y0h,y6,yc,y2,y1,y5],[yw,y0h,y6,y0,y2,y1,y5],[y0h,y6,y0,y2,y1,y3,y7],[y6,y0,yb,y2,y1,y5,y0R],[y6,y0,y0I,y2,y1,y3,y5],[y6,y0,y0I,y1,y3,y5],[y22,y6,y0,y2,y1,y3,y5],[yg,ya,y2,y1,y3,y5,yk],[ya,yc,y2,y1,y5,yk],[ye,ya,y2,y1,y3,yk],[ya,y0,yb,y2,y1,y5,yk],[yw,ya,y0,y2,y1,y5,yk],[ya,y6,y2,y1,y0p,y5],[ya,y6,y2,y1,y04,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3:LN true stop_T 6 stop_d_6_3:=lSF (nl:=404) (nx:=stop_x_5) (dH stop_P 644 42 [0xab0fd1be2bd0f0efd1b52fcf100b1a3f022a3232d4301b3301fd1b6faf11f680880f390e06fd1b70e111f6800fd1b80f3afd1b9c03051f691faefd1bd830f4cf,0x670f6952fd1be2f02f0210faffd1bc060830e16060060e0fd05c11f0ef0e0f5b220e0fd05d0fd05d60e0fd05e0f5cf95bc7f8af0277de7700dedefb00f800fb0,0xdedefd05e00fb0f5d030fb0f800e060e2f5e060e1550011bf1e0fb0bf1e20151e1355155aa5e5a53e1f113f4d33c23f11fd1c533fd060fb13e1fb23f503f791f,0xd1c9fd061f956050f5010331e05f5f1fd1ca1e1fd061fd1cb1e1fd1cc51133f503f60fd1cd60f50bc5355155a05e215105e01133aa1e251e45a1e0331e45fcb1,0x1aa11a130e0b5f4e020e060060e1fd1cd00fd062601f4e0f6160105a0e0fd1ce060060600600fd1cc50a0fd0635e53305a05e105e011331010151e00110e0511,0x30e0baf2a020e060060e1fd1c5fd062fd1cf0fb300fd062060e0ba30e1fb0f80060e0f4f060e1fb1fb000bf00f2a0f62fd1cf60f503fb2fd063a0e0fd1d1060e,0x1fb360600600fd1d2fd063a0fd0630a0a033ae00330a00a00a0055a01e0bf101e0511fb0bf1e1c4832fd1d31e061e021c4f0f1e1fd1af1e0fd1d4c41122fb41a,0xc4c283fd1d322afb422d85101e1601e1010810200fd1d66a011f5a1e2601101f081e000101e16f9660116f751e2f9711c2f3011f9861e2f9751060f9812a2e5b,0x52b522fd1d6c42e1022a2fd1d42e172d622662e102]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4:List (List Nat):=[[ya,y6,y2,y1,y5,yp],[ya,y6,yc,y2,y1,yf,y5],[ym,ya,y6,yc,y2,y1,y5],[ya,y6,yc,y2,y1,y7],[yj,ya,y6,yc,y2,y1],[ya,y6,y2,y1,yo,y3,y5],[ya,y6,y2,y1,y0q,y5],[ye,ya,y6,yb,y2,y1,y5],[ye,yw,ya,y6,y2,y1,y5],[ye,ya,y6,y2,y1,y3,y7],[ya,y6,y0,y2,yf,y3,y7],[ya,y0,y2,y2T,y1,y5],[ya,y1y,y0,y2,y1,y5],[ya,y6,y0,y0c,y2,y1,y5],[ya,y6,y0,y8,y1,y3,y5],[yE,ya,y6,y0,y1,y3,y5],[y6,y23,y0,y2,y1,y3,y7],[yl,ya,y6,y2,y1,y3,y7],[ya,y6,y0,y8,y1,y3,y7],[yE,ya,y6,y0,y1,y3,y7],[ya,y0,y2,y1,y2U,y5],[ya,y3T,y0,y2,y1,y5],[y07,y6,y0,y2,y1,y5,y0R],[y07,ya,y0,y2,y1,y5,yk],[ye,y07,ya,y6,y2,y1,y5],[y0J,y0h,y6,y0,y2,y1,y5],[ya,y6,y0,y2,y1,y1j,y5],[ya,y0h,y6,y0,y2,y1,y7],[ya,y6,y0,y0C,y2,y1,y5],[ya,y6,y0,y0C,y1,y5],[y0J,ya,y0,y2,y1,y5,yk],[ye,y0J,ya,y6,y2,y1,y5],[ya,y0,y2,y1,y0R,yk],[ya,y6,y0,y0I,y2,y1,y5],[ya,y6,y0,y0I,y1,y5],[y3Q,ya,y6,y0,y1,y5],[y22,ya,y6,y0,y2,y1,y5],[ya,y19,y0,y2,y1,yk],[ya,y6,y0,y2,y1,y2L,y5],[ya,y6,y19,y0,y2,y1,y7],[yg,ya,y2,y1,y5,yk],[ye,ya,y2,y1,y5,yk],[ye,ya,y2,y1,yk],[ym,ya,y0,y2,y1,y5,yk],[ya,y0,yh,y2,y1,yk],[yN,ya,y0,y2,y1,yk],[ya,y0,y2,y1,yk,y7],[yj,ya,y0,y2,y1,yk],[y0E,ya,y0,y2,y1,y5],[ya,y6,y2,y1,y5,y0D],[yg,ya,y6,yh,y2,y1,y5],[ya,y6,y2,y1,yo,y5],[ye,ym,ya,y6,y2,y1,y5],[ye,ya,y6,y2,y1,y7],[ye,yj,ya,y6,y2,y1],[ya,y6,y0,y2,yf,y7],[ya,y0,y2,y0Z,y1,y5],[ya,y6,y0,y2,y1,y9,y5],[ya,y6,y0,y2,y9,y5],[ya,y6,y0,yh,y2,y1,y7],[y3R,y6,y0,y2,y1,y5],[ya,y0,y13,y2,y1,y5],[ya,y6,y0,y8,y2,y1,y5],[ya,y6,y0,y8,y1,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4:LN true stop_T 6 stop_d_6_4:=lSF (nl:=404) (nx:=stop_x_5) (dH stop_P 799 89 [0x11f761e2fcf1e2710f081e00010fd1da12e015f992a2028282fb42002ba2e1002202f992001e421e282112c811212e1def96f9a221e22112112b51e12e01e031,0x5f97221f9bf9832f9a226633233f99fd0422233551e125225e0211525525112e0a11a272212002e0f9b2e0006e00b93550b9a668020232f9a226606e00b93aa0,0xb91e3221121e02121e451e1271e0211221121fb552d8c20151fd068fb55fd1df1255fd1dfac4c21c4202fd1e0afd06920fd1e02e002f0222f022e0fd1e1fd03e,0x2fd1e22e0fd1e32206c2fd1e10101fb6122f9bc2fd1e3fb611fb51e26001e2fd1e51fd1e61e0fd1e701e051fd1e51e20fd1e81fd1b11e0fd1e611b9011011c2c,0x21e30cc1e0b901101a10211fd1e70201e4071c2fd1e91e0fd06ac411fd1b21d61fd1e9202fd1eac212ba0fd1b22020f08060e170e2c40c4fd1eb00f1d0f1d001,0x1fd1ec001e001e5001100101e0011c40c20707fd1ed07f301001fd1df1c21f301fb61e2f30c2f9cf30100110fd1b701fd1ef10f9c1e5017fd06bfd1eb1e001fd,0x1f0fd1f11e1fd01bc211f671e00011c20110660e0110fd1f2060ba1160e67c2c2fd1f30fd1f40010f1d1fb71e00101e2071c2101e3f1df1d11b51f1d1e30101e,0x7f1df1d11bf1fd1ef1fd1f2f1d1fb711202e3002202e20220fd1f60f94fd1ebfd1f72dede22f127e1fd1f87fd1ecfd1ed7700f120fb80f12220f12f9c220e2f1,0x2fb800220060f120e0fd1b700c2c2001121e2bf1f12bf11fd1fa1e0011f1213e0fd0422233c2f11fd1fbf11fd042fd1fc22fd1fdc2f9d1e401fd06cfd1f611fa,0xe1e0fb91fd1b91fae1fd1f0fd043fd1f720c20f9d121e4fd04311fd2001e0fd1f111fd043fd20111f9ec2c21f9d1fb90f6720f9d2c21e6c411cc1e0ccc411ccc,0x2cc1e601cccc11cc1e1c2cc1fd2031fd1f32012c2cc600b900fd2040f7e0e0fd1f400b90b90e0f9ec20cc0f7e]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5:List (List Nat):=[[yE,ya,y6,y0,y1,y5],[yj,ya,y6,y0,y2,y7],[ya,y6,y23,y0,y2,y1,y7],[ya,y0,y2,y1,y7,yD],[yl,ya,y6,y2,y1,y7],[ya,y6,y0,y8,y2,y1,y7],[ya,y6,y0,y8,y1,y7],[yE,ya,y6,y0,y1,y7],[ya,y0o,y0,y2,y1,y5],[yj,ya,y0o,y0,y2,y1],[yj,ya,y6,y0G,y2,y1],[y6,y2,y1,y0p,y3,y5,yk],[yg,y6,yh,y2,y1,y3,yk],[yg,y6,y2V,y2,y1,y3,y5],[y6,yc,yb,y2,y1,y5,yk],[y6,y2,y1,yo,y3,y5,yk],[y6,y2,y1,yo,y3,yk],[ye,ym,y6,y2,y1,y3,yk],[ye,y6,yb,y2,y1,y3,yk],[ye,yw,y6,y2,y1,y3,yk],[ye,y0E,y6,y2,y1,y3],[y6,y0,y2,y1,y9,y3,yk],[y6,y0,y2,y9,y3,yk],[yN,y0E,y6,y0,y2,y1,y3],[y6,y0,y2,y1,y24,y3,y5],[y6,y0,y2V,y2,y1,y3,y7],[y6,y0,y8,y2,y1,y3,yk],[y6,y0,y8,y1,y3,yk],[y0E,y6,y0,y2,y3,y7],[y6,y0,y6h,y2,y1,y3,y5],[ye,y6,y2,y1,y2M,y3],[y0y,y6,y2,y1,y0p,y3,y5],[y0y,y6,y2,y1,y04,y3,y5],[y0y,y6,y2,y1,yo,y3],[ye,yw,y0y,y6,y2,y1,y3],[y0y,y1y,y0,y2,y1,y3,y5],[y0y,y6,y0,y8,y1,y3],[y6,yh,y2,y1,y0p,y3,y5],[yN,y6,y2,y1,y0p,y3,y5],[y6,y2,y1,y3,y5,y3U],[y6,y2,y1,y3V,y3,y5],[yl,y6,yb,y2,y1,y3,y5],[yg,y6,yb,yh,y1,y3,y5],[yg,y6,y2,y0Z,y1,y3,y5],[yg,y6,y2,y9,y3,y5],[yg,y6,y2,y1,y3,y2U,y5],[yg,y6,y1b,y2,y1,y3,y5],[y6,yc,y2,y1,y1C,y3,y5],[y0b,y6,yc,yb,y2,y1,y5],[y0b,y6,yc,yb,y1,y5],[yj,y0b,y6,yc,y2,y1,y3],[y6,yb,y2,y1,y04,y5],[y6,yh,y2,y1,y04,y3,y5],[y6,y2,y1,y3,y5,yM],[y3W,y6,y2,y1,y3,y5],[y6,yc,yb,y2,y1,y5,yp],[y6,yc,yh,y2,y1,y3,yp],[y6,yc,y0L,y2,y1,y3,y5],[yj,y6,yc,y2,y1,y3,yp],[yZ,y6,yc,y2,y1,y3,y5],[ym,y6,y2,y1,y3,y5,yp],[y6,yb,y2,y1,y5,yp],[y6,yh,y2,y1,y3,yp],[yN,y6,y2,y1,y3,yp]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5:LN true stop_T 6 stop_d_6_5:=lSF (nl:=404) (nx:=stop_x_5) (dH stop_P 623 27 [0xc2e00c200c2550b900cc0e0b90e1c21e1c21121e20010e160ba0fd205202060fd2050ba60e2fd2060e1fd1fbf1dfd2070fd2080e1f1d0f1d0fb700220e4f12fb,0x82260f120e0fd20600fd1fcf1200bf0fd2090fd20720f9d2fd1fdf7ecc600b900fd20a0f7e0e0fd20800b90b90e0fd20bf7ecc0f7e0cce00b90c2c2cc0a00b90,0xcc0e0b90e0c201e6001e2f1df1d11bf1fd1fa1c2f1d1e5bffd20c1c21f1d1e4b5f1d1f1df1d11fd20c1e02101e4bff121f12bffd1d60320f8cfd1ebfd20d23f,0xd20e2f5a531e0fd1ecd400807fac7e0f96fd1edd4d400f68f6888fadf9c1f75f97f98121f68bf1e001f8d1e3fd1ef11f2bfd1f0fd06dfd20d0b60f6911f891e0,0xb6fcc1fd20f1e1fd1f111fd06dfd2101e1fd211b61133f6911fd1f2fd20e830fd21283fd21220f8efd1f301b6a0e0fd2130e06fd1f40060600600fd211b60fd2,0x140fd06e113318101f7a1e1fb710110e110faffd2150e9551102002d470faffd215d400b3d4077002fd06f0e3a0b60e1b90b900b9b65fd2162c420e130e1bd88,0x2e36262262e502022fd0700fd21723fd1f6fd1bd2b03cedf8c0c08fd071fd216cee0f8ffd1bdfd218f95fd1f7fd20dcecfc7fd217ceaab0a232020fd21926226,0x21815e312211d82552262e0812a2a22a2e1fd21aa2e1fd21b2fd21c262fd21afd21d0e3fd21b6fd21d0e1f32f32022808802202e300226225652fd21efd21f51,0x2fd220fd21e1fd21f12211622010fd2215f765d85b1115e0fd22151fd22251fd2235fba5fd21bfd225521e651fd226fd2271e2fd228fd01e551fd22211fd21df,0xd2291e1505525505055050fd22a]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6:List (List Nat):=[[y6,y0L,y2,y1,y3,y5,yp],[y6,y2,y1,y3,yp,y7],[yj,y6,y2,y1,y3,yp],[yZ,y6,y2,y1,y3,y5,yp],[yZ,y6,y2,y1,y3,y5],[y0N,ym,y6,y2,y1,y3,y5],[y0N,y6,yb,y2,y1,y5],[y0N,y6,y2,y1,y3,y7],[y0N,yj,y6,y2,y1,y3],[y2e,y6,yc,y2,y1,y3,y5],[y6,yc,yb,y1,yf,y5],[y6,yc,y2,yf,y3,y7],[ym,y6,yc,yb,y1,y5],[y6,yc,y2,y2T,y1,y5],[y6,yc,yb,yh,y1,y5],[y0d,y6,yc,yb,y1,y5],[y6,yc,yb,y2,y1,y5,y7],[y6,yc,yb,y2,y1,y7],[yj,y6,yc,yb,y2,y1],[y6,y2,y3X,y1,y3,y5],[y6,yc,y2,y1,y9,y3,y5],[y6,yc,y2,y9,y3,y5],[y6,yc,yh,y2,y1,y3,y7],[yc,y13,y2,y1,y3,y5],[y6,y25,y2,y1,y3,y5],[y6,yc,y8,y2,y1,y3,y5],[y6,yc,y8,y1,y3,y5],[yE,y6,yc,y1,y3,y5],[yj,y6,yc,y2,y3,y7],[y6,yc,y2,y1,yK,y5],[y6,y2,y1,y3,y7,yM],[y6,yc,y8,y2,y1,y3,y7],[y6,yc,y8,y1,y3,y7],[yE,y6,yc,y1,y3,y7],[y6,yc,y2,y1,yK,y7],[y6,y1n,y2,y1,y3,y5],[yj,y6,yc,y1n,y2,y1,y3],[yj,y6,y1n,y2,y1,y3],[yj,y6,y3Y,y2,y1,y3],[ye,y6,y2,y1,y02,y3,y5],[ye,y1D,y6,y2,y1,y3,y5],[ye,y6,yb,y09,y1,y3,y5],[ye,y6,y09,y2,y1,y3,y7],[ye,y6,y2,yo,y3,y7],[ye,y6,y2,y1k,y1,y3,y5],[y1W,y6,y2,y1,yo,y3,y5],[y6,yb,y2,y1,yo,y3,y5],[y6,y2,yo,y3,y5,y7],[y6,y2,yo,y3,y7],[y6,y2,y1k,y1,yo,y3,y5],[yJ,y6,y2,y1,yo,y3,y5],[ym,y6,y2,y1,y0q,y3,y5],[y6,y2,y1,y0q,y3,y7],[yj,y6,y2,y1,y0q,y3],[ye,ym,y6,yb,y1,y3,y5],[ye,yw,y6,yb,y2,y1,y5],[ye,y6,yb,y2,y1,y3,y7],[ye,y6,y1y,y2,y1,y3,y5],[ye,y6,y0c,y2,y1,y3,y5],[ye,y6,y8,y1,y3,y5],[ye,yP,y6,y2,y1,y3],[ye,y6,y8,y2,y1,y3,y7],[ye,y6,y8,y1,y3,y7],[ye,yE,y6,y1,y3,y7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6:LN true stop_T 6 stop_d_6_6:=lSF (nl:=404) (nx:=stop_x_5) (dH stop_P 847 112 [0x12fd2230e21155fba6fd22b0fd22c0e1f320fd22d11882020e0221e05101e021e151f32f321e02002b5b10022f32022fd074fd1dabfbffd225fd074fd229fd22,0xaf320fd22d0f322e0535252e1552115211250322fbb2e202202552600112021e02e011211512155352e0525e12525fbc55113e0f7b3f99c63fd22ffd0763e1fb,0xc33fd2303e0f813fd232322515511a2a2e0fd221255225355255d8ad85e015a11a51e361e0fd21afd070fd21e1fd2221151511fd233fd2341e1fd2351e16fd23,0x61e05a1e1311aa11a1fba2fd21b2255fd235afd23755a3a2882e1fd23822a332a32fbc23fd239a5e1115252525852e011521e151e06fd23a1e161fd21cfd0716,0x2fd22650fd233f811218131e3fd23bfd071c01fd2201fd22711fd23c551fd2341133fd23d1f81362fd21df812fd235513aab31e25115a11311aa1161e051fd23,0x61e05a162fd22b12125fd2376a0e360600600fd22c00fd23c5fd23e60a0fd0775e6350a005e0051133181e181005105010202e082828202e062e10e3fd22ff32,0xfd2386f820fd2400e1f320f320fd22d2020808802262f82f8132afd230fd077fd2396a0e360600600fd24000fd241fd077fd2426a0fd0770e0a0a033ae000300,0xa00a00550e0202e0828282022fd2322260020201e30f321e121511561e121e0215161e3f32f32115112121e12e0151b380fd24312d81b3fd243b4f0d0e2d40b3,0xb4060608e0005500811b4b3201fd244d4b3fd1f8fd245fd078fd24620e3d400d400d48e260060e0d40f630b30fd24506f800f9afb80e1b3d4b3d4fd24666d4f,0xd247fd24800d4fd249fd24a66b38e16006fd079d4fd24ab32e0803262556622112288121e52e012125fd24625e0fd06f0b3f9b1b300100fd24c0c70060e3b650,0xb60c70e1faf0e11faf0e0dc0fd247b65b6c7b600fd24d00c7fd2480e060e5fd24ec7b60c70b60030f13fd2490e060e1b60556b6b60e25560]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7:List (List Nat):=[[ye,y6,y0o,y2,y1,y3],[y6,y0,yb,yf,y3,y7],[y6,y0,y2,yf,y3,y7,yD],[yP,y6,y0,y2,yf,y3,y7],[yl,y6,y2,yf,y3,y7],[y6,y0,y8,yf,y3,y7],[y6,y0,y2,y9,y3,y7],[y6,y0,y2,yf,yK,y3,y7],[yR,y6,y0,y2,yf,y3,y7],[y6,y0,y8,y1,y3,y5],[y6,y0,y2,y0t,y3,y7],[y6,y0,yb,y1,y9,y3,y5],[y6,y0,yb,y9,y3,y5],[yw,y6,y0,yb,yh,y1,y5],[y6,y0,yb,yh,y1,y3,y7],[y6,y0,yb,y8,y1,y3,y5],[yl,y6,yb,y2,y1,y3,y7],[y6,y0,yb,y8,y1,y3,y7],[y6,y0,y2,y0Z,y1,y3,y7],[y6,y2,y1,y3Z,y3,y5],[y6,y2,y40,y1,y3,y5],[yw,y10,y6,y2,y1,y3,y5],[y10,y6,y2,y1,y3,y7],[y0Q,y6,y0,y2,y1,y3,y5],[yO,y6,y2,y1,y9,y3,y5],[yw,y6,y0,y2,y9,y3,y5],[y6,y0,y2,y9,y0u,y3,y5],[y0Q,y6,y0,y2,y9,y3,y5],[yO,y6,y2,y9,y3,y5],[y6,y0,y8,y9,y3,y5],[y6,y0,y2,y0k,y9,y3,y5],[y0v,y6,y0,y2,y9,y3,y5],[y6,y0,y0c,yh,y1,y3,y5],[yP,y6,y0,yh,y2,y1,y3],[yl,y6,yh,y2,y1,y3,y7],[y2Q,y6,y0,y2,y1,y5],[y0,y13,y2,y1,y6i,y5],[y2Q,y0,y13,y2,y1,y5],[y2W,y6,y2,y1,y3,y5],[y6,y0,y2,y6j,y1,y3,y5],[yl,y6,y8,y2,y1,y3,y5],[yl,y6,y8,y1,y3,y5],[yl,yE,y6,y1,y3,y5],[yl,yj,y6,y2,y3,y7],[y6,y0,y2,y00,y1,y3,y5],[y08,y6,y8,y2,y1,y3,y5],[y6,y0,y8,y9,y3,y5,y7],[yj,y6,y0,y8,y3,y7],[y6,y0,y8,y00,y1,y3,y5],[yT,y6,y0,y8,y1,y3,y5],[y08,y6,y8,y1,y3,y5],[y6,y0,yu,y8,y1,y3,y5],[yG,y6,y0,y8,y1,y3,y5],[y2f,y6,y2,y1,y3,y7],[y6,y0,y1b,y2,y1,y3,y7],[y6,y0,y2,y1l,y3,y7],[yl,y6,y2,y1,y3,yD],[y6,y0,y8,y2,y1,y3,yD],[y6,y0,y8,y1,y3,yD],[y6,y0,y0P,y2,y1,y3,y7],[y6,y0,y0P,y1,y3,y7],[yl,yP,y6,y2,y1,y3],[yP,y6,y0,y8,y2,y1,y3],[yP,y6,y0,y8,y1,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7:LN true stop_T 6 stop_d_6_7:=lSF (nl:=404) (nx:=stop_x_5) (dH stop_P 720 125 [0xbf121f68bf1e0b6f681e2fd1fa013e023223fbc332fbd3e123e0f6a332f90fd1fbfd251c63fd2523f69fd2123c63f7c3fd1c5fd253fd25433cefd255cefd256f,0xd076fd257c6c6cef91fb1fd1fcfd251fd253b4b4fbdcefd258cefbece33fd25af7cfb2fd1fdf31fd25bfd230f31f31fd258fd07cb02233d2b033b0f7ff50f9df,0x69fd254d2fd25cf81d2d2fbed233c7f6ab0d233b0b033c6fd25dfd23223fd25ef11fd076c63fd25f3f9f20e360600600c150a0c73e02332fd26133fd262323fd,0x7dfd217fd23351fd263f6a1331e3fd07dfd264fd07d1fd2341e1fd265551331fd266f6a311fd0705fd263fd23505f6afd23715a1fd2462fd261b4fbdfd2390f,0xd262c7af6afb983d47d47e1d400f13d4228831e02e01e021e0225fd26703f13022880e35500118012fd1c9fd218d48ce0fd25cce0fd071c051fd263f92fd200f,0xd268c03fd07e5f693c0cdf435b01fd1cafd20ffd269cd3cefd26ac0c0fd071fd26bcee0fcdfd268fd269fd1cbfd201fd210cefd26ccefd264cee0fd25ccef19f,0x19fd26df43fd1ccf9efd211b6d2fd26ed2fd26cfd23cd2d2b655fd265fd26fcfb0d2b0c0fd270fd23dfd2655b03fd2711fd071c05fd07efd266fd267205fd1cd,0xfd254dcd4fbeb4ce1e2221e0221121e033aa1e251e2511a1e6fd07f1cccc11cc1e1c2cc133112e01e221832d4ce0cec7f13ce0e0fd272f150c7060e3fd273c7,0xf1300c70fbf0cec1030d40600ce06ce0ce0e2ce608e00e2688cece880e1ce0fbf0060fd2038308ce0cef13d2fd24ed2fd2735b060cfb0c70e260060e1fbf55f,0xd204060fd26d0a60b6c70b6fd1cefd2130f430e06fd08100fd2760e5fd26ece0f130fd08160fd23eb650afd265fd277006fd26f232e1880255001180f9f2121e,0x32033510581210e2f68880f650e06fd20600fd251f6800bf00f93fd2070f69fd06ea0e0fd2780e06fd2080060600600fd279fd06efd27a0fd06e083fd2123fd2,0x52fd05c0e160600600fd27bfd05c00fd05c0e3faf0e0bffaf0e0fd253faf0afd1cf0fd254fd0490e2a0b600fd27c0fd049006fb300b90b900b9fd27dfd049]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8:List (List Nat):=[[yl,y6,y2a,y1,y3,y7],[yl,y6,yL,y2,y1,y3,y7],[yl,y6,yL,y1,y3,y7],[yl,y6,y2,yo,y3,y7],[y6,y2,y1,y27,y3,y7],[yl,y6,y8,y2,y1,y3,y7],[yl,y6,y8,y1,y3,y7],[yl,yE,y6,y1,y3,y7],[y6,y0,y2,y00,y1,y3,y7],[y08,y6,y8,y2,y1,y3,y7],[y08,y6,y2,y1,y3,y7],[y6,y0,y8,y2,y9,y3,y7],[y6,y0,y8,y00,y1,y3,y7],[yT,y6,y0,y8,y1,y3,y7],[y08,y6,y8,y1,y3,y7],[y6,y0,y8,y9,y3,y7],[y6,y0,yu,y8,y1,y3,y7],[yG,y6,y0,y8,y1,y3,y7],[y6,y0,y8,y1,y3,y7],[y28,y6,y2,y1,y3,y7],[y3I,y0,y2,y1,y3,y7],[y6,y0,y0l,y2,y1,y3,y7],[y6,y0,y0l,y1,y3,y7],[y2g,y6,y2,y1,y3,y5],[y6,y0o,y0G,y2,y1,y3],[yj,y2g,y6,y2,y1,y3],[y6,y2,y1,y41,y3,y5],[y6,y0,y2,y1,y0K,y3,y5],[yr,y0,y8,yf,y3,y7],[yr,y0,y2,y9,y3,y7],[yr,y0,y8,y1,y3,y5],[yr,y0,y8,y9,y3,y5],[yr,y0,y8,y9,y3,y5,y7],[yj,yr,y0,y8,y3,y7],[yr,y0,y8,y2,y9,y3,y7],[yr,y0,y8,y9,y3,y7],[yr,y0,y8,y1,y3,y7],[y42,y0,yh,y4,y1,y3,y5],[y0,y2,y4,y0p,y9,y3,y5],[y0,yb,yL,y4,y1,y3,y5],[y0,y2N,yL,y4,y1,y3,y5],[y2O,y0,yL,y4,y1,y3,y5],[yg,yc,yb,yh,y4,y1,y5],[yg,yc,y2,y4,y9,y3,y5],[yg,y0,yb,y4,y9,y3,y5],[yg,y0S,y2,y4,y9,y3,y5],[yg,y0,y2,y4,y0K,y3,y5],[y0,y2,y4,y1C,y3,y7],[y6k,y0,y2,y4,y1,y3,y5],[y0b,y2,y4,y1,yo,y3,y5],[y0,y43,yh,y4,y1,y3,y5],[y0,yb,yh,y4,y1,y04,y5],[y0,yb,y2,y4,y1,y5,yM],[y0,y2,y4,y04,y9,y3,y5],[y0,yh,y2,y4,y1,y3,yM],[yc,y0,yb,yh,y4,y1,yp],[yc,y0,yb,y0L,y4,y1,y5],[yc,y0,y2,y4,y9,y3,yp],[ym,y0,yb,y4,y1,y5,yp],[y0,yb,yh,y4,y1,yp],[y0,yb,y0L,y4,y1,y5,yp],[y0,yb,y2,y4,y1,yp,y7],[yZ,y0,yb,y2,y4,y1,y5],[y0,y2,y4,y1,y9,y3,yp]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8:LN true stop_T 6 stop_d_6_8:=lSF (nl:=404) (nx:=stop_x_5) (dH stop_P 497 31 [0x30f130f13fd27e060e0f130e1cecef13600bf0f13fd27ffd256b4fd255f0d0e0f130f0dfd280060e3fd281f0d00bf0e4d4fd27e00fd27ffd280880606880e1c,0xece008e13262fd2572662e26228802dcfd247fbeb4fd258c7f13ce0e0fd282f150c7fd248060e3fd283c7f130c70fbf0f13c1030f13fd2490600f130cece6f13,0xf130e2ce060fd209830fd25a8fd285cefd25bfd081f130300f13022880e3cece00bf0d2fd28533f31c7b0fd20afd27c060fd2860a60fd287c7f64fd1d1fd2780,0xfd2880e06fd08100fd2890e5fd28afd081f130fd0810d0d2fd286fd288fd1d2fd20bfd279fd27dd2fd28ad2fd28bfd241d2d2fd283c7c7fd28cfc0b0e260fd24,0x2fd28ec7afd28cfd28f006fc00e360600600c1c7a0c70232e18802fd25d2002002ba2302e30fd25e22600202080f9f3fd25f20202202e20fd29120020312e01e,0x221e0bf11b6f681e2fd20c8101f68bf1e021e12e01e027de2e488fd219802f9f3f31fd0823e2d233d2d23e2d23e300c13030c1f19d233f19f19f163d23e0f163,0xdf0e2b303e2d0d233d0d03e200c13e0c10fd216330bbfd2933fd2933f513fd217fd29331fd2196633226e011060fd21afd294fd295fd21bfd2953fd21c3fd294,0x1f451fd21df45fd2953fd21efd2976fd21f1fd220fd2974afd221fd0851fd222fd0851334fd298fd2994e0fd29afd295fd29bfd22343fba43fd29cfd29d3fd22,0x5fd29bfd29dfd22640fd298f45fd29e]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9:List (List Nat):=[[y0,y2,y4,y9,y3,yp],[y1X,y0,y2,y4,y1,y3,yp],[yZ,y0,yh,y2,y4,y1,y3],[yN,yZ,y0,y2,y4,y1,y3],[y0,y0L,y2,y4,y1,y3,y7],[y0,y8,y2,y4,y1,y3,yp],[y0,y8,y4,y1,y3,yp],[yZ,y0,y2,y4,y3,y7],[y0,y44,y2,y4,y1,y3,y7],[yc,yb,y2,y4,y1,yo,y5],[yc,y2,y4,yo,y3,y7],[ye,ym,yc,yb,y4,y1,y5],[ye,yc,yb,y2,y4,y1,y7],[yc,y0,yb,y4,yf,y7],[y45,y0,y2,y4,yf,y3,y7],[y0,y2,y4,yf,y3,y7,yM],[y11,y0,y2,y4,yf,y3,y7],[yl,yc,y2,y4,yf,y3,y7],[yc,y0,y8,y4,yf,y3,y7],[yc,y0,y2,y4,y9,y3,y7],[yc,y0,y2,y4,yf,yK,y7],[yc,y0,yb,y4,y1,y9,y5],[yc,y0,yb,y4,y9,y5],[yc,y0,yb,yh,y4,y1,y7],[y0,y25,yb,y4,y1,y5],[yc,y0,yb,y8,y4,y1,y5],[y0,yb,y2,y4,y1,y7,yM],[yl,yc,yb,y2,y4,y1,y7],[yc,y0,yb,y8,y4,y1,y7],[y3G,y0,y2,y4,y1,y3,y5],[y6l,y0,y2,y4,y9,y3,y5],[y0,y2,y4,y9,y1Y,y3,y5],[y6m,y0,y2,y4,y9,y3,y5],[yO,yc,y2,y4,y9,y3,y5],[yc,y0,y8,y4,y9,y3,y5],[yc,y0,y2,y4,y0k,y9,y5],[y11,y0,yh,y2,y4,y1,y3],[yc,y0,yu,y8,y4,y1,y5],[y0,y8,y2,y4,y1,y3,yM],[y0,y8,y4,y1,y3,yM],[y0,y46,y2,y4,y1,y3,y7],[y0,y46,y4,y1,y3,y7],[y11,y0,y8,y2,y4,y1,y3],[y11,y0,y8,y4,y1,y3],[yc,y0,y8,y4,y9,y3,y7],[yc,y0,yu,y8,y4,y1,y7],[ye,y0,y2,y4,y02,y3,y7],[y0,y09,y2,y4,y02,y3,y7],[y0,yb,y4,y1,y02,y3,y5],[yw,y0,y2,y4,y02,y3,y5],[y0,y2,y4,y02,y3,y7],[y1D,y0,yb,y09,y4,y1,y5],[yw,y0,yb,y09,y4,y1,y5],[y0,yb,y09,y4,y1,y3,y7],[y0,y0c,y09,y4,y1,y3,y5],[y0,y09,y8,y4,y1,y3,y7],[y0,yb,y2,y4,yo,y3,y7],[yV,y2,y4,yo,y3,y7],[y0,y8,y2,y4,yo,y3,y7],[y0,y8,y4,yo,y3,y7],[yE,y0,y4,yo,y3,y7],[y0,y2,y4,y1k,yo,y3,y7],[y0,y2,y4,y1,yo,y3,y3H],[y0,y8,y26,y4,y1,y3,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9:LN true stop_T 6 stop_d_6_9:=lSF (nl:=404) (nx:=stop_x_5) (dH stop_P 377 7 [0xfd0861fd227f891fd29f44f89fd299f89f8933fd2a0f89f45fd2a1fd228fd29afd229fd29efd29b5fd22acb2fd22bf894fd29c6300fd22c00fd29f4fd2a260fd,0x2a30fd087331300fd22d00fd29d60e1cb2fd2a406008800fd2a460e1fd2a443e5fd2a523323fbc332fd2a63323f6b3fd22ffd2a5cb3f45cb3c633f11fa03fd2a,0x6fd2302f45fa0f81f6b3c6fd2322fd294f51fd298fd233fd07dfd293f6b43e3fd2a9f51fd2974fd299f3b433fd07d1fd234cd1fd07dfd2aa44fc1433f6b3fd29,0x5fd2354f6b63e061fd2366169663369646fd29cfd2374fd238fd2a5fd2ac3fd29dfd2a4fd2a66fd2acfd2399f6bfd23a91fd23bcb3fd2a9c0f453e01913fd2aa,0xfd29f4fd23cfc1c0fd2a0fd23dfc12fa06fd2a2fd23efc1f82f45fd087fd2ac6300fd24000fd2adfd087fd2ae6fd2af0fd0870e0cb3cbcb00cbcb03fd088033f,0xa0fd0890e030e0660e060fd2b0fd089fd2adfd2b0fd241fd2b136fd2aefd2429fd2b13c0fd2432fd2b2fd2b33fd2b2d2e033f0dfd2b3c5d2c533f0dfd2b23fd2,0xb320d2c7a08fd246fd2a43e0060e06880e0806fd247b3b433b30600fd2480e0600fd2b4f52b30e0600b3336b3b30e0fd2490e060035fd24afd07910fd24c0b90,265467235]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10:List (List Nat):=[[y0,y8,y26,y4,y1,y3,y7],[ye,y0,y8,y4,y9,y3,y7],[y0,y8,y4,yY,y3,y7],[y0,yv,y8,y4,y9,y3,y7],[yV,y0,yb,y4,yf,y3,y7],[yl,y0,yb,y4,yf,y3,y7],[y0,yu,y4,yf,y3,y7],[y0,yb,y4,y9,y3,y7],[yR,y0,yb,y4,yf,y7],[yl,yV,y2,y4,yf,y3,y7],[y2X,y0,y2,y4,yf,y3,y7],[yV,y0,y8,y4,yf,y3,y7],[yV,y0,y2,y4,y9,y3,y7],[yl,y0,yL,y4,yf,y3,y7],[y0,yL,y4,yf,y3,y7],[yl,y0,y2,y4,y02,y3,y7],[y0,y2,y4,yf,y27,y3,y7],[yl,y0,y8,y4,yf,y3,y7],[yl,y0,y2,y4,y9,y3,y7],[y0T,y0,y8,y4,yf,y3,y7],[y08,y0,y8,y4,yf,y3,y7],[y0,y14,y8,y4,yf,y3,y7],[y15,y0,y8,y4,yf,y3,y7],[y0,yu,y8,y4,yf,y3,y7],[yG,y0,y8,y4,yf,y3,y7],[yG,y0,y4,yf,y3,y7],[y0,y8,y0i,y4,yf,y3,y7],[y0,y8,y4,yf,yK,y3,y7],[yR,y0,y8,y4,yf,y3,y7],[y47,y0,y2,y4,yf,y3,y7],[y0,y2,y0i,y4,y9,y3,y7],[y0S,y0,y2,y4,y9,y3,y7],[yO,y0,y2,y4,y9,y3,y7],[y0,y2,y1E,y4,y9,y3,y7],[y1F,y0,y2,y4,y9,y3,y7],[y0,y2,y4,y0k,y9,y3,y7],[y0v,y0,y2,y4,y9,y3,y7],[y0,y2,y4,y9,yK,y3,y7],[yR,y0,y2,y4,y9,y3,y7],[y28,y0,y2,y4,yf,y3,y7],[y48,y0,y2,y4,yf,y3,y7],[y0,y0l,y4,yf,y3,y7],[y0,y2,y4,y0K,y3,y7],[yV,y0,y2,y4,y0t,y3,y7],[yl,y0,y2,y4,y0t,y3,y7],[y0,y8,y4,y0t,y3,y7],[y0,yu,y4,y1,y9,y3,y5],[yw,y0,yb,y4,y9,y5],[y0v,y0,yb,y4,y1,y9,y5],[y0S,y0,yb,y4,y9,y3,y5],[yO,y0,yb,y4,y9,y3,y5],[y0,yu,y4,y9,y3,y5],[y0v,y0,yb,y4,y9,y5],[y0,yu,yh,y4,y1,y3,y7],[yR,y0,yb,yh,y4,y1,y7],[yJ,y0,yb,y8,y4,y1,y7],[yR,y0,yb,y8,y4,y1,y5],[yG,y0,yb,y8,y4,y1,y5],[y0,yb,yL,y4,y1,y3,y7],[y0,yb,y8,y4,y9,y3,y7],[yG,y0,yb,y8,y4,y1,y7],[yR,y0,yb,y8,y4,y1,y7],[y10,y0,y0c,y4,y1,y3,y5],[y0,y2,y4,y1,y9,y1z,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10:LN true stop_T 6 stop_d_6_10:=lSF (nl:=404) (nx:=stop_x_5) (dH stop_P 347 47 [0xfd24db3b90fd2b4fd2b663fd2b4d2fd24e4b933cb33d03e42323fd2b323fbdfd2a623232323e2d0332f6a3f6b3d03e2d03e4fd2b83e0fd2b9223e123e123e02,0x3323e023e0fd2b93e0f112d9d93c5d2fd255f31f31cbcb2233d2c5c5d23fd256fd25723b33d2fd258c53d2b3fbec5fd2bab3fd25bfd2bb33fd2bcfd2bd3323fd,0x2be2323323e023e0d0323e0233fd08d3d023f113b3d93d2fd25cc53e0d03fd2bf3d03e1d03fd2c0fd2b83d03e0d03fd03b3fd2b9332fd25df1132fd25f323e2d,0x3f9f3d03e2d03e1cb32fd261fd26233cb33d0334f51d04f5194343c73e14a4f3bfd263cdf513343393c7cd1fd2b843fd2c1913fd08ef513fd264fd2aafd265f,0x19fc1433fd2c24f0934f194f51d034f3bf51fd2c44343f51cd3cd3f51334f3bfd266cdf5133433fd2b8303d04ab114fd2b9934e13b1f3b0b143cbf0dfd2b3d03,0xe2fd2c530c39fd2c593c349fd2b9fd267fd091b9fd2bf12]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_11:List (List Nat):=[[y0,y2,y1A,y1,y9,y3,y5],[yO,y0S,y2,y4,y9,y3,y5],[y3L,y0,y2,y4,y9,y3,y5],[y0S,y0,y2,y4,y9,y3,y6n],[y0S,y0,y8,y4,y9,y3,y5],[yO,y0,yL,y4,y9,y3,y5],[y0,y2,y4,y9,y3J,y3,y5],[yO,y0,y8,y4,y9,y3,y5],[y0T,y0,y8,y4,y9,y3,y5],[y08,y0,y8,y4,y9,y3,y5],[y0,y14,y8,y4,y9,y3,y5],[y15,y0,y8,y4,y9,y3,y5],[y0,yu,y8,y4,y9,y3,y5],[yG,y0,y8,y4,y9,y3,y5],[yG,y0,y4,y9,y3,y5],[y0,y8,y1E,y4,y9,y3,y5],[y1F,y0,y8,y4,y9,y3,y5],[y0,y8,y4,y0k,y9,y3,y5],[y0v,y0,y8,y4,y9,y3,y5],[y6o,y0,y2,y4,y9,y3,y5],[y6p,y0,y2,y4,y9,y3,y5],[y0,y2,y4,y9,y1z,y5],[y3K,y0,y2,y4,y9,y3,y5],[y0,yu,y4,y0k,y9,y3,y5],[y0,y2,y4,y0k,y9,y3,y6q],[y3M,y0,y2,y4,y9,y3,y5],[y0,y2,y1A,y9,y3,y5],[y0,yh,yL,y4,y1,y3,y7],[y0,yh,y0l,y4,y1,y3,y7],[y2W,y49,y2,y1,y3,y5],[yV,y0,y8,y4,y9,y3,y5],[yj,yV,y0,y8,y4,y3],[y0,yL,y4,y02,y3,y5,y7],[yj,y0,yL,y4,y3,y7],[y0,y8,y1h,y4,y1,y3,y5],[yl,y0,y8,y4,y9,y3,y5],[yl,yj,y0,y8,y4,y3],[y1i,y0,y4,y1,y3,y5],[y0,y1b,y8,y4,y1,y3,y7],[y0,y8,y2,y12,y4,y1,y5],[y0,y0w,y8,y2,y1,y3,y5],[y0,yu,y4,y9,y3,y5,y7],[yG,y0,y4,y9,y3,y5,y7],[y0,y8,y0i,y4,y9,y3,y5],[yJ,y0,y8,y4,y9,y3,y7],[y0,y8,y4,y9,yK,y3,y5],[yR,y0,y8,y4,y9,y3,y5],[yj,y0,yu,y8,y4,y3,y7],[yJ,y0,yu,y8,y4,y1,y7],[yR,y0,yu,y8,y4,y1,y5],[yj,yG,y0,y8,y4,y3,y7],[yG,y0,y8,y4,y1,yK,y5],[y0,y8,y4,y1l,y3,y7],[y4a,y0,y8,y4,y1,y3,y5],[y0,y8,y29,y4,y1,y3,y5],[y0,y8,y12,y4,y1,y5],[y0,yu,y8,y4,y2b,y3,y5],[yG,y0,yu,y8,y4,y1,y5],[yJ,y0,yu,y8,y4,y1,y5],[yG,y0,y0w,y8,y1,y3,y5],[y0,y0w,y8,y1,y3,y5],[y1B,y0,y4,y1,y3,y5],[yj,y0,y0l,y4,y3,y7],[y0,y0l,y4,y0K,y3,y5,y7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11:LN true stop_T 6 stop_d_6_11:=lSF (nl:=404) (nx:=stop_x_5) (dH stop_P 296 120 [0xfd092b9fd2c012331fd2c11d24d93fd26afd26bfd08e3dffd26cc5dfcf4fd26e3fce34fd2c63cf34fd2c2f093f19fd2c7fd2c2f3c3f19fd2c834fd2c24fd26ff,0x19fd2c94d03d0334fd2ca43fd2c9d033f19fd2cbf5131311cdfd2cafd0911133fd2bf33fd2cdfd27033fd2c9f51d03d03e013fd2c41fd2cefd2cbfd0921133fd,0x2c03d2f0d3d023e0aa01e4a1d2d96060fd094d9006560e0d2c5d2cbc5bf0e15060fd272b30b903fd2cf63b3b3fd273c50df0e0b3f52c50600fbf0e0660e0c10e,0x60c12d0c7a12fd091fd09512fd092fd09633d0fd2d04f3b343fd2d24d034fd2d0343fd2d2d03f19fcef3bcf33599fd2d34fd2d044c3f3b30b900fd2d2003fd0,0x97fd2d36550e2b9fd276b9b9fd2c6fd091b9fd095b9fd0913f09340c3fd2c244f3b0fd2c800fd2c7fd092b9fd096b9fd0920b96c30e04cb3220e2534]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_12:List (List Nat):=[[y6r,y0,y2,y4,y1,y3,y7],[yV,y0,y8,y4,y9,y3,y7],[y0,y2a,y4,yo,y3,y7],[y0,yL,y2,y4,yo,y3,y7],[y0,yL,y4,yo,y3,y7],[yl,y0,yL,y4,y02,y3,y7],[y0,yL,y2,y4,y02,y3,y7],[y0,yL,y4,y02,y3,y7],[y0,y2N,yL,y4,y1,y3,y7],[y2O,y0,yL,y4,y1,y3,y7],[y0,y8,y1h,y4,y1,y3,y7],[yl,y0,y8,y4,y9,y3,y7],[y1i,y0,y4,y1,y3,y7],[y0T,y0,y2,y4,y9,y3,y7],[y08,y0,y2,y4,y9,y3,y7],[y0,y14,y2,y4,y9,y3,y7],[y0,y8,y2,y12,y4,y1,y7],[y15,y0,y2,y4,y9,y3,y7],[y0,yu,y2,y4,y9,y3,y7],[yG,y0,y2,y4,y9,y3,y7],[y0,y0w,y8,y2,y1,y3,y7],[y0,y8,y4,y3N,y3,y7],[y4a,y0,y8,y4,y1,y3,y7],[y0T,y0,y8,y4,y9,y3,y7],[y0,y8,y29,y4,y1,y3,y7],[y08,y0,y8,y4,y9,y3,y7],[y0,y8,y4,y6s,y3,y7],[y0,y14,y8,y4,y9,y3,y7],[y0,y8,y12,y4,y1,y7],[y15,y0,y8,y4,y9,y3,y7],[y0S,y0,y8,y4,y9,y3,y7],[yO,y0,y8,y4,y9,y3,y7],[y0,yu,y8,y4,y9,y3,y7],[y0,yu,y4,y9,y3,y7],[yG,y0,y8,y4,y9,y3,y7],[yG,y0,y4,y9,y3,y7],[y0,y8,y1E,y4,y9,y3,y7],[y1F,y0,y8,y4,y9,y3,y7],[y0,y8,y0i,y4,y9,y3,y7],[y0,y8,y4,y0k,y9,y3,y7],[y0v,y0,y8,y4,y9,y3,y7],[y0,y8,y4,y9,yK,y3,y7],[yR,y0,y8,y4,y9,y3,y7],[y0,yu,y8,y4,y2b,y3,y7],[y0,y8,y4,y2b,y3,y7],[yG,y0,yu,y8,y4,y1,y7],[yR,y0,yu,y8,y4,y1,y7],[yG,y0,y0w,y8,y1,y3,y7],[y0,y0w,y8,y1,y3,y7],[yG,y0,y8,y4,y1,yK,y7],[y1B,y0,y4,y1,y3,y7],[y0,y0l,y2,y4,y0K,y3,y7],[y0,y0l,y4,y0K,y3,y7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_12:LN true stop_T 6 stop_d_6_12:=lSF (nl:=404) (nx:=stop_x_5) (dH stop_P 293 27 [0x422d9d90600fd27e0e0600bb033b3600350806fd27f3b4c5c50600fd2800e0600c5f170e1c5c5fd2813f31f0dd2d2f0df0dfd2d5fd2d6d2c5d2c5cbf0dfd2d50,0xbbfd2d6060fd282fd2d7b3b90fd2b43fd2d863b3fd2d7fd2b4fd283c5c560c1c130e0c10e0600c102b3d9d2fd285c53e0fc23fd2bcfd091fd095d03fc23e3d03,0xfd2db3fd2c53fd2db3fd2befd092fd09600d2340400b9dff26d9fd289fd28ac5b9d0d23e5b9b9fd2dcfd091fd095b9fd091b9d0fd2dc3fd2ddd9d9dffd28bc5c,0x533d0fd2de3fd28cd0fd2b1d033fd2ded03e0d0e0fd2df33d0fd2e0d0fd2e1fd2de3d0fd2e23d0fd2ded03d0fc0d0fd2e3d033fd2e4d03e0d0fd2e533d03fd2e,0x33e0d0fd2e6fd2df3d03fd2e433d0fce3fd2e03e0d0fd28ed0d23e20c39fd2de99c3fd2d39fd2e00fd2e200fd2e1fd092fd096b9fd092b900fd2e40b93d06c33,0xe040e03e0fd291d03322d03d03]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6:List (List Nat):=(((stop_d_6_0 ++ (stop_d_6_1 ++ stop_d_6_2)) ++ (stop_d_6_3 ++ (stop_d_6_4 ++ stop_d_6_5))) ++ ((stop_d_6_6 ++ (stop_d_6_7 ++ stop_d_6_8)) ++ ((stop_d_6_9 ++ stop_d_6_10) ++ (stop_d_6_11 ++ stop_d_6_12))))
theorem stop_l_6:LN true stop_T 6 stop_d_6:=(LNa (LNa (LNa stop_l_6_0 (LNa stop_l_6_1 stop_l_6_2)) (LNa stop_l_6_3 (LNa stop_l_6_4 stop_l_6_5))) (LNa (LNa stop_l_6_6 (LNa stop_l_6_7 stop_l_6_8)) (LNa (LNa stop_l_6_9 stop_l_6_10) (LNa stop_l_6_11 stop_l_6_12))))
def stop_x_6:=t16 stop_d_6
set_option maxHeartbeats 0 in
theorem stop_n_6:821=stop_d_6.length:=by decide +kernel
def stop_d_7_0:List (List Nat):=[[yy,y0,y2,y4,y0g,y3,y7],[yy,y0,y2,y4,y1,y2P,y3,y5],[y0,y2,y4,y0g,y3,y5,y7],[y0,y2,y4,y0g,y3,y7],[y0,y2,y4,y1,y2P,y0g,y3,y5],[y0,y2,y4,y1,y3,y5,y4b],[y6t,y0,y2,y4,y1,y3,y5],[yJ,y0,y2,y4,y1,y0g,y3,y5],[y0,y2,y4,y1,y3,y5,y6u],[y0,y2,y4,y1,y3,y5,y6v],[y2h,y0,y2,y4,y1,y3,y7],[yj,y2h,y0,y2,y4,y1,y3],[y0x,y6w,y0,y2,y1,y3,y5],[y0,y2,y4,y1,y3,y5,y6x],[yg,y0x,y2,y4,y1,y3,y5],[ye,y0x,y2,y4,y1,y3,y5],[y0x,y0,y2,y4,y1,y3,y5,y7],[y0x,y0,y2,y4,y1,y3,y7],[yj,y0x,y0,y2,y4,y1,y3],[yy,y0,y2,y4,y1,y4c,y3,y5],[yw,y0,y2,y4,y1,y3,y5,y2i],[y0,y2,y4,y1,y3,y2i,y7],[y3O,y0,y2,y4,y1,y3,y5],[y0,y2,y4,y1,y4c,y3,y5],[y0,y2,y4,y1,y3P,y3,y5],[y0,y2,y4,y1,y6y,y3,y5],[y2Y,yw,y0,y2,y4,y1,y3,y5],[y2Y,y0,y2,y4,y1,y3,y7],[yy,y2,y4,y1,y3,y5,y0D],[yy,y2,y4,y1,yo,y3,y5],[ye,yw,yy,y2,y4,y1,y3,y5],[ye,yy,y2,y4,y1,y3,y7],[yy,y0,y0c,y4,y1,y3,y5],[y21,y0,y2,y4,y1,y3,y5],[yy,y0,y8,y4,y1,y3,y5],[yy,y0,y2,y4,y1,yK,y3,y5],[y0T,y0,y2,y4,y1,y3,y7],[y0,y2,y4,y1,y3,y7,y4b],[y6z,y0,y2,y4,y1,y3,y7],[y21,y0,y2,y4,y1,y3,y7],[yl,yy,y2,y4,y1,y3,y7],[yy,y0,y8,y4,y1,y3,y7],[yy,y0,y2,y4,y1,yK,y3,y7],[yd,y0,y2,y4,y1,yU,y3,y5],[y0,y2,y4,y1,yU,y3,y5],[y0F,yd,y0,y2,y4,y1,y3,y5],[yd,y0,y2,y4,y1,y3,y5,y0B],[y2c,yd,y0,y2,y4,y1,y3,y5],[yg,yd,y2,y4,y1,y3,y5],[ye,yd,y2,y4,y1,y3,y5],[yd,y0,y4,y1,yf,y3,y5],[ym,yd,y0,y4,y1,y3,y5],[yd,y0,yh,y4,y1,y3,y5],[y0d,yd,y0,y4,y1,y3,y5],[yd,y0,y2,y4,y1,y3,y5,y7],[yd,y0,y2,y4,y1,y3,y7],[yj,yd,y0,y2,y4,y1,y3],[y0,y1m,y2,y4,y1,y3,y5],[y0F,y0,y2,y4,y1,yn,y3,y5],[y0,yh,y2,y4,y1,yn,y3,y5],[yN,y0,y2,y4,y1,yn,y3,y5],[y0,y2,y4,y1,yn,y3,y5,yD],[y1a,y0,y2,y4,y1,yn,y3,y5],[y07,ya,y0,y2,y4,y1,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0:LN true stop_T 7 stop_d_7_0:=lSF (nl:=821) (nx:=stop_x_6) (dH stop_P 1565 78 [0xe0c60e29b4090b30e2c60e1c60e0330e1293292830e533b3009b30e6b3100b314b30c001b30090e0c60c60c600c600c60c60c60c60e1bb00bbc6c63c6cb39e1,0xb2f26009b2bb0bb0bb0bb0e2f4a99b3f4bb800b34f1c009f4a3920e2838b30808383040013130b3dc023230e0885033c013312b30123320e2b321210e3801dc0,0xbd3230013130dc102dc23230e483140430300131304202f0c2e032322332623302e0f202e0b42e00202e2033002014122bf0255241b5212e8c4b5512e015b32e,0x31b32122c42e3b32b3220022530846c003030b5131304202b32e03232e4c4892e0bb72e2902e0144b3b3c422841b3b31700114400f2e40b92024202c42f2e2c4,0xf1b4433828338223ba32bbd32e402f362e4f283329f4090224141224425182815812b5b5221f032ea44226316283202a0e083800448383dc0e1303002002dc0f,0x2740232300b40e020810cb3321331002332dc180bf01dcdcbfbfdcdcbfbfdc0f270dc2e0831236313132e5102302b3b30e0858b3cbb33cb3bbbb131300fd09f0,0xf230b323321b300b3182253282e036326131302e61023022a020e0f17033020fd09ff23002b4233220e2b4004400bf0220e12205330bd8bd00887b39a7b3e033,0xfd0a00f2f0b3880b3a4f370093003300fd0a0f2f008800880e2f2e0e14400bf0aa89828fd03efd03e9cb22448998fd0a1fd0a199fd0a1f3799308800408303,0x48103b5301720122332100b42010e1b30e2b30e1b30e08c180860e3b200c7cf060f1b0e3b88c10800c10e0b84090b2260280e26033020b8b8002b423320e3c10,0xe0d9d900bf0e3838b3cbdc0e0808383090e0303b30dc0f2723230e2c1c103300fd09ff2323320e1cbcb00bf030880090830398003ba300d302b40044223320e3,0xdc0e2b3b3dc0f840e1b30e093003300fd0a0f2f8e10e2f280e1c5c500bf0e18c180860e3b2f2600c7cf060f400e3f848c10800c10e0fa5b290b20f1c2260280b,0xb0cb2f2cf70b015b0f56b0f2cf66f660308b0cbb03131313cbcbb0fd0a3b0f41fa6b0b0233210012bcab0b0cbb06b601fd0a4f57715b6115b660b62200b077b,0xf297008ab0bbb02e1bbaabbb0b0f58b0e0aafd0a57b0b054b67b67fa777b61e05b61b6fd0a6fd0a61e0551b6f7111b1755b6b6f38b65b022bcbc22b0b1b0b00,0xb6b6b0b01515e0b6b6b0e0b6f24b0b011ab0b412001aa1b0b011ab02f70b02e0b0fd0a7b0b0fd0a7f71b0b0aaf53f14b0b07171151c7c711f571e2011b1fd0a,0xaf581e4f42f851e1b11e2f721101e0071e17b01e251aa1e2b1b0b011b01e2b018f41b44004f5900f86fd0abf38f2c7b6f72b0f73b0fd0acd3b77b63380e08a33,0xb0882f56b0fa6cbb02b42332fa800f8700b0fd0abb0b0fd0abfc9bbaabb3b0f24b03f88b0e0aafd0acd3b0b61b61b6e011b6e0b0b558b51e055b5b0182b0b022,0x112bfbfb0b1b0b01551b0e1550838bcf02bccb13312bc1323321001bcbcb0f02fcab0bcbcabcf183bcbcb0f74bc1f5a1bcfca51fd0ad10505605f76b06bcf021,0xbc01bdf02f02bc0011bc2e31e020b722172e11021221c2212b7b72e1f772e3fa9221122b7f6c22]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1:List (List Nat):=[[ya,y0,y2,y4d,y4,y1,y5],[ya,y0h,y0,y2,y4,y1,y5],[ya,y0,y2,y4,y1,y2d,y5],[y0J,ya,y0,y2,y4,y1,y5],[y4e,ya,y0,y2,y4,y1,y5],[ya,y0,y2,y4,y1,y5,y0R],[y2Z,ya,y0,y2,y4,y1,y5],[ya,y19,y0,y2,y4,y1,y5],[yg,ya,y2,y4,y1,y5],[ye,ya,y2,y4,y1,y5],[ya,y0,y2,y4,y1,yf,y5],[ym,ya,y0,y2,y4,y1,y5],[ya,y0,yh,y2,y4,y1,y5],[ya,y0,y2,y4,y1,y5,y0O],[yN,ya,y0,y2,y4,y1,y5],[y0d,ya,y0,y2,y4,y1,y5],[ya,y0,y2,y4,y1,y5,y7],[ya,y0,y2,y4,y1,y7],[yj,ya,y0,y2,y4,y1,y5],[yj,ya,y0,y2,y4,y1],[y6,y2,y4,y1,y3,y5,y0D],[yg,y6,yh,y2,y4,y1,y3,y5],[y6,y2,y4,y1,yo,y3,y5],[ye,ym,y6,y2,y4,y1,y3,y5],[ye,y6,y2,y4,y1,y3,y7],[ye,yj,y6,y2,y4,y1,y3],[y2e,y0,y2,y4,y1,y3,y5],[y6,y0,y2,y4,yf,y3,y7],[y0,y2,y0Z,y4,y1,y3,y5],[y6,y0,y2,y4,y1,y9,y3,y5],[y6,y0,y2,y4,y9,y3,y5],[y6,y0,yh,y2,y4,y1,y3,y7],[y2S,y0,y2,y4,y1,y3,y5],[y0,y13,y2,y4,y1,y3,y5],[yP,y0,y2,y4,y1,y3,y5],[y6,y0,y8,y2,y4,y1,y3,y5],[y6,y0,y8,y4,y1,y3,y5],[yE,y6,y0,y4,y1,y3,y5],[yj,y6,y0,y2,y4,y3,y7],[yP,y0,y2,y4,y1,y3,y7],[yl,y6,y2,y4,y1,y3,y7],[y6,y0,y8,y2,y4,y1,y3,y7],[y6,y0,y8,y4,y1,y3,y7],[yE,y6,y0,y4,y1,y3,y7],[y0o,y0,y2,y4,y1,y3,y5],[yj,y0o,y0,y2,y4,y1,y3],[yj,y6,y0G,y2,y4,y1,y3],[y6,yc,y2,y1d,y1,y3,y5],[yd,y6,y0,y2,y1,yU,y3,y5],[y6,y0,y2,y1,yU,y3,y5],[y0F,yd,y6,y0,y2,y1,y3,y5],[y0F,y6,y0,y2,y1,y3,y5],[y07,yd,y6,y0,y2,y1,y3,y5],[y07,y6,y0,y2,y1,y3,y5],[yd,y6,y0,y1x,y2,y1,y3,y5],[y6,y0,y1x,y2,y1,y3,y5],[yd,y6,y0,y2,y1,y3,y5,y0B],[y6,y0,y2,y1,y3,y5,y0B],[y2c,yd,y6,y0,y2,y1,y3,y5],[y2c,y6,y0,y2,y1,y3,y5],[yd,y0,y2,y1,yn,y3,y5],[yd,y0,y2,y1,yi,y5],[yd,y0,y2,y1,y3,y5,yk],[yg,yd,y6,y2,y1,y3,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1:LN true stop_T 7 stop_d_7_1:=lSF (nl:=821) (nx:=stop_x_6) (dH stop_P 2502 102 [0x1c21e301121c4ccc41121221e121cc1e2c41e0cc1e0c41e1c211f0f1e0faa1e0210121e2f78121e2c4f0ac41122c41e0f39121e121e22e111211211221e1b711,0x71e02121e22e5c2fc322f3af4c120b722171e00212faa2e0112e3f5b22d6f3d221e12f0811271c21c21e0b71e0712121e62e01121e021f771e70b9021fd0b211,0x112f5c1f8a11c21f5d01e3b7117101211f5e1e121212121e1b71e072121e021e52e01121e021e82b711071c21c21e0b71e071f4d121e0c4fd0b3c421fd0b311,0xc41e0f7912e1020207207227d602f5f0722c42c420f042bb72e202c4bb00bb2cccc2f6000cc20f04bb7200f0407020da2dada011c40c20717007107fcb07707f,0x8fa91c21e0d5117f121f5b1e3001f12c2f4ec2100110d517011d517110f8b01f61225f182121c2f1ecccc0202c2e02c22e0cccc1010c2c2ccc2ccc2f2ac2c21,0x121120220221001c2c2100122af14ccf01ccccfd0b9f4e2c2c22ccccf01f14cccc1e621f0a01711f46fd0bbf601e001e0b71e0711fabf4f112da11f7ec2c21,0xe0f461e0f6215b9212100b90e1202c2101e00b90010100c2202cc00211202201e00012c202005b900b90e010c210b90e0c21e0f8c1e0fc3112f0a1107101e0b7,0x1e071cc121e4f83cccc11ccc211c21cc1e0cc10b9202f79212100b90020fd0bd00f8b2020f0a0072c2c2f6200ccfac0fad00c20f8d0b90e0ba00d30100b71070,0x212da1f2b112e4cc2f3920ba2bbd32e202fcc02020d320ba2e0da2da202fd0bd0f8e2bb00bb2ccf2acc2daf7af8f00ccf7b20babbd3200ba0d30dac8f2b1e32f,0xa11071c21c21e0b71e07101e6c8dada121fd0bebf1f6111c2c21c81e1c811f0311da1f2b21e32fd0be1bff631c21c211c811f03daf2bba21212121e0c811f03,0x2121bf2bf21f032b5c8122da2da21b5b512c2cc21bcc81f0320f292e0002f5f00b900ce20b9220620e232230b50bd8bdfd0bf0e09bd0cdf58f60bb00bbf7cbc7,0xfa788f027dede7defcb7e0d4ded4b4e173b3b33deb5dee1d4de7d400b40f7d0b4dede880b44b11001f71f4e00ba30e0303ba00b4f7d0e0fd0c0880e0f38880e0,0xfd0c0f8b0e1bb00bbb6b400bb0bb0bb0bb0e211bf1bf1b51e0bf1bf1b51b4bf1e601b61e3f6115b611b41b41e13380b03311533b0182b0cb123321001b0b1b0b,0xb6b655b0b055b6b6b0b03e4f113f24c63e7f113f2af11fd0c1f11f903e2c633c6f913e5f7f3e6f113f113f43318311b11e03031b611831311f5a121331e131e,0x1f4414f421f74191f5a1f924fabfd0c24cdc0f7c80b601cd1b01010f431833113431b6f851e0fcd1fd1ab1134311f4f1e0fd0c21e04c03c03cd1c0f641e25b61,0xf65b611331cd1cd1e5f4330f44044f724f62fd0adf9380b1bb00bbf43bcb03380b0331153301820b022332100100b90e055b01010b9550e0b018183e01b33b13,0xb11b0b01e233b011813b5131e0b012113b5311fc31e25b011b01b01a1e5b01308800b5f59330103301820112332100b420100b90e2f9300b9060e2fa11fcf1f5,0x9040f734facf47480b1100110b900b9b6b00e0fd1b10fd1b20e0cf0c7006c300c3fad0e0f470e0b8c10e2c30c100c100b900b9f65b60b0c70b90b9060e3cf3b0,0x30b90505b9b0b00b0330e0b00a003430f21f8d50050303b10b900b900a0b90b955050050b01e3331e2818151b61e241e0f2b10108181b11e0801501001e20103,0x8800bafa83308033088204223320e1b90e2f90fa1fd1b30f940e0b9060e1fa10e0ba30e2303ba00b4f7d0fd0c6880fc9880e0fd0c6f8e0e1bb00bbf91b400bb,0xbb0bb0bb0e2bf00fd1b50fa8090f889f7af47fd1b380c3bb00bbf433b900b9f7fcfb00e0fd1b60fd1b70e0cf0c7006c300c3f8f0e0f470e0f94c10e2c30c100,0xc100b900b9fd1b8cfb00c70b90b9060e2cf03b030b90a00b933b0e00330e0b00a003930f21f7b0e2303f210b900b900a0b90b90a0e2b001813133b6118313110,0x121331e0b41e2b5f0ef0e1e0bf1b51b6b51e4f0e1e1bf1b61e2f0e181b5151b61181e2f0e121e2b5f0ef0e1e0b5b51e581e201bfb51e0b611b41e2f631bf1bf1,0xb51b4bf1e05b611b41b41e153151575572556aab35e0115a551125a5e0fc4151b751551a5b0fd07e2fd1b95b0faef2cf67b01fd1bcf18f2cf18b0151b0f18f18,0xf66b0f2cb0f660508fd1bdf2cf2cfd1beb0e0515b0fd07eb0fd1bfb0fd1c0fd1c1b0b0211210012abcfd07eb0f69aa0880bcbcfd07eb021121001f14fd0c8f14,0xf14b0b0f95fd0c9fd0c9f80b0b0151b72b7fd1c5552582112e31021b72e0b75b752fb1f6c2e1fb22e0f5022c22112e1b7212b7b05b7b721b02b015522b7552fd,0x1c9fd0ca28252e2fd1ca11572e310212e0b71122b601fd1cbfd1cc5b6fd0a4fd1cd710e31510600600fd0a40e0508b6101b60751e00b6202fd1ce60212100151,0xb6fd1cf550580112fb30221120e3600600110b6f02b0bcbc2fd1b9b0225b0bcb4227b0e07b0fd1d1b0b07fd0cbfd1d2fd0ccfd0ccfd1d3b0b0bc55bcfd1d4b0,0xb07b0b055fb4fd1d67b55fd04a7e2afaef69ab7b755b7b75fd1cbfd1cf577557fd04aafd04af6d7f96a7b755fd04ab75fd04af6d7f975a5f98afd1da55b75e0b,0x75f995e0f9aa55a5f9bfb5a5fd1df5e10011fb1fd1c91fd1ccb6115b01b000fd0cefd1e0fd1e1fd0ceb6b67b6fd1e2b6b67b1b6fd1e3b61fb6b611551fd1e5b6,0xfb4fd1e655b670202b0b077007b07fd1e7fd1e87aa002b0b022aa2ce00ce0a0a7b0fd1d1b0b07af96a7fd1e07b0b0fd1e9b0e0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2:List (List Nat):=[[yd,y6,yc,y2,y1,y3,y5],[ye,yd,y6,y2,y1,y3,y5],[yd,y6,y0,y1,yf,y3,y5],[ym,yd,y6,y0,y1,y3,y5],[yd,y6,y0,yb,y2,y1,y3,y5],[yd,y6,y0,yh,y1,y3,y5],[y0d,yd,y6,y0,y1,y3,y5],[yw,yd,y6,y0,y2,y1,y3,y5],[yd,y6,y0,y2,y1,y3,y5,y7],[yd,y6,y0,y2,y1,y3,y7],[yj,yd,y6,y0,y2,y1,y3],[yJ,yd,y6,y0,y2,y1,y3,y5],[ya,y0,y2,y1,yn,y3,y5],[ya,y0,y2,y1,yn,y5],[yg,y6,y2,yn,y3,y5],[y6,yc,y2,y1,yn,y3,y5],[ye,y6,y2,y1,yn,y3,y5],[y6,y0,y1m,y2,y1,y3,y5],[y0F,y6,y0,y2,y1,yn,y3,y5],[y6,y0,yb,y2,y1,yn,y3,y5],[y6,y0,yh,y2,y1,yn,y3,y5],[yN,y6,y0,y2,y1,yn,y3,y5],[y6,y0,y2,y1,y3S,y3,y5],[y0J,y6,y0,y2,y1,yn,y3,y5],[y6,y0,y2,y1,yn,y3,y5,yD],[y6,y0,y2,y1,y3,y5,yD],[y2R,y6,y0,y2,y1,y3,y5],[y1a,y6,y0,y2,y1,yn,y3,y5],[y6,y0,y2,y1,yn,y0M,y3,y5],[yJ,y6,y0,y2,y1,yn,y3,y5],[yg,y6,y2,y1,yi,y5],[ye,y6,y2,y1,yi,y5],[y6,y0,y2,y1,yf,yi,y5],[ym,y6,y0,y2,y1,yi,y5],[y6,y0,yh,y2,y1,yi,y5],[y6,y0,y2,y1,yi,y5,y0O],[yN,y6,y0,y2,y1,yi,y5],[y0d,y6,y0,y2,y1,yi,y5],[y6,y0,y2,y1,yi,y5,y7],[y6,y0,y2,y1,yi,y7],[yj,y6,y0,y2,y1,yi,y5],[yj,y6,y0,y2,y1,yi],[y0h,y6,y0,y2,y1,y3,y5],[y6,y0,y2,y1,y2d,y3,y5],[y6,y0,y2,y1,y3,y5,y0R],[y2Z,y6,y0,y2,y1,y3,y5],[ya,y0,y2,y1,y3,y5,yk],[yg,ya,y6,y2,y1,y3,y5],[ya,y6,yc,y2,y1,y5],[ye,ya,y6,y2,y1,y3,y5],[ya,y6,y0,y2,y1,yf,y3,y5],[ym,ya,y6,y0,y2,y1,y3,y5],[ya,y6,y0,yb,y2,y1,y5],[ya,y6,y0,y2,y1,y3,y5,y0O],[yN,ya,y6,y0,y2,y1,y3,y5],[yw,ya,y6,y0,y2,y1,y5],[ya,y6,y0,y2,y1,y3,y5,y7],[ya,y6,y0,y2,y1,y3,y7],[yj,ya,y6,y0,y2,y1,y3],[ya,y6,y0,y2,y1,y0M,y5],[yJ,ya,y6,y0,y2,y1,y5],[y07,ya,y6,y0,y2,y1,y5],[ya,y6,y0,y2,y4d,y1,y5],[ya,y0h,y6,y0,y2,y1,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2:LN true stop_T 7 stop_d_7_2:=lSF (nl:=821) (nx:=stop_x_6) (dH stop_P 2430 74 [0x552562112fd1bdf952fd1c52fb21b71b72100177b7571515fd1d277557fd1e17fd1ea77b7fd1eb7fd1ecfd1edf9cb711fd1effd1f0050b3b6b677b67fd1f177f,0xd1f27b65511b4fd1bef80b4f5011fd1ca10011515fd1d3775f97577b6fd1e2b6e0fd1f311fd1f4b65522bcbc22f18b1b0b01515f185f985f18b6b6b0b000fd1e,0xcfd0cfb6b6b0e0b6fb7b0b011ab0b4121aa100b0b011aa2f67b02e0f53fd0a7b0b0f14afd1daaf14fd1e3f14b0b0fd1edfd0a7fd0a7fd1f3b0b02511525e0f9c,0x5171711c7c711fd1cd1e1b11e1fd1d41e0f991e1fb61e1017fd0aafd1e91e2fd1f6fd1f71e1fd1f81101e171e007b01e251aa1e2b1b01e0f9a1e1b0b01e1b012,0xa2ae07f2cfd1bf22aafd1c0b4b600b6fb800fd1faf9bfd1e5d3fb47fd0abfd1f4f2c7b6fd1f8b0fd1fbb0b6aa0880e02fd1bcb0fd1c1b0b02b42aa2fd1fc00fd,0x1fdd3fd0ab0a0ab0b0d3afb5ad3f9dd300b0b0fd1effd0abfd0abfb9b0b0fb7b0b0fd200b0b0b61b61b6e211b6b055b558bf112b0b022112b1b11515b0b0f035,0xfd1df5f03bfbfb0b0fd1f0fd0d0b0b02121557f2c11210152e2fd2012112211bcb42e3f9e2e0f0222fd2032e1fd0d12fd2042ccd62112e4d61b7bc12662d62d6,0x2d622fd0d122cc2fd20522fd20622da2d6b72bcda2fd2072fd2087272272da27dafd2092bc72da77d6272fd0d17fd20a22cccc2bcccfd20bbcfd20cccfd20dcc,0xbc772dada2dadabcfd20efd20fbcfd210fd21100700b40b0070780bcb40c40c40e27b007fd1d1bcb4b407c470c47f9efd2090e1bcb0fd212bcfd213b0c4b0fd2,0x1400b0bcc4bcfd215bc00fd216fd21700c427f0227fd1d21212e1772fd203d6726d6d62f02b5a7d6fd2187fd2195f955fd21ad611f1af1a211210017f02b4b40,0xb3d6d60f02b5b37fd21b7bd7fd1d31b41b4e07e0fd204fd20a77fd21c5f80511b4b4fd21d11fd0d31fd21e0fd21f0fd2201b6bcf021bc12bce108bc80bc78bcb,0xcfd219fd0d4fd0d4fd21cbcb02bc1521121001bcbcb0f02fd221b0bcbcaf185fd20bfd212b0fd0d5bcbc2e0fd21323fd21a252552fd1d4fd20cbd7fd214c0cdf,0xd222bc1fd2231bcfd2215fba10505fd20d06005bc21bc12bc2e182822b582e0fd21d25fd225522112e31021af02d6b0fd226112fd2152f022bcfd20efa1060fd,0x21ebdf02fd228b01bc010e0fb40e06fd20f0e160060e1fd21f080800b58fba0fd2290fd22a5050b00f0e112121001021008e0007055fd22b2bc1121120e2fd1d,0x60e06fd21000bc0060e0bcf0ebd700fd211fd216d4b1fd2201bc2fd2172b5bd716bc17bd21212020e070b500a07e0d607a0c4f0400fd22d07007a07f960bc70b,0xc7c47f040e1bcaabcae1fbc00abcabcabc0f220f22f22f0400a1070b51055707fd22f07707116d507f0817517f97171717d5117117fb05fd230551151551fb01,0x1d510f8101fd2321e13355f185f9815751f185fd233c25aa05565e2bc5e3a5e0a5fd2345e011515511af1410a60bcbc55a11a1001f53f53aaf14afd1daccae2f,0xd0d7fd230bc55bcae11cd1e45f991e261f6d0171fd0d8fbc1e2511fd235fd23611bcf221e3fd06351151e0fd23713355051575105fd238a05e105505151e005b,0xc55a5e015155150105051105055115e000550505605e11551051e0fd2391e07116f6d1107151a1bc1e0b71e0fd23a11331e05f9a11aa1e1a51e151a1e00e0f9b,0x60e11070100fd23b60060e0fd0d900f810e1f6d007055fd23700afd23c0fd23d5050fd23ebc10f221f8211600a61010e0baba0d3a0d3fb50bc0bcbad3ba0d30,0xe0fd2400a0606f220f22bc0baa06ba00fd0d90fd2410bcafd234abcf22ae1fd242fd24300afd244bcabcaf22c8f82600a1e36f6d11071515101e4b5151e3f22f,0x221e0fd05e1fd0dabf1fd23211551e1f221f82bc1e7fd05efd0da1bffd2451515f22f82ba1e1b5e01f0351f03fd1df1bc1bc1f03c8bf55fd05ebcfd05ef22bff,0x22bcbfc811fd05ec8bc5a55115bcc811ac81e3881107121fd246121e371e2c411fd2011e0f0f1e1f0ac4c41fd2471e12211c211fd248fd2491e121e52e017118,0x181e12115212121e021e071e601e5601121fd0b21101711818fd24a1fd24b1fd24c1151b001211fd24d1e371e62b51188121512121e3211221e12121e1011fb1,0x1e8b66fd24e01fbd1161fd0db1161f6a1161fd25111c216f1d11fd2526161e5b71e222b52e1b72e0b52e172e1fd2532c42a2a2c42e402cec42f9e2e0c42f0402,0xfd24ec42c4c42e502c41b7727172f0a812fb2121fd2472121e3077be1727171717fd20317211fbd171272722fd25427210fd2552712fd256fd2572100110fd25,0x821fbe01b511b31b71161fd25ac401711c41fd25b21e0f50151b41fd0d31e4fd2041e1d51e1f6a11fd25c11c2f1211fd25dfd25e1e2352521515fd256fd0dd22,0xfd25f211221122112b1a22afd257fd0b9225522b72e015b0251155122fd24a2b721f6c5f9f152e0fd251f6c2e4fd25c112e1102122112235215150b921212115,0x211205560b9221b412212f3dfd2612212272e0f0a22c22fd2621e00212a2e0fd2482112b72e0fd252f3d2e0fd25d2208202b621216e110b92fd25e2c4fd263fd,0x2641202ba21212a22ba828822a2fd2492e402fd265ba2e1ba2ba02662e1fd2582e1fd0bd2fd266fd25f22ccba2fd267fd2682e111202ba1e621e42b511881215,0x12121e1221e1c8112e01fbe1121fd0be211221121e471e5221e1fd2691171e022121f0a2171e1c2c21122121e3b61e3fd26a1e127112f0a121212121e421e322,0x1e02211212e0f6cf9f2e1112e110212b7b722b7221c22122fd26b2b72e0fd26cf6c2e0fd26d2211221e2c21e2c41e3cc1e00171121f0accc411212e01cc1e2cc,0x1e2f0f1c4f0f1e2c21fd26e1e52f0a1107121fd26f121e2c411fd2051e0f0ac41122fd2701]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3:List (List Nat):=[[ya,y6,y0,y2,y1,y2d,y5],[y0J,ya,y6,y0,y2,y1,y5],[y4e,ya,y6,y0,y2,y1,y5],[ya,y6,y0,y2,y1,y5,y0R],[y2Z,ya,y6,y0,y2,y1,y5],[ya,y6,y19,y0,y2,y1,y5],[ya,y0,y2,y1,y5,yk],[yg,ya,y6,y2,y1,y5],[ye,ya,y6,y2,y1,y5],[ya,y6,y0,y2,y1,yf,y5],[ym,ya,y6,y0,y2,y1,y5],[ya,y6,y0,yh,y2,y1,y5],[ya,y6,y0,y2,y1,y5,y0O],[yN,ya,y6,y0,y2,y1,y5],[y0d,ya,y6,y0,y2,y1,y5],[ya,y6,y0,y2,y1,y5,y7],[ya,y6,y0,y2,y1,y7],[yj,ya,y6,y0,y2,y1,y5],[yj,ya,y6,y0,y2,y1],[yg,y6,y2,y1,y3,y5,yk],[y6,yc,y2,y1,y3,y5,yk],[ye,y6,y2,y1,y3,y5,yk],[ye,y6,y2,y1,y3,yk],[ym,y6,y0,y2,y1,y3,y5,yk],[y6,y0,yb,y2,y1,y3,y5,yk],[y6,y0,yh,y2,y1,y3,yk],[yN,y6,y0,y2,y1,y3,yk],[y6,y0,y2V,y2,y1,y3,y5],[yw,y6,y0,y2,y1,y3,y5,yk],[y6,y0,y2,y1,y3,yk,y7],[yj,y6,y0,y2,y1,y3,yk],[y0E,y6,y0,y2,y1,y3,y5],[y6,y0,y2,y1,y6A,y3,y5],[y6,y0,y2,y1,y2M,y3,y5],[y6B,y6,y0,y2,y1,y3,y5],[yg,y0y,y6,y2,y1,y3,y5],[y0y,y6,yc,y2,y1,y3,y5],[ye,y0y,y6,y2,y1,y3],[yw,y0y,y6,y0,y2,y1,y3,y5],[y0y,y6,y0,y2,y1,y3,y7],[y6,y2,y1,y0p,y3,y5],[y6,y2,y1,y3,y5,y0D],[yl,y6,y2,y1,y3,y5],[yg,y6,yb,y2,y1,y3,y5],[yg,y6,yh,y2,y1,y3,y5],[yN,yg,y6,y2,y1,y3,y5],[yg,y6,y2,y1,y0M,y3,y5],[yJ,yg,y6,y2,y1,y3,y5],[y6,yc,y2,y4f,y1,y3,y5],[y0b,y6,yc,y2,y1,y3,y5],[y6,yc,y2,y1,y04,y3,y5],[y6,y2,y1,y04,y3,y5],[y6,yc,y2,y1,y3,y5,yp],[y6,y2,y1,y3,y5,yp],[y0N,y6,y2,y1,y3,y5],[y4g,y6,yc,y2,y1,y3,y5],[y6,yc,y2,y1,yf,y3,y5],[ym,y6,yc,y2,y1,y3,y5],[y6,yc,yb,y2,y1,y5],[y6,yc,yh,y2,y1,y3,y5],[y6,yc,y2,y1,y3,y5,y0O],[yN,y6,yc,y2,y1,y3,y5],[y0d,y6,yc,y2,y1,y3,y5],[y6,yc,y2,y1,y3,y5,y7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3:LN true stop_T 7 stop_d_7_3:=lSF (nl:=821) (nx:=stop_x_6) (dH stop_P 2875 68 [0x1e121121e2212fd2061e2b71171e02e0171121f0a1121122121e22e0f3dfd2612272e0f0a2e0c2fc322fd271fd2721e00212d62e0fd26e2112d62e0fd273f3d2,0xe0fbf221e1fd269112f0a11271c21c212121e8221e0221121e2fd26b1e50fd2071e0fd2751e2b71171b9021fd0b2110171121f0afd2761fd27711c21fd278012,0x11fd2791e3fd26a127112f0a121212121e421e3221e0221121ebbe11711c4fd2081e0fd27a1e12f0a11071c21c21fd27b1211fd0b3c421fd0b311fd27c10f081,0x6fd0db1fd26c1c21f1d1fd2731e0fd27511fd27a11b711be060606fd0db0fd27d6170fd0db07fd27efd27f1170fd0db07f081f1dc2fd280c21fd28100fd28211,0x110fd28301fd28410fd20f01fd285177272e0be07270772020227f0a02fd286072c4f0472c42c42e202c407072bc7dafd209072700fd27d0702cccc2fd2870,0xcc20da2dada0711c4be170707710c20707fd28807707f0a1d57fd26d1c21f121fbf1e3c21717fd20a177117fd27efd27f1717f12c2fd289c2100110fd28a01f,0xd28b55f1efd0dd2e0121f18f1ec2f18cccc1c21f18c2c2cccc0202c2e02c22e0ccc2ccc2fd28cc2c2100121121ccf141022022c2c21001aaf01fd0b922f14f01,0xccf14ccccfd280f14ccccfd0b9fd2892c2c22cccc1e8f461e0fc01171e0fd20c1e0fd2811e021f0a0171fd0bbfd2871e0011fd28efd28f112da11f7ec2c21e0f,0xd2901550b9212100cc0e01010b90e1202c2101e00c2202cc00211210010220112c20200550b900fd20d0e0fd28200b90e010c210c21e0fd2911e0fc31e0fd292,0x1e07112f0a1107101cc121e6f8311cc1e0cccc11ccc211c21cc1600b9202fd27c212100da0e1fd28300d30100fd20f1070b90020fd0bd00fd28a2020f0a0072c,0x2c2fd29000ccfd2930fd29400c20fd295212da1f451122bae02ba22fd0bd22cc2fd2702e202fd2970baba0cc0d32bcda0d3200fd2980d300202e0da2da202fd0,0xbd0fd29922ccfd28ccc2dafd29afd29b00ccfd29cdaf03f451e4fd29d1e07112f0a11071c21c2101e8c8da1e1fd28411f031dada121fd0bebf1fd28b11c2c211,0xda1f4521e4fd29e11f0312fd0be1bffd29f1c21c2daf45d31c8c82c812fd0be121212121bfc8c81c21f031bcda1f032bf2bf2e0da2da22c2cc20e060fd2a00e1,0x7020bd00b520fd1e00e2fd24efd27d0e3fd2a10fd2a200a0f0e202f0e202a001e001fd1e11e1fbd1e36001e101f0821b51fd2a31101501011021e401b611fd2a,0x401101181801b51b61e1fd27e11b61e0b61e0001150110011001e90701b60b60707fd2a5077011610801b417b617fd1e217171717117f6afd27f1b6b6f68b6fd,0x2a6b6f6b11b61001f6811fa010fd21f01fd2a91e201001fd1e3fd280fd2a6b6b11fb1fd251fd2a3f6b531521e1521b11e4b6fb61e1fd2811e1017fd0defd2a11,0xe201fd2aafc11e1fd06eb61151e0fba115510011b601551b00e0b60e06fd2825560060015510fd2ac1b11e68180171fd0dffd2a21e201fd2ad121e5fd05cb61e,0x1fd2ae1061021fd252fa02b5110e0fd1e50e06fd2830010106006080800ba80e17b6b6fd2ae00afd2af0fd2b0002102f0e1fd2b111202a10b401021e2071b610,0x1e0b11b61e1fd28411f0ef0e1e0818b51b5115b611f0e21e8881107151fd2b2101e381e2fd0741fd1e61e3fd28511f0ef0e1e1bf1fd2a91fd2ac11f0e1fd2b11,0xe021e322181821b51e3561122121e60e11010e2b90080800780b90e1fd2b355b6505b601e00b61b621121088201e3271188151512121e521e1221e15121e0020,0xbd00720e0d40fd2b40e1700ce0a020ce220a20e7ce00ce1e10f081127151510121ebfd2b5001e051150107b61001055b30b3fd2b607b3011b31b67151510fd2b,0x31b601e251b61717117117b65b655115faf11fd2b71021fd2b810b32b7fd2b70e18e000bab60a020b6220a20e311b900b90e1755b60fd2b90011c4aafd1e72bd,0xc422c4b5c42b72af04a2fd253c4fd2a0c4fd2b42aa22ac422aa2fd2baafd2bba22bd22822bd22bd2bdbd2bdbd2772c4fd2bc2bdc42a2a0ce0fd1e82bd0226fd2,0x2d02fd2860e22bd20b12cebd22662ce00cebd22ce2e20bd2cebd22822bd20262fd2bd22bd20b470070b500ce7077b47b407606f3307bd0ce070b40b40670c470,0x7007b4e1fd2be66cece00ceb466b4b40b40b4b46006232e5fd0e12e0fd2be2a02fd2132a22a2e402a22a2e0fd2bfa2e1a2b0cd02cebd0ce72cedfc0c0fd0e2f,0xd2bacece0fd2c00cecefd1e9fd214b0fbcfd287fd2a1ce002ceb0fd2c1cece2b42aa2aac7c7fd2bfcea00ab0ce0220e3ce2ce022a020e260fd2bb0e7a00ce2b5,0x2e2bd2272e16fd21722fd2c202f0422ace2e7a202e172e0bd220202a2fd2c32e40202e2002022f042e205315175725e065aa65e4fc45525a5e0fc4151b751551,0xa51761552e0fd2c462688161b72100167672525676e1fd2c52fd2c6626fd2c726a21612622a262e172e36262565262e411810217aafd1ea2d67226d6a2fd06f2,0xad6a2fd254766fd2b52aa22a622fd2c8aad62fd2c9a6a2772d62e0d626f1a2f1af1a2d62e0826fd2ca2fd2cb62a2a1010e2101005560606062172071e0fd2cc6,0xfd2cd0fd2ce5050fd2cf202fd2d02e018122151fd1eb1fd2181f3211f0811fd25517117110f0810b1f325fd2d155fd2d211f0851fd2d355fd2d41fd2d5505f08,0x11f0810fd2d601fd2d7f320fd2ca0fd2d8fd2d91f0811f0816f0810810771072b51255722f3327227d507f08151717121171171e125fc255fd2db11d55155121,0x1210fd2dc21fd2dd1e4f081e0710f08151510121e96001e021511501e0535fd1ec151fd2de5fd256aa2556c65e125e3fd2df55a5a5fd2e05e1fc4151b7515511,0xaf9512a62e05521121001ab1afd1edafd257aabdafd2d1fc22552a2fd2e1a2aa2d8be52b725fd2e252fb2d855f9c2fd21ad825fd2a3d8525fc452825fc45fd2c,0x5fd2c622fd2c82fd0e125fd2ccfd2d22fd2db55b7b72525e225fd2dfafd2e155fd2e35e0fd2e45fd2e5fd2e625fd2e71ea61fd2e82171fd2c9fd0e2c01fd2cd1,0xfd2d31e0511fd2e9fd2ea112f1a1e3fd077551fd2e31151e0fd2eb153501510a005e025505e0151e005255a55fc41515b755150125051125055115e105005600,0x505fd2d45e11551051e0fd2ec1e07116fd2ed1127151a121e0b71e0fc41e031e1aab31e0a551fd2e41e151a10e510106088200fd2d620fd2dc0200fd2ca20705,0x5fd2e56fd2eb00afd2ee0fd2ef5050fd2f0212f1a1fd2f111202a20fd2f21210b722]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4:List (List Nat):=[[y6,yc,y2,y1,y3,y7],[yj,y6,yc,y2,y1,y3,y5],[yj,y6,yc,y2,y1,y3],[ye,y6,y09,y2,y1,y3,y5],[ye,y6,y2,y1,yo,y3,y5],[y6,y2,y1,yo,y3,y5],[ye,y6,y2,y1,y0q,y3,y5],[y6,y2,y1,y0q,y3,y5],[ye,ym,y6,y2,y1,y3,y5],[ye,y6,yb,y2,y1,y3,y5],[ye,yw,y6,y2,y1,y3,y5],[ye,y6,y2,y1,y3,y5,y7],[ye,y6,y2,y1,y3,y7],[ye,yj,y6,y2,y1,y3],[ye,yJ,y6,y2,y1,y3,y5],[y2e,y6,y0,y2,y1,y3,y5],[y6,y0,yb,y1,yf,y3,y5],[y6,y0,y2,yf,y3,y7],[y16,y6,y0,y2,y1,y3,y5],[ym,y6,y0,yb,y1,y3,y5],[yJ,ym,y6,y0,y2,y1,y3,y5],[y6,y0,y2,y2T,y1,y3,y5],[y6,y0,y2,y1,y0t,y3,y5],[y6,y0,y2,y1,y3,y5,y4h],[y30,y6,y0,y2,y1,y3,y5],[y6,y0,yb,yh,y1,y3,y5],[y0d,y6,y0,yb,y1,y3,y5],[yw,y6,y0,yb,y2,y1,y5],[y6,y0,yb,y2,y1,y3,y5,y7],[y6,y0,yb,y2,y1,y3,y7],[yj,y6,y0,yb,y2,y1,y3],[yJ,y6,y0,yb,y2,y1,y5],[y6,y0,y2,y0Z,y1,y3,y5],[y10,y6,y2,y1,y3,y5],[y6,y0,y2,y1,y9,y3,y5],[y6,y0,y2,y9,y3,y5],[y31,y6,y0,y2,y1,y3,y5],[yw,y6,y0,yh,y2,y1,y3,y5],[y6,y0,yh,y2,y1,y3,y7],[y2S,y6,y0,y2,y1,y3,y5],[yN,yw,y6,y0,y2,y1,y3,y5],[yN,y6,y0,y2,y1,y3,y7],[y6,y0,y13,y2,y1,y3,y5],[y0,y13,y2,y1,y3,y5],[y1c,y6,y2,y1,y3,y5],[y6,y1y,y0,y2,y1,y3,y5],[y6,y0,y0c,y2,y1,y3,y5],[y6,y0,y2,y1,y3,y5,y4i],[yP,y6,y0,y2,y1,y3,y5],[yl,y6,y2,y1,y3,y5,y7],[y6,y0,y8,y2,y1,y3,y5,y7],[y6,y0,y8,y2,y1,y3,y5],[y6,y0,y8,y1,y3,y5,y7],[y6,y0,y8,y1,y3,y5],[yE,y6,y0,y1,y3,y5,y7],[yE,y6,y0,y1,y3,y5],[yj,y6,y0,y2,y3,y7],[y6,y0,y2,y1,y0M,y3,y7],[yJ,y6,y0,y2,y1,y3,y7],[y6,y0,y2,y1,yK,y3,y5],[y6,y0,y2,y1,y3,y7,yD],[yP,y6,y0,y2,y1,y3,y7],[yl,y6,y2,y1,y3,y7],[y6,y0,y8,y2,y1,y3,y7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4:LN true stop_T 7 stop_d_7_4:=lSF (nl:=821) (nx:=stop_x_6) (dH stop_P 3020 1 [0x20ba02ba0a0fd1ef2f1a022aba02fd2580e12a2622f1a2fbb28e020fd2f32fbb02afd2e0a2f1a2fd2e6aaba2fd2f4fd2f500afd2f62e1f1ac8fd2f12fd2f702a,0xba1e36fd2f811271515101ebf1af1a811fd2cf1fd2d721fd2dd15115511f1a1fd2f121e7fd2f9fd2fa12fd2fb1515f1afd2f1ba1e2bfc812b5151fd1f01f1a12,0x11c811fbe255fd2c722f1a2f1a28e025a55fd2e711c852112b37550505b377b3c0c0171b3b37e1b300b4fd2fcb3b4b311fd2fd1081f0df0dfd2feb300fd2ffb3,0x7b3ded4b3d4d4b30b40b47b4e07b3deb38e01b317e1b3b35b3500b40fd3000b4fd30111b318e00b41b47d4d4fd1f1b4e17b3d6d4fd302fd06f7defd22fdefd25,0xafd288d4fd2a4fd2a57d4fd2b6b4d4b4d4b3d4b3d4fd303d4ded4e2b4b47b4e1d4b4b4fd304fd305b4b4d4b4fd306f33b3deb3fbbd48e0b4b4d4b4d4defd307d,0x41b361655b32b3621102710122161b36c46b3b3565b466b36b300108100151fd1f21fd21b1216b512b711d511fd25b1e125fd308525655115155122f3322fbb2,0x11216fd30921fd30a27716d5281e0d51fd0e310b30b3b6b1b4b4fc2fd308bdb61f13f801b4b455fd0d311f131001b6fd1f3fd230fd289fd2a6b6b455b4fd30bb,0x6b4b453055b35fd2fefd303fd2bed85fd2db5525151f505fd25cf6b511b45fd0d35e015515fd30b5115115fd30cfd30d5e0027b30b32fbbb7b5b4b42e11fd30e,0xfd0d31fd0d355fd30f11b4b41001d5fd25dfa0fd2b7fd30cd5b41b41b4b40e0b4fd3040e068e008e000b40e4101055b600b6b60fd3105050b6b410b41b611600,0x661010e1ba0ba00b60fd2ff0b4fd300b4fd3050b4e00fd2dc606fd30908e00b40b40b60fd1f40b40b406f810fd25efd28a00fd21f00fd311b4b4b6b4e0fd30d6,0x6b6fd312fd31300b6fd314b466b4e0b66006b3bdb61bfb6bfb51bf55b3bfb4b4bfb4b4bffd2dd11b3fd30a11fd3151b611515b4b6b41e251b61b41b411fd2321,0x1fd28bb45b455115b411b40171181811fd30701101fd0e321e251510101e6515101e2550580b05512b0b0121121001f18b155b0b0f185fd2335f18b6b6b0b0fd,0x2defd0e4b6b6b0b0335252e15fd2df5e125e2255225fd3165e011511553e0b03b03b0fb7b033b0f113fd2343fd25ffd28cf11fd317f11fd318c633c6c633c6c6,0xfd2e033c6e3fd319c63b4b43fd3163e0b0b0fd31a3b03b03e1b0fd31b3b03b0fd31c3fd31d3100108800c1c15521120e5600600550a0b0a5b41255a11211f532,0xa2a2e2fd2e12e0fd30b2552e4a22121fc2bd2335525e0f6c5f9f0558aad85fd2e25e3115a551125a5e01715515515aa5e033151252e15585e51525e025fd31f5,0xe0115155133501510a05e10558515155b751e005255a5e01515515212585112525e20252e05e111251cd1e5fd0e5fd2bffd0e51fd2e31e151b711c755151e1fd,0x320fd3211e6fd322fd3231e55a1e0b71e1331e1aafd0e61fd2e41e1a551e1aa1e0a2e0fd0e12e05b452255255a2b72a2e1fd30c2a2552e0fd322a22fd2e52fd3,0xd2fd2be55202a25255fd323afd32455a252332a02a228282e1fd2e62e0fd3252a232fd31f232b42e002a32fd31623a2e0fd326a2255a2551515115255b52151,0x25225582e05fd2e755112525e125115525252fd2db5515b05115515255b7252e0551e05515211251b11b61e3fc01e081801b51fd0e7fd2c01e25011fd223121e,0x5fd327110b60b51055b30b3fd32807b30711b3fd3291080b4115b61b67171711711711711b6b65b6551151551f1311fd32a10fd32b01b61e1cdc0b0fd1f61fd2,0x221b01fd2231fd32cfd235fd28efd2aab6c0e2b0fd2c1c008c080fd32d78fd2e9c0c0b6b0c75b05c7b6c1cfc1505c7fd320b0aa11b011fd32e1b0b6fd31bb0b0,0x1b621121b0882a1c0cdc015b61b6fd1f71fd32f1fd33011fd23611fd28f11fc111b6c055c0e2fd331c0c0fd2ea11c0c01c0e0b61b6fd3325b65b65fd321115b6,0x15b051b0fd33311fd3341b6fd31bb01b01e6271188151512121e5211221e15121e0fd0e2c01a215fd3352fd32afd32e2fd322b1b10fd3270b6b0fd1f8fd237fd,0x290fbafd33608b680b6fd32b8b0b0fd2ebfd0e8fd0e8fd337002b6b0fd31bb0b02b42aa2aac755c7fd323b0cf55b0b011550580b051120b02211210010055b00,0x5fd23850e0b900b900b01010b02505060e28800b025b0b6052b42a02250050b40e3600600550550551b1b11e051b01b01a1e0fd2391e0fd2921e281801b51b0,0xb01e251b01b0121e0b71e0fc31e2b0b011b0b3b0b1b5b11b355b3ab3b0e0afd0e9fd2ec11b3fd0e91b3b6b3b61151b01b01a11fd33911fd33a1e1a5a551151b0,0x55b01a11a1b0b0a1b01e2b00b007b51055b30b3b00b0a0711b3fd33b1080b4115b01b071b01a1171171e1a5a551151551a11a10b001b01e122fd06ffd06fae12,0xaf3d2fd261f3dfd2b8a078a880a55a11a22a171bc21001ae1fd0eafd30eaabcbcaaf54fd0a11fd33c1afd03eaafd26208a80a78fd0a1ae2fd0a1fd30f2e0a152,0x1121001aa22fd335ae00e11010a00a0e1780808ae05050a112a2e0121220e18e0007fb855020112112100b420100fa1006fd23b0e3b900b90e1fd311fd33600f,0xa10e2b4fd3040600bd8e00e7ceb4fd33700f13fd33d0fd33e00ce0fd33fb400b40fd340b40600660060080c1fd312c1fd33db65b002a5b6b6cf00b000b0b6b1c,0x11fd3411fb80b00fd1fbfd23cfd293fd2afb608c180fd342780606c1b0fd2eec1c1b6002b6c0c015521121b00b42a1c75b0b05c7b6fd32466b0b6a00ab0b0c1b,0xe96060060e0c100fd3130e1c100fd33e0fd343b6cf00b0b00b0c700cf0fd344b60600660060e0c3c10fd3450fd3460cf0c706fd23d0fd263fd29400fd2b000,0xfd2b906c10fd347606c10cf60fd2ef606c100c10fd3100c7cffd332b6c7b6fd34866fd349b60cf0b0b0c766cfc70c10b6cf6006b0060556b0a00b0b00c10e960,0x60e0f1500fd3140e1f1500fd33f0a50b05b655600a6505005b0b050b056b050b05a5a55b055b055b055b00b1b10b00a05fd23e5fd264fd295500506b00b0a0f,0xd2f0556f1550b60b65a55a50b005b05e11e28818b615b01b051e18e1b18151b611f8211f45101085588fd2f1118e3fd34085115b6fd344505b66101b12260262,0xe182822fd34a82e06552a62662e1112e0a11202022fd2dc828822a2fd34b212fd34c212e110210b40202e30552600112110ba2161262e1828227822fd2f22e06,0x256522112e3120b422120220e0f9d0e06fd2980e360060e1fd34d080800ba8fd317f0efd34e0fd34f00fd3500fd35100a0b0f0e0f0e0fd2b1202a0e38e000baf,0xd1fc0a020b6220a20e1fa1006fd2400e3b900b90e1fd352fd318fa1fd3530fd35400fa10e0ba0ba00f13fd3550fd356fd357b4fd358b4fd3050fbb606fd3598e,0xf130fb90b40b406fd2410fd266fd29900fd34d00fd352b4b4fd319b4e0fd32566f13fd35afd35b00f13fd35cb466b4e0fd3406006c3c10fd35d0fd1fc0b00f,0xd200fd242fd29afd34efd35308c180fd35efd35f80606c1b0fd2f4c1c1fd35a002fd360b0fd31bb0b02b42aa2aac7b0b0fd31ab0b0c7cffd32666b0a00ab0e0b,6]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5:List (List Nat):=[[y6,y0,y8,y1,y3,y7],[y16,y6,y0,y2,y1,y3,y7],[yE,y6,y0,y1,y3,y7],[y6,y0,y2,y1,yK,y3,y7],[yR,y6,y0,y2,y1,y3,y7],[y6,y0o,y0,y2,y1,y3,y5],[y6,y0G,y2,y1,y3,y5],[y6,y0,y2,y2j,y1,y3,y5],[yJ,yj,y6,y0,y2,y1,y3],[yj,y6,y0o,y0,y2,y1,y3],[yj,y6,y0G,y2,y1,y3],[yj,y6,y0,y2,y2j,y1,y3],[y6,y0,y2,y1,y3,y2U,y5],[y2f,y6,y2,y1,y3,y5],[y6,y0,y2,y1,y3,y4j,y5],[y6,y3T,y0,y2,y1,y3,y5],[y6,y0,y1b,y2,y1,y3,y5],[y6,y0,y2,y1,y1l,y3,y5],[yr,y0,y2,yf,y3,y7],[y16,yr,y0,y2,y1,y3,y5],[yr,y0,y2,y1,y9,y3,y5],[yr,y0,y2,y9,y3,y5],[yr,y0,yh,y2,y1,y3,y7],[yN,yr,y0,y2,y1,y3,y7],[y6C,y0,y2,y1,y3,y5],[yr,y1c,y2,y1,y3,y5],[yr,y0,y8,y2,y1,y3,y5,y7],[yr,y0,y8,y2,y1,y3,y5],[yr,y0,y8,y1,y3,y5,y7],[yr,y0,y8,y1,y3,y5],[yr,yE,y0,y1,y3,y5,y7],[yr,yE,y0,y1,y3,y5],[yj,yr,y0,y2,y3,y7],[yr,y0,y8,y2,y1,y3,y7],[yr,y0,y8,y1,y3,y7],[y16,yr,y0,y2,y1,y3,y7],[yr,yE,y0,y1,y3,y7],[y42,y0,y2,y4,y1,y3,y5],[y0,y2,y4,y1,y3,y5,y6D],[y0,y4k,yh,y4,y1,y3,y5],[y6E,y0,y2,y4,y1,y3,y5],[y0,yh,y2,y4,y1,y0p,y3,y5],[yN,y0,y2,y4,y1,y0p,y3,y5],[y0,y2,y4,y1,y3,y5,y3U],[yc,y2,y4,y1,y3,y5,y0D],[y0,y6F,y2,y4,y1,y3,y5],[y0,y2,y4,y1,y3V,y3,y5],[y0,yL,y2,y4,y1,y3,y5],[y0,yL,y4,y1,y3,y5],[yl,y0,yb,y2,y4,y1,y3,y5],[yg,y0b,y2,y4,y1,y3,y5],[yg,yc,yb,y2,y4,y1,y5],[yg,yc,yh,y2,y4,y1,y3,y5],[yg,y0,yb,yh,y4,y1,y3,y5],[yg,y0,y2,y4,y9,y3,y5],[yg,y0,y1b,y2,y4,y1,y3,y5],[yc,y0,y2,y4,y1,y1C,y3,y5],[y0b,yc,y0,yb,y2,y4,y1,y5],[y0b,yc,y0,yb,y4,y1,y5],[yj,y0b,yc,y0,y2,y4,y1,y3],[y0b,y0,y2,y4,y1,y1C,y3,y5],[y0,y2,y4,y1,y1C,y3,y5],[y0,y2,y4,y1,y3,y5,y6G],[ye,y0b,y2,y4,y1,y3,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5:LN true stop_T 7 stop_d_7_5:=lSF (nl:=821) (nx:=stop_x_6) (dH stop_P 2243 76 [0xc3c10fd3610fd3620cf0c706fd2430fd267fd29b00fd34f00fd35406c10fd363606c10cf60fd2f5606c100c10fd35b0c7cffd364cfc7cffd36566fd366b0e0c,0x766cfe0fd34460060e28800c1c10b0b62a020e5600600b0b000a0b000b0b0a0b006b0a0b0ab0aab0ae0b0aab0e0c10f21f150b00a0afd2440fd268fd29c0e26b,0xb0a0fd2f6a06f1500f150fd35c0ae1b0b0b6600aba2260262e182822fd368822fd2f72e06fd31c22a62662e462e0a202e10fd369220d322fbb82882e0ab022,0xfd36afd36b22fd34c2e000202e30fd31d22600202e001e0b51b6f0e1e2fd29d1e388110b5151b610121e3b41e1f0ef0e1e1bf1fd3151b6f0e110b610b5151b61,0xb41b411711711711b6055b30b4b40b480711b3fd36c18e00b41b4b45b4551151551b411b410b401b41e221e321711818221e15115512121e6b41221e92fd2dd1,0x188151512121e321e0211221151e7bffd36d1b61f0e1e0b51b6f0e1e2fd29e118811b5b5151b61f0e121e1f0ef0e1e1fd36d1b618e01515b4b6b41e2bfb61bfb,0x5151b61b41b411fd24511fd29fbf55b3bfb4b4bfb48bffd2fb11b3fd36eb45b455115b411b41e221e221e321fd2fb1181822115115512121e12161b61e1fd269,0x1e16fd2c21e081801b51e1561162161e171e72b60b510552e0fd36f27227112d51280b41151b617121171171e125b6551151551211210fd34a21b61e1b126216,0x12e3828227826552565221e0221b62121221288221e1015121e1fd26a1e0071188151512101e171e4b901e15101e1cd1e68180171fd0ecfd2c31e251fd370121,0xe5251e1fd34b1121e32e017118181e151155121e021fd34c1e981133c63efa0c6e13e7fd3713e6fd3723e600308800c1c10b323320e13e10b1cdc03cd3cd3b93,0xb9c0e10808b1df3b13dfb1c1f16c1303dfcdcd33b3b3cd33cdb3f16b1fd372b1b1b3b12332b3f1688233c0cdc03e2cd3cd3e2cd3b3c033c0e333c0e2b1fd3743,0xb13b13cd3e0cdc033b333cd33cdb3b1fd372b133b33cd3b1b03b93b90808002b1f16fd372b1b12bd2332b1dcdf33dffd0edb1f1633b1b1b3b3300308800b120b,0x1b1002bd23322330e0bd00330330b3037b3b13b9b1b03e2b93b93e2b93b3b333b3dcb3dcb3f8333b3e2b13b13e2b33b33dc33f83b3b9f05b9b3b1b33b9337073,0x7b03e27373e207307033b30b30b3033b30e1b13b13e2b3303dc33f05b30f050b3b1b3303b13b10233b1b1f1600f0500b1e0c13b93b90b90b908080606002b1c,0xc0b3332332c0f160bd233df3b1f163dfb1c366b1b13003b1f05c1b10ef00fd375b1f1600f05b10b1df00f160fd376b10600660060e0c3c10b90b90b90df060f,0x190e2606060606060e1dff16fd374b1dfb1c366c3b10f160b1f05df66f16df0c10b1f166006b90e03030303060336b1303b1b10c10e5b100b10b1b3063036303,0x33b13b130b1b03b93b93e20b130b136b130b13b13b133b133b130b13b3b1060603360e1dc33f21b30f150b3b163030b9b308e1b3b33b33b3b366b18e1b180b,0x30b9060b90e18e9b166b3b1fd37600b3b16006c3c13b93b90b90b908080606002fd377f16fd372b13e0233233df3f16fd371f163dff16c366c33003f05f05b1b,0x10c3c10b90b90b90df060d00e2606060606060e1dff16fd378f16dff16c366c3f05f05f15df66f16e0fd3766006300308800c1c10b1b123323300330330b1033,0xf053f2130f21b03b93b93e20f2130f2136f1530f0533dc33dc33f2133f05e0c1060603360e1dc33f21b1e0630328322339133132e210212e29fd37a922002203,0x8c50e0c10c1303013130bd28382e03232200dfe0c5c100c75dffd37adf00dfc5dfe099dfdf08302213313c6cb223321001c4e092e19c49e1fd2bafd37b21c41,0x2df52505fd2bb00fd2bc00220308f3e0f3e3030413130bd28382e03232e06202e012611228233020801bdbd2213311b3c6cbbd2b4233210032e100bdbd2fd0bf,0xfd2bd2e0821236326131312e610230203080606c1c10013312c0cb323321023bb00bbf0dc5cbf0dfd37c66c5c500c5c1c506060c100c10060606060e1bb00bbf,0xdf17cbf0dfd37d66fd37ec500c5bb0bb0bb0bb0e2f0d66f17f0d0c10c5f17600623323fd37c2308fd2bed8226e122bbbb2282e099232332d82e1d8282e2922f,0xd37f922120fd3802fd37f5dffd0f01fd2bffd37f0fd3819c0cbdf343dfc5133118c0c08c08f5533fd37b1c5c51c5c0c0f7cfd2c1c0c0fd38288c0fd380c0f06d,0xffd381c599b29120152fd2c3fd3832662326fd2c42626386e02fd2c562e2662e1d82e062e1d8fd2c62e2d82258b522fd2c726626fd0f3fd0a303089cb9323221,0x3136696fd3846923321001001308404323131304202fd38523230056fd3866e0001186116e04]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6:List (List Nat):=[[y0b,y0,y2,y4,y1,y3,y7],[yj,y0b,y0,y2,y4,y1,y3],[y0,y43,y2,y4,y1,y3,y5],[y0,yb,y2,y4,y1,y04,y5],[y0,yh,y2,y4,y1,y04,y3,y5],[y0,y2,y4,y1,y3,y5,yM],[y3W,y0,y2,y4,y1,y3,y5],[yc,y0,yb,y2,y4,y1,y5,yp],[yc,y0,yh,y2,y4,y1,y3,yp],[yc,y0,y0L,y2,y4,y1,y3,y5],[yj,yc,y0,y2,y4,y1,y3,yp],[yZ,yc,y0,y2,y4,y1,y3,y5],[ym,y0,y2,y4,y1,y3,y5,yp],[y0,yb,y2,y4,y1,y5,yp],[y0,yh,y2,y4,y1,y3,yp],[yN,y0,y2,y4,y1,y3,yp],[y0,y0L,y2,y4,y1,y3,y5,yp],[y0,y0L,y2,y4,y1,y3,y5],[y0,y2,y4,y1,y3,yp,y7],[yj,y0,y2,y4,y1,y3,yp],[yZ,y0,y2,y4,y1,y3,y5,yp],[yZ,y0,y2,y4,y1,y3,y5],[y0,y44,y2,y4,y1,y3,y5],[y0N,ym,y0,y2,y4,y1,y3,y5],[y0N,y0,yb,y2,y4,y1,y5],[y0N,y0,y2,y4,y1,y3,y7],[y0N,yj,y0,y2,y4,y1,y3],[yc,y2,y4,y1,yo,y3,y5],[ye,ym,yc,y2,y4,y1,y3,y5],[ye,yc,yb,y2,y4,y1,y5],[ye,yc,y2,y4,y1,y3,y7],[ye,yj,yc,y2,y4,y1,y3],[y6H,y0,y2,y4,y1,y3,y5],[yc,y0,yb,y4,y1,yf,y5],[yc,y0,y2,y4,yf,y3,y7],[ym,yc,y0,yb,y4,y1,y5],[yc,y0,yb,yh,y4,y1,y5],[y0d,yc,y0,yb,y4,y1,y5],[yc,y0,yb,y2,y4,y1,y5,y7],[yc,y0,yb,y2,y4,y1,y7],[yj,yc,y0,yb,y2,y4,y1],[y0,y2,y3X,y4,y1,y3,y5],[yc,y0,y2,y4,y1,y9,y3,y5],[yc,y0,y2,y4,y9,y3,y5],[yc,y0,yh,y2,y4,y1,y3,y7],[y6I,y0,y2,y4,y1,y3,y5],[y0,y25,y2,y4,y1,y3,y5],[y11,y0,y2,y4,y1,y3,y5],[yc,y0,y8,y2,y4,y1,y3,y5],[yc,y0,y8,y4,y1,y3,y5],[yE,yc,y0,y4,y1,y3,y5],[yj,yc,y0,y2,y4,y3,y7],[yc,y0,y2,y4,y1,yK,y5],[y45,y0,y2,y4,y1,y3,y7],[y0,y2,y4,y1,y3,y7,yM],[y11,y0,y2,y4,y1,y3,y7],[yl,yc,y2,y4,y1,y3,y7],[yc,y0,y8,y2,y4,y1,y3,y7],[yc,y0,y8,y4,y1,y3,y7],[yE,yc,y0,y4,y1,y3,y7],[yc,y0,y2,y4,y1,yK,y7],[y0,y1n,y2,y4,y1,y3,y5],[yj,yc,y0,y1n,y2,y4,y1,y3],[yj,y0,y1n,y2,y4,y1,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6:LN true stop_T 7 stop_d_7_6:=lSF (nl:=821) (nx:=stop_x_6) (dH stop_P 1820 117 [0x338022bb33bb269fd384662b483386006006e0966332266461414e066158b5221b5b5129928118bfbffd0f4fd0f4992e08382e0613312e03233210212e1fd387,0x92e0d6fd2c82e232633223223fd3889332e1fd3892fd2c9fd38a21612fd3875fd388fd38b100fd2ca0e2838fd3896fd38b0f3e0f3e303040013130f6efd07402,0x280838302e0881233f3e13312e0123322020fd2cb2e06226622fd2ccd823fd38cfd38d42210fd2cdfd38efd38c26316683fd2cefd38d2201fd2cf81261280866,0x22fd2d0bf040cb00afd2d1fd38ffd0f6f08fd2d2f08f08d8e036622334fd38f44fd39044fd3913344d8d833fd3924fd389fd3932200fd0f71fd2d3fd0f7100bb,0xbb4fd394fd39544224fd396fd0874e0fd3904433fd38bfd3970e0400402e0350400fd2d4004603300fd398fd2d5423fd3910e183166fd0f8fd0f80013312f34c,0xb223321023fd0884e000fd399400fd2d60e08380044fd3926fd399303fd39a0fd39b0e0303002002f6e0fd39c4083832020e0b402e00044bbbb002e1fd0791fd,0x2d7fd0791b58114e05451b51b52f6e2f0c8181422fd2d80e020810cb33f341331002332f0c180221fd0fafd074fd2d9fd074fd074bfbffd393fd074fd397fd39,0x8bfbff6e0fd39c0f0c22130800772213312f34cb223321003002e100fd39d42a2cbfc2255234322332332e042d8fd2db2e0622442e233fd39d23302e0f202e40,0x220b420fd2dc224226002020241125541b5212e30221fd2dd21247fd386dede6a8877fd39ede1100fc50fd39f0fc533880fc5afd3a0d83d833d8e2fd39ed822d,0x88d8e1664fd3a044fd3a1400930e1fc5fd39f0e0330880e0600880e144fd3a1600bf0e022bfb5b51e1fc5bfbf11bf6600bf41188443380633213312962833810,0x16e096622643e32e033242332f1efd2df2e24242424fd3a222443ebc63fd3a3fd3a4fc6fd3a5c63fd2e03e2c6c6fd3a63e1fd3a233fd3a73e0fd3a83fd3a93a,0x2e242442e1b12e0fd38f2e1f01fd2e12e2fd3a02e111556446cdcdfd388fd0f0fd38c4fd390445544fd0e51fd2e3f461fd0e5fd37f4e064e0fd3aafd3ab4e1fd,0x3ac446fd3ad64e0664494e03e3994433fd0e61fd2e4f8319944948fd3922fd3892fd2e52fd3a12d8244fd3ac9fd3ae44338383823323322fd3af283382bafd2e,0x62e2fd3b026332932fd3a223fd3b19244224e1255858582552b52e085582c8fd2e72e2b522083161fd2e861430346e0133126fd3b2283381023649fd38af5592,0x626fd3944fd2e9c0fd3808040fd3aafd3a842683343341331fd3b3fd3b4f55fd3b5c0c01fd38e4fd3954414c01fd2eac01c0fd3b6c033c0c04fd3b74e0fd3ab4,0x433fd3b84fd3a832626fd38bfd3b980fd2ebfd3a82fd3ac43380633213312062833810010060e0400408683e061fd2ed61696336e0233613312692863b536810,0x2146fd3ad664664308800b56330103b5301720128338100b42210060e2fd3b90e1fd0fd2e06260606fd39a480fd2eec02624fd3ae690e06060e2606060e0fd39,0xb0e0b860e0fd2ef0060060e1fd3b74fd3ba6090fd0fe363060046404330330060a06500500fd2f000600330e1416108033881105561001880e181fd2f1818118,0x80460e12202e082828202e00fd2f22e1822820262e433623302e402e20fd3a320020e0fd2f30e2838fd3a4f6efd3af6fd3bb0fd3bc00fd3bd0fd3be303090e03,0x3f6e0f6e0fd39c202080838302230880096330e03ba300d320628338220060e2fd3a5fd0fdfd3bf0fd3c00e1fd0fd02200930e3fc5fd39f0330880600880e1f,0xd3a6fc5fd3b0600bf0e026260606fd3bbfd3bf80fd2f4fd3a8326fd3a7fd0fefd3b1690e06060e2606060e0fd3bc0e0fd3c060e0fd2f50060060e1fd3c1fd0fe,0xfd3c2690fd0fe0e036306009336990330330060a060e3fd2f600600330e040e02202e082828202e00fd2f72e1822820fd3a9226002020083161fd2f8616f6e66,0x4336133120fd0742833861b402214646b566b52e1bf181fd2f9bfbf2244b5b56622b5811fd0ff1fd2fab51f6ef6e45541b5b512f6ef0c281184b5]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7:List (List Nat):=[[yj,y3Y,y0,y2,y4,y1,y3],[yj,y0G,yc,y2,y4,y1,y3],[y4l,y0,y2,y4,y1,y3,y7],[y2k,y0,y8,y4,y1,y3,y7],[ye,y0,y2,y4,y1,y02,y3,y5],[ye,y1D,y0,y2,y4,y1,y3,y5],[ye,y0,yb,y09,y4,y1,y3,y5],[ye,y0,y09,y2,y4,y1,y3,y7],[y0,y09,y2,y4,y1,y02,y3,y5],[y0,y2,y4,y1,y02,y3,y5],[y0,y6J,y2,y4,y1,y3,y5],[y1D,y0,y09,y2,y4,y1,y3,y5],[y1D,y0,y2,y4,y1,y3,y5],[y0,yb,y09,y4,y1,y3,y5],[yw,y0,y09,y2,y4,y1,y3,y5],[y0,y09,y2,y4,y1,y3,y7],[ye,y0,y2,y4,yo,y3,y7],[ye,y0,y2,y4,y1k,y1,y3,y5],[y0,y6K,y2,y4,y1,y3,y5],[y0,yb,y2,y4,y1,yo,y3,y5],[y0,y2,y4,yo,y3,y5,y7],[y0,y2,y4,yo,y3,y7],[y0,y2,y4,y1k,y1,yo,y3,y5],[yJ,y0,y2,y4,y1,yo,y3,y5],[ym,y0,y2,y4,y1,y0q,y3,y5],[y6L,y0,y2,y4,y1,y3,y5],[y0,y2,y4,y1,y0q,y3,y7],[yj,y0,y2,y4,y1,y0q,y3],[ye,ym,y0,yb,y4,y1,y3,y5],[ye,yw,y0,yb,y2,y4,y1,y5],[ye,y0,yb,y2,y4,y1,y3,y7],[ye,y0,y0c,y2,y4,y1,y3,y5],[ye,y0,y8,y4,y1,y3,y5],[ye,yV,y2,y4,y1,y3,y7],[ye,y0,y8,y2,y4,y1,y3,y7],[ye,y0,y8,y4,y1,y3,y7],[ye,yE,y0,y4,y1,y3,y7],[y0,y2,y4,yY,y3,y7],[y0,yv,y8,y4,y1,y3,y5],[y0,yv,y8,y4,y1,y3,y7],[y0,yb,y4,yf,y3,y7],[yV,y0,y2,y4,yf,y3,y7],[yl,y0,y2,y4,yf,y3,y7],[y0,y8,y4,yf,y3,y7],[y0,y2,y0i,y4,yf,y3,y7],[y0,y2,y4,y9,y3,y7],[y0,y2,y4,yf,yK,y3,y7],[yR,y0,y2,y4,yf,y3,y7],[yJ,ym,y0,yb,y4,y1,y5],[y0,y2,y4,y0t,y3,y7],[y30,y0,y2,y4,y1,y3,y7],[y0,yb,y4,y1,y9,y3,y5],[y0,yb,y4,y9,y3,y5],[yw,y0,yb,yh,y4,y1,y5],[y0,yb,yh,y4,y1,y3,y7],[yV,y0,yb,y2,y4,y1,y3,y5],[y0,yu,y2,y4,y1,y3,y5,y7],[y0,yu,y2,y4,y1,y3,y5],[y0,yb,y8,y4,y1,y3,y5,y7],[y0,yb,y8,y4,y1,y3,y5],[yJ,y0,yb,y2,y4,y1,y7],[yR,y0,yb,y2,y4,y1,y5,y7],[yV,y0,yb,y2,y4,y1,y3,y7],[yl,y0,yb,y2,y4,y1,y3,y7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7:LN true stop_T 7 stop_d_7_7:=lSF (nl:=821) (nx:=stop_x_6) (dH stop_P 1689 47 [0xb52021125541b5212e41fd2fb212e04881bf1bf00bfb5b51e1fc5bfbf11bfbf411fc5bf884423822334233bb2e43262e15526e00211260e06060e260606060e3,0xb844040b3b32384fd2fc080fd3c324334281fd2fd003d8d80fd2fed8030b3c0080fd2fffd3c3b4b3b3cb2f177f0dfd3c4c0e10308c5f0dcbf0dc1f17c1303f0d,0xfd3c5c51313cbcbf17fd3c6f17c5fd3c7c5c52332182313282e2613312e3188342e04230424fd3c82831233413312e330212e042200fd0e5fd0e5d8d834b5030,0xf0df0d4400fd3c5fd08e433fd3c8134b14fd3c9fd3ca4e02a2a4fd3cbfd3c62fd3c9030800fd0e8fd0e800bb33bb2fd3c4f17fd3c7cbf172b42332988a00f0d,0x44f0dfd3cab8fd3ccb844080b30b30e2b4060608e00880fd3008808084400882b432b32fd3010b40858b3b3cbcb13312b30323321b300b31b4b3cbb3b3fd09fb,0x378fd303fd39e23233fd08efd3cd2350880fd3048808e308833b300b30e3b418e018e216006008f2f8e3f7dfd3058e7fd39f8e2fd3ce8e1bb00bbb3b33b3b33f,0xd3cd66b3fd3cffd3d000b3fd3d1bb0bb0bb0bb0e2fd3d266b38e36006fd3063fd079b4fd3d2b32e0181fd307012a62fd30808352213312b362233230016e1226,0xc464662fd0c0fd3092e0328224223636623bb302e362e088a6214124221fd30a21e0282e05451b51242e4afd08e2a6fd30bfd3a02d8afd3c9b4fd30c23323fd3,0xcafd3cd23208fd30dfd3a14b440b30aafd3cbf37fd30f040e0fd3d40cf0e2f520c706060e0600fd3100e060e1b840b80f528e00e0fd100fd3ce00880e060e068,0x8d9d900bf02dc09090fd3ccfd3cfc10806fd312b8b4b8f52b80e0fd3d50cf0e3f52fd3d000c706060e3c10600fd3130e060e1fd3d6f52b80f5203b8030e0330e,0xf0bfd3d100a03360e39600b9446b8b80e0fd3140e060e140603e2d33e9bbb9bbb93ecfd3d73ef30b83e50606b9e03b1b503044c73b1cb3c7b1b966b1430034b,0x8b133b9b13b93b1b944b9e0b10606b9e03c3ba03099c73b2fd3d7cb3c7cfb966c3b93003b9ddc333b9fd3d83e0c3b999b9b9b1b93e2fd3163e6fd3a23e1fd3d9,0x2fd3da23e8fd3db3ef70fd3dc3e5fd3dd3fd3dec6d933d9f1133f11d933d9fd3a333fd3dfc6e3fd3dec6bdbdfd3d9d9fd3e0d9fd3e1d9fd3dec6cbc53e0fd3e2,0xc5fd3e3f1133f11cbc53e0fd3e4c5fd3c7fc633fd3e5c6c6c5c6c6f91fd319c6c6c5c6fd3a6c6fd3dec6e0b4b4fd3dac5fd3e6c5fd3e7c5fd3e8f31fd3e9f31f,0x7ffd31a33fd371f31b233f31fd3a733f31fd3e0f31fd3e6f31fd3ea33fd3ebcbe0fd3ecfd3db33fd3edfd3ee3e8fd3ef3fd08d3e2b2f063cb3b2fd3f03fd3f13,0xf11c6fd3f2c6f113e6fd3ef3f113ecf113fd3f33b233d2f43fd31b33fd372d2fd3f4d2fd3f5d2fd3a833d2fd3e1d2fd3e7d23e1b2f0633cb33cb3fd3dc3e0b2b,0x2f0633cb33b2b2fd3f63fd3f73e2fd3f33fd03b3fd3f833fd3f93e0fd3fa3fd3fb3fd31c3fd3a3c6fd3fcc6fd3a93e12fd3db3e4fd3f03e8fd3fa3fc63e2fc63,0xfc6c6c6fd3fd3e2fc63fd3fe3e2fc63fd0c13e2fc63fd3fffc63e0fd31d3e2fd3dd33fd3f13e0fd3fb3fc63e01a212e142e1a51551122552e13e2fd31f3e9fd4,0x2fd40123ecfd4023ef30b83e528822423302524252b42e033250b422330055fd320cd9fd07dfd3819fd3aa44c7343c74f09334e03313134cd114434394fd40,0x4194fd3dc4414433fd40519334e03341fd32133cd1fd406fd07dfd407fd07d4fd3ab334414413e14fd40834343441335331313e0433cd131343434fd40914fd3,0xdc433134143fd0f094545c7a44a9cd1144fd322f46aac755c7aa49fd40444aa94fd323fd0edfd3ac434903c733c744f09334e09fd3dc4e0334aa4b149114fd40,0xb233232243202334f099f0944924228282e2613312e0413322120b42332e14e02e242044f09009f09004e03349fd40c4fd40d0606fd324c3fd3ae4f0934b5036,0xb9004c734cb3c74e13003494e013433fd40e19334b14994e02e039322332335242533252e0633233432423fd40c4554b15a3244fd40b9fd40d44233232fd400b,0xdfd3d923323fd40ffd3cd2308fd325fd3b0fd401b4fd3da]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8:List (List Nat):=[[y0,yu,y2,y4,y1,y3,y7],[y0,yb,y8,y4,y1,y3,y7],[yR,y0,yb,y2,y4,y1,y7],[y0,y2,y4,y1,y3Z,y3,y5],[y0,y2,y40,y4,y1,y3,y5],[yw,y10,y0,y2,y4,y1,y3,y5],[y10,y0,y2,y4,y1,y3,y7],[y0S,y0,y2,y4,y1,y9,y3,y5],[yO,y0,y2,y4,y1,y9,y3,y5],[yF,y0,y2,y4,y9,y3,y5],[y0,y2,y1E,y4,y1,y9,y3,y5],[y1F,y0,y2,y4,y1,y9,y3,y5],[yw,y0,y2,y4,y9,y3,y5],[y0,y2,y4,y1,y0k,y9,y3,y5],[y0v,y0,y2,y4,y1,y9,y3,y5],[y0S,y0,y2,y4,y9,y3,y5],[yO,y0,y2,y4,y9,y3,y5],[y0,y8,y4,y9,y3,y5],[y0,y2,y1E,y4,y9,y3,y5],[y1F,y0,y2,y4,y9,y3,y5],[y0,y2,y4,y0k,y9,y3,y5],[y0v,y0,y2,y4,y9,y3,y5],[y31,y0,y2,y4,y1,y3,y7],[y0,y4m,yh,y4,y1,y3,y5],[y0,y0c,yh,y4,y1,y3,y5],[yV,y0,yh,y2,y4,y1,y3,y7],[yl,y0,yh,y2,y4,y1,y3,y7],[y0,yh,y2,y0i,y4,y1,y3,y7],[y0,yh,y2,y4,y1,yK,y3,y7],[yR,y0,yh,y2,y4,y1,y3,y7],[yN,y0,y8,y4,y1,y3,y7],[y49,y1c,y2,y1,y3,y5],[y6M,y1c,y2,y1,y3,y5],[y2W,y1c,y2,y4,y1,y3,y5],[y0,y2,y4,y1,y6N,y3,y5],[y4n,y0,y2,y4,y1,y3,y7],[y0,y8,y32,y4,y1,y3,y7],[y0,y2,y4,y1,y3,y5,y6O],[y0,y2,y4,y1,y3,y5,y6P],[yV,y0,y8,y2,y4,y1,y3,y5],[yV,y0,y8,y4,y1,y3,y5],[yE,yV,y0,y4,y1,y3,y5],[yj,yV,y0,y2,y4,y3,y7],[y4o,y0,y2,y4,y1,y3,y5],[y2X,y0,y2,y4,y1,y3,y5],[y0,yL,y2,y4,y1,y3,y5,y7],[y0,yL,y4,y1,y3,y5,y7],[yl,y0,y8,y2,y4,y1,y3,y5],[yl,y0,y8,y4,y1,y3,y5],[yl,yE,y0,y4,y1,y3,y5],[yl,yj,y0,y2,y4,y3,y7],[yG,y0,y2,y4,y1,y3,y5,y7],[y0,y8,y2,y0i,y4,y1,y3,y5],[yJ,y0,y8,y2,y4,y1,y3,y7],[y0,y8,y2,y4,y1,yK,y3,y5],[yR,y0,y8,y2,y4,y1,y3,y5],[y0T,y0,y8,y2,y4,y1,y3,y5],[y08,y0,y8,y2,y4,y1,y3,y5],[y0,y14,y8,y2,y4,y1,y3,y5],[y15,y0,y8,y2,y4,y1,y3,y5],[y0,yu,y8,y2,y4,y1,y3,y5],[yG,y0,y8,y2,y4,y1,y3,y5],[yG,y0,y2,y4,y1,y3,y5],[y0,y8,y4,y9,y3,y5,y7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8:LN true stop_T 7 stop_d_7_8:=lSF (nl:=821) (nx:=stop_x_6) (dH stop_P 1810 75 [0x28282e26233bb2e0b823e0223e02fd3db2322f09992e14920606fd326c3fd3b19f09399036b9009c739fd402cb3c7cf99f09300399fd4109fd3dc43933fd4113,0x39c399449fd4122e03932233223ba32e04332e0633233932fd3dd23fd412924b3e07fd328b3b30e08187b3b33cb3131300f0bb323321881132821fd329212e03,0x6313312e3188302e0022a204fd413fd32a0e033f1703302f0b02233208800b800fd32b0e0fd0e8004400bf0c0c01c0894c0fd382c00d90fd3f4d90dff34b38fd,0x32d0c0c50fd3f5c501c01dd113431b11e033114b51331e3cd1cdf06b11133133cd11b23b1b91413393cd1cd1fd3f61bb4fd0c2b134fd414b1b91cdfd3f71bbf5,0x5c0c09443439413311334a4b5941441fd32ecdf064e0fd4044433f55343934f09c7f0944314f55fd3f843934224f34cdfd415134f3cfd405fd3f94242fd416c0,0xd933d91331c0c0fd3b333fd4171fd418d9b29d914c0e1fd416c0c0d9fd419d9fd406d9e0fd3f4d9fd416c0cbc5343fd41ac5f341331c0c0f5533fd41b3c5c51c,0x5c0c0f64fd331c0c0fd416c0e0fd3b6c0fd41cc5fd407c5e0fd3f5c5fd41dd2fd41ed2f65fd332f19f19fd374d2fd419d2fd41cd2fd3b744d24d2b84fd41ff19,0xf19fd4204e0fd421fd40844fd422fd4234b8f06cf4b2fd424f19fd425f19f1944f194f19fce4fd42644fd4274b8f06cf4b24e11c0fd42811cd13b13fd424b111,0x3311331331e1b213e1cd131e1fd3f631c01fd429113431b1fd0c211331134311fd42a31e1cd1cdfd425b11133133cd11fd3f73fd333cdfd3b3c0fd42bc0fd3b8,0x44fd42cfd40834344fd4264e03313134cd33f5541fd42d4b243e0433f55fd3f8344f55c0c0fd42e44343f554f341cd3cd3f551fd42f33f5543441fd334cdfd42,0x74e0fd4094433f55343fd3f9328822334233bb2e4324223324f3c411241b171711c7511dd1e3b21e1b214fd413fd335fd10394c302c75c7490044fd03e494422,0xaa94080880fd3e1bdd9dc4fd430b3fd337fd3e7b4c5bb03bb0bbfd3f3bcb1fd3fa2263262f0944a4fd431b1fd0ad1fd3fb2fd40b40e3c1800cf0e3b2b800c7cf,0x6060e3cf00b84404007715b01b071b01a1171171e1055b30b3b00b0a0711b3fd43210b60b61a5a551151551a11a10b001b01e107b03e27373e207307033b30b,0x30b3033b30e1b13b13e2b3303dc33f05b30f050b3b1b3303e043341b33b13b317a99a001001b31fd432b31990303240094b3e0bcfd104b3bc0e0818deb3b33cb,0x31b3313b3800b9b3233218810e033b900303802b902233208800b900d30e0b9004400bf0e4b9009b8440e0c70b90b9060e2402e48212693231273132b5228281,0x2e0323020e280840e040c33230e013130420313323230e08380606c180d90d9d9f35d90e06060e260606060e0c10e060e060e2fd433d90f3500fd0940fd43436,0x30600b96d90d90e0330065a033650090050060e3d960181880d9d988080556100101168e308d90fd43400600380e01331856823321001006e076e0d92382233c,0x4123b5321781282210212e462602e0c534023c1883c5cbfd43000f0bc100c5c50e7fd435cbfd43000f0bc10c100c5040e5f0d00f170fd436c506006600600b30,0x40c10806fd33dc50c5c5f0bc50e0fd437f150e2f5206060e0600fd33e0e0600fd438c50f0b00f520fd4390c5c10e03300b3033600600b96c50c500fd33f0e060,0xe0c5608e008005450c5fd4361001011688c5c5880880fd340880808e0c50fd4390060e0b9302433244f3c9c3442410330110b9004b1dd92324090fd43b4e0326,0x44fd40c64426336224f09664993040c3b1f4742624fd40d69864994c10d90d9f358060c10c10c1fd342c50c5f0b304393b111bcb1dd3004c34fd43c1b11bcb9c,0x3b1dd3643934422493064c3b1fd43d42424fd40ec392882e03324c3123b53217312e130212e3424422fd343fd375b8d2fd3d6d2fd433d2fd438d244fd43efd43,0xfb8f06cfb24e0b8d0fced0fd440f19fcef19b84cfb24b244b8d0fd441d0fd4424fd4434cfcf]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9:List (List Nat):=[[y0,yu,y8,y4,y1,y3,y5,y7],[yG,y0,y8,y4,y1,y3,y5,y7],[y0,y8,y0i,y4,y1,y3,y5],[yj,y0,y8,y4,y3,y7],[y0,y8,y4,y1,y0M,y3,y7],[yJ,y0,y8,y4,y1,y3,y7],[y0,y8,y4,y1,yK,y3,y5],[yR,y0,y8,y4,y1,y3,y5],[y0T,y0,y8,y4,y1,y3,y5],[y08,y0,y8,y4,y1,y3,y5],[y0,y14,y8,y4,y1,y3,y5],[y15,y0,y8,y4,y1,y3,y5],[y0,yu,y8,y4,y1,y3,y5],[yG,y0,y8,y4,y1,y3,y5],[yJ,y0,y8,y4,y1,y3,y5],[yE,y0,y0i,y4,y1,y3,y5],[yJ,yE,y0,y4,y1,y3,y7],[yE,y0,y4,y1,yK,y3,y5],[yR,yE,y0,y4,y1,y3,y5],[yj,y0,y2,y0i,y4,y3,y7],[yj,y0,y2,y4,yK,y3,y7],[yR,yj,y0,y2,y4,y3,y7],[y2f,y0,y2,y4,y1,y3,y7],[y4p,y0,y2,y4,y1,y3,y7],[y0,y1b,y2,y4,y1,y3,y7],[y0,y2,y4,y1l,y3,y7],[yJ,y0,y2,y4,y1,yK,y7],[y4q,y0,y2,y4,y1,y3,y5],[y0,y0l,y2,y4,y1,y3,y5,y7],[y0,y0l,y4,y1,y3,y5,y7],[yl,yV,y2,y4,y1,y3,y7],[y4o,y0,y2,y4,y1,y3,y7],[y2X,y0,y2,y4,y1,y3,y7],[yV,y0,y8,y2,y4,y1,y3,y7],[yV,y0,y8,y4,y1,y3,y7],[yE,yV,y0,y4,y1,y3,y7],[yl,y0,y2a,y4,y1,y3,y7],[yl,y0,yL,y2,y4,y1,y3,y7],[yl,y0,yL,y4,y1,y3,y7],[y0,yL,y2,y4,y1,y3,y7],[y0,yL,y4,y1,y3,y7],[yl,y0,y2,y4,yo,y3,y7],[y0,y2,y4,y1,y27,y3,y7],[yl,y0,y8,y2,y4,y1,y3,y7],[yl,y0,y8,y4,y1,y3,y7],[yl,yE,y0,y4,y1,y3,y7],[y0T,y0,y8,y2,y4,y1,y3,y7],[y08,y0,y8,y2,y4,y1,y3,y7],[y08,y0,y2,y4,y1,y3,y7],[y16,y0,y8,y4,y1,y3,y7],[y0,y14,y8,y2,y4,y1,y3,y7],[y15,y0,y8,y2,y4,y1,y3,y7],[y0,y8,y2,y4,y9,y3,y7],[y0,yu,y8,y2,y4,y1,y3,y7],[yG,y0,y8,y2,y4,y1,y3,y7],[yG,y0,y2,y4,y1,y3,y7],[y0,y8,y2,y0i,y4,y1,y3,y7],[y0,y8,y2,y4,y1,yK,y3,y7],[yR,y0,y8,y2,y4,y1,y3,y7],[y0T,y0,y8,y4,y1,y3,y7],[y08,y0,y8,y4,y1,y3,y7],[y0,y14,y8,y4,y1,y3,y7],[y15,y0,y8,y4,y1,y3,y7],[y0,y8,y4,y9,y3,y7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9:LN true stop_T 7 stop_d_7_9:=lSF (nl:=821) (nx:=stop_x_6) (dH stop_P 2058 53 [0xb84f090094fd43ef0994fd444c3fd445c3fd4460b9900b2400c3fd43ff3c94fd447fd448c30e3b90040b9fd440b10dd00c7040b9060e1cf0e1b9060e2fd10606,0x604b8f064b2cf400b94664cfcfc106060fd34400fd376006060fd43400fd4390b900b9fd44466fd4474e0b9060e26006e00606b84f0966946b9060c766b84600,0x6e10e290cf0e3fd097fd44900c7060e3cf00fd4414fd44564040e06066060600fd4424f096646fd44869b9060e0c76646fd1076fd10800660cf06e00060e2440,0xe0c30e0f4704060e1fd4434fd4466090fd097060e060e3b8b800c7cf060fd44a0e0cf0e0b80c10e1c10e0fd41dd90f350fd1090e060e2fd10a0c7060fd44b0e4,0xc100fd3470e0c1fd41ec50f0b0fd10a0606b9b900b9b9c7b9b8b84b9c7b1b966c34b90cf0b94b8c300b9fd41fb1b9ddc3b9c3b9e1fd10b0660e0b9b9c7b1b9c7,0xb9b96c36b9c3fd44c4004b9e00c30fd420b1b9ddb9c3b9fd10c0606fd348c3fd3bac366b900b9c7fd44df09b844c74fd44ec34f090cf0949fd421f09fd40844c,0x366fd44e4f0994c3c3f09e1c3fd44f066066b9c30c30fd450b9fd451c74f3cc7fd44ef094004fd349c3fd422f3cfd42344fd44e6c364f3c94c3f3c0e24040e24,0xc7060e145fd44f604040060b90303b90b9b1b10b10e7a053b933050090330b90630030b1b1034030e2330054405a0603305046004336440e455033064e03634,0x64646606060066b93630046a635696400560903e000304c30e33b1300fd10d550600600464040e443e11e401801101501001e401e001e133161b464226608080,0x664565661010e011001e00010490880e054504fd453100b1001fd10e061133220e146001101102203320332e333208820220fd34a2e1024200202203320332e,0x33320232e255260011200808fd34bfd0ed22bb33bb249fd3ff442b42332403a2332e0fd43b41105521fd34c20fd10f121122112020215015131535411454fd44,0x950541e60101e12812182f2012142202e0f202e182e002e1422600202008802213313562233230016e1226fd110696466434003c103344fd431009c300440e02,0x20202fd4544fd431009c30c1004040e5202fd1110fd4534020262026228e00e0fd100fd3ce88060e0688fd3defd10000bf00380e0bb33bb8644668823328308,0x6e0f3566d9d966d962382233fd455223ba32bbd382282283282e46fd3df226e00226260838060680fd3e1bdfd3e0fd094f35d90e06060e260606060060e060,0xe2fd456fd094f350fd0940fd4343630600b9d9d96f35f350e1330060a03360e160e2d9060e1f0bc103300f0bfd45703360e0600fd3550e060e1bb0c5c5f0b600,0xbf030f0b0fd4580806fd356fd3e4b4fd3e2f170e0f0b90e2f17fd45906060e0600fd3570e060e1fd45af1700bf003080606c1c100bb33bb2fd45bf17fd3c7cbc,0xb332332c1883bb00bbf0dc5f17fd3e3cbcbf0dcbfd40f66f0bc100f0bc5c506060c100c10060606060e1bb00bbf0df17fd45ccbf0dcbfd45d66fd45ec1c100f0,0xb9bb0bb0bb0bb0e2f0d66f17e0fd436600608fd3ce00b3fd45700fd458fd4590e18e00606880880fd358880808e0c5c5008e12fd0c6fd3592e032822fd3e5223,0x636623bb302e032e162e088302dc090c1fd3cf0806fd35afd3e7b4fd3e6f52f0bc50e0fd45ff150e2f52fd3d006060e0600fd35b0e060e1fd460f52f0b0f520f,0xd4390f0bc10e03300f0bfd3d1033600600b9c5c56f0bf0b0e0fd35c0e060e1c506086b89dcc10fd462d9fd3e8fd109f358060c10c10c1fd35efd463c5fd3e9fd,0x10af0b0e1330c1c103303f0b0223323880e1c100fd35f0e0c100c5c500bf0e3c180e2b2b806060e1cbcb90b2030b833c3bbfd4643fd3eafd10bdd3009c39fd46,0x5bbc3fd4663b9c3fd3ebfd10cddfd462d2fd463d2fa5d2b2d2fd360fd377cbcbfd46433fd4663e0fd46733fd4683e0fd3d8d0d0b23b2b2cb3cbcbfd410d0d0b2,0x3b2cb3b2b23e06b833fd467392fd3ecf0993069c3c3fd469fd468329fd3edf3cfd411c392882e03329c3223ba32bbd332e233292232fd3ee232292c392429bb0,0x330bbfd3f33b9009fd3effd106ddfd3fa3263362fd3f0fd108f0966993090c3c3f474fd3fb326fd3f1fd097fd412690e060e3fd109fd46a00c7cf060fd46b00f,0x840c10e1c10e0fd46cfd109f350fd1090e160e2fd10a0c7060fd46d0e4c100fd3630e0c100fd46efd10af0b0fd10a00606b9b900b9b9c7b9fd10bfd46fcbb9c7,0xcfb966c3b9b9ddc300b9fd470fd10bddb9c3b9c3b9e0fd10bb90660e0b9b9c7fd10cb9c7b9b96c36b9c3fd471900b9e10c30fd472fd10cddb9b9c3b9b9fd10cb,0x9fd46cd2fd46ed2fd1b8fd364d2d0fd378d2fd473d2fd474d2fd3c1d2d0d2fd456d2fd460d2fd470d0d0fd472cbe0fd475fd476d0d0fd477fd478b2e1fd479d0,0xfd47ad0e2fd47bd0fced0fd47cd0d0fd47db2e0fd47ed0fd47fd0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10:List (List Nat):=[[y0,yu,y8,y4,y1,y3,y7],[yG,y0,y8,y4,y1,y3,y7],[y0,y8,y0i,y4,y1,y3,y7],[y0,y8,y4,y1,yK,y3,y7],[yR,y0,y8,y4,y1,y3,y7],[y6Q,y0,y2,y4,y1,y3,y7],[y0,y2,y4,y1,y6R,y3,y7],[yE,y0,y0i,y4,y1,y3,y7],[yE,y0,y4,y1,yK,y3,y7],[yR,yE,y0,y4,y1,y3,y7],[y47,y0,y2,y4,y1,y3,y7],[y6S,y0,y2,y4,y1,y3,y7],[y28,y0,y2,y4,y1,y3,y7],[y4q,y0,y2,y4,y1,y3,y7],[y48,y0,y2,y4,y1,y3,y7],[y0,y0l,y2,y4,y1,y3,y7],[y0,y0l,y4,y1,y3,y7],[y2g,y0,y2,y4,y1,y3,y5],[yj,y2g,y0,y2,y4,y1,y3],[y0,y2,y4,y1,y41,y3,y5],[y0,y2,y4,y1,y6T,y3,y5],[y0,y2,y4,y1,y0K,y3,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10:LN true stop_T 7 stop_d_7_10:=lSF (nl:=821) (nx:=stop_x_6) (dH stop_P 833 84 [0x606fd365c3fd3c2c366b900b9c7fd480f09fd481cbf09c7cffd482c39e0fd475f09fd476f09f09c366fd48299c3c3f09e0fd444c3fd483066066b9c30c30fd4,0x84b9fd485c7f3cf3cc7fd482f09900c3fd366c3fd477f3cfd478f3cf3cfd4826c3699f3cfd447fd486c30e3b90090b9fd47bfd106dd0e0c70b90b9060e1b9060,0xe1fd106066060600fd47efd108f096696fd48696b9060e0c766b86fd107fd1086006e00060e2990e0c30e0f470fd097fd449060e1fd47ffd097fd483690fd097,0xe060e13360330860823328038060060e0d9cb00bf02e08282233236326e023bb302e032e162e003302b90303b90b933f21dddd0e8a043b9330330b9063003b1,0xf21069e03e06396996e006060066b936300f216a6346946003e000309c30e33f21300fd10d04406336009336990e4400330e133b900303803b902233238800b,0x900d30e0b900fd3f2fd1120e0bb0bb00bf008800bb03303044002b42332330e3330e0d30d300b10220332033232e133238820220fd3682e102fd3fc200200880,0x22bb33bb3644662b423323306e233226e0fd1136946e022033220d3323ba28228233282382e40fd3fd22600202008080202fd36ac322bb33bb2fd4889fd3ff43,0xe02332c1033b9009239fd3fecb32cb2662c30094402020fd36b20c32e60202b900b92fd111fd489cb2cb2662c3c1009920b9220620e12e1fd111f0cfd4532026,0x138223341331822822188121fd36c212e102e018184242118225541b52182282e01fd36e212e142b322defd36f2e281822b332313132e233218812e282822432,0x3261273132b5112e03321201fd370cd9fd383080842424f34c33232e01e0313113394fd3ff4423321003]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7:List (List Nat):=(((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ (stop_d_7_3 ++ stop_d_7_4))) ++ ((stop_d_7_5 ++ (stop_d_7_6 ++ stop_d_7_7)) ++ (stop_d_7_8 ++ (stop_d_7_9 ++ stop_d_7_10))))
theorem stop_l_7:LN true stop_T 7 stop_d_7:=(LNa (LNa (LNa stop_l_7_0 stop_l_7_1) (LNa stop_l_7_2 (LNa stop_l_7_3 stop_l_7_4))) (LNa (LNa stop_l_7_5 (LNa stop_l_7_6 stop_l_7_7)) (LNa stop_l_7_8 (LNa stop_l_7_9 stop_l_7_10))))
def stop_x_7:=t16 stop_d_7
set_option maxHeartbeats 0 in
theorem stop_n_7:662=stop_d_7.length:=by decide +kernel
def stop_d_8_0:List (List Nat):=[[yy,y0,y2,y4,y1,y0g,y3,y5],[y0,y2,y4,y1,y0g,y3,y5],[y6U,y0,y2,y4,y1,y3,y5],[y2h,y0,y2,y4,y1,y3,y5],[y0x,yy,y0,y2,y4,y1,y3,y5],[y0x,y0,y2,y4,y1,y3,y5],[yy,y0,y2,y4,y1,y3,y5,y2i],[y0,y2,y4,y1,y3,y5,y2i],[y2Y,y0,y2,y4,y1,y3,y5],[yg,yy,y2,y4,y1,y3,y5],[ye,yy,y2,y4,y1,y3,y5],[yy,y0,yb,y2,y4,y1,y3,y5],[yw,yy,y0,y2,y4,y1,y3,y5],[yy,y0,y2,y4,y1,y3,y5,y7],[yy,y0,y2,y4,y1,y3,y7],[yj,yy,y0,y2,y4,y1,y3],[yJ,yy,y0,y2,y4,y1,y3,y5],[yd,y0,y2,y4,y1,y3,y5],[y0,y2,y4,y1,yn,y3,y5],[ya,y0,y2,y4,y1,y5],[yg,y6,y2,y4,y1,y3,y5],[ye,y6,y2,y4,y1,y3,y5],[y6,y0,y2,y4,y1,yf,y3,y5],[ym,y6,y0,y2,y4,y1,y3,y5],[y6,y0,yh,y2,y4,y1,y3,y5],[y6,y0,y2,y4,y1,y3,y5,y0O],[yN,y6,y0,y2,y4,y1,y3,y5],[y0d,y6,y0,y2,y4,y1,y3,y5],[y6,y0,y2,y4,y1,y3,y5,y7],[y6,y0,y2,y4,y1,y3,y7],[yj,y6,y0,y2,y4,y1,y3,y5],[yj,y6,y0,y2,y4,y1,y3],[y6,y0,y2,y1d,y1,y3,y5],[yd,y6,y0,y2,y1,y3,y5],[y6,y0,y2,y1,yn,y3,y5],[y6,y0,y2,y1,yi,y5],[ya,y6,y0,y2,y1,y3,y5],[ya,y6,y0,y2,y1,y5],[y6,y0,y2,y1,y3,y5,yk],[y0y,y6,y0,y2,y1,y3,y5],[yg,y6,y2,y1,y3,y5],[y6,yc,y2,y1,y3,y5],[ye,y6,y2,y1,y3,y5],[y6,y0,y2,y1,yf,y3,y5],[ym,y6,y0,y2,y1,y3,y5],[y6,y0,yb,y2,y1,y3,y5],[y6,y0,yh,y2,y1,y3,y5],[y6,y0,y2,y1,y3,y5,y0O],[yN,y6,y0,y2,y1,y3,y5],[y0d,y6,y0,y2,y1,y3,y5],[yw,y6,y0,y2,y1,y3,y5],[y6,y0,y2,y1,y3,y5,y7],[y6,y0,y2,y1,y3,y7],[yj,y6,y0,y2,y1,y3,y5],[yj,y6,y0,y2,y1,y3],[y6,y0,y2,y1,y0M,y3,y5],[yJ,y6,y0,y2,y1,y3,y5],[yr,y0,y2,y1,yf,y3,y5],[ym,yr,y0,y2,y1,y3,y5],[yr,y0,yh,y2,y1,y3,y5],[yr,y0,y2,y1,y3,y5,y0O],[yN,yr,y0,y2,y1,y3,y5],[yr,y0d,y0,y2,y1,y3,y5],[yr,y0,y2,y1,y3,y5,y7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0:LN true stop_T 8 stop_d_8_0:=lSF (nl:=662) (nx:=stop_x_7) (dH stop_P 6458 59 [0x99c6c67b37b30970779e0b4799b3e2c699c6b3b30b307708b3b20948b3e2484bbe00bb0e0dc0f260b3f4a44b34004b3c69c67cac67cac697c677c6b37c6894c6,0x87c69c6b3c6b3c679b299b299b29b3b294c689b49e1b39b3997b277977b3b5b37ddb5799ddb3dd7b37e09e2b2b2f4bf1c9b2b3b2f2ef259b59b5b3f0cb34b3f1,0xbb3f36b34b39f28909977bd070b50b507e0b2079b50b5c4f25040f40070409070700700709090c40e1bb00bb99cbcb9e1c5009bb0bb0bb0bb0e29e20b20c5b2c,0x500924477b7270b52b5072b42f25272b427f0f240f2727040202072072e0f3f272e202f3f072bb00bb24922442400420bb220bb20e12e20f2324f2f2024e0b50,0x880844b3bbb30f0f0b3bb79c4b39004004e022c4b3c4b32b3c4202740474b3b342442b3e0c400b3e100dcb324282827284b524b3f0f27c4f0fb5b72b5c4f377c,0x92b42f252f0c2b427724b3fc82fa244b3242c4fd1192c4f0f2e0fd1192f84227227242fd119b3fa5274c4424922fd11a44f0f24e12c47224f0f42f0f4c4742e2,0xf70f5624f4124240e060e2b30b3060b30070070e04040e1b30e27080b80048b30b30840e4b3900dcfa60040e06060fd11b00fd11b00606060607007007080408,0xb9004dc4dc446644b800b84b3b8040844b90b90b9060070070070b5070b5dc66f5740f2904b8dcb40f1b0b4dcf5860066fa70b50fa26b5077044b37b8070b50b,0x5070b4b3f7107b3b4076b50b56f3807b80606070070060606060e1bb00bbb84b8446644004bb0bb0bb0bb0e2fd09f66f2440f4204b860060077b2040b4097404,0x770e177b2090c400f8507077bd070e070b477097b40790c4f840e1bb00bb9e5c5009bb0bb0bb0bb0e29e20b20c5b2c50090077b20404047404b370e2b3f7207b,0x3040b307b8b37b8070e070b30b30740b3fa504070074bb00bbb84b84e3004bb0bb0bb0bb0e2fd0a044f5940f8604b840043302743403b582822f0f33f0f29922,0x4343b32fd11a5445083403482332f3ff0f99d8d84e1bb00bb9494e1004494e4b14994e0207a992b3f0ca090880994b2499f73bb00bb44994004aa22f0fb5b5f0,0xf29922aa24f57f2442aa2f48f0f99f48f599e04949900880e3b2f4b00b4b2060f7000b800f2900f4200b800700f1b00700fa8840800b20080d100f868080ca00,0x7844b2009b20f870040b20e5900b20b840b8009fc90040e0998e00d30ba0ba0d30b4dcf26b2f1c0b29b2b4b20f239909dcf560f880fca0f740f5a88909880d18,0xd1808b20b28080808d10f758bb00bb99b299b29e1b2f76009b2bb0bb0bb0bb0e29e1b2b2b8f77009bf4b3b844bfb8bf8b88bfb84e1bfb14bfb2b8b24e1bf448,0xe0bff03bfb5bfb5bff03bfb4b3b2bfb29b4bff2f4b5bfb5b3f41884bf488bfdb8bfdb8bf8b2bfb28bf8bf8bf4b1bf9494e2bfb1bf9bf4bfb1944920710420fa2,0x104088004040e24040400552210012f280221121001255200fd11f0e0440400407b5b08b787e38b0b0b5b7b57c97cab0b4fa9faaf78f34b0b4b7e0b5b7b5b7b7,0xb64f39fd120f3af3eb6477b0b07b77c977b77b0f2cfd1217f4cb07b77b7b6f2cfd1217f5bb677b0b0b7b0b07b0b0f5cb0f8ab0b7b0b7b0b6f5db0b6b0f5eb0b7,0xb77c9b07b7b77b7b7b6b7b77c9b6b0b7b0b7b0f4df79b0b6f5fb6b7b7b67b0b0bdbcc9f02f02d6bcbc7d677bcbc7d68f02b5bc87d6f02f02d6d67bd7bdbcc9b0,0xf02d6bcbcb0b0bcbcf60b04fcbf34bc4d6b0f02b0f4eb0f8bb0bc7b4bcbc7bcb4bc7c9cabcb5bc8bcb5b4bcd6f02bcf02d6bcf02bcf02bc77bcf02bcd6bcd7d7,0xbcd7d7bcd6f02b5bcb5d6d6bc4f61fc7bcfd124f2a4d6f02d6f027b7f0a7fabf4ffc3f627b7beb77c9daf8cfacdafadf8df2bfcc7f0a7f0a7c977be77f0afd12,0x57f8ef0a7f0afd1257f7af0a7b7b77daf8ff7bdaf63f7cf7df907b7be7c9b77b7be7c9b7daf91f7fdaf43f440077b70b50b40b0070707b507b5b707e0d607c40,0xc4f0400f9207007b007f4c0770b4bc70bc7b407c470c47f04f8e0e1bb70b00f04bbb0bcb0b0bcf04b0c4b0fcd00b0bbb40f04bb70b4bb70f04bb70f04070f040,0x70f04bcc4bcf04bc0d70d7d7f0400c41077b70b5140b6071707b507b5b71707fd1ab07b40711c4d507f0817b617f5b177171b41717117d5f7a14171174170b60,0xd51b6b4b6f64b4d511b610011b40d5170b4171d5171d51b61d5171b6b411d510f6501f931e133b0b0343f18b0f5cc6c6ab0b0a1b07b034134f18b0fd1aff18f1,0x8343f18f1ef8f5b6b65c63b13b1c6b0b00808f1ef1eb6b6b05b05b0bcb0bce0f1eb0ab0b0a1b0705b015b00b0b7f1855b15b6b65b0e0b6fcfb0b0f1e11b01001,0xcb17ab09cbf14f34a190880bcbcb017a0b0b00b7a1b0e0f0111b01001b1b1b0b0a9af14b0f8abdbdab0b0af14f14a9af14f01f7b4fd126f144bdb1f01b1f01bd,0xb0b0f01f01f49f64b0ab0abcb0b0bcf01b0ab0b0af14aaf01b6f01f14b6b0b01cd11411fd1b1117114115411b6f5d1e0f4e191e041e0f631e0fd1281e04181ca,0x171c01b11b11f2dfcd1e2011b611b711b611711fd1b2fd1b311bcd71e45b61cfb611b01e1b11b01e5f94133033b00e0b00a003430fd12af7c50051070341340,0xfd1b50303b10b900b90e0808b9505b0101e0a0b90b9550500510705b015b000b70b0bc00b0fd12a1010e01750400f3e51408801101750b600b751b60b60bc01,0x1b60e255b60e0f8b09005450fd12bf7d500fd12c00540e1b10b900b900b950510b01b90b90b955050050b631411fd1b6314117118ca11071011b011b711b0117,0x1b01bc1e0b71e0fd12d1133113431b0f5e1e0b01a1134311f901e1b33b13b11b0b01e25b01b0b01e1b011b01a1e5b010e040f4d880d70b4006ba00baf9100b80,0xfc700d300b810700fc710700fd1b780e0ba8b900b9080d100f658080ca0078b900b9b6b6f9400b0fd1b80fd1b900b00faeb40b90b9060e0d300ba00d300ba10,0x700b710700b7bc10d71f6711ba00baba1010e0baba0d3b0909d3f798e00b4bcd70d3bcb40bae09ba09bad3baf7f0d30fc70d30fd1bc0808e0ba0bae08808d10d,0x780ba808ba08d10fd1bd8bbd30b00babbb0bcb0fcfb0bcd7bab0bab0fd1befd1bf00b0fd1c0bbb40babbd30b4bbba0babbba0ba0d30ba0d30babcbabcbad7c8f,0x67ba00ba11411fd1c1114117118ca11071b01b611b611b711b6117101e4b5151b61e0d71b41e041e0f4311411fd12e11f0311481b11b11dbd71e081dbbf1f931,0x15b611b0b611b11b41e3b611c811f0311b61d71f67bc1e341f69141f0318db1bff951b01b61b61c81b61f03d7f67ba1e1b5e01f03b0414f03f5f1881b4bcd71f,0x3bcb41c81c8b5c81b51f03c8f44bf8bf8e0b5b5c8b5c818bc8dbbfd78bfc8118c81f03b5b0b5c81b0bcb0b0bcc811b01b4bcc81f03bcb41c81c81c81c8bc11c,0x87b1b1b07b05b0e1c9b0ab0b0a75c95c9c95b6b65b3755b0b3b37585b0b38ab3b0e0a7f8055b3fd12f5b3b6b3b655b0b0a5b0ab05e3b65e0b0ab45b0ab05b45f,0xd12d5b05b75b05b65b05b65b0a55a5b0b0a5b05e1b0e077b08f2c87e2b0b4fd1c5fb1fb2f50b0b4fd1c9fd1cab7e1fd1cbfd1ccb6b6fd1cdfd1cefd1cffb3b6b,0x67b7b777b0e07b0b0c9fd1d17c9b07b7c9b7fd1d27b7c9c9b6c9fd1d37c9b677b0b07f2cb0f2cfd1217fd1d4b07fb4b77f2cfd121b6f2cfd1217fd1d6b6b0b0f,0x96b0f97b0f98b0b7b0b6fd1dab0b6b0f99b0b7b0f9ab0f9bfb5b0b6fd1dfb6b7fd1e0b67d6d6bcc9b0bcc9fd1d1bc7b4bc7bcb4bcb4b4bcc9d6c9bcc9c9fd1e1,0xfd1e2bcc9bcc97b0b0bdbc7bdd777d7fd1e3bcbc7bd8d7ca77d6b7bc87fb6d67bdfd1307bdfd1307fd1e5bdbcb0b0bcbcfd1e6b0b0fd1e7f50bcb0fd1e8b0d6b,0xfd1e9b0fd1eab0bc77bcd6bcd7bcd7d7bcd7d7bcfd1ebd6b7bcb7fd1ecf33bcb6fd1edf9cbcfd1effd1f0b6fd1f1d6fd1f2d67b7b77c9c97c9fd1d27c97f22b,0xec9be7c97c97f6d7f6d7f6dfd1317fd1f3f6d7beb77f6dbe7f6dfd1317fd1f4f6df22fb7fd1f6f22beb7b7befd1f7fd1f8fb8fd1faf22b7b7bef22fd1fbfd1fc,0xf22fd1fdf9dbeb7beb71b7b72b77b7182be8be172fd1ca1b02b01fb92b41fd2002f331b41771b61fd2011f9e1b6c4b7b71c91c91c9fd1e11c92171beb7be17b7,0x11fd2031c91c42c42e0fd1252fd204227befd2051f0a172f0abefd12512fd125c4fd20612fd207fd20822fd2091be1fc32fc31fd20afd20b12da1be1da2fd20c,0x1fd20dfd20e21fd20f1fd2101be1fd2111bee17bef0af0afd1257fd212fd213fc3fd214dafd215fd216dafd217fd218fd219fd21a7bebe7c97c97c9fd1e27c9d,0xa7c9fd21b7c9c97f0a7f0a7f0afd1257fd21cf0a7f0afd1257fd21df0adafd21efd21fdafd220fd221fd222fd223dafbafd225dafd226fd2270f08f081c9b61c,0x9fd1d31c91f0e1c91c911c9fd203fd21b17b6171b61b6b6060606fd1320fd22860fd229116fd132170fd13207fd22afd22b11708fd132ca07f08b718f0eb6fd2,0x2cb6fd22d11b61fbc00fd22f11fd2300b00fb31b0f0e11f8110fd23201fd2331b40f9c0b41fd2341e2fd2351b71f9e1b71771b6c91b60b68ca180b67be1b65b0,0x1b05b61b40fd2361b60b41b61b71b61fd2371b6b60b1b1151b61c91fa111c911c91b61b617b6055b30b3fd1330fd238b30fd23911b3fd1331b60b607b6fd23a1,0xb65b6551151b655b61fa111fd23b10fd23c01b61e177be7b7b47b0b0bdbdcaca7f33bd7bdfd23d7bdfd23e7f82bd7b0b0fd1d4b4d7fd1e37b4d77f04fd1f37fd,0x204fd21c7fd2287fd238b4b0b0b4fd240b0f04b0fd241b0fd242b0b4f04b4d7b4d7d7b4d7d7fd243f04fd244f0477be77b77f807fb47fb67f1a7b7be7befd205,0x7fd2297fd2397fd2457fd2467fd247fd2487f33f1abecabe7fd249fd24a7fd24bfd24cf1afd24dfd24ef1abefbdb7b7fc4fc4f6afd251fd252fd253f1ab7b7be,0xf1afd254fd255f1afd256fd257beb7beb777be7b7b67b6b6fd258b4fbefd25a7f82b47fd24bd57fd25bfd25ccae07b6b6fd1d6b4fd1e57b47d5fd1f47fd206fd,0x21db6fd22afd22b7b6fd23ab4b6fd25db4fd25eb6d5b6e2b4d5b4fd25fb4f9ffd261b4b6fd262b6d5fd263b6b1e0b05b05b0f96ab0b0ab075b05b0b0fd264f18,0x5fb75fd207fd21e5b6b65b355c6ac6b0e0ab37585b0c68cafd24d55c6ca5c6b6b3b65ab0b4ab05b45b4b45fd2655e0b05e1ab0b0a55a5b0b0b6fd266ab05b05f,0xd12d5b05b75b05b65b05b65b05e1b07ab0b0f50ab0b07a8b08ab0ab4b4ab0b0af33ab0ab7ab0b0b6ab0b0fd267ab0f01e0b0ab0ab0f97ab0b0af14afd1f6afd2,0x8fd21fb6fd22cf14b6b0aab0ab0e1af49fd24eaabdf49b6bdf49f49fd25db6ab4ab0ab0b4afd268ae0b0b0ab0ae3b0b0ab0b0b6afd269ab7e0275fd26a572fd,0x1caf6c55f982fd1e8f6c225be52fd2095fd22df6c527585728f3f552e0f3f2fd24022f3fbefbd55be2be52f3ff3ffd25e55b7b72b45fd26b2f335b45b0b05b65,0xfd26c5fd26d5b625fd265afd26855b0b75b75b05fd26e5e0fd26f25be52fd2705fd271fd27225fd27355be5fbf5b1e01b61fd275171b615b61b6fd1da1fd1e91,0xb011fd1f711fd22011fbc11b61b6c08b6cab37b6fd27618b355c0b0c0f2df2dfd241c0f2df6a11c0f2d1c0b6b3b615b6b61b4b6b6fd277fd2781b6b0b6b4d71b,0x61b71b61fd2791b0e0cf5b05b65fd26e115b65b0b65b61b0b011fd27a1b6fd27bb01b61e10b1b1055b00b00a05fd1f85fd20afd2215005075b05b00fd27c0556,0x6b00b0a0fd251556fd11b50b60b6507585b008a5a5e3b0b65b05b05b0b0a55a50b005b0ab45b05b4ab05e2fd12d5b05b05b75b6b0075b60fb35b60758085b65,0xb6b60b45b60fd2675b45fd26d5b65b75b65b0b00b1b1055b60fd1ea0b005fb85fd20bfd22250fd22f05b6055606fd1340fd24260fd252556fd13450b60b65b05,0xb05e3b65b05b0b6b055fd27d50fd27e05b65e11b01b0fd27ffd2801b01b07c91b0b3b08ca18b3b07fd2815b0b01b4ab01b0ab41b01b0b7be1b01b0fd12dfd12d,0x1b0b6b1e015b01b0f991b01a11fd1fa11fd2231e1b355b3ab3b0e0afd135fd25311b3fd1351b3b6b3b61ab05a5b05fd26f115b01b05b05b0b6a11a1b0b0a1b01,0xe127afd2822f33a72fbb7f33282fbb8f33272f33ab02b0afd2832b7b72b4b42b6afd2842f33ab6b7e0f3daaf9a2d7f3d22abea2fd20cf3df81f3dfd23bf482a2,0xe0f482d722be2e0bef482f48f48fd25f22aa22fd270aabe2fd27aafd27da2b42b72b4b72d7d72d7d72a2a0baba0b00f9b0d70b406fd1fb0fd20dfba0d30fd232,0xd30fd23c070f9c070fd285080808d10d780fd254808d10d188d1d10d1f9ffd261880788d1ca07fd286f8288b4b0b6b0b4b6fd27166b0b6fd27b0b00fd27eb0b,0xfd287fd288fd289fd28a0b00fd267b0b0fd28bfd28cb466d7b4b4b60b4b6d7b6fc0b6e06fd28e0ba0fd28f6ba6fd2900b70f336b70b4b4bae0d3b0b0fb5b4d7,0xd3b4d3bafd1fcbafd20efd225d3fd291d3fd292d18b08b48d1bdd78d1fd2558ba8d1d18d1d1fd2938b4b0fd266b0b4d7fd272b0bab0fd294fd295b0f45b0fd29,0x7b4bab4d7d7dbfc0fd298bafd299ba1b61fd29a1b6171b68b68ca18b3b67fd29b1b65b01b05b6e0d11b61b71b61fd29c1b4b4b1e0151b61d71b411fd1fd11fd2,0x261b61fd2331f031b6b3558b48dbbdd78dbfd256118db1b688b6dbb3dbb6fd26218b45b0551151b65b05b61b0b411d71b4b6d7b6fc0b4b4b61b61c81fd29d1b6,0xb6fd29eb6f03b68db8dbfd29fb6b0b0b6d7fc0d1b6c8b6fd2a0c8e0f03b0b0fd1dfb4d7f03b4f03c8f9dc8fd20ffd227db8b08b48dbbdd78dbfd2578c88dbb4b,0xb0b4fd273b0c8b0b4c8b4d7b7e0151b61fd1f1121b61fd2a1171b611be11fd2101e1b3552e0fd1362fd24321b628b6ca27b6fd2a2182be112be12b66b6125b6,0x51b65b05b61b0511515511b42fd2a32b41b6211216fd28e21b61b6be1b6b61b7b61b61b6171fd2a41f9e172fd0e37fd24b182fd0e38ca175fd26d1b05b01fd2a,0x52b41fd2a62f331b41b6b61b7b70b7b7151fd1e01fd1f21211be11fd2111e10552e0fd11f2fd24422be112be12fd11f0fd263125fd26955fbf11be5155121121,0xfd28f21fd29d1b61b71b7b6b1b1b03e2b1b13bdb13b53b13b53b13e2b13b3b333c6bdc6bdc6b373837c68f1e33c6b3c6b3c6bdb1bdb1b13bd3bdbd3f1e3e0b1,0xb33b33b1f01b1bd33f1eb3b1f05b1f6bbdb1b3b13f1e3b53b53b1b3b13b1b3b13b1b33b13b1b5dcf01e0b1b5dc7bd8bd8dc7bde0b1e0f01f01dcb5f53b5dcf01,0xb1b1dcf05fd0c8fa0b1b1f01f01b0b1e1bdf01b1bdb1f53b1f53b1e1dcbdb1bde2f01bdf53bdb1bdf49bde0b1b1bdb1bdf01f01b1f53b1f01b1e1bdf53bdf01b,0xdf05f05bdb1f05b1f53f01b1e0b6b3b5b1b1cdb5b3b1cdb3b3b1cdb1cdb1cde1b3b1cdb3b37c08b37c08b3c0b3c0f16c0f2dc0f46c0cdc0b3c0b3c0b3b1b1b3b,0xdb1b1fd2a9fd2aab3b1e0bdfa3b3b1cdb5b3b5b1f46b3b1e0f16b3b1b3b1b1f46b3cdb3b1b3b1b1b3b1b3b1f16cdcdf46b3b1fc1b1b3b1b3cdb1b30b1b03e2b9,0x3b93e20b130b13b53b13b53b10336060603360e27383708b13b13e2b3b1b10b13b13b1b1dc33f05b30f050b3b1b1bd3b13bdb1f0563033fd12a3b53b13b50b1b,0x10b50b10b10b507080807b3b1b10bdb3b10fa0b3bd0fd12b6b50b56b10b1b10b1b60b30b90b90b9060b90e2606060606060e1b1b3b1b3b166b3b3b10b1b3b1b1,0xf0566fd12bb30fd2ac0b3b160063b53b1b1fd2ad3b5b1b73b1e0b03e2b13b13e2b1b13b3b137b3b18ca38b3b17fd2ae3b1b13bdb1f053b1b1bd3b13b1b5b73b5,0x3b1f83fd138b3b1b1b333b3dcb3dcb3f8333b3e2b1f053b13b13f833e0b1b3b13b1b3b1b1dc33f83b3b1f05b1b3b1b33b130bad10b90b90b90b9060b90ba0ba0,0xba0ba0b50ba0b50ba0808080808080d1880d18807880788bdb1b1f05bdb1ba66b1b1fc10f050fd2acb1f05fd2affd2b0fd2b1fd2b20b10fa0b1b1fd2b3fd2b4b,0xd66babdbdb10bdb1fa3b1fd2b5b1e06ba0ba0ba6ba6ba0b50ba6b50bdbd]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1:List (List Nat):=[[yr,y0,y2,y1,y3,y7],[yj,yr,y0,y2,y1,y3,y5],[yj,yr,y0,y2,y1,y3],[y0,y4k,y2,y4,y1,y3,y5],[y0,y2,y4,y1,y0p,y3,y5],[y0,y2,y4,y1,y3,y5,y0D],[yl,y0,y2,y4,y1,y3,y5],[yg,yc,y2,y4,y1,y3,y5],[yg,y0,yb,y2,y4,y1,y3,y5],[yg,y0,yh,y2,y4,y1,y3,y5],[yN,yg,y0,y2,y4,y1,y3,y5],[yg,y0,y2,y4,y1,y0M,y3,y5],[yJ,yg,y0,y2,y4,y1,y3,y5],[yc,y0,y2,y4f,y4,y1,y3,y5],[y0b,yc,y0,y2,y4,y1,y3,y5],[y0b,y0,y2,y4,y1,y3,y5],[yc,y0,y2,y4,y1,y04,y3,y5],[y0,y2,y4,y1,y04,y3,y5],[yc,y0,y2,y4,y1,y3,y5,yp],[y0,y2,y4,y1,y3,y5,yp],[y0N,y0,y2,y4,y1,y3,y5],[y4g,yc,y0,y2,y4,y1,y3,y5],[ye,yc,y2,y4,y1,y3,y5],[yc,y0,y2,y4,y1,yf,y3,y5],[ym,yc,y0,y2,y4,y1,y3,y5],[yc,y0,yb,y2,y4,y1,y5],[yc,y0,yh,y2,y4,y1,y3,y5],[yc,y0,y2,y4,y1,y3,y5,y0O],[yN,yc,y0,y2,y4,y1,y3,y5],[y0d,yc,y0,y2,y4,y1,y3,y5],[yc,y0,y2,y4,y1,y3,y5,y7],[yc,y0,y2,y4,y1,y3,y7],[yj,yc,y0,y2,y4,y1,y3,y5],[yj,yc,y0,y2,y4,y1,y3],[y0,y2,y4,y1,y6V,y3,y5],[y4l,y0,y2,y4,y1,y3,y5],[yw,y2k,y0,y2,y4,y1,y3,y5],[y2k,y0,y2,y4,y1,y3,y7],[ye,y0,y09,y2,y4,y1,y3,y5],[y0,y09,y2,y4,y1,y3,y5],[ye,y0,y2,y4,y1,yo,y3,y5],[y0,y2,y4,y1,yo,y3,y5],[ye,y0,y2,y4,y1,y0q,y3,y5],[y0,y2,y4,y1,y0q,y3,y5],[ye,ym,y0,y2,y4,y1,y3,y5],[ye,y0,yb,y2,y4,y1,y3,y5],[ye,yw,y0,y2,y4,y1,y3,y5],[ye,y0,y2,y4,y1,y3,y5,y7],[ye,y0,y2,y4,y1,y3,y7],[ye,yj,y0,y2,y4,y1,y3],[ye,yJ,y0,y2,y4,y1,y3,y5],[y0j,y0,y2,y4,y1,y3,y5],[y0,y2,y4,y1,yY,y3,y5],[y0,yv,y2,y4,y1,y3,y5,y7],[y0,yv,y2,y4,y1,y3,y7],[yj,y0,yv,y2,y4,y1,y3],[y2D,y0,y2,y4,y1,y3,y5],[y0,yb,y4,y1,yf,y3,y5],[y0,y2,y4,yf,y3,y7],[y16,y0,y2,y4,y1,y3,y5],[ym,y0,yb,y4,y1,y3,y5],[yJ,ym,y0,y2,y4,y1,y3,y5],[y2h,y0,yb,y2,y4,y1,y3,y5],[y2x,y0,y2,y4,y1,y3,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1:LN true stop_T 8 stop_d_8_1:=lSF (nl:=662) (nx:=stop_x_7) (dH stop_P 5685 74 [0xbabad1bae1bdbababdbae5d18f058bd8bd8ba8ba8d18d18bdf05f6bf05bdfa3bae1fd2b6fd2b7f05fd2b8f05fd2b9bdbabdbafa3c8fd2b5bae1b5b5b1b1b3b1b,0x5b5b378e1b37b3b1b3b1b3b1b3b1e0bab3b1b5e1b1c8b3bdbdb1b1b6b5b3b5b1b5b1b5bdb5e3b1b1b5b5b3b1b38b38bd8bd8c88b58b3b188b3db88bdb3b1b3b1,0xb5b5b3b3b1b3b1b3b1b3b1bdb5b5c8b3bdb1fa3b1fd2b5bdbdb1b3b1b5b5b1c8b5e0b1b1b5b188dbb1e1fa3fd2b5bab1b5b5c8e0dbb5b1b5b1b5c8b5bdb5e1db,0x8b18bd8bd8c88b58bdb1f05bdc8b5b5b1bdb5b5c82b42827287729727bd27bd2e672727e027bdb52b5772b42bd282b42bd2b52b52fd2ba24bdfd2bb2bdbd479b,0x2929bd9bd22992c5fd2bc9c59b22bd7229927dd7c52e2bdbd2bdbd2929c4292c4bdf04fd23d2c4bd2bd2e2b4282728272272c42c4279c4929922bd94c4fd2bd2,0x42992fd2be9fd2bf92c47227c4b5c472b529f0492f047c47c42b42bd2b52822bd22bd2bdbd2bdbd27724c4fd2c02bdc4429290f85202bd0bdf92fd23e20bd2bd,0x2e2fd2c12e0bd07207227282b428b900b92bdbd22662c500dcbdfd2c2242bdbd420b9220620e272b5270b52e20bd2bdbd2b4282b42bd20262fd2c32b52bd2b50,0x7707707e04b20477fd2c4fd2c5070b50b507e0db076b50b56f2507bd07808d1077f8280787080807808d1088088bb00bbb4c5f0bb4fd2c666c5c500c5bb0bb0b,0xb0bb0e2b466f10b40d10c5f1060062277b72b52b4020207202727d6227b52b52702fd2c107227927fd2c72702072b427227b427bd2020bb00bb29922fd2c899f,0x42fd2c900920bb220bb20e12e20f1f2f1ff1f20292e1723423422bd9332f6c332e2fd13b3234252fd2c652278282bd922f04fd2402e5fd2c82e09202bb2e402,0x92292e0fd2ca992e292990142c5bd0c57214c5df545dfc5fd2bc1cdcd1c0c0fd13c11fd2be1c5c510808c5c5f2dfcdfd241f2df2d9c0c09fd2c9f2d00bb00bb2,0xc5b2fd2cbc5c52bd299299dfdffd2cac59009b2c500752402bd50408800c50e12c50229020e255c50e26055fd2bf50050c500fd2420e290fd13400900c522c55,0x5212b512e01422bd22721421121261c522f04fd2432e48282e09c5220bb2e79202e1712422bd1242882292fd2cc20202e4022055212012e011212010220fd244,0x2e6f042e20332472346e0b77336a69a6656650e080867fd2456e096336e02242fd13d62bb00bb269262ca6e0b78600664664088022bb00bb2fd2cd626886e0b7,0x26006e0277624776769676e40067fd2466e076e3fd2ce2fd2cf626fd2d06b5686867e167b7b56b5776b4fd2d1fd2d26f349b4686b56b56b7646fd2d36f3e6477,0x64767fd13e67b7696fd13e7fd2c76e4fd13e6fd2d4674b7494944b7664b746649b779766b74664966946fd2d564fd2d66e12e062626262272272e0b42e062627,0xfd2472e37282d622b582e2626622620bb2e78202672927fd13fd6fd2482f02d62d627227227282b5282e1626279f02929922fd2d7646f34242fd2d866d62fd2d,0x96692f0272276b5672b52662766f022772d62e0d626f1f2f1ff1f2d62b52b528246fc22fd2db6426260e06060e2606062072070e0400fd2490060060e37080f0,0x800b58fd2dc6fd2dd0fd2de0040e4fd2df202fd2e02e00862206060fd140f08fd24a00f080f080606060607007007080b508b9004f6e4fd2e144fd2e266f0844,0xfd2e300fd2e44fd2e5fd2e6040f3e44b90b90b9060070070070b5070b5f0866f0840fd2e704fd2e8f6eb40fc20b4fd2e9fd2ea6f0800f0866f080b5086b50772,0x442744247fd2eb270b52b5072b42f25272b427d507f080202077fd24b207272e50202bb00bb24fd2ec22fd2ed66d52400420bb220bb20e12e20fd2ee24fd2ef2,0x2600f08008f0880076060e1b70e0720628062e01105561001060606214020701fd24c01600110e274640e14220077b70b5040407070e0707fd2f0077067b50b,0x56707f0807606fd2d4070e07060667d504070074bb00bbfc54fd2f144fd2f266d544004bb0bb0bb0bb0e2d566d540fd2f304fd2f46006334334f1833f18a99a2,0x4763423464fd2f5c6c65445caf1efd24df1ef1e990808c633c64e0242e042fd2f642bb0bb09494fd2f74e02fd13d646b724004cb27a69cb6f34a29088022bb00,0xbb4426624004aa9aa9f14b1b1f14a99abd94fd2e1fd2ec4f49f01fd24ef01f019e0aabdf49fd2f1244292fd2f8929924422ca4b2242824fd13d424fd2cefd2cf,0x2d8b72b7d822fd2d82fd13b22fd2dcfd2e22fd2ed422842428d82d82d8f3fbefbd2d8be2be22f3f2fd2c82d82f3fd8fd2f224b7b7242d82e2424d84b7d824fd2,0xf69fd2f824fd2f94e0fd2fa2b7d82d8b7d842fd2fbfd2fc24fd2fd1121464fd2fe24761445541cdcd19fd2d9fd13c9c0c01fd2dd4fd2e34414084ca0478f2d1f,0x6af461f2dfd2c9c011c04400bb00bb24fd2fffd300442f1f266244fd0fe4e0fd2f94e0004fd30143303360330060a06500520703423400fd30200fd251006003,0x30e18084640e040e34202920fd13d0260b70e02750400f3e5240880040e124022602005505560e260606500fd2e4005400fd25200600550e04600400432446fd,0x303364427048ca840700bb40b704bb72942246b7642fd13d443343341331a99ab341441fd1351fd253f83199433b34494e0fd2fa4e0040940e06060e26068820,0xb800fd2e720fd2ee00b820700fc220700fd30400fd25400608608080d100fd2f38080ca007844fd2fb6fd301009fd3050fd3060040fd3070e5202f1f0fd30840,0x202620fd3090260b72e0992f2369296fd2d52ba0ba2ba0ba2b42f1f2f202b48e02fd30a0fd30b2f200fd30c08080d1bafd25580ba8ba28d12f1f8e09298808d1,0xfd30d8bb00bb29fd2f792f1f2fd2fc66ba2fd30efd30f009fd31020bb220bb20e12e1f1fc8fd3082fd311026ba12446fd312164427048ca84074e1bb00bb002,0x662e01145541b5b51b4f1ff0cb488214fd2df4fd2e824fd2ef414db1fd256c81dbf1f8118bf84dbbf4fd2f484e3bfb5bfb52f1f0fd308202b52b524fd313fd31,0x4442fd315bf8db8bffd3164e1bfb5b5bff1ffd308ba2b5b522b5b52f2f4424fd2d0fd2d62c8b5b52b5bfc82b42f1f2f0c2b48e0bf8bf8bfdbc8fd2578b5c88c8,0x28db2f1f8e0b52b588bfb5b5bf24922fd2fdb5b5c822b5bf22b5b52e27848b9d18b9d18778778678867886868688688b94b14bd44b844b8b8646b84e06644664,0xb9b1b9bdb976b567b9b5b966b14664e1bd66f6f446d164b84b86f256b56b56f0c646d1baba6b48e06e12718281454145414171b51b5142b4142f0c1b4144181b,0x5141445521fd11f2b9fd11f12e2711421246411541254554114515511c41211411b11e1211216fd317214141e04214a6926f0ca14088045541001e0bd410014d,0x54aa44b5b5f3d2f6f422aa2e0f48f48244244bd141f6f40b8d10b869096b80b80ba0ba0d30b46d10b86b40b869096fd3170bdbd08080d180d180808080808808,0x8bb00bbbd44b84e0664b8fd318004b8bb0bb0bb0bb0e2bd66f6f4e060064e20b3740477b37b37b37b3744b3c0c0044808b3b80b370b3b37fd258b3b37b34c0c0,0x400bb00bbb4fd319b3b4b366fd31a408400f17b3fd31bb300fd31cb344c08b37c08b37c047c07f2dc07f2dc07c07c07c04c04c0b3c0b377b37b1b5b3b577b3b4,0xfd31dfd31eb3f34f17b4b3fd31f4b54b5fd320fd32144b3b8c084474b8b1fd1424f17f174b84f174fd3224e0b844b84b847b17b1744b14b174f1744fd3234b8f,0xd324f174b84e1b3e37b3deb30b47077b4e17b3deb38e0b3e07fbeb3b30e08087b3b388b3b34b34bb0bb0e0f100fd3250b3fd32666b3b48e00b34b8b3f728b38d,0xb7dbfd1abfd25a8dedb8dbb478778b3788b34887fd2f08de8dbb388b3887b3deb3b4b3f0bb4b3fd327b34b3f34b34fd328b3deb3e2b4de7b477b3b5b37deb5de,0xe1b3de7b37e0b4deb4f10b4f10f10fd329fd32ab4f10b3dbfd32bf25b3b5deb5b3f0cb4b48e0b3cab3db4c8b3defd32cb36e046b36b36b32b36266b502760672,0x2b366c4fd25b660648086d5067066226b3664bb0bb0e0b466b36b300608600b3242c4fd136d5fd25c2c4d52d52e24282728272272626274c4424fd32d22fd31f,0x646fd32e24266246642c472276b5672b526d562d546642b42f252b42f0c2e26fd32f24fd330277246d5286b526d52fa260cb7b3a90a9b3cbf3444b8aab8f14b1,0xb1f14af0bf0bafd2ecaafd32dbdbd0880b4b4bb00bb44fd14366f0b4004b8b8f49f64fd25df49f49fd2f1f494bdbd4b444b4fd331b8f0bb855027434034b32fd,0x31f44343fd31b4fd322f6c33f6c2fd328fd2c62d82fd2ed3d8342e00478084ca44f3fd5fd25ed5d5d84fd2f2d84522566bb00bbb44fd143b44e00044fd331466,0x4e1b14fd332fd3334e0027b3a90a9b32f0c44f24aafd323f3db5b5f3d2f10f1022aa2e00880fd14344fd334bb00bb66b4b44004f59f48f48d5fd25fd5e14224f,0xd332d5b46b46f10f100e040b80e3f10fd32900b4b206068e000b48e000700b20600f9f0e0600b8880e078080ca44b800b8b80fd3350040b80e5b400b80b84060,0x660060e0b8b80f42b8909fd31cfd3240d30ba0ba0d30b4f10fd325f10fd32a0d1b4f10b40fd2ee69096fd32f0b48e00d10cab2b20f86808d10d1f65fd26180d,0x18d108080fd2f3808d10fd33688088d1bb00bbb4b8b8f0bb4b8fd33366b8fd337fd33800b8fd339bb0bb0bb0bb0e2b466f10b8e06006b3bdbdbf44bfb844bf4b,0x3b8bff03bfb5bfb5bff03bfb4b3dbbff10b4b4bffd2ef4b5bfb5b3fd330bf8e1bf4e1bfb14bfb8b8d14e1bfb88bf8b8bfdbf93fd2628bfdb8dbbf8bf8bffd2f4,0x8bf8dbbf4b1bfb44b8b44e1bfb1bfb4bf4bfb1b44b4f1002701401b582811055410012fd32c022014102fa2220184810404040e240b4060e0601fd2630106122,0x146040400600773b538343b73743837b5b7373b4b9dd37b9b4373b53b53fd144340b137040733b9b1077c9337070b90b9033b90e133b1337b13b13e2b1303bb3,0xb1bb73e0b137303b1073f0533ddb10dd0b1e0303733b1bcc933b1bcbcb27bcbc73837bc8733f1e7b17b13e1bcb139b133b7343b53b43e1b13b13bc73bc73373b,0x5343b53e1bc3bc3bc77bc339bcb1b2b1fd33abcb1e03f1e3b53b53b1bc43b1bcb134b13b130808b9b9bbb9bbb9bbb9bbb90044b43b1b1b93b4b1b966b1bb4b83,0xddbb0d334b81b9730b11073b9b1400433b13b93b1b9fd33b3b93b9b1b1b944bb3b9babbb9d3313b9b71b973bc1bcb11b111b13b93ba3b93bcbcbbd3383ddbb8,0xbb33b9bbd333babbbbb9bbbcbb33b9bbb9bbb93baba399bbb433b2fd33abbb233b4b23ba39393babbd33ddbbd33dd39ba3ba39bc3393e3b2fd33c3b93b2bb3ba,0xbbb23e09393bb3babbd33bc339b1e0ba3b931b11bf141b1141b1141411b111b1e0ba1e2f03bf8bfb118bf4bfb11f03b5b5b11bcb2bfbcbf11c8b5e01441b4bcb,0x11b2bcb41c81b51b51b1b54b5e014bc49bc41141bcb11b2bc114141bc11904407440b4c68070b50b5070b4b3b207c68074b50b5b3fd11a040b807040c6404c60,0x700700c6b207c60c60c600b8070bb00bb9494e3004bb0bb0bb0bb0e2944940b204b240042332f1efd26533f1e2e243322fd2f6334252453e12b4323b43443445,0x3532393e4433b15343a942343295494fd33d2454334b53b534543534534543b233c6fcffd26633f6bc6b233c6fd2f733c6fd33ec6fd33fc63e2b2b23fd33d3e0,0xb2b2fd3403b23b23e5fd3413fd0c13e2b2fd3423b23b2fd3433fd344307080807b2f3eb2f06070b50b5074e00f0c6b50b56f2509906060fd26700fa000606060,0x60e1b9004944cb4e066440904990b90b9060e2966940b204b26006922a2a94b7ab52b49a9aa442a9b5ab52944a9a42e1f01fd2682f53f012e3fd2f8229242fd3,0x3122a2a2b424224b42992a2a29922a9a2f014f53f0142292292992492a92fd345a2cbf0c1a42a9144fd2ec4bd44aa4f144b14a49a44aa0220221001552112100,0x1fd269f01255242fd34542944aa43322824b7233f0f2e3fd11a54252342342e5424202bb2e40242242e04e02e2422473b5383434343b53b5373b429342b43438,0x3b53434543454043324073372e34332452053e123a3e2535323bb3e2530323325092545353]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2:List (List Nat):=[[y0,y2,y4,y1,y0t,y3,y5],[y0,y2,y4,y1,y3,y5,y4h],[y30,y0,y2,y4,y1,y3,y5],[y0,yb,yh,y4,y1,y3,y5],[y0d,y0,yb,y4,y1,y3,y5],[yw,y0,yb,y2,y4,y1,y5],[y0,yb,y2,y4,y1,y3,y5,y7],[y0,yb,y2,y4,y1,y3,y7],[yj,y0,yb,y2,y4,y1,y3],[yJ,y0,yb,y2,y4,y1,y5],[y10,y0,y2,y4,y1,y3,y5],[y0,y2,y4,y1,y9,y3,y5],[y0,y2,y4,y9,y3,y5],[y31,y0,y2,y4,y1,y3,y5],[yF,y0,yh,y2,y4,y1,y3,y5],[yw,y0,yh,y2,y4,y1,y3,y5],[y0,yh,y2,y4,y1,y3,y7],[y6W,y0,y2,y4,y1,y3,y5],[yN,yF,y0,y2,y4,y1,y3,y5],[yN,yw,y0,y2,y4,y1,y3,y5],[yN,y0,y2,y4,y1,y3,y7],[y1c,y0,y2,y4,y1,y3,y5],[y1c,y2,y4,y1,y3,y5],[y39,y0,y2,y4,y1,y3,y5],[y0,y4m,y2,y4,y1,y3,y5],[y4n,y0,y2,y4,y1,y3,y5],[y0,y2,y4,y1,y6X,y3,y5],[y0,y2,y32,y4,y1,y3,y7],[y6Y,y0,y2,y4,y1,y3,y5],[y0,y0c,y2,y4,y1,y3,y5],[y0,y2,y4,y1,y3,y5,y4i],[yV,y0,y2,y4,y1,y3,y5,y7],[yV,y0,y2,y4,y1,y3,y5],[yl,y0,y2,y4,y1,y3,y5,y7],[y0,y8,y2,y4,y1,y3,y5,y7],[y0,y8,y2,y4,y1,y3,y5],[y0,y8,y4,y1,y3,y5,y7],[y0,y8,y4,y1,y3,y5],[y16,y0,y2,y4,y1,y3,y5,y7],[yE,y0,y4,y1,y3,y5,y7],[yE,y0,y4,y1,y3,y5],[y0,y2,y0i,y4,y1,y3,y5,y7],[yj,y0,y2,y4,y3,y7],[y0,y2,y4,y1,y0M,y3,y7],[yJ,y0,y2,y4,y1,y3,y5,y7],[yJ,y0,y2,y4,y1,y3,y7],[y0,y2,y4,y1,yK,y3,y5,y7],[y0,y2,y4,y1,yK,y3,y5],[yR,y0,y2,y4,y1,y3,y5,y7],[yV,y0,y2,y4,y1,y3,y7],[yl,y0,y2,y4,y1,y3,y7],[y0,y8,y2,y4,y1,y3,y7],[y0,y8,y4,y1,y3,y7],[y16,y0,y2,y4,y1,y3,y7],[yE,y0,y4,y1,y3,y7],[y0,y2,y0i,y4,y1,y3,y7],[y0,y2,y4,y1,yK,y3,y7],[yR,y0,y2,y4,y1,y3,y7],[y0G,y0,y2,y4,y1,y3,y5],[y0,y2,y4,y2j,y1,y3,y5],[yJ,yj,y0,y2,y4,y1,y3],[yj,y0G,y0,y2,y4,y1,y3],[yj,y0,y2,y6Z,y4,y1,y3],[yj,y0,y2,y4,y2j,y1,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2:LN true stop_T 8 stop_d_8_2:=lSF (nl:=662) (nx:=stop_x_7) (dH stop_P 6246 87 [0x4332f1efd26b33f1e2e37383428233252453e1243a4334343b53b43e153532393373b5343b53e153432942433245494fd3462454343b53b53454345434535303,0x360fd26c33fd12a0060a03365005073834083e1a3a3e254435434344b7343b5344a393e25303373b5343b5a33a509054ab4343b4a9543543343b5343b5544275,0x82854544275b52b5542b4542f0c5b454454405520fd26d20fd12b2e3552520545052545e345e0420b9225525005255250fd3472545e1455414411fd26ecdcdf4,0x619fd0e5fd2ca94fd2f9114414411544b7541b515414cf5454544154454141e244fd348fd34914e0114b51b5141441cd1911411b11e141414fd34a14fd34b414,0x1141413443443443343343a934a334b5b73b53414e03341fd26f33f831a99a4fd2fa334414413e1a93a343441345431313e0433b11313a343a9149a141341432,0xfd13b2e092294b2242b42a9424a92a92b7a2442a92fd13ba2e192a2befd2702b7be2e242fd3322a992a2a2b424224b42a2a9a9a2a9a924fd34aa4a929924b7be,0x42992490808fd271bafd2fb442fd3332fd34c2fd2c6266b9004b434493b44e024b830920fd3473492fd34dfd34e30420f0c344344934664e0fd34b343494fd34,0xffd3503434e0b143ba3ba3ba34925245455234924fd351323442fd352fd13b32e0f233839289332bafd27233ba2e3fd2fc3392fd3532fd35423993ba393ba392,0xb4339fd3462933b4b23992fd355392f20393e12339fd33da93e09939399fd35639392393e0933baba3ba32393294e02392fd35735254545454545455455b554e,0x95545542f2f5854284552c8fd2732b5c82e3fd2fd55425b5b52c85b52b5542b454295b454e05b55254a9554b55b5542b59225452b12545292fd2ed52545544b,0x25454554454542542b752542fd13b554425524552befbf2b7be2e25245544252525255454554e05452544fd3455545e042b7be2544554fd35125404407c0804b,0x3b8070b50b5070b4b3fd35807b3b4074b50b5b3fd3590408070407c00c0b8077fd276007070c00c007c00c0f2d040e04bb00bbb84b84e3004bb0bb0bb0bb0e2f,0xb44fd35a40fd35b04b84004b2c04c0fd1b2fd277c0cdfd2a9c09b2c0c0b2fd2cbc0c0fd35c7c08fd35d7c08fd2ffc04c04c0b8c0b14cd49b2cf449b244cfb8b,0x2b2f06f0644b2b24b4cf4fd3484e0b24494499b2cdcdb2fd35e9cdfd35f7cdb5fd3607cdb5cd44cd4cdb14e19b24e19fd36144b2b2b8fd3429b24b24b8fd362f,0x254b54b5fd363f0c44b2b2baba9b4494e2b8c04c0fd1b3fd278c0cdfd2aac0fd364c0fd365c0fd300c04c04c0b8c0b14cd4b8fd3664b84b84fd3494e0b844b24,0x4b2fd367cdfd368cdcd44cd4cdb14fd36944fd36a4b8fd342b24b24e127182814541b55414171b51b5142b4142f0c1b4144141b5141445521fd2792cdf4612e2,0x11212411541254554114515511cd121e5211214fd36b214141e041c01dd11411dd117114115411b1fd36c1e0cd1e6b9bb11b11b91e3b2fd35e11bcb21e4b1cfb,0x11191e3911b21fd13cc0c09214a4924f0ca14e054594fd36d19cd1e094144142fd35a2fd27af464e0b5b5f3d249fd36144292aa2aa94e0fd34a44a44a9141944,0xb8b88b8fd35b48b244b2f94fd27bb1b1fc1fd0e89b2b29fd30144fd0e8fd36efd0e8fd36ffd0e84b8b24b8b1ba4bab1d34b4b2b8b2fd3424b29b2b4b24b84949,0x4fd36b9e0b14b149cf44944cf4fd34b4e0b2b2f0644b244b2b29b1b29fd0ed44b1fd370b1fd0adb194494e0fd3714fd372404407640468070b50b5070b46b207,0x6b4076b50b56fd11a040b8070806404607007006b2076060600b8070bb00bb949446644004bb0bb0bb0bb0e2966940b204b260060175b940b9f3e514bbb9b9bb,0x1e0b5b51bcb1b9bcb911b1990660b955b19900b955dd5005b9e0b119919009b9b1b9b102f0c5a40a9524f24224e0f3db5b5424922aa2aa06604554b900955945,0x5fd27dfd12b4e0aa49545940f4208080b84b8b20d30ba0ba0b80b444b2b80b244b4b20fd34769096b80b40490b204b2b206060fd27e00fd2ac0060606060e1,0xb900494494e0664b2fd37304044b290b90b9060e296694e06006044074404b38077c90b507b5b7070b4b3b2079b4074b50b5b3fd11a04080704074404b3b2077,0xfd28107077fd2ae0709b3b20799074404b3fd135040b80704bb00bb9494e3004bb0bb0bb0bb0e2944940b204b24004744b27fd37477fd37579b279744fd3764b,0x87474b149494e69b179744b14b17494494b2b294b24e107707b9404b9dd07b40807b5b7070b4b9b70b5b9807b9b50b5b9fd145040fd14607040b90b9077c9007,0x70b9dd07b90b90b90e1bb700ddbbbdf05f05bdddc4c4f05dd00f05bb70bb0bdbb70bb0dd0e1bdc4c4ddbd0dd0ddddfd14500c477dd877dd8799b27c977f5479,0xb279799f547fd1477b17e09b49b5b1b5779b4b2b7b1b59b4f54f549b59b5f54f54b14ddfd120ddf3eb14779b19799b29b29e2b1fd36c9b19b29b179799b17b17,0xb19e2b2b29b1b2b19f549044074404b3b80770807b5b7070b4b3fd37707b3b4074b50b5b3d50b50807040740b3b8077c9007070b30b30740b3d5040e04bb00bb,0xb84b84e3004bb0bb0bb0bb0e0b8070d544d540fd37804b84004040b80c900ba00fd1480bc07080708040ba0e1bc00bcbc44b8bc4bcb8040b8bc4e3004bc70bc7,0x70b5070b5bc0bc0e0ba00babc44bc4bcbabc40ba04b84b8bcba0b5bcb50ba040bae00b40bab54004040b90b8080fd378080d300ba00b90bc040b90e1bbb809,0xb8bb9bb00bbbc44b8bc4e2b8fd379004b80b8babbb40babbb80b4bbba09bb90ba0b8ddbb0bb0bb0bb0e0b500b5bc4bcba4e0ba00429709240429092b50b5272,0xb4292b5282b4282b529042fd37a09240202072072e09292292e090202bb00bb2aa229aa92900a20bb220bb20e12e209299202aa99897a89f73aa99f54fd283fd,0xa1f54f54fd0a1a99a9aa94fd0a1fd3344a99a99b5ab597ab4a9ab5ab4ab4ab5ab5a9a49fd37ba9449f54a9a9aa9a9aa9ae094fd36da4a9a99a9aa94f54f544a,0xe299a494a4a0a060fd28400fd1490060a0a060e27080908900ae39aa9a400aa90409a4a09090a0e370b5090b5ae209049ab40b50b4a969009aa90b50b4ab50ba,0x90e06060e2608060600b800b200b48e30060080d100fd336880d10078d9d9fd36e00f35fd37c0fd37d00d90fd37e0e5bd00f6f0fd37fd90600660060e0770764,0x46fd380070b50b5070b46b80488076b50b56fd3810407b2b20b48e0080807807808d10780808088d10788bb00bbbdd9f35bdfd34c66d9d900d9bb0bb0bb0bb0,0xe2bd66f6fbd0d10d9f6f60060e14b200fd382fd3830e2f10fd329060600bd8e00600fd2860e060808007880d1c5c5fd36f00f0bfd3840fd38500c50fd3860e5b,0x400f100fd387c50600660060e08080606fd287fd2afb8c1fd337c1fd37cc1fd384c100b900b9b4b8b2b844b44fd34d66fd388b24b2b20b290b49494e0b900b9c,0xf4b2b8b24cfb8fd34f66b2b2b8f0690b2b20fd3739b2b240b2b20f3e4b2b2b8c3f47c3fd389b1f47b1949b24b844b89fd38a9fd38b4fd38c499fd38d7c18fd38,0xe7c18b2f87c1c14b2c1c1fd1b8fd288c1b1fd2b0c19c1b2c1fd305c14c14c1b8c1b2f3eb2fd38f7b1b5b1b5fd39079b4b2b8b2b84e1b4fd391fd34e4b54b5fd3,0x92fd39344b2e19b4494b1fd33b4c3b1c34b29cf44b29b244cfb84fd3504c34c34b24b849b24b849b2b29b1b29c344b14b1b1494494b2b294b24e106060fd2890,0xfd2b10060606060fd3180c10fd3380c10fd37d0c10fd3850c1b900b9cff06fd394b8cfb8fd39566fd396b8f060f060cfb2e3b90b90b90600fd3790c30f470c3,0xfd3970c30f470c3cf66f06cfcfb80cfb8f06b8fd398b8e06fd3990c30fd39a6c36fd39b0c30fd39c6c30cfcffd39dc1fd39ec1fd1b9fd28ac1c3fd2b2c1cfc1,0xf06c1fd306c1c3c1b8c1fd335c1fd39fc3c3fd3a0cff06fd366b8cfb8fd3a1c3c3fd3a2b8f06f06cfb2b2cfc3f06cfc3e1b8c3f47c3cfc3cff06cff06f06cfb8,0xf06b8c3fd3a3c308800b2f060e24406060090040e744b2009b20f3e040b20e5900b20b840600660060e06b260b240b20b9b244944946b264b2490b2094b2e0f0,0x6f060fd28b00fd2b30060606060b80f150fd3390f150fd37e0f150fd3860f1590b90b90600b80f210fd10d0b80fd3a40b10fd10d0b19669494094b24b84e06b8,0x90fd3a5696fd3a6040fd3a7640994f15b24b2b24b1b24b1b2494944b244b244b244b2faefd28cb1b1fd2b4f159f15b29fd30744f154f15b849b1b29f2144b14,0xb1b1494494b2b294b24e108080e7b9004b1b1fd37000ddfd3890fd39700b10fd3a400b4040b9060e0ba00ba00b400ba00b50b9060e0ba00d30e0ba1070bc10fd,0x1481fd3a811ba00baba10100488b844b24b244b14b14e1b2c8bab8848f67fc08b1fd2b58fd308848fd37f8fd3878b14b14e2b8fd3984b84b8fd10f44b1fd3a8b,0x1fd10eb1fd3a94fd3aa4b8242bafd28e2b1ba2e3b8282fd3ab282e16262b14b142449242b8696b8292662b8fd399664b82b1ba22ba6ba6ba2ba2662ba66b12b4,0x2ba2b42b82e14e02b8ba69926b526b5088004040e214401b440600920b410b520ba1040e020202025546400440fd3a3505040e110102124141120b806020fa21,0x21042e0fd2ee28282fd3ac2fd34749294fd3ad2ba0ba2ba0ba2b424fa4fd3ae2ba24b42b8ba2b40b592ba04bab702020fd28f20ba2e60202b90042449242fd35,0x166ba2fd38afd39a004fd3a520b9220620e12e14e02fd3af0b526b5ba660808006262626244fd34d664fd371669fd38b6fd39b6646fd3a6b9060e0ba66baba66,0xbab46646f20262fd14b6fd3a9460026ba60ba20b466966b5260ba20fd3af660ba20f0c622fc9242bafd2902baba2e372827282fd30922ba26262ba4ba424922f,0xd34e646fd3b024266246642baba2276b5672b526ba62ba46642b42ba2b52422ba22f0c26ba24fd14b2f0cba246bae02b469b5269ba2fa2690880e04b200fd3b1,0xfd3b20e0ba0e0fc70440600900b50e0202020244fd3526fd372009fd38c0fd39c0040fd3a70e5202fa40fd3aa40202620f0c060ba220fd3b3d10f8869096fd3b,0x40d30ba0ba0d30b46d10b8880fd30a69096fd3b58e008080d180d1808d10f6f80808e0d10fd3b388bb00bbbdf35fd33ef35bdf6ffd35366f35fd3b6fd3b700f3,0x5fd3b8bb0bb0bb0bb0e2bd66f6fe0fd37f60060fd3b3d10f74f0bfd3b99b209fd3bafd3bbfd3bcfd3bd0d30ba0ba0d3f10fd3bef10fd32a0f2069096fd3bf8e0,0xf75808d10d1fd1bdfd29380d18d108080fd30d808d10fd3b38e1d1bb00bbb4f0bfd33ff0bb4f10fd35466f0bfd3c0fd3c100f0bfd3c2bb0bb0bb0bb0e2b466f,0x10e0fd3876006fd3c3f88c18fd3c4fd3c5c18b2f76c1c19b2c1c1fd1befd294c1c3fd2b6c19c1b2c1fd30ec19c1fd3b6c1fd3c0c1b2fd3c6b2fd3c7d3c3bac3b,0xafd3c8d39b4b2fd3c9b2fd342b2b29b2b4b2fd3cafd3559e1fd3cbfd3cc9e0b2fd33c9c3e09b29cf9b2b2fd3409b29b2cff069fd3569c39c39b299b2b2fd3c69,0x9b2b29c3b29c399c3fd3cdc3f47c39e1b2b2b8fd3ce9fd3cf9fd3d0c1fd3d1c1fd1bffd295c1c3fd2b7c1cfc1f06c1fd30fc1c3c1fd3b7c1fd3c1c1fd3d2c3c3,0xfd3d3cff06fd3d4f06cff06fd3d5c3c3fd3d6b2e0cfc3f06cfc3e1fd3d7c3f47c3cfc3cff06e0fd398fd3d8c3fd3d9c30f7408080fd3dab2fd3c6b2f060d30ba,0xba0d3b2b8b2b80f2069096fd3db09906060f4500fd2b80060606060e1b9009e0b2cbe09669b2fd3c609e0b290b90b9060e29669b2b2b860069f15b29b2b29b2,0xb29b2b29b299b29e0b299b2e0f06fd1c0fd297f15f21fd2b9f159f15b29fd31099f15fd3b8f15fd3c2f159b2b29f2199f21fd3dcf21fd10df219e1b2b2b8fd3d,0xd9fd3de90b90b90d3080fd3df080d300ba00b90bc0b90b90e1bbd3090fd3e0bb9bb00bbbcddfd341ddbcfd148bae1fd3cdfd3d700ddfd3dc0d3babbb40babbb8,0xb4bbba09bb90ba0bababb0babbd30bb0babbba00baba0d30babcbabcbafd148f03fd3a8ba00baf77292bafd2982baba2e3fd30a282fd3e1282fd31122ba2626,0x2ba9ba929fd34392fd14b2fd355696fd3e2292662fd3cefd3d8669fd3dd2baba22ba6ba6ba2ba26ba62baba66ba2b42ba2b42b822ba22f20fd14bfd14bfd3a92,0xf20ba69969ba2f20692f2028282fd3e32f209f209b229f20f20fd3e4fd3e52ba0bae02ba0f20bafc72f20fa4fd3ae2f20ba09902020fd29920ba2e60202b9009,0x29fd34492fa42fd35766ba2fd3cffd3d9009fd3de20b9220620e12e1fa4f0cfd3aa2f200969ba044074404b3b8070b50b5070b4b3db0788074b50b5b3fd3e60b,0x48e007074b207808b8077fd29b8078708db07807808db04880884bb00bbb44b8b44e2004bb0bb0bb0bb0e2b44b4f10b40f1004b8400445521fd29c2b5c812718,0x14282e2112124115b515414145425455411451551171b5141b51b5121e52b4142ba1b51441b41b5b514144c821412f0c14fa4214141b511b541442fd2ef18281,0x4541454141c81b51b5142b4142f0c1b4144121415151e144ba11b51b5145521fd29d2b5c812e211215b5125455411451b5121e121128e0bf48e0484e1bfb14bf,0xb8b8f104e1bf44bfb844bf4b3b8bff03bfb5bfb5bff03bfb4b3dbbff1088bffd3154b5bfb5b3fd3e7bfb88bf8b8bfdbf95fd29f8bfdb8dbbf8dbbff108bffd31,0x68bf8dbbf4b1bfb44b8b44e1bfb1bfb4bf4bfb1b44b4f101b11bf14141b5b5141b514b5b1b1d31e1bf4bfb11f03bf8bfb1181f03b5b5b11bcfd14cbfbcbf11c8,0x1b144b1b1141b1b5b5b11bc4b1bc41141441b4bcb11f03bcb51c81b51b51b11bcb11f03bc1c81e0b1bc11c8121415151e2b5b544fa4141b514b545521fd2a02b,0x5c812fd3151814282e211215b515414145425455411451c81b5141b51b5121e12b4142f0c1b514421412f0c]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3:List (List Nat):=[[y2f,y0,y2,y4,y1,y3,y5],[y0,y2,y4,y1,y3,y4j,y5],[y4p,y0,y2,y4,y1,y3,y5],[y0,y1b,y2,y4,y1,y3,y5],[y0,y2,y4,y1,y1l,y3,y5]]
set_option maxHeartbeats 0 in
theorem stop_l_8_3:LN true stop_T 8 stop_d_8_3:=lSF (nl:=662) (nx:=stop_x_7) (dH stop_P 532 37 [0x2440724042b8072b50b5272b42fd3e8272b427282b52d50b528072407202b8077fd2a2207272e272e0d5042024bb00bb24b822662400420bb220bb20e12e20fd,0x3ab24b82026b8242bafd2a32b1ba2e772827286262b14b1424492426622b8646b82446642b1ba22662276b5672b546642ba2e0ba244246ba24b84b82ba2b52ba,0x2b5269269246bae02b469b524714541454141b51b5171b42fd3e9142b414181b51414141b51805521720712e24112412404115012545541145155110121e5211,0x210fd3ac2141e2448471845541fd2a5cdcdf4619fd0ecfd2cc941141441544141b51b5171b44fd3ea144b4141b51b51414141b51415414fd1115454541154154,0x5411cd191e5411414fd3ad4141e145521fd2a62b5c812e271814282112124115b5125455414145454114515511b512171b5141b51e52ba424112414fa44fd3ae,0x2414141b51b5141b41b5b514144c811b511b5]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8:List (List Nat):=((stop_d_8_0 ++ stop_d_8_1) ++ (stop_d_8_2 ++ stop_d_8_3))
theorem stop_l_8:LN true stop_T 8 stop_d_8:=(LNa (LNa stop_l_8_0 stop_l_8_1) (LNa stop_l_8_2 stop_l_8_3))
def stop_x_8:=t16 stop_d_8
set_option maxHeartbeats 0 in
theorem stop_n_8:197=stop_d_8.length:=by decide +kernel
def stop_d_9:List (List Nat):=[[yy,y0,y2,y4,y1,y3,y5],[y0f,y0,y2,y4,y1,y3,y5],[y6,y0,y2,y4,y1,y3,y5],[y6,y0,y2,y1,y3,y5],[yr,y0,y2,y1,y3,y5],[yg,y0,y2,y4,y1,y3,y5],[yc,y0,y2,y4,y1,y3,y5],[y2k,y0,y2,y4,y1,y3,y5],[ye,y0,y2,y4,y1,y3,y5],[y0,yv,y2,y4,y1,y3,y5],[y0,y2,y4,y1,yf,y3,y5],[ym,y0,y2,y4,y1,y3,y5],[y0,yb,y2,y4,y1,y3,y5],[y0,yh,y2,y4,y1,y3,y5],[y0,y2,y4,y1,y3,y5,y0O],[yN,y0,y2,y4,y1,y3,y5],[y0d,y0,y2,y4,y1,y3,y5],[yF,y0,y2,y4,y1,y3,y5],[y0,y2,y32,y4,y1,y3,y5],[yw,y0,y2,y4,y1,y3,y5],[y0,y2,y4,y1,y3,y5,y7],[y0,y2,y4,y1,y3,y7],[yj,y0,y2,y4,y1,y3,y5],[yj,y0,y2,y4,y1,y3],[y0,y2,y4,y1,y0M,y3,y5],[yJ,y0,y2,y4,y1,y3,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9:LN true stop_T 9 stop_d_9:=lSF (nl:=197) (nx:=stop_x_8) (dH stop_P 2593 76 [0x7b2b2cae07c97b77b77c97b2f26f4a7f4bb2b27f1cf0fb77b7f2ef1b7b8f36f287f40b8b8b2cab27b2caca7f0077f0077caf007f27b27f0f7ca7caf007f23b87,0xf0ff0f7b2e1f2ff0ff0fb2b8b2b8b27f0f7f0f7f0f7f0f7f0f7f0fb2f0ff0ff37b2fc8f84b2b8fa5b8f0ff70f0f7b2f004b2b24b27b74b77c94b29b24b29b24b,0x24b74b74fd14e4b24b84b24b87b24b2b2cab27f0077f0079b279744ca4b87474b149494e69b179744b14b17494494b2b294b24e17b7b77c9c9b27b2c9f567cab,0xe7b2c9f417c9c9b27beb7beb7be7b7bec9befa67b8c9fd14f7c9c9b87ca7ca7beb77beb7be7ca7caf007f57ca7beb77bebe7caf007f29ca7c9b7beb7be7c9d7f,0x58fa7d7beb7b7bef71f38f24f427c9b7be7c9b7be7beb7be7beb7be7c9b7be7c9b7bebeb7b7bed7f85f72d7f59f86beb7beb7bee0c9f73c9fa8c9f87c9d7c9be,0xfc9bef88fcac9f74c9f5af00caf00cad7caf00f00f75caf00f76bebecaf00f00caf00f00f77cad7fa9faad7f78bebefd12df39f3af4cf5bd7bebef5cd7f8af5d,0xd7f5ef4df79bef5fbee0f00b7beb7beb7beb7beb7e2beb7bef00caf00cafa3caf00cabeb7b7bef00caf00cafa3f60fcbfa3beb7b7bef4ef8bf61f2abeb7b7bef,0xa3fabf4ffa3f62f8cbeb7beb77b2b27f4bbdb27b2bdfac7c97b77b77c9bdcaca7f25bdb77b7bdfad7b8bdf8d7f2bbdb87f27bd7bdf007f00f57f7577f007f007,0xb2bdcabdcab27fccbd7bdf007bd7bd7b2f047bdb2b2bdf8eb2f04b2f7ab2f8fb27f047bd7f047f047f047f04bdf04bdf07bdf07f07bdf07f07f7bf04f63f047b,0x7b77f1cf7cb27b2f7df907be7b77b77be7b2f91f7f7f25f1fb2becabe7b8f43f447f92fcdb87ca7ca7f00bef7677be7be7caf007fcccab7beb77b7beca7caf00,0x7fd1abca7b7b77f1ff64f65f1fbef93b7b7bebefd1affcffd1b1fd1b27b77b77b77b77b77b7beb7b7bef1ffd1b3f94f1ffd1b5fd1b6beb7beb77b8f004b84b24,0xb24b84b87b74b77c94b2b8fd1b74b8b8b24b84b74b74fd1b84b8b8744b87f0077f0077ca7ca744cab8cab87b84b874b14b84b84e67b17b1744b14b174f6f44fd,0x1b94b8faeb84b84e17b8b87f40b8b27b2f67fd1bc7c97b77b77c97b2fd1bdfd1be7f2bf10b27f92d5b77b7fd1bffd1c0cae07f23b87caf007f00f29f7777f007,0xf007ca7ca7fd1abd57caf007b8cacab8cab87b8d57f10b8fd1c1b8f69b8d5b8e27d57d57d57d57d57b8f10d5d5f95b8f80fd1c5f10b8fb1b8d5fb2b87c97ca7f,0x507ca7b17fd1517c977be77fd1517b27b77be7fd1517b1b7e07b2b27b2b1fd1c97c9b1b27beb7b77b7b1be7b8b1fd14f7c9b1b8b7b2b7e07b2b2b1b2b1beb7b7,0xb1e27b7be7c9b77b7be7beb77b7be7c9b7b2b7b7beb1fd1cafd1cbb2b1fd1ccb1b7beb7b244b2f58fa9b1b1f60ca9b2b29b2fd1cd4b24b2b2caf6444ca4b8b84,0xb14b149b2b29b24b24b2b24fd1ce4e0b24e19b1b29b1c94b74b2b1b7f1e44b14b1b149b2b294494b2b2b8fd1cf9b24b24fd14e4b74b74b24b84b24b84b24e1b2,0xf4b9b2b2ca9b29b2e0c99b7b2b79b29b2b29f259b79b79b2b2b89b2b2fb39b2b299b2fa7faaf01f01fcbf499b2b29f6599f49b8f49fd1c1b8b29b299b29b29b2,0xb29fd1d19e0b2b29b299b2b29f0199f01b8f01fd126b89e2b2b29b2b2b89fd1d29fd1d3f1c4ca4fd1d4f3fcaf2f44f3fbef78b7b7bebe9f3ff8e9bef9344bebe,0x4f3ff6944b7b7bebe4b7e04be9b24fb49f254b24b2b24b84fd1d64f964b8be4b7494fd1ce9fd1d144b2b74b74b24f974e0f989b7be9b74be4b7be4b7be494be4,0x9fd1da4f99f9a94f9b44be4fb544b8b8cab8fd1df4b8b844b8f71f39b1b1f4ef2db2f2df7ab2fd1af44f2d4b8b844b8b84b8b1b74b7b1c94b2b8b8fd1e0fd1e1,0x4b8b2b8b2f074b84b74b74fd1e24b2b2b14b14b2f064b24b84f974e0b84b2b84b84b2b2b1fd1e3b1f4644b14b1b14b244fb64b8fd1e5b24b84e1b244b2f38f3a,0xb1b1f8bfd11b9b2b29fcf44fd11b4b8b84b2fd1e64b24b2b2cab14b149494e3b2b84b24b24b2b29b1b29fd12a44b14b1b14b1c94b74b2b1b794494b2b294b29b,0x24b24b29b24e2fd14e4b74b24b74b8b2b8f404b8b8ca4b84b8b8b1c94b7b1b74b8b2b24b8b8fb34b24f964b74b74b84b2b2b844b8f24f4cb1b1f61fd134b2fd1,0x34f8fb2fd1b144fd1344b8b84b14b14b24b24e3b84b24b2b8b2b1fd1e7b1fd12b44b14b1b14b244fd1e84b8fd1e9b24b84e2b2e0caf004b2e0fd1eafd1eb4b2b,0x24b2b1b2b7be4b7b1b2c9fd1524b29b24b29b24b24b2b7be4b74b2fd14efd14e4b2b8b244b2f42f5bb1b1f2afd1359b2b29fd1b244fd1354b8b84b14b149b249,0x4b24f984e0b24b24b24b2b89b1b29f8344b14b1b1494494b2b294b24e17c97ca7ca7fd1ec7c9b2b27b2ddfd1ed7b2b2b7e07beb7b77b7bebe7b8ddfd14f7c9dd,0xb87b27fd1537c977be77f077b27b77be7fd1537fd1537c9b7b7be7b2e1beb7b7b2fd1e3b2fd1e7b27b2b7e1b27beb77b7be7b77b7b2b7b7beb2f07f07b2f07f0,0x7beb7beb7744b84b87ca7f9c4b87c977be77fd1547fd148744be4b8744b84b24b84b274b74b84b84e67b8be4b2b8fd1ef4b8b8b24b84b74b74be4b7b77b77b77,0x44b7e0b87b84b7be44be4b8fd1f0b84b84e1f0cf259caf0cca9fd1f19f259b29b29fd1f2f0cbe9b7e09be9b7b79b2b2f0cb89fd1f3f0cf259b8f3799f48bef5c,0xb7b7bebe9f48f079be99befd1b9f48f95f48be9b79e3fd1da99be9fb69fd1e899b7be9b799b7beb7beb79b29b79b2b79f07f079f07f07be9be9fc8b2b2d1f85f,0x8ababafabd1b2d1f07b2fd1b3babad1b8faed1d1f80fd1c5b8d1fd1f4fb7d1cafd1f6f2bd1cafd1cababab2e0b8b2b2b8f99babab2b8fd1e5b2b2b8fd1e9b2b2,0xfd1f7fd1f8fb8fd1fab2b2fd1fbfb3b2b2fd1fcfd1fdb2baf07bae2b8fd1f0babafc7fc7babaf9dc9bab7fc7c9bab7b2babaf07b2b2b8b2b2b8f07b8fb9b8e1f,0xd200babafd201f9ebabafd203fd204bab7fd205f25bab7b2e0f84b2b2d1f72f5dbabaf4fd1b2d1f07b2f94babad1fd206d1fd207d1fd1cbbabab2e0fd1cfb2b2,0xf07f9ababab2fd208fd209b2fd20ab2fd20bb2baf07bae2fd20cbafc7bab2babaf07e0fb9fd20dbafd20eba4b8b8ca4b8b8fd20f4b84b24b24b84b8b1b74b7b1,0xc9b8b8f074b84b74b74fd2104b2b2b844b8f59f5eb1b1f62dbb2dbf07b2fd1b544db4b8b8dbb8fb14b8b14b14b24b24e3b84b24b84b2b2b1f07b1c844b14b8b1,0xc8b1fd12e4c8b244f074b2b8f07b8fb9b2b2b84b84c84fd2114c8b8dbb8fd212b8b2b2b8b8c8c8fd213f07fb9f07b8c8c8fd214fa5b2b2dbf86f4dc8c8f8cdbb,0x2dbf07b2fd1b6c8c8dbfd1ccc8c8b2e2f9bc8c8b2b2c8f07c8e2b2c8c8f07b844b8bef79b7b7bebefd14bfd136f7bfd1364b8b8cab8fd2154b8be44be4b8b84b,0x14b74b84b844b84b24b84b24e5beb7beb74b8b7b7b1be4b7b744b74b7b144b2b8fd216b8b24b8be44be4b8fd200b84b84b8be4b7b74b7b84b84b7fa2f924cafa,0x2ca4fd2174f964b24b24fd218bebe4b7e04befa2b24fd219fa2f254b24b8b84b7b7f7044fd11fbef5fb7b7bebefa4fd11ff63fd11fbe44be4fd11ffb24be4b74,0xfa44fd1d244fb544be4e2beb7beb7b744b74b7be4be44be4fd201f9efa44fd2114b84b74b7b8]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9:=t16 stop_d_9
theorem stop_n_9:26=stop_d_9.length:=rfl
def stop_d_10:List (List Nat):=[[y0,y2,y4,y1,y3,y5]]
set_option maxHeartbeats 0 in
theorem stop_l_10:LN true stop_T 10 stop_d_10:=lSF (nl:=26) (nx:=stop_x_9) (dH stop_P 61 44 [0xf26f00f4af00f4bf1cbebef2ef00f07f00f1bf00f36bebef00f28f00f40f00f27bebefd152f07f23f2ff07f37bebefd14efc8f84fa5f70f07bef56bee2f41bef,0xd14fbef07bebefa6f07f57f29f07f58fa7f71bef38be]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L:Lw true stop_R stop_T 11:=lSr stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 5512124689254318240
def wit : Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [1, 4]⟩, ⟨.not, [8]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [10, 7]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [14, 11]⟩, ⟨.and, [12, 11]⟩, ⟨.not, [16]⟩, ⟨.and, [17, 15]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fO T_raw x := wOK wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tS2 (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 32) (p1 := 34) (p2 := 50) (p3 := 55) (by decide +kernel) (by decide +kernel) stop_B (by change Lw true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127342__k13

theorem PEqualNP.Outside.V_meta_127342__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5512124689254318240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5512124689254318240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127342__k13.upper, PEqualNP.Outside.V_meta_127342__k13.lower⟩
