import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128099__k13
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


def y0:=0xcccccccccccccccc
def y1:=0xaaaaaaaaaaaaaaaa
def y2:=0xf0f0f0f0f0f0f0f0
def y3:=0xff00ff00ff00ff00
def y4:=0xffffffff00000000
def y5:=0xffff0000ffff0000
def y6:=0xfffff0f0fffff0f0
def y7:=0xffaaffaaffaaffaa
def y8:=2863311530
def y9:=0xc0c0c0c0c0c0c0c
def ya:=0xffffffffcccccccc
def yb:=0xfffffffff0f0f0f0
def yc:=0xfcfcfcfcfcfcfcfc
def yd:=0xa0a0a0a0a0a0a0a
def ye:=0xccccc0c0ccccc0c0
def yf:=0xeeeeeeeeeeeeeeee
def yg:=0x3333303033333030
def yh:=0xffffffffaaaaaaaa
def yi:=0xfffffcfcfffffcfc
def yj:=0xf0f0f0f0c0c0c0c
def yk:=0xffffccccffffcccc
def yl:=0xffffffffffff0000
def ym:=0xcccc0000cccc
def yn:=0xffffffff0c0c0c0c
def yo:=0x4444444444444444
def yp:=3435973836
def yq:=0xffffaaaaffffaaaa
def yr:=0xfffffffffffff0f0
def yt:=0x2222222222222222
def yu:=0x5555505055555050
def yv:=4294963440
def yw:=0xfafafafafafafafa
def yx:=0xf0f00000f0f0000
def yy:=0xffffffff44444444
def yz:=0xfff0fff0fff0fff0
def yA:=0xfffffffffcfcfcfc
def yB:=4294966524
def yC:=0x8888888888888888
def yD:=0x5555555544444444
def yE:=0xf0a0f0a0f0a0f0a
def yF:=0xf0f0c0c0f0f0c0c
def yG:=0xc0c00000c0c
def yH:=0xffccffccffccffcc
def yI:=4008636142
def yJ:=0xffffffffc4c4c4c4
def yK:=0xc4c4c4c4c4c4c4c4
def yL:=0xffffffff55555050
def yM:=0xfffffafafffffafa
def yN:=0x3333333333333030
def yO:=0xf0f0fcfcf0f0fcfc
def yP:=0xe0e0e0e0e0e0e0e
def yQ:=0xffffffff0000cccc
def yR:=0xffffffffccccc0c0
def yS:=0xaaaaaaaaa0a0a0a0
def yT:=0xffeeffeeffeeffee
def yU:=0xfc00fc00fc00fc
def yV:=4294945450
def yW:=0xffffffffffffcccc
def yX:=0x5454545454545454
def yY:=0xaa00aa00aa00aa
def yZ:=0xfcfc0000fcfc
def y00:=0xffff0c0cffff0c0c
def y01:=202116108
def y02:=0xffff0000cccc
def y03:=0xaaaa0000aaaa
def y04:=0xccccccccfffffcfc
def y05:=0xffffffff0a0a0a0a
def y06:=0xa8a8a8a8a8a8a8a8
def y07:=0xaaa0aaa0aaa0aaa0
def y08:=0xffffffffeeeeeeee
def y09:=0xffffffff0f0f0c0c
def y0a:=0xfffffffff0f0fcfc
def y0b:=0xdddddcdcdddddcdc
def y0c:=0xffffffff33333030
def y0d:=0xffffffff00000c0c
def y0e:=0xffffffaaffffffaa
def y0f:=0xf4f4f4f4f4f4f4f4
def y0g:=0xcececececececece
def y0h:=0x5500550055005500
def y0i:=0xff000000ff0000
def y0j:=0x5555545455555454
def y0k:=0xffccffc0ffccffc0
def y0l:=0xffff8888ffff8888
def y0m:=0xaaaaaaaa88888888
def y0n:=0xf2f2f2f2f2f2f2f2
def y0o:=0xa0a0a0a0a0a0a0a0
def y0p:=0xf0c0f0c0f0c0f0c
def y0q:=0x5550555055505550
def y0r:=0xfefefefefefefefe
def y0s:=0xaaaaa0a0aaaaa0a0
def y0t:=0xffffffff55555454
def y0u:=0x5555555504040404
def y0v:=4210752250
def y0w:=0xaeaeaeaeaeaeaeae
def y0x:=0xffffffffffaaffaa
def y0y:=0x5050505050505050
def y0z:=0xff0aff0aff0aff0a
def y0A:=0xff88ff88ff88ff88
def y0B:=0xfa00fa00fa00fa
def y0C:=0xf000f000f000f00
def y0D:=0x3333323233333232
def y0E:=4294966010
def y0F:=0x6666666666666666
def y0G:=0xaaaaaaaaeeeeeeee
def y0H:=4294954188
def y0I:=0xcccccccceeeeeeee
def y0J:=0x5555555555550000
def y0K:=0xf3f3f3f3f3f3f0f0
def y0L:=0x3232323232323232
def y0M:=0xee00ee00ee00ee
def y0N:=0xfffcfffcfffcfffc
def y0O:=0xfffafffafffafffa
def y0P:=0x3322332233223322
def y0Q:=0xff00fffcff00fffc
def y0R:=0xffcc0000ffcc
def y0S:=0xffffffffc0c4c0c4
def y0T:=0xffffffff0000fcfc
def y0U:=0xf0f0f0f0f0f0c0c
def y0V:=0xf0f0f0f00000c0c
def y0W:=0xf0f0fffff0f0fcfc
def y0X:=0xfffffffafffffffa
def y0Y:=0xfffffffff4f4f4f4
def y0Z:=0xaaaaeeeeaaaaeeee
def y10:=0xf5f5f5f5c4c4c4c4
def y11:=0x55005000550050
def y12:=0xf5f5f5f5f4f4f4f4
def y13:=0xaaaaaaaa22222222
def y14:=0xcccceeeecccceeee
def y15:=0xa2a2a2a2a2a2a2a2
def y16:=0x3030303030303030
def y17:=0xff0cff0cff0cff0c
def y18:=0xcc00cc00cc00cc
def y19:=0xfc00fc00fc00fc00
def y1a:=0xaa00aa00aa00aa00
def y1b:=0x5544554455445544
def y1c:=0xfcfc0000fcfc0000
def y1d:=0x3b3b3a3a3b3b3a3a
def y1e:=0xc0c4c0c4c0c4c0c4
def y1f:=0x5555555555555050
def y1g:=0xf0e0f0e0f0e0f0e
def y1h:=0x5555555554545454
def y1i:=2930683566
def y1j:=4289396650
def y1k:=0xf0f0a0a0f0f0a0a
def y1l:=0xf0f0f0f0f0f0000
def y1m:=572662306
def y1n:=0xb0b0b0b0b0b0b0b0
def y1o:=0x4c4c4c4c4c4c4c4c
def y1p:=0xc8c8c8c8c8c8c8c8
def y1q:=0xeaeaeaeaeaeaeaea
def y1r:=0xc0c0c0c0c0c0c0c0
def y1s:=0xff0eff0eff0eff0e
def y1t:=0xf8f8f8f8f8f8f8f8
def y1u:=0xf0faf0faf0faf0fa
def y1v:=0xfaf0faf0faf0faf0
def y1w:=0x300030003000300
def y1x:=0x202020202020202
def y1y:=0xf3f0f3f0f3f0f3f0
def y1z:=0xcfcccfcccfcccfcc
def y1A:=0x3300330033003300
def y1B:=0xeeee0000eeee
def y1C:=0x3330333033303330
def y1D:=0xaaaa0000aaaa0000
def y1E:=0xf000f000f000f0
def y1F:=0xffcc0000ffcc0000
def y1G:=0xffffff00ffffff00
def y1H:=0xffffffffd5d5d4d4
def y1I:=0xd5d5d4d4d5d5d4d4
def y1J:=0xffffffffeaeeeaee
def y1K:=0x5d5d5c5c5d5d5c5c
def y1L:=0x3333333233333332
def y1M:=0xffffffff00550050
def y1N:=0xccddccdcccddccdc
def y1O:=0x555555554c4c4c4c
def y1P:=0xf7f7f0f0f7f7f0f0
def y1Q:=0xffffffff0e0e0e0e
def y1R:=235802126
def y1S:=0xf0f0f0f0e0e0e0e
def y1T:=0xeeeeeeeeeeeee0e0
def y1U:=3149639856
def y1V:=0xeeeeeaeaeeeeeaea
def y1W:=0xf5f5f4f4f5f5f4f4
def y1X:=0xa0a0e0e0a0a0e0e
def y1Y:=0xaaaaaeaeaaaaaeae
def y1Z:=0xf5f5f5f5f5f5f0f0
def y20:=0xffaeffaeffaeffae
def y21:=0xf3f3f0f0f3f3f0f0
def y22:=0xffffcc88ffffcc88
def y23:=0xf0f4f0f4f0f4f0f4
def y24:=0xffffffff00440044
def y25:=0xf0f0f0f0fffffcfc
def y26:=0xf3f3f2f2f3f3f2f2
def y27:=0xc0c0e0e0c0c0e0e
def y28:=0xc0c0c0c0e0e0e0e
def y29:=0xcccccececccccece
def y2a:=0xaaaaaaaafffffafa
def y2b:=0xffff3333ffff3030
def y2c:=0xffffffff55554444
def y2d:=0xa0a0a0a0e0e0e0e
def y2e:=0x7777000077770000
def y2f:=0xffffffff22222222
def y2g:=4244438268
def y2h:=0xcc88cc88cc88cc88
def y2i:=0x44004400440044
def y2j:=0xf0f0f0f0fcfcfcfc
def y2k:=0xffff0000ffffcccc
def y2l:=0x3333222233332222
def y2m:=0xcccc4444cccc4444
def y2n:=0xf0f0fafaf0f0fafa
def y2o:=0xf0f0f0f0a0a0a0a
def y2p:=0xf0f0f0f0fafafafa
def y2q:=0xff00ff00ffaaffaa
def y2r:=0xa0a00000a0a
def y2s:=0x3333333330303030
def y2t:=0xffff0000f0f0
def y2u:=0x5555444455554444
def y2v:=0xeeeeececeeeeecec
def y2w:=0x3333333333330000
def y2x:=0xccccccccc0c0c0c0
def y2y:=0xd0d0d0d0d0d0d0d0
def y2z:=0xecececececececec
def y2A:=0x2a2a2a2a2a2a2a2a
def y2B:=0x7070707070707070
def y2C:=0xf080f080f080f08
def y2D:=0xf0fcf0fcf0fcf0fc
def y2E:=0xe0e0e0e0e0e0e0e0
def y2F:=0xdcdcdcdcdcdcdcdc
def y2G:=0x2aa02aa02aa02aa
def y2H:=0xaaa8aaa8aaa8aaa8
def y2I:=0xa0aaa0aaa0aaa0aa
def y2J:=0xccfeccfeccfeccfe
def y2K:=0xcae0cae0cae0cae
def y2L:=0xafaeafaeafaeafae
def y2M:=0xcc00cc00cc00cc00
def y2N:=0xf0fef0fef0fef0fe
def y2O:=0xdddcdddcdddcdddc
def y2P:=0xbbbabbbabbbabbba
def y2Q:=0xf5f5f0f0f5f5f0f0
def y2R:=0x5555000055550000
def y2S:=0xaaa0aaa0aaa0aaa
def y2T:=0xf000f000f000f000
def y2U:=0xff00cc00ff00cc
def y2V:=0xaaaaafaf80808484
def y2W:=0xfffff0f0c4c4c0c0
def y2X:=993734704
def y2Y:=0xf5c4f5c0f5c4f5c0
def y2Z:=0xf5f5f5f5c4c4c0c0
def y30:=993737274
def y31:=0xc5d0c5c0c5d0c5c
def y32:=0x3f3b3f3a3f3b3f3a
def y33:=0x555550505d5d5c5c
def y34:=1566399580
def y35:=134745100
def y36:=0xccccccccc4c4c0c0
def y37:=0x555554545f5f5c5c
def y38:=0xffeeffeaffeeffea
def y39:=0x5555555566666666
def y3a:=0xfffffafaccccc8c8
def y3b:=0x55555050dddddcdc
def y3c:=3722304732
def y3d:=2290650252
def y3e:=0xfffffffff5f5f0f0
def y3f:=0x5544554055445540
def y3g:=0xf0c0f000f0c0f00
def y3h:=0xf0f0f0f0c0c0000
def y3i:=0xfffff3f3fffff0f0
def y3j:=0xfffff8f8fffff8f8
def y3k:=0xf0f08080f0f0808
def y3l:=0x7777707077777070
def y3m:=0x8f8f88888f8f8888
def y3n:=0xf0f0e0e0f0f0e0e
def y3o:=0xffffffff04040404
def y3p:=0xffffffffffff4444
def y3q:=0xffffffffcececece
def y3r:=3469659854
def y3s:=0xa0acece0a0acece
def y3t:=0xa0a0a0acececece
def y3u:=0xfffefffefffefffe
def y3v:=0xcfcecfcecfcecfce
def y3w:=0xcfcfcececfcfcece
def y3x:=3435982574
def y3y:=0xffffffffcccc4444
def y3z:=0xffff5555cccc4444
def y3A:=0xcfcfcfcfcececece
def y3B:=4278124286
def y3C:=0xffffffff54545454
def y3D:=0xffffaaaaffff8888
def y3E:=0xffff5555ffff4444
def y3F:=0xbbbbbababbbbbaba
def y3G:=0xeeeeeeeeecececec
def y3H:=0xdddddddddcdcdcdc
def y3I:=0xccccffffccccfcfc
def y3J:=0xeeeeeeeeeeeecccc
def y3K:=0xddddddddddddcccc
def y3L:=0xcfcfcfcfcfcfcccc
def y3M:=0xffffffff88888888
def y3N:=2290649224
def y3O:=0xffffeeeeffffeeee
def y3P:=0xff22ff22ff22ff22
def y3Q:=0xffff2222ffff2222
def y3R:=0x404040404040404
def y3S:=0xffff4444ffff4444
def y3T:=1145324612
def y3U:=0xbbbbbbbb00000000
def y3V:=0xfafa0000fafa
def y3W:=0xfffffffffafafafa
def y3X:=0xffff0a0affff0a0a
def y3Y:=0xffaa0000ffaa
def y3Z:=0xcccc8888cccc8888
def y40:=0xffffffffffffaaaa
def y41:=0xffffffff0000aaaa
def y42:=0xcccccccc88888888
def y43:=0x3333333322222222
def y44:=0xffff0000aaaa
def y45:=0xcccccccc44444444
def y46:=0xffff0000ffffaaaa
def y47:=0xaaaa8888aaaa8888
def y48:=0xaaaa2222aaaa2222
def y49:=0x5555555550505050
def y4a:=0xaaaaaaaaaaaa0000
def y4b:=0xcccccccccccc0000
def s0_T:=0x1818181818181818
def s0_R:List Nat:=[0,1,2]
def s0_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B:bOK s0_T s0_R s0_E=true:=by decide +kernel
def s0_Z:List SD:=[]
theorem s0_Z_ok:∀ s∈s0_Z,SP true s0_R s0_T s:=fun _ h=>by cases h
def s0_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s0_t:Tb:=(s0_C.map (mC true s0_Z),[],[[]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp:TP true s0_R s0_T s0_t:=mTP (cG s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM:List Nat:=[8,16]
def s0_QM:List Nat:=[1,2,4,32,64,128]
def s0_C16:=t16 s0_t.cuts
def s0_K16:=t16 (s0_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s0_cfg:DC true s0_R s0_T s0_E s0_t 0 0 63 2 6 64 65 4095 s0_PM s0_QM s0_C16 s0_K16:=mDC s0_B s0_tp (by decide +kernel)
def s0_P:List (List Nat):=[[0,9,1,2,3,4,5,6,7,8,10,11,14,12,13]]
def s0_d_2:List (List Nat):=[[yC,yf,y2],[y1,y0,y0n],[y1,y0,y2y],[y1,y0,y0f],[y1,y1n,y0],[y1,y2z,y2],[y1o,y1,y2],[y1,y1p,y2],[y0L,y1,y2],[yd,y0y,y0],[y0,y1q,y2],[y2A,y0,y2],[y06,y0,y2],[yX,y0,y2],[y9,y16,y1]]
set_option maxHeartbeats 0 in
theorem s0_l_2:LN true s0_T 2 s0_d_2:=lSF (nl:=0) (nx:=[]) (dH s0_P 0 0 []) s0_cfg (LN0 true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2:=t16 s0_d_2
theorem s0_n_2:15=s0_d_2.length:=rfl
def s0_d_3:List (List Nat):=[[yC,y1,y0,y2],[y1,y0,yf,y2],[yt,y1,y0,y2],[yo,y1,y0,y2],[y0o,y1,y0,y2],[y1,y0,y2,yw],[yd,y1,y0,y2],[y0y,y1,y0,y2],[y1,y1r,y0,y2],[y1,y0,y2,yc],[y9,y1,y0,y2],[y16,y1,y0,y2]]
set_option maxHeartbeats 0 in
theorem s0_l_3:LN true s0_T 3 s0_d_3:=lSF (nl:=15) (nx:=s0_x_2) (dH s0_P 18 23 [0x2345678911ab0b2b3b1b1]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_x_3:=t16 s0_d_3
theorem s0_n_3:12=s0_d_3.length:=rfl
def s0_d_4:List (List Nat):=[[y1,y0,y2]]
set_option maxHeartbeats 0 in
theorem s0_l_4:LN true s0_T 4 s0_d_4:=lSF (nl:=12) (nx:=s0_x_3) (dH s0_P 12 13 [38780996754096]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L:Lw true s0_R s0_T 5:=lSr s0_B s0_l_4 (by decide +kernel)

def s1_T:=0x3e3e3e3e3e3e3e3e
def s1_R:List Nat:=[0,1,2]
def s1_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B:bOK s1_T s1_R s1_E=true:=by decide +kernel
def s1_Z:List SD:=[]
theorem s1_Z_ok:∀ s∈s1_Z,SP true s1_R s1_T s:=fun _ h=>by cases h
def s1_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s1_t:Tb:=(s1_C.map (mC true s1_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp:TP true s1_R s1_T s1_t:=mTP (cG s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM:List Nat:=[2,4,8,16,32]
def s1_QM:List Nat:=[1,64,128]
def s1_C16:=t16 s1_t.cuts
def s1_K16:=t16 (s1_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s1_cfg:DC true s1_R s1_T s1_E s1_t 0 0 7 5 3 8 4681 32767 s1_PM s1_QM s1_C16 s1_K16:=mDC s1_B s1_tp (by decide +kernel)
def s1_P:List (List Nat):=[[0,1,2,3]]
def s1_d_1:List (List Nat):=[[y0,y0n],[y0g,y2]]
set_option maxHeartbeats 0 in
theorem s1_l_1:LN true s1_T 1 s1_d_1:=lSF (nl:=0) (nx:=[]) (dH s1_P 0 0 []) s1_cfg (LN0 true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1:=t16 s1_d_1
theorem s1_n_1:2=s1_d_1.length:=rfl
def s1_d_2:List (List Nat):=[[y0,yf,y2],[yt,y0,y2],[y0,y2,yw],[yd,y0,y2]]
set_option maxHeartbeats 0 in
theorem s1_l_2:LN true s1_T 2 s1_d_2:=lSF (nl:=2) (nx:=s1_x_1) (dH s1_P 2 2 [1]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2:=t16 s1_d_2
theorem s1_n_2:4=s1_d_2.length:=rfl
def s1_d_3:List (List Nat):=[[y1,y0,y2]]
set_option maxHeartbeats 0 in
theorem s1_l_3:LN true s1_T 3 s1_d_3:=lSF (nl:=4) (nx:=s1_x_2) (dH s1_P 4 4 [291]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L:Lw true s1_R s1_T 4:=lSr s1_B s1_l_3 (by decide +kernel)

def s2_T:=0xbcbcbcbcbcbcbcbc
def s2_R:List Nat:=[0,1,2]
def s2_E:List (Nat×Nat×Nat):=[(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B:bOK s2_T s2_R s2_E=true:=by decide +kernel
def s2_Z:List SD:=[]
theorem s2_Z_ok:∀ s∈s2_Z,SP true s2_R s2_T s:=fun _ h=>by cases h
def s2_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s2_t:Tb:=(s2_C.map (mC true s2_Z),[],[[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s2_tp:TP true s2_R s2_T s2_t:=mTP (cG s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM:List Nat:=[4,8,16,32,128]
def s2_QM:List Nat:=[1,2,64]
def s2_C16:=t16 s2_t.cuts
def s2_K16:=t16 (s2_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s2_cfg:DC true s2_R s2_T s2_E s2_t 0 0 7 5 3 8 4681 32767 s2_PM s2_QM s2_C16 s2_K16:=mDC s2_B s2_tp (by decide +kernel)
def s2_P:List (List Nat):=[[0,1,2,3]]
def s2_d_1:List (List Nat):=[[y2B,y0],[y1o,y2]]
set_option maxHeartbeats 0 in
theorem s2_l_1:LN true s2_T 1 s2_d_1:=lSF (nl:=0) (nx:=[]) (dH s2_P 0 0 []) s2_cfg (LN0 true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1:=t16 s2_d_1
theorem s2_n_1:2=s2_d_1.length:=rfl
def s2_d_2:List (List Nat):=[[yC,y0,y2],[yo,y0,y2],[y0o,y0,y2],[y0y,y0,y2]]
set_option maxHeartbeats 0 in
theorem s2_l_2:LN true s2_T 2 s2_d_2:=lSF (nl:=2) (nx:=s2_x_1) (dH s2_P 2 2 [1]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2:=t16 s2_d_2
theorem s2_n_2:4=s2_d_2.length:=rfl
def s2_d_3:List (List Nat):=[[y1,y0,y2]]
set_option maxHeartbeats 0 in
theorem s2_l_3:LN true s2_T 3 s2_d_3:=lSF (nl:=4) (nx:=s2_x_2) (dH s2_P 4 4 [291]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L:Lw true s2_R s2_T 4:=lSr s2_B s2_l_3 (by decide +kernel)

def s3_T:=0x2e2e2e2e2e2e2e2e
def s3_R:List Nat:=[0,1,2]
def s3_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s3_B:bOK s3_T s3_R s3_E=true:=by decide +kernel
def s3_Z:List SD:=[]
theorem s3_Z_ok:∀ s∈s3_Z,SP true s3_R s3_T s:=fun _ h=>by cases h
def s3_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s3_t:Tb:=(s3_C.map (mC true s3_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp:TP true s3_R s3_T s3_t:=mTP (cG s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM:List Nat:=[2,4,8,32]
def s3_QM:List Nat:=[1,16,64,128]
def s3_C16:=t16 s3_t.cuts
def s3_K16:=t16 (s3_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s3_cfg:DC true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16:=mDC s3_B s3_tp (by decide +kernel)
def s3_P:List (List Nat):=[]
def s3_d_2:List (List Nat):=[[y1,y0,y2]]
set_option maxHeartbeats 0 in
theorem s3_l_2:LN true s3_T 2 s3_d_2:=lSF (nl:=0) (nx:=[]) (dH s3_P 0 0 []) s3_cfg (LN0 true s3_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L:Lw true s3_R s3_T 3:=lSr s3_B s3_l_2 (by decide +kernel)

def s4_T:=0xacacacacacacacac
def s4_R:List Nat:=[0,1,2]
def s4_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s4_B:bOK s4_T s4_R s4_E=true:=by decide +kernel
def s4_Z:List SD:=[]
theorem s4_Z_ok:∀ s∈s4_Z,SP true s4_R s4_T s:=fun _ h=>by cases h
def s4_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s4_t:Tb:=(s4_C.map (mC true s4_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s4_tp:TP true s4_R s4_T s4_t:=mTP (cG s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM:List Nat:=[4,8,32,128]
def s4_QM:List Nat:=[1,2,16,64]
def s4_C16:=t16 s4_t.cuts
def s4_K16:=t16 (s4_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s4_cfg:DC true s4_R s4_T s4_E s4_t 0 0 15 4 4 16 4369 65535 s4_PM s4_QM s4_C16 s4_K16:=mDC s4_B s4_tp (by decide +kernel)
def s4_P:List (List Nat):=[]
def s4_d_2:List (List Nat):=[[y1,y0,y2]]
set_option maxHeartbeats 0 in
theorem s4_l_2:LN true s4_T 2 s4_d_2:=lSF (nl:=0) (nx:=[]) (dH s4_P 0 0 []) s4_cfg (LN0 true s4_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L:Lw true s4_R s4_T 3:=lSr s4_B s4_l_2 (by decide +kernel)

def s5_T:=0x7e607e607e607e6
def s5_R:List Nat:=[0,1,2,3]
def s5_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s5_B:bOK s5_T s5_R s5_E=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0:SP true s5_R s5_T (39321,5,[0,2,3],false):=mEq (src:=0) (dst:=1) s5_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1:SP true s5_R s5_T (3855,4,[3,0,1],false):=mS (w:=0) s5_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_2:SP true s5_R s5_T (255,4,[2,0,1],false):=mS (w:=0) s5_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_3:SP true s5_R s5_T (42405,4,[1,0,3],false):=mEq (src:=0) (dst:=2) s5_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_4:SP true s5_R s5_T (21845,3,[1,3,2],false):=mS (w:=0) s5_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_5:SP true s5_R s5_T (13107,3,[0,3,2],false):=mS (w:=0) s5_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_6:SP true s5_R s5_T (43690,3,[3,1,2],true):=mS (w:=1) s5_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_7:SP true s5_R s5_T (52428,3,[3,0,2],true):=mS (w:=2) s5_B s4_B s4_L (by decide +kernel)
def s5_Z:List SD:=[(39321,5,[0,2,3],false),(3855,4,[3,0,1],false),(255,4,[2,0,1],false),(42405,4,[1,0,3],false),(21845,3,[1,3,2],false),(13107,3,[0,3,2],false),(43690,3,[3,1,2],true),(52428,3,[3,0,2],true)]
theorem s5_Z_ok:∀ s∈s5_Z,SP true s5_R s5_T s:=by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_7
  exact absurd hs (by simp)
def s5_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,0,1)]),(1,[]),(0,[(1,0,2)]),(0,[(2,0,1)]),(2,[]),(0,[(2,0,2)]),(2,[(2,1,0)]),(1,[(1,1,0)]),(2,[(2,2,0)]),(1,[(1,2,0)]),(3,[]),(4,[]),(0,[]),(5,[]),(6,[]),(7,[])]
def s5_t:Tb:=(s5_C.map (mC true s5_Z),[],[[]],[1,2,5,6,7,8,9,10],[0,3,4,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s5_tp:TP true s5_R s5_T s5_t:=mTP (cG s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM:List Nat:=[2,4,32,64,128,256,512,1024]
def s5_QM:List Nat:=[1,8,16,2048,4096,8192,16384,32768]
def s5_C16:=t16 s5_t.cuts
def s5_K16:=t16 (s5_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s5_cfg:DC true s5_R s5_T s5_E s5_t 16 16 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) s5_PM s5_QM s5_C16 s5_K16:=mDC s5_B s5_tp (by decide +kernel)
def s5_P:List (List Nat):=[[1,4,0,13,11,14,10,12,15,6,8,18,19,2,3,16],[17,5,20,21,24,7,9,22,23,25,26,28,32,36,27,29],[30,31,33,34,35,37,38,39]]
def s5_d_3:List (List Nat):=[[y2C,y1,y0,y3],[y1,y0,y2,y1s],[yE,y1,y0,y0z],[y0p,y1,y0,y17]]
set_option maxHeartbeats 0 in
theorem s5_l_3:LN true s5_T 3 s5_d_3:=lSF (nl:=0) (nx:=[]) (dH s5_P 0 0 []) s5_cfg (LN0 true s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3:=t16 s5_d_3
theorem s5_n_3:4=s5_d_3.length:=rfl
def s5_d_4:List (List Nat):=[[y1,y0,y2,y1t,y3],[y1,y0,y2,y3,y0A],[yC,y0,y2,y3,y7],[yC,y1,y2,y3,yH],[yd,y0,yf,y2,y3],[y9,y1,yf,y2,y3],[yP,y1,y0,y2,y3],[y0M,y1,y0,y2,y3],[yY,y0,y2,yw,y3],[y0B,y1,y0,y2,y3],[y1,y0,y2,y3,y0z],[y1,y0,y2,y0z],[yd,y0,y2,y3,y7],[yE,y1,y0,y2,y3],[yE,y1,y0,y3],[y1,y0,y2,y1u,y3],[y18,y1,y2,yc,y3],[yU,y1,y0,y2,y3],[y1,y0,y2,y3,y17],[y1,y0,y2,y17],[y9,y1,y2,y3,yH],[y0p,y1,y0,y2,y3],[y0p,y1,y0,y3],[y1,y0,y2,y2D,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4:LN true s5_T 4 s5_d_4:=lSF (nl:=4) (nx:=s5_x_3) (dH s5_P 30 45 [0x20b4b2b2b3b3b51b69e0b0190ba9b09ae0b11a0bbab1a]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_x_4:=t16 s5_d_4
theorem s5_n_4:24=s5_d_4.length:=rfl
def s5_d_5:List (List Nat):=[[yC,y1,y0,y2,y3],[y1,y0,yf,y2,y3],[y1,y0,y2,yw,y3],[yd,y1,y0,y2,y3],[y1,y0,y2,y3,y7],[yY,y1,y0,y2,y3],[y1,y0,y2,yc,y3],[y9,y1,y0,y2,y3],[y1,y0,y2,y3,yH],[y18,y1,y0,y2,y3],[y1,y0,y2,y3,yz]]
set_option maxHeartbeats 0 in
theorem s5_l_5:LN true s5_T 5 s5_d_5:=lSF (nl:=24) (nx:=s5_x_4) (dH s5_P 232 23 [0x2e10b4601b54147722b04b134772e15b7228b805bc015bd1520060e05b975280615be10067236016bfc36611b7b30600c0409b0b25c01141e075281ba05050c4,0x5c5141147230c660414b6b9414118245250030e08c10318c716724003013c8c93311b8b30300c230ab1b245258c21131e1bb08080ca8cb134724110cc30313b6,0xc131311456538380e010100]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_x_5:=t16 s5_d_5
theorem s5_n_5:11=s5_d_5.length:=rfl
def s5_d_6:List (List Nat):=[[y1,y0,y2,y3]]
set_option maxHeartbeats 0 in
theorem s5_l_6:LN true s5_T 6 s5_d_6:=lSF (nl:=11) (nx:=s5_x_5) (dH s5_P 24 35 [0xb4b5770b0b101b7b810bcbd01b9be10bf01]) s5_cfg s5_l_5 s5_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L:Lw true s5_R s5_T 7:=lSr s5_B s5_l_6 (by decide +kernel)

def s6_T:=0x7e0e60007e0e6
def s6_R:List Nat:=[0,1,2,3,4]
def s6_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,3,7),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s6_B:bOK s6_T s6_R s6_E=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0:SP true s6_R s6_T (16711935,7,[0,1,2,4],false):=mS (w:=0) s6_B s5_B s5_L (by decide +kernel)
def s6_Z:List SD:=[(16711935,7,[0,1,2,4],false)]
theorem s6_Z_ok:∀ s∈s6_Z,SP true s6_R s6_T s:=by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s6_t:Tb:=(s6_C.map (mC true s6_Z),[],[[]],[1,2,5,6,7,13,14,15,16,17,18],[0,3,4,8,9,10,11,12,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s6_tp:TP true s6_R s6_T s6_t:=mTP (cG s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM:List Nat:=[2,4,32,64,128,8192,16384,32768,65536,131072,262144]
def s6_QM:List Nat:=[1,8,16,256,512,1024,2048,4096,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s6_C16:=t16 s6_t.cuts
def s6_K16:=t16 (s6_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s6_cfg:DC true s6_R s6_T s6_E s6_t 1 1 2097151 11 21 2097152 (oL [4398048608257,35184388866056,281475110928448,1073742336]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffffff]) s6_PM s6_QM s6_C16 s6_K16:=mDC s6_B s6_tp (by decide +kernel)
def s6_P:List (List Nat):=[[0]]
def s6_d_7:List (List Nat):=[[y1,y0,y2,y3,y5]]
set_option maxHeartbeats 0 in
theorem s6_l_7:LN true s6_T 7 s6_d_7:=lSF (nl:=0) (nx:=[]) (dH s6_P 2 5 [61313]) s6_cfg (LN0 true s6_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L:Lw true s6_R s6_T 8:=lSr s6_B s6_l_7 (by decide +kernel)

def s7_T:=0x38a038a038a038a
def s7_R:List Nat:=[0,1,2,3]
def s7_E:List (Nat×Nat×Nat):=[(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B:bOK s7_T s7_R s7_E=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0:SP true s7_R s7_T (42405,5,[0,1,3],false):=mEq (src:=0) (dst:=2) s7_B s0_B s0_L (by decide +kernel)
def s7_Z:List SD:=[(42405,5,[0,1,3],false)]
theorem s7_Z_ok:∀ s∈s7_Z,SP true s7_R s7_T s:=by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s7_t:Tb:=(s7_C.map (mC true s7_Z),[],[[]],[1,3,7,8,9],[0,2,4,5,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp:TP true s7_R s7_T s7_t:=mTP (cG s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM:List Nat:=[2,8,128,256,512]
def s7_QM:List Nat:=[1,4,16,32,64,1024,2048,4096,8192,16384,32768]
def s7_C16:=t16 s7_t.cuts
def s7_K16:=t16 (s7_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s7_cfg:DC true s7_R s7_T s7_E s7_t 1 1 2047 5 11 2048 17600780175361 0x7fffffffffffff s7_PM s7_QM s7_C16 s7_K16:=mDC s7_B s7_tp (by decide +kernel)
def s7_P:List (List Nat):=[[0]]
def s7_d_4:List (List Nat):=[[y1,y0,y2,y3]]
set_option maxHeartbeats 0 in
theorem s7_l_4:LN true s7_T 4 s7_d_4:=lSF (nl:=0) (nx:=[]) (dH s7_P 2 3 [225]) s7_cfg (LN0 true s7_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L:Lw true s7_R s7_T 5:=lSr s7_B s7_l_4 (by decide +kernel)

def s8_T:=0x1e1e1e1e1e1e1e1e
def s8_R:List Nat:=[0,1,2]
def s8_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s8_B:bOK s8_T s8_R s8_E=true:=by decide +kernel
def s8_Z:List SD:=[]
theorem s8_Z_ok:∀ s∈s8_Z,SP true s8_R s8_T s:=fun _ h=>by cases h
def s8_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s8_t:Tb:=(s8_C.map (mC true s8_Z),[],[[]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s8_tp:TP true s8_R s8_T s8_t:=mTP (cG s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM:List Nat:=[2,4,8,16]
def s8_QM:List Nat:=[1,32,64,128]
def s8_C16:=t16 s8_t.cuts
def s8_K16:=t16 (s8_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s8_cfg:DC true s8_R s8_T s8_E s8_t 0 0 15 4 4 16 4369 65535 s8_PM s8_QM s8_C16 s8_K16:=mDC s8_B s8_tp (by decide +kernel)
def s8_P:List (List Nat):=[[0,1,2,3,4]]
def s8_d_1:List (List Nat):=[[yf,y2]]
set_option maxHeartbeats 0 in
theorem s8_l_1:LN true s8_T 1 s8_d_1:=lSF (nl:=0) (nx:=[]) (dH s8_P 0 0 []) s8_cfg (LN0 true s8_T 0) rfl rfl (by decide +kernel)
def s8_x_1:=t16 s8_d_1
theorem s8_n_1:1=s8_d_1.length:=rfl
def s8_d_2:List (List Nat):=[[y1,yf,y2],[y0,yf,y2],[yf,y2],[yt,y0,y2],[yo,y1,y2]]
set_option maxHeartbeats 0 in
theorem s8_l_2:LN true s8_T 2 s8_d_2:=lSF (nl:=1) (nx:=s8_x_1) (dH s8_P 2 2 [0]) s8_cfg s8_l_1 s8_n_1 rfl (by decide +kernel)
def s8_x_2:=t16 s8_d_2
theorem s8_n_2:5=s8_d_2.length:=rfl
def s8_d_3:List (List Nat):=[[y1,y0,y2]]
set_option maxHeartbeats 0 in
theorem s8_l_3:LN true s8_T 3 s8_d_3:=lSF (nl:=5) (nx:=s8_x_2) (dH s8_P 5 5 [4660]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L:Lw true s8_R s8_T 4:=lSr s8_B s8_l_3 (by decide +kernel)

def s9_T:=0x606060606060606
def s9_R:List Nat:=[0,1,2]
def s9_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s9_B:bOK s9_T s9_R s9_E=true:=by decide +kernel
def s9_Z:List SD:=[]
theorem s9_Z_ok:∀ s∈s9_Z,SP true s9_R s9_T s:=fun _ h=>by cases h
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
def s9_d_1:List (List Nat):=[[yw,yc],[yd,y9]]
set_option maxHeartbeats 0 in
theorem s9_l_1:LN true s9_T 1 s9_d_1:=lSF (nl:=0) (nx:=[]) (dH s9_P 0 0 []) s9_cfg (LN0 true s9_T 0) rfl rfl (by decide +kernel)
def s9_x_1:=t16 s9_d_1
theorem s9_n_1:2=s9_d_1.length:=rfl
def s9_d_2:List (List Nat):=[[y0,y2,yw],[yd,y0,y2],[y1,y2,yc],[y9,y1,y2]]
set_option maxHeartbeats 0 in
theorem s9_l_2:LN true s9_T 2 s9_d_2:=lSF (nl:=2) (nx:=s9_x_1) (dH s9_P 4 4 [257]) s9_cfg s9_l_1 s9_n_1 rfl (by decide +kernel)
def s9_x_2:=t16 s9_d_2
theorem s9_n_2:4=s9_d_2.length:=rfl
def s9_d_3:List (List Nat):=[[y1,y0,y2]]
set_option maxHeartbeats 0 in
theorem s9_l_3:LN true s9_T 3 s9_d_3:=lSF (nl:=4) (nx:=s9_x_2) (dH s9_P 4 4 [291]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L:Lw true s9_R s9_T 4:=lSr s9_B s9_l_3 (by decide +kernel)

def s10_T:=0x2c2c2c2c2c2c2c2c
def s10_R:List Nat:=[0,1,2]
def s10_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s10_B:bOK s10_T s10_R s10_E=true:=by decide +kernel
def s10_Z:List SD:=[]
theorem s10_Z_ok:∀ s∈s10_Z,SP true s10_R s10_T s:=fun _ h=>by cases h
def s10_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s10_t:Tb:=(s10_C.map (mC true s10_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s10_tp:TP true s10_R s10_T s10_t:=mTP (cG s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM:List Nat:=[4,8,32]
def s10_QM:List Nat:=[1,2,16,64,128]
def s10_C16:=t16 s10_t.cuts
def s10_K16:=t16 (s10_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s10_cfg:DC true s10_R s10_T s10_E s10_t 0 0 31 3 5 32 1057 32767 s10_PM s10_QM s10_C16 s10_K16:=mDC s10_B s10_tp (by decide +kernel)
def s10_P:List (List Nat):=[[0,1,2,3]]
def s10_d_1:List (List Nat):=[[y0,y2E],[y2F,y2]]
set_option maxHeartbeats 0 in
theorem s10_l_1:LN true s10_T 1 s10_d_1:=lSF (nl:=0) (nx:=[]) (dH s10_P 0 0 []) s10_cfg (LN0 true s10_T 0) rfl rfl (by decide +kernel)
def s10_x_1:=t16 s10_d_1
theorem s10_n_1:2=s10_d_1.length:=rfl
def s10_d_2:List (List Nat):=[[y0,yf,y2],[yt,y0,y2],[y0o,y0,y2],[y0y,y0,y2]]
set_option maxHeartbeats 0 in
theorem s10_l_2:LN true s10_T 2 s10_d_2:=lSF (nl:=2) (nx:=s10_x_1) (dH s10_P 2 2 [1]) s10_cfg s10_l_1 s10_n_1 rfl (by decide +kernel)
def s10_x_2:=t16 s10_d_2
theorem s10_n_2:4=s10_d_2.length:=rfl
def s10_d_3:List (List Nat):=[[y1,y0,y2]]
set_option maxHeartbeats 0 in
theorem s10_l_3:LN true s10_T 3 s10_d_3:=lSF (nl:=4) (nx:=s10_x_2) (dH s10_P 4 4 [291]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L:Lw true s10_R s10_T 4:=lSr s10_B s10_l_3 (by decide +kernel)

def s11_T:=0x25c025c025c025c
def s11_R:List Nat:=[0,1,2,3]
def s11_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s11_B:bOK s11_T s11_R s11_E=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0:SP true s11_R s11_T (43605,4,[1,2,0],false):=mEq (src:=0) (dst:=3) s11_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1:SP true s11_R s11_T (43690,4,[1,3,2],false):=mS (w:=1) s11_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2:SP true s11_R s11_T (3855,4,[0,1,3],false):=mS (w:=0) s11_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_3:SP true s11_R s11_T (13107,5,[0,3,2],false):=mS (w:=0) s11_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_4:SP true s11_R s11_T (255,3,[1,2,0],false):=mS (w:=0) s11_B s3_B s3_L (by decide +kernel)
def s11_Z:List SD:=[(43605,4,[1,2,0],false),(43690,4,[1,3,2],false),(3855,4,[0,1,3],false),(13107,5,[0,3,2],false),(255,3,[1,2,0],false)]
theorem s11_Z_ok:∀ s∈s11_Z,SP true s11_R s11_T s:=by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_4
  exact absurd hs (by simp)
def s11_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,0,1)]),(1,[(1,0,2),(1,2,1)]),(2,[]),(3,[]),(1,[(1,0,2)]),(1,[(1,2,1)]),(0,[]),(2,[(0,0,2)]),(3,[(2,0,1),(1,3,2)]),(3,[(1,0,2)]),(2,[(2,0,1)]),(3,[(3,2,1)]),(3,[(1,2,1)]),(3,[(1,2,1),(0,0,3)]),(3,[(2,0,2)]),(4,[]),(1,[]),(3,[(0,0,1)]),(3,[(2,0,1)]),(1,[(3,2,1)])]
def s11_t:Tb:=(s11_C.map (mC true s11_Z),[],[[]],[2,3,4,6,9],[0,1,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp:TP true s11_R s11_T s11_t:=mTP (cG s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM:List Nat:=[4,8,16,64,512]
def s11_QM:List Nat:=[1,2,32,128,256,1024,2048,4096,8192,16384,32768]
def s11_C16:=t16 s11_t.cuts
def s11_K16:=t16 (s11_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s11_cfg:DC true s11_R s11_T s11_E s11_t 20 20 2047 5 11 2048 17600780175361 0x7fffffffffffff s11_PM s11_QM s11_C16 s11_K16:=mDC s11_B s11_tp (by decide +kernel)
def s11_P:List (List Nat):=[[2,3,4,0,6,15,21,16,20,7,22,23,25,24,27,12],[1,5,26,28,29,30,11,32,14,18,31,17,8,9,10,13],[33,34,35,36,37,38,39,19]]
def s11_d_2:List (List Nat):=[[y07,y19,yc],[yU,y07,yc]]
set_option maxHeartbeats 0 in
theorem s11_l_2:LN true s11_T 2 s11_d_2:=lSF (nl:=0) (nx:=[]) (dH s11_P 1 1 [3]) s11_cfg (LN0 true s11_T 1) rfl rfl (by decide +kernel)
def s11_x_2:=t16 s11_d_2
theorem s11_n_2:2=s11_d_2.length:=rfl
def s11_d_3:List (List Nat):=[[y1,yc,y3,y0z],[yY,yd,yc,y3],[yd,y06,yc,y3],[y1,y1v,yc,y3],[y07,y1,yc,y3],[y07,yc,y3,yz],[y07,yc,y3],[y0q,yc,y3,yz],[y1,y19,yc,yz],[yU,y1,yc,yz],[y2G,y2,yc,y3],[y2H,y2,yc,y3],[yU,y1w,y1,y2]]
set_option maxHeartbeats 0 in
theorem s11_l_3:LN true s11_T 3 s11_d_3:=lSF (nl:=2) (nx:=s11_x_2) (dH s11_P 8 10 [266965595526]) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
def s11_x_3:=t16 s11_d_3
theorem s11_n_3:13=s11_d_3.length:=rfl
def s11_d_4:List (List Nat):=[[y1,y0,y2,y3,y0z],[yY,yd,y0,y2,y3],[yd,y1,yc,y3],[yd,y1,y0,y3,yz],[y1,y0,y2,y1v,y3],[y1a,y1,y2,yc,y3],[y1,y0,y2,y1u,y3],[yY,y1,y2,yc,y3],[y06,y1,y2,yc,y3],[y1x,y1,y2,yc,y3],[y1,yc,y3,yz],[y1,y2,y19,yc,y3],[y1,y2,yc,y3,y0N],[yU,y1,y2,yc,y3],[y1w,y1,y2,yc,y3],[y07,y1,y0,y2,y3],[y07,y0,y2,y3,yz],[y07,y0,y2,y3],[y0q,y0,y2,y3,yz],[y2I,y1,y0,y2,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4:LN true s11_T 4 s11_d_4:=lSF (nl:=13) (nx:=s11_x_3) (dH s11_P 71 98 [0x806001183a2262b64b0b009c133601ac2c3b5b5b2b1b73b3b8b911002ba10b8bf2bb01b9bcb4bc03b22b143c49b7994b30]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_x_4:=t16 s11_d_4
theorem s11_n_4:20=s11_d_4.length:=rfl
def s11_d_5:List (List Nat):=[[yd,y1,y0,y2,y3],[y1a,y1,y0,y2,y3],[yY,y1,y0,y2,y3],[y1,y2,yc,y3],[y1,y0,y2,y3,yz],[y0C,y1,y0,y2,y3]]
set_option maxHeartbeats 0 in
theorem s11_l_5:LN true s11_T 5 s11_d_5:=lSF (nl:=20) (nx:=s11_x_4) (dH s11_P 137 51 [0x1bdbd1205845020076bd0a00b00441c0510b25022992542b1c0451be410b740227be764233b3be0e1a0b82b92b12b3200100ba0e0bfbcc5c60b0b6b6c7c8c9,0x242ca7b40ba001b41b40e050500522cb1bbbb150e0cc50e0500]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_x_5:=t16 s11_d_5
theorem s11_n_5:6=s11_d_5.length:=rfl
def s11_d_6:List (List Nat):=[[y1,y0,y2,y3]]
set_option maxHeartbeats 0 in
theorem s11_l_6:LN true s11_T 6 s11_d_6:=lSF (nl:=6) (nx:=s11_x_5) (dH s11_P 22 27 [0x1e1078067a701b01101e10b20b1]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L:Lw true s11_R s11_T 7:=lSr s11_B s11_l_6 (by decide +kernel)

def s12_T:=919784426521738
def s12_R:List Nat:=[0,1,2,3,4]
def s12_E:List (Nat×Nat×Nat):=[(0,0,1),(1,5,7),(2,1,5),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s12_B:bOK s12_T s12_R s12_E=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0:SP true s12_R s12_T (252645135,7,[1,0,4,3],false):=mS (w:=0) s12_B s11_B s11_L (by decide +kernel)
def s12_Z:List SD:=[(252645135,7,[1,0,4,3],false)]
theorem s12_Z_ok:∀ s∈s12_Z,SP true s12_R s12_T s:=by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s12_t:Tb:=(s12_C.map (mC true s12_Z),[],[[]],[1,3,7,10,14,16,17],[0,2,4,5,6,8,9,11,12,13,15,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s12_tp:TP true s12_R s12_T s12_t:=mTP (cG s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM:List Nat:=[2,8,128,1024,16384,65536,131072]
def s12_QM:List Nat:=[1,4,16,32,64,256,512,2048,4096,8192,32768,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s12_C16:=t16 s12_t.cuts
def s12_K16:=t16 (s12_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s12_cfg:DC true s12_R s12_T s12_E s12_t 1 1 33554431 7 25 33554432 (oL [0x4000002000001,1099511660544,1073741856]) (oL [0xfffffffffffffff,0xfffffffffffffff,0x7fffffffffffff]) s12_PM s12_QM s12_C16 s12_K16:=mDC s12_B s12_tp (by decide +kernel)
def s12_P:List (List Nat):=[[0]]
def s12_d_7:List (List Nat):=[[y1,y0,y2,y3,y5]]
set_option maxHeartbeats 0 in
theorem s12_l_7:LN true s12_T 7 s12_d_7:=lSF (nl:=0) (nx:=[]) (dH s12_P 2 5 [61377]) s12_cfg (LN0 true s12_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L:Lw true s12_R s12_T 8:=lSr s12_B s12_l_7 (by decide +kernel)

def s13_T:=0x8e8e8e8e8e8e8e8e
def s13_R:List Nat:=[0,1,2]
def s13_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s13_B:bOK s13_T s13_R s13_E=true:=by decide +kernel
def s13_Z:List SD:=[]
theorem s13_Z_ok:∀ s∈s13_Z,SP true s13_R s13_T s:=fun _ h=>by cases h
def s13_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s13_t:Tb:=(s13_C.map (mC true s13_Z),[],[[]],[1,2,3,7],[0,4,5,6])
set_option maxHeartbeats 0 in
theorem s13_tp:TP true s13_R s13_T s13_t:=mTP (cG s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM:List Nat:=[2,4,8,128]
def s13_QM:List Nat:=[1,16,32,64]
def s13_C16:=t16 s13_t.cuts
def s13_K16:=t16 (s13_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s13_cfg:DC true s13_R s13_T s13_E s13_t 0 0 15 4 4 16 4369 65535 s13_PM s13_QM s13_C16 s13_K16:=mDC s13_B s13_tp (by decide +kernel)
def s13_P:List (List Nat):=[]
def s13_d_3:List (List Nat):=[[y1,y0,y2]]
set_option maxHeartbeats 0 in
theorem s13_l_3:LN true s13_T 3 s13_d_3:=lSF (nl:=0) (nx:=[]) (dH s13_P 0 0 []) s13_cfg (LN0 true s13_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L:Lw true s13_R s13_T 4:=lSr s13_B s13_l_3 (by decide +kernel)

def s14_T:=0xeafceafceafceafc
def s14_R:List Nat:=[0,1,2,3]
def s14_E:List (Nat×Nat×Nat):=[(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s14_B:bOK s14_T s14_R s14_E=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0:SP true s14_R s14_T (21845,4,[1,2,3],false):=mS (w:=0) s14_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1:SP true s14_R s14_T (13107,3,[0,2,3],false):=mS (w:=0) s14_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2:SP true s14_R s14_T (3855,3,[0,1,3],false):=mS (w:=0) s14_B s4_B s4_L (by decide +kernel)
def s14_Z:List SD:=[(21845,4,[1,2,3],false),(13107,3,[0,2,3],false),(3855,3,[0,1,3],false)]
theorem s14_Z_ok:∀ s∈s14_Z,SP true s14_R s14_T s:=by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_2
  exact absurd hs (by simp)
def s14_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s14_t:Tb:=(s14_C.map (mC true s14_Z),[],[[]],[2,3,4,5,6,7,9,11,13,14,15],[0,1,8,10,12])
set_option maxHeartbeats 0 in
theorem s14_tp:TP true s14_R s14_T s14_t:=mTP (cG s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM:List Nat:=[4,8,16,32,64,128,512,2048,8192,16384,32768]
def s14_QM:List Nat:=[1,2,256,1024,4096]
def s14_C16:=t16 s14_t.cuts
def s14_K16:=t16 (s14_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s14_cfg:DC true s14_R s14_T s14_E s14_t 3 3 31 11 5 32 0x4210842108421 0x7fffffffffffff s14_PM s14_QM s14_C16 s14_K16:=mDC s14_B s14_tp (by decide +kernel)
def s14_P:List (List Nat):=[[0,1,3,4,2,5,6,7,8,9,10]]
def s14_d_2:List (List Nat):=[[y0h,y0,y1y],[y0h,y1z,y2]]
set_option maxHeartbeats 0 in
theorem s14_l_2:LN true s14_T 2 s14_d_2:=lSF (nl:=0) (nx:=[]) (dH s14_P 0 0 []) s14_cfg (LN0 true s14_T 1) rfl rfl (by decide +kernel)
def s14_x_2:=t16 s14_d_2
theorem s14_n_2:2=s14_d_2.length:=rfl
def s14_d_3:List (List Nat):=[[y0h,y0,y2,yH],[y1A,y0h,y0,y2],[y0h,y0,y2,yz],[y0C,y0h,y0,y2],[y1b,y0,y2,y3],[y1,y0,y1y,y3],[y0q,y0,y2,y3],[y1,y1z,y2,y3]]
set_option maxHeartbeats 0 in
theorem s14_l_3:LN true s14_T 3 s14_d_3:=lSF (nl:=2) (nx:=s14_x_2) (dH s14_P 4 4 [8995]) s14_cfg s14_l_2 s14_n_2 rfl (by decide +kernel)
def s14_x_3:=t16 s14_d_3
theorem s14_n_3:8=s14_d_3.length:=rfl
def s14_d_4:List (List Nat):=[[y0h,y0,y2,y3],[y1,y0,y2,yc,y3],[y1,y0,y2,y3,yH],[y1A,y1,y0,y2,y3],[y1,y0,y2,y3,yz],[y0C,y1,y0,y2,y3]]
set_option maxHeartbeats 0 in
theorem s14_l_4:LN true s14_T 4 s14_d_4:=lSF (nl:=8) (nx:=s14_x_3) (dH s14_P 19 19 [0x23561207843509a16]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_x_4:=t16 s14_d_4
theorem s14_n_4:6=s14_d_4.length:=rfl
def s14_d_5:List (List Nat):=[[y1,y0,y2,y3]]
set_option maxHeartbeats 0 in
theorem s14_l_5:LN true s14_T 5 s14_d_5:=lSF (nl:=6) (nx:=s14_x_4) (dH s14_P 15 16 [0xea2131415164748]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L:Lw true s14_R s14_T 6:=lSr s14_B s14_l_5 (by decide +kernel)

def s15_T:=0xeaeaffcceaeaffcc
def s15_R:List Nat:=[0,1,2,3,4]
def s15_E:List (Nat×Nat×Nat):=[(0,16,17),(1,0,2),(2,18,22),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s15_B:bOK s15_T s15_R s15_E=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0:SP true s15_R s15_T (808464432,3,[0,3,4],false):=mS (w:=4) s15_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1:SP true s15_R s15_T (50529027,3,[0,3,4],false):=mS (w:=0) s15_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2:SP true s15_R s15_T (4027576335,6,[0,1,2,4],false):=mEq (src:=2) (dst:=3) s15_B s14_B s14_L (by decide +kernel)
def s15_Z:List SD:=[(808464432,3,[0,3,4],false),(50529027,3,[0,3,4],false),(4027576335,6,[0,1,2,4],false)]
theorem s15_Z_ok:∀ s∈s15_Z,SP true s15_R s15_T s:=by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_2
  exact absurd hs (by simp)
def s15_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s15_t:Tb:=(s15_C.map (mC true s15_Z),[],[[]],[2,3,6,7,8,9,10,11,12,13,14,15,17,19,21,22,23,25,27,29,30,31],[0,1,4,5,16,18,20,24,26,28])
set_option maxHeartbeats 0 in
theorem s15_tp:TP true s15_R s15_T s15_t:=mTP (cG s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM:List Nat:=[4,8,64,128,256,512,1024,2048,4096,8192,16384,32768,131072,524288,2097152,4194304,8388608,33554432,134217728,536870912,1073741824,2147483648]
def s15_QM:List Nat:=[1,2,16,32,65536,262144,1048576,16777216,67108864,268435456]
def s15_C16:=t16 s15_t.cuts
def s15_K16:=t16 (s15_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s15_cfg:DC true s15_R s15_T s15_E s15_t 3 3 1023 22 10 1024 (oL [0x4010040100401,0x4010040100401,0x4010040100401,1074791425]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) s15_PM s15_QM s15_C16 s15_K16:=mDC s15_B s15_tp (by decide +kernel)
def s15_P:List (List Nat):=[[0,2,1]]
def s15_d_5:List (List Nat):=[[y1,y0,y2,y3,y5]]
set_option maxHeartbeats 0 in
theorem s15_l_5:LN true s15_T 5 s15_d_5:=lSF (nl:=0) (nx:=[]) (dH s15_P 10 11 [142017110033]) s15_cfg (LN0 true s15_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L:Lw true s15_R s15_T 6:=lSr s15_B s15_l_5 (by decide +kernel)

def s16_T:=0x1a1a1a1a1a1a1a1a
def s16_R:List Nat:=[0,1,2]
def s16_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s16_B:bOK s16_T s16_R s16_E=true:=by decide +kernel
def s16_Z:List SD:=[]
theorem s16_Z_ok:∀ s∈s16_Z,SP true s16_R s16_T s:=fun _ h=>by cases h
def s16_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s16_t:Tb:=(s16_C.map (mC true s16_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s16_tp:TP true s16_R s16_T s16_t:=mTP (cG s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM:List Nat:=[2,8,16]
def s16_QM:List Nat:=[1,4,32,64,128]
def s16_C16:=t16 s16_t.cuts
def s16_K16:=t16 (s16_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s16_cfg:DC true s16_R s16_T s16_E s16_t 0 0 31 3 5 32 1057 32767 s16_PM s16_QM s16_C16 s16_K16:=mDC s16_B s16_tp (by decide +kernel)
def s16_P:List (List Nat):=[[0,1,2,3]]
def s16_d_1:List (List Nat):=[[y1,y1n],[y1q,y2]]
set_option maxHeartbeats 0 in
theorem s16_l_1:LN true s16_T 1 s16_d_1:=lSF (nl:=0) (nx:=[]) (dH s16_P 0 0 []) s16_cfg (LN0 true s16_T 0) rfl rfl (by decide +kernel)
def s16_x_1:=t16 s16_d_1
theorem s16_n_1:2=s16_d_1.length:=rfl
def s16_d_2:List (List Nat):=[[y1,yf,y2],[yo,y1,y2],[y1,y1r,y2],[y16,y1,y2]]
set_option maxHeartbeats 0 in
theorem s16_l_2:LN true s16_T 2 s16_d_2:=lSF (nl:=2) (nx:=s16_x_1) (dH s16_P 2 2 [1]) s16_cfg s16_l_1 s16_n_1 rfl (by decide +kernel)
def s16_x_2:=t16 s16_d_2
theorem s16_n_2:4=s16_d_2.length:=rfl
def s16_d_3:List (List Nat):=[[y1,y0,y2]]
set_option maxHeartbeats 0 in
theorem s16_l_3:LN true s16_T 3 s16_d_3:=lSF (nl:=4) (nx:=s16_x_2) (dH s16_P 4 4 [291]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L:Lw true s16_R s16_T 4:=lSr s16_B s16_l_3 (by decide +kernel)

def s17_T:=0x676067606760676
def s17_R:List Nat:=[0,1,2,3]
def s17_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s17_B:bOK s17_T s17_R s17_E=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0:SP true s17_R s17_T (21845,3,[1,2,3],false):=mS (w:=0) s17_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1:SP true s17_R s17_T (255,4,[2,0,1],false):=mS (w:=0) s17_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2:SP true s17_R s17_T (65280,4,[0,1,2],false):=mS (w:=8) s17_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_3:SP true s17_R s17_T (13107,3,[0,2,3],false):=mS (w:=0) s17_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_4:SP true s17_R s17_T (42405,4,[1,3,0],false):=mEq (src:=0) (dst:=2) s17_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_5:SP true s17_R s17_T (50115,4,[0,3,1],false):=mEq (src:=1) (dst:=2) s17_B s16_B s16_L (by decide +kernel)
def s17_Z:List SD:=[(21845,3,[1,2,3],false),(255,4,[2,0,1],false),(65280,4,[0,1,2],false),(13107,3,[0,2,3],false),(42405,4,[1,3,0],false),(50115,4,[0,3,1],false)]
theorem s17_Z_ok:∀ s∈s17_Z,SP true s17_R s17_T s:=by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_5
  exact absurd hs (by simp)
def s17_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(1,1,0)]),(2,[]),(1,[(1,2,0)]),(3,[]),(4,[]),(5,[]),(1,[])]
def s17_t:Tb:=(s17_C.map (mC true s17_Z),[],[[]],[1,2,4,5,6,9,10],[0,3,7,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp:TP true s17_R s17_T s17_t:=mTP (cG s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM:List Nat:=[2,4,16,32,64,512,1024]
def s17_QM:List Nat:=[1,8,128,256,2048,4096,8192,16384,32768]
def s17_C16:=t16 s17_t.cuts
def s17_K16:=t16 (s17_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s17_cfg:DC true s17_R s17_T s17_E s17_t 8 8 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) s17_PM s17_QM s17_C16 s17_K16:=mDC s17_B s17_tp (by decide +kernel)
def s17_P:List (List Nat):=[[1,2,0,4,3,8,9,5,10,6,7]]
def s17_d_4:List (List Nat):=[[y1,y0,yf,y2,y3],[y1,y0,y2,yw,y3],[y1,y0,y2,yc,y3]]
set_option maxHeartbeats 0 in
theorem s17_l_4:LN true s17_T 4 s17_d_4:=lSF (nl:=0) (nx:=[]) (dH s17_P 7 7 [33559553]) s17_cfg (LN0 true s17_T 3) rfl rfl (by decide +kernel)
def s17_x_4:=t16 s17_d_4
theorem s17_n_4:3=s17_d_4.length:=rfl
def s17_d_5:List (List Nat):=[[y1,y0,y2,y3]]
set_option maxHeartbeats 0 in
theorem s17_l_5:LN true s17_T 5 s17_d_5:=lSF (nl:=3) (nx:=s17_x_4) (dH s17_P 25 26 [0x252326272120383901100a1e00]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L:Lw true s17_R s17_T 6:=lSr s17_B s17_l_5 (by decide +kernel)

def s18_T:=0x7606600076066
def s18_R:List Nat:=[0,1,2,3,4]
def s18_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,9,13),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s18_B:bOK s18_T s18_R s18_E=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0:SP true s18_R s18_T (1431655765,5,[1,2,3,4],false):=mS (w:=0) s18_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1:SP true s18_R s18_T (3855,4,[0,1,3],false):=mS (w:=0) s18_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2:SP true s18_R s18_T (15728880,4,[0,1,4],false):=mS (w:=4) s18_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_3:SP true s18_R s18_T (858993459,5,[0,2,3,4],false):=mS (w:=0) s18_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_4:SP true s18_R s18_T (2857740885,7,[2,1,4,0],false):=mEq (src:=0) (dst:=3) s18_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_5:SP true s18_R s18_T (572662306,3,[4,3,2],true):=mS (w:=1) s18_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_6:SP true s18_R s18_T (4027576335,6,[0,1,4,2],false):=mEq (src:=2) (dst:=3) s18_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_7:SP true s18_R s18_T (3425946675,7,[2,0,4,1],false):=mEq (src:=1) (dst:=3) s18_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_8:SP true s18_R s18_T (16711935,6,[0,1,4,2],false):=mS (w:=0) s18_B s17_B s17_L (by decide +kernel)
def s18_Z:List SD:=[(1431655765,5,[1,2,3,4],false),(3855,4,[0,1,3],false),(15728880,4,[0,1,4],false),(858993459,5,[0,2,3,4],false),(2857740885,7,[2,1,4,0],false),(572662306,3,[4,3,2],true),(4027576335,6,[0,1,4,2],false),(3425946675,7,[2,0,4,1],false),(16711935,6,[0,1,4,2],false)]
theorem s18_Z_ok:∀ s∈s18_Z,SP true s18_R s18_T s:=by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_8
  exact absurd hs (by simp)
def s18_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(2,0,3)]),(0,[(1,1,2)]),(1,[]),(2,[]),(0,[]),(3,[]),(4,[(1,3,1)]),(4,[(2,1,3)]),(5,[]),(6,[(1,0,1)]),(4,[(2,2,3)]),(0,[(1,0,3)]),(7,[(1,3,2)]),(7,[(2,2,3)]),(3,[(1,1,2)]),(4,[]),(7,[]),(6,[]),(8,[])]
def s18_t:Tb:=(s18_C.map (mC true s18_Z),[],[[]],[1,2,5,6,13,14,16,17,18],[0,3,4,7,8,9,10,11,12,15,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s18_tp:TP true s18_R s18_T s18_t:=mTP (cG s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM:List Nat:=[2,4,32,64,8192,16384,65536,131072,262144]
def s18_QM:List Nat:=[1,8,16,128,256,512,1024,2048,4096,32768,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s18_C16:=t16 s18_t.cuts
def s18_K16:=t16 (s18_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s18_cfg:DC true s18_R s18_T s18_E s18_t 19 19 8388607 9 23 8388608 (oL [70368752566273,0x80000100000200,2199023517696,16]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,134217727]) s18_PM s18_QM s18_C16 s18_K16:=mDC s18_B s18_tp (by decide +kernel)
def s18_P:List (List Nat):=[[2,3,0,5,8,1,4,20,19,12,6,7,9,10,11,13],[14,15,16,21,22,17,18]]
def s18_d_5:List (List Nat):=[[y1B,y1,y0,y2,y3,y5],[y1,y0,yf,y2,yz,y5]]
set_option maxHeartbeats 0 in
theorem s18_l_5:LN true s18_T 5 s18_d_5:=lSF (nl:=0) (nx:=[]) (dH s18_P 4 4 [9473]) s18_cfg (LN0 true s18_T 4) rfl rfl (by decide +kernel)
def s18_x_5:=t16 s18_d_5
theorem s18_n_5:2=s18_d_5.length:=rfl
def s18_d_6:List (List Nat):=[[y1,y0,yf,y2,y3,y5],[y1,y0,y2,y3,y5,yq],[y1,y0,y2,y3,y5,yk],[y1,y0,y2,yz,y5]]
set_option maxHeartbeats 0 in
theorem s18_l_6:LN true s18_T 6 s18_d_6:=lSF (nl:=2) (nx:=s18_x_5) (dH s18_P 95 108 [0x26623632201101ab0104807b16400462020e04034340e5141b2223b340242400930030e8191b403575b5505051515050e21e10e310e7]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_x_6:=t16 s18_d_6
theorem s18_n_6:4=s18_d_6.length:=rfl
def s18_d_7:List (List Nat):=[[y1,y0,y2,y3,y5]]
set_option maxHeartbeats 0 in
theorem s18_l_7:LN true s18_T 7 s18_d_7:=lSF (nl:=4) (nx:=s18_x_6) (dH s18_P 39 46 [0x686301101b661076001101b7310b83001b901ba0e2bb10]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L:Lw true s18_R s18_T 8:=lSr s18_B s18_l_7 (by decide +kernel)

def s19_T:=0x35e035e035e035e
def s19_R:List Nat:=[0,1,2,3]
def s19_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s19_B:bOK s19_T s19_R s19_E=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0:SP true s19_R s19_T (13107,4,[0,3,2],false):=mS (w:=0) s19_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1:SP true s19_R s19_T (21845,4,[1,2,3],false):=mS (w:=0) s19_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2:SP true s19_R s19_T (255,4,[1,0,2],false):=mS (w:=0) s19_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_3:SP true s19_R s19_T (3855,4,[0,1,3],false):=mS (w:=0) s19_B s1_B s1_L (by decide +kernel)
def s19_Z:List SD:=[(13107,4,[0,3,2],false),(21845,4,[1,2,3],false),(255,4,[1,0,2],false),(3855,4,[0,1,3],false)]
theorem s19_Z_ok:∀ s∈s19_Z,SP true s19_R s19_T s:=by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_3
  exact absurd hs (by simp)
def s19_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,0,1)]),(1,[(1,0,1)]),(2,[]),(3,[]),(1,[(2,0,1)]),(3,[(1,0,2)]),(2,[(1,0,2)]),(0,[(2,0,1)]),(1,[]),(3,[(1,0,1)]),(0,[]),(2,[(1,1,0)]),(3,[(2,0,2)]),(2,[(2,0,2)])]
def s19_t:Tb:=(s19_C.map (mC true s19_Z),[],[[]],[1,2,3,4,6,8,9],[0,5,7,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp:TP true s19_R s19_T s19_t:=mTP (cG s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM:List Nat:=[2,4,8,16,64,256,512]
def s19_QM:List Nat:=[1,32,128,1024,2048,4096,8192,16384,32768]
def s19_C16:=t16 s19_t.cuts
def s19_K16:=t16 (s19_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s19_cfg:DC true s19_R s19_T s19_E s19_t 14 14 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) s19_PM s19_QM s19_C16 s19_K16:=mDC s19_B s19_tp (by decide +kernel)
def s19_P:List (List Nat):=[[0,1,2,3,5,8,10,6,4,16,18,22,7,14,15,20],[27,19,21,23,24,25,17,28,29,43,26,30,31,34,37,38],[39,41,42,47,9,11,32,33,35,36,12,40,44,45,46,48],[49,13,50,51,52,53]]
def s19_d_3:List (List Nat):=[[y0M,y0,y2,y7],[yP,y1,yc,y3],[y0B,y0,y2,y7],[y1,y2J,y2,y3],[y1,yc,y7,yz],[yE,y1,yc,y3],[y0,yc,y7,yz],[yU,y0,y2,y7],[yc,y7,yz],[yE,yc,y3,y7],[yU,y2,yc,y7],[yE,y0,y7,yz],[y2K,y2,y3],[y0p,y1,yc,y3],[yU,y1,yc,yz],[y2L,y0,y2,y3]]
set_option maxHeartbeats 0 in
theorem s19_l_3:LN true s19_T 3 s19_d_3:=lSF (nl:=0) (nx:=[]) (dH s19_P 9 11 [73250496513]) s19_cfg (LN0 true s19_T 2) rfl rfl (by decide +kernel)
def s19_x_3:=t16 s19_d_3
theorem s19_n_3:16=s19_d_3.length:=rfl
def s19_d_4:List (List Nat):=[[y0,yf,y2,y3,y7],[y1,yf,y2,yc,y3],[y1,y0,y2,y0r,y3],[yP,y1,y0,y2,y3],[y1,y0,y2,y3,yT],[y0M,y1,y0,y2,y3],[y0,y2,yw,y3,y7],[y0L,y1,y0,y2,y3],[y1,y0,y2,y3,y0O],[y0B,y1,y0,y2,y3],[y1,y2,yc,y3,y7],[y9,y1,y2,y3,y7],[y0P,y1,y0,y2,y3],[y1,y0,y2,y7,yz],[yE,y1,y0,y2,y3],[y0,y2,yc,y3,y7],[y2,yc,y3,y7],[y9,y2,y3,y7],[y0,y2,y3,y7,yT],[y0P,y0,y2,y3,y7],[y0,y2,y7,yz],[y0,y2,y3,y7,y0O],[yE,y0,y2,y3,y7],[yY,y0,y2,yc,y3],[yY,y2,yc,y3],[yY,y9,y2,y3],[yX,y1,y0,y2,y3],[y1,y2,yc,y3,yH],[y1,y0,yc,y3,yz],[y1,y0,y2,y3,y0N],[yU,y1,y0,y2,y3],[y1,y2,yc,y0r,y3],[yX,y1,y2,yc,y3],[y1,yc,y3,yz],[y1,y2,yc,y3,y0N],[yU,y1,y2,yc,y3],[y1b,y1,y0,y2,y3],[y0p,y1,y0,y2,y3],[y0q,y1,y0,y2,y3],[y1C,y1,y0,y2,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4:LN true s19_T 4 s19_d_4:=lSF (nl:=16) (nx:=s19_x_3) (dH s19_P 135 49 [0x2b2013b3100b311b23921bb091e0a3b68001a12b60e0b42b70047b04e0b87b911040e144880b20e0b44b044004ba22414921b8bab11e248b1778b1bf8e00b11,0x10b522b4003b71b31e0a7b077117bc7033b5730b9bcbd10b5]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_x_4:=t16 s19_d_4
theorem s19_n_4:40=s19_d_4.length:=rfl
def s19_d_5:List (List Nat):=[[y1,y0,yf,y2,y3],[y1,y0,y2,yw,y3],[y1,y0,y2,y3,y7],[y0,y2,y3,y7],[yY,y0,y2,y3],[y1,y0,y2,yc,y3],[y1,y2,yc,y3],[y9,y1,y2,y3],[y1,y0,y2,y3,yH],[y1,y0,y2,y3,yz]]
set_option maxHeartbeats 0 in
theorem s19_l_5:LN true s19_T 5 s19_d_5:=lSF (nl:=40) (nx:=s19_x_4) (dH s19_P 245 67 [0x1010e05c9b2511b366ca39bb32ab621313e0b4533090b7112b0b820b2504b454121252e0b9ba0e0a0bfb523b03bc110bdc00c140020020cb0cc22c22e04cd4ce,0x2251551b151515252b1c3c4b1c5cf2e51b3161e091d0bdc3030363e07c66700c732bed121131131d21d31b9c01c4733633c83e07d4d5706608636306063e18ba,0xc18c5d63e1221a1d7c660202e03be3d800b52c2221b01d9c73c8330be0da2232e13]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_x_5:=t16 s19_d_5
theorem s19_n_5:10=s19_d_5.length:=rfl
def s19_d_6:List (List Nat):=[[y1,y0,y2,y3]]
set_option maxHeartbeats 0 in
theorem s19_l_6:LN true s19_T 6 s19_d_6:=lSF (nl:=10) (nx:=s19_x_5) (dH s19_P 28 36 [0x5b2563b35329bb5a23b6b46b732b0622b832]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L:Lw true s19_R s19_T 7:=lSr s19_B s19_l_6 (by decide +kernel)

def s20_T:=919698527175798
def s20_R:List Nat:=[0,1,2,3,4]
def s20_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s20_B:bOK s20_T s20_R s20_E=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0:SP true s20_R s20_T (286331153,4,[2,4,3],false):=mS (w:=0) s20_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1:SP true s20_R s20_T (84215045,4,[1,3,4],false):=mS (w:=0) s20_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_2:SP true s20_R s20_T (5570645,4,[1,2,4],false):=mS (w:=0) s20_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_3:SP true s20_R s20_T (16711935,7,[0,2,1,4],false):=mS (w:=0) s20_B s19_B s19_L (by decide +kernel)
def s20_Z:List SD:=[(286331153,4,[2,4,3],false),(84215045,4,[1,3,4],false),(5570645,4,[1,2,4],false),(16711935,7,[0,2,1,4],false)]
theorem s20_Z_ok:∀ s∈s20_Z,SP true s20_R s20_T s:=by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_3
  exact absurd hs (by simp)
def s20_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s20_t:Tb:=(s20_C.map (mC true s20_Z),[],[[]],[1,2,4,5,6,10,14,16,17],[0,3,7,8,9,11,12,13,15,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s20_tp:TP true s20_R s20_T s20_t:=mTP (cG s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM:List Nat:=[2,4,16,32,64,1024,16384,65536,131072]
def s20_QM:List Nat:=[1,8,128,256,512,2048,4096,8192,32768,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s20_C16:=t16 s20_t.cuts
def s20_K16:=t16 (s20_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s20_cfg:DC true s20_R s20_T s20_E s20_t 4 4 8388607 9 23 8388608 (oL [70368752566273,0x80000100000200,2199023517696,16]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,134217727]) s20_PM s20_QM s20_C16 s20_K16:=mDC s20_B s20_tp (by decide +kernel)
def s20_P:List (List Nat):=[[3,0,1,2]]
def s20_d_7:List (List Nat):=[[y1,y0,y2,y3,y5]]
set_option maxHeartbeats 0 in
theorem s20_l_7:LN true s20_T 7 s20_d_7:=lSF (nl:=0) (nx:=[]) (dH s20_P 45 46 [0x1e22121313100100100120100130101020020320203030]) s20_cfg (LN0 true s20_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L:Lw true s20_R s20_T 8:=lSr s20_B s20_l_7 (by decide +kernel)

def s21_T:=0xbfc0bfc0bfc0bfc
def s21_R:List Nat:=[0,1,2,3]
def s21_E:List (Nat×Nat×Nat):=[(0,10,11),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s21_B:bOK s21_T s21_R s21_E=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0:SP true s21_R s21_T (21845,4,[1,2,3],false):=mS (w:=0) s21_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1:SP true s21_R s21_T (43690,4,[1,2,3],false):=mS (w:=1) s21_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_2:SP true s21_R s21_T (3855,4,[0,1,3],false):=mS (w:=0) s21_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_3:SP true s21_R s21_T (52275,4,[0,2,1],false):=mEq (src:=1) (dst:=3) s21_B s10_B s10_L (by decide +kernel)
def s21_Z:List SD:=[(21845,4,[1,2,3],false),(43690,4,[1,2,3],false),(3855,4,[0,1,3],false),(52275,4,[0,2,1],false)]
theorem s21_Z_ok:∀ s∈s21_Z,SP true s21_R s21_T s:=by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_3
  exact absurd hs (by simp)
def s21_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(1,[(1,0,2)]),(2,[]),(3,[])]
def s21_t:Tb:=(s21_C.map (mC true s21_Z),[],[[]],[2,3,4,5,6,7,8,9,11],[0,1,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp:TP true s21_R s21_T s21_t:=mTP (cG s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM:List Nat:=[4,8,16,32,64,128,256,512,2048]
def s21_QM:List Nat:=[1,2,1024,4096,8192,16384,32768]
def s21_C16:=t16 s21_t.cuts
def s21_K16:=t16 (s21_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s21_cfg:DC true s21_R s21_T s21_E s21_t 5 5 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) s21_PM s21_QM s21_C16 s21_K16:=mDC s21_B s21_tp (by decide +kernel)
def s21_P:List (List Nat):=[[0,3,1,4,2,5,6]]
def s21_d_4:List (List Nat):=[[y1,y2M,y0,y2,y3],[y1,y0,y2,y3,yH]]
set_option maxHeartbeats 0 in
theorem s21_l_4:LN true s21_T 4 s21_d_4:=lSF (nl:=0) (nx:=[]) (dH s21_P 5 5 [9218]) s21_cfg (LN0 true s21_T 3) rfl rfl (by decide +kernel)
def s21_x_4:=t16 s21_d_4
theorem s21_n_4:2=s21_d_4.length:=rfl
def s21_d_5:List (List Nat):=[[y1,y0,y2,y3]]
set_option maxHeartbeats 0 in
theorem s21_l_5:LN true s21_T 5 s21_d_5:=lSF (nl:=2) (nx:=s21_x_4) (dH s21_P 17 21 [0xe220020e521e356331e1]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L:Lw true s21_R s21_T 6:=lSr s21_B s21_l_5 (by decide +kernel)

def s22_T:=0x3fe03fe03fe03fe
def s22_R:List Nat:=[0,1,2,3]
def s22_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s22_B:bOK s22_T s22_R s22_E=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0:SP true s22_R s22_T (21845,4,[1,2,3],false):=mS (w:=0) s22_B s8_B s8_L (by decide +kernel)
def s22_Z:List SD:=[(21845,4,[1,2,3],false)]
theorem s22_Z_ok:∀ s∈s22_Z,SP true s22_R s22_T s:=by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s22_t:Tb:=(s22_C.map (mC true s22_Z),[],[[]],[1,2,3,4,5,6,7,8,9],[0,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s22_tp:TP true s22_R s22_T s22_t:=mTP (cG s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM:List Nat:=[2,4,8,16,32,64,128,256,512]
def s22_QM:List Nat:=[1,1024,2048,4096,8192,16384,32768]
def s22_C16:=t16 s22_t.cuts
def s22_K16:=t16 (s22_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s22_cfg:DC true s22_R s22_T s22_E s22_t 1 1 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) s22_PM s22_QM s22_C16 s22_K16:=mDC s22_B s22_tp (by decide +kernel)
def s22_P:List (List Nat):=[[0]]
def s22_d_4:List (List Nat):=[[y1,y0,y2,y3]]
set_option maxHeartbeats 0 in
theorem s22_l_4:LN true s22_T 4 s22_d_4:=lSF (nl:=0) (nx:=[]) (dH s22_P 2 3 [232]) s22_cfg (LN0 true s22_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L:Lw true s22_R s22_T 5:=lSr s22_B s22_l_4 (by decide +kernel)

def s23_T:=0x776077607760776
def s23_R:List Nat:=[0,1,2,3]
def s23_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s23_B:bOK s23_T s23_R s23_E=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0:SP true s23_R s23_T (21845,4,[1,2,3],false):=mS (w:=0) s23_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1:SP true s23_R s23_T (3855,4,[3,0,1],false):=mS (w:=0) s23_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2:SP true s23_R s23_T (255,4,[2,0,1],false):=mS (w:=0) s23_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_3:SP true s23_R s23_T (13107,4,[0,2,3],false):=mS (w:=0) s23_B s1_B s1_L (by decide +kernel)
def s23_Z:List SD:=[(21845,4,[1,2,3],false),(3855,4,[3,0,1],false),(255,4,[2,0,1],false),(13107,4,[0,2,3],false)]
theorem s23_Z_ok:∀ s∈s23_Z,SP true s23_R s23_T s:=by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_3
  exact absurd hs (by simp)
def s23_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(2,0,1),(1,3,2)]),(0,[(2,0,2),(1,3,1)]),(1,[(3,1,0),(1,3,2)]),(1,[(3,2,0),(1,3,1)]),(0,[(1,0,1)]),(2,[]),(0,[(2,0,1)]),(0,[(1,0,2)]),(1,[]),(0,[(2,0,2)]),(2,[(1,1,0)]),(2,[(1,2,0)]),(1,[(1,2,0)]),(3,[]),(1,[(3,1,0)]),(1,[(3,2,0)]),(0,[]),(3,[(1,0,1)]),(3,[(1,0,2)]),(1,[(1,1,0)])]
def s23_t:Tb:=(s23_C.map (mC true s23_Z),[],[[]],[1,2,4,5,6,8,9,10],[0,3,7,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s23_tp:TP true s23_R s23_T s23_t:=mTP (cG s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM:List Nat:=[2,4,16,32,64,256,512,1024]
def s23_QM:List Nat:=[1,8,128,2048,4096,8192,16384,32768]
def s23_C16:=t16 s23_t.cuts
def s23_K16:=t16 (s23_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s23_cfg:DC true s23_R s23_T s23_E s23_t 20 20 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) s23_PM s23_QM s23_C16 s23_K16:=mDC s23_B s23_tp (by decide +kernel)
def s23_P:List (List Nat):=[[5,8,4,13,16,20,22,7,11,21,10,23,24,25,27,34],[12,29,33,0,1,2,3,6,9,14,15,17,26,28,18,30],[19,31,32,35,36,37,38,39]]
def s23_d_3:List (List Nat):=[[y1,y0,y2,y1s],[y1,y0,y2N,y3],[y1,y2O,y2,y3],[y2P,y0,y2,y3]]
set_option maxHeartbeats 0 in
theorem s23_l_3:LN true s23_T 3 s23_d_3:=lSF (nl:=0) (nx:=[]) (dH s23_P 4 8 [3099179707]) s23_cfg (LN0 true s23_T 2) rfl rfl (by decide +kernel)
def s23_x_3:=t16 s23_d_3
theorem s23_n_3:4=s23_d_3.length:=rfl
def s23_d_4:List (List Nat):=[[y1,y0,y2,y0r,y3],[yP,y1,y0,y2,y3],[y1,y0,y2,y3,yT],[y0M,y1,y0,y2,y3],[y0,y2,yw,y3,y7],[y1,y0,yw,yc,y3],[y0L,y1,y0,y2,y3],[y1,y0,y2,y3,y0O],[y0B,y1,y0,y2,y3],[y1,y0,y2,y7,yH],[y0P,y1,y0,y2,y3],[yE,y1,y0,y2,y3],[yX,y1,y0,y2,y3],[y1,y2,yc,y3,yH],[y1,y0,y2,y3,y0N],[yU,y1,y0,y2,y3],[y1b,y1,y0,y2,y3],[y0p,y1,y0,y2,y3],[y0q,y1,y0,y2,y3],[y1C,y1,y0,y2,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_4:LN true s23_T 4 s23_d_4:=lSF (nl:=4) (nx:=s23_x_3) (dH s23_P 32 38 [0x250bc791bda0221a27202280880b563beb02bf]) s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
def s23_x_4:=t16 s23_d_4
theorem s23_n_4:20=s23_d_4.length:=rfl
def s23_d_5:List (List Nat):=[[y1,y0,yf,y2,y3],[y1,y0,y2,yw,y3],[y1,y0,y2,y3,y7],[y1,y0,y2,yc,y3],[y1,y0,y2,y3,yH],[y1,y0,y2,y3,yz]]
set_option maxHeartbeats 0 in
theorem s23_l_5:LN true s23_T 5 s23_d_5:=lSF (nl:=20) (nx:=s23_x_4) (dH s23_P 119 28 [0x23323e022159106b004c02121e0b14b21353c1221a0b3c204c3b142020e0b60363c40c51b31c62e1b21252c71131e0b7313180b4c8077b60262c9b730030e1b5,0x1b41ca032b32cb3b43cc0e010e11]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_x_5:=t16 s23_d_5
theorem s23_n_5:6=s23_d_5.length:=rfl
def s23_d_6:List (List Nat):=[[y1,y0,y2,y3]]
set_option maxHeartbeats 0 in
theorem s23_l_6:LN true s23_T 6 s23_d_6:=lSF (nl:=6) (nx:=s23_x_5) (dH s23_P 24 27 [0x3543194106401b0310b1300b210]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L:Lw true s23_R s23_T 7:=lSr s23_B s23_l_6 (by decide +kernel)

def s24_T:=7704673114611548
def s24_R:List Nat:=[0,1,2,3,4]
def s24_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s24_B:bOK s24_T s24_R s24_E=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0:SP true s24_R s24_T (168430090,4,[1,3,4],false):=mS (w:=1) s24_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1:SP true s24_R s24_T (16711935,7,[1,4,0,2],false):=mS (w:=0) s24_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2:SP true s24_R s24_T (286331153,4,[2,3,4],false):=mS (w:=0) s24_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_3:SP true s24_R s24_T (16711680,3,[2,1,0],true):=mS (w:=16) s24_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_4:SP true s24_R s24_T (2863289685,5,[1,2,3,0],false):=mEq (src:=0) (dst:=4) s24_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_5:SP true s24_R s24_T (572662306,4,[3,4,2],false):=mS (w:=1) s24_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_6:SP true s24_R s24_T (13369548,3,[2,4,0],true):=mS (w:=2) s24_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_7:SP true s24_R s24_T (13107,3,[3,2,0],false):=mS (w:=0) s24_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_8:SP true s24_R s24_T (252645135,6,[0,1,3,4],false):=mS (w:=0) s24_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_9:SP true s24_R s24_T (84215045,4,[1,3,4],false):=mS (w:=0) s24_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_10:SP true s24_R s24_T (2576980377,7,[0,2,3,4],false):=mEq (src:=0) (dst:=1) s24_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_11:SP true s24_R s24_T (858993459,6,[3,4,2,0],false):=mS (w:=0) s24_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_12:SP true s24_R s24_T (3435934515,7,[0,3,2,1],false):=mEq (src:=1) (dst:=4) s24_B s11_B s11_L (by decide +kernel)
def s24_Z:List SD:=[(168430090,4,[1,3,4],false),(16711935,7,[1,4,0,2],false),(286331153,4,[2,3,4],false),(16711680,3,[2,1,0],true),(2863289685,5,[1,2,3,0],false),(572662306,4,[3,4,2],false),(13369548,3,[2,4,0],true),(13107,3,[3,2,0],false),(252645135,6,[0,1,3,4],false),(84215045,4,[1,3,4],false),(2576980377,7,[0,2,3,4],false),(858993459,6,[3,4,2,0],false),(3435934515,7,[0,3,2,1],false)]
theorem s24_Z_ok:∀ s∈s24_Z,SP true s24_R s24_T s:=by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_12
  exact absurd hs (by simp)
def s24_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(1,0,3),(0,2,4)]),(1,[(1,0,3),(3,2,4)]),(0,[(2,0,2),(1,3,1)]),(2,[(2,0,2),(1,3,1)]),(3,[]),(2,[]),(0,[(1,0,2)]),(1,[(1,2,0),(1,0,1)]),(1,[(2,2,3),(1,3,1)]),(2,[(1,0,2)]),(4,[]),(1,[(3,2,1),(1,4,3)]),(5,[]),(6,[]),(1,[(1,0,1),(3,3,4)]),(7,[]),(0,[(2,0,2)]),(2,[(2,0,2)]),(8,[(2,1,3)]),(9,[]),(1,[(1,3,1),(0,2,4)]),(1,[(1,3,1),(3,2,4)]),(8,[(3,1,3)]),(1,[(1,2,0)]),(1,[(1,2,3)]),(1,[(2,2,3)]),(10,[]),(11,[]),(1,[(0,2,1)]),(1,[(1,2,1)]),(1,[(2,2,1)]),(8,[]),(1,[(3,2,1)]),(1,[(1,0,3)]),(12,[(1,3,2)]),(12,[]),(1,[(1,0,1)]),(1,[(1,3,1)]),(11,[(1,2,1)]),(1,[(3,3,1)]),(1,[])]
def s24_t:Tb:=(s24_C.map (mC true s24_Z),[],[[]],[2,3,4,6,8,9,10,11,12,14,16,17,19,20],[0,1,5,7,13,15,18,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s24_tp:TP true s24_R s24_T s24_t:=mTP (cG s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM:List Nat:=[4,8,16,64,256,512,1024,2048,4096,16384,65536,131072,524288,1048576]
def s24_QM:List Nat:=[1,2,32,128,8192,32768,262144,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s24_C16:=t16 s24_t.cuts
def s24_K16:=t16 (s24_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s24_cfg:DC true s24_R s24_T s24_E s24_t 42 42 262143 14 18 262144 (oL [0x40001000040001,281476050456576,4398063288384,0x40001000040001]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) s24_PM s24_QM s24_C16 s24_K16:=mDC s24_B s24_tp (by decide +kernel)
def s24_P:List (List Nat):=[[0,6,5,1,14,13,16,20,32,2,10,28,12,24,7,40],[41,42,43,9,38,35,44,15,25,34,37,8,45,48,49,26],[27,29,50,60,11,46,47,30,31,33,36,3,4,17,18,21],[23,51,52,39,19,22,53,54,55,56,57,58,59]]
def s24_d_4:List (List Nat):=[[y06,y0,y2,y0Q,y5],[yX,y0,y2,y0Q,y5]]
set_option maxHeartbeats 0 in
theorem s24_l_4:LN true s24_T 4 s24_d_4:=lSF (nl:=0) (nx:=[]) (dH s24_P 0 0 []) s24_cfg (LN0 true s24_T 3) rfl rfl (by decide +kernel)
def s24_x_4:=t16 s24_d_4
theorem s24_n_4:2=s24_d_4.length:=rfl
def s24_d_5:List (List Nat):=[[y06,y0,y2,y1c,y3,y5],[yZ,y06,y0,y2,y3,y5],[yX,y0,y2,y1c,y3,y5],[yZ,yX,y0,y2,y3,y5],[y1,y0,y2,yc,y0Q,y5],[y1,y0,y2,y0Q,y5],[yg,y0s,y0,y2,y3,y5],[yg,yu,y0,y2,y3,y5]]
set_option maxHeartbeats 0 in
theorem s24_l_5:LN true s24_T 5 s24_d_5:=lSF (nl:=2) (nx:=s24_x_4) (dH s24_P 14 23 [0xb630b79b6b7d0d0d1d12e1]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_x_5:=t16 s24_d_5
theorem s24_n_5:8=s24_d_5.length:=rfl
def s24_d_6:List (List Nat):=[[y1,yf,y2,y3,y5,yk],[yd,y1,y0,y3,y5,y6],[y1D,y0,y2,y3,y5,yq],[y1,y0,y2Q,y3,y5],[y06,y0,y2,yc,y3,y5],[yX,y0,y2,yc,y3,y5],[yX,y0,y2,y3,y5],[y1,y0,y2,y1c,yc,y3,y5],[y1,y0,y2,y3,y5,yi],[yZ,y1,y0,y2,yc,y3,y5],[yZ,y1,y0,y2,y3,y5],[yF,y1,y0,y2,y3,y5],[y0s,y0,y2,y3,y5,y6],[y0s,y0,y2,y3,y5],[yu,y0,y2,y3,y5,y6],[yu,y0,y2,y3,y5],[yg,y1,y0,y2,y3,y5,y6],[yg,y1,y0,y2,y3,y5],[yx,y1,y0,y3,y5,y6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_6:LN true s24_T 6 s24_d_6:=lSF (nl:=8) (nx:=s24_x_5) (dH s24_P 362 72 [0x1e2b3b31e1b31e1b3e0c0c0110e0b8a0e0a0e3a0e0b8b8aab8b80011220010c9220020ef50ab1b1ab1b1a5a50e5b1e110110e01010e03314113e1b64b740e233,0x10e09954019e1bb4c140ef409e315150e59e1b6bb104244b3b3aa121020202e142bc23232e0016ca3b7c14242001220e0210120322cb223322d2d2d3d32e14,0x22d910010440223bcbc30220b3b344bcbc662277aa20e122122c222020272e2001e3011021121210e111021d4112122107d407202072e10e22122522c320e120,0x2e20ef6025da55252250e52e11c2c3221001220d54034431001aa4d54422aa220e42e100]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_x_6:=t16 s24_d_6
theorem s24_n_6:19=s24_d_6.length:=rfl
def s24_d_7:List (List Nat):=[[y1,y0,yf,y2,y3,y5],[y1,y0,y2,yw,y3,y5],[yd,y1,y0,y2,y3,y5],[y1D,y1,y0,y2,y3,y5],[y1,y0,y2,y3,y5,yq],[y03,y1,y0,y2,y3,y5],[y2R,y1,y0,y2,y3,y5],[y1,y0,y2,yc,y3,y5],[y1,y0,y2,y3,y5,yk],[y1,y0,y2,y3,y5,y6],[yx,y1,y0,y2,y3,y5]]
set_option maxHeartbeats 0 in
theorem s24_l_7:LN true s24_T 7 s24_d_7:=lSF (nl:=19) (nx:=s24_x_6) (dH s24_P 612 27 [0x10ef2010e411b21e2b61e00e630e010e010e010e7c0b2c0b20ef9010e2515bd15515150e930e070e070e0700bde10e110e010e330e010e010e010ef5010e01,0x1c41e400c40e2b70e0b8c4b8c41e5c51e2b000171100131c61e030e01010010e071010e0bb110e011011c61e4070707066c6c660e9cc0e0bb0e825cc15212250,0x10e250ef002e1030e2cc0101e021e021e000172100232cd21230e01010e220cd110110e1c9011021cd1121221070202072e10e350e010e2c10e280e0ce0e0300,0x10ef20c90e115ce15b115150e7b1ceb1610010e01001011cac5001100cbc230101010010110e234be1b031b0414ba1e008030808334be4be33c3cf4c7d6d74ba,0x3be3be11b611b015152512122511202150141424bf1b0211b0214ba4b0ba2bfbf26226602c7206db2e232bf232bf21170700800b70207070020071dcdd002100,0xdedf08802b9e12d822bad812c721f00f0108b9082008008c888c82e232b9232b90e0610e171616cf6ba618c8863b4b46b4b430e06070e2707060070e08606b4b,0x46b4b46e10808008c80086b4b46]) s24_cfg s24_l_6 s24_n_6 rfl (by decide +kernel)
def s24_x_7:=t16 s24_d_7
theorem s24_n_7:11=s24_d_7.length:=rfl
def s24_d_8:List (List Nat):=[[y1,y0,y2,y3,y5]]
set_option maxHeartbeats 0 in
theorem s24_l_8:LN true s24_T 8 s24_d_8:=lSF (nl:=11) (nx:=s24_x_7) (dH s24_P 42 78 [0xb0b6c5c58b7bb8b2b5b5b2c1cacbc2b0c3b08b2b5b5b0b5b2b0c7b0cfb2b58b28d68d7b2b5b2b5]) s24_cfg s24_l_7 s24_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L:Lw true s24_R s24_T 9:=lSr s24_B s24_l_8 (by decide +kernel)

def s25_T:=0x88fa88fa88fa88fa
def s25_R:List Nat:=[0,1,2,3]
def s25_E:List (Nat×Nat×Nat):=[(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s25_B:bOK s25_T s25_R s25_E=true:=by decide +kernel
def s25_Z:List SD:=[]
theorem s25_Z_ok:∀ s∈s25_Z,SP true s25_R s25_T s:=fun _ h=>by cases h
def s25_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s25_t:Tb:=(s25_C.map (mC true s25_Z),[],[[]],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s25_tp:TP true s25_R s25_T s25_t:=mTP (cG s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM:List Nat:=[2,8,16,32,64,128,2048,32768]
def s25_QM:List Nat:=[1,4,256,512,1024,4096,8192,16384]
def s25_C16:=t16 s25_t.cuts
def s25_K16:=t16 (s25_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s25_cfg:DC true s25_R s25_T s25_E s25_t 0 0 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) s25_PM s25_QM s25_C16 s25_K16:=mDC s25_B s25_tp (by decide +kernel)
def s25_P:List (List Nat):=[]
def s25_d_3:List (List Nat):=[[y1,y0,y2,y3]]
set_option maxHeartbeats 0 in
theorem s25_l_3:LN true s25_T 3 s25_d_3:=lSF (nl:=0) (nx:=[]) (dH s25_P 0 0 []) s25_cfg (LN0 true s25_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L:Lw true s25_R s25_T 4:=lSr s25_B s25_l_3 (by decide +kernel)

def s26_T:=0x2828282828282828
def s26_R:List Nat:=[0,1,2]
def s26_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s26_B:bOK s26_T s26_R s26_E=true:=by decide +kernel
def s26_Z:List SD:=[]
theorem s26_Z_ok:∀ s∈s26_Z,SP true s26_R s26_T s:=fun _ h=>by cases h
def s26_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s26_t:Tb:=(s26_C.map (mC true s26_Z),[],[[]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s26_tp:TP true s26_R s26_T s26_t:=mTP (cG s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM:List Nat:=[8,32]
def s26_QM:List Nat:=[1,2,4,16,64,128]
def s26_C16:=t16 s26_t.cuts
def s26_K16:=t16 (s26_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s26_cfg:DC true s26_R s26_T s26_E s26_t 0 0 63 2 6 64 65 4095 s26_PM s26_QM s26_C16 s26_K16:=mDC s26_B s26_tp (by decide +kernel)
def s26_P:List (List Nat):=[[0,1,2,3]]
def s26_d_1:List (List Nat):=[[yC,y0o],[yd,yt]]
set_option maxHeartbeats 0 in
theorem s26_l_1:LN true s26_T 1 s26_d_1:=lSF (nl:=0) (nx:=[]) (dH s26_P 0 0 []) s26_cfg (LN0 true s26_T 0) rfl rfl (by decide +kernel)
def s26_x_1:=t16 s26_d_1
theorem s26_n_1:2=s26_d_1.length:=rfl
def s26_d_2:List (List Nat):=[[yC,y1,y2],[yt,y1,y2],[y0o,y1,y0],[yd,y1,y0]]
set_option maxHeartbeats 0 in
theorem s26_l_2:LN true s26_T 2 s26_d_2:=lSF (nl:=2) (nx:=s26_x_1) (dH s26_P 4 4 [257]) s26_cfg s26_l_1 s26_n_1 rfl (by decide +kernel)
def s26_x_2:=t16 s26_d_2
theorem s26_n_2:4=s26_d_2.length:=rfl
def s26_d_3:List (List Nat):=[[y1,y0,y2]]
set_option maxHeartbeats 0 in
theorem s26_l_3:LN true s26_T 3 s26_d_3:=lSF (nl:=4) (nx:=s26_x_2) (dH s26_P 4 4 [291]) s26_cfg s26_l_2 s26_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L:Lw true s26_R s26_T 4:=lSr s26_B s26_l_3 (by decide +kernel)

def s27_T:=0xab00ab00ab00ab0
def s27_R:List Nat:=[0,1,2,3]
def s27_E:List (Nat×Nat×Nat):=[(0,6,7),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s27_B:bOK s27_T s27_R s27_E=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0:SP true s27_R s27_T (39321,4,[0,2,3],false):=mEq (src:=0) (dst:=1) s27_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1:SP true s27_R s27_T (13107,4,[0,2,3],false):=mS (w:=0) s27_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2:SP true s27_R s27_T (52428,4,[0,2,3],false):=mS (w:=2) s27_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_3:SP true s27_R s27_T (43605,4,[0,1,2],false):=mEq (src:=0) (dst:=3) s27_B s16_B s16_L (by decide +kernel)
def s27_Z:List SD:=[(39321,4,[0,2,3],false),(13107,4,[0,2,3],false),(52428,4,[0,2,3],false),(43605,4,[0,1,2],false)]
theorem s27_Z_ok:∀ s∈s27_Z,SP true s27_R s27_T s:=by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_3
  exact absurd hs (by simp)
def s27_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[(0,0,1)]),(1,[(1,0,1)]),(3,[]),(1,[(2,0,1)]),(2,[(2,0,1)]),(1,[(0,0,2)]),(2,[(0,0,2)]),(2,[])]
def s27_t:Tb:=(s27_C.map (mC true s27_Z),[],[[]],[4,5,7,9,11],[0,1,2,3,6,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s27_tp:TP true s27_R s27_T s27_t:=mTP (cG s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM:List Nat:=[16,32,128,512,2048]
def s27_QM:List Nat:=[1,2,4,8,64,256,1024,4096,8192,16384,32768]
def s27_C16:=t16 s27_t.cuts
def s27_K16:=t16 (s27_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s27_cfg:DC true s27_R s27_T s27_E s27_t 10 10 2047 5 11 2048 17600780175361 0x7fffffffffffff s27_PM s27_QM s27_C16 s27_K16:=mDC s27_B s27_tp (by decide +kernel)
def s27_P:List (List Nat):=[[1,0,2,4,13,9,10,11,12,3,5,6,7,8,14,15],[16,17,18,19]]
def s27_d_3:List (List Nat):=[[y0B,y1,y0,y2],[y2S,y0,y2,y3],[y0q,y0,y2,y3],[y1E,y0C,y1,y0]]
set_option maxHeartbeats 0 in
theorem s27_l_3:LN true s27_T 3 s27_d_3:=lSF (nl:=0) (nx:=[]) (dH s27_P 0 0 []) s27_cfg (LN0 true s27_T 2) rfl rfl (by decide +kernel)
def s27_x_3:=t16 s27_d_3
theorem s27_n_3:4=s27_d_3.length:=rfl
def s27_d_4:List (List Nat):=[[y0o,y1,y0,y2,y3],[y1,y0,y2,yw,y3],[yd,y1,y0,y2,y3],[y0y,y1,y0,y2,y3],[y1a,y1,y0,y2,y3],[y1,y0,y2,y3,y7],[y1,y0,y2T,y2,y3],[y1,y0,y2,y3,yz],[y1E,y1,y0,y2,y3],[y0C,y1,y0,y2,y3]]
set_option maxHeartbeats 0 in
theorem s27_l_4:LN true s27_T 4 s27_d_4:=lSF (nl:=4) (nx:=s27_x_3) (dH s27_P 34 37 [0x1029123610ab01210b1b22137203802024204]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_x_4:=t16 s27_d_4
theorem s27_n_4:10=s27_d_4.length:=rfl
def s27_d_5:List (List Nat):=[[y1,y0,y2,y3]]
set_option maxHeartbeats 0 in
theorem s27_l_5:LN true s27_T 5 s27_d_5:=lSF (nl:=10) (nx:=s27_x_4) (dH s27_P 25 34 [0x51e06784b3b4330e250050e0b5b6b7b8]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L:Lw true s27_R s27_T 6:=lSr s27_B s27_l_5 (by decide +kernel)

def s28_T:=0xabaf8c00abaf8c
def s28_R:List Nat:=[0,1,2,3,4]
def s28_E:List (Nat×Nat×Nat):=[(0,6,7),(1,0,2),(2,2,6),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s28_B:bOK s28_T s28_R s28_E=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0:SP true s28_R s28_T (286331153,4,[3,4,2],false):=mS (w:=0) s28_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_1:SP true s28_R s28_T (5570645,4,[1,4,2],false):=mS (w:=0) s28_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_2:SP true s28_R s28_T (2694881440,4,[1,3,4],false):=mS (w:=5) s28_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_3:SP true s28_R s28_T (252645135,6,[0,1,3,4],false):=mS (w:=0) s28_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_4:SP true s28_R s28_T (3435973836,4,[4,3,2,0],true):=mS (w:=2) s28_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_5:SP true s28_R s28_T (3435934515,6,[0,2,3,1],false):=mEq (src:=1) (dst:=4) s28_B s27_B s27_L (by decide +kernel)
def s28_Z:List SD:=[(286331153,4,[3,4,2],false),(5570645,4,[1,4,2],false),(2694881440,4,[1,3,4],false),(252645135,6,[0,1,3,4],false),(3435973836,4,[4,3,2,0],true),(3435934515,6,[0,2,3,1],false)]
theorem s28_Z_ok:∀ s∈s28_Z,SP true s28_R s28_T s:=by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_5
  exact absurd hs (by simp)
def s28_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[(1,0,1)]),(3,[(1,1,2)]),(4,[]),(2,[]),(5,[]),(3,[(2,1,2)]),(3,[])]
def s28_t:Tb:=(s28_C.map (mC true s28_Z),[],[[]],[2,3,7,8,9,10,11,13,15,16,17,19,21,23],[0,1,4,5,6,12,14,18,20,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s28_tp:TP true s28_R s28_T s28_t:=mTP (cG s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM:List Nat:=[4,8,128,256,512,1024,2048,8192,32768,65536,131072,524288,2097152,8388608]
def s28_QM:List Nat:=[1,2,16,32,64,4096,16384,262144,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s28_C16:=t16 s28_t.cuts
def s28_K16:=t16 (s28_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s28_cfg:DC true s28_R s28_T s28_E s28_t 9 9 262143 14 18 262144 (oL [0x40001000040001,281476050456576,4398063288384,0x40001000040001]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) s28_PM s28_QM s28_C16 s28_K16:=mDC s28_B s28_tp (by decide +kernel)
def s28_P:List (List Nat):=[[0,1,3,4,2,5,9,11,15,10,7,6,12,13,14,8]]
def s28_d_4:List (List Nat):=[[y0R,y0i,y1,y0,y2],[y0i,y1,y2,y1F,yH],[y0R,y0i,y1,y2,yH]]
set_option maxHeartbeats 0 in
theorem s28_l_4:LN true s28_T 4 s28_d_4:=lSF (nl:=0) (nx:=[]) (dH s28_P 0 0 []) s28_cfg (LN0 true s28_T 3) rfl rfl (by decide +kernel)
def s28_x_4:=t16 s28_d_4
theorem s28_n_4:3=s28_d_4.length:=rfl
def s28_d_5:List (List Nat):=[[y0i,y1,y0,y2,yH,y5],[y0R,y1,y0,y2,y3,y5],[y0i,y1,y2,yH,y5],[y1,y2,y3,y1F,yH,y5],[y0R,y1,y2,y3,yH,y5],[y2U,y1,y0,y2,y3,y5],[y0i,y1,y0,y2,y5,y1G]]
set_option maxHeartbeats 0 in
theorem s28_l_5:LN true s28_T 5 s28_d_5:=lSF (nl:=3) (nx:=s28_x_4) (dH s28_P 24 26 [0x61060e11e197421093017030]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
def s28_x_5:=t16 s28_d_5
theorem s28_n_5:7=s28_d_5.length:=rfl
def s28_d_6:List (List Nat):=[[y1,y0,yw,y3,y5],[y1,y0,y2,y3,yH,y5],[y1,y2,y3,yH,y5],[y18,y1,y2,y3,y5],[y1,y0,y2,y3,y5,yk],[y1,y0,y2,y3,y5,y1G],[y0i,y1,y0,y2,y3,y5]]
set_option maxHeartbeats 0 in
theorem s28_l_6:LN true s28_T 6 s28_d_6:=lSF (nl:=7) (nx:=s28_x_5) (dH s28_P 156 55 [0xe320eb10e41e154541e10ea4020e2101030324240016b039301101100100101010101e2242424240e01e27b13b230e710ef001e1ae11e10e53030e130324241,0x31b300110101e0030324241e08181101100330244281e26171e0811]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
def s28_x_6:=t16 s28_d_6
theorem s28_n_6:7=s28_d_6.length:=rfl
def s28_d_7:List (List Nat):=[[y1,y0,y2,y3,y5]]
set_option maxHeartbeats 0 in
theorem s28_l_7:LN true s28_T 7 s28_d_7:=lSF (nl:=7) (nx:=s28_x_6) (dH s28_P 41 47 [0xe25602b40101050505020970b110b20b0152125251b318]) s28_cfg s28_l_6 s28_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L:Lw true s28_R s28_T 8:=lSr s28_B s28_l_7 (by decide +kernel)

def s29_T:=0xa555e000a555e
def s29_R:List Nat:=[0,1,2,3,4]
def s29_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s29_B:bOK s29_T s29_R s29_E=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0:SP true s29_R s29_T (65535,5,[1,2,3,0],false):=mS (w:=0) s29_B s22_B s22_L (by decide +kernel)
def s29_Z:List SD:=[(65535,5,[1,2,3,0],false)]
theorem s29_Z_ok:∀ s∈s29_Z,SP true s29_R s29_T s:=by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  exact absurd hs (by simp)
def s29_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s29_t:Tb:=(s29_C.map (mC true s29_Z),[],[[]],[1,2,3,4,6,8,10,12,14,17,19],[0,5,7,9,11,13,15,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s29_tp:TP true s29_R s29_T s29_t:=mTP (cG s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM:List Nat:=[2,4,8,16,64,256,1024,4096,16384,131072,524288]
def s29_QM:List Nat:=[1,32,128,512,2048,8192,32768,65536,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s29_C16:=t16 s29_t.cuts
def s29_K16:=t16 (s29_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s29_cfg:DC true s29_R s29_T s29_E s29_t 1 1 2097151 11 21 2097152 (oL [4398048608257,35184388866056,281475110928448,1073742336]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffffff]) s29_PM s29_QM s29_C16 s29_K16:=mDC s29_B s29_tp (by decide +kernel)
def s29_P:List (List Nat):=[[0]]
def s29_d_5:List (List Nat):=[[y1,y0,y2,y3,y5]]
set_option maxHeartbeats 0 in
theorem s29_l_5:LN true s29_T 5 s29_d_5:=lSF (nl:=0) (nx:=[]) (dH s29_P 2 3 [236]) s29_cfg (LN0 true s29_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L:Lw true s29_R s29_T 6:=lSr s29_B s29_l_5 (by decide +kernel)

def s30_T:=0xa55fc000a55fc
def s30_R:List Nat:=[0,1,2,3,4]
def s30_E:List (Nat×Nat×Nat):=[(0,8,9),(1,0,2),(2,0,4),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s30_B:bOK s30_T s30_R s30_E=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0:SP true s30_R s30_T (858993459,7,[0,2,3,4],false):=mS (w:=0) s30_B s11_B s11_L (by decide +kernel)
def s30_Z:List SD:=[(858993459,7,[0,2,3,4],false)]
theorem s30_Z_ok:∀ s∈s30_Z,SP true s30_R s30_T s:=by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s30_t:Tb:=(s30_C.map (mC true s30_Z),[],[[]],[2,3,4,5,6,7,8,10,12,14,17,19],[0,1,9,11,13,15,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s30_tp:TP true s30_R s30_T s30_t:=mTP (cG s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM:List Nat:=[4,8,16,32,64,128,256,1024,4096,16384,131072,524288]
def s30_QM:List Nat:=[1,2,512,2048,8192,32768,65536,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s30_C16:=t16 s30_t.cuts
def s30_K16:=t16 (s30_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s30_cfg:DC true s30_R s30_T s30_E s30_t 1 1 1048575 12 20 1048576 (oL [1099512676353,1099512676353,1099512676353,1099512676353]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s30_PM s30_QM s30_C16 s30_K16:=mDC s30_B s30_tp (by decide +kernel)
def s30_P:List (List Nat):=[[0]]
def s30_d_7:List (List Nat):=[[y1,y0,y2,y3,y5]]
set_option maxHeartbeats 0 in
theorem s30_l_7:LN true s30_T 7 s30_d_7:=lSF (nl:=0) (nx:=[]) (dH s30_P 2 5 [61409]) s30_cfg (LN0 true s30_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L:Lw true s30_R s30_T 8:=lSr s30_B s30_l_7 (by decide +kernel)

def s31_T:=0x7707600077076
def s31_R:List Nat:=[0,1,2,3,4]
def s31_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s31_B:bOK s31_T s31_R s31_E=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0:SP true s31_R s31_T (16711935,7,[0,1,2,4],false):=mS (w:=0) s31_B s23_B s23_L (by decide +kernel)
def s31_Z:List SD:=[(16711935,7,[0,1,2,4],false)]
theorem s31_Z_ok:∀ s∈s31_Z,SP true s31_R s31_T s:=by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  exact absurd hs (by simp)
def s31_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s31_t:Tb:=(s31_C.map (mC true s31_Z),[],[[]],[1,2,4,5,6,12,13,14,16,17,18],[0,3,7,8,9,10,11,15,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s31_tp:TP true s31_R s31_T s31_t:=mTP (cG s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM:List Nat:=[2,4,16,32,64,4096,8192,16384,65536,131072,262144]
def s31_QM:List Nat:=[1,8,128,256,512,1024,2048,32768,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s31_C16:=t16 s31_t.cuts
def s31_K16:=t16 (s31_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s31_cfg:DC true s31_R s31_T s31_E s31_t 1 1 2097151 11 21 2097152 (oL [4398048608257,35184388866056,281475110928448,1073742336]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffffff]) s31_PM s31_QM s31_C16 s31_K16:=mDC s31_B s31_tp (by decide +kernel)
def s31_P:List (List Nat):=[[0]]
def s31_d_7:List (List Nat):=[[y1,y0,y2,y3,y5]]
set_option maxHeartbeats 0 in
theorem s31_l_7:LN true s31_T 7 s31_d_7:=lSF (nl:=0) (nx:=[]) (dH s31_P 2 5 [61313]) s31_cfg (LN0 true s31_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L:Lw true s31_R s31_T 8:=lSr s31_B s31_l_7 (by decide +kernel)

def stop_T:=4785165506914364
def stop_R:List Nat:=[0,1,2,3,4,5]
def stop_E:List (Nat×Nat×Nat):=[(0,10,11),(1,0,2),(2,0,4),(3,2,10),(4,0,16),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B:bOK stop_T stop_R stop_E=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0:SP true stop_R stop_T (0xf0f0f0f0f0f0f0f,8,[1,4,0,3,5],false):=mS (w:=0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1:SP true stop_R stop_T (0x303030303030303,5,[4,0,3,5],false):=mS (w:=0) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2:SP true stop_R stop_T (5570645,4,[2,4,1],false):=mS (w:=0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3:SP true stop_R stop_T (0xf000f000f000f,7,[1,4,0,5],false):=mS (w:=0) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4:SP true stop_R stop_T (2852170240,4,[4,1,2],false):=mS (w:=9) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5:SP true stop_R stop_T (84215045,4,[1,4,3],false):=mS (w:=0) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6:SP true stop_R stop_T (0x5000500050005,4,[5,1,4],false):=mS (w:=0) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7:SP true stop_R stop_T (21845,4,[1,2,3],false):=mS (w:=0) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8:SP true stop_R stop_T (0xcccc3333cccc3333,8,[2,0,3,1,5],false):=mEq (src:=1) (dst:=4) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9:SP true stop_R stop_T (0xffff0000ffff0000,6,[5,1,2,3,0],true):=mS (w:=16) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10:SP true stop_R stop_T (64424509455,3,[1,5,0],false):=mS (w:=0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11:SP true stop_R stop_T (0xc0c00000c0c,3,[5,3,0],true):=mS (w:=2) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12:SP true stop_R stop_T (0x3030000030300000,3,[5,3,0],true):=mS (w:=20) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13:SP true stop_R stop_T (0xf0f00000f0f,5,[1,0,3,5],false):=mS (w:=0) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14:SP true stop_R stop_T (0xffff0000ffff,8,[1,2,0,3,5],false):=mS (w:=0) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15:SP true stop_R stop_T (0xa5a5a5a5a5a5a5a5,8,[5,0,4,3,1],false):=mEq (src:=0) (dst:=2) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16:SP true stop_R stop_T (16711935,6,[0,4,2,1],false):=mS (w:=0) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17:SP true stop_R stop_T (365072220245,4,[5,1,2],false):=mS (w:=0) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18:SP true stop_R stop_T (56294136361779,5,[2,0,3,5],false):=mS (w:=0) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19:SP true stop_R stop_T (0xff000000ff,6,[1,2,5,0],false):=mS (w:=0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20:SP true stop_R stop_T (0xf0000000f0000,3,[5,1,0],true):=mS (w:=16) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21:SP true stop_R stop_T (0xaa55aa55aa55aa55,9,[0,4,5,2,1],false):=mEq (src:=0) (dst:=3) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22:SP true stop_R stop_T (4294967295,8,[0,4,3,2,1],false):=mS (w:=0) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23:SP true stop_R stop_T (0x9999999999999999,6,[0,4,2,5,3],false):=mEq (src:=0) (dst:=1) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24:SP true stop_R stop_T (0xaa000000aa00,4,[1,2,5],false):=mS (w:=9) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25:SP true stop_R stop_T (4294901760,4,[1,2,3,0],true):=mS (w:=16) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26:SP true stop_R stop_T (0xcc33cc33cc33cc33,8,[0,4,2,5,1],false):=mEq (src:=1) (dst:=3) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27:SP true stop_R stop_T (0xff00ff00ff00ff,9,[0,4,5,2,1],false):=mS (w:=0) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28:SP true stop_R stop_T (52982716575792,3,[5,3,0],true):=mS (w:=4) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29:SP true stop_R stop_T (0x303000003030000,3,[5,3,0],true):=mS (w:=16) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30:SP true stop_R stop_T (0xaaaa5555aaaa5555,8,[1,2,0,3,5],false):=mEq (src:=0) (dst:=4) stop_B s31_B s31_L (by decide +kernel)
def stop_Z:List SD:=[(0xf0f0f0f0f0f0f0f,8,[1,4,0,3,5],false),(0x303030303030303,5,[4,0,3,5],false),(5570645,4,[2,4,1],false),(0xf000f000f000f,7,[1,4,0,5],false),(2852170240,4,[4,1,2],false),(84215045,4,[1,4,3],false),(0x5000500050005,4,[5,1,4],false),(21845,4,[1,2,3],false),(0xcccc3333cccc3333,8,[2,0,3,1,5],false),(0xffff0000ffff0000,6,[5,1,2,3,0],true),(64424509455,3,[1,5,0],false),(0xc0c00000c0c,3,[5,3,0],true),(0x3030000030300000,3,[5,3,0],true),(0xf0f00000f0f,5,[1,0,3,5],false),(0xffff0000ffff,8,[1,2,0,3,5],false),(0xa5a5a5a5a5a5a5a5,8,[5,0,4,3,1],false),(16711935,6,[0,4,2,1],false),(365072220245,4,[5,1,2],false),(56294136361779,5,[2,0,3,5],false),(0xff000000ff,6,[1,2,5,0],false),(0xf0000000f0000,3,[5,1,0],true),(0xaa55aa55aa55aa55,9,[0,4,5,2,1],false),(4294967295,8,[0,4,3,2,1],false),(0x9999999999999999,6,[0,4,2,5,3],false),(0xaa000000aa00,4,[1,2,5],false),(4294901760,4,[1,2,3,0],true),(0xcc33cc33cc33cc33,8,[0,4,2,5,1],false),(0xff00ff00ff00ff,9,[0,4,5,2,1],false),(52982716575792,3,[5,3,0],true),(0x303000003030000,3,[5,3,0],true),(0xaaaa5555aaaa5555,8,[1,2,0,3,5],false)]
theorem stop_Z_ok:∀ s∈stop_Z,SP true stop_R stop_T s:=by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_23
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_24
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_25
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_26
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_27
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_28
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_29
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_30
  exact absurd hs (by simp)
def stop_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,2,3),(1,0,1),(3,2,6),(1,7,4)]),(1,[(1,1,2)]),(1,[(3,1,2)]),(2,[(1,0,1)]),(0,[(1,2,3),(1,0,1),(3,2,6)]),(3,[(3,2,0),(1,4,3),(3,2,5)]),(0,[(1,0,1),(3,2,5),(1,6,4)]),(1,[(2,0,3)]),(4,[(1,2,0)]),(4,[(2,0,2)]),(5,[]),(6,[(1,1,0)]),(7,[]),(8,[(1,1,2),(2,1,4),(1,0,4)]),(9,[(1,4,3),(2,4,0)]),(10,[]),(11,[]),(12,[]),(3,[(0,0,1),(1,0,1),(2,5,3)]),(13,[(1,1,2)]),(4,[]),(1,[]),(3,[(3,2,0),(1,4,3)]),(0,[(1,0,1),(3,2,5)]),(3,[(3,2,0),(1,0,1)]),(14,[(1,2,3),(1,0,1)]),(15,[(1,4,0),(1,1,2)]),(3,[(3,2,1),(1,4,0)]),(0,[(1,2,1),(1,0,1)]),(3,[(0,0,1),(1,0,1)]),(14,[(1,0,1),(2,5,4)]),(3,[(3,0,1),(1,2,4)]),(13,[]),(6,[]),(8,[(1,1,2),(1,1,4)]),(8,[(1,1,2),(2,1,4)]),(16,[(1,3,1)]),(16,[(2,3,1)]),(6,[(1,2,0)]),(3,[(2,0,2)]),(16,[(2,3,2),(1,2,1)]),(17,[]),(3,[(2,1,2)]),(0,[(1,2,3),(1,0,1)]),(3,[(1,1,2)]),(4,[(1,1,0)]),(17,[(1,1,0)]),(18,[(1,1,2)]),(8,[(1,1,2),(1,0,4)]),(19,[(3,1,0)]),(9,[(1,4,3)]),(3,[(2,0,1)]),(16,[(1,2,1)]),(20,[]),(21,[(2,4,3),(1,3,1),(0,4,6)]),(21,[(2,4,3),(1,3,1),(3,4,6)]),(21,[(1,4,1),(1,3,1),(3,3,5)]),(8,[(2,1,4),(1,0,4)]),(9,[(2,4,0)]),(21,[(2,4,1),(1,5,3),(1,3,1)]),(21,[(1,3,1),(0,4,5),(1,4,5)]),(3,[(1,0,3),(3,2,4)]),(3,[(1,0,3),(0,0,1)]),(22,[(2,4,3),(1,3,1),(0,4,6)]),(3,[(1,0,3),(3,0,1)]),(22,[(2,4,3),(1,3,1),(3,4,6)]),(13,[(2,0,3)]),(3,[(2,0,3),(3,0,1)]),(3,[(1,1,3),(3,2,4)]),(3,[(1,1,3),(3,0,4)]),(3,[(1,2,1),(3,0,1)]),(3,[(1,2,1),(3,0,4)]),(3,[(3,2,1),(1,4,3)]),(3,[(0,0,1),(1,1,3)]),(22,[(1,4,1),(1,3,1),(3,3,5)]),(3,[(2,0,1),(1,4,3)]),(22,[(2,4,1),(1,5,3),(1,3,1)]),(3,[(0,0,1),(1,4,3)]),(22,[(1,3,1),(0,4,5),(1,4,5)]),(18,[(2,0,3)]),(3,[(1,0,1),(2,4,3)]),(3,[(2,0,1),(2,1,3)]),(3,[(2,1,3),(1,4,0)]),(15,[(1,1,2)]),(19,[]),(21,[(0,0,4),(1,0,4),(3,5,6)]),(23,[]),(3,[(1,2,0)]),(15,[(1,1,4),(1,1,2)]),(24,[]),(9,[]),(21,[(2,4,3),(1,3,1)]),(25,[]),(22,[]),(18,[]),(14,[(1,2,3)]),(15,[(1,4,0)]),(15,[(1,1,2),(3,1,5)]),(3,[(0,0,1)]),(14,[(1,0,1)]),(3,[(1,0,1)]),(3,[(3,0,1)]),(14,[(1,1,4)]),(22,[(3,0,2)]),(16,[]),(2,[]),(3,[(3,2,3)]),(26,[(2,0,4)]),(8,[(1,1,2)]),(22,[(1,0,2)]),(3,[(1,2,3)]),(8,[(1,1,4)]),(21,[(1,4,3),(2,4,3)]),(21,[(1,4,3),(1,5,1)]),(21,[(1,4,3),(2,5,1)]),(21,[(2,4,3),(1,5,1)]),(21,[(1,4,1),(1,3,1)]),(8,[(2,1,4)]),(21,[(1,4,1),(3,3,5)]),(21,[(2,4,1),(1,5,3)]),(21,[(2,4,1),(1,3,1)]),(21,[(2,0,2),(1,4,2)]),(21,[(1,3,1),(0,4,5)]),(21,[(1,3,1),(3,4,5)]),(21,[(1,3,1),(1,4,5)]),(21,[(1,3,1),(2,4,5)]),(3,[(1,0,3)]),(22,[(1,4,3),(2,4,3)]),(14,[(2,0,1),(1,1,4)]),(22,[(2,4,3),(1,3,1)]),(3,[(2,0,3)]),(3,[(1,1,3)]),(3,[(2,1,3)]),(8,[(1,0,4)]),(22,[(1,4,1),(3,3,5)]),(22,[(2,4,1),(1,5,3)]),(21,[(1,4,2),(2,4,2)]),(21,[(1,4,2),(0,0,5),(2,4,2)]),(21,[(1,4,2),(3,0,5),(2,4,2)]),(21,[(1,4,2),(3,0,5),(1,1,5)]),(21,[(1,4,2),(3,0,5),(3,1,5)]),(22,[(1,3,1),(0,4,5)]),(22,[(1,3,1),(3,4,5)]),(3,[(3,0,1),(1,4,3)]),(3,[(3,2,1),(1,0,1)]),(3,[(0,0,3)]),(27,[(1,1,2),(3,4,5),(1,6,3)]),(27,[(0,0,4),(1,5,1)]),(21,[]),(8,[]),(27,[(0,0,4),(1,0,4)]),(27,[(2,0,4)]),(21,[(1,4,2)]),(14,[(1,0,4)]),(21,[(1,3,1)]),(21,[(3,3,1)]),(15,[(1,1,4)]),(27,[(2,0,4),(3,0,4)]),(27,[(0,0,4)]),(21,[(1,4,3)]),(21,[(2,4,3)]),(21,[(1,4,1)]),(21,[(2,4,1)]),(21,[(2,4,2)]),(27,[(3,0,4),(1,5,2)]),(22,[(1,3,1)]),(22,[(3,3,1)]),(26,[]),(28,[]),(14,[]),(27,[(2,0,3),(1,3,1)]),(0,[(1,2,3)]),(27,[(3,0,4)]),(27,[(1,0,4)]),(29,[]),(27,[(1,0,1),(1,4,1)]),(27,[(2,0,2),(1,4,2)]),(30,[]),(27,[(1,4,3),(2,4,3)]),(22,[(1,4,3)]),(22,[(2,4,3)]),(27,[(2,4,3),(1,3,1)]),(27,[(2,4,3),(1,3,2)]),(27,[(1,4,1),(1,4,2)]),(22,[(1,4,1)]),(27,[(1,4,1),(1,5,2)]),(27,[(1,4,1),(2,5,2)]),(27,[(2,4,1),(1,5,2)]),(22,[(2,4,1)]),(27,[(2,4,1),(1,4,2)]),(27,[(2,4,1),(1,1,2)]),(8,[(3,3,4)]),(27,[(1,4,2),(0,0,5)]),(27,[(1,4,2),(3,0,5)]),(27,[(1,4,2),(2,4,2)]),(27,[(1,4,2),(1,1,5)]),(27,[(1,4,2),(3,1,5)]),(27,[(2,4,2),(1,5,1)]),(27,[(1,3,1),(1,3,2)]),(27,[(1,3,2),(3,1,5)]),(27,[(1,1,2),(0,0,5)]),(27,[(1,1,2),(3,0,5)]),(27,[(1,1,2),(3,4,5)]),(15,[]),(0,[]),(27,[(1,0,3)]),(27,[(2,0,3)]),(27,[(1,0,1)]),(27,[(2,0,1)]),(27,[(1,0,2)]),(27,[(2,0,2)]),(27,[(1,4,3)]),(27,[(2,4,3)]),(27,[(1,4,1)]),(27,[(2,4,1)]),(27,[(1,4,2)]),(27,[(2,4,2)]),(27,[(1,3,1)]),(27,[(3,3,1)]),(27,[(1,3,2)]),(27,[(1,1,2)]),(27,[])]
def stop_t:Tb:=(stop_C.map (mC true stop_Z),[],[[]],[2,3,4,5,11,13,16,17,19,20,21,25,27,29,32,34,36,48,52],[0,1,6,7,8,9,10,12,14,15,18,22,23,24,26,28,30,31,33,35,37,38,39,40,41,42,43,44,45,46,47,49,50,51,53,54,55,56,57,58,59,60,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp:TP true stop_R stop_T stop_t:=mTP (cG stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM:List Nat:=[4,8,16,32,2048,8192,65536,131072,524288,1048576,2097152,33554432,134217728,536870912,4294967296,17179869184,68719476736,281474976710656,4503599627370496]
def stop_QM:List Nat:=[1,2,64,128,256,512,1024,4096,16384,32768,262144,4194304,8388608,16777216,67108864,268435456,1073741824,2147483648,8589934592,34359738368,137438953472,274877906944,549755813888,1099511627776,2199023255552,4398046511104,8796093022208,17592186044416,35184372088832,70368744177664,0x800000000000,562949953421312,0x4000000000000,0x8000000000000,9007199254740992,0x40000000000000,0x80000000000000,72057594037927936,0x200000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def stop_C16:=t16 stop_t.cuts
def stop_K16:=t16 (stop_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem stop_cfg:DC true stop_R stop_T stop_E stop_t 222 222 35184372088831 19 45 35184372088832 (oL [35184372088833,1073741824,32768,35184372088833,1073741824,32768,35184372088833,1073741824,32768,35184372088833,1073741824,32768,35184372088833,1073741824]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) stop_PM stop_QM stop_C16 stop_K16:=mDC stop_B stop_tp (by decide +kernel)
def stop_P:List (List Nat):=[[10,3,8,12,1,16,17,20,21,15,33,9,32,39,90,89],[22,11,93,41,94,84,126,47,19,7,50,87,5,51,204,100],[58,14,24,92,165,2,169,45,61,105,36,109,44,95,131,43],[52,104,37,148,171,80,149,129,102,180,25,130,153,53,6,83],[141,151,238,99,101,240,242,40,67,177,203,241,322,132,188,223],[235,239,257,368,98,222,231,237,260,38,225,226,233,243,281,298],[315,66,108,154,179,227,234,245,30,256,272,323,324,328,361,142],[217,232,236,244,251,34,254,258,265,267,276,277,282,303,306,308],[42,312,46,327,337,349,353,366,367,230,224,252,264,271,274,278],[279,283,284,286,288,291,292,295,296,300,307,313,326,333,336,341],[342,344,345,346,348,350,355,357,365,370,374,91,409,494,198,246],[250,253,255,261,262,263,266,35,275,280,285,287,293,301,304,310],[311,314,316,317,325,329,332,335,343,347,352,356,358,364,75,373],[375,378,382,390,454,480,117,215,4,229,228,248,259,268,269,270],[273,289,290,297,299,302,305,309,320,321,331,334,338,340,354,359],[64,362,372,385,388,396,399,416,426,429,431,111,578,582,166,181],[184,219,0,247,29,249,294,319,339,351,63]]
def stop_d_3:List (List Nat):=[[y0,y7,y6,y1H]]
set_option maxHeartbeats 0 in
theorem stop_l_3:LN true stop_T 3 stop_d_3:=lSF (nl:=0) (nx:=[]) (dH stop_P 0 0 []) stop_cfg (LN0 true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3:=t16 stop_d_3
theorem stop_n_3:1=stop_d_3.length:=rfl
def stop_d_4:List (List Nat):=[[y0,y7,y6,yJ,y08],[yu,y0,y7,y6,yJ],[y0,y1I,y7,y6,y4],[yK,y0,y7,y6,yL],[yu,yK,y7,yi,y4],[y1,y04,y3,y6,yJ],[y1,y0,y3,y6,y1H],[y1,y2V,y0,y3,y6],[yB,y1,ye,y3,y05],[yB,ye,y2,y7,yh],[y8,ye,y7,y6,yn],[y8,yg,y7,y6,yn],[y8,y9,yN,y7,y5],[y8,y9,ye,y7,yr],[y8,y9,yN,y7,y6],[y8,y0,y7,y6,y09],[y8,y0,y7,y6,y0a],[y8,yj,yg,y7,y5],[y8,yj,ye,y7,y6],[y8,yj,yg,y7,y6],[y8,ye,y7,yi,yb],[y9,y0,y7,y6,y0t],[y0,y7,y6,y0S,y1J],[yB,y1,ye,y7,yb]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4:LN true stop_T 4 stop_d_4:=lSF (nl:=1) (nx:=stop_x_3) (dH stop_P 2 5 [1034209]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4:=t16 stop_d_4
theorem stop_n_4:24=stop_d_4.length:=rfl
def stop_d_5_0:List (List Nat):=[[y0,y2,y7,y5,yJ,y08],[y1,y0,y7,y6,yJ],[yu,yK,y0,y7,y6,y4],[y1,yK,y7,y6,yi,y4],[yv,y1,y0,y3,y6,yJ],[y1,y0,y3,y6,yJ,y08],[yD,y1,y0,y3,y6,yJ],[yu,y1,y0,y3,y6,yJ],[y1,y0,y3,y2W,y6,yJ],[y2X,y1,y0,y3,y6,yJ],[y1,y0,y1I,y3,y6,y4],[y1,yK,y0b,y3,y6,y4],[y1,yK,y0,y3,y6,yL],[yu,y1,yK,y3,yi,y4],[yB,y1,yK,y3,y6,y4],[y1,yK,y04,y3,y6,y4],[y1,ye,y3,yi,y4,y05],[yB,y1,y0,y3,y6,y05],[yd,y0,y0b,y7,y6,y4],[yd,y0,y7,y6,yL],[yd,yu,y0,y7,yi,y4],[yd,y1,ye,y7,yi,y4],[y1d,y1,y0,y7,y6,y4],[y1d,y1,y3,y6,y4,ya],[y1,y0,y2Y,y6,y4],[y1,y0,y2Z,y3,y6,y4],[yB,yd,y1,ye,y3,y4],[y30,y1,y0,y3,y6,y4],[yB,y0,y2,y7,y5,yh],[y9,ye,y7,y6,y4,yh],[y9,yg,y7,y6,y4,yh],[yF,y0,y7,y6,y4,yh],[y0,yO,y7,y6,y4,yh],[ye,y2,y7,yi,y4,yh],[yB,y0,y2,y7,y6,yh],[y8,y9,y0,y7,y5,yA],[y8,yj,y0,yc,y7,y5],[y8,y0,y2,y7,y5,y0T],[y8,yj,y0,y7,y5,yA],[y8,y0,y7,y5,y00,yb],[y8,y9,y0,y7,y6,yn],[y8,y0,y7,y5,y6,yn],[y8,y0,y7,y6,yn],[y8,y9,y0,y7,y6,ya],[y8,y9,y0,y7,y6,yl],[y8,y9,y0,y7,y5,yr],[y8,y9,ye,y7,y6,y4],[y8,y9,yg,y7,y6,y4],[y8,y9,y0,y7,y6,yr],[y8,yF,y0,y7,y6,y4],[y8,y0,y7,yk,y6,yb],[y8,y0,y2,y7,y5,y09],[y8,yF,y0,y7,y5,yb],[y8,y0U,y0,y2,y7,y5],[y8,y0,yO,y7,y6,y4],[y8,y0,y2,y7,y5,y0a],[y8,y0,y2,yO,y7,yl],[y8,y0,y2,y7,y6,yQ],[y8,y0V,y0,y2,y7,y5],[y8,ym,y0,y7,y6,yb],[y8,ye,y2,y7,y5,ya],[y8,yg,y2,y7,y5,ya],[y8,yj,y0,y7,y5,y6],[y8,ye,y2,y7,y6,ya]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0:LN true stop_T 5 stop_d_5_0:=lSF (nl:=24) (nx:=stop_x_4) (dH stop_P 94 75 [0xf1a44ca11f14f1a1f9df1ff14f20f2014f2af1a1c1f03f9ef14f2a44f9df031f1ff03f20bebef2af4ef4ef9d1f1f1121f204ca4caca2ca2b0224bef4ef1bf1b1,0xb6f36f2103f2bf36f15f213f15f37f1cfd00d0f1c1c6f07f07b0f07f072c61f16f162f0ac6]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1:List (List Nat):=[[y8,yg,y2,y7,y6,ya],[y8,yj,y0,y7,y6,ya],[y8,yj,y0,y7,y6],[y8,y0,y2,y0W,y7,y5],[y8,y0,y2,y7,y5,yR],[y8,ye,y0,y7,y5,yb],[y8,ye,y0,y2,y7,yl],[y8,y0,y2,y7,y5,y0c],[y8,yN,y0,y2,y7,y5],[y8,y0,y2,y7,y6,yR],[y8,ye,y2,y7,yi,y4],[y8,ye,y0,y7,y6,yb],[y8,ye,y0,y2,y7,yr],[y8,y0,y7,y6,yi,yb],[y8,y0,y2,y7,y6,y0d],[y8,yG,y0,y7,y6,yb],[y8,y0,y2,y7,y6,y0c],[y8,yg,y0,y7,y6,yb],[y8,yN,y0,y2,y7,y6],[y0,y2,yc,y7,y5,y0t],[y1,ye,y7,y6,y4,yn],[yg,y1,y7,y6,y4,yn],[y01,yg,y1,y7,y6,y4],[y9,yN,y1,y7,y5,y4],[y9,y0j,y0,y7,y6,y4],[y9,yg,y1,y7,yM,y4],[y9,y0D,y1,y7,y6,y4],[y1K,y1,y0,y7,y6,y4],[y9,y1,y0,y7,y6,yL],[y9,y1,ye,y7,y4,yr],[y9,yg,y1,y7,y0X,y4],[y9,y1L,y1,y7,y6,y4],[y31,y1,y0,y7,y6,y4],[y9,y1,y0,y7,y6,y1M],[y9,yN,y1,y7,y6,y4],[y1,y0,y7,y6,y4,y09],[y1,y0,y7,y6,y4,y0a],[y1,y0,y7,y6,yQ,yb],[y1,ye,y7,y5,ya,yb],[yj,yg,y1,y7,y5,y4],[y1,ye,y7,y6,ya,yb],[yj,y1,ye,y7,y6,y4],[yg,y1,y7,y6,ya,yb],[yj,yg,y1,y7,y6,y4],[y0,y2,y7,y5,y0S,y1J],[y1,y0,y7,y6,y0S],[y1,y1e,y7,y6,yi,y4],[yE,y1,ye,y7,yi,y4],[y32,y1,y0,y7,y6,y4],[yE,y1,y0,y1N,y6,y4],[y1,y0,y7,y6,yR,yb],[y1,ye,y7,yi,y4,yb],[yB,y1,ye,y2,y7,y4],[y0,y2,y7,y6,y0t],[yB,y1,y0,y7,y6,yb],[y1,y0,y7,y6,y0d,yb],[yv,yG,y1,y0,y7,yb],[y1,y0,y04,y7,y6,yb],[yV,y1,y0,y3,y6,yn],[yB,y1,ye,y2,y3,yh],[y8,y0u,y0,y3,y6,yn],[y8,y1,ye,y3,y6,yn],[y8,yg,y1,y3,y6,yn],[y8,y9,yN,y1,y3,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1:LN true stop_T 5 stop_d_5_1:=lSF (nl:=24) (nx:=stop_x_4) (dH stop_P 81 41 [0x1f100b6f0af10c620fd00d2c630f2b3f0bc621f0b2f15c612f0bf07f07133031f37f36f21f2bf221f159f37f1cf072f162f0af10f38ca1f38114e2f0bf2cf1bf,0x2cfc7f22fc72fc7c62fc7221f2c11f1bf36f21f2b]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2:List (List Nat):=[[y8,y9,y1,ye,y3,yr],[y8,y9,yN,y1,y3,y6],[y8,y1,y0,y3,y6,y09],[y8,y1,y0,y3,y6,y0a],[y8,yj,yg,y1,y3,y5],[y8,yj,y1,ye,y3,y6],[y8,yj,yg,y1,y3,y6],[y8,y1,ye,y3,yi,yb],[yg,y1,y3,yM,y4,yn],[y0E,y1,y0,y3,y6,yn],[y33,y1,y0,y3,y6,y4],[y01,y1,y0,y3,y6,yL],[y9,y1,y0,y3,y6,y0t],[y34,y1,y0,y3,y6,y4],[y35,y1,y0,y3,y6,yL],[y1,y0k,y6,ya,yb],[yS,y1,ye,y3,y6,ya],[yg,yS,y1,y3,y6,ya],[y1O,y1,y0,y3,y6,ya],[y1,y36,y0,y3,y6,yL],[yB,yu,y1,y0,y3,yb],[yS,y1,y0,y3,y6,yR],[yS,y1,ye,y3,yi,y4],[yB,y1,ye,y3,yb],[y37,y1,y0,y3,y6,y4],[yS,y1,y0,y3,y6,y0d]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2:LN true stop_T 5 stop_d_5_2:=lSF (nl:=24) (nx:=stop_x_4) (dH stop_P 29 59 [0xf15f37f1cf07f16f0af10f0bf2212e1552b05426414bebef2cfd012bebe]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5:List (List Nat):=(stop_d_5_0 ++ (stop_d_5_1 ++ stop_d_5_2))
theorem stop_l_5:LN true stop_T 5 stop_d_5:=(LNa stop_l_5_0 (LNa stop_l_5_1 stop_l_5_2))
def stop_x_5:=t16 stop_d_5
set_option maxHeartbeats 0 in
theorem stop_n_5:154=stop_d_5.length:=by decide +kernel
def stop_d_6_0:List (List Nat):=[[y1,y0,y1P,y0A,y4],[y0F,y0,y2,y7,y5,y4],[yd,y0,yf,y7,y6,y4],[yd,yf,y3,y6,y4,ya],[yp,yd,yf,y3,y6,y4],[yP,y1,y0,yc,y7,y5,y4],[y9,y1,y0,yf,y7,y6,y4],[yP,y1,y0,y7,y6,y4],[yI,y9,y1,y0,y3,y6,y4],[yI,y9,y1,y0,y3,y5,yb],[yI,ym,y1,y0,y2,y3,yl],[y1,yf,y3,y6,ya,yb],[y1,y0,y3,y6,y4,y1Q],[y1R,y1,y0,y3,y6,y4],[y1S,y1,y0,y3,y6,y4],[yI,y1,y0,y3,y5,y6,yb],[yI,y1,y0,y2,y3,y6,yl],[yI,y1,y0,y2,y3,y5,yr],[yI,y1,y0,y3,y6,yb],[yI,y1,y0,y2,y3,y6,yr],[y1,y0,y1T,y2,y3,y5,y4],[y1,y0,y1T,y2,y3,y6,y4],[yt,y0,y2,y7,y5,yy],[y1,y0,y0f,y7,y6,y4],[y1,y0,y3,y6,y4,y0Y],[yv,y1,y0,y0f,y3,y6,y4],[yv,y1,y0,y2,y3,y5,yy],[y1,y0,y3,y6,yy,yb],[yv,y1,y0,y2,y3,y6,yy],[yd,y1,y0,y3,y6,yy],[y1,y0,y2,y7,y6,yy],[y1U,y1,y0,y2,y3,y5,yy],[y1,y0,y3,y6,yy,y0Y],[y1U,y1,y0,y2,y3,y6,yy],[yo,y1,y3,y6,ya,yb],[yj,yo,y1,y3,y6,y4,ya],[y0v,y1,y0,y2,y3,y5,yQ],[y1,y0,y2,y7,y5,yJ],[y1,yK,y0,y7,y6,y4],[y1,y0,y3,y6,y4,yJ],[y1,y0,y2,y3,y5,yJ,y08],[yD,y1,y0,y2,y3,y5,yJ],[y1,y0,y3,y6,yJ],[y1,yK,y3,y6,y4,ya],[yu,y1,yK,y0,y3,y6,y4],[y1,yK,y3,y6,yi,y4],[yv,y1,yK,y0,y3,y6,y4],[y1,ye,y0,y3,y6,y4,y05],[y1,y0,y3,y6,yi,y4,y05],[yG,y1,y0,y3,y6,y4,y05],[yg,y1,y0,y3,y6,y4,y05],[yd,yu,y0,y7,y6,y4],[yd,y1,ye,y0,y7,y6,y4],[yd,y1,y0,y7,y6,yi,y4],[yG,yd,y1,y0,y7,y6,y4],[yd,yg,y1,y0,y7,y6,y4],[yd,y0Z,y0,y3,y6,y4],[y1,y0,y10,y3,y6,y4,ya],[y1,y0,y10,y3,y6,y4],[yd,y1,ye,y3,y6,y4,ya],[yd,yg,y1,y3,y6,y4,ya],[yd,y0G,y0,y3,y6,y4],[yd,y1,y0,y0b,y3,y6,y4],[yd,y1,y0,y3,y6,yL]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0:LN true stop_T 6 stop_d_6_0:=lSF (nl:=154) (nx:=stop_x_5) (dH stop_P 540 81 [0x41141eb464641414141ea41004104e41e9bd21e021e2552121e05115144116244014e01132e44052e31012112252200112022052e114e0322511443252e05214,0xe032e53211219242e1364324cab6704e21ca202e04e0143242e111624426234e03be644221e101442923224e03464e11e022121e124e01cac102e04e01432442,0xe111624426234e0362e25112e000221e104404e0cac1f1a043f144e11414414ca11f4f114e014bd41f144e01f1f4141e54841441e26f2019944f1a1f2ac1f9f4,0x81411f1411b5161f9e1f2a1f9f484146464841161b51b51b5f4e6f1b651e45581e06644fd0174f214f2b11f4ff9ef1556f1fc76f1511498496e2c7446f3749f1,0xc41bef20be212144f07f071f16122161121f4f1e1f0a21e121f1011f0bbd1e144ca2121f22f1fc7df12f0b12f2221214caf3819bd12bd4e123110251815141e1,0x5114499fd01a184156226f2c56214e11e392f214fd017212f0afd01b1e0f2b1e022121e0f101e0212]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1:List (List Nat):=[[yd,yu,y1,y0,y3,yi,y4],[yd,y0,y0b,y3,y6,y4],[yd,y0,y1V,y3,y6,y4],[yd,y1,y0,y0k,y6,y4],[yd,y1,y0,y3,y6,y4,yR],[yd,y1,ye,y3,yi,y4],[y1,y0,y1W,y3,y6,y4],[yd,y0j,y0,y3,y6,y4],[yB,yd,y1,y0,y3,y6,y4],[y1X,y1,y0,y3,y6,y4],[yd,y1Y,y0,y3,y6,y4],[yd,y1,y0,y3,y6,y4,y0d],[yv,yG,yd,y1,y0,y3,y4],[y1d,y1,y0,y3,y6,y4],[y1,y0,y1Z,y3,y6,y4],[yd,y1f,y0,y3,y6,y4],[yd,y1,y0,y04,y3,y6,y4],[y9,y1,y0,y7,yq,y6,y4],[yF,y1,y0,y2,y7,yq,y4],[yg,y1,y0,y2,y7,yq,y4],[y9,y0,yc,y7,y5,y4,yh],[y0,y2,y7,y5,yi,y4,yh],[yZ,y0,y2,y7,y5,y4,yh],[y0,y2,y7,y5,y00,y4,yh],[y9,y0,y7,y5,y6,y4,yh],[y9,y0,y7,y6,y4,yh],[y0,y2,y7,yk,y6,y4,yh],[yF,y0,y2,y7,y5,y4,yh],[y0,y2,yO,y7,y5,y4,yh],[ym,y0,y2,y7,y6,y4,yh],[ye,y0,y2,y7,y5,y4,yh],[yg,y0,y2,y7,y5,y4,yh],[ye,y0,y2,y7,y6,y4,yh],[y0,y2,y7,y6,yi,y4,yh],[yG,y0,y2,y7,y6,y4,yh],[yg,y0,y2,y7,y6,y4,yh],[y8,y9,y0,yc,y7,y5,y4],[y8,y0,y2,yc,y7,y5,ya],[y8,y0,y2,y7,y5,yi,y4],[y8,yZ,y0,y2,y7,y5,y4],[y8,y0,y2,yc,y7,y5,yA],[y8,y0,y2,y7,y5,yA],[y8,y0,y2,yc,y7,y5,yl],[y8,y0,y2,y7,y5,y00,y4],[y8,y9,y0,y2,y7,y5,yn],[y8,y0,y2,y7,y5,yn],[y8,y9,y0,y2,y7,y5,ya],[y8,y9,y0,y7,y5,y6,y4],[y8,y9,y0,y7,y6,y4],[y8,y9,y0,y7,y5,yb],[y8,y9,y0,y2,y7,y5,yl],[y8,y0,y2,y7,y5,yk,ya],[y8,y0,y2,y7,yk,y6,y4],[y8,yF,y0,y2,y7,y5,y4],[y8,y0,y2,y7,y5,yk,yb],[y8,y0,y2,y7,y5,yW],[y8,y0,y2,yO,y7,y5,y4],[y8,y0,y2,y7,y5,yQ],[y8,ym,y0,y2,y7,y5,ya],[y8,ym,y0,y2,y7,y6,y4],[y8,ym,y0,y2,y7,y5,yb],[y8,ym,y0,y2,y7,yl],[y8,y0,y2,y7,y5,y6,ya],[y8,y0,y2,y7,y6,ya]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1:LN true stop_T 6 stop_d_6_1:=lSF (nl:=154) (nx:=stop_x_5) (dH stop_P 462 89 [0xfd01cf15f0b15656e02e199114e12692e011662e192e04e12262f7492e152292662e161fc84e066486e1f076e0f22fc96e4fa0254122441122522652112212f3,0x7f2df16fa014e0112e155224e1261e186212be61194e0946fca55f38fd01f9966f2c641e2441e22161e1521121f1c125b114334311f7512330011330011f39f5,0xa0b500f3a0f760b0f76f3bb0f3b0210f3a300321f39f77f77f761f2e12f3b30f501f17f3c0112c61fa11c60f17f3c10b6220f170e2f1d22c6c63c6c63f78c6,0x11f79f170b622010f7af510e122c6c60f3df1733f7af7b0f3e110a0e11133f790f5100fa2fa3f3d0a0fa40220a0022f78fd00d1f170e1f1700f3e03c6c63f7bf,0x3ec631f7c0f52f2f0c61b0fa51f52f53f2f0f53c603cf33223c633c63c6f7dc63223c6f3fb0f401f543d72201f553f40f7e223e0c6f3f0f551f23c60fd00df40,0xf23c6223d733f54c6221c63003c633c63f41f563f57c6e122110b6220f3d22f7ff581e1030e0f80f5922c6c6]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2:List (List Nat):=[[y8,yx,y0,y2,y7,ya],[y8,y0,y2,y7,y5,ya,yA],[y8,yj,y0,y2,y7,y5,ya],[y8,yj,y0,y2,y7,y5],[y8,y0,y2,y7,y5,ya,yW],[y8,y02,y0,y2,y7,y5,ya],[y8,y02,y0,y2,y7,y5],[y8,ye,y0,y2,y7,y5,y4],[y8,yg,y0,y2,y7,y5,y4],[y8,y0,y7,y5,y6,yb],[y8,y0,y2,y7,y6,yl],[y8,y0,y2,y7,y5,yr],[y8,ye,y0,y2,y7,y6,y4],[y8,y0,y2,y7,y6,yi,y4],[y8,yG,y0,y2,y7,y6,y4],[y8,yg,y0,y2,y7,y6,y4],[y8,y0,y7,y6,yb],[y8,y0,y2,y7,y6,yr],[y9,y1,y0,y7,y5,y4,yA],[y1g,y1,y0,yc,y7,y5,y4],[yj,y1,y0,yc,y7,y5,y4],[y0j,y0,y2,yc,y7,y5,y4],[yB,y1,y0,y2,y7,y5,y4],[y1,y0,y2,y7,y5,y4,y0T],[yj,y1,y0,y7,y5,y4,yA],[y9,y1,y0w,y0,y7,y6,y4],[y9,y1,y0,y7,y20,y6,y4],[y1,y0,y7,y5,y00,y4,yb],[y9,y1,y0,y7,y6,y4,yn],[y9,y1,y0,y7,y5,yn,yb],[y1,y0,y7,y5,y6,y4,yn],[y1,y0,y7,y6,y4,yn],[y01,y1,y0,y7,y6,y4],[y9,y1,y0,y7,yT,y6,y4],[y9,y1,y0,y7,y6,y4,ya],[y9,y1,y0,y7,y5,ya,yb],[y9,y1,y0,y7,y6,y0e,y4],[y9,y1,y0,y7,y6,y4,yl],[y9,y1,y0,y7,y5,y4,yr],[yv,y9,y1,y0,y7,y5,y4],[y9,y1,y0,y7,y6,yi,y4],[y9,y1,y0,y21,y7,y6,y4],[y9,y1,y0,y7,y6,yM,y4],[y9,yu,y1,y0,y7,y6,y4],[y9,y1,ye,y7,y6,y4],[y9,yg,y1,y0,y7,y6,y4],[y9,yg,y1,y7,y6,y4],[y9,y1,y0,y7,y6,y0X,y4],[y11,y9,y1,y0,y7,y6,y4],[y9,y1,y0,y7,y6,y4,y0x],[y9,y1,y0,y7,y6,y4,yr],[yv,y9,y1,y0,y7,y6,y4],[y1,y0,y2,yT,y22,y4],[yE,y1,y0,yT,y6,y4],[y1g,y1,y0,y7,y6,y4],[y1,y0,y23,y7,y6,y4],[y1,y0,y2,y7,y6,y24],[yF,y1,y0,y7,y6,y4],[y1,y0,y7,yk,y6,y4,yb],[y0H,y1,y0,y2,y7,y6,y4],[y1,y0,y2,y7,y5,y4,y09],[yF,y1,y0,y7,y5,y4,yb],[yF,y1,y0,y2,y7,y0e,y4],[y0U,y1,y0,y2,y7,y5,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2:LN true stop_T 6 stop_d_6_2:=lSF (nl:=154) (nx:=stop_x_5) (dH stop_P 459 6 [0xb0b00b6b0b03033b0e100b0b000f1df80f1d220b601f1d022c6c6f3c00f57f590033c6c6223d701fa6c622c63c63c63210fa71f7cf41f5af5b30f811f560a121,0x2e03f2ff233f5afd00d1212e00e41e00f1e2e10f7bf5bc6c6311030e0332e100110f1e2e10f3e3c6c6fcb0e032e10e0321f5c1fa2f5df7ffa8f2412f5df52fa9,0xc61f3ff5e1f82c630faa1fa3f58f42121210a121212121221fa8fa9f82f420e1121212120e01e00f1e2e10fa4f24c6c6f8311030332e11e0f1744f3cfab12f75,0xfa14f1d4141b2f784f79f7a30f0c0e1f5111f43f5f4e10b611334e014e014340caf0c004f444e0b6b2440f3d0134b8f454f7b3f3efac430f844bd4e0bd4343f8,0x54f46f60413f860bd4e1f434ca9f39fa24e0bdf25bdd44d4bdf5ff444499f85bdf50fa3f87bd1b84b8f45f874f88fd13e4d1fcc0bdbd41af0c43fa4f254fad43,0xbdcacccca414e31e021e3bd214e01432e441ca2e04e21432441cac1224e014f472411441104faebcc7c7f76f52bdbdf2ffd03000bc4bcbcfa5fae41f534fd031,5209535]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3:List (List Nat):=[[y1,y0,y2,y25,y7,y5,y4],[y1,y0,yO,y7,y6,y4],[y1,y0,y2,y7,y5,y4,y0a],[y1,y0,y2,yO,y7,y4,yl],[y1,y0,y2,y7,y6,y4,yQ],[y1,y0,y2,y7,y5,yQ,yb],[y0V,y1,y0,y2,y7,y5,y4],[ym,y1,y0,y7,y6,y4,yb],[yv,ym,y1,y0,y2,y7,y4],[y1,ye,y2,y7,y5,y4,ya],[yg,y1,y2,y7,y5,y4,ya],[y1,y0,y7,y5,y6,ya,yb],[yj,y1,y0,y7,y5,y6,y4],[y1,ye,y2,y7,y6,y4,ya],[yg,y1,y2,y7,y6,y4,ya],[y1,y0,y7,y6,ya,yb],[yj,y1,y0,y7,y6,y4,ya],[yj,y1,y0,y7,y6,y4],[yj,y1,y0,y7,y5,ya,yb],[y1,y0,y2,y0W,y7,y5,y4],[yp,yg,y1,y2,y7,y5,y4],[yp,yg,y1,y2,y7,y6,y4],[y1,y0,y2,y7,y5,y0S],[y1,y1e,y0,y7,y6,y4],[yE,y1,ye,y0,y7,y6,y4],[yE,y1,y0,y7,y6,yi,y4],[yG,yE,y1,y0,y7,y6,y4],[yE,yg,y1,y0,y7,y6,y4],[y11,yE,y1,y0,y6,y4],[y1,y0,y2,y7,y5,y4,yR],[y1,ye,y0,y7,y5,y4,yb],[y1,ye,y0,y2,y7,y4,yl],[y1,y0,y2,y7,y5,y4,y0c],[yg,y1,y0,y2,y7,y0e,y4],[yN,y1,y0,y2,y7,y5,y4],[y1,y0,y04,y2,y7,y5,y4],[yg,y1,y0,y2,y7,yM,y4],[y0D,y1,y0,y2,y7,y6,y4],[y1,y0,y0b,y2,y7,y6,y4],[y1,y0,y2,y7,y6,yL],[yu,y1,y0,y2,y7,yi,y4],[y1,y0,y2,y38,y6,y4],[y1,y0,y2,y7,y6,y4,yR],[y1,ye,y2,y7,yi,y4],[y1,ye,y0,y7,y6,y4,yb],[y1,ye,y0,y2,y7,y4,yr],[y0j,y0,y2,y7,y6,y4],[y1,y0,y7,y6,yi,y4,yb],[y11,y1,y0,y2,y7,yi,y4],[yB,y1,y0,y2,y7,y6,y4],[y1,y0,y2,y7,y6,y4,y0d],[yG,y1,y0,y7,y6,y4,yb],[yv,yG,y1,y0,y2,y7,y4],[y1,y0,y2,y7,y6,y4,y0c],[yg,y1,y0,y7,y6,y4,yb],[yg,y1,y0,y2,y7,y0X,y4],[yv,y1,y0,y7,y6,yb],[y1L,y1,y0,y2,y7,y6,y4],[y1,y0,y1N,y2,y7,y6,y4],[y1,y0,y2,y7,y6,y1M],[yN,y1,y0,y2,y7,y6,y4],[y1,y0,y04,y2,y7,y6,y4],[y1,y0,y3,yq,y6,y4,yn],[yV,y1,y0,y2,y3,y5,yn]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3:LN true stop_T 6 stop_d_6_3:=lSF (nl:=154) (nx:=stop_x_5) (dH stop_P 389 42 [0x1241cac2f3bf3f4e0bd4140f114f40f11f54b0f55f30f11f304f7ef301f11f23f412f31bf1f56f89f31033f57f89f7f2f61f48bf1f58f32f8a220d51e122f61f,0x321140401e1bdbd0e04e1f8011441133040f0c0e1f59f48f8a0b6fa6bf4f44cac1fd14ab64f47faf4e114141ca1e04e2114bd41faf4e21f8b414e021f62f8bdf,0x1212f621221214fb01bd122121f8c21121e0fa7f5a201fd030f31f5b2bff813930fcbfac12413f8534f46f9df0a4bc021210f102e00220f8611b0321dff0b142,0xca2e04e124424bd2422f5cf63434f22ca9bfbff77f5d4e2bf4f624bcf494bffb1fa821f63144f49f614bdf242f25bf2f9d1122fcd22f9df84f9d2f9dbf2f9d12,0xfa9f491fb21bcf02df1124bcf2efb1fb2f5ef64f114f641f111f82f65f65faa341bd30f42f32f44b89f8711f8dbd1e1410922bdf652201b84f884bcf8c112e1b,0xdfcc11b0bd21341f83fad12bd4bc1f8d0f66334f66]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4:List (List Nat):=[[yV,y9,y1,y0,y3,y6,y4],[yv,y9,y1,y0,y3,yq,y4],[y1,y0,y26,y3,y6,y4],[yg,y1,y2,y3,yq,y4,ya],[yV,y1,y0,y2,y3,y6,ya],[yV,y1,y0,y3,y6,yb],[y27,y1,y0,y3,y6,y4],[yB,y1,y0,y2,y3,y5,yh],[y9,y1,ye,y3,y6,y4,yh],[y9,yg,y1,y3,y6,y4,yh],[yF,y1,y0,y3,y6,y4,yh],[y1,y0,yO,y3,y6,y4,yh],[y1,ye,y2,y3,yi,y4,yh],[yB,y1,y0,y2,y3,y6,yh],[y28,y1,y0,y3,y6,y4],[y1,y0,y0I,y3,y6,yb],[y8,y9,y1,y0,y3,y5,yA],[y8,yj,y1,y0,yc,y3,y5],[y8,y1,y0,y2,y3,y5,y0T],[y8,y1h,y0,y2,y3,y5,yA],[y8,yj,y1,y0,y3,y5,yA],[y8,y1,y0,y3,y5,y00,yb],[y8,y9,y1,y0,y3,y6,yn],[y8,y0u,y0,y2,y3,y5,yn],[y8,y1,y0,y3,y5,y6,yn],[y8,y1,y0,y3,y6,yn],[y8,y9,y1,y0,y3,y6,ya],[y8,y9,y1,y0,y3,y6,yl],[y8,y9,y1,y0,y3,y5,yr],[y8,y9,y1,ye,y3,y6,y4],[y8,y9,yg,y1,y3,y6,y4],[y8,y9,y1,y0,y3,y6,yr],[y8,yF,y1,y0,y3,y6,y4],[y8,y1,y0,y3,yk,y6,yb],[y8,y1,y0,y2,y3,y5,y09],[y8,yF,y1,y0,y3,y5,yb],[y8,y0U,y1,y0,y2,y3,y5],[y8,y1,y0,yO,y3,y6,y4],[y8,y1,y0,y2,y3,y5,y0a],[y8,y1,y0,y2,yO,y3,yl],[y8,y1,y0,y2,y3,y6,yQ],[y8,y0V,y1,y0,y2,y3,y5],[y8,ym,y1,y0,y3,y6,yb],[y8,yD,y0,y2,y3,y6,ya],[y8,yx,yD,y0,y2,y3,ya],[y8,y1,ye,y2,y3,y5,ya],[y8,yg,y1,y2,y3,y5,ya],[y8,yj,y1,y0,y3,y5,y6],[y8,y1,ye,y2,y3,y6,ya],[y8,yg,y1,y2,y3,y6,ya],[y8,yj,y1,y0,y3,y6,ya],[y8,yj,y1,y0,y3,y6],[y8,y1,y0,y2,y0W,y3,y5],[y8,y1,y0,y2,y3,y5,yR],[y8,y1,ye,y0,y3,y5,yb],[y8,y1,ye,y0,y2,y3,yl],[y8,y1,y0,y2,y3,y5,y0c],[y8,yN,y1,y0,y2,y3,y5],[y8,y1,y0,y2,y3,y6,yR],[y8,y1,ye,y2,y3,yi,y4],[y8,y1,ye,y0,y3,y6,yb],[y8,y1,ye,y0,y2,y3,yr],[y8,y1,y0,y3,y6,yi,yb],[y8,y1,y0,y2,y3,y6,y0d]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4:LN true stop_T 6 stop_d_6_4:=lSF (nl:=154) (nx:=stop_x_5) (dH stop_P 242 72 [0x43f661433443433634611230242e0114e030e3651f75f39f5011f76f3b41f7746f671f2ef676114432e21e1221192421f17f3c4fa1f1df7844f79f68f7a00440,0x480b6f510e0f68f8ef694e00f3d5f7b3f3ef4afd0369f8efa2f6afd037969f69fa353fa4f6afce11fd038c7f8ff52f2ffd0390f03fa5f8f1f53f7dc541fd03b,0xc2f3ff4b4f40f4bf54b034f55f4bf7e21f4bf232f412c51f56fb3f57fb362f7f2f6bc561f58f9046f800e3b6f5900f6bf90fa6c54fa722f5a20fd0392f5b2c52,0xf8130fcbf4a64f5c346fd03c9f5df6cc52121fa821f6c2f242f6ac5512fa9f6c64f5ef4b]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5:List (List Nat):=[[y8,yG,y1,y0,y3,y6,yb],[y8,y1,y0,y2,y3,y6,y0c],[y8,yg,y1,y0,y3,y6,yb],[y8,yN,y1,y0,y2,y3,y6],[y1,y0,y2,yc,y3,y5,y0t],[y1i,y9,y1,y0,y3,y6,y4],[y1i,y9,y1,y0,y3,y5,yb],[y9,y0u,y1,y0,y3,y6,y4],[y0u,y1,y0,y3,y6,y4,yn],[y1,y0,y3,y6,yM,y4,yn],[y1,ye,y3,y6,y4,yn],[yg,y1,y3,y6,y4,yn],[y01,yu,y1,y0,y3,y6,y4],[y01,yg,y1,y3,y6,y4],[y9,yD,y1,y0,y3,y6,y4],[y9,y0J,y1,y0,y3,y6,y4],[y9,yN,y1,y3,y5,y4],[y9,y0j,y1,y0,y3,y6,y4],[yB,y9,y1,y0,y3,y6,y4],[y9,yg,y1,y3,yM,y4],[y9,y0D,y1,y3,y6,y4],[yv,y9,y1,y0,y3,yM,y4],[y0E,y9,y1,y0,y3,y6,y4],[y9,y1,y29,y3,y6,y4],[y1K,y1,y0,y3,y6,y4],[y9,y1,y0,y3,y6,y4,yL],[y9,y1,y0,y3,y6,yL],[y9,yu,y1,y0,y3,y4,yr],[y9,y1,ye,y3,y4,yr],[y1,y0,y0K,y3,y6,y4],[y9,y1f,y1,y0,y3,y6,y4],[y9,yN,y1,y3,y6,y4],[y9,y1,y2a,y0,y3,y6,y4],[y9,y1,y0,y3,y2b,y4],[y1,y0,y2,y3,y6,y2c],[y1,y0,y3,y6,y4,y09],[y1,y0,y3,y6,y4,y0a],[y1,y0,y3,y6,yQ,yb],[y39,y0,y2,y3,y5,y4],[y1,y0,y12,y3,y6,y4,ya],[yD,y13,y0,y2,y3,y5,ya],[yD,y1,y0,y3,y6,ya,yb],[yj,yD,y1,y0,y3,y6,y4],[y1,y0,y12,y3,y6,y4],[y1,ye,y3,y5,ya,yb],[yj,yg,y1,y3,y5,y4],[yg,y1,y2,y3,yM,y4,ya],[y0E,y1,y0,y2,y3,y6,ya],[y1,y0,y2,y3,y6,y3a,y4],[y1,y2,y0k,y6,y4,ya],[y1,ye,y3,y6,ya,yb],[yj,y1,ye,y3,y6,y4],[yg,y1,y3,y6,ya,yb],[yj,yg,y1,y3,y6,y4],[yS,y1,y0,y3,y6,ya],[y1O,y1,y0,y2,y3,y5,ya],[y2d,y1,y0,y3,y6,y4],[y3b,y1,y0,y2,y3,y6,y4],[yp,y1,y0,y2,y3,y6,yL],[yv,y1,y0,y3,yM,yb],[y0E,y1,y0,y3,y6,yb],[y3c,y1,y0,y2,y3,y6,y4],[y1,y0,y0b,y3,y6,y4,yb],[y1,y0,y3,y6,yL,yb]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5:LN true stop_T 6 stop_d_6_5:=lSF (nl:=154) (nx:=stop_x_5) (dH stop_P 505 30 [0x21f4b1f822faa312930f4231f83fcefab41522044cd801cdf68f918530fb433f43fd03efcff8e5e1fcf5e0445e3f5ffb5f915fd041f69fb55e065fd16843f330,0xf26665544f44f0d6f266f261414cd545fd0445e3facfd04565fd041f4a65545fb60f84435be66f916e0f85fd046996fd0465e0694f46fd0473be43fb4110e549,0x654144115fd16bf60fd01b995f33541100395f92f86fd048996305fcf655f25fd049fcff6a6e1be9113e344553e0433655415fd0445e269554fadfd04565fd04,0x1fce65430e355f032e0f03bcf0332f03faef02fd04af8f1155440465f11f93fd04cf4b1155441044f30f9311335501440e040021611211602cd01e060cd20412,0x202e044232422f31fd03e52725e2005565e4f89fb565fd041fb3656634643612e5b0552f6d225522554422f61fd03ef4c652f6d25e2005565545e04f48fd03ef,0xcff6b5e1652e155100550f32fb565f4d665e7655f8afb565fd041f906511411481e2f181e3f4cf4d114f1814e032e2446160f33c521166112e1bebe2201e0250,0x14122465116221e1520f3321232214]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6:List (List Nat):=[[y3d,y1,y0,y2,y3,y6,yL],[y1,y0,y3,y6,yL,y3e],[yu,y1,y0,y3,yi,y4,yb],[yB,yu,y1,y0,y2,y3,y4],[y3f,y1,y0,y2,y6,y4],[y3g,y1,y0,y0k,y6,y4],[y1,y0,y0k,y6,y4,yb],[y1,y0,y2,y0k,y4,yr],[y1,y0,y3,y6,yR,yb],[y3h,y1,y0,y3,y6,y4,yR],[y1,ye,y3,yi,y4,yb],[yB,y1,ye,y2,y3,y4],[yS,y1,ye,y0,y3,y6,y4],[y1,y0,y2,y3,y6,y0t],[yS,y1,y0,y3,y6,yi,y4],[yB,y1,y0,y3,y6,yb],[y1,y0,y3,y6,y0d,yb],[yG,yS,y1,y0,y3,y6,y4],[yv,yG,y1,y0,y3,yb],[yg,yS,y1,y0,y3,y6,y4],[y1,y0,y04,y3,y6,yb],[ym,y1,y0,y0K,y3,y4],[y1,y0,y0K,y3,y3i,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6:LN true stop_T 6 stop_d_6_6:=lSF (nl:=154) (nx:=stop_x_5) (dH stop_P 264 66 [0x1f92c50221e152fd171f922121e0f6ef2df6e242ca2ca2e1ca2e0cae12caca92ca2e14e192e39692292e66652f6d22442e192b1229b0442e36622552e1b06be9,0xf63fd04d11fd173601449e18004e1f49fc9fd04ef6cfb76e4446e0fd04ef946e144bee1fd04fbe55befa0fb1fd012f67fd04ebee4fd04ef94bebefd012fd0124,0xe021fd1731fb7f4cf032e0fcd2e1f03fb6f03c52f03221f6f12fb711590141fb2da6f6ebe6f94be66daf64f9311f956550144101451f9515bee02bee02be10f6,0x5fd051616f4d11f8dfd0526599be9be9500be141653e15e063e1113e300553e165]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6:List (List Nat):=((stop_d_6_0 ++ (stop_d_6_1 ++ stop_d_6_2)) ++ ((stop_d_6_3 ++ stop_d_6_4) ++ (stop_d_6_5 ++ stop_d_6_6)))
theorem stop_l_6:LN true stop_T 6 stop_d_6:=(LNa (LNa stop_l_6_0 (LNa stop_l_6_1 stop_l_6_2)) (LNa (LNa stop_l_6_3 stop_l_6_4) (LNa stop_l_6_5 stop_l_6_6)))
def stop_x_6:=t16 stop_d_6
set_option maxHeartbeats 0 in
theorem stop_n_6:407=stop_d_6.length:=by decide +kernel
def stop_d_7_0:List (List Nat):=[[y1,y0,y2,y3,y3j,y4],[y1,y0,y2,y0A,y0l,y4],[y2e,y1,y0,y2,y0A,y4],[y1,y0,yf,y2,y3,y0l,y4],[y1,y0,y2,y7,y0l,y4],[y1,y0,y2,y3,y0l,y4,ya],[y3k,y1,y0,y2,y3,y4],[yC,y1,y0,y1P,y3,y4],[y0F,y1,y0,y2,y3,y5,y4],[yC,y0,yf,y2,y7,y5,y4],[y0F,y1,y2,y3,y5,y4],[y0F,y0,yf,y2,y3,y5,y4],[y0F,y0,y2,y3,y5,y4],[y3l,y1,y0,y2,y3,y4],[y3m,y1,y0,y2,y3,y4],[yd,y0,yf,y2,y7,y5,y4],[yd,y1,y0,yf,y3,y6,y4],[yd,yf,y2,y3,y5,y4,ya],[yp,yd,yf,y2,y3,y5,y4],[yd,y0,yf,y3,y5,y6,y4],[yd,y0,yf,y3,y6,y4],[y1,y0,yf,y2,yc,y7,y5,y4],[y9,y1,y0,yf,y2,y7,y5,y4],[yP,y1,y0,y2,y7,y5,y4],[y1,y0,yf,y2,y7,y6,y4],[yP,y1,y0,yc,y3,y5,y4],[yI,y1,y0,y2,yc,y3,y5,y4],[yI,y9,y1,y0,y2,y3,y5,y4],[y9,y1,y0,yf,y3,y6,y4],[y9,y1,y0,yf,y3,y5,y4,yb],[yI,y1,y0,y2,y3,y5,yk,y4],[yI,ym,y1,y0,y2,y3,y5,y4],[ym,y1,y0,yf,y2,y3,y4,yl],[y0m,y0,yf,y2,y3,y5,y4],[yp,y1,yf,y2,y3,y5,ya],[yI,y1,y0,y2,y3,y5,ya],[y0m,yf,y2,y3,y5,y4,ya],[y1,yf,y2,y3,y6,y4,ya],[yx,y1,yf,y2,y3,y4,ya],[y1,yf,y2,y3,y5,ya,yb],[yp,y1,yf,y2,y3,y5,y6,y4],[yp,y1,yf,y2,y3,y6,y4],[yp,yx,y1,yf,y2,y3,y4],[yP,y1,y0,yf,y3,y6,y4],[y1,y0,y2,y3,y5,y4,y1Q],[y1R,y1,y0,y2,y3,y5,y4],[yP,y1,y0,y3,y5,y6,y4],[yP,y1,y0,y3,y6,y4],[yP,y1,y0,y3,y5,y4,yb],[y3n,y1,y0,y2,y3,y5,y4],[y1,y0,y2,y3,y6,y4,y08],[y1S,y1,y0,y2,y3,y5,y4],[yI,y1,y0,y2,y3,y5,y6,y4],[yI,y1,y0,y2,y3,y6,y4],[yI,yx,y1,y0,y2,y3,y4],[yI,y1,y0,y2,y3,y5,yb],[yI,y1,y0,y2,y3,y5,yl],[y1,y0,yf,y3,y5,y6,y4,yb],[y1,y0,yf,y2,y3,y6,y4,yl],[y1,y0,yf,y2,y3,y5,y4,yr],[y1,y0,yf,y3,y6,y4,yb],[y1,y0,yf,y2,y3,y6,y4,yr],[y1,y0,y0n,yc,y3,y5,y4],[y1,y0,y0n,y3,y5,y6,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0:LN true stop_T 7 stop_d_7_0:=lSF (nl:=407) (nx:=stop_x_6) (dH stop_P 1900 74 [0x401441011411011010101e14044844841464640414041003400401161a1e20014014401411011010101e14e2841434340414041400400404113131e200110014,0x3344030f1a004013311001401440141101101e14e2841404140414041e3414e00e23001100330040041aa13e11001004014401410a10101101014e2a41434340,0x414041400400404113131e20010e31010cc84141e00e140401cc1cc03e2440e14334030b633b60e1400440040e74e284b6404040404040e21e0418411f04411b,0x141e1f1a41e1ba41e041e281141ec46464114114141ea01524e124221e04400412213e11001142510244004007f14007fd05503030e512213e11001004e07f14,0x4e07440441410441004412210e112213e11001121211011012121e22210e3100112121e20012404e0550045547575355305705545044664a77a36630fd056fd0,0x5604e254545434540464645843840403663077003301001459440b10f0400411991100140144101141101101e1404484454140414041400401e20e1433440e14,0xb633b60e140e04040040e74e28a48b6404040404040e24e12207001e1004411002203f4f001e081281e021e42121e0f4f1e0c012121e9b12621e105220e25050,0x12203f1f0e2511504422002203f2000353533131323113553e1252991212e0001331185168e111fd05811c012151e52215e115f1f6f20112215b1252b1122112,0x121e26514404f2a4214e00f9f124e00142212413bfbf31001220700f2a0220b4f9e0e11414e01210f4f2e1110f9f112e040220f9e41241bd2bf21221e0b03224,0x504420404224f2ac000225e08421452420452f4ef1b418410e235580404e0f9fc0005e08b55c05e205f4e020250f1b021252423452f36323f364024050e31100,0x110e755224455775e0750550042245542200227752252e15e12255050e52205010e25221210f1f2e11012e252212120011b0302f212205253233b0e00b0e20b0,0xe600b0b00b0b0505207020e250e05570e4502205f210e0522053f26231e10852441210f202e3f26211b032233b0b00b05b03244b00b0e351c0215002032e152e,0x302e45252e40e1124240412205f2b0e142401212353505124140142212213663502200502206f150011505335e033253356b4c00202e05e4262e000265265012,0x2015850e0622553255b125f2b6f1520202e0f9e22c00202e26225e225625262e3652e00022661501120e42250502260e0122443342212215005e041561227755,0x2255b35565112e30511b03224202402f3712129225221224401422122135531004220e1502205f370e26326292623f1cf072f16212414214240220f154122192,0x62e0112e10f4e52b0302f0a2e1f1023b03b0e04b04b0044b004c1b0b0c1b0b0323b0e25b00b0e00e14224422002200220f1b50220f1cf0a002e1f160e0322332,0x23e12e13f3653f073f1632e353262b160f1c0632306b160f0732623206360f16f0b2621012e41e152f2122081221b12622102e0f0a1200220f152252320606b1,0x60f10f2226231414004040e1401455001100101011053553550e2330e01300161300100100]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1:List (List Nat):=[[y1,y0,y0n,y3,y6,y4],[y1,y0,y2,y3,y5,y2f,ya],[yt,y1,y0,y2,y3,y5,yy],[yt,yo,y0,y2,y7,y5,y4],[yd,yt,y0,y3,y6,y4],[y9,yt,y1,y0,y3,y6,y4],[yt,yD,y0,y2,y3,y5,y4],[y1,y0,y2,y0f,y7,y5,y4],[y1,y0,y0f,y3,y5,y6,y4],[y1,y0,y0f,y3,y6,y4],[y1,y0,y2,y3,y5,y4,y0Y],[y1,y0,y2,y3,y5,y3o],[y1,y0,y2,y3,y5,yy,ya],[y1,y0,y2,y3,y5,y6,y4,yy],[y1,y0,y2,y3,y6,y4,yy],[yx,y1,y0,y2,y3,y4,yy],[y1,y0,y2,y3,y5,yy,yb],[y1,y0,y2,y3,y5,yy,yl],[yd,y1,y0,y2,y3,y5,yy],[y1,y0,y2,y7,y5,yy],[y1,y0,y2,y3,y5,y6,yy],[y1,y0,y2,y3,y6,yy],[yx,y1,y0,y2,y3,yy],[y1,y0,y2,y3,y5,yy,y0Y],[y1,y0,y2,y3,y5,yy,y3p],[y1,y0,y2,y3,y5,yy],[yd,yo,y1,y0,y3,y6,y4],[yo,y1,y0,y2,y7,y6,y4],[yo,y1,y2,y3,y5,y6,y4,ya],[yo,y1,y2,y3,y6,y4,ya],[yx,yo,y1,y2,y3,y4,ya],[yo,y1,y2,y3,y5,ya,yb],[yo,y1,y2,y3,y5,y4,ya,yA],[yj,yo,y1,y2,y3,y5,y4,ya],[yo,y1,y2,y3,y5,y4,ya,yW],[y02,yo,y1,y2,y3,y5,y4,ya],[yv,yo,y1,y0,y2,y3,y5,y4],[yo,y1,y0,y3,y6,y4,yb],[yv,yo,y1,y0,y2,y3,y6,y4],[y0v,y1,y0,y2,y3,y5,yk,y4],[y1,y0,y2,yw,y3,y5,y4,yQ],[y0v,ym,y1,y0,y2,y3,y5,y4],[y1,y0,yw,y3,y5,ya,yb],[y0v,y1,y0,y2,y3,y5,ya],[y0D,y1,y0,y2,y3,y5,y4],[y0v,y1,y0,y2,y3,y5,yl],[y1,y0,y0g,y2,y7,y5,y4],[y1,y0g,y2,y3,y5,yk,y4],[ym,y1,y0g,y2,y3,y5,y4],[y1,y0g,y2,y3,y5,y4,ya],[yp,y1,y0g,y2,y3,y5,y4],[y1,y0,y2,y3,y5,y4,y3q],[y3r,y1,y0,y2,y3,y5,y4],[y1,yK,y0,y2,y7,y5,y4],[y1,y0,y2,y3,y5,y4,yJ],[y1,y0,y2,y3,y5,yJ],[y1,yK,y2,y3,y5,y4,ya],[y1,yK,y0,y3,y6,y4],[y1,y0,y3,y6,y4,y05],[yd,y1,y0,y7,y6,y4],[yd,y1,y0,y3,yk,y6,y4],[y3s,y1,y0,y2,y3,y5,y4],[yd,y0Z,y0,y2,y3,y5,y4],[ym,yd,y1,y0,y3,y6,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1:LN true stop_T 7 stop_d_7_1:=lSF (nl:=407) (nx:=stop_x_6) (dH stop_P 2004 31 [0x101011011011011010101e10e18015615e1100110010e010310e1116151e20010e241015574141e00e110014e0224004c102720c1b50303270242240e0b6f380,0x30072e010e04f1424ca7004e2140f384e2104e01e1b21e881edc01e8b11e75e11ed50c041141003300440500af7000b5b205050e140040058550722c100c1cd,0x440070e044244214ca7004e5244b4f2c4e02414bf4340415511b4b20202e03146464e03646334334368b5262e04426b4242808441201422f2c22b20202e248,0x4414424846464842424648646346f74482b5262e36fc82e00e11212066040402206f74004422121236364e02044204c1272c170202e24e224c1464647424c14c,0x14684684642c12c12c12c122672e0770e0202e04242e088664646c12c123636443686026b42263226fa022692112e312120848424041b03402fca4282402f744,0x202c12c12121226f75226924432b033b0b033b0e8484b0404b0404b0404b0c1b0c1b0c1b0c1b044220e2202060046402206fca004242e0c12c12063020064e03,0x3220e020236464363464322c12c123232e13364334e060422c102720c1b503032702604224002203f39004270f38442042770202e072724e224b64bc43474242,0x4b64b4f5043b44742b62b62e373233b4b502020202664646464643463b43368c12c12c12c124426b4226f76242044820f394c12f502c1b50202e2484484424c1,0x464648424c14c168b446f3b482c12c12c12c1226f7720b0b0046346b48c1b0b0c1b0b43b04b0044b004c1b0b4b0c1b5b0e14e2b04c1484b04c14c1464b0c1b0c,0x1b022770e02026e0046402266f3b664242e0c12c12363644772233020266464366464622c12c123232e03342044204c1272c170202e24e224c1464347424c14c,0x14684384642c12c12c12c12263212c04e11e021121c01e32626121f391e221e2211424e2f2c4e0042414bf4bd442f504410441441ca202e04e01244143242503,0x62e45122101e12e111b0302f2e220f17443233b0e50b00b0e30b0445022760e060e0220e32206f2e0e0622040e04240f17633bc34c8944bebefa00221e022126,0x26122fca2210220f74220012102e11162f2e224426234e0c89443fc80bebef75066302026263f3c02024204f3c26257020e862e1006060e2600b70e342240042,0x27722002e30e122661224224334122130041651227755225e06550e022302233002e136630e12e31e02440a001100113300420412413e11001003e1113353030,0x13535563353311335e03e453e0220e1112201510e0110e333051e1003350240022110e31242110e1424012123e10512414014420412213e150e050e04241404e,0x14cab5004e42414343440fa144104e01340443f1d440e312124840404103f780040404042c1b5c10121203303e14e08044004c1b6fa10c1b503030f790f7a4e,0x284c1464348404c14c1468b9f5148384646c16c13c1b5c1b5363625020e11122180101103f3d0e3334e0188118b244188118411f1d11b2161f7b1e1411484148,0x646b1488f78f514818484146f3e48648f3d481161b21e26fa21efd0fa3fa4f52f2f1e581ef30b11e9f1d1e0b21e2d21e5f4f1e8fa51e7f53f7df3ff401ed3e26,0xb9331313136b93e05ba3353e012123e05336612126b806601331124e00144254122113301331335353e24e1223e10144532253f543e1153e01e052f542311331,0x221066013314e033483e053353e1566]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2:List (List Nat):=[[y1,y0,y2,y10,y3,y5,y4,ya],[y1,y0,y2,y10,y3,y5,y4],[yd,y1,y0,y3,y6,y4,ya],[y3t,y1,y0,y2,y3,y5,y4],[yd,y0G,y0,y2,y3,y5,y4],[yp,yd,y1,y0,y3,y6,y4],[yd,yu,y1,y0,y3,y6,y4],[yd,yu,y0,y3,y6,y4],[yd,y1,ye,y0,y3,y6,y4],[yd,y1,y0,y3,y6,yi,y4],[yG,yd,y1,y0,y3,y6,y4],[yd,yg,y1,y0,y3,y6,y4],[yd,y1,y0,y3,y6,y4,yr],[yv,yd,y1,y0,y3,y6,y4],[y1,y0,y2,yc,y7,y5,yq,y4],[y9,y1,y0,y2,y7,y5,yq,y4],[y1,y0,y2,y7,yq,yk,y4],[y1,y0,y2,y7,yq,y6,y4],[y8,y0,y2,y7,y5,yh],[y0,y2,yc,y7,y5,y4,yh],[y9,y0,y2,y7,y5,y4,yh],[y0,y2,y7,y5,yk,y4,yh],[ym,y0,y2,y7,y5,y4,yh],[y0,y2,y7,y5,y6,y4,yh],[y0,y2,y7,y6,y4,yh],[yx,y0,y2,y7,y4,yh],[y1j,y0,y2,y7,y5,yh],[y8,y1,y0,y2,y7,y5,ya],[y8,y0,y2,yc,y7,y5,y4],[y8,y9,y0,y2,y7,y5,y4],[y8,y0,y2,y7,y5,yk,y4],[y8,ym,y0,y2,y7,y5,y4],[y8,y0,y2,y7,y5,ya],[y8,y0,y2,y7,y5,y6,y4],[y8,y0,y2,y7,y6,y4],[y8,yx,y0,y2,y7,y4],[y8,y0,y2,y7,y5,yb],[y8,y0,y2,y7,y5,y0x],[y8,y0,y2,y7,y5,yl],[y1,y0,y2,yc,y0r,y7,y5,y4],[y9,y1,y0,yc,y7,y5,y4],[y1,y0,y2,yc,y7,yT,y5,y4],[y1,y0,y2,yc,y7,y5,yk,y4],[y1,y0,y2,yc,y7,y5,y4,ya],[y1,y0,y2,yc,y7,y3u,y5,y4],[y1,y0,y2,yc,y7,y5,yi,y4],[y1,y0,y2,y7,y5,yi,y4],[yZ,y1,y0,y2,y7,y5,y4],[y1,y0,y2,yc,y7,y5,y4,yA],[y1,y0,y2,y7,y5,y4,yA],[y2g,y1,y0,y2,y7,y5,y4],[y1,y0,y2,yc,y7,y5,y0e,y4],[y1,y0,y2,yc,y7,y5,y4,y0x],[y1,y0,y2,yc,y7,y5,y4,yl],[y9,y1,y0w,y0,y2,y7,y5,y4],[y9,y1,y0,y2,y7,y20,y5,y4],[y1,y0,y2,y7,y5,y00,y4],[y9,y1,y0,y2,y7,y5,y4,yn],[y1,y0,y2,y7,y5,y4,yn],[y01,y1,y0,y2,y7,y5,y4],[y9,y1,y0,y2,y7,yT,y5,y4],[y9,y1,y0,y2,y7,y5,y4,ya],[y9,y1,y0,y7,y5,y6,y4],[y9,y1,y0,y7,y6,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2:LN true stop_T 7 stop_d_7_2:=lSF (nl:=407) (nx:=stop_x_6) (dH stop_P 2100 97 [0x501f558015042120e14041404203f7e0e112213e11fd06008401e38f3d1e051e1fd01a1e3f55f7e15f1f1e251e5f23f411161e4b16b1616124e0014420412213,0xe110010e14e1220e21442203f560041e04181161f561e76e214e011481e061e06f201e261166161e02d11e0f7b1e2211212f57261e421f7f1e22121e0fa51e0f,0x451e021e3f58b111b1d1b1151611fd06111f4512191e125f802b151221e22b121b112219559156112121e26914414161648446699fa36126f59161255f53f199,0x966162fa62611661fa76166f5a66f2366b1556e1f3e665665f081612166f5bfa4655f7dc456f5851612126f8166f5a6e2c412126616fcb1156f5c251e052f5d2,0x511661221661fa8614e066486655f52655f3fc2556e2f24166fa91616996e19669b1f2f6911292b116612216616b1155f40f0996b196e1f4166b11e061e26dd1,0xe56f5e61e361e56f826e31e561e161e191b11e26faab161e361e1fa21e29b11151e39b1f241e0611bf34243bf34243f423b833131cc334343e0cc3bff83b8311,0x301433112e11012e00f424243bffab1142024023b0322121211200211412212212121212107121210e312213e112721012210e31202101212117110123210e0,0xf430e1f430012213f5ff443100112210a0b50e1f43012213facf3a3100112210f430e0f84f850e2a0b50033f3a3e0f4630f5f0f60cc312123b83c73f3a133112,0x213e10f86f3a01221f3a3133112213f3a33f2533b83d73e10f843f46f253f87f5ff3af88110e13303001e021212120a090010011221100112210e3f8501221fd,0x13efccfadfae10011221e0221100310e11e0221e02121011a11011b51100112211003e10303b0b03b000b00b0b00e2ab0b0ab000b00b0b000b0b00b000b00b0b,0xb00b0b0ab0b00b0b0b5b0b000121212121001212101e000aa012213b8b83122112210aa03a12211212101e0012210042240e0b6fd06742277027702770e2b6,0x3030277027722110e1223312120a0e1f110e0f3000f110e112213f31f8931f610f480010a0f32012120a0e1f11012213f8af7c31fd14a0faf00100f1100f8b0,0xf62fb00e1f8c00a0f6303cf3312123e1f7c3e0f493fb130f310fcdfb23b831212b833f7c331c63f64331012123d73e10f65f7c01221f7c31f7c3f8d33103f7c,0x33f663f673f683b83e0f8e330770770e1b6fd067d603030770770f30f8b0b67e1b63f49f6630e1b60b60f69f4a03f6a0fcef480f8ff4bb67b63b677b6773fb3f,0x643f6bf90110a121212120e0f623fb1f673f6cf31f7cf91f690110e1330300fb40012121212a0e0130fd16800101c60f330010121211211210a121210e3fb001,0x221fb6fd16bf92f6d10f4a01011221100310e0f4c0010121211a11010f4d0100b00b00b00b00b00b0b00ab0003e1030b6b0b0b6b0030b00e2b6b0b0b6b00f6a0,0xb000b0b00b00e0b00b0b0ab0b00eaa0ebf8c0b677b63fb2f68300f480e270e3fb4f4c0e4b67b630070e2f330e0121212121771212177b20aa012213b8b831272,0x1ce12210aa03a12721a121210012721b803030e133b80330330330330f32f630f1e77f1e3e1f8e3e0f643e0070f1e03fd16803303f3303e173e273e00e0440f2,0xa14e10cab2f43f1144bc4f184b2a44fd1714e02414bc4e0df43f304f6e4e0041b2b6fd1714410fd173bdbcbc443c7c7bfdf1bf0212bf7f5ff31d4bc44bdbdd4d,0xfd4bcbfdf1212441bffb7142414e62414df4f9441cac2f44f894e3bfdff610f18f6e4410cd0e1f4812120f180e2f6f0b612123bf3bf4e02414e62414bf4340ca,0xf0d004e5f45bf3424b8afd06a4241f323bf4bf43441f95441b2fd178c7c7bfbc1212facf8a4e0343d4d44df4d4fd179d4bfbc1212441bfbc1441fd14af96fd17,0xbf1840cd0e1faf12124e00410fd17cfd17d0e140400b612123bf3bf4e02414e22414bc4340caf0d004e0bcf974e1b6b24fd17f440f8bfd180fb8f18411001143,0x3bc4bc33bcbc33fd17cbcb2b20f420bcf84f624bc4bcbdbcbcbdafd182abc440fd183bc0fb9fd18541f9540140041fd1784a143f984fd187d24f96fd17d4f970,0x4f9f04ab2b20fd1880fd18900f850fb004fd17f4a4fd18af984fd18bfba4fd18040afd18dafd18e0fbba00fd190fd1910]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3:List (List Nat):=[[y9,y1,y0,y7,y5,y4,yb],[y9,y1,y0,y2,y7,y5,y0e,y4],[y9,y1,y0,y2,y7,y5,y4,y0x],[y9,y1,y0,y2,y7,y5,y4,yl],[y1,y0,y2,y7,y22,y4],[y1,y2h,y0,y2,yT,y5,y4],[yE,y1,y0,y2,yT,y5,y4],[y1g,y1,y0,y2,y7,y5,y4],[y1,y0,y2,y7,yT,y6,y4],[y1,y0,y2,y23,y7,y5,y4],[y1,y0,y2,y7,y5,y24],[y2i,y1,y0,y2,y7,y6,y4],[y1,y0,y2,y7,y5,yk,y4,ya],[y1,y0,y2,y7,yk,y6,y4],[yF,y1,y0,y2,y7,y5,y4],[y1,y0,y2,y7,y5,yk,y4,yb],[y1,y0,y2,y7,yk,y0e,y4],[y1,y0,y2,y7,y5,y4,yW],[y0H,y1,y0,y2,y7,y5,y4],[y1,y0,y2,yO,y7,y5,y4],[y1,y0,y2,y7,y5,y4,yQ],[ym,y1,y0,y2,y7,y5,y4,ya],[ym,y1,y0,y2,y7,y6,y4],[ym,y1,y0,y2,y7,y5,y4,yb],[ym,y1,y0,y2,y7,y4,yl],[yp,y1,y0,y2,y7,y5,ya],[y1,y0,y2,y7,y5,y6,y4,ya],[y1,y0,y2,y7,y6,y4,ya],[yx,y1,y0,y2,y7,y4,ya],[y1,y0,y2,y7,y5,ya,yb],[y1,y0,y2,y7,y5,y4,ya,yA],[yj,y1,y0,y2,y7,y5,y4,ya],[yj,y1,y0,y2,y7,y5,y4],[y1j,y1,y0,y2,y7,y5,ya],[y1,y0,y2,y7,y5,y4,ya,yW],[y02,y1,y0,y2,y7,y5,y4,ya],[y02,y1,y0,y2,y7,y5,y4],[y1,y0,y2,y2j,y7,y5,y4],[y1,y0,y2,y7,y5,y2k,y4],[yp,y1,y0,y2,y7,y5,y6,y4],[yp,y1,y0,y2,y7,y6,y4],[yp,yx,y1,y0,y2,y7,y4],[y1,y0,y3v,y2,y7,y5,y4],[y1,y1e,y0,y2,y7,y5,y4],[yE,y1,y0,y7,y6,y4],[y1,ye,y0,y2,y7,y5,y4],[yg,y1,y0,y2,y7,y5,y4],[y1,y0,y7,y5,y6,y4,yb],[y1,y0,y2,y7,y6,y0e,y4],[y1,y0,y2,y7,y6,y4,yl],[y1,y0,y2,y7,y5,y4,yr],[yv,y1,y0,y2,y7,y5,y4],[y1,y0,y2,y7,y6,yM,y4],[yu,y1,y0,y2,y7,y6,y4],[y1,ye,y0,y2,y7,y6,y4],[y1,y0,y2,y7,y6,yi,y4],[yG,y1,y0,y2,y7,y6,y4],[yg,y1,y0,y2,y7,y6,y4],[y1,y0,y7,y6,y4,yb],[y1,y0,y2,y7,y6,y0X,y4],[y11,y1,y0,y2,y7,y6,y4],[y1,y0,y2,y7,y6,y4,y0x],[y1,y0,y2,y7,y6,y4,yr],[yv,y1,y0,y2,y7,y6,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3:LN true stop_T 7 stop_d_7_3:=lSF (nl:=407) (nx:=stop_x_6) (dH stop_P 2133 35 [0x220022fd179fd0301fd17b011f180e1b20e1f8cfb800f180e0afb90442abf3424b8f45fd1824241afd06afbb3bf4bf43f63fd183fb944a144b6141aa1a1a11ce,0x1a14e2afd19241a4b84f3a4ce414b6414aa4aa4a411a1a1e2b8b812424ca7e04e27fd06b4b8fd1924e21b84e022442244b8a11227e1117744ab8fd193aa12244,0xa142212443bfbf31771227e1fd171a22ab4fd194aa771e12e1b222afd17f4141e02212a1fd19342024a2fd194b0b822442abd2bf21221244214ca7e04e7244b4,0xfd1954e02414bf43474142b6442b64277b62b62e072724e224b64bc4f474742424b64b4fd1964f47b44742b62b62e377242c04e2fd1954e00424bf4bd442fd19,0x644104141ca2e04e2124414b824f493bf0bc033133c7c71212ccccf46fb1d4bc334bdf274bdb8b84d40d44d4bcfd19733fd198d41212ccccd400d44e01bff711,0x12214334bcdf1221d400d44e01fd19abc1c7c7f83bcf60fcdbcd444d4bcfd197d4d4fd19bd4fd19cbcfb2fd1980fd19b0bfbc0b8b811b8b8baccb8ccb8334b84,0xb8bffd19cccb81b81cc33b8aa41cccc3cf3e3f6412123bf33bf34bf4fd19dcc33f4712123bf3bc122143344fd19ebc412210341bc33cf3e2bcbc3f713cc3e042,0x14cac2f86f654e8dffd19f4e024144df44004fbc41fd1a1df3d73e1f8d12124e0041fd1a23fd1a334fbc4fd1a43f471212331303443f66bf342414e2fd19f4e1,0x24144d444004fd1a24143cac2f25f674e2bd4b843fd1a54bffd1a60fd030fd1a304fbc40f68fd1a5bf32233fd1a1bf221bf311bf3003d73e1f8e3bf33bf33b83,0x3404e2b640074cad6744044f69fd1a7fd1a83fd1a90fbd3bf3bfbdbfbdbf22110d50e1f4a12120fd18022fd1abfd1ac4141e20300fbe0040e040fd1aefbf0b61,0x212bdbfbdbf44303e1b0b00cd0e1f6a0b00b0e04b04b0e00040400b6b6b0b6b0440e2cd0e2fb877004040700fd1a9fbe00404fd1b000b6b60b60e044fce00f6f,0x44044f8ffd1aefd1b0f6f012214014f6f012213bfbf310440cd0e1f4bf6e00fbdfbf0e2b6b60d0b604224b6b6004227722b6b62e111b6e2227f47f47fb333bfb,0xc33f6bbf3122140144fd1b1bf41221bf313413d73e1f90bf3bf33f47334214caf0d004e90442414bf4340413cf331212334e0343bf34bf4bccc3121244331331,0xbc4bf434bf4bd4fd1b2342414e104e0f97442414bf4bd402441cad50044244fd1b34e0141430443434b0404e4b04b64034b04caf0d00b04e1b01e0242aacea1,0x1aa11b8b8cece427412443b8b831cece1aa4247140441cab5cea4e5244104b84344cefd1b444104e21b84ce44b8fd1b5441e8fd1b51e5d21ef70fd1931e0fd1b,0x6fd1b7fd1b8fd1b91e6fd1ba1e54214ca9f87f6c4e527441a44004434fd1bb414e0bdf2744fd1a74e0fd1bc4fd1bdbd1221bddf4bd3e0bd412213bd004e01fd1,0xbebd199fabbdf88f91bdbdbcbd4bd4bdfd1a8fd1b2bdbdfd1bfbd0b21212e00e1fb4113fd198fd1a53fd1bcfd030fd1a900bc1212e00a110010010e0303001bd,0x10e0310011221122f4522afd1822abffd1bf424b811b0342024a2b8221bd12e00202411221221e00d5220e1fd16812120fd183fd1bdbf4bf4311030040040332,0x20f1e121201bd10e1411030d5220e1f3312120fb93bf4bf4fd1c00e03220f1e1212110e0bd12214fd1c1bd4400412210e1411bd009220e0fd1853fd1a60e1221,0x301e0221012e20fd188bffd1c2424fd1c311b03023221e021211221221224fd1c424420d221411221e122fd1c52210021210fa5221210220fd189f99bd11b032,0x2112242144f53ca9fd13efb64e104e034e02fd1c7441a4bd4fd1c8414e1fd18a4bdfd1c944fd1ab44fd1b64bdfd1ca4fd1cbbdd4f7dc7c7bff991bf0212bffd1,0xccfccfd16bd4f984bdfd1c94bde0d4fd1b7dfdfd4bffd197fd1cdd4bffd1ce1212441bffd1cf142414e1fd19f42414d44fd1d0414f3fcac2fadf924e2bd4fd1b,0x84bcfd1d14bffd1d21221bdd44bdbdd23bd401221441fd1d3bd1bdf4099fd1c2bdfaef6dbdbdfd18bbdfba4bd4bdfd1acfd1b3bdfd1b9bdbdfd1d4bdfd1d5bd1,0x21210b212121010100f4c1e021121221fd1cafd1cdfd1d1fd1d410fbe010e2f97012121011a1e0211210e0fd1d610e1310e011221122f4522afd18d2abffd1d5,0x424fd1d711b0b8a2b8221bd12e01122122122d14fd1d82442bdd22141221e022fd1d9221011221122bdfd18efd1cebd12bd1fd1bab0bd22121bd221e5a11d50f,0xbb4241e0b0311411241e7221e20d5220e1f4d12120fd190fd1cbbf4bf4fd1da11030e033220f1e121201bd1e00bd12214fd1dbbd4040030341221e0bd0110922,0xe0fd191bdfd1d2110300fd1d600221bd01]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4:List (List Nat):=[[yV,y1,y0,y2,yc,y3,y5,y4],[y1,y0,y2,y3,y5,yq,y4,yn],[y9,y1,y0,y3,yq,y6,y4],[yV,y9,y1,y0,y2,y3,y5,y4],[y1,y0,y2,y3,yq,yk,y4,ya],[y1k,y1,y0,y2,y3,yk,y4],[yF,y1,y0,y2,y3,yq,y4],[y0H,y1,y0,y2,y3,yq,y4],[y1,y0,y2,y26,y3,y5,y4],[y2l,y1,y0,y2,y3,y6,y4],[y1,y0,y2,y3,yq,y6,y4,ya],[y1,y0,y2,y3,yq,y4,ya,yW],[yV,y1,y0,y2,y3,y5,ya],[yg,y1,y0,y2,y3,yq,y4],[y1k,y1,y0,y3,y6,y4],[y1,y0,y3,yq,y6,y4,yb],[yV,y1,y0,y2,y3,y6,y4],[yv,y1,y0,y2,y3,yq,y4],[y1,y0,y3w,y2,y3,y5,y4],[yV,y1,y0,y2,y3,y5,yb],[y1,y14,y2,y3,y5,y4,ya],[yp,y1,y14,y2,y3,y5,y4],[y27,y1,y0,y2,y3,y5,y4],[y3x,y1,y0,y2,y3,y5,y4],[y1,y0,y14,y2,y3,y6,y4],[y1,y0,y2,y3,y5,y4,y3y],[y1,y2m,y2,y3,y5,y4,ya],[y1,y0,y2n,y3,y6,y4],[y03,y9,y1,y0,y3,y6,y4],[y1,y0,y2,y3,y5,y3z,y4,ya],[y9,y1,y0,yc,y3,y5,y4,yh],[y1,y0,y2,y3,y5,yi,y4,yh],[yZ,y1,y0,y2,y3,y5,y4,yh],[y1,y0,y2,y3,y5,y00,y4,yh],[y9,y1,y0,y3,y5,y6,y4,yh],[y9,y1,y0,y3,y6,y4,yh],[y1,y0,y2,y3,yk,y6,y4,yh],[yF,y1,y0,y2,y3,y5,y4,yh],[y1,y0,y2,yO,y3,y5,y4,yh],[ym,y1,y0,y2,y3,y6,y4,yh],[y1,ye,y0,y2,y3,y5,y4,yh],[yg,y1,y0,y2,y3,y5,y4,yh],[y1,ye,y0,y2,y3,y6,y4,yh],[y1,y0,y2,y3,y6,yi,y4,yh],[yG,y1,y0,y2,y3,y6,y4,yh],[yg,y1,y0,y2,y3,y6,y4,yh],[y2o,y1,y0,y3,y6,y4],[y1,y0,y3A,y2,y3,y5,y4],[y28,y1,y0,y2,y3,y5,y4],[y1,y0,y0I,y2,y3,y6,y4],[yx,y1,y0,y0I,y2,y3,y4],[y1,y0,y0I,y2,y3,y5,yb],[y1,y0,y2,y2p,y3,y5,ya],[y8,y1,y0,y2,y2q,y5,ya],[y8,y9,y1,y0,yc,y3,y5,y4],[y8,y1,y0,y2,yc,y3,y5,ya],[y8,y1,y0,y2,y3,y5,yi,y4],[y8,yZ,y1,y0,y2,y3,y5,y4],[y8,y1,y0,y2,yc,y3,y5,yA],[y8,y1,y0,y2,y3,y5,yA],[y8,y1,y0,y2,yc,y3,y5,yl],[y8,y1,y0,y2,y3,y5,y00,y4],[y8,y9,y1,y0,y2,y3,y5,yn],[y8,y1,y0,y2,y3,y5,yn]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4:LN true stop_T 7 stop_d_7_4:=lSF (nl:=407) (nx:=stop_x_6) (dH stop_P 1277 91 [0x423462fd1dc630fd1dd323211004335453e06633fd1dc6f42d15e145456e1b566d1560406fd1de06fd1df4234fd1dd2fd1de6036b93e14436b83030043e10033,0x6fd01c663311336e00040f026f83f025566446e0fd01c6f021133660163e2bebeb93cc3cc3e01242335542453353f9a3e1122130041331122422435f9a334012,0x2130141331223e155223e1fd1e10360600fd1e232326b13360b93004224634227722332e3fd1e23662233116e03e0636636b1fabfd046996e144fd1e16e1fd04,0x60122013e283223e020e023e120202e0322303202b12e1622a6e12332b1262e3332e202e01132236206121202122102e0fd1e312002203226232012214234240,0x2203412210212e0112e10fd1defd1e22b0302fd1e32e16211c8b12b0221162e20fd1dfbebe2002e01e02423e1554254122130035341331530053422442200220,0x2206602203fd1e3002e130220e3112201510e0110e1ce3e0051e13350240e12211006312414014501221455310010e3506005fd1e40e1651241401440041221,0x423350e250e0631e0214110e111050e040050fd1e441221425910010300650e112124e00410e14040121203e1244220e111221e10e1334410101101101101101,0x10b11e10e1801a616e1100110010e010310e11161b11e2001405004800450400af7000b5b246050e11100330e256601e0f43f5f1fd1e512214241f44fac122,0x13311f84065011003300411540110fd06ef850e5fd1e6fd1e745400fd06eb500650e0f46fc00fd1e83301221b01221f60fd1e8f86fd1e9b04241fd1e904241f2,0x54321f872104241fc0301221f8821fd13e03214241fd1e6fd1ea46fccfd1eafd1e8561fd1eb1221fd1e94241fad46301221faefd1e7961e881e6b11efc06e11e,0xe2420e11100420412213e110040012414014221221355340012200502205fd1ec0e11e0214112211052e040220fd1ec4122192524221b0302fd1ed223e0b0b03,0x32b0e24b0b00b0e04b004c1b0b0c14b0e00b00e1220e2504054402205fd1ed002e10e3442e10e1460e02270e0b602277220b6d00e022722110e12233fd070b21,0xf11f724e1f30fd1ef01fd071c7651212f31c514214fd072c2fd1f01f89c54e0f610f72fd1ef10e1422870b6f480e022fd1f10f720e2fd1f222c5c55f323c5c53,0xfd073c7651212f8afd1f3c514e01fd14afd1f4f7200440e1422870b6faf0e022fd1f5010fd1f6fd1f70e122c5c5]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5:List (List Nat):=[[y8,y9,y1,y0,y2,y3,y5,ya],[y8,y9,y1,y0,y3,y5,y6,y4],[y8,y9,y1,y0,y3,y6,y4],[y8,y9,y1,y0,y3,y5,yb],[y8,y9,y1,y0,y2,y3,y5,yl],[y8,y1,y0,y2,y3,y5,yk,ya],[y8,y1,y0,y2,y3,yk,y6,y4],[y8,yF,y1,y0,y2,y3,y5,y4],[y8,y1,y0,y2,y3,y5,yk,yb],[y8,y1,y0,y2,y3,y5,yW],[y8,y1,y0,y2,yO,y3,y5,y4],[y8,y1,y0,y2,y3,y5,yQ],[y8,ym,y1,y0,y2,y3,y5,ya],[y8,ym,y1,y0,y2,y3,y6,y4],[y8,ym,y1,y0,y2,y3,y5,yb],[y8,ym,y1,y0,y2,y3,yl],[y8,y0m,y0,y2,y3,y5,ya],[y8,yD,y0,y2,y3,y5,ya],[y8,y1,y0,y2,y3,y5,y6,ya],[y8,y1,y0,y2,y3,y6,ya],[y8,yx,y1,y0,y2,y3,ya],[y8,y1,y0,y2,y3,y5,ya,yA],[y8,yj,y1,y0,y2,y3,y5,ya],[y8,yj,y1,y0,y2,y3,y5],[y8,y1,y0,y2,y3,y5,ya,yW],[y8,y02,y1,y0,y2,y3,y5,ya],[y8,y02,y1,y0,y2,y3,y5],[y8,y1,ye,y0,y2,y3,y5,y4],[y8,yg,y1,y0,y2,y3,y5,y4],[y8,y1,y0,y3,y5,y6,yb],[y8,y1,y0,y2,y3,y6,yl],[y8,y1,y0,y2,y3,y5,yr],[y8,y1,ye,y0,y2,y3,y6,y4],[y8,y1,y0,y2,y3,y6,yi,y4],[y8,yG,y1,y0,y2,y3,y6,y4],[y8,yg,y1,y0,y2,y3,y6,y4],[y8,y1,y0,y3,y6,yb],[y8,y1,y0,y2,y3,y6,yr],[y3B,y1,y0,y2,yc,y3,y5,y4],[y1,y0,y2,y3,y5,y3C],[y9,y1,y0,y3,y5,y4,yA],[yD,y1,y0,y2,yc,y3,y5,y4],[yj,y1,y0,yc,y3,y5,y4],[y0j,y1,y0,y2,yc,y3,y5,y4],[yB,y1,y0,y2,yc,y3,y5,y4],[yB,y1,y0,y2,y3,y5,y4],[y1,y0,y2,y3,y5,y4,y0T],[y1h,y1,y0,y2,yc,y3,y5,y4],[y1h,y1,y0,y2,y3,y5,y4,yA],[yj,y1,y0,y3,y5,y4,yA],[y0J,y1,y0,y2,yc,y3,y5,y4],[y1i,y9,y1,y0,y2,y3,y5,y4],[y9,y1,y0w,y0,y3,y6,y4],[y9,y1,y0w,y0,y3,y5,y4,yb],[y9,y15,y1,y0,y3,y6,y4],[y15,y1,y0,y3,y6,y4],[y1,y0,y3,y5,y00,y4,yb],[y9,y0u,y1,y0,y2,y3,y5,y4],[y9,y1,y0,y3,y6,y4,yn],[y9,y1,y0,y3,y5,yn,yb],[y0u,y1,y0,y2,y3,y5,y4,yn],[y1,y0,y3,y5,y6,y4,yn],[y1,y0,y3,y6,y4,yn],[y01,y1,y0,y3,y6,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5:LN true stop_T 7 stop_d_7_5:=lSF (nl:=407) (nx:=stop_x_6) (dH stop_P 1434 70 [0x4e10f8bfd1f8f7211f70b2060533fd1f6f62fd1f90fd1fa1415101400450400af7000b5b2060500110033fd1f40fd1f70e0afb00e3fd1fbfd1fcfd1f80a0fd1f,0xd0257020050e040220022fd1f3fd0391f720e1af8c0e2f7200fd1fa053c5c53f63fd1f9fd1fa076f49c53133fd074c7121265fb1f9b0fd1fefd1ff0c511212fd,0x76c765b0fd2001fcdfd1fefd2015fb2fd1ff0fd201c503e422c573f47f643e222c53c533c53c5fd202cc3223c54214fd077c2f65fd203b0fd2041fd20533446,0x3e2422873f47f8d3e022c801fd2063fd204fd207223343f66c5421443fd078c2fd2030fd2061f67fd208c55040fd039fd2040f68fd208c525323e32233fd205c,0x5221c53003b8f8e3e2c533c530e8b6fd0790e27b6b6110e1b6b6337722772e177002e1fd209fd20a2236f69fd20bfd20c3fd20dc5e10042241010fd01a004228,0x822110b6f4a0e022fd2090fd1f822fd20efd20f11030e0fd210fd21122c5c5004b0b040e14b0b0883033b0b00b6f6a0e0b0b0fd20ab0e100b0b0647fce00700f,0xd1f2466f8f0fd210fd1f2220e12201fd1f2022c5c50b6f4b00fd1ef00fd20dfd21100607fb330733c56f6b3c5223e12201fd212c522c533f47f9033c53c53421,0x4fd07a921f6c210fd2131f9bfd20bfd214fd2151212fd07b96930fd2161f91fd20c0050e0121202290e0afb4001212e0003fd1fffd2083fd214fd0391212e00e,0x4100110e02290223b1110f1efd168002202230fd1f9fd215c5c53030e0332e100110e122022b170f1ef330022022c50fd1fa3c5c5fd2170e032e100421446fd0,0x7a921fb60321fd2181fd1fbfd219fd20efd21afd21b56fd07cc7651212fd16bfd219fd1fefd21cc51421446fd07dc2fd203fd21d1f92fd21ec5121296fd07b96,0x930fd21f1f6dfd1fcfd20ffd22010012fd1ed10211011010212b11021201212110af4c101012121021201221fd21afd21cfd21efd2200e1121212120e0100110,0xe0229022b1b1110f1ef4d0022022c50fd1fdfd21bc5c5fd221030332e11142145242044204c1272c170202e24e224c1484847424c14c14884884742c12c12c12,0xc1227720e2f18bbfd07ff7200554e00144cd450445040f6ebbfd07ffd1ef005545484524fd222025fd1734534fd04fbebe551221459446641221064155fb7dab,0x3f2dfd1e5c8fd04ffd04fbebe55daf2d66daf2ddada66f94f93c8fd1f0121255404055454512125515054e0014420cd801cdfd1f12050e1f6fbbfd07ffd1f200,0x55854524502fd044421452fd223fd22440840e01005e084e1f95c04504b55c05e205fd22305525220fd22450411040e01581355310014e050400af7000b5b205,0x50e14400551e581e8b11e881ef005e11edfd179c46fd08022c8fd1f36600556c42266110055404120644cdfd2250580e08585e2404880e0f96bbdcfd1f4050f,0xd225554e0540b555bb5e144560056550e1fd17bbb0050e14801cdfd1f520fd226fd17cbb0fd1dc05dcfd1f6115e605bbf0c50e0dc503535355336505080bbfd1,0x7d0f0cbb0fd227050dc00fd1f7001501fd22685855fd2285e0fd2290858805850e05bbf0c50f0cf0c0f0c55bb0dc505355b158e0418401400484843646b188bb,0x48040f00f970f0cf00060fd22a0e1484848646fd22b488408f0c66f000f0cf0c006dc0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6:List (List Nat):=[[y9,yD,y1,y0,y2,y3,y5,y4],[y9,y1,y0,y3,y6,y4,ya],[y9,y1,y0,y3,y5,ya,yb],[y9,y1,y0,y3,y6,y4,yl],[y9,y1,y0,y3,y5,y4,yr],[yv,y9,y1,y0,y3,y5,y4],[y9,y1,y0,y3,y6,yi,y4],[y9,y1,y0,y21,y3,y6,y4],[y9,y0s,y1,y0,y3,y6,y4],[y9,y1,y0,y3,y6,yM,y4],[y2r,y9,y1,y0,y3,y6,y4],[y9,yu,y1,y0,y3,y6,y4],[y9,y1,ye,y3,y6,y4],[y9,yg,y1,y0,y3,y6,y4],[y9,yg,y1,y3,y6,y4],[y9,y1,y0,y3,y6,y4,yr],[yv,y9,y1,y0,y3,y6,y4],[y9,y2s,y1,y0,y3,y5,y4],[y2t,y9,y1,y0,y3,y5,y4],[y9,y0J,y1,y0,y2,y3,y5,y4],[y1,y0,y2,y1W,y3,y5,y4],[y1,y0,y2,y3,y5,y2c],[y2u,y1,y0,y2,y3,y6,y4],[yu,y1,y0,y2,y3,yk,y4],[yF,y1,y0,y3,y6,y4],[y1,y0,y3,yk,y6,y4,yb],[y0H,y1,y0,y2,y3,y6,y4],[y1,y0,y2,y3,y5,y4,y09],[yF,y1,y0,y3,y5,y4,yb],[y0U,y1,y0,y2,y3,y5,y4],[y1,y0,y2,y25,y3,y5,y4],[y1X,y1,y0,y2,y3,y5,y4],[y1,y0Z,y0,y2,y3,y6,y4],[y1,y0,yO,y3,y6,y4],[y1,y0,y2,y3,y5,y4,y0a],[y1,y0,y2,yO,y3,y4,yl],[y1,y0,y2,y3,y6,y4,yQ],[y1,y0,y2,y3,y5,yQ,yb],[y0V,y1,y0,y2,y3,y5,y4],[ym,y1,y0,y3,y6,y4,yb],[yv,ym,y1,y0,y2,y3,y4],[ym,y1l,y1,y0,y2,y3,y4],[y1,y0,y2,y3,y3D,y4,ya],[y0m,y0,y2,y3,y5,y4,y08],[yp,y0m,y1,y0,y2,y3,y5,ya],[y1m,yD,y0,y2,y3,y5,y4],[y1,y0,y2,y12,y3,y5,y4,ya],[y1,y0,y2,y3,y5,y3E,y4,ya],[yp,yD,y1,y0,y2,y3,y5,ya],[yD,y1,y0,y2,y3,y6,y4,ya],[yx,yD,y1,y0,y2,y3,y4,ya],[yD,y1,y0,y2,y3,y5,ya,yb],[yD,y1,y0,y2,y3,y5,y4,yA],[yj,yD,y1,y0,y2,y3,y5,y4],[yD,y1,y0,y2,y3,y5,y4,yW],[y02,yD,y1,y0,y2,y3,y5,y4],[y1,y0,y2,y12,y3,y5,y4],[yD,y1,y0,y2,y3,y6,y4],[y13,y1,y0,y2,y3,y5,ya],[y1,ye,y2,y3,y5,y4,ya],[yg,y1,y2,y3,y5,y4,ya],[y1,y0,y3,y5,y6,ya,yb],[yj,y1,y0,y3,y5,y6,y4],[y1,y0,y2,y3,y6,yM,y4,ya]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6:LN true stop_T 7 stop_d_7_6:=lSF (nl:=407) (nx:=stop_x_6) (dH stop_P 2043 64 [0x404220644cdfd22c110035454880e058fd180bbdcfd1f8050fd22c58554040e0b555bb5e144560056550e256fb8bb00560e24110033dc64335453fd183d3dcfd,0x1f9060fd22d664545b566d35e064055006635533fb9d36fd080dcfd1fa6e0556fd22e6fd0800e15e58405600bebefd185f12fd1df5bebef125055065e04545e0,0xb156f98c465050fd22f45845e0b165b555c44405fd2300356399559569433545835630605fd187f0965490559b1498495656440650654115401e100330e14504,0xaf7000b5b2050e450099a5110036e0b44335456f9afd2276fd188d10505e06e1fd2314685456fd232b566d1006fd23306fd2340405fd1e4004800405fd2350,0x4800af7000b5b2060e11100330e456e0a455fd236458511003559b15fd22a5645545f455b50e05fd237fd238550dcfd189f4505059559b1fd23954545448440,0x454945849845fd22848548849f19fd18afd0369fd0369669fcffd1e6fd1fbfcf49849898b148489e2f199fcf96fd23a9b1655c4659949495606505e065644065,0x6556fd18bfd0376595694985456565655c4b165659569955965fd2296fd22b596969e28896969f09fbafd0379fd03796fd23169b1fd041fd1e7fd1fcfd04199,0xf0999b19f099fd041969611006366dc64335456fd23bfd190d36fd239dcfd1fd060fd23c66fd23a664685456fd23d6d3b566d35050e055343595b140fd23e504,0x5545f125b500561100be3be95dcfd191f12fd2335be9b1be9f125055050bb0e0505fd23f0e040e15500505006040e54542645fd044fd22d55224212776645492,0xe166f5b661221064116713232f0323f032272273232e2f03b9bcf0372273bcbc32732f032f037f03c5fd240f033b4f037f0323272e3732e04524426f5b224012,0x212640122fd2402210252e1fd017bcb0322564455ba33cc5e43535cccc113355cc55cc615651585e006565535e0065fd2416b956556c7c4fd197fd038c7fd038,0x5665fd04afd1e8fd1fefd04a65655b15e0b165655665c7c4c7fd04a5656fd198c412126ccc8fd1ff3e166fd08566556612126cc6006e0016c816006e0b905e03,0x5512214534bc406bc6b94122106405533f71daccccbcbcbef26b9bef265533c8daccccfd19af02f025fd086fd200121255434355fd2415e14545f02512120505,0x455652200226e1155115500fd19bc46fd080fd086fd201665e16c46655122143345512215005e041564fd19df0265fd086fd2025e3b35565651212fd19eda6b9,0x664549bebe556e2da1221064145f2d16da124e00142212211550156122775e12255f5c5565654e12e05f542e054214240225f5c41221025212215e1b032e1455,0x4415514c2c2fd19fc2e05665fd04cfd1e9fd203fd04c484434454548545b14545454540545345fc14855665c2e15656fbcf93fd087fd204121255404055fc15e,0x1121205054422fd1a1f02fd087fd2056633556e1221105500be533fd1a2f93c8fd20612125e14e0041335c8fd24355455fc145512125505054465fd1a3f93003,0x355004465e0fd243554545335e000441221401455122115501544fd1a4f93c8fd20755651221331221066015c8fd2436510056fc1650fd1a5c2c8fd208336655,0x445e03445bee4562bee22be11fd1a6fd051bee1b05300b0b03366b0e053b053363be3e30e31010cccc0161e00e51cc1cc03e206020e25fd24411001105400154,0xfd088d6655fd08907fd24422c100c1cd0070e0500fd2450660e04103360331b74fc22405fd08a21fd24508012cdfd20920fd2470fd248b0b0800b0cdfd20ab00,0xe160605cdfd2470600cd2014206060cdfd24836633fd08b2012206363fd08c502242120e2640402e106fd24900122136631041224014420fd249224012212629,0x12284212011c122c1cd02e20fd22cb03224e000480e2b740040e2fc2b6b6110022fd1a7fd03ef05fd20b52725e0115e2f05fd24a5e1f055e0b35544225522551,0x55115500fd1a8fb5fd1e15f34fd20c5e5fd24bfb55e26556fd1a9bb0605650033565e3fd24a55005050566565005e1065095950050b15011505335e033553356,0xfbdbb0605dcfd20d5e5fd24b56650e065065fd24c8536066b10fd24dfd24e252]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7:List (List Nat):=[[y1,ye,y2,y3,y6,y4,ya],[yg,y1,y2,y3,y6,y4,ya],[y1,y0,y3,y6,ya,yb],[yj,y1,y0,y3,y6,y4,ya],[yj,y1,y0,y3,y6,y4],[yS,y1,y0,y2,y3,y5,ya],[yj,y1,y0,y3,y5,ya,yb],[y1,y0,y2,y0W,y3,y5,y4],[y2d,y1,y0,y2,y3,y5,y4],[y1,y0G,y0,y2,y3,y6,y4],[yp,yg,y1,y2,y3,y5,y4],[yp,yu,y1,y0,y2,y3,y6,y4],[yp,yg,y1,y2,y3,y6,y4],[y1,y0,y2v,y2,y3,y5,y4],[y1,y0,y0b,y2,y3,y5,y4],[y1,y0,y2,y3,y5,yL],[y1,y0,y2,y3,y5,y4,yR],[y1,ye,y0,y3,y5,y4,yb],[y1,ye,y0,y2,y3,y4,yl],[y1,y0,y2,y3,y5,y4,y0c],[y0J,y1,y0,y2,y3,y6,y4],[y2w,y1,y0,y2,y3,y6,y4],[y1l,y1,y0,y3,y6,y4],[yN,y1,y0,y2,y3,y5,y4],[y1,y0,y04,y2,y3,y5,y4],[y1,y0,y2v,y2,y3,y6,y4],[yg,y1,y0,y2,y3,yM,y4],[y0D,y1,y0,y2,y3,y6,y4],[y1,y0,y3,y6,yM,y4,yb],[yv,y1,y0,y2,y3,yM,y4],[y0E,y1,y0,y2,y3,y6,y4],[y1,y0,y29,y2,y3,y6,y4],[y1,y0,y0b,y2,y3,y6,y4],[y1,y0,y2,y3,y6,y4,yL],[y1,y0,y2,y3,y6,yL],[yu,y1,y0,y2,y3,yi,y4],[yu,y1,y0,y3,y6,y4,yb],[yu,y1,y0,y2,y3,y4,yr],[y1,y0,y1V,y2,y3,y6,y4],[y1,y0,y2,y0k,y6,y4],[y1,y0,y2,y3,y6,y4,yR],[y1,ye,y2,y3,yi,y4],[y1,ye,y0,y3,y6,y4,yb],[y1,ye,y0,y2,y3,y4,yr],[y0j,y1,y0,y2,y3,y6,y4],[y1,y0,y3,y6,yi,y4,yb],[yB,y1,y0,y2,y3,y6,y4],[y1,y1Y,y0,y2,y3,y6,y4],[y1,y0,y2,y3,y6,y4,y0d],[yG,y1,y0,y3,y6,y4,yb],[yv,yG,y1,y0,y2,y3,y4],[y1,y3F,y0,y2,y3,y6,y4],[y1,y0,y2,y3,y6,y4,y0c],[yg,y1,y0,y3,y6,y4,yb],[yS,y1,y0,y3,y6,y4],[y1,y2x,y0,y3,y6,y4],[y1,y0,y3,y6,y4,yb,yA],[y01,y1,y0,y3,y6,y4,yb],[yv,y1,y0,y3,y6,yb],[y1f,y1,y0,y2,y3,y6,y4],[yN,y1,y0,y2,y3,y6,y4],[y1,y2a,y0,y2,y3,y6,y4],[y1,y0,y04,y2,y3,y6,y4],[y1,y0,y3G,y2,y3,y5,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7:LN true stop_T 7 stop_d_7_7:=lSF (nl:=407) (nx:=stop_x_6) (dH stop_P 2681 109 [0x225f23fd1abfd03ef05fd20e5e02fd24f25e0115e2f05fd2505e3fd251f055e0b35544225522551551155005f41fd1acfb5fd24c5f34fd20f5e0f34fd2525e3f,0xd253fb55e26505f2106f2e0bbfbe0d5bb060500500fd2470fd25400fd01a065bb6bb55fd2505e0fd2520e180568005665d555bb06605b155b1506500bb0b2568,0x115035e1880e05f17fd1aebbdcfd210050fd2485bb5e0050e0f0c55bb5e1650156015850e06565535e0b105bb68005060bbfbf0f0cbb06050dc00fd2110656,0x55fd2515e0fd253056056650f0cf0c00650e04004800b70e4fd2550e5b6b611b6003fd25400565056550e156fd1b0bb00560e31212fd1b1f02fd087fd2125540,0x405e3b355122145e100154165124e00142212213663100122002206fd256004e11210f562e14214240220fd256412219262122108b03226e3552266226411fd1,0xb2f0d6f266e0f264fd257420fd22ab394264fd25806f266e3fd22b6655226622441186fd1b3f0d6f266e086f261e02140e3110e1400412213342100100a32242,0x1255772e145541221054115715502020202e072270202e20550922935532572022909b103b127023292e3702fd1bbfd04df05fd21312124e0041886643431212,0x9930304422fd1bcf19f05fd2146e0272660e0616610e066fd085665f05fd24a656e0b1664422fd1bdfd049f05fd21566336272611366366f05656b3656b166be,0x9fd1befd08f6b1f34fd21612126e15545456643436b11212304099224524420f5e224012212010122b1221e02e1fd0442e10fd22db0322122135435fd23b3340,0x1221330013413343e55e13e3650133013e283e40e13e10030303303303030300306d36f026e10330b166b1033003e0b10122155453e0541221350e0541694fd1,0xc0fd04565f34fd2175e1fd22e5e2655651212fd1c1fd052c859955bebe5c85405e0412215005be4145f2d15e1fd05251e02141010fd0580e1110e050990e0400,0x50b941221954210010300a5116e1b436e1b1b16fd1c2fd046996e1fd23144fd24c6e1b16fd046122422455f9a35401221901416512256fd1c3fd0475e1fd2322,0x25e065565221012e2116e022662061212112262fd259223b02102e0fd25a1200220312011c8b1223b01162112e10fd233bebe0202fd2592e11e0221425424022,0x341221021122112e10fd234fd24d2b0302fd25a2e1621e0214110e1110050fd235550e040050fd1e4412214259100103006522421255f575f80fd1c4fd01b22,0x5522995405e0b941221054115fd25b155fd25c5112e312120fd23725fd25824542b03202fd25d02b12402dd4112e212122b19220112202020b120f7f2e0fd1c5,0x22fd0480202e20b155fd23809229955925fd25e202299b1b12b1fd25f0b129292e3b102564455f0855fd0905e4f585f99fd09011559955fd26055fd2612e0fd2,0x5c261221e122fd25d2210220dd21e02212102211fd260b1520fd22a2292b1223b0202e0620dd2122122101e02102e1110fd2395522b03294e12e06f592292e04,0x2418e12e04022334122fd1c7221b592121221b0b12e142544826fa6422fd1c722fd2629262e2484484424945849845fd24f48248249fd26398b146fd26448292,0x92e36fd2659b128fa7fd1c8fd04df05fd2181212884e00418b16f05fd26686480643fd267312129e00914e08844866f5a49fc9fd1c9fc99fc9b355b3fd04efd1,0xeafd219fd04e48448449849858b34848494958b346fd268486959fc99fc99fc9fd04e5b3b3fd26951212fd1caf19f05fd21afd26a6e0162fd264261b26616f05,0xfd26666104006433066fd268665f05fd2506546468969b1b196964422b16fd1cbfd049f05fd21b6e2362fd26526116e3fd23af05656b3656b166be9224524426,0xf5b224112212641122fd26b2210252e06f8122fd1cc2e0622fd017fd22fb0b422fd1cdc46fd2601212c8fd21cfd26c6e0fd2686e1556e0c41212665e161066c8,0xfd26d16006e0b915512214594da406c86b941221064155dafcbfd1cfdab3fd261fd1ebc8dafd230bef26fd269bef2655f2df2d6c8fd26dda6dae1664e12e05f5,0xd2e054214241225f5c41221125212215e1b052e15fa8fd1d0f93c8fd21d12125e14e00415e0c8fd26e55455fc1450512125515054412216612216615c8fd26e6,0x510156fc16500fd1d1c2c8fd21efd26f6e25544565c8fd2705656445bee25be562bee22be11bef24fd1d2fd051bee0c8fd270bebe2e052e19242542402233412,0x21921412216622b0622b16fd1d3fd08f6b1f34fd21f12126e15545456e0b1466dd46036b112129e00419912216612216691069b1b11066dd3600fd1d4f096b1f,0x34fd220fd2716e25f34fd252656e1fd22b6b19e31e581eab11efc0fd26afd26cfd26ffd27111fd2541ec41001440040eb408404040040b140e0b240e04848464,0x6408040e0fd09166fd0910eb12126650e060e01212050566360e068068122100122136e10bb60e66e0040060e06600606604400b190095fd2729b159e10e2690,0xe05060f12fd1d609f1206fd25909b10e195699b155fd2709056099f1299b10690e06900224524420f5e21411221201e022b1221021210f822e1fd044202e10fd,0x23cb0322122155455fd23b354012219500154169456fd1dafd04565f34fd2215e1fd23d5e2655656522112202e04254240220341221021e02210fd23eb032212,0x125faafd1dbfd052c859955be9b1be95c85405e0b9412215005be4145da15e0c8fd27255fd05251e02140e1110e1400412213e1104100]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8:List (List Nat):=[[y1,y0,y3H,y2,y3,y5,y4],[y1,y0,y2,y3,y2b,y4],[y1,y0,y3I,y2,y3,y5,y4],[y1,y0,y3J,y2,y3,y5,y4],[y1,y0,y3K,y2,y3,y5,y4],[y1,y0,y2,y1Z,y3,y5,y4],[y1,y0,y2,y0K,y3,y5,y4],[y1,y0,y0K,y3,y5,y4],[y1,y0,y3L,y2,y3,y5,y4]]
set_option maxHeartbeats 0 in
theorem stop_l_7_8:LN true stop_T 7 stop_d_7_8:=lSF (nl:=407) (nx:=stop_x_6) (dH stop_P 272 74 [0x2242120e32e140041221355310410efc0fd23f06565e20ef0056650e512120e650550400504122145531041001e02140e111003300400412213e02100100a322,0x42123e12e14554122103311331532242120e2645452e103f5e001e02210e0110013e112123e35e1454535335656353fd23b3e51221350e034133463ef905e165,0x653e1fd2733e2565633fd2743e6fd0923ea12123e55e063e05345541221300353413345363]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7:List (List Nat):=(((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ stop_d_7_3)) ++ ((stop_d_7_4 ++ stop_d_7_5) ++ (stop_d_7_6 ++ (stop_d_7_7 ++ stop_d_7_8))))
theorem stop_l_7:LN true stop_T 7 stop_d_7:=(LNa (LNa (LNa stop_l_7_0 stop_l_7_1) (LNa stop_l_7_2 stop_l_7_3)) (LNa (LNa stop_l_7_4 stop_l_7_5) (LNa stop_l_7_6 (LNa stop_l_7_7 stop_l_7_8))))
def stop_x_7:=t16 stop_d_7
set_option maxHeartbeats 0 in
theorem stop_n_7:521=stop_d_7.length:=by decide +kernel
def stop_d_8_0:List (List Nat):=[[yt,yC,y0,y2,y3,y5,y4],[yo,yC,y1,y2,y3,y5,y4],[y1,y0,y2,y1t,y3,y5,y4],[yC,y1,y0,y2,y0A,y5,y4],[yC,y1,y0,y2,y3,y0l,y4],[y1,y0,y2,y3,y5,y0l,y4],[y1,y0,y2,y3,y0l,y4],[y2e,yC,y1,y0,y2,y3,y4],[y1,y0,y2,y3,y5,y4,y3M],[y3N,y1,y0,y2,y3,y5,y4],[yC,y1,y0,yf,y2,y3,y5,y4],[yC,y1,yf,y2,y3,y5,y4],[yC,y0,yf,y2,y3,y5,y4],[yC,y1,y0,y2,y7,y5,y4],[yC,y1,y0,y2,y3,y5,y4,ya],[yC,y1,y0,y2,y3,y5,y6,y4],[yC,y1,y0,y2,y3,y6,y4],[yx,yC,y1,y0,y2,y3,y4],[yt,y1,y0,yf,y2,y3,y5,y4],[yt,y1,yf,y2,y3,y5,y4],[yo,y0,yf,y2,y3,y5,y4],[y0,yf,y2,yw,y3,y5,y4],[yd,y1,y0,yf,y2,y3,y5,y4],[yd,y0,yf,y2,y3,y5,y4],[y1,y0,yf,y2,y7,y5,y4],[y1,y0,yf,y2,yc,y3,y5,y4],[y9,y1,y0,yf,y2,y3,y5,y4],[y1,y0,yf,y2,y3,y5,yk,y4],[ym,y1,y0,yf,y2,y3,y5,y4],[y1,y0,yf,y2,y3,y5,y4,ya],[y1,yf,y2,y3,y5,y4,ya],[yp,y1,y0,yf,y2,y3,y5,y4],[yp,y1,yf,y2,y3,y5,y4],[y1,y0,y2,y0r,y3,y5,y4],[yP,y1,y0,yf,y2,y3,y5,y4],[yP,y1,y0,y2,y3,y5,y4],[y1,y0,y2,y3,y5,y3O,y4],[y1B,y1,y0,y2,y3,y5,y4],[y1,y0,y2,y3,y5,y4,y08],[yI,y1,y0,y2,y3,y5,y4],[y1,y0,yf,y2,y3,y5,y6,y4],[y1,y0,yf,y2,y3,y6,y4],[yx,y1,y0,yf,y2,y3,y4],[y1,y0,yf,y2,y3,y5,y4,yb],[y1,y0,yf,y2,y3,y5,y4,yl],[y1,y0,y2,y0n,y3,y5,y4],[yt,y1,y0,y2,y3P,y5,y4],[y1,y0,y2,y3,y5,y3Q,y4],[y1,y0,y2,y3,y5,y4,y2f],[y1m,y1,y0,y2,y3,y5,y4],[yt,yo,y1,y0,y2,y3,y5,y4],[yt,yo,y1,y2,y3,y5,y4],[yt,yo,y0,y2,y3,y5,y4],[yt,y0,y2,yw,y3,y5,y4],[yd,yt,y0,y2,y3,y5,y4],[yt,y1,y0,y2,y7,y5,y4],[yt,y1,y0,y2,yc,y3,y5,y4],[y9,yt,y1,y0,y2,y3,y5,y4],[yt,y1,y0,y2,y3,y5,yk,y4],[ym,yt,y1,y0,y2,y3,y5,y4],[yt,y1,y0,y2,y3,y5,y4,ya],[yp,yt,y1,y0,y2,y3,y5,y4],[yt,y1,y0,y2,y3,y5,y6,y4],[yt,y1,y0,y2,y3,y6,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0:LN true stop_T 8 stop_d_8_0:=lSF (nl:=521) (nx:=stop_x_7) (dH stop_P 5289 20 [0x100b2008401411011010101e140844040441041040040041414e25a481434340414041400400404113131e2001470b22704e22747143434274101004e2104104,0x400410401421411011012121e14241400400404112121e200140800440e1440e240ec40448440484740484b64643404040040404004004004004007400b540,0xe0b3f1a40e03ba40e040e0b66b630e51004074040404010ab240e03f1440e03f4f40104010e081040401411011010101e14e2774714343404140414004004041,0x13131e2001100408404040404010af144010afd093003ba40104010e081040401411011010101e14e28a481434340414041400400404113131e200103030e233,0x3300330033003300330e26606b86a3e0b3383e2ba373303300606003b30033003b300330e13e0b83a3e273b5330330e33e10e13e10e0f1f080e2af200afd093,0x3030e28808fd0938a3b3830f2a800a0a0b3f1a03f9f0e13b8a30cea00330030fd093100143344030f9e004013311001100408404040404010af4f4010aba401,0x4010e08104040141101101e14e28a481404140414041e3001001010110110101010110110101010e217e113e110e081100b7071010010e310e01010e2101313,0x1e20171b5101001100303101001004074040404040107d84010b5b240e03db40e03ba100400140401411011010101e14e2774714343408410404140040040411,0x3131e2001002207f4e0e327207c0003f1f003b420021002474e0004007f1b007fd09603030e1110e112213e11001400417713e110010010e17f3610101101101,0x100110101207121211011012121e102021272713232122112210e3100112121e200147788f21f2b4484844784884384384040e14e254545434540455475753,0x5530570464645843840403663077003301004074040404010af0640e03f2040e03d240104010e0f1b1040401410a10101101014e277471434340414041400400,0x404113131e20010e0770e37fd09800cfd6003f2a003f0140804080077050e31010774141e00e1404017173e1440e0610301030e0af28009b240e03b340e03b14,0xe06b340e09b10e250011001010101006a6464346464040330300161316174410011001100408410b240410f04404010af284010b5b240e0b3f1a40e0b1f1540,0x104010e08104041011411011010101e140448448a481464640414041003400401161a1e200140030f37030ba40e24334030b633b60e44084040404040e0afd09,0xb40e0b5b240e040e28004040040e74e28a48b6404040404040e480e327207c0030320021002570580e512213e110010e115713e110010010e17b210101101101,0x1011010120712010211011012121e102021272713232122112210e3100112121e2001478277b2448474424246454274275874e2245454545747242542e15252,0xe2424645845846425262e36520e1550080227006225e225767207025720270b2227202e15252e20c07022605c005c0207072e20202e25262e36520e050807822,0x27207c00303200210100606020720e07f1c007c003030e1110e317713e110012203f070e085068e107707fd09c0ac003030e55506565355305f166f0a0e055,0x75753553057006707605c0f10f0b0c03c00e1366307700330e0f1b00272770270f1c22770202e072720e1f22f3807722773b4b4327e1200277f2c202727272,0x733277b4232027272002270b4f7403b420023272e33320404e05504820247f22c00050c050e0585485e0fc845482570e0240b55c05e205fa005e182253553258,0x240824270e3558225355325820404e055f38c00e0550584554b55c05e205fca055f7555f395353565e0b4b4cc505b920257335e0353e05b95e1c75b4553ba5e0,0xb3355ba25703023e05f503550505cc5a2525525b9202203e205508225e025823434e055b4b433553553584554d75b45355335f76355f3b505025775e07e105f7,0x7202570e0550722535535257f2e2e005507575355350b7557f17055b72570e02005e1050572523535752770270f162e07227020227227200f3c200270252e072,0x7232522702272057b7b720020022705fa103f1d20f7802705053272e272522332353577f2e0220220e188072273b983550402474466770e088072273b983257f,0x2e5246647e1366307708800220e388072273b9837f2e72770270f0a2e072270202e20272e072723272202e0002270f79f7a03f5120023272e333202020202277,0x2272270202e20550e16225e225625c07022605c005c020022727272753275b423202727205262e365250c025270550e2227225355325720505652575277005e0,0x702572077575e205702255f3d557500576700585c00e15776b557675b5535b35b353005f7b6f3e0e050600700707f2c07c006050e25fc850c06565e205600670,0x7605c0fa2fa30c05c000fa40c0056650770065032323232e0722732322772e15e162253553e12562522635b353b45027205f5226523262272727272e15b47233,0x22027272030576730585b43033505b45b3506b557675b5577305b46b3303536363537b437b43373373e15e1656535b353b43563565635b353b43653367637377,0x3e0b33b4302020202e07227020227227227705507225355325720e122705f2f03b420020027205fa53272e3727272723323327235b42772027272078270020e0,0x277f3e202727272733277b32327702020202e072270202e072270fa0fca072273f50f76327f1772702270f53f7d03f3f20f400273272e0722723f54327050565,0x3535f10b4c002020202005e8f7950b15e0fa2095c0953b125b355b323b159b125755b329705f53003053b433f55552a252a2002f7e522f235200800282880c02,0xc00f07c0f0b2e0f7422c00202e20e1c055f7508225e225fa18f7a20c00b22c05f3dc0fa3202b52c02c02b55b12b35b32b1202f2f2f7d20022a5c0b420f410c02,0x52a2e3f56520b0b0035b435b433b0b4b035b45b4c03b0b0ab033b000800b08b0880b0c00c0b0e0b4b0b0c0b0e10e15508b0b05b05f1d8f51b000b0c05c0b00b0,0xb5b0c0b0c0b0b5b00b0b4b0f3fb000b0b0ab000b0e20e0606207020e22020e0f3950f780e0580e270fa407e136630e170f400e120770f3e200220f55f410e020,0x2e002720f2330e13063663e022330202003f3b3e058306607e13e173b33303373f5403e023773b3233f7e30f23032232723232e0330ef01f570e370800b656b6,0x35530ebf7ff580ea70e0b50e0b30e030e5b66b630e510e1710e010e010ab2100310031010101010e2fd05610010011011010101e10e1157e013e1100110010e3,0x100113131e200103030e233033003003003300330e2550656533b33e3738330330060603b3033003b300330e13e473b5330330e23e10e03e1001001001010110,0x110101010110110101010e217e113e110f800101007081010010e3100110e21013131e20171b51010011003031010010e1710e010e010107d81010b5b2100310,0x3100100100101011011010101e10e1157e013e1100110010e310e01013131e200107f4e442240040027207b20303200250110e117713e1170f5900101402574,0x4007fa6007fd09d03030e512213e110010e17f361001010110110101011010127020201272712323127210121211011012121e22210e3100112121e20018fd,0x568f2b577400407fd0560afd05603030e1400448484474746434784084e25454543454046464584384040366307700330e070efd080b65767b635530ef11b66,0xb630e51100b2101010e010080e011011010101e100c010e010e011011010101e10e115a6a13e1100110a0010e03fa70e1100113131e200110e1710e010e010af,0xd09e100310031010101010e2fa610010010a10101101010e117e113e1100110010e3100113131e20014405400f57004814005710e04800afd09f00b5b205050e,0x1400400140010480e150e058050015713553100150c04100408100501571355310014405400400afd0a000b5b205050e140040e25005805f5a0e13e05353533b,0x8fd0a133c7ba3e0b33e0ba13035713035ba3e4553e21303135b95b83353e0530505b83151735133153b4133133055015715313314435453433b8fd0a233d7c23,0xe5433453e058353353e00e0570e37fd09800cfd603030e0f800e0b710e05710e05b70e050e310e0105f5b570151e00e515173e1057071001e00e117713e15044,0x774004007fd0a300cfd603030e140040e17715010e250e0f7f0e0b100af28009b210e03b310e03b110e05b310e09b10e45101030010101010055a35535e10e1,0x3303001a131715001001100110e1c010e1f5810e1b21010af281010b5b2100b3100b11010101010e281100110fa7011011010101e10e1f5a015a8a15e1100110,0x100310e111a151e2001]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1:List (List Nat):=[[yx,yt,y1,y0,y2,y3,y4],[y1,y0,y2,y0f,y3,y5,y4],[y3R,y1,y0,y2,y3,y5,y4],[y1,y0,y2,y3,y5,y3S,y4],[yo,y1,y0,y2,y3,y5,yy],[y1,y0,y2,y3,y5,y4,yy],[y1,y0,y2,y3,y5,yy],[y3T,y1,y0,y2,y3,y5,y4],[yo,y1,y3U,y0,y2,y3,y5],[yd,yo,y1,y0,y2,y3,y5,y4],[yo,y1,y0,y2,y7,y5,y4],[yo,y1,y0,y2,y3,y5,y4,ya],[yo,y1,y2,y3,y5,y4,ya],[yp,yo,y1,y2,y3,y5,y4],[yo,y1,y0,y2,y3,y5,y6,y4],[yo,y1,y0,y2,y3,y6,y4],[yx,yo,y1,y0,y2,y3,y4],[yo,y1,y0,y2,y3,y5,y4,yb],[yo,y1,y0,y2,y3,y5,y4,yl],[y1,y0,y2,yw,y7,y5,y4],[y1,y1p,y0,y2,y3,y5,y4],[y0L,y1,y0,y2,y3,y5,y4],[y1,y0,y2,yw,y3,y5,yk,y4],[ym,y1,y0,y2,yw,y3,y5,y4],[y1,y0,y2,yw,y3,y5,y4,ya],[yp,y1,y0,y2,yw,y3,y5,y4],[y1,y0,yw,y3,y5,y4,yb],[y1,y0,y2,y3,y5,yM,y4],[y3V,y1,y0,y2,y3,y5,y4],[y1,y0,y2,y3,y5,y4,y3W],[y0v,y1,y0,y2,y3,y5,y4],[y1,y0,y2,yw,y3,y5,y4,yl],[y1,y0,y0g,y2,y3,y5,y4],[y1,yK,y0,y2,y3,y5,y4],[y1,y0,y2,y3,y5,y3X,y4],[y1,y0,y2,y3,y5,y4,y05],[yd,y1,y0,y2,y7,y5,y4],[yd,y1,y0,y2,y3,y5,yk,y4],[ym,yd,y1,y0,y2,y3,y5,y4],[yd,y1,y0,y2,y3,y5,y4,ya],[yp,yd,y1,y0,y2,y3,y5,y4],[yd,y1,y0,y3,y5,y6,y4],[yd,y1,y0,y3,y6,y4],[y1,y0,y2,y7,y5,yq,y4],[y03,y1,y0,y2,y7,y5,y4],[y1,y0,y2,y7,y5,y4,yh],[y0,y2,y7,y5,y4,yh],[y8,y1,y0,y2,y7,y5,y4],[y8,y0,y2,y7,y5,y4],[y1,y0,y2,yc,y7,y5,y4],[y9,y1,y0,y2,y7,y5,y4],[y1,y2h,y0,y2,y7,y5,y4],[y1,y0,y2,y7,yT,y5,y4],[y2i,y1,y0,y2,y7,y5,y4],[y0P,y1,y0,y2,y7,y5,y4],[y1,y0,y2,y7,y5,yk,y4],[ym,y1,y0,y2,y7,y5,y4],[y1,y0,y2,y7,y5,y4,ya],[yp,y1,y0,y2,y7,y5,y4],[y1,y0,y2,y7,y0O,y5,y4],[yE,y1,y0,y2,y7,y5,y4],[y1,y0,y2,y7,y5,y6,y4],[y1,y0,y2,y7,y6,y4],[yx,y1,y0,y2,y7,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1:LN true stop_T 8 stop_d_8_1:=lSF (nl:=521) (nx:=stop_x_7) (dH stop_P 5651 30 [0xe03030e33e1030b633b60e6c00e9afd09b0e1b5b20eb80ef20b65a8ab60ed4780844070474067004707f8107b206070e1484484484840404748464648404774,0x67476468fcbf5c486840404867476b5436b34863406f5d4800b5667077006b4027740047847274727436b4476340277fa847270b742708442042272270202e24,0xe22474646474242464684684074727262e36723736363737b437b4337337306730773e16e276b8386683686ba303e0b963867636b363b4606b3606b436833676,0x37b8b5676b57737736773e206b3bcb4302774784748474847274727476b4476b4277b74727e0842642272277262e24e22474646477472424646846846427262e,0x367202020202e0722702022727272720272027088072273b983277f247827277b7002002270fa9f5e03f82270faa0827207f5d00273272272727272727272727,0x3f423b427237b3332727787f59787f837e0fab77fd0a4b47b47e28e277b58b98b47f2487877b58f43f5f8b4f447fac87b57b57e3f84b47277400404847404727,0x4727436b44733277fd0a4420442042272270202e24e224746434742424646843840423262e3332277277fd0a44004048474047274727436b447332e140270084,0x20422722702024772474072472e2372374e224746434246468438326206c04e0604220027207b20303200260c0110e117613e1160f830010161042240e12203f,0x4600277400404f81474047274727437b4473340277fab47270d0402700fa642042770202e072724e2724774bc4347747242474b4f6043b440423272e3332550e,0x8707e13b973077f24770b70e1257057e10202088072273b983424782e08866464672723636442772720227272272320272270b70e1202e07227020227227200,0x200202270f86f2503f8720f880270fd13e0fcc3272e2727223323fad3fae7784487b74040402740804e224746437872774e22747246434027427042042272270,0x202e2424646843840423262e3332550e066fcb660b19b26943866b346863b149766b346769b106fa9f43660c9050533b4b2020202026646464646f86643463b4,0x3368b5262b52624426b4226f11228c040040488f5c48480b2482b2482b5486b3486b14028f5ef5f48280c940280084820f46422f6022b20202e2484484424846,0x4648f25482424668b440f30482b5262e36f312436b433480b0b0046b43486b483b0b0b5b033b0b08c04004048484048b0b248b0b540b08f82f4448b080fc340b,0x80084b004b0b0b4b0b0b2b0e14e2b04848f8748b04b046404b0e260e020e0207067673663060faa0e140060f5d4070e1600220e22020660f880046402206f30,0x4242e00262063044630e0660676723e02373063f42330343363b34373e00603e022330202363346436346432232623232e0330270020e2202002070202e002,0x20e3272700b622b63b4b4320020e222070e320e12202720270027002320202020b62b62e300240e1b20e0404008004040040eb4074040404040e07fd0a740e0,0xb5b240e0b3db40e03ba40e040e044040447747b6464640404040400400400400b66b670ef0070e870e0b50e0b30e030ef41b65767b65e10ef00b66b650e55535,0x35e0b4b46cc020265656363e26606066c4c76b46366b3663ba06025705026736f8936ccb62b626626fd0a8205272500330660400527427500b622b6662f61625,0x53434e0b4c245453663e06e08d76c26366336f4836b4257020e82020570220262e00e3f320e4707070300b70e0f8a0e12570e0277b62b62363606062720e0220,0xe14006274270e0b622b6366360267020404e00046402e06020e460606030e22700220022022002022022020e020020e022706227366320f32020e22272020270,0x220022020e1b7200203262e2020220020e5202032032e072270020022772e10660622736b363b46827276fd14a2762022606d103d13e0207072326227272727,0x2e10e023737220272720e9b40e080e870e0b50070ef41b676b636630ef20b667b6370e62020202e00220020220220220e36227366320020027270e0220e42002,0xe03262e3027272020020027230020020202020e02700270020e020202720270027002320e02020202e002200202e00220e2b622b63f89f48320f8a0200220e4,0x20e020b62b62e0722020faf02060e6220e020206603636630e8606023702330030e0faf0e12370e023322b62b620232e003005006005700670e2af8b0ac00303,0xe55c05c00656535f625fb0305f8c6f630e0575c0006b557675b5335b35b333005f496fb10e060605c003c00e136630c0a0033040878008b2474088008440040,0xafcd0b5b203030e1400404847404887478b5436b348334088fb2f6448080b7448484484846b948348f654804646468b9f8d4838404036630b2b50033003030e2,0x33033003003003300330e26606b86a33b33e3b338330330060603d1033003700330e13e473b5330330e23e10e03e100101010010011011010101011011010101,0xe217713e11001100f4908101070010e03f660e110e01010e21013131e20171b510100110030310100100100f8b100fcd0e010ab2100310031010101010f1c10,0x10e310a10101101010e117713e110011070010e03f670e1100113131e20013e15f62336b93633b8fd0a133c7ba3e0b33e0ba13035b313036b93e153e153e113,0x13e063e06b863f6833060663161736133141053f8e438310153f69331033066017616313314e035fb033483633b8fd0a233d7c23e55343343e06336863f4a3e1,0xe15f8c008f650e17fd09800cfd6030300b70e0fd060010e05f4910e0f6afce05f160e71010770161e07003f8f0e517173e10641060f4b408010160fb3001011,0xe117613e1604e006f6300480e17fd0a300cfd603030e26f0a004004007616016003f6b0013313313b9113113113f0433113e013e0133b1ba11313113f101331,0x131131133113313e0133b11e2b8613e0f683f4a336e11331e03b811331671b171e10e0113e11e03311b2b21f04f041f04f8d11f0411f041f04f041f04cb11f66,0x1f0411f07f0b1fa7f4611f6711fd0aa1f04f041f90f6c1e2fd0aafd0aa1f91fb4fd168f331f8ff6b11fd0aa1fd0aa1e2fb6fd16b102020202237003002323322,0x32320f92f6d0722733f4c3e22727332332022703f4d033002720332002332372232727232e10e023e1220232320100100b4100b410e010e010aba00310101010,0x1010101010a10e231101010e117713e1100110010e310011371331e2001102710271020102010710231023100100f181010e312213e110011027271012210e31,0x11020201012121011711017171010011023231010e0fd171f6e0ce77ce3fd173fb730d0d000770070ce0f94f6f03f950e537b430d077fd17800d077b200330,0x3300d0f181001027102710201020107fd0671023102310010271027102010201071023102310100f18100d00e112213e110fd17901012210e310e0101212117,0x11010301007070e17fd067d603030f18d00f96fd17b0a77a3fd17cfd17d30d0f97d00d0070a0fd17ffd18003fb800fd18200d037a307fd18370d003fb930d04f,0x2204400440fd18570047ab2b20f920df00fd1710f9604d904f98404004fd1874a4fd1884df4fd189404fd0a0f984a4a4d9d94dfd940404afd18a747aa43fd18b,0xfba4fd18ddf340fd18efbb4fd19000dffd191adf0fd192a00fd193df040fd194747004004f98fd09f4afd195747aa43bcfd1964f27bc340fd197fd1984f71004,0xf38044004ab2b20f6d0bc00f6e0fd17b0404f984d904fd19a4a4bc4bc4fd19b404a4a4d9d9fd19cfd19d4d9bcd940fd19e4d90afd19fabc0fbca00fd1a1bc040,0x1710474771474b6141aa171711ce1a1477404a4a401aa43aab8fd1a24ae03d2401ce4a104e17fd1a37471a4b84b84ce414b6414aa4aa4a4117171e2b8b817727,0x727272277277fd0ac7272e07272afd187fd19aa7fd1a3727e1a7b8b4b4b827e1272727fd1a47027207fd1a5ab4fd1a6ab8b4277227e0277b42e273277b423202,0x727202772277fd0ad47a404fd1a74740277437b4477340277fd1a847270d0472774427427e0272e072724e27277fd06b74bc4b847747242474b4fd1a94b8b447,0x427272e3772101717107e010b6a1ab601aa13ab81aa3101ce1a101771771b61b61aa171711ce1a1b6aab61a7e0fd06b7b8e11cece11b6ab61ab6aab6aa1ab611,0x7b81a71e2b8b813b43bc3b43d4b8baba33f4c33d230bf730bc733fd1733fd17c3d4fd188bcd4b8b4bcb83d23bcf273e3fbdbc3b8b4d4b83bffd1abd43d2d40bf,0xfbad40bcfd1ac3fbed433b8fd1aeb83d2b8abf7b8abc73b4b83bcd2f273e20bffbfbcfd1b03040b474730433404fd1b14f27404ab4747b8abcf27d240f27fd1b,0x24f27304b4344b434b8c2c23e3fb73fd17d34e2b44b843bcf273f3a34fd1b3434b44b84bffd1b443d24fd1b5433b8b833b4b83e0fd1b63d230770770e17fd067,0xd603030d00d00fd179d0f970e07700770fd189fd19b0ce7e1ce3fbdfd1b330d00d0fd1b70e370ce0fd1b8fd1b903fd1ba00fd1bb00d000fd1bcfbb00fd1bdfd1,0xbe37ce30d077fd1bf0cea77cea77033033fd1c0fbf33fd1c1fd1c2d0d0fd1b740774700400404fd1c34f71404a7747cea43bcfd1c44f2733d0fd1b7d04770474,0x47fd067d6030300d00d004e27747ce4bc4340d0fd1b70d00474ce4fd1c5f9943fd1c7404037ce3077003300202072072277277b20202e072720aa0b6272b6a,0xb6a2727b6ab8b4b4b8277200720b67b6a70aa0aa207072200b62b62e2b6327b6a23202727202772101717101aafd1c81aafd1c9b67710013ab81aa3101ce1a10,0x17171071071aa171711ce1a10aa017fd1a471ab8e11cece110b670070aab8fd1ca0ae0100117171e2b8b810b40b4030030ab2b2003f4d003d200bf700bd700f9,0x40fd17f00d9e0fd19c0ab4b4a3d2bffd1abbffd1b43d2bdfd1cbbffbabff27bdfd1cc0fd1b8fd1c500b8a0ab8003003d23d23e000fd1cd0d903ab8fd1ceaa3d2,0xbdabf7aabd70b4a0e33fd1cf3d20e1bffd1d0bdfd1d10e0f740f600d900f670ab2b20fd1d20fd1d300f6f0fd18000d9e0fd19d0afd1a6fd1a9afd1d4fd1d5fd1,0xd6fd1d70fd1b9f9900d9a0afd1cad2e000fd1d80d90afd1d9afd1da0fd1dba00fd1dcfd1dd003303d23d2e0f283b83a03300b40b40e1ab2b200f950fb800d9d9,0xab4b4a0fd1bafd1c700a0a0e2b4a0]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2:List (List Nat):=[[y1,y0,y2,y7,y5,y4,yb],[y1,y0,y2,y7,y5,y0e,y4],[y3Y,y1,y0,y2,y7,y5,y4],[y1,y0,y2,y7,y5,y4,y0x],[y1j,y1,y0,y2,y7,y5,y4],[y1,y0,y2,y7,y5,y4,yl],[y1,y0,y2,yc,y3,y5,yq,y4],[y9,y1,y0,y2,y3,y5,yq,y4],[y1,y0,y2,y3,yq,yk,y4],[y1,y3Z,y0,y2,y3,y5,y4],[y2l,y1,y0,y2,y3,y5,y4],[y1,y0,y2,y3,y5,yq,y4,ya],[yp,y1,y0,y2,y3,y5,yq,y4],[y1,y0,y2,y3,yq,y6,y4],[y1k,y1,y0,y2,y3,y5,y4],[y1,y0,y2,y3,y5,yq,y4,yb],[y1,y0,y2,y3,yq,y4,yl],[y1,y0,y2,y3,y5,y4,y40],[yV,y1,y0,y2,y3,y5,y4],[y1,y0,y14,y2,y3,y5,y4],[y1,y2m,y0,y2,y3,y5,y4],[y1,y0,y2,y2n,y3,y5,y4],[y1,y0,y2,y3,y5,y4,y41],[y03,y1,y0,y2,yc,y3,y5,y4],[y03,y9,y1,y0,y2,y3,y5,y4],[y03,y1,y0,y2,y3,y5,y4,ya],[yp,y03,y1,y0,y2,y3,y5,y4],[y03,y1,y0,y2,y3,y6,y4],[y8,y1,y0,y2,y3,y5,yh],[y1,y0,y2,yc,y3,y5,y4,yh],[y9,y1,y0,y2,y3,y5,y4,yh],[y1,y0,y2,y3,y5,yk,y4,yh],[ym,y1,y0,y2,y3,y5,y4,yh],[y1,y42,y0,y2,y3,y5,y4],[y43,y1,y0,y2,y3,y5,y4],[y1,y0,y2,y3,y5,y6,y4,yh],[y1,y0,y2,y3,y6,y4,yh],[yx,y1,y0,y2,y3,y4,yh],[y2o,y1,y0,y2,y3,y5,y4],[y44,y1,y0,y2,y3,y5,y4],[y1,y0,y0I,y2,y3,y5,y4],[y1,y45,y0,y2,y3,y5,y4],[y1,y0,y2,y2p,y3,y5,y4],[y8,y1,y0,y2,y2q,y5,y4],[y1,y0,y2,y3,y5,y46,y4],[y8,y1,y0,y2,yc,y3,y5,y4],[y8,y9,y1,y0,y2,y3,y5,y4],[y8,y1,y0,y2,y3,y5,yk,y4],[y8,ym,y1,y0,y2,y3,y5,y4],[y8,y1,y0,y2,y3,y5,ya],[y8,y1,y0,y2,y3,y5,y6,y4],[y8,y1,y0,y2,y3,y6,y4],[y8,yx,y1,y0,y2,y3,y4],[y8,y1,y0,y2,y3,y5,yb],[y8,y1,y0,y2,y3,y5,yl],[y06,y1,y0,y2,y3,y5,y4],[y1,y0,y2,yc,y0r,y3,y5,y4],[y1x,y1,y0,y2,yc,y3,y5,y4],[yX,y1,y0,y2,y3,y5,y4],[y9,y1,y0,yc,y3,y5,y4],[y1,y0,y2,yc,y3,y5,yk,y4],[y1,y0,y2,yc,y3,y5,y4,ya],[y1,y0,y2,yc,y3,y5,yi,y4],[y1,y0,y2,y3,y5,yi,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2:LN true stop_T 8 stop_d_8_2:=lSF (nl:=521) (nx:=stop_x_7) (dH stop_P 5494 52 [0xe9b20e8fd1820eafd19e0a77a3fbefd1b5300fd1bb0e3fbb0f710e170e3fd1cdfd1d80eb37a30e1a0e170a0e6fd1d0030e232323232277372372277ba227272,0xafd191fd19fa72727b83b8fd1aeb83b87b827277b8277272273b8fd1cea3b87027207b8277237377232332e17a723737220272720101717101aab41aab410b6a,0x1ab601337e0101b41a1017171b61b61aa13713711b41a1b6aab617b471a3b8b831cece11b6b61b6aab63a1ab6113773731e23311212121217712121717177fd1,0x831177d60fd192fbc012213b4b4317711ce27271ce12210b4fd1db03b410011027201ce1212170171010013311327231b4177170d017177b2101a271a2710271,0xa2010013271a231771212121217712121177fd17817170aa012213b8b8317fd1bf71712210aa03a10a0171212101717013b831703030e133ba0330330303033f,0xb90e03300330fd193fd1a10b877b83e1fd1b6303303e0fbf3f2733070b803fd1cf0330e33fd1d0003e173e003e0b803e073a33030330e23e00202f92d10505e0,0x6060e06645456e14646a226366b3663343352742753326fd0ae2b566d1006f0806fd1de00220e06e022a366b366334335274275332fd1df62f6dd10505e00660,0x66454566f9a6646466d1b566d1006b906fd1e103cc36363fd01c3b8f4c3b8fd0af3baba30b3630ccb33e16e2cc6b83836683e3fd1e263fd01c6fd01c636b363f,0xd1e366b366fd1e436fd01c336b363fd0afb866cc3ccb83e0b3fd093630683e26b3b3fd1e53403e004343e04343343eb4374048434043e07fd0a743e0b5b243e1,0xfd093403e0403343304e277478438343e0434346464384334343ed03e20337303fd1e63e003e073e0b53e203e003e203ef605e16576753e7565633fd1e73ef10,0x22330303e20202e0fd1e2335733262e0fd1e83070363060637737272003e1fd1e9b33e20b73e0fd1ea03e02573e02773602202206606227363b33e1433627427,0x3e06322330303e02263464326326346433663003303300202032032e0f4d22d12b1b100b12002b12e10d166f9a0622a382b3283fd1e766b366fd1eb2fd1e8620,0x226003b22d1203d13fd1ec3e020fd1ed0d122b52d12b52d1b1262e233b1b22d10e020202b32f722026b3b1fd1ef2003e1003e0fd1f03e083373e073e0b53e0b2,0x330e43e10e03030030030330330030030e2660676a33fd1e33e0033006707603d13fd1ec03e00e13e1033003e10220e23030e0202066336636006602203fd1ed,0xe127020e0202e0366302620e230b33030e230fd1f10e120730320e22020202e032232332322320032002306606227332273233233b33e00226027233200203b,0x30332272232e13232230223203e0b7200203e002020202e032230202232232233066062273e1233233272733022603b303320020027203e0232e332727232332,0xe0233202323203327332700273320232723273323002023302020202e032230202e032230fd1defd1e1072273e123fd1ea323022703f7203320fd1f10233232,0xe0722323e023005006005700670e2ab40ab403b403b40e5550656535b45b4305fd1f26fd1f30e05b45fd1f4006b557675b533575b433005b46fd1f50e060605f,0xd1f603b40e136b463b40b4a003304087004740800440040ab40ab403030e1400404848404887478b5436b44733408fd1f748004e284846b448348fd1f8480464,0x6468438404036630b4a00330ef81b40800b6a6b636630ebb4fd1f90ea70e0b50e170e13b20e5b66ab63a0e51010101011011010010010110110101010e217713,0xe11001100b4081010010e3100110e2101371331e20171b5101030101003031010e14504400414005b410e04800afd09f00b5b2060e11010e350060e160016713,0x66310016a14005b410e048004504400400afd0a000b5b2060e1100100601761366310010e25060e06fd1fa0e16a0e15fd1f2008fd1f80e37fd09800cfd6030e1,0x10e05b410e0fd1fbb40e43001010770161e00e57317173e10641060b44080101001e00e117613e160e0406fd1f300484004007fd0a300cfd6030e83761601006,0x3100100fd1f6100810e1fd1f910e11010af281010b5b210e0d110e0b1b210101010101011011011011010e0100b11e10e1fd1fa01a616e11001100100310e111,0x671b171e2001100121212121101101212100b2121212121107f181010121210e312213e112721012210e3120210121211711012321012120fd06efd1710e7fd1,0xfc0e045400fd1fc00404012213fd1fdfd1fe310014105274270100fd06eb500650e0122100fd1fc012213fd1fffc0310014105274270100fd06ef6e0e6fd1fc0,0x45400fd200fd2010e140400fd06eb500650e03b4fd1733e112123e5fc03e1563fd20230fd1fd0fd2033653cc312123b4c733fc03e11331310527bc273103312,0x21330fd204fc001221fc0313314105274273103b4fb73e6fc0334543fd205346433b4d73e640101040400140401411011010101e1407404040404017401b5400,0x34003401040104e27747143434004014041400400404113131e200110101010e0710e010e01017101b51003100310101010100100101011011010101011010e1,0x157e013e110e1110010e3100113131e2001e00b4f9400121212120e4fd2003fd202fd2053fd206fd1fdfc0fd2070560e233030e0130e013121212120b490e010,0x101032b332b10101001010627927010e01212112112110fd06ef6f10101212100101010e3fd20101221fd208fd209fd20afd20b1001102f2f2810122100310e,0x11101b22020101fd20c12121e201fd06e1b5101001102b32b11010e0b0b003e10303b0b03b000b000b03b030e0b00b00b00b0e00b4f95b00b00b000b00b00b00,0xe3ab0b0ab000b000b0b4b080e0b0b00b000b000b00b00e0b0e20b0b4b0b5b00b00010101010100fd20d10080e01017101b510031003101010101010100100110,0x11010101011010e117613e110011070010e03fd20c0e110e1113131e200110101010100b4100810e010e01017101b50031010101010101010110110100100101,0x1010e117613e1100110010e310011371331e20e11002002202720270202e072270202e20e155072253553257e0200275fd20e202727272733275b32320272720,0x22705fd20f03fd21020fd2110273272e33324027204740200442042272270202e24004048474047274727436b3473340277fd0a4472704e2247464347874727,0x424646843840423262e33320202002002202020202202200202e20e3272700b622b6366320fd212020e2220e420e12202720270027002320202020b62b62e300,0x21001027102710201020107b210231023100121212121107d010101212101010e312213e110fd21301012210e310e010121211711010301002020202e0322300,0x2002202320232e10660622733b33e22727332332022603b30330027203320023232232727232e10e023e1220232320e04504400414025710024700afd09f00b5,0xb206050012120af960e5fd2140e0fd21500fd2140e112213fd216fd21731fd2180fd2190010a0fd21a0140257100247004504400400afd0a000b5b2060500122,0x100fd214012213fd21bf9b31fd21c0fd21d00100afd17b0e4fd21400fd21e00fd21ffd2200e1fd22100a0fd22203e0536363533b8fd0a133c7ba3e0b33e0ba13,0x2571302bc73e0b8fd17c3e112123e3f9b3e0fd2233fd22430fd2160fd225fd2263b831212b833f9b331c53fd2273310140257130247334534463433b8fd0a23,0x3d7c23e31221330fd228f9b01221f9b31f9b3fd22933103b8fd17d3e4f9b33fd22a3fd22b3fd22c3b83e0fd22d330b7b70877077800fd2120fd06000b6fd2130,0xb6fd0b003030877077f24fd0a40770770e2b6fd179fd0b0f970fd079b6fd07903030fd22e77077fd22f0fd215fd21e0b67e1b63fd223fd22a30e1b60b60fd230,0xfd23103fd2320fd233fd2190fd234fd235b67b63b677b6773fd236fd2273fd237fd2380e050610301030e0af28009b210023b310023b110026710029700110af,0xd17f00121212120e2fd21f3fd224fd22b3fd239fd216f9bfd23afd2300e2330300fd23b0012121212a0e0130fd23c00101c50fd23d0010100102fd20f1028110,0xb220110f04201010af281010b5b2102b3102b11001212112112110afd18010101212101010e3fd22001221fd23efd23ffd240fd24110fd231010122100310e0f,0xc10010121211a11010fd243010e0b0300b03b00e1b0fd21000b0800b00e0b00b00b00afd09bb00b00b5b2b00e0b0b003e1030b6b0b0b6b0030b000b00b00b00b,0xe00afb8b00b00b00b00b00e3b6b0b0b6b00fd2320b000b0b00b00e0b00b0b0ab0b00e3fd2110efb0b20eaafd1820ef20fd2210b677b63fd226fd22c300fd219,0xe270e3fd23bfc10e4b67b630070e2fd23d0e13303030e23303303e003e003e003e0ba03030e233b8fb903e003303303e003e00fd21afd2220f1e77f1e3e1fd2,0x2d3e0fd2273e0070f1e03fd23c03303fd23d03e173e273e00e0100404840474040404040107d84010b5b240e03f0e40e03ba4010401040810440010411011010,0x101e14e2841434340414041400400404113131e2001048024744fd185c05050e35e1fc8550e08225e22582b55c05e205fd24404405c000f5705700afd09f00b5,0xb205050e1140e0480e150e1500158135531001277474840404048474047274727437b4477340277fd24547270b74270844270842272270202e24e22474848474,0x2424748848840427272e37724545488488b245454545454545544554b2fd0b2f98fd070b2fd0705665fd07ffd1fcfd214fd07f488454545454545454545b9485,0x45fc24855665b2fd0b2b2fd07f56563538fd188c465050b95e34545e44585455b985854385458345855b345053e058365b555b94405b90580507fd189bbf29fd,0x215050fd2475050e0584040e05e34585455fd248857535534085488045855bb40e2b555bb5e1448558fd18bc465050fd2495e34455b155b95e1b985854584585,0xe03858565b555c44405fd24a065565665c7c4fbac4c7c456b365f08b305750b37c8fd1fdfd216c85b955b9565655855855b1b16565565655b355f085b9b35656,0x56b365f08c7b5575b5f027c7c4c7c85885656b305b3b3fd24b50]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3:List (List Nat):=[[yZ,y1,y0,y2,y3,y5,y4],[y1,y0,y2,yc,y3,y5,y4,yA],[y1,y0,y2,y3,y5,y4,yA],[y2g,y1,y0,y2,y3,y5,y4],[y1,y0,y2,yc,y3,y5,y4,yl],[y9,y1,y0w,y0,y2,y3,y5,y4],[y1,y0w,y0,y2,y3,y5,y4],[y9,y15,y1,y0,y2,y3,y5,y4],[y15,y1,y0,y2,y3,y5,y4],[y1,y0,y2,y3,y5,y00,y4],[y9,y1,y0,y2,y3,y5,y4,yn],[y1,y0,y2,y3,y5,y4,yn],[y01,y1,y0,y2,y3,y5,y4],[y9,y1,y0,y2,y3,y5,y4,ya],[y9,y1,y0,y3,y5,y6,y4],[y9,y1,y0,y3,y6,y4],[y9,y1,y0,y3,y5,y4,yb],[y9,y1,y0,y2,y3,y5,y4,yl],[y47,y1,y0,y2,y3,y5,y4],[y2u,y1,y0,y2,y3,y5,y4],[y1,y0,y2,y3,y5,yk,y4,ya],[y1,y0,y2,y3,yk,y6,y4],[yF,y1,y0,y2,y3,y5,y4],[y1,y0,y2,y3,y5,yk,y4,yb],[y1,y0,y2,y3,y5,y4,yW],[y0H,y1,y0,y2,y3,y5,y4],[y1,y0Z,y0,y2,y3,y5,y4],[y48,y1,y0,y2,y3,y5,y4],[y1,y0,y2,yO,y3,y5,y4],[y1,y0,y2,y3,y5,y4,yQ],[ym,y1,y0,y2,y3,y5,y4,ya],[ym,y1,y0,y2,y3,y6,y4],[ym,y1,y0,y2,y3,y5,y4,yb],[ym,y1,y0,y2,y3,y4,yl],[y0m,y1,y0,y2,y3,y5,y4,ya],[y0m,y1,y0,y2,y3,y5,y4],[y1,y0,y2,y3,y5,y4,ya,y08],[y1m,y1,y0,y2,y3,y5,y4,ya],[yD,y1,y0,y2,y3,y5,y4,ya],[yD,y1,y0,y2,y3,y5,y4],[yp,y1,y0,y2,y3,y5,ya],[y1,y0,y2,y3,y5,y6,y4,ya],[y1,y0,y2,y3,y6,y4,ya],[yx,y1,y0,y2,y3,y4,ya],[y1,y0,y2,y3,y5,ya,yb],[y1,y0,y2,y3,y5,y4,ya,yA],[yj,y1,y0,y2,y3,y5,y4,ya],[yj,y1,y0,y2,y3,y5,y4],[y1,y0,y2,y3,y5,y4,ya,yW],[y02,y1,y0,y2,y3,y5,y4,ya],[y02,y1,y0,y2,y3,y5,y4],[yp,y1,y0G,y0,y2,y3,y5,y4],[y1,y0G,y0,y2,y3,y5,y4],[yp,y13,y1,y0,y2,y3,y5,y4],[y13,y1,y0,y2,y3,y5,y4],[y1,y0,y2,y2j,y3,y5,y4],[y1,y0,y2,y3,y5,y2k,y4],[yp,y1,y0,y2,y3,y5,y6,y4],[yp,y1,y0,y2,y3,y6,y4],[yp,yx,y1,y0,y2,y3,y4],[y0s,y1,y0,y2,y3,y5,y4],[yu,y1,y0,y2,y3,y5,y4],[y1,ye,y0,y2,y3,y5,y4],[yg,y1,y0,y2,y3,y5,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3:LN true stop_T 8 stop_d_8_3:=lSF (nl:=521) (nx:=stop_x_7) (dH stop_P 5969 38 [0x4057475048484043404848404857475b558b3405fd24c485045544664c2c2fd18dc2e05665c8fd1fefd217c848448445454584584545464645845846465665c2,0xe156b35f0860508fd18ebbf29fd218050fd24d5050e355fc25e1fd2488585e24084880e1b555bb5e14405060e2bbfbb0cdbb06050f2900fd2190e05700fd24e7,0xbb55fc206565e20560e260605bb05bb0e15bbfd24f56650bbcd0cdb5575b5bb70650535b3535b38e04087470048484040404848404887478b5438b3488388bb,0x480440040f00fd1900f0df000fd0ae0f2d0e1484484484848484884084848488488408408f2df00f0df2d0f00f0d00fd0aef2d00607fd193d36f08f29fd21a06,0xfd2506060e06645456e14646cf6766336e0b3306fd0ae043356b34685336f08b566d35050e0554084270e3558225e225824e155fd194c045044554b55c05e20,0x5fd2510055055fd25255fd25352770820270270c02e072270202e258270020e0275c0202727272753275b4232027272005507225e22572022705c005c0207072,0x5272e3752507410040800501581355310014e0504400400afd0a000b5b205050e1440e250e05fd2540e11001007100810e010e010107d81010b5b21003100310,0x10101010010810010011011010101e10e115813e1100110010e03fd2550e1100113131e200165565665c7c4fd196c4c7c456b365b9bc05750bc7c8fd1fffd21b,0xc85e16565585585585ba50536565565655b355b9505b3505b956fd2565c4656b365b9c7b5575b5bc7c7c4c7c85885656bc05b3bcb9500580e0558585e2408488,0xe1fd197bbdefd21c050fd25705504e054055fd2585e0defd25955455fc24585b555bb5e14405080e2bbfd1980cdbb0fd1df050de00fd21d0e05700fd25a7055,0x8585e2085880585b70e2cd0cd05bbfd25bfd25c0bb5bb00bb00bb005bb005bb5bbcd50bbcd0cdb5575b5bb70de50535b3535b38e0408747004004884887478b,0x5436b3486388bb480440040f00f710f0df00060bc0e14e284846464884084646468b9fd25d48684040bc66bc0f00f0d006bc00570e0558575355340854880e15,0x8fd19bbbdefd21e050fd25e0550584040e055fd25f5e0defd26055455fc24585b555bb5e1446356535b1b16565583ba5b9585b93535b955b9b1ba65fd25b6b95,0x6556b2fc4fd19cf70b2f705b96f9a6fd1fa5b95665dcfd200fd21fdc6565585b9585b95b15b955b9b165655b26fc46b25b95665b2fc4b2dc5885b96fd2615b96,0xdc56fd2625fd26368f04fd2528fd254fd2558b2b28fc48b28bafd2648fd265cb8fd258fd25c8fd25ddc8f75f5a8b2fc4fd19df70b2f70fd266fd267fd268fd26,0x9dcfd201fd220dc8fc48b28fd26afd2648fd26bfd26c8fd25f8dcb2fc4b2fc4b2fc4b2dcdcfd26dfd26edc0fd2537670e16fd0b6767b266fd2566fd085600def,0xd25960de0e06fc260de0b70f39060fd0b6fd19e0b2fd0b6060fd0800de00fd2210e26fd0b66b26e10defd26060de006fc260fd26f0b266fd0800deb20066006f,0xd080006fd26260fd2700880760e06e076cf6336e0b330de6043356b3468533fd1a1d36b9defd222060fd271066066454566fd2616e0d3466fd26246866b9b566,0xd35050e055100100ba100710e010e010107d81010b5b210e03fd09310e031010101010b91001010110110100310e01e10e11aa13e1100110010e3100113a1331,0xe2001277277ba2330207fd272277027272727237b4273020277fd27327270b73273b923232e072273273b42e2fd017b9bcfd01772273bcbc3277272273b4fd27,0x4fd0173b427723272e33325b9fbdfd0b7fd1e250507fc5fd223353b45b95353e05353e0550505e4fd0b75cf557c755b45535ba5355b350b755b9b9055ba55b33,0xe1006565565c466f685c7c4fd1abc4c7c4b305b350b3fd27456b365fd275c8fd202fd224c85b955b9565655b1b158b1db5585b16565565650b3b25b3505c4b3f,0xd2765baba56fd2775c46c7b55b35b5f02c456b365c4c7c4c7c85b3b1b25b358850b305b3b3fd27850565660576750585ba53505b3b36b557675b55b93b25b358,0x850605fd2796b95065565665c7c4fd1acc4c7c456fd1e465b9fd086fd203fd225fd08655b955b965655855856565565655c4b3fd2765b35b956fd27a5c4656c4,0x65b9c7c4c7c456566c4fbec46dd0607fc5fd226363b46e0363e05565656c466fd277660606066fd27a5353e06c4b5667c766b466363606fd0a8060056b366b95,0x55353636353fd0b9fbf3cffd0b933b333f013fc533fd2273305730b375e165653f0155b333563e1565635b353f013653505b3505fd27b36b363f013cfcf3cf,0xb5575b5f0273e15b3e0b9b330c87bc730bc8bcba3e00bc0c8fd27cbcb9da0cfb5c87bc7cfb533bcb3bc830b3e03b93bc3fd0a83da3fd0bafd1b03cffd0ba33fd,0x1e533b93e1bcb9bcdacfb9bccf3b9bcbcb933b9b9bc3b9cfdadacf3b3fd278da3b93fd0a8da33b3fd0bacf3b93cfcf3e0b333b32773823273273f692e0722732,0x73b42e25827302350275fd27d202727272730275b423202727205e1722535db53b42572522735fd27e53b427523272e3373721001007100810e010e010107d81,0x10b5b210031003101010101001081001001101101031001e10e115813e1100110010e3100113131e20014554466440575047c2c2fd1b1c2e05665fd087fd204,0xfd228fd08748448448484340454545845845454884646458b3fd27f485846464857475b54058b348583b2405fd28048505665c2e156fd2815f08635383f61353,0xfd0bbfd1b23d7fd0bb3e2f1333fd2293305730c875e185853553385883585b73e005f935d735fd28253f013f13fd28353f13505fd280505fd2843b3d733d7d73,0xd7b5575b5c8733b333b3305b3335b38e005703305508575e005803e058fd1b3fd0bdf13fd22a353b45835534343e05e14545d755b4f135355b335f3a54e005fd,0x27e485048840488fd27f48480485c2485b54058b34858b1b2405fd282485045544866f4a4c2c2fd1b4c2e05665c8fd205fd22bc848448445454858458b145454,0x64658ba46fd2854865665c2e156b35fd28660760336006e0fd0850676b56605f13fd283650040056fd28046850068fd1b5c2f13fd22c363b4663663554545686,0x6fd285664343e0d766c26dd366b336ba6443b37673e166fd2816b366f02767d730b3b363b30306b363b33b73f3b36363f023fd0befd1b63d7fd0be3f1333fd22,0xd3e26e2fd0be6d73f1363e06b363fd0bf3d76f02636f02336b363fd2873d7d7336633baba0e15b700770e37fd09800cfd6003fd288003f0100b70e08007705f3,0xc0e2cefd0c00e1fd22e05fd28910e07701fd28a1e00e517173e10fd28a10010e0b7b710e0710e010e010107d81010b5b210e03f0e10e03ba10101010100f7710,0xe010101010110afd0c010101101010e117e113e1100110010e310e01013131e2001227e105fd289025775225252e00e05e10505050572527557353535357575f,0x170e3570e37fd09800cfd6030300f800570e310e15fd28b570151e00e515173e105e0277520e1fd28c707e13fd28d73077f24770b70e0257527e1fd0c17e1fd2,0x2f025705fd28b2272fd28e2e0fd28ffd290fd29170fd2920fd29372723fd2943fd2957fd28e277277b720e0207fd296270027272727237b4273320277fd0a427,0x2700270f5b2020227272277fd0c10202272727720fd247fd25e072273b4b43277202270b4fd29703b420023272e333248848fd2984884484844848464588b7b2,0x45f2e5484664d6fd0c2fd1b7fd088d6fd0885665fd28a55fd28e4e25fd0c2485454558b7464645845845455665d655fd0c25e2f8633fd1b8bb0fd1e8050705c9,0xfd230050b45e0bb5e3fd2995e1fd29a5050e13053f01335c9fd29b5505b15055fd29c5bbd5557cf5959b40e0c95035b155b335b155b30c95095b155b395b155b,0x36505fa108f250bb00f8f00bbfd1b90d5bb0fd29d050c900fd2310e05f2f00fd28ffd2970bb55fd25f085bb8bb55fd29e5e0fd29f080880e3cd0d55bbf0100bb,0xc9fd2a00bb0bb00bbb25bb005bbfd2a1fd2a25bbd550d5d50d5b55bb5b5bbbb0c9505b15b35b15b38e0033035355f01bb3bb3cd0330335f01335f0105f1d08f8,0x70e2bbfd1ba0cdbb0fc300fd2320e05b400fd290b4055085bb8bb5080880e3cd0cd00bb00bb005bb005bb0bbcd0cdb55b45b5bbb48e005f7806f8800f3200bb0,0xbbfd1bb0cdbb060500500fd2910fd2a300fd06000bb55fd260065bb6bb5e20e1805680e06bb0bb605bbfd29bfd2a00bb5bb00bb5005fd2a40b7b75665cd55bb0,0x6605e106500bb0b2568005fd13efd1bcbbf29fd233050fd29205075e0bb5050e35e105bb055fd24f55cd55bbcf5575e13535658580e1570550055cf575355350,0xb755880e15fccfd1bdbbdefd234050fd2935e0bb5050e055fd2a15e0defd2a455055fd24f05bbcd55bb5e16500576700585b70e15fd24fbb6b557675b5535b35,0xb353005bb680e05060e2bbfd1be0cdbb06050de00fd235005fd24850bb6565e20560060605bbfd29cfd2a20bb5bb00de0bb056650bbcd006505fadfd1c0fd0c3,0xfd1e95fc5fd236353fd29405075fd0c35e0353e35e50505fd0c35cf55fd0c3cf55735f01355b35565b95b93e0057055030550cf575e005803e05faefd1c1fd0c,0x4f13fd237353fd2955fd0c45e0353e05e5d755fd0c4f135355b335f016530576730585b73033505fd2a55b3506b557675b55b3b3305db6830353636353fd0c4f,0xd1c23d7fd0c43e2f1333fd23835e1656535b353f013563565635b353f01365336633d7d73e0b33f0134084270e122088072273b983874e02247667e142770240,0x46647e1366307702e0872882770820270270fb32e072270202e0727278270020e0277fd2a6202727272733277b42320272720088072273b483277202270b4fd2,0xa703b420023272e33327074100408110e117713e180fd2984e007700484004007fd0a300cfd603030e1400480e37718010010010e0710e08b710e010e010107d,0x81010b5b2100310031010101010e0100810010011011010101101010e117e113e110fd29801010010e3100113131e200148044004406700470f00fd1c30f0df0,0x60b90e14844844848404048484646488408488464646846840f294804867476b5436b34863406bb4800f0d66b90f00f0d006b903b93636383fd0c5fd1c43cf,0xfd0c533b333b9306730bc73e16e2b96cf386683686ba303e0b963868636b363b9606b3606b9368336b363b9cfb5676b5bc73cfcf368833b33b93306b3bcb9300,0xb460e060b16e0b909b46943866b346863b149866b346869b155f79633fd1c5f00060b9060766f00646464686466fd2a8055043463b93368d566b9cf6674406b9,0x6c90408fd2a74800400480b248488fd25d40488f00488b5486b3486b188bb48f7a0484800f6b40f00f990d5f00060fd2a90e148448448f0048848646fd2aa4,0x88080464668b940c9480d566f000d5d5006c90436b94833408b4480040040484840488b4488b588bb033046346b983b93f0d033048f5104840040f00fd1c70f,0xdf000e14e28f004884088080464640400f00f0d0100100fd2ab100810e010e010107d81010b5b210e03b210e03101010101010100100110110100310e01e10e,0x115a13e1100110010e3100113a1331e2001277275fd2ac27582097b1ba23030272727272397b1b220e120277fd2ad27270b70202032703b12e07227002700b12,0xe20550922935fd27553b12572022909b103b12070723292e33737240878047455446649f19fd1cbf199f199669f05fd206fd239f054884048434048987fd0a74,0x798b5b24398b1b240983408fd2ae48804484844549458b1db489845fd299485494949849846fd2af4869e2f199f1996fd2b09b16906797605b1b3909b1b1ba93,0x9b109b597979b5939b1b1b290983906fd2b19b160655696699f09fd1ccf099f0996fd1eb69b1f34fd207fd23af349b15b15b9b199569985b158b1965fd29a6fd,0x2a859e3b199b1969699f0999b19f099f099696]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4:List (List Nat):=[[y1,y0,y3,y5,y6,y4,yb],[y1,y0,y2,y3,y6,y4,yl],[y1,y0,y2,y3,y5,y4,yr],[yv,y1,y0,y2,y3,y5,y4],[y0s,y1,y0,y2,y3,y6,y4],[y1,y0,y2,y3,y6,yM,y4],[y2r,y1,y0,y2,y3,y6,y4],[yu,y1,y0,y2,y3,y6,y4],[y1,ye,y0,y2,y3,y6,y4],[y1,y0,y2,y3,y6,yi,y4],[yG,y1,y0,y2,y3,y6,y4],[yg,y1,y0,y2,y3,y6,y4],[y1,y0,y3,y6,y4,yb],[y1,y0,y2,y3,y6,y4,yr],[yv,y1,y0,y2,y3,y6,y4],[yS,y1,y0,y2,y3,y5,y4],[y49,y1,y0,y2,y3,y5,y4],[y1,y2x,y0,y2,y3,y5,y4],[y1,y0,y2,y3,y5,y4,yb,yA],[y01,y1,y0,y2,y3,y5,y4,yb],[y2s,y1,y0,y2,y3,y5,y4],[y1,y0,y2,y3,y5,y4,yb,yr],[y2t,y1,y0,y2,y3,y5,y4],[y4a,y1,y0,y2,y3,y5,y4],[y0J,y1,y0,y2,y3,y5,y4],[y1,y4b,y0,y2,y3,y5,y4],[y2w,y1,y0,y2,y3,y5,y4],[y1l,y1,y0,y2,y3,y5,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4:LN true stop_T 8 stop_d_8_4:=lSF (nl:=521) (nx:=stop_x_7) (dH stop_P 2592 21 [0xf55060f73fd1cd0b2f73003fd1ed003dd0670b170c900fd23b00300306f736b23dd6fd2776fd2853dd6fd2af66fd08560c9fd29b60c90b966b903b26f736b23,0xddb1676b170d5b200660e33c93dd0e0306c933ddba0e0b106b1b10e0b10ba6330e0b1b10f7e060300300d3fd1cf0d5d30670b170c900fd23c0e03b3003fd2b20,0xd366fd26106d36d56fd2b066b360c960386b3683fd2b306063e000c90d30e036b3003d33fd2b4b1676b170d5d503b56b36b53d30b106b1b1003b13b26b30e23b,0x1b10f23060e2d3fd1d00d5d303b303dd0c900fd23d0e06700b370d366fd26206d36d53dd66b330c960686b3686fd2b5060606b303dd0e13e16b363dd0d5d50d5,0xb5676b5f02700330e2b1e000b179700985fd2b69b158009b133009b597979b5339b1b1b20e2b1b1b3050f110e2f12fd1d109f1203fd1ef03b10e2b155fd26309,0x5f1293b155fd286305c90090909b103b100b100b139f1293b10d590e03b130b10100100fd2b71008110b200110f04001010af281010b5b200b11010101010101,0x100110f040110110e0b110e01e10e1fd266015a195591001100100310e1119a19b11e200102020d120f042e0fd1d222d100b1002b12b1b12e10d166fd2670622,0xa66b366fd2b8682b3286fd2b92fd29d6202266d1b46d1b3fd1ec20fd2ba0d12b12622b52d12b52d12e10e026b3b1fd2bb2202b32fd2bc20100100fd2bd10080e,0xfd1f91010af281010b5b200d110101010101011011011011010e2b11e10e1fd26801a616e11001100100310e1116a1b1a1e20012b1d1285fd2be2b158209b1b,0x1cb2b10b10b22b52f452b12b50e0202b1fd2bffd2c02b12b10c902020b12b10f90b1f6c2e0fd1d322f45002b100b12e10b155fd2690922995fd2c159b125fd2a,0x9202299b1b120fd2c20b129292e3b1fd2c39b12408fd2c4804845544866f9149f19fd1d4f199f199669f05fd208fd23ef05488480b248488ba404898f19fd2c5,0x4898b5b298b1408fd2c648804848488fd26a4454958b1fd2c7489845fd29e485494998b146fd2c84869e2f199f1996fd2c99b1665565c466fb45c7c4fd1d5c4c,0x7c456b365fd2c1b305b350b3fd2cac8fd209fd23fc85c455fd2645656558b1fd2c7585b15b1b1656556565f08b35c4b3fd27656fd2cb5c4656b365c4c7b55b35,0xb5f02c4c7c4c7c85885656b305b3b3fd2cc50405fd2cd4850488488fd27f485c2485b558b3405fd2ce485045544866fd1684c2c2fd1d6c2e05665c8fd20afd24,0xc84844844545485858b14545464658b346fd2cf4865665c2e156b35fd2d06906fd2d19b1605b1b3909b1b1cb9b19b10b29b59f099b19b5988906fd2d29b1606,0x5569b166f3399f09fd1d7f099f0996fd2b869b1f34fd20bfd241f349b15b15fd26bb1fd26c99569985b158b165fd29f6fd2aa59e2b1b196fd2d39b1699f0999b,0x19f099f0996960f410f300f73fd1d80b2f730fd2ba0fd2c20c900fc100fd2d400f040b2f73f73b2fd2c8fd2cbfd2cffd2d30c9fd2a0c90c90fd2d5fd2d6fd2d7,0xfd25d0b2f73b2f730d5b200f73b200c9e0fd2d800c9c9ddba00b2b20f56060d300fb600d3fd1dc0d5d306b30b1fd2c30c900fd2430e06b300b3fd2d90d366fd2,0x6d06d36d56fd2c966b360c960686b3686fd2da06066ddb300c90d306d3b3fd2b4b16b36b1d30d5d50d5b56b36b5f02d30b10b1b10e2b1e000b1fd2db9b100985,0xfd2dc9b1580b10b29b19b1b1ba009b59f129b19b50e0b1b1b3050f310b100fd16b00f12fd1dd09f120b1fd2bb09b10e2b155fd26e095f1299b155fd2d0905c90,0x9099b1b100b1c9fd2d80b10b199f1299b10d590e0b1b10b10100100fd2dd100810e1b710e110107d81010b5b210e03f0e10e03ba10101010101010e010e0110,0x11010101101010e117713e110fd2a30101070010e03fd2d40e1100113131e2001200200fd2de200820e020e020272027200b4200320200b22020e0202020e02e,0x2200202202020020e172273b4b4320020220e420023272e300240e240400440040eb408404040404007400b5400b3400340e1b240e14404044848464640804,0xe04040400b9fd2d540e04040bc66bc0ef50650e160e26006fd2d60e66de0660b5667065036360e0680680e360f29676b5366360bb60bb0e866040060e06006f,0xd2d7004040e16600660440e7bb0e2b70e570e0b50e1b3fd2df0e13ba0ef31fd26f006565e20ef2056650ef706e1006606e2006c90e6336dd0660b56670e230e5,0x6b10330e8fd2e00e080e870e0b500b30ef21fd27006fd0c76f0236630ef0036630e7100100fd2e1100810e010e010107d81010b5b210e03b710e031010101010,0x1010101010110afd0c8100310e01101010e117713e1100110010e310011371331e2001233233fd2e22338203fd2e323002327232723e020e020233ba23230020,0x2020223232237fd0c9023032232323320fd250fd271072273e12332022703fd2b203320023232e3332403e0043433443343eb438404843404337433b543e0403,0x3403343304e284843343343343346464384334343eb03e2033b33033fd2e4fd2e53e10b23e073e0b53e2b7303e103e203ef805e165653e2fd0bf3e5565633fd2,0xb33e6fd0ca3e8003e1003e0fd2e63e0833b33e073e0b53e0b2330e43e10e03030e23303303303303003006606d36f023e1fd28730330060603d33fd2b403e000,0x303033d33e00330e03300]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8:List (List Nat):=((stop_d_8_0 ++ stop_d_8_1) ++ (stop_d_8_2 ++ (stop_d_8_3 ++ stop_d_8_4)))
theorem stop_l_8:LN true stop_T 8 stop_d_8:=(LNa (LNa stop_l_8_0 stop_l_8_1) (LNa stop_l_8_2 (LNa stop_l_8_3 stop_l_8_4)))
def stop_x_8:=t16 stop_d_8
set_option maxHeartbeats 0 in
theorem stop_n_8:284=stop_d_8.length:=by decide +kernel
def stop_d_9:List (List Nat):=[[yC,y1,y0,y2,y3,y5,y4],[y1,y0,yf,y2,y3,y5,y4],[yt,y1,y0,y2,y3,y5,y4],[yo,y1,y0,y2,y3,y5,y4],[y1,y0,y2,yw,y3,y5,y4],[yd,y1,y0,y2,y3,y5,y4],[y1,y0,y2,y7,y5,y4],[y1,y0,y2,y3,y5,yq,y4],[y03,y1,y0,y2,y3,y5,y4],[y1,y0,y2,y3,y5,y4,yh],[y8,y1,y0,y2,y3,y5,y4],[y1,y0,y2,yc,y3,y5,y4],[y9,y1,y0,y2,y3,y5,y4],[y1,y0,y2,y3,y5,yk,y4],[ym,y1,y0,y2,y3,y5,y4],[y1,y0,y2,y3,y5,y4,ya],[yp,y1,y0,y2,y3,y5,y4],[y1,y0,y2,y3,y5,y6,y4],[y1,y0,y2,y3,y6,y4],[yx,y1,y0,y2,y3,y4],[y1,y0,y2,y3,y5,y4,yb],[y1,y0,y2,y3,y5,y4,yl]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9:LN true stop_T 9 stop_d_9:=lSF (nl:=284) (nx:=stop_x_8) (dH stop_P 2217 51 [0xf1af068f14fd0ac0b20f4f0f0f0b20b2af1fd8d80d8afd09eb2f060ba3f20f2af9f0db3f9ebacb0b70f4e0f1b0b7f36f21f2b0f1a8f140e2af150afd09e0303,0xe28808fd09efd09e8fd09ea3b9830f37800a0a0f1cf0703f160e13b8a30cea00330f36f21f2bf0af107f0b7fd0acf0bc07f22f38f2c7e0f7477fd0adb47b47e,0x2f0af06f10c0fc8fa0c0c077c0b4fcaf75b47f39f50f76f3b7c0b27f77f2ef177b27b27fd0ad7fd0ad7b2b4ba7f3cb4fa17ba7b77f1d7f787b7c077c0c0f79f7,0xac0b4f517f3dc07c07c07e3f7bb470f1afd09ef0af10fd0ad0b20f3e0f0f0b20b2afa2d8d80d8af06b2f060ba3fa30f0e3ba0b70fa40f520b70f1af0af10f2ff,0xa5f5300f7d0f3f00af400af0603030e2f54f550af06e1a3f7ef2330f41f5600a0a0f57f7f03f580e13b8a30cea003307f0bfd0ad8f14fd09e7b28f807f598b27,0xb27fd0ac7fd0a77b27bab4fa67dbb4ba7b77fa7f5af5b7f817fcbb7b78f147f0bf2ffa5f5387f5c7e0f5d77fd0acb47b47e28e277b28b98b47fa8f248fa97877,0xb28f5ef828b4faa7f4287b27b27e3f83b4707f220f7d70c3b20f0f0b20b2b207fab07fd0cd07070e2c3c300f437f777f590f5fa77ab4f44facb40f84f8500f0f,0xf0f070a0c3c30b4c300f460c300b27fd0cd0fd0cd7b20ba7f600f867ba0b70f250f870b7a7a707700f88b400b2b20f0ff0ffd13e0f0ff0ffcc0f0fc30b2af0fd,0x8d80d8af0fb2f060ba3fad0f0e3ba0b70fae0f0f0b70f38f2c0f3ff5c0b20f0f0f04b20af110afd0ce03030e2c3c30afd0cefd0cea3f30f3130f89f6100afd0c,0xe0c3a0c3c3f48f320c33c30e13b8a30cea00330f15f74f40f5dd9fabf11d9d8e0d2f8afd14ad2d0faff8bf62fb0d0d9f8cf63d9f49fb1fcdfb2d2f64f65d2d0f,0x8df66d0d9f67d9f68d2f8ef69d9d2f4ad0f6ad9d0d2fcef8fd2d0f4bfb3d0d2f6bd2d03737373737f8a37fd0cf3cbba3f0e3ba3baba3e1d1f90f6cd1b877b83b,0x3f91b33cb3fb47f3c7db3fd1683f33fb63b877b83b3fd16bd13cb3b27f607b23f923f6dd1337b833b27fd0cf7b23fd0cf37733cbf0e33f4c3cb33b73f4d3f183,0xb70baba0dbb4fd1710f0eb4f6e0b20fd1730f0e0b20b2af0ed8d80d8af0eb2f063f0ecb0b70fb70f0e0b70b40b40e2afd14a0afd0d00ba3f0e3cbba0e2f94f6f,0xab4b4a3b3b330f95fd17800a0a0b3fd17903cb0e13b8fd0d0a3cb0b4a0033007070e27faffd0d1f8b0fd0d17fd0d103030b7b70f960b70b7b70fd17bfd17c0d,0x677d63fd17df9730b7b700fd17f7f1d7f810fd180070d60fb8fd18203fd1830e2b20f250b20fb937b4307700b27fd0d17b20fd0d103300ba3f4d3ba0fd1850b7,0xf960b7b70f1b7f980f527fd1870b20fd1880f0f0b20b27fd189d8d80d87fd0d2b2f060ba3fd18a0f0e3ba0f96b707070e27f62fd0d2fb00fd0d27fd0d203030b,0x70f960b7b70fd18bfba0a77a3fd18dfd18e30b7fbbb70b7070a0fd190fd19103fd19200fd19300b737a307fd0d270b703fd19430b78fc8f5488c3c388fd195fd,0x196f77fd197f0f8fd198b2fd0d3f8cfd09fb2fd09ff08f90f94f08f29fd17bfd18bf298c3b28f718b28b2b28fd0d38b28fd19a8f088fd19b8f298c3f718b28b2,0x8c3c38f08c38c38f298b2fd0d3fd0d38fd0d3b2b28bafd19cfd19d8fd19ef08ba8b7fd19ffbc8fd1a1f29b7b2fd0d3b2f08b2fd0d3b2f29f08fd1a2f08f298f0,0xffd1a3fd1a48f59fd1a5fd1a68b2b28f71c38b2fd0d4fd0d48fd0a7b2b28bab9fd1a78dbb9ba8b7fd1a8fd1a98fbddeb78fa0f5588c3c38b2fd0d4f63fd0a0b2,0xfd0a0b9f6cf6fb9defd17cfbade8b28f718c3b28fd0d48b28b98b98fd1ab8de8b28b28c3c3fd1acfbe8c3b9c38c3fd1ae8c3deb2fd0d4b2b9b2fd0d4b2deb9fb,0xfb9deb9fcaf7eb9c4f44f30c4bafd0d5f64fd0a1bafd0a1bab3f91b3bacbb9fd1b0b3f3cb3f0eb9fd1b1fc5fd17dfd18dfc5b9fd19ab9c4bafd0d5b9babacbba,0xb3dbbae2b9fd1b2b9fc5bac4c4babab3fd1b3b3bacbb9b2b3fd19db3b2b9fd1b4c4fd1b5c4fc5babafd0d5babacbbab2b3fd0d5bab2b9fd0d5bafd0d5bafc5b3,0xdbdbbab3bab3b9b7b3fd1b6b9fd1b7b3b78dbdbfd1b88dbdbfd1b98baba8b28fd1ba8db8b28b2dbfd0d68dbc2b2b3dbcb8b7dbfd1bb8dbdbb78f75f2388facf3,0x18c2fd0d6f65fd0a2c2fd0a2bab3b3baf13f97fd18ef138e2fd0d68c28bab3dbbaf27ba8fd1bc8f138c28c28b3fd1bd8bacb8fd1be8f13c2bac2bac2fd0d6c2f,0x13bab3fd1bfbacbb3f37f39f50f41fa8f24bbf84f89bbd6f9cf8dfd098d6fd098f01f33f95f01b7e1fbbb7fd1c0fd1c1fd1c2f1dfd1c3f52fd1c4fd1c5bbfd19,0xbfd1abbbd6f9ce1d6f01fd1b2fd1bcf01b7e1f99b7e2d6bbbbd6bbfd1c7fd1c8bbf01fd1c9b7b7fd1cab7e0bbb2fd1cbfbcbbb2fd1ccfd1cdd6f9cd6f01b7e1d,0x6b2f9cf9cd6b2f9cf9cb7e1f01bafd1cefd1b6f01bafd1cffd1d0b7b7f998f1bfd1d1fd1d28f81fd1d3fd1d48b7b78b28fd1d58fbd8b28b2fd0d8fd0d88fd0a7,0xd6b28bab9fd1d68dbb9bab7f99b78f76f3bf568fa98f85f618d6fd0d8f66fd0a3d6fd0a3b9fb6fd178b9b7e18e2fd0d8fd0d88fd0d8d68b98b98b7b7f99b7e08,0xf008d68fd1d7fd1d88b9fd1d98b78b7b9fd0d8d6b9b7e5f1cf79f57f5eb1c3e0f48b1b2f35f8ef28b2f28b1cbb3fd16bb3fd179b1cbb1fd1dab3f60b3f0eb1fd,0x1dbc9fb8fd190c9b1c3e0fd1acb1b2f35f35b2b1cbb3fd1b3b3fd1bdb1cbb1fd1dcb3fd19db3dbb1fd1ddc9fd1c7fd1d7c9b1b2b1b2b1b2bab1b2b1cbbacbb1b,0xabab1c3fd1deb1c3c9b1b2baf35b2b2b1cbb1b2b3f35b2b2b1f35b2f35b2c9b1b2b2b1c9b3fd1dfb1cbb3c9b1b7b3f9ab1fd1e1b3b7f07f7af7ff82b2c3e0f32,0xb2b2f35f69f28b2f28fd1e2fd1e3fd1e4fd1e5c9fd182fd191c9b2c3e0fbeb2b2f35f35b2fd1e6fd1e7fd1e8fd1e9c9fd1c8fd1d8c9b2e1cbe0b2c3fd1eab2c3,0xc9b2f35b2f35b2f35b2c9c9fd1ebfd1ecc9bacbbacbbacbbacbe0c3b2babab2bacbbafc3f16f51f58faab2c3c3b2b2fd0daf4afd09bb2fd09bfc3fd183fd192f,0xc3b2c3c3b2b2fd0dafd0dab2fc3fd1c9fd1d9fc3b2e2c3b2fc3b2fd0dab2fc30f3d0f4200f4600c30fc6f6a0b2fc60f6d0dd0b700fd19300fd1ed0f250f0f0f7,0x20c3e0fd1ae0b2fc6fc6b2ddfd1b5fd1bedd0b7fd1cab70b70fd1effd1f0fbcfd1f1fbd0fd1f20b2fc60c3b20c3c3fd1defd1ea0c3ddc30b2b70b20b70b7b7b2,0xfc6b2dd0b7b200b2fc6fc6b2b20fc60b7b700bafd1f3f9addba0fd1f40b2b23f7b3f833f883d33fd0dcf6b3bafd0dc33f4c33cb3b733fd19433fd1f53f4d3f0e,0x3fd1f6d3fd1a2fbfd3bafd0dcfd0dcba3cbb3b3fd1bf33b7b733fd1f7b3fd1b6b3db3fd1f8bad3d3ba3b3fd1dfb33cb3b7b733b2b3f9ab3b23fd1f93bafd0dcb,0xa3cb3b7ba33b2b3fd0dcbab23fd0dc3bab73ba3b73b7b73baba]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9:=t16 stop_d_9
theorem stop_n_9:22=stop_d_9.length:=rfl
def stop_d_10:List (List Nat):=[[y1,y0,y2,y3,y5,y4]]
set_option maxHeartbeats 0 in
theorem stop_l_10:LN true stop_T 10 stop_d_10:=lSF (nl:=22) (nx:=stop_x_9) (dH stop_P 63 46 [0xf1af14f4ff1fc3f20f2ac3f06fd0ddf9fd8e0cbf9ef4ecbb7f1bf36b7c3f21f2bc3f06fd0ddfd0ddf06cbf15f37cbb7f1cf07b7f06fd0ddc3f06cbf16f0ac3cb,0xf10b7f0bc3b7f06fd0ddf06cbb7fd0ddf06b7b7f22cbb7]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L:Lw true stop_R stop_T 11:=lSr stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 18441958908202637251
def wit : Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [8, 3]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [10, 11]⟩, ⟨.and, [8, 2]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [13, 12]⟩, ⟨.or, [14, 5]⟩, ⟨.not, [16]⟩, ⟨.or, [17, 15]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fO T_raw x := wOK wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tS2 (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 16) (p2 := 24) (p3 := 25) (by decide +kernel) (by decide +kernel) stop_B (by change Lw true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_128099__k13

theorem PEqualNP.Outside.V_meta_128099__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441958908202637251 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441958908202637251 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_128099__k13.upper, PEqualNP.Outside.V_meta_128099__k13.lower⟩
