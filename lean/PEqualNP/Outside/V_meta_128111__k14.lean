import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128111__k14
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
def y2:=0xff00ff00ff00ff00
def y3:=0xf0f0f0f0f0f0f0f0
def y4:=0xffff0000ffff0000
def y5:=0xffffffff00000000
def y6:=0x4444444444444444
def y7:=0xf000f000f000f0
def y8:=0xf0f00000f0f0
def y9:=0x3030303030303030
def ya:=0x5500550055005500
def yb:=0xfcfcfcfcfcfcfcfc
def yc:=0xeeeeeeeeeeeeeeee
def yd:=0xfff0fff0fff0fff0
def ye:=0xffccffccffccffcc
def yf:=0xfafafafafafafafa
def yg:=0xffffff00ffffff00
def yh:=0x3300330033003300
def yi:=0xf000f000f000f000
def yj:=0x5050505050505050
def yk:=0xffaaffaaffaaffaa
def yl:=0xffffaaaaffffaaaa
def ym:=0xc0c0c0c0c0c0c0c
def yn:=0xfffff0f0fffff0f0
def yo:=0xc0c0c0c0c0c0c0c0
def yp:=0xf0f00000f0f00000
def yq:=0xf000f000f000f00
def yr:=0xff000000ff00
def yt:=0xcc00cc00cc00cc00
def yu:=0xfff0ff00fff0ff00
def yv:=0x3333000033330000
def yw:=0xa0a0a0a0a0a0a0a0
def yx:=0xaa00aa00aa00aa00
def yy:=0xcc00cc00cc00cc
def yz:=0xa0a0a0a0a0a0a0a
def yA:=0xffffffffaaaaaaaa
def yB:=0xff000000ff000000
def yC:=0x3232323232323232
def yD:=0xff30ff30ff30ff30
def yE:=0xff33ff00ff33ff00
def yF:=0x2222222222222222
def yG:=0xbbaabbaabbaabbaa
def yH:=0xbabababababababa
def yI:=0x5550555055505550
def yJ:=0x5555000055550000
def yK:=0xffffccccffffcccc
def yL:=0xff000000ff0000
def yM:=0xddccddccddccddcc
def yN:=0xfc00fc00fc00fc00
def yO:=0x5544554455445544
def yP:=0xaa00aa00aa00aa
def yQ:=0xbbbbaaaabbbbaaaa
def yR:=0xc8c8c8c8c8c8c8c8
def yS:=0xf0f00000f0f0000
def yT:=0xff330000ff330000
def yU:=0xfffffffff0f0f0f0
def yV:=0x3330333033303330
def yW:=0xfa00fa00fa00fa00
def yX:=0xfcf0fcf0fcf0fcf0
def yY:=0xf300f300f300f300
def yZ:=0xfa00fa00fa00fa
def y00:=0xcf00cf00cf00cf00
def y01:=0xf0f0a0a0f0f0a0a
def y02:=0xff0f0000ff0f0000
def y03:=4294901760
def y04:=0xf5f0f5f0f5f0f5f0
def y05:=0xfcccfcccfcccfccc
def y06:=0xff300000ff300000
def y07:=4042322160
def y08:=0x3322332233223322
def y09:=0xdcdcdcdcdcdcdcdc
def y0a:=0xcc88cc88cc88cc88
def y0b:=0xc0c0f0f0c0c0f0f0
def y0c:=0xcccc0000cccc0000
def y0d:=0xcccc0000cccc
def y0e:=0xffc0ffc0ffc0ffc0
def y0f:=0x5555550055555500
def y0g:=0xf0f0a0a0f0f0a0a0
def y0h:=0xffffffffcccccccc
def y0i:=0xee00ee00ee00ee00
def y0j:=0xf0a0f0a0f0a0f0a
def y0k:=0xc0f0c0f0c0f0c0f0
def y0l:=0xfafa0000fafa
def y0m:=0xaaaafafaaaaafafa
def y0n:=0x88aa88aa88aa88aa
def y0o:=0xfc00fc00fc00fc
def y0p:=0x5454545454545454
def y0q:=0xfca8fca8fca8fca8
def y0r:=0xfaaafaaafaaafaaa
def y0s:=0xbb00bb00bb00bb00
def y0t:=0xfffafffafffafffa
def y0u:=0x3330330033303300
def y0v:=0xecececececececec
def y0w:=0x8a8a8a8a8a8a8a8a
def y0x:=0x30f030f030f030f0
def y0y:=0xffcc0000ffcc0000
def y0z:=0xffffffffffff0000
def y0A:=0xaafeaafeaafeaafe
def y0B:=0xe0e0e0e0e0e0e0e0
def y0C:=0x1100110011001100
def y0D:=0x5000500050005000
def y0E:=0xaf00af00af00af00
def y0F:=0xa0f0a0f0a0f0a0f0
def y0G:=0xff44ff44ff44ff44
def y0H:=0xaeaeaeaeaeaeaeae
def y0I:=0x8c8c8c8c8c8c8c8c
def y0J:=0xccc0cc00ccc0cc00
def y0K:=0x5555505055555050
def y0L:=0xffff5050ffff5050
def y0M:=0x2020202020202020
def y0N:=0x30003000300030
def y0O:=0xf0c0f0c0f0c0f0c0
def y0P:=0xccfcccfcccfcccfc
def y0Q:=0xcfcf0000cfcf0000
def y0R:=0xf0000000f00000
def y0S:=0xffffffff0000f0f0
def y0T:=0xf0f0f0f0a0a0a0a0
def y0U:=0x300030003000300
def y0V:=0xf3f0f3f0f3f0f3f0
def y0W:=0xafaaafaaafaaafaa
def y0X:=0xb0b0b0b0b0b0b0b0
def y0Y:=0xeaeaeaeaeaeaeaea
def y0Z:=0x500050005000500
def y10:=0x3000300030003000
def y11:=0xff0cff0cff0cff0c
def y12:=0xeeaaeeaaeeaaeeaa
def y13:=0xee00ee00ee00ee
def y14:=0x5f005f005f005f00
def y15:=0xff50ff50ff50ff50
def y16:=0xccc0ccc0ccc0ccc0
def y17:=0x3f003f003f003f00
def y18:=0x3333330033333300
def y19:=0xffa0ffa0ffa0ffa0
def y1a:=0xf0f0f000f0f0f0
def y1b:=0xffff0000aaaa
def y1c:=0xffffffff50505050
def y1d:=0xffffc0c0ffffc0c0
def y1e:=0xcececececececece
def y1f:=0x8888888888888888
def y1g:=0xcfcccfcccfcccfcc
def y1h:=0xbbbabbbabbbabbba
def y1i:=0xf500f500f500f500
def y1j:=0xfaf0faf0faf0faf0
def y1k:=0xa000a000a000a00
def y1l:=0xc000c000c000c00
def y1m:=0xaaa0aaa0aaa0aaa
def y1n:=0x1010101010101010
def y1o:=0x5504550455045504
def y1p:=0xf4f4f4f4f4f4f4f4
def y1q:=0xaaeeaaeeaaeeaaee
def y1r:=0xaafaaafaaafaaafa
def y1s:=0xff0faa0aff0faa0a
def y1t:=0xfafa0000fafa0000
def y1u:=0xf0f0f000f0f0f00
def y1v:=0xff00aa00ff00aa
def y1w:=0xfcfc0000fcfc
def y1x:=0x3030f0f03030f0f0
def y1y:=0xff00f000ff00f0
def y1z:=0xcceecceecceeccee
def y1A:=0xaa88aa88aa88aa88
def y1B:=0xcccc8888cccc8888
def y1C:=0x3333222233332222
def y1D:=0xbafabafabafabafa
def y1E:=0xbbbb0000bbbb0000
def y1F:=0x3f3f00003f3f0000
def y1G:=0xfcfcccccfcfccccc
def y1H:=0xffff3030ffff3030
def y1I:=0xffffffff30303030
def y1J:=0xf0f0c0c0f0f0c0c0
def y1K:=0xf0f03030f0f03030
def y1L:=0x5555555550505050
def y1M:=0xfffcfffcfffcfffc
def y1N:=0xfefefefefefefefe
def y1O:=0xbaaabaaabaaabaaa
def y1P:=0xf3a2f3a2f3a2f3a2
def y1Q:=0xffeeffeeffeeffee
def y1R:=0xf0a0f0a0f0a0f0a0
def y1S:=0xffc8ffc8ffc8ffc8
def y1T:=0x8888c8c88888c8c8
def y1U:=0xfff0ffa0fff0ffa0
def y1V:=0xfff00f00fff00f00
def y1W:=0x5550550055505500
def y1X:=0xbbbabbaabbbabbaa
def y1Y:=0xffff0f0affff0f0a
def y1Z:=0xfff00000fff0
def y20:=0xfff0aaa0fff0aaa0
def y21:=0xf0f0c0c0f0f0c0c
def y22:=0xffffffaaffffffaa
def y23:=0xffaa0000ffaa
def y24:=0xccccfcfcccccfcfc
def y25:=0xcccc0c0ccccc0c0c
def y26:=0xff00fff0ff00fff0
def y27:=0xff0fff00ff0fff00
def y28:=0xff22ff22ff22ff22
def y29:=9570295239278626
def y2a:=0xaa0aaa0aaa0aaa0a
def y2b:=0xffaa0000ffaa0000
def y2c:=0xdfccdfccdfccdfcc
def y2d:=0xeecceecceecceecc
def y2e:=0xa8a8a8a8a8a8a8a8
def y2f:=0xaa20aa20aa20aa20
def y2g:=0xaeeeaeeeaeeeaeee
def y2h:=0xccc0ccc0ccc0ccc
def y2i:=0xc000c000c000c000
def y2j:=0xf400f400f400f400
def y2k:=0xdc50dc50dc50dc50
def y2l:=0xffbbff00ffbbff00
def y2m:=0xccfcccccccfccccc
def y2n:=0xff300000ff30
def y2o:=0xc0f0f000c0f0f0
def y2p:=0xff30ff00ff30ff00
def y2q:=0xffcf0000ffcf0000
def y2r:=0x3030000030300000
def y2s:=0x33000000330000
def y2t:=0xffccff00ffccff00
def y2u:=0xccfc0000ccfc0000
def y2v:=0xff3f0000ff3f0000
def y2w:=0xc000c000c000c0
def y2x:=0xcc0ccc0ccc0ccc0c
def y2y:=4294945450
def y2z:=0xfffff0f0ffffa0a0
def y2A:=0xffff0c0cffff0c0c
def y2B:=0xf0f0f0f0c0c0c0c0
def y2C:=0xf2f2f2f2f2f2f2f2
def y2D:=0x7070707070707070
def y2E:=0x4c4c4c4c4c4c4c4c
def y2F:=0xabaaabaaabaaabaa
def y2G:=0xe0e0e0e0e0e0e0e
def y2H:=0xf0c0f0c0f0c0f0c
def y2I:=0xfbf0fbf0fbf0fbf0
def y2J:=0xfcf8fcf8fcf8fcf8
def y2K:=0xf0fcf0fcf0fcf0fc
def y2L:=0xfeccfeccfeccfecc
def y2M:=0xcf8acf8acf8acf8a
def y2N:=0xcfcecfcecfcecfce
def y2O:=0x44004400440044
def y2P:=0x50005000500050
def y2Q:=0xf0ffafa0f0ffafa
def y2R:=0x303030f0303030f0
def y2S:=0xffffcc00ffffcc00
def y2T:=0x888a88aa888a88aa
def y2U:=0xff00fa00ff00fa
def y2V:=0xafafaf00afafaf00
def y2W:=0x50ff505050ff5050
def y2X:=0xffaa0f0affaa0f0a
def y2Y:=0xffff5550ffff5550
def y2Z:=0xaafa0000aafa
def y30:=0xf0ff0f00f0ff0f0
def y31:=0xbbbbbababbbbbaba
def y32:=0x2222323222223232
def y33:=0xfff0f000fff0f0
def y34:=0xfffffafafffffafa
def y35:=88304527626320
def y36:=0xafaf0000afaf0000
def y37:=0xfffffff0fffffff0
def y38:=0xffff00f0ffff00f0
def y39:=0xccccc0c0ccccc0c0
def y3a:=0x3333303033333030
def y3b:=0xcccccc00cccccc00
def y3c:=0xf0f0f000f0f0f000
def y3d:=0xf0fff0f0f0fff0f0
def y3e:=0xf000f0f0f000f0f0
def y3f:=0xccecccecccecccec
def y3g:=0xd0d0d0d0d0d0d0d0
def y3h:=0xa000a000a000a0
def y3i:=0xf050f050f050f050
def y3j:=0xffccaa88ffccaa88
def y3k:=0xff33aa22ff33aa22
def y3l:=0x55000000550000
def y3m:=0xff55ff00ff55ff00
def y3n:=0xaaffaaaaaaffaaaa
def y3o:=0x202020202020202
def y3p:=0x2200220022002200
def y3q:=0xdd00dd00dd00dd00
def y3r:=0xbfaabfaabfaabfaa
def y3s:=0x55ff000055ff0000
def y3t:=0x7300730073007300
def y3u:=0x7350735073507350
def y3v:=0xdc00dc00dc00dc00
def y3w:=0xb0a0b0a0b0a0b0a0
def y3x:=0xff440000ff440000
def y3y:=0x40f040f040f040f0
def y3z:=0x44f444f444f444f4
def y3A:=0xb000b000b000b0
def y3B:=0xffc00000ffc00000
def y3C:=0x3f0000003f0000
def y3D:=0xff3fff00ff3fff00
def y3E:=0xffc0c0c0ffc0c0c0
def y3F:=0xcf000000cf0000
def y3G:=0xffcfff00ffcfff00
def y3H:=0xff303030ff303030
def y3I:=0xf3f00000f3f0000
def y3J:=0xfcf00000fcf0000
def y3K:=0xf0300000f0300000
def y3L:=0xff30fff0ff30fff0
def y3M:=0xffc0fff0ffc0fff0
def y3N:=0x4454445444544454
def y3O:=0x33f3000033f30000
def y3P:=0xffcfccccffcfcccc
def y3Q:=0xfc00cc00fc00cc
def y3R:=0xf030f030f030f030
def y3S:=0xffccccccffcccccc
def y3T:=0xffccf0c0ffccf0c0
def y3U:=0x33003000330030
def y3V:=0xffffffffffff5050
def y3W:=4294922320
def y3X:=0xffff00005050
def y3Y:=0x50505050ffff5050
def y3Z:=0xfffffffff0f0a0a0
def y40:=0xffff0f0faaaa0a0a
def y41:=0xc0c0c0c0ffffc0c0
def y42:=0xc0cfcfc0c0cfcfc
def y43:=0xffffffffffff3030
def y44:=4294914096
def y45:=0xffff00003030
def y46:=0x30303030ffff3030
def y47:=0xfffffffff0f0c0c0
def y48:=0xffffccccf0f0c0c0
def y49:=0xffff3333f0f03030
def y4a:=0xffff0f0fcccc0c0c
def y4b:=0xfffff0f0ffffc0c0
def y4c:=2863332090
def y4d:=0x5555555500005050
def y4e:=0xffff5555ffff5050
def y4f:=0xffffffffffffaaaa
def y4g:=0xa0a0f0f0a0a0f0f0
def y4h:=4294954188
def y4i:=0xf3f3f0f0f3f3f0f0
def y4j:=0xffff0000cccc
def y4k:=0xfafaaaaafafaaaaa
def y4l:=61680
def y4m:=0xafafaaaaafafaaaa
def y4n:=0xffff0000f0f0
def y4o:=0xaaaaaaaaffffaaaa
def y4p:=0xf0f0f0f00000f0f0
def s0_T:=0xbebebebebebebebe
def s0_R:List Nat:=[0,1,2]
def s0_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B:bOK s0_T s0_R s0_E=true:=by decide +kernel
def s0_Z:List SD:=[]
theorem s0_Z_ok:∀ s∈s0_Z,SP true s0_R s0_T s:=zN
def s0_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s0_t:Tb:=(s0_C.map (mC true s0_Z),[],[[]],[1,2,3,4,5,7],[0,6])
set_option maxHeartbeats 0 in
theorem s0_tp:TP true s0_R s0_T s0_t:=mTP (cG s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM:List Nat:=[2,4,8,16,32,128]
def s0_QM:List Nat:=[1,64]
def s0_C16:=t16 s0_t.cuts
def s0_K16:=t16 (s0_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s0_cfg:DC true s0_R s0_T s0_E s0_t 0 0 3 6 2 4 1365 4095 s0_PM s0_QM s0_C16 s0_K16:=mDC s0_B s0_tp (by decide +kernel)
def s0_P:List (List Nat):=[[0,1,2,3]]
def s0_d_1:List (List Nat):=[[yj,yc],[y6,yf]]
set_option maxHeartbeats 0 in
theorem s0_l_1:LN true s0_T 1 s0_d_1:=lSF (nl:=0) (nx:=[]) (dH s0_P 0 0 []) s0_cfg (LN0 true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1:=t16 s0_d_1
theorem s0_n_1:2=s0_d_1.length:=rfl
def s0_d_2:List (List Nat):=[[y1,yc,y3],[y6,y1,y3],[y1,y0,yf],[yj,y1,y0]]
set_option maxHeartbeats 0 in
theorem s0_l_2:LN true s0_T 2 s0_d_2:=lSF (nl:=2) (nx:=s0_x_1) (dH s0_P 4 4 [272]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2:=t16 s0_d_2
theorem s0_n_2:4=s0_d_2.length:=rfl
def s0_d_3:List (List Nat):=[[y1,y0,y3]]
set_option maxHeartbeats 0 in
theorem s0_l_3:LN true s0_T 3 s0_d_3:=lSF (nl:=4) (nx:=s0_x_2) (dH s0_P 4 4 [291]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L:Lw true s0_R s0_T 4:=lSr s0_B s0_l_3 (by decide +kernel)

def s1_T:=0x3e3e3e3e3e3e3e3e
def s1_R:List Nat:=[0,1,2]
def s1_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B:bOK s1_T s1_R s1_E=true:=by decide +kernel
def s1_Z:List SD:=[]
theorem s1_Z_ok:∀ s∈s1_Z,SP true s1_R s1_T s:=zN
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
def s1_d_1:List (List Nat):=[[y0,y2C],[y1e,y3]]
set_option maxHeartbeats 0 in
theorem s1_l_1:LN true s1_T 1 s1_d_1:=lSF (nl:=0) (nx:=[]) (dH s1_P 0 0 []) s1_cfg (LN0 true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1:=t16 s1_d_1
theorem s1_n_1:2=s1_d_1.length:=rfl
def s1_d_2:List (List Nat):=[[y0,yc,y3],[yF,y0,y3],[y0,y3,yf],[yz,y0,y3]]
set_option maxHeartbeats 0 in
theorem s1_l_2:LN true s1_T 2 s1_d_2:=lSF (nl:=2) (nx:=s1_x_1) (dH s1_P 2 2 [1]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2:=t16 s1_d_2
theorem s1_n_2:4=s1_d_2.length:=rfl
def s1_d_3:List (List Nat):=[[y1,y0,y3]]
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
theorem s2_Z_ok:∀ s∈s2_Z,SP true s2_R s2_T s:=zN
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
def s2_d_1:List (List Nat):=[[y2D,y0],[y2E,y3]]
set_option maxHeartbeats 0 in
theorem s2_l_1:LN true s2_T 1 s2_d_1:=lSF (nl:=0) (nx:=[]) (dH s2_P 0 0 []) s2_cfg (LN0 true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1:=t16 s2_d_1
theorem s2_n_1:2=s2_d_1.length:=rfl
def s2_d_2:List (List Nat):=[[y1f,y0,y3],[y6,y0,y3],[yw,y0,y3],[yj,y0,y3]]
set_option maxHeartbeats 0 in
theorem s2_l_2:LN true s2_T 2 s2_d_2:=lSF (nl:=2) (nx:=s2_x_1) (dH s2_P 2 2 [1]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2:=t16 s2_d_2
theorem s2_n_2:4=s2_d_2.length:=rfl
def s2_d_3:List (List Nat):=[[y1,y0,y3]]
set_option maxHeartbeats 0 in
theorem s2_l_3:LN true s2_T 3 s2_d_3:=lSF (nl:=4) (nx:=s2_x_2) (dH s2_P 4 4 [291]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L:Lw true s2_R s2_T 4:=lSr s2_B s2_l_3 (by decide +kernel)

def s3_T:=0x8ffa8ffa8ffa8ffa
def s3_R:List Nat:=[0,1,2,3]
def s3_E:List (Nat×Nat×Nat):=[(0,0,1),(1,13,15),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s3_B:bOK s3_T s3_R s3_E=true:=by decide +kernel
def s3_Z:List SD:=[(13107,4,[0,2,3],false),(52428,4,[0,2,3],false),(42405,4,[1,0,3],false),(43605,4,[1,0,2],false)]
set_option maxHeartbeats 0 in
theorem s3_Z_ok:∀ s∈s3_Z,SP true s3_R s3_T s:=zC (mS (w:=0) s3_B s1_B s1_L (by decide +kernel)) (zC (mS (w:=2) s3_B s0_B s0_L (by decide +kernel)) (zC (mEq (src:=0) (dst:=2) s3_B s2_B s2_L (by decide +kernel)) (zC (mEq (src:=0) (dst:=3) s3_B s2_B s2_L (by decide +kernel)) (zN))))
def s3_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(0,[(1,0,1)]),(1,[(1,0,1)]),(0,[(1,0,2)]),(1,[(1,0,2)]),(2,[]),(3,[])]
def s3_t:Tb:=(s3_C.map (mC true s3_Z),[],[[]],[1,3,4,5,6,7,8,9,10,11,15],[0,2,12,13,14])
set_option maxHeartbeats 0 in
theorem s3_tp:TP true s3_R s3_T s3_t:=mTP (cG s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM:List Nat:=[2,8,16,32,64,128,256,512,1024,2048,32768]
def s3_QM:List Nat:=[1,4,4096,8192,16384]
def s3_C16:=t16 s3_t.cuts
def s3_K16:=t16 (s3_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s3_cfg:DC true s3_R s3_T s3_E s3_t 8 8 31 11 5 32 0x4210842108421 0x7fffffffffffff s3_PM s3_QM s3_C16 s3_K16:=mDC s3_B s3_tp (by decide +kernel)
def s3_P:List (List Nat):=[[0,1,6,7,8,2,3,4,5,9,10,11,12,13,14,15]]
def s3_d_3:List (List Nat):=[[y1,y0,yi,yd]]
set_option maxHeartbeats 0 in
theorem s3_l_3:LN true s3_T 3 s3_d_3:=lSF (nl:=0) (nx:=[]) (dH s3_P 0 0 []) s3_cfg (LN0 true s3_T 2) rfl rfl (by decide +kernel)
def s3_x_3:=t16 s3_d_3
theorem s3_n_3:1=s3_d_3.length:=rfl
def s3_d_4:List (List Nat):=[[yw,y1,y0,y3,y2],[y1,y0,y3,yf,y2],[yx,y1,y0,y3,y2],[y1,y0,y3,y2,yk],[y1,y0,yi,y3,y2],[y1,y0,y3,y2,yd],[y7,y1,y0,y3,y2],[yq,y1,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s3_l_4:LN true s3_T 4 s3_d_4:=lSF (nl:=1) (nx:=s3_x_3) (dH s3_P 26 26 [0x1560101780101401423103210]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
def s3_x_4:=t16 s3_d_4
theorem s3_n_4:8=s3_d_4.length:=rfl
def s3_d_5:List (List Nat):=[[y1,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s3_l_5:LN true s3_T 5 s3_d_5:=lSF (nl:=8) (nx:=s3_x_4) (dH s3_P 22 30 [0xe1104922ab0330e210e21b1b2b3b4]) s3_cfg s3_l_4 s3_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L:Lw true s3_R s3_T 6:=lSr s3_B s3_l_5 (by decide +kernel)

def s4_T:=0x1e1e1e1e1e1e1e1e
def s4_R:List Nat:=[0,1,2]
def s4_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B:bOK s4_T s4_R s4_E=true:=by decide +kernel
def s4_Z:List SD:=[]
theorem s4_Z_ok:∀ s∈s4_Z,SP true s4_R s4_T s:=zN
def s4_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s4_t:Tb:=(s4_C.map (mC true s4_Z),[],[[]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp:TP true s4_R s4_T s4_t:=mTP (cG s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM:List Nat:=[2,4,8,16]
def s4_QM:List Nat:=[1,32,64,128]
def s4_C16:=t16 s4_t.cuts
def s4_K16:=t16 (s4_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s4_cfg:DC true s4_R s4_T s4_E s4_t 0 0 15 4 4 16 4369 65535 s4_PM s4_QM s4_C16 s4_K16:=mDC s4_B s4_tp (by decide +kernel)
def s4_P:List (List Nat):=[[0,1,2,3,4]]
def s4_d_1:List (List Nat):=[[yc,y3]]
set_option maxHeartbeats 0 in
theorem s4_l_1:LN true s4_T 1 s4_d_1:=lSF (nl:=0) (nx:=[]) (dH s4_P 0 0 []) s4_cfg (LN0 true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1:=t16 s4_d_1
theorem s4_n_1:1=s4_d_1.length:=rfl
def s4_d_2:List (List Nat):=[[y1,yc,y3],[y0,yc,y3],[yc,y3],[yF,y0,y3],[y6,y1,y3]]
set_option maxHeartbeats 0 in
theorem s4_l_2:LN true s4_T 2 s4_d_2:=lSF (nl:=1) (nx:=s4_x_1) (dH s4_P 2 2 [0]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2:=t16 s4_d_2
theorem s4_n_2:5=s4_d_2.length:=rfl
def s4_d_3:List (List Nat):=[[y1,y0,y3]]
set_option maxHeartbeats 0 in
theorem s4_l_3:LN true s4_T 3 s4_d_3:=lSF (nl:=5) (nx:=s4_x_2) (dH s4_P 5 5 [4660]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L:Lw true s4_R s4_T 4:=lSr s4_B s4_l_3 (by decide +kernel)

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
def s5_d_2:List (List Nat):=[[y1,y0,y3]]
set_option maxHeartbeats 0 in
theorem s5_l_2:LN true s5_T 2 s5_d_2:=lSF (nl:=0) (nx:=[]) (dH s5_P 0 0 []) s5_cfg (LN0 true s5_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L:Lw true s5_R s5_T 3:=lSr s5_B s5_l_2 (by decide +kernel)

def s6_T:=0x8e8e8e8e8e8e8e8e
def s6_R:List Nat:=[0,1,2]
def s6_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s6_B:bOK s6_T s6_R s6_E=true:=by decide +kernel
def s6_Z:List SD:=[]
theorem s6_Z_ok:∀ s∈s6_Z,SP true s6_R s6_T s:=zN
def s6_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s6_t:Tb:=(s6_C.map (mC true s6_Z),[],[[]],[1,2,3,7],[0,4,5,6])
set_option maxHeartbeats 0 in
theorem s6_tp:TP true s6_R s6_T s6_t:=mTP (cG s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM:List Nat:=[2,4,8,128]
def s6_QM:List Nat:=[1,16,32,64]
def s6_C16:=t16 s6_t.cuts
def s6_K16:=t16 (s6_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s6_cfg:DC true s6_R s6_T s6_E s6_t 0 0 15 4 4 16 4369 65535 s6_PM s6_QM s6_C16 s6_K16:=mDC s6_B s6_tp (by decide +kernel)
def s6_P:List (List Nat):=[]
def s6_d_3:List (List Nat):=[[y1,y0,y3]]
set_option maxHeartbeats 0 in
theorem s6_l_3:LN true s6_T 3 s6_d_3:=lSF (nl:=0) (nx:=[]) (dH s6_P 0 0 []) s6_cfg (LN0 true s6_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L:Lw true s6_R s6_T 4:=lSr s6_B s6_l_3 (by decide +kernel)

def s7_T:=0x8bfe8bfe8bfe8bfe
def s7_R:List Nat:=[0,1,2,3]
def s7_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B:bOK s7_T s7_R s7_E=true:=by decide +kernel
def s7_Z:List SD:=[(21845,4,[1,2,3],false),(13107,4,[0,2,3],false),(3855,4,[0,1,3],false),(65280,3,[2,1,0],true),(61455,4,[0,1,2],false),(43605,4,[1,0,2],false)]
set_option maxHeartbeats 0 in
theorem s7_Z_ok:∀ s∈s7_Z,SP true s7_R s7_T s:=zC (mS (w:=0) s7_B s4_B s4_L (by decide +kernel)) (zC (mS (w:=0) s7_B s1_B s1_L (by decide +kernel)) (zC (mS (w:=0) s7_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=8) s7_B s5_B s5_L (by decide +kernel)) (zC (mEq (src:=2) (dst:=3) s7_B s6_B s6_L (by decide +kernel)) (zC (mEq (src:=0) (dst:=3) s7_B s0_B s0_L (by decide +kernel)) (zN))))))
def s7_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,0,1)]),(1,[]),(2,[(1,0,1)]),(0,[(3,0,1)]),(2,[(3,0,2)]),(1,[(1,0,2)]),(2,[(3,0,1)]),(3,[]),(4,[]),(2,[]),(0,[]),(5,[]),(1,[(1,0,1)]),(2,[(1,0,2)])]
def s7_t:Tb:=(s7_C.map (mC true s7_Z),[],[[]],[1,2,3,4,5,6,7,8,9,11,15],[0,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s7_tp:TP true s7_R s7_T s7_t:=mTP (cG s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM:List Nat:=[2,4,8,16,32,64,128,256,512,2048,32768]
def s7_QM:List Nat:=[1,1024,4096,8192,16384]
def s7_C16:=t16 s7_t.cuts
def s7_K16:=t16 (s7_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s7_cfg:DC true s7_R s7_T s7_E s7_t 14 14 31 11 5 32 0x4210842108421 0x7fffffffffffff s7_PM s7_QM s7_C16 s7_K16:=mDC s7_B s7_tp (by decide +kernel)
def s7_P:List (List Nat):=[[1,0,2,7,9,10,8,14,5,17,15,16,20,21,22,23],[3,18,19,24,25,26,27,4,11,6,28,29,30,32,33,34],[35,37,38,39,43,12,13,31,36,40,41,42,44,45,46,47],[48,49,50,51,52,53,54,55,56,57,58]]
def s7_d_2:List (List Nat):=[[yh,y0A,yb]]
set_option maxHeartbeats 0 in
theorem s7_l_2:LN true s7_T 2 s7_d_2:=lSF (nl:=0) (nx:=[]) (dH s7_P 0 0 []) s7_cfg (LN0 true s7_T 1) rfl rfl (by decide +kernel)
def s7_x_2:=t16 s7_d_2
theorem s7_n_2:1=s7_d_2.length:=rfl
def s7_d_3:List (List Nat):=[[y9,ya,yc,y2],[yh,ya,yc,y3],[yC,y1,yb,y2],[yh,y1,yb,yk],[y08,y1,yb,y2],[y1,yM,yb,y2],[yh,ya,y1,yb],[yV,y1,yb,y2],[y1,y1g,yb,y2],[yh,yG,yb,y2],[yh,y0n,yb,y2],[yh,y1,yN,yb],[y0o,yh,y1,yb],[y1,y0,yN,y1M],[y0A,y0,yb,y2],[y2F,y0,yb,y2],[y1h,y0,y3,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3:LN true s7_T 3 s7_d_3:=lSF (nl:=1) (nx:=s7_x_2) (dH s7_P 4 5 [123255]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
def s7_x_3:=t16 s7_d_3
theorem s7_n_3:17=s7_d_3.length:=rfl
def s7_d_4:List (List Nat):=[[ya,y0,yc,y3,y2],[y9,y1,yc,y2],[yh,y1,yc,y3,y2],[y1,y0,y3,y1N,y2],[y2G,y1,y0,y3,y2],[y1,y0,y0i,y3,y2],[ya,y0,y3,yf,y2],[y1,y0,yf,yb,y2],[yC,y1,y0,y3,y2],[yq,y1,y0,yf,y2],[y1,y0,y3,yW,y2],[y1,y0,yb,y2,yk],[y9,y1,y0,y2,yk],[yh,y1,y0,y3,yk],[y08,y1,y0,y3,y2],[y0j,y1,y0,y3,y2],[y1,y0,yM,y3,y2],[y1,y0,y3,y04,y2],[ya,y1,y0,yb,y2],[y9,ya,y1,y0,y2],[ya,y1,y0,y3,ye],[yh,ya,y1,y0,y3],[y0p,y1,y0,y3,y2],[yh,y1,y3,yb,y2],[y1,y0,yb,y2,yd],[yq,y1,y0,yb,y2],[y1,y0,y3,yN,y2],[y1,y0,yb,y1N,y2],[y0p,y1,y0,yb,y2],[yh,y1,yb,y2],[y1,y0,yN,yb,y2],[y1,y0,yb,y2,y1M],[y0o,y1,y0,yb,y2],[y0U,y1,y0,yb,y2],[yO,y1,y0,y3,y2],[y2H,y1,y0,y3,y2],[yh,yG,y0,y3,y2],[y1,yG,y0,y3,y2],[yG,y0,y3,y2],[yh,y0n,y0,y3,y2],[y1,y0,y3,y0V,y2],[yI,y1,y0,y3,y2],[yV,y1,y0,y3,y2],[y1,y0W,y0,y3,y2],[y1,y0,y1g,y3,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4:LN true s7_T 4 s7_d_4:=lSF (nl:=17) (nx:=s7_x_3) (dH s7_P 103 11 [0x7a2e100b571a212bc10b0120b01190b681898b61b71b701b171ab111be12230b260b300612b01e0be1b4b81124009b1b9ba02b9bbb2bbbf140bac01b31b48e0,0xb8c110b2b30]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_x_4:=t16 s7_d_4
theorem s7_n_4:45=s7_d_4.length:=rfl
def s7_d_5:List (List Nat):=[[y1,y0,yc,y3,y2],[y1,y0,y3,yf,y2],[y1,y0,y3,y2,yk],[ya,y1,y0,y3,y2],[y1,y0,y3,yb,y2],[y1,y0,yb,y2],[y9,y1,y0,y2],[y1,y0,y3,y2,ye],[yh,y1,y0,y3,y2],[y1,y0,y3,y2,yd],[yq,y1,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s7_l_5:LN true s7_T 5 s7_d_5:=lSF (nl:=45) (nx:=s7_x_4) (dH s7_P 254 75 [0x1010e057110e02a0b029b62b733bd5ca1212e05b1b24090b3114b4b833688131353b9ba3bb030bfcb3232c011330c1bd02cc621175b151313c2c3c4c5bcbc1e0,0xb214191cd0e124020c6004c74c8ce3361101101cf1d01b91c20040e2c9d1d2d3d42442b54040242400a0e0b5bab5c30e13c4131d50e2303232d6001d7d8d9bdd,0xa15302db6200b00bbc50c6c90e0300131dcc74030dd232363221de610df603322b44c842323]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_x_5:=t16 s7_d_5
theorem s7_n_5:11=s7_d_5.length:=rfl
def s7_d_6:List (List Nat):=[[y1,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s7_l_6:LN true s7_T 6 s7_d_6:=lSF (nl:=11) (nx:=s7_x_5) (dH s7_P 26 34 [0x7504a545b0590b6b704b10b20b34b44b8]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L:Lw true s7_R s7_T 7:=lSr s7_B s7_l_6 (by decide +kernel)

def s8_T:=0x1a1a1a1a1a1a1a1a
def s8_R:List Nat:=[0,1,2]
def s8_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s8_B:bOK s8_T s8_R s8_E=true:=by decide +kernel
def s8_Z:List SD:=[]
theorem s8_Z_ok:∀ s∈s8_Z,SP true s8_R s8_T s:=zN
def s8_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s8_t:Tb:=(s8_C.map (mC true s8_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s8_tp:TP true s8_R s8_T s8_t:=mTP (cG s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM:List Nat:=[2,8,16]
def s8_QM:List Nat:=[1,4,32,64,128]
def s8_C16:=t16 s8_t.cuts
def s8_K16:=t16 (s8_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s8_cfg:DC true s8_R s8_T s8_E s8_t 0 0 31 3 5 32 1057 32767 s8_PM s8_QM s8_C16 s8_K16:=mDC s8_B s8_tp (by decide +kernel)
def s8_P:List (List Nat):=[[0,1,2,3]]
def s8_d_1:List (List Nat):=[[y1,y0X],[y0Y,y3]]
set_option maxHeartbeats 0 in
theorem s8_l_1:LN true s8_T 1 s8_d_1:=lSF (nl:=0) (nx:=[]) (dH s8_P 0 0 []) s8_cfg (LN0 true s8_T 0) rfl rfl (by decide +kernel)
def s8_x_1:=t16 s8_d_1
theorem s8_n_1:2=s8_d_1.length:=rfl
def s8_d_2:List (List Nat):=[[y1,yc,y3],[y6,y1,y3],[y1,yo,y3],[y9,y1,y3]]
set_option maxHeartbeats 0 in
theorem s8_l_2:LN true s8_T 2 s8_d_2:=lSF (nl:=2) (nx:=s8_x_1) (dH s8_P 2 2 [1]) s8_cfg s8_l_1 s8_n_1 rfl (by decide +kernel)
def s8_x_2:=t16 s8_d_2
theorem s8_n_2:4=s8_d_2.length:=rfl
def s8_d_3:List (List Nat):=[[y1,y0,y3]]
set_option maxHeartbeats 0 in
theorem s8_l_3:LN true s8_T 3 s8_d_3:=lSF (nl:=4) (nx:=s8_x_2) (dH s8_P 4 4 [291]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L:Lw true s8_R s8_T 4:=lSr s8_B s8_l_3 (by decide +kernel)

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
def s9_d_1:List (List Nat):=[[yf,yb],[yz,ym]]
set_option maxHeartbeats 0 in
theorem s9_l_1:LN true s9_T 1 s9_d_1:=lSF (nl:=0) (nx:=[]) (dH s9_P 0 0 []) s9_cfg (LN0 true s9_T 0) rfl rfl (by decide +kernel)
def s9_x_1:=t16 s9_d_1
theorem s9_n_1:2=s9_d_1.length:=rfl
def s9_d_2:List (List Nat):=[[y0,y3,yf],[yz,y0,y3],[y1,y3,yb],[ym,y1,y3]]
set_option maxHeartbeats 0 in
theorem s9_l_2:LN true s9_T 2 s9_d_2:=lSF (nl:=2) (nx:=s9_x_1) (dH s9_P 4 4 [257]) s9_cfg s9_l_1 s9_n_1 rfl (by decide +kernel)
def s9_x_2:=t16 s9_d_2
theorem s9_n_2:4=s9_d_2.length:=rfl
def s9_d_3:List (List Nat):=[[y1,y0,y3]]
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
theorem s10_Z_ok:∀ s∈s10_Z,SP true s10_R s10_T s:=zN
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
def s10_d_1:List (List Nat):=[[y0,y0B],[y09,y3]]
set_option maxHeartbeats 0 in
theorem s10_l_1:LN true s10_T 1 s10_d_1:=lSF (nl:=0) (nx:=[]) (dH s10_P 0 0 []) s10_cfg (LN0 true s10_T 0) rfl rfl (by decide +kernel)
def s10_x_1:=t16 s10_d_1
theorem s10_n_1:2=s10_d_1.length:=rfl
def s10_d_2:List (List Nat):=[[y0,yc,y3],[yF,y0,y3],[yw,y0,y3],[yj,y0,y3]]
set_option maxHeartbeats 0 in
theorem s10_l_2:LN true s10_T 2 s10_d_2:=lSF (nl:=2) (nx:=s10_x_1) (dH s10_P 2 2 [1]) s10_cfg s10_l_1 s10_n_1 rfl (by decide +kernel)
def s10_x_2:=t16 s10_d_2
theorem s10_n_2:4=s10_d_2.length:=rfl
def s10_d_3:List (List Nat):=[[y1,y0,y3]]
set_option maxHeartbeats 0 in
theorem s10_l_3:LN true s10_T 3 s10_d_3:=lSF (nl:=4) (nx:=s10_x_2) (dH s10_P 4 4 [291]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L:Lw true s10_R s10_T 4:=lSr s10_B s10_l_3 (by decide +kernel)

def s11_T:=0x2828282828282828
def s11_R:List Nat:=[0,1,2]
def s11_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s11_B:bOK s11_T s11_R s11_E=true:=by decide +kernel
def s11_Z:List SD:=[]
theorem s11_Z_ok:∀ s∈s11_Z,SP true s11_R s11_T s:=zN
def s11_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s11_t:Tb:=(s11_C.map (mC true s11_Z),[],[[]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s11_tp:TP true s11_R s11_T s11_t:=mTP (cG s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM:List Nat:=[8,32]
def s11_QM:List Nat:=[1,2,4,16,64,128]
def s11_C16:=t16 s11_t.cuts
def s11_K16:=t16 (s11_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s11_cfg:DC true s11_R s11_T s11_E s11_t 0 0 63 2 6 64 65 4095 s11_PM s11_QM s11_C16 s11_K16:=mDC s11_B s11_tp (by decide +kernel)
def s11_P:List (List Nat):=[[0,1,2,3]]
def s11_d_1:List (List Nat):=[[y1f,yw],[yz,yF]]
set_option maxHeartbeats 0 in
theorem s11_l_1:LN true s11_T 1 s11_d_1:=lSF (nl:=0) (nx:=[]) (dH s11_P 0 0 []) s11_cfg (LN0 true s11_T 0) rfl rfl (by decide +kernel)
def s11_x_1:=t16 s11_d_1
theorem s11_n_1:2=s11_d_1.length:=rfl
def s11_d_2:List (List Nat):=[[y1f,y1,y3],[yF,y1,y3],[yw,y1,y0],[yz,y1,y0]]
set_option maxHeartbeats 0 in
theorem s11_l_2:LN true s11_T 2 s11_d_2:=lSF (nl:=2) (nx:=s11_x_1) (dH s11_P 4 4 [257]) s11_cfg s11_l_1 s11_n_1 rfl (by decide +kernel)
def s11_x_2:=t16 s11_d_2
theorem s11_n_2:4=s11_d_2.length:=rfl
def s11_d_3:List (List Nat):=[[y1,y0,y3]]
set_option maxHeartbeats 0 in
theorem s11_l_3:LN true s11_T 3 s11_d_3:=lSF (nl:=4) (nx:=s11_x_2) (dH s11_P 4 4 [291]) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L:Lw true s11_R s11_T 4:=lSr s11_B s11_l_3 (by decide +kernel)

def s12_T:=0x6f006f006f006f0
def s12_R:List Nat:=[0,1,2,3]
def s12_E:List (Nat×Nat×Nat):=[(0,8,9),(1,8,10),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s12_B:bOK s12_T s12_R s12_E=true:=by decide +kernel
def s12_Z:List SD:=[(43690,4,[2,1,3],false),(65280,4,[0,1,2],false),(13107,4,[0,2,3],false),(3855,4,[3,0,1],false),(52428,4,[2,0,3],false),(21845,4,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s12_Z_ok:∀ s∈s12_Z,SP true s12_R s12_T s:=zC (mS (w:=1) s12_B s8_B s8_L (by decide +kernel)) (zC (mS (w:=8) s12_B s9_B s9_L (by decide +kernel)) (zC (mS (w:=0) s12_B s10_B s10_L (by decide +kernel)) (zC (mS (w:=0) s12_B s11_B s11_L (by decide +kernel)) (zC (mS (w:=2) s12_B s8_B s8_L (by decide +kernel)) (zC (mS (w:=0) s12_B s10_B s10_L (by decide +kernel)) (zN))))))
def s12_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,1,2),(1,3,0)]),(1,[(1,0,2),(1,1,2)]),(2,[(1,0,1),(0,3,2)]),(3,[(0,2,0),(0,1,0)]),(4,[(2,1,0),(3,3,2)]),(3,[(3,1,0),(3,2,0)]),(1,[(2,0,2),(2,1,2)]),(5,[(3,0,2),(1,3,1)]),(4,[(0,1,2),(1,3,0)]),(5,[(1,0,1),(0,3,2)]),(2,[(3,0,2),(1,3,1)]),(0,[(2,1,0),(3,3,2)]),(2,[(1,0,1)]),(3,[(0,2,0)]),(4,[(1,1,0)]),(5,[(0,0,2)]),(0,[(0,1,2)]),(1,[(1,0,2)]),(3,[(3,2,0)]),(5,[(3,0,2)]),(3,[(0,1,0)]),(3,[(3,1,0)]),(1,[(2,0,2)]),(2,[(2,0,1)]),(4,[(2,1,0)]),(5,[(1,0,1)]),(2,[(0,0,2)]),(4,[(0,1,2)]),(1,[(1,1,2)]),(1,[(2,1,2)]),(5,[(2,0,1)]),(2,[(3,0,2)]),(0,[(2,1,0)]),(3,[]),(5,[]),(0,[]),(1,[]),(4,[(3,1,2)]),(4,[]),(0,[(1,1,0)]),(2,[]),(0,[(3,1,2)])]
def s12_t:Tb:=(s12_C.map (mC true s12_Z),[],[[]],[4,5,6,7,9,10],[0,1,2,3,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp:TP true s12_R s12_T s12_t:=mTP (cG s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM:List Nat:=[16,32,64,128,512,1024]
def s12_QM:List Nat:=[1,2,4,8,256,2048,4096,8192,16384,32768]
def s12_C16:=t16 s12_t.cuts
def s12_K16:=t16 (s12_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s12_cfg:DC true s12_R s12_T s12_E s12_t 42 42 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s12_PM s12_QM s12_C16 s12_K16:=mDC s12_B s12_tp (by decide +kernel)
def s12_P:List (List Nat):=[[13,17,33,12,14,36,15,21,16,18,20,34,29,38,22,28],[35,6,19,42,43,25,40,0,1,2,3,4,44,45,26,27],[31,5,23,46,47,30,49,50,24,48,32,52,53,7,8,9],[10,11,51,37,39,54,55,56,57,41,58,59,60,61]]
def s12_d_2:List (List Nat):=[[yW,yX],[y0V,y1i],[y1j,yN],[yY,y04]]
set_option maxHeartbeats 0 in
theorem s12_l_2:LN true s12_T 2 s12_d_2:=lSF (nl:=0) (nx:=[]) (dH s12_P 0 0 []) s12_cfg (LN0 true s12_T 1) rfl rfl (by decide +kernel)
def s12_x_2:=t16 s12_d_2
theorem s12_n_2:4=s12_d_2.length:=rfl
def s12_d_3:List (List Nat):=[[yf,yX,y2],[yt,y3,yW],[yh,y3,y1i],[yz,y0V,y2],[y1j,yb,y2],[yx,y3,yN],[ym,y04,y2],[ya,y3,yY],[y1k,y1l,y3,y2],[y0U,y1k,y3,y2],[y0Z,y1l,y3,y2],[y0U,y0Z,y3,y2]]
set_option maxHeartbeats 0 in
theorem s12_l_3:LN true s12_T 3 s12_d_3:=lSF (nl:=4) (nx:=s12_x_2) (dH s12_P 50 100 [0xbcbdb8bcbcbebfb8bebec0c6b9c0c0b6b6d2b6b9d3bdc1bdbdd4bfc1bfbfb6b6d5b6c2d6c6c2c6c6bfb6bfbdc0b6bebcc6bd]) s12_cfg s12_l_2 s12_n_2 rfl (by decide +kernel)
def s12_x_3:=t16 s12_d_3
theorem s12_n_3:12=s12_d_3.length:=rfl
def s12_d_4:List (List Nat):=[[yt,y3,yf,y2],[yh,y3,yf,y2],[y0,y3,yW,y2],[y0,y3,y1i,y2],[yz,yt,y3,y2],[yz,yh,y3,y2],[y0,y3,y1j,y2],[yx,y3,yb,y2],[ym,yx,y3,y2],[y0,y3,y04,y2],[ya,y3,yb,y2],[ym,ya,y3,y2],[y1,y3,yN,y2],[y1,y3,yY,y2],[y1,y3,yX,y2],[y1,y3,y0V,y2],[y1k,yq,y0,y3,y2],[y0Z,yq,y0,y3,y2],[y1l,yq,y1,y3,y2],[y0U,yq,y1,y3,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4:LN true s12_T 4 s12_d_4:=lSF (nl:=12) (nx:=s12_x_3) (dH s12_P 212 48 [0x30b83e040681b98894339b711aabe1b9be1161a8877b3c0c0b3c178776e036b300c79b74b7e0b3c1cd9c299c70d3ac8ad311661e08baac8aaba7ac3c4b4c9c4c,0x4c3ac3b1aaca7d57d57ceb3b3887b37677baa7c5b4b4c57b1b1c5b1cbcf7ce77caa00d4b4c9d4b403004499b1d6d6b1cb949933bc0b80bcb4b4330b404d29d29,0xc2b1b1449b193817ccd7a6b3ad0d114b49ccd003b10d7d19]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_x_4:=t16 s12_d_4
theorem s12_n_4:20=s12_d_4.length:=rfl
def s12_d_5:List (List Nat):=[[y0,y3,yf,y2],[yz,y0,y3,y2],[yx,y0,y3,y2],[ya,y0,y3,y2],[y1,y3,yb,y2],[ym,y1,y3,y2],[y1,yt,y3,y2],[yh,y1,y3,y2],[yq,y1,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s12_l_5:LN true s12_T 5 s12_d_5:=lSF (nl:=20) (nx:=s12_x_4) (dH s12_P 264 115 [0x34232034343b8434b922b00102b5c1818b56cd6c72b026b0b36b0c20cd2c720c7c8b3b3cdc90b3026c46c36b0ce6b0ab0b0b5ac4cbc3ccac3511c45a1158b58c,0x58b5d78b57b0e07d8d0c5d17c5511557115022ba20ba44b2bacbb4bad9d022b20b402b2da4b44b23cf3ca2b223bbb13bbdb0cf2ca20caccb1b1cfd10b1023863,0x8b86c806586853bbdc3bb05b2501054b24b74b2dd4b295b259deb9b7c99b7511559115df6b08f008b56f013bb4f024b2311002255225501012]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_x_5:=t16 s12_d_5
theorem s12_n_5:9=s12_d_5.length:=rfl
def s12_d_6:List (List Nat):=[[y1,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s12_l_6:LN true s12_T 6 s12_d_6:=lSF (nl:=9) (nx:=s12_x_5) (dH s12_P 32 55 [0xb0b5b0b52b5b8b0b92b0c1b5b0b5c22b2c8bbc92bbce55b2cb252cc]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L:Lw true s12_R s12_T 7:=lSr s12_B s12_l_6 (by decide +kernel)

def s13_T:=0xae00ae00ae00ae0
def s13_R:List Nat:=[0,1,2,3]
def s13_E:List (Nat×Nat×Nat):=[(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s13_B:bOK s13_T s13_R s13_E=true:=by decide +kernel
def s13_Z:List SD:=[(52428,4,[0,2,3],false),(13107,4,[0,2,3],false),(43605,4,[1,0,2],false)]
set_option maxHeartbeats 0 in
theorem s13_Z_ok:∀ s∈s13_Z,SP true s13_R s13_T s:=zC (mS (w:=2) s13_B s10_B s10_L (by decide +kernel)) (zC (mS (w:=0) s13_B s11_B s11_L (by decide +kernel)) (zC (mEq (src:=0) (dst:=3) s13_B s10_B s10_L (by decide +kernel)) (zN)))
def s13_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(1,[(0,0,1)]),(0,[(1,0,1)]),(2,[]),(0,[(2,0,1)]),(1,[(2,0,1)]),(0,[(0,0,2)]),(1,[(0,0,2)])]
def s13_t:Tb:=(s13_C.map (mC true s13_Z),[],[[]],[5,6,7,9,11],[0,1,2,3,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp:TP true s13_R s13_T s13_t:=mTP (cG s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM:List Nat:=[32,64,128,512,2048]
def s13_QM:List Nat:=[1,2,4,8,16,256,1024,4096,8192,16384,32768]
def s13_C16:=t16 s13_t.cuts
def s13_K16:=t16 (s13_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s13_cfg:DC true s13_R s13_T s13_E s13_t 9 9 2047 5 11 2048 17600780175361 0x7fffffffffffff s13_PM s13_QM s13_C16 s13_K16:=mDC s13_B s13_tp (by decide +kernel)
def s13_P:List (List Nat):=[[0,1,4,12,9,10,11,2,3,5,6,7,8,13,14,15],[16,17,18]]
def s13_d_3:List (List Nat):=[[yZ,y1,y0,y3],[y1m,y0,y3,y2],[yI,y0,y3,y2],[y7,yq,y1,y0]]
set_option maxHeartbeats 0 in
theorem s13_l_3:LN true s13_T 3 s13_d_3:=lSF (nl:=0) (nx:=[]) (dH s13_P 0 0 []) s13_cfg (LN0 true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3:=t16 s13_d_3
theorem s13_n_3:4=s13_d_3.length:=rfl
def s13_d_4:List (List Nat):=[[yw,y1,y0,y3,y2],[y1,y0,y3,yf,y2],[yz,y1,y0,y3,y2],[yj,y1,y0,y3,y2],[yx,y1,y0,y3,y2],[y1,y0,y3,y2,yk],[y1,y0,yi,y3,y2],[y1,y0,y3,y2,yd],[y7,y1,y0,y3,y2],[yq,y1,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s13_l_4:LN true s13_T 4 s13_d_4:=lSF (nl:=4) (nx:=s13_x_3) (dH s13_P 34 36 [0x1781024019a1001b0b10125012610103013]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_x_4:=t16 s13_d_4
theorem s13_n_4:10=s13_d_4.length:=rfl
def s13_d_5:List (List Nat):=[[y1,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s13_l_5:LN true s13_T 5 s13_d_5:=lSF (nl:=10) (nx:=s13_x_4) (dH s13_P 21 29 [0xe214563b2b322010e510b4b5b6b7]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L:Lw true s13_R s13_T 6:=lSr s13_B s13_l_5 (by decide +kernel)

def s14_T:=0x358035803580358
def s14_R:List Nat:=[0,1,2,3]
def s14_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B:bOK s14_T s14_R s14_E=true:=by decide +kernel
def s14_Z:List SD:=[(52428,4,[0,2,3],false),(43690,4,[1,3,2],false),(3855,4,[0,3,1],false),(255,4,[1,2,0],false),(21845,4,[2,1,3],false),(13107,4,[3,0,2],false)]
set_option maxHeartbeats 0 in
theorem s14_Z_ok:∀ s∈s14_Z,SP true s14_R s14_T s:=zC (mS (w:=2) s14_B s9_B s9_L (by decide +kernel)) (zC (mS (w:=1) s14_B s9_B s9_L (by decide +kernel)) (zC (mS (w:=0) s14_B s10_B s10_L (by decide +kernel)) (zC (mS (w:=0) s14_B s10_B s10_L (by decide +kernel)) (zC (mS (w:=0) s14_B s8_B s8_L (by decide +kernel)) (zC (mS (w:=0) s14_B s8_B s8_L (by decide +kernel)) (zN))))))
def s14_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,0,2),(1,1,2)]),(1,[(1,0,2),(1,2,1)]),(2,[(1,0,1),(0,2,3)]),(3,[(1,0,1),(0,3,2)]),(1,[(2,0,2)]),(0,[(1,0,2)]),(2,[(1,0,1)]),(3,[(1,0,1)]),(1,[(1,0,2)]),(2,[(2,0,1)]),(1,[(1,2,1)]),(0,[(2,0,2)]),(4,[(2,1,0)]),(5,[(2,1,0)]),(0,[(1,1,2)]),(5,[(1,1,0)]),(1,[]),(3,[]),(4,[]),(2,[]),(0,[]),(4,[(1,1,0)]),(5,[])]
def s14_t:Tb:=(s14_C.map (mC true s14_Z),[],[[]],[3,4,6,8,9],[0,1,2,5,7,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp:TP true s14_R s14_T s14_t:=mTP (cG s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM:List Nat:=[8,16,64,256,512]
def s14_QM:List Nat:=[1,2,4,32,128,1024,2048,4096,8192,16384,32768]
def s14_C16:=t16 s14_t.cuts
def s14_K16:=t16 (s14_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s14_cfg:DC true s14_R s14_T s14_E s14_t 23 23 2047 5 11 2048 17600780175361 0x7fffffffffffff s14_PM s14_QM s14_C16 s14_K16:=mDC s14_B s14_tp (by decide +kernel)
def s14_P:List (List Nat):=[[6,7,4,5,16,19,17,12,13,23,9,11,20,8,10,18],[0,14,24,22,1,2,15,25,26,27,28,3,21]]
def s14_d_2:List (List Nat):=[[y0q,yd]]
set_option maxHeartbeats 0 in
theorem s14_l_2:LN true s14_T 2 s14_d_2:=lSF (nl:=0) (nx:=[]) (dH s14_P 0 0 []) s14_cfg (LN0 true s14_T 1) rfl rfl (by decide +kernel)
def s14_x_2:=t16 s14_d_2
theorem s14_n_2:1=s14_d_2.length:=rfl
def s14_d_3:List (List Nat):=[[yb,yk,yd],[y3,y0q,y2]]
set_option maxHeartbeats 0 in
theorem s14_l_3:LN true s14_T 3 s14_d_3:=lSF (nl:=1) (nx:=s14_x_2) (dH s14_P 10 18 [0xb5b99b5b5bac09baba]) s14_cfg s14_l_2 s14_n_2 rfl (by decide +kernel)
def s14_x_3:=t16 s14_d_3
theorem s14_n_3:2=s14_d_3.length:=rfl
def s14_d_4:List (List Nat):=[[y3,yb,y2,yk],[ym,y3,y2,yk],[y0,y3,yk,yd],[yP,y3,yb,y2],[yP,ym,y3,y2],[y1,yb,y2,yd]]
set_option maxHeartbeats 0 in
theorem s14_l_4:LN true s14_T 4 s14_d_4:=lSF (nl:=2) (nx:=s14_x_3) (dH s14_P 64 83 [0x23019003b2b7331b2332200a2b5090b5b3b30b3010b3b0b0b23ab0117a22b0188b6b6b9191b91b61800]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_x_4:=t16 s14_d_4
theorem s14_n_4:6=s14_d_4.length:=rfl
def s14_d_5:List (List Nat):=[[y0,y3,y2,yk],[yP,y0,y3,y2],[y1,y3,yb,y2],[ym,y1,y3,y2],[y1,y0,y3,y2,yd]]
set_option maxHeartbeats 0 in
theorem s14_l_5:LN true s14_T 5 s14_d_5:=lSF (nl:=6) (nx:=s14_x_4) (dH s14_P 132 40 [0x39bbb7313bb3bb4223406bc01602244647b0b08ab47a4e0ab0bd8bea1b08116a10b250b1b133b2b11b29c1bd155b105bf05113b1372275b158b88b8027272b7,0x7be20505b36bc6b37272b65bf5b683830101e000]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_x_5:=t16 s14_d_5
theorem s14_n_5:5=s14_d_5.length:=rfl
def s14_d_6:List (List Nat):=[[y1,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s14_l_6:LN true s14_T 6 s14_d_6:=lSF (nl:=5) (nx:=s14_x_5) (dH s14_P 28 41 [0xb44b44b44b44649b4b745b1bcb8bd56b1b866be56]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L:Lw true s14_R s14_T 7:=lSr s14_B s14_l_6 (by decide +kernel)

def s15_T:=0x6a6a6a6a6a6a6a6a
def s15_R:List Nat:=[0,1,2]
def s15_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s15_B:bOK s15_T s15_R s15_E=true:=by decide +kernel
def s15_Z:List SD:=[]
theorem s15_Z_ok:∀ s∈s15_Z,SP true s15_R s15_T s:=zN
def s15_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s15_t:Tb:=(s15_C.map (mC true s15_Z),[],[[]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s15_tp:TP true s15_R s15_T s15_t:=mTP (cG s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM:List Nat:=[2,8,32,64]
def s15_QM:List Nat:=[1,4,16,128]
def s15_C16:=t16 s15_t.cuts
def s15_K16:=t16 (s15_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s15_cfg:DC true s15_R s15_T s15_E s15_t 0 0 15 4 4 16 4369 65535 s15_PM s15_QM s15_C16 s15_K16:=mDC s15_B s15_tp (by decide +kernel)
def s15_P:List (List Nat):=[[0,1,2,3,4]]
def s15_d_1:List (List Nat):=[[y1,yo]]
set_option maxHeartbeats 0 in
theorem s15_l_1:LN true s15_T 1 s15_d_1:=lSF (nl:=0) (nx:=[]) (dH s15_P 0 0 []) s15_cfg (LN0 true s15_T 0) rfl rfl (by decide +kernel)
def s15_x_1:=t16 s15_d_1
theorem s15_n_1:1=s15_d_1.length:=rfl
def s15_d_2:List (List Nat):=[[y1,yo,y0],[y1,yo,y3],[y1,yo],[ym,y1,y0],[y9,y1,y3]]
set_option maxHeartbeats 0 in
theorem s15_l_2:LN true s15_T 2 s15_d_2:=lSF (nl:=1) (nx:=s15_x_1) (dH s15_P 2 2 [0]) s15_cfg s15_l_1 s15_n_1 rfl (by decide +kernel)
def s15_x_2:=t16 s15_d_2
theorem s15_n_2:5=s15_d_2.length:=rfl
def s15_d_3:List (List Nat):=[[y1,y0,y3]]
set_option maxHeartbeats 0 in
theorem s15_l_3:LN true s15_T 3 s15_d_3:=lSF (nl:=5) (nx:=s15_x_2) (dH s15_P 5 5 [4660]) s15_cfg s15_l_2 s15_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L:Lw true s15_R s15_T 4:=lSr s15_B s15_l_3 (by decide +kernel)

def s16_T:=0x7a807a807a807a8
def s16_R:List Nat:=[0,1,2,3]
def s16_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B:bOK s16_T s16_R s16_E=true:=by decide +kernel
def s16_Z:List SD:=[(13107,4,[0,3,2],false),(52428,4,[0,2,3],false),(43690,4,[1,2,3],false),(3855,4,[3,0,1],false)]
set_option maxHeartbeats 0 in
theorem s16_Z_ok:∀ s∈s16_Z,SP true s16_R s16_T s:=zC (mS (w:=0) s16_B s10_B s10_L (by decide +kernel)) (zC (mS (w:=2) s16_B s8_B s8_L (by decide +kernel)) (zC (mS (w:=1) s16_B s4_B s4_L (by decide +kernel)) (zC (mS (w:=0) s16_B s15_B s15_L (by decide +kernel)) (zN))))
def s16_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s16_t:Tb:=(s16_C.map (mC true s16_Z),[],[[]],[3,5,7,8,9,10],[0,1,2,4,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp:TP true s16_R s16_T s16_t:=mTP (cG s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM:List Nat:=[8,32,128,256,512,1024]
def s16_QM:List Nat:=[1,2,4,16,64,2048,4096,8192,16384,32768]
def s16_C16:=t16 s16_t.cuts
def s16_K16:=t16 (s16_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s16_cfg:DC true s16_R s16_T s16_E s16_t 4 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s16_PM s16_QM s16_C16 s16_K16:=mDC s16_B s16_tp (by decide +kernel)
def s16_P:List (List Nat):=[[0,2,3,1]]
def s16_d_5:List (List Nat):=[[y1,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s16_l_5:LN true s16_T 5 s16_d_5:=lSF (nl:=0) (nx:=[]) (dH s16_P 13 17 [0xe1301e50030e42e1]) s16_cfg (LN0 true s16_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L:Lw true s16_R s16_T 6:=lSr s16_B s16_l_5 (by decide +kernel)

def s17_T:=0xe8e8e8e8e8e8e8e8
def s17_R:List Nat:=[0,1,2]
def s17_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s17_B:bOK s17_T s17_R s17_E=true:=by decide +kernel
def s17_Z:List SD:=[]
theorem s17_Z_ok:∀ s∈s17_Z,SP true s17_R s17_T s:=zN
def s17_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s17_t:Tb:=(s17_C.map (mC true s17_Z),[],[[]],[3,5,6,7],[0,1,2,4])
set_option maxHeartbeats 0 in
theorem s17_tp:TP true s17_R s17_T s17_t:=mTP (cG s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM:List Nat:=[8,32,64,128]
def s17_QM:List Nat:=[1,2,4,16]
def s17_C16:=t16 s17_t.cuts
def s17_K16:=t16 (s17_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s17_cfg:DC true s17_R s17_T s17_E s17_t 0 0 15 4 4 16 4369 65535 s17_PM s17_QM s17_C16 s17_K16:=mDC s17_B s17_tp (by decide +kernel)
def s17_P:List (List Nat):=[]
def s17_d_3:List (List Nat):=[[y1,y0,y3]]
set_option maxHeartbeats 0 in
theorem s17_l_3:LN true s17_T 3 s17_d_3:=lSF (nl:=0) (nx:=[]) (dH s17_P 0 0 []) s17_cfg (LN0 true s17_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L:Lw true s17_R s17_T 4:=lSr s17_B s17_l_3 (by decide +kernel)

def s18_T:=0xbeecbeecbeecbeec
def s18_R:List Nat:=[0,1,2,3]
def s18_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s18_B:bOK s18_T s18_R s18_E=true:=by decide +kernel
def s18_Z:List SD:=[(13107,4,[0,2,3],false),(61680,4,[0,1,3],false),(65280,4,[0,1,2],false),(21845,4,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s18_Z_ok:∀ s∈s18_Z,SP true s18_R s18_T s:=zC (mS (w:=0) s18_B s17_B s17_L (by decide +kernel)) (zC (mS (w:=4) s18_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=8) s18_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=0) s18_B s15_B s15_L (by decide +kernel)) (zN))))
def s18_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(1,0,1)]),(2,[(1,0,1)]),(2,[(3,0,2)]),(1,[(3,0,2)]),(3,[]),(1,[(1,0,2)]),(1,[]),(2,[]),(3,[(0,1,2)])]
def s18_t:Tb:=(s18_C.map (mC true s18_Z),[],[[]],[2,3,5,6,7,9,10,11,12,13,15],[0,1,4,8,14])
set_option maxHeartbeats 0 in
theorem s18_tp:TP true s18_R s18_T s18_t:=mTP (cG s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM:List Nat:=[4,8,32,64,128,512,1024,2048,4096,8192,32768]
def s18_QM:List Nat:=[1,2,16,256,16384]
def s18_C16:=t16 s18_t.cuts
def s18_K16:=t16 (s18_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s18_cfg:DC true s18_R s18_T s18_E s18_t 10 10 31 11 5 32 0x4210842108421 0x7fffffffffffff s18_PM s18_QM s18_C16 s18_K16:=mDC s18_B s18_tp (by decide +kernel)
def s18_P:List (List Nat):=[[0,5,1,2,7,8,3,10,13,15,4,11,17,25,12,14],[19,20,23,27,30,9,6,16,18,21,22,24,26,28,29,31],[32]]
def s18_d_3:List (List Nat):=[[y1O,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s18_l_3:LN true s18_T 3 s18_d_3:=lSF (nl:=0) (nx:=[]) (dH s18_P 0 0 []) s18_cfg (LN0 true s18_T 2) rfl rfl (by decide +kernel)
def s18_x_3:=t16 s18_d_3
theorem s18_n_3:1=s18_d_3.length:=rfl
def s18_d_4:List (List Nat):=[[yj,y0,yc,y3,y2],[ya,y0,yc,y3,y2],[y1,y0,y0B,y3,y2],[y1n,y1,y0,y3,y2],[y1,y0,y0i,y3,y2],[y0C,y1,y0,y3,y2],[y1,y0,y09,y3,y2],[y0D,y1,y0,y3,y2],[y1,y0E,y0,y3,y2],[yj,ya,y0,y3,y2],[y9,yj,y1,y0,y2],[y1,y0,yM,y3,y2],[y0F,y1,y0,y3,y2],[yh,ya,y1,y0,y3],[y1,yH,y0,y3,y2],[y10,y1,y0,y3,y2],[y1,y0,y00,y3,y2],[y9,y1,y0,yi,y2],[y1,yG,y0,y3,y2],[y1,y0k,y0,y3,y2],[yh,y1,y0,yi,y3],[y1,y0,y3,y0r,y2],[y1,y0,y3,y05,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_4:LN true s18_T 4 s18_d_4:=lSF (nl:=1) (nx:=s18_x_3) (dH s18_P 24 25 [0x2032366260a0710300203bb2]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_x_4:=t16 s18_d_4
theorem s18_n_4:23=s18_d_4.length:=rfl
def s18_d_5:List (List Nat):=[[y1,y0,yc,y3,y2],[yj,y1,y0,y3,y2],[ya,y1,y0,y3,y2],[y9,y1,y0,y3,y2],[yh,y1,y0,y3,y2],[y1,y0,yi,y3,y2]]
set_option maxHeartbeats 0 in
theorem s18_l_5:LN true s18_T 5 s18_d_5:=lSF (nl:=23) (nx:=s18_x_4) (dH s18_P 134 41 [0x10e0171b0012030b3228b4339220bc8011b133bd7112121b54b666330be90b122bf11b011b513135b7aa1c08120e0b233c14b60200b841c29130b222c3005b,0x70300b951c41b1ba4ba50c50b24b85b9332e03432]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_x_5:=t16 s18_d_5
theorem s18_n_5:6=s18_d_5.length:=rfl
def s18_d_6:List (List Nat):=[[y1,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s18_l_6:LN true s18_T 6 s18_d_6:=lSF (nl:=6) (nx:=s18_x_5) (dH s18_P 24 27 [0x710141b0151b30408050b49454]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L:Lw true s18_R s18_T 7:=lSr s18_B s18_l_6 (by decide +kernel)

def s19_T:=0xacacacacacacacac
def s19_R:List Nat:=[0,1,2]
def s19_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s19_B:bOK s19_T s19_R s19_E=true:=by decide +kernel
def s19_Z:List SD:=[]
theorem s19_Z_ok:∀ s∈s19_Z,SP true s19_R s19_T s:=zN
def s19_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s19_t:Tb:=(s19_C.map (mC true s19_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s19_tp:TP true s19_R s19_T s19_t:=mTP (cG s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM:List Nat:=[4,8,32,128]
def s19_QM:List Nat:=[1,2,16,64]
def s19_C16:=t16 s19_t.cuts
def s19_K16:=t16 (s19_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s19_cfg:DC true s19_R s19_T s19_E s19_t 0 0 15 4 4 16 4369 65535 s19_PM s19_QM s19_C16 s19_K16:=mDC s19_B s19_tp (by decide +kernel)
def s19_P:List (List Nat):=[]
def s19_d_2:List (List Nat):=[[y1,y0,y3]]
set_option maxHeartbeats 0 in
theorem s19_l_2:LN true s19_T 2 s19_d_2:=lSF (nl:=0) (nx:=[]) (dH s19_P 0 0 []) s19_cfg (LN0 true s19_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L:Lw true s19_R s19_T 3:=lSr s19_B s19_l_2 (by decide +kernel)

def s20_T:=0xaef8aef8aef8aef8
def s20_R:List Nat:=[0,1,2,3]
def s20_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s20_B:bOK s20_T s20_R s20_E=true:=by decide +kernel
def s20_Z:List SD:=[(13107,3,[0,2,3],false),(52428,4,[0,2,3],false),(3855,4,[0,1,3],false),(21845,4,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s20_Z_ok:∀ s∈s20_Z,SP true s20_R s20_T s:=zC (mS (w:=0) s20_B s19_B s19_L (by decide +kernel)) (zC (mS (w:=2) s20_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=0) s20_B s17_B s17_L (by decide +kernel)) (zC (mS (w:=0) s20_B s10_B s10_L (by decide +kernel)) (zN))))
def s20_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(1,[(3,0,2)]),(1,[(1,0,1)]),(3,[(1,0,1)]),(3,[(0,0,2)]),(1,[(2,1,0)]),(3,[(2,0,1)]),(3,[]),(1,[(1,0,2)])]
def s20_t:Tb:=(s20_C.map (mC true s20_Z),[],[[]],[3,4,5,6,7,9,10,11,13,15],[0,1,2,8,12,14])
set_option maxHeartbeats 0 in
theorem s20_tp:TP true s20_R s20_T s20_t:=mTP (cG s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM:List Nat:=[8,16,32,64,128,512,1024,2048,8192,32768]
def s20_QM:List Nat:=[1,2,4,256,4096,16384]
def s20_C16:=t16 s20_t.cuts
def s20_K16:=t16 (s20_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s20_cfg:DC true s20_R s20_T s20_E s20_t 11 11 63 10 6 64 0x41041041041041 0xfffffffffffffff s20_PM s20_QM s20_C16 s20_K16:=mDC s20_B s20_tp (by decide +kernel)
def s20_P:List (List Nat):=[[0,2,1,5,9,12,14,17,19,22,11,13,20,21,4,15],[16,8,24,49,3,18,23,25,7,10,28,29,32,33,34,35],[39,43,6,26,27,30,31,36,37,38,40,41,42,44,45,46],[47,48,50]]
def s20_d_2:List (List Nat):=[[y1,y1P,yd],[ym,y1o,yd]]
set_option maxHeartbeats 0 in
theorem s20_l_2:LN true s20_T 2 s20_d_2:=lSF (nl:=0) (nx:=[]) (dH s20_P 0 0 []) s20_cfg (LN0 true s20_T 1) rfl rfl (by decide +kernel)
def s20_x_2:=t16 s20_d_2
theorem s20_n_2:2=s20_d_2.length:=rfl
def s20_d_3:List (List Nat):=[[y1,y0,y2I,y2],[ya,yf,yb,y2],[ya,y0,yf,yd],[ya,y0a,y3,y2],[y1,y3,y0q,y2],[y1,y3,y1P,y2],[ym,y1,yk,yd],[y1,y3,y2J,y2],[ym,y1,y04,y2],[ym,ya,y1,yd],[y1o,y0,y3,y2],[y1,y0,yY,yd],[ym,y1o,y3,y2],[ym,y1,y11,yd],[ym,y1,yY,yd]]
set_option maxHeartbeats 0 in
theorem s20_l_3:LN true s20_T 3 s20_d_3:=lSF (nl:=2) (nx:=s20_x_2) (dH s20_P 4 4 [43605]) s20_cfg s20_l_2 s20_n_2 rfl (by decide +kernel)
def s20_x_3:=t16 s20_d_3
theorem s20_n_3:15=s20_d_3.length:=rfl
def s20_d_4:List (List Nat):=[[y1,y0,y3,y1p,y2],[y1,y0,y3,y2,y0G],[y1,y0s,y0,y3,y2],[y6,ya,y0,y3,y2],[ya,y0,y3,yf,y2],[y1,yf,yb,y2],[y1,y0,yf,y2,yd],[y1,y0,y3,yW,y2],[y1,y0,y3,y2,y0t],[yZ,y1,y0,y3,y2],[y0Z,y1,y0,y3,y2],[ya,y0,y3,y2,yk],[y1,y3,yb,y2,yk],[ym,y1,y3,y2,yk],[y1,y0a,y3,y2,yk],[y1,y0a,y3,y2],[y08,y1,y3,y2,yk],[y1,y0,y3,yk,yd],[yq,y1,y0,y3,yk],[y0j,y1,y0,y3,y2],[y1,y0,y3,y04,y2],[ya,y1,y3,yb,y2],[ym,ya,y1,y3,y2],[ya,y1,y0,y3,yd],[yq,ya,y1,y0,y3],[y1,y0H,y0,y3,y2],[y1,y0,y3,y2,y11],[y1,y0,y3,yY,y2],[ym,y1,y0,y2,yd],[ym,y1,y0H,y3,y2],[ym,y1,y3,y2,y11],[ym,y1,y3,yY,y2],[ym,y1,y2,yd],[y1,y0,y12,y3,y2],[y1,y0,y3,yX,y2],[y1,y1q,y0,y3,y2],[y1,y0,y3,y2K,y2],[yI,y1,y0,y3,y2],[yq,y1,y0,y2,yd],[y1,y0W,y0,y3,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_4:LN true s20_T 4 s20_d_4:=lSF (nl:=15) (nx:=s20_x_3) (dH s20_P 94 119 [0x220a12b915b011b3b335b30b0320302106b420b5762c76ba0e1371028581b1b0b11100bd3b20e0299220bd0b6bbb72121bcb7bc227b11100202002]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
def s20_x_4:=t16 s20_d_4
theorem s20_n_4:40=s20_d_4.length:=rfl
def s20_d_5:List (List Nat):=[[y6,y1,y0,y3,y2],[y1,y0,y3,yf,y2],[y1,y0,y3,y2,yk],[ya,y1,y0,y3,y2],[y1,y3,yb,y2],[ym,y1,y0,y3,y2],[ym,y1,y3,y2],[y1,yt,y0,y3,y2],[yy,y1,y0,y3,y2],[y1,y0,y3,y2,yd],[yq,y1,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s20_l_5:LN true s20_T 5 s20_d_5:=lSF (nl:=40) (nx:=s20_x_4) (dH s20_P 239 60 [0x20e0a01050b000204620201131e04b4b31b51102021371ba8b1b2343949bbb7bebe0bcc8202c92bfc0181ca339402201cbb213346b443934c1c2b9b9c3c411b,0x51e02e13bb3c12121e12e10cc030e020cd0ce0220e022020202c510cf0b62e00d00d11e1b6b7b6c211c61e00d230020e0d3010220020e0d4030e0d501022020e,0x1271bfc3383d611c51c602021e0b81b8113d7b230220b81e0c0c41e0b811]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_x_5:=t16 s20_d_5
theorem s20_n_5:11=s20_d_5.length:=rfl
def s20_d_6:List (List Nat):=[[y1,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s20_l_6:LN true s20_T 6 s20_d_6:=lSF (nl:=11) (nx:=s20_x_5) (dH s20_P 26 32 [0x422a15414b04612b4b572ba2821b11b2]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L:Lw true s20_R s20_T 7:=lSr s20_B s20_l_6 (by decide +kernel)

def s21_T:=0x88bff8e888bff8e8
def s21_R:List Nat:=[0,1,2,3,4]
def s21_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s21_B:bOK s21_T s21_R s21_E=true:=by decide +kernel
def s21_Z:List SD:=[(1431655765,6,[2,1,3,4],false),(286331153,4,[2,4,3],false),(1145324612,4,[2,3,4],false),(808464432,4,[0,3,4],false),(16711935,7,[0,4,1,2],false),(255,4,[0,1,2],false),(4042322160,7,[0,1,3,4],false),(3425946675,7,[0,2,4,1],false)]
set_option maxHeartbeats 0 in
theorem s21_Z_ok:∀ s∈s21_Z,SP true s21_R s21_T s:=zC (mS (w:=0) s21_B s16_B s16_L (by decide +kernel)) (zC (mS (w:=0) s21_B s10_B s10_L (by decide +kernel)) (zC (mS (w:=2) s21_B s8_B s8_L (by decide +kernel)) (zC (mS (w:=4) s21_B s1_B s1_L (by decide +kernel)) (zC (mS (w:=0) s21_B s18_B s18_L (by decide +kernel)) (zC (mS (w:=0) s21_B s17_B s17_L (by decide +kernel)) (zC (mS (w:=4) s21_B s7_B s7_L (by decide +kernel)) (zC (mEq (src:=1) (dst:=3) s21_B s20_B s20_L (by decide +kernel)) (zN))))))))
def s21_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[(1,0,2)]),(4,[(3,0,2),(1,0,1)]),(4,[(3,2,1),(1,4,0)]),(5,[]),(4,[(1,0,2)]),(6,[(1,0,1)]),(6,[(3,0,1)]),(4,[(3,0,2)]),(4,[(1,0,1)]),(6,[(1,0,3)]),(6,[(3,0,3)]),(6,[(0,1,3)]),(4,[(1,2,1)]),(6,[(1,1,3)]),(6,[(2,1,3)]),(4,[(2,2,1)]),(7,[]),(6,[(3,1,3)]),(6,[]),(4,[])]
def s21_t:Tb:=(s21_C.map (mC true s21_Z),[],[[]],[3,5,6,7,11,12,13,14,15,16,17,18,19,20,21,23,27,31],[0,1,2,4,8,9,10,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s21_tp:TP true s21_R s21_T s21_t:=mTP (cG s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM:List Nat:=[8,32,64,128,2048,4096,8192,16384,32768,65536,131072,262144,524288,1048576,2097152,8388608,134217728,2147483648]
def s21_QM:List Nat:=[1,2,4,16,256,512,1024,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s21_C16:=t16 s21_t.cuts
def s21_K16:=t16 (s21_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s21_cfg:DC true s21_R s21_T s21_E s21_t 23 23 16383 18 14 16384 (oL [72061992352890881,4503874522055680,281492157628480,0x400100040010004]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) s21_PM s21_QM s21_C16 s21_K16:=mDC s21_B s21_tp (by decide +kernel)
def s21_P:List (List Nat):=[[1,2,0,6,4,3,8,7,5,12,11,21,9,22,10,23],[15,16,17,19,24,25,13,14,18,20,26,27,28,29,30]]
def s21_d_6:List (List Nat):=[[y6,y0,y3,y2,y4,yl],[yQ,y0,y3,y2,y4],[y1,y0b,y0,y2,y4]]
set_option maxHeartbeats 0 in
theorem s21_l_6:LN true s21_T 6 s21_d_6:=lSF (nl:=0) (nx:=[]) (dH s21_P 55 67 [0x220e010e0110e2155442201101e70e010101010101858535358e11ef203e51e53e1]) s21_cfg (LN0 true s21_T 5) rfl rfl (by decide +kernel)
def s21_x_6:=t16 s21_d_6
theorem s21_n_6:3=s21_d_6.length:=rfl
def s21_d_7:List (List Nat):=[[y1,y0,yc,y3,y2,y4],[y6,y1,y0,y3,y2,y4],[y1,y0,y3,y2,y4,yl],[yJ,y1,y0,y3,y2,y4],[y1,y0c,y0,y3,y2,y4],[y1,y0,y3,y2,y4,yK],[y0d,y1,y0,y3,y2,y4],[yv,y1,y0,y3,y2,y4]]
set_option maxHeartbeats 0 in
theorem s21_l_7:LN true s21_T 7 s21_d_7:=lSF (nl:=3) (nx:=s21_x_6) (dH s21_P 375 85 [0x2e302202ec0ec10e010e010e010e010e017e16e17e1202e10e010e010e010e010e010e012e002e5b122b32e2b42e00e945b15b15b154b34b32e2b42eb3223010,0x10101011011001100114aa439939e069e06434344aa44aa2e132001e1003e063e0bb343e242ef0032e0010101010110113e9020e020ef6060e0bc0e030e04001,0xe730e1353535353e10e210101010110110211021101010101003001e23b5b533b6b631b61e263e1141e2b50e120e220e360e0b70e1bdb80e1470010efc0335b,0x7535b753e1021e0b91101221e4661e1beba1e031e040e5101010101101101010101001100383383e18383]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
def s21_x_7:=t16 s21_d_7
theorem s21_n_7:8=s21_d_7.length:=rfl
def s21_d_8:List (List Nat):=[[y1,y0,y3,y2,y4]]
set_option maxHeartbeats 0 in
theorem s21_l_8:LN true s21_T 8 s21_d_8:=lSF (nl:=8) (nx:=s21_x_7) (dH s21_P 40 59 [0x2b42b9262b02b2272ba2bfb066b07b2b87c0c1c2c376b07b06b067b27b2]) s21_cfg s21_l_7 s21_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L:Lw true s21_R s21_T 9:=lSr s21_B s21_l_8 (by decide +kernel)

def s22_T:=0xabceabceabceabce
def s22_R:List Nat:=[0,1,2,3]
def s22_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s22_B:bOK s22_T s22_R s22_E=true:=by decide +kernel
def s22_Z:List SD:=[(13107,4,[0,3,2],false),(3855,4,[0,1,3],false),(21845,4,[1,2,3],false),(61680,3,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem s22_Z_ok:∀ s∈s22_Z,SP true s22_R s22_T s:=zC (mS (w:=0) s22_B s6_B s6_L (by decide +kernel)) (zC (mS (w:=0) s22_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=0) s22_B s8_B s8_L (by decide +kernel)) (zC (mS (w:=4) s22_B s19_B s19_L (by decide +kernel)) (zN))))
def s22_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(1,0,1)]),(2,[(3,0,1)]),(3,[]),(1,[(3,0,2)]),(2,[(3,1,2)]),(1,[(3,0,1)]),(1,[]),(2,[(1,0,1)]),(2,[]),(1,[(1,0,2)])]
def s22_t:Tb:=(s22_C.map (mC true s22_Z),[],[[]],[1,2,3,6,7,8,9,11,13,15],[0,4,5,10,12,14])
set_option maxHeartbeats 0 in
theorem s22_tp:TP true s22_R s22_T s22_t:=mTP (cG s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM:List Nat:=[2,4,8,64,128,256,512,2048,8192,32768]
def s22_QM:List Nat:=[1,16,32,1024,4096,16384]
def s22_C16:=t16 s22_t.cuts
def s22_K16:=t16 (s22_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s22_cfg:DC true s22_R s22_T s22_E s22_t 11 11 63 10 6 64 0x41041041041041 0xfffffffffffffff s22_PM s22_QM s22_C16 s22_K16:=mDC s22_B s22_tp (by decide +kernel)
def s22_P:List (List Nat):=[[0,3,1,2,7,9,11,12,15,14,17,20,22,13,18,19],[21,23,24,8,45,4,16,25,5,6,26,10,32,33,34,35],[37,41,27,28,29,30,31,36,38,39,40,42,43,44,46,47],[48,49,50]]
def s22_d_2:List (List Nat):=[[y1,y0q,ye],[y0A,yb,ye]]
set_option maxHeartbeats 0 in
theorem s22_l_2:LN true s22_T 2 s22_d_2:=lSF (nl:=0) (nx:=[]) (dH s22_P 0 0 []) s22_cfg (LN0 true s22_T 1) rfl rfl (by decide +kernel)
def s22_x_2:=t16 s22_d_2
theorem s22_n_2:2=s22_d_2.length:=rfl
def s22_d_3:List (List Nat):=[[y9,ya,yc,y2],[ya,yc,y3,ye],[y1,y3,y2L,y2],[y0j,ya,y0,y2],[y1,yb,yk,ye],[y1,y0,y0q,y2],[y1,y0,y2M,y2],[y1,y0,y2N,y2],[y1,yM,yb,y2],[ya,y1,yb,ye],[y1,y3,yN,ye],[y0A,y0,y3,y2],[y1,yN,yb,ye],[y0o,y1,yb,ye],[y0A,y0,yb,y2]]
set_option maxHeartbeats 0 in
theorem s22_l_3:LN true s22_T 3 s22_d_3:=lSF (nl:=2) (nx:=s22_x_2) (dH s22_P 4 4 [26231]) s22_cfg s22_l_2 s22_n_2 rfl (by decide +kernel)
def s22_x_3:=t16 s22_d_3
theorem s22_n_3:15=s22_d_3.length:=rfl
def s22_d_4:List (List Nat):=[[ya,y0,yc,y3,y2],[y9,y1,yc,y2],[y1,yc,y3,y2,ye],[y1,y0,y0i,y3,y2],[y1,y0,y3,y2,y1Q],[y13,y1,y0,y3,y2],[y0C,y1,y0,y3,y2],[ya,y0,y3,yf,y2],[yC,y1,y0,y3,y2],[y1,y0,y3,yW,y2],[yZ,y1,y0,y3,y2],[ya,y0,y3,y2,yk],[y1,y0,yb,y2,yk],[y9,y1,y0,y2,yk],[y1,y0,y3,yk,ye],[yh,y1,y0,y3,yk],[y08,y1,y0,y3,y2],[y1,y0,y1R,y2,yk],[y0j,y1,y0,y2,yk],[y0j,y1,y0,y2],[y1,y0,yM,y3,y2],[ya,y1,y0,yb,y2],[y9,ya,y1,y0,y2],[ya,y1,y0,y3,ye],[yh,ya,y1,y0,y3],[y0p,y1,y0,y3,y2],[y1,y3,yb,y2,ye],[y1,y0,y3,yN,y2],[y0o,y1,y0,y3,y2],[y0p,y1,y0,yb,y2],[y1,yb,y2,ye],[y1,y0,yN,yb,y2],[y0o,y1,y0,yb,y2],[yO,y1,y0,y3,y2],[yh,y1,y3,y2,ye],[y1,yG,y0,y3,y2],[yI,y1,y0,y3,y2],[yV,y1,y0,y3,y2],[y1,y0W,y0,y3,y2],[y1,y0,y1g,y3,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4:LN true s22_T 4 s22_d_4:=lSF (nl:=15) (nx:=s22_x_3) (dH s22_P 92 117 [0x672e10036733122102ba01b2032098bb12a38021129b31e0bd9b4b40b067b00e01be2b522b50b13011be8b0b6b7420040b6bcb802b7102101e00]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_x_4:=t16 s22_d_4
theorem s22_n_4:40=s22_d_4.length:=rfl
def s22_d_5:List (List Nat):=[[y1,y0,yc,y3,y2],[y1,y0,y3,yf,y2],[y1,y0,y3,y2,yk],[ya,y1,y0,y3,y2],[y1,y0,y3,yb,y2],[y1,y0,yb,y2],[y9,y1,y0,y2],[y1,y0,y3,y2,ye],[yh,y1,y0,y3,y2],[y1,y0,y3,y2,yd],[yq,y1,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s22_l_5:LN true s22_T 5 s22_d_5:=lSF (nl:=40) (nx:=s22_x_4) (dH s22_P 245 62 [0x30e056030e027b20211298bba3232e05b314010b43314b01b51353b15b1b6b7bcbf080c7c0c02c84121c9ca33b150cba021123365b353b135c1c2c3c4baba4,0x114313cc0e12402c50e04141cd1ce10e1b811cfb8b6b8c100400c60e0d01d11242304024240070e03b73c20e1b20bcc3383d20c5c60e2b90b92121003d3a3b90,0x211200bfc40e0b90014313d414010d52421e0223d6130d7101122bd1142124]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_x_5:=t16 s22_d_5
theorem s22_n_5:11=s22_d_5.length:=rfl
def s22_d_6:List (List Nat):=[[y1,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s22_l_6:LN true s22_T 6 s22_d_6:=lSF (nl:=11) (nx:=s22_x_5) (dH s22_P 26 32 [0x65047545b25908bb04a0b30b44b04b5]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L:Lw true s22_R s22_T 7:=lSr s22_B s22_l_6 (by decide +kernel)

def s23_T:=0x25a025a025a025a
def s23_R:List Nat:=[0,1,2,3]
def s23_E:List (Nat×Nat×Nat):=[(0,0,1),(1,9,11),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s23_B:bOK s23_T s23_R s23_E=true:=by decide +kernel
def s23_Z:List SD:=[(52428,4,[0,2,3],false),(13107,4,[0,3,2],false),(43605,4,[2,1,0],false)]
set_option maxHeartbeats 0 in
theorem s23_Z_ok:∀ s∈s23_Z,SP true s23_R s23_T s:=zC (mS (w:=2) s23_B s9_B s9_L (by decide +kernel)) (zC (mS (w:=0) s23_B s8_B s8_L (by decide +kernel)) (zC (mEq (src:=0) (dst:=3) s23_B s8_B s8_L (by decide +kernel)) (zN)))
def s23_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(0,[(1,0,2)]),(1,[(1,0,1)]),(1,[(0,2,1)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(1,[(2,2,1)])]
def s23_t:Tb:=(s23_C.map (mC true s23_Z),[],[[]],[1,3,4,6,9],[0,2,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s23_tp:TP true s23_R s23_T s23_t:=mTP (cG s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM:List Nat:=[2,8,16,64,512]
def s23_QM:List Nat:=[1,4,32,128,256,1024,2048,4096,8192,16384,32768]
def s23_C16:=t16 s23_t.cuts
def s23_K16:=t16 (s23_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s23_cfg:DC true s23_R s23_T s23_E s23_t 9 9 2047 5 11 2048 17600780175361 0x7fffffffffffff s23_PM s23_QM s23_C16 s23_K16:=mDC s23_B s23_tp (by decide +kernel)
def s23_P:List (List Nat):=[[0,1,2,11,9,10,12,3,4,5,6,7,8,13,14,15],[16,17,18]]
def s23_d_3:List (List Nat):=[[y14,y1,y0,y3],[yZ,y1,y0,y3],[yz,yj,y0,y2],[y1m,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s23_l_3:LN true s23_T 3 s23_d_3:=lSF (nl:=0) (nx:=[]) (dH s23_P 0 0 []) s23_cfg (LN0 true s23_T 2) rfl rfl (by decide +kernel)
def s23_x_3:=t16 s23_d_3
theorem s23_n_3:4=s23_d_3.length:=rfl
def s23_d_4:List (List Nat):=[[yw,y1,y0,y3,y2],[y1,y0,y3,yf,y2],[yz,y1,y0,y3,y2],[yj,y1,y0,y3,y2],[yx,y1,y0,y3,y2],[y1,y0,y3,y2,yk],[y1,y0,yi,y3,y2],[y1,y0,y3,y2,yd],[y7,y1,y0,y3,y2],[yq,y1,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s23_l_4:LN true s23_T 4 s23_d_4:=lSF (nl:=4) (nx:=s23_x_3) (dH s23_P 34 36 [0x124102510301310781026019a1001b0b110]) s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
def s23_x_4:=t16 s23_d_4
theorem s23_n_4:10=s23_d_4.length:=rfl
def s23_d_5:List (List Nat):=[[y1,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s23_l_5:LN true s23_T 5 s23_d_5:=lSF (nl:=10) (nx:=s23_x_4) (dH s23_P 24 33 [0x10e14536b2b3220e110010e1b4b5b6b7]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L:Lw true s23_R s23_T 6:=lSr s23_B s23_l_5 (by decide +kernel)

def s24_T:=0x88fa88fa88fa88fa
def s24_R:List Nat:=[0,1,2,3]
def s24_E:List (Nat×Nat×Nat):=[(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s24_B:bOK s24_T s24_R s24_E=true:=by decide +kernel
def s24_Z:List SD:=[]
theorem s24_Z_ok:∀ s∈s24_Z,SP true s24_R s24_T s:=zN
def s24_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s24_t:Tb:=(s24_C.map (mC true s24_Z),[],[[]],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s24_tp:TP true s24_R s24_T s24_t:=mTP (cG s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM:List Nat:=[2,8,16,32,64,128,2048,32768]
def s24_QM:List Nat:=[1,4,256,512,1024,4096,8192,16384]
def s24_C16:=t16 s24_t.cuts
def s24_K16:=t16 (s24_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s24_cfg:DC true s24_R s24_T s24_E s24_t 0 0 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) s24_PM s24_QM s24_C16 s24_K16:=mDC s24_B s24_tp (by decide +kernel)
def s24_P:List (List Nat):=[]
def s24_d_3:List (List Nat):=[[y1,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s24_l_3:LN true s24_T 3 s24_d_3:=lSF (nl:=0) (nx:=[]) (dH s24_P 0 0 []) s24_cfg (LN0 true s24_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L:Lw true s24_R s24_T 4:=lSr s24_B s24_l_3 (by decide +kernel)

def s25_T:=0x88be88be88be88be
def s25_R:List Nat:=[0,1,2,3]
def s25_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s25_B:bOK s25_T s25_R s25_E=true:=by decide +kernel
def s25_Z:List SD:=[(255,4,[0,1,2],false),(21845,4,[1,2,3],false),(3855,4,[0,1,3],false),(61680,3,[3,1,0],true)]
set_option maxHeartbeats 0 in
theorem s25_Z_ok:∀ s∈s25_Z,SP true s25_R s25_T s:=zC (mS (w:=0) s25_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=0) s25_B s9_B s9_L (by decide +kernel)) (zC (mS (w:=0) s25_B s6_B s6_L (by decide +kernel)) (zC (mS (w:=4) s25_B s5_B s5_L (by decide +kernel)) (zN))))
def s25_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,0,1),(3,0,2)]),(0,[(3,0,1),(1,0,2)]),(1,[(1,0,2),(1,1,2)]),(1,[(2,0,2),(2,1,2)]),(1,[]),(0,[(1,0,1)]),(2,[]),(0,[(3,0,1)]),(3,[]),(0,[(1,0,2)]),(1,[(1,0,2)]),(1,[(2,0,2)]),(1,[(1,1,2)]),(1,[(2,1,2)]),(0,[(3,0,2)]),(0,[])]
def s25_t:Tb:=(s25_C.map (mC true s25_Z),[],[[]],[1,2,3,4,5,7,11,15],[0,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s25_tp:TP true s25_R s25_T s25_t:=mTP (cG s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM:List Nat:=[2,4,8,16,32,128,2048,32768]
def s25_QM:List Nat:=[1,64,256,512,1024,4096,8192,16384]
def s25_C16:=t16 s25_t.cuts
def s25_K16:=t16 (s25_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s25_cfg:DC true s25_R s25_T s25_E s25_t 16 16 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) s25_PM s25_QM s25_C16 s25_K16:=mDC s25_B s25_tp (by decide +kernel)
def s25_P:List (List Nat):=[[6,4,8,5,15,12,9,16,27,13,17,21,22,14,1,2],[19,20,23,26,18,7,24,25,10,28,33,35,51,11,29,30],[31,32,34,39,40,41,52,53,0,3,36,37,38,42,43,44],[45,46,47,48,49,50,54,55,56,57,58,59,60,61,62]]
def s25_d_3:List (List Nat):=[[y13,y7,y1,y0],[yI,y0,yc,y2],[y1,y0,y0G,yd],[y6,yR,yf,y2],[yC,y6,yf,y2],[y6,y0,y2,y0t],[yZ,y6,y0,y2],[y6,y1r,y0,y2],[y1,y0,y3,y1S],[y1,y0,yf,y1S],[yO,y0,yf,y2],[y1,y0,ye,y0t],[yy,yZ,y1,y0],[y1,y0,y15,ye],[yj,y1q,y0,y2],[yI,y1,y0,ye],[y1,y16,ye,yd],[yV,y1,ye,yd],[y1h,y0,y3,y2],[y1h,y0,y2,yd]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_3:LN true s25_T 3 s25_d_3:=lSF (nl:=0) (nx:=[]) (dH s25_P 7 14 [0xcdb3e0b4ceb4b4]) s25_cfg (LN0 true s25_T 2) rfl rfl (by decide +kernel)
def s25_x_3:=t16 s25_d_3
theorem s25_n_3:20=s25_d_3.length:=rfl
def s25_d_4:List (List Nat):=[[y6,y0,yc,y3,y2],[y1,y0,y3,y2,y1Q],[y13,y1,y0,y3,y2],[y1,y0,yc,y2,yd],[y7,y1,y0,yc,y2],[y1,y0,y3,y2,y0G],[y2O,y1,y0,y3,y2],[y6,y0,y3,yf,y2],[y6,y0,yf,y2],[y6,y0,y3,y2,yk],[y6,y1,y0,y2,yd],[y7,y6,y1,y0,y2],[y1,yR,y0,y3,y2],[yC,y1,y0,y3,y2],[yZ,y1,y0,y3,y2],[y1,yR,y0,yf,y2],[yC,y1,y0,yf,y2],[y1,y0,yf,y2,ye],[yy,y1,y0,yf,y2],[y1,y0,y2,y0t],[yZ,y1,y0,yf,y2],[yZ,y1,y0,y2],[y1,y0,y2,y15],[yj,y1,y0,y2,ye],[yy,yj,y1,y0,y2],[y1,y0,y3,yk,ye],[y1,y0a,y0,y3,y2],[y08,y1,y0,y3,y2],[y1,y0,y2,yk,y0t],[y2P,y1,y0,y2,yk],[y0p,y1,y0,y3,y2],[y0o,y1,y0,y3,y2],[y1,y0H,y0,y3,y2],[y1,y0,y3,y2,y11],[yO,y1,y0,y3,y2],[yy,y1,y0,y3,ye],[y1,y0,y3,ye,yd],[y1,y0,ye,yd],[y1,y1q,y0,y3,y2],[yI,y1,y0,y3,y2],[y1,y16,y0,y3,y2],[yV,y1,y0,y3,y2],[yI,y1,y0,y2,yd],[yI,y1,y0,y2],[y1,y16,y0,y2,yd],[yV,y1,y0,y2,yd],[y1,y1r,y0,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_4:LN true s25_T 4 s25_d_4:=lSF (nl:=20) (nx:=s25_x_3) (dH s25_P 162 80 [0x117a3371b9001100b5b6b3b3b0b13bab0b93b0bab71bb3201231210b5bc6201b62bd1b88c2be5b0528662200229b1966be5525c3b200c3c41bd81201320b2906,0x52123221233b8100b4b48c533c6bf00c43132302c7132e100a5b25c5b203c62c0530bf2009b76626]) s25_cfg s25_l_3 s25_n_3 rfl (by decide +kernel)
def s25_x_4:=t16 s25_d_4
theorem s25_n_4:47=s25_d_4.length:=rfl
def s25_d_5:List (List Nat):=[[y1,y0,yc,y3,y2],[y6,y1,y0,y3,y2],[y1,y0,y3,yf,y2],[y1,y0,yf,y2],[yj,y1,y0,y2],[y1,y0,y3,y2,yk],[y1,y0,y3,yb,y2],[ym,y1,y0,y3,y2],[y1,y0,y3,y2,ye],[yy,y1,y0,y3,y2],[y1,y0,y3,y2,yd],[y1,y0,y2,yd],[y7,y1,y0,y2]]
set_option maxHeartbeats 0 in
theorem s25_l_5:LN true s25_T 5 s25_d_5:=lSF (nl:=47) (nx:=s25_x_4) (dH s25_P 285 122 [0x1e07171e13302203ab93b5b671e002203b0b13171e0b7bb11bc1babab881b71e100100220be22c311020232c431e2bb1101e1c522c66bfc7662c0cfd021010e3,0xd10e01e5b2c8c9b21bc1e2313ca4d2ab1d34402d4c00d5021120121d60020e122032d731d82100203d92320020020bdbdbfc8ca41a1da43c13e0cb4cc4402024,0xc11dbb11330220c14c2c2c7c93c143440220121dc0220cb4dd22de030e03e0005b55b8345352c02dff0034cc434f0122f020e2f030e649b69834933443]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_x_5:=t16 s25_d_5
theorem s25_n_5:13=s25_d_5.length:=rfl
def s25_d_6:List (List Nat):=[[y1,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s25_l_6:LN true s25_T 6 s25_d_6:=lSF (nl:=13) (nx:=s25_x_5) (dH s25_P 28 38 [0x171a1b9b510b61b0140b1b704bbbc40b880be4]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L:Lw true s25_R s25_T 7:=lSr s25_B s25_l_6 (by decide +kernel)

def s26_T:=0xaceeaceeaceeacee
def s26_R:List Nat:=[0,1,2,3]
def s26_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,9,13),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s26_B:bOK s26_T s26_R s26_E=true:=by decide +kernel
def s26_Z:List SD:=[(65280,3,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem s26_Z_ok:∀ s∈s26_Z,SP true s26_R s26_T s:=zC (mS (w:=8) s26_B s19_B s19_L (by decide +kernel)) (zN)
def s26_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s26_t:Tb:=(s26_C.map (mC true s26_Z),[],[[]],[1,2,3,5,6,7,10,11,13,15],[0,4,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s26_tp:TP true s26_R s26_T s26_t:=mTP (cG s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM:List Nat:=[2,4,8,32,64,128,1024,2048,8192,32768]
def s26_QM:List Nat:=[1,16,256,512,4096,16384]
def s26_C16:=t16 s26_t.cuts
def s26_K16:=t16 (s26_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s26_cfg:DC true s26_R s26_T s26_E s26_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff s26_PM s26_QM s26_C16 s26_K16:=mDC s26_B s26_tp (by decide +kernel)
def s26_P:List (List Nat):=[[0]]
def s26_d_4:List (List Nat):=[[y1,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s26_l_4:LN true s26_T 4 s26_d_4:=lSF (nl:=0) (nx:=[]) (dH s26_P 2 2 [0]) s26_cfg (LN0 true s26_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L:Lw true s26_R s26_T 5:=lSr s26_B s26_l_4 (by decide +kernel)

def s27_T:=0x8bfa8bfa8bfa8bfa
def s27_R:List Nat:=[0,1,2,3]
def s27_E:List (Nat×Nat×Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s27_B:bOK s27_T s27_R s27_E=true:=by decide +kernel
def s27_Z:List SD:=[(21845,4,[2,1,3],false),(13107,4,[0,2,3],false),(65280,3,[2,1,0],true)]
set_option maxHeartbeats 0 in
theorem s27_Z_ok:∀ s∈s27_Z,SP true s27_R s27_T s:=zC (mS (w:=0) s27_B s8_B s8_L (by decide +kernel)) (zC (mS (w:=0) s27_B s1_B s1_L (by decide +kernel)) (zC (mS (w:=8) s27_B s5_B s5_L (by decide +kernel)) (zN)))
def s27_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(3,1,2)]),(1,[]),(2,[]),(0,[])]
def s27_t:Tb:=(s27_C.map (mC true s27_Z),[],[[]],[1,3,4,5,6,7,8,9,11,15],[0,2,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s27_tp:TP true s27_R s27_T s27_t:=mTP (cG s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM:List Nat:=[2,8,16,32,64,128,256,512,2048,32768]
def s27_QM:List Nat:=[1,4,1024,4096,8192,16384]
def s27_C16:=t16 s27_t.cuts
def s27_K16:=t16 (s27_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s27_cfg:DC true s27_R s27_T s27_E s27_t 4 4 63 10 6 64 0x41041041041041 0xfffffffffffffff s27_PM s27_QM s27_C16 s27_K16:=mDC s27_B s27_tp (by decide +kernel)
def s27_P:List (List Nat):=[[1,0,2,5,3,4,6]]
def s27_d_3:List (List Nat):=[[yh,yG,y3,y2],[yh,y1,yi,y3]]
set_option maxHeartbeats 0 in
theorem s27_l_3:LN true s27_T 3 s27_d_3:=lSF (nl:=0) (nx:=[]) (dH s27_P 0 0 []) s27_cfg (LN0 true s27_T 2) rfl rfl (by decide +kernel)
def s27_x_3:=t16 s27_d_3
theorem s27_n_3:2=s27_d_3.length:=rfl
def s27_d_4:List (List Nat):=[[yh,y1,y3,y2],[y1,y0,yi,y3,y2],[yq,y1,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s27_l_4:LN true s27_T 4 s27_d_4:=lSF (nl:=2) (nx:=s27_x_3) (dH s27_P 9 9 [21743342371]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_x_4:=t16 s27_d_4
theorem s27_n_4:3=s27_d_4.length:=rfl
def s27_d_5:List (List Nat):=[[y1,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s27_l_5:LN true s27_T 5 s27_d_5:=lSF (nl:=3) (nx:=s27_x_4) (dH s27_P 19 20 [0x1010141412140e653226]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L:Lw true s27_R s27_T 6:=lSr s27_B s27_l_5 (by decide +kernel)

def s28_T:=0x9898989898989898
def s28_R:List Nat:=[0,1,2]
def s28_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s28_B:bOK s28_T s28_R s28_E=true:=by decide +kernel
def s28_Z:List SD:=[]
theorem s28_Z_ok:∀ s∈s28_Z,SP true s28_R s28_T s:=zN
def s28_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s28_t:Tb:=(s28_C.map (mC true s28_Z),[],[[]],[3,4,7],[0,1,2,5,6])
set_option maxHeartbeats 0 in
theorem s28_tp:TP true s28_R s28_T s28_t:=mTP (cG s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM:List Nat:=[8,16,128]
def s28_QM:List Nat:=[1,2,4,32,64]
def s28_C16:=t16 s28_t.cuts
def s28_K16:=t16 (s28_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s28_cfg:DC true s28_R s28_T s28_E s28_t 0 0 31 3 5 32 1057 32767 s28_PM s28_QM s28_C16 s28_K16:=mDC s28_B s28_tp (by decide +kernel)
def s28_P:List (List Nat):=[[0,1,2,3]]
def s28_d_1:List (List Nat):=[[yC,y1],[y0p,y0]]
set_option maxHeartbeats 0 in
theorem s28_l_1:LN true s28_T 1 s28_d_1:=lSF (nl:=0) (nx:=[]) (dH s28_P 0 0 []) s28_cfg (LN0 true s28_T 0) rfl rfl (by decide +kernel)
def s28_x_1:=t16 s28_d_1
theorem s28_n_1:2=s28_d_1.length:=rfl
def s28_d_2:List (List Nat):=[[y1,y0,yf],[yj,y1,y0],[y1,y0,yb],[y9,y1,y0]]
set_option maxHeartbeats 0 in
theorem s28_l_2:LN true s28_T 2 s28_d_2:=lSF (nl:=2) (nx:=s28_x_1) (dH s28_P 2 2 [1]) s28_cfg s28_l_1 s28_n_1 rfl (by decide +kernel)
def s28_x_2:=t16 s28_d_2
theorem s28_n_2:4=s28_d_2.length:=rfl
def s28_d_3:List (List Nat):=[[y1,y0,y3]]
set_option maxHeartbeats 0 in
theorem s28_l_3:LN true s28_T 3 s28_d_3:=lSF (nl:=4) (nx:=s28_x_2) (dH s28_P 4 4 [291]) s28_cfg s28_l_2 s28_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L:Lw true s28_R s28_T 4:=lSr s28_B s28_l_3 (by decide +kernel)

def s29_T:=0x98bc98bc98bc98bc
def s29_R:List Nat:=[0,1,2,3]
def s29_E:List (Nat×Nat×Nat):=[(0,6,7),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s29_B:bOK s29_T s29_R s29_E=true:=by decide +kernel
def s29_Z:List SD:=[(21845,4,[2,3,1],false),(255,4,[0,1,2],false),(61680,4,[3,1,0],true),(65280,4,[0,1,2],false),(42405,4,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem s29_Z_ok:∀ s∈s29_Z,SP true s29_R s29_T s:=zC (mS (w:=0) s29_B s8_B s8_L (by decide +kernel)) (zC (mS (w:=0) s29_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=4) s29_B s10_B s10_L (by decide +kernel)) (zC (mS (w:=8) s29_B s28_B s28_L (by decide +kernel)) (zC (mEq (src:=0) (dst:=2) s29_B s6_B s6_L (by decide +kernel)) (zN)))))
def s29_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(3,0,1)]),(0,[(3,1,2)]),(2,[]),(3,[(3,1,2)]),(4,[]),(1,[]),(3,[]),(1,[(3,0,2)]),(3,[(3,0,2)])]
def s29_t:Tb:=(s29_C.map (mC true s29_Z),[],[[]],[2,3,4,5,7,11,12,15],[0,1,6,8,9,10,13,14])
set_option maxHeartbeats 0 in
theorem s29_tp:TP true s29_R s29_T s29_t:=mTP (cG s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM:List Nat:=[4,8,16,32,128,2048,4096,32768]
def s29_QM:List Nat:=[1,2,64,256,512,1024,8192,16384]
def s29_C16:=t16 s29_t.cuts
def s29_K16:=t16 (s29_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s29_cfg:DC true s29_R s29_T s29_E s29_t 10 10 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) s29_PM s29_QM s29_C16 s29_K16:=mDC s29_B s29_tp (by decide +kernel)
def s29_P:List (List Nat):=[[0,3,1,4,5,10,6,7,11,20,12,13,14,15,18,2],[16,17,8,9,19,21,22,23]]
def s29_d_3:List (List Nat):=[[y6,y09,y3,y2],[y9,y0I,y1,y2]]
set_option maxHeartbeats 0 in
theorem s29_l_3:LN true s29_T 3 s29_d_3:=lSF (nl:=0) (nx:=[]) (dH s29_P 0 0 []) s29_cfg (LN0 true s29_T 2) rfl rfl (by decide +kernel)
def s29_x_3:=t16 s29_d_3
theorem s29_n_3:2=s29_d_3.length:=rfl
def s29_d_4:List (List Nat):=[[y6,y0,yc,y3,y2],[y1,y0,y0B,y3,y2],[y1,y0,y0i,yc,y3],[y13,y1,y0,yc,y3],[y1,y0X,y0,y3,y2],[y6,yj,y0,y3,y2],[y1,y0,y09,y3,y2],[y0I,y1,y0,y3,y2],[y9,yj,y1,y0,y2],[y1,y0,y0Y,y3,y2],[y9,y1,yo,y0,y2],[y1,yo,y0,y3,y0e],[y17,y1,yo,y0,y3],[y1,yH,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s29_l_4:LN true s29_T 4 s29_d_4:=lSF (nl:=2) (nx:=s29_x_3) (dH s29_P 20 21 [0x22b42152510808303323]) s29_cfg s29_l_3 s29_n_3 rfl (by decide +kernel)
def s29_x_4:=t16 s29_d_4
theorem s29_n_4:14=s29_d_4.length:=rfl
def s29_d_5:List (List Nat):=[[y1,y0,yc,y3,y2],[y6,y1,y0,y3,y2],[yj,y1,y0,y3,y2],[y1,yo,y0,y3,y2],[y9,y1,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s29_l_5:LN true s29_T 5 s29_d_5:=lSF (nl:=14) (nx:=s29_x_4) (dH s29_P 101 121 [0xe0505008114a263b037250e0411b12332050e0b202104b54b600243734260b2010e0b71b31b80b90411912ba373bb261e090bc40119123321b391e13]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_x_5:=t16 s29_d_5
theorem s29_n_5:5=s29_d_5.length:=rfl
def s29_d_6:List (List Nat):=[[y1,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s29_l_6:LN true s29_T 6 s29_d_6:=lSF (nl:=5) (nx:=s29_x_5) (dH s29_P 24 26 [0x508010a0706b011b167766171]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L:Lw true s29_R s29_T 7:=lSr s29_B s29_l_6 (by decide +kernel)

def s30_T:=0x888fb8fa888fb8fa
def s30_R:List Nat:=[0,1,2,3,4]
def s30_E:List (Nat×Nat×Nat):=[(0,0,1),(1,9,11),(2,0,4),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s30_B:bOK s30_T s30_R s30_E=true:=by decide +kernel
def s30_Z:List SD:=[(4026593280,3,[4,1,0],true),(1145324612,4,[2,4,3],false),(13369548,4,[0,2,4],false),(572662306,3,[4,3,2],true),(3342387,4,[0,2,4],false),(65280,3,[0,2,1],false),(1431655765,6,[2,1,4,3],false),(252645135,4,[0,1,4,3],false),(16711935,6,[0,1,2,4],false),(286331153,4,[2,3,4],false),(3284386755,7,[0,1,4,3],false),(65535,5,[0,2,1,3],false),(4027576335,6,[0,1,4,2],false),(3435934515,7,[0,2,3,1],false),(2863289685,7,[1,0,2,3],false)]
set_option maxHeartbeats 0 in
theorem s30_Z_ok:∀ s∈s30_Z,SP true s30_R s30_T s:=zC (mS (w:=12) s30_B s5_B s5_L (by decide +kernel)) (zC (mS (w:=2) s30_B s9_B s9_L (by decide +kernel)) (zC (mS (w:=2) s30_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=1) s30_B s19_B s19_L (by decide +kernel)) (zC (mS (w:=0) s30_B s1_B s1_L (by decide +kernel)) (zC (mS (w:=8) s30_B s19_B s19_L (by decide +kernel)) (zC (mS (w:=0) s30_B s23_B s23_L (by decide +kernel)) (zC (mS (w:=0) s30_B s24_B s24_L (by decide +kernel)) (zC (mS (w:=0) s30_B s3_B s3_L (by decide +kernel)) (zC (mS (w:=0) s30_B s8_B s8_L (by decide +kernel)) (zC (mEq (src:=1) (dst:=2) s30_B s25_B s25_L (by decide +kernel)) (zC (mS (w:=0) s30_B s26_B s26_L (by decide +kernel)) (zC (mEq (src:=2) (dst:=3) s30_B s27_B s27_L (by decide +kernel)) (zC (mEq (src:=1) (dst:=4) s30_B s22_B s22_L (by decide +kernel)) (zC (mEq (src:=0) (dst:=4) s30_B s29_B s29_L (by decide +kernel)) (zN)))))))))))))))
def s30_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(4,[(3,1,0),(1,3,2)]),(6,[(2,0,2),(3,0,2)]),(7,[]),(8,[(0,2,3)]),(6,[(0,0,2),(1,4,3)]),(9,[]),(4,[(1,0,1)]),(4,[(1,0,2)]),(10,[(0,1,2)]),(6,[(2,0,2)]),(8,[(1,0,2)]),(6,[(0,0,2)]),(10,[(2,1,2)]),(10,[(1,0,1),(2,4,3)]),(10,[(3,0,1),(1,4,3)]),(6,[(1,0,2)]),(8,[(0,0,2)]),(6,[(3,0,2)]),(11,[]),(6,[(3,0,3)]),(4,[(3,1,0)]),(6,[(2,3,2)]),(4,[(2,0,2)]),(8,[(2,0,3)]),(8,[(1,0,3)]),(12,[]),(2,[(1,0,2)]),(10,[(3,1,2)]),(10,[(1,1,2)]),(6,[(1,0,3)]),(8,[(1,2,3)]),(8,[(2,2,3)]),(13,[(1,1,2)]),(14,[(2,2,1)]),(13,[(2,1,3)]),(6,[(1,3,2)]),(8,[(3,0,3)]),(6,[]),(10,[]),(8,[(3,0,2)]),(8,[]),(13,[]),(14,[(2,2,3)]),(14,[]),(13,[(1,1,3)]),(8,[(3,2,3)]),(6,[(3,3,2)])]
def s30_t:Tb:=(s30_C.map (mC true s30_Z),[],[[]],[1,3,4,5,6,7,11,12,13,15,16,17,18,19,23,27,31],[0,2,8,9,10,14,20,21,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s30_tp:TP true s30_R s30_T s30_t:=mTP (cG s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM:List Nat:=[2,8,16,32,64,128,2048,4096,8192,32768,65536,131072,262144,524288,8388608,134217728,2147483648]
def s30_QM:List Nat:=[1,4,256,512,1024,16384,1048576,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s30_C16:=t16 s30_t.cuts
def s30_K16:=t16 (s30_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s30_cfg:DC true s30_R s30_T s30_E s30_t 53 53 32767 17 15 32768 (oL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) s30_PM s30_QM s30_C16 s30_K16:=mDC s30_B s30_tp (by decide +kernel)
def s30_P:List (List Nat):=[[0,1,2,3,5,4,24,8,15,31,46,43,11,21,37,9],[17,61,23,53,55,56,59,63,36,44,54,58,60,57,62,69],[79,39,64,10,67,72,30,65,66,16,18,68,70,71,75,81],[82,83,84,85,35,90,92,93,94,100,101,106,110,41,45,47],[49,145,146,12,13,14,76,80,34,87,88,96,97,98,99,102],[107,108,109,130,51,6,7,73,74,77,78,86,33,89,91,95],[103,104,105,40,111,112,114,115,116,118,119,126,127,128,129,134],[135,136,139,140,154,155,156,157,158,19,20,22,25,26,27,28],[29,32,38,42,113,117,120,121,122,123,124,125,131,132,133,48],[137,138,141,142,50,143,144,147,148,149,150,151,152,153,159,160],[161,162,163,164,165,166,167,168,52]]
def s30_d_4:List (List Nat):=[[y8,y01,y6,y0,y2],[y8,y1,y0,y2,y1s],[y8,y1T,y3,y2,yl],[y8,y1,y0,y1U,yl],[y8,y2Q,y1,y0,y2],[y8,y1,y0,y1V,yg],[y8,y0f,y1,y0,yd],[y0u,y1W,y1,y3,y4],[y0u,y1,y0J,y3,y4],[y2R,y1,y0J,yu,y4],[y1,y0J,y3,yu,y2S],[y1X,y0,y3,yu,y4],[y0u,y1X,y3,yu,y4],[y0u,y2T,y3,yu,y4]]
set_option maxHeartbeats 0 in
theorem s30_l_4:LN true s30_T 4 s30_d_4:=lSF (nl:=0) (nx:=[]) (dH s30_P 1 1 [0]) s30_cfg (LN0 true s30_T 3) rfl rfl (by decide +kernel)
def s30_x_4:=t16 s30_d_4
theorem s30_n_4:14=s30_d_4.length:=rfl
def s30_d_5:List (List Nat):=[[y1,y0,yc,y3,yu,y4],[y0l,y6,y0,y3,y2,y4],[y6,y0,yp,y3,y2,yl],[y8,y6,y0,y3,y2,yl],[y01,y6,y0,y3,y2,y4],[y6,y1,y0,y3,yu,y4],[y1,yR,y3,y1t,y2,y4],[y0l,y1,yR,y3,y2,y4],[yC,y1,y3,y1t,y2,y4],[y0l,yC,y1,y3,y2,y4],[yC,y1,yp,y3,y2,y4],[y8,yC,y1,y3,y2,y4],[y2U,y1,y0,y3,y4],[y1,y2V,y0,y3,y2,y4],[y1u,yj,y1,y0,y2,y4],[y2W,y1,y0,y3,y2,y4],[y1,y0a,y3,yd,y4],[y8,y1,y0a,y3,y2,y4],[y8,y08,y1,y3,y2,y4],[y1,y0,y3,y2,y4,y1Y],[y1,y0,y3,y2,y1Y],[y1,y0,y3,y2,y2X,y4],[y8,y1,y0,y2,yd,yl],[y1Z,y1,y0,y3,y2,yl],[y1,y0,y3,y2,y20,y4],[y1,y0,y3,y2,y1s,y4],[y8,y7,y1,y0,y2,yl],[y1,y0,y0g,y2,y4,yn],[y8,y01,y1,y0,y2,y4],[y8,y0m,y0,y3,y2,yl],[y8,y1,y0,y0g,y2,yl],[y8,y01,y1,y0,y2,yl],[y8,y01,y1,y0,y2],[y1,y0,y3,y1U,y4,yl],[y8,y21,y1,y0,y2,y4],[yV,yI,y1,y3,y2,y4],[y1,y0,y3,y2,y4,y2Y],[y8,yV,y1,y3,y2,y4],[y8,y1,y0,y2,y1V,y4],[y8,y1,y0,yd,yg],[y0f,y1,y0,y3,yd,y4],[y2Z,y1,y0,y3,y2,y4],[y1W,y1,y0,y3,yu,y4],[y1,y0J,y0,y3,yu,y4],[y1,y0J,y3,yu,y4],[y0u,y1,y0,y3,yu,y4],[y0u,y1,y3,yu,y4],[y0K,y1,y0,yp,y3,y2],[y30,y1,y0,y3,y2],[y0f,y1,y0,yp,y3,y2],[y31,y0,y3,y2,y4,yn],[y8,y1T,y1,y3,y2,y4],[y8,y32,y1,y3,y2,y4],[y8,y18,y1,y3,y2,y4],[y8,y1u,y1,y0,y2,y4],[y8,y0f,y1,y0,y3,y2],[y8,y33,y1,y0,y3,y2],[y18,y0f,y1,y3,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_5:LN true s30_T 5 s30_d_5:=lSF (nl:=14) (nx:=s30_x_4) (dH s30_P 88 2 [0x11b81b802330e050050550e04024f1af1a0e4bfbf00b9ba0c20e0f1bb8ba10e04c022c00e1bb0e3bb0c107b44b60c3b60bc40e04c7c8b6cccdb600c10407b90b,180]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_x_5:=t16 s30_d_5
theorem s30_n_5:58=s30_d_5.length:=rfl
def s30_d_6_0:List (List Nat):=[[y1,y0,yc,yp,y3,y2,y4],[y1,y0,yc,y3,y2,y4,yn],[y8,y1,y0,yc,y3,y2,y4],[yS,y1,y0,yc,y3,y2,y4],[y6,y0,y3,yf,y2,y4],[y6,y0,y3,y2,y4,yl],[y6,y1,y0,yp,y3,y2,y4],[y6,y1,y0,y3,y2,y4,yn],[y8,y6,y1,y0,y3,y2,y4],[yS,y6,y1,y0,y3,y2,y4],[yj,y0,y3,yf,y2,y4],[y1,yR,y3,yf,y2,y4],[yC,y1,y3,yf,y2,y4],[yC,y1,y3,y2,y4],[y1,y0,yp,y3,yf,y2,y4],[y8,y1,y0,y3,yf,y2,y4],[y1,y0,y3,y2,y0t,y4],[yZ,y1,y0,y3,y2,y4],[y1,y0,y3,y1t,yf,y2,y4],[y1,y0,y3,y2,y4,y34],[y0l,y1,y0,y3,yf,y2,y4],[y0l,y1,y0,y3,y2,y4],[yj,y1,y0,y3,y2,y15,y4],[y1,y0,y3,y2,y15,y4],[yj,y1,y0,y3,y2,y4,y0L],[y1,y0,y3,y2,y4,y0L],[y35,y1,y0,y3,y2,y4],[yj,y1,y36,y0,y3,y2,y4],[yj,y1,y0,y3,y2,yd,y4],[yj,y1,y0,y3,y2,y4,yn],[yS,yj,y1,y0,y3,y2,y4],[yj,y1,y0,y3,y2,y4,yg],[yL,yj,y1,y0,y3,y2,y4],[y1,y0a,y3,y2,yk,y4],[y1,y0a,y3,y2,y4],[y08,y1,y3,y2,yk,y4],[y08,y1,y3,y2,y4],[y1,y0,y3,yk,yd,y4],[y1,y0,y1R,y3,y2,y4],[y0j,y1,y0,y3,y2,y4],[y8,y1,y0,y3,y2,yk,y4],[y1,y0,y3,y2,y4,y22],[y23,y1,y0,y3,y2,y4],[y1,y0,y3,y2,yd,y4,yl],[y7,y1,y0,y3,y2,y4,yl],[y1,y0,yp,y3,y2,yl],[y1,y0,y3,y2,y4,yl,yn],[y8,y1,y0,y3,y2,y4,yl],[y8,y1,y0,y3,y2,yl],[y1,y0,y0g,y3,y2,y4,yl],[y1,y0,y0g,y3,y2,y4],[y01,y1,y0,y3,y2,y4,yl],[y01,y1,y0,y3,y2,y4],[y1,y0,y3,y2,y4,yl,yg],[y1v,y1,y0,y3,y2,y4,yl],[y1v,y1,y0,y3,y2,y4],[y1,yo,y0,y3,y2,y4,yn],[yS,y1,yo,y0,y3,y2,y4],[y1,y0,yp,y3,yb,y2,y4],[y8,y1,y0,y3,yb,y2,y4],[y1w,y1,y0,y3,y2,y4],[y8,y1,y0,y3,y2,ye,y4],[yy,y1,y0,y3,yd,y4],[y8,yy,y1,y0,y3,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6_0:LN true s30_T 6 s30_d_6_0:=lSF (nl:=58) (nx:=s30_x_5) (dH s30_P 813 97 [0x41b11b82b100113711b1010b11131e031e331e23f083bf1131e031e331e0b9ba3c23f0911313131b9c0230013131133113ba0103313310101010e13310e03001,0x1010e3bb0c101e0010510e010e4b60c301e40011001e30011001e20e1bc0c702020f0abc80ce00b5cfc7003e0003305001010e14040030101030e4404f08f080,0x30f3e0040bbb68003e00305001010e320e1cc804c1c3001331311370042002008bf330e13020310030f3f3030010e644040334331013313177101020203e2113,0x3720023b2b23320f4031b7b202300cd317c90d003313210e0200301101330e54040131210031002131330505520501135535500c400540d1020201e0010510e0,0x10e640401e40011001e30011001e20e140d202020552010e1250c40e11010e440010e0410020330010e210e04070e320101030e5caf1c0046f41f42030e02700,0xf1dd1d24003e003e005001010e740122131137004200200f43f44334f45001331d3026f0bf1e030030f1fc520b5b9114411686e0b70e113f0c08100331103166,0x7d41d581e06b5108118ba86d3c5d600d7d800f20cbb510d6331303e113133270907224110f0c71b57d703030101030e511004b7c2030e0d4d813312010022030,0x30101030e4102f09f090330f4640e24f21f0dcf020f0a01e570042002001e1220e1500520020e5120020010e140220024]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_1:List (List Nat):=[[y1x,y1,y0,y3,y2,y4],[y1,y0,y3,y2,y4,yK,yn],[y8,y1,y0,y3,y2,y4,yK],[y21,y1,y0,y3,y2,y4],[yI,y1,y0,y3,y2,yd,y4],[yI,y1,y0,y3,y2,y4],[y1,y16,y3,y2,yd,y4],[yV,y1,y3,y2,yd,y4],[yV,y1,y3,y2,y4],[y1,y0,y2,yd,y4,yn],[y8,y1,y0,y3,y2,yd,y4],[y8,y1,y0,y2,yd,y4],[y1,y0,y3,yd,y4,yg],[y1,y0,y3,y2,y4,y37],[y1Z,y1,y0,y3,y2,y4],[y1,y1r,y0,y3,y2,y4],[y1,y0,y3,y2,y4,y38],[y7,y1,y0,y2,y4,yn],[y8,y7,y1,y0,y2,y4],[y8,y1,y0,y3,y2,y4],[y1,y0,y3,y2,yu,y4],[y1,y0,y3,yu,y4],[y1,y0,yp,y3,y2,yn],[y1,y0,yp,y3,y2,yg],[y0K,y1,y0,y3,y2,y4,yn],[y0K,y1,y0,y3,y2,y4],[y1,y39,y0,y3,y2,y4,yn],[y3a,y1,y0,y3,y2,y4,yn],[y8,y1,y0,y3,y2,y4,yn],[y8,y1,y0,y3,y2,yn],[y1y,y1,y0,y3,y2,y4],[y8,y1,y0m,y0,y3,y2,y4],[y1,y0m,y0,y3,y2,y4],[y8,y1,y0,y24,y3,y2,y4],[y8,y1,y25,y0,y3,y2,y4],[y8,y1,y0,y3,y2,y26,y4],[y1,y0,y3,y2,y26,y4],[y1,y0,y3,y2,y4,yn],[y8,yS,y1,y0,y3,y2],[y8,y1,y0,y3,y2,y4,yg],[y8,y1,y0,y3,y2,yg],[y8,yL,y1,y0,y3,y2],[y1,y0,y3,y2,y27,y4],[y0f,y1,y0,y3,y2,y4,yg],[y0f,y1,y0,y3,y2,y4],[y1,y3b,y3,y2,y4,yg],[y18,y1,y3,y2,y4,yg],[y18,y1,y3,y2,y4],[y1,y0,y3c,y3,y2,y4],[y1u,y1,y0,y3,y2,y4],[y1,y0,y3,y3d,y2,y4],[y1,y0,y3e,y3,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6_1:LN true s30_T 6 s30_d_6_1:=lSF (nl:=58) (nx:=s30_x_5) (dH s30_P 881 47 [0x13313013e0200210713e15e144516f0d0500115301567f0e010101010e4504010f0e2010e03f0f003113100110013f22340e13d93305b100302502010e440e05,0x40402e000220502100f0f0e440e0240401e400110101e400110101e30e140da020200bdbd0e120e040e2460e12004020b4cfda740e2227242f234004b3d34b34,0xe204db4040040dc02002250f470e44db0e240e1600201003305001010e340133131137004200200f0b40e33373004331132002100143dd3e09ce131331314947,0x2020e02020e340e02004072e042e0472004e3c54001331311344200200884e000400b400b41003b400b4305001010e640040404020c8b8c8c07007c800f2446c,0x847007f10f1100f12f1346640e140676040400de07700770df0e4f14220040e040240e4100c6003113100120021b231003b2dec6100f25b23004704707010c60,0xe430101030e4402bd00bd0e24731d5f26f27083e1738338335131137003200210817131377024e00e1b31003b3030010e642040100330010e040e57070df40c6,0xe2f1b0070e022002f28f004407f1502240e0b30e0b3020f160e1db0e5f1702240e0c60e6100330010e64004040201003f010031133007100112210e13f0233d,0xcf48f14f16b1003522010e650e1202e205100f010e620e1201e40011001e30011001e20e140f000202010030730010e260e04020e37030101030e5220040c90e,0x2f15100330010e2460e422007006100330010e32070e040]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6:List (List Nat):=(s30_d_6_0 ++ s30_d_6_1)
theorem s30_l_6:LN true s30_T 6 s30_d_6:=(LNa s30_l_6_0 s30_l_6_1)
def s30_x_6:=t16 s30_d_6
set_option maxHeartbeats 0 in
theorem s30_n_6:116=s30_d_6.length:=by decide +kernel
def s30_d_7:List (List Nat):=[[y1,y0,yc,y3,y2,y4],[y6,y1,y0,y3,y2,y4],[y1,y0,y3,yf,y2,y4],[yj,y1,y0,y3,y2,y4],[y1,y0,y3,y2,yk,y4],[y1,y0,y3,y2,y4,yl],[y1,yo,y0,y3,y2,y4],[y1,y0,y3,yb,y2,y4],[y1,y0,y3,y2,ye,y4],[yy,y1,y0,y3,y2,y4],[y1,y0c,y0,y3,y2,y4],[y1,y0,y3,y2,y4,yK],[y1,y0,y3,y2,yd,y4],[y7,y1,y0,y3,y2,y4],[y1,y0,yp,y3,y2,y4],[y1,y0,y3,y2,y4,yn],[y8,y1,y0,y3,y2,y4],[yS,y1,y0,y3,y2,y4],[y1,y0,y3,y2,y4,yg],[yL,y1,y0,y3,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_7:LN true s30_T 7 s30_d_7:=lSF (nl:=116) (nx:=s30_x_6) (dH s30_P 1344 24 [0x1ef41b11e0b11e021e021e0b11e0b1112e1b8bfb9ba2e11e451e051e021e051e051e051e8c21e251e2c01ec2552bbc1b6c325251b01e0c211b0013bc3b0bc100,0x3131330101135c7be010511cccd300131310110e1c90d00020c40d102d260caf1cf1d06ce0ce03bcb0351e1351e032d3f0b39f03236f1ef1f3c5f0c61e33bc11,0xb013131313311311313131317d47f037d57d6f03d7f03d8151e051003112012e21313300120101135f20f0e010511f0ff22313100da00a0f230c4090db40dc00,0x112020460dd4f24061b01e0c01313131311611363663131313131131135113511cbf10f11cb6f12f13dedf6f14f253ca3c5f26f276f00cb6cb23dd32f15f161e,0x23b111351511b111313131213133551e022553522355f04355611be3511251215313125527f177f0125251e20101e10101e1001e4be01e4001e2051002020f29,0xf2a00201020116011f490120201e200110101e10101e5001e0201e70e2501010540f2b0021202015011501012205112e005020502011052205221e200310021,0x31320012201e02212100f2c00240f2d02020113b111351e231313121313355355be355f4a225535221e0313125121511635112552466425251ef4161e42e16f2,0xef2f61be1e2f4b2e3121e221515225d900d420da02ad910c401f4cf4d4f10d9450202e0a00f2c255f4ebe010521f4ff5052520a2090202240f30f31f32009920,0xf332a0460f184f5106019f5209910521015502209a064f5309465225700720024f11f54450202e00025252020909240f347f3502020b5b8b5bb416f05b51467c,0x9b57b444b446f12b546456165417f29f0a7b444b4466476f364246f55f5646462a466744b46f376764644f38446b2bfb2c1b200d5b200bdb2f13b26b210ca01f,0x57f58f1700f0dbd00bd6f2ef596f5a50105f5b100f300f3406f376f06f070606e00bd0020f18020f5cf06f36f0771f5df5e7c58175f5f171f60576672f61f627,0x9b32f06f07f398b98b67d0878dc8b38dedf86c67f2acf7b3f2bf2db36f2ff2867f31f327f35b376f06f076f3a66f3bf3cb36f3d016f0506b710561016506f390,0x20f630602466b7bab7c3b700d6b700f1946b74f0100f21f1900f1946640e146066f3a640405225f0200d720024f00f024f0210dd01f64f655002200252252255,0xf66f04010521f67f6800f3300a4f380f3bf3c00f690f18090f6a22622060662e0016f05066105210155060f6b060f6c06a2e05225f6d00d82002466450022002,0x5225220e14606f3d02206226]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
def s30_x_7:=t16 s30_d_7
theorem s30_n_7:20=s30_d_7.length:=rfl
def s30_d_8:List (List Nat):=[[y1,y0,y3,y2,y4]]
set_option maxHeartbeats 0 in
theorem s30_l_8:LN true s30_T 8 s30_d_8:=lSF (nl:=20) (nx:=s30_x_7) (dH s30_P 40 76 [0xb0b8b0bfb0b9b0bab0c2b0ab0c0b0f05bbc1bebeab6c3abcc7f04f04acccdac9d0c4d1ad2aca]) s30_cfg s30_l_7 s30_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L:Lw true s30_R s30_T 9:=lSr s30_B s30_l_8 (by decide +kernel)

def s31_T:=0x8ae88ae88ae88ae8
def s31_R:List Nat:=[0,1,2,3]
def s31_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s31_B:bOK s31_T s31_R s31_E=true:=by decide +kernel
def s31_Z:List SD:=[(61680,4,[0,1,3],false),(43690,4,[1,2,3],false),(13107,4,[0,2,3],false),(255,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem s31_Z_ok:∀ s∈s31_Z,SP true s31_R s31_T s:=zC (mS (w:=4) s31_B s6_B s6_L (by decide +kernel)) (zC (mS (w:=1) s31_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=0) s31_B s11_B s11_L (by decide +kernel)) (zC (mS (w:=0) s31_B s17_B s17_L (by decide +kernel)) (zN))))
def s31_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(2,[(0,0,1)]),(2,[(2,0,2)]),(1,[(3,0,1)]),(1,[(1,0,2)])]
def s31_t:Tb:=(s31_C.map (mC true s31_Z),[],[[]],[3,5,6,7,9,11,15],[0,1,2,4,8,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s31_tp:TP true s31_R s31_T s31_t:=mTP (cG s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM:List Nat:=[8,32,64,128,512,2048,32768]
def s31_QM:List Nat:=[1,2,4,16,256,1024,4096,8192,16384]
def s31_C16:=t16 s31_t.cuts
def s31_K16:=t16 (s31_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s31_cfg:DC true s31_R s31_T s31_E s31_t 8 8 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) s31_PM s31_QM s31_C16 s31_K16:=mDC s31_B s31_tp (by decide +kernel)
def s31_P:List (List Nat):=[[0,1,2,3,8,9,11,12,13,16,23,10,17,20,24,25],[27,14,15,4,18,19,5,21,22,6,7,26,28,29,30]]
def s31_d_3:List (List Nat):=[[y1,y3f,y3,y2],[y7,y9,y1,ye]]
set_option maxHeartbeats 0 in
theorem s31_l_3:LN true s31_T 3 s31_d_3:=lSF (nl:=0) (nx:=[]) (dH s31_P 1 1 [0]) s31_cfg (LN0 true s31_T 2) rfl rfl (by decide +kernel)
def s31_x_3:=t16 s31_d_3
theorem s31_n_3:2=s31_d_3.length:=rfl
def s31_d_4:List (List Nat):=[[y0M,y1,y0,y3,y2],[y1,y0,y3g,y3,y2],[y1,y0,y3,y2,y28],[y29,y1,y0,y3,y2],[yF,y9,y1,y3,y2],[yF,y1,y3,y2,ye],[y1,y0,y0v,y3,y2],[y1,y0,y3,y2,y19],[y3h,y1,y0,y3,y2],[y7,yw,y1,y0,y2],[y1,y0,y1z,y3,y2],[y1,y0,y3i,y3,y2],[yP,y7,y1,y0,y3],[y0w,y1,y0,y3,y2],[y1,y0,y3,y2,yD],[y0N,y1,y0,y3,y2],[y9,y1,y3,y2,ye],[y7,y9,y1,y0,y2],[y1A,y1,y0,y3,y2],[y7,y1,y0,y3,ye],[y1,y0,y0O,y3,y2],[y2a,y1,y0,y3,y2],[y1,y0,y0P,y3,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_4:LN true s31_T 4 s31_d_4:=lSF (nl:=2) (nx:=s31_x_3) (dH s31_P 22 22 [0x114211310012052352050]) s31_cfg s31_l_3 s31_n_3 rfl (by decide +kernel)
def s31_x_4:=t16 s31_d_4
theorem s31_n_4:23=s31_d_4.length:=rfl
def s31_d_5:List (List Nat):=[[yF,y1,y0,y3,y2],[yw,y1,y0,y3,y2],[yP,y1,y0,y3,y2],[y9,y1,y0,y3,y2],[y1,y0,y3,y2,ye],[y7,y1,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s31_l_5:LN true s31_T 5 s31_d_5:=lSF (nl:=23) (nx:=s31_x_4) (dH s31_P 124 29 [0x21e040053b06321e02782002b642103b7930e01b800b1312b962900ba1131e03bb3b2411bc00203bda3270be20e0b320b428bf3c01612b32e03233b5c10a0229,0x11c22c3a230e0b103b20b4b5330e1]) s31_cfg s31_l_4 s31_n_4 rfl (by decide +kernel)
def s31_x_5:=t16 s31_d_5
theorem s31_n_5:6=s31_d_5.length:=rfl
def s31_d_6:List (List Nat):=[[y1,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s31_l_6:LN true s31_T 6 s31_d_6:=lSF (nl:=6) (nx:=s31_x_5) (dH s31_P 24 25 [0x2141500131b01200627233080]) s31_cfg s31_l_5 s31_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L:Lw true s31_R s31_T 7:=lSr s31_B s31_l_6 (by decide +kernel)

def s32_T:=0x8ee88ee88ee88ee8
def s32_R:List Nat:=[0,1,2,3]
def s32_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s32_B:bOK s32_T s32_R s32_E=true:=by decide +kernel
def s32_Z:List SD:=[(21845,4,[1,2,3],false),(43690,4,[1,2,3],false),(13107,4,[0,2,3],false),(52428,4,[0,2,3],false),(3855,4,[0,1,3],false),(61680,4,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem s32_Z_ok:∀ s∈s32_Z,SP true s32_R s32_T s:=zC (mS (w:=0) s32_B s11_B s11_L (by decide +kernel)) (zC (mS (w:=1) s32_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=0) s32_B s11_B s11_L (by decide +kernel)) (zC (mS (w:=2) s32_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=0) s32_B s17_B s17_L (by decide +kernel)) (zC (mS (w:=4) s32_B s6_B s6_L (by decide +kernel)) (zN))))))
def s32_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
def s32_t:Tb:=(s32_C.map (mC true s32_Z),[],[[]],[3,5,6,7,9,10,11,15],[0,1,2,4,8,12,13,14])
set_option maxHeartbeats 0 in
theorem s32_tp:TP true s32_R s32_T s32_t:=mTP (cG s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM:List Nat:=[8,32,64,128,512,1024,2048,32768]
def s32_QM:List Nat:=[1,2,4,16,256,4096,8192,16384]
def s32_C16:=t16 s32_t.cuts
def s32_K16:=t16 (s32_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s32_cfg:DC true s32_R s32_T s32_E s32_t 6 6 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) s32_PM s32_QM s32_C16 s32_K16:=mDC s32_B s32_tp (by decide +kernel)
def s32_P:List (List Nat):=[[0,1,2,3,4,5]]
def s32_d_6:List (List Nat):=[[y1,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s32_l_6:LN true s32_T 6 s32_d_6:=lSF (nl:=0) (nx:=[]) (dH s32_P 24 24 [0x10101010101232323234545]) s32_cfg (LN0 true s32_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L:Lw true s32_R s32_T 7:=lSr s32_B s32_l_6 (by decide +kernel)

def s33_T:=0xaabeff28aabeff28
def s33_R:List Nat:=[0,1,2,3,4]
def s33_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s33_B:bOK s33_T s33_R s33_E=true:=by decide +kernel
def s33_Z:List SD:=[(43690,4,[3,1,2],false),(5570645,4,[4,1,2],false),(858993459,7,[0,2,3,4],false),(3435973836,7,[0,3,2,4],false),(1431633920,4,[1,2,3],false),(11141290,4,[4,1,2],false),(252645135,7,[0,1,3,4],false),(4042322160,7,[0,3,1,4],false),(16711935,7,[0,4,1,2],false),(1431655765,7,[1,2,3,4],false)]
set_option maxHeartbeats 0 in
theorem s33_Z_ok:∀ s∈s33_Z,SP true s33_R s33_T s:=zC (mS (w:=1) s33_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=0) s33_B s11_B s11_L (by decide +kernel)) (zC (mS (w:=0) s33_B s20_B s20_L (by decide +kernel)) (zC (mS (w:=2) s33_B s22_B s22_L (by decide +kernel)) (zC (mS (w:=16) s33_B s9_B s9_L (by decide +kernel)) (zC (mS (w:=1) s33_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=0) s33_B s20_B s20_L (by decide +kernel)) (zC (mS (w:=4) s33_B s22_B s22_L (by decide +kernel)) (zC (mS (w:=0) s33_B s32_B s32_L (by decide +kernel)) (zC (mS (w:=0) s33_B s12_B s12_L (by decide +kernel)) (zN))))))))))
def s33_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[(1,0,2),(3,0,3),(1,2,3)]),(3,[(1,0,1),(3,0,3),(1,1,3)]),(4,[]),(1,[(0,1,0)]),(0,[(1,1,0)]),(5,[]),(6,[(1,0,3),(1,1,2),(0,5,4)]),(7,[(1,0,3),(1,2,1),(0,5,4)]),(3,[(1,0,3)]),(6,[(1,0,3),(2,1,2),(3,5,4)]),(7,[(1,0,3),(2,2,1),(3,5,4)]),(2,[(1,0,3)]),(1,[(3,1,0)]),(6,[(1,0,3),(0,1,4)]),(7,[(1,0,3),(0,2,4)]),(6,[(1,0,3),(3,1,4)]),(7,[(1,0,3),(3,2,4)]),(2,[(1,0,3),(1,1,2),(0,5,4)]),(3,[(1,0,3),(1,2,1),(0,5,4)]),(7,[(1,0,3)]),(1,[(0,2,0)]),(2,[(1,0,3),(2,1,2),(3,5,4)]),(3,[(1,0,3),(2,2,1),(3,5,4)]),(6,[(1,0,3)]),(1,[(3,2,0)]),(8,[]),(2,[(1,0,2),(3,0,3)]),(3,[(1,0,1),(3,0,3)]),(2,[(1,0,2),(1,2,3)]),(3,[(1,0,1),(1,1,3)]),(9,[]),(2,[(1,0,2),(0,4,3)]),(3,[(1,0,1),(0,4,3)]),(2,[(1,0,2),(1,4,3)]),(3,[(1,0,1),(1,4,3)]),(2,[(1,0,2),(2,4,3)]),(3,[(1,0,1),(2,4,3)]),(2,[(1,0,2),(3,4,3)]),(3,[(1,0,1),(3,4,3)]),(2,[(1,0,3),(3,0,3)]),(3,[(1,0,3),(3,0,3)]),(9,[(1,0,2)]),(7,[(1,0,3),(1,2,1)]),(6,[(1,0,3),(1,1,2)]),(6,[(1,1,2)]),(7,[(1,2,1)]),(9,[(2,0,2)]),(6,[(1,0,3),(2,1,2)]),(7,[(1,0,3),(2,2,1)]),(6,[(2,1,2)]),(7,[(2,2,1)]),(9,[(1,1,2)]),(2,[(1,0,3),(1,1,2)]),(3,[(1,0,3),(1,2,1)]),(2,[(1,1,2)]),(3,[(1,2,1)]),(9,[(2,1,2)]),(2,[(1,0,3),(2,1,2)]),(3,[(1,0,3),(2,2,1)]),(2,[(2,1,2)]),(3,[(2,2,1)]),(2,[(1,0,3),(0,1,4)]),(3,[(1,0,3),(0,2,4)]),(2,[(1,0,3),(3,1,4)]),(3,[(1,0,3),(3,2,4)]),(2,[(1,0,3),(1,2,3)]),(3,[(1,0,3),(1,1,3)]),(2,[(1,0,3),(3,2,3)]),(3,[(1,0,3),(3,1,3)]),(9,[(3,2,3)]),(2,[(1,0,3),(3,2,4)]),(3,[(1,0,3),(3,1,4)]),(2,[(3,0,3),(1,4,2)]),(3,[(3,0,3),(1,4,1)]),(3,[(3,0,3)]),(7,[(3,0,3),(1,2,1)]),(6,[(3,0,3),(1,1,2)]),(2,[(3,0,3)]),(6,[(3,0,3),(2,1,2)]),(7,[(3,0,3),(2,2,1)]),(7,[(3,0,3)]),(2,[(3,0,3),(1,1,2)]),(3,[(3,0,3),(1,2,1)]),(6,[(3,0,3)]),(2,[(3,0,3),(2,1,2)]),(3,[(3,0,3),(2,2,1)]),(2,[(3,0,3),(1,2,3)]),(3,[(3,0,3),(1,1,3)]),(2,[(3,0,3),(3,2,3)]),(3,[(3,0,3),(3,1,3)]),(2,[(1,2,3),(3,0,4)]),(3,[(1,1,3),(3,0,4)]),(2,[(1,2,3),(3,2,3)]),(3,[(1,1,3),(3,1,3)]),(2,[(3,2,3),(1,4,0)]),(3,[(3,1,3),(1,4,0)]),(2,[(1,0,2)]),(3,[(1,0,1)]),(7,[(1,0,1)]),(6,[(1,0,2)]),(2,[]),(3,[]),(6,[]),(7,[]),(3,[(1,1,3)]),(2,[(1,2,3)]),(7,[(1,1,3)]),(6,[(1,2,3)]),(3,[(3,1,3)]),(2,[(3,2,3)]),(7,[(3,1,3)]),(6,[(3,2,3)])]
def s33_t:Tb:=(s33_C.map (mC true s33_Z),[],[[]],[3,5,8,9,10,11,12,13,14,15,17,18,19,20,21,23,25,27,29,31],[0,1,2,4,6,7,16,22,24,26,28,30])
set_option maxHeartbeats 0 in
theorem s33_tp:TP true s33_R s33_T s33_t:=mTP (cG s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM:List Nat:=[8,32,256,512,1024,2048,4096,8192,16384,32768,131072,262144,524288,1048576,2097152,8388608,33554432,134217728,536870912,2147483648]
def s33_QM:List Nat:=[1,2,4,16,64,128,65536,4194304,16777216,67108864,268435456,1073741824]
def s33_C16:=t16 s33_t.cuts
def s33_K16:=t16 (s33_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s33_cfg:DC true s33_R s33_T s33_E s33_t 114 114 4095 20 12 4096 (oL [281543712968705,281543712968705,281543712968705,281543712968705]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s33_PM s33_QM s33_C16 s33_K16:=mDC s33_B s33_tp (by decide +kernel)
def s33_P:List (List Nat):=[[0,7,1,4,27,10,13,6,21,25,32,15,16,5,102,103],[104,76,79,82,105,43,48,120,53,58,17,28,114,117,119,85],[29,46,47,51,52,56,57,61,62,71,77,78,106,107,2,3],[11,12,18,19,20,23,24,115,49,50,118,54,55,121,122,59],[60,140,110,111,8,9,44,45,116,98,99,108,109,30,31,33],[34,35,36,37,38,39,40,41,42,67,68,69,70,72,73,74],[75,80,81,83,84,86,87,88,89,90,91,92,93,94,95,96],[97,125,126,129,130,133,134,135,136,137,138,112,113,14,22,26],[63,64,65,66,100,101,123,124,127,128,131,132,139,141]]
def s33_d_6:List (List Nat):=[[yJ,y0,y3,yk,yg],[y1,y3,y2,y3j,y4],[y1,y3,y2,y3k,y4],[y1,y1B,y0g,y2,y4],[y01,y1,y1B,y2,y4],[y1C,y1,y0g,y2,y4],[y01,y1C,y1,y2,y4],[y1,y0,y2,y20,y4],[y1,y0,y2,y1s,y4]]
set_option maxHeartbeats 0 in
theorem s33_l_6:LN true s33_T 6 s33_d_6:=lSF (nl:=0) (nx:=[]) (dH s33_P 154 14 [0xed2d3d4d3d40e1d3d4d3d40e13e10e3b27b27b2e27b27b27b27b21e1b2f09f0af09f0a7f0af097b211b211b211b27175b271ef40d5d6d5d6d5d6d5d61e966f4,0x260ef00b0e11e30e11e30e9b1e0b01e30ed1e30e9bfe11e30ed1e30e5d7e0bf0e11e30e51e30ef001ef40d8d9d8d9d8d9d8d91e988f43b11ef40dadbdadbdadb,0xdadb1e999f44b0]) s33_cfg (LN0 true s33_T 5) rfl rfl (by decide +kernel)
def s33_x_6:=t16 s33_d_6
theorem s33_n_6:9=s33_d_6.length:=rfl
def s33_d_7:List (List Nat):=[[yJ,y0,y3,y2,yk,y4],[y1,y0,y3,yk,y4,yg],[y1,y0,y3,y2,y2b,y4],[y1,y0,y3,y2,y4,y22],[y23,y1,y0,y3,y2,y4],[y3l,y1,y0,y3,y2,y4],[yJ,y0,y3,y2,y4,yl],[y1,y3,y2,ye,y4,yl],[yy,y1,y3,y2,y4,yl],[y1,y1B,y3,y2,y4,yl],[y1C,y1,y3,y2,y4,yl],[y1,y0,y2,yd,y4,yl],[y7,y1,y0,y2,y4,yl],[y1,y0,y0g,y2,y4,yl],[y01,y1,y0,y2,y4,yl],[y1,y0,y3,y2,yl,yg],[yL,y1,y0,y3,y2,yl],[y1v,y1,y0,y3,y2,y4],[y1,y0,y3,y2,y3m,y4],[yJ,y1,y3,y2,ye,y4],[yy,yJ,y1,y3,y2,y4],[yJ,y1,y0,y2,yd,y4],[y7,yJ,y1,y0,y2,y4],[yJ,y1,y0,y3,y2,yg],[yL,yJ,y1,y0,y3,y2],[y0f,y1,y0,y3,y2,y4],[yL,y1,y0,y3,y4,yg],[y1,y3n,y0,y3,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_7:LN true s33_T 7 s33_d_7:=lSF (nl:=9) (nx:=s33_x_6) (dH s33_P 1316 83 [0xec20e540e0c0c5c0c521e120e521e120e630e010c10efd0c10030e2f12f13f12f130e53e10e53e10e73a0e420ef80f14f15f14f152e30e050506060e32e30e0,0xb1080b0090e620a020e220efb0f16f17f16f1721e120e26060e250521e120e2b0090e2b1080e210e640e320e020e020e020e020e020ef70f18f19f18f192e30e,0x12e30e320e650e060e0b10e0b00030ef10f1af1bf1af1b21e120e121e120efa05f1cf1df1cf1d1e30e71e30e930e510e027272e272722ba227171121e125e17f,0xbf0c71f0c1c671711f0b1c7115211271227122117557151dc717115152e11126e11516e116161e261f0d21212e3bb221e221e12dddeddde1dd1c81e2de1c921,0x1211221122112e00ef406e11e30e25051e30e2b00c20e2b10df0030e110e210e45e11e30e25060ef001e30e2bf0c30e2d70bc0030e110e210e021212e212122b,0xd221e221e128b1b18f00f01f00f011f001ca1e2f011cb118211211221122118b18b1181f021e2b1182e1112b09b09181b09b091b0191e291f0321212e3be221e,0x221e12f04f05f04f051f041cc1e2f051cd211211221122112e00ef40b099b01e30e2f450c20e2f460c31e30e28080030e110e210e4b18b181e30e28090ef001e,0x30e2f470df0e2f480bc0030e110e210e02020202020020e033223a02203f1ef1ff1ef1f21e1233003e321e1233003e3223002330e03e04022020ed30ef00f20f,0x21f20f2121e120e321e120e420e1220e12211661e1551e1b091e1b18110e23322002020202020020e0ce0e01f22f23f22f2321e12033021e1203300332302020,0x20202002002200220e3f24f25f24f2521e12313e21033021e12313e210330e3320e1332200711711f0b711f0c221171227115711b62e17272212122727227122,0xba21e12b6c5c5b67cfd0711b62112717c5b671e0b716112112c0b7c0b71b61c0b7c0b71e3de1e0dd221e12e3121221212e01122bb21e12f26f27f26f2721121e,0x5f011e0f00221e1221e0b11e0b82e11212212122121221122bd21e12b8cfcfb8f28f29f28f2911b8211211b8cfb8cf1e0c41b0112112d0c4d0c41b81d0c4d0c4,0x1e3f051e0f04221e12e3121221212e01122be21e12f2af2bf2af2b211211033030303030023002e302020202001c1230022032230f2cf2df2cf2d21e123e121e,0x123e10e440ef4030ef00240e910f2ef2ff2ef2f21e1221e120e330e030e030e030e030e020ef2030e4f30f31f30f3121e120e121e120ef90350ef00f32f33f32,0xf330e13e10e13e10030ec10e6660e1550e1b090e1b180e020e010e7f34f35f34f3521e120e121e120e7]) s33_cfg s33_l_6 s33_n_6 rfl (by decide +kernel)
def s33_x_7:=t16 s33_d_7
theorem s33_n_7:28=s33_d_7.length:=rfl
def s33_d_8:List (List Nat):=[[y1,y0,y3,y2,yk,y4],[y1,y0,y3,y2,y4,yl],[yJ,y1,y0,y3,y2,y4],[y1,y3,y2,ye,y4],[yy,y1,y3,y2,y4],[y1,y0,y2,yd,y4],[y7,y1,y0,y2,y4],[y1,y0,y3,y2,y4,yg],[yL,y1,y0,y3,y2,y4]]
set_option maxHeartbeats 0 in
theorem s33_l_8:LN true s33_T 8 s33_d_8:=lSF (nl:=28) (nx:=s33_x_7) (dH s33_P 517 6 [0x202020202442a040440a0e0c1f0ef0ff0ef0f24e12260506250f0ff0e024e12290809280f49f4a024a04dc2400f0d0c20df0c33030303030300aa0a0bc0abc65,0x6515f026f031033066f4bb3050655f4cb418f369f371033099f4db5080988f4eb903f3830f39140c2041f4f0aa0bca0635053609380839043f500c3340aa3030,0x303030c13a00a0bc0aab7b6b7b61b6f3ab7f3b103301b8f3cc4f3d1033003f3e30f3fbac7bac64e1ba55b4baf02baf3a4e3c655c7c6c7c6c744b34e1b45b456b,0x36bb6c96c84b346b36b3bbc9bbc84e1bbf03bbf3b4e3c8c9c8c94e1bdcbbdca4e1bd88b9bdf36bdf3c4e3ca88cbcacbcacb44b54e1b98b989b59be9cd9cc4b54,0x9b59b5becdbecc4e1bef37bef3d4e3cccdcccd4e13d13d23f103f1134dc34433f3833f3e3a3c23a3f51d2d1d2d14e3d233d1d263536d154e3f1133f10f119383,0x9f1084e0344f0644f063440a0f520c30a06f07505f08609f40808f4194f064044ce0ce0ce0ce04040e0f3900f3ff08f07f08f074e30f07f0804e30f40f410044,15754464]) s33_cfg s33_l_7 s33_n_7 rfl (by decide +kernel)
def s33_x_8:=t16 s33_d_8
theorem s33_n_8:9=s33_d_8.length:=rfl
def s33_d_9:List (List Nat):=[[y1,y0,y3,y2,y4]]
set_option maxHeartbeats 0 in
theorem s33_l_9:LN true s33_T 9 s33_d_9:=lSF (nl:=9) (nx:=s33_x_8) (dH s33_P 44 76 [0xab4ab3ab9ab54c1a4adcaf0db3b4b3b44b4c2b3df4b3b4b3b44b9c3b5bc4b5b9b5b94f024f03]) s33_cfg s33_l_8 s33_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_L:Lw true s33_R s33_T 10:=lSr s33_B s33_l_9 (by decide +kernel)

def s34_T:=0xaabeffbeaabeffbe
def s34_R:List Nat:=[0,1,2,3,4]
def s34_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s34_B:bOK s34_T s34_R s34_E=true:=by decide +kernel
def s34_Z:List SD:=[(21845,4,[3,1,2],false),(286331153,3,[2,3,4],false),(1145324612,3,[4,2,3],true),(255,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem s34_Z_ok:∀ s∈s34_Z,SP true s34_R s34_T s:=zC (mS (w:=0) s34_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=0) s34_B s5_B s5_L (by decide +kernel)) (zC (mS (w:=2) s34_B s19_B s19_L (by decide +kernel)) (zC (mS (w:=0) s34_B s0_B s0_L (by decide +kernel)) (zN))))
def s34_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s34_t:Tb:=(s34_C.map (mC true s34_Z),[],[[]],[1,2,3,4,5,7,8,9,10,11,12,13,14,15,17,18,19,20,21,23,25,27,29,31],[0,6,16,22,24,26,28,30])
set_option maxHeartbeats 0 in
theorem s34_tp:TP true s34_R s34_T s34_t:=mTP (cG s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM:List Nat:=[2,4,8,16,32,128,256,512,1024,2048,4096,8192,16384,32768,131072,262144,524288,1048576,2097152,8388608,33554432,134217728,536870912,2147483648]
def s34_QM:List Nat:=[1,64,65536,4194304,16777216,67108864,268435456,1073741824]
def s34_C16:=t16 s34_t.cuts
def s34_K16:=t16 (s34_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s34_cfg:DC true s34_R s34_T s34_E s34_t 4 4 255 24 8 256 (oL [72340172838076673,4521260802379792,72340172838076673,16]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) s34_PM s34_QM s34_C16 s34_K16:=mDC s34_B s34_tp (by decide +kernel)
def s34_P:List (List Nat):=[[0,3,1,2]]
def s34_d_6:List (List Nat):=[[y1,y0,y3,y2,y4]]
set_option maxHeartbeats 0 in
theorem s34_l_6:LN true s34_T 6 s34_d_6:=lSF (nl:=0) (nx:=[]) (dH s34_P 20 26 [0xef6023232312130e11e30e510]) s34_cfg (LN0 true s34_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_L:Lw true s34_R s34_T 7:=lSr s34_B s34_l_6 (by decide +kernel)

def s35_T:=0x8aec8aec8aec8aec
def s35_R:List Nat:=[0,1,2,3]
def s35_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s35_B:bOK s35_T s35_R s35_E=true:=by decide +kernel
def s35_Z:List SD:=[(13107,4,[0,2,3],false),(43690,4,[1,2,3],false),(3855,3,[0,1,3],false),(61680,4,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem s35_Z_ok:∀ s∈s35_Z,SP true s35_R s35_T s:=zC (mS (w:=0) s35_B s11_B s11_L (by decide +kernel)) (zC (mS (w:=1) s35_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=0) s35_B s19_B s19_L (by decide +kernel)) (zC (mS (w:=4) s35_B s6_B s6_L (by decide +kernel)) (zN))))
def s35_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,0,1),(0,0,2)]),(1,[(3,0,1),(1,0,2)]),(1,[(1,1,0),(3,0,2)]),(0,[(2,0,2),(3,1,0)]),(0,[(2,0,1)]),(1,[(1,0,1)]),(2,[]),(1,[(3,0,1)]),(0,[(0,0,1)]),(3,[]),(0,[(0,0,2)]),(1,[(1,0,2)]),(1,[(3,0,2)]),(0,[(2,0,2)]),(1,[]),(0,[])]
def s35_t:Tb:=(s35_C.map (mC true s35_Z),[],[[]],[2,3,5,6,7,9,11,15],[0,1,4,8,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s35_tp:TP true s35_R s35_T s35_t:=mTP (cG s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM:List Nat:=[4,8,32,64,128,512,2048,32768]
def s35_QM:List Nat:=[1,2,16,256,1024,4096,8192,16384]
def s35_C16:=t16 s35_t.cuts
def s35_K16:=t16 (s35_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s35_cfg:DC true s35_R s35_T s35_E s35_t 16 16 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) s35_PM s35_QM s35_C16 s35_K16:=mDC s35_B s35_tp (by decide +kernel)
def s35_P:List (List Nat):=[[6,9,4,5,14,15,7,8,17,16,19,21,0,1,23,24],[28,10,11,20,25,26,27,34,35,39,57,18,22,12,29,30],[13,32,33,31,37,38,41,42,44,45,50,55,2,3,36,40],[43,46,47,48,49,51,52,53,54,56,58,59,60,61,62]]
def s35_d_3:List (List Nat):=[[y0M,yx,y0,y2],[y0M,y1,y2,ye],[y1,y2c,y3,y2],[yx,y0,y0v,y2],[yh,y1,y0v,y2],[yw,yx,y0,y19],[yw,y1,y2c,y2],[y14,yw,yx,y0],[yw,y1A,y0,y2],[y1,y1e,y2,ye],[yz,y0n,y0,y2],[y9,y1,y2d,y2],[y2e,yx,y0,y2],[y1,y1z,yb,y2],[yP,y0w,y0,y2],[y2f,y0,y3,y2],[y0w,y1,y2,ye],[y9,y2f,y0,y2],[y9,y1,yD,ye],[y9,y1,y00,ye]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_3:LN true s35_T 3 s35_d_3:=lSF (nl:=0) (nx:=[]) (dH s35_P 8 16 [0xb1b2b1d1b1d2b2b2]) s35_cfg (LN0 true s35_T 2) rfl rfl (by decide +kernel)
def s35_x_3:=t16 s35_d_3
theorem s35_n_3:20=s35_d_3.length:=rfl
def s35_d_4:List (List Nat):=[[y0M,yF,y1,y0,y2],[y0M,y1,y0,y2],[y3o,yF,y1,y0,y2],[y3p,y1,y0,y3,y2],[y1,y0,y3,y2,y28],[y29,y1,y0,y3,y2],[y1,y0,y3q,y3,y2],[yF,yx,y0,y3,y2],[yF,y1,y3,y2,ye],[y1,y0,y0v,y3,y2],[y1,y0,y3,y2,y19],[y14,y1,y0,y3,y2],[yw,yx,y0,y3,y2],[yw,y1,y0,y0v,y2],[y1,y0,y0v,y2],[yw,y1,y0,y2,y19],[y14,yw,y1,y0,y2],[yw,yx,y0,y2],[yw,y1,y0,y2,ye],[yh,yw,y1,y0,y2],[y1,y0,y1e,y2],[yz,y1,y0,y2,ye],[yz,yh,y1,y0,y2],[yP,yx,y0,y3,y2],[y1,y0,y2d,y3,y2],[yx,y1,y0,yb,y2],[y9,yx,y1,y0,y2],[y1,y0,y1z,y3,y2],[yP,y1,y0,yb,y2],[yP,y9,y1,y0,y2],[y2e,y1,y0,y2],[y0w,y1,y0,y3,y2],[y1,y0,y3,y2,yD],[y1,y0,y00,y3,y2],[y9,y1,y3,y2,ye],[y9,y0w,y1,y0,y2],[y0w,y1,y0,y2],[y9,y1,y0,y2,yD],[y9,y1,y0,y00,y2],[y9,y1,y2,ye],[y1A,y1,y0,y3,y2],[yh,y1,y3,y2,ye],[y0n,y1,y0,y3,y2],[y1m,y1,y0,y3,y2],[y1,y0,y3,y05,y2],[y2a,y1,y0,y3,y2],[y1,y0,y0P,y3,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_4:LN true s35_T 4 s35_d_4:=lSF (nl:=20) (nx:=s35_x_3) (dH s35_P 159 75 [0x2230203968707620131029b683b7032103c02301103e02a3007b80b01313c170b311a9b0b333b1b18b7b43b8c2262021b92b93ba2bb3b59bb2b6c33c32c4c512,0x3037b53220c8302120110e02e16c4c620c76bc12012bd8c6bcbd11b2b22e0b422ba20022002]) s35_cfg s35_l_3 s35_n_3 rfl (by decide +kernel)
def s35_x_4:=t16 s35_d_4
theorem s35_n_4:47=s35_d_4.length:=rfl
def s35_d_5:List (List Nat):=[[yF,y1,y0,y3,y2],[yw,y1,y0,y3,y2],[yw,y1,y0,y2],[yz,y1,y0,y2],[yx,y1,y0,y3,y2],[yP,y1,y0,y3,y2],[y1,y0,yb,y2],[y9,y1,y0,y3,y2],[y9,y1,y0,y2],[y1,y0,y3,y2,ye],[yh,y1,y0,y3,y2],[y1,y0,yi,y3,y2],[y7,y1,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s35_l_5:LN true s35_T 5 s35_d_5:=lSF (nl:=47) (nx:=s35_x_4) (dH s35_P 311 15 [0x22339081c0110ab8b0c1233244b3455b45012b902330ba0bb301013b5401700101e10c3c40870c80c673434c734347bc7bd11421d31121e1234243432c92cabe,0x42d4a20110334b34b5c74434be3cbccb6b6be42d5b0201103344be334cdcec5c523521d63113cb3cd315125251e1033d701220d80d90610210120cf501010860,0xdadb1e00dc0dd2652cc6ce625d025e0b4bcc9b7b7de3b035e0cfd0252bf5bf010122a33dfbf5011022bdcac2c2552bf2503f003012f012010e11010e033f022f,0x3020e010110e11]) s35_cfg s35_l_4 s35_n_4 rfl (by decide +kernel)
def s35_x_5:=t16 s35_d_5
theorem s35_n_5:13=s35_d_5.length:=rfl
def s35_d_6:List (List Nat):=[[y1,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s35_l_6:LN true s35_T 6 s35_d_6:=lSF (nl:=13) (nx:=s35_x_5) (dH s35_P 28 38 [0x54948c011a4b84b0451c11b3b45b95babb1b51]) s35_cfg s35_l_5 s35_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_L:Lw true s35_R s35_T 7:=lSr s35_B s35_l_6 (by decide +kernel)

def s36_T:=0xbceebceebceebcee
def s36_R:List Nat:=[0,1,2,3]
def s36_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s36_B:bOK s36_T s36_R s36_E=true:=by decide +kernel
def s36_Z:List SD:=[(65280,4,[0,1,2],false),(21845,4,[1,2,3],false),(61680,4,[0,1,3],false),(50115,4,[0,1,3],false),(13107,3,[2,0,3],false)]
set_option maxHeartbeats 0 in
theorem s36_Z_ok:∀ s∈s36_Z,SP true s36_R s36_T s:=zC (mS (w:=8) s36_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=0) s36_B s15_B s15_L (by decide +kernel)) (zC (mS (w:=4) s36_B s0_B s0_L (by decide +kernel)) (zC (mEq (src:=1) (dst:=2) s36_B s6_B s6_L (by decide +kernel)) (zC (mS (w:=0) s36_B s19_B s19_L (by decide +kernel)) (zN)))))
def s36_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(0,1,2)]),(2,[]),(2,[(1,0,1)]),(0,[(3,0,1)]),(2,[(3,0,2)]),(1,[(3,1,2)]),(3,[]),(4,[]),(2,[(1,0,2)]),(1,[]),(2,[(3,0,1)]),(0,[(3,0,2)])]
def s36_t:Tb:=(s36_C.map (mC true s36_Z),[],[[]],[1,2,3,5,6,7,10,11,12,13,15],[0,4,8,9,14])
set_option maxHeartbeats 0 in
theorem s36_tp:TP true s36_R s36_T s36_t:=mTP (cG s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM:List Nat:=[2,4,8,32,64,128,1024,2048,4096,8192,32768]
def s36_QM:List Nat:=[1,16,256,512,16384]
def s36_C16:=t16 s36_t.cuts
def s36_K16:=t16 (s36_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s36_cfg:DC true s36_R s36_T s36_E s36_t 13 13 31 11 5 32 0x4210842108421 0x7fffffffffffff s36_PM s36_QM s36_C16 s36_K16:=mDC s36_B s36_tp (by decide +kernel)
def s36_P:List (List Nat):=[[0,2,1,8,7,10,4,13,5,19,14,15,21,16,18,22],[17,20,23,24,25,26,28,3,6,27,9,29,30,31,34,35],[38,41,49,50,11,12,32,33,36,37,39,40,42,43,44,45],[46,47,48,51,52,53,54,55,56,57,58]]
def s36_d_2:List (List Nat):=[[yh,y2g,yi]]
set_option maxHeartbeats 0 in
theorem s36_l_2:LN true s36_T 2 s36_d_2:=lSF (nl:=0) (nx:=[]) (dH s36_P 0 0 []) s36_cfg (LN0 true s36_T 1) rfl rfl (by decide +kernel)
def s36_x_2:=t16 s36_d_2
theorem s36_n_2:1=s36_d_2.length:=rfl
def s36_d_3:List (List Nat):=[[yh,ya,yc,y3],[yq,ya,y0,yc],[yh,y1,yc,yi],[y1,y0,y0i,yi],[y1,y0s,y0,yi],[yh,y6,y1,yi],[y1,y0E,y0,yi],[y3r,y0,y3,y2],[y17,y1,y0,yi],[y1,y0,y00,yi],[yh,yG,y0,yi],[yh,y0n,y0,yi],[yh,y1,yi,y05],[y2h,yh,y1,yi],[y1,y2i,y05,y2],[y2g,y0,yi,y2],[y1O,y0,yi,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_3:LN true s36_T 3 s36_d_3:=lSF (nl:=1) (nx:=s36_x_2) (dH s36_P 5 6 [188535]) s36_cfg s36_l_2 s36_n_2 rfl (by decide +kernel)
def s36_x_3:=t16 s36_d_3
theorem s36_n_3:17=s36_d_3.length:=rfl
def s36_d_4:List (List Nat):=[[yj,y0,yc,y3,y2],[ya,y0,yc,y3,y2],[y1,yt,yc,y3,y2],[yh,y1,yc,y3,y2],[y1,y0,y0B,y3,y2],[y1,y0,y0i,y3,y2],[y0C,y1,y0,y3,y2],[y1,y0,yc,yi,y2],[yq,y1,y0,yc,y2],[y1,y0X,y0,y3,y2],[y1,y0s,y0,y3,y2],[yh,y6,y1,y3,y2],[y6,y1,y0,yi,y2],[yq,y6,y1,y0,y2],[y1,y0,y09,y3,y2],[y0D,y1,y0,y3,y2],[y1,y0E,y0,y3,y2],[y9,yj,y1,y0,y2],[yj,y1,y0,yi,y2],[y1,y0,yM,y3,y2],[y0F,y1,y0,y3,y2],[yh,ya,y1,y0,y3],[yq,ya,y1,y0],[y1,y0,y0Y,y3,y2],[y17,y1,y0,y3,y2],[y1,yo,y0,yi,y2],[y1,yH,y0,y3,y2],[y1,y0,y00,y3,y2],[y9,y1,y0,yi,y2],[y1,y0,y12,y3,y2],[y0x,y1,y0,y3,y2],[yh,yG,y0,y3,y2],[y1,yG,y0,y3,y2],[yG,y0,y3,y2],[yh,y0n,y0,y3,y2],[y1,y0k,y0,y3,y2],[yh,y1,y0,yi,y3],[yh,y1,y0,yi],[y1,y0,y3,y0r,y2],[y1,y0,y3,y05,y2],[y1,y0,yi,y0r,y2],[y0D,y1,y0,yi,y2],[y1,y2i,y0,yi,y2],[y1,y0,yi,y05,y2],[y2h,y1,y0,yi,y2],[y10,y1,y0,yi,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_4:LN true s36_T 4 s36_d_4:=lSF (nl:=17) (nx:=s36_x_3) (dH s36_P 104 12 [0x1bc07a07b02b262b0b20a26b526b30b52b36810920092e078e100abdb620b100b140b40b42b76e0b821132b7b8220011b0b3b9ba0bf2402bf20928b1bebeb901,0xbb201bac02b4]) s36_cfg s36_l_3 s36_n_3 rfl (by decide +kernel)
def s36_x_4:=t16 s36_d_4
theorem s36_n_4:46=s36_d_4.length:=rfl
def s36_d_5:List (List Nat):=[[y1,y0,yc,y3,y2],[y6,y1,y0,y3,y2],[yj,y1,y0,y3,y2],[ya,y1,y0,y3,y2],[y1,yo,y0,y3,y2],[y9,y1,y0,y3,y2],[y1,yt,y0,y3,y2],[yh,y1,y0,y3,y2],[y1,y0,yi,y3,y2],[y1,y0,yi,y2],[yq,y1,y0,y2]]
set_option maxHeartbeats 0 in
theorem s36_l_5:LN true s36_T 5 s36_d_5:=lSF (nl:=46) (nx:=s36_x_4) (dH s36_P 242 64 [0x2323e0575a22bcbcb0b2b5114b3009b6b13522311b4300b7232366c933b8b9ba113be4322bb00c0752121ca51c1c21003cb93bb11cc20a520e1c30080c42cd23,0x1141300ce1e04c512cf421141400d01c141e0c612d123b0300311d230e13002d3d4d59d62500411d730b2b80c330e0c70c8002d82bb212c2203d934c511c60c7,0x10e11012b62b92da2db020e1dcdddedf0e2c80101e7010bdb1bdba0e2c40e1]) s36_cfg s36_l_4 s36_n_4 rfl (by decide +kernel)
def s36_x_5:=t16 s36_d_5
theorem s36_n_5:11=s36_d_5.length:=rfl
def s36_d_6:List (List Nat):=[[y1,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s36_l_6:LN true s36_T 6 s36_d_6:=lSF (nl:=11) (nx:=s36_x_5) (dH s36_P 26 34 [0x575a511b0500b2b511b3900b6b1b4001b7]) s36_cfg s36_l_5 s36_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_L:Lw true s36_R s36_T 7:=lSr s36_B s36_l_6 (by decide +kernel)

def s37_T:=0xabceeeecabceeeec
def s37_R:List Nat:=[0,1,2,3,4]
def s37_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s37_B:bOK s37_T s37_R s37_E=true:=by decide +kernel
def s37_Z:List SD:=[(11141290,4,[1,2,4],false),(858993459,7,[0,3,4,2],false),(252645135,7,[0,1,3,4],false),(4294901760,7,[0,1,2,3],false),(3425946675,7,[0,1,2,4],false),(2779096485,7,[0,1,3,4],false)]
set_option maxHeartbeats 0 in
theorem s37_Z_ok:∀ s∈s37_Z,SP true s37_R s37_T s:=zC (mS (w:=1) s37_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=0) s37_B s31_B s31_L (by decide +kernel)) (zC (mS (w:=0) s37_B s18_B s18_L (by decide +kernel)) (zC (mS (w:=16) s37_B s22_B s22_L (by decide +kernel)) (zC (mEq (src:=1) (dst:=3) s37_B s35_B s35_L (by decide +kernel)) (zC (mEq (src:=0) (dst:=2) s37_B s36_B s36_L (by decide +kernel)) (zN))))))
def s37_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(0,0,1),(3,4,2)]),(2,[(0,0,2),(3,4,3)]),(1,[(1,0,1),(3,3,4)]),(3,[(1,0,3),(3,2,4)]),(1,[(1,0,1),(0,4,2)]),(2,[(1,0,2),(0,4,3)]),(1,[(0,0,1)]),(4,[]),(2,[(0,0,2)]),(5,[]),(3,[]),(3,[(0,0,3)]),(1,[(1,0,1)]),(2,[(1,0,2)]),(3,[(1,0,3)]),(1,[(2,0,1)]),(3,[(2,0,3)]),(2,[(3,0,2)]),(3,[(3,0,3)]),(1,[(3,0,1)]),(1,[]),(2,[])]
def s37_t:Tb:=(s37_C.map (mC true s37_Z),[],[[]],[2,3,5,6,7,9,10,11,13,14,15,17,18,19,22,23,24,25,27,29,31],[0,1,4,8,12,16,20,21,26,28,30])
set_option maxHeartbeats 0 in
theorem s37_tp:TP true s37_R s37_T s37_t:=mTP (cG s37_Z_ok (by decide +kernel)) (by decide +kernel)
def s37_PM:List Nat:=[4,8,32,64,128,512,1024,2048,8192,16384,32768,131072,262144,524288,4194304,8388608,16777216,33554432,134217728,536870912,2147483648]
def s37_QM:List Nat:=[1,2,16,256,4096,65536,1048576,2097152,67108864,268435456,1073741824]
def s37_C16:=t16 s37_t.cuts
def s37_K16:=t16 (s37_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s37_cfg:DC true s37_R s37_T s37_E s37_t 23 23 2047 21 11 2048 (oL [0x80100200400801,0x4008010020040,72092795598278658,1100048760960]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffffff]) s37_PM s37_QM s37_C16 s37_K16:=mDC s37_B s37_tp (by decide +kernel)
def s37_P:List (List Nat):=[[0,1,7,3,11,9,2,4,5,16,18,6,13,17,21,19],[8,10,20,22,12,23,14,24,25,15,26]]
def s37_d_6:List (List Nat):=[[y3s,y1,y0,y3,y2],[y0j,y1,y0,y2,y4],[y1,y0,y3,y2,y2b]]
set_option maxHeartbeats 0 in
theorem s37_l_6:LN true s37_T 6 s37_d_6:=lSF (nl:=0) (nx:=[]) (dH s37_P 42 64 [0xe11e16e10e510e61e30e93e30e17e10ed3e10ef408e30080e08e10e1b0e10e1]) s37_cfg (LN0 true s37_T 5) rfl rfl (by decide +kernel)
def s37_x_6:=t16 s37_d_6
theorem s37_n_6:3=s37_d_6.length:=rfl
def s37_d_7:List (List Nat):=[[yx,y1,y0,y3,y2,y4],[y1,y0,y3,y2,yk,y4],[yP,y1,y0,y3,y2,y4],[ya,y1,y0,y3,y2,y4]]
set_option maxHeartbeats 0 in
theorem s37_l_7:LN true s37_T 7 s37_d_7:=lSF (nl:=3) (nx:=s37_x_6) (dH s37_P 167 116 [0xe42b50e1120e15b60e1650e4740e1b9ba0e120ed1221620e112120e165650e2b90ef403b1b13b0b100b10e110e2b1373b10e26050e2bb0bcb077bb0e6bebd0e,0x1740e310e090e060e0b60e3b20e070ef309e30e19e10e1b2e10e2b20e3b50e010e0a0e060e370e0b40e1b70edaab7ae000b70e0b4e10e1ae10e1]) s37_cfg s37_l_6 s37_n_6 rfl (by decide +kernel)
def s37_x_7:=t16 s37_d_7
theorem s37_n_7:4=s37_d_7.length:=rfl
def s37_d_8:List (List Nat):=[[y1,y0,y3,y2,y4]]
set_option maxHeartbeats 0 in
theorem s37_l_8:LN true s37_T 8 s37_d_8:=lSF (nl:=4) (nx:=s37_x_7) (dH s37_P 37 54 [0x2b3b325b8b65babcbdbf4e12b3b325b32b32b524245b85b85454e2]) s37_cfg s37_l_7 s37_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_L:Lw true s37_R s37_T 9:=lSr s37_B s37_l_8 (by decide +kernel)

def s38_T:=0x6f206f206f206f2
def s38_R:List Nat:=[0,1,2,3]
def s38_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s38_B:bOK s38_T s38_R s38_E=true:=by decide +kernel
def s38_Z:List SD:=[(21845,4,[1,2,3],false),(43690,3,[3,1,2],true),(13107,3,[0,2,3],false),(65280,4,[0,1,2],false),(3855,4,[3,0,1],false),(52428,4,[2,0,3],false)]
set_option maxHeartbeats 0 in
theorem s38_Z_ok:∀ s∈s38_Z,SP true s38_R s38_T s:=zC (mS (w:=0) s38_B s10_B s10_L (by decide +kernel)) (zC (mS (w:=1) s38_B s19_B s19_L (by decide +kernel)) (zC (mS (w:=0) s38_B s5_B s5_L (by decide +kernel)) (zC (mS (w:=8) s38_B s9_B s9_L (by decide +kernel)) (zC (mS (w:=0) s38_B s10_B s10_L (by decide +kernel)) (zC (mS (w:=2) s38_B s8_B s8_L (by decide +kernel)) (zN))))))
def s38_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,0,1),(0,3,2)]),(0,[(1,0,1)]),(1,[]),(2,[]),(3,[]),(0,[(3,0,2)]),(4,[]),(4,[(0,2,0)]),(0,[]),(5,[]),(5,[(1,1,0)]),(3,[(1,0,2)]),(5,[(2,1,0)]),(3,[(2,0,2)]),(4,[(3,1,0)]),(3,[(1,1,2)]),(0,[(2,0,1)]),(3,[(2,1,2)])]
def s38_t:Tb:=(s38_C.map (mC true s38_Z),[],[[]],[1,4,5,6,7,9,10],[0,2,3,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s38_tp:TP true s38_R s38_T s38_t:=mTP (cG s38_Z_ok (by decide +kernel)) (by decide +kernel)
def s38_PM:List Nat:=[2,16,32,64,128,512,1024]
def s38_QM:List Nat:=[1,4,8,256,2048,4096,8192,16384,32768]
def s38_C16:=t16 s38_t.cuts
def s38_K16:=t16 (s38_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s38_cfg:DC true s38_R s38_T s38_E s38_t 18 18 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) s38_PM s38_QM s38_C16 s38_K16:=mDC s38_B s38_tp (by decide +kernel)
def s38_P:List (List Nat):=[[6,2,3,1,9,4,8,19,20,18,10,22,24,26,27,16],[7,21,11,23,12,25,17,0,5,13,14,15,28,29,30,31]]
def s38_d_3:List (List Nat):=[[y1,y0,y3,y2j],[y0,yf,yX,y2],[ym,y1,y04,y2]]
set_option maxHeartbeats 0 in
theorem s38_l_3:LN true s38_T 3 s38_d_3:=lSF (nl:=0) (nx:=[]) (dH s38_P 1 2 [188]) s38_cfg (LN0 true s38_T 2) rfl rfl (by decide +kernel)
def s38_x_3:=t16 s38_d_3
theorem s38_n_3:3=s38_d_3.length:=rfl
def s38_d_4:List (List Nat):=[[y1,y0,y3,y1p,y2],[y1,y0s,y0,y3,y2],[y1,y0,y3,yW,y2],[yR,y0,y3,yf,y2],[yt,y0,y3,yf,y2],[y0,y3,yW,yf,y2],[yz,yt,y0,y3,y2],[y1,y0,y3,y04,y2],[ya,y1,y3,yb,y2],[ym,ya,y1,y3,y2],[y1,y0,y3,yY,y2],[ym,y1,y0H,y3,y2],[ym,y1,y3,yY,y2],[y1,y0,y3,yX,y2]]
set_option maxHeartbeats 0 in
theorem s38_l_4:LN true s38_T 4 s38_d_4:=lSF (nl:=3) (nx:=s38_x_3) (dH s38_P 22 24 [0x3132395bd1701383802723b5]) s38_cfg s38_l_3 s38_n_3 rfl (by decide +kernel)
def s38_x_4:=t16 s38_d_4
theorem s38_n_4:14=s38_d_4.length:=rfl
def s38_d_5:List (List Nat):=[[y6,y1,y0,y3,y2],[y1,y0,y3,yf,y2],[y0,y3,yf,y2],[yz,y0,y3,y2],[ya,y1,y0,y3,y2],[y1,y3,yb,y2],[ym,y1,y0,y3,y2],[ym,y1,y3,y2],[y1,yt,y0,y3,y2],[yq,y1,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s38_l_5:LN true s38_T 5 s38_d_5:=lSF (nl:=14) (nx:=s38_x_4) (dH s38_P 217 3 [0x1133191015173132616426161303061e061610021143381510e3b611ab0ab7a0060e1b81b7136360603663660e3b1b9beb90e11e04121ba103316163135b2b3b,0xf530030034343c03b20040e14e331132e00252c124420022042024242c22b40402bb2c30e3b4bbb4b30e1313124b0b12e0c42025422522b553113244255050e2,1504]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
def s38_x_5:=t16 s38_d_5
theorem s38_n_5:10=s38_d_5.length:=rfl
def s38_d_6:List (List Nat):=[[y1,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s38_l_6:LN true s38_T 6 s38_d_6:=lSF (nl:=10) (nx:=s38_x_5) (dH s38_P 28 35 [0x64690786b60655b004b8b1ba0b2554055b3]) s38_cfg s38_l_5 s38_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_L:Lw true s38_R s38_T 7:=lSr s38_B s38_l_6 (by decide +kernel)

def s39_T:=0x88bc88bc88bc88bc
def s39_R:List Nat:=[0,1,2,3]
def s39_E:List (Nat×Nat×Nat):=[(0,6,7),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s39_B:bOK s39_T s39_R s39_E=true:=by decide +kernel
def s39_Z:List SD:=[(21845,4,[1,2,3],false),(255,4,[0,1,2],false),(42405,4,[0,1,3],false),(61680,3,[3,1,0],true)]
set_option maxHeartbeats 0 in
theorem s39_Z_ok:∀ s∈s39_Z,SP true s39_R s39_T s:=zC (mS (w:=0) s39_B s9_B s9_L (by decide +kernel)) (zC (mS (w:=0) s39_B s2_B s2_L (by decide +kernel)) (zC (mEq (src:=0) (dst:=2) s39_B s6_B s6_L (by decide +kernel)) (zC (mS (w:=4) s39_B s5_B s5_L (by decide +kernel)) (zN))))
def s39_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(3,0,1)]),(2,[]),(3,[]),(1,[])]
def s39_t:Tb:=(s39_C.map (mC true s39_Z),[],[[]],[2,3,4,5,7,11,15],[0,1,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s39_tp:TP true s39_R s39_T s39_t:=mTP (cG s39_Z_ok (by decide +kernel)) (by decide +kernel)
def s39_PM:List Nat:=[4,8,16,32,128,2048,32768]
def s39_QM:List Nat:=[1,2,64,256,512,1024,4096,8192,16384]
def s39_C16:=t16 s39_t.cuts
def s39_K16:=t16 (s39_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s39_cfg:DC true s39_R s39_T s39_E s39_t 5 5 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) s39_PM s39_QM s39_C16 s39_K16:=mDC s39_B s39_tp (by decide +kernel)
def s39_P:List (List Nat):=[[0,1,4,3,5,2,6,7]]
def s39_d_3:List (List Nat):=[[y1,y0,y3,y0e]]
set_option maxHeartbeats 0 in
theorem s39_l_3:LN true s39_T 3 s39_d_3:=lSF (nl:=0) (nx:=[]) (dH s39_P 0 0 []) s39_cfg (LN0 true s39_T 2) rfl rfl (by decide +kernel)
def s39_x_3:=t16 s39_d_3
theorem s39_n_3:1=s39_d_3.length:=rfl
def s39_d_4:List (List Nat):=[[y6,y0,y3,y2],[y1,yo,y0,y3,y2],[y9,y1,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s39_l_4:LN true s39_T 4 s39_d_4:=lSF (nl:=1) (nx:=s39_x_3) (dH s39_P 8 8 [1130832]) s39_cfg s39_l_3 s39_n_3 rfl (by decide +kernel)
def s39_x_4:=t16 s39_d_4
theorem s39_n_4:3=s39_d_4.length:=rfl
def s39_d_5:List (List Nat):=[[y1,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s39_l_5:LN true s39_T 5 s39_d_5:=lSF (nl:=3) (nx:=s39_x_4) (dH s39_P 18 21 [0xe240e563371221132e01]) s39_cfg s39_l_4 s39_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_L:Lw true s39_R s39_T 6:=lSr s39_B s39_l_5 (by decide +kernel)

def s40_T:=0x8bf88bf88bf88bf8
def s40_R:List Nat:=[0,1,2,3]
def s40_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s40_B:bOK s40_T s40_R s40_E=true:=by decide +kernel
def s40_Z:List SD:=[(21845,4,[2,1,3],false),(43690,4,[1,2,3],false),(50115,4,[0,1,3],false),(3855,3,[0,3,1],false),(65280,3,[2,1,0],true)]
set_option maxHeartbeats 0 in
theorem s40_Z_ok:∀ s∈s40_Z,SP true s40_R s40_T s:=zC (mS (w:=0) s40_B s8_B s8_L (by decide +kernel)) (zC (mS (w:=1) s40_B s0_B s0_L (by decide +kernel)) (zC (mEq (src:=1) (dst:=2) s40_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=0) s40_B s19_B s19_L (by decide +kernel)) (zC (mS (w:=8) s40_B s5_B s5_L (by decide +kernel)) (zN)))))
def s40_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,1,0)]),(1,[]),(0,[(0,1,2)]),(2,[]),(3,[]),(0,[(3,1,2)]),(0,[]),(4,[])]
def s40_t:Tb:=(s40_C.map (mC true s40_Z),[],[[]],[3,4,5,6,7,8,9,11,15],[0,1,2,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s40_tp:TP true s40_R s40_T s40_t:=mTP (cG s40_Z_ok (by decide +kernel)) (by decide +kernel)
def s40_PM:List Nat:=[8,16,32,64,128,256,512,2048,32768]
def s40_QM:List Nat:=[1,2,4,1024,4096,8192,16384]
def s40_C16:=t16 s40_t.cuts
def s40_K16:=t16 (s40_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s40_cfg:DC true s40_R s40_T s40_E s40_t 8 8 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) s40_PM s40_QM s40_C16 s40_K16:=mDC s40_B s40_tp (by decide +kernel)
def s40_P:List (List Nat):=[[0,1,4,3,7,2,5,6,8,9,10,11]]
def s40_d_4:List (List Nat):=[[y1,y0,y3,yb,y2],[y1,yt,y0,y3,y2],[yh,y1,y0,y3,y2],[yq,y1,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s40_l_4:LN true s40_T 4 s40_d_4:=lSF (nl:=0) (nx:=[]) (dH s40_P 10 10 [355602530]) s40_cfg (LN0 true s40_T 3) rfl rfl (by decide +kernel)
def s40_x_4:=t16 s40_d_4
theorem s40_n_4:4=s40_d_4.length:=rfl
def s40_d_5:List (List Nat):=[[y1,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s40_l_5:LN true s40_T 5 s40_d_5:=lSF (nl:=4) (nx:=s40_x_4) (dH s40_P 26 27 [0x71011010101012833944a242b0]) s40_cfg s40_l_4 s40_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_L:Lw true s40_R s40_T 6:=lSr s40_B s40_l_5 (by decide +kernel)

def s41_T:=0x8efa8efa8efa8efa
def s41_R:List Nat:=[0,1,2,3]
def s41_E:List (Nat×Nat×Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s41_B:bOK s41_T s41_R s41_E=true:=by decide +kernel
def s41_Z:List SD:=[(21845,4,[1,2,3],false),(65280,4,[0,1,2],false),(52428,4,[0,2,3],false),(13107,3,[0,2,3],false),(43605,4,[1,0,2],false)]
set_option maxHeartbeats 0 in
theorem s41_Z_ok:∀ s∈s41_Z,SP true s41_R s41_T s:=zC (mS (w:=0) s41_B s10_B s10_L (by decide +kernel)) (zC (mS (w:=8) s41_B s6_B s6_L (by decide +kernel)) (zC (mS (w:=2) s41_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=0) s41_B s5_B s5_L (by decide +kernel)) (zC (mEq (src:=0) (dst:=3) s41_B s2_B s2_L (by decide +kernel)) (zN)))))
def s41_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(2,[(1,0,1)]),(0,[(3,1,0)]),(2,[(3,0,2)]),(0,[(3,0,2)]),(2,[(1,0,2)]),(0,[(0,0,2)]),(4,[]),(2,[(3,0,1)])]
def s41_t:Tb:=(s41_C.map (mC true s41_Z),[],[[]],[1,3,4,5,6,7,9,10,11,15],[0,2,8,12,13,14])
set_option maxHeartbeats 0 in
theorem s41_tp:TP true s41_R s41_T s41_t:=mTP (cG s41_Z_ok (by decide +kernel)) (by decide +kernel)
def s41_PM:List Nat:=[2,8,16,32,64,128,512,1024,2048,32768]
def s41_QM:List Nat:=[1,4,256,4096,8192,16384]
def s41_C16:=t16 s41_t.cuts
def s41_K16:=t16 (s41_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s41_cfg:DC true s41_R s41_T s41_E s41_t 12 12 63 10 6 64 0x41041041041041 0xfffffffffffffff s41_PM s41_QM s41_C16 s41_K16:=mDC s41_B s41_tp (by decide +kernel)
def s41_P:List (List Nat):=[[1,2,3,0,16,13,15,20,10,12,14,17,18,19,21,6],[22,9,48,4,7,24,26,8,23,25,11,27,28,29,30,33],[34,42,46,5,31,32,35,36,37,38,39,40,41,43,44,45],[47,49]]
def s41_d_2:List (List Nat):=[[y1,y2k,yi],[y1D,yt,yi]]
set_option maxHeartbeats 0 in
theorem s41_l_2:LN true s41_T 2 s41_d_2:=lSF (nl:=0) (nx:=[]) (dH s41_P 0 0 []) s41_cfg (LN0 true s41_T 1) rfl rfl (by decide +kernel)
def s41_x_2:=t16 s41_d_2
theorem s41_n_2:2=s41_d_2.length:=rfl
def s41_d_3:List (List Nat):=[[y1,y0,y3,y2j],[y0I,y3,yf,y2],[yh,ya,y3,yf],[ya,y0,yi,yf],[y1,yt,yi,yf],[y1,yt,y3,yW],[y3t,y1,y3,y2],[y1,y2k,y3,y2],[yj,y1,yt,yi],[y3u,y1,y3,y2],[y1,y0,yi,yX],[y1D,y0,y3,y2],[y1,yt,yi,yX],[y1D,yt,y3,y2],[y0x,y1,yt,yi]]
set_option maxHeartbeats 0 in
theorem s41_l_3:LN true s41_T 3 s41_d_3:=lSF (nl:=2) (nx:=s41_x_2) (dH s41_P 4 4 [39253]) s41_cfg s41_l_2 s41_n_2 rfl (by decide +kernel)
def s41_x_3:=t16 s41_d_3
theorem s41_n_3:15=s41_d_3.length:=rfl
def s41_d_4:List (List Nat):=[[y1,y0,y3,y1p,y2],[y1,y0X,y0,y3,y2],[y1,y0s,y0,y3,y2],[y6,y0,y3,yf,y2],[yj,y0,y3,yf,y2],[ya,y0,y3,yf,y2],[y1,yt,y3,yf,y2],[yh,y1,y3,yf,y2],[y1,y0,yi,yf,y2],[yq,y1,y0,yf,y2],[y1,y0,y3,yW,y2],[yj,y1,y09,y3,y2],[yj,y0I,y1,y3,y2],[y0I,y1,y3,y2],[y1,y0E,y0,y3,y2],[yj,y1,yt,y3,y2],[yh,yj,y1,y3,y2],[yj,y1,y0,yi,y2],[yq,yj,y1,y0,y2],[y1,y0,y3,y04,y2],[y0F,y1,y0,y3,y2],[yh,ya,y1,y3],[ya,y1,y0,yi,y3],[y1,y0,y0Y,y3,y2],[y17,y1,y0,y3,y2],[y1,y0H,y0,y3,y2],[y1,y0,y3,yY,y2],[y1,y0,y12,y3,y2],[y1,y0,y3,yX,y2],[y0x,y1,y0,y3,y2],[y1,yt,y0,yi,y3],[y1,yt,y12,y3,y2],[y1,yt,y3,yX,y2],[y0x,y1,yt,y3,y2],[y1,yt,yi,y3],[y1,y0,y3,y0r,y2],[yq,y1,y0,yi,y3],[y1,y0W,y0,y3,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s41_l_4:LN true s41_T 4 s41_d_4:=lSF (nl:=15) (nx:=s41_x_3) (dH s41_P 94 117 [0x3901021b8530a64b00a6430b02152e0b15c821b227b313372130b42b4b400ab9360220220bc0b51bd3021b512bcba10beb6102bb4711babb00321]) s41_cfg s41_l_3 s41_n_3 rfl (by decide +kernel)
def s41_x_4:=t16 s41_d_4
theorem s41_n_4:38=s41_d_4.length:=rfl
def s41_d_5:List (List Nat):=[[y6,y1,y0,y3,y2],[y1,y0,y3,yf,y2],[yj,y1,y0,y3,y2],[ya,y1,y0,y3,y2],[y1,yo,y0,y3,y2],[ym,y1,y0,y3,y2],[y1,yt,y0,y3,y2],[y1,yt,y3,y2],[yh,y1,y3,y2],[y1,y0,yi,y3,y2],[yq,y1,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s41_l_5:LN true s41_T 5 s41_d_5:=lSF (nl:=38) (nx:=s41_x_4) (dH s41_P 235 51 [0x13e02925200a3133632121363e04343b0b8b82121b1b2337b3b5008432bd1e0ba2be33800bb3433bfbfc0c1c2c30321128c98ca33b03303300b40c4c503cb321,0x221e0200cc1121213cd2321e0200ce2121e0213cf322112002d02d11021210e0101c602d2b62b6b1b6c00e12d32d40100c70e11e5010b9b2b9c10e2c40e13d53,0x87c20c52121c60c70e1b70e1b73d683211200b70b3c300b70e0]) s41_cfg s41_l_4 s41_n_4 rfl (by decide +kernel)
def s41_x_5:=t16 s41_d_5
theorem s41_n_5:11=s41_d_5.length:=rfl
def s41_d_6:List (List Nat):=[[y1,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s41_l_6:LN true s41_T 6 s41_d_6:=lSF (nl:=11) (nx:=s41_x_5) (dH s41_P 26 31 [0x3139353a303641b01b1b20017b300b5]) s41_cfg s41_l_5 s41_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_L:Lw true s41_R s41_T 7:=lSr s41_B s41_l_6 (by decide +kernel)

def s42_T:=0x9a9a9a9a9a9a9a9a
def s42_R:List Nat:=[0,1,2]
def s42_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s42_B:bOK s42_T s42_R s42_E=true:=by decide +kernel
def s42_Z:List SD:=[]
theorem s42_Z_ok:∀ s∈s42_Z,SP true s42_R s42_T s:=zN
def s42_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s42_t:Tb:=(s42_C.map (mC true s42_Z),[],[[]],[1,3,4,7],[0,2,5,6])
set_option maxHeartbeats 0 in
theorem s42_tp:TP true s42_R s42_T s42_t:=mTP (cG s42_Z_ok (by decide +kernel)) (by decide +kernel)
def s42_PM:List Nat:=[2,8,16,128]
def s42_QM:List Nat:=[1,4,32,64]
def s42_C16:=t16 s42_t.cuts
def s42_K16:=t16 (s42_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s42_cfg:DC true s42_R s42_T s42_E s42_t 0 0 15 4 4 16 4369 65535 s42_PM s42_QM s42_C16 s42_K16:=mDC s42_B s42_tp (by decide +kernel)
def s42_P:List (List Nat):=[[0,1,2,3,4]]
def s42_d_1:List (List Nat):=[[y9,y1]]
set_option maxHeartbeats 0 in
theorem s42_l_1:LN true s42_T 1 s42_d_1:=lSF (nl:=0) (nx:=[]) (dH s42_P 0 0 []) s42_cfg (LN0 true s42_T 0) rfl rfl (by decide +kernel)
def s42_x_1:=t16 s42_d_1
theorem s42_n_1:1=s42_d_1.length:=rfl
def s42_d_2:List (List Nat):=[[y1,yo,y3],[y1,y0,yb],[y9,y1,y0],[y9,y1,y3],[y9,y1]]
set_option maxHeartbeats 0 in
theorem s42_l_2:LN true s42_T 2 s42_d_2:=lSF (nl:=1) (nx:=s42_x_1) (dH s42_P 2 2 [0]) s42_cfg s42_l_1 s42_n_1 rfl (by decide +kernel)
def s42_x_2:=t16 s42_d_2
theorem s42_n_2:5=s42_d_2.length:=rfl
def s42_d_3:List (List Nat):=[[y1,y0,y3]]
set_option maxHeartbeats 0 in
theorem s42_l_3:LN true s42_T 3 s42_d_3:=lSF (nl:=5) (nx:=s42_x_2) (dH s42_P 5 5 [4660]) s42_cfg s42_l_2 s42_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_L:Lw true s42_R s42_T 4:=lSr s42_B s42_l_3 (by decide +kernel)

def s43_T:=0x9ace9ace9ace9ace
def s43_R:List Nat:=[0,1,2,3]
def s43_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s43_B:bOK s43_T s43_R s43_E=true:=by decide +kernel
def s43_Z:List SD:=[(13107,4,[3,0,2],false),(65280,4,[0,1,2],false),(21845,4,[2,1,3],false),(61680,4,[1,0,3],false)]
set_option maxHeartbeats 0 in
theorem s43_Z_ok:∀ s∈s43_Z,SP true s43_R s43_T s:=zC (mS (w:=0) s43_B s10_B s10_L (by decide +kernel)) (zC (mS (w:=8) s43_B s42_B s42_L (by decide +kernel)) (zC (mS (w:=0) s43_B s10_B s10_L (by decide +kernel)) (zC (mS (w:=4) s43_B s42_B s42_L (by decide +kernel)) (zN))))
def s43_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(3,1,2)]),(2,[]),(3,[(3,1,2)]),(0,[(3,1,0)]),(2,[(3,1,0)]),(1,[(1,1,2)]),(3,[(1,1,2)]),(3,[]),(1,[]),(0,[(1,1,0)]),(2,[(1,1,0)]),(2,[(0,0,2)]),(0,[(0,2,0)])]
def s43_t:Tb:=(s43_C.map (mC true s43_Z),[],[[]],[1,2,3,6,7,9,11,12,15],[0,4,5,8,10,13,14])
set_option maxHeartbeats 0 in
theorem s43_tp:TP true s43_R s43_T s43_t:=mTP (cG s43_Z_ok (by decide +kernel)) (by decide +kernel)
def s43_PM:List Nat:=[2,4,8,64,128,512,2048,4096,32768]
def s43_QM:List Nat:=[1,16,32,256,1024,8192,16384]
def s43_C16:=t16 s43_t.cuts
def s43_K16:=t16 (s43_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s43_cfg:DC true s43_R s43_T s43_E s43_t 14 14 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) s43_PM s43_QM s43_C16 s43_K16:=mDC s43_B s43_tp (by decide +kernel)
def s43_P:List (List Nat):=[[0,2,1,3,4,8,9,5,6,19,7,23,14,16,17,15],[21,28,18,22,24,25,26,27,20,43,29,31,32,33,34,39],[40,41,45,10,30,35,36,37,38,11,42,44,46,47,48,49],[50,51,52,12,53,13]]
def s43_d_3:List (List Nat):=[[y9,ya,yc,y2],[ya,yM,yc,y3],[y9,ya,yc,y3],[y9,ya,yc],[y9,yH,yc,y2],[y9,y1,y09,y2],[y1,y0,y3v,y3],[y1,y0,y0q],[y9,y1,yM,y2],[ya,yG,y0,y3],[ya,y0,y3,y0r],[y9,ya,y1,yM],[ya,yH,y0,y3],[y9,ya,yH,y0],[y9,y1,y05,y2],[y1,y3w,y0,y2]]
set_option maxHeartbeats 0 in
theorem s43_l_3:LN true s43_T 3 s43_d_3:=lSF (nl:=0) (nx:=[]) (dH s43_P 10 12 [2284388746019]) s43_cfg (LN0 true s43_T 2) rfl rfl (by decide +kernel)
def s43_x_3:=t16 s43_d_3
theorem s43_n_3:16=s43_d_3.length:=rfl
def s43_d_4:List (List Nat):=[[ya,y0,yc,y3,y2],[ya,y0,yc,y3],[y9,y1,yc,y3,y2],[y9,y1,yc,y2],[y1,y0,y0B,y3,y2],[y1n,y1,y0,y3,y2],[y1,y0,y0i,y3,y2],[y0C,y1,y0,y3,y2],[y1,y0,y09,y3,y2],[y0D,y1,y0,y3,y2],[y1,y0E,y0,y3,y2],[y9,yj,y1,y0,y2],[y1,y0,yb,yk],[y9,y1,y0,y3,yk],[y9,y1,y0,yk],[y1,y0,yM,y3,y2],[y0F,y1,y0,y3,y2],[ya,y1,y0,yb,y2],[y9,ya,y1,y0,y2],[yh,ya,y1,y0,y3],[ya,y1,y0,yi,y3],[ya,y1,y0,yM,y3],[y0C,ya,y1,y0,y3],[y0D,ya,y1,y0,y3],[ya,y0F,y1,y0,y3],[ya,y1,y0,yb],[y9,ya,y1,y0,y3],[y9,ya,y1,y0],[y1,yH,y0,y3,y2],[y10,y1,y0,y3,y2],[y1,y0,y00,y3,y2],[y9,y1,y0,yi,y2],[y9,y1,yH,y0,y2],[y1n,y9,y1,y0,y2],[y10,y9,y1,y0,y2],[y9,y1,y0,y00,y2],[y1,yG,y0,y3,y2],[y1,y0k,y0,y3,y2],[y1,y0,y3,y0r,y2],[y1,y0,y3,y05,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s43_l_4:LN true s43_T 4 s43_d_4:=lSF (nl:=16) (nx:=s43_x_3) (dH s43_P 141 51 [0xb12b4424114e0b2b3331b23b7737007e0b1b32290bd2019382aa8b588aa8227742e0b81218b80b12e00b001b913b421bab04b933138833443343bb1b23e0bc7,0x3322ba474b344bb0200b602b7bc3097b62202b0bf32b922b603]) s43_cfg s43_l_3 s43_n_3 rfl (by decide +kernel)
def s43_x_4:=t16 s43_d_4
theorem s43_n_4:40=s43_d_4.length:=rfl
def s43_d_5:List (List Nat):=[[y1,y0,yc,y3,y2],[yj,y1,y0,y3,y2],[y1,y0,y3,yk],[ya,y1,y0,y3,y2],[ya,y1,y0,y3],[y1,y0,yb,y2],[y9,y1,y0,y3,y2],[y9,y1,y0,y2],[yh,y1,y0,y3,y2],[y1,y0,yi,y3,y2]]
set_option maxHeartbeats 0 in
theorem s43_l_5:LN true s43_T 5 s43_d_5:=lSF (nl:=40) (nx:=s43_x_4) (dH s43_P 238 63 [0x10e01e0b1b4010e0b2b3b7339bd22b5310b89011b022b9131e15ba1e76c8abbabcb66226e022a6220bfb50b033c911b1131e02612c0c1464c2c33631614cac,0xb4cc33cd11b41e231e043c43c5c60e15335ce8bb8c0c40050e15538531cf9130e0be22d0b20757babcc500350020c72257d1d27050d322d400b30e072b62c1c6,0x20e01d5b5120be33d6006c20e02001d71b0d856c30d90be5c7da6223e0223]) s43_cfg s43_l_4 s43_n_4 rfl (by decide +kernel)
def s43_x_5:=t16 s43_d_5
theorem s43_n_5:10=s43_d_5.length:=rfl
def s43_d_6:List (List Nat):=[[y1,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s43_l_6:LN true s43_T 6 s43_d_6:=lSF (nl:=10) (nx:=s43_x_5) (dH s43_P 28 37 [0xb110151b416b21b3b70590bdb5060b8b0565]) s43_cfg s43_l_5 s43_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_L:Lw true s43_R s43_T 7:=lSr s43_B s43_l_6 (by decide +kernel)

def s44_T:=0x88bcff8c88bcff8c
def s44_R:List Nat:=[0,1,2,3,4]
def s44_E:List (Nat×Nat×Nat):=[(0,6,7),(1,0,2),(2,2,6),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s44_B:bOK s44_T s44_R s44_E=true:=by decide +kernel
def s44_Z:List SD:=[(1431655765,7,[1,2,3,4],false),(2694881440,4,[1,3,4],false),(16711680,4,[0,1,2],false),(1347440720,4,[3,1,4],false),(286331153,4,[2,3,4],false),(1145324612,3,[4,2,3],true),(15728880,3,[0,4,1],false),(572662306,4,[2,3,4],false),(4294901760,6,[0,1,2,3],false),(84215045,3,[1,3,4],false),(4042322160,6,[0,1,3,4],false),(2779096485,7,[1,0,3,4],false),(4042260480,3,[3,1,0],true),(2857740885,7,[0,1,4,2],false)]
set_option maxHeartbeats 0 in
theorem s44_Z_ok:∀ s∈s44_Z,SP true s44_R s44_T s:=zC (mS (w:=0) s44_B s38_B s38_L (by decide +kernel)) (zC (mS (w:=5) s44_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=16) s44_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=4) s44_B s8_B s8_L (by decide +kernel)) (zC (mS (w:=0) s44_B s10_B s10_L (by decide +kernel)) (zC (mS (w:=2) s44_B s19_B s19_L (by decide +kernel)) (zC (mS (w:=4) s44_B s19_B s19_L (by decide +kernel)) (zC (mS (w:=1) s44_B s10_B s10_L (by decide +kernel)) (zC (mS (w:=16) s44_B s39_B s39_L (by decide +kernel)) (zC (mS (w:=0) s44_B s5_B s5_L (by decide +kernel)) (zC (mS (w:=4) s44_B s40_B s40_L (by decide +kernel)) (zC (mEq (src:=0) (dst:=2) s44_B s41_B s41_L (by decide +kernel)) (zC (mS (w:=20) s44_B s5_B s5_L (by decide +kernel)) (zC (mEq (src:=0) (dst:=3) s44_B s43_B s43_L (by decide +kernel)) (zN))))))))))))))
def s44_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,0,2),(2,1,2)]),(1,[]),(0,[(3,0,2),(3,4,1)]),(2,[(3,0,1)]),(3,[]),(0,[(1,0,2),(1,1,2)]),(2,[(0,0,1)]),(4,[]),(5,[]),(0,[(2,1,2),(2,4,0)]),(0,[(2,1,2),(1,4,0)]),(4,[(2,0,1)]),(0,[(0,2,3),(2,1,4)]),(6,[]),(7,[(2,0,1)]),(4,[(1,0,1)]),(8,[(0,1,2),(1,4,3)]),(9,[]),(8,[(3,1,2),(1,4,0)]),(0,[(3,0,1),(1,4,2),(0,5,3)]),(4,[(1,0,1),(0,3,2)]),(10,[(2,1,2),(3,4,3)]),(10,[(0,1,3),(1,4,2)]),(0,[(1,0,2),(0,1,3),(1,5,2)]),(2,[]),(0,[(3,0,3),(1,4,2),(2,1,2)]),(10,[(1,3,2)]),(8,[(1,1,2),(2,4,3)]),(8,[(3,0,1)]),(0,[(3,0,2)]),(0,[(1,0,2)]),(0,[(1,0,3)]),(0,[(2,1,2)]),(4,[(0,0,2)]),(0,[(3,2,3)]),(7,[]),(10,[(1,1,2)]),(10,[(3,1,3)]),(8,[(0,1,2)]),(0,[(3,0,1),(1,4,2)]),(8,[(3,1,2)]),(10,[(2,1,2)]),(0,[(3,0,1),(3,4,2)]),(0,[(3,0,1),(3,4,3)]),(4,[(3,0,2)]),(10,[(0,1,3)]),(11,[(2,1,2)]),(11,[(0,2,3)]),(11,[(3,2,3)]),(0,[(1,0,2),(0,1,4)]),(0,[(1,0,2),(0,1,3)]),(12,[]),(0,[(1,0,2),(0,4,3)]),(0,[(2,0,2),(1,1,2)]),(0,[(2,0,2),(2,1,2)]),(0,[(2,0,2),(0,1,3)]),(0,[(3,0,3),(1,4,2)]),(0,[(3,0,3),(1,1,2)]),(0,[(3,0,3),(2,1,2)]),(0,[(3,0,3),(0,2,3)]),(0,[(0,1,2),(1,0,4)]),(10,[(3,2,3)]),(0,[(2,1,2),(3,4,3)]),(0,[(0,1,3),(1,4,2)]),(0,[(0,1,3),(0,2,3)]),(0,[(0,2,3),(1,0,4)]),(10,[]),(11,[]),(0,[(3,0,1)]),(8,[]),(0,[(2,0,2)]),(13,[]),(0,[(3,0,3)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(0,1,3)]),(0,[(0,2,3)]),(0,[])]
def s44_t:Tb:=(s44_C.map (mC true s44_Z),[],[[]],[2,3,7,8,9,10,11,12,13,14,15,18,19,20,21,23,27,31],[0,1,4,5,6,16,17,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s44_tp:TP true s44_R s44_T s44_t:=mTP (cG s44_Z_ok (by decide +kernel)) (by decide +kernel)
def s44_PM:List Nat:=[4,8,128,256,512,1024,2048,4096,8192,16384,32768,262144,524288,1048576,2097152,8388608,134217728,2147483648]
def s44_QM:List Nat:=[1,2,16,32,64,65536,131072,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s44_C16:=t16 s44_t.cuts
def s44_K16:=t16 (s44_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s44_cfg:DC true s44_R s44_T s44_E s44_t 78 78 16383 18 14 16384 (oL [72061992352890881,4503874522055680,281492157628480,0x400100040010004]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) s44_PM s44_QM s44_C16 s44_K16:=mDC s44_B s44_tp (by decide +kernel)
def s44_P:List (List Nat):=[[1,3,7,24,8,0,17,13,11,4,15,2,66,12,36,29],[21,32,37,9,69,35,5,30,41,34,19,45,82,28,51,6],[10,86,87,88,40,79,81,83,14,84,85,90,91,92,93,95],[39,78,89,22,94,137,80,26,96,97,98,103,108,116,38,128],[129,151,77,16,20,100,101,106,107,111,112,114,120,122,123,134],[43,145,147,148,153,162,62,99,104,105,33,109,110,113,115,117],[118,119,121,124,125,126,127,130,131,136,44,138,139,141,142,143],[144,146,52,150,152,156,159,160,161,163,164,165,57,61,176,76],[18,25,102,132,133,135,46,47,140,149,154,155,157,54,158,167],[56,168,169,170,171,172,173,58,59,175,179,183,188,63,64,67],[68,71,72,75,23,27,31,42,48,49,50,53,55,166,60,174],[177,178,180,181,182,184,185,186,187,65,70,73,74]]
def s44_d_4:List (List Nat):=[[y7,y6,y0,y2l,y4],[y7,y6,y0,yD,y4],[y6,y0,y3,y2,y06],[y7,y6,y0,yE,y4],[y7,y6,y0,yu,y4],[y7,y6,y2m,y2,y4],[y1,y0,y0e,yu,y4],[yH,y0,y3,y2,y06],[y7,y1,y0,y2,y06],[y7,y1,y0,y06,yD],[y2n,y7,y1,y0,yD],[y2o,y1,y0,y2,y06],[y1,y0,y3,yB,y2p],[y1,y0,y3,y0y,yu],[y7,y1,y0,yT,yE],[y7,yQ,y0,yE,y4],[y1,y0,y3,y02,yE],[y7,y1,y0,y02,yE]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s44_l_4:LN true s44_T 4 s44_d_4:=lSF (nl:=0) (nx:=[]) (dH s44_P 0 0 []) s44_cfg (LN0 true s44_T 3) rfl rfl (by decide +kernel)
def s44_x_4:=t16 s44_d_4
theorem s44_n_4:18=s44_d_4.length:=rfl
def s44_d_5_0:List (List Nat):=[[y7,y6,y0,y2,y0G,y4],[y6,y0,y3,y2,y3x,y4],[y3y,y6,y0,y2,y4],[y6,y0,y3,y2,y2l,y4],[y7,y6,y1E,y0,y2,y4],[y6,y1E,y0,y3,yB,y2],[y6,y0,y3,y2,yD,y4],[y6,y0,y0Q,y3,y2,y4],[y7,y9,y6,y0,y2,y4],[y6,y0,y2,ye,yd,y4],[y7,y6,y0,y2,ye,y4],[y6,y0,y0O,y3,y2,y4],[y6,y0,y3,y2,y0y,y4],[y6,y0k,y0,y3,y2,y4],[y6,y0k,y0,y2,y4],[y6,y0b,y0,y3,y2,y4],[y6,y0,y3,y2,yE,y4],[yv,y6,y0,y2,yd,y4],[y7,yv,y6,y0,y2,y4],[yv,y6,y0,y3,yB,y2],[y0R,y6,y0,y3,y2,y4],[y6,y0,y3,y2,y02,y4],[y7,y6,y0,yp,y2,y4],[y7,y6,y3z,y0,y2,y4],[y3A,y7,y6,y0,y2,y4],[y7,y6,y0,y0P,y2,y4],[y0N,y7,y6,y0,y2,y4],[y0R,y7,y6,y0,y2,y4],[y7,y6,y0,y2,y02,y4],[y6,y0,y3,y2,yu,y4],[y6,y0,yp,y3,yB,y2],[y1a,y6,y0,y3,y2,y4],[y1a,y6,y0,y2,y4],[y7,y1,y0,y2,y0e,y4],[y7,y1,y0,y0e,y4],[y0N,y1,y0,y2,y0e,y4],[y1,y0,yp,y2,y0e,y4],[y1,y0,y3,y2,y3B,y4],[y3C,y1,y0,y3,y2,y4],[y1,y0,y3,y2,y3D,y4],[y7,y1F,y1,y0,y2,y4],[y1F,y1,y0,y3,yB,y2],[y1,yo,y0,y2,y02,y4],[y1,yo,y0,y2,yu,y4],[y1,yo,y0,yp,yB,y2],[y1,y0,y3,y2,y3E,y4],[yH,y0,y3,y2,yD,y4],[yH,y0,y00,y3,y2,y4],[yH,y0,y0Q,y3,y2,y4],[y9,y1,y0,y3,y2,y06],[y7,y1,y0,y2,yD,y4],[y7,y1,y0,yD,y4],[y1,y0,y3,y2,y06,yD],[y1,y0,y3,y2,y06,y4],[y1,y0,y3,y2,y06],[y2n,y1,y0,y3,y2,yD],[y3F,y1,y0,y3,y2,y4],[y1,y0,y3,y2,y2q,y4],[y1,y0,y3,y2,y2p,y4],[y2r,y1,y0,y3,yB,y2],[y1,y0,y3,y2,y3G,y4],[y7,y1,y0,y0Q,y2,y4],[y1,y0,y3,y2,y3H,y4],[yO,y0,y2,ye,yd,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s44_l_5_0:LN true s44_T 5 s44_d_5_0:=lSF (nl:=18) (nx:=s44_x_4) (dH s44_P 137 79 [0x50050b0d60d610ca0db119cabbc45c4b0b005cb2c4c4cb1c4224211c100b8c5cacc8c1c10e15b2c405078058e0cda0cd0ce1f0810205221ce101050060cff450,0x2cfbff090c6177056cac7c8c7b5f0910bfdbbfbff09f09b5c6b5d7bfc81bf60d0bfbfd0d80bfbb9]) s44_cfg s44_l_4 s44_n_4 rfl (by decide +kernel)
def s44_d_5_1:List (List Nat):=[[y7,yO,y0,y2,ye,y4],[yO,y0,y0O,y3,y2,y4],[yO,y0,y3,y2,y0y,y4],[y7,yO,y0,y2,y4],[y3I,y1,y0,y3,y2,y4],[y1,y0,y3,ye,yu,y4],[y1,y0,yp,y3,y2,y0y],[y3J,y1,y0,y3,y2,y4],[y1,y0,yp,y3,y2,yT],[y1,y0,y2,yT,yd],[y7,y1,y0,y3,y2,yT],[y7,y1,y0,y2,yT],[y1,y0,y3K,y3,y2,yT],[y2o,y1,y0,y3,y2,yT],[y1,y0,y3,y2,yT,yE],[y2s,y1,y0,y3,y2,yT],[y1,y0,y3,y2,y3L,y4],[y1,y0,y2t,yd,y4],[yQ,y0b,y0,y3,y2,y4],[yQ,y0,y3,y2,yE,y4],[yv,yQ,y0,y2,yd,y4],[y7,yv,yQ,y0,y2,y4],[yv,yQ,y0,y3,yB,y2],[y7,yQ,y0,y2,y4],[y1,y0,y3,y2,y3M,y4],[y1,y0b,y0,y3,yB,y2],[y7,yv,y1,y0,yE,y4],[yv,y1,y0,y3,yB,yE],[y7,y1,y0,y3,yE,y4],[y7,y1,y0,yE,y4],[yv,y1,y0,y3,y2,y02],[y7,yv,y1,y0,y2,y02],[y1,y0,y2u,y3,y2,y4],[y7,y1,y0,y1G,y2,y4],[y7,y1,y0,yu,y4],[y7,y1,y0,y2,y2v,y4],[y7,y1,y0,y2,y2v],[y2w,y1,y0,y2,y02,y4],[y7,y3N,y0,y2,y4],[y7,y1,y0,y2u,y2,y4],[y7,y1,y0,y2,y2q,y4],[y0R,y1,y2x,y0,y2,y4],[y7,y3O,y1,y0,y2,y4],[y7,y1,y0,y2m,y2,y4],[y7,y1,y0,y2,y3P,y4],[y3Q,y1,y0,y3,y2,y4],[y1,y0,y3,y1G,yB,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s44_l_5_1:LN true s44_T 5 s44_d_5_1:=lSF (nl:=18) (nx:=s44_x_4) (dH s44_P 105 18 [0x55005e1f692d1d100ae0b58b5e2a8e1d23d2cd2160bf0ae0d8a6d8d8d3295d312005e0060f080d3f4610d90e03d4f46cbd23d92d4815005776c1dc76a8810055,0xdc161cc5015011f6a1]) s44_cfg s44_l_4 s44_n_4 rfl (by decide +kernel)
def s44_d_5:List (List Nat):=(s44_d_5_0 ++ s44_d_5_1)
theorem s44_l_5:LN true s44_T 5 s44_d_5:=(LNa s44_l_5_0 s44_l_5_1)
def s44_x_5:=t16 s44_d_5
set_option maxHeartbeats 0 in
theorem s44_n_5:111=s44_d_5.length:=by decide +kernel
def s44_d_6_0:List (List Nat):=[[y6,y0,y3,y2,y0G,y4],[y6,y0s,y0,y3,y2,y4],[y6,y1E,y0,y3,y2,y4],[y9,y6,y0,y3,y2,y4],[y6,y0,y3,y2,ye,y4],[yh,y6,y0,y3,y2,y4],[yv,y6,y0,y3,y2,y4],[y6,y0,yi,y3,y2,y4],[y6,y0,y2,yd,y4],[y7,y6,y0,y3,y2,y4],[y7,y6,y0,y2,y4],[y6,y0,yp,y3,y2,y4],[y6,y0,y3,yB,y2,y4],[yL,y6,y0,y3,y2,y4],[y1,y0,y3,y2,y0e,y4],[y1F,y1,y0,y3,y2,y4],[y7,y1,yo,y0,y2,y4],[y1,yo,y0,yp,y2,y4],[y1,yo,y0,y3,yB,y2,y4],[yL,y1,yo,y0,y3,y2,y4],[y9,yH,y0,y3,y2,y4],[y9,y1,y0,y3,y2,yD,y4],[y1,y0,y3,y2,yD,y4],[y0N,y1,y0,y3,y2,y4],[y9,y1,y0,y00,y3,y2,y4],[y2r,y1,y0,y3,y2,y4],[y9,y1,y0,y0Q,y3,y2,y4],[y1,y0,y0Q,y3,y2,y4],[y7,y9,y1,y0,y2,y4],[y9,y1,y0,y3,yB,y2,y4],[yL,y9,y1,y0,y3,y2,y4],[y0x,y1,y0,y3,y2,y4],[y0x,y1,y0,y2,y4],[yO,y0,y3,y2,ye,y4],[yO,y0,y3,y2,y4],[y1,y0c,y3,y2,ye,y4],[yv,y1,y3,y2,ye,y4],[y1,y0,y2,ye,yd,y4],[y7,y1,y0,y3,y2,ye,y4],[y7,y1,y0,y2,ye,y4],[y1,y0,y0O,y3,y2,ye,y4],[y1,y0,y0O,y3,y2,y4],[y1,y0,yp,y3,y2,ye,y4],[y1,y0,y3,y2,y0y,ye,y4],[y1,y0,y3,y2,y0y,y4],[y2s,y1,y0,y3,y2,y4],[y1,y0,y3R,y3,y2,y4],[y1,y0,y3,y2,yT,y4],[y1,y0,y3,y2,yT],[yy,yv,y1,y3,y2,y4],[yy,y1,y0,y2,yd,y4],[yy,y7,y1,y0,y3,y2,y4],[yy,y7,y1,y0,y2,y4],[yy,y1,y0,yp,y3,y2,y4],[y1,y0k,y0,y3,y2,y4],[y1,y0k,y0,y2,y4],[y1x,y1,y0,y3,y2,y4],[y1,y0,y3,y2,y2t,y4],[y1,y0c,y0,y2,yd,y4],[y7,y1,y0c,y0,y3,y2,y4],[y7,y1,y0c,y0,y2,y4],[yv,yQ,y0,y3,y2,y4],[yQ,y0,y3,y2,y4],[yv,y1,y0b,y0,y3,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s44_l_6_0:LN true s44_T 6 s44_d_6_0:=lSF (nl:=111) (nx:=s44_x_5) (dH s44_P 1439 16 [0x5e00e0101042e1510d60e3ca114010b00e010052120e210db001e220101020040010051220e11cb4100220c1ccc290900201ce41411cf090020e1c65e02e04b4,0x2121e024c7c8d704022d011412bc12110e01d1d21e3b0b0121121e042f6b11400d31d9412e3422121d4dddec2090e1142110b6001e10010e090eb1c7a10e1a11,0xd40b601e10e7244210e0df11f1c550e1800c610e2f0a0100f0bf4708f00f1d80e0f1e11f0c5e00d601010c11c881811dd1e1090e32424f1f0101f0ddf10e0f0a,0x10f01c2b2c404011cc14211de1010f201f21011f011e601402141df001e2bec41e32e1525050ba02e1050b06b36f0ef0f60b304f220f10b322f08f08f2311f,0x25005012040061f24f0212e5b7f2566f26f03878b0b8417448006f115050880018f0ef0f881811f25006f1f0066314f10661164664f27600f12f031f13211f2,0x606f1221f0216090500204f284f294f454f2a90e020e16f28d5a441602f2bc9d5ced5d55050aa4410206bd6f04f0520bd02a044f2cf2df481f4913f14540e045,0x54e064d5411f4a4e3b3b8f29f6cd514026540e04554e061f2e414c94e3b76dac9f2af151f2f44f15cf5050f15f152010f2ff2f4420021f30f14144c0f3166b87,0x2282100277200560f4b06550016f04f05b861611f316c6f4cb21f4d41da10641f141f6dbe500520021e005161172e7177161172e517075161172e31221211212,0x2121121e1245e0425e02121e0ba4f32f33f3404022f351140e25e00e450e5142121140e1f160e21e1552e0ba1e124332211544551441e0443224e33322334141,0xbbe1c7bbbb9bb9090f320bbb3a1a1e0b3b333aa5b333b300b33113b33422040550b360b8077b3bb80b875e1c85e5f33f168181e033883e0113f6e6f340446d75,0x5004014e10220611f36b366b3f6f90f173644c360f183f37f37f35214144f37d05050241144336060f18312123344540e04551140064343443e122505022102,0x2e10d540611f4ebd62250502e1112e3336060f38b53b513143e12efe03b5f06f39f19b5f4fb5f50b53f3a3f511124213122ba2e0112e13e1900911abba00bda,0xa131a3f06aaf70ae0bd1aa1abda38bdbd3200480063f3972f52bd870b8500511858813183f1978bda88f5288188183e02c326603f38f715050b0d1b0e104401e,0x516117848417716117b0e6d2b0e584481707516117148b081141e150051002e01f5361400c92e3c066c92e150502e051b0d83f3b3d86060223e01149090ae0,0xc01e0a3f3baa13a00c0a33aa11a8c0c0327628006c08768c0a5050881e03818338811822511400f3c1f3d412e1424ba2121f1af3ef3fc2050ef20142121140e1,0xf400e21e1f3c6044]) s44_cfg s44_l_5 s44_n_5 rfl (by decide +kernel)
def s44_d_6_1:List (List Nat):=[[y1,y0b,y0,y3,y2,y4],[yv,y1,y0,y3,y2,yE,y4],[y1,y0,y3,y2,yE,y4],[yv,y1,y0,y2,yd,y4],[y7,yv,y1,y0,y3,y2,y4],[y7,yv,y1,y0,y2,y4],[yv,y1,y0,y3,yB,y2],[y1,y0,y3,y05,y2,y4],[y1,y0,y0P,y3,y2,y4],[y0R,y1,y0,y3,y2,y4],[y1,y0,y3,y2,y02,y4],[y7,y1,y0,yp,y2,y4],[y2w,y7,y1,y0,y2,y4],[y7,y1,y0,y0P,y2,y4],[y0N,y7,y1,y0,y2,y4],[y7,y1,y2x,y0,y2,y4],[y0R,y7,y1,y0,y2,y4],[y7,y1,y0,y2,y02,y4],[y1,y0,y3,y1G,y2,y4],[y1,y0,y3,y2,yu,y4],[y1,y0,yp,y3,yB,y2],[y1,y0,y3,y2,y3S,y4],[y1a,y1,y0,y3,y2,y4],[y1a,y1,y0,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s44_l_6_1:LN true s44_T 6 s44_d_6_1:=lSF (nl:=111) (nx:=s44_x_5) (dH s44_P 719 78 [0x50506d30410441f7261200244b766b7f54f03f3df55441412f56f5723f55d9505044112433f583f596060443e1f3a2213129f1a0e0f41991e0331b700b7aaf41,0xd4b7b73f4133a1a13b733b7347643f5a056006f587b76767b733f5b5f3e0f400f5c551e0f563f59331388f5cddcdcd33818133f3ff5d11daf5423232f573e0f5,0xddecdcd2323e644f734454505040641e13460403305203114e0545050404e274e074b0b00401100b0f741147c5500524421163776df6e0f42361177f1bf1c7f1,0xb5050f11724243f5a77101b27b20717110107e06006f1f67631e00071176f0a50508f5e86163f4366100778b850058e0f0ef0f881318f75f7678e06a6f5f88c5,0xc57878e077c5f005c550507f77b87e01071f7811788560f4b0b8557c56f04f05611f79b8b887786b3b8f1dc58e07877f60750508e11701811f7a781150058f7b,0x6863f43776e0f606371176f1e7e0f1bf5f7e0117171f1bf0c50508f7c873f5b17107e064e154505040464e1c346430104c3f5e14f7d10110f61c3f62f0ddcf62,0x5050f27dcf17324246363f43603011011667373dc001710f63f017f63f61daf1271107070c37e007707e144f7e44545050401e13433604015123114500524421,0xe00516007b2f20b2e1677617716117b2e167671707516117b2e2f211b2b21b211b2133131131e1]) s44_cfg s44_l_5 s44_n_5 rfl (by decide +kernel)
def s44_d_6:List (List Nat):=(s44_d_6_0 ++ s44_d_6_1)
theorem s44_l_6:LN true s44_T 6 s44_d_6:=(LNa s44_l_6_0 s44_l_6_1)
def s44_x_6:=t16 s44_d_6
set_option maxHeartbeats 0 in
theorem s44_n_6:88=s44_d_6.length:=by decide +kernel
def s44_d_7:List (List Nat):=[[y6,y0,y3,y2,y4],[y1,yo,y0,y3,y2,y4],[y9,y1,y0,y3,y2,y4],[y1,yt,y0,y3,y2,y4],[y1,y0,y3,y2,ye,y4],[yy,y1,y0,y3,y2,y4],[yh,y1,y0,y3,y2,y4],[y1,y0c,y0,y3,y2,y4],[yv,y1,y0,y3,y2,y4],[y1,y0,yi,y3,y2,y4],[y1,y0,y2,yd,y4],[y7,y1,y0,y3,y2,y4],[y7,y1,y0,y2,y4],[y1,y0,yp,y3,y2,y4],[y1,y0,y3,yB,y2,y4],[yL,y1,y0,y3,y2,y4]]
set_option maxHeartbeats 0 in
theorem s44_l_7:LN true s44_T 7 s44_d_7:=lSF (nl:=88) (nx:=s44_x_6) (dH s44_P 1057 87 [0x2b4b40e2d60ca0c20db200cb2c12cc2c22cecf0c6c7c80d70c20d0c2c2d1950095009209020e190909090e122b12e0d22e032e032e0d3020e02e760b16d906d4,0x60b1ddf03f03de950df0f64009f655b40e02e043f1cf0a4f0bf4734f00c9343f1df1e9f65090cb00ba00ba90909090220e0202424242460b16f0c06060f0dc9,0xc9f01152025102e712212112e112e00b11022f20f21123121312132e332212211217373131171e155bcbc2552c15bc5bc5bcbc53bc55bcb4405540f0ef0f535b,0xc242422322434332f22424f103b3f23f02f243f25f26404f0bb30f1133b32e03e1f27f1243e04f13252020252e30202f2822bc2e13b92e1f29f2a2e0f7f2ef90,0x32e2f2b3bdf04f05f2c3f2d33bd3e1b05430f6610b035b443bc13730b11073f48f4912213131313b0b42b02ccb07b0b4b03b4b013b01b0324241243223211417,0x373131171e1252025202ef600202f142e0f4a2e0322b92e3f222e232e13c0f2edaf303b933c03e1254f310f4d402f675b44334f00b7040f32f3343f34f354f13,0x332e1f672e0ce2ba2ba2ba2323ba2baba242424f102f2b422432233b7f16f36f173b933b73f1833b939f80090cf1500950e310909010123f4e32136006133131,0x1373b6b60e013131313003730060101e19f81090c690900b10e0b190903f23f043b100b1f2e33f16b1b6b13e1b1b103b10550e155627f386f0b727330e06f067,0x3637f395b6050c7550b6550b6505050506d90b10b16f0c7f02f057da33f367300b1b10036f1903630b173735b6b65f4ff50f3af51b1e0f5333f3b5b6b65b6c85,0xb653535b63f24f2c3f3033f173e19f68090d79500950e1b100f689090909062c3f3cc326f006d400b163f11f2d3b933b963363c3f3d6f06330e060b16f190e03,0x63003f1a33b93b2f44f44b2f44d0b27b2f4c1530b251013b21b2113dd77f0d123f3e3213133131313f1813703b17f3f3f40101737313f1a11371331331331313,0x3510301532133f13123f06103013133133bee2d1bee113313113def42f42f011331311313e1131131313133]) s44_cfg s44_l_6 s44_n_6 rfl (by decide +kernel)
def s44_x_7:=t16 s44_d_7
theorem s44_n_7:16=s44_d_7.length:=rfl
def s44_d_8:List (List Nat):=[[y1,y0,y3,y2,y4]]
set_option maxHeartbeats 0 in
theorem s44_l_8:LN true s44_T 8 s44_d_8:=lSF (nl:=16) (nx:=s44_x_7) (dH s44_P 44 95 [0xb4f07f07b4f07d6b4b1b4f64b4f07b4f66b4b9b4f07cab1b1dbcbc1cccecfb9b9c6c7b1c8d7d0b1d1b1b9b1d2b9b9d3]) s44_cfg s44_l_7 s44_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s44_L:Lw true s44_R s44_T 9:=lSr s44_B s44_l_8 (by decide +kernel)

def s45_T:=0x3c5f20003c5f20
def s45_R:List Nat:=[0,1,2,3,4]
def s45_E:List (Nat×Nat×Nat):=[(0,4,5),(1,5,7),(2,1,5),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s45_B:bOK s45_T s45_R s45_E=true:=by decide +kernel
def s45_Z:List SD:=[(2863311530,7,[1,4,2,3],false),(84215045,4,[1,3,4],false),(1431655765,7,[1,2,3,4],false),(13107,4,[3,0,2],false),(3435973836,6,[3,0,4,2],false),(808464432,4,[0,4,3],false),(16711935,6,[4,0,2,1],false),(61680,4,[3,1,0],false),(1431633920,4,[1,2,3],false),(858993459,6,[2,0,4,3],false)]
set_option maxHeartbeats 0 in
theorem s45_Z_ok:∀ s∈s45_Z,SP true s45_R s45_T s:=zC (mS (w:=1) s45_B s14_B s14_L (by decide +kernel)) (zC (mS (w:=0) s45_B s10_B s10_L (by decide +kernel)) (zC (mS (w:=0) s45_B s12_B s12_L (by decide +kernel)) (zC (mS (w:=0) s45_B s15_B s15_L (by decide +kernel)) (zC (mS (w:=2) s45_B s23_B s23_L (by decide +kernel)) (zC (mS (w:=4) s45_B s4_B s4_L (by decide +kernel)) (zC (mS (w:=0) s45_B s13_B s13_L (by decide +kernel)) (zC (mS (w:=4) s45_B s8_B s8_L (by decide +kernel)) (zC (mS (w:=16) s45_B s9_B s9_L (by decide +kernel)) (zC (mS (w:=0) s45_B s16_B s16_L (by decide +kernel)) (zN))))))))))
def s45_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,0,3),(0,2,1),(1,5,3)]),(1,[(1,0,1)]),(2,[(1,0,2),(0,1,3),(1,5,2)]),(3,[]),(4,[(0,3,2),(1,4,0)]),(2,[(1,0,2),(1,1,3),(0,4,5)]),(0,[(1,0,3),(1,2,1),(0,4,5)]),(5,[]),(6,[(1,2,0),(0,3,4)]),(0,[(1,0,3)]),(2,[(1,0,2)]),(2,[(1,0,2),(0,1,3)]),(6,[(0,2,0)]),(4,[(0,3,2)]),(0,[(1,0,3),(1,2,1)]),(2,[(1,0,2),(1,1,3)]),(6,[(1,2,0)]),(4,[(1,3,2)]),(6,[(2,2,0)]),(4,[(2,3,2)]),(0,[(1,0,3),(2,2,1)]),(6,[(3,2,0)]),(4,[(3,3,2)]),(0,[(1,0,3),(3,2,1)]),(2,[(1,0,2),(3,1,3)]),(2,[(2,0,2),(2,1,3)]),(0,[(2,0,3),(2,2,1)]),(1,[]),(0,[(2,2,3),(1,2,1)]),(2,[(0,1,3),(1,4,2)]),(0,[(1,2,1),(3,3,4)]),(2,[(1,1,3),(3,2,4)]),(7,[]),(0,[(3,2,1),(1,4,3)]),(2,[(3,1,3),(1,4,2)]),(6,[]),(4,[]),(0,[(2,0,3)]),(2,[(2,0,2)]),(0,[(1,2,3)]),(2,[(1,1,2)]),(8,[]),(2,[(2,1,2)]),(0,[(2,2,3)]),(4,[(2,3,0)]),(2,[(0,1,3)]),(0,[(1,2,1)]),(9,[]),(2,[(3,1,3)]),(0,[(3,2,1)]),(0,[(1,3,1)]),(4,[(1,0,2)]),(2,[]),(0,[])]
def s45_t:Tb:=(s45_C.map (mC true s45_Z),[],[[]],[5,8,9,10,11,12,14,18,19,20,21],[0,1,2,3,4,6,7,13,15,16,17,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s45_tp:TP true s45_R s45_T s45_t:=mTP (cG s45_Z_ok (by decide +kernel)) (by decide +kernel)
def s45_PM:List Nat:=[32,256,512,1024,2048,4096,16384,262144,524288,1048576,2097152]
def s45_QM:List Nat:=[1,2,4,8,16,64,128,8192,32768,65536,131072,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s45_C16:=t16 s45_t.cuts
def s45_K16:=t16 (s45_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s45_cfg:DC true s45_R s45_T s45_E s45_t 54 54 2097151 11 21 2097152 (oL [4398048608257,35184388866056,281475110928448,1073742336]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffffff]) s45_PM s45_QM s45_C16 s45_K16:=mDC s45_B s45_tp (by decide +kernel)
def s45_P:List (List Nat):=[[3,7,1,9,12,27,32,10,35,0,41,13,36,25,18,4],[8,14,16,19,26,47,6,54,21,23,5,15,55,56,2,11],[20,24,57,37,38,58,59,28,60,61,62,52,53,17,22,29],[30,31,33,34,39,40,42,43,44,45,46,48,49,50,51,63]]
def s45_d_5:List (List Nat):=[[y1,y3,ye,yu,y4],[y1,y3,y2,y3T,y4],[y3U,y1y,y1,y3,y2,y4]]
set_option maxHeartbeats 0 in
theorem s45_l_5:LN true s45_T 5 s45_d_5:=lSF (nl:=0) (nx:=[]) (dH s45_P 26 38 [0x92c39e0202200b4bfbbbfbbbbbfbf1b5110e01]) s45_cfg (LN0 true s45_T 4) rfl rfl (by decide +kernel)
def s45_x_5:=t16 s45_d_5
theorem s45_n_5:3=s45_d_5.length:=rfl
def s45_d_6:List (List Nat):=[[y1,yp,y3,y2,ye,y4],[y1,y3,y2,ye,y4,yn],[y8,y1,y3,y2,ye,y4],[yS,y1,y3,y2,ye,y4],[y8,yy,y1,y3,y2,y4],[y7,y1,y0,y2,y4,yn],[y1,y0,y3,y2,yu,y4],[y1y,y1,y0,y3,y2,y4],[y1,y0,y3,y2,y27,y4]]
set_option maxHeartbeats 0 in
theorem s45_l_6:LN true s45_T 6 s45_d_6:=lSF (nl:=3) (nx:=s45_x_5) (dH s45_P 262 91 [0x2923227922c42202e24bc22b542b42b02020220e0b011bbb6b6c0bb217929131b72020e2b511b7d21c1b41b41b02e1792932e1b32b52b42b82122c52b32e10e0,0xb8b820939027010bd0b50b40d322be1c611be0be002020e4b2e1b9b2b9b200b5b3b3b510e1211001b301001100bd15cccc5521521b71e0b5122c35d4c3529290,0xe04bc0e32e012100220e32992100b4c2b4b002002110b72011d5d6b71e06b7d71d81129290e0bd0e41121210e62]) s45_cfg s45_l_5 s45_n_5 rfl (by decide +kernel)
def s45_x_6:=t16 s45_d_6
theorem s45_n_6:9=s45_d_6.length:=rfl
def s45_d_7:List (List Nat):=[[y1,y3,y2,ye,y4],[yy,y1,y3,y2,y4],[y1,y0,y3,y2,yd,y4],[y7,y1,y0,y3,y2,y4],[y1,y0,yp,y3,y2,y4],[y1,y0,y3,y2,y4,yn],[y8,y1,y0,y3,y2,y4],[yS,y1,y0,y3,y2,y4],[y1,y0,y3,y2,y4,yg],[yL,y1,y0,y3,y2,y4]]
set_option maxHeartbeats 0 in
theorem s45_l_7:LN true s45_T 7 s45_d_7:=lSF (nl:=9) (nx:=s45_x_6) (dH s45_P 583 83 [0x373ed734884b1b0b0b1bcc1c2c788b14848b1b0b1b00b9c80b2c901018b130e1b2c911b9c84b9b240b9c8b2c90418101ca008401e2d91da1e2485417171e2313,0x5665661e381e101e001e541e8611514646101e061027232327205b02b0102441e0205a25502521255db22525252425dc25521121881841dd16241e1421cb2514,0x84620202023032707202c45de22c425252420020020e220200200bc0e4205200cd20040e0212101020e51101e3c0b6c0b60b6b66dfc060b617171e2313010101,0xc10110e31ba11001e0b11e1cb1010110e36b70141e2ce15125772325332720b8b02b000200245625b341e02b820252e052c52b32c5625021020b8c20cab30e12,0x16251201101006b30e2330e1770e710e0cf0e040e41c61f001e2bdbec6bd00be0f010e7c70e41e10e210e3aa0aa66af0248840ae10a7a3a7a3060f030880840e,0x3ab000ab046840660a561a561040440e24e00e1330e1770e810e050080e46e348840e980e446640e640]) s45_cfg s45_l_6 s45_n_6 rfl (by decide +kernel)
def s45_x_7:=t16 s45_d_7
theorem s45_n_7:10=s45_d_7.length:=rfl
def s45_d_8:List (List Nat):=[[y1,y0,y3,y2,y4]]
set_option maxHeartbeats 0 in
theorem s45_l_8:LN true s45_T 8 s45_d_8:=lSF (nl:=10) (nx:=s45_x_7) (dH s45_P 46 71 [0x73737d0373d1737373d17d03bab1bab18b1bcbac18bab1bab18c2c78cacbcdce8cf8f04]) s45_cfg s45_l_7 s45_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s45_L:Lw true s45_R s45_T 9:=lSr s45_B s45_l_8 (by decide +kernel)

def stop_T:=0x88888ff8bfbf8ae8
def stop_R:List Nat:=[0,1,2,3,4,5]
def stop_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,0,16),(5,4,36)]
set_option maxHeartbeats 0 in
theorem stop_B:bOK stop_T stop_R stop_E=true:=by decide +kernel
def stop_Z:List SD:=[(0xaaaa00000000,4,[1,2,3],false),(0xc000c000c000c00,4,[0,4,5],false),(0x300030003000300,4,[0,4,5],false),(0xf000f000f000f00,6,[0,1,4,5],false),(0xf000f000f000f0,7,[0,1,5,4],false),(0x1111111111111111,7,[2,3,4,5],false),(93823560602965,6,[5,1,2,3],false),(0x4444444444444444,7,[3,5,2,4],false),(0xff00ff00ff00ff,9,[0,1,2,5,4],false),(4042322160,7,[0,4,3,1],false),(0xff00ff00ff00ff00,9,[0,1,4,2,5],false),(0xcccc00000000,4,[0,2,3],false),(61680,4,[0,1,3],false),(5570645,4,[4,1,2],false),(65535,7,[0,1,2,3],false),(13107,4,[0,2,3],false),(0xcccccccc33333333,10,[0,2,3,4,1],false),(0xaaaaaaaaaaaaaaaa,7,[1,2,3,4,5],false),(4294967295,9,[0,4,3,1,2],false),(0xa5a5a5a5a5a5a5a5,9,[1,0,3,4,5],false),(0x2222222200000000,4,[2,3,4],false),(0x5555555555555555,9,[1,3,2,4,5],false),(1145324612,4,[4,3,2],false)]
set_option maxHeartbeats 0 in
theorem stop_Z_ok:∀ s∈stop_Z,SP true stop_R stop_T s:=zC (mS (w:=33) stop_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=10) stop_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=8) stop_B s1_B s1_L (by decide +kernel)) (zC (mS (w:=8) stop_B s3_B s3_L (by decide +kernel)) (zC (mS (w:=4) stop_B s7_B s7_L (by decide +kernel)) (zC (mS (w:=0) stop_B s12_B s12_L (by decide +kernel)) (zC (mS (w:=0) stop_B s13_B s13_L (by decide +kernel)) (zC (mS (w:=2) stop_B s14_B s14_L (by decide +kernel)) (zC (mS (w:=0) stop_B s21_B s21_L (by decide +kernel)) (zC (mS (w:=4) stop_B s22_B s22_L (by decide +kernel)) (zC (mS (w:=8) stop_B s30_B s30_L (by decide +kernel)) (zC (mS (w:=34) stop_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=4) stop_B s6_B s6_L (by decide +kernel)) (zC (mS (w:=0) stop_B s15_B s15_L (by decide +kernel)) (zC (mS (w:=0) stop_B s31_B s31_L (by decide +kernel)) (zC (mS (w:=0) stop_B s11_B s11_L (by decide +kernel)) (zC (mEq (src:=1) (dst:=5) stop_B s33_B s33_L (by decide +kernel)) (zC (mS (w:=1) stop_B s34_B s34_L (by decide +kernel)) (zC (mS (w:=0) stop_B s37_B s37_L (by decide +kernel)) (zC (mEq (src:=0) (dst:=2) stop_B s44_B s44_L (by decide +kernel)) (zC (mS (w:=33) stop_B s9_B s9_L (by decide +kernel)) (zC (mS (w:=0) stop_B s45_B s45_L (by decide +kernel)) (zC (mS (w:=2) stop_B s8_B s8_L (by decide +kernel)) (zN)))))))))))))))))))))))
def stop_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(4,[(1,0,1)]),(5,[(1,1,2)]),(5,[(2,1,2)]),(5,[(1,0,2)]),(6,[]),(4,[(3,0,1),(1,0,3)]),(7,[]),(7,[(2,2,3)]),(2,[(1,0,1)]),(7,[(1,0,3)]),(8,[(3,0,1),(1,0,4)]),(5,[(2,2,3)]),(8,[(3,0,1),(1,0,4),(2,6,3)]),(9,[(3,0,3),(1,0,1)]),(10,[(3,0,1),(1,0,2),(2,6,4)]),(8,[(3,0,1),(1,0,3)]),(10,[(3,0,1),(1,0,4)]),(9,[(3,0,3)]),(7,[(2,0,3)]),(8,[(3,0,1),(1,0,3),(2,4,3)]),(10,[(3,0,1),(1,0,4),(2,2,4)]),(5,[(3,2,3)]),(8,[(3,0,1),(1,0,3),(3,4,6)]),(10,[(3,0,1),(1,0,4),(3,2,6)]),(7,[(1,2,3),(1,0,3)]),(10,[(3,0,1)]),(4,[(3,0,1)]),(5,[(2,0,2)]),(9,[(1,2,1)]),(10,[(1,0,3),(2,5,2)]),(8,[(3,0,2),(1,5,4)]),(4,[(2,0,3)]),(9,[(3,1,0)]),(5,[(1,0,2),(1,4,3)]),(7,[(1,2,3),(1,4,1)]),(5,[(1,0,2),(2,4,3)]),(7,[(1,2,3),(2,4,1)]),(8,[(3,0,2),(1,5,3)]),(9,[(2,2,1)]),(5,[(1,0,3),(3,2,4)]),(7,[(1,2,1),(3,3,4)]),(8,[(3,0,2),(1,5,3),(3,4,6)]),(10,[(3,0,3),(1,5,4),(3,2,6)]),(5,[(1,0,2),(1,1,2)]),(5,[(2,0,2),(2,1,2)]),(5,[(2,2,3),(1,4,0)]),(7,[(2,3,1),(1,4,2)]),(5,[(2,0,2),(1,4,3)]),(7,[(2,2,3),(1,4,1)]),(8,[(1,0,3),(2,2,4),(1,6,3)]),(10,[(1,0,4),(2,3,2),(1,6,4)]),(2,[(1,0,2)]),(11,[]),(5,[(2,0,2),(3,4,3)]),(7,[(2,2,3),(3,4,1)]),(8,[(1,0,3),(2,2,4),(3,6,5)]),(10,[(1,0,4),(2,3,2),(3,6,5)]),(4,[(1,0,2),(0,3,4)]),(3,[(1,0,3)]),(12,[]),(8,[(1,0,3),(0,2,5),(1,6,4)]),(13,[]),(5,[(0,0,3),(1,4,2)]),(14,[(0,2,0)]),(14,[(0,1,2)]),(15,[]),(8,[(0,1,2),(1,5,4)]),(16,[(1,1,3),(1,2,3)]),(16,[(2,1,3),(2,2,3)]),(9,[(1,3,1)]),(8,[(3,1,2),(1,5,4)]),(9,[(3,1,3)]),(8,[(3,1,2),(1,5,3)]),(7,[(2,3,1)]),(4,[(1,1,3)]),(14,[]),(10,[(3,3,2)]),(4,[(1,1,2)]),(10,[(1,3,2),(3,0,5)]),(8,[(2,2,4),(1,5,0)]),(8,[(2,2,4),(1,5,3),(3,0,6)]),(10,[(2,3,2),(1,5,4),(3,0,6)]),(5,[(2,0,2),(1,0,3)]),(9,[]),(10,[(1,3,4),(3,0,5)]),(10,[(1,0,1)]),(8,[(1,0,1)]),(7,[(1,2,3)]),(14,[(1,0,1)]),(5,[(1,2,3)]),(8,[(1,0,1),(1,4,3)]),(9,[(1,0,3)]),(10,[(1,0,1),(1,2,4)]),(8,[(1,0,1),(2,4,3)]),(10,[(1,0,1),(2,2,4)]),(10,[(3,0,1),(1,0,2)]),(17,[]),(18,[(3,0,3)]),(8,[(3,0,1)]),(7,[(1,2,1)]),(7,[(1,3,1)]),(8,[(3,0,1),(1,4,3)]),(10,[(3,0,1),(1,2,4)]),(8,[(3,0,1),(2,4,3)]),(10,[(3,0,1),(2,2,4)]),(5,[]),(10,[(1,0,3)]),(19,[(2,2,3)]),(4,[(1,0,3)]),(10,[(1,0,2),(2,3,2)]),(20,[]),(10,[(1,0,2)]),(8,[(1,0,4)]),(21,[(1,3,4)]),(8,[(1,0,4),(1,5,3)]),(10,[(1,0,2),(1,5,4)]),(8,[(1,0,4),(2,5,3)]),(10,[(1,0,2),(2,5,4)]),(21,[(2,2,3)]),(8,[(1,0,3),(2,2,4)]),(7,[(0,2,1)]),(21,[(1,1,3)]),(10,[(1,0,4)]),(8,[(1,0,3)]),(21,[(2,1,3)]),(8,[(1,0,3),(2,4,3)]),(10,[(1,0,4),(2,2,4)]),(21,[(3,3,4)]),(10,[(1,0,4),(3,2,5)]),(16,[(1,3,4)]),(16,[(2,3,4)]),(16,[(1,1,3)]),(16,[(2,1,3)]),(16,[(1,2,3)]),(16,[(2,2,3)]),(10,[(1,1,3)]),(10,[(2,1,3)]),(21,[(2,2,4)]),(10,[(1,1,2)]),(8,[(1,1,4)]),(22,[]),(8,[(1,1,4),(2,5,3)]),(10,[(1,1,2),(2,5,4)]),(16,[(1,1,4)]),(8,[(2,1,4)]),(8,[]),(10,[(2,1,2)]),(8,[(3,1,4),(1,5,0)]),(10,[(3,1,2),(1,5,0)]),(8,[(1,1,3)]),(10,[(1,1,4)]),(8,[(1,1,3),(3,4,5)]),(10,[(1,1,4),(3,2,5)]),(19,[]),(21,[(1,2,3)]),(10,[(1,3,2)]),(21,[(2,2,3),(1,5,4)]),(8,[(2,2,4),(1,5,3)]),(21,[(2,2,3),(1,2,4)]),(21,[(1,2,4)]),(21,[(1,2,4),(1,1,3)]),(10,[(1,3,4)]),(21,[(1,2,4),(3,3,5)]),(21,[(2,2,4),(2,1,3)]),(8,[(2,4,3),(1,5,0)]),(10,[(2,2,4),(1,5,0)]),(18,[(1,0,3)]),(21,[]),(10,[]),(8,[(3,0,4)]),(10,[(3,0,2)]),(18,[]),(16,[]),(8,[(0,1,4)]),(10,[(0,1,2)]),(8,[(3,1,4)]),(10,[(3,1,2)]),(10,[(1,2,4)]),(8,[(1,4,3)]),(10,[(2,2,4)]),(8,[(2,4,3)])]
def stop_t:Tb:=(stop_C.map (mC true stop_Z),[],[[]],[3,5,6,7,9,11,15,16,17,18,19,20,21,23,24,25,26,27,28,29,31,35,36,37,38,39,40,41,42,43,47,51,55,59,63],[0,1,2,4,8,10,12,13,14,22,30,32,33,34,44,45,46,48,49,50,52,53,54,56,57,58,60,61,62])
set_option maxHeartbeats 0 in
theorem stop_tp:TP true stop_R stop_T stop_t:=mTP (cG stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM:List Nat:=[8,32,64,128,512,2048,32768,65536,131072,262144,524288,1048576,2097152,8388608,16777216,33554432,67108864,134217728,268435456,536870912,2147483648,34359738368,68719476736,137438953472,274877906944,549755813888,1099511627776,2199023255552,4398046511104,8796093022208,0x800000000000,0x8000000000000,0x80000000000000,0x800000000000000,0x8000000000000000]
def stop_QM:List Nat:=[1,2,4,16,256,1024,4096,8192,16384,4194304,1073741824,4294967296,8589934592,17179869184,17592186044416,35184372088832,70368744177664,281474976710656,562949953421312,0x4000000000000,4503599627370496,9007199254740992,0x40000000000000,72057594037927936,0x200000000000000,0x400000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000]
def stop_C16:=t16 stop_t.cuts
def stop_K16:=t16 (stop_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem stop_cfg:DC true stop_R stop_T stop_E stop_t 186 186 536870911 35 29 536870912 (oL [0x400000020000001,72057594172145664,0x40000002000000,4503599635759104,0x4000000200000,281474977234944,70368744308736,17592186077184,4398046519296,1099511629824,274877907456,68719476864,17179869216,4294967304,0x800000040000002,0x200000010000000,67108864]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fffffffffffff]) stop_PM stop_QM stop_C16 stop_K16:=mDC stop_B stop_tp (by decide +kernel)
def stop_P:List (List Nat):=[[0,1,3,4,2,11,9,6,57,80,7,22,8,16,23,64],[68,88,14,110,33,69,101,12,32,43,5,30,66,70,37,10],[51,63,18,50,74,150,15,20,21,29,76,78,173,26,92,113],[36,94,44,104,58,45,90,149,42,82,172,49,79,115,52,100],[127,158,35,91,176,186,105,116,53,103,126,128,143,31,48,123],[129,13,38,40,60,61,71,187,95,188,189,190,191,193,194,195],[102,196,198,199,203,207,112,118,144,154,62,84,97,192,197,200],[201,202,204,205,206,210,117,228,235,245,151,254,255,155,34,75],[93,98,99,209,211,213,214,217,218,221,222,224,225,226,227,229],[230,236,238,240,241,244,247,142,249,250,159,258,160,261,263,164],[171,177,182,183,184,185,24,25,54,55,77,89,96,208,212,215],[216,219,220,134,137,138,139,231,232,233,234,237,242,243,145,252],[253,256,257,259,260,262,264,265,293,17,27,28,39,41,56,59],[73,119,120,121,122,223,130,131,132,135,239,246,248,148,251,152],[153,165,166,169,170,174,175,178,179,267,268,269,270,271,272,180],[181,277,278,280,281,284,286,294,295,296,297,300,302,303,19,46],[47,65,67,72,81,83,85,86,87,106,107]]
def stop_d_7:List (List Nat):=[[y8,y1,yR,y4,yg,y5]]
set_option maxHeartbeats 0 in
theorem stop_l_7:LN true stop_T 7 stop_d_7:=lSF (nl:=0) (nx:=[]) (dH stop_P 30 38 [0xe11441440401e10ef4040e041140e240040e5]) stop_cfg (LN0 true stop_T 6) rfl rfl (by decide +kernel)
def stop_x_7:=t16 stop_d_7
theorem stop_n_7:1=stop_d_7.length:=rfl
def stop_d_8_0:List (List Nat):=[[y1,y0,yc,y3,y4,yn,yg,y5],[y8,yr,y1,y0,yc,y3,y4,y5],[y6,y0,y3,y2,y4,yl,yn,y5],[y8,y6,y0,y3,y2,y4,yl,y5],[y6,y0,y3,y4,yl,yg,y5],[yr,y6,y0,y3,y4,yl,y5],[y2y,y6,y0,y3,y2,y4,y5],[y8,y6,y0,y3,y2,y4,y5,yA],[y6,y0,y3,y4,yg,y5,yA],[yr,y6,y0,y3,y4,y5,yA],[y03,y6,y0,y3,y2,y4,yA],[y1b,y6,y0,y3,y2,y4,y5],[y6,y1,y0,y3,y4,yn,yg,y5],[y8,yr,y6,y1,y0,y3,y4,y5],[y8,y1,yR,y2,y4,y5],[y1,yR,y3,y4,yg,y5],[yC,y1,y3,y4,yg,y5],[y8,y1,y0,yf,y4,yg,y5],[y0l,y1,y0,y3,y4,yg,y5],[y1,y0,y3,y4,y0L,yg,y5],[yr,y1,y0,y3,y4,y0L,y5],[y1,y0,y3,y2,y4,y5,y3V],[y3W,y1,y0,y3,y2,y4,y5],[y8,y1,y0,y2,y4,y5,y1c],[y1,y0,y3,y4,yg,y5,y1c],[yr,y1,y0,y3,y4,y5,y1c],[y3X,y1,y0,y3,y2,y4,y5],[yj,y1,y0,y4,yn,yg,y5],[y8,yr,yj,y1,y0,y4,y5],[y3Y,y1,y0,y3,y2,y4,y5],[y1,y0,y3,y2,y4,y5,y3Z],[y8,y1,y0,y3,y2,y4,y0S,yA],[y1,y0,y3,y2,y4,y0S,yA],[y1,y0,y3,y2,y4,y40,y5],[y1,y0,y3,y2,y4,y2z,y5,yA],[y1,y0,y0T,y3,y4,yg,y5,yA],[y03,y1,y0,y0T,y3,y2,y4,yA],[y1,y0,y3,y2,y4,y2z,y5],[yr,y1,y0,y0T,y3,y4,y5],[y03,y1b,y1,y0,y3,y2,yA],[y1,y0,y3,y4,y1d,yg,y5],[y1,y0,y3,y1d,yg,y5],[yr,y1,y0,y3,y4,y1d,y5],[y1,yo,y0,y4,yn,yg,y5],[y8,yr,y1,yo,y0,y4,y5],[y1,y41,y0,y3,y2,y4,y5],[y1w,y1,y0,y3,y4,yg,y5],[y1,y0,y3,y4,y2A,yg,y5],[y8,y42,y1,y0,y2,y4,y5],[y8,ym,y1,y0,y4,yg,y5],[y1,y0,y3,y4,y1H,yg,y5],[yr,y1,y0,y3,y4,y1H,y5],[y1,y0,y3,y2,y4,y5,y43],[y44,y1,y0,y3,y2,y4,y5],[y1,y0,y3,y4,yg,y5,y1I],[yr,y1,y0,y3,y4,y5,y1I],[y45,y1,y0,y3,y2,y4,y5],[y46,y1,y0,y3,y2,y4,y5],[y1,y0,y1J,y2,y4,yn,y5],[y1,y0,y3,yK,yn,yg,y5],[y1,y0,y3,y2,y4,y5,y47],[yr,y1,y0,y1J,y3,y4,y5],[y1,y0,y3,y2,y4,y48,y5],[y1,y0,y1K,y2,y4,yn,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0:LN true stop_T 8 stop_d_8_0:=lSF (nl:=1) (nx:=stop_x_7) (dH stop_P 3118 3 [0x10e7101e001e101200130e3bf70e1330e01010e410e0110e0101001e10e11bf1bf0e11e2020e310a0010e2300bfbf110010e3101101200130e710e4b10e760e,0x3c45b1e00e0107b17b100c40e6c4e10e0c40e8bc050e1755700c4f16f16c4c40e760e71bce00e0100c40eb70ef2060e2b70e17e10070e6107e10e9f16e10e6cb,0xef20cb0e0ae1c4e10cb0e8a0ef2060e1ae100a0e6a0ef4110ef4060edb2e50e5f8ec7fc3f8e0efa0755700cccdcdccc70e3b00b00e260e71bcbc0bc00100c70,0xed70efa0b77e10e17e10e270e310e2cde10e7cc0eacd0ecae1cce10cc0e3cc0e3a0ef60b3ae10e6a0e3a0ef51550ef7070060ef00b2e50e7f6bb0f6cb00ef211,0xed70e360edd2e50e5f8ff90f90f8f0efb040e040e010e0ce0e060e1330e1ceb701040e410e7441041410010e0440e01040041140e14c04c40e040b31020e44e,0x10040e3f1230f12410e140e040e010e810e344040e3400bc445454e23e0400b040bc03040e64e10bdbd40bd40bd0b0bd04f0a33030040e140704030e27040e24,0x434470774074e2070770334f0a04e2003e10e1b900410071e10b7101e200b71030e27010e33101e2003e10e1b90010e311b71210200201e10ef6040f0a0e61e1,0xe820e920ee40e010e010e030e330e010efe03e10e1f43e10e330e03e10e330ef411e10010e3104001e10e510e1201001e10e620e610e020edf07e12f07f0720,0x20e12030efe02d5d520e4b30a0e720e13020eff1c3e1f17f91f17f910e640e21c3e10e610e230e830e210ef3010e040e030e010e010e030eff0c3e1f18f92f18,0xf920e5c3e10e6c30e4c30eb1e5020e720ef601e10e61040efb21e10e11e10e21040e210e31e1010e210e220020ee20e210e4dde12dddd2020e3dd030e2dd0ef8,0x2bebe20e6be0a0e2b30e420e220e230ef6040e010e010e030e030e010eff0d7c7c7dad7dad7da0e5fc4c7fc5c70efe0f130e530e220efc010e041141e30e310,0x20e321120e512120020a0e72011b3121020e430e44114010eaf000ef1210e040e030e010e010e030ef41c3e1c8c5c8c50e5c3e10ef021e50e61040e21e20e41,0xe210e220e820e210ef30f03f0df0df0300f6df6ef6ef6db00b00b01010e2f930e6f03f030bc010b00e110e410e310e080ef90f03b0b0f0df03f0df03f0d0e65,0xe21f6db0f6eb00e610ef1010ec20e2d9080d900d900d90d90e2d9200d910e3d9d98d9d98d98d980880d9481d948180f9408f94f19f1af1af190f2fc60e3c61b,0x42f2f3c60e1f2f0f1ab4f19b40f193f1a1f193f1a1f1900f1a00b4300f2f30e1b420e1c6180ea8875750840010c60e310e3c700cccdcccdfc60010c60e1c10e1,0xc1c10b00e2c10b00e3c70300f930ea7b77b78b90b940010e3c6cdcdc60e1b9030e5b90c60e3b90c60010e380eac180e6b2c5b2c58800f6bf6cf6cf6b0e1b00e1,0xb000c10e2c140101002002010e2c1300c730e31211fc71e20140441144114001e201211011220e110e120122b50221122112001e10e1c730e1c73f2f00c14114,0x122c1231212be2121e0be00be40101200230010020e7121b31a121211be1014040010e22b51200120e123021010e120ef3260ec8c3c38e2080e1c1c3c1c30c10,0xe6c1411412217e807e0021127e11e144114411441144101e14141e0221122112211201e22121e02a28ba8ba8ba8ba221e122b4b98080b4b92121411412217e12,0x1127e11e14141e2414112121e2212e01122bac2c2ba2121ae3f1bae02b4b42e6a3aab488b4ae12aa2ae60ae00ae12aa2ae43ae03a0ae122b422822b432280282,0xb42e08e1b4be8080b4be1202104f1311f134cef13cef133e12112ceb9ceb9123102212206223121e021220fc8102241141141141e34141e1232b9e321123e121,0x2112121212112261210112b31212e0312123e11232124131431e03e11202104f0011f004f00e1bef00f00be1231022122061220f95102241414141be8ba8babe,0xb27b20b27b20b2ef504b21b20b24ba1b4380c51c23c21c21c23b20b22b2180b218c20b20b2b222b2edc9b4c9b48b4b48b488b48bae18b488b488bab28ba4e004,0x47441e140114e1101e0441e14e20404b94114143414b7e14114b7e114114141141e341411441441e2414434b9e14141e67e317101e001e17e11ee01ec01ec41,0x131b9e11e6b910101e8bd1ec31e30101e301e201e00110101e6bde1b0bdbdb01ed31e2b088b01ec31e70101e201e001e50101e28b4b481e1b9e11ea31b9e11e1,0x411412b7212b7e27b70b77b702112b7e11211b714114114011441e34141e02112112211201e22121e02b328e3221e1228b980808b92121b3e6f442b4b42e5b33,0xb3b38e1b3e12b3e02b3e3ab30b3ab30b3e12b3e12b3e40b33b3ab33b3e12282282283228028282e08e2be80808be0efa0f178f178f178f1780e640e21cfb4cfb,0x40e610e230e830e210ef3010e040e030e010e010e030eff0f18c5f18c5f18c5f18c50e5cfb4cfb40e6cf0e4cf0ef611e10e11e10e21040e210e11e1010e210e2,0x20020ee20e210e4b3e12bebe2020e3be030e2f6f0ef802b3b320e6b30a0e230e220e220e230ef6040e010e010e030e030e010eff0d78d78d78d780e5c9b4c9b4,0xef60c878080c87c80c51c51c84818380c81838181838082c5180c51808082c8e2b4cfc8cfd0c8d0c8d0c88c88c88c88c8c8c5c8c8c5c8c5c8c5c8c5c8c5c8c5,0xc8c5cfb4cfb48ef4041141202102112cebace8ceb4cec9ce8ceb4121131e241414114114141e3021202281201022122ba121212121e18e1b488b41e3ce1e46ce,0xce6cece1e16ce6ce1e8f011ef7061e581e2221ec91e4b488b41e10efa01e50e61040e21e20e410e210e220e820e210eeb3e141b314c2122f0123121221e1b488,0xb4411412202a101221b3e51216131011b311241414141122102a12201220102be12ba12212128e1da01010da0da010e2da700da70e31e5018084110e180101e3,0x88180118311831008018e00831183118001008700840e1850e11141141202102112b1eb1011b11e241414414414141e30212022ba12010221228121212121e1,2277]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1:List (List Nat):=[[yr,y1,y0,y1K,y3,y4,y5],[y1,y0,y3,y2,y4,y49,y5],[y1,y0,y3,y2,y4,y0S,y0h],[y1,y0,y3,y2,y4,y4a,y5],[y8,y1,y0,y2,y4,y0h,yU],[y1,y0,y3,y4,yg,y0h,yU],[y1,y0,y3,y2,y4,y4b,y5],[yr,y1,y0,y2B,y3,y4,y5],[y0K,y1,y0,y3,y4,yg,y5],[y4c,y1,y0,y3,y2,y4,y5],[y1,y0m,y0,y3,y4,yg,y5],[yr,y1,y0m,y0,y3,y4,y5],[y8,y4d,y1,y0,y3,y2,y4,y5],[y8,y1L,y1,y0,y2,y4,y5],[y1,y0,y3,y2,y4,y4e,y5],[y1L,y1,y0,y3,y4,yg,y5]]
set_option maxHeartbeats 0 in
theorem stop_l_8_1:LN true stop_T 8 stop_d_8_1:=lSF (nl:=1) (nx:=stop_x_7) (dH stop_P 806 49 [0xae141814a122fc923121221e18e1411412202a1012a212ae510131a121211a141414141122102b312201220102be12812212128e140d7040d70d7040e2d7700d,0x770e34e50840e2448140084e1088480418341834008048e00834183418004008500810e1870e1440efc01e50e210e4101e10e61010ef3010ea20e21010101010,0x10e21700110e1bc00bc1e501101e6001e20110e21e20e1101e0b401e6001001100130e1120e1110e11e5010e510ef701e10e210010efd020eff01e10e11e1010,0x10e91e1010e410e010ea10e420e2401010202010e2ce700ce70e31e50140441144114001e201211011220e110e120112e0ba01221122112001e10e1b430e1b4,0x3b300b34114122de23121221e1be00be4b301b3012002a001202b30e6121b3131211b3112014040010e22ba120012020a0022302be1201020e0220e710e040e0,0x30e010e810e0fca0ed30ec3e100ce0e0f13cef13ce0e53e10e330ef1010e040e030e010e010e030eff08e50e5b4e10efc010ef1040e010e010e020e820e010e7,0x1e10e11e10e51e10e320ea30e2f30f00f30f30f002b4b42020ea20eca0e0b30e020e030ef002b4f0020ef50b00b01010e5b40b4f03f0df0df0300fcbb4fccb4c,0x70e51040033001101030e9f03f030f0d0c70e5b40e5b4fcd88b43e1030ea40ef213e10e6b60efa1d5e50e41040e3d5e10e43010ec1030ed70ea10e040e030e01,0xe810e0f700ed30ee3e10e1f708f7080e2b90e33e10e330e5]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8:List (List Nat):=(stop_d_8_0 ++ stop_d_8_1)
theorem stop_l_8:LN true stop_T 8 stop_d_8:=(LNa stop_l_8_0 stop_l_8_1)
def stop_x_8:=t16 stop_d_8
set_option maxHeartbeats 0 in
theorem stop_n_8:80=stop_d_8.length:=by decide +kernel
def stop_d_9_0:List (List Nat):=[[y1,y0,yc,yp,y3,y2,y4,y5],[y1,y0,yc,y3,y2,y4,yn,y5],[y8,y1,y0,yc,y3,y2,y4,y5],[yS,y1,y0,yc,y3,y2,y4,y5],[y1,y0,yc,y3,y2,y4,y5,yU],[y07,y1,y0,yc,y3,y2,y4,y5],[y1,y0,yc,y3,y4,yg,y5],[yr,y1,y0,yc,y3,y4,y5],[y1,y0,yc,y3,y2,y4,y5,y0z],[y03,y1,y0,yc,y3,y2,y4,y5],[y6,y0,y3,y2,y4,yl,y5],[y6,y0,y3,y2,y4,y5,yA],[y6,y1,y0,yp,y3,y2,y4,y5],[y6,y1,y0,y3,y2,y4,yn,y5],[y8,y6,y1,y0,y3,y2,y4,y5],[yS,y6,y1,y0,y3,y2,y4,y5],[y6,y1,y0,y3,y2,y4,y5,yU],[y07,y6,y1,y0,y3,y2,y4,y5],[y6,y1,y0,y3,y4,yg,y5],[yr,y6,y1,y0,y3,y4,y5],[y6,y1,y0,y3,y2,y4,y5,y0z],[y03,y6,y1,y0,y3,y2,y4,y5],[y1,yR,y3,y2,y4,y5],[yC,y1,y3,y2,y4,y5],[y8,y1,y0,yf,y2,y4,y5],[y0l,y1,y0,y3,y2,y4,y5],[y1,y0,y3,yf,y4,yg,y5],[y1,y0,y3,y2,y4,y0L,y5],[y1,y0,y3,y2,y4,y5,y1c],[yj,y1,y0,y2,y4,yn,y5],[y8,yj,y1,y0,y2,y4,y5],[yj,y1,y0,y3,y4,yg,y5],[yr,yj,y1,y0,y3,y4,y5],[yj,y1,y0,y3,y2,y4,y5,y0z],[y03,yj,y1,y0,y3,y2,y4,y5],[y1,y0,y3,y2,y4,yl,yn,y5],[y8,y1,y0,y3,y2,y4,yl,y5],[y1,y0,y0g,y3,y2,y4,y5],[y1,y0,y3,y2,y4,yl,y5,yU],[y07,y1,y0,y3,y2,y4,yl,y5],[y1,y0,y3,y4,yl,yg,y5],[yr,y1,y0,y3,y4,yl,y5],[y1,y0,y3,y2,y4,y5,y4f],[y2y,y1,y0,y3,y2,y4,y5],[y4g,y1,y0,y3,y2,y4,y5],[y8,y1,y0,y3,y2,y4,y5,yA],[y1,y0,y0T,y3,y2,y4,y5,yA],[y1,y0,y0T,y3,y2,y4,y5],[y1,y0,y3,y4,yg,y5,yA],[yr,y1,y0,y3,y4,y5,yA],[y03,y1,y0,y3,y2,y4,yA],[y1b,y1,y0,y3,y2,y4,y5,yA],[y1b,y1,y0,y3,y2,y4,y5],[y1,y0,y3,y2,y4,y1d,y5],[y1,yo,y0,y2,y4,yn,y5],[y8,y1,yo,y0,y2,y4,y5],[y1,yo,y0,y3,y4,yg,y5],[yr,y1,yo,y0,y3,y4,y5],[y1,yo,y0,y3,y2,y4,y5,y0z],[y03,y1,yo,y0,y3,y2,y4,y5],[y1w,y1,y0,y3,y2,y4,y5],[y1,y0,y3,yb,y4,yg,y5],[y1,y0,y3,y2,y4,y2A,y5],[y8,ym,y1,y0,y2,y4,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_0:LN true stop_T 9 stop_d_9_0:=lSF (nl:=80) (nx:=stop_x_8) (dH stop_P 5888 27 [0x10efe010e1101001e50e820e050e070e02010e010e010e010ef2010e11db0e11f080e81e1010ef50b1e01b10b10b1b1100bf00bf010e2bf700bfbf0e31b1b1,0x1b111bf1e201b10bf711bfbf11b10011b12b1031bf3302130212030b10d30b106bf7bf70033bfbf3300bf50b10d30b10c71e1010110e210e1bf01f0abfbf0bfb,0xf11bfbf11bf001e10e1bff450e1bfbf110e1171e82010501021e070e01e7bf110e11f45161e0010411001001010e61ea01101001e1201e1301e001e00106010b,0xd010b0010bd01e2001101010e1101e0f1c010010ec10e070e030e050e030e0700bf0e11db0e1bff080ea60ef60601e50e620e030e030e020ef001e10e210ef30,0x80efe0801e50e61070e21020e030e030e020ef3070e030e030e051e10e410e3bf0e9bf0e210ef8010e010e020e050e020e070010e010e010ea10ef60101e50e6,0x10e010e010e010ef001e10e810ec7e017070771070e27010e21771e101701e1700112031302070b707061702120b7070b7070b70f0a101e200f45dbadb0e1db0,0x1bf00abfabfabf30b303aabfe1dbdb7bf00f08ae20a0ae00bf0e6ae1bfbfa0aa0a00ae003bf30b30a0b30a060a0b30a0b30bff1c0f4500bf0e380efe0608e50,0xe670e210d60e0b00e0d60e0d60ef3070e050e070e05f1df71f31f1d0e610e2bf0e8bf0e210ef70150e1770e070e050e060e070e0bf0e010e11db0e1bff080e56,0xef8060b2e50e6b20e0b20e0b20e0b20ef00f46f71f47f710ef7076605050505060500560605005650e175757575055705760506567005cbf04f04cb0f1ef1f0,0x6006c200c20f04f20cbf2106006cb00c20770e3bb0f320755050505050e2b00500550b005005e07575757505707050557bb0505e0cccdcdcc0b0f220b000b0bb,0xb00cdf23ccf240cc00cdcc00cd0f2500f260e0bb00f330770e240e020e050e070e020e040e010e010e040ef4010e2bb0e070ef70404001e50e740e14c00e14,0xf0e0e81e1040ef60b1bf4b1b1002b143003342034202430b10d30b10600b17b1b1330033b1b1b050b10b00b10c74b10b1e1400b100b1040e0f1e0b10b1700b17,0xe1b00b104b144b14e20b14044b1b144b1b1400b14e1040440e240e1c404f27c4f120c4cb44c4cb44c4004e10e1c7b00e1c4b001024e0511420407140e147141,0x414140e014141414e0b1140e14b00114e000124400431104110144040bc0406040bc040bc44011611004004010e0f1f0bc0e0f220bc0141141e201404001e200,0x4404010e140144f28040010e430e050e030e070e2bb0e270e050e0400b10e14c00e1cbf0e0ed60e030e020e020e030ef4060ef204e50e54e10e240ef60d80e03,0xe020e020e030ead80e2b00e070e030e030e050e380efa04e50e6b0040e254e10e440e3b00e9cb0e240ef0020e050e020e070e840e040040e040e040ed40e040,0xe010e010e040ef4010ef201e50e51e10e840ed7747702430342070b707060742024b7070b7070b74707e14070e0f200707040e0f230704e107404e20070f2740,0x4e200c2c0ac00e1c000403ab3a30aa00ae2cbf12cbf12c0c07cb00c20ae20aa303ab30a0b30a060a0b30a0b3aa0ae20a0e0f210a0e0f240a0ae10aa0a00a0f12,0xf280c200f120e660e0b00e0f0b0e0f310e0f1d0ef1070e050e070e050e380ef70bb0e0700c2b0b08c28c280e640e25fceb0fcfb00e640e2b00e8cb0e240ed70e,0x50e060e070e2bb0e270e1550e1470e0b00e040e14c00e1cbf0e0e860e0b00e0d00e0d00e0d00ef4060ef00f260e1b2e50e5fd06cb0fd06db00ef707e13e57bb,0x7bb7b67b03e253e17b87b87b6b87b0b63e5f343e4f353e4b0b6b6b05e13e55e53e55e53ebf363e4b0b6b6b02700672bc525bd3632e13e0200b060600223020e6,0x3bd3f34003e12230bcbd0b000bc3020060e030030b6002f2933030020e270bb0207bd705bc5073203e002330232030330b00b60b60b0606030303030e0bb00bb,0xe13e50bcbd0b000bc3e103e003300303f3733030030e1707027233020220e17020e223e02b7373f3503033b73f360b770722b7700b73e00332f2902e2003060,0x30f37033fd06f02e0030b9030b903e10e1b9002b10b1020b10b1020e0bb00bb070307030e12d5b12b122f070d3b1007d35b1705b100c32e102d522002d532203,0x200d502f38f07f3900322f07302f070020220e2b00f2a0f720b0d808020b00dd020e4bb00b6070307032b0b02dd22dd0880b00d80b0b6870507852e10b0b62f4,0x8022002b0220302b0302f3addf490b0002dd30203220e260f2a060f730220330b1d30b1b10202060e0636300b60b60b10b103020e2370330e232230d3b103e25,0xb100b002f4a33032323002e10e1300301225120212020227115121e2223100202302101bd01010202002600f4802040102010e61e1014040010122f4b020010e,0x223021b70217122020f38020602120212020f3a020b9401012022720e12010e211b711201401e1400102f4a1201e20022320e1200103e2033003e22332e13003,0x330ab3b30b3aa2a3060f390f2b060be0f490f2b0bea0a02a03e10e523e02b30b3a0a00b30332f4b020030e780e0c20060e0f310e0f1d0ef1020e0f2a0e020e0,0xb50e7b00ef20b6b0b6b0b6f0bd6f0bd6f0b0e640e21b6b0b6b00e810e230e830e210ed20e0f740e060e020e2bb0e250e010e040e1330e1120e1120e1330e980e,0xb20060e0f470e0f460ef8060ebb2b0d0b2d0d0b2d0b2d00e5b6b0b6b00ef90b160b10f1eb100b100b10b100b160b106066b176600b1700d4bb0e1b1b1c4b1b1,0xd3b1d3b1c406d3b106b1b10d30b166b17c45b17d35b100c7c4e10606d4006266030263630e0c70e1c406e1063020362c4cbc4f04c4cbc4f04c400c70b1b166d4,0xe16e10033b173300220609060c7c7b50e1c4b5670b40bb006676bd7bc5bc5bd70e0d4cbb4f04fd072f04b4cb6d466172030301026363b4b50e1b4b566060f1f,0x600600606006606060660e1bdbdbcbdbdbcbdbcbdbc06bc60664010461bd00bcd4b4d4b4006d4060616203016363b40e1b406e1063010361b400b40660e26090,0x60b041141226231212621221126e5121517121e5414141411221212121212261223122f75122b01e226122121221226121216e10f020efb060e4bbd4c4c48c48,0xd4c400d80e1f020e280e29070e25c4e10e420e23090e3b50e530e220e2cb0e2f040ef8060e030e030e0bb0eb50e0700b50e0f040e0cb0e820e0b00e020e060e1,0xf020ef80f02c7c78d48f02800f020e140e210e1d4c7d4c70e410e230e290e530e210ef1076070f207070076070606676070f0c0e17b77b706b7706770b707667,0xb77b7700b7066062030263f0cf04f04f0cb500b507766f0c0e1660272030609060b9b500b5a0f3b0a6ab3cbacbd4cbd46f0c6a30c00366cb00b5a60a0f21a0a0,0xa60a060660e1ab3ab306b3a06aa0b30a66a00b3066066030f2b63b500b50aa0e2609060be6f2c060bb60606060e7b5b5d68d68d68d680880800887050785f96,0xf97f97f960990b500b5bb20302bb309e10b500b5bb30203bb206006009bb066070606070765066702630362036202630606070606966060f3260606060e46006,0xb28b28b28b280660b2008f98f99f99f980660b500b506e10b500b5006006122bb12231215121712212121212122312261229122b0411412bb21221126e296b41,0x211bd1e241414141e32212612912e01229121216b46b4670e167bd7bc5bc5bd70e0c6ccc6cdc6cdc6ccb0e20f4c0f4d00b09b09c61c120b40bb0102b4b4c1f76,0x6f14060f226006006060e36b0060b00b0b0bdbdbcb0bdbcbdbcbdbc0bcbd0b00bc0bcbcbd40104bc1c6b0c6b000b0b00b00b00e1b0c6103030102b030c69e00b,0xb0fd07c30103c6106006006090609066c1c1080bbc6700b0700c600b000c10c60e3c1b00c10b00b0b0c6785c1785c6f02b0b0b68c18c680880b00fd07d0b0,0xc1840104810e0c6ccc6cdc6cdc6cc00c1f77c6c100b0b00e1b0e23c6b0c6b00b0c60b00e1b00b00b60102b0b00c6f4ec1c10b000b0c1c1010c1c610c100f4f00,0xc10bb0b50c10c1c141141229231212b62122112c1bbc1b5b0c1c1b0121517121211b61e24141414112212121212122f9a1226122512231e221212b612e0122f5,0x12121b0b5b5b07f0f070f237070e2707007b9070b90b9b97b77b70b7707b77b770b70b7b7770b707b7b70b990f05cdcdb9b900b9f4e20302b9399f050600600,0x6090609b9900f05cdf05f05020f05cd2077a00aab3ccaccbeccf109f059cc0f100be9cc30f1003c1f10af150a0f24a0a0e3abe0a0be0bebeab3ab30b3a0a0b30,0xb3b3aa0b30ab3b30be90be00bec1f50030f2bbe3060060060906090aa07060067065066060606606606607060065566060f2660606060e36b5b28b28b28b2806,0x60b2008f9bb6f9cb60660f4f00b606e10f9b00f9c0606006f510e670e050e0c10e0b00e0cc0e0cd0e750e260e06080efa0d2c3d28d28d280e680d20e28c1c3c1,0xc30e6c10e2c30e8c10e2c10e4f510e3bb0e090e17090b007d27058507c1203c3302c1302c12030bb90b00f9d550706e0f9d060f3360606060e0bb0090e1d2c3d,0x28d28d2808d20d200c3c1c3fd085c30c390c300c3099c190c300c3060906907e12c972722f1b7b8b87bab877b8bb77c2bb7b87ba2c972722f1b77c277ba73c25,0x73ba67c27ba2e3c922ba22c9322ba32c92baba22f52f53f1bf3c22c2322f1b322ba2f1b2e1bae2b0c2f78c2f9ebab02b1e02b1e43223b1e13e1b1e13e02e2b1b,0x12b163b132b1b1b6fd0882b1e03223b1e13e2b1e232f5433232323232e1b0babab03e11212112251212112512121e1223121212bd2124bd11bd42112bcbdbcbd,0xbcbdbcbd1231e22e01226122f79f7912e01e1414141412122f5512121bae11227271247117412217e121127e112312212e0f52f5312e0691212121212e0f7af7,0xa12e0b9917212124141e2414112f541221e2212232b9babab921213e123e223e42332e13e12ae22ae42332ae53e02a32aaf3c2aa62ae0f7bf7b2ae0be93e22ae,0x62332f5532323bebababec26c20c26c20c2c288d6c2b6b0b0b6d6e18baba8b088b0b478d687b4bab0e08e0c2e0f31c2e0f1d80bae180b0b08c20f7880b0bab0b,0x5b41b428c20f788102b4bab4b5b08b0e088c28c28e2b088b084818481b6b0b6b08b0bab4bab0e2b41b0381b038bae18b088b0b438183b41b0bab08bab0e28b2b,0xab27b2e27b2012b2bab2f7cb20b26b2b212b24b2ba15b21b2b24781b0ba33b03b4ba1283baba1281baba33b0e08babab26b20b26b20b2efb08b2e0f47b2e0f46,0xb20b2bab2e00b2e10f9eb20b2b2b0b5b2b2b0b2edb6b0b6b08b0bab4bab0e28bae18b088b0e08bab0bab047554557474542474243434243424243e14b08b64b6,0xb0b0455443e04534435e5454434e35545545454e233433434334f7d3343434b088b0411413e01b74713134b77b77b7711b77b77b717213121224141e24141133,0x13131e231346134f7d131fd08c1212134b9134b913e1b9e21b917117133131137b8b87b4b8771bb17b4bb7b67b01e5771771171512167171e333133121312131,0x31331f7e3311312131231313e0b0b4b4b0e01b6b4b61b01f7f31bd1bc115151e23e01b41b041bd4311221e143141641b643141143113bcbdbcbdbcbdbcb01e14,0x141414131f3d3313131b0b4b4b0]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1:List (List Nat):=[[ym,y1,y0,y3,y4,yg,y5],[y1,y0,y3,y2,y4,y1H,y5],[y1,y0,y3,y2,y4,y5,y1I],[y9,y1,y0,y3,y4,yg,y5],[yr,y9,y1,y0,y3,y4,y5],[y9,y1,y0,y3,y2,y4,y5,y0z],[y03,y9,y1,y0,y3,y2,y4,y5],[y1x,y1,y0,y3,y2,y4,y5],[y1,y0,y3,y2,y4,yK,yn,y5],[y8,y1,y0,y3,y2,y4,yK,y5],[y1,y0,y1J,y3,y2,y4,y5],[y1,y0,y3,y2,y4,yK,y5,yU],[y07,y1,y0,y3,y2,y4,yK,y5],[y1,y0,y3,y4,yK,yg,y5],[yr,y1,y0,y3,y4,yK,y5],[y4h,y1,y0,y3,y2,y4,y5],[y1,y0,y1K,y3,y2,y4,y5],[y0d,y1,y0,y3,y2,y4,yn,y5],[y0d,y8,y1,y0,y3,y2,y4,y5],[y0d,y1,y0,y3,y2,y4,y5,yU],[y07,y0d,y1,y0,y3,y2,y4,y5],[y0d,y1,y0,y3,y4,yg,y5],[y0d,yr,y1,y0,y3,y4,y5],[yQ,y0,y3,y2,y4,y5],[y1,y0,y4i,y2,y4,y5],[y1,y0b,y0,y3,y2,y4,y5],[y1,y0b,y0,y2,y4,y5],[y8,y1,y0,y3,y2,y4,y5,y0h],[y1,y0,y3,y2,y4,y0h,yU],[y1,y0,y2B,y3,y2,y4,y5],[y1,y0,y3,y4,yg,y5,y0h],[yr,y1,y0,y3,y4,y5,y0h],[y4j,y1,y0,y3,y2,y4,y5],[y1,y0,y3,y4k,y2,y4,y5],[y8,y1,y0,y3,y2,y4,y5],[y0K,y1,y0,y3,y2,y4,y5],[y1,y0,y3,y4,yn,yg,y5],[y8,y1,y0m,y0,y3,y2,y4,y5],[y1,y0m,y0,y3,y2,y4,y5],[y8,y1,y0,y24,y3,y2,y4,y5],[y8,y1,y25,y0,y3,y2,y4,y5],[y8,y1,y0,y3,y2,y4,y5,y0S],[y1,y0,y3,y2,y4,y5,y0S],[y4l,y1,y0,y3,y2,y4,y5],[y8,y1,y0,y2,y4,y5,yU],[y07,y8,y1,y0,y2,y4,y5],[y8,y1,y0,y3,y4,yg,y5],[y8,yr,y1,y0,y3,y4,y5],[y1,y4m,y0,y3,y2,y4,y5],[y1L,y1,y0,y3,y2,y4,y5],[y1,y0,y3,y4,yg,y5,yU],[y4n,y1,y0,y3,y2,y4,y5],[y07,y1,y0,y3,y4,yg,y5],[y07,yr,y1,y0,y3,y4,y5],[y1,y4o,y0,y3,y2,y4,y5],[y1,y0,y4p,y3,y2,y4,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_1:LN true stop_T 9 stop_d_9_1:=lSF (nl:=80) (nx:=stop_x_8) (dH stop_P 5634 103 [0x43174317122133431f7e43161312121fd08d431b9431b9411413317e2117e212131724141e241411331f3d31e2313e1b9e21b91b1e1255b125b1225b15b15b17,0x55b1755b15b152b15b1b12b1225b155b155b1753b1753b15b152e3cf22822cf32283282cf82f56f44f8028322f44322f44282e18e2b08f578f9f8b0550550205,0x5020e7705070525525225055050505e070307532e10b02022002b0220302b0302f58f6ff590b0002f6f30203220e260f57060f81022122b71227123122122f5,0x6122612121212122f58122b94b711b7412b72127b77b721127b77b712121724141e2414112121e2212232b988b9212123e223e82332e13e12ab3b32b3aa3e02a,0x326b3f802b3b362b3b3f592b3b3beab3aab3a23e02b3ab3ab3ab3ab32a3e2ab3ab3ab3ab323232323be88be86808086b0e088ba8e0f318e0f1d808e20b0b0808,0xb0b08182880f5781028e0b58f0b8e1b6b0b6b0b6f0bd6f0bd6f0b8e1b088b0878e078f0b88b0e08b08e5b088b084818481b6b0b6b08b08b0e281b0381b038e3,0xb088b083818381b08b088b0e28e0c50128e0f828086c5812b278d088b27b24c5815c51b284b881b03b0381838812818833b0e08e0b26c50c50b26b0e0b2e0c58,0x8f47c588f46c5088c5880b0b080c50b0b0b2d0b2b28b2b2b0d0b2d0d0b2d0b2d0b28b28b288b2b0d0b2b2b0b0b2b2b0b2c5b2c5b2c5b2c5b2c5b2b0b6b0b6b08,0xb08b0e28e3b088b0e088b08b0122bb12271213121712212121212122312261229122b0411412b821221127676797b4121171e241414141e32212612912e01229,0x121216b46b4b111b11b4c9b11d3b111f01b16d3b169b1b11d31b1ced3b17b4c9b17c9d3b18b1b41b111b11e2b1b16b1b116166b17c9b811b1711c95b11b11e46,0x116612c2f5a131213c236e018818b46119f3ef01f011e03121312c9f0111b4c911b4181b1e01e06868c2c2c9b81133b173311228c71c98c91c7b4b58e1b4b51e,0xbc1e071e251e2b81eac91e021e031e021e031e081e0b51e3bc1e466bc66bc161e2bc6bc6bc1e961ef3061e021e431181e491eb4168681b01e09114114122527,0x12122121125e5121513121151121e14141414112212121212122b81223122fa0122b01e22f5a12212122122f5b12121bae1da01010da0da010e0d8008dad8001,0x80e4708070d81e5080880e2801011878b8010711851e108818012131213118018e0b58018e001312131280018f010108118e00e260806088c70e11c78e0fa101,0x308031185011010c9010701e001e301e001e00108010600121e0500121e0b0018101010101010e0f020081f5c00110e31e5010110e21001e20181101e701e08,0x1e0801e60011410e11c70e11171171b77176b776b7771b717b7b7711b77b77b71e177677161661f111e0b7717119f3e169121312131e281b57e09b3f1168681,0xf11121213b7b91b7b791b7b5181ab3b3aab3e0af2df01e19f11b7a3b3e03b3f2db588b5ae2b3ab3a6b3a6b3aab3b3aab3b3ab3ab3ab3ab3aa6aa6e2ab3ab36f0,0x196b3f5bb33b3e03b588b5ae06868b3beb3e09b3b3070505070755065702c9303f83203f83202f8330609070605e005050505050e45005e60550505055fd092c,0x9fd093c90c990b500b509e10b500b50090094114122bb271212b821221127b878787cf12131712121171e2414141411221212121212251223122fa2122b01e22,0xf5d12212122122f5e121218e14b1e04b1e04b1b1424b133434b12f5d43424243b1b1c94422b1b1334433b1b1cf54b1b1cf4b1b1c74b1b144b1e04b1b144b1e37,0xb1e07b1e34b144b14e3b1e2644b17b1b144b1b1cf54b14b14e36446e248848b4649e04cfdc44b4cf44b4484e16868b4b58e1b4b514124e034e0314124e0bd4e0,0x64e0114e03441412441e1441e04e094e0b0144bd144714144514144714414141414e0b11448144b5411414bd41441146e2bd6bd141141e2441e164141e34e261,0x4814e014491414168684d80e1d780e042434342434242438e04c7080fa20088c7b04487080304038e0fa340d7040d70d7040e7708070f024e500880804080884,0x487050485854e1088480448048e0b58048e0080048dc0408440e2608060804400424e0b000424e07040cf0407041404141440414041404080406048440e1480e,0x114e111441e1441e0440e14c7401010404010e61e500110104001e20481401404e0801448040010e147e047e04774243434277b74342424ca4779477b947744,0x7747e2447e24e27e26474e0f3f474749464e284b59adc6868b5484a3adcae03aeb3a3af5eaab3ae09ae0beae3dcae0dce19dc7b588b5aef806ae16996b588b56,0x8686565656565656e2565e665565e1fa4fa5fa5fa46996b599b569e16b599b56b56b5b1e13e5b16b16b15b153e5b15b16b15b153eb93e46b56b0122527124114,0x1225261221126e25651215121312212121212122312261229122b0121515121e14141414112121212122912261229122b521229121216b46b42562656562256e,0x256525252e2926292b5522565565e1629e02b52926b56b5110e1171e50e01e7b011010f840011b091e02010501021e0f851bc01101001001010e4bc00bc06010,0x10bc1e7011011b001e700110101010f40001e220101e1301e0901001e00101e00e26010109041dad801d8010b00da010e8de00d81e501801b0b087de0071de1e,0x10b0de1f40012d80021deb09901f41dede01001de0010e6d8deb8007024511541225271212e05121125e5121513121151121e14141414112212121212122f861,0x22612e0b6b812e031e22b6122122b612e1122f8712121b0babab07b701b701070e27010e0b700b7070b7070b71e101701e177b9071b71b7b70b9101e20f410b9,0x9120302139b3f2e0e260b70609b9900f4211f42020b712077a00aab3b3adebebede9f2eb7be00beb330b303b3f2eab30ab30a0a0e4b300b30a0b30a0b3ab3ab3,0xb3a0aabe0ab3e20be90be0de0be9b3f87030b3b330e260b306090aa070505075705e007c2203c2302c2302c22030550b0090706505050505050e65e505e0055,0x5fd09ccffd09dcf0cf90b500b509e10b500b500909066060bb2206020226020060e060e12d4d4267050766d422d40660b500b5220302632e1066260200b563,0x2e003030607030609060b0026e00b50020e1122bb12271215121712212121212e031229122b0411412321221126e296b0121131e241414141e32e2312312e01,0x223121216b46b003307d3505b170233033203320233060f0602070b00b60b60b0b10b10303e003030e0bb0f5f0e23e50d3b10b100b03e10330300303f6033030,0x30e16f0a6f2723e02f4a6e1373e2f60622f616b96b92f543e0269f3e969373e2b7f6122f61b9e1226223e22f612e032332b932e03e06b9b96b9b93ca2e13e0b,0x93e0b933b92b9211220102262267121bc121bd0e012121212e0b4120e12b401140101100200122010e0b40b40e24401e004110023220012e001e002060303060,0xb00b40b40b01211bd1e201404001e2002202010e120122b4020010e22260602206026020e0bb0f140e2bd705bc50722036302f30302e003070303060b00bb0f8,0x80b02bcbd2bd22bc0bcbd0bd00bc2e10b420200b402f89f30f620b40020e11e0bc1e051e021e021e271eab41e081e0b41e241e2411bc1e4bce51e321ea41e521,0xe231e841e041e041e041e981181e4b41e28e11e0bd1e071e051e021e221eab11e0b41e0b4141e241e3bd1e4bcbdbcbdbcbdbcbd1e321e231e841e041e041e041,0xe221ea41ecb411b41e4b41e2b4e1120e12b41218121b40e012121212e0b0112201022b022b0b040101002002010e4f4c00b4060b4060f8a1211b41e201404010,0x114401041e30022020110e010221102030102e00122b402010112201021100b400b406030603011f0208020b00fd0a1020e4f4d009070bb070bb2b0b02f02228,0x880b00f840b09870507852e10b02022002b0220302b03029e00b002022fd0a2302032200900906030603022020bb0207021502171220212021202b002940101,0x202010e61e501404001e20210100201229020010e1200b4282b42e13e02b000b0b03b53fd0a30803020e8300f6332230880b00f400b093bd003302933030023,0x20e26003002201229021200b602002101bd01010202002602310021e52231202022b040102010e61e10140400101229020010e1122f891227121b7121712e1,0x3121212121229122b9411412f292126e12112696b91211f3d14141e2414112e26121e0212912e0326b46b9212123e023e02ab4f622f2b6a2ab4b32b3b4a263e1,0x2beb4929bebe3e523e0232e03e16f1c6f2823e02f4b6e296be2f553e026996be9f95be263e22332936b4969be03366060bb303e003030060e06060e0b0670566,0x73203e00233023203060607020609060b03e50660b000b03e103e060300303633030030e23307bb505bb70233033203320233060f8b0bb06050b60207bb0bb0,0x303e003030e0bb0f640e0b60b603e50d8f020b00d80b0b63e103e0f630300303f8c33030030e1fa60802030e2fa6020e3703030f8c23320880fa7228b90f410b,0x9b93703033b70332902e3b9023e50e26030309b90023fa7020322022070bb0bb07870585073203e002330232030330b0090206fd0a708030303030e63e50880b,0xb03e103e00330030393303003009090020b90207021b70217122020b902060212021202340101020e22010e21e101401e1400102b91201e2202e0b92320e1,0x22002103e003e00a0be0f2b0a0abeb30b3bea2be3060be090603e0003e22332e13003fd0a80802030e623320880be00be0332902be03e10e26e1060bb66060bb,0x6060060e060090606705660762036302630262030606070607090605b2d0b2d0b2d0b2d00660b200b5fa8fa9fa9fa80660b500b506e10b500b50e14114122bb2,0x71212b621221126e296b0121517121211b61e2414141411221212121212231226122912231e22212612912e01229121216b46b0]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9:List (List Nat):=(stop_d_9_0 ++ stop_d_9_1)
theorem stop_l_9:LN true stop_T 9 stop_d_9:=(LNa stop_l_9_0 stop_l_9_1)
def stop_x_9:=t16 stop_d_9
set_option maxHeartbeats 0 in
theorem stop_n_9:120=stop_d_9.length:=by decide +kernel
def stop_d_10:List (List Nat):=[[y1,y0,yc,y3,y2,y4,y5],[y6,y1,y0,y3,y2,y4,y5],[y1,y0,y3,yf,y2,y4,y5],[yj,y1,y0,y3,y2,y4,y5],[y1,y0,y3,y2,y4,yl,y5],[yJ,y1,y0,y3,y2,y4,y5],[y1,y0,y3,y2,y4,y5,yA],[y1,yo,y0,y3,y2,y4,y5],[y1,y0,y3,yb,y2,y4,y5],[ym,y1,y0,y3,y2,y4,y5],[y9,y1,y0,y3,y2,y4,y5],[y1,y0c,y0,y3,y2,y4,y5],[y1,y0,y3,y2,y4,yK,y5],[y0d,y1,y0,y3,y2,y4,y5],[yv,y1,y0,y3,y2,y4,y5],[y1,y0,y3,y2,y4,y5,y0h],[y1,y0,yp,y3,y2,y4,y5],[y1,y0,y3,y2,y4,yn,y5],[y8,y1,y0,y3,y2,y4,y5],[yS,y1,y0,y3,y2,y4,y5],[y1,y0,y3,y2,y4,y5,yU],[y07,y1,y0,y3,y2,y4,y5],[y1,y0,y3,y4,yg,y5],[yr,y1,y0,y3,y4,y5],[y1,y0,y3,y2,y4,y5,y0z],[y03,y1,y0,y3,y2,y4,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10:LN true stop_T 10 stop_d_10:=lSF (nl:=120) (nx:=stop_x_9) (dH stop_P 2180 81 [0x7557575755757575757575757575575757575757575757b853735573557c05379557b85579557b855f08dbdbf08f0af1cf1ef1ff65f20f21f65f08dbf32f08f2,0x2dbf08dbf08dbf65f23f24f657557557b853735573557c05379557b85579557b85575757557575757575f2675575f337557575757575757575f0ec0c0f0ef27f,0x28f34f35f25f36f29f25f0ec0f37f0ef38c0f25c0f0ec0f25f39f2af255e1353e3f063e25bb5bb5b65b03e253b83f723e253f483e1b85b85b05b653e8f3a3eb9,0x3e0f493e093e0b63e1f733e4b0b6b6b03e02b85525b8b8255232c02c02329f06f4a2f06f06929f06f4b2f06b695e1253e05332235bb5bb5bb5b62353253223b8,0x5b85b65b852e23f742f753232332f4c3f4d23232b6f76f77b66df565f266bb6bb6bb6bb65965696996bb69b85b85b85b85655b8656b855bbb86595b85f3bf0cf,0xcf3b6f4ef4f66f9abb3bbf06639f50f5196f0cf52f3bf53663bbc0bb36c09f0cf3b9655696969bbf3c6f549969df6955659b86993639f556399c0d16c0993ca,0x65569b5969b5965656bb6bb6bb6bb6569659696b5b85b85b85b85655965b5595faafabfabfaa6996b599b569e16b599b56b56b55df5e0f335b65bb5bb5bb5bb5,0x9559559e2b85b65b85b8595b85955b855b8b855bbb855f10b6f05b69b6f7c99b6b69f7df7eb63bbf06b639f05f7ff10f3d99f05f109f103bbc0bb3f05c09f099,0x9f569e0bbf3c99f80f575e0257b8752b87b877b87233232237b87b87b87b63e0255232c02c02329b8f9f2b8b8929b8b8f66f662b8b6b89f09353e02532237575,0x75752e23f582f593232332f813f8223232b6f5af3eb65e13e25353e253e15e5353e353e25e53ef6093e0fa03e093e0b63e1f5b3e4b0b6b6b03e0b83e0533b83e,0xbfa13e093e0b63e097e13e57b87b87b67b03e253e2757575753e5f5d3e4f5e3e4b0b6b6b025e025e03e025b8232c02523255fa32559255f8425595e323532532,0x235e5253e05332235e52e2323232332f853f4023232b6f41f86b6757b875797e2b87b87b87b87676797b579b87993739f877399c0d17c0993ca65579b5979b59,0x75757575e0979657575facfadfadfac6996b599b569e16b599b56b56b55ef6195e8f2df11f11f2d9f60f8895f89535e039f62f8a99f11f63f2df8b9535e035c0,0x9f11f2d95b859e1595e0f8c55757b87b8757997b8b8373b8fd10a73b8c07c0b835e079b8f667b8997e2b87b87b87b87b8797b87975757575795e197575dcf3ff,0x3fdc9faefaf99fb0fb199f3ffb2dcfb399f3fdc9e265655fd11165655df5e065e03fd1126355fd113fd1146355c0d165e03ca659655965596565656565656656,0x656565e665e295e1fb4fb5fb5fb46996b599b569e16b599b56b56b55efc195e4f2eb6f42b69b6fb699b6fb7b69f095fd117535e039f42fb8f2efb999f42f2e95,0x35e035c09e1595e2fd11a5b856f0a6f27256fd11b6529233232236e296b529959b825233232236996b599b529fba2329c0d12c0293ca3e029b5929b592e13392,0x933232332939232326b56b5f5ff1cf5ff283e2f743e19f4ef5f9353e2fd11db0b6b6b03f583e59f60fae93b83e25b0b6b6b03e393e8b63e0fbb3edfba3b099b0,0x393e0b63325fd11ffd1202f06f1452b8fd121525fd122b8299232c02c023e129fd123fd1242f8d99f14f1ef14f3423f3a32f7532239f4ff1499f7cf1492f5933,0xf5d232239f88faf99fb6f7992e293e1923fbc2fbd332fbe3fbf232329e13e0fd12a3e053e053e0b83e5d13e2ca3393e093e096f1f6f353e56e296b03e56996b0,0x99b03e793e393e46b56b0f64f20f64f363e59f50f649b0b6b6b0353e2fd12b3e59f62fb09b0b6fb7b6b0b63b83e253e5fbc3e093e6fc03ecb099b0393e2fd12d,0x3b6325b0b62f06b052b8b0525b0b6299232c02c02329b0b62f8db093e0f5cf21f5cf29233232239f51f5c9b0b6b6b0233232239f8afb19b0b6b6b02e23b62fbd,0x3293e1932fc13fc223232b099b0f0ff32f0ff37f0ff73f0ff4c9f52f0f9f0fc0c0d19f7ff0f9f81f5bf5ef859f63fb29d1c0c0d19fb8f7a99fbbfbe9d1c0c0d1,0x9fc0fc19cae09e2c0d1c03ca3f153ca3ca3e1cacad13ca39f15f22f15f38f1533f4d9f53f1599f3df159f8233f409f8bfb399fb9f7b993fbf393fc239e1f2cf2,0x3f2cf39f2cb6b6f76f2cf67f2cf68b599b5b599b5b559f3c95b59f5ab6b6f41f68f67f67f68b599b5b599b5b59959b8b55f68b6f67b6b599b5b599b5b59939f8,0xdb53b59e1b5b599b5b539c093b5c0b599b59b59b599b599656fd13069656995659b86993639fd1316399c0d16c0993ca699b5996f246f2a6b66f776f696f6a6e,0x29f566b59f3eb6b6f86f6af69f69f6a6996b599b5f6ab6f69b66996b599b569e16b599b569b59b599]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_x_10:=t16 stop_d_10
theorem stop_n_10:26=stop_d_10.length:=rfl
def stop_d_11:List (List Nat):=[[y1,y0,y3,y2,y4,y5]]
set_option maxHeartbeats 0 in
theorem stop_l_11:LN true stop_T 11 stop_d_11:=lSF (nl:=26) (nx:=stop_x_10) (dH stop_P 62 30 [0xdff0adff1cdff1edff1fcad1dfcadff20dff21dff32dff09f22f23f24f26cad1d1caf33f27f28f34f09f35f66f09cad1d1caf36f29f37f38f09f39f2af09cad1,0xf72caf48d1cad1cad1f09f3af49f09]) stop_cfg stop_l_10 stop_n_10 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L:Lw true stop_R stop_T 12:=lSr stop_B stop_l_11 (by decide +kernel)

def T_raw : Nat := 9838271684522511080
def wit : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [6, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [4, 8]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [14, 4]⟩, ⟨.not, [15]⟩, ⟨.and, [11, 16]⟩, ⟨.and, [17, 12]⟩, ⟨.or, [18, 13]⟩], 19⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fO T_raw x := wOK wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) 14 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) t) : 14 ≤ t := by
  by_contra! hlt; exact tS2 (T := T_raw) (Tp := stop_T) (V := 14) (p0 := 9) (p1 := 13) (p2 := 29) (p3 := 61) (by decide +kernel) (by decide +kernel) stop_B (by change Lw true stop_R stop_T 12; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_128111__k14

theorem PEqualNP.Outside.V_meta_128111__k14 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838271684522511080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838271684522511080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_128111__k14.upper, PEqualNP.Outside.V_meta_128111__k14.lower⟩
