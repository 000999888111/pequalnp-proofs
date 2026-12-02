import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128293__k13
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


def y0:=0xffff0000ffff0000
def y1:=0xcccccccccccccccc
def y2:=0xffffffff00000000
def y3:=0xaaaaaaaaaaaaaaaa
def y4:=0xf0f0f0f0f0f0f0f0
def y5:=0xff00ff00ff00ff00
def y6:=4294901760
def y7:=0xfafafafafafafafa
def y8:=0xff000000ff0000
def y9:=0xffffffff00ff0000
def ya:=0xffffffffff00ff00
def yb:=0xffff000000000000
def yc:=0xcccccccc0000cccc
def yd:=0xffff0000ff000000
def ye:=0xfafafafa0000fafa
def yf:=16711680
def yg:=0x5050505050505050
def yh:=0xffffffffffff0000
def yi:=0xffff00000000
def yj:=0xaaaaaaaaffffaaaa
def yk:=0x8888888888888888
def yl:=0xaaaaaaaa0000aaaa
def ym:=0xccccccccffffcccc
def yn:=0x7777777700000000
def yo:=0x8888cccc8888cccc
def yp:=0xffffffff0000
def yq:=0xcccc0000cccc
def yr:=0x5555000055550000
def yt:=0xcccc0000cccc0000
def yu:=0x7777000077770000
def yv:=0xfcfcfcfcfcfcfcfc
def yw:=0x5555555500000000
def yx:=0x88888888cccccccc
def yy:=0xaaaa0000aaaa0000
def yz:=0x4444444444444444
def yA:=3435973836
def yB:=0xaaaaaaaa00000000
def yC:=0xf0f0f0f00000f0f0
def yD:=0xcccccccc00000000
def yE:=0xffffffff0000cccc
def yF:=0xff000000ff000000
def yG:=0x55550000ffff0000
def yH:=0xcccc0000cccccccc
def yI:=0xf0f0f0f0fffff0f0
def yJ:=0xa0a0a0a0a0a0a0a0
def yK:=0xffffff00ffffff00
def yL:=0x3300330033003300
def yM:=0x8888cccc0000cccc
def yN:=0x50505050ffff5050
def yO:=0xeeeeeeeeeeeeeeee
def yP:=0xaaaa0000ffff0000
def yQ:=0xc0c0c0c0c0c0c0c0
def yR:=0x5555ffff00000000
def yS:=0xf000f000f000f000
def yT:=0xfff0fff0fff0fff0
def yU:=0xaaaa0000aaaaaaaa
def yV:=0x3030303030303030
def yW:=0x88888888ffff8888
def yX:=0x33330000ffff0000
def yY:=0xffff00ff0000
def yZ:=0x88880000ffff0000
def y00:=0xffffff00ff00ff00
def y01:=0x5500550055005500
def y02:=0x3333000033330000
def y03:=0xfafa0000fafafafa
def y04:=0xaaaaffffaaaaaaaa
def y05:=0xc8c8c8c80000c8c8
def y06:=0xaaaaaaaa00ffaaaa
def y07:=0xcc00cc00cc00cc00
def y08:=0xffffaaaaffffaaaa
def y09:=0xfafafafa0000c8c8
def y0a:=0xaaaaffff00000000
def y0b:=0xfafafafaaaaafafa
def y0c:=0xccccffffcccccccc
def y0d:=0xaa00aa00aa00aa00
def y0e:=0xfafafafafffffafa
def y0f:=0x3333ffff00000000
def y0g:=0x5050505000005050
def y0h:=0xff00ffffff00ff00
def y0i:=0x88aa88aa88aa88aa
def y0j:=0xffffffffaaaaaaaa
def y0k:=0x2222222222222222
def y0l:=0xf000f000f000f00
def y0m:=0xccffccccccffcccc
def y0n:=0xfffafffaff00fffa
def y0o:=0x8888aaaa8888aaaa
def y0p:=0xf0f00000f0f0000
def y0q:=0xddddccccddddcccc
def y0r:=0x88880000cccccccc
def y0s:=0xff77ff77ff00ff00
def y0t:=0x7272fafa0000fafa
def y0u:=0x88888888cc88cccc
def y0v:=0xff00ff00ff0000
def y0w:=0x5050505055555050
def y0x:=0xfafafafaf0f0fafa
def y0y:=0xc0c0c0c0c0c0c0c
def y0z:=0x7070707070707070
def y0A:=0xfff00000fff00000
def y0B:=0x7777ffff0000cccc
def y0C:=0xcccccccccccc0000
def y0D:=0xff000000ff00
def y0E:=0x7777000000000000
def y0F:=0xffffccccffff0000
def y0G:=0xf0f00000f0f0f0f0
def y0H:=0xaaaa0000aaaa
def y0I:=0x8888ccccffffcccc
def y0J:=0xcccccccc00ffcccc
def y0K:=0xffff333300000000
def y0L:=0xcccc000000000000
def y0M:=0xf0f00000f0f0
def y0N:=0xffffffffff00ffcc
def y0O:=0x7777333300000000
def y0P:=0xffffffff8888cccc
def y0Q:=0xf0f0fffff0f0f0f0
def y0R:=2863311530
def y0S:=0x5f005f005f005f00
def y0T:=0xfffff0f0fffff0f0
def y0U:=0xfafa000000000000
def y0V:=0x55555555ffff0000
def y0W:=0x50505050f0f05050
def y0X:=0xffffffffcccc0000
def y0Y:=0xffccffccffccffcc
def y0Z:=0x3f3f00003f3f0000
def y10:=0xfafa00000000fafa
def y11:=0x3232323200003232
def y12:=0xaaaa000000000000
def y13:=0x5050ffff50505050
def y14:=0xffff0000ffffcccc
def y15:=3435921408
def y16:=0xffcc0000ffcc0000
def y17:=0xa0a0f0f0a0a0f0f0
def y18:=0x7272fafa0000c8c8
def y19:=0xaaaaaaaaffff0000
def y1a:=0x8a8a8a8a8a8a8a8a
def y1b:=0xa0a0a0a0a0a0a0a
def y1c:=0xffaaffaaffaaffaa
def y1d:=0xcccc8888cccc8888
def y1e:=0xf0fff0f0f0fff0f0
def y1f:=0xecececececececec
def y1g:=0x5555555500ff0000
def y1h:=0xff770000ff000000
def y1i:=0x55000000ff0000
def y1j:=0x5555555500550000
def y1k:=0x8888cccc88cccccc
def y1l:=0xaaaaaaaaaaaa0000
def y1m:=0xccccccccffff0000
def y1n:=4294945450
def y1o:=0xffff000033330000
def y1p:=0x4c4c4c4c4c4c4c4c
def y1q:=0xfcfc00fcfcfc00fc
def y1r:=0xfc00fcfcfc00fcfc
def y1s:=0x7700770077007700
def y1t:=0x30f030f030f030f0
def y1u:=0xafafaaaaafafaaaa
def y1v:=0xbbbbaaaabbbbaaaa
def y1w:=0x7500750075007500
def y1x:=0xceeeceeeceeeceee
def y1y:=0xaaa0aaa0aaa0aaa
def y1z:=0xffffffff0000c8c8
def y1A:=0xffff000088880000
def y1B:=0x77770000ffff0000
def y1C:=0xcccc00cccccc
def y1D:=3422604492
def y1E:=0xaaaaaaaa00ff0000
def y1F:=0xaaaaaaaa00aa0000
def y1G:=0xff00ff0000
def y1H:=0x8888888800008888
def y1I:=0x5555000055000000
def y1J:=0xffffffff88888888
def y1K:=0xffff0000ff00ff00
def y1L:=0xccff0000ccff0000
def y1M:=0xcc00ff00cc00ff00
def y1N:=0xffffccccffffcccc
def y1O:=0xf0f00000f0f00000
def y1P:=0xfcf0fcf0fcf0fcf0
def y1Q:=0xf5f5f0f0f5f5f0f0
def y1R:=0xccccfcfcccccfcfc
def y1S:=0xfafafafa8888c8c8
def y1T:=0x7777777777770000
def y1U:=0x55550000ff000000
def y1V:=0x55555555ff00ff00
def y1W:=0x8888cccccccccccc
def y1X:=0x888888888888cccc
def y1Y:=0x55555555ff005500
def y1Z:=0x5555000000000000
def y20:=0x5555555555550000
def y21:=0xaaaa0000aa000000
def y22:=0xffccffccff00ffcc
def y23:=0xcccc0000cc000000
def y24:=0x7777000033330000
def y25:=0xffffff00ff00
def y26:=0xcccccccc88888888
def y27:=0xaeaeaeaeaeaeaeae
def y28:=0xffffa0a0ffffa0a0
def y29:=0xffaa0000ffaa0000
def y2a:=0xaaffaaaaaaffaaaa
def y2b:=0x5555ffff00ff0000
def y2c:=0x77ff777700ff0000
def y2d:=0x8888ccccaaaacccc
def y2e:=0x88888888ffffcccc
def y2f:=0x888888880000cccc
def y2g:=2004287488
def y2h:=0xaa000000ff0000
def y2i:=0xcccc00000000cccc
def y2j:=0x88888888cccc8888
def y2k:=0x4444444400004444
def y2l:=0xffff8888ffff8888
def y2m:=0xcccccccc00cc0000
def y2n:=0xffffaaaa00000000
def y2o:=0xffffffff0000aaaa
def y2p:=0xffff555500000000
def y2q:=0xffff0000aaaa
def y2r:=0xffccffccff00ff00
def y2s:=0xffffffffaaaa0000
def y2t:=0xffffffff55550000
def y2u:=0xffff0000aaaa0000
def y2v:=0xffff000055550000
def y2w:=0xcccccccccccc
def y2x:=0xcececececececece
def y2y:=0x8c8c8c8c8c8c8c8c
def y2z:=0xe0e0e0e0e0e0e0e0
def y2A:=0x50f050f050f050f0
def y2B:=0x88aaaaaa88aaaaaa
def y2C:=0x888888aa888888aa
def y2D:=0x3300000033000000
def y2E:=0x3333330033333300
def y2F:=0xbbaabbaabbaabbaa
def y2G:=0xfcccfcccfcccfccc
def y2H:=0xf0000000f0000
def y2I:=0xeeee0000eeee0000
def y2J:=0x33000000330000
def y2K:=0x55000000550000
def y2L:=0x7272727200007272
def y2M:=0x8888cccc0088cccc
def y2N:=0xaaaaffff00ff0000
def y2O:=0x5050fafa0000fafa
def y2P:=0x55550000ff550000
def y2Q:=0xfafafafaff00fafa
def y2R:=0xff55ffffff00ff00
def y2S:=0xcccccccc00ff0000
def y2T:=0xf0f0f0f000fff0f0
def y2U:=0xffff3333ff003300
def y2V:=0xccffcccc00ff0000
def y2W:=0x5555ffff0000aaaa
def y2X:=0x55550000ffffaaaa
def y2Y:=0xffffaaaaffff0000
def y2Z:=0xffff5555ffff0000
def y30:=0xb0b0b0b0b0b0b0b0
def y31:=0xc4c4c4c4c4c4c4c4
def y32:=0xdcdcdcdcdcdcdcdc
def y33:=0xa2a2a2a2a2a2a2a2
def y34:=0xf000f000f000f0
def y35:=0xaa00aa00aa00aa
def y36:=0xccccffccccccffcc
def y37:=0xa0f0a0f0a0f0a0f0
def y38:=0x5f5f00005f5f0000
def y39:=0xccc0ccc0ccc0ccc
def y3a:=0x44cc44cc44cc44cc
def y3b:=0xb030b030b030b030
def y3c:=0x8c0c8c0c8c0c8c0c
def y3d:=0x3f003f003f003f00
def y3e:=0xcf00cf00cf00cf00
def y3f:=0xc0c0ccccc0c0cccc
def y3g:=0xc0c0f0f0c0c0f0f0
def y3h:=0xff8aff8aff8aff8a
def y3i:=0xc444c444c444c444
def y3j:=0xbafabafabafabafa
def y3k:=0xff77ffffff00ffcc
def y3l:=0xfffafffaff00ffc8
def y3m:=0x7777777700ff0000
def y3n:=0x4444cccc0000cccc
def y3o:=0x88000000ff0000
def y3p:=0x7777777700004444
def y3q:=0xfffa0000ff000000
def y3r:=0x5050505000ff5050
def y3s:=0x50005000ff0050
def y3t:=0x3333000077770000
def y3u:=0x3333ffff00ff0000
def y3v:=0xaaaaaaaa00008888
def y3w:=0x33000000ff0000
def y3x:=0xaa00aa00ff00aa
def y3y:=0x5050000050505050
def y3z:=0xfafaaaaafafafafa
def y3A:=0xffff0000ffffaaaa
def y3B:=0xff00ffccff00ffcc
def y3C:=2863267840
def y3D:=0xf2f2f2f2f2f2f2f2
def y3E:=0xf4f4f4f4f4f4f4f4
def y3F:=0xbabababababababa
def y3G:=0xeaeaeaeaeaeaeaea
def y3H:=0xafaaafaaafaaafaa
def y3I:=0xa0aaa0aaa0aaa0aa
def y3J:=0x55ff000055ff0000
def y3K:=0x5500ff005500ff00
def y3L:=0xaa000000aa000000
def y3M:=0xaaaaaa00aaaaaa00
def y3N:=0xee00ee00ee00ee00
def y3O:=0xddccddccddccddcc
def y3P:=0xcc00cc00cc00cc
def y3Q:=0x8080cccc8080cccc
def y3R:=0xc4c44444c4c44444
def y3S:=0x2a2a2a2a2a2a2a2a
def y3T:=0xa0aaaaa0a0aaaaa
def y3U:=0x80f080f080f080f0
def y3V:=0x80cc80cc80cc80cc
def y3W:=0x7f007f007f007f00
def y3X:=0x8080808080808080
def y3Y:=0xc000c000c000c000
def y3Z:=0xa8a8a8a8a8a8a8a8
def y40:=0xf300f300f300f300
def y41:=0xa000a000a000a000
def y42:=0xf0f0a0a0f0f0a0a
def y43:=0xa0a0aaaaa0a0aaaa
def y44:=0x2020303020203030
def y45:=0xcccceeeecccceeee
def y46:=0xbbbb0000bbbb0000
def y47:=0x8a008a008a008a00
def y48:=0x7530753075307530
def y49:=0xeee0eee0eee0eee
def y4a:=0x222022202220222
def y4b:=0xdd00dd00dd00dd00
def y4c:=0xeecceecceecceecc
def y4d:=0xdc50dc50dc50dc50
def y4e:=0xfa00fa00fa00fa00
def y4f:=0xeeaaeeaaeeaaeeaa
def y4g:=0xffff0000cc880000
def y4h:=0xc8c8c8c800ffc8c8
def y4i:=0xfafafafa8888fafa
def y4j:=0xffffffff00ff0088
def y4k:=0x88880000cc88cccc
def y4l:=0x8888cccc00cccccc
def y4m:=4278255610
def y4n:=0xffffffffcc88cccc
def y4o:=0x5555ffff55ff0000
def y4p:=0xaaaaffffaaff0000
def y4q:=0x8888888800ff8888
def y4r:=0xfafafafaf0fffafa
def y4s:=0x50505050f0005050
def y4t:=0x77770000ffffcccc
def y4u:=0xfafa0000fafac8c8
def y4v:=0x7777777700770000
def y4w:=0x7777000077000000
def y4x:=0x88008800ff0088
def y4y:=0x5555ffff00550000
def y4z:=0xffffcccc8888cccc
def y4A:=0xaaaaffff00aa0000
def y4B:=0x8888ffffcccccccc
def y4C:=0xaaaa0000aaff0000
def y4D:=0xfafafafa3232fafa
def y4E:=0x50505050dcdc5050
def y4F:=0x33333333ffff0000
def y4G:=0x8888ffff00000000
def y4H:=0xffff7777ffff0000
def y4I:=0x8888ffff88888888
def y4J:=0x5555ffff55550000
def y4K:=0xffaaffffff00ff00
def y4L:=0xffff8888ffffcccc
def y4M:=0xffffff00ff0000
def y4N:=0xff33ffffff00ff00
def y4O:=0xf0f0f0f00000c0c0
def y4P:=0x33333333ff003300
def y4Q:=0xaaaaffffffffaaaa
def y4R:=0xaaaa00000000aaaa
def y4S:=0xccccffffffffcccc
def y4T:=0xf0f0fffffffff0f0
def y4U:=0xf0f000000000f0f0
def y4V:=0xcccccccc4444cccc
def y4W:=0xffaaffaaff00ffaa
def y4X:=0xaaaaaaaa2222aaaa
def y4Y:=0xeeeeeeeeaaaaeeee
def y4Z:=0x22222222aaaa2222
def y50:=0xfafafffffafafafa
def y51:=0xfafaf0f0fafafafa
def y52:=0x5050f0f050505050
def y53:=0x5050555550505050
def y54:=0xcccc00000000
def y55:=52428
def y56:=0xffffaaaaaaaaaaaa
def y57:=0xaaaaaaaaaaaa
def y58:=0xcccccccc8888cccc
def y59:=1431633920
def y5a:=0xd0d0d0d0d0d0d0d0
def y5b:=0xffa0ffa0ffa0ffa0
def y5c:=0xfaf0faf0faf0faf0
def y5d:=0xaafaaafaaafaaafa
def y5e:=0xaa0aaa0aaa0aaa0a
def y5f:=0xccffff00ccffff00
def y5g:=0xa8a800a8a8a800a8
def y5h:=0xa800a8a8a800a8a8
def y5i:=0xffffaa00ffffaa00
def y5j:=0xffff00aaffff00aa
def y5k:=0xff550000ff550000
def y5l:=0xffaaff00ffaaff00
def y5m:=0xff00ffaaff00ffaa
def y5n:=0xff005500ff005500
def y5o:=0xffcc0000ffcc
def y5p:=0xffff3300ffff3300
def y5q:=0xff00cc00ff00cc00
def y5r:=0xff00cc00ff00cc
def y5s:=0xff33ff00ff33ff00
def y5t:=0xaaaa00aaaaaa00aa
def y5u:=0xaa00aaaaaa00aaaa
def y5v:=0xff88ff88ff88ff88
def y5w:=0xee00ee00ee00ee
def y5x:=0xcceecceecceeccee
def y5y:=0xcc44cc44cc44cc44
def y5z:=0xf050f050f050f050
def y5A:=0x88cc88cc88cc88cc
def y5B:=0xf0c0f0c0f0c0f0c0
def y5C:=0x8888000088880000
def y5D:=0x2222aaaa2222aaaa
def y5E:=0xf8f8f8f8f8f8f8f8
def y5F:=0x7000700070007000
def y5G:=0x8f008f008f008f00
def y5H:=0x7474747474747474
def y5I:=0x8f888f888f888f88
def y5J:=0x4c004c004c004c00
def y5K:=0xb300b300b300b300
def y5L:=0x5c5c5c5c5c5c5c5c
def y5M:=0xb3a0b3a0b3a0b3a0
def y5N:=0x40c040c040c040c0
def y5O:=0xf4fcf4fcf4fcf4fc
def y5P:=0xdcfcdcfcdcfcdcfc
def y5Q:=0x54fc54fc54fc54fc
def y5R:=0xae0cae0cae0cae0c
def y5S:=0xba30ba30ba30ba30
def y5T:=0xfc00fc00fc00fc00
def y5U:=0x300030003000300
def y5V:=0x8800880088008800
def y5W:=0xf3f0f3f0f3f0f3f0
def y5X:=0xc0f0c0f0c0f0c0f0
def y5Y:=0xcfcccfcccfcccfcc
def y5Z:=0xc0ccc0ccc0ccc0cc
def y60:=0x8f8f00008f8f0000
def y61:=0x8f8f88888f8f8888
def y62:=0xfff0aaa0fff0aaa0
def y63:=0xbfbfaaaabfbfaaaa
def y64:=0x3f0000003f0000
def y65:=0xccc00000ccc00000
def y66:=0xc0ccc0c0c0ccc0c0
def y67:=0x3030f0f03030f0f0
def y68:=0xaaaafafaaaaafafa
def y69:=0x2020f0f02020f0f0
def y6a:=0x8080c0c08080c0c0
def y6b:=0xdddd0000dddd0000
def y6c:=0xf0f05050f0f05050
def y6d:=0xf0f0c0c0f0f0c0c0
def y6e:=0x44ff444444ff4444
def y6f:=0x3333202033332020
def y6g:=0xb3b3a0a0b3b3a0a0
def y6h:=0x30f0f00030f0f0
def y6i:=0x4444545444445454
def y6j:=0xffccfffcffccfffc
def y6k:=0x3000303030003030
def y6l:=0xffff3030ffff3030
def y6m:=0xaaaaeeeeaaaaeeee
def y6n:=0x6464646464646464
def y6o:=0x5faa5faa5faa5faa
def y6p:=0xec00ec00ec00ec00
def y6q:=0x1300130013001300
def y6r:=0xdfccdfccdfccdfcc
def y6s:=0x20aa20aa20aa20aa
def y6t:=0xa888a888a888a888
def y6u:=0x1100110011001100
def y6v:=0x2020202020202020
def y6w:=0x2200220022002200
def y6x:=0x3000300030003000
def y6y:=0xf400f400f400f400
def y6z:=0x7300730073007300
def y6A:=0x7350735073507350
def y6B:=0xbb00bb00bb00bb00
def y6C:=0xaf00af00af00af00
def y6D:=0xf5f0f5f0f5f0f5f0
def y6E:=0xfaaafaaafaaafaaa
def y6F:=0xfcfc0000fcfc0000
def y6G:=0xf3f30000f3f30000
def y6H:=0xaaaa2222aaaa2222
def y6I:=0xf0f0fcfcf0f0fcfc
def y6J:=0x3333303033333030
def y6K:=0xcfcfcccccfcfcccc
def y6L:=0xaaffaaeeaaffaaee
def y6M:=0xff220000ff220000
def y6N:=0xdfdfccccdfdfcccc
def y6O:=0xa0ffa0a0a0ffa0a0
def y6P:=0xffaaf0a0ffaaf0a0
def y6Q:=0xfdfdfcfcfdfdfcfc
def y6R:=0xdd00cc00dd00cc
def y6S:=0xdddddcdcdddddcdc
def y6T:=0x5555505055555050
def y6U:=0xff72fffaff00ffc8
def y6V:=0xfafafafac888c8c8
def y6W:=0x72720000fafac8c8
def y6X:=0x4040c8c80000c8c8
def y6Y:=0xff72fffaff00fffa
def y6Z:=0x7272727200004040
def y70:=0xfafac8c88888c8c8
def y71:=0x8888c8c80000c8c8
def y72:=0x7272323200003232
def y73:=0x7777323255553232
def y74:=0x55505550ff00fffa
def y75:=0x888888880000c8c8
def y76:=0x7272727200003232
def y77:=0x7777777700003232
def y78:=0xaaaaaaaaff00fffa
def y79:=0xfafa0000fa00fafa
def y7a:=0x3232323200ff3232
def y7b:=0x72720000fafafafa
def y7c:=0xaaaa000000ff0000
def y7d:=0x505050500000fafa
def y7e:=0xfafa8888fafac8c8
def y7f:=0xc8c8c8c8ffffc8c8
def y7g:=0x32323232ffff3232
def y7h:=0xffc8ffc8ff00ffc8
def y7i:=0x3737373700000000
def y7j:=0x5050ffffffff5050
def y7k:=0x3333333300ff0000
def y7l:=0x3333ffff33ff0000
def y7m:=0xcccc000000ff0000
def y7n:=0xffff8888ff008800
def y7o:=0xf8f8f0f0fffff0f0
def y7p:=0x7070f0f00000f0f0
def y7q:=0xf8f8f8f8fffff8f8
def y7r:=0x7070707000007070
def y7s:=0x7070707077777070
def y7t:=0xf8f8f8f88888f8f8
def y7u:=0x4040404cccc0404
def y7v:=64250
def y7w:=0xc8c80000c8c8c8c8
def y7x:=0x3232000032323232
def y7y:=0xff55ffffff00ffaa
def y7z:=0x55000000ff00aa
def y7A:=0xffff555500ff0000
def y7B:=0xffffaaaaff000000
def y7C:=0x3333ffffff00ff00
def y7D:=0x3333ffff00330000
def y7E:=0xccccffffcccc0000
def y7F:=0xffff3333ff00ff00
def y7G:=0xcccccccc88cc8888
def y7H:=0xcccc000000cc0000
def y7I:=0xccffcccc00ffcccc
def y7J:=0xcccc8888cc888888
def y7K:=0xffff888800000000
def y7L:=4294936712
def y7M:=0xffffffff77770000
def y7N:=0xffff888888888888
def y7O:=0xffffffffcccc8888
def y7P:=0x3333777700000000
def y7Q:=0xffffaaaaff00aa00
def y7R:=0xaaaaffffaaaa
def y7S:=0xffffffaaff00ff00
def y7T:=16711850
def y7U:=0xffffffffff00ffaa
def y7V:=0xffffff55ff00ff00
def y7W:=0xffff5555ff005500
def y7X:=0xaaffaaaa00ff0000
def y7Y:=0xffffaaaaaaaa
def y7Z:=0x55ff555500ff0000
def y80:=0x5555555500004444
def y81:=0xf0f0f0f00000c0c
def y82:=0xffffff33ff00ff00
def y83:=0xffffffffaaffaaaa
def y84:=2852170410
def y85:=0xffffaaaaffaaaaaa
def y86:=0xaaaa00aaaaaa
def y87:=0xaaaaaaaaeeeeaaaa
def qm:=[y0,y2]
def qD:=[y5,y0]
def qG:=[y0,y9]
def q0p:=[y4,y5]
def q0F:=[y1,y4]
def q1l:=[yv,y5]
def q1P:=[yO,y4]
def q2x:=[y3,y1]
def q0:=y5::qm
def q3:=[y0,y2,ya]
def q5:=y1::q0p
def q8:=y7::qm
def qd:=y4::qm
def qj:=y4::qD
def qo:=y3::q0F
def qz:=[y0,y2,y9]
def qC:=[y3,y1,y5]
def qJ:=y1::qm
def qP:=yd::qm
def q0h:=y0h::qm
def q0v:=y4::q1l
def q0A:=[y0,y00,y2]
def q0N:=[y1,y4,y0]
def q0U:=[y4,y5,y2]
def q0W:=yv::qD
def q0Z:=[y7,y5,y2]
def q13:=[yv,yF,yK]
def q15:=[y5,yb,y2]
def q16:=[y7,yd,y2]
def q1f:=[y1,y7,y0]
def q1m:=[y3,y1,y0]
def q1q:=y7::qG
def q1r:=ye::qm
def q1s:=[y1,yd,y2]
def q1B:=y3::q0p
def q1E:=y0s::qm
def q2d:=[y4,yT,y0]
def q2B:=[y0q,y4,y0]
def q2C:=[y1,ye,y0]
def q2:=y1::qd
def q4:=y1::qj
def qb:=y5::yb::qm
def qc:=y4::q0
def qe:=ye::q0
def qi:=[y5,y0,y2,yh]
def qk:=[y1,y4,yd,y2]
def qp:=y7::q0
def qq:=y1::q8
def qs:=y3::q5
def qu:=y1::q0U
def qv:=y1::q16
def qw:=y3::q0N
def qx:=y1::q1r
def qy:=[y0,y2,ya,yh]
def qA:=y1::y4::qG
def qE:=y1::q0
def qL:=[y5,y0,y2,yE]
def qN:=y3::y1::qD
def qT:=ye::y0n::qm
def qU:=y4::q3
def qY:=y1::q1q
def q02:=[y1,y4,yb,y2]
def q05:=[y1,y4,yF,yK]
def q0e:=y1::ye::qG
def q0i:=y3::y4::qG
def q0k:=y1::yI::qm
def q0n:=[y3,y1,y4,y2]
def q0q:=y3::qd
def q0D:=y1::yC::qm
def q0G:=[y1,y7,yb,y2]
def q0H:=[yv,y5,y0,yK]
def q0K:=y7::q3
def q0L:=yc::q8
def q0M:=y1::yS::q0p
def q0O:=y1::ye::qD
def q0P:=[y3,y4,yd,y2]
def q0Q:=y3::ym::qm
def q0S:=[y5,y0,y14,y2]
def q0V:=[y1,y4,y7,y5]
def q0X:=[y3,y1,y7,y2]
def q0Y:=[yg,y3,y1,y2]
def q11:=[y1,y7,yb,y9]
def q12:=[y5,y0,y2,y0P]
def q14:=yv::yF::qD
def q1a:=y1::y0x::qm
def q1d:=[y3,y1,yS,y5]
def q1g:=[y3,y1,yT,y0]
def q1u:=y1::y7::qD
def q1v:=y4::yb::qm
def q1y:=[y3,yc,y4,y2]
def q1z:=[y3,y1,y4,yd]
def q1A:=[y0,y2,yE,y0N]
def q1C:=[y3,y1,y16,y0]
def q1D:=[y3,y1,y0m,y0]
def q1F:=[y3,y1,y10,y2]
def q1G:=y4::y1K::qm
def q1L:=[y1,y7,y0,ya]
def q1Q:=[ye,y5,y0,y1z]
def q1S:=y3::qj
def q1U:=y3::y07::q0p
def q1V:=y7::qz
def q1W:=[y7,yd,y2,yh]
def q1X:=[y0,y2,yE,ya]
def q1Y:=ym::qd
def q22:=yj::ym::qm
def q2b:=[y4,y5,y0,yh]
def q2e:=[y1,y7,yb,y0]
def q2k:=y7::qP
def q2l:=yc::qd
def q2y:=y1::yO::q0p
def q2E:=y1::y0b::qm
def q1:=y1::qc
def q6:=y1::y4::qz
def q7:=y1::qU
def q9:=y1::qp
def qa:=y1::y4::qP
def qf:=y1::q1V
def qg:=y1::q2k
def ql:=y3::q4
def qn:=y1::q0K
def qr:=y3::q2
def qB:=y3::q2l
def qF:=y3::qc
def qH:=y1::qe
def qI:=[y1,y4,yd,y2,yh]
def qK:=y1::y4::yb::qG
def qQ:=y1::q1W
def qS:=y1::yC::q0
def qV:=y1::y7::yb::qG
def qX:=[y1,y4,y5,y0,yK]
def qZ:=y1::y4::yF::qD
def q00:=y1::y7::yb::qm
def q03:=y1::y4::q0A
def q06:=y1::y4::q15
def q08:=y3::y1::q2d
def q0b:=y1::y03::q0
def q0f:=y1::yI::q0
def q0j:=y1::ye::q3
def q0r:=[y3,y1,y4,yb,y9]
def q0s:=y3::y4::qz
def q0u:=y3::y1::q3
def q0w:=y3::qk
def q0B:=y1::y0b::q0
def q0C:=y3::y4::qP
def q0E:=yg::y3::qJ
def q0I:=[y1,y7,y5,yb,y0]
def q0R:=[y3,y1,y4,y0,ya]
def q0T:=yg::y3::yc::qm
def q17:=y3::qA
def q18:=y05::qe
def q19:=[y3,y4,yd,y2,yh]
def q1e:=[y3,y1,y4,yb,y0]
def q1h:=yc::qp
def q1i:=[y1,y7,y0,y2,yh]
def q1n:=y3::y4::yb::qG
def q1o:=y3::y1::yC::qD
def q1p:=[y3,y1,y4,y5,y1c]
def q1t:=y3::qU
def q1H:=y1::y0e::q0
def q1J:=y1::y4::q0h
def q1M:=yc::qe
def q1R:=y3::q05
def q20:=y3::q02
def q21:=[y1,y4,y0,y2,y0j]
def q23:=yj::ym::q0
def q24:=y3::yc::qj
def q25:=yN::y3::qJ
def q26:=y3::ym::q0
def q27:=y3::yc::q0
def q2f:=[y1,y7,y5,y2,yh]
def q2g:=[y3,y1,y4,y2,ya]
def q2h:=[y3,y1,yI,y5,y2]
def q2i:=[y3,y1,yC,y5,y2]
def q2j:=[yg,y3,y1,y5,y2]
def q2m:=y4::qL
def q2n:=y3::qE
def q2o:=y3::y1::yI::qD
def q2r:=[yg,y3,y1,yb,y2]
def q2t:=y3::qu
def q2z:=y3::y07::q5
def q2A:=y3::y0q::qj
def q2F:=y3::yc::q0U
def qh:=y3::q1
def qM:=y3::q7
def qO:=y3::y1::q1v
def qW:=y3::yc::qc
def q01:=y1::y7::qb
def q04:=[y1,y4,y5,y0,y2,y0j]
def q09:=[y1,y4,y5,y0,y08,y2]
def q0a:=y3::q6
def q0c:=y3::qa
def q0d:=[y3,y1,y4,y5,y0,y08]
def q0g:=yg::q2n
def q0l:=y1::y7::qi
def q0m:=y1::y4::qb
def q0o:=[y3,y1,y4,y5,yb,y0]
def q0t:=y1::y7::qy
def q0x:=[y3,y1,y4,y5,y0,y1N]
def q0y:=yg::y3::y1::qz
def q0z:=yg::y3::y1::qP
def q0J:=[y1,y4,y5,yb,y2,yh]
def q10:=[y3,y1,y4,y5,y0,y0T]
def q1b:=[y1,y4,y0,y08,y2,ya]
def q1c:=[y1,y4,y0,y2,y0j,ya]
def q1j:=[y3,y1,y4,y0,y2,yh]
def q1k:=[y3,y1,y4,y5,y2,yh]
def q1w:=yj::ym::qc
def q1x:=y1::y4::qi
def q1N:=yj::q1
def q1T:=y3::y1::y1O::qj
def q1Z:=y3::q9
def q28:=y3::y4::qb
def q29:=y8::y3::qq
def q2a:=y3::yH::qc
def q2c:=[y3,y1,y4,yT,y0,y08]
def q2p:=y3::qK
def q2q:=y3::qI
def q2s:=yg::y3::yH::q0
def q2u:=y3::yc::yC::q0
def q2w:=[y3,y1,y4,y0,y2U,y2]
def q2D:=[y3,yt,y1,y4,yb,y9]
def qt:=y3::q0m
def qR:=y3::q1x
def q07:=y3::y1::y4::qy
def q1I:=y3::yD::y1::y4::y2r::qm
def q1K:=y3::y1::y4::y5::y1o::qm
def q1O:=[y3,y1,y4,y5,y0,y0K,y2]
def q2v:=yg::y3::y1::qb
def s0_T:=0x7e7e7e7e7e7e7e7e
def s0_R:=[0,1,2]
def s0_E:=[(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B:bOK s0_T s0_R s0_E=true:=by decide +kernel
def s0_Z:List SD:=[]
def s0_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s0_t:Tb:=(s0_C.map (mC true s0_Z),[],[[]],[1,2,3,4,5,6],[0,7])
def s0_PM:=[2,4,8,16,32,64]
def s0_QM:=[1,128]
def s0_C16:=t16 s0_t.cuts
def s0_K16:=t16 (s0_t.kws.map mK)
def s0_P:=[[0,5,10,1,2,3,4,6,7,8,9,11,12,13,14]]
def s0_d_2:=[yk::q1P,[y3,y1,y3D],[y3,y1,y5a],[y3,y1,y3E],[y3,y30,y1],[yJ,y1,y7],[y3,y2x,y4],[y3,y31,y4],[y3,y32,y4],[y2y,y3,y4],[y3,yQ,yv],y27::q0F,y33::q0F,y3F::q0F,y1a::q0F]
def s0_x_2:=t16 s0_d_2
def s0_d_3:=[yk::qo,y3::y1::q1P,y0k::qo,yz::qo,yJ::qo,[y3,y1,y4,y7],y1b::qo,yg::qo,y3::yQ::q0F,[y3,y1,y4,yv],y0y::qo,yV::qo]
def s0_x_3:=t16 s0_d_3
def s0_d_4:=[qo]
set_option maxHeartbeats 0 in
theorem s0_L:Lw true s0_R s0_T 5:=by
  have z:∀ s∈s0_Z,SP true s0_R s0_T s:=zN
  have tp:TP true s0_R s0_T s0_t:=mTP2 z
  have c:=mDC2 s0_B tp 0 3 6 2 4 1365 4095 s0_PM s0_QM s0_C16 s0_K16
  have l2:=lSF2 s0_d_2 0 [] (dH s0_P 0 0 []) c (LN0 true s0_T 1)
  have n2:15=s0_d_2.length:=rfl
  have l3:=lSF2 s0_d_3 15 s0_x_2 (dH s0_P 18 22 [0x345611789a22b0b1b2b3]) c l2 n2
  have n3:12=s0_d_3.length:=rfl
  have l4:=lSF2 s0_d_4 12 s0_x_3 (dH s0_P 12 13 [57544366727856]) c l3 n3
  exact lSr2 s0_B l4

def s1_T:=0xacacacacacacacac
def s1_R:=[0,1,2]
def s1_E:=[(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B:bOK s1_T s1_R s1_E=true:=by decide +kernel
def s1_Z:List SD:=[]
def s1_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s1_t:Tb:=(s1_C.map (mC true s1_Z),[],[[]],[2,3,5,7],[0,1,4,6])
def s1_PM:=[4,8,32,128]
def s1_QM:=[1,2,16,64]
def s1_C16:=t16 s1_t.cuts
def s1_K16:=t16 (s1_t.kws.map mK)
def s1_P:List (List Nat):=[]
def s1_d_2:=[qo]
set_option maxHeartbeats 0 in
theorem s1_L:Lw true s1_R s1_T 3:=by
  have z:∀ s∈s1_Z,SP true s1_R s1_T s:=zN
  have tp:TP true s1_R s1_T s1_t:=mTP2 z
  have c:=mDC2 s1_B tp 0 15 4 4 16 4369 65535 s1_PM s1_QM s1_C16 s1_K16
  have l2:=lSF2 s1_d_2 0 [] (dH s1_P 0 0 []) c (LN0 true s1_T 1)
  exact lSr2 s1_B l2

def s2_T:=0x2e2e2e2e2e2e2e2e
def s2_R:=[0,1,2]
def s2_E:=[(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s2_B:bOK s2_T s2_R s2_E=true:=by decide +kernel
def s2_Z:List SD:=[]
def s2_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s2_t:Tb:=(s2_C.map (mC true s2_Z),[],[[]],[1,2,3,5],[0,4,6,7])
def s2_PM:=[2,4,8,32]
def s2_QM:=[1,16,64,128]
def s2_C16:=t16 s2_t.cuts
def s2_K16:=t16 (s2_t.kws.map mK)
def s2_P:List (List Nat):=[]
def s2_d_2:=[qo]
set_option maxHeartbeats 0 in
theorem s2_L:Lw true s2_R s2_T 3:=by
  have z:∀ s∈s2_Z,SP true s2_R s2_T s:=zN
  have tp:TP true s2_R s2_T s2_t:=mTP2 z
  have c:=mDC2 s2_B tp 0 15 4 4 16 4369 65535 s2_PM s2_QM s2_C16 s2_K16
  have l2:=lSF2 s2_d_2 0 [] (dH s2_P 0 0 []) c (LN0 true s2_T 1)
  exact lSr2 s2_B l2

def s3_T:=0x1a1a1a1a1a1a1a1a
def s3_R:=[0,1,2]
def s3_E:=[(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B:bOK s3_T s3_R s3_E=true:=by decide +kernel
def s3_Z:List SD:=[]
def s3_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s3_t:Tb:=(s3_C.map (mC true s3_Z),[],[[]],[1,3,4],[0,2,5,6,7])
def s3_PM:=[2,8,16]
def s3_QM:=[1,4,32,64,128]
def s3_C16:=t16 s3_t.cuts
def s3_K16:=t16 (s3_t.kws.map mK)
def s3_P:=[[0,1,2,3]]
def s3_d_1:=[[y3,y30],[y3G,y4]]
def s3_x_1:=t16 s3_d_1
def s3_d_2:=[y3::q1P,[yz,y3,y4],[y3,yQ,y4],[yV,y3,y4]]
def s3_x_2:=t16 s3_d_2
def s3_d_3:=[qo]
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

def s4_T:=0xbebebebebebebebe
def s4_R:=[0,1,2]
def s4_E:=[(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B:bOK s4_T s4_R s4_E=true:=by decide +kernel
def s4_Z:List SD:=[]
def s4_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s4_t:Tb:=(s4_C.map (mC true s4_Z),[],[[]],[1,2,3,4,5,7],[0,6])
def s4_PM:=[2,4,8,16,32,128]
def s4_QM:=[1,64]
def s4_C16:=t16 s4_t.cuts
def s4_K16:=t16 (s4_t.kws.map mK)
def s4_P:=[[0,1,2,3]]
def s4_d_1:=[[yg,yO],[yz,y7]]
def s4_x_1:=t16 s4_d_1
def s4_d_2:=[y3::q1P,[yz,y3,y4],[y3,y1,y7],yg::q2x]
def s4_x_2:=t16 s4_d_2
def s4_d_3:=[qo]
set_option maxHeartbeats 0 in
theorem s4_L:Lw true s4_R s4_T 4:=by
  have z:∀ s∈s4_Z,SP true s4_R s4_T s:=zN
  have tp:TP true s4_R s4_T s4_t:=mTP2 z
  have c:=mDC2 s4_B tp 0 3 6 2 4 1365 4095 s4_PM s4_QM s4_C16 s4_K16
  have l1:=lSF2 s4_d_1 0 [] (dH s4_P 0 0 []) c (LN0 true s4_T 0)
  have n1:2=s4_d_1.length:=rfl
  have l2:=lSF2 s4_d_2 2 s4_x_1 (dH s4_P 4 4 [272]) c l1 n1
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
def s5_d_1:=[[y1,y2z],[y32,y4]]
def s5_x_1:=t16 s5_d_1
def s5_d_2:=[y1::q1P,y0k::q0F,yJ::q0F,yg::q0F]
def s5_x_2:=t16 s5_d_2
def s5_d_3:=[qo]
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

def s6_T:=0x8ab88ab88ab88ab8
def s6_R:=[0,1,2,3]
def s6_E:=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s6_B:bOK s6_T s6_R s6_E=true:=by decide +kernel
def s6_Z:=[(255,3,[0,2,1],false),(43690,4,[1,2,3],false),(13107,4,[0,2,3],false),(61680,3,[3,1,0],true)]
def s6_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s6_t:Tb:=(s6_C.map (mC true s6_Z),[],[[]],[3,4,5,7,9,11,15],[0,1,2,6,8,10,12,13,14])
def s6_PM:=[8,16,32,128,512,2048,32768]
def s6_QM:=[1,2,4,64,256,1024,4096,8192,16384]
def s6_C16:=t16 s6_t.cuts
def s6_K16:=t16 (s6_t.kws.map mK)
def s6_P:=[[1,2,0,3,4]]
def s6_d_4:=[y34::qs]
def s6_x_4:=t16 s6_d_4
def s6_d_5:=[qs]
set_option maxHeartbeats 0 in
theorem s6_L:Lw true s6_R s6_T 6:=by
  have z:∀ s∈s6_Z,SP true s6_R s6_T s:=zS 0 s6_B s1_B s1_L (zS 1 s6_B s4_B s4_L (zS 0 s6_B s5_B s5_L (zS 4 s6_B s2_B s2_L (zN))))
  have tp:TP true s6_R s6_T s6_t:=mTP2 z
  have c:=mDC2 s6_B tp 4 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) s6_PM s6_QM s6_C16 s6_K16
  have l4:=lSF2 s6_d_4 0 [] (dH s6_P 1 1 [2]) c (LN0 true s6_T 3)
  have n4:1=s6_d_4.length:=rfl
  have l5:=lSF2 s6_d_5 1 s6_x_4 (dH s6_P 17 20 [0xe520021e321e0212342]) c l4 n4
  exact lSr2 s6_B l5

def s7_T:=0x6e6e6e6e6e6e6e6e
def s7_R:=[0,1,2]
def s7_E:=[(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s7_B:bOK s7_T s7_R s7_E=true:=by decide +kernel
def s7_Z:List SD:=[]
def s7_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s7_t:Tb:=(s7_C.map (mC true s7_Z),[],[[]],[1,2,3,5,6],[0,4,7])
def s7_PM:=[2,4,8,32,64]
def s7_QM:=[1,16,128]
def s7_C16:=t16 s7_t.cuts
def s7_K16:=t16 (s7_t.kws.map mK)
def s7_P:=[[0,1,2,3]]
def s7_d_1:=[[y3,y31],[y33,y1]]
def s7_x_1:=t16 s7_d_1
def s7_d_2:=[yJ::q2x,y1b::q2x,[y3,yQ,y1],y0y::q2x]
def s7_x_2:=t16 s7_d_2
def s7_d_3:=[qo]
set_option maxHeartbeats 0 in
theorem s7_L:Lw true s7_R s7_T 4:=by
  have z:∀ s∈s7_Z,SP true s7_R s7_T s:=zN
  have tp:TP true s7_R s7_T s7_t:=mTP2 z
  have c:=mDC2 s7_B tp 0 7 5 3 8 4681 32767 s7_PM s7_QM s7_C16 s7_K16
  have l1:=lSF2 s7_d_1 0 [] (dH s7_P 0 0 []) c (LN0 true s7_T 0)
  have n1:2=s7_d_1.length:=rfl
  have l2:=lSF2 s7_d_2 2 s7_x_1 (dH s7_P 2 2 [1]) c l1 n1
  have n2:4=s7_d_2.length:=rfl
  have l3:=lSF2 s7_d_3 4 s7_x_2 (dH s7_P 4 4 [291]) c l2 n2
  exact lSr2 s7_B l3

def s8_T:=0xbcbcbcbcbcbcbcbc
def s8_R:=[0,1,2]
def s8_E:=[(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s8_B:bOK s8_T s8_R s8_E=true:=by decide +kernel
def s8_Z:List SD:=[]
def s8_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s8_t:Tb:=(s8_C.map (mC true s8_Z),[],[[]],[2,3,4,5,7],[0,1,6])
def s8_PM:=[4,8,16,32,128]
def s8_QM:=[1,2,64]
def s8_C16:=t16 s8_t.cuts
def s8_K16:=t16 (s8_t.kws.map mK)
def s8_P:=[[0,1,2,3]]
def s8_d_1:=[[y0z,y1],[y1p,y4]]
def s8_x_1:=t16 s8_d_1
def s8_d_2:=[yk::q0F,yz::q0F,yJ::q0F,yg::q0F]
def s8_x_2:=t16 s8_d_2
def s8_d_3:=[qo]
set_option maxHeartbeats 0 in
theorem s8_L:Lw true s8_R s8_T 4:=by
  have z:∀ s∈s8_Z,SP true s8_R s8_T s:=zN
  have tp:TP true s8_R s8_T s8_t:=mTP2 z
  have c:=mDC2 s8_B tp 0 7 5 3 8 4681 32767 s8_PM s8_QM s8_C16 s8_K16
  have l1:=lSF2 s8_d_1 0 [] (dH s8_P 0 0 []) c (LN0 true s8_T 0)
  have n1:2=s8_d_1.length:=rfl
  have l2:=lSF2 s8_d_2 2 s8_x_1 (dH s8_P 2 2 [1]) c l1 n1
  have n2:4=s8_d_2.length:=rfl
  have l3:=lSF2 s8_d_3 4 s8_x_2 (dH s8_P 4 4 [291]) c l2 n2
  exact lSr2 s8_B l3

def s9_T:=0xaff8aff8aff8aff8
def s9_R:=[0,1,2,3]
def s9_E:=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s9_B:bOK s9_T s9_R s9_E=true:=by decide +kernel
def s9_Z:=[(13107,4,[0,2,3],false),(52428,4,[0,2,3],false)]
def s9_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,0,1),(3,3,2)]),(0,[(0,0,2),(3,3,1)]),(1,[]),(0,[]),(0,[(0,0,1)]),(1,[(1,0,1)]),(0,[(3,0,1)]),(1,[(3,0,1)]),(0,[(0,0,2)]),(1,[(1,0,2)]),(0,[(3,0,2)]),(1,[(3,0,2)])]
def s9_t:Tb:=(s9_C.map (mC true s9_Z),[],[[]],[3,4,5,6,7,8,9,10,11,13,15],[0,1,2,12,14])
def s9_PM:=[8,16,32,64,128,256,512,1024,2048,8192,32768]
def s9_QM:=[1,2,4,4096,16384]
def s9_C16:=t16 s9_t.cuts
def s9_K16:=t16 (s9_t.kws.map mK)
def s9_P:=[[2,3,16,12,13,14,15,17,18,19,20,0,1,4,5,6],[7,8,9,10,11,21,22,23]]
def s9_d_3:=[[y3,y1,y4,y5b],y0S::qo,[y3,y1,y5c,y5],y2A::qC,[y3,y1,yS,yT],y5d::q5,y5e::q5,y3H::q5,y3I::q5]
def s9_x_3:=t16 s9_d_3
def s9_d_4:=[yJ::qs,y3::q0V,y1b::qs,yg::qs,y0d::qs,q1p,y35::qs,y01::qs,y3::q0M,[y3,y1,y4,y5,yT],y34::qs,y0l::qs]
def s9_x_4:=t16 s9_d_4
def s9_d_5:=[qs]
set_option maxHeartbeats 0 in
theorem s9_L:Lw true s9_R s9_T 6:=by
  have z:∀ s∈s9_Z,SP true s9_R s9_T s:=zS 0 s9_B s8_B s8_L (zS 2 s9_B s4_B s4_L (zN))
  have tp:TP true s9_R s9_T s9_t:=mTP2 z
  have c:=mDC2 s9_B tp 12 31 11 5 32 0x4210842108421 0x7fffffffffffff s9_PM s9_QM s9_C16 s9_K16
  have l3:=lSF2 s9_d_3 0 [] (dH s9_P 2 4 [45233]) c (LN0 true s9_T 2)
  have n3:9=s9_d_3.length:=rfl
  have l4:=lSF2 s9_d_4 9 s9_x_3 (dH s9_P 42 50 [0x134b2b3101001b4b50156b6b7101001b8b901201278019a01]) c l3 n3
  have n4:12=s9_d_4.length:=rfl
  have l5:=lSF2 s9_d_5 12 s9_x_4 (dH s9_P 23 29 [0x10e1345627890e110e210ababbbc]) c l4 n4
  exact lSr2 s9_B l5

def s10_T:=0x3e3e3e3e3e3e3e3e
def s10_R:=[0,1,2]
def s10_E:=[(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s10_B:bOK s10_T s10_R s10_E=true:=by decide +kernel
def s10_Z:List SD:=[]
def s10_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s10_t:Tb:=(s10_C.map (mC true s10_Z),[],[[]],[1,2,3,4,5],[0,6,7])
def s10_PM:=[2,4,8,16,32]
def s10_QM:=[1,64,128]
def s10_C16:=t16 s10_t.cuts
def s10_K16:=t16 (s10_t.kws.map mK)
def s10_P:=[[0,1,2,3]]
def s10_d_1:=[[y1,y3D],[y2x,y4]]
def s10_x_1:=t16 s10_d_1
def s10_d_2:=[y1::q1P,y0k::q0F,[y1,y4,y7],y1b::q0F]
def s10_x_2:=t16 s10_d_2
def s10_d_3:=[qo]
set_option maxHeartbeats 0 in
theorem s10_L:Lw true s10_R s10_T 4:=by
  have z:∀ s∈s10_Z,SP true s10_R s10_T s:=zN
  have tp:TP true s10_R s10_T s10_t:=mTP2 z
  have c:=mDC2 s10_B tp 0 7 5 3 8 4681 32767 s10_PM s10_QM s10_C16 s10_K16
  have l1:=lSF2 s10_d_1 0 [] (dH s10_P 0 0 []) c (LN0 true s10_T 0)
  have n1:2=s10_d_1.length:=rfl
  have l2:=lSF2 s10_d_2 2 s10_x_1 (dH s10_P 2 2 [1]) c l1 n1
  have n2:4=s10_d_2.length:=rfl
  have l3:=lSF2 s10_d_3 4 s10_x_2 (dH s10_P 4 4 [291]) c l2 n2
  exact lSr2 s10_B l3

def s11_T:=0x8ffa8ffa8ffa8ffa
def s11_R:=[0,1,2,3]
def s11_E:=[(0,0,1),(1,13,15),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B:bOK s11_T s11_R s11_E=true:=by decide +kernel
def s11_Z:=[(13107,4,[0,2,3],false),(52428,4,[0,2,3],false),(42405,4,[1,0,3],false),(43605,4,[1,0,2],false)]
def s11_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(0,[(1,0,1)]),(1,[(1,0,1)]),(0,[(1,0,2)]),(1,[(1,0,2)]),(2,[]),(3,[])]
def s11_t:Tb:=(s11_C.map (mC true s11_Z),[],[[]],[1,3,4,5,6,7,8,9,10,11,15],[0,2,12,13,14])
def s11_PM:=[2,8,16,32,64,128,256,512,1024,2048,32768]
def s11_QM:=[1,4,4096,8192,16384]
def s11_C16:=t16 s11_t.cuts
def s11_K16:=t16 (s11_t.kws.map mK)
def s11_P:=[[0,1,6,7,8,2,3,4,5,9,10,11,12,13,14,15]]
def s11_d_3:=[[y3,y1,yS,yT]]
def s11_x_3:=t16 s11_d_3
def s11_d_4:=[yJ::qs,y3::q0V,y0d::qs,q1p,y3::q0M,[y3,y1,y4,y5,yT],y34::qs,y0l::qs]
def s11_x_4:=t16 s11_d_4
def s11_d_5:=[qs]
set_option maxHeartbeats 0 in
theorem s11_L:Lw true s11_R s11_T 6:=by
  have z:∀ s∈s11_Z,SP true s11_R s11_T s:=zS 0 s11_B s10_B s10_L (zS 2 s11_B s4_B s4_L (zE 0 2 s11_B s8_B s8_L (zE 0 3 s11_B s8_B s8_L (zN))))
  have tp:TP true s11_R s11_T s11_t:=mTP2 z
  have c:=mDC2 s11_B tp 8 31 11 5 32 0x4210842108421 0x7fffffffffffff s11_PM s11_QM s11_C16 s11_K16
  have l3:=lSF2 s11_d_3 0 [] (dH s11_P 0 0 []) c (LN0 true s11_T 2)
  have n3:1=s11_d_3.length:=rfl
  have l4:=lSF2 s11_d_4 1 s11_x_3 (dH s11_P 26 26 [0x1560101780101401423103210]) c l3 n3
  have n4:8=s11_d_4.length:=rfl
  have l5:=lSF2 s11_d_5 8 s11_x_4 (dH s11_P 22 30 [0xe1104922ab0330e210e21b1b2b3b4]) c l4 n4
  exact lSr2 s11_B l5

def s12_T:=0xbefcbefcbefcbefc
def s12_R:=[0,1,2,3]
def s12_E:=[(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s12_B:bOK s12_T s12_R s12_E=true:=by decide +kernel
def s12_Z:=[(21845,4,[1,2,3],false),(65280,4,[0,1,2],false),(61455,4,[0,1,2],false),(52275,4,[0,1,2],false)]
def s12_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s12_t:Tb:=(s12_C.map (mC true s12_Z),[],[[]],[2,3,4,5,6,7,9,10,11,12,13,15],[0,1,8,14])
def s12_PM:=[4,8,16,32,64,128,512,1024,2048,4096,8192,32768]
def s12_QM:=[1,2,256,16384]
def s12_C16:=t16 s12_t.cuts
def s12_K16:=t16 (s12_t.kws.map mK)
def s12_P:=[[0,1,4,5,6,2,3,7]]
def s12_d_3:=[y3::yQ::q1l,y27::q5,y3F::q5]
def s12_x_3:=t16 s12_d_3
def s12_d_4:=[y3::yQ::q5,y3::y1::q0v,y0y::qs,yV::qs]
def s12_x_4:=t16 s12_d_4
def s12_d_5:=[qs]
set_option maxHeartbeats 0 in
theorem s12_L:Lw true s12_R s12_T 6:=by
  have z:∀ s∈s12_Z,SP true s12_R s12_T s:=zS 0 s12_B s7_B s7_L (zS 8 s12_B s4_B s4_L (zE 2 3 s12_B s8_B s8_L (zE 1 3 s12_B s8_B s8_L (zN))))
  have tp:TP true s12_R s12_T s12_t:=mTP2 z
  have c:=mDC2 s12_B tp 4 15 12 4 16 18764998447377 0xffffffffffff s12_PM s12_QM s12_C16 s12_K16
  have l3:=lSF2 s12_d_3 0 [] (dH s12_P 0 0 []) c (LN0 true s12_T 2)
  have n3:3=s12_d_3.length:=rfl
  have l4:=lSF2 s12_d_4 3 s12_x_3 (dH s12_P 10 10 [146835587094]) c l3 n3
  have n4:4=s12_d_4.length:=rfl
  have l5:=lSF2 s12_d_5 4 s12_x_4 (dH s12_P 9 11 [0xea123471e5]) c l4 n4
  exact lSr2 s12_B l5

def s13_T:=0x8bffffa88bffffa8
def s13_R:=[0,1,2,3,4]
def s13_E:=[(0,2,3),(1,1,3),(2,1,5),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s13_B:bOK s13_T s13_R s13_E=true:=by decide +kernel
def s13_Z:=[(572662306,5,[2,3,4],false),(202116108,4,[0,3,4],false),(4278190335,6,[0,1,3,2],false),(286331153,4,[3,4,2],false),(3435934515,6,[0,2,1,3],false),(3425946675,6,[0,2,1,4],false),(4042322160,6,[0,1,3,4],false),(252645135,6,[0,3,4,1],false),(4278190080,3,[2,1,0],true),(808464432,4,[0,3,4],false),(3233857728,4,[0,3,4],false)]
def s13_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,1,2)]),(1,[]),(0,[(1,1,2)]),(2,[(1,1,3),(3,1,2)]),(2,[]),(2,[(3,0,2)]),(0,[]),(3,[]),(4,[(2,1,2)]),(0,[(3,1,2)]),(5,[(2,1,2)]),(0,[(2,1,2)]),(0,[(0,1,2),(1,1,2)]),(6,[(0,2,3),(1,2,3)]),(0,[(2,1,2),(3,3,0)]),(7,[(2,1,2),(3,4,3)]),(2,[(1,1,3)]),(0,[(3,1,2),(3,3,0)]),(7,[(3,1,2),(3,4,3)]),(2,[(3,1,3)]),(6,[(3,1,2),(3,4,0)]),(6,[(3,1,3),(3,4,0)]),(2,[(0,1,2)]),(7,[(0,0,1),(1,4,2)]),(7,[(0,0,1),(3,4,2)]),(6,[(0,0,2)]),(7,[(0,0,1)]),(8,[]),(6,[(2,0,2),(1,4,3)]),(6,[(2,0,2),(3,4,3)]),(7,[(0,0,2),(1,4,1)]),(7,[(0,0,2),(3,4,1)]),(6,[(0,0,3)]),(7,[(0,0,2)]),(6,[(2,0,3),(1,4,2)]),(6,[(2,0,3),(3,4,2)]),(6,[(0,2,3)]),(6,[(1,2,3)]),(6,[(2,2,3)]),(6,[(3,2,3)]),(7,[(0,1,2)]),(7,[(1,1,2)]),(7,[(2,1,2)]),(9,[]),(10,[]),(7,[(0,1,2),(1,1,2)]),(7,[(2,1,2),(3,4,0)]),(6,[(2,2,3),(3,4,0)]),(7,[(3,1,2),(3,4,0)]),(6,[(3,2,3),(3,4,0)]),(7,[(2,0,1)]),(6,[(2,0,2)]),(7,[(2,0,2)]),(6,[(2,0,3)]),(6,[]),(7,[]),(7,[(3,1,2)])]
def s13_t:Tb:=(s13_C.map (mC true s13_Z),[],[[]],[3,5,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,27,31],[0,1,2,4,6,26,28,29,30])
def s13_PM:=[8,32,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,134217728,2147483648]
def s13_QM:=[1,2,4,16,64,67108864,268435456,536870912,1073741824]
def s13_C16:=t16 s13_t.cuts
def s13_K16:=t16 (s13_t.kws.map mK)
def s13_P:=[[1,0,7,4,6,27,2,9,11,12,13,19,16,3,25,54],[61,37,57,67,43,58,59,60,62,63,70,36,38,39,65,68],[69,64,66,76,55,5,72,73,74,75,77,78,81,40,41,14],[79,80,82,84,26,32,33,45,71,17,22,42,91,97,98,8],[83,85,86,88,89,90,92,99,103,56,10,87,93,94,95,96],[100,101,102,104,20,21,23,24,31,44,46,47,48,49,50,51],[52,53,105,110,111,15,18,28,29,30,34,35,106,107,108,109],[112,113]]
def s13_d_3:=[y0i::q13,y0i::y1q::qD,y0i::y1r::qD,[y3,y1L,y1q,y5],y0o::q13,y0o::y1q::qD,y0o::y1r::qD,[y3,y1M,y1r,y0],y2B::q13,[y3,y5f,yv,yF],y2C::q13]
def s13_x_3:=t16 s13_d_3
def s13_d_4:=[y0i::q14,y0i::q0H,y0D::y0i::q0W,y8::y0i::q0W,[y3,y1L,yv,yF,y5],y0D::y3::y1L::q1l,yL::y3::q13,yL::y3::y1q::qD,yL::y3::y1r::qD,y0o::q14,y0o::q0H,y0D::y0o::q0W,y8::y0o::q0W,[y3,y1M,yv,yF,y0],[y8,y3,y1M,yv,y0],y02::y3::q13,y02::y3::y1q::qD,y02::y3::y1r::qD,y2B::q14,y2D::y3::q13,y2E::y3::q13,y2C::q0H,y5g::y1::y1q::qD,y5h::y1::y1r::qD,y0i::q05,y0o::q05,y2B::q05,y2C::q05]
def s13_x_4:=t16 s13_d_4
def s13_d_5:=[[y3J,y3,y1,y4,yF,y5],y0d::q1R,y0d::y3::y36::qj,y0d::y3::y0m::qj,[y3K,y3,y1,y4,yF,y0],yy::q1R,yy::y3::y36::qj,yy::y3::y0m::qj,y0i::q0W,y3::y1L::q0W,yL::y3::q14,yL::y3::q0H,y0D::yL::y3::q0W,y8::yL::y3::q0W,y0o::q0W,y3::y1M::q0W,y02::y3::q14,y02::y3::q0H,y0D::y02::y3::q0W,y8::y02::y3::q0W,y2D::y3::q14,[y3,y1,yv,yF,y5,yK],[y3,y1,yv,yF,y0,yK],y3::y1::q13,y2E::y3::q0H,y3::y1::y1q::qD,y3::y1::y1r::qD,[yV,y3,y1,yF,y5,yK],[yV,y3,y1,yF,y0,yK],[yV,y3,y1,yF,yK],y0i::qZ,y0i::qX,y0D::y0i::q4,y8::y0i::q4,[y3,y1,y1L,y4,yF,y5],yL::q1R,y0o::qZ,y0o::qX,y0D::y0o::q4,y8::y0o::q4,[y3,y1M,y1,y4,yF,y0],y02::q1R,y3L::q1R,y2B::qZ,y2D::q1R,y3M::q1R,y2E::q1R,y2C::qX]
def s13_x_5:=t16 s13_d_5
def s13_d_6:=[[y3,y1,y4,y5,y0,y5i],y3J::ql,y0d::y3::qZ,y0d::y3::qX,y0D::y0d::ql,y8::y0d::ql,[y3,y1,y4,y5,y0,y5j],[y3,y1,y4,y5,y5k,y0],[y3,y1,y4,y5,y5l,y0],y3K::ql,yy::y3::qZ,yy::y3::qX,y0D::yy::ql,y8::yy::ql,[y3,y1,y4,y5,y5m,y0],y3::y1::y4::y5n::qD,yL::y3::q0W,y02::y3::q0W,y3::y1::q14,y3::y1::q0H,y0D::y3::y1::q0W,y8::y3::y1::q0W,yV::y3::y1::yF::qD,[yV,y3,y1,y5,y0,yK],y0D::yV::qN,y8::yV::qN,[y3,y1,y4,y5,y16,y0],y5o::ql,y0i::q4,[y3,y1,y4,y5,y0,y5p],y3::y1::y1L::qj,yL::y3::qZ,yL::y3::qX,y0D::yL::ql,y8::yL::ql,y3::y1::y4::y5q::qD,y5r::ql,y0o::q4,[y3,y1,y4,y5,y5s,y0],y3::y1M::q4,y02::y3::qZ,y02::y3::qX,y0D::y02::ql,y8::y02::ql,y3L::y3::qZ,y2D::y3::qZ,[y3,y1,y4,yF,y5,yK],[y3,y1,y4,yF,y0,yK],q1R,y3M::y3::qX,y2E::y3::qX,y5t::q4,y3::y36::qj,y3::qZ,y3::qX,y5u::q4,y3::y0m::qj]
def s13_x_6:=t16 s13_d_6
def s13_d_7:=[y0d::ql,y35::ql,yy::ql,y0H::ql,y3::y1::q0W,yV::qN,[y3,y1,y4,y5,y0Y,y0],yL::ql,q0x,y02::ql,y3::qZ,y3::qX,y0D::ql,y8::ql]
def s13_x_7:=t16 s13_d_7
def s13_d_8:=[ql]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_L:Lw true s13_R s13_T 9:=by
  have z:∀ s∈s13_Z,SP true s13_R s13_T s:=zS 1 s13_B s0_B s0_L (zS 2 s13_B s4_B s4_L (zE 3 4 s13_B s6_B s6_L (zS 0 s13_B s7_B s7_L (zE 1 4 s13_B s9_B s9_L (zE 1 3 s13_B s9_B s9_L (zS 4 s13_B s11_B s11_L (zS 0 s13_B s12_B s12_L (zS 24 s13_B s2_B s2_L (zS 4 s13_B s10_B s10_L (zS 6 s13_B s4_B s4_L (zN)))))))))))
  have tp:TP true s13_R s13_T s13_t:=mTP2 z
  have c:=mDC2 s13_B tp 57 511 23 9 512 (oL [0x40201008040201,0x201008040201008,0x8040201008040,262657]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,134217727]) s13_PM s13_QM s13_C16 s13_K16
  have l3:=lSF2 s13_d_3 0 [] (dH s13_P 0 0 []) c (LN0 true s13_T 2)
  have n3:11=s13_d_3.length:=rfl
  have l4:=lSF2 s13_d_4 11 s13_x_3 (dH s13_P 43 74 [0xb7b7110ba160bbbcb7b2babcbbb5b5160bd110bec6b5b2bdbec6c3c3c7b2b8b2b8b7b5c3b8]) c l3 n3
  have n4:28=s13_d_4.length:=rfl
  have l5:=lSF2 s13_d_5 28 s13_x_4 (dH s13_P 235 122 [0x133ca133ca0e31e04e02e10e5b7babbbc220e1f040110100b5bdb711b5beba7be1e020c6bbbdb26120c3bcb20e32e11e04e00e5c7b8c4c5220e1f0f001e000bf,0xddc711bfcbb88cb6120ccc4b21e020cdc5ddb2ce1bfb5c89beb29cbb299a99a9c89cfaab2b2d01cfd4d4d5d4d400f2ad4c6d4ccb1b2deded6deb100f2bdec3de,0xcdb1b2b0b0a9b0b0b7d1bad11101f190bb1601f190bcb5139d1beb2c7d7b8d71601f1a0c41101f1a0c513bf9d7cbb2cacef059f05dfc8b29d8cfb2d0d8]) c l4 n4
  have n5:48=s13_d_5.length:=rfl
  have l6:=lSF2 s13_d_6 48 s13_x_5 (dH s13_P 1102 9 [0x6e01616e11010f1bf1b0a0a331613e171123310010aa016312172272e3f1cf1cb7ca11313b712ba712ba31e12bb1b3d93ca612bc1b3d92e082e0832313182e11,0x21010505f2c050a0a5b3551131621eb0a0a5f2d11313e16e01616e11010f2e50a0a3e11631381123310010aa0211631282282e2f1df1db5ca11313b512bd812b,0xd612be1dadb31e12c61dadb3ca2e273231317272e1121010505f2f050a0a5b362551e031eb0a0a5f30331e03e000101004c30e31e00e2c700101041141141410,0xe7b8c4c5bf00101004dd0e8cb1e000101041414114110e7cccdcec811c01e3c01e3cf01b81ccc00c00b18b17d0d5d6b1b166b6661616b66c46cd161010d10b6e,0x20b60d0d5d6b1b17b18b1281e0b1221b10e0811b1b10e0b1c1d7b11b1688c188c18c58cec1c1b1b1b2b2271e0b1221b10e0711b1b10e0b1c2f05b16b1177c277,0xc27bf7c8c2c2b1b1b2b2c010d20d21e5b08b07d8f06f07b0b0b660d30d361611010d8f06f07b0b07b08b00b0f00b9b0b000281e0b0221b00e0811b01b06c18b0,0xe10b0b9b9b0b000271e0b0221b00e0711b06b01c27b0e11e90e111313300211210e181050b30e131e00e18080e05510010e11e04e02e110e0c310e010101010e,0x6f10f08f09f0a61610e11010e43316130070212110e01f040e0c70e0700f0400f1e0b30e116310100f01df1f1011013f01b801f0b6f087c401f0b01e1201b908,0xf093dfc5b261201b907f0abfb21e90e31e03e0211210e171050b30e331e00070e0705510010e12e11e04e010e0dd10e010101010e6f11f12f13f1461610e1101,0xe633163121218010e1f0f10f1e0b30e21163100cb0e1f0f00f0400f02df1f1111013f02cc01f036f128cd01f0361201b908f13ceb201e1201b907f143dfc8b2,0x1b5b712f0c1f151f02f01cf01f16ba959d0d8959f0bdca5a3e4bd959d5f06959f03dca5a3e49e1dc9a9f0c959f179599ad69dcf07959f16959f0ddca5adca5a3,0xe0162f176f181d106f0d2efc0f1f55f20f1f55f203e10e5bb858be8580ef403e11e70a0a3e661616610100a0a3e62efc0f2155f22f2155f223e10e5bc757c675,30315643873]) c l5 n5
  have n6:57=s13_d_6.length:=rfl
  have l7:=lSF2 s13_d_7 57 s13_x_6 (dH s13_P 880 25 [0x42411404011202b32e001e02e0b7232ba1e14141e04421141442114414414141414d9b3d9b3d9b3d9b3bbbcb5bd42411404011202b32e001e0232be2e0c6141e,0x44141421e1442141414414414141414f2355f24f2355f245e142411404011202b32e002e0c3232c71e44141414421e04421e04414414141414dbdadbdadbdad,0xbdab8c4c5bf42411404011202b32e00232dd2e0cb1e141e044141421414421e1414414414141414f2555f26f2555f265e11411414b410144141414104b414010,0xcc14010cdb40b40b40b40cec8cfd001140b440b90b90b90b91e14141414110101010d5d6d1d71e10101411411041100114141100100114110e214010ef001e05,0xe10f050e0d80e1101411004f060e81e00e0f070e0f101411010101411411414110e0cc10e01100114100140e6f08f09f0af011e1010141414114110411001e00,0x100140100114110ef305e10f0b0e2f111e000101411004f120ebf130e0f141e1411010101414141141e00e0cd10e010014011001140e5f02f03f0cf151e1d21,0xc01f162115211bb151b81511c0ce1d2d5115011f170151f08151f02d205b350c0b3d255c0d255c03e35f0df18f273e16e1d36b66bc656c4656f3126152616b6c,0x86d3d6656f09656f03615061f320d355b6d355b6d305b350b6b35f0df18f273eb1431332f3331330f343033143033b3b43e10c933f2833f298e1f008c18b5858,0xc58588c1cf8f00d1858f0a858f0cf0055c1f0055c13e81431332f3531330f363033143033b3b43e10c933f2933f287e1f0e7c27bd757bf7577c2d07f0ed7757f,0x1757f15f0e55c2f0e55c23e4]) c l6 n6
  have n7:14=s13_d_7.length:=rfl
  have l8:=lSF2 s13_d_8 14 s13_x_7 (dH s13_P 40 67 [0x4e1c94b44b74ba4bb4bc44b4b54c9bd4be4c64c34c7c9b4c9b4c9b4c9b4b8c4c5bf]) c l7 n7
  exact lSr2 s13_B l8

def s14_T:=0x8e8e8e8e8e8e8e8e
def s14_R:=[0,1,2]
def s14_E:=[(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s14_B:bOK s14_T s14_R s14_E=true:=by decide +kernel
def s14_Z:List SD:=[]
def s14_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s14_t:Tb:=(s14_C.map (mC true s14_Z),[],[[]],[1,2,3,7],[0,4,5,6])
def s14_PM:=[2,4,8,128]
def s14_QM:=[1,16,32,64]
def s14_C16:=t16 s14_t.cuts
def s14_K16:=t16 (s14_t.kws.map mK)
def s14_P:List (List Nat):=[]
def s14_d_3:=[qo]
set_option maxHeartbeats 0 in
theorem s14_L:Lw true s14_R s14_T 4:=by
  have z:∀ s∈s14_Z,SP true s14_R s14_T s:=zN
  have tp:TP true s14_R s14_T s14_t:=mTP2 z
  have c:=mDC2 s14_B tp 0 15 4 4 16 4369 65535 s14_PM s14_QM s14_C16 s14_K16
  have l3:=lSF2 s14_d_3 0 [] (dH s14_P 0 0 []) c (LN0 true s14_T 2)
  exact lSr2 s14_B l3

def s15_T:=0x8aea8aea8aea8aea
def s15_R:=[0,1,2,3]
def s15_E:=[(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s15_B:bOK s15_T s15_R s15_E=true:=by decide +kernel
def s15_Z:=[(61680,4,[0,1,3],false)]
def s15_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s15_t:Tb:=(s15_C.map (mC true s15_Z),[],[[]],[1,3,5,6,7,9,11,15],[0,2,4,8,10,12,13,14])
def s15_PM:=[2,8,32,64,128,512,2048,32768]
def s15_QM:=[1,4,16,256,1024,4096,8192,16384]
def s15_C16:=t16 s15_t.cuts
def s15_K16:=t16 (s15_t.kws.map mK)
def s15_P:=[[0,1,2,3,4,5,6,7,8,9,10,11,12,15,13,14]]
def s15_d_3:=[y0z::qC,[y3,y1,y4,y5v],y1s::qo,[y3,y1,y2z,y5],[y3,y1,y3N,y4],y5w::qo,y3::y5x::q0p,y3::y5y::q0p,[y3,y1,y5z,y5],y3::y3O::q0p,y5A::q1B,y37::qC,y1t::qC,[y3,y1,y5B,y5],[y3P,yL,y3,y4]]
def s15_x_3:=t16 s15_d_3
def s15_d_4:=[yk::qs,y3::q2y,y0k::qs,yz::qs,y0d::qs,q1p,y35::qs,y01::qs,q2z,[y3,y1,y4,y5,y0Y],y3P::qs,yL::qs]
def s15_x_4:=t16 s15_d_4
def s15_d_5:=[qs]
set_option maxHeartbeats 0 in
theorem s15_L:Lw true s15_R s15_T 6:=by
  have z:∀ s∈s15_Z,SP true s15_R s15_T s:=zS 4 s15_B s14_B s14_L (zN)
  have tp:TP true s15_R s15_T s15_t:=mTP2 z
  have c:=mDC2 s15_B tp 1 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) s15_PM s15_QM s15_C16 s15_K16
  have l3:=lSF2 s15_d_3 0 [] (dH s15_P 0 0 []) c (LN0 true s15_T 2)
  have n3:15=s15_d_3.length:=rfl
  have l4:=lSF2 s15_d_4 15 s15_x_3 (dH s15_P 22 28 [0x12340567809ab00b10b3b40b2b2]) c l3 n3
  have n4:12=s15_d_4.length:=rfl
  have l5:=lSF2 s15_d_5 12 s15_x_4 (dH s15_P 18 23 [0x12340e156780e39ab0b10e3]) c l4 n4
  exact lSr2 s15_B l5

def s16_T:=0x8afe8afe8afe8afe
def s16_R:=[0,1,2,3]
def s16_E:=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s16_B:bOK s16_T s16_R s16_E=true:=by decide +kernel
def s16_Z:=[(13107,3,[0,2,3],false)]
def s16_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s16_t:Tb:=(s16_C.map (mC true s16_Z),[],[[]],[1,2,3,4,5,6,7,9,11,15],[0,8,10,12,13,14])
def s16_PM:=[2,4,8,16,32,64,128,512,2048,32768]
def s16_QM:=[1,256,1024,4096,8192,16384]
def s16_C16:=t16 s16_t.cuts
def s16_K16:=t16 (s16_t.kws.map mK)
def s16_P:=[[0]]
def s16_d_4:=[qs]
set_option maxHeartbeats 0 in
theorem s16_L:Lw true s16_R s16_T 5:=by
  have z:∀ s∈s16_Z,SP true s16_R s16_T s:=zS 0 s16_B s2_B s2_L (zN)
  have tp:TP true s16_R s16_T s16_t:=mTP2 z
  have c:=mDC2 s16_B tp 1 63 10 6 64 0x41041041041041 0xfffffffffffffff s16_PM s16_QM s16_C16 s16_K16
  have l4:=lSF2 s16_d_4 0 [] (dH s16_P 2 2 [0]) c (LN0 true s16_T 3)
  exact lSr2 s16_B l4

def s17_T:=0x808aeeea808aeeea
def s17_R:=[0,1,2,3,4]
def s17_E:=[(0,0,1),(1,4,6),(2,2,6),(3,2,10),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s17_B:bOK s17_T s17_R s17_E=true:=by decide +kernel
def s17_Z:=[(15728880,4,[0,1,4],false),(2863289685,6,[1,2,0,3],false),(202116108,3,[0,3,4],false),(2863267840,3,[3,2,1],true),(16711935,6,[0,1,2,4],false),(3435973836,5,[0,2,3,4],false),(4027576335,6,[0,1,2,4],false)]
def s17_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[(0,0,1)]),(4,[(3,0,1)]),(5,[]),(6,[]),(4,[(0,0,3)]),(4,[(1,0,3)]),(1,[(0,0,2)]),(4,[(0,1,3)]),(4,[(2,1,3)]),(1,[(1,1,3)]),(4,[])]
def s17_t:Tb:=(s17_C.map (mC true s17_Z),[],[[]],[1,3,5,6,7,9,10,11,13,14,15,17,19,23,31],[0,2,4,8,12,16,18,20,21,22,24,25,26,27,28,29,30])
def s17_PM:=[2,8,32,64,128,512,1024,2048,8192,16384,32768,131072,524288,8388608,2147483648]
def s17_QM:=[1,4,16,256,4096,65536,262144,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824]
def s17_C16:=t16 s17_t.cuts
def s17_K16:=t16 (s17_t.kws.map mK)
def s17_P:=[[0,2,1,3,15,6,17,16,21,7,18,19,22,14,20,23],[4,25,11,5,8,24,9,26,28,29,31,12,32,13,33,27],[30,10,34]]
def s17_d_3:=[[y3Q,y3,yT,y0],[yq,y0Z,y3,yT],[y3,y3R,yT,y0]]
def s17_x_3:=t16 s17_d_3
def s17_d_4:=[[yz,y3,yQ,yT,y0],y3Q::q1S,y38::q1g,y3S::q1g,yq::y0Z::q1B,y0Z::q1g,[yq,y3,yQ,yT,y0],y3T::q1g,y3::y3R::qj]
def s17_x_4:=t16 s17_d_4
def s17_d_5:=[y5C::ql,yu::ql,yk::q08,yz::y3::yQ::qj,yz::q08,y38::ql,yJ::q1g,yy::y3::yt::q5,yy::q08,y3::y1d::q4,q2c,y3S::ql,y0Z::ql,yq::y3::yQ::qj,[y3,yQ,y1,yT,y0],y5D::ql,y3::yt::y1::q2d,yq::q08,[y3,y1,y1O,yT,y0],y3T::ql]
def s17_x_5:=t16 s17_d_5
def s17_d_6:=[yk::ql,yz::ql,yJ::ql,yg::ql,yy::ql,q0d,y3::yQ::q4,y3::yt::q4,yq::ql,q08,q1T,y0M::ql]
def s17_x_6:=t16 s17_d_6
def s17_d_7:=[ql]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_L:Lw true s17_R s17_T 8:=by
  have z:∀ s∈s17_Z,SP true s17_R s17_T s:=zS 4 s17_B s14_B s14_L (zE 0 4 s17_B s6_B s6_L (zS 2 s17_B s2_B s2_L (zS 17 s17_B s2_B s2_L (zS 0 s17_B s15_B s15_L (zS 2 s17_B s16_B s16_L (zE 2 3 s17_B s15_B s15_L (zN)))))))
  have tp:TP true s17_R s17_T s17_t:=mTP2 z
  have c:=mDC2 s17_B tp 15 131071 15 17 131072 (oL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) s17_PM s17_QM s17_C16 s17_K16
  have l3:=lSF2 s17_d_3 0 [] (dH s17_P 0 0 []) c (LN0 true s17_T 2)
  have n3:3=s17_d_3.length:=rfl
  have l4:=lSF2 s17_d_4 3 s17_x_3 (dH s17_P 11 11 [292175677286]) c l3 n3
  have n4:9=s17_d_4.length:=rfl
  have l5:=lSF2 s17_d_5 9 s17_x_4 (dH s17_P 69 79 [0x210040141726001e00160e1210100a0b0b30b081a1400101b30018002100181b1110010e21b42b1]) c l4 n4
  have n5:20=s17_d_5.length:=rfl
  have l6:=lSF2 s17_d_6 20 s17_x_5 (dH s17_P 284 98 [0x113310010b5b5042273113e06b5113b510010b83023323131a533b0b8001e2001090e1122b30e0110e080e01001e2001090e1231210e210224113100103b902e,0x3b13b4b92e3ba131b6bb1010030bb2213bc11a10e01001090e1131c40e01001bd00be001042c5233b1c63310010b7b701e0331bfb723323510010c030113e1bd,0x53113c1c0611b0080e5b4b6c2c20be0e7bf1c110e1c30e712c7201e301001090e5c30e110e023121e2001090e310e010e2]) c l5 n5
  have n6:12=s17_d_6.length:=rfl
  have l7:=lSF2 s17_d_7 12 s17_x_6 (dH s17_P 42 54 [0x4557600a0b2b20b0b322800505b20b15b4500ba009b60bc00b20b2]) c l6 n6
  exact lSr2 s17_B l7

def s18_T:=0x8bee8bee8bee8bee
def s18_R:=[0,1,2,3]
def s18_E:=[(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s18_B:bOK s18_T s18_R s18_E=true:=by decide +kernel
def s18_Z:=[(21845,4,[1,2,3],false),(3855,4,[0,1,3],false),(61680,4,[0,1,3],false),(13107,3,[0,3,2],false),(65280,3,[2,1,0],true)]
def s18_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s18_t:Tb:=(s18_C.map (mC true s18_Z),[],[[]],[1,2,3,5,6,7,8,9,11,15],[0,4,10,12,13,14])
def s18_PM:=[2,4,8,32,64,128,256,512,2048,32768]
def s18_QM:=[1,16,1024,4096,8192,16384]
def s18_C16:=t16 s18_t.cuts
def s18_K16:=t16 (s18_t.kws.map mK)
def s18_P:=[[0,1,2,3,5,4]]
def s18_d_3:=[y2F::q5]
def s18_x_3:=t16 s18_d_3
def s18_d_4:=[yL::qs]
def s18_x_4:=t16 s18_d_4
def s18_d_5:=[qs]
set_option maxHeartbeats 0 in
theorem s18_L:Lw true s18_R s18_T 6:=by
  have z:∀ s∈s18_Z,SP true s18_R s18_T s:=zS 0 s18_B s3_B s3_L (zS 0 s18_B s4_B s4_L (zS 4 s18_B s14_B s14_L (zS 0 s18_B s2_B s2_L (zS 8 s18_B s2_B s2_L (zN)))))
  have tp:TP true s18_R s18_T s18_t:=mTP2 z
  have c:=mDC2 s18_B tp 5 63 10 6 64 0x41041041041041 0xfffffffffffffff s18_PM s18_QM s18_C16 s18_K16
  have l3:=lSF2 s18_d_3 0 [] (dH s18_P 0 0 []) c (LN0 true s18_T 2)
  have n3:1=s18_d_3.length:=rfl
  have l4:=lSF2 s18_d_4 1 s18_x_3 (dH s18_P 5 5 [262435]) c l3 n3
  have n4:1=s18_d_4.length:=rfl
  have l5:=lSF2 s18_d_5 1 s18_x_4 (dH s18_P 14 17 [0xe91121e035341e22]) c l4 n4
  exact lSr2 s18_B l5

def s19_T:=0x1e1e1e1e1e1e1e1e
def s19_R:=[0,1,2]
def s19_E:=[(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s19_B:bOK s19_T s19_R s19_E=true:=by decide +kernel
def s19_Z:List SD:=[]
def s19_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s19_t:Tb:=(s19_C.map (mC true s19_Z),[],[[]],[1,2,3,4],[0,5,6,7])
def s19_PM:=[2,4,8,16]
def s19_QM:=[1,32,64,128]
def s19_C16:=t16 s19_t.cuts
def s19_K16:=t16 (s19_t.kws.map mK)
def s19_P:=[[0,1,2,3,4]]
def s19_d_1:=[q1P]
def s19_x_1:=t16 s19_d_1
def s19_d_2:=[y3::q1P,y1::q1P,q1P,y0k::q0F,[yz,y3,y4]]
def s19_x_2:=t16 s19_d_2
def s19_d_3:=[qo]
set_option maxHeartbeats 0 in
theorem s19_L:Lw true s19_R s19_T 4:=by
  have z:∀ s∈s19_Z,SP true s19_R s19_T s:=zN
  have tp:TP true s19_R s19_T s19_t:=mTP2 z
  have c:=mDC2 s19_B tp 0 15 4 4 16 4369 65535 s19_PM s19_QM s19_C16 s19_K16
  have l1:=lSF2 s19_d_1 0 [] (dH s19_P 0 0 []) c (LN0 true s19_T 0)
  have n1:1=s19_d_1.length:=rfl
  have l2:=lSF2 s19_d_2 1 s19_x_1 (dH s19_P 2 2 [0]) c l1 n1
  have n2:5=s19_d_2.length:=rfl
  have l3:=lSF2 s19_d_3 5 s19_x_2 (dH s19_P 5 5 [4660]) c l2 n2
  exact lSr2 s19_B l3

def s20_T:=0x9e9e9e9e9e9e9e9e
def s20_R:=[0,1,2]
def s20_E:=[(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s20_B:bOK s20_T s20_R s20_E=true:=by decide +kernel
def s20_Z:List SD:=[]
def s20_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s20_t:Tb:=(s20_C.map (mC true s20_Z),[],[[]],[1,2,3,4,7],[0,5,6])
def s20_PM:=[2,4,8,16,128]
def s20_QM:=[1,32,64]
def s20_C16:=t16 s20_t.cuts
def s20_K16:=t16 (s20_t.kws.map mK)
def s20_P:=[[2,0,1,5,8,3,4,6,7,9,10,11]]
def s20_d_1:=[[y0z,yO],[yg,y2x],[yV,y27]]
def s20_x_1:=t16 s20_d_1
def s20_d_2:=[[y3,y1,y5E],y0z::q2x,yk::q1P,[y3,y2x,y4],[y3,y31,y4],[y1b,yg,y1],y27::q0F,y33::q0F,[y0y,yV,y3]]
def s20_x_2:=t16 s20_d_2
def s20_d_3:=[yk::qo,y3::y1::q1P,y0k::qo,yz::qo,yJ::qo,[y3,y1,y4,y7],y1b::qo,yg::qo,y3::yQ::q0F,[y3,y1,y4,yv],y0y::qo,yV::qo]
def s20_x_3:=t16 s20_d_3
def s20_d_4:=[qo]
set_option maxHeartbeats 0 in
theorem s20_L:Lw true s20_R s20_T 5:=by
  have z:∀ s∈s20_Z,SP true s20_R s20_T s:=zN
  have tp:TP true s20_R s20_T s20_t:=mTP2 z
  have c:=mDC2 s20_B tp 0 7 5 3 8 4681 32767 s20_PM s20_QM s20_C16 s20_K16
  have l1:=lSF2 s20_d_1 0 [] (dH s20_P 0 0 []) c (LN0 true s20_T 0)
  have n1:3=s20_d_1.length:=rfl
  have l2:=lSF2 s20_d_2 3 s20_x_1 (dH s20_P 6 6 [1122816]) c l1 n1
  have n2:9=s20_d_2.length:=rfl
  have l3:=lSF2 s20_d_3 9 s20_x_2 (dH s20_P 12 12 [19792655513668]) c l2 n2
  have n3:12=s20_d_3.length:=rfl
  have l4:=lSF2 s20_d_4 12 s20_x_3 (dH s20_P 12 13 [317029647424176]) c l3 n3
  exact lSr2 s20_B l4

def s21_T:=0x83fc83fc83fc83fc
def s21_R:=[0,1,2,3]
def s21_E:=[(0,14,15),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s21_B:bOK s21_T s21_R s21_E=true:=by decide +kernel
def s21_Z:=[(21845,4,[1,2,3],false),(43690,5,[1,2,3],false),(50115,4,[0,1,3],false),(65280,4,[1,2,0],true)]
def s21_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,0,1)]),(0,[(2,0,1)]),(1,[]),(0,[(3,0,1)]),(2,[(3,0,1)]),(1,[(0,0,1),(3,3,2),(1,0,1)]),(1,[(3,0,1)]),(3,[(0,2,0)]),(2,[(0,0,1)]),(1,[(1,0,1)]),(1,[(1,0,2)]),(1,[(2,0,1)]),(3,[(0,2,1)]),(1,[(1,1,2)]),(3,[(3,2,0)]),(3,[(3,2,1)]),(1,[(0,0,1),(3,3,2)]),(1,[(0,0,1),(1,0,1)]),(2,[]),(0,[]),(3,[]),(1,[(0,0,1)]),(1,[(0,0,2)]),(1,[(3,0,2)]),(1,[(0,1,2)]),(1,[(3,1,2)])]
def s21_t:Tb:=(s21_C.map (mC true s21_Z),[],[[]],[2,3,4,5,6,7,8,9,15],[0,1,10,11,12,13,14])
def s21_PM:=[4,8,16,32,64,128,256,512,32768]
def s21_QM:=[1,2,1024,2048,4096,8192,16384]
def s21_C16:=t16 s21_t.cuts
def s21_K16:=t16 (s21_t.kws.map mK)
def s21_P:=[[0,2,7,18,19,20,1,3,4,6,8,29,31,9,11,26],[27,28,30,12,32,35,57,78,21,33,34,36,37,40,44,45],[47,54,55,71,77,17,39,41,42,48,49,52,53,58,59,60],[62,68,85,43,46,51,61,63,64,65,66,14,70,15,73,74],[76,79,22,23,24,25,38,50,56,67,69,72,75,5,10,13],[16,80,81,82,83,84,86,87,88]]
def s21_d_2:=[[y39,y0z,y5],y3U::q1l,[y0l,y1s,yv],[y1t,y1p,y5],y3V::q1l,[yL,y0S,yv],[y3W,yQ,yv]]
def s21_x_2:=t16 s21_d_2
def s21_d_3:=[y0z::q0v,y5F::q5,y5G::q5,[y0z,yQ,y1,y5],[y0z,y1,yS,y5],[y0l,y0z,y1,y5],y3U::q5,y1s::q0v,y0y::y1s::q0p,y1s::y07::q0F,y0l::y1s::q0F,yk::yQ::q1l,y5H::q0v,yk::yS::q1l,y0l::yk::q1l,[yk,y4,y2G,y5],y39::yk::q0p,y5I::q5,y1p::y1::q1l,y5J::q5,y5K::q5,y1p::yQ::q0p,y1p::y07::q0p,yL::y1p::q0p,y3V::q5,y0S::y1::q1l,[yV,y0S,y1,y5],yL::y0S::q0F,[y0S,y1,yS,y4],yJ::yQ::q1l,y5L::y1::q1l,yJ::y07::q1l,yL::yJ::q1l,[yJ,y1,y1P,y5],[y1t,yJ,y1,y5],y5M::q5,y5N::q5,[y3a,y1,y5O,y5],[y3a,y3b,y1,y5],y3b::q5,[y3b,y1,y5],y2A::y5P::q0p,y2A::y3c::q0p,y3c::q5,y3c::q0p,y0d::yQ::q1l,y5Q::q5,y5R::q5,y5S::q5,y3W::yQ::q0F,y3X::yQ::q1l,y3::y3Y::q1l,y3d::y3::q1l,y3Z::yQ::q1l]
def s21_x_3:=t16 s21_d_3
def s21_d_4:=[y0z::q5,y1s::q5,yk::yQ::q5,yk::y1::q0v,yk::q0v,y0y::yk::q5,y0y::yk::q0p,yV::yk::q5,yk::y07::q5,yL::yk::q5,yk::q0M,y0l::yk::q5,y1p::q5,y0S::q5,yJ::yQ::q5,yJ::y1::q0v,yJ::y1::q1l,y0y::yJ::q5,yV::yJ::q5,[yV,yJ,y1,y5],yJ::y07::q5,yL::yJ::q5,yJ::q0M,y0l::yJ::q5,y3a::q5,y2A::q5,y0d::yQ::q5,y0d::y1::q0v,y0y::y0d::q5,yV::y0d::q5,y3X::yQ::q5,y3::y3Y::q5,y3d::qs,y3::yQ::y1::q1l,y3::yQ::q0v,y3::yQ::q1l,y3Z::y1::q0v,y3::y07::q0v,yL::y3::q0v,y3::y1::yS::q1l,y0l::y3::y1::q1l,[y3,y1,y4,y5T,y5],y5U::qs,[y3,y1,y4,y40,y5],y0y::q1U,y0y::yL::q1B,y3::y1::y3e::q0p,yV::q1d,y0l::yV::qC,y5V::y07::q5,[y3,y1,y4,y1P,y5],y1t::qs,yL::y3::y07::q0F,yL::y0i::q5,[y3,y1,y4,y5W,y5],y3::y5X::q5,y41::q0M,[y3,y1,y4,y2G,y5],y39::qs,[y0l,y3,y1,yS,y4],y0l::y3I::q5,y3::y1::y5Y::q0p,y3::y5Z::q5]
def s21_x_4:=t16 s21_d_4
def s21_d_5:=[yk::q5,yJ::q5,y0d::q5,y3::yQ::q5,y3::y1::q0v,y0y::qs,yV::qs,q2z,yL::qs,y3::q0M,y0l::qs]
def s21_x_5:=t16 s21_d_5
def s21_d_6:=[qs]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_L:Lw true s21_R s21_T 7:=by
  have z:∀ s∈s21_Z,SP true s21_R s21_T s:=zS 0 s21_B s19_B s19_L (zS 1 s21_B s20_B s20_L (zE 1 2 s21_B s8_B s8_L (zS 8 s21_B s7_B s7_L (zN))))
  have tp:TP true s21_R s21_T s21_t:=mTP2 z
  have c:=mDC2 s21_B tp 26 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) s21_PM s21_QM s21_C16 s21_K16
  have l2:=lSF2 s21_d_2 0 [] (dH s21_P 2 3 [227]) c (LN0 true s21_T 1)
  have n2:7=s21_d_2.length:=rfl
  have l3:=lSF2 s21_d_3 7 s21_x_2 (dH s21_P 48 68 [0x61b40b5b5b60b60e1b61b4011b00b7b7b10b10e1b11b067076006767b98b900f120]) c l2 n2
  have n3:54=s21_d_3.length:=rfl
  have l4:=lSF2 s21_d_4 54 s21_x_3 (dH s21_P 303 74 [0x1b491100b5b6b0b488b7b111b5b900bebfba22c001b06c109c1a0e1b40f0b0be6acbc2108aa6166a06e086bfb20701baf130b5b7cccdcbd80b1c0c2001c3b311,0xc4d9c5c388cecfc4f0c1100dad0b8d1c6b801c57c70b3c7a0e1c30f0d0da7abbd2b206108a91e07a07e087d00c4ced3d4bbdb0cfd1d201c6f1400d5dcdddedf1,0x1f00f00d5f0ed6f0ff010011f02f020d5c80e0f10c8f0306f04071c5b0f1167f0501c910f15bc0c1ca80c7ca80f0500caf06cac8ca88c9bc001f060bbc9032d2,0x2cb0c9032c2201100122660122771f00bad301102d4010101231f02c6cc01102cd01010123]) c l3 n3
  have n4:63=s21_d_4.length:=rfl
  have l5:=lSF2 s21_d_5 63 s21_x_4 (dH s21_P 316 117 [0x1e004404b404204b5b6b0b7b1b9bebf22bac022c104404f0b1e004b804cbc2cccdd8c3c4d9b8b8c5ceb8b8cf04404f0c04404da1e0d0d1c6c7522552250f0d41,0x1bd1b6bdc2bdd0bd3b339bb22d2d3d4db330b0b70b20cccd0b20d54101b21d1b2d3d4db3393dcddb33dedff0e22d60b31e03043bd3b2322f0f6b1b96b3d8b3c,0x6b33388f01c8091e03043b23bd322f10be97c3c479c793388f03f040f114101f071bff07d9f075522bbf053c9bc5dcf01522bc0f081e0f0604223f16d6f17bc5,0xbaf08c5f0855ddc8bc252c0f090f184101f091cef0955bbf19f1a3def0322d75522d70f0a1e0f1b043f1cd6f1d22d75c1f0acff0a55dff04d7252]) c l4 n4
  have n5:11=s21_d_5.length:=rfl
  have l6:=lSF2 s21_d_6 11 s21_x_5 (dH s21_P 22 36 [0x1b41e2b51e2b61e1b0b7b1b9be55bfba55c0]) c l5 n5
  exact lSr2 s21_B l6

def s22_T:=0x808ffafa808ffafa
def s22_R:=[0,1,2,3,4]
def s22_E:=[(0,0,1),(1,21,23),(2,0,4),(3,16,24),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s22_B:bOK s22_T s22_R s22_E=true:=by decide +kernel
def s22_Z:=[(3435973836,6,[0,2,3,4],false),(3342387,4,[0,2,4],false),(1145324612,4,[2,3,4],false),(50529027,3,[0,4,3],false),(2863267840,3,[3,2,1],true),(286331153,4,[2,3,4],false),(13369548,4,[0,2,4],false),(3422604288,4,[0,2,4],false),(16711935,6,[0,1,2,4],false),(3435921408,3,[3,2,0],true),(2857740885,7,[1,0,2,4],false)]
def s22_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(3,1,3),(1,4,0)]),(1,[(1,0,2)]),(2,[]),(0,[(3,2,3)]),(0,[(1,1,2)]),(3,[]),(4,[]),(5,[(2,2,1)]),(2,[(1,0,1)]),(6,[]),(0,[(3,1,3),(2,4,2)]),(7,[]),(8,[(3,2,3),(3,4,0)]),(8,[(3,2,3),(1,4,0)]),(8,[(0,0,1),(3,4,2)]),(8,[(0,0,1),(3,4,3)]),(5,[]),(8,[(0,1,2),(3,4,3)]),(5,[(1,0,1)]),(0,[(3,1,3)]),(0,[(1,1,3)]),(9,[]),(8,[(0,0,1)]),(10,[(1,1,2)]),(8,[(1,0,2)]),(8,[(1,0,3)]),(8,[(3,0,3)]),(8,[(0,1,2)]),(8,[(0,1,3)]),(0,[(0,1,3)]),(8,[(0,2,3)]),(8,[(1,2,3)]),(8,[(3,2,3)]),(0,[]),(8,[])]
def s22_t:Tb:=(s22_C.map (mC true s22_Z),[],[[]],[1,3,4,5,6,7,9,11,12,13,14,15,16,17,18,19,23,31],[0,2,8,10,20,21,22,24,25,26,27,28,29,30])
def s22_PM:=[2,8,16,32,64,128,512,2048,4096,8192,16384,32768,65536,131072,262144,524288,8388608,2147483648]
def s22_QM:=[1,4,256,1024,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824]
def s22_C16:=t16 s22_t.cuts
def s22_K16:=t16 (s22_t.kws.map mK)
def s22_P:=[[2,5,6,1,11,4,0,3,9,16,7,8,41,37,40,10],[38,39,19,36,35,42,45,54,21,43,46,47,48,49,52,53],[55,56,58,62,65,13,44,50,17,57,59,60,61,64,66,69],[32,33,12,14,15,51,20,63,67,68,22,23,27,28,29,34],[18,70,24,25,26,30,31]]
def s22_d_3:=[[y0z,y3,y1e,y0],[yu,y3,y4,y0A],[yk,y4,y0A,y08],[y3,y1,y1Q,y0A],[y0Z,y3,y4,y0A],[y3,yQ,y0A,y0T],[y1u,y1,y4,y0A]]
def s22_x_3:=t16 s22_d_3
def s22_d_4:=[y60::q1S,[y0z,y4,y5,y0,y08],y0p::y0z::y3::qD,[y8,y0z,y3,y4,y0],yu::y3::q2d,y0p::yu::q1B,[yk,y4,yT,y0,y08],y42::yk::qj,[yk,y3,y4,y0A,y0],y61::q1S,[yk,y3,y4,y1e,y0],[y3,y1,y4,y0A,y08],[y3,y1,y4,y62,y0],[y3,y1,y1Q,yT,y0],[yr,y3,y1,y4,y0A],y0Z::y63::qj,[y64,y0Z,y3,y4,y0],y0Z::y3::q2d,[y8,y0Z,y3,y4,y0],[y3,yQ,yT,y0,y0T],[y3,yQ,y4,y0A,y0],y1u::yQ::qj,[y3,yQ,y4,y1e,y0],[y3,yt,y4,y0A,y0],[y3,yt,y4,y1e,y0],[y3,y1,y4,y0A,y0T],y1u::y1::q2d,[y0p,y3,y1,y4,y0A],[y3,y65,y4,y0A,y0],[y3,y1,y1O,y1e,y0],y1u::y3f::qj,y2H::y1u::q0N,y2H::y43::q0N,[y2H,y3,y3f,y4,y0],[y0p,y3,y1,y1e,y0],[y3,y66,y4,y1e,y0]]
def s22_x_4:=t16 s22_d_4
def s22_d_5:=[y0z::q1S,yu::q1S,yk::y4::y7::qD,[yk,y4,y5,y0,y08],yk::y3::q2d,y0p::yk::q1S,[y8,yk,y3,y4,y0],q2c,y42::ql,y3::y1::y4::y1Q::qD,yr::q08,y0Z::q1S,y3::yQ::q2d,[y3,yQ,y4,y5,y0,y0T],y0p::y3::yQ::qj,[y8,y3,yQ,y4,y0],y67::q1S,y3::yt::q2d,y0p::y3::yt::qj,[y8,y3,yt,y4,y0],[y3,y1,y4,yT,y0,y0T],y0p::q08,[y3,y1,y4,y0A,y0],[y8,y3,y1,y1O,y4,y0],y68::q4,y0p::y1u::q4,y1u::q4,y0p::y43::q4,y0p::y3::y3f::qj,y2H::y0p::qw,y8::y0p::qw,[y3,y1,y4,y1e,y0]]
def s22_x_5:=t16 s22_d_5
def s22_d_6:=[yk::q1S,y3::y1::y4::y7::qD,yg::ql,q0d,yr::ql,y3::yQ::qj,y3::yt::qj,q08,q1T,q10,y0M::ql,y0p::ql,y8::qw]
def s22_x_6:=t16 s22_d_6
def s22_d_7:=[ql]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_L:Lw true s22_R s22_T 8:=by
  have z:∀ s∈s22_Z,SP true s22_R s22_T s:=zS 2 s22_B s18_B s18_L (zS 0 s22_B s10_B s10_L (zS 2 s22_B s3_B s3_L (zS 0 s22_B s2_B s2_L (zS 17 s22_B s2_B s2_L (zS 0 s22_B s3_B s3_L (zS 2 s22_B s4_B s4_L (zS 10 s22_B s14_B s14_L (zS 0 s22_B s11_B s11_L (zS 18 s22_B s2_B s2_L (zE 0 3 s22_B s21_B s21_L (zN)))))))))))
  have tp:TP true s22_R s22_T s22_t:=mTP2 z
  have c:=mDC2 s22_B tp 35 16383 18 14 16384 (oL [72061992352890881,4503874522055680,281492157628480,0x400100040010004]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) s22_PM s22_QM s22_C16 s22_K16
  have l3:=lSF2 s22_d_3 0 [] (dH s22_P 0 0 []) c (LN0 true s22_T 2)
  have n3:7=s22_d_3.length:=rfl
  have l4:=lSF2 s22_d_4 7 s22_x_3 (dH s22_P 44 65 [0x6303b9751b8332b26b8b2b9b2b5b503ab0581b6ab338b63b3b4b3b1b14d7b1ca8]) c l3 n3
  have n4:36=s22_d_4.length:=rfl
  have l5:=lSF2 s22_d_5 36 s22_x_4 (dH s22_P 332 59 [0x610e0331e0b90100b803113d81b2d8b5620e01133200200b6d92b332d932010202001e02e23b83232b132ba323200551e041b611b1b033be4cb32034b2b322ab,0xb43377ab52e0a22b115bfc0466334ba36c151c11c20cc90060cdda3399c3cd11cdc41b0f051551881c333bc1c54b7bc34c60db34aace433aa77ac40110033116,0x1e0bde01b01e045533c74200334bdcf43322abd77bc15d08b4d1b0513b4c8be4bfc2c54dc4c7483d0c84b48b4d2a7121e021e02e006c9cad32622c6626d1ca2,0x260ad7ddc9a63de3d4c8d3ddb4deb43d42a7abb4ce4f064cf4b44d2d483]) c l4 n4
  have n5:32=s22_d_5.length:=rfl
  have l6:=lSF2 s22_d_6 32 s22_x_5 (dH s22_P 510 125 [0xe030030b93e20030b800b20e0300300b50e034b613df121b33df234b100b20e210102903296360020e0f00f072232432e31030606139003144113812120e010,0x2010101e02e003b503020e0202902032963600baf08121be22328234240020306062391cb2134230e12002009020bbf092230a0030901340309090e03393393,0x9939bf34c013f011c11c23f01434cc30200302013203020239131da3e10e034c313f02121c43f02234bc5b65e11f00b01b04b04b0bab0bb5c05e245e2c35e18e,0x1c51c64ce4e11f03020121319636101e0f0311314411381b71e0211f0ac7220202c1db2232963620c5f0b1212b72e03282342411012cf110031606139113144,0x113812121e021e22e00d02d12c8003b7606dc3922d5384d244311b3b722c2b7c4b7c6d51212d5c9a22a7e144d34e08e07b17e1a2a2e27cc7e2bc7e1c722c9]) c l5 n5
  have n6:13=s22_d_6.length:=rfl
  have l7:=lSF2 s22_d_7 13 s22_x_6 (dH s22_P 50 70 [0xb900d600b80b204080b50b69b3090d680809b1090d684ba48f04becbbbbf8f04484c0]) c l6 n6
  exact lSr2 s22_B l7

def s23_T:=0x8adfeaea8adfeaea
def s23_R:=[0,1,2,3,4]
def s23_E:=[(0,0,1),(1,4,6),(2,2,6),(3,16,24),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s23_B:bOK s23_T s23_R s23_E=true:=by decide +kernel
def s23_Z:=[(1145324612,3,[2,4,3],false),(4042322160,6,[1,0,3,4],false),(808464432,4,[0,3,4],false),(3342387,4,[0,4,2],false),(4278255360,6,[0,1,2,4],false),(858980352,3,[2,3,0],true),(16711935,6,[1,0,4,2],false)]
def s23_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(1,1,0)]),(2,[]),(3,[(0,0,2)]),(4,[(1,0,1),(0,4,2)]),(4,[(1,0,1),(0,4,3)]),(1,[(2,1,3),(1,4,0)]),(5,[]),(1,[(3,1,3),(1,4,0)]),(6,[(3,1,2),(1,4,0)]),(4,[(3,0,3),(1,4,1)]),(4,[(3,0,3),(3,4,1)]),(6,[(3,1,2),(3,4,3)]),(4,[(3,0,3),(3,4,2)]),(6,[(1,1,0)]),(4,[(1,0,1)]),(6,[(2,1,0)]),(4,[(2,0,1)]),(1,[(0,1,3)]),(1,[(3,1,3)]),(6,[(0,1,2)]),(4,[(0,0,3)]),(4,[(1,0,3)]),(6,[(1,1,2)]),(1,[(1,1,3)]),(1,[(2,1,3)]),(6,[(3,1,2)]),(4,[(3,0,3)]),(1,[]),(4,[]),(6,[])]
def s23_t:Tb:=(s23_C.map (mC true s23_Z),[],[[]],[1,3,5,6,7,9,11,13,14,15,16,17,18,19,20,22,23,25,27,31],[0,2,4,8,10,12,21,24,26,28,29,30])
def s23_PM:=[2,8,32,64,128,512,2048,8192,16384,32768,65536,131072,262144,524288,1048576,4194304,8388608,33554432,134217728,2147483648]
def s23_QM:=[1,4,16,256,1024,4096,2097152,16777216,67108864,268435456,536870912,1073741824]
def s23_C16:=t16 s23_t.cuts
def s23_K16:=t16 (s23_t.kws.map mK)
def s23_P:=[[0,7,2,1,3,14,15,4,19,28,32,33,12,13,31,34],[35,24,26,27,8,9,10,18,36,37,38,29,30,5,6,11],[16,17,20,21,22,23,25,39,40,41]]
def s23_d_4:=[y69::qN,y17::y3::y0q::qD,yo::y17::y3::qD,y6a::y17::y3::qD,y44::y17::y3::qD]
def s23_x_4:=t16 s23_d_4
def s23_d_5:=[y3::y1::y2z::qD,y3::y1::y2I::qj,y3::y1::y6b::qj,y3::y45::qj,y3::y1::y6c::qD,yr::q2A,q2A,yr::yo::q1S,yr::y17::qN,y17::qN,y3::y1::y6d::qD]
def s23_x_5:=t16 s23_d_5
def s23_d_6:=[y3::y1::yO::qj,y0k::ql,yy::ql,q0d,y0H::ql,yr::ql,q0x,y02::ql]
def s23_x_6:=t16 s23_d_6
def s23_d_7:=[ql]
set_option maxHeartbeats 0 in
theorem s23_L:Lw true s23_R s23_T 8:=by
  have z:∀ s∈s23_Z,SP true s23_R s23_T s:=zS 2 s23_B s2_B s2_L (zS 4 s23_B s18_B s18_L (zS 4 s23_B s3_B s3_L (zS 0 s23_B s7_B s7_L (zS 8 s23_B s15_B s15_L (zS 16 s23_B s1_B s1_L (zS 0 s23_B s12_B s12_L (zN)))))))
  have tp:TP true s23_R s23_T s23_t:=mTP2 z
  have c:=mDC2 s23_B tp 31 4095 20 12 4096 (oL [281543712968705,281543712968705,281543712968705,281543712968705]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s23_PM s23_QM s23_C16 s23_K16
  have l4:=lSF2 s23_d_4 0 [] (dH s23_P 0 0 []) c (LN0 true s23_T 3)
  have n4:5=s23_d_4.length:=rfl
  have l5:=lSF2 s23_d_5 5 s23_x_4 (dH s23_P 64 91 [0xe1302047c203b3470e1c30110e110112b9ababb00b90e0babb02b04c43ab0b1b2b4b5b2b1b2b1b1b20e3202011]) c l4 n4
  have n5:11=s23_d_5.length:=rfl
  have l6:=lSF2 s23_d_6 11 s23_x_5 (dH s23_P 221 8 [0xe7302003b3003304070a010560e230200760045010b00e32002c5c60e430bc00760045080e0100bc0c7c8c9ca0101811b6002020b61b631311415747160e4b4,0xe02003300cbb500760045010e21101e12bd0be0bf22883e0cc8cdb7457b876400b8b70101880088b7b80e720020e120ce00303114050070620e53020704020e,839782929]) c l5 n5
  have n6:8=s23_d_6.length:=rfl
  have l7:=lSF2 s23_d_7 8 s23_x_6 (dH s23_P 46 57 [0x2b3a2933956c065c1b0b4b5bd29332926252be2bf536393935c1656c0]) c l6 n6
  exact lSr2 s23_B l7

def s24_T:=0x88bbecec88bbecec
def s24_R:=[0,1,2,3,4]
def s24_E:=[(0,4,5),(1,0,2),(2,1,5),(3,16,24),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s24_B:bOK s24_T s24_R s24_E=true:=by decide +kernel
def s24_Z:=[(4042322160,6,[0,1,3,4],false),(16711935,6,[0,2,1,4],false),(84215045,4,[1,3,4],false),(572662306,3,[2,4,3],false),(252641280,3,[3,1,0],true),(15728880,4,[0,1,4],false),(4026593280,4,[0,1,4],false),(808464432,3,[0,4,3],false)]
def s24_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(3,1,3),(1,4,0)]),(1,[(3,0,2),(0,0,1),(1,5,3)]),(2,[]),(1,[(0,0,1),(1,4,2)]),(3,[]),(2,[(3,1,2)]),(4,[]),(0,[(1,1,2)]),(2,[(1,0,1)]),(0,[(3,1,3),(2,4,2)]),(1,[(2,1,3)]),(1,[(3,2,3),(3,4,0)]),(1,[(3,2,3),(1,4,0)]),(5,[]),(2,[(3,0,1)]),(6,[]),(1,[(3,0,2),(0,0,1)]),(1,[(0,0,1),(1,4,3)]),(7,[]),(0,[(3,1,3)]),(0,[(3,1,3),(3,4,0)]),(1,[(3,2,3),(3,4,1)]),(1,[(2,1,3),(1,4,2)]),(0,[(1,0,1)]),(1,[(1,0,2)]),(1,[(3,0,2)]),(1,[(0,0,1)]),(0,[(3,0,3)]),(1,[(3,0,3)]),(1,[(3,2,1)]),(1,[(0,2,3)]),(0,[(1,1,3)]),(1,[(1,2,3)]),(1,[(3,2,3)]),(0,[]),(1,[])]
def s24_t:Tb:=(s24_C.map (mC true s24_Z),[],[[]],[2,3,5,6,7,10,11,13,14,15,16,17,19,20,21,23,27,31],[0,1,4,8,9,12,18,22,24,25,26,28,29,30])
def s24_PM:=[4,8,32,64,128,1024,2048,8192,16384,32768,65536,131072,524288,1048576,2097152,8388608,134217728,2147483648]
def s24_QM:=[1,2,16,256,512,4096,262144,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s24_C16:=t16 s24_t.cuts
def s24_K16:=t16 (s24_t.kws.map mK)
def s24_P:=[[2,4,6,15,5,7,3,10,0,13,8,40,37,9,18,39],[19,36,38,41,42,43,44,45,46,54,1,47,48,50,51,52],[53,56,58,64,65,66,12,49,55,57,59,60,61,62,63,67],[22,33,34,11,17,68,69,70,26,29,31,35,14,16,20,21],[71,23,24,25,27,28,30,32]]
def s24_d_3:=[[y3,y0m,y2I,y4],[yz,yJ,y0m,y0],[y3,y0m,y1f,y0],[y3,y1,y16,y28],[y0M,y3,yt,y0m],[y1v,y0m,y4,y0],[y3,y1R,y0m,y0]]
def s24_x_3:=t16 s24_d_3
def s24_d_4:=[[y8,y3,y1,y2I,y4],[y3,y0m,yO,y4,y0],yJ::y46::y1::qD,[yz,y1,y5,y0,y28],[y8,yz,yJ,y1,y0],y6e::qw,[yz,y3,y0m,y4,y0],y02::y3::y1f::qD,[y8,y3,y1,y1f,y0],[y3,y1,y0Y,y0,y28],[y02,y3,y1,y5,y28],y6f::qN,yJ::q1C,y3::y6g::y1::qD,yJ::q1D,yV::q1C,yV::q1D,[y3,y1,y4,y16,y1N],[y02,y3,y1,y4,y16],[y3,y1,y1R,y0Y,y0],y0M::q1C,y6h::q1C,[y0M,y8,y3,yt,y1],[y3,yt,y0m,y4,y0],y1v::y3g::y1::qD,y2J::y1v::q0N,y0M::y1v::y1::qD,y8::y1v::q0N,y2J::y0o::q0N,[y2J,y3,y3g,y1,y0],[y02,y3,y0m,y4,y0],y6i::y1::y1R::qD,[y3,y1,y1R,y6j,y0],[y8,y3,y1,y1R,y0],y0M::q1D,y6k::q1D]
def s24_x_4:=t16 s24_d_4
def s24_d_5:=[y3::y1::y2I::qj,[y8,y3,y1,yO,y4,y0],y3::y46::q4,yz::yJ::y1::qD,y8::yz::qw,y3::y1::y1f::qD,[y3,y1,y5,y0,y28],yr::yJ::y1::qD,[yJ,y3,y1,y0Y,y0],y02::yJ::qN,y8::yJ::q1m,y8::yr::qw,[y3,y1,y5,y0,y6l],[yV,y3,y1,y0Y,y0],yV::y02::qN,y8::yV::q1m,[y3,y1,y4,y0Y,y0,y1N],[y02,y3,y1,y4,y0Y,y0],[y0M,y3,y1,y0Y,y0],[y3,y1,y4,y16,y0],y0M::y3::yt::y1::qD,y8::y3::yt::q0N,y6m::q4,y02::y1v::q4,y1v::q4,y02::y0o::q4,y02::y3::y3g::y1::qD,y2J::y02::qw,y0M::y02::qN,y8::y02::qw,y3::y1::y1R::qD,y0M::y8::q1m,[y3,y1,y0m,y4,y0]]
def s24_x_5:=t16 s24_d_5
def s24_d_6:=[y3::y1::yO::qj,yz::ql,yJ::qN,q0d,yr::ql,yV::qN,[y3,y1,y4,y0Y,y0],y3::yt::q4,q0x,yq::ql,y02::ql,y0M::qN,y8::qw]
def s24_x_6:=t16 s24_d_6
def s24_d_7:=[ql]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_L:Lw true s24_R s24_T 8:=by
  have z:∀ s∈s24_Z,SP true s24_R s24_T s:=zS 4 s24_B s18_B s18_L (zS 0 s24_B s9_B s9_L (zS 0 s24_B s3_B s3_L (zS 1 s24_B s2_B s2_L (zS 16 s24_B s2_B s2_L (zS 4 s24_B s4_B s4_L (zS 12 s24_B s14_B s14_L (zS 4 s24_B s2_B s2_L (zN))))))))
  have tp:TP true s24_R s24_T s24_t:=mTP2 z
  have c:=mDC2 s24_B tp 36 16383 18 14 16384 (oL [72061992352890881,4503874522055680,281492157628480,0x400100040010004]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) s24_PM s24_QM s24_C16 s24_K16
  have l3:=lSF2 s24_d_3 0 [] (dH s24_P 0 0 []) c (LN0 true s24_T 2)
  have n3:7=s24_d_3.length:=rfl
  have l4:=lSF2 s24_d_4 7 s24_x_3 (dH s24_P 44 68 [0xb6b688bfb1b1061b7425b40bfb4b7b1ab27b0b0d8b8b8cb9b80af01b99422b99b073]) c l3 n3
  have n4:36=s24_d_4.length:=rfl
  have l5:=lSF2 s24_d_5 36 s24_x_4 (dH s24_P 322 56 [0x80b6b149b628b7806310e01e0b710b4011f02b0b83b994b00e010e0810100616e01ba226bb0b40e020e082bcd92bd2c0bf2d9bf2e00010110010201e12251e0b,0xca11a1a166c13cc01063babd134c236644bb4244b042942440e12b3b32b3852e1001151b3a19c3350b3109334c43924e09245ac57b21a5a6b2beaacdae05577c,0x63c133c376c5be3ce3c63b2b537c77b2cf94c71e52e108d0cbd1181181e08d2cbd38f030d8c8d008f04c96cabed1c8b2c9b3d2073b26cad34940e3d400cdd522,0xdad582d5db49944db442dc37244c72b1b9c23b233c4cfca3f05763dc]) c l4 n4
  have n5:33=s24_d_5.length:=rfl
  have l6:=lSF2 s24_d_6 33 s24_x_5 (dH s24_P 441 48 [0xe01010e010010110e0818506136b6121f060f07b110e118580e061331167121b7010e1b400101011b30f08b00e2b80e6b90e5b40e6ba63bb16dd121bc6dd263,0xbd010e2101101e520e180815226171631300101e1018580e063160010e0ba0e0100101e1f090f0ac00e550e3c10ec13cc19de121c29de223c31e15bb1551a1a1,0xa1a115515cc7e01c41c55e5be53cd3e10101e201858100613311671b51e2211b3c6f0bce2df110101df2c4f0c1212b52e008250208226272632311011c711001,0x10185810061331167121e62e20cf1d01d100220b5858d200d6673d333611bcb511b5c2c5d61212b5c8d6c90e5ca0e850e977be7e0c622c877227d4433433da3e,0x4939437e04b14b04bd4434424c049394c3ce22c94234d42]) c l5 n5
  have n6:13=s24_d_6.length:=rfl
  have l7:=lSF2 s24_d_7 13 s24_x_6 (dH s24_P 50 70 [0xb60b10b700d7003070b40b005d750b873b937f00babbbcbd050505d70c057f00373c1]) c l6 n6
  exact lSr2 s24_B l7

def s25_T:=0x9bee9bee9bee9bee
def s25_R:=[0,1,2,3]
def s25_E:=[(0,0,1),(1,0,2),(2,9,13),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s25_B:bOK s25_T s25_R s25_E=true:=by decide +kernel
def s25_Z:=[(13107,4,[0,3,2],false),(3855,4,[0,1,3],false),(65280,4,[2,1,0],true),(61680,5,[0,1,3],false)]
def s25_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(3,2,1),(2,0,3)]),(0,[(3,2,0),(3,3,1)]),(1,[(1,0,1),(3,0,2)]),(2,[(1,1,0),(0,2,3)]),(0,[]),(0,[(0,0,2)]),(1,[(3,0,1)]),(1,[(1,0,1)]),(2,[(2,2,0),(1,3,1)]),(2,[(0,2,0)]),(1,[(1,0,2)]),(3,[(0,1,0),(3,3,2)]),(3,[(2,0,2),(1,3,1)]),(3,[(3,0,1)]),(3,[(1,0,1)]),(0,[(2,0,2)]),(3,[(1,0,2)]),(1,[(3,0,2)]),(2,[(3,0,2)]),(3,[(3,0,2)]),(3,[(0,1,0)]),(0,[(3,2,1)]),(2,[(1,0,1)]),(2,[(3,1,0)]),(3,[(2,0,2)]),(1,[]),(3,[(2,0,1)]),(3,[(0,0,2)]),(2,[]),(3,[(3,1,2)]),(0,[(0,2,1)]),(3,[])]
def s25_t:Tb:=(s25_C.map (mC true s25_Z),[],[[]],[1,2,3,5,6,7,8,9,11,12,15],[0,4,10,13,14])
def s25_PM:=[2,4,8,32,64,128,256,512,2048,4096,32768]
def s25_QM:=[1,16,1024,8192,16384]
def s25_C16:=t16 s25_t.cuts
def s25_K16:=t16 (s25_t.kws.map mK)
def s25_P:=[[4,6,9,11,13,25,7,28,5,1,32,17,40,33,34,35],[43,36,37,8,46,2,38,41,42,19,56,39,44,45,47,15],[48,18,53,27,0,14,51,52,57,21,22,23,49,50,55,60],[61,62,26,31,3,54,58,59,63,64,65,66,67,29,30,10],[12,16,20,24,68,69]]
def s25_d_1:=[[y6n,y3h],[y6o,y3i]]
def s25_x_1:=t16 s25_d_1
def s25_d_2:=[[y47,yO,y5],[y48,yO,y5],[y49,y01,y1],[y1w,y3,yO],[y1a,yO,y3h],[y1w,y1a,yO],[y1w,yO,y5],[y1w,yO],[y4a,y01,y1],[y0i,y1f,y5],[y0S,y0i,y1],[y01,y3,y1x],[y1y,y01,y1x],[y01,y1,y1x],[y01,y1x],[y1y,y01,y3i]]
def s25_x_2:=t16 s25_d_2
def s25_d_3:=[[yV,y0d,yO,y5],[yV,y01,yO,y5],yL::y01::q1P,[y01,y1,yO,yS],[y1a,y3,yO,y5],[y1a,yO,y5],[y3,y3e,yO,y5],y49::qC,[y0k,y3,y1f,y5],[y3,y1,y4b,yS],[y0k,y01,y1,yS],y4a::qC,[yL,y3,y1f,y5],[y3,y1,y6p,y5],y6q::qC,[y3,y1,y6r,y5],y0S::y0d::q2x,yL::y0S::q2x,[yJ,y2F,y1,y5],[y0i,yJ,y1,y5],[yV,y3,y4c,y5],y47::qC,y48::qC,y1y::y01::q2x,[y1y,y01,y1],[y01,y3,y1,y2G],[y1a,y3,y1,y3h],y1w::y1a::q2x,y1w::qC,y1w::q2x,y6s::qC,[y1y,y3,y1x,y5],[y3,y1,y1x,y5],[y3,y1x,y5],[y1y,y3,y3i,y5],y6t::qC]
def s25_x_3:=t16 s25_d_3
def s25_d_4:=[y0k::y3::yO::q0p,[yJ,y3,y1,yO,y5],y0d::q2y,y01::q2y,[yV,y3,yO,y5],yL::y3::yO::q0p,[y3,y1,y2z,yO,y5],y3::y1::y3N::q0p,y6u::qs,[y3,y1,yO,yS,y5],y6v::y0k::qC,y6w::qs,y3::y1::y4b::q0p,y0k::yJ::qC,y0k::y0d::q5,y0k::y01::q5,y0k::q1d,[y3,y1,y1f,y5],y0S::qC,yJ::y0d::qC,y01::yJ::qC,yL::yJ::qC,y3::y1::y4c::q0p,y41::y0d::qC,y01::y0d::qo,yV::y0d::qC,y3::y1::y3O::q0p,y01::y37::qC,yV::y01::qC,yL::y01::qo,[y01,y3,y1,yS],y1a::qC,[y3,y1,y3e,y5],y3::y2F::q5,y0i::qs,y6x::yL::qC,y1y::qC,[y3,y1,y2G,y5]]
def s25_x_4:=t16 s25_d_4
def s25_d_5:=[y3::q2y,y0k::qs,yJ::qC,y0d::qs,y01::qs,yV::qC,yL::qs,q1d]
def s25_x_5:=t16 s25_d_5
def s25_d_6:=[qs]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_L:Lw true s25_R s25_T 7:=by
  have z:∀ s∈s25_Z,SP true s25_R s25_T s:=zS 0 s25_B s7_B s7_L (zS 0 s25_B s4_B s4_L (zS 8 s25_B s5_B s5_L (zS 4 s25_B s20_B s20_L (zN))))
  have tp:TP true s25_R s25_T s25_t:=mTP2 z
  have c:=mDC2 s25_B tp 32 31 11 5 32 0x4210842108421 0x7fffffffffffff s25_PM s25_QM s25_C16 s25_K16
  have l1:=lSF2 s25_d_1 0 [] (dH s25_P 0 0 []) c (LN0 true s25_T 0)
  have n1:2=s25_d_1.length:=rfl
  have l2:=lSF2 s25_d_2 2 s25_x_1 (dH s25_P 10 16 [0xc999baa9d9bab2ba]) c l1 n1
  have n2:16=s25_d_2.length:=rfl
  have l3:=lSF2 s25_d_3 16 s25_x_2 (dH s25_P 72 122 [0xab2baba0bab38b418ab6b7bbc0a6b39b169b1bcc9bdc9bcbdb8b89a9b22b5f042c1c2b9b1c3b1b89b639b7bbb49c099c9b8f05c1c2b8b8b5b8b969c3d9]) c l2 n2
  have n3:36=s25_d_3.length:=rfl
  have l4:=lSF2 s25_d_4 36 s25_x_3 (dH s25_P 198 49 [0x664a0b2b3b46e0b6b76e0ca46bb00ab226b32631331b461c03c4b161331bc83b1020bd1b52bcbd8b183818c1c2b932c3b911c522d113c5f06b01b9d2cbc1d18,0xcc133c6c5b00b01c7cc0a313b0da1b0b20b00b322be443b0b4bdb0b0d3b0bfcdb018f07443c4c7dbdcd4d5b6c4b7c4c4bbcec7d643cece11d2132310cb3cfced,0x11dddedfb5f003c6f0844c6c6d3c6bff01b5cfcd11cfcf43]) c l3 n3
  have n4:38=s25_d_4.length:=rfl
  have l5:=lSF2 s25_d_5 38 s25_x_4 (dH s25_P 228 75 [0xa0e0b2cab3b40a0e06b60b7bb153ca341c022b1bcca00a0bd153d7341b522c10a00c2d7b9c300c5d74e085d115815215d28b2c28cb22cc828c7220dab50d31,0x53c8341bfbeb3b9cbc8722bfc8cd7c8220dbb101be343dc15bfc8b4c3ccbebf272bed47d5b07d6b0be15515dd04015d015de00b60e0cdd0d0d40e1b5dfb1f002,0xf01153f0234100b70c7f027d50e020e077f03bcc5f0315e0f09172727d615f0a51572274e0]) c l4 n4
  have n5:8=s25_d_5.length:=rfl
  have l6:=lSF2 s25_d_6 8 s25_x_5 (dH s25_P 30 40 [0xab205b344d85b477b604d805b7070bb5c0454d8]) c l5 n5
  exact lSr2 s25_B l6

def s26_T:=0x2828282828282828
def s26_R:=[0,1,2]
def s26_E:=[(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s26_B:bOK s26_T s26_R s26_E=true:=by decide +kernel
def s26_Z:List SD:=[]
def s26_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s26_t:Tb:=(s26_C.map (mC true s26_Z),[],[[]],[3,5],[0,1,2,4,6,7])
def s26_PM:=[8,32]
def s26_QM:=[1,2,4,16,64,128]
def s26_C16:=t16 s26_t.cuts
def s26_K16:=t16 (s26_t.kws.map mK)
def s26_P:=[[0,1,2,3]]
def s26_d_1:=[[yk,yJ],[y1b,y0k]]
def s26_x_1:=t16 s26_d_1
def s26_d_2:=[[yk,y3,y4],[y0k,y3,y4],yJ::q2x,y1b::q2x]
def s26_x_2:=t16 s26_d_2
def s26_d_3:=[qo]
set_option maxHeartbeats 0 in
theorem s26_L:Lw true s26_R s26_T 4:=by
  have z:∀ s∈s26_Z,SP true s26_R s26_T s:=zN
  have tp:TP true s26_R s26_T s26_t:=mTP2 z
  have c:=mDC2 s26_B tp 0 63 2 6 64 65 4095 s26_PM s26_QM s26_C16 s26_K16
  have l1:=lSF2 s26_d_1 0 [] (dH s26_P 0 0 []) c (LN0 true s26_T 0)
  have n1:2=s26_d_1.length:=rfl
  have l2:=lSF2 s26_d_2 2 s26_x_1 (dH s26_P 4 4 [257]) c l1 n1
  have n2:4=s26_d_2.length:=rfl
  have l3:=lSF2 s26_d_3 4 s26_x_2 (dH s26_P 4 4 [291]) c l2 n2
  exact lSr2 s26_B l3

def s27_T:=0x83ee83ee83ee83ee
def s27_R:=[0,1,2,3]
def s27_E:=[(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s27_B:bOK s27_T s27_R s27_E=true:=by decide +kernel
def s27_Z:=[(21845,4,[1,2,3],false),(43690,4,[3,1,2],true),(65280,4,[1,2,0],true),(3855,4,[0,1,3],false),(61680,4,[0,1,3],false),(13107,3,[0,3,2],false)]
def s27_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(1,[(0,1,0)]),(2,[]),(3,[]),(4,[]),(5,[]),(1,[(3,1,0)]),(0,[(0,1,2)]),(1,[(0,2,0)]),(0,[(3,1,2)]),(1,[(3,2,0)])]
def s27_t:Tb:=(s27_C.map (mC true s27_Z),[],[[]],[1,2,3,5,6,7,8,9,15],[0,4,10,11,12,13,14])
def s27_PM:=[2,4,8,32,64,128,256,512,32768]
def s27_QM:=[1,16,1024,2048,4096,8192,16384]
def s27_C16:=t16 s27_t.cuts
def s27_K16:=t16 (s27_t.kws.map mK)
def s27_P:=[[3,4,5,0,1,6,2,12,13,7,8,9,10,11,14,15]]
def s27_d_4:=[yL::y2F::q5,yL::y0i::q5]
def s27_x_4:=t16 s27_d_4
def s27_d_5:=[q2z,yL::qs,q1d,y0l::qC]
def s27_x_5:=t16 s27_d_5
def s27_d_6:=[qs]
set_option maxHeartbeats 0 in
theorem s27_L:Lw true s27_R s27_T 7:=by
  have z:∀ s∈s27_Z,SP true s27_R s27_T s:=zS 0 s27_B s3_B s3_L (zS 1 s27_B s26_B s26_L (zS 8 s27_B s7_B s7_L (zS 0 s27_B s10_B s10_L (zS 4 s27_B s14_B s14_L (zS 0 s27_B s2_B s2_L (zN))))))
  have tp:TP true s27_R s27_T s27_t:=mTP2 z
  have c:=mDC2 s27_B tp 12 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) s27_PM s27_QM s27_C16 s27_K16
  have l4:=lSF2 s27_d_4 0 [] (dH s27_P 2 2 [52]) c (LN0 true s27_T 3)
  have n4:2=s27_d_4.length:=rfl
  have l5:=lSF2 s27_d_5 2 s27_x_4 (dH s27_P 63 78 [0x34346600122150e1500374e0833001221509950e2ab0ab01e10e11e10e2102e7010b1b2b1b20e5]) c l4 n4
  have n5:4=s27_d_5.length:=rfl
  have l6:=lSF2 s27_d_6 4 s27_x_5 (dH s27_P 26 28 [0x343434343434122170081b3002b4]) c l5 n5
  exact lSr2 s27_B l6

def s28_T:=0x8efa8efa8efa8efa
def s28_R:=[0,1,2,3]
def s28_E:=[(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s28_B:bOK s28_T s28_R s28_E=true:=by decide +kernel
def s28_Z:=[(21845,4,[1,2,3],false),(65280,4,[0,1,2],false),(52428,4,[0,2,3],false),(13107,3,[0,2,3],false),(43605,4,[1,0,2],false)]
def s28_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(2,[(1,0,1)]),(0,[(3,1,0)]),(2,[(3,0,2)]),(0,[(3,0,2)]),(2,[(1,0,2)]),(0,[(0,0,2)]),(4,[]),(2,[(3,0,1)])]
def s28_t:Tb:=(s28_C.map (mC true s28_Z),[],[[]],[1,3,4,5,6,7,9,10,11,15],[0,2,8,12,13,14])
def s28_PM:=[2,8,16,32,64,128,512,1024,2048,32768]
def s28_QM:=[1,4,256,4096,8192,16384]
def s28_C16:=t16 s28_t.cuts
def s28_K16:=t16 (s28_t.kws.map mK)
def s28_P:=[[1,2,3,0,16,13,15,20,10,12,14,17,18,19,21,6],[22,9,48,4,7,24,26,8,23,25,11,27,28,29,30,33],[34,42,46,5,31,32,35,36,37,38,39,40,41,43,44,45],[47,49]]
def s28_d_2:=[[y3,y4d,yS],[y3j,y07,yS]]
def s28_x_2:=t16 s28_d_2
def s28_d_3:=[[y3,y1,y4,y6y],[y2y,y4,y7,y5],[yL,y01,y4,y7],[y01,y1,yS,y7],[y3,y07,yS,y7],[y3,y07,y4,y4e],y6z::q1B,y3::y4d::q0p,[yg,y3,y07,yS],y6A::q1B,[y3,y1,yS,y1P],y3j::q5,[y3,y07,yS,y1P],y3j::y07::q0p,[y1t,y3,y07,yS]]
def s28_x_3:=t16 s28_d_3
def s28_d_4:=[[y3,y1,y4,y3E,y5],y3::y30::q5,y3::y6B::q5,yz::q0V,yg::q0V,y01::q0V,[y3,y07,y4,y7,y5],[yL,y3,y4,y7,y5],[y3,y1,yS,y7,y5],[y0l,y3,y1,y7,y5],[y3,y1,y4,y4e,y5],yg::y3::y32::q0p,yg::y2y::q1B,y2y::q1B,y3::y6C::q5,yg::q1U,yL::yg::q1B,yg::q1d,y0l::yg::qC,[y3,y1,y4,y6D,y5],y37::qs,[yL,y01,y3,y4],[y01,y3,y1,yS,y4],y3::y1::y3G::q0p,y3d::qs,y3::y27::q5,[y3,y1,y4,y40,y5],y3::y1::y4f::q0p,[y3,y1,y4,y1P,y5],y1t::qs,[y3,y07,y1,yS,y4],y3::y07::y4f::q0p,[y3,y07,y4,y1P,y5],y1t::q1U,[y3,y07,yS,y4],[y3,y1,y4,y6E,y5],[y0l,y3,y1,yS,y4],y3::y3H::q5]
def s28_x_4:=t16 s28_d_4
def s28_d_5:=[yz::qs,y3::q0V,yg::qs,y01::qs,y3::yQ::q5,y0y::qs,q2z,q1U,yL::q1B,y3::q0M,y0l::qs]
def s28_x_5:=t16 s28_d_5
def s28_d_6:=[qs]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_L:Lw true s28_R s28_T 7:=by
  have z:∀ s∈s28_Z,SP true s28_R s28_T s:=zS 0 s28_B s5_B s5_L (zS 8 s28_B s14_B s14_L (zS 2 s28_B s4_B s4_L (zS 0 s28_B s2_B s2_L (zE 0 3 s28_B s8_B s8_L (zN)))))
  have tp:TP true s28_R s28_T s28_t:=mTP2 z
  have c:=mDC2 s28_B tp 12 63 10 6 64 0x41041041041041 0xfffffffffffffff s28_PM s28_QM s28_C16 s28_K16
  have l2:=lSF2 s28_d_2 0 [] (dH s28_P 0 0 []) c (LN0 true s28_T 1)
  have n2:2=s28_d_2.length:=rfl
  have l3:=lSF2 s28_d_3 2 s28_x_2 (dH s28_P 4 4 [39253]) c l2 n2
  have n3:15=s28_d_3.length:=rfl
  have l4:=lSF2 s28_d_4 15 s28_x_3 (dH s28_P 94 117 [0x3901021b8530a64b00a6430b02152e0b15c821b227b313372130b42b4b400ab9360220220bc0b51bd3021b512bcba10beb6102bb4711babb00321]) c l3 n3
  have n4:38=s28_d_4.length:=rfl
  have l5:=lSF2 s28_d_5 38 s28_x_4 (dH s28_P 235 51 [0x13e02925200a3133632121363e04343b0b8b82121b1b2337b3b5008432bd1e0ba2be33800bb3433bfbfc0c1c2c30321128c98ca33b03303300b40c4c503cb321,0x221e0200cc1121213cd2321e0200ce2121e0213cf322112002d02d11021210e0101c602d2b62b6b1b6c00e12d32d40100c70e11e5010b9b2b9c10e2c40e13d53,0x87c20c52121c60c70e1b70e1b73d683211200b70b3c300b70e0]) c l4 n4
  have n5:11=s28_d_5.length:=rfl
  have l6:=lSF2 s28_d_6 11 s28_x_5 (dH s28_P 26 31 [0x3139353a303641b01b1b20017b300b5]) c l5 n5
  exact lSr2 s28_B l6

def s29_T:=0x9bfe9bfe9bfe9bfe
def s29_R:=[0,1,2,3]
def s29_E:=[(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s29_B:bOK s29_T s29_R s29_E=true:=by decide +kernel
def s29_Z:=[(65280,4,[2,1,0],true),(13107,5,[0,2,3],false),(3855,4,[0,1,3],false),(43605,4,[1,0,2],false),(61680,4,[3,0,1],true),(21845,4,[2,1,3],false)]
def s29_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(1,[(3,0,2)]),(2,[]),(3,[]),(4,[]),(4,[(3,1,0)]),(2,[(3,0,2)]),(5,[])]
def s29_t:Tb:=(s29_C.map (mC true s29_Z),[],[[]],[1,2,3,4,5,6,7,8,9,11,12,15],[0,10,13,14])
def s29_PM:=[2,4,8,16,32,64,128,256,512,2048,4096,32768]
def s29_QM:=[1,1024,8192,16384]
def s29_C16:=t16 s29_t.cuts
def s29_K16:=t16 (s29_t.kws.map mK)
def s29_P:=[[0,1,2,3,4,5,6,7,8,9]]
def s29_d_5:=[y01::qs]
def s29_x_5:=t16 s29_d_5
def s29_d_6:=[qs]
set_option maxHeartbeats 0 in
theorem s29_L:Lw true s29_R s29_T 7:=by
  have z:∀ s∈s29_Z,SP true s29_R s29_T s:=zS 8 s29_B s5_B s5_L (zS 0 s29_B s0_B s0_L (zS 0 s29_B s4_B s4_L (zE 0 3 s29_B s4_B s4_L (zS 4 s29_B s26_B s26_L (zS 0 s29_B s10_B s10_L (zN))))))
  have tp:TP true s29_R s29_T s29_t:=mTP2 z
  have c:=mDC2 s29_B tp 9 15 12 4 16 18764998447377 0xffffffffffff s29_PM s29_QM s29_C16 s29_K16
  have l5:=lSF2 s29_d_5 0 [] (dH s29_P 29 30 [0x12213455443340226640e0220270]) c (LN0 true s29_T 4)
  have n5:1=s29_d_5.length:=rfl
  have l6:=lSF2 s29_d_6 1 s29_x_5 (dH s29_P 19 21 [0x1e1355380091e40013005]) c l5 n5
  exact lSr2 s29_B l6

def s30_T:=0x838feeec838feeec
def s30_R:=[0,1,2,3,4]
def s30_E:=[(0,4,5),(1,0,2),(2,1,5),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s30_B:bOK s30_T s30_R s30_E=true:=by decide +kernel
def s30_Z:=[(84215045,4,[1,4,3],false),(168430090,5,[1,3,4],false),(3435934515,6,[0,2,1,3],false),(15728880,4,[0,1,4],false),(572662306,4,[3,2,4],false),(4026593280,4,[0,1,4],false),(2779096485,7,[1,0,3,4],false),(4278190080,4,[1,2,0],true),(1426085120,4,[1,2,4],false),(3435921408,3,[3,2,0],true),(4278255360,7,[0,1,2,4],false),(3342387,4,[0,4,2],false),(4027576335,7,[1,0,4,2],false),(16711935,7,[1,0,4,2],false),(2863267840,4,[3,2,1],true),(2863311530,7,[1,2,3,4],false)]
def s30_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(1,[(0,0,2)]),(1,[(2,0,2)]),(2,[]),(3,[]),(1,[(3,0,2)]),(4,[]),(5,[]),(6,[(0,0,3)]),(7,[]),(7,[(0,0,2)]),(8,[]),(6,[(3,0,3)]),(9,[]),(6,[]),(10,[(0,1,3)]),(11,[]),(1,[(1,0,2)]),(12,[(1,0,2)]),(13,[]),(14,[]),(10,[(3,1,3)]),(12,[(3,0,2)]),(10,[(3,2,3)]),(15,[]),(10,[])]
def s30_t:Tb:=(s30_C.map (mC true s30_Z),[],[[]],[2,3,5,6,7,9,10,11,13,14,15,16,17,18,19,23,24,25,31],[0,1,4,8,12,20,21,22,26,27,28,29,30])
def s30_PM:=[4,8,32,64,128,512,1024,2048,8192,16384,32768,65536,131072,262144,524288,8388608,16777216,33554432,2147483648]
def s30_QM:=[1,2,16,256,4096,1048576,2097152,4194304,67108864,134217728,268435456,536870912,1073741824]
def s30_C16:=t16 s30_t.cuts
def s30_K16:=t16 (s30_t.kws.map mK)
def s30_P:=[[0,5,1,4,7,10,2,3,6,8,16,20,14,11,17,25],[29,33,27,15,28,18,30,31,32,34,9,12,13,19,21,22],[23,35,24,26]]
def s30_d_6:=[y3::y1::y4::y6F::qD,y3::y1::y4::y6G::qD,y0p::y3::yt::q4,y6H::q4,y3::y1::y6I::qD,y0o::q4,y0p::y02::ql,y6J::ql,y3::y1::y6K::qj]
def s30_x_6:=t16 s30_d_6
def s30_d_7:=[y3::y1::y4::q0W,y0y::ql,y3::yt::q4,q0x,yq::ql,y02::ql,q10,y0p::ql]
def s30_x_7:=t16 s30_d_7
def s30_d_8:=[ql]
set_option maxHeartbeats 0 in
theorem s30_L:Lw true s30_R s30_T 9:=by
  have z:∀ s∈s30_Z,SP true s30_R s30_T s:=zS 0 s30_B s7_B s7_L (zS 1 s30_B s0_B s0_L (zE 1 4 s30_B s6_B s6_L (zS 4 s30_B s14_B s14_L (zS 1 s30_B s10_B s10_L (zS 12 s30_B s14_B s14_L (zE 0 2 s30_B s25_B s25_L (zS 24 s30_B s7_B s7_L (zS 8 s30_B s3_B s3_L (zS 18 s30_B s2_B s2_L (zS 8 s30_B s27_B s27_L (zS 0 s30_B s5_B s5_L (zE 2 3 s30_B s28_B s28_L (zS 0 s30_B s28_B s28_L (zS 17 s30_B s5_B s5_L (zS 1 s30_B s29_B s29_L (zN))))))))))))))))
  have tp:TP true s30_R s30_T s30_t:=mTP2 z
  have c:=mDC2 s30_B tp 27 8191 19 13 8192 (oL [4504149450301441,0x200100080040020,563018681287680,0x40020010008004]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,127]) s30_PM s30_QM s30_C16 s30_K16
  have l6:=lSF2 s30_d_6 0 [] (dH s30_P 172 74 [0x2026070330606e21e13302021803034403031e29191e26116bf6030341050ef204e13e10e75e147471717171747471e071e13e11e371e40ef204b24c03e10e7,0xb2e130608c13420109155022011033019191e13006115511810202331e13301101e1037011]) c (LN0 true s30_T 5)
  have n6:9=s30_d_6.length:=rfl
  have l7:=lSF2 s30_d_7 9 s30_x_6 (dH s30_P 490 61 [0x2020e322002202020202020210e21e14b14b1221022022022021e7b71e05131e1002e3010b80e02121e85131b902020e2202020200210201e14e10220220202,0x1e1406240624646e2464646463e06041416041494e013e064464e353e165a6ab3656b55e14e1ba4ba454545454504250424b14b145454453e45e2c25e2051505,0x15e215951593e10732272330bb33470331bc3373023e19a3e11b03354747e24747474774474e13e475575b37575e230332232330bd33530313e003e19a3e11b0,0x3344848e2b3858c38588b148454b13e485c48b3c5858b65e102020e220202020022002202201e15e1141e031be0220220020021221ea0e22e3010b81e0c61314,0x2121e50e1202020020020202020212021e1b555b60221c702e000210021e1]) c l6 n6
  have n7:8=s30_d_7.length:=rfl
  have l8:=lSF2 s30_d_8 8 s30_x_7 (dH s30_P 39 60 [0xb42b42e2b02a2b42b422b7b92b0aab0b5bbbcbd2ac82b0b02b62beb0ab0a]) c l7 n7
  exact lSr2 s30_B l8

def s31_T:=0xbffebffebffebffe
def s31_R:=[0,1,2,3]
def s31_E:=[(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s31_B:bOK s31_T s31_R s31_E=true:=by decide +kernel
def s31_Z:=[(21845,5,[1,2,3],false)]
def s31_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s31_t:Tb:=(s31_C.map (mC true s31_Z),[],[[]],[1,2,3,4,5,6,7,8,9,10,11,12,13,15],[0,14])
def s31_PM:=[2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,32768]
def s31_QM:=[1,16384]
def s31_C16:=t16 s31_t.cuts
def s31_K16:=t16 (s31_t.kws.map mK)
def s31_P:=[[0]]
def s31_d_5:=[qs]
set_option maxHeartbeats 0 in
theorem s31_L:Lw true s31_R s31_T 6:=by
  have z:∀ s∈s31_Z,SP true s31_R s31_T s:=zS 0 s31_B s0_B s0_L (zN)
  have tp:TP true s31_R s31_T s31_t:=mTP2 z
  have c:=mDC2 s31_B tp 1 3 14 2 4 89478485 268435455 s31_PM s31_QM s31_C16 s31_K16
  have l5:=lSF2 s31_d_5 0 [] (dH s31_P 2 5 [61376]) c (LN0 true s31_T 4)
  exact lSr2 s31_B l5

def s32_T:=0x8adffefe8adffefe
def s32_R:=[0,1,2,3,4]
def s32_E:=[(0,0,1),(1,0,2),(2,0,4),(3,16,24),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s32_B:bOK s32_T s32_R s32_E=true:=by decide +kernel
def s32_Z:=[(4042264335,6,[1,0,3,2],false),(3342387,5,[0,2,4],false),(2779096485,6,[1,0,3,4],false),(855651072,3,[0,2,4],false),(84215045,3,[1,4,3],false),(4042260480,3,[3,0,1],true),(2857740885,6,[1,0,2,4],false),(4278255360,5,[0,1,2,4],false)]
def s32_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,1,2),(0,4,3)]),(1,[]),(2,[(3,2,3),(1,4,1)]),(2,[]),(3,[]),(2,[(3,1,3)]),(0,[(1,1,2)]),(2,[(1,1,2)]),(1,[(0,0,2)]),(4,[]),(5,[]),(1,[(3,0,2)]),(1,[(3,0,2),(1,3,1)]),(1,[(3,0,2),(3,3,1)]),(2,[(3,2,3)]),(1,[(1,2,0)]),(1,[(0,0,1)]),(6,[]),(7,[]),(1,[(2,0,2)]),(0,[]),(1,[(1,1,2)])]
def s32_t:Tb:=(s32_C.map (mC true s32_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12,13,14,15,16,17,18,19,20,22,23,25,27,31],[0,8,21,24,26,28,29,30])
def s32_PM:=[2,4,8,16,32,64,128,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,1048576,4194304,8388608,33554432,134217728,2147483648]
def s32_QM:=[1,256,2097152,16777216,67108864,268435456,536870912,1073741824]
def s32_C16:=t16 s32_t.cuts
def s32_K16:=t16 (s32_t.kws.map mK)
def s32_P:=[[1,9,10,4,3,6,11,8,18,15,23,22,24,25,27,26],[0,2,28,29,30,31,20,7,32,33,36,37,38,40,16,17],[21,5,34,35,12,13,39,14,41,19]]
def s32_d_3:=[[y3,y0q,y4,y29],y2a::q2B,y6L::q2B,[y3,y0q,y4,y6M]]
def s32_x_3:=t16 s32_d_3
def s32_d_4:=[y3::y6N::qj,y6O::qw,yJ::y2a::q0N,[y3,y1,y4,y29,y08],[y3,y0q,y4,y1c,y0],[yr,y3,y1,y4,y29],[y3,y1,y4,y29,y0T],[y3,y1,y4,y6P,y0],yy::y2a::q0N,y3::y0q::y1Q::qD,y17::y3::y0q::qD,y2K::y3::q2B,y3::y0q::y6Q::qD,y44::y3::y0q::qD,y6R::y3::q2B,y8::y3::q2B,[y2K,y3,y1,y1Q,y0],y2K::y17::q1m,yr::y2a::q0N,y3::y6S::qj]
def s32_x_4:=t16 s32_d_4
def s32_d_5:=[y38::ql,[yJ,y3,y1,y5,y0,y0T],y8::yJ::qw,[y3,y1,y4,y1c,y0,y08],[yr,y3,y1,y4,y1c,y0],[y3,y1,y4,y1c,y0,y0T],[y3,y1,y4,y29,y0],y8::yy::qw,y3::y45::qj,yr::q2A,q2A,yr::y3::y1::y1Q::qD,yr::y17::qN,y2K::yr::qw,y8::yr::qw,y6T::ql,y3::y2a::q0N]
def s32_x_5:=t16 s32_d_5
def s32_d_6:=[yJ::ql,y3::y1::y4::y7::qD,[y3,y1,y4,y1c,y0],yy::ql,q0d,y0H::ql,yr::ql,q1T,q10,y8::qw]
def s32_x_6:=t16 s32_d_6
def s32_d_7:=[ql]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_L:Lw true s32_R s32_T 8:=by
  have z:∀ s∈s32_Z,SP true s32_R s32_T s:=zE 2 4 s32_B s18_B s18_L (zS 0 s32_B s0_B s0_L (zE 0 2 s32_B s18_B s18_L (zS 8 s32_B s2_B s2_L (zS 0 s32_B s2_B s2_L (zS 20 s32_B s2_B s2_L (zE 0 3 s32_B s31_B s31_L (zS 8 s32_B s16_B s16_L (zN))))))))
  have tp:TP true s32_R s32_T s32_t:=mTP2 z
  have c:=mDC2 s32_B tp 22 255 24 8 256 (oL [72340172838076673,4521260802379792,72340172838076673,16]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) s32_PM s32_QM s32_C16 s32_K16
  have l3:=lSF2 s32_d_3 0 [] (dH s32_P 0 0 []) c (LN0 true s32_T 2)
  have n3:4=s32_d_3.length:=rfl
  have l4:=lSF2 s32_d_4 4 s32_x_3 (dH s32_P 15 26 [0xb0b0b5a0b0b1b2ab5b5b6b6ab6]) c l3 n3
  have n4:20=s32_d_4.length:=rfl
  have l5:=lSF2 s32_d_5 20 s32_x_4 (dH s32_P 95 13 [0xb00403c6a3b1b203b405bc03b3b7b8300b2b37e1b7b53303b91e2221220babd6beb46c7c86bf6c0bac94c9c15bdcacacb0c2b3be3c1cb30c2c002cccd0503e09,0x9b1b6b9c20099]) c l4 n4
  have n5:17=s32_d_5.length:=rfl
  have l6:=lSF2 s32_d_6 17 s32_x_5 (dH s32_P 305 107 [0x440c31044013c43100125b04e111c31a1c3b14e31e02210201441203301215220e111bcbc0e01b21b40eb13381b3558b738381107701441013c4370016771e07,0x12117e0b8b2912126229290209114242e0020303281e0701ceb91100514e011bb013c43100121e22212e10ba6bd66004be2bb5c7446003c838017662c6b46121,0x26e1116bf14141e302012155033055125522a2b3c5424c02c5020c5125e122020303285538c13880e132380e4b122ccb822bf0e72e1]) c l5 n5
  have n6:10=s32_d_6.length:=rfl
  have l7:=lSF2 s32_d_7 10 s32_x_6 (dH s32_P 24 41 [0xe1b0a4400b10e0b2b4b3b70ef00b8b9bbbb0e2ba]) c l6 n6
  exact lSr2 s32_B l7

def s33_T:=0xacafaca0acafaca
def s33_R:=[0,1,2,3,4]
def s33_E:=[(0,0,1),(1,4,6),(2,1,5),(3,4,12),(4,12,28)]
set_option maxHeartbeats 0 in
theorem s33_B:bOK s33_T s33_R s33_E=true:=by decide +kernel
def s33_Z:=[(1347440720,3,[1,3,4],false),(855651072,3,[0,2,4],false)]
def s33_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s33_t:Tb:=(s33_C.map (mC true s33_Z),[],[[]],[1,3,6,7,9,11,12,13,14,15,17,19,22,23,25,27],[0,2,4,5,8,10,16,18,20,21,24,26,28,29,30,31])
def s33_PM:=[2,8,64,128,512,2048,4096,8192,16384,32768,131072,524288,4194304,8388608,33554432,134217728]
def s33_QM:=[1,4,16,32,256,1024,65536,262144,1048576,2097152,16777216,67108864,268435456,536870912,1073741824,2147483648]
def s33_C16:=t16 s33_t.cuts
def s33_K16:=t16 (s33_t.kws.map mK)
def s33_P:=[[0,1]]
def s33_d_5:=[ql]
set_option maxHeartbeats 0 in
theorem s33_L:Lw true s33_R s33_T 6:=by
  have z:∀ s∈s33_Z,SP true s33_R s33_T s:=zS 4 s33_B s2_B s2_L (zS 8 s33_B s2_B s2_L (zN))
  have tp:TP true s33_R s33_T s33_t:=mTP2 z
  have c:=mDC2 s33_B tp 2 65535 16 16 65536 (oL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,65535]) s33_PM s33_QM s33_C16 s33_K16
  have l5:=lSF2 s33_d_5 0 [] (dH s33_P 8 10 [60415861009]) c (LN0 true s33_T 4)
  exact lSr2 s33_B l5

def r_T:=0x8d8dffff00ffc8c8
def r_R:=[0,1,2,3,4,5]
def r_E:=[(0,2,3),(1,1,3),(2,2,6),(3,16,24),(4,0,16),(5,0,32)]
set_option maxHeartbeats 0 in
theorem r_B:bOK r_T r_R r_E=true:=by decide +kernel
def r_Z:=[(0x44004400440044,5,[2,4,5],false),(0x4444000044440000,3,[2,3,5],true),(1145324612,3,[2,4,3],false),(0x2020202020202020,4,[5,3,4],false),(0x4400440044004400,3,[5,2,4],false),(0xa000a000a000a0,4,[1,4,5],false),(0xff00ff00ff00ff,9,[1,0,2,4,5],false),(0xff00ff0000ff00ff,9,[1,0,2,3,4],false),(0xf000f000f000f0,6,[1,0,4,5],false),(2694881440,3,[1,4,3],false),(0xff00ff00ff00ff00,8,[5,1,0,2,4],false),(0xf0f0f0f0f0f0f0f0,8,[1,0,5,3,4],false),(202116108,3,[0,4,3],false),(0xff00000000000000,3,[2,0,1],true),(0x1010101010101010,4,[5,3,4],false),(0xa0a00000a0a00000,3,[3,5,1],true),(0xf0f0f0f0f0f0f0f,8,[5,1,0,3,4],false),(0xaaaa5555aaaa5555,8,[1,5,2,3,0],false),(0x1111000011110000,3,[2,3,5],true),(0xf000f000f000f,6,[1,4,5,0],false),(0xaa55aa55aa55aa55,9,[1,5,0,2,4],false),(0xa000a000a000a000,4,[1,5,4],false),(0xf000f000f000f00,6,[5,1,0,4],false),(0x202020202020202,4,[5,3,4],false),(0xff000000000000,3,[2,0,1],true),(0xa0a0a0a0a0a0a0a,6,[1,5,3,4],false),(0xcccccccccccccccc,8,[5,0,2,3,4],false),(0xc0c00000c0c00000,3,[3,5,0],true),(1347440720,3,[1,4,3],false),(0xa0a0a0a0a0a0a0a0,6,[1,5,3,4],false),(0xaaaaaaaa55555555,8,[1,0,2,3,4],false),(0xa000a000a000a,4,[1,4,5],false),(0xa0a00000a0a0000,3,[3,5,1],true),(4785147619639313,4,[4,5,2],false),(0xcc00cc00cc00cc00,5,[5,0,2,4],false),(0xffff0000ffff0000,6,[3,2,5,0,1],true),(0xa000a000a000a00,4,[1,5,4],false)]
def r_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(2,1,2),(3,3,0)]),(0,[(2,1,2)]),(0,[(2,2,1),(3,3,0)]),(1,[]),(2,[]),(0,[(2,1,2),(1,3,0)]),(3,[]),(3,[(3,0,1)]),(4,[]),(0,[(0,1,2)]),(5,[]),(0,[(1,1,2)]),(6,[(1,1,2),(3,1,3),(3,6,0),(1,3,4)]),(7,[(1,1,2),(0,4,3),(1,4,3),(3,6,7),(3,8,5)]),(8,[(2,2,3),(2,0,4)]),(9,[]),(3,[(3,1,2)]),(10,[(0,2,1),(3,5,4),(1,2,3),(2,1,4)]),(10,[(1,2,3),(3,2,4),(3,6,1)]),(11,[(0,1,0),(3,5,4),(1,3,2),(0,4,7)]),(11,[(3,1,4),(3,5,0),(2,4,2)]),(10,[(1,2,3),(3,2,0),(3,6,1)]),(3,[(1,1,0)]),(11,[(0,1,0),(3,5,2),(3,3,4),(1,7,2)]),(11,[(3,1,2),(3,5,0),(2,4,2)]),(12,[]),(13,[]),(11,[(3,1,2),(3,5,4),(1,3,2),(0,4,7)]),(3,[(0,1,2)]),(10,[(1,2,3),(0,2,4),(3,6,0),(3,7,1)]),(14,[(1,1,0)]),(15,[]),(6,[(1,1,2),(3,1,3),(3,6,0),(1,7,4),(0,5,8)]),(0,[]),(11,[(3,1,4),(3,5,0),(3,3,4),(1,7,2)]),(11,[(3,1,4),(3,5,0),(1,3,2),(0,4,7)]),(11,[(3,1,4),(3,5,0),(2,4,2),(1,7,6)]),(10,[(1,2,3),(0,2,0),(3,6,4),(3,7,1)]),(7,[(1,1,2),(3,1,4),(3,6,0),(2,4,3),(3,8,5)]),(16,[(2,4,0),(3,5,2),(0,1,6)]),(16,[(2,4,0),(3,5,2),(3,1,6)]),(6,[(1,1,2),(3,1,3),(3,6,0),(2,3,4),(3,8,5)]),(11,[(3,1,4),(3,5,0),(2,4,2),(2,7,3)]),(7,[(1,1,2),(3,1,4),(3,6,3),(2,4,3),(3,8,5)]),(11,[(3,1,4),(3,5,2),(2,4,2),(2,7,3)]),(7,[(1,1,2),(3,1,4),(2,4,3),(3,7,0)]),(7,[(1,1,2),(3,1,4),(2,4,3),(3,4,3),(1,7,8)]),(14,[(3,1,2)]),(11,[(0,1,2),(3,5,4),(1,3,2),(0,4,7)]),(7,[(1,1,2),(3,1,3),(3,3,4)]),(7,[(1,1,2),(3,1,3),(2,4,3),(3,7,5)]),(17,[(1,4,2),(1,3,1),(0,4,6)]),(6,[(1,1,2),(0,3,4),(3,1,6)]),(11,[(0,1,2),(2,4,2),(2,6,3),(1,7,5)]),(16,[(0,2,1),(3,3,4),(1,6,0)]),(11,[(3,1,2),(3,5,0),(3,3,4),(1,7,2)]),(16,[(0,2,1),(1,3,0),(0,4,6)]),(11,[(3,1,2),(3,5,0),(1,3,2),(0,4,7)]),(11,[(3,1,2),(3,5,0),(2,4,2),(1,7,6)]),(7,[(1,1,2),(3,1,3),(3,6,0),(2,4,3),(3,8,5)]),(6,[(1,1,2),(3,1,4),(3,6,0),(2,3,4),(3,8,5)]),(11,[(3,1,2),(3,5,0),(2,4,2),(2,7,3)]),(17,[(3,4,2),(1,3,1)]),(7,[(1,1,2),(3,1,3),(2,4,3),(3,7,0)]),(11,[(3,1,2),(2,4,2),(2,6,3),(1,7,5)]),(7,[(1,1,2),(3,1,3),(2,4,3),(3,4,3),(1,7,8)]),(6,[(1,1,2),(3,1,3),(1,3,4)]),(11,[(3,3,4),(1,5,2),(3,1,6),(3,7,0)]),(0,[(1,1,2),(0,1,2)]),(10,[(1,2,3),(3,4,0)]),(6,[(1,1,2),(0,3,4),(1,3,4),(3,6,7)]),(16,[(3,3,4),(1,5,0),(2,4,0),(3,7,2)]),(11,[(3,3,4),(1,5,2),(2,4,2)]),(7,[(1,1,2),(1,4,3),(2,4,3),(3,7,5)]),(17,[(1,4,2),(2,4,1),(2,6,3)]),(18,[]),(10,[(1,2,3),(1,4,0),(3,2,6),(3,7,1)]),(11,[(1,3,2),(2,4,2),(1,6,0),(0,4,5)]),(11,[(1,3,2),(0,4,5),(3,1,6),(3,7,0)]),(10,[(1,2,3),(0,2,4)]),(7,[(1,1,2),(2,4,3),(1,6,1),(3,6,0)]),(7,[(1,1,2),(2,4,3),(1,6,1),(3,6,5)]),(19,[(2,1,2),(3,4,3)]),(7,[(1,1,2),(2,4,3),(3,6,0),(3,6,5)]),(6,[(1,1,2),(2,3,4),(3,6,5),(0,0,7)]),(8,[(2,2,3)]),(6,[(3,1,2),(0,3,4),(1,3,4),(3,6,7)]),(16,[(3,3,4),(1,5,0),(2,4,0),(1,7,1)]),(7,[(3,1,2),(2,4,3),(1,6,5),(1,6,1)]),(7,[(3,1,2),(2,4,3),(1,6,5),(3,6,0)]),(7,[(2,4,3),(1,5,1),(3,5,0),(3,6,2)]),(7,[(3,1,2),(2,4,3),(1,6,1),(3,6,0)]),(6,[(0,3,4),(3,1,5),(3,6,0)]),(7,[(3,1,4),(3,5,0),(1,4,3)]),(7,[(2,4,3),(1,5,1),(3,5,0),(1,6,2)]),(7,[(2,4,3),(1,5,1),(1,5,0)]),(20,[(2,4,1),(1,5,2),(3,5,0),(1,6,3)]),(7,[(2,4,3),(1,5,1),(1,5,0),(1,6,2)]),(20,[(2,4,1),(1,5,2),(3,5,0),(3,6,3)]),(7,[(2,4,3),(1,5,1),(1,5,0),(3,6,2)]),(7,[(2,4,3),(1,5,1),(0,6,0),(3,7,4),(1,6,2)]),(7,[(2,4,3),(3,5,0),(1,5,2),(3,1,7)]),(7,[(2,4,3),(3,5,0),(3,5,2),(1,1,7)]),(16,[(3,2,4),(3,5,1),(1,3,0)]),(7,[(0,1,0),(3,5,4),(1,1,2)]),(10,[(0,2,1),(3,5,4),(1,2,3)]),(11,[(0,1,0),(3,5,4),(3,3,4)]),(11,[(0,1,0),(3,5,4),(1,3,2)]),(11,[(0,1,0),(3,5,4),(1,4,2)]),(11,[(0,1,0),(3,5,4),(2,4,2)]),(10,[(0,2,1),(3,5,4),(2,1,4)]),(17,[(1,3,1),(0,4,5)]),(10,[(0,2,1),(3,5,0),(1,2,3)]),(10,[(3,2,0),(3,5,1)]),(16,[(2,4,0),(1,5,2)]),(11,[(0,1,0),(3,5,2),(3,6,4)]),(21,[]),(22,[]),(11,[(0,1,0),(3,5,2),(3,3,4)]),(11,[(0,1,0),(3,5,2),(2,4,2)]),(23,[]),(24,[]),(10,[(0,2,1),(1,2,3),(2,1,4)]),(10,[(0,2,1),(1,2,3),(2,1,0)]),(11,[(0,1,0),(3,3,4),(1,6,2)]),(11,[(0,1,0),(1,3,2),(0,4,6)]),(11,[(0,1,0),(1,4,2),(3,5,6)]),(11,[(0,1,0),(2,4,2),(1,6,5)]),(25,[(2,3,1),(1,4,0)]),(26,[(2,4,0),(1,5,1),(3,6,2)]),(22,[(0,2,1)]),(11,[(3,3,4),(1,5,2),(0,4,2)]),(22,[(0,0,3)]),(22,[(3,0,3)]),(11,[(1,3,2),(1,4,2),(0,4,5)]),(22,[(1,0,3)]),(11,[(1,3,2),(2,4,2),(0,4,5)]),(11,[(2,4,2),(3,5,0),(2,5,3)]),(16,[(2,4,0),(3,5,1),(2,5,3)]),(25,[(2,3,1)]),(10,[(1,2,3),(0,2,4),(3,6,0)]),(14,[]),(11,[(0,1,4),(3,3,4),(1,6,2)]),(11,[(0,1,4),(1,3,2),(0,4,6)]),(6,[(1,1,2),(3,1,3),(3,6,0),(1,7,4)]),(6,[(1,1,2),(3,1,3),(3,6,0),(3,7,4)]),(6,[(1,1,2),(3,1,3),(3,6,0),(0,3,4)]),(7,[(1,1,2),(3,1,4),(3,6,0),(3,3,4)]),(6,[(1,1,2),(3,1,3),(3,6,0),(2,3,4)]),(7,[(1,1,2),(3,1,4),(3,6,3),(2,4,3)]),(10,[(1,2,3),(0,2,0),(3,6,4)]),(7,[(1,1,2),(3,1,4),(2,4,3),(3,7,5)]),(16,[(2,4,0),(3,5,2)]),(6,[(1,1,2),(3,1,3),(2,3,4),(3,7,5)]),(7,[(1,1,2),(3,1,4),(2,4,3),(3,4,3)]),(11,[(0,1,2),(3,5,4),(2,6,3)]),(11,[(0,1,2),(3,5,4),(3,3,4)]),(11,[(0,1,2),(3,5,4),(1,3,2)]),(11,[(0,1,2),(3,3,4),(1,6,2)]),(6,[(1,1,2),(3,1,4)]),(6,[(1,1,2),(3,1,4),(1,3,4)]),(17,[(1,4,2),(1,3,1)]),(11,[(0,1,2),(1,3,2),(0,4,6)]),(6,[(1,1,2),(3,1,4),(3,6,0),(0,3,4)]),(6,[(1,1,2),(3,1,4),(3,6,0),(1,3,4)]),(7,[(1,1,2),(3,1,3),(3,6,0),(3,3,4)]),(6,[(1,1,2),(3,1,4),(3,6,0),(2,3,4)]),(6,[(1,1,2),(3,1,4),(3,6,3),(0,3,4)]),(10,[(1,2,3),(0,2,0)]),(6,[(1,1,2),(3,1,4),(2,3,4),(3,7,5)]),(7,[(1,1,2),(3,1,3),(2,4,3),(3,4,3)]),(10,[(1,2,3),(2,4,0),(3,6,5)]),(11,[(3,3,4),(1,5,2),(0,1,6)]),(6,[(1,1,2),(0,3,4),(1,3,4)]),(7,[(1,1,2),(3,3,4),(1,6,3)]),(11,[(3,3,4),(2,4,2),(1,6,0)]),(16,[(3,3,4),(2,4,0),(3,6,2)]),(11,[(3,3,4),(2,4,2)]),(6,[(1,1,2),(3,3,4),(3,6,0)]),(10,[(1,2,3),(3,4,0),(3,6,1)]),(10,[(1,2,3),(3,4,0),(3,6,5)]),(11,[(1,3,2),(2,4,2),(1,6,0)]),(16,[(1,3,0),(2,4,0),(3,6,2)]),(6,[(1,1,2),(0,3,4),(3,6,3)]),(11,[(1,3,2),(0,4,5),(0,1,6)]),(6,[(1,1,2),(0,3,4),(3,1,6),(3,7,0)]),(7,[(1,1,2),(3,3,4)]),(7,[(1,1,2),(2,4,3),(3,6,0)]),(6,[(1,1,2),(1,3,4),(3,1,6),(3,7,0)]),(6,[(1,1,2),(2,3,4),(1,6,1),(3,6,5)]),(7,[(1,1,2),(2,4,3),(1,6,1)]),(11,[(2,4,2),(3,5,1),(2,5,3)]),(11,[(2,4,2),(3,5,0)]),(16,[(2,4,0),(3,5,2),(1,5,1)]),(11,[(2,4,2),(1,5,0),(2,5,3)]),(16,[(2,4,0),(3,5,2),(3,5,1)]),(6,[(1,1,2),(2,3,4),(3,6,0),(3,6,5)]),(10,[(1,2,3),(2,4,0),(3,6,1)]),(7,[(1,1,2),(2,4,3),(3,6,0),(3,1,7)]),(16,[(2,4,0),(3,5,2),(2,5,3)]),(11,[(2,4,2),(2,5,3)]),(11,[(2,4,2),(1,5,0)]),(7,[(1,1,2),(2,4,3),(3,6,5),(3,4,3)]),(27,[]),(16,[(2,4,0),(3,5,2),(1,6,3)]),(6,[(1,1,2),(2,3,4),(3,3,4),(3,7,5)]),(22,[(2,0,3)]),(6,[(3,1,2),(0,3,4),(1,3,4)]),(7,[(3,1,2),(3,3,4),(1,6,3)]),(16,[(3,3,4),(2,4,0),(1,6,1)]),(6,[(3,1,2),(3,3,4),(3,6,0)]),(10,[(3,2,3),(3,4,0),(3,6,1)]),(28,[]),(6,[(3,1,2),(0,3,4),(3,6,3)]),(7,[(3,1,2),(2,4,3),(3,6,0)]),(6,[(3,1,2),(2,3,4),(1,6,5),(1,6,1)]),(11,[(2,4,2),(3,5,1),(1,5,0)]),(7,[(2,4,3),(1,5,1),(3,6,2)]),(19,[(2,1,2)]),(7,[(3,1,2),(2,4,3),(1,6,1)]),(16,[(2,4,0),(1,5,1),(2,5,3)]),(10,[(3,2,3),(2,4,0),(3,6,1)]),(6,[(3,1,2),(3,3,4),(1,6,5)]),(10,[(0,2,4),(3,5,0),(3,6,1)]),(25,[(3,2,3)]),(29,[(2,3,1),(1,4,0)]),(10,[(0,2,0),(3,5,4),(3,6,1)]),(25,[(2,3,1),(2,4,2)]),(26,[(3,3,4),(1,5,0),(0,4,0)]),(26,[(3,3,4),(1,5,0),(2,4,0)]),(26,[(1,3,0),(1,4,0),(0,4,5)]),(26,[(1,3,0),(2,4,0),(0,4,5)]),(7,[(3,1,4),(2,4,3),(3,6,0)]),(7,[(3,1,4),(2,4,3),(3,4,3),(1,6,7)]),(25,[(3,2,3),(1,4,1)]),(30,[(2,4,1),(2,5,3)]),(25,[(1,2,1),(0,3,4)]),(7,[(3,1,3),(2,4,3),(3,6,0)]),(26,[(2,4,0),(2,5,3)]),(7,[(3,1,3),(2,4,3),(3,4,3),(1,6,7)]),(10,[(0,1,4),(3,5,0)]),(7,[(0,0,4),(3,5,3),(2,4,3),(1,7,1)]),(7,[(0,0,4),(3,5,3),(2,4,3),(3,7,0)]),(7,[(0,0,4),(3,5,3),(2,4,3),(3,7,2)]),(10,[(0,1,4),(3,4,0)]),(7,[(0,0,4),(2,4,3),(1,6,1)]),(7,[(0,0,4),(2,4,3),(3,6,2)]),(7,[(0,0,3),(2,4,3),(1,6,1)]),(7,[(0,0,3),(2,4,3),(3,6,2)]),(22,[(0,1,0)]),(7,[(3,1,4),(1,4,3)]),(26,[(3,3,4),(1,5,0),(2,4,0),(1,7,1)]),(6,[(0,3,4),(1,3,4),(3,5,6)]),(26,[(3,3,4),(1,5,0),(2,4,0),(3,7,2)]),(7,[(0,4,3),(1,4,3),(0,0,6)]),(26,[(1,3,0),(2,4,0),(1,6,1)]),(20,[(2,4,1),(1,5,2),(1,6,3)]),(26,[(1,3,0),(2,4,0),(1,6,1),(0,4,5)]),(19,[(2,2,3)]),(26,[(1,3,0),(2,4,0),(1,6,2)]),(23,[(1,1,0)]),(26,[(1,3,0),(2,4,0),(1,6,2),(0,4,5)]),(7,[(2,4,3),(1,5,1),(3,5,0)]),(26,[(2,4,0),(1,5,1),(2,5,3)]),(26,[(2,4,0),(1,5,1),(1,6,2)]),(6,[(2,3,4),(1,5,1),(1,5,0),(1,6,2)]),(6,[(2,3,4),(1,5,1),(1,5,0),(3,6,2)]),(26,[(2,4,0),(1,5,1),(2,6,3)]),(20,[(2,4,1),(1,5,2),(3,5,0)]),(20,[(2,4,1),(1,5,2),(3,6,3)]),(7,[(2,4,3),(1,5,1),(0,6,0),(3,7,4)]),(7,[(2,4,3),(1,5,1),(3,5,2)]),(7,[(2,4,3),(3,5,1),(3,5,0)]),(7,[(2,4,3),(3,5,1),(3,5,2)]),(7,[(2,4,3),(3,5,1),(1,5,2)]),(7,[(2,4,3),(1,5,1)]),(16,[(2,4,0),(3,5,2),(2,5,3),(1,7,6)]),(31,[]),(26,[(2,4,0),(1,5,2),(2,5,3)]),(7,[(2,4,3),(3,5,0),(1,5,2)]),(7,[(2,4,3),(1,5,0),(3,5,2)]),(26,[(2,4,0),(3,5,2),(2,5,3)]),(7,[(2,4,3),(3,5,0),(3,5,2)]),(7,[(2,4,3),(1,5,0),(1,5,2)]),(16,[(2,4,0),(3,5,1),(2,5,3),(1,7,6)]),(11,[(2,4,2),(3,5,0),(2,5,3),(1,7,6)]),(17,[]),(7,[(0,1,0),(3,5,4)]),(25,[]),(11,[(0,1,0),(3,5,4)]),(10,[(0,2,1),(3,5,4)]),(30,[]),(10,[(0,2,1),(3,5,0)]),(11,[(0,1,0),(3,5,2)]),(10,[(0,2,1),(1,2,3)]),(11,[(0,1,0),(3,3,4)]),(11,[(0,1,0),(1,3,2)]),(11,[(0,1,0),(2,4,2)]),(29,[]),(29,[(2,3,1)]),(10,[(0,2,1),(2,1,4)]),(10,[(0,2,1),(2,1,0)]),(11,[(3,3,4),(1,5,2)]),(11,[(3,3,4),(0,4,2)]),(11,[(1,3,2),(1,4,2)]),(11,[(1,3,2),(2,4,2)]),(11,[(1,3,2),(0,4,5)]),(26,[(2,4,0),(1,5,1)]),(16,[(2,4,0),(3,5,1)]),(11,[(0,1,4),(3,5,2)]),(11,[(0,1,4),(3,3,4)]),(11,[(0,1,4),(1,3,2)]),(11,[(0,1,4),(2,4,2)]),(30,[(1,1,2)]),(6,[(1,1,2),(3,1,3),(3,6,0)]),(30,[(3,1,2)]),(6,[(1,1,2),(3,1,3),(3,6,4)]),(6,[(1,1,2),(3,1,3),(0,3,4)]),(7,[(1,1,2),(3,1,4),(3,3,4)]),(6,[(1,1,2),(3,1,3),(2,3,4)]),(11,[(0,1,2),(3,5,4)]),(11,[(0,1,2),(3,3,4)]),(11,[(0,1,2),(1,3,2)]),(11,[(0,1,2),(1,4,2)]),(17,[(1,4,2)]),(11,[(0,1,2),(2,4,2)]),(6,[(1,1,2),(3,1,4),(3,6,0)]),(17,[(2,2,4)]),(6,[(1,1,2),(3,1,4),(3,6,3)]),(6,[(1,1,2),(3,1,4),(0,3,4)]),(6,[(1,1,2),(3,1,4),(2,3,4)]),(10,[(1,2,3),(0,1,4)]),(10,[(1,2,3),(2,1,4)]),(10,[(1,2,3),(0,4,0)]),(10,[(1,2,3),(2,4,0)]),(10,[(1,2,3),(0,1,0)]),(10,[(1,2,3),(2,1,0)]),(6,[(1,1,2),(1,3,4)]),(6,[(1,1,2),(0,3,4)]),(10,[(1,2,3),(1,4,0)]),(6,[(1,1,2),(3,3,4)]),(6,[(1,1,2),(1,3,4),(3,1,6)]),(6,[(1,1,2),(2,3,4),(1,6,1)]),(11,[(2,4,2),(3,5,1)]),(6,[(1,1,2),(2,3,4),(3,6,0)]),(7,[(1,1,2),(2,4,3),(3,6,5)]),(6,[(1,1,2),(2,3,4),(3,6,5)]),(11,[(2,4,2)]),(6,[(1,1,2),(2,3,4),(3,3,4)]),(11,[(3,4,2),(1,5,0)]),(6,[(1,1,2),(3,3,4),(3,6,5)]),(16,[(3,4,0),(3,5,2)]),(10,[(3,2,3),(0,1,4)]),(10,[(3,2,3),(2,1,4)]),(10,[(3,2,3),(2,1,0)]),(6,[(3,1,2),(1,3,4)]),(6,[(3,1,2),(0,3,4)]),(7,[(3,1,2),(0,0,4)]),(6,[(3,1,2),(3,3,4)]),(7,[(3,1,2),(2,4,3),(1,6,5)]),(6,[(3,1,2),(2,3,4),(1,6,5)]),(6,[(3,1,2),(2,3,4),(1,6,1)]),(16,[(2,4,0),(1,5,1)]),(6,[(3,1,2),(2,3,4),(3,6,0)]),(6,[(3,1,2),(2,3,4),(3,3,4)]),(16,[(3,4,0),(1,5,1)]),(10,[(0,2,4),(3,5,0)]),(32,[]),(25,[(1,2,1)]),(22,[(0,2,3)]),(10,[(2,2,4)]),(6,[(3,1,4),(1,5,3)]),(6,[(3,1,3),(3,5,0),(1,6,4)]),(6,[(3,1,3),(3,5,0),(3,6,4)]),(6,[(3,1,3),(3,5,0),(0,3,4)]),(7,[(3,1,4),(3,5,0),(3,3,4)]),(6,[(3,1,3),(3,5,0),(2,3,4)]),(7,[(3,1,4),(3,5,3),(2,4,3)]),(26,[(3,3,4),(1,5,0)]),(26,[(3,3,4),(0,4,0)]),(26,[(3,3,4),(2,4,0)]),(26,[(1,3,0),(1,4,0)]),(26,[(1,3,0),(2,4,0)]),(26,[(1,3,0),(0,4,5)]),(10,[(0,2,0),(3,5,4)]),(7,[(3,1,4),(2,4,3),(3,4,3)]),(6,[(1,1,3),(0,5,4)]),(30,[(3,3,4)]),(30,[(1,3,1)]),(6,[(3,1,4),(1,3,4)]),(17,[(1,3,1)]),(7,[(3,1,3),(3,3,4)]),(6,[(0,3,4),(3,1,5)]),(16,[(2,4,0)]),(22,[(0,2,0)]),(6,[(3,1,4),(3,5,0),(0,3,4)]),(7,[(3,1,3),(3,5,0),(1,4,3)]),(30,[(2,4,1)]),(7,[(3,1,3),(3,5,0),(3,3,4)]),(6,[(3,1,4),(3,5,0),(2,3,4)]),(6,[(3,1,4),(3,5,3),(0,3,4)]),(10,[(0,2,0)]),(26,[(2,4,0)]),(7,[(3,1,3),(2,4,3),(3,4,3)]),(10,[(0,1,4),(0,5,0)]),(6,[(0,0,3),(3,5,4)]),(6,[(0,3,4),(0,0,5)]),(7,[(2,4,3),(3,5,0)]),(7,[(3,4,3),(3,5,0)]),(6,[(3,3,4),(3,5,0)]),(26,[(0,4,0)]),(7,[(0,0,4),(3,5,3),(2,4,3)]),(7,[(0,0,4),(1,4,3)]),(6,[(0,0,3),(0,3,4)]),(10,[(0,1,4),(0,4,0)]),(16,[(0,1,4),(3,3,4)]),(6,[(0,0,3),(3,3,4)]),(7,[(0,0,4),(0,4,3),(1,4,3)]),(6,[(0,0,3),(2,5,4),(3,6,0)]),(7,[(0,0,4),(2,4,3),(1,6,2)]),(26,[(2,4,0),(3,5,2)]),(22,[(0,1,3)]),(33,[]),(6,[(2,0,3),(3,5,4)]),(26,[(1,4,0)]),(10,[(2,4,0),(3,5,1)]),(16,[(0,1,0),(3,5,4),(2,6,3)]),(16,[(0,1,0),(3,5,4),(3,3,4)]),(10,[(0,1,0),(3,5,4)]),(6,[(0,0,4),(3,5,3),(0,3,4)]),(10,[(2,0,1)]),(26,[(2,4,0),(1,5,2)]),(7,[(0,0,3),(2,4,3),(1,6,2)]),(10,[(2,2,0)]),(10,[(1,0,1)]),(10,[(3,4,0)]),(6,[(0,3,4),(1,3,4)]),(10,[(2,4,0)]),(7,[(1,4,3),(2,4,3)]),(7,[(1,4,3),(0,0,5)]),(10,[(1,4,0),(0,1,5)]),(26,[(3,3,4),(2,4,0),(1,6,1)]),(7,[(2,4,3),(3,5,1)]),(23,[(3,1,2)]),(26,[(3,3,4),(2,4,0),(3,6,2)]),(10,[(3,4,0),(3,5,2)]),(10,[(3,4,0),(3,5,1)]),(7,[(3,3,4),(3,4,3)]),(6,[(1,3,4),(3,3,4)]),(20,[(2,4,1),(1,5,2)]),(7,[(0,4,3),(3,5,4)]),(10,[(0,2,4)]),(34,[]),(17,[(2,4,1)]),(35,[]),(7,[(1,4,3),(3,1,5),(3,6,0)]),(10,[(2,4,0),(3,5,2)]),(6,[(2,3,4),(1,5,1),(1,5,0)]),(6,[(2,3,4),(1,5,1),(3,5,0)]),(26,[(2,4,0),(1,5,1),(1,5,2)]),(26,[(2,4,0),(1,5,1),(3,5,2)]),(36,[]),(7,[(2,4,3),(1,5,1),(1,6,2)]),(6,[(2,3,4),(1,5,1),(1,6,2)]),(6,[(2,3,4),(1,5,1),(3,6,2)]),(6,[(2,3,4),(3,5,1),(1,5,2)]),(6,[(2,3,4),(3,5,1),(3,5,2)]),(6,[(2,3,4),(1,5,0),(1,5,2)]),(6,[(2,3,4),(1,5,0),(3,5,2)]),(6,[(2,3,4),(3,5,0),(1,5,2)]),(6,[(2,3,4),(3,5,0),(3,5,2)]),(7,[(2,4,3),(1,5,0)]),(7,[(2,4,3),(3,5,2)]),(7,[(2,4,3),(1,5,2),(3,1,6)]),(6,[(2,3,4),(1,5,2),(3,1,6)]),(7,[(2,4,3),(1,5,2)]),(7,[(2,4,3),(3,5,2),(1,1,6)]),(6,[(2,3,4),(3,5,2),(1,1,6)]),(26,[(3,4,0),(1,5,1)]),(26,[(3,4,0)]),(6,[(3,3,4),(1,5,1),(1,5,0)]),(6,[(3,3,4),(1,5,1),(3,5,0)]),(6,[(3,3,4),(3,5,1),(1,5,2)]),(6,[(3,3,4),(3,5,1),(3,5,2)]),(6,[(3,3,4),(1,5,0),(1,5,2)]),(6,[(3,3,4),(1,5,0),(3,5,2)]),(6,[(3,3,4),(3,5,0),(1,5,2)]),(6,[(3,3,4),(3,5,0),(3,5,2)]),(11,[(0,1,0)]),(10,[(0,2,1)]),(11,[(3,3,4)]),(11,[(1,3,2)]),(11,[(0,4,2)]),(16,[(0,4,0)]),(11,[(1,4,2)]),(16,[(1,4,0)]),(11,[(3,4,2)]),(16,[(3,4,0)]),(11,[(0,1,4)]),(6,[(1,1,2),(3,1,3)]),(11,[(0,1,2)]),(10,[(1,2,3)]),(6,[(1,1,2),(2,3,4)]),(7,[(3,1,2),(3,3,4)]),(6,[(3,1,2),(2,3,4)]),(10,[(0,4,0)]),(7,[(1,1,4),(2,5,3)]),(6,[(1,1,3),(2,5,4)]),(6,[(1,1,3)]),(6,[(3,1,3),(3,5,0)]),(6,[(3,1,3),(1,5,4)]),(6,[(3,1,3),(3,5,4)]),(26,[(3,3,4)]),(26,[(1,3,0)]),(6,[(3,1,3),(0,3,4)]),(7,[(3,1,4),(3,3,4)]),(6,[(3,1,3),(2,3,4)]),(6,[(3,1,4)]),(20,[(1,4,1)]),(6,[(1,1,4),(0,3,5)]),(6,[(1,1,4),(3,3,5)]),(25,[(0,3,1)]),(6,[(3,1,4),(3,5,0)]),(6,[(3,1,4),(3,5,3)]),(6,[(3,1,4),(0,3,4)]),(7,[(1,4,3)]),(6,[(3,1,4),(2,3,4)]),(6,[(0,0,3),(1,5,4)]),(6,[(2,3,4),(3,5,0)]),(7,[(0,0,4)]),(10,[(0,1,4)]),(7,[(0,0,4),(3,3,4)]),(6,[(0,0,3),(2,3,4)]),(10,[(2,1,4)]),(6,[(2,0,3),(1,5,4)]),(10,[(0,1,0)]),(6,[(0,0,4),(1,5,3)]),(6,[(0,0,4),(3,5,3)]),(6,[(0,0,4),(0,3,4)]),(7,[(0,0,3),(1,4,3)]),(7,[(0,0,3),(3,3,4)]),(6,[(0,0,4),(2,3,4)]),(10,[(2,1,0)]),(6,[(2,0,4),(1,5,3)]),(6,[(2,0,4),(3,5,3)]),(6,[(0,3,4)]),(10,[(1,4,0)]),(6,[(1,3,4)]),(6,[(3,3,4)]),(6,[(0,3,4),(3,5,3)]),(6,[(2,3,4),(3,3,4)]),(6,[(0,3,4),(3,5,4)]),(7,[(1,4,3),(3,1,5)]),(6,[(2,3,4),(3,5,1)]),(30,[(1,4,1)]),(6,[(2,3,4),(1,5,1)]),(17,[(0,4,1)]),(6,[(2,3,4),(1,5,0)]),(6,[(2,3,4),(1,5,2)]),(6,[(2,3,4),(3,5,2)]),(6,[(3,3,4),(1,5,1)]),(6,[(3,3,4),(3,5,1)]),(6,[(3,3,4),(1,5,0)]),(26,[(3,4,0),(1,5,2)]),(6,[(3,3,4),(1,5,2)]),(26,[(3,4,0),(3,5,2)]),(6,[(3,3,4),(3,5,2)]),(11,[]),(16,[]),(6,[(1,1,2)]),(6,[(3,1,2)]),(10,[]),(26,[]),(6,[(3,1,3)]),(6,[(1,1,4)]),(6,[(0,0,3)]),(6,[(2,0,3)]),(6,[(0,0,4)]),(6,[(2,0,4)]),(6,[(2,3,4)]),(6,[])]
def r_t:Tb:=(r_C.map (mC true r_Z),[],[[]],[3,6,7,11,14,15,16,17,18,19,20,21,22,23,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,50,51,55,56,58,59,63],[0,1,2,4,5,8,9,10,12,13,24,25,26,27,28,29,30,31,49,52,53,54,57,60,61,62])
def r_PM:=[8,64,128,2048,16384,32768,65536,131072,262144,524288,1048576,2097152,4194304,8388608,4294967296,8589934592,17179869184,34359738368,68719476736,137438953472,274877906944,549755813888,1099511627776,2199023255552,4398046511104,8796093022208,17592186044416,35184372088832,70368744177664,0x800000000000,281474976710656,0x4000000000000,0x8000000000000,0x80000000000000,72057594037927936,0x400000000000000,0x800000000000000,0x8000000000000000]
def r_QM:=[1,2,4,16,32,256,512,1024,4096,8192,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648,562949953421312,4503599627370496,9007199254740992,0x40000000000000,0x200000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000]
def r_C16:=t16 r_t.cuts
def r_K16:=t16 (r_t.kws.map mK)
def r_P:=[[1,3,26,4,6,33,15,0,10,116,16,31,22,9,11,8],[25,117,454,139,75,120,288,2,5,30,141,114,69,121,133,18],[21,85,128,402,72,47,347,286,54,238,338,135,422,113,337,437],[152,171,132,56,340,298,178,393,407,192,410,505,137,299,508,249],[7,302,435,111,186,307,201,424,138,436,240,306,492,513,571,39],[51,425,70,212,224,252,479,131,206,409,567,191,490,494,512,173],[177,496,572,200,308,343,491,502,581,86,134,136,260,378,382,535],[568,187,305,362,383,493,501,583,586,725,291,303,304,367,452,584],[595,600,683,203,231,334,344,588,589,594,597,767,768,585,587,591],[593,599,601,603,604,711,755,756,757,79,495,546,592,598,605,606],[608,20,666,682,684,698,700,714,741,754,765,779,799,802,804,807],[199,210,228,333,497,582,596,602,609,616,617,637,24,639,668,673],[674,685,688,699,710,720,721,736,746,766,769,771,783,798,808,194],[1091,229,401,408,420,451,530,607,610,622,623,625,646,648,649,652],[653,654,665,669,679,686,692,694,702,706,707,709,729,730,734,740],[749,750,752,762,777,778,793,796,800,801,806,809,814,130,150,207],[351,442,489,525,528,533,542,614,14,618,631]]
def r_d_2:=[[yu,y09,y9],y18::qG]
def r_x_2:=t16 r_d_2
def r_d_3:=[[yq,y0E,y7,y9],[y8,yu,y09,y2],[yu,y7,yE,y9],[yu,y1,ye,y9],y18::q1E,[yn,y09,y0s,y0],y0t::y1::qG,[y0t,y5,y0,y1z],y18::y3k::qm,y18::y6U::qm,y8::y18::qm,y18::q3,y0B::q1q,[yn,y09,y0,ya],[yn,y09,y0,y0N],[yn,y09,y3l,y0],[y8,yn,y09,y0],y3m::q2C,yk::y09::qG,[y2L,y5,y0,y1z],y2b::q2C,yo::y1S::qG,[yo,y7,y1A,y9],y0I::q1q,yo::ye::qG,[yM,y7,yb,y9],yx::ye::qG,[yY,yw,yc,y7],[yi,y1g,y1,ye],[yY,yw,y1,ye],[y2M,y7,yb,y9],y0u::y6V::qG,[y0u,y7,y4g,y9],y0u::ye::qG,[y3,y1,y10,y9],[y3,y05,y0U,y9],[y3,y4h,y0U,y2],[y1B,ye,y5,y1z]]
def r_x_3:=t16 r_d_3
def r_d_4_0:=[yo::y4i::q0,yu::y1S::q0,yu::yo::q16,[yq,y8,y0E,y7,y2],y0E::qY,[yq,y0E,y3,y4,y9],yu::y09::q0,[y8,yu,y7,y2,yE],[yq,yu,y7,y2,y9],y6W::q0,yA::yu::q16,[y6,yu,y1,y7,y9],[y8,yu,y1,ye,y2],y1C::yu::q16,[yf,yu,yc,y7,y2],[yf,yu,y1,ye,y2],[yu,y3,y4,yE,y9],y0t::yx::q0,y2c::yx::q8,yn::yx::q1q,yn::yx::ye::qD,y0t::y1::q1E,[yZ,y1,y7,y1h,y2],y0B::y7::q1E,[yn,y7,y0s,y0,yE],[y6,yn,y1,y7,y1h],[yn,y1,ye,y0s,y0],y3n::y0t::q0,yZ::qY,y3o::y0t::qJ,y6X::y0t::q0,y0t::y1::y6Y::qm,yq::y0t::q0,yA::y0t::q0,y8::y0t::qJ,y0t::y1::q3,yZ::qv,y18::yn::q0,y18::y0B::q0,y18::q0,y0B::y7::y3k::qm,y8::y0B::q8,y0B::q0K,yn::y09::q0,[yn,y7,y0,yE,ya],[yn,y09,y5,y0,yE],yn::y09::qD,[y8,yn,y7,y0,yE],[yn,y7,y0,yE,y0N],yq::yn::q1q,[yq,y8,yn,y7,yb],yq::yn::ye::qD,yA::yn::q1q,y1D::yn::q1q,y8::yn::q2C,[yn,y1,ye,y0,ya],[y6,yn,y1,y7,yd],yn::yc::ye::qD,[yf,yn,yc,y7,y0],yf::yn::q2C,yn::y05::ye::qD,[yn,y1,ye,y0n,y0],y6::y3m::q1f,y0B::q0i]
def r_d_4_1:=[y3p::y09::q0,[yk,y09,y0,y2,y0N],y6Z::y09::q0,yk::y09::y3l::qm,y8::yk::y09::qm,yk::y09::q3,[yk,y7,y0,yE,y9],[yq,yk,y7,yb,y9],yW::qY,yk::q0e,y1T::qv,yW::qv,[yW,y1,y7,y1h,y2],[yW,y1,y7,y0,y4j],y2L::y05::q0,yk::q1Q,yz::q0e,y0r::q1V,y0r::q2k,y0r::qe,[yR,y1,ye,y0,ya],[y6,yR,y1,y7,yd],yR::yc::ye::qD,[yf,yR,yc,y7,y0],yf::yR::q2C,yR::y05::ye::qD,[yR,y1,ye,y0n,y0],y6::y2b::q1f,y4k::q1V,yy::q0e,y0O::qY,y8::yo::y1S::qm,yo::y1S::q3,[yo,y7,y0,y9,y0P],[y8,yo,y7,y1A,y2],y0t::yo::q0,y0O::yo::q1q,yo::y7::yb::qG,y6::yo::q1q,y8::y0I::q8,y8::yo::q1r,yo::q1W,yo::ye::q3,y6::yo::q16,yo::y70::q0,y0I::qe,yf::y0I::q8,yM::qe,yf::yM::q8,yf::yo::q1r,y71::qe,y72::qe,yo::qT,[y6,y0a,y1,y7,yd],y6::y2N::q1f,yr::q0e,y2d::qe,yf::y2d::q8,y73::qe,[y6,yY,yr,y1,y7],yM::q1V,[y1i,yM,y7,yb,y2],y1U::yM::q8,yG::yM::q16]
def r_d_4_2:=[[y8,yM,y7,yb,y2],yM::q2k,yG::q11,yB::q0e,y1V::qx,y0V::qv,y4l::q2k,y19::qv,y1E::q0L,y1E::qx,y74::qx,yx::y7::yb::qG,y6::yx::q1q,y8::yx::q1r,yx::q1W,yx::ye::q3,y6::yx::q16,y2e::qe,yf::y2e::q8,y2f::qe,yf::y2f::q8,yf::yx::q1r,y75::qe,y76::qe,yx::qT,yP::q11,y2O::yP::q1s,yw::q0e,y1g::q0L,[yf,yi,yw,yc,y7],y1g::qx,[yf,yi,yw,y1,ye],[yp,yw,y1,ye,y5],y77::qe,y78::qx,y4m::yw::q2C,[y6,yi,y1g,y1,y7],[y6,yY,yw,y1,y7],y3::y1::y09::qG,y2M::q1V,y2P::q11,y1F::q0e,[y0u,y7,y0,y9,y4n],yn::y0u::q1q,y0u::y7::yb::qG,y6::y0u::q1q,y1j::q0e,[y3,yc,y7,yb,y9],[y3,y1,ye,yb,y9],y2b::q2e,y1W::y7::yb::qG,y2N::q2e,y3::y1::y79::qG,[yi,y3,y1,ye,y9],[yp,y3,y1,y7,y9],[y6,y3,y1,y03,y9],yj::ym::q1q,yj::q0e,yl::q0e,y3::ym::ye::qG,y3::yc::ye::qG,y3::y05::ye::qG,y11::y3::ye::qG,[y3,y1,y0U,ye,y9]]
def r_d_4_3:=[y8::q1F,[y8,y3,y05,y0U,y2],y1X::q1W,y4o::qv,y1k::q1W,y4p::qv,yj::ym::q16,[yj,y1,ye,yd,y2],y1Y::qx,[yp,y3,y1,y7,yd],y6::y1k::q16,yM::y7::q0A,y0v::q1F,y1G::q1F,[yj,y1,ye,y3q,y2],y06::q0L,y06::qx,[y1B,yc,ye,y5,y2],y4q::q0L,[yf,y1B,yc,y7,y2],[yY,y3,yc,y7,y2],[yf,y3,yc,y03,y2],y3::y4h::q1r,[yf,y3,y05,y0U,y2],y7a::y3::q1r,[yY,y3,y1,ye,y2],yf::q1F,[y1B,y05,ye,y5,y2],y1H::q1Q,[yg,y3,yc,yb,y9],[yp,yg,y3,y1,y9],yN::yj::y1::qG,yg::yj::ym::qG,[yN,y3,y1,yd,yh],yN::yj::q1s,[yN,y3,ym,yd,y2],[yg,yj,ym,yd,y2],[yp,yg,y3,y1,yd],yN::y06::qJ,yY::yN::q1m,yg::y06::yc::qm,[yY,yg,y3,yc,y2],[yo,y3,y4,y1A,y9],y0I::q0i,[yM,y3,y4,yb,y9],[yY,yw,y3,yc,y4],[y2M,y3,y4,yb,y9],[y0u,y3,y4,y4g,y9],yj::ym::y0e::qG,y0g::yj::ym::qG,y0g::yl::y1::qG,y3::ym::y0b::qG,[yj,ym,y0e,yd,y2],[y0g,yj,ym,yd,y2],[y0w,y3,ym,yd,y2],yj::ym::y2Q::qm,y3r::q22,yj::y0J::y0e::qm,y0g::yj::y0J::qm,yj::yc::y2Q::qm,y3r::yj::yc::qm,yl::y1::y2Q::qm,yn::q0O,y06::yc::y0x::qm]
def r_d_4_4:=[y0W::y06::yc::qm,y06::yc::y4r::qm,y4s::y06::yc::qm,yM::y06::qd,yf::yM::y0x::qm]
def r_d_4:=((r_d_4_0++r_d_4_1)++(r_d_4_2++(r_d_4_3++r_d_4_4)))
def r_x_4:=t16 r_d_4
def r_d_5_0:=[y2g::yo::qp,yu::y7::q12,yu::yo::q0K,y6::yu::yo::q0Z,yu::yo::q0P,yq::y0E::qp,y8::y0E::qq,[yq,y8,y0E,y3,y4,y2],y0E::q17,yu::y1::y4i::q0,y7b::qE,yu::y7::qL,[yq,y8,yu,y7,y2],yq::yu::q0K,y6::yq::yu::q0Z,y4t::qp,yA::yu::q0K,yA::y6::yu::q0Z,yu::qf,[y6,y8,yu,y1,y7,y2],[yu,y1,y7,y2,ya,yh],[y6,yu,y1,y7,y2,ya],yu::qg,yu::qv,yu::qH,y6::yu::yc::q0Z,[y6,yu,y1,ye,y5,y2],[yf,y6,yu,y1,y7,y2],[y8,yu,y3,y4,y2,yE],[yq,yu,y3,y4,y2,y9],yA::yu::q0P,[y6,yu,y3,y1,y4,y9],y1C::yu::q0P,yf::yu::q1y,[y6,yu,y1,y0b,y5,y2],yZ::yx::qp,y8::yn::yx::q8,y6::yn::yx::y7::qD,y2c::yx::q0q,yn::yx::q0i,yZ::y1::y7::q1E,[yZ,y3,y1,y4,y1h,y2],yq::yn::y7::q1E,yn::y1::y7::y1h::qm,[y6,yn,y1,y7,y0s,y0],y0B::y3::y4::q1E,[yn,y3,y4,y0s,y0,yE],[y6,yn,y3,y1,y4,y1h],y0t::yn::qE,y3n::yZ::qp,yZ::q0B,yZ::q17,y3o::yZ::qq,y0t::yZ::qE,y0t::qE,yq::yZ::qp,yA::yZ::qp,y8::yZ::qq,yZ::qn,yZ::q0w,yn::y0B::qp,y0B::qp,yn::y7::qL,[yn,y7,y5,y0,yE]]
def r_d_5_1:=[yq::y8::yn::q8,yq::yn::q0K,[yq,yn,y7,y5,yb,y0],y6::yq::yn::y7::qD,yA::y8::yn::q8,yn::y2c::qq,yn::qf,yn::qY,y8::yn::q2e,y6::y8::yn::q1f,y6::yn::q1L,yn::qg,yn::qH,y6::yn::yc::y7::qD,y6::yn::q0O,yn::q0O,yf::y6::yn::q1f,y0B::y3::y4::y3k::qm,y8::y0B::q0q,y0B::q1t,[yn,y3,y4,y0,yE,ya],[y8,yn,y3,y4,y0,yE],[yn,y3,y4,y0,yE,y0N],yq::yn::q0i,[yq,y8,yn,y3,y4,yb],yA::yn::q0i,y1D::yn::q0i,y6::yn::q1z,[yf,yn,y3,yc,y4,y0],y6::yn::y1::y0b::qD,y6::y3m::qw,y3p::y7::qL,yk::y09::qL,yk::y09::q0,[y8,yk,y7,y0,y2,yE],yk::y7::q1X,yk::y7::q1A,yq::yk::q1V,[yq,y8,yk,y7,yb,y2],yq::yk::q2k,yq::yW::qp,yq::yk::qe,yk::y4u::q0,yA::yk::q1V,yA::yk::q2k,yA::yW::qp,yA::yk::qe,y4v::qf,y1D::yk::q1V,yk::qV,y6::yk::qY,y8::yW::qq,y8::yk::qx,y1T::qn,yk::qQ,yW::qn,yk::q0j,y6::yk::qv,y4w::qg,y1C::yk::q2k,yW::q1h,yW::qH,yf::yW::qq,y2L::yW::qE]
def r_d_5_2:=[y4x::yW::qq,yk::q1M,yf::yk::q0L,yf::yk::qx,y2L::qH,yk::q18,yk::y1::qT,yk::yP::qk,[yk,y3,y4,y0,yE,y9],[yq,yk,y3,y4,yb,y9],yW::q17,y1T::q0w,yW::q0w,yW::q0B,[yW,y3,y1,y4,y1h,y2],[yW,y3,y1,y4,y0,y4j],yz::qV,y6::yz::qY,y8::yz::qx,yz::qQ,yz::q0j,y6::yz::qv,yz::q1M,yf::yz::q0L,yf::yz::qx,yz::q18,yz::y1::qT,y0r::y7::y2R::qm,y8::y0r::q8,y0r::q0K,y6::y0r::qp,yR::qf,y6::yR::q1L,yR::qg,yR::qH,y6::yR::yc::y7::qD,y6::yR::q0O,yR::q0O,yf::y6::yR::q1f,y4y::qf,yy::qV,y6::yy::qY,y8::yy::qx,yy::qQ,yy::q0j,y6::yy::qv,yP::qH,yy::q1M,yf::yy::q0L,yf::yy::qx,y2O::qH,yy::q18,yy::y1::qT,y8::y0O::qq,yo::qf,yo::qg,yo::qH,yo::y1S::q12,yo::y1S::q0,[y8,yo,y7,y0,y2,y0P],[yo,y7,y0,y2,y0P,ya],yo::y7::y5::y1A::qm,yZ::yo::qp,y8::y0O::yo::q8]
def r_d_5_3:=[yo::q1V,y8::yo::y7::yb::qm,y6::y8::yo::q8,yo::y7::qy,y6::yo::q0K,yo::q2k,[yo,y7,y5,y0,y4z,y2],y6::y0I::qp,yo::y0I::qp,y0I::qp,y6::yM::qp,y6::yo::qe,yo::qe,yf::y6::yo::q8,yo::y03::q0,y0a::qf,y6::y0a::q1L,y0a::qg,y0a::qH,y6::y0a::q0O,yf::y6::y0a::q1f,y4A::qf,yr::qV,y6::yr::qY,y8::yr::qx,yr::qQ,yr::q0j,y6::yr::qv,yG::qH,yf::yG::qq,yr::ym::qe,yf::yr::ym::q8,y6::y2d::qp,yr::q1M,yf::yr::q0L,yf::yr::qx,[y6,yi,yr,y1,ye,y5],yr::q18,y11::yr::qe,yr::y1::qT,[yf,y6,yi,yr,y1,y7],[y6,yp,yr,y1,y7,y5],y1i::yM::q8,yG::yM::q0K,yG::yM::y7::q15,y8::yM::q8,yM::q0K,yM::y7::qb,yG::qf,y1i::yG::q0G,y8::yG::q0G,y1U::yG::qq,yG::qg,yG::qv,[yG,y1,y03,y5,y2],yB::qV,y6::yB::qY,y8::yB::qx,y7c::qq,y1V::q1i,y6::y1V::qq,y0V::qn,yB::qQ,yB::q0j]
def r_d_5_4:=[y6::yB::qv,y1U::qg,y19::q1h,y19::qH,yf::y19::qq,yB::q1M,yf::yB::q0L,yf::yB::qx,y7d::qH,yB::q18,yB::y1::qT,y6::y1E::qq,yx::qf,yx::qg,yx::qH,yx::y7e::q0,yx::q1V,y8::yx::y7::yb::qm,y6::y8::yx::q8,yx::y7::qy,y6::yx::q0K,yx::q2k,y6::y2e::qp,y6::y2f::qp,y6::yx::qe,yx::qe,yf::y6::yx::q8,y4B::qp,yx::y03::q0,yP::qf,y2h::yP::q0G,y8::yP::q0G,y2O::yP::y1::q3,yP::qg,yP::qv,y2O::yP::y1::q15,[yP,y1,y03,y5,y2],y1E::qf,y1E::qq,yw::qV,y6::yw::qY,y8::yw::qx,yw::qQ,yw::q0j,y6::yw::qv,y0V::qH,yf::y0V::qq,yw::ym::qe,yf::yw::ym::q8,yw::q1M,yf::yw::q0L,[y6,yi,yw,yc,y7,y5],yf::yw::qx,[y6,yi,yw,y1,ye,y5],yw::q18,y11::yw::qe,yw::y1::qT,y6::y1g::qq,[yf,y6,yi,yw,y1,y7],[y6,yp,yw,y1,y7,y5],y3::yt::q11,[y3,y1,y09,y0,y2,y0N],y3::y1::y09::y3l::qm,y8::y3::y1::y09::qm]
def r_d_5_5:=[y3::y1::y09::q3,[y3,y1,y7,y0,yE,y9],[y3,y1,y7,y0,y0K,y9],yq::y3::q11,[y3,y1,y7,yd,y0F,y2],yX::y3::qv,y2P::qf,y1F::qV,y6::y1F::qY,y0u::qf,y0u::q1V,y1j::qV,y6::y1j::qY,yY::y3::qq,y6::y3::q11,y12::qV,y1Z::qV,yY::y3::q2e,yY::y3::qY,y3::yc::q1V,y3::y1::ye::qz,[y6,yi,y3,y1,y7,y9],y6::yj::qY,y6::yl::qY,y6::y3::ym::q1q,y6::y3::yc::q1q,y6::y3::q0e,y3::q0e,y3::qV,y3::yH::q1V,y3::y1::y03::qz,y8::y1W::y7::yb::qm,[y8,y3,yc,y7,yb,y2],[y8,y3,y1,ye,yb,y2],yp::y8::q0X,y8::yj::ym::q8,y8::yj::qx,y8::yl::qx,y8::y3::ym::q1r,y8::y3::yc::q1r,y8::y3::y05::q1r,y8::y11::y3::q1r,[y8,y3,y1,y0U,ye,y2],[yi,y8,y3,y1,ye,y2],[y6,y8,y3,y1,y03,y2],y3::q0j,yp::y3::q1L,y1l::qQ,y1X::y7::qy,y20::qQ,[y6,y3,y1,y7,yd,yh],y21::qQ,y1I::qQ,yY::y3::qv,[yY,y3,y1,y7,y2,yh],y6::y3::qv,yj::ym::q0K,yj::q0j,y6::yj::qv,yl::q0j,y6::y1Y::qq,y6::yl::qv,y3::ym::ye::q3,y6::y3::ym::q16]
def r_d_5_6:=[y3::yc::ye::q3,y6::y3::yc::q16,y3::yc::q2k,[y6,y3,y1,ye,yd,y2],y3::y05::ye::q3,y11::y3::ye::q3,y3::y1::ye::qP,[y6,yi,y3,y1,y7,yd],y3::qQ,y6::y21::qv,y6::y1I::qv,y3::yH::q2k,y3::y1::y03::qP,y1k::qg,y1k::q2k,y4C::qg,y4C::qv,yG::y1::y7::q0A,y3::yc::y7::q0A,y3::y1::ye::q0A,[yp,y3,y1,y7,y0,y00],y12::qH,[yf,y3,yc,y7,yb,y2],[yf,y3,y1,ye,yb,y2],y3::y1::y10::q0,yp::y3::y1::y10::qD,y1G::yp::y3::q1f,yp::y0v::q0X,[y3,y1,y10,y5,y2,yh],yp::y3::y2i::q0Z,[yp,y3,y1,y10,y5,y2],y1G::yp::q0X,y0v::y3::qx,yj::ym::qe,yf::yj::ym::q8,yj::q1M,yf::yj::q0L,yf::yj::qx,y2j::qH,yj::q18,y11::yj::qe,yj::y1::qT,yl::q1M,yf::yl::q0L,yf::yl::qx,yl::q18,yl::y1::qT,y6::y06::qq,y3::q1M,yf::y3::q0L,yf::y3::y1::y4D::qm,yf::y3::ym::q1r,y3::q18,y3::ym::qT,yf::y3::yc::q1r,y1H::q1M,y2k::q1M,y3::yc::ye::y22::qm,y3::yc::qT,yf::y1H::q0L,yf::y2k::q0L,[yf,yi,y3,yc,y7,y2],y6::y1B::yc::q0Z,yp::y3::yc::q0Z]
def r_d_5_7:=[[y6,y3,yc,y03,y5,y2],yf::y3::y05::q1r,yf::y11::y3::q1r,[yf,y3,y1,y0U,ye,y2],[yf,yi,y3,y1,ye,y2],y3::y7f::qe,[y6,y3,y05,y0U,y5,y2],y7g::y3::qe,[y6,y3,y1,ye,y3q,y2],yp::y3::q0O,[yp,y3,y1,ye,y5,y2],[y6,y3,y1,y10,y5,y2],y3::y1::q1Q,y1H::q18,y3::y05::ye::y7h::qm,y3::y05::q1Q,y7i::y3::y05::ye::qD,y3::y05::qT,y3::y05::y0U::q0,y11::y3::qT,y3::y1::ye::y3q::qm,y4m::y3::qx,y3::yH::qe,y6::yY::y3::q1f,yf::yp::y3::q1f,y6::yY::q0X,yf::yp::q0X,[yf,y6,y3,y1,y03,y2],[yg,y3,yt,y1,yb,y9],[yg,y3,y1,y0,yE,y9],[yg,y3,y1,y0,y0K,y9],[yq,yg,y3,y1,yb,y9],[yg,y3,y1,yd,y0F,y2],yX::yg::y3::q1s,[y6,yg,y3,y1,yb,y9],[yY,yg,y3,y1,yb,y0],yN::y3::y1::qz,yg::y3::yc::qz,[y6,yi,yg,y3,y1,y9],y6::yN::y3::y1::qG,y6::yg::yj::y1::qG,y6::yg::yl::y1::qG,y6::yg::y3::ym::qG,y6::yg::y3::yc::qG,y13::y3::y1::qz,yg::y3::yH::qz,[y8,yg,y3,yc,yb,y2],yp::y8::q0Y,y8::yN::yj::qJ,y8::yN::q0Q,y8::yg::q22,[yp,yg,y3,y1,y0,ya],[yN,y3,y1,y0,ya,yh],[y6,yg,y3,y1,yd,yh],[yY,yg,y3,y1,y2,yh],yN::yj::y1::q3,yN::y3::ym::q3,y6::yN::y3::q1s,yN::y3::y1::qP,yg::yj::ym::q3,y6::yg::yj::q1s,y6::yg::yl::q1s,[y6,yg,y3,ym,yd,y2],[y6,yg,y3,yc,yd,y2]]
def r_d_5_8:=[yg::y3::yc::qP,[y6,yi,yg,y3,y1,yd],y13::y3::y1::qP,yg::y3::yH::qP,[yp,yg,y3,y1,y0,y00],yg::y3::yc::q0A,[yf,yg,y3,yc,yb,y2],yp::y7j::qN,y1G::yp::yg::q1m,yp::y0v::q0Y,[yp,yg,y3,y2i,y5,y2],y1G::yp::q0Y,[yf,yN,y3,y1,y0,yh],yN::q23,yN::yj::yc::q0,yf::yN::yj::qJ,y3s::yN::yj::qJ,yf::yN::yl::qJ,yf::yN::q0Q,y3s::yN::q0Q,yf::yN::y3::yc::qm,yf::yi::yN::q1m,yp::yN::qN,yf::yg::q22,yf::yg::yj::yc::qm,yf::yg::yl::yc::qm,y6::yg::y06::qJ,yf::y4E::y3::qJ,yf::q0T,[yf,yi,yg,y3,yc,y2],[yp,yg,y3,yc,y5,y2],y6::yY::yg::q1m,yf::yp::yg::q1m,y6::yY::q0Y,yf::yp::q0Y,y0r::q0s,y0r::q0C,y6::yR::q1z,[yf,yR,y3,yc,y4,y0],y6::y2b::qw,y4k::q0s,y0O::q17,[yo,y3,y4,y0,y9,y0P],[y8,yo,y3,y4,y1A,y2],y0O::yo::q0i,yo::q1n,y6::yo::q0i,y8::y0I::q0q,yo::q19,y6::yo::q0P,yf::y0I::q0q,yf::yM::q0q,yf::yo::yl::qd,[y6,y3,y0a,y1,y4,yd],y6::y3::y2N::q0N,yf::y2d::q0q,y6::yY::yr::qo,yM::q0s,[y1i,yM,y3,y4,yb,y2],y1U::yM::q0q,yG::yM::q0P,[y8,yM,y3,y4,yb,y2],yM::q0C,yG::q0r]
def r_d_5_9:=[y0V::q0w,y4l::q0C,y3::y19::qk,y1E::qB,y3t::q0w,yx::q1n,y6::yx::q0i,yx::q19,y6::yx::q0P,yf::y2e::q0q,yf::y2f::q0q,yP::q0r,y1g::qB,[yf,yi,yw,y3,yc,y4],y6::yi::y1g::qo,y6::yY::yw::qo,y3u::qr,yX::q0w,y6::y0f::q1z,[yf,y0f,y3,yc,y4,y0],y6::y3u::qw,[yY,y3,yt,y1,y4,y2],[yY,y3,yt,y1,y4,yb],[yY,y3,yt,y1,y4,y9],q2D,y06::yt::q2,[yX,y3,yc,y4,yd,y2],yX::q0r,y4F::q0w,[y3,y1,y1m,y4,yd,y2],yj::y2S::q2,y06::yD::q2,y3::yc::y2S::qd,y3::y2S::q0k,y2M::q0s,y2P::q0r,[y0u,y3,y4,y0,y9,y4n],yn::y0u::q0i,y0u::q1n,y6::y0u::q0i,[y3,yc,y1,y4,yb,y9],[y3,yc,y4,yb,y9],y2b::q1e,y1W::q1n,[y3,y2N,y1,y4,yb,y0],y3u::q1e,y7k::qB,[yp,y3,y1,y4,y9],yl::yj::qA,y3::yj::ym::y4::qG,yj::ym::y4::qG,y6::yj::y1::y0e::qG,y6::y0g::yj::y1::qG,yl::y3::y1::yC::qG,yl::y1::yC::qG,y6::yl::y1::y0x::qG,y6::y0W::yl::y1::qG,y3::ym::yC::qG,y6::y0w::y3::y1::qG,y6::y3::y1::y0b::qG,y8::yj::ym::y0e::qm,y8::y0g::q22,y8::y0g::yl::qJ,y8::yl::q2E]
def r_d_5_10:=[y8::y0w::q0Q,y8::y3::ym::y0b::qm,y1X::q19,[yY,y3,y0C,y1,y4,y2],y4o::q0w,y1k::q19,y3::y4p::qk,y7l::q0w,[yY,y3,y23,y1,y4,y2],yl::yj::qk,[y3,yj,ym,y4,yd,y2],yj::ym::y0e::q3,y0g::yj::ym::q3,[yj,ym,y4,yd,y2],[y6,yj,y1,y0e,yd,y2],y0g::yl::y1::q3,y6::y0g::yj::q1s,yl::y1::y0b::q3,y1Y::yl::q0D,y6::y1Y::q1a,[y6,yl,y1,y0x,yd,y2],y6::y0W::yl::q1s,y0w::y3::ym::q3,[y3,ym,yI,yd,y2],y3::ym::y0b::q3,y3::y7m::q2l,y6::y0w::y3::q1s,[y6,y3,y1,y0b,yd,y2],yp::q1z,y6::y1k::q0P,yM::y3::y4::q0A,[y3,yc,y0J,y4,yb,y2],yf::yj::ym::y0e::qm,yf::y0g::q22,yP::ym::y0e::q0,yj::yc::y0J::qd,yj::y0J::qd,yf::yj::yc::y0e::qm,yf::y0g::yj::yc::qm,y0g::yl::yc::q0,y6::yj::y1::y2Q::qm,yf::yl::y1::y0e::qm,y6::y3r::yj::qJ,yf::y0g::yl::qJ,[y6,y24,y1,y0e,y5,y2],y6::yn::y1::y0e::qD,yl::qH,yB::qH,yl::yc::y0b::q0,y06::qB,yf::y0w::yl::qJ,yf::yl::q2E,y06::q1Y,y06::yc::q2,yl::y06::q2l,y06::q2l,yf::yl::yc::y0x::qm,yf::y0W::yl::yc::qm,yl::y06::q0k,yl::y06::q0D,yM::yl::yC::q0,y6::y06::q1a,y6::y0W::y06::qJ,y6::y06::y1::y4r::qm]
def r_d_5_11:=[y6::y4s::y06::qJ,yG::y06::q2,yf::yG::q1a,yf::yM::yl::qd,y6::yM::y0x::q0,yf::y0w::q0Q,y3::ym::y2T::qm,yf::y3::ym::y0b::qm,y3::yc::y1::y2T::qm,[yY,y3,yc,y1,y4,y2],y3::yc::y0J::yI::qm,y3::y0J::yI::qm,yf::y0w::y3::yc::qm,y3::yc::y0J::yC::qm,y3::y0J::yC::qm,y3::yc::y2T::qm,yf::y3::yc::y0b::qm,[yi,y3,yc,y0J,y4,y2],y4q::qB,yf::y1B::q1y,yY::q1y]
def r_d_5:=(((r_d_5_0++(r_d_5_1++r_d_5_2))++(r_d_5_3++(r_d_5_4++r_d_5_5)))++((r_d_5_6++(r_d_5_7++r_d_5_8))++(r_d_5_9++(r_d_5_10++r_d_5_11))))
def r_x_5:=t16 r_d_5
def r_d_6_0:=[[y3,y1,y4,yd,y2l,y2],[y3,y1,y4,y0,y7n,y2],y2g::yo::qF,yu::y3::y4::q12,yu::yo::qp,yu::yo::q1t,y6::yu::yo::y3::q0U,y0E::yu::q9,y0E::q9,yq::y0E::qF,y8::y0E::qr,y2g::yu::q9,y4G::q9,yq::yu::qp,yA::yu::qp,y8::yu::qq,yu::qn,yu::q01,yu::q2f,y6::yu::q9,y6::yu::y1::q0Z,yu::y3::q2m,[yq,y8,yu,y3,y4,y2],yq::yu::q1t,y6::yq::yu::y3::q0U,y4t::qF,yA::yu::q1t,yA::y6::yu::y3::q0U,yu::q0a,y6::y8::yu::q0n,[yu,y3,y1,y4,y2,ya,yh],y6::yu::q2g,yu::q0c,yu::q0w,y6::yu::yj::qu,y6::yu::q2F,y6::yu::q2h,y6::yu::q2i,yf::y6::yu::q0n,[y3,y1,y4,y0,y9,y1J],yZ::yx::qF,yn::yx::qp,y8::yn::yx::q0q,y6::yn::yx::q1S,yZ::y3::y1::y4::q1E,yn::y1::y7::q1E,yq::yn::y3::y4::q1E,yn::y3::y1::y4::y1h::qm,[y6,yn,y3,y1,y4,y0s,y0],[yn,y1,y7,y5,y0,y4H,y2],yn::yZ::q9,yZ::q1N,y3n::yZ::qF,yZ::y3::y1::y7o::q0,y7p::yZ::q2n,y3o::yZ::qr,yZ::q9,yq::yZ::qF,yA::yZ::qF,y8::yZ::qr,yZ::qM,yq::yn::qp,yA::yn::qp,y8::yn::qq]
def r_d_6_1:=[yn::qn,yn::q0I,yn::q0l,y6::yn::q9,y6::yn::q1u,yn::y0B::qF,y0B::qF,yn::y3::q2m,[yn,y3,y4,y5,y0,yE],yq::y8::yn::q0q,yq::yn::q1t,[yq,yn,y3,y4,y5,yb,y0],y6::yq::yn::q1S,yA::y8::yn::q0q,yn::y2c::qr,y2c::qr,yn::q0a,yn::q17,y8::yn::q1e,y6::y8::yn::qw,y6::yn::q0R,yn::q0c,y6::yn::yj::q4,y6::yn::q24,y6::yn::q2o,y6::yn::q1o,yf::y6::yn::qw,yk::y7::qL,yq::y8::yk::q8,yq::yk::q0K,yq::yk::y7::qb,y6::yq::yk::qp,yk::y7::q0S,yA::y8::yk::q8,yA::yk::q0K,yA::y6::yk::qp,yk::qf,y8::yk::q00,y6::y8::yk::qq,yk::q0t,y6::yk::qn,yk::qg,y1T::q9,y6::yW::q9,yW::q9,y6::yk::q1h,y6::yk::qH,yk::qH,yf::y6::yk::qq,y4I::q9,yk::q0b,yr::yk::q6,yr::yk::qa,yr::yW::q1,y2h::yk::yP::q2,y8::yk::yP::q2,yk::yP::q7,yw::yk::q6,yw::yk::qa,yw::yW::q1,y3p::y3::q2m,[y8,yk,y3,y4,y0,y2,yE],yk::y3::y4::q1X,yk::y3::y4::q1A]
def r_d_6_2:=[yq::yk::q0s,[yq,y8,yk,y3,y4,yb,y2],yq::yk::q0C,yq::yW::qF,yA::yk::q0s,yA::yk::q0C,yA::yW::qF,y4v::q0a,y1j::yk::q6,y1D::yk::q0s,yk::q2p,y6::yk::q17,y8::yW::qr,y1T::qM,yk::q2q,yW::qM,y6::yk::q0w,y4w::q0c,y1I::yk::qa,y1C::yk::q0C,yW::qW,yW::y3::q0f,yW::y3::qS,yf::yW::qr,yW::y3::y1::y7q::q0,y7r::yW::q2n,y4x::yW::qr,yf::yk::qB,y6::y7s::q2n,y6::y3::y1::y7t::q0,y6::yk::q0B,yz::qf,y8::yz::q00,y6::y8::yz::qq,yz::q0t,y6::yz::qn,yz::qg,y6::yz::q1h,y6::yz::qH,yz::qH,yf::y6::yz::qq,yz::q0b,yz::q2p,y6::yz::q17,yz::q2q,y6::yz::q0w,yf::yz::qB,yR::y0r::qp,y0r::qp,yR::y1::y7::y2R::qm,y8::yR::qq,yR::qn,yR::q0I,y6::yR::q9,y6::yR::q1u,yy::qf,y8::yy::q00,y6::y8::yy::qq,yy::q0t,y6::yy::qn,yy::qg,y4J::q9,y6::yP::q9,y6::yy::q1h]
def r_d_6_3:=[y6::yy::qH,yy::qH,yf::y6::yy::qq,yy::q0b,y0O::q9,y8::yo::qq,yo::qn,yo::q01,y6::yo::q9,yo::y7::q12,y0O::yo::qp,y8::yo::q8,yo::q0K,yo::y7::qb,yo::y7::qi,y6::yo::qp,yi::yo::qp,y0a::y1::y7::y4K::qm,y8::y0a::qq,y0a::qn,y0a::q0I,y6::y0a::q9,y6::y0a::q1u,yr::qf,y8::yr::q00,y6::y8::yr::qq,yr::q0t,y6::yr::qn,yr::qg,y6::yG::q9,y6::yr::ym::qp,y6::yr::q1h,y6::yr::qH,yr::qH,yf::y6::yr::qq,[y6,yi,yr,y1,y7,y5],yr::q0b,yG::yM::qp,yM::qp,y1i::yG::qq,y8::yG::qq,yG::qn,yG::q01,yG::y1::y7::q15,yi::yG::y1::q0Z,yB::qf,y8::yB::q00,y6::y8::yB::qq,y1V::qq,yB::q0t,y6::yB::qn,yB::qg,y0V::q9,y6::y19::q9,y6::yB::q1h,y6::yB::qH,yB::qH,yf::y6::yB::qq,yB::q0b,y24::q9,y8::yx::qq,yx::qn,y6::yx::q9,[yx,y7,y5,y0,y4L,y2]]
def r_d_6_4:=[y24::yx::qp,y8::yx::q8,yx::q0K,yx::y7::qb,yx::y7::qi,y6::yx::qp,yi::yx::qp,y2h::yP::qq,y8::yP::qq,yP::qn,yP::q01,yP::y1::y7::q15,yi::yP::y1::q0Z,yw::qf,y8::yw::q00,y6::y8::yw::qq,yw::q0t,y6::yw::qn,yw::qg,y6::y0V::q9,y6::yw::ym::qp,y6::yw::q1h,y6::yw::qH,yw::qH,yf::y6::yw::qq,[y6,yi,yw,y1,y7,y5],yw::q0b,[y3,y1,y7,y0,y2,y0X,ya],y3::yt::qf,y8::y3::yt::q0G,y3::yt::qg,y3::yt::qH,y3::y1::y09::qL,y3::y1::y09::q0,[y8,y3,y1,y7,y0,y2,yE],y3::y1::y7::q1X,y3::y1::y7::q1A,[y8,y3,y1,y7,y0,y0K,y2],yq::y3::qf,yq::y8::y3::q0G,[y3,y1,y7,y0,y2U,y2],yq::y3::qg,yq::y3::qH,[y3,y1,y7,y0,y0F,y2,ya],yX::y3::qn,y3::y1::y2V::q8,y3::yD::qf,y3::yD::qg,y3::yD::qH,y3::y1::y4u::q0,yA::y3::qf,yA::y3::qg,yA::y3::qH,y1F::qf,y1j::qf,y3::y2m::qf,y1D::y3::qf,y3::y1::y7::yb::qz,y3::qV,y6::y3::qf,y6::y3::qY,yi::y3::qf,y8::y12::q00,y8::y1Z::q00]
def r_d_6_5:=[y6::y8::y3::q0G,[y8,y3,y1,y7,yb,y2,yh],y6::y8::yj::qq,y6::y8::yl::qq,y6::y8::y3::ym::q8,y6::y8::y3::q0L,y8::y3::q0L,y6::y8::y3::qx,y8::y3::qx,y8::y3::q00,y6::yi::y8::q0X,y4M::y3::qq,y8::y3::yH::q8,y8::y3::y1::y03::qm,y6::y3::qn,y25::y3::qq,[y3,y1,y7,yb,y0,ya,yh],y1l::q0t,y20::q0t,[y6,y3,y1,y7,y0,ya,yh],[y3,y1,y7,yd,y0,y2,yh],y3::qQ,y6::yj::qn,y6::yl::qn,y6::y3::ym::q0K,y6::y3::yc::q0K,y3::yc::q0K,y6::y3::q0j,y3::q0j,y3::q0t,y6::yi::y3::q1L,y6::y3::qg,y6::y3::qv,y3::yH::q0K,y3::y1::y03::q3,yi::y3::qg,y21::qg,y1I::qg,y3::y23::qg,y1C::y3::qg,y12::y1::y7::q0A,y1W::y7::qb,y6::y3::y1::y7::q0A,[y3,y1,y7,yb,y0,y00,yh],y3::yc::y7::qb,y3::y1::ye::qb,[y6,y3,y1,y7,y5,yb,yh],y6::y3::yc::y7::q15,y6::y3::y1::ye::q15,yf::y6::y3::q0G,yp::q1Z,yp::y3::q0I,yp::y3::q1u,[y0v,y3,y1,y7,yb,y2,yh],yp::y3::q2f,yp::y3::y1::q0Z,y0v::y1l::qq,y1X::y7::qi,y6::y0v::y3::qq,y3::y1::ye::qi,[y6,y3,y1,ye,y5,y0,yh],[yf,y6,y3,y1,y7,y0,yh],[y3,y1,y03,y5,y2,yh],y6::yj::ym::qp]
def r_d_6_6:=[yj::ym::qp,y6::yj::q1h,y6::yj::qH,yj::qH,yf::y6::yj::qq,y6::y2j::q9,y6::yl::q1h,y6::yl::qH,yl::qH,yf::y6::yl::qq,yf::yl::qq,y6::y3::q1h,y6::y3::y1::y4D::q0,y15::y3::qH,yf::y15::y3::qq,y6::y3::ym::qe,y3::ym::qe,yf::y6::y3::ym::q8,yf::y3::ym::q8,y3::yc::qH,yf::y3::yc::qq,y6::y3::q1M,y3::q1M,yf::y6::y3::q0L,yf::y3::q0L,y6::y1H::q1h,y6::y2k::q1h,y6::y3::yc::y7::y22::qm,y6::yi::y3::yc::q0Z,yf::y6::y3::qx,yf::y3::qx,y6::y3::q18,y6::y11::y3::qe,y6::y3::y1::qT,[y6,y3,y1,y0U,ye,y5,y2],y6::yi::y3::q0O,[y6,yi,y3,y1,ye,y5,y2],y3::y05::qH,y3::q18,y7u::y3::qH,y11::y3::qe,y3::y1::qT,y3::y1::y0U::qe,y7v::y3::qH,yi::y3::qH,yf::y3::q00,yf::y3::q1i,yf::y6::yi::y3::q1f,yf::y6::yi::q0X,y6::y3::yH::qp,y6::y3::q0b,y6::yp::y3::q1u,y6::yp::y3::y1::q0Z,[y6,y3,y1,y03,y5,y2],y04::y0c::qp,y04::q0b,yU::q0b,yU::y1::y7::q0h,y3::y0c::y03::q0,y3::y0c::y7::q0h,y3::yH::y03::q0,y3::yH::y7::q0h,y3::y1::y03::q0h,y3::y7w::y03::q0]
def r_d_6_7:=[y7x::y3::y03::q0,[yg,y3,y1,y0,y2,y0X,ya],yg::y3::yt::y1::qz,[y8,yg,y3,yt,y1,yb,y2],yg::y3::yt::y1::qP,[y8,yg,y3,y1,y0,y2,yE],yg::y3::y1::q1X,yg::y3::y1::q1A,[y8,yg,y3,y1,y0,y0K,y2],yq::q0y,yq::y8::q2r,[yg,y3,y1,y0,y2U,y2],yq::q0z,[yg,y3,y1,y0,y0F,y2,ya],yX::yg::q0u,yg::y3::y1::y2V::qm,yg::y3::yD::y1::qz,yg::y3::yD::y1::qP,yA::q0y,yA::q0z,yg::y3::y2m::y1::qz,y1D::q0y,yg::y3::y1::yb::qz,yg::y3::y1::yb::qG,y6::q0y,y6::yg::y3::y1::qG,yi::q0y,y6::y8::q2r,[y8,yg,y3,y1,yb,y2,yh],y6::y8::q25,y8::q25,y6::y8::yg::yj::qJ,y6::y8::yg::yl::qJ,y6::y8::yg::q0Q,y6::y8::q0T,y8::q0T,y6::yi::y8::q0Y,y4M::q0E,y8::y13::y3::qJ,y8::yg::y3::yH::qm,y25::q0E,[yg,y3,y1,yb,y0,ya,yh],[y6,yg,y3,y1,y0,ya,yh],[yg,y3,y1,yd,y0,y2,yh],[yg,y3,y1,yd,y2,yh],y6::yN::q0u,yN::q0u,y6::yg::yj::y1::q3,y6::yg::yl::y1::q3,y6::yg::y3::ym::q3,y6::yg::y3::yc::q3,yg::y3::yc::q3,[y6,yi,yg,y3,y1,y0,ya],y6::q0z,y6::yg::y3::q1s,y13::q0u,yg::y3::yH::q3,yi::q0z,yg::y3::y23::y1::qP,y1C::q0z,[yg,y3,y1,yb,y0,y00,yh],yg::y3::yc::qb,[y6,yg,y3,y1,y5,yb,yh],y6::yg::y3::yc::q15]
def r_d_6_8:=[yf::y6::q2r,yp::q0g,[yp,yg,y3,y1,y5,yb,y0],yp::yg::qN,[y0v,yg,y3,y1,yb,y2,yh],[yp,yg,y3,y1,y5,y2,yh],yp::q2j,yN::y3::y1::qi,[y6,yN,y3,y1,y5,y0,yh],[yf,y6,yg,y3,y1,y0,yh],y6::yN::yj::qE,yN::yj::qE,y6::yN::yl::qE,y6::yN::q26,yN::q26,y6::yN::q27,yf::y6::q25,yf::q25,y6::y3s::q25,y6::yi::yN::qN,y6::yg::q23,yg::q23,y6::yg::yj::yc::q0,yf::y6::yg::yj::qJ,y6::yg::yl::yc::q0,yf::y6::yg::yl::qJ,yf::yg::yl::qJ,y6::y4E::q2n,y6::yg::q27,yf::y15::q0E,yf::y6::yg::q0Q,yf::yg::q0Q,yf::yg::y3::yc::qJ,yf::y6::q0T,yf::q0T,y6::yg::y3::yc::y22::qm,[y6,yi,yg,y3,yc,y5,y2],yf::y6::yi::yg::q1m,yf::y6::yi::q0Y,y6::y13::q2n,y6::q2s,y6::yp::yg::qN,y6::yp::q2j,y13::y04::qE,y13::y3::y0c::q0,y13::y3::y1::q0h,yg::y04::y0c::q0,yg::yU::y1::q0h,yg::y3::y0c::q0h,yg::y3::yH::q0h,y0r::y3::y4::y2R::qm,y8::y0r::q0q,y0r::q1t,y6::y0r::qF,y1n::yR::q4,yR::q0a,y6::yR::q0R,yR::q0c,y6::yR::q24,yf::y6::yR::qw,y2W::y1::y4::y7y::qm,y8::y2W::q2,y2W::q7,y4y::q0a]
def r_d_6_9:=[yy::q2p,y6::yy::q17,yy::q2q,y6::yy::q0w,yf::yy::qB,y6::yy::q0B,y7z::y2X::q2,y8::y2X::q2,y2X::q7,y3::y1d::q6,y3::y1d::qa,[y3,y1,y4,y0,y2n,y9],y1n::q17,[y3,y1,y4,y0,y2o,y9],[y3,y1,y4,y0,y7A,y2],[y3,y1,y4,y0,y2p,y9],y8::y0O::qr,yo::q0a,yo::q0c,[y8,yo,y3,y4,y0,y2,y0P],[yo,y3,y4,y0,y2,y0P,ya],yo::y3::y4::y5::y1A::qm,yZ::yo::qF,y8::y0O::yo::q0q,yo::q0s,y8::yo::y3::q1v,y6::y8::yo::q0q,yo::y3::y4::qy,y6::yo::q1t,yo::q0C,[yo,y3,y4,y5,y0,y4z,y2],y6::y0I::qF,yo::y0I::qF,y0I::qF,y6::yM::qF,y6::yo::yl::qc,yf::y6::yo::q0q,y3::y0a::q6,[y6,y3,y0a,y1,y4,y0,ya],y3::y0a::qa,yf::y6::y3::y0a::q0N,y3::y4A::q6,yr::q2p,y6::yr::q17,yr::q2q,y6::yr::q0w,yf::yG::qr,yf::yr::yl::q2,yf::yr::y3::q1Y,y6::y2d::qF,yf::yr::qB,yf::y6::yi::yr::qo,y6::yp::yr::qs,[y3,y1,y4,yd,y2Y,y2],[y3,y1,y4,y0,y7B,y2],y1i::yM::q0q,[yG,yM,y4,y5,y0,y2,y0j],yG::yM::q1t,yG::yM::y3::y4::q15,y8::yM::q0q,yM::q1t,yM::q28,yG::q0a,y1i::yG::q20]
def r_d_6_10:=[y2q::yG::qu,y8::yG::q20,y1U::yG::qr,yG::q0c,yG::q0w,yB::q2p,y6::yB::q17,y1V::q1j,y0V::qM,yB::q2q,y6::y1V::qr,y6::yB::q0w,y1U::q0c,y3::y19::yc::qc,yf::y3::y19::q2,yf::yB::qB,y6::yB::q0B,y6::y1E::qr,y3t::qM,y3::y26::q6,y3::y26::qa,yx::q0a,yx::q0c,yx::q0s,y8::yx::y3::q1v,y6::y8::yx::q0q,yx::y3::y4::qy,y6::yx::q1t,yx::q0C,y6::y2e::qF,y6::y2f::qF,yf::y6::yx::q0q,y4B::qF,[y3,y1,y4,yd,y2Z,y2],yP::q0a,y2h::yP::q20,y8::yP::q20,yP::q0c,yP::q0w,yw::q2p,y6::yw::q17,yw::q2q,y6::yw::q0w,yf::y0V::qr,yf::yw::y3::q1Y,yf::yw::qB,y6::yi::yw::y3::yc::q0p,y6::y1g::qr,yf::y6::yi::yw::qo,y6::yp::yw::qs,[y0f,y3,y4,y5,y0,yE],y3::y0L::q6,yX::qM,y7C::qr,y3::y0L::qa,y8::qB,y3::yc::qU,y3::yH::y4::y4N::qm,y3::yH::qU,y0f::q0a,y6::y0f::q0R,y0f::q0c,y6::y0f::yj::q4,y6::y0f::q24]
def r_d_6_11:=[y6::y0f::q1o,yf::y6::y0f::qw,y7D::q0a,y3::yt::qK,[y3,yt,y1,y4,yb,y2,y9],q2D,y6::y3::yt::qA,[yi,y3,yt,y1,y4,y2,y9],y8::y3::yt::q02,y25::y3::yt::q2,y3::yt::qI,y6::y3::yt::qk,y3::y1::y7E::qU,yp::y3::yt::qu,yf::yj::yt::q2,yl::yt::qS,yf::yl::yt::q2,yf::y3::yt::q2l,yf::y3::yt::q0k,yf::y3::y0L::q2,yf::y3::yt::q02,[y3,y1,y4,y0,y7F,y2],y3v::y1::y4O::q0,[y3v,y1,y4,y0,y2,y0N],[y3,yc,y4,y0,y2,y0N],[y3,y1,y4,y0,yE,y9],[y3,y1,y4,y0,y0K,y9],yq::q0r,[yX,y3,y4,y5,y14,y2],y3::y1::y1m::y4::y2r::qm,[y3,yD,y1,y4,yd,y0F,y2],[y3,y1,y4,yd,y0F,y2],yX::y3::yD::qk,y3w::qB,yX::y3::yc::qU,yX::y3::yc::y4::q15,yX::q0a,y3w::yX::q20,y8::yX::q20,yX::q0c,yX::q0w,y3::yD::qK,y6::y3::yD::qA,y4F::qM,y3::yD::qI,y3::y1::y1m::qU,y6::y3::yD::qk,yj::y1::y1m::qc,yf::yj::yD::q2,yl::yD::qS,yf::yl::yD::q2,y3::yc::y1m::qc,y3::y1::y1m::yC::q0,yf::y3::y1::y1m::qd,yf::y3::yD::q2l,yf::y3::yD::q0k,y6::y3::y2S::q2,y2P::q0a,y1F::q2p,y6::y1F::q17,y3::y7G::q6,y0u::q0a,y0u::q0s,y1j::q2p]
def r_d_6_12:=[y6::y1j::q17,y3::y7H::q6,y3::y2m::qK,y6::y3::y2m::qA,y6::q0r,y12::q2p,y1Z::q2p,y3::y0L::qK,yY::q1e,yj::q6,yl::q6,y3::yc::q6,y3::yc::y4::qz,[y6,yi,y3,y1,y4,y9],y6::y3::yj::qA,y6::yj::qA,y6::yl::q17,y6::yl::qA,y6::y3::ym::y4::qG,y6::y3::yc::qA,y6::y3::yc::y4::qG,y6::y3::y1::yI::qG,y6::y3::y1::yC::qG,y04::q6,yU::q6,y3::yH::q6,y3::yH::y4::qz,y8::y1W::y3::q1v,y8::y3::yc::q02,[y8,y3,yc,y4,yb,y2],y8::y3::y0C::q02,yp::y8::q0n,y8::yl::yj::q2,y8::y3::yj::q1Y,y8::yj::q1Y,y8::yj::q2l,y6::y8::yj::y1::y0e::qm,y6::y8::y0g::yj::qJ,y8::yl::y3::q0D,y8::yl::q2l,y8::yl::q0k,y8::yl::q0D,y6::y8::yl::q1a,y6::y8::y0W::yl::qJ,y8::y3::ym::yI::qm,y8::y3::ym::yC::qm,y8::y3::yc::yI::qm,y8::y3::yc::yC::qm,y3::yc::y7I::qd,yi::y8::q1y,y6::y8::y0w::y3::qJ,y6::y8::y3::q2E,y6::y25::q0n,yp::q0R,[y25,y3,y1,y4,y2,yh],yp::q2g,y1l::q2q,y1X::y3::y4::qy,y20::q2q,y3::y0C::qI,y3::y0C::qa,[y6,y3,y1,y4,yd,yh],y21::q2q,y1I::q2q]
def r_d_6_13:=[y3::y23::qI,[yY,y3,y1,y4,y2,yh],yl::yj::q7,y3::yj::ym::qU,y6::y3::yj::qk,yj::ym::qU,yj::yc::qU,y6::yj::y1::y0e::q3,y6::y0g::yj::y1::q3,y6::yj::qk,yj::qa,yl::y3::y1::yC::q3,y6::y1Y::qr,y6::yl::q0w,yl::yc::qU,yl::y1::yI::q3,yl::y1::yC::q3,y6::yl::y1::y0x::q3,y6::y0W::yl::y1::q3,y6::y1Y::yl::q2,y6::yl::qk,yl::qa,y3::ym::yI::q3,y3::ym::yC::q3,[y6,y3,ym,y4,yd,y2],y6::y3::yc::qk,y3::yc::yI::q3,y3::yc::yC::q3,y6::y4P::qB,[y6,y3,yc,y4,yd,y2],y3::yc::qa,y4P::qB,y3::yc::y4::qP,y6::y0w::q0u,[y6,y3,y1,yI,yd,y2],y6::y3::y1::y0b::q3,[y6,y3,y1,yC,yd,y2],y6::yi::q1z,y6::y21::q0w,y6::y1I::q0w,y6::y3::y23::qk,y04::y0c::qU,y04::yH::qU,y04::y1::q1G,y04::qa,yU::yH::qU,yU::y1::y0Q::q3,yU::y1::y0G::q3,yU::y1::q1G,yU::qa,y3::y0c::y0Q::q3,y3::y0c::y0G::q3,y3::y0c::q1G,y3::yH::y0Q::q3,y3::yH::y0G::q3,y3::yH::q1G,y3::yH::qa,y3::yH::y4::qP,y3::y1::y0Q::y1K::qm,y3::y1::y0G::y1K::qm,y3::y7J::qa,y1k::q0c,y1k::q0C,yG::y3::q03]
def r_d_6_14:=[yX::y3::q03,[yp,y3,y1,y4,y0,y00],[yp,y3,y1,y4,y00,y2],yl::q03,y3::yc::q03,y3::yc::y4::q0A,yf::y3::yc::q02,[yf,y3,yc,y4,yb,y2],yp::q2t,yU::q03,y3::yH::y4::q0A,yp::y4Q::q4,yp::y4R::q4,yp::y3::y4S::qj,yp::y3::y2i::qj,yp::y3::y1::y4T::qD,yp::y3::y1::y4U::qD,y1G::yp::qw,y0v::y3::y0C::q02,yp::y3::y0C::qu,yp::y0v::q0n,yp::y4Q::qu,yp::y4R::qu,yp::y3::y4S::q0U,yp::y3::y2i::qu,yp::y3::y2i::q0U,[yp,y3,y1,y4T,y5,y2],[yp,y3,y1,y4U,y5,y2],y1G::yp::q0n,yl::qS,yf::yl::q2,yf::y3::y4V::qd,yl::yj::yc::qc,yf::yl::yj::q2,yf::y3::yj::q1Y,yf::y3::yj::q2l,yj::ym::yI::q0,yj::ym::yC::q0,yf::yj::q1Y,y6::yj::ym::y0e::q0,y6::y0g::q23,yj::ym::y0e::q0,y0g::q23,y3x::yj::q1Y,yP::q1w,yf::yj::yc::q2,yf::yj::q2l,y6::yj::yc::y0e::q0,y6::y0g::yj::yc::q0,yf::y6::yj::y1::y0e::qm,yf::y6::y0g::yj::qJ,y6::y24::yj::qu,y6::y2j::q1H,y6::yl::q1H,y6::yP::q1H,y6::yB::q1H,y6::y0g::yl::qE,y0g::yl::qE,y3x::yl::q2,yp::yj::q4,yp::yj::qu,q1w,yl::q2u,yf::yl::qB]
def r_d_6_15:=[yf::yl::y3::q0k,y6::y0w::yl::qE,yf::yl::y3::q0D,y6::yl::q0B,yl::q0B,y6::y06::qr,yl::ym::yI::q0,yl::ym::yC::q0,yf::yl::q1Y,yl::yc::qS,yf::yl::yc::q2,yl::yc::yC::q0,yf::yl::q2l,y6::yl::yc::y0x::q0,y6::y0W::yl::yc::q0,yf::yl::q0k,yf::yl::q0D,yl::y1::yC::y4W::qm,yG::yl::qS,y6::yl::y06::q2,y6::y06::q2,yf::y6::yl::q1a,yf::y6::y0W::yl::qJ,yl::y06::q2,y06::q2,yf::yl::q1a,yf::y0W::yl::qJ,yf::yG::yl::q2,y6::yG::y1::y0x::q0,y6::yM::yl::qc,yp::yl::q4,yp::yl::qu,yf::y4X::q2,yf::qB,yf::y3::ym::yI::qm,y6::y0w::q26,y0w::q26,yf::y3::ym::yC::qm,y6::y3::ym::y0b::q0,y3::ym::y0b::q0,y3::ym::y4::qP,y3::ym::y4::qz,yp::y3::ym::qj,yp::y3::ym::q0U,yf::y3::yc::q0k,yf::y3::yc::q0D,[yf,yi,y3,yc,y1,y4,y2],yp::y3::yc::qu,yf::y3::yc::yI::qm,y6::y0w::q27,yf::y3::yc::yC::qm,y6::y3::yc::y0b::q0,y6::y3::yc::y0J::qd,y6::y3::y0J::qd,y3::yc::y0J::qd,yf::y1H::qB,yf::y3::yc::y4Y::qd,yf::y4Z::qB,yf::y2k::qB,yf::y3::y0L::q2l,yf::yX::qB,yf::yi::q1y,y6::y1B::q2F,yp::q24]
def r_d_6_16:=[yp::q2F,yf::y6::y0w::y3::qJ,y3::y1::yI::qP,y3::y1::yI::qz,yp::q2o,yp::q2h,y6::y3::y1::y2T::qm,yf::y6::y3::q2E,yp::q1o,yp::q2i,y6::yY::qw,yf::yp::qw,y6::yY::q0n,yf::yp::q0n,yp::y04::qu,yp::yU::qu,yp::y3::y0c::q0U,yp::y3::yH::q0U,[yp,y3,y1,y0Q,y5,y2],[yp,y3,y1,y0G,y5,y2],[yp,y3,y1,y4,y0h,y2],y6::y04::y0c::q0U,[y6,yU,y1,y0G,y5,y2],[y6,y3,y0c,y0G,y5,y2],y04::y0c::y50::q0,y3y::y04::y0c::q0,y3y::yU::qE,yU::y1::y3z::q0,yU::y1::y51::q0h,y52::yU::y1::q0h,y53::y3::y0c::q0,y3::y0c::y3z::q0]
def r_d_6:=((((r_d_6_0++r_d_6_1)++(r_d_6_2++r_d_6_3))++((r_d_6_4++r_d_6_5)++(r_d_6_6++r_d_6_7)))++(((r_d_6_8++r_d_6_9)++(r_d_6_10++r_d_6_11))++((r_d_6_12++r_d_6_13)++(r_d_6_14++(r_d_6_15++r_d_6_16)))))
def r_x_6:=t16 r_d_6
def r_d_7_0:=[[yw,y1,y4,y5,y0,y2l,y2],[y3,y1,y4,y0,y2l,y2,ya],[y6,y3,y1,y4,y5,y2l,y2],[y3,y1,y4,y5,y0,y7K,y2],y7L::qh,yu::yo::qF,y0E::yu::qh,y0E::qh,[y3,y1,y4,y5,y0,y2,y7M],y2g::yu::qh,y2g::qh,y4G::qh,yu::q9,yq::yu::qF,yA::yu::qF,y8::yu::qr,yu::qM,yu::qt,yu::q1k,y6::yu::qh,y6::yu::q2t,[yr,y1,y4,y5,y0,y2,y1J],[y8,y3,y1,y4,y0,y2,y1J],[y3,y1,y4,y0,y2,y1J,ya],[y3,y1,y4,y5,yb,y0,y1J],[y6,y3,y1,y4,y5,y0,y1J],y3::y1::y4::y5::y1A::qm,yn::yx::qF,yn::y3::y1::y4::q1E,[yn,y3,y1,y4,y5,y0,y4H,y2],yn::yZ::qh,yZ::qh,yn::q9,yq::yn::qF,yA::yn::qF,y8::yn::qr,yn::qM,yn::q0o,yn::qR,y6::yn::qh,y6::yn::ql,yq::yk::qp,yA::yk::qp,y8::yk::qq,yk::qn,yk::q01,yk::q0l,y6::yk::q9,yi::yk::q9,yk::y0a::q1,y8::yr::yk::q2,yr::yk::q7,yr::yk::q0m,y6::yr::yk::q1,yk::yP::q1,y8::yw::yk::q2,yw::yk::q7,yw::yk::q1x,y6::yw::yk::q1,yk::y3::q2m,yq::y8::yk::q0q,yq::yk::q1t,yq::yk::q28,y6::yq::yk::qF]
def r_d_7_1:=[yk::y3::y4::q0S,yA::y8::yk::q0q,yA::yk::q1t,yA::y6::yk::qF,yk::q0a,y8::yk::qO,y6::y8::yk::qr,yk::q07,y6::yk::qM,yk::q0c,[y3,y1,y4,y5,y0,y7N,y2],y1T::qh,y6::yW::qh,yW::qh,y6::yk::q1N,y6::yk::qW,y6::yk::y3::q0f,y6::yk::y3::qS,yf::y6::yk::qr,y4I::qh,y8::yz::qq,yz::qn,yz::q01,yz::q0l,y6::yz::q9,yi::yz::q9,yz::q0a,y8::yz::qO,y6::y8::yz::qr,yz::q07,y6::yz::qM,yz::q0c,y6::yz::qW,yf::y6::yz::qr,yR::q9,y8::yy::qq,yy::qn,yy::q01,yy::q0l,y6::yy::q9,yi::yy::q9,yo::q9,yo::qp,y0a::q9,y8::yr::qq,yr::qn,yr::q01,yr::q0l,y6::yr::q9,yi::yr::q9,yG::q9,y8::yB::qq,yB::qn,yB::q01,yB::q0l,y6::yB::q9,yi::yB::q9,yx::q9,yx::qp,yP::q9,y8::yw::qq,yw::qn,yw::q01,yw::q0l]
def r_d_7_2:=[y6::yw::q9,yi::yw::q9,[y3,y1,y7,y5,y0,y2,y0X],y0f::q1Z,y8::y3::yt::qq,y3::yt::qn,y3::yt::q01,y6::y3::yt::q9,y3::y1::y7::qL,[y3,y1,y7,y5,y0,y0K,y2],yq::q29,yq::y3::qn,yq::y3::q01,y6::yq::q1Z,[y3,y1,y7,y5,y0,y0F,y2],yX::q1Z,y8::y3::yD::qq,y3::yD::qn,y6::y3::yD::q9,y3::y1::y7::q0S,y3::y1::y7::y5::y1o::qm,yA::q29,yA::y3::qn,yA::y6::q1Z,y3::qf,y8::y3::q00,y8::y3::q1i,y6::q29,yi::q29,y3::y1::y7::yb::q3,y3::q0t,y6::y3::qn,yi::y3::qn,y3::qg,y12::q01,y1Z::q01,y3::y1::y7::yb::q0A,y6::y3::q01,y6::y3::y1::y7::q15,yi::y3::q0I,[y3,y1,y7,y5,yb,y0,y2,yh],[y3,y1,y7,y5,yb,y0,yh],[y3,y1,y7,y5,yb,y2,yh],y1l::q0l,y20::q0l,y0v::y3::q1i,y6::y3::q0l,[y6,y3,y1,y7,y5,y0,yh],yi::y3::q2f,y6::yj::q9,y6::yl::q9,y15::y6::q1Z,y6::y3::ym::qp,y6::y3::yc::q9,y6::y3::q1h,y3::q1h,y6::y3::qH,y3::qH,yf::y6::y3::qq,y6::yi::q1Z,y6::yi::y3::q1u,y6::yi::y3::y1::q0Z,yi::y04::q9,yi::yU::q9]
def r_d_7_3:=[yi::y3::y0c::qp,yi::y3::yH::qp,y3::yH::qp,yi::y3::q0b,y3::q0b,yi::y3::y1::y7::q0h,[yg,y3,y1,y5,y0,y2,y0X],y0f::q0g,y8::yg::y3::yt::qJ,yg::y3::yt::y1::q3,yg::y3::yt::y1::qb,y6::yg::y3::yt::qE,yg::y3::y1::qL,[yg,y3,y1,y5,y0,y0K,y2],yq::y8::q0E,yq::yg::q0u,yq::q2v,y6::yq::q0g,[yg,y3,y1,y5,y0,y0F,y2],yX::q0g,y8::yg::y3::yD::qJ,yg::y3::yD::y1::q3,y6::yg::y3::yD::qE,yg::y3::y1::q0S,yg::y3::y1::y5::y1o::qm,yA::y8::q0E,yA::yg::q0u,yA::y6::q0g,q0y,y8::yg::y3::y1::yb::qm,[y8,yg,y3,y1,y0,y2,yh],y6::y8::q0E,yi::y8::q0E,yg::y3::y1::yb::q3,yg::y3::y1::qy,y6::yg::q0u,yi::yg::q0u,q0z,yg::y3::y1::yb::q0A,y6::q2v,y6::yg::y3::y1::q15,[yi,yg,y3,y1,y5,yb,y0],[yg,y3,y1,y5,yb,y0,y2,yh],[yg,y3,y1,y5,yb,y0,yh],[yg,y3,y1,y5,yb,y2,yh],[y0v,yg,y3,y1,y0,y2,yh],y6::yg::y3::y1::qi,[y6,yg,y3,y1,y5,y0,yh],[yi,yg,y3,y1,y5,y2,yh],y6::yN::q2n,yN::q2n,y6::yg::yj::qE,y6::yg::yl::qE,y15::y6::q0g,y6::yg::q26,y6::yg::y3::yc::qE,y6::yg::q27,yg::q27,yf::y6::q0E,y6::yi::q0g,y6::yi::yg::qN,y6::yi::q2j,yi::y13::q2n,y13::q2n]
def r_d_7_4:=[yi::yg::y04::qE,yi::yg::yU::qE,yi::yg::y3::y0c::q0,yi::q2s,q2s,yi::yg::y3::y1::q0h,[y8,y3,y1,y4,y0,y2,y2s],[y3,y1,y4,y0,y2,y2s,ya],[y3,y1,y4,y5,yb,y0,y2s],[y6,y3,y1,y4,y5,y0,y2s],yR::q04,yR::y0r::qF,y0r::qF,yR::y3::y1::y4::y2R::qm,yR::q09,y8::yR::qr,yR::qM,yR::q0o,y6::yR::qh,y6::yR::ql,yy::q1b,y1n::yy::q1,y2W::q1,y8::yy::q21,yy::q1c,yy::q0a,y8::yy::qO,y6::y8::yy::qr,yy::q07,y6::yy::qM,yy::q0c,y4J::qh,y6::yP::qh,y6::yy::q1N,y6::yy::qW,y6::yy::y3::q0f,y6::yy::y3::qS,yf::y6::yy::qr,yG::q09,y2X::q1,[y8,yB,y1,y4,y0,y08,y2],yB::q1b,y1n::yB::q1,[y3,y1,y4,y5,y0,y2,y7O],y7P::qh,y8::y3::y1d::q2,y3::y1d::q7,y3::y1d::q0m,y6::y3::y1d::q1,[y3,y1,y4,y0,y08,y2,y9],[y8,y3,y1,y4,y0,y2n,y2],y1n::y8::qr,[y3,y1,y4,yd,y0,y08,y2],[y3,y1,y4,y0,y2n,y2,ya],y1n::qM,[y3,y1,y4,y0,y7Q,y2],y7R::qh,[y3,y1,y4,y0,y2n,y7S,y2],y7T::y1n::qr,[y8,y3,y1,y4,y0,y2,y2o],[y3,y1,y4,y0,y2,y2o,ya],[y3,y1,y4,y0,y2,y2o,y7U],[y8,y3,y1,y4,y0,y2p,y2],[y3,y1,y4,y0,y2p,y7V,y2]]
def r_d_7_5:=[[y3,y1,y4,y0,y2p,y2,ya],y0H::y8::yw::q2,y0H::yw::q7,y0H::q0a,[y3,y1,y4,y0,y7W,y2],y0H::q0c,y3::y1::y4::q12,y0O::qh,y8::yo::qr,yo::qM,yo::qt,y6::yo::qh,yo::y3::y4::q12,y0O::yo::qF,y8::yo::q0q,yo::q1t,yo::q28,yo::y3::y4::qi,y6::yo::qF,yi::yo::qF,[y8,y3,y1,y4,y0,y2,y2t],[y3,y1,y4,y0,y2,y2t,ya],[y3,y1,y4,y5,yb,y0,y2t],[y6,y3,y1,y4,y5,y0,y2t],y3::y0a::y1::y4::y4K::qm,y8::y3::y0a::q2,y3::y0a::q7,[y3,y0a,y1,y4,y5,yb,y0],y6::y3::y0a::q1,y6::y3::y0a::q4,y0R::y8::yr::q2,y0R::yr::q7,yr::q0a,y8::yr::qO,y6::y8::yr::qr,yr::q07,y6::yr::qM,yr::q0c,y6::yG::qh,y6::yr::yl::q1,y6::yr::y3::ym::qc,y6::yr::qW,yf::y6::yr::qr,y6::yi::yr::qs,[y3,y1,y4,y0,y2Y,y2,ya],[y3,y1,y4,y5,yb,y2Y,y2],yG::yM::qF,yM::qF,y1i::yG::qr,yG::q04,y8::yG::qr,yG::qM,yG::qt,yG::y3::q06,yi::yG::q2t,y8::yB::q21,yB::q1c,y2q::yB::q1,y3::y7X::q2,yB::q0a,y8::yB::qO,y6::y8::yB::qr,yB::q07,y6::yB::qM]
def r_d_7_6:=[yB::q0c,y0V::qh,y6::y3::y19::q1,y6::yB::q1N,y6::yB::qW,y6::yB::y3::q0f,y6::yB::y3::qS,yf::y6::yB::qr,y3t::qh,y8::y3::y26::q2,y3::y26::q7,y6::y3::y26::q1,[y3,y1,y4,y0,y2,y9,y0j],y8::y3::y1::y4::y2u::qm,y3::y1::y4::y2u::q3,y2q::qM,[y3,y1,y4,yd,y0,y2,y0j],y7Y::qh,[y3,y1,y4,y5,y2u,y2,yh],[y6,yi,y3,y1,y4,y5,y0j],[y6,y3,y1,y4,y5,y2u,y2],y6::y2q::q2t,[y3,y1,y4,y0,y3A,y2,ya],[y6,y3,y1,y4,y5,y3A,y2],y8::y3::y1::y4::y2v::qm,y3::y1::y4::y2v::q3,[y3,y1,y4,y5,y2v,y2,yh],[y6,y3,y1,y4,y5,y2v,y2],y0R::q0a,y0R::q0c,y24::qh,y8::yx::qr,yx::qM,y6::yx::qh,[yx,y3,y4,y5,y0,y4L,y2],y24::yx::qF,y8::yx::q0q,yx::q1t,yx::q28,yx::y3::y4::qi,y6::yx::qF,yi::yx::qF,[y3,y1,y4,y0,y2Z,y2,ya],[y3,y1,y4,y5,yb,y2Z,y2],y2h::yP::qr,y8::yP::qr,yP::qM,yP::qt,yP::y3::q06,yi::yP::q2t,y7Z::qr,yw::q0a,y8::yw::qO,y6::y8::yw::qr,yw::q07,y6::yw::qM,yw::q0c,y6::y0V::qh,y6::yw::y3::ym::qc,y6::yw::qW,yf::y6::yw::qr,y6::yi::yw::qs,y3::yt::q2m,yq::y0f::qF]
def r_d_7_7:=[yq::y3::yt::qU,y8::y3::y0L::q2,y3::y0L::q7,y6::y3::y0L::q1,[y3,yt,y1,y4,y0,y2,y0X,ya],[y8,y3,y1,y4,y0,y2,y0X],[y3,y1,y4,y0,y2,y0X,ya],[y3,y1,y4,y5,yb,y0,y0X],[y6,y3,y1,y4,y5,y0,y0X],qW,y15::y8::qr,y15::qM,y0f::y3::yt::q7,y0f::q2a,q2a,y0f::y3::y1::y4::y4N::qm,yA::y0f::qF,y8::y0f::qr,y0f::qM,y0f::q0o,y6::y0f::qh,y6::y0f::ql,yA::y8::y3::yt::qd,yA::y3::yt::qU,y3::yt::q6,y8::y3::yt::y1::q1v,y8::y3::yt::q02,y6::y8::y3::yt::q2,[yi,y8,y3,yt,y1,y4,y2],y3::yt::y1::y4::yb::q3,y3::yt::y1::y4::qy,y6::y3::yt::q7,yi::y3::yt::q7,y3::yt::qa,y3::yt::y1::y4::yb::q0A,y6::y3::yt::q06,y3::yt::q0J,y6::yj::yt::q1,y6::yl::yt::q1,y6::y3::yt::yc::qc,y6::y3::yt::q0f,y6::y3::yt::qS,yf::y6::y3::yt::q2,y6::yi::y3::yt::qu,[y3,y1,y4,y3B,y0,y2,yE],[y3,y1,y4,y3B,y0,y0K,y2],y54::qM,y3v::y1::q2m,y80::y1::q2m,y3::yD::q2m,y3::yc::q2m,y3::y1::y4O::qL,y81::y3::y1::qL,[y8,y3,y1,y4,y0,y2,yE],y3::y1::y4::q1X,y3::y1::y4::q1A,y55::qM,[y8,y3,y1,y4,y0,y0K,y2],[y3,y1,y4,y0,y0K,y82,y2],[y3,y1,y4,y0,y0K,y2,ya],yq::yX::qF,yq::y8::y3::yD::qd,yq::y3::yD::qU,yq::q0a]
def r_d_7_8:=[yq::y8::q20,yq::q2w,q2w,yq::q0c,y3::yD::y4::q0S,yA::yX::qF,yA::y8::y3::yD::qd,yA::y3::yD::qU,[y3,y1,y4,y2r,y0,y0F,y2],yX::y3::y1::y4::y2r::qm,y6::q1I,[y3,yD,y1,y4,y0,y0F,y2,ya],[y3,y1,y4,y0,y0F,y2,ya],[y3,y1,y4,y5,yb,y0F,y2],yX::y3::yD::q7,yX::qW,y3w::yX::qr,y8::yX::qr,yX::qM,yX::qt,yX::y3::q06,yi::yX::q2t,y3::yD::y1::y2V::qd,y3::y1::y2V::qd,y3::yD::q6,y8::y3::yD::y1::q1v,y6::y8::y3::yD::q2,y3::yD::y1::y4::qy,y6::y3::yD::q7,y3::yD::qa,y6::yj::yD::q1,y6::yl::yD::q1,y6::y3::y1::y1m::qc,y6::y3::yD::yc::qc,y6::y3::yD::q0f,y6::y3::yD::qS,yf::y6::y3::yD::q2,[y3,y1,y4,y0,y14,y2,ya],[y6,y3,y1,y4,y5,y14,y2],y8::y3::y1::y4::y1o::qm,y3::y1::y4::y1o::q3,[y3,y1,y4,y5,y1o,y2,yh],[y6,y3,y1,y4,y5,y1o,y2],yA::q0a,yA::q0c,y1F::q0a,[y3,y1,y4,y0,y2,y9,y83],y84::q0a,y1j::q0a,y3::y2m::q6,y1D::q0a,y3::y1::y4::yb::qz,q2p,y6::q0a,y6::q17,yi::q0a,y8::y12::qO,y8::y1Z::qO,y8::y3::y0L::y1::q1v,y2w::y8::qr,y6::y8::q20,[y8,y3,y1,y4,yb,y2,yh],y8::y3::y0C::q2,y6::y8::y3::yj::q2]
def r_d_7_9:=[y6::y8::yj::q2,y8::yj::q2,y6::y8::yl::qr,y6::y8::yl::q2,y8::yl::q2,y6::y8::y3::q1Y,y6::y8::y3::yc::q2,y6::y8::qB,y8::y3::yc::q2,y8::qB,y6::y8::y3::q0k,y6::y8::y3::q0D,y6::yi::y8::q0n,y8::y04::q2,y8::yU::q2,y8::y3::yH::q2,y8::y3::yH::qd,y2w::qM,[y6,y3,y1,y4,yb,y2,ya],[yi,y3,y1,y4,yb,y0,ya],y25::qO,[y3,y1,y4,yb,y0,ya,yh],[y3,y1,y4,yb,y2,ya,yh],y1l::q07,y20::q07,y3::y0C::y1::y4::qy,y3::y0C::q7,[y6,y3,y1,y4,y0,ya,yh],[yi,y3,y1,y4,y2,ya,yh],[y3,y1,y4,yd,y0,y2,yh],q2q,y6::y3::yj::q7,y6::yj::q7,yj::q7,y6::yl::qM,y6::yl::q7,yl::q7,y6::y3::ym::qU,y6::y3::yc::q7,y6::y3::yc::qU,y3::yc::q7,y3::yc::qU,y6::y3::y1::yI::q3,y6::y3::y1::yC::q3,y6::yi::q0R,y6::yi::q2g,y6::q0c,y6::q0w,yi::y04::q7,y04::q7,yi::yU::q7,yU::q7,yi::y3::y0c::qU,yi::y3::yH::qU,y3::yH::q7,y3::yH::qU,yi::y3::y1::y0Q::q3,yi::y3::y1::y0G::q3,yi::y3::y1::q1G,yi::q0c,y21::q0c,[y3,y1,y4,yd,y0,y85,y2],y86::q0c,y1I::q0c]
def r_d_7_10:=[y3::y23::qa,y1C::q0c,[y12,y1,y4,y5,y0,y56,y2],y12::y3::q03,y57::y3::q03,y1W::q28,y3::y0L::q03,y2w::y3::q03,[y6,y3,y1,y4,yb,y00,y2],[yi,y3,y1,y4,yb,y0,y00],[y3,y1,y4,yb,y0,y00,yh],[y3,y1,y4,yb,y00,y2,yh],yj::q0m,yl::q0m,y3::yc::q0m,y3::yc::y4::qb,[y6,y3,y1,y4,y5,yb,yh],[y6,yi,y3,y1,y4,y5,yb],y6::yj::q06,y6::yl::q06,y6::y3::ym::y4::q15,y6::y3::yc::q06,y6::y3::yc::y4::q15,y6::y3::y1::yI::q15,y6::y3::y1::yC::q15,yf::y6::q20,y3::q0J,y6::yi::q2t,y04::q0m,yU::q0m,y3::yH::y4::qb,y3::y0C::q0m,yp::qh,yp::q0o,yp::ql,y3::y0C::q0J,[y0v,y3,y1,y4,yb,y2,yh],yp::y3::q06,yp::q1k,yp::q2t,y6::y3::q06,y0v::y1l::qr,y1X::y3::y4::qi,y0v::y3::y0C::q2,y6::y3::y0C::q1,yj::q1x,yl::q1x,y3::yc::y4::qi,y6::yj::y1::q2b,y6::yl::y1::q2b,y6::y3::ym::q2b,y6::y3::yc::q2b,[y6,y3,y1,yI,y5,y0,yh],[y6,y3,y1,yC,y5,y0,yh],[yf,y6,y3,y1,y4,y0,yh],y6::yl::q1,y6::y3::y4V::qc,y3C::y3::qS,yf::y3C::qr,y6::yl::q1N,yl::q1N,y6::y3::q1w,y3::q1w,y6::y3::yj::yc::qc]
def r_d_7_11:=[yf::y6::y3::yj::q2,y6::y2j::qh,y6::q1w,q1w,y6::yj::yc::q1,y6::yj::yc::qc,yj::yc::qc,y6::yj::q0f,y6::yj::qS,yf::y6::yj::q2,yf::yj::q2,y6::y2j::q1N,y6::yj::q1H,y6::y0g::yj::qE,y6::y3x::yj::q2,y6::yP::q1N,y6::yi::yj::q4,y6::yi::yj::qu,yi::q1N,y6::q1N,y6::y3::y58::q1,y6::y3::y58::qc,y59::y3::ym::qc,y6::yl::qW,y6::yl::y3::q0f,y6::yl::y3::qS,yl::y3::qS,yf::y6::yl::qr,yf::yl::qr,y6::yl::ym::qc,y6::yl::yc::q1,y6::yl::yc::qc,yl::yc::qc,y6::yl::q0f,yl::q0f,y6::yl::qS,yl::qS,yf::y6::yl::q2,yf::yl::q2,y6::yl::y1::y0x::q0,y6::y0W::yl::qE,y6::yl::y1::y4::y4W::qm,y6::yG::yl::q1,y6::yi::yl::q4,y6::yi::yl::qu,yi::yl::q1,y6::y87::q1,y6::y4X::q1,y6::qW,yf::y15::qr,y6::y3::ym::yI::q0,y3::ym::yI::q0,y6::y3::ym::yC::q0,y3::ym::yC::q0,yf::y6::y3::q1Y,yf::y3::q1Y,y6::yi::y3::ym::qj,y6::yi::y3::ym::q0U,y6::y3::yc::q0f,y6::y3::yc::qS,yf::y6::y3::yc::q2,yf::y3::yc::q2,y6::y3::yc::y1::y4::y22::qm,y6::yi::y3::yc::qu]
def r_d_7_12:=[y6::y3::yc::yI::q0,y3::yc::yI::q0,y6::q2u,q2u,yf::y6::qB,yf::qB,y6::y1H::qW,y6::y3::yc::y4Y::qc,y6::y4Z::qW,y6::y2k::qW,y6::y3::yc::y4::y22::qm,y6::y3::y0L::yc::qc,y6::yX::qW,y6::yi::q24,y6::yi::q2F,y3::yc::y4::y22::qm,yi::qW,yf::y6::y3::q0k,yf::y3::q0k,y6::y0w::q2n,y6::yi::q2o,y6::yi::q2h,yf::y6::y3::q0D,y6::y3::q0B,y6::yi::q1o,y6::yi::q2i,yf::y6::yi::qw,yf::y6::yi::q0n,y6::y04::q1,y6::yU::q1,y6::y3::yH::q1,y6::q2a,y6::yp::ql,y6::yp::q2t,yi::yp::q2t,y6::yi::y04::qu,y6::yi::yU::qu,y6::yi::y3::y0c::q0U,y6::yi::y3::yH::q0U,[y6,yi,y3,y1,y0Q,y5,y2],[y6,yi,y3,y1,y0G,y5,y2],[y6,yi,y3,y1,y4,y0h,y2],yU::y04::q1,y3::y04::y0c::qc,y04::y0c::qc,y04::yH::qc,y04::q1J,yi::y04::y1::y50::q0,yi::y3y::y04::qE,yU::y3::y1::y0G::q0,yU::y3::q1J,yU::yH::qc,yU::y1::y0Q::q0,yU::y1::y0G::q0,yU::q1J,yi::yU::y1::y51::q0,yi::y52::yU::qE,y3::y0c::y0Q::q0,y3::y0c::y0G::q0,y3::y0c::y4::q0h,y3::yH::q1J,y3::yH::y0Q::q0,y3::yH::y0G::q0,y3::yH::y4::q0h]
def r_d_7_13:=[y3::y1::y0Q::q0h,yi::y53::q2n,yi::y3::y1::y3z::q0]
def r_d_7:=(((r_d_7_0++(r_d_7_1++r_d_7_2))++((r_d_7_3++r_d_7_4)++(r_d_7_5++r_d_7_6)))++((r_d_7_7++(r_d_7_8++r_d_7_9))++((r_d_7_10++r_d_7_11)++(r_d_7_12++r_d_7_13))))
def r_x_7:=t16 r_d_7
def r_d_8_0:=[[y3,y1,y4,y5,y0,y2l,y2],yu::qh,[y3,y1,y4,y5,y0,y2,y1J],yn::qh,yk::q9,yr::yk::q1,yw::yk::q1,yq::yk::qF,yA::yk::qF,y8::yk::qr,yk::qM,yk::qt,yk::qR,y6::yk::qh,yi::yk::qh,yz::q9,y8::yz::qr,yz::qM,yz::qt,yz::qR,y6::yz::qh,yi::yz::qh,yy::q9,yr::q9,yB::q9,yw::q9,y3::yt::q9,yq::q1Z,y3::yD::q9,yA::q1Z,q29,y3::qn,y3::q01,y3::q0l,y6::q1Z,yi::q1Z,yg::y3::yt::qE,yq::q0g,yg::y3::yD::qE,yA::q0g,y8::q0E,yg::q0u,q2v,yg::y3::y1::qi,y6::q0g,yi::q0g,[y3,y1,y4,y5,y0,y2,y2s],yR::qh,yy::q09,yy::q04,y8::yy::qr,yy::qM,yy::qt,yy::qR,y6::yy::qh,yi::yy::qh,yB::q09,y3::y1d::q1,[y8,y3,y1,y4,y0,y08,y2],y3::q1b,[y3,y1,y4,y5,yb,y0,y08,y2],y6::y3::q09,[y3,y1,y4,y5,y0,y2n,y2],y1n::qh]
def r_d_8_1:=[[y3,y1,y4,y5,y0,y2,y2o],[y3,y1,y4,y5,y0,y2p,y2],y0H::yw::q1,y0H::y8::qr,y0H::qM,y0H::qt,y6::y0H::qh,yo::qh,yo::qF,[y3,y1,y4,y5,y0,y2,y2t],y3::y0a::q1,y0R::yr::q1,y8::yr::qr,yr::qM,yr::qt,yr::qR,y6::yr::qh,yi::yr::qh,[y3,y1,y4,y5,y0,y2Y,y2],yG::qh,yB::q04,y8::yB::qr,yB::qM,yB::qt,yB::qR,y6::yB::qh,yi::yB::qh,y3::y26::q1,y8::y3::q21,y3::q1c,[y3,y1,y4,y5,yb,y0,y2,y0j],[y3,y1,y4,y5,y0,y2,y0j,yh],y6::y3::q04,yi::y3::q04,y3::y1::y4::y5::y2u::qm,y2q::qh,[y3,y1,y4,y5,y0,y3A,y2],y3::y1::y4::y5::y2v::qm,y0R::y8::qr,y0R::qM,y0R::qt,y0R::qR,y0R::y6::qh,y0R::yi::qh,yx::qh,yx::qF,[y3,y1,y4,y5,y0,y2Z,y2],yP::qh,y8::yw::qr,yw::qM,yw::qt,yw::qR,y6::yw::qh,yi::yw::qh,yq::y3::yt::qc,y3::y0L::q1,[y3,yt,y1,y4,y5,y0,y2,y0X],[y3,y1,y4,y5,y0,y2,y0X],y15::qh,y0f::y3::yt::q1,y0f::qh,yA::y3::yt::qc,y8::y3::yt::q2,y3::yt::q7]
def r_d_8_2:=[y3::yt::q0m,y3::yt::q1x,y6::y3::yt::q1,yi::y3::yt::q1,yq::y3::y1::y4::y3B::qm,y54::qh,yq::y3::y1::q2m,y3::y1::q2m,y55::qh,yq::q1O,q1O,yq::y3::yD::qc,yq::y8::qr,yq::qM,yq::qt,y6::yq::qh,yA::y3::yD::qc,q1I,[y3,yD,y1,y4,y5,y0,y0F,y2],[y3,y1,y4,y5,y0,y0F,y2],yX::y3::yD::q1,yX::qh,y8::y3::yD::q2,y3::yD::q7,y3::yD::q0m,y3::yD::q1x,y6::y3::yD::q1,yi::y3::yD::q1,yA::y3::y1::y4::q0S,y3::y1::y4::q0S,yA::q1K,q1K,yA::y8::qr,yA::qM,yA::qt,yA::qR,yA::y6::qh,yA::yi::qh,q0a,y8::qO,y8::q1j,y6::y8::qr,yi::y8::qr,y3::y1::y4::yb::q3,q07,y6::qM,yi::qM,q0c,y12::qt,[y3,y1,y4,y5,yb,y0,y56,y2],y57::qt,y1Z::qt,y3::y0L::q0m,y2w::qt,y2w::qh,y3::y1::y4::yb::q0A,y6::qt,y6::y3::q06,yi::qt,yi::q0o,[y3,y1,y4,y5,yb,y0,y2,yh],[y3,y1,y4,y5,yb,y0,yh],y3::q0J,y1l::qR]
def r_d_8_3:=[y20::qR,y3::y0C::q1x,y3::y0C::q1,y0v::q1j,y6::qR,y6::y3::y1::q2b,yi::q1k,y3C::y6::qh,y6::y3::q1N,y6::q1N,q1N,y59::y6::qh,y6::yl::qh,y6::yl::q1,yl::q1,y15::y6::qh,y6::y3::ym::qc,y6::y3::yc::q1,y6::qW,y3::yc::q1,qW,y6::y3::q0f,y6::y3::qS,yf::y6::qr,y6::yi::qh,y6::yi::ql,y6::yi::q2t,yi::y3::y04::q1,yi::y04::q1,y04::q1,yi::yU::qh,yi::yU::q1,yU::q1,yi::y3::y0c::qc,yi::y3::yH::q1,yi::q2a,y3::yH::q1,q2a,yi::y3::y1::y0Q::q0,yi::y3::y1::y0G::q0,yi::y3::q1J]
def r_d_8:=((r_d_8_0++r_d_8_1)++(r_d_8_2++r_d_8_3))
def r_x_8:=t16 r_d_8
def r_d_9:=[yk::qh,yz::qh,q1Z,q0g,yy::qh,y3::q09,y0H::qh,yr::qh,yB::qh,y3::q04,y0R::qh,yw::qh,y3::yt::q1,yq::qh,y3::yD::q1,yA::qh,y8::qr,qM,qt,qR,y6::qh,yi::qh]
def r_x_9:=t16 r_d_9
def r_d_10:=[qh]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem r_L:Lw true r_R r_T 11:=by
  have z:∀ s∈r_Z,SP true r_R r_T s:=zS 2 r_B s0_B s0_L (zS 18 r_B s1_B s1_L (zS 2 r_B s2_B s2_L (zS 5 r_B s3_B s3_L (zS 10 r_B s2_B s2_L (zS 5 r_B s4_B s4_L (zS 0 r_B s13_B s13_L (zE 3 5 r_B s13_B s13_L (zS 4 r_B s11_B s11_L (zS 5 r_B s2_B s2_L (zS 8 r_B s17_B s17_L (zS 4 r_B s22_B s22_L (zS 2 r_B s2_B s2_L (zS 56 r_B s2_B s2_L (zS 4 r_B s3_B s3_L (zS 21 r_B s2_B s2_L (zS 0 r_B s23_B s23_L (zE 0 4 r_B s24_B s24_L (zS 16 r_B s1_B s1_L (zS 0 r_B s12_B s12_L (zE 0 3 r_B s30_B s30_L (zS 13 r_B s14_B s14_L (zS 8 r_B s15_B s15_L (zS 1 r_B s3_B s3_L (zS 48 r_B s2_B s2_L (zS 1 r_B s18_B s18_L (zS 2 r_B s32_B s32_L (zS 22 r_B s2_B s2_L (zS 4 r_B s2_B s2_L (zS 5 r_B s18_B s18_L (zE 0 5 r_B s24_B s24_L (zS 1 r_B s4_B s4_L (zS 17 r_B s2_B s2_L (zS 0 r_B s7_B s7_L (zS 10 r_B s16_B s16_L (zS 16 r_B s33_B s33_L (zS 9 r_B s14_B s14_L (zN)))))))))))))))))))))))))))))))))))))
  have tp:TP true r_R r_T r_t:=mTP2 z
  have c:=mDC2 r_B tp 581 67108863 38 26 67108864 (oL [4503599694479361,17592186306560,68719477760,0x40000010000004,70368745226240,274877911040,72057595111669776,281474980904960,1099511644160,0x400000100000040,0x4000001000000,4398046576640,17179869440,4503599694479361,17592186306560,68719477760,4]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,268435455]) r_PM r_QM r_C16 r_K16
  have l2:=lSF2 r_d_2 0 [] (dH r_P 0 0 []) c (LN0 true r_T 1)
  have n2:2=r_d_2.length:=rfl
  have l3:=lSF2 r_d_3 2 r_x_2 (dH r_P 5 15 [0xf2df2df7af7af2d]) c l2 n2
  have n3:38=r_d_3.length:=rfl
  have l4_0:=lSF2 r_d_4_0 38 r_x_3 (dH r_P 73 33 [0x7f2de0f7af3c70f7af3c7f2dbc13bc13f44f447bdf44f3cf52f3df53f53f4cf53f5277f4d7fd24e7447f54f617f4df05f55f54f61f4e7f4ef457f3d7f7b77f4f,0x7f4ff05f45f557f2d00b47f62bdf62f55]) c l3 n3
  have l4_1:=lSF2 r_d_4_1 38 r_x_3 (dH r_P 36 91 [0x7f4544f7bf56f7af4ff4ef3cf56f2df44f46f467f57f57f7cf7cf58f58f59f63f59f630f59b28f63f63f6400f64]) c l3 n3
  have l4_2:=lSF2 r_d_4_2 38 r_x_3 (dH r_P 32 93 [0xf64f64b3f9cf9cb3b308f9cf9cf65f7df9df7df7df65f9df56fd00c0fd263fd264fd265b3fccfccfd00de0f7ef7e]) c l3 n3
  have l4_3:=lSF2 r_d_4_3 38 r_x_3 (dH r_P 21 73 [0xfd00df7efd00dfd00d7f65f7ff7ffcdf7ef9dfd00dfcef46fcef58f59f64f65fd263fd265]) c l3 n3
  have l4_4:=lSF2 r_d_4_4 38 r_x_3 (dH r_P 1 2 [178]) c l3 n3
  have l4:=(LNa (LNa l4_0 l4_1) (LNa l4_2 (LNa l4_3 l4_4)))
  have n4:261=r_d_4.length:=by decide +kernel
  have l5_0:=lSF2 r_d_5_0 261 r_x_4 (dH r_P 221 98 [0x34f2d0f7a0f3c00f3c0f44f528f44f3df44f52f3df2d76bcbc1bc3bc13bc1310f53f4c10e21af4c1f4dfd011a1f4410fd0110fd01114fd24e1e533133f54300f,0xd00cf52f4df61770af55f61007c4b2b2f3cfd013b2b2f4eb2f5407f66f550f457f7b7f610f45f7bf4f70f4cf4f7f3df4df54f61f4e7f457704f620c5f56c5f46,0x1f5703f56f46f7cf58f58f59f630c5f587f64b1f9c7f64f59f63f647f62f7c77f657f7df58f7df9d7f657f9dfd2637fd26477fd2657fcc7fd267f7e73fd26503,0xfccf7dfd267f7e7f7ff7ff590fce00fd26b4fd26c44fd26d00f9ef9f01fd270fa00f630114fd272fd273440fd274fd2750]) c l4 n4
  have l5_1:=lSF2 r_d_5_1 261 r_x_4 (dH r_P 211 73 [0xf9efd274fd276f44fcff9ffa00e1fcf3fd27800fd279f56b3c50b3fd279b3f46fd017fd017f52f7d0b4fd017b3b3fd276b3fd27afd017fd017070fcf7afd27b,0xb1fd27c7f80c57f7f7f80f817fd27c74fd27e0f827fd27e7fd2807f57f9c7fd28177fd278fd28277fd27b7fd283f80f82fd280fd26df05fd284f9ef9ffa07fd2,0x74f05fd275fd2847f3dfd27600fcffd279b4fd27af807f82477fd2830fd285fd2727fd285fa17e1fd2877e0f537e0fd270fd273fa27447fa3fd28a7fd28b7f4c,0xfd274fa30fa0fd28afd275fa1f05fd00cfd28b7f4dfd276fa400fa4f44fcfc403f66fd278bce0b5bc1bc3bc13bc13c5fd279c5f540f81c5b3c5b4fd27af52fa4,0xfa5fa6f61fa5fa6f55fd27b8fd28ffd28f7fd290fd27cfd290f80c4b4c4f4e077fd290fa5]) c l4 n4
  have l5_2:=lSF2 r_d_5_2 261 r_x_4 (dH r_P 136 19 [0xfd291fd292fd27e7f45f82bdfa6f7bfd280fd293fd293fd281fd294fd2822fd01bf4ffd28bf3dfa4fa5fd28ffd290fd291fd292fd295fd2957bdfd295763fd01,0xca30e0fd296fd01dae163fd297fd01d0e014fd2980fd01dfd2960befa7f67fd2977fd01bf67fd298fa77fd29bf837fd29b7fa87b0b07fd29e7fd29f77b0fd2a0,0xf67f83fa8f84f85f85b0fa7fd01bf677fd29b7f83bdf85fa87fd29efd29ffd2a38fd2a3b2b264467f7a46fd020fd2a4fd2a5fd020fd2a6fd2a48fa91fd2a58fa,0x934fd2a80c45c4fd2a9]) c l4 n4
  have l5_3:=lSF2 r_d_5_3 261 r_x_4 (dH r_P 229 88 [0xfd022fd022fd2a6fd2a9fd022e1f68f4780c4c48c4f68c40f6918f86f47faa8c43b18fd2af0c4f87fd023fd023b2f3cc4c480faaf87fd2b140fd024fd2b2b2fd,0x2b30c4fd0243e0b2f693e04fab0fd025fd2b2fab4fd026facf14fd028fd2b9fd029fd029f86fd2affd0260f87f47fd2b3fd025fd02afac1611661608f6ab2b2f,0x6afd02bb0fd02bf88f6afd02cf68f6bf47f6bf86faafd2afb2b2f87f6afabb2b2fd025fd2bdfd02db2fad30befd2bd0fadfab0fd0258f6bfacf14fd2bffd2b9f,0xd2c01fd02e0e1fd2c1fd0251ca01ca1fae1faffd025fd2c4fae00100fd2c1fd0251a01a1fb01b1b10b1e0f89fd02500fd0250fb0fd2c10f5a00f5afae0f5afb0,0xb2faff89b2b2fd2c4fd030b2bc1bc16bc3bcf5afd2c8fd2c8b4e0b280880e0f05f05fd031b10f6cf6cfd032]) c l4 n4
  have l5_4:=lSF2 r_d_5_4 261 r_x_4 (dH r_P 203 71 [0xf15fd034b47f15fd2cd7fd2cebdfd2c87fd2cf0fd2cdfd035fd2ceb3b3774343bc3b0b03e1cdfd037b3f46fd037e1f8af8b80c5c58c5f8ac50518fd2d2f8bfd2,0xd38c53b18fd2d40c5f3ed8fd039c5c580fd2d3f3e1fd03afd2d60fd2d704fd2d8b3fb1fd2d6fd2d84fd03bfb2f14fd0287f57fd2ddfd03cfd03cfd2d2fd2d4fd,0x3b0f3ef8bfd2d7fb1fd03dfb263b2b03e163b0b03e10fb300fb30fb37fd03e7fd01bfd2dffd01bfd01b6b0e063e0b4b40b2fd0350fd035fd035f8afb3b3f8cf,0x8bf8cfd2d2b0fd2d3f15fd2d47f6cf3efd2d80f6cfb1fd2d6b3fd03fb3fd2d7fd2d8fd2e10fb1fd2e2fd2e2fd2e38f8cfb2fb4f6dfb4f144fd2e6fd2ddfd2e7f,0xd2e8b3fd2e1fd040fd2e3fd2e9f8dfd2e9fd2e2fb4f6dfd041fa1b1bdfa2b1fd2ebfa3a]) c l4 n4
  have l5_5:=lSF2 r_d_5_5 261 r_x_4 (dH r_P 121 20 [0xfd28ab1fd28bfd2ebfa4fd00cfd0420fb5fb6b3cdfd043fd2effb7fd043e1fd2f1f6e88c5c5fd2f1fd044f5bf6ef5cf5df5afd2f6fd2f7fb3fd2f8c1b4f5c0fd,0x2c8f8cf5dfb87f17fb8fd2fcf6ff8ef50f6ff51f8ff5cf8ef50f51f8ff5dfa6fd295f50fd047f85f6bfb6f5bfd302f90fd304c9fd049fb8fd2fc8fd04afd2f70,0xf5c7f5dfd305f17f6ff8ef50f51f8ffd302fd306f907fd304fd306fd305fb8b0b9fd305fd2fcf17fd3078fd04cfd307fd308fb9fbab47f707fd30cf70fd30cfd,0x320be8fd031f70fd04d]) c l4 n4
  have l5_6:=lSF2 r_d_5_6 261 r_x_4 (dH r_P 91 11 [0xfd30cfcdf17fd01bf67b2f91f6ad8fd04ec4c48b2fb9f91b4b4f5eb4f15f5efd025b2b2f1770f5c7f5dfd305b0f17fd311f17fd00dfd3116fd312f17fd312c97,0xfd050f70f6f0078fd30cf8e77fd313fd0507fd051bdf50fd0520fd0508fd0517fd053bdf51fd0547fcdf8ffd316fd27e7fd3177fd318f8200fbbfd31afd2e274,0xfd3160fd318]) c l4 n4
  have l5_7:=lSF2 r_d_5_7 261 r_x_4 (dH r_P 74 118 [0xfd31afd31bfcdfd302fbcfd31dbdf90c6fd304fbcf92fb8f71fb44fbcfd313f6d6f71fd294fd293fbdfd281fbefbe7fd306fd0547fd2e8fd2c0f17fbbf92f8df,0x17f71fd2fcfd31af71f72f720f2ef73f73fd325fd047fd057fd325f720f72f2ef73fd325f2efbfbdfbff74f93f74f93fbfbdfbffc0f74fc0f93fc0]) c l4 n4
  have l5_8:=lSF2 r_d_5_8 261 r_x_4 (dH r_P 86 21 [0xf2ef2e0f72b0f2ee0fbfbd8bdf74f73bd7fd0587fd059f93fd05abdfd32c7fd05bfc0fd32500fd05b7fd05880fd05b7fc1fd32cf2efc1f2efd296fd297f677f8,0x3fd2a0f84fd2a3fd2a6fd32ffd32ffa9fd2a9f68fd330f47fd330f69faaf870fd330fd2b3b2fd0258fd02af6af88fadfd2c0fd2c1fd33100fd331fae0faffd2c,0x40fd331fb0f89fd331f5a]) c l4 n4
  have l5_9:=lSF2 r_d_5_9 261 r_x_4 (dH r_P 72 3 [0xf6cfd05cf15fd2cdf8ab3f8bfd2d3f3eb3b3fd2d70fb1fb37fd2e1fd332fd2e2fd2e9fd332f8d27fd00cfd05d0fd333fb5fd2effd334fb7fd2f1b3f6ef5cf722,0x2fd2f6fd2f7fd2f82e4f17f2efd047f6ffd325fd057fd335fd336fd335f8ef73fd047fd336c9fd047f50fd04722f50fd047fd338fd057fd338c9fd335fd336fd,71]) c l4 n4
  have l5_10:=lSF2 r_d_5_10 261 r_x_4 (dH r_P 103 102 [0xfd338fd307fd308fb9fbaf70fc0fd04dbdfd339fd33afd339fd33afd339fd30cf74fd33a8fd0320be8fd032fd33bfd04dfd33b7fd33b2e3f17f2ef91fd025bdf,0xd05efd33cfd339fd335fd33d7fd05afd33afd336fd05ffd05f2e1fd060fd061fd340fd341fd062fd0637fd33cfd34087bdfd33dfd341bd8fd047bdfd06447bdf,0xd050fd05b88b4b4fd344fd345fd05efd05afd3447fd34578fd0587fd0518bdfab0fd3448fd051fd05880fd345b4fd05e8fd051]) c l4 n4
  have l5_11:=lSF2 r_d_5_11 261 r_x_4 (dH r_P 37 108 [0xfd0588b4fd05a0fd348b2b2fd349b2fd348fd34934fab0fd349fd065fd33bfd066fd338bdbd22bd7e1fd3177fd3182e5fbbfc12fd332]) c l4 n4
  have l5:=(LNa (LNa (LNa l5_0 (LNa l5_1 l5_2)) (LNa l5_3 (LNa l5_4 l5_5))) (LNa (LNa l5_6 (LNa l5_7 l5_8)) (LNa l5_9 (LNa l5_10 l5_11))))
  have n5:725=r_d_5.length:=by decide +kernel
  have l6_0:=lSF2 r_d_6_0 725 r_x_5 (dH r_P 731 4 [0xb2e02b22b22b400722b2e0022073404fd067f2d0f7a0e0414101c40e061f2d1140011f7a14101501f3c51f44f3cf5200f4404fd06800361b23e14363e0011633,0xf3d33b2f533e10f3df4c00f4d8f53f4c3044fd24e3f2d01e46f5411711001361e1311331e030e0141100f6114100f3d141e0fd0111f55f4e51f4531f7b134e01,0x4100440033440550b9f4f5b9f621b90e0f56fd0691e1c4fd06a100f531b91e2f551b9fd06a11f4685f3cc4c4b5fd06b0033fd069fd069fd06b5b15b1f4e5f4ff,0xd06bfd06bf57f7cf58fd069f59fd069fd06900637104fd0680b2011b5131e0b911b91e1fd06c1f57b3710710103044f630fd069f6610f450f46110e07300f640,0xfd06dfd06df9cfd06d070f657110f44b5fd06d3113fd06d00f62f7c010f61f7d10e2f7d1f9dfd06ef4c11af55110f4efd06e0fd06ef451e64f7b1e133133f4ff,0xd263300f62fd05df4d2f56f9dfd264770afd264f46f57007f7cf08f58b2b2f52b2b422b2fd013f59b2e0fd265b2fd2630700fd06d0fccf64bdbdfd06d77fd267,0x7fd2640fccf65b3e02b32b320722b3b40404b50c5f7e00343403c5c533083b03f7e004334003e045f7f030353fcefd26bc5fd26cf7f1003fce606b570fd26df9,0xe3e1c536003fd26d00633f9f3e26fd270fd070330e03fa0fd272fd273f9f0d2072f9efd2707fd2740b17fa0fd274b030040fd070b330e0f7efd26d03044fd275,0xfd070700304c002fd0737fd2764bd7bd9fd073bdfcfc07e0b67f9efd278209b6fd27900fd2760fd073fd073fd27afd073fd27b0fd2793370fd07300fd27c0f8,0xfd073fd0730fd27ef8203e0fd27c03f8007fd278808cdfd27e808b570f82fd2804fd281fd2824e3004fd283fd2844e1f9f5f3dfd27c00445fd2850fa1055fd2,0x87fa20e0433400343e0f8000345fa333fd28afd0705fd07000fd070fd28bfa4fd070fd07085f7fac5fd076fd076f53fd27e00fd07655fd285a5afa3fd076e1fa,24486]) c l5 n5
  have l6_1:=lSF2 r_d_6_1 725 r_x_5 (dH r_P 692 113 [0x3e1c5363f820e2633fa13e263fd28ffd290fd0700e03e1073363e3fd2873673730b2fa530b03004b30fd07001044fd2910fd070f8130fd28f0331100fd29204f,0xd077fd077fd293fd077fd294070fd2957330fcefa0033fd07700fa2fd077fd0770fa6fd27200fd281004ba4fd296004fd2820e0fd297fd29801fd283fa70fd27,0x301104fd2840e04ba40f67fd29b00fd297f67f83f4cfd285fa8fd298fa70fa100fd2870fa8300fa20fd29efa30fd26bb3fd28a07b30b3b3c2c2d20fd28bb3fd2,0x9eb3fd26cf4dfd2780b4b3fd017fa4b3e0f83b3fd29f07c200fa5fa870ac2fa60b17fd28ffd2a0d2072fd280fd2907fd2a0740fd077404ba0f84fd292bd4bdfd,0x777ba7f857fd2a3fd2a00f84fd295040e0f610e0fd283fd2840e0fd2a44e0fd2a5fd2a6440fa9fd2a80fd2a901170110e011c41e0a00fa9100f68fd07a1a1e1,0xf551fd285a1f471b1b1c48b1e000fd2a8b1e5f4eb1fa1b1fd07af69fd07a00600f3dfd287fd07a0f473f8604faa0fd07af66f45fa2141e4341fd2af1e3331e03,0x70fd07bae0c58ae0110e1f87fd07bae0b9ae0fa3aa33c533b133b1003b13f4f3e2fd07bfd2b1fd07b0e01f813fd2b204fd2b30fd07bf62b3e0fd07cb3f56b3e0,0xfd28bfa4b3fabfd07cb3b3f68b3f87b3fd2b5fd07ce1facfd2b7070b400fac0f53fa50af4707fd2b800aafd2b9fd2b7f46fa6f570f6a0b1f8800f6b00b1b1fd2,0xbd70f7cfd28ffadb2e0fd07db2fd2bfb2e0f58f59b2fd290fd07db2b2fd2c0b2f69b2fd2b1b4007f88fad1e14b510707b91e1b9fd07e1e0f6ab31170fd2c1fd0,0x7ffae0faf30e0c70fd07ffd07ffd081b50fb00370fd07f00f860fd2b2fd07ffd07f0fd2b8f6b0fd2c1074f890f5af64fd292fae77f89bd7fd2c8f9cfd2937e2f,0xd2c97e0f637e0fd291fd294f6c77faa7fd2b3fd2cb77fd2b9fd2bd77fadfd2b7faf00f5a9fd2c8f65fd2951e4b57013b91e1311331e03bce2b5bc1bc3b9bcbc1,0xbc3bc13bc13b392b29201482b0a2b0a29b17fd2ccb3092b27fd2cc92040fd2a40fd2cd7f7df67fa98cd0fa7fd2a88d8fd29bfd2a9b1fc2f05]) c l5 n5
  have l6_2:=lSF2 r_d_6_2 725 r_x_5 (dH r_P 588 17 [0xfd05dfd2cd7f9df83f68fd2ce00fd2cef4cfa8f47f080f693f86d2fd29ef87d2fd263fd2b10fd2b2d2b3b4fabb392d2b4fd29ffd2b5f1cd72f4dfacfd2cefd2c,0xf2c9c32fd264fd2b707fd2cf808cdfd2b88f6af8af2fd02f8af88808b570f6bf8bf8b2f30c32fd2a0fadfd05cb4fd2bfb2b492fd05cfd265fd2c0474ba0200fd,0x2c14bdbd7bd2fd07f27bd772fd2d27f8bfd2cf20c6b6faf4bd7bd9fd07fbdfd2d2c077b67fd2d3fd2d4209b6fb072f01f0d2fcc2f84f5abd74bdbd4bd9ba77ba,0xbd77fc2fd2d2774bd779fd267f85b3b3cdb39b39b39b39b39e1f3efd2d6070b400f3e8007080a8fd2d7fd2d680fd2d80e080b18fb170fb2b2b2d8b2f15b2f15b,0x29b29b2b4007fd2d8fb20474fd2db0fd2dc7b87fd2dbbd7fd2dd77f147b87b87fb37fd2df77fd2d7fb177fb2fd2d6090fd2dc9fd2ddbcbc6bc1bc3bc6bcbc13b,0xc13f3efd2d6fd2d8fb270fd2dc00343603fd01df8c33053b034006336b0b03e0b044343403404343003304404e1344305fd01d0fd01dfd2e10fd01dfd2e20533,0xb0fd2e33e2f8c36003b0006336b0b0303b0e000fb4fd08cab0b0afd2e1b0b08b000b0e53e1fd2e236390e263e163f6dfd2e6fd08c003e10733633633b2b03010,0xbf6fd2e70fd08cfd2e3f6d033110fd2e8b0b0fd2e9b0f8d0fd2eb330b0b0033b00b0b00b0b3e0fd08eb3fd042b3fb4b3fd2ecfd08eb3fd08ee1fb5fb6070b400,0xfb508b007b000cab0fd2effb6b06fb700900bebefd2f170f6df6eb2e0fd08fb2f15b2f15b2fd2e6fd08fb2b4007fb7f6e1e146107076161e06b3117044f5b093,0x4074f5c0f5dfd2e8]) c l5 n5
  have l6_3:=lSF2 r_d_6_3 725 r_x_5 (dH r_P 1192 111 [0xf5b77f5cbd7fd2f6fd2e97e2fd2f77b87e0fd2e7f8dfd2f87fd2f977fd2effd2f177f6efb6900f5d9fd2f6fd2ebbce0b0bc1bc3b0bcbc13bc13e24343e001143,0x343e1b2fb833a11a00fd2fbc41e0a011fb8a181e2a1a1a188b1b10533c4c4b188b1b15b1565b16c4e1fd2fcc400734040c403040044f6f0c400440f7a1416464,0xf8ef504e2fd090f51f8ffd0900c40c4fd3020f2d1e064e206c4c46608610f901144341614fd091fd304661c4c41c488c48e0c4c4fd305c4e01981a91e2f511fd,0x304b0911989898fd3061fd3071b1988b19b15b1f3c6f8fb16c4e198986868c48c486fd308fb96c4fbac4e18e0660f701664640c46c40686fd092fd3066e0f661,0xe06611b01e0011b01b011411fd308fd00c01810fd00c1c4161e1f6610fd30cfd30dfd30ef2df9114f66f664e0fd310f66fd311fd09308c4fd312c4c406611f66,0xf660f44f66f66fd094fd307fb9fd09361161e0501141144116fd31301c4c411081e061611661e061e26181e0361e0331e181fd31491e290118b9191e03e26053,0xe08863833fd315fd3169381e561331131b0144fd31789fd315fd0953b011b9b8fd318fd095fbb31e2b91e09e0fd2fbfd305cd9b3b39fd314fd042fd31a9e3fd3,0x1bfbc80c4c48c4fd31bfd306801c40181a8fd31dfbcfd30711fd3083f928c4535b18f710c4fb9fd3156fbdf15e0fd2fcfbaf159f15b2e0f15fd31699b2b2f159,0xc4c480f92fbd30b9b8fbe0fc33f9111034c7fd3230f73fd32511b9404fbffd02df74f91b9b9fbeb8fd323fbf4fd097f93fd310fd318fc0b8e0f6ffd311f14d57,0x7b8fd317fd32afd32bfd32cfd099fd099fd31df71fd0970fbdfbcfc3fd04af73f74fd04af93fd312fbbfd32dfc11131b96fc0fd09afd32d1e761e2fd31361bcb,0xc316161e0661600bf141105115fd32f0e041f9111bf1101bf1e0fd3305fd33111441440441040e0114141404404114e205105fd33205fd333055fd3341f91100,0x1b90e0fd335fc31e1fd32ffd09b100fd04a1b9100fd09b1fd336110e0fd335fc31e1fd332fd09c10081b9100fd09c1fd3371b15fd330b1fd333fd09dfd09d003,0x3fd33888fc3fc3fd09d500fd09dfd09d33fd339fc3fd33afc3fc300fd334371fc30b2fd337113fd331b2fd33607116377363e11e27071e16fd33b1e031e36133,0xb3e0fd09eb3fd335b39b399fd09eb3fd09ee1fd33cfd33d070b400fd33c08fd33707b00cacafd33efd33df0500f058f05f05b488b48b4fd09f3b400f0580f050,0x8f050f05030308f058f053f05833fd09ffd0313fd0a0fd342fd34300fd0a10be6fd34470fd031fd345b2e0fd0a2b2e0fd0348b2e0fd339fd33ab29fd0a2b2b40,0x7fd343fd3451e14b81e00707b91b81e0fd342b33170fd347b0fd3480fd3493fd34774fd34a0fd34bfd3487fd34abd7fd34c7e0fd34d7e0fbe7b8fd34e7fd34f,0x77fd33efd34477fd350fd345fd33dfd3490fd34b9fd34cbce26bce21fd33bbc36bcbc13bc13e2434303143e1433b2b93e1ac5c5a00fd351c588ae0b905a88aab,0xa5a5a5aa33b13b130303b1383b13b13e2c53c53fd352c50e0140044fd3530c530043343e11343fd35433434b0b003830c53c53343e1033]) c l5 n5
  have l6_4:=lSF2 r_d_6_4 725 r_x_5 (dH r_P 850 110 [0x3e04340c53034330343e1433b9b93e1ac5c5ac588c58e0c5c5fd355c5e0a988a9ab0ab9a5af7fb098b0989898fd356b0fd357b0b193839b13b13e2c53c539898,0x3863c58c583fd358fd3593c5fd35ac5e18e06303e34630c53c50383fd0a3fd3563e0f8133b03e0b0b0334043b0e04b04b0b0fd358fd0a40b08c50c5b0c5b03b0,0x3e0f81b04fd35b350fd35c44f81f814e0fd35df81fd35efd0a508c5fd35fc5c5033b0b0f81f81330fcef81f81fd0a6fd357fd359fd0a53b0b03033fd3603e043,0x344336fd36103c5c533083b03363b0b03e1b0300b098e0fd3629aab0e1880b0e2fd363b0b00e0fd3629aab0e1880b0e2fd364b0b1b199fd03e933030e0959e13,0x3fd3669fd367990073390fd0a7fd364b036fd368fd0a7fd36303b0363363e4b03e26fd3693e16b0e063e09e0fd351fd355cd99fd362b3b39fd0a8fd0a899b3b3,0x9e1fd36cfd36d80c5c58c5fd36cfd35680fd364c5015a8fd36efd36dfd357b0fd358b3fd0a1fd36f8c5fd3423b18fd3700c5fd35903fd3719e0fd352fd35ad89,0xf1550b20f1599fd366fd367b2b29e1c5c580fd36ffd37101b9b8fd372b3fd3733fd35c114c7fd3740fd375fd35b3b904fd376fd03ffd377fd35cfd378fd372fd,0x374fd3764fd032fd379b0fd35dfd37ab8e0fd353fd35ef14d5b8e0f5b77fd37bfd37c77fd37dfd0a9b8b0fd0a9fd36efd370fd032b0b00fd37efd371fd36dfd3,0x73fd375fd3779fd379fd35ffd37ffd3803113fd3786fd37afd0aafd37f3e463e363e2fd361363e2b0fd369bcbc63b0b03e108b39fd38100fd3810b2f157b8fd2,0xa547447bdfd3827e0fd2a67e24747e04e074747fd3837447fd384fd3857fd38670fa9a08afd38480fd2a8b108b1fd385807fd2a9b10b1b1fd382b1f05700fd38,0x708a9b3fd386fd38770f68fd38800fd388f47b2e0b1b2b1b2b1b2b1b1b2b20079b20f69b87d67faa608fd3890080b1706fd38ab3e0ab3ab3ab3aab307b30aab3,0x90b2907fd389fd38a7b8d67bcbcfd2afbce24bc1bc34bc1bc3bcbc13bc139b3f879b2fd2b1b87fd2b3b3e0fd0acb3fd042b39b39fd0acb3fd0ace1fd38cfd38d,0x70b49e0fd38efd38fcd9fd042b39b3e09e5fd390fd39188c5c5b399b3b4fd2b5b39fd33cfd36cc1f24fd393facf3ed7f1cfd394fd395fb5fd31bfd38cfd390f,0x1cf1cfd381fd388f1ce1fd393c9fd396c1f24fd0449b3b3fd398c9fd39907fd33dfd36dfd393fd39a0fd39bfd39cfd39dfd39ec9c9fd39fc9fd3a0fd393f1cb4,0xb3fd2b7fd2d6c3c9fb6fbcfd38dfd391c9e1fd0aefd39a9b3b3fd3a2c9fd3a3f1c0fd39a00fd3948fd337b08fd04afd395fd3a40fd3641]) c l5 n5
  have l6_5:=lSF2 r_d_6_5 725 r_x_5 (dH r_P 633 111 [0xfd3a5fd3a600fd393b3f24fd3a7900fd3a8a8fd3a9fd39b0780cacafd3aafd39c07fd3a80afd0affd3abfd39df010aca0afd3acfd3a5fd39e0a00fd398f01ae1,0xcaacaae2fd3a5b9d67fd3a9fd3aafd3abfd3ac8fd3a6fd39fc6d677d6fd399fd3a0d6d6fd2b9fd2d7fd3aa88fd0b0fd2effd31dfd33efd36efd3adfd3aefd3af,0xf25fd3a6fd3b000f1c08fd3a7b9fd3b0fd3b1fd39ab007b301e0b01e0b0b01b01e0db1fd3a2fd0b31e0a1e0aa1a1bcbcfd3a3fd0b41e2b01e0b0b01e0b011fd3,0xb1800b18d670f306370073e06363363e0fd3b3f24b28fd3b400fd3b50fd3b6890fd3b70fb7f92b29c1f24fd3b7f88fd2d8d0f2ffd3b8fd3b9fd343fd36ffd3b4,0xfd3b6f2ff2ff24fd044c1fd3bbf30fd3b70fd3bdb18fd3be090fd3bf80bebefd3c070fd031fd3c2fd3bd0b1fd0b5fd3c370fd3c4b1be0b1fd3c50f01fd3c6b1e,0x1beb1beb1beb1e10fd3c7f0100fd3befd3c0fd3c3fd3c587d6fd3c8fd2bdfb1fd3c088fd0b6fd2f1f71fd344fd370d6d6fd3c9fd3cad6c6fd3cbd67708f2f00f,0xd3b36fd3cc9b2b2fd3c79fd3cb70f6efbd0fd3b7fd3ccfd3bffd3c2fd3c4fd3c6f30fd3c8b2b4fd3b7f2ffadfb2c3c3fd3cefd3cffd345fd371f30f30fd0b7fd,0x3cc3e06363e0663fd3d0fd0b33db3e26363e0663e0fd3d1fd0b4bcbc9b2b2fd3d09fd3d10f2ffd3ccb2e0fd0b8b2f15b299b2fd2e6fd0b8b2b4007fd3b8fd3ce,0xf15e0fd3d2fd3d3f159b2b2f15f5ef5ef15fd31699f159c4c48b2fd3b9fd3cfb2f15b49b2fd2c03e063fc33b483363b200763e34633939b2383fd0b9fd3a43e0,0xb833b03e0633f096d670f30fd3d9f2404f360fd3a57b8d67fd3a6fd044fd3db06fd3dc70fd393fd3dbfd3dc047744fd3dd7b4361b0f17fd3a7fd3b3f171b0fd3,0xd9f17f17b011b9b0fd3def17fd3df1e0b011b01e0f24fd3e0fd3e136f17f17fd3e0633fd3e26fd3e3f17fd3e43e063363e007b301e0b01e0c5b01b011b01e3b0,0x1b011411fd3b5fd0bc81811fd04c19161e1b8107b011b9b0d6c9b07b8fd0497d6b0fd0497fd3b7001e0613116133113174c7fd3e60fd3e7]) c l5 n5
  have l6_6:=lSF2 r_d_6_6 725 r_x_5 (dH r_P 697 28 [0xc7e0b50c70370c70e0c7c70fd3a8fd3bd0e04fd3e8fd050fd3e97fd3e6fd3e84fd051fd3ea6b0fd3ebb8744f14b8b8f5bb87b8fd3ecfd3edfd3eefd0bd6b8f,0xd0bdfd3a9fd3befd0516b0b0600fd3bffd39b0fd3e7fd3e99fd3ea07044fd3eb093047befd3ef0fd3f0b87fd3efbd7fd3f17e0f147e0fbe7b8fd3f27fd3f377f,0xd3aafd3c077fd0befd3c2fd39c90fd3f0f20fd3f1b4080b4e1b2b4b30e0f200fc30c5f200f20f204074de0f014774bd77fd3f7b87debd90f01c6fd3f7fd3e67d,0xebd7fd3f87e2fd0c17fd3237fd374fd0547e0fd3fa77fd3abfd3c377f36fd3c4fd39dfd3e70f01f94fd3f8b40b40f36b4e0b2b4b30e0f940f730fd375f940f94,0xf947b8f89fd2dbd67709f5afd2dcfd3e8fd3ef74fd053fd3fbfd3fcfd3fdfd3ef44fd0c3f5cfbffd34afd376fd0547fd3fefd0c4fd3fffd0c4fd0c4fd3acfd3c,0x5fd05300fd3c6fd39efd3e9fd3f00f01fd3fbfd3dbfd0c5fd0c50e0f01fd0c5fd0c5fd3c7fd0c5fd398fd400fd401f0df01f5df74fd34bfd377f01e1fd3dbfd4,0x2fd2c174fd3fc0fd400fd403fd292004fd3fdfd0c6fd4014be04fd3fe0f01fd404fd402fd405fd3787c6fd3c8fd39ffd3eafd3f1fd3f8fd3fbc6fd3dcd6e1c6,0xc68d6fd3cbd6fd399fd3a0fd2c8fd2ddfd3f199f75fd2f6f93fd34cfd379fd406fd407fd408f28fd3dcfd409fd3ecfd3f2f0b4fd054fd406fd40bdefd3ed7bd7,0xfd407fd3eefd3f3fd3fafd3ffc67d6fd40d6c6fd408fd40bfd40eb0fd0cafc0fd40f6fd409fd410fd37a7f14f6cfb3d67fd411f487fd412f14fd3f244f14fd2f,0x8fd32afd34efd37b77fd413fd054fd414fd415fd416fd054fd417de44fd054fd3adfd3c9fd054b87fd0547e0fd0547e2fd0287fd32b7fd37cfd41877fd3aefd3,0xca7fd2cbfd2dffd3f399fd0ccd6d6fd2f9fd32cfd34ffd37dfd416fd418d6d677fd419d6d6fd41a7f14fd417d67b0fd3afb87d676b0b877fd41bc6fd3ddd67b0,0xfd3b0fd0ca0f1c0fd04af2f009fd41cfd3ccfd41dfd32dfd41efd39afd41ffd402fd409fd420fd37f41144fd41bdbfd0b36bcbcb96fd3ddbcfd0b436fd0cdfd3,0xb11b011b9b0fd40ef17fd41dfc1633fd4046fd40ff17fd41ffd410fd380633fd4056fd410fd0cdfd420113e063e163e01e26701361e0331e0311bc116bc11361,0xe0331e03bce06bc1bc36bcbc13bc131e061e03617007bce26bc1bc36bcbc13bc131e061e036170071e261e036bc1133131e061e0361e0331e261e0361bc13bc1,0x3b966446b06e0bcbc4433b0b06e1]) c l5 n5
  have l6_7:=lSF2 r_d_6_7 725 r_x_5 (dH r_P 376 63 [0xbce06bce06bc1bc3bc13bc139b3fd42100fd42109b2fd422708ca08a08be08b107b1be0b1b1f05700fd423fd422fd42370fd42400fd424b1b2b20070fd42500b,0x170fd426ab307b309b309b207fd425fd4269b3b4f1dfc4fd427f1cf1cfd421fd424fd427c3fd428f1dfc4fd044fd429cd9b3b3fd42a07fd427fd42b0fd42cc3f,0xd42dfd42efd42ffd430fd427d7b4b3c9c9fd0d0fd42bfd431cd9b3b3fd432d70fd42bfd43300fd427b3fc4fd434c3bd8fd435cafd436cafd42ccacabdbdfd429,0xc3ca88ca90fd43580fd437afd42d07cafd0b080cafd42e07fd436fd0d1fd4370afd42ff0d0caaaca0fd433fd4300a00fd42af0daafd433b9fd434b9fd42b07b3,0xb01e0f1d1fd431f1db01e0f761fd432fd0d3a1700763e0fd438fc4b2fd4390fd43a0f1dfc4fd43af2ff2fd0d0fc4fd044f1dfd43bc3fd43a8fd43cbefd43dbe,0xfd439bdc3fd43ebe88bee0fd439f18fd43fc3bdbdfd43c80fd440b109fd441befd0b680be70fd442fd43db5fd4400b170f95beb1b1be00f0dfd444b1e00fd445,0xf0d00fd438f18fd446fd43fd89b2b2fd445700fd43afd446fd43ec3fd441fd442f95fd444b2b4fd43ad0c3f30fd0d5fd44663e0fd447f1d3f1d63fd448fd0d33,0xf76fd447d89b2b2fd4480d0fd4469b2b4fd449fc4fd0d60fd433fd044fd44b0]) c l5 n5
  have l6_8:=lSF2 r_d_6_8 725 r_x_5 (dH r_P 453 123 [0xfd427fd44b0be447747b4f2efd434fd438f2efd449f2ef2efd44cb0b011b9f2efd44db01e0fc4fd44ef2ef2efd44ef186633fd44ff2efd45063e0fd439bdc3b,0xfd451bdfd43a0fd45104bdfd452fd453fd058fd4546b0be44bdfd0d7fd455b8b8fd0d7fd435fd43cfd0586b0b067c0bdbebdfd4567fd452bdbebdfd457fd0d8,0xbde1fd458bde0fd436fd43dbd4fd453bebdfd059fd459bdfd0d9fd43efd42c9fd454fd456fd457fd459fd451c3fd0da8c3e2fd43fc3fd429f20c69fd456fd451,0xfd45ac3bd9fd455befd458befd45bb0fd45afd452c7740fd45cc7e10c70e0fd437fd4400fd453400fd05bfd45d00fd441fd42dfd45490fd45cfd45dbefd0c347,0xfd45e7fd0dbfd442fd42efd456f7590fd45eb4e0080b4b4b2b4b3f750bd74bdbd4bdfd460be44070f0dfd460990f0d7fd0d6f95fd42ffd457fd0dcfd45c0f0d,0xb4e00b40fd0d6b4b2b4b3f940700fd444fd430fd459f0dfd45dfd45e0fd44bfd0ddf0dfd0ddfd0dd0e0fd0ddfd445fd0ddfd42af01f01fd44bfd462be44be00f,0xdfd463fd462fd464fd446fd465fd45afd466fd42bfd467fd462be6611befd0def1dbe44114f76fd0d3fd45bb0b011b9f2efd465f186633fd463f2efd46761e2,0x331e0361e2331161e23361e2331e0361700761700761e03e06f8c33fd01ca30e0fd468fd0dfaafd2e1aa36fd2e233fd469fd0df0e01404b50fd0dffd2e311660,0x6066002b3b3fd4680fb40bef6dfd46ab2b2fd469072f08fd2e6fd46a0fd46bfd2e8fd46cfd46a0fd46bfd2eb008230820022b02302200b3b3fd46dfd2ec]) c l5 n5
  have l6_9:=lSF2 r_d_6_9 725 r_x_5 (dH r_P 380 41 [0xf1cd7fb5c9c3fb6f2fd0fb7f08f30c32fd46af6e7f01f0d2fd46bf5d4774bd779b000108610e022862200b2992e7b4b3992e1b3e02b32b32e0b3b48807b30b3b,0x3220b400fd46e8fb82fd46efd2fbb2fd2fcb2fd46ff5118f198fd4701f8fbe8fd0678fd302fd4703404fd0670c4f905c4fd471fd304fd46ffd4719fd022fd305,0xfd0229fd472fd47380c4c48c4fd472fd306c40fd4741818f19fd473fd307fd308fd4758c43b18be8fd0670c4fb9fd476b2f529fd023fbafd0239c4c480fd475f,0xd476f7004fd06740c73fd0e1b5b2fd477fd30c0c4fd30d3e0b5fd30e33b2fd4743e0404ba0fd0e2f91304beb80fd479f660fd476fd473fd477fd0e29fd4799fd,0xe3fd3122fd314c9cd088fd315fd47a2fd3169d80b22b2fd47afd47bfd47a99fbb2fd31ac9cdf77fd472fd31bf96fd473fbcfd0e6fd475f92b2b2f49fd4762fd,0x47afbdb2b200fd0e2fc380fd4799fd0e8b20fd47cf7330c70bec70fd47cfd32500fd0e2f74fd47dfd32d1fd0e9fc1b2b2b4022b2e00070e0fd0e2100fd47efd0,0xe2011cafd32f11fd47f1e00befd480fd0e2fd330fd481fd47f0fd3310100fd47efd0e2011afd33211fd48210b1e2fd333b1b1fd483fd0e200fd334fd0e20fd48,0x2b3b3fd47e207fd335fd48400fd484fd47f0fd336]) c l5 n5
  have l6_10:=lSF2 r_d_6_10 725 r_x_5 (dH r_P 391 82 [0x1e7330fd484fd4820fd337008b2b2fd480fd338b2b2fd483b20fd3392b22b2b2fd481b2b422b2e0fd030fd33ab2b22b22b2f1cd722fd484fd33c9fd0eac9c3fd,0x33d00fd0a0f050e0b100fd342fd485f2fd0fd485fd34370f0500f05f05b5fd031f08f30c3fd345b2b2fd05cb4fd0348b24fd3474ba027f082fd349c6b6fd4887,0xf01f0dfd34bb074bd77907900fd4889fd0ea2fd3508fd489b32fd489b3fd351b3fd352b3fd26c9fd037fd355fd0379fd48afd48b80c5c58c5fd48afd356c5051,0x858f19fd48bfd357fd358fd48c8c53b1838b50c5fd359fd48d9fd039fd35afd0399c5c580fd48cfd48d1c70fd0e1b50fd48efd35b0414bab3fd48ffd35c0fd48,0xdfd48bfd48efd48f9fd0eb9fd0e3fd35f36fd36033b2b03e1992e2c9cd207fd362fd49000fd4900fd3630fd4900fd36429d870fd36622f0829fd0ecb2b422fd2,0xcc99fd01bfd367fd01b92e1f77fd48ab32fd490fd36cb3b3f96fd48bfd36dfd0e6fd48cf08fd36ffd485f49fd48dfd3710fd48500fd48ffd373b3fd0edb30fd4,0x8efd375fd4910cefd48ffd377fd492fd492fd378079b3b3fd4919fd0e32fd37efd493fd494fd493fd492fd37f3fd0effd3801e041e04241122f0fb170f497007,0x3e0b1337f490a0022aa22b1e0022001e13e1223220b1fd49720b22b2fd4974fd0f1414bafd0f2fd498]) c l5 n5
  have l6_11:=lSF2 r_d_6_11 725 r_x_5 (dH r_P 238 45 [0xbafd0f3fd499fd497fd49822b32e1fd0f4fd381fd4212e7fd49bfd0f4f77b3f7700f7700fd0f4b22fd49700fd0f500fd498fd0f600f77033b2007e6272727247,0x2270e2b48b40b4b4b20b3b4b1b12b1002b122f052fd2cdf96fd386fd4222edb3b4fd387fd4232e2f772e1fd2cef77fd388fd4242e3b9243e80e0f49fd389fd42,0x52e3002e1aa2202fd49f202207fd4a000fd4a0200fd4a0202702e0fd49fb2b422fd38afd4262e1b32fd4a02b3b170f49f490e0fd0e6fd0e60020fd4a327fd0f7,0xb37027720fd0e60fd4a50fd4a6fd0f8fd4a3b307b3fd4a5fd4a6f042b3b3fd05d7fd042fd0fa0f1cd72fd4a8fd38cc9c3fd38db4b3fd38efd4a9fd4aa9fd043f,0xd38ffd0439fd4abfd4ac88c5c5f77fd4ab2fd044fd390]) c l5 n5
  have l6_12:=lSF2 r_d_6_12 725 r_x_5 (dH r_P 476 97 [0xf96fd4acfd3912fd0442e3fd4adfd4ae2e3fd393fd42722f1cd7fd484fd4affd394f77fd4b0fd490fd4b1fd395fd4a0fd4b22e8fd396fd428fd49b2e09e02902,0xfd0fb228022b3e3fd0472e0070b4270f96fd4ad0fd398fd42a2f960ce22fd4ae2e1f3602e2f1a2ebfd39afd42bfd4b5fd4b6fd39bfd42dc9c32fd4b52fd0fbfd,0x4b72e5fd4b8fd4b922fd4b5fd4bac9c3fd39cfd42e2fd4b52e2fd047fd4bb22b4b3fd4bcfd4bd2e0fd4b6fd4b72e0f962e0fd057fd4be22b4b3fd39dfd42f22f,0x96fd4ad2e0f962e1fd4ae22fd39efd4302e4c92e1c9fd4bf2e2fd4bafd4bb2fd0fdfd4be2e0c92e1fd4c0c32299228822b3b322070b4fd3a2fd4322e389fd4b0,0xfd3a40fd4adc22e0f362022fd4ae22fd3a5fd43322b3fd0fe2b32e7f1a22fd3a7fd4348207fd4b58f19cafd0b007fd4b6fd3a8fd437fd0affd0d1202c20022fd,0x4b722fd4c1fd4c2ae12e1aa2298cafd4c1afd3a9fd4b898fd435fd0b0fd4c2afd4b9c22fd4bad68fd4c4fd0b0ca2020022caca22ca22cabdbd22cacac22c2277,0x22fd4bb22fd3aafd0b0220780cacafd3aafd4bc07cafd0b0f190cafd4bd2c22c2bdbd22fd0affd4c52c2c227722fd4be22fd4c6fd0d1ae1fcdfcd22aa22c22c2,0x2e2aa227700a0b2007a002c2b92e7b92e0b9b99bdca88cafd4c5afd4bf978fd4c4fd4c6a8d6fd4c063326b523e02e6b2fd3b3fd43822f1a2e0b33e0263326b52,0x23e02f2fd0fd3b4fd3b5fd4c789fd0e6fd4c7fd3b6fd4c82e8fd3b7fd43a22f2fd0fd4c9fd3b8fd0e6fd4cafd4cbfd3b9]) c l5 n5
  have l6_13:=lSF2 r_d_6_13 725 r_x_5 (dH r_P 476 1 [0xfd4ccfd0f42e7fd3bbfd43bfd4c82e08fd0ec28befd0b670fd4cefd3bdfd440fd0b5b570fd4cffd4cefd4cffd3bffd441f30c3fd4d0fd4d102fd0ff2e0fd4d22,0x200b1e32e1f052befd4d0b1fd3be89fd100fd4d3fd43cfd0b6fd4d1b189fd4d52fd4ce2fd101fd4d22e5fd4d3fd4d5229902f0822fd101228022d682fd102fd4,0xd6fd0b670800be8fd102fd031fd4cef30c3fd3c2fd442bebe2be202200bebe2bebe2e2bdbdfd3c0fd0b62fd4d72fd0b6227780bebefd3c070fd4d8fd4d9befd0,0xb6fd0ec0be70fd4da7080bebefd4d7fd4d82fd4ce2e1b2b422fd4d9fd4da22b2e3b400722fd0b5fd4dbfd1032fd0b52e0fd4dc22bdbdfd4ddb5e222772fd4cff,0xd4d22e0f492fd04dfd4dc22b2b422fd3c4f9522f49b1e32e1f05fcdb1b12f312f312e102b107b1f312e0f492e3fd3c6fd4442207f4920b10fd4deb10e0700b3f,0xd3c7fd445202fd49f2e0022be88befd4dbb1bd9fd4df2e0fd105fd4dc2e0c32e1f30fd4df228fd4d6fd4ddb18d679fd4e02e2c32e1fd4e0c32e1f1a2ebfd3ccf,0xd446f082f30c32fd46afd3ceb2b4f49fd4e22fd47afd3cfb2b42fd4973e123223233223233223e1992288223322323322323e122bcbc33b200733b2b2b400722,0x3e02e0323e122bcbc33b20073e1223233223233223e1fd3d0fd4482e333223e3223bc33b2b4fd3d29fd04efd3d3fd04e9c4c48b2fd4cafd4e233fd0e2b20fc3b,2]) c l5 n5
  have l6_14:=lSF2 r_d_6_14 725 r_x_5 (dH r_P 481 24 [0x270f492e5fd3d9fd44922f1a2263326b5223e123e2b200707f36fd0d62022b100fd4ad2e0fd4e42e1f3622fd4aefd3dbfd44b2263326b5223e3b200733223311,0x2e3b0e02e1112e21e521212e11e322112e1b9b92b92e4b022b0e02e5b022b0b02c22ebf1a2e3fd3dffd44dfd0fe2e7f1a22fd3e0fd44e332262e06e4332e23e5,0x23232b5223e42f1722332e1fd3e2fd44f2c22262e0b56226e322b52662266b5e12e7f1a2e5fd3e4fd4507e1277227b4080b4e1b2b4b300b400b4e1b2b4b3004b,0xa2c2befd0c30287fd4cefd4b59fd0e3f20f757fd106fd4cffd4b6fd3e7fd45cf94fd0dc00fd3e9fd45df01f0dc7c7c22c22c22e2c7c7c22c222c22e10e02fd10,0x7fd1062e1fd4d222fd4b7fd4e5fd4e6bd4fd3e6fd061fd4e5fd45274fd063fd4e6fd108c7e2fd4e7c7bdc7e0fd108fd108c7e1fd109fd4c1fd4d0fd061c7e3fd,0x81fd081fd10afd4c2fd4d1fd063002fd10b2e3c7c7fd0e1c702fd4e7002fd10cfd10c2fd4e8fd05f2e3fd4eafd4eb2e1bec7fd3e8fd05efd4eafd453fd0c3c7,0xfd05afd4eb8fd100fd4edfd4d3fd4b8f20fd4e5fd4eafd3ea8fd4effd10dfd4d5fd4b9fd454f75fd4e6fd4eb0fd10efd4f1fd07fbdfd1084fd3eb89fd4f1fd07,0x74bdbe7bdf20bdfd4e74f5b896b0b0bd47bd9bd47d57d5f147f147e1d5d57b40800b4b40b2b30e0212e3b0e02e0632262e06e3c7c7020e0220de42c2fd4f5fd0,0xc3fd1067f01f0dfd3f0fd45e]) c l5 n5
  have l6_15:=lSF2 r_d_6_15 725 r_x_5 (dH r_P 608 87 [0x87c6c3f20fd4f7bd74bdbebdfd4f7fd10fbdfd4bad69fd4f8f7547fd4f5bd77fd4f87e0b87e0b874b877fd4c4fd4d670708800fd1068fd10ffd0befd0dbbde42,0xbd22bd7e3277227b40fd05fb40fd110b4e0b2b4b30027fd1067fd3effd0c32c22c22c22e2fd4fbfd1060e02e3fd4fdfd4fe2247befd3ef0fd4fdbefd0c3ba70f,0xd4fe2fd4ff82e0f20fd1112e1f20fd4562e0fd500fd10f2e0f75fd1122e1fd4bbfd3f1f75227e12772277fd50172fbe8070fd4fbfd4fffd500fd502fd503b480,0x220fd05f02fd106fd106228e02fd10ffd10f2e1fd113fd0d92e17fd502fd4d9fd4bc90fd4fdf20fd3f17fd503fd4dafd4bdfd456f75fd0e30fd4fe0b40e3880,0xfd114fd115080fd5060208b4b40b2b30b400b4b488b488b480808b488080fd0f5020fd0f70208e52e1b4080b4e1b2b4b30e0f200fd50709f200f20f20b4e00f,0xd1150b4b4b2b4b3f200b2fd506b20fd508fd50730b9b8fbe0fd5073fd5091134befd5010fd508fd5092112e21e56332e23e5b400b4e1b2b4b300220e02e3f01f,0xd2e2fd116fd1172f94fd11822fd4dc22f94fd50abd7c7bd4bdfd50ac7bde1fd4c5fd4dbbd2e0fd119fd11a2fd0dcfd11b2e1fd4befd50cfd0dcc774bd77fd50,0xc7e0b57c77b5c77e1fd4c6fd4dd7b2e52fd04db400722b3e5fd0572e0070b42112e21e323322b5223e3bdfd11a7fd117fd50e2f172e0fd50ffd11b2f01fd11a2,0xe1f01fd5112e1be44bebdfd065fd5112e0fd512fd1182f0dfd1172e1fd515f0d224fd4f574defd066fd515fd4e80720fd50ffd512fd4e4720fd05f0070077022,0xfd11bfd11b22fd118fd1182b22b3002e17070e020fd11cfd11dfd11dfd11cb270e1b37fd4de002fd4e4fd516fd5177f01f0d2fd5182f84fd40007f01f0d00fd4,0x1fd4deb2fd49800fd49f22fd5192e0fd5162e9fd402fd4622fd4924074ba0fd518fd4032212e2b9b92b922]) c l5 n5
  have l6_16:=lSF2 r_d_6_16 725 r_x_5 (dH r_P 324 24 [0x2232e2fd404fd4632c222bdfd4dffd4bfc399fd4f7fd50afd511992fd1059292e08bd22c99c92c92e08bd2e7b0e02e062e06b5226e3bd28e02bdfd11222bdfd1,0x1bbd2fd117fd11728bdc62e57fd4e0fd4c09fd4f8fd50cfd515c6d62e5b0b02c22e1b526b52266b5e12ef00fd41cfd4642fd47d2e7f1a2e3fd41dfd4652e4fd5,0xefd5192e9fd41efd4662fd4942e7f1a2e3fd41ffd46763326b5223e163326b5223e363326b5223e163326b5223e163326b5223e163326b5223e163326b5223e,0x163326b522113e363326b522113e363326b522113e31e061e0361e0331e0361e0331e036bcbc13bc13bce06bc1bc36bcbc13bc1e061e0361700761700761e033,0x11bce06bc1bc36bcbc13bc13]) c l5 n5
  have l6:=(LNa (LNa (LNa (LNa l6_0 l6_1) (LNa l6_2 l6_3)) (LNa (LNa l6_4 l6_5) (LNa l6_6 l6_7))) (LNa (LNa (LNa l6_8 l6_9) (LNa l6_10 l6_11)) (LNa (LNa l6_12 l6_13) (LNa l6_14 (LNa l6_15 l6_16)))))
  have n6:1056=r_d_6.length:=by decide +kernel
  have l7_0:=lSF2 r_d_7_0 1056 r_x_6 (dH r_P 2285 27 [0x4e424e02cc004e302502e2002e15502020258082e2b1e0080b58b58002e1f2d22322322f7ab42b4c120072070e0204220702733110e020202203113e07373373,0x73463b227b43c17303e10300371331e072040070070720b524e02b5c0070020c170073110e02020220110e0110414101c40e061f3c10011f44114f52110e0150,0x1f3d51f53004fd11f003611f4cb273373377334343673b4c13370301136f4d3e0fd24e33b2f543e11171711717b5114112b3717b411017101340044ba3f3c11f,0x61072040070e0707204b524e02b5c0700733110e02207114117117071e144116c071b4c1117071e1001316f551e2311331e03140501f524bbfd121fd121141fd,0x1210150e1f4cf4d1f611f554fd12104050e1140514f4e04054f4500450f48fd12111fd1214fd1214fd121400551005f7b05f4f055f621f56f46f5710e01100f7,0xc10e1fd24e114f4e11001151f58f5951f6331f641341410e33344f45440e0550b9f9c5b9f65b41001b90e0f7dfd12201101100119cd18100f541211fd06af7b1,0x1001e1f581b91f9d08808500f3db19b588b5003223fd122b4b4fd1225fd06bf4f5500b15b1f595f9cfd263fd264fd265fd122fccfd122fd122006300711f6204,0xfd11f0b201131e1fd06cf5611771b91e1fd263b37107101007340044ba0fd122b811f460f630f9d110e0737fd2670700f7e0f7ffce070fd26b7110f5331130fd,0x6df570e0f65fd2640440031133113f3f4e3220202522110e122fd26c22b42b42552202020258082ae0080cd8282e0121003e020303035303e023e003038b533,0x23223220e23b400337373323e173730b22301e172070020220702733710e3202023113e07373373734b537b473b223e003071330e0330343403c5d233083b03f,0xd26d0034003e04f9e33005f9f030353fd2700330330033d236360e0323fa00036fd27233003fd2733e1fd274fd124330e03fd275b02b3310fd276040fd124b33,0x10fd26dfa003340044b50fd12470fcf037fd2780400700707fd2790b5fd27a4e0fd27bb5c00700fd27c0c1733710e0fd073f800e0fd27e0f820fd280fd2810,0x3e040503f9e4bb3fd125436fd12505fd2723053f4dfd2763fcff800e04fd12504050e14054fd2820340534fd28300450fd1254fd12543fd12546fd125305505f,0xd284005fd285005533fa1fd287fa2fa334fd28afd28b4e1004fa4fa54400fd2735fd24efd27e0044fd28244005fa60fd28f055fd290fd2910e0340e13e0f8200,0x34fd28333005fd29233b4c2fd293fd294b4fd124c1c25fd12400fd124fd295fd296fd124fd12408808500f9fad2cd88cdf5411fd280005fd076fd28455005fa6,0xa5afd292fd297fd2980330330033d23836323fd2810e236fd28533003fd28f3e2fa7f67fd1240e03e103017311336fa133773e2fd29073730b2fd29730b02b33,0x10fd28704b30fd1240140044b50fd124b82033fa20fa7033117fd29b070e0f8304fa8fd29e070fd29f7330fd270fd275031310fd077fa30e0fd2910fd2980144,0xbb14041441440441040e014fd2a014e20e2414014f4e04404fd28204404114e205105f8405f85055fd2a31fd2a410344bb3404e03434034043fd2a54430e04e0,0xe24404f450434034fd28304404e1344305505fd2a605fa90533b9fd2a830b4b40b4050b4fd126b4ab490e0b4fd126fd2a9b4fd126fd126055a5fd12705101f7,0xb05505fd284afd1270a051051f840a05afd2a60f48fd12711fd127afd127afd127af681f471055b15fd12805505f4f05303fd28505b40b4fd126b1fd1280b105,0xb105b1f8503053fa90b40b40fd128b1fd128b13b1f1839b4b4b13f69f863fd126faab4b4fd126fd1260e03e0b57303733f4d3f623e1fa1f183373033473fd2a3,0x3e04f1837b43fd1267303b2f683e001e0331e1f481e1f561fd2877101711fd2afb91e1b917101147f481f4811411f69b371017b41fd126131e1017f870fd2b10,0x70e0707fd2b204fd129fd1294e0fd2b3fd129fab0700fd2b50fd126733110e0fd1290e0f46f570e0fa2fa3fd12900fd2a40fd2a8fd129fd1290f47f86031137,0x11fac117011707114114411f48fd2b771b4fd12611701e031e0b51e03b91e1311331e0311f3f1e24da1e231e07711441e1701341e13113311911a00fd2b891e0,0x5011a00a1e1891e121a1e1ab1e0050b1e00033b1988b1898b12b12b1e05b15b1fd2b990033716202049003f6a0044ba0901f022210b0cc0e24da0e020020077,0x4e2ba0f883370400404e00f6bfd2bd033aa9a5a00fad9ae0050ae1f6b0088a898a2a2ae0b0a5a3e00503b133fd2bd0e23e0893323e0b133b133fd2bf90010b02,0x2004091fd2c00044b5090f022230e4f7c0e0fa4fa50e0fd2c104fd2a00e040e040e04e2baba440faefaf0fd2c401170110e01191e4a00fae100fb0fd12c1e5f5,0x81fa61af841e2af891b1b198b1b188b1e000fafb1e7f59b1fd28fb1fd12cb1b1f85b1b1beb1beb1beb1f5afd12c00600fd24efd290fd2a304fd12c0f893fd2c8,0x404ba0fd12cb8f63fd291fd2a4]) c l6 n6
  have l7_1:=lSF2 r_d_7_1 1056 r_x_6 (dH r_P 2777 24 [0x1e8314fd2a51e541341ba1e3331e0370fd12dae0d28aa88ae0110e1fd2c9fd12dae2b9ae0fd292aafd2a6aa5a5a33d23e3b133b1003e2f9c3e2fd12d3b1fa93e,0xb13e0b1f6cfd12d0e01b83fd2cb0404ba0fd12df65fd2a8b3e3c9f06b3b3cdb6b32b3f7db3b32fd26cb3b3fd295fd296b32b3fd2ccb3e2fd07cfd2a9b3e0fd2,0xb8b3fadb3fd2cdcdb3b3fb0b3fd2c9b3fd2cefd2cff8a070b400fd2cff40d7020f542fd297f680a0af89070f8b20a00aafc2f8af25c32f9d2fd298f47f41d02f,0xd263020fd2d2f690b10b1fd2d30e0fd2d420b100b1b1fc270f37c32fd2642fa7f86f3eb2e39f10b2b2d8b6b22b2fd2d6b2b22f2db2b2fd265fccb22b2f67b2e2,0xfd07dfaab2e0fd2d7b2fd2b9b2fd2bfd8b2b2fd2d8b2f5ab2f6cb4007fd2d3f3e3e02730373e273734b53b227b473e10073e007171171177114b514171b47011,0x701071fd07efd2af1e2b911fd2d2b3117f0a00fb1fb2fd2db0fd2dc20c6c0020310f877f0a0400700707c70b5fd2dd4e0fb3b5c00700fd2df0c170073710e4fd,0x7ffd2b10e0f6a0fd2c0c700fd2c80fd2cb0f8bfd2d400f0a207044ba09f02c02fd2672fd29bfd1290fb1204074ba0f8c2def292f7e2f83fd2b2bdfb22bd4bdb,0xd47bd9c6fd2e12f7f2fa8fd1297fd2db27ba77babd7fc2fd2e2c02fce2fd29efd2e37f3ef8a0fd2dc20900f8c9fc2f28c32fd26b2fd29ffd2b57114117117071,0xe14411b5c07b417711010731e2f48fac1e23b91e1311331e03b400b4b400b4b48b490e0b49fb4b499055890805190105890805a908051010a0a0b0911989898f,0x6d1fd2e61055890805890805390305b490b405b190805b10b103030b40b40989838639b4b483fd2e7fd2e839fd2e9b4b4990e03363e047373063e06337373463,0x7b4397303b2f6d3e001e0331e0b01e0b01e0471710b011717b01b011411fd2e7b371017b419131e10100707b80400707f8d04b8b84e0fd2ebb8fd2ec0700fb50,0x97331100c00b80b80b80b8b80fd2e6fd2e80311311707114117071141144116fb671b4911701e031161e03161e0331e03b3e1cdb3c9b39b32b39b32b39b32b3e,0x39fb4b3e09b39b39fd2effb7070b400fd2ef8080f6d08078008800a8f19fb7fd2e68080fd2e708fd2f1008008800b18fd0ec70fd2e8f6eb2e1d8b29b2f08b22b,0x2f08b22b29b22b2e39fd2e9b2e09b29b29b4007fd2f1f6e40044074ba0f5b0f8d7f6efb72009900f5b9fd0e3fb5340503f5c4f5d3fd135636fd13505fd2f6305,0x34b03b0bb0e05fd13506050e150b0030300650b06b063fd13566fd135305b005fd2f705fd2f80533fd2f9b0fb8fd2fb30b4b40b400b4b4b0b4f5e0e0b4f5efd2,0xfcb4f5ef5e050e05b05fd13615905b00b0fd2f75fd1360b00510105050b0fd13611fd136b0fd136b0fd136b0f6f1f8e1050e05be5fd13755905303fd2f805b40,0xb4f5ebefd1370be05be0be03030b40b40fd137befd137be3bef183f5eb4b4be3f50f513f5ef8fb4b4f5ef5e0e03e0f1873037334363e1fd2f9f183373734f183,0x7b43f5e7303b2f6f3e001e0331e1b01e0b011fd302b011717b01b011411f50b371017b41f5e131e1017f900bb0070e0707fd3040bffd138fd1384bf4fd305fd1,0x38fd3060700fd3070f5e733110e0fd1380b80e0fb8fd2fbfd1380fd138fd1380f8ef510311311fd1391170711bf114bf11b0fd30871b4f5e11701e031e0b01e0,0x3b01e0331e031441441440410e111514414fb94404e004040c40408140514054405440504404114e20510c4fba0c4f7005c4fd30c1fd30d14bb4e0bb4c448454,0xf524fd30e4f918484bb4bb4bb4bb48fd13ac48c4fd3108c4fd3118fd13ac4fd312fd313fd314fd315141e041bb4bb16fd13bbb19fd31618fd13c101e0534e0bb,0x141bb4141e231318484bb11434638fd13c119fd31739fd3188fd13c33fbb1fd31afd31b18118a11ac48898e0c49fbcc4991919119fbafd31089181915589181f,0xd317a918191e1a1a1b0911989898fd31d1f92189b198b19f70fd311898e095e089686fd31889c4899b1988b19b15b1565b16b1c4c45998998686898c486f71fb,0xd69fbec4c4998e06e0fd30cfd31266434140303e0113fbb6640406464660c4690686fd13dfd31d6e0b81e0661e2fd313b01e0b01e0fd139b01e1010b01b01141,0x1f71fd04201810c419161e1b814f72150b84e0fd323050f7344b8b84e0fd325b8fbffd13e08c4f74c4906611b8e0fd30dfd314c0b800b811fd31afd31bb8b800,0xb8b8fd13ff92fbdfd13e6116f9311fd302110501141144116fc001c4911081e061e1fd31561e0316161e0661e06f93140501fd32a4fd32bfd140fd1401b81fd1,0x400515fd32c0e1b841f721bb5fd14005050e110010050500550fd140fd14011fd140b8fd140b8fd140b805105fd32d05fc1055fd32ffd3301f721fd3310b45b4,0x50b400b4b4cab490e0b4fd0a8fd332b4fd0a8fd0a8050e05e0fd14105101fd32d5595fd141050510105050fd141fd14111fd141cafd141cafd141cafd3331fd3,0x341050e0565fd14205505fc1359b45fd09ffd09fbefd1420605be0be03030b40b40fd1426fd142636639b4b463fd336fd3373fd0a8fd338b4b4fd0a8fd0a80e0,0x3e0633730373343e0fd32ffd3303363373734637b43fd0a87303b2fd3333e001e0331e1fd1431e2b011fd339b911717fd1431fd14311411fd336b371017b41fd,0xa8131e101fd33a0fd14400707fd33b0bffd145fd1454bf4fd33cfd145fd33d0700fd33e0fd0a8733110e0fd1450e0f720b8fd1450fd145fd1450fd334fd3370,0x3113711bb11701170711bf114bf116fd33f71b4fd0a811701e031e061e3fd3311361e0331e0334e13434034044343fd3400e03354404e004040c504084405440,0x53405340504404e1344305c50c5fd3410c5fd3420533b9fd34334bb4e0bb4c5484fd3444fd345454f9e8484bb4bb4bb4bb48fd146c58c5fd3468c5fd3478fd14,0x6c5fd348fd349fd34afd34b440044b0bb4bb4b0fd147bb0fd148b09fd34c04e000b0f90b054bb040bb0e1404040400480b0bb4b0bb4bb4bb40fd148b009fd34d,0x9fd34e0fd1489fd34ffd350b0f90b0fd351899c598a5c5ac58898e0c59fd352c59989a98a9fd341fd346898e0989b08b0fd34d5e0a988a9ab0a5a5a5b098b09,0x8998998fd353b0fd354b03939339fd342fd34739838939939fd34e35e3b193839b13b13e2b13c53989839869398c583fd355fd35639fd357c5c5998e03e1fd34,0x8363e14330303e0fd34ffd350336330303e0463360c5390383fd149fd3533e0b833b03e0b0e0b9fd349b0e311b0b0fd144b0b04040b0e24b04b0b0fd355fd0a0,0xb08c50c5b09b03b03e0b8b0]) c l6 n6
  have l7_2:=lSF2 r_d_7_2 1056 r_x_6 (dH r_P 2504 115 [0xfd358b8fd3394fd359050fd35a44b8b84e0fd35bb8fd35cfd03108c5fd35dc59033b0b0b8e0fd343fd34ac0b8e1f9000b8b800b8e1fd14afd354fd356fd0313b,0xb03fd35e3e050334330503343344336fd35f03c5933083b03e3fd34b363e2b0fd351116336b0b03e1b03fd35e1e041e047101711441e1717411411fd360b371,0x7b411017101711411701177114141471b4c111707110131e041e0341e33113311b41001a00fd361fd14b015101191e0a1e0a11a18100a1a1a101101aa1fd3621,0xb15808b19b1e1beb1beb1beb1e188b1003fd360b13b1b4b4fd14bb1b105b105b1fd363fd14b00360430071104fd14b0fd36240e073044fd3640fd14b0b81100,0xfd2a00e04040e04470e0704e0040040e04470704e0fd365fd3664e20fd367fd368070fd369c170e0113700113e0434730373343e144337373e044343b2fd36a7,0xb43c17303e10071e10e111911051e081a001fd3671fd36a00fd36bfd14c11f841e0a1e0aa11001a1a1fd36c10b1898b105b1e088b1003fd368b13b1b1b4c1b4b,0x1fd14cfd36db1b1f85b1e1beb1beb1beb1e1005b15b15fd36efd14c0063f78b20fd2a30440fd14c0fd36c340044fd36f0fd14cb80f4a0fd2a41e041e14710171,0x141441e17174141141171017b41c1fd370b31131010774040070e077404e20700b90c1733710e240e0440440e1404e00b9fd371033b4fd14fafd372b4ac1a5a0,0xfd373fd14f0a5808a9ae15a5ae188aa11b900aa5a05a0aa035303393e06363e063e08363fd3703fd3710e2633b10330fd374fd14f00401044fd3750fd14f0b8,0xf09011fd2a51e0411710171141341e4471713141fd376114141171017b41c1331e0337013e047303733434334337373e04437b473b2b93e00307133b4fd150ab,0x40a898a05ae088aa11b90e1fd377fd150aafd2a6ae15a5ae15a005aa0339330533b1383b13b130e1b43e0fa93e0b13b13e0b1b13b133003b13fd378fd1500e11,0x7b803340044fd3790fd150fd2a8b3fd2a9b3e0fb49b6b6b3fd2fc9b39fbcb3fd3329b39fd352b3fd37a9b39fd37bf06f06b3c9b3f06fd361b3fd36bb3fd373b3,0xfd377b3fd37cb3fd37db3f06f06c9f06f06c9f06f06c9f06f06c9f06c9f06c9fd37efd37fd3fd380fd381fd382d35d3b30fd382c1e0b45cf5b4f78c10b2b2f78,0xfd37efd37ff78f78f68f6dd7d70fd3835808fd3849f6ffd31dfd333fd353f40f40a0a0fd362fd36cf408f408f40f40fd385f251e0fd386fd3851b31d3fd153f0,0x91f091e0b01e0b001510119b011010b01b01181fd3861e1f251f09b4c150e0b40fd387898fd38805afd389050fd38aafd38bf25f25898fd38cf25fd38dfd385f,0x401100f4afd380fd381f09f09f47fd2e6c3c3f8ef92fd334fd354f25e1fd38511fd38f1c1d3011911051105011fd391118911b0fd3921e0f40c11fd382c11e0b,0x1e0b0b01e0b01e1fd38f3e0603530339363e0663303038633f093e0f78d9fd3953e0cff783b2f69fd2e7d0d0f50f71fd336fd355fd153fd1530fd3965808fd3,0x979f41f41b10b10f41e08f418fd3953fd3983fd399fd153fd39afd153fd15333b3b3f09fd3985d35b40b4fd153c10fd39b898fd39c05b1fd39d050fd39eb1fd3,0x9ff37f37898fd3a0f37fd3a133fd398f410e0b4f09b4c15f86fd2e8c3c3f51fbdfd337fd356f4af4af37e13fd398fd3a33fd3a4f4afd3a5f09f4a0e033933053,0x305033fd3a63389336fd3a73f413e0c1cf3e06363e0663e0fd3a33fd3a8c13c1b2faab2e0fd2e99b6b6b2fd3a99b29fd3aab2f8f9b29fbeb2fd3389b29fd357f,0x10f10b29b2f10fd3abb2fd3acb2fd363b2fd36eb2fd374b2fd378b2f109f109f109f109f109f109c1e0cfcf5b20fd3a8cffd399fd39afd3a4fd3a5fd3a83e063,0xe143fd32ffd33033fd2f963373736637b43fd3ad7303b2fd3833e001e03313e1fd3ae363e103fd34ffd35033fbb63e34633fd03439b2383fd034fd3843e0b833,0xb03e3633fd3ad3e1936363363e36633f093b2033cff78fd3b03e2633fd3b16fd3b2b2f7810b836f090fd0b7fd3851fd3b33633fd3b46fd3b5fd0b7fd3b6030fd,0x3b33e163e163363e31e6301e261311613311311b0361b036fd153b3f24fd386fd395f24b2f78fd3b7fd3b31e1b01b01e1b01fd3b0f24fd0441f241e1fd3b31fd,0x3b81fd3b9113e063e2663363e1fd0443f24f24fd3ba113fd3bbfd3bc3fd3b31e0b01e0b0114b011717b01b011be11fd396b371017b41fd3bd131e101e2fd3beb,0x1e0b01e00b01e2b01b011411fd397fd15581811919161e1b81e0d3fd153b3101e0b01e0b011fd3bd1e19b01e2b01b011b01fd3ba1e1f091b011b9b0fd3c0b3f,0xd15331b00b8fd398fd0ae0f09fd3b313b011b9b0fd3c1fd0aefd3c2fd3b310101e0b01e1b01b01eb6fd3c31e031101e061311613311310e04fd3c40fd3c50fd3,0xc644b8b84e0fd3c7b8fd3c8fd0be089fd3c999066b0b0fd3cab8e0c0c0b8b8f90b80b8e2fd156fd387fd39bfd0be6b0b06b80400707fd3cb0bff2af2abebfbef,0xd3ccf2afd3cd0700fd3ce0fd3cf733110e0f2a0e0f720b8f2a0f2af2a0fd388fd39c031137b80dec6fd3d13140044fd3d20fd3d37fd3c40fd3c50070de04f0bf,0xbc7f0bc7fd3d4f0bfd3d50700fd3d60fd3d7733110e0f0b0fd3230fd359f0b0e0f0bf0b0fd389fd39d031134074004fd3d80fd3d90b8fd2b2f8df4a00fd3c64,0xe0fd3cb0bf0e0dede4e0fd3dadefd3dbf360f36fd0c5fd3dcfd0c5fd3dd0fd3b4fd3b1b9b9fd3defd3dff29defd304f73fd33bfd35adedefd3e0f4bdedef4bfd,0x38afd39ef36fd3b4b9b9fd3e104404e20e2bf40440bf404e504e004404e2004404e50f4bb90fd0c5fd38b0fd0c5fd39f0f36f36fd3b1b9deb97fd3c7b8fd3c8b,0x8fd3cc7fd3cdfd3d2fd3d47fd3d57fd3dafd3d8fd3dbc6c64fd1597fd159d6fd3e2d6fd3e37fd3b5fd3b2fd3c1fd3c0fd2b3fd2ebfd3ccb8c0d5fd305fd325fd,0x33cfd35bfd3e4fd3e5fd3e6fd15afd3e7cbfd15afd38cfd3a0fd159fd3b5fd3c1fd3e8fd3e97fab7e0fd2ec7fd3cdb847b84d57e2fd306b87b8fbf7fd33db87b,0x8fd35cfd3eafd3eb7fd3ec7fd3ed7e1fd3647fd36f7fd3757fd37977d6fd3eed67fd15afd3efc6cbe1fd3f0c67fd15ad67d6fd38d7d6fd3a17fd159d6fd3b2fd,0x3c0fd15afd3f10e0f4ae1f28f4af4afd3a4fd3a5f4afd380fd3810fd3c99e0fd3ce0fd3cffd3d3fd3d60fd3d70fd3dcfd3d9fd3ddf28f28c69c6fd3e2f28fd3e,0x3fd3b6f78fd3c2fd153fd2b5fb5c3c3fd307f74fd33efd35df28e1fd3b6fd3c2fd3f4fd3f5fd3b7611b96fd3f1dbc1b800fd3f6c6fd3f7f090361b0fd15cfd38,0xffd3a3fd15c31fd3f81fd3b9b011b9b0fd3e8fd15cfd3f431ebb01e1f93b01e0fd3f93fd3bc633fd3e16fd3e9fd15cfd3f5113e46fd3fa3e463e1fd35e63e011,0x1e0fd3fb1e041144116fd3fc119911881e031e261e0361e0331e031141170711bf116bf116fd3fd71b4fd3fe11701e031e061e0361e0331e03]) c l6 n6
  have l7_3:=lSF2 r_d_7_3 1056 r_x_6 (dH r_P 2096 51 [0x711fd3fb1170114116fd15d116fd3ff71b4fd40011701e031e061e0361e0331e031e041e0bf1101144116fd40111dbfd40211dbdb1e031e061e0361e0331e031,0x41e04e114141bf1e041bf3134e014144141e231314e21143443dbdb11dbfd3913dbfd3a6dbdb331fd3f61bc11fd3fc11bcfd3fd11bcfd3ffbc11fd401164bc1f,0xd0b4fd40311bcfd15e11fd3c3131e261e0361e0331e03bcfd2b7bce0fb6bcfd3fd64bc64fc5bce2fd3081bc1fc0bcfd33f3bc3fd35fb9fd404bc6bcfd405bce1,0x1bc1bc3bc3bcbc6fd0b4bcb01163663bcfd15e1bcfd0b4fd392bcfd0b4fd3a7bcfd15e331fd3c3fd3f7fd3fa1e191e0fd3fe1e0fd4001e0fd4021169116fd403,0x1c101e031e061e0361e0331e034141147171e171711fd406b3717b41101710114147117117711471b49117071101341e33113311b41001a00fd407fd160a1811,0xa01190151e000a1a101101afd4081b1b18b18b108b190b158b1b1003fd406b13b1b4b4fd16005b105b1fd409fd160006330071104fd1600fd408be440e073040,0xfd160b80114004e6bfbf0e170e0704e00040e04470700fd40afd40b070fd40c970e011370011433443437373e173733b2fd40d7b4397303e10071e10e01a1801,0x1011001fd40a1fd40d00fd40efd161a11a1e0001a1fd40f18b1b180880b1b1003fd40bb13b1b1b49b4b1fd161fd410b1e4005b15b15fd411fd16100d7b2040fd,0x1610fd40f3be440040fd161c3041414114117171e17171171017b419fd412b3113101074e1700700774040700b909733710040440e24040b9fd413033b4f04af,0xd414b4a9a5a00fd415f04aa8a8a08a90a58ae011b9005a05a063368303390353e1fd4123fd4130e23b10330fd416f0400be4401040f04b80c3041144141141bf,0x11710171141e34717131e071017b419331e03370143344373733737337b473b2b93e00307133b4fd162ab48aa80880ae011b90e1fd417fd162ae45a00583b130,0x33033b13b130e1b43b133b133b133003b13fd418fd1620e11733be440040fd1629b6f06cdb3b3b6cdb6cdb6cdb6cdb6cdb6cdb6b3e29b39b39b39b39b39fd407,0xb3fd40eb3fd415b3fd417b3fd419b3fd41ab3fd41bfd41cfd163fd41dfd41efd41ffd1635fd163b30fd41f9e0b45fd1645b4d790b2b2d7fd41bfd41cd7e0f408,0xca8ca0808a0a0fd408fd40ffd420c31e0fd421fd4201b31fd163d0d01fd165b01811b0010110101fd4211e1c31c3b4950e0b48fd422cafd423cac3890fd42489,0x8fd42505afd426050fd427afd428fd420d71100c3fd41dfd41ec3e0f25fd42011fd4291f1dfd16311b0fd42b1189011911051105011fd42c1e0d7f1d1fd41ff1,0xdb01e3fd429633683030330303c33e0d7fd166fd42e3e0fd164d73b2d0f41d0d08be8be0808b10b10fd42e3fd42f3fd430d0fd431d0d033b3b3c3fd42f5fd163,0x5b40b4d098fd432befd433bec3890fd434898fd43505b1fd436050fd437b1fd43833fd42fd00e0b4c3b495c3f093fd42ffd4393fd43ac3fd43bc3c300336fd43,0xc3389033933053305033fd43d3d03e0f1dfd1646363e0fd4393fd43ef1d3f1d9b6f10d8b2b2b6d8b6d8b6d8b6d8b6d8b6d8b6b2e29b29b29b29b29b29fd43fb2,0xfd440b2fd409b2fd411b2fd416b2fd418b29e0fd164fd1645b20fd43efd164fd430fd431fd43afd43bfd43e633663e7c33b2033fd164d7fd4413e2f186633fd4,0x42b2d71c30fd0d5fd4201f953f186633fd444fd0d5fd445030f95363e41e6301161331131d0b3fc4fd421fd42efc4b2d7fd446f951b01fd441fc4fd0441fc41e,0x1f951fd4471fd4481163e2fd0443fc4fc4fd449113fd44afd44b3f9511fd163d0b310b01b011b01e6fd4491e1c31fd44cb0b011b9b3d03fd42ffd0d00c3f9513,0xfd44db0b011b9fd0d0fd44ef951010b01ed311061331131c0c04bdfd44fb8fd450b8fd451bdbfbefd452bdfd453bdfd454bebffd167bdfd167c3fd455c3fd456,0xbdf18f18fd44dfd44cf2ac6b8fd451fd168fd457fd168fd422fd432fd167f18fd44dfd458f18bdbebf4be4bdbfbebdbdbebdbfbec3bfbdbfbec0bec0bebfbebd,0xe6b8bdb8bdb8bdb8bde1bebdbebdbebdbebdbdfd168c3bdc3fd423bdc3fd433bdfd167c3f18fd44cfd168f184fd44fc0fd450c0c0440e04fd4590fd45a0fd45b,0x44fd0db089fd45c99066b0b0c6b8c0c0b8b8fd169fd424fd434fd0db6b0b06f14fd451bebfbed5f14d5c00400707fd45d0bf0700fd45e0fd45f73311d50e1fd4,0x25fd435031137fd460c0b80f2931be440040fd462b5fd452f38fd453f38f38b5f387fd4590fd45a0070f29040700fd4630fd46473311f0b0e1fd426fd4360311,0x3be440740e0fd465c304fd454bebfbef29440fd45b4e0fd45d0bf0e0fd0d60fd0d6fd0ddfd466fd0ddfd4670fd444fd442b9b9dedefd468fd16bfd16bfd427fd,0x437fd0d6fd444b9b9fd4694e404404e504040e2404040404e004404e200fd16bb90fd0ddfd4280fd0ddfd4380fd0d6fd0d6fd442b9f29b90e0c3e4fd43afd43b,0xc3fd41dfd41e9fd455c3fd456c3c3990fd45c9e0fd45e0fd45ffd462fd4630fd4640fd466fd465fd467fd445d7fd44ed0c3f09fd445fd44efd46afd46bfd446f,0x186611b9f76f1dfd46cc0b800fd46dc30fd16cfd429fd439fd16c31fd46e1fd448fd458b0b011b9fd16cfd46a31e8b01e2fd46f3fd44bf186633fd469fd16cfd,0x46b113e763e21641e0fd4701e0bf1e0fd4711e0bf11f1dfd47211fd0defd0de1e0361e2331e0316bf4641bf611b56be6be611be36631e26161e2313be1be1e23,0x131fd0defd0de11f1dfd42b3f1dfd43cfd0defd0de331fd46c1]) c l6 n6
  have l7_4:=lSF2 r_d_7_4 1056 r_x_6 (dH r_P 2012 38 [0x116fd47011441101e0fd4731e04119911881e0361e2331e03116bf116fc51141170711bf71b4fd47411701e0361e0331e03116fd471116fd16d711fd47311701,0x1471b4fd47511701e0361e0331e03116bf11441e041e0bf11011f76fd47611f76f761e0361e0331e034e1114e311434431e24141e23134141e23131f76f7611f,0x76fd42c3f76fd43df76f76331fd46d1e06fd47211691e091e0fd4741e0fd4751e0fd4761f1d01e0361e0331e030022b42b42b0b00e0808a0a0b08282e0181003,0x30e0303e103038b53323283220e13b400337733b22301e1720702e00233710e323113e340e23363223e02630e33e1053436035fd47733053b034003e06f5c336,0x30303b0b03e0b00330434303404343003304e0f5d04e00e2404030304404e1344305b005fd47805fd4790533b0fd47a303e1053305033fd47736360e0323b000,0x3e06fd2f633630303b0b0303b06e1446e1cc0056e0226e100626e1fd47bb4c2b0d3b4b0c1b0b0500fd47cfd16e0288b005ab0050b0afd478b088b0811b0005b0,0xe0fd2f7b0b0220202b0b003e1053305033fd479383632390e23e06fd2f833630303e1fd47dfd47efd16e003e3030173113e16fd2f933737363e0b2b0301600bf,0x6b50fd16e00fd47a203fb820fd47d033117b00700fd47fb0f420fd48033200b0b0031310e0b0fd2fb0e0200b5b50b0558852fd03e6622be22be002e30060cc0e,0x124bf420207110e040e06fd47b0220113003343b002fd481305343b033004040e2404030300480b0424342305202fd48202fd4830533223002e1b0b08822b02f,0xd48252b022b011003e083e1fd48332332323220e1b3e5c9f06b3b3cdb6b39b32b3fd47cb32b3fd484b3e0fd08efd2fcb3e02b3b32b32b3fd0eafd0eafd485fd4,0x86070b400fd485f40d702082b0f6f20070b080b000cab0f19fd486f25c32b0f8ef41d06f5020fd4870e0980900bebefd17070f37c32fd47df51fd488b2e59f10,0xb2b2d8b6b22b2f08b2f08b22b2fd47eb2e0fd08ff8fb2b22b2b22b2b22b2b4007fd487fd48871e17011707114614171b47011701071e06fd3021e161e06b3117,0x40044ba0932c6c00210f9004407044ba09f02c02b0fd13804404074ba0fd489def292fd47ffd304bd44bd4bdbd47bd9c6b82b0fd1387ba27ba77babd7fd171f0,0x2c02f42fd48a7fd488fd4860920900fd4899fd171f28c32fd480fd3071e10e241001e0b81e122006112100161410512fd48b0110041614040e2101040400480b,0xa114646405102fd48c02fd48d0566121e00e2221e3fd48c181e0ca00126e0266fd48d8e2be6e000226e1004040064bf460607110e220402601e44710171e2717,0x4114112b3717b41101710171171177114141471b4c111707110131e43113311b41001a00fd48e90101e5a11a181e000a1a1a1e1a0808e0b1b1beb1beb1beb188,0xb188b1b120032b13b1b4b49b1b12b12b1fd48f90e04300711049040e073044ba0901199b32b3292e2fd48eb32b3cd22c9b3b3228022fd4902e0fd4912e0520b3,0x2e0b2b2b4225b42c1022fd49022990808e0a0a0cd82821201e12b4c120e0b40289820a00a228982cdb62102110022fd49122992e0882119922b22b22f082e0b,0x2b2fd48fb22b2d82292e1fd17280b2b22e3330303e10303863322023223e0883b20689860b1006e089866b62603880e0b46b4c16e026688626262200b2e289b2,0x89b28b28b28b28b28b28b1b28b2b1b2b1b2b1b2b1b26b2b1b29828982868682b622c1b26226625b20876040070770664e066c0070060c170073710e260602601,0x13ea86332232e033b203e10e06262e08e00689860b1006e089866b626068866266886260022fd49222b4828b42c1255220202025808200a0a0cd828112121003,0xe020303035303e0200303038b53233823220e133b450e13e020303035303e020030303223233223220e7b422fd173b42c1822fd4942255080800a0a0e0cd8282,0x121e000330303003030e0366332232e030e230]) c l6 n6
  have l7_5:=lSF2 r_d_7_5 1056 r_x_6 (dH r_P 1960 26 [0x330303003030e03863322323220e48e02b0fd482aa289828822b020022b0b02200b0233fd4833e0893e083e420e22200b3e5c9f06b3b3cdb6b32b3b32fd492b3,0xb32fd494b3828b3b32fd173b3e22b32b32fd0ea2e0070b40e2be50be502050b40b40303be0be0be020b40b403030fd0ec22befd0ecb4b4be32232b6b4b4c1232,0x233b450e0b2e59f10b2b2d8b6b229b22b22b22b2e02b2e02b22b4007220e170e0704e00040e044707042c04e20220707037001173373377334343473b4c13370,0x30701134fb93e043e1b2fd4953300b41a11a00fd496901101e081a001e021fd4951e2afba11a181e2a1a1088088b188b100b1532b13b1b4b49b18b18b1b1f70b,0x1e088b1b15b1565b16b1c4c45fd4979007003fd30c40409073004040044ba090fd30d0e1f4414164644fd30e440bf5404e1baba4e2fd174fd498fd499fd1740c,0x40c4fd49a0f3c1e06404404e106c496608610fd49b11341614e0f9144fd175fd49c6615c411881c48898e0c49fd49dc4991e281a1e2fd4981fd49c1899fd3101,0x9891e2818b01189898fd49e1fd49f1b188b1b188b1b15b1f3d6fd499b16b1c4c498899fd3118989be8be86868be8c48fd0678fd06786868fd0678c486fd4a0fd,0x4a169fd4a2c4c4998e00fd4a316e0fd31266040464640c4690686fd176fd49e6e0b81e0661e101e0b0fd313110101b011411fd4a0fd05d01810c419161e1b810,0xfd4a4fd4a5fd4a6f3cfd4a7140b84e0fd4a805fd067f024e0b8fd067bafd17708c4fd4a9c49066110f53b8f66fd314f66b8fd178fd49ffd4a1fd17761161e050,0x114011411051144116ba01c4911081e0616fd3151e1661e068122b41021e101011010cd1181e101816688080860b10886868626203228e16b4b401e166116161,0xe021e12e261e00101e891e36fd3161e231e589116b61801e2311331191091d3b415181fd4aa9011901e29fd3171e221e0001e08911cdb601e1811033903e26fd,0x3183363e3003e089336b602353e08e033fd4abfd4ac9381e26fbb1e031e6301e333113141b0144b5892fd31a21c6c0203fd4abfd1793b81411b011b9f02b8fd1,0x79fd4ad31e3b8fd31b1e921e0fd48c1e0891e28002211002166fd48db1668986628866003362e0002299b3f32b39fd496fd49dcdc9c9cdb3b3922fd4aa92b3fd,0x4aefd2b89e0fbc99b32b32e2fd4affd4b0809989fd4affd17bfd49e818011fd31d81908108811a8f19fd4b0fd17cfd49f11f921fd17dfd4a03f7182fd4b18985,0x3855b18fd0ec09f33fd4a12fd4abfbd6fd4b222f08f08b2f39b2f08fd497fd4a2d89f08d8f0822b2e0f0822fd4acfd2b99e0fbe9922b22b22e0b2b29980fd4b,0x1fd4b23b800b9bfb80fd180300fd4a70211f721007340b9bfb80fd4b40fd4a811f0210073c704fd0e1c70fd4b50fd4b611fd32314b9044b904bafd0e8fd4b70f,0xd4a72b9f73b90fd4b2fd4b02fd180099fd4b4fd4b5fd4b79fd0e3cefd4a92fd4adf74fd4b8fd4b9113611b96f42fd181fd4b81ee6f9311550e080800b10b10b5,0x8b58003322fd4ba22322322fd182b42b4c1800337e133b223e0011330e11e105ba141105115fd4bc0e041fd4a71e2011bffd32a110101fd4bd1e0fd4be5fd4bf,0x1011014140441040e0114141404e0fd32b04e00e2101040404404114e205105fd4c005fd4c1055fd4c21fd4a710e0fd18011b90e0fd4c3fd18001e1051105011,0xfd4bcb61ca1009121e1fd09bfd32c1101012100fd4c415fd4bd52003e0113cc00522b82e13e0113fd4c500b41510e1c2100fd4c3fd18001e1051105011fd4c0c,0xd181008121e1fd09cfd32d1101012100fd4c610288505b15050fd4beb1fd4c1b588b5003223fd4c788b4fd180b4c1fd1805e0fd09dfc1550202e00033fd4c8fd,0x180fd4c9fd180fd1800033fd4c2b2230711fd32f2063fd1800b2fd4c611633fd4bfb2fd4c40303713313e06fd330337373e0773e11e17117017071e331e631e0,0x6fd3311e03113352002e155228852fd183522ca11003e023e1fd184388336363220e111cc1e24bf1e3071e5fd4c5131133130b40b40e25505501010505b400b4,0xb4cab4c2b4510e0b4c2b6b4c19505010105050fd0ea11cafd0eacac2cac21c21b3e5c9f06b3b3cdb6b32b3fd4c3b39b399b3e0fd09efd332b3b32b3b32b3b32b,0x3fd0eafd0eafd4cafd4cb070b4c2200fd4caf40d702082fd4c6fd3332007b0900cacaf19c22fd4cbf25c3fd334f41d0fd185fd4cdfd33660fd4ce00fd186600b,0xe6b570f37c3fd187fd337fd4d0]) c l6 n6
  have l7_6:=lSF2 r_d_7_6 1056 r_x_6 (dH r_P 1924 121 [0xb2e59f10b2b2d8b6b2b22fd182b2b2fd1888b2b22fd4bab2b2fd4c8fd4c9b29b2e0fd0a2fd338b2b22b22b2b22b2b2b4007fd4cefd4d071e17011707114b5141,0x17011b4c17011701071e0b8fd3391e121e0fd4cdb331b0070fd4d2b0f420fd4d332fd33ac6c0021b07044ba091f02c02c2fd145fd4d24074ba0fd4d4def292c2,0xfd33bb04bdbd47bd9c6dc2c6fd145f42ba77babd7fd18acbc02c2fd4d57fd4d6fd4d0fd4cbfd4d3900fd4d49fd18af28c3fd33e70070077404e2700733710e44,0x40b9fd4d70b49b4a5a00fd4d890808e0aa5a5a88a88aa11b9a200aa2a2a0303e3b13e0b13e083b1323fd4d733003b400b133b133fd4d990040710e044ba0909,0x922b32b32e092b3b3fd4d8b32b3cd22c922802e3b3b32e0b3b42b40b2b222b0b00808e0a0a0aab0828b0288220122330303e103038b533833033b40233223b20,0x3393303003e08933b5b6383303e0b45032cf3e223e02332238992e1b22b2292fd4d9b22b2d8229228022b22e4b2b271141171771e044116c07b417711010731e,0x23113313e42231363223633262e013ec23e12e20303323e6632343e02e2113eb6602060658086e026b10606868006622386362cfb46b4c160076070026202331,0x10e060e0606603113b410e12211010100101011cd118002181126608080060b1068680036836b4b4266220011776b31131e00176070262020e0731100603113b,0x3e5c9f06b3b3cdb6b32b32b32b32b32b3e02b3e02b32fd0ea2e0070b4b2e59f10b2b2d8b6b22b22b22b22b22b2e02b22b2e02b4007227337337733434347b437,0x30307134fd3403e2433b2b93e1b4d2b4aa5c5a00fd4dad2088088a88aa11b900a5a8a8aafd341ae088aab0a5a5a5033033b1383b13b13003300b43e3b1fd3423,0x3b1383b13b13e2b13c53fd4dbd20e1714040044b50d2330fd343011343e11334fd344330353033443ba33434b0b003830c53d23343e103e1033034340c530343,0x303e143e04fd34533b9b93e1ad2c5ac5885c588d28e0c5d2fd4dcc5d2d2a88aa88aab0ab9a5af9f8899fd3468989b08b085858b08b089898fd4ddb0fd4deb03e,0x1b1383b13b13e2b13c533899fd347398938383e2838b58b583863b58c583fd4dffd4e03d2fd4e1c5c5d2d28e003e36fd34833030334630c53d20383fd18bfd4d,0xd3e0b833b03e24043b0b0fd349b0b00404b54b54b0b0fd4dffd18c0b08c50c5b0d2b03b03e0b8b04fd4e2350fd4e3440b84e0fd18d05b5f024e0b8b5bafd18e0,0x8c5fd4e4c5d2033b0b0330fd270b8f81fd34af81b8fd18ffd4defd4e0fd18e3b0b03033fd4e53e04033433053344336ba03c5d233083b03e06fd34b33b0b03e1,0xb0399880808b10b10b5e08b583e122fd4e6223220225b42b4c10883e2633223e0211330e0b09b098e0fd4e790b089820a00ab0b0898b0b0b688022b0f88b0e0f,0xd34cb0b0822822b0b0fd4e8b0b4b0c1b0b40e0b0900fd4e790b089820a00ab0b0898b0b0b688012b0f6bb0e0fd34db0b0822822b0b0fd4e9b00989820b100b1b,0x59898fd170b5b63302230e0b49b4c15fd2bd9e0fd34e99822822b5b533fd4ea9fd4eb990066b5b2270313fd34f406390fd190fd4e9b03636b5fd190fd4e80303,0x3b03e36fd3503e663e4b03343e46ba3e1636b5b0b013e16fd3513e3b388b3ab3b3a988995b088099b6d2c1b3b38b38e09889b38b38b38b38a88b3ab3ab3ab3ab,0x3b08b089898c2b0c2b02299b3f32b39fd4dafd4dccdc9c9cd922fd4e7b3b39f97f97fad9e0fd3529922b32b32e0b3b3fd4ecfd4ed80d2d2c228d2fd4ecfd17bf,0xd4dd82102fd4e9fd35382d201855a8f19c22fd4edfd17cfd4defd354b0fd17dfd4dfb3fd186fd35583fd4ee8d2fd4cd833b18b50d2f33fd4e00fd3563fd4ef22,0x99b2f39b29fd4dbfd4e1d899d8f0852520b20f0892fd4e629fd4eafd4ebb2b2fd2bf9e0fd357992e1b22b22d2d280fd4eefd4ef0b811b9f02b8b3fd4f0300fd4,0xe3021fd35811c704fd0e1b50fd4f10fd4e220fd3593b94bf04bafd0edfd4f2c8fd4e32c2fd35afd4f30fd4f4fd4effd4edfd4f09fd0ebfd4f1fd4f29fd0e3cef,0xd4e4fd35dfd4f5fd4f6311633fd4f36b5fd193fd4f53ef106fd35e33004e124004112fd4f74012544242e31101e25101e22fd4f711001101141e12211]) c l6 n6
  have l7_7:=lSF2 r_d_7_7 1056 r_x_6 (dH r_P 1614 16 [0xb1b15b122b1e52b12b12e0f052b45a5b4ac10c2ab2b2fd4f8fd1940808ae288aab9112a2a0303e38363f333e0fd194fd1953b133fd196fd1943b2430344b5b2f,0xd194201b1b13b12b1b3122b4102110101e1010cd118121e151011a1fd360fd4060808b1e00b10b58b582e10322b1b1b3b32b4b401e122112121e021e0212e21e,0x101e504040440440e24040404e204e004404e2004404e50f4b202dd02dd0f362e2b420b40a898a05aaddaa898aab6a2110022aa220b1898b105b1b1ddb1b18,0x98b1b1b633b120b4b42b1b1220022b1f0523b1b11e4414112f9811c2db1e231e4311331e44414414141e231341414141e231314e211434432db112f1e32f982d,0xb33121e8f9816161f0f01e231e4311331133df1e10033023e1223e020c21d3b41511c2f0f1fd500f0f0110110011f1e181cd01e1a1e42110330330033f983836,0x2353e0f0ffd1963e023e2fd501fd502f0f3f0f1e2301e8311331131b941144b5fd195f0f220312fd501fd19b3b91fd5031e0fd50414f48fd505fd19bfd50631,0xea2aa1f1e1aa11a112e1ae22a112e03b1f98b1332b13b1233b1b13e0b1b13b12e0f052b39b39fd361fd40722cdc9c9cdb3b3fd4f822fd500fd19c2b3fd507b32,0x2b32e1fd508fd509fd50afd50bfd50c5fd19c50fd50ccef0f5cefd508a1a01e0a21c2b2c2c25fd19d5fd19e0fd19efd509fd50afd19efd19efd362fd40822125,0x20122102202211ce0a1a10a1aafd19ffd17bfd50b1e0fd0f41e20501e1fd17b1b91b9fd50cfd0f41e221232b10232b1fd1a0fd19e32b1fd50f5ceb1beb15035b,0x1b1f310ce2fd501fd510b1befd17d5b1b1f31fd19dfd0f4b29b2f08fd363fd40922d899d8f3922b2e0fd19622fd50222b222b222f0fce50fd50ffd5103223232,0x20fd19e3fd19e00231e0fd1a1fd19efd51204f0a04f0a44bafd0f5fd5132fd503400730bebefd5140fd515114be4c80404bafd1a2fd51602fd5044be4f48bd4f,0x484bafd1a3fd5172f48bafd5142f997b5f99ba4fd0f6fd1a52fd5050fd510fd50bfd513fd5152ce0fd194cefd516fd517fd1a5fd19e2fd506fd5121fd0f4014e,0x3025404e124e024e004024e02b64e202e2d12b42c10e0b4112021e0440404e10404e5b220b42c1225b42e1d121201e10339330533f983389336b6323e02fd1a7,0x3322320e64420020e02bf707044ba2fd51b4242bf0220702fd51c70e0113700114e50e0424e024e004024e02ba4e22e102290282e0602244004e124e120042f0,0xc44242e50244004e102bf404e324e00e04e02ba4e22e1022f1602f362e102244baba4e172fd51b4742ba22424242ba74722ba24e12e1722b672fd0da2e0b5722,0x4e62c04e1bd2bf4bd4e124e024e0bd4bd2e2bd229bd282e06bd22440022fd51e22b40e0b42c12faefd17cfd367fd40aaa0258082922a2a2a2dd0a02aacd2b682,0x8292112e00212511faff33fd368fd40bb1b10258082922b12b12b12dd0b102e0b1b1b52b68b582922302e1b1b10022b4c1b40e0fd2c4cefd369fd40cb1b102fd,0x51cb10b1292e1b12b12b12f160b102e0b1b1b62b6b12b1292e202e1b1b122d10e1880b1e088b133b120b1b4c1b4b125b1e22b12b12e0f05b3b2b2b4225b42c10,0x22fd51f22fd36afd40d0808ae00a0aacd828aa21201e13ec6636332232e033b203e30303e10303e086363322023223e02d13b24b9df44002400b9244024e32e3,0xa25aaddae02a2ae12e111ae221122b1b1ddb1b133b12b1e82b12b12522f052b392b32f322c92cdb3b32e0fd51e2e0fd51f20b302e05fb0f32fd36bfd40e2b3b3,0x2e4fd5202e1502e0]) c l6 n6
  have l7_8:=lSF2 r_d_7_8 1056 r_x_6 (dH r_P 1718 59 [0xb2b22fd17b2e352022fd52022f89fd17bfd36cfd40f2002e011b2b1b1b2b1e3b2b2b12c1b12b12b1e2b2b22b12b12e0b10b2e2b1fd36db2b1fd410b2b1b2b1b2,0xb1b2b1b2b1b2b1b1b2b1b2b1b2b1b2b1b2b1b2b1b2b1b2f31b12b1f31b12b1f31b12b12b622c1b22e35b20b1b292b22f39292d822ceb2b22e1f5af39fd36efd4,0x112e0b2b22e3022113e62fd521303351133223e143e0033b954032fd521430e1b9233034e32e1332ae052aa2aa2e1ae22a23353b13e423e02522324e10404e10,0x404e322d12e15b40b42c12b33e2220044042004e40e0b4b9b4c153302234e224424e0d1b9d1b9b9f3303343fd17d344b50ce033f33b3b13b1fd5235cefd370fd,0x412660808b1e00b10b5e08b583e122fd524223220225b42b4c10b3b33e4633223e02113323b10ce2330b1fd5250440e04e1b90f4b2b92dd044022b94e404424e,0xb9b9fd527d1fd528b90e0ceb9d1b9d1fd529ce0aa0a200b9addb6aab9aa022b9e0ae02a2e0fd1aab9fd52ab9b4b9c15b40e0c2b900fd529ce0880a200b9addc,0xd88cdaa0125b9b9ae02a2e0fd1abb9fd52bb90880b1200fd527b1ddb588b53302230e0b4ceb4c15fd371fd41366b12b12e0b5b533fd52cfd1acfd52dcefd1ac0,0x2b22703130432fd1ac0fd1adfd52bb933fd528fd1adfd52a03033b93eb63e4b93343e343e06ba3e2b9e013e4b3ab3ae3f04c1ae2b9ab9b3b3c2ab9ab3c2ab3a,0xf32ceb3e2ab3ab3afd372b3afd414b3ab3ab3ab3aab3ab3ab3ab3ab3ab3ab3ab3f04aac2c25b9ab30c2c2b6c2c1b3f04ab9af04ac2ac2b9c2b9b39b39fd373f,0xd41522cdc9c9cdfd4f822fd529b3b3cefd1aece22b322b322fd52efd52f50cef04c225cefd52ea2102fd52b2a2ce0a515aaf04c22fd52fb3f333b1fd5315ce63,0xfd17d3b16b50ce0fd533b29b29fd374fd41622d899d8fd19652520b20fd196fd5232fd5242fd525fd52cfd52db2b22e1b222b2f04ce50fd531fd5330fd534f0a,0x44bafd0f7fd5352c2410bebefd5360fd53720fd53411fd5380f48fd539b3fd53a300214befd53804bad1fd53b2c24bef48fd1af4b5fd1b0fd53c2c6bafd536fd,0x539b5ba4fd0f8f042c20fd53dfd533fd52ffd535fd537fd53acefd53bfd53cf043e103530339323e1f980303e023b53b633839b13e022303e02cf03b4533223e,0x2342b52e03113ef00b42b40b2b222b9b90808a0a0aacd828aa22012233030330303e08b533b133033b40233223b23e32231323223e0232b5220303323e6b392,0xb32f322c92cd2e1b3b32b322fd2c9f32fd377fd4172e0b3b32e3022b292b22f39292d8b22e4b2b2f6cf39fd378fd4182e2b2b22e1022b3e5c9f06b3b3cdb6b32,0xb3fd0fab32b39b39b3e0fd0acfd37ab3b32b32b3b32b3b3fd53ffd540070b4992e1b32b3292fd541b32b3cd22c9228822b32e2fd1b1b3e7c9f06b3b3cdb6b32b,0x32b329b32b3e02b32b3e02e0070b42299b3f32b39fd542fd543cdc9c9cd922b3922b3e0fd2cd9e0fd37b992e1b32b32fd544fd54588d2d2b39b39fd37cfd4192,0x2cdc9c9cdfd19c22b3f3222b3e02e1b322b3fd547fd548d1b3f04f04b392b32f322c92cdb32e2fd1b2b3b3fd2cef32fd37dfd41a2e2b3b32e1b322fd37efd41b,0xb32b39fd4ca22fd4ecfd4f8b32b3fd5092fd52e22f77cd22c9d722f1c2e3f0722f0e22fd5492e0b22e0fd2cff77f77fd2efd7f1cfd37ff1cd7fd41cfd54a22fd,0x54bfd48522fd4affd53f22fd544d7f1cf1cd7fd54c22f77fd508fd50a22fd520f77fd54722f77d722f1cd722f1cd722f1c2fd549d42fd54df0722f0e2f242b32,0x9fd54e22b3fd54f22b3f32b32fd550fd55122c9f0622cdb62e3c120b30fd380fd41dfd4cb22fd4edfd52f22f96c322c922fd5492e0fd55222f0902e1fd553fd5,0x542fd555fd5562f96fd5572fd558fd5592c9fd55a2c3fd55b2fd549f0e2c12e0b6f8af96f96fb7c3c9fd381c9c3fd41efd48622fd4b0fd54022fd545c3c9c9c3,0xfd50b22f96fd54822f96c322c9c322c92fd1b62e0fd552b329fd55c22b3fd55d22b3f32b32fd55efd55f22c9f0622cdb62e1f0e225fd382fd41ffd50c2e2fd55,0x22e3c2200fd54af40d78fd4c6b0fd38320c2289fd54bfd17bfd5600fd4e91fd38482c22fd196fd194fd54c0fd52b12a2b40ab40880ae088aa01210a2b2b222ae,0x22a2e1b22e2fd561fd5622e152e1f092022fd54922fd385fd4202e1fd0fa2b322f0e2e1fd386fd421fd56321122fd56422b410a1ab31fd1b7fd1b80101e2a181,0xe10a1a01e0afd56319028fd5650fd566a8f1920fd553fd387fd424f25c3]) c l6 n6
  have l7_9:=lSF2 r_d_7_9 1056 r_x_6 (dH r_P 2284 124 [0x229228822fd5655a2fd1b9fd56722afd568228982f19f192e2c22e1fd55422fd569fd56a2e298899a92a28898e022fd54e292a8a8e09889b08289828a88aa2af,0xd1b9a2afd1b9b082898282e10780fd56520cacafd56bc22fd555f25c3fd388fd4252b4fc620e0b42fd5659220502cafd56c22cafd56d22fd0b0fd56e2211c220,0x22fd55622fd56ffd57021120b45b450b400b4b4cab4c20e0b42fd54fb4fc620e25505501010205505010105020fd0b011cafd0b022ca21212b4ce20e0b402fd,0x566fd56722052fd17cdd22fd0affd57122fd0d1fd57222112c20022fd55722fd389fd4262112ce0aca0afd17c2afd1bbfd56102fd55822dd2e0f362e0afd568a,0x2cafd56c2fd17c522afd573a2fd1bbfd57422fd56222c22e2fd55922fd38afd4272e1b40e0b4ac1aac22a00fd550ce0808ae688aa01b9a210ae22ab9a2afd17c,0xfd561b92aacaac2fd5752dda2aac22f4bf4b22fd5512dd2ae3fd38baafd428caa2acaa2ae32ab9a2afd17cfd1bba2afd1bba2a2fd5622e0fd57622922882e089,0x82cafd56da2f48fd57122afd5732c3b62e2c22e1fd55a22f25fd5772e3b62e0fd0da2e0f19f1922fd56bfd56e22fd1bcfd57222fd1bbfd5742c392e1c22e2fd5,0x5b22fd578c32e3fd5642e6b9fd57622112e9fd55222fd38ffd4292b01881a11a28898e022fd55c2921e2891891e2818a181e2a1a1b0118982821210b4b40b400,0xb4b4b0b4c20e0b42fd55db4fd1bd20e2b050b050101020b050b0010105020b011b0f4222b02121b410aa11adb1fd55efd1be0101e6a181e10a0a1a1a1e2a1a11,0xaa1a11a2aac22dbdb22fd55f2fd1be21e2afd3911afd42c1e2a1aa1a1e2a1a1b011af42a2a2121033033b1383b10b133033b10b43e2b13e0b13223b263326b52,0x3523223e22fd1bf323e5532323e0232e135b223323e966332fd1bf3323e0fd395fd42e2e3fd57a22f0e223322cfb223e22fd1c032fd57c32f2432e0f41d08fd3,0x9620fd57d00fd17dfd57e0fd39782fd57f8902b1fd580d1fd1b80808b1e288b1b123032b10b1b4b402b12b1fd581fd1b8f05b32e6b32e15fd398fd42f22fd582,0x2e3f09023e62f0e3253e0232e0fd399fd430fd48722fd4b1b22b29fd50f22fd0e6fd581b22b2d022f2fd82292e2b322f0722f0e22fd5822e2fd2d3fd0e6fd0e6,0xfd2f1d0f2ffd39af2fd0fd431fd58322fd584fd4ce22fd4eefd57d22fd57fd0f2ff2fd0fd58522fd0e6fd53122fd0e6fd58022fd0e6d022f2fd022f2fd022f2f,0x2f0e22f2422f07fd5862d4fd58228fd5870fd588b18fd0ec09fd39bfd434f37c302fd5892fd5875b12fd0fffd58a22b1fd58b228982fd0ecfd170662e0882e09,0x2fd58cfd58dfd1c12622622fd58e2e1b18b18e0988998286868998298b188b1b12b1fd0ff62b16b12b1998286868982862262fd58f22928e10fd58720bebefd5,0x9070f37c32fd187fd39cfd435fd5922fd5879220502befd59322befd59422fd0b6fd59533220e0b42b4fc62fd596fd5972fd598322322fd599220e4be50be502,0x503030b450b45be0be0be0203030b40b40fd0b622be3223fd0b6b4b4be32232fd59ab4b4fc620e12fd588fd58a22052f33ddb52fd0b5fd59b22b5fd59c33220,0xe0b42b4ce2fd39dfd436f332322322fd59d2200b1be0b1f332b1f310ce20fd59e22b1fd58bb12befd5932f33522b1fd59fb12f31fd5a02e3f362e0dd2fd39efd,0x4372fd5a12e3fd5a22e10808b1e688b130b1f3332b10b1b1b4c1b40e0b1e22b1f33b12b1f33b12b1f33fd5a3ce00b1e3fd39fb1b1fd438beb12b1beb12b1beb1,0x2b1e32b1fd527b12b1f33b12f16b1f16fd5a4f31b12b1f31b12b1f31b12b12e2fd5a522dd22f36f36228982befd594b12fd103fd59b22b1fd59f2c3b6662e088,0x2e092f37fd5a6f372622622fd5a72e3fd0ecfd17022fd590fd59522b5fd59cb52f31fd5a02c39b5b52e1fd0da2e0b62fd5a8c32c3b522b522fd5a92e3fd57a2e,0x3332ebfd3a3fd4396622fd5aa2e03fd57c63326b523223e62fd1c23e22b229fd58f22b2fd59a22b2f39b22fd5a3fd5a5229f1022d8b60b2022c12e2fd3a4fd43,0xafd48822fd4b2fd51022f49c322f302e1f0902e1fd58222fd5aa2fd589fd58e2fd592fd5992f49fd59d2fd59efd5a22f30fd5a72c3fd5a922b62c122fd582f0e,0xf3ef49f49f6ec3f30fd3a5f30c3fd43bfd5ab22fd5acfd4d022fd4efc3f30f30c3fd5ad22f49fd53322f49c322f30c322f3022fd1c222fd5aa3353e0fd5ae3e0,0xfd5af3389336fd170323e02fd5b03e12322323e28938938383e2838b1383b13b13e2b13b13b58b583863b58b5832232fd5b122928e03393305033fd5b2336fd5,0xb3336fd5b4323e02fd5b53e12322320e265065060603030b40b4b5060be0203030b40b40b56b563663b5b4b4632232fd5b6b4b4fd1bd20e133fd5ae330533f98,0x336fd5b7336fd5b8323e02fd5b93e12322323e0fd5af3e0fd5b2335336fd5ba336fd5bb323e02fd5bc3e12322320303e6b1383b13b103033b10b43b1363b13b1,0x3e2b13b13fd5bdfd1be3db3e26fd3a636fd43d36363e2636b1363b13b13e2b13b13b56b563663b56b5632232fd5be22fd1be22dbdb3e093e0fd5b33e0fd5b73e,0xfd5ba36b6323e02fd5bf3e12322323e0fd1703e0fd5b43e0fd5b83e0fd5bb369323e02fd5c03e12322323e0fd5b03e0fd5b53e0fd5b93e0fd5bc336fd5bf336,0xfd5c032532f0e3e1223323e023b229fd5b122b2fd5b622b2f39b22fd5bdfd5be229f1022d8b622522f0e22fd3a8fd43e2e7fd5aab2e59f10b2b2d8b6b2f08b29,0x9b22b2fd47eb2e0fd0b8fd3a9b2e02b2b22b22b2b4007fd583fd5ab99b22b22e0f082e0fd5c1b22b2d822922b2b28b22e0b22e1b22b2e59f10b2b2d8b6b22b22,0xb22b22b22b2e22b22b22b40072e1f08f08b2f39b2f08fd5c2fd5c3d89f08d8b2b2f08f9af9af082b2fd4acfd2d79e0fd3aa99b22b22e2998b2fd584fd5ac]) c l6 n6
  have l7_10:=lSF2 r_d_7_10 1056 r_x_6 (dH r_P 1537 5 [0xb29b2f08fd3abfd43f22d899d8b2b2f43e0fd1962b2fd502b222b22e1f0ff0ffd196b2fd585fd5adb292b22f39292d8b2b22b22e0b222fd2d8f39fd3acfd4402,0xb2b22e5b2223e2233fd1c53e163b223307073e569336b63fd1803b483e26fd3ad3363e0b20073e569336b636363b43b43e463b433b20073e26fd3ae3e44633fd,0x5c39b2383fd05cfd5603e0b833b03e96363fd1ac3b203e0233fd196fd1943e5b53632323b23b43e62323e0223363326b523c12e03e123e9c1323e2232e0fd3b,0xfd4412e3fd5c622f0e2233223e023e02fd5c73323f2422326e10464634040646402690686226e026626e03e17373e173732237b43fc67303b223e001e03312b,0x23007340403dd0fd561fd3b1fd44204042c242403fd528ba424022dd02f4b2e2fd5622ef00f24221133fd3b3f952e4363326b522113ef002262e16426e9332e2,0x3023e823232b52203023e9fd5cb02c222332e3fd5cc22422fd3b4fd4442c22e362e0b562e06426e822b52662e0b5c02b566b5e52e7f0922fd5492e2fd5cbfd5,0xcc2e1c122fd3b6fd445223e323f24221132f1a3223f1a63326b522113ef001313113131e0346332398383223e021e0331337373e173736637b43fd1bd7303b22,0x3e001e03313313133131e03463323f9823db3223e021e033131473114fd1b7b3fd563724e027042707244b524e02b5c0270b42b4c17202131331e12023fd3b7f,0xd4463636121b0fd512323b9121b56b56f4222b022f1a2e1fd5642e0fd57a22f1a22312e0132e5112131fd3b8fd447121b0b9121f4222b02e0fd5c622f1a2e0f1,0xa2e11b0fd5d021fd5d121fd5d21b9fd5d32b0fd5d42f42fd5d52f1a22fd5d6221121e2b0fd3b91b0fd448121b01e1b91b01f17121e2f1722b0b011b02f1a112b,0x7fd0fefd5d7fd5d82e1f0e2e1fd3bafd449fd5d721122fd5d92263326b52e03e023e9663323fd5c723f1a3e023f1a332e51123e0fd3bbfd44a3636fd5d8323b5,0x6b562e1f1a22f1a2e1fd5d92236fd5da63fd5db23fd5dc3fd5ddfd5deb56fd5df6b5fd5e02f1a22fd5e123223e36fd3bc36fd44b36363e1b5363f17323e2b56b,0x56366332fd57c2f1a363326b52203023e61b4b41b4107b301e5b0911b0b61e221b01e0b0fd3bd1e121e5b0fd3be1e3b011411fd57efd1c781811919161e1b81b,0x411b31b911fd1b7fd1b81e5b91b01e2b9121e12fd5d71410170144bab3fd1b81b0e0212b04044040b04242e1028202292626e0221e371711717f1411be112b37,0x1017b41fc6131e101b9b904042b921404b9ba4242e102f4b2022dd2e5112e74b0e02e5112e310101e721212e210101e722112e54b9b92b92e8b02e34b0e02e9b,0x2e3c0b0b02c22edfd58222f092e7c1fd3c2fd44e2e0040070720bf22bebf22f14d5070020fc6733110e2220311372040070e0707204224e02baba070020fd5e,0x4733110e0220311377d57e0f997e0ba7b847e2272772772270b4b40b400b4e1b2b4b300fc60e0ce0e0fd5e400c6900b6b602020e0fd5e5f02b80fd5e631f02c0,0x2c2f2ad502020e34400c0c00e090e08040b802040770f14b8bebfbeb8f14d50700b80fd1c870073710e0fd565fd5870311302074fd0e1c70fd5e7fd3c4fd459f,0xbf3802020e3c7fd3c500c7fd45a0e220c7020c70770b5c7c7f0bc7c7b5f380700c70f4370073710e2fd566fd588024fd5e5004bafd106fd5e8fd3c6fd45bdef,171042]) c l6 n6
  have l7_11:=lSF2 r_d_7_11 1056 r_x_6 (dH r_P 2021 4 [0xfd589fd55322fd5e60fd5e7fd5e89fd0e3fd3c9fd45cf28c3007740044ba092c6c00310fd3ca0e02f0a422fd0e1fd5e922c7fd5ea20fd05f2e0fd5eb02e1fd,0x5ecfd5edc22c22e6f0a00c7e0fd5eec7c7fd5ef0fd1c922fd5f00fd5f120c7022c7c70fd0e100f0a00f0a0f0a020f0a0200220c722fd0e1c722fd0e10fd1c920,0x2fd56702fd58a0fd05f2e2004f0a24bafd106fd5f22c22fd5e5bf2f0af0a224e02baba22fd1062e0fd5f32e2fd5f4fd5f5c222c22e54ef422fd1ca2e0fd56822,0xfd58b2fd1062e3f02bf42fd1cbfd5e922442c0c02882e0986622b8c0c22c22e262262b8d522fd1ccfd5ea22baba2c0422fd10f2e0fd1cd2e2b8c0c222c02e782,0xfd1c1fc62e3fd58e22fd5542fd5e6fc622fd107fd5eb22fd5f2fd5f3229922fd0e3fd1cd2e1fd5f6fd5f72e19e0529929929929929fd58f29fd54e9e82299229,0xe2fd51322fd107fd53522fd107922992292e14f0a0e0f0a44ba89f02c02fd5f82fd29bfd5f9f2ab8bf4fd5ecfd108fd5eefd108fd5f444fd3c7b8fd3c8fd1ce8,0x89fd5f699866b0b0fd5f9b8c0c0b8b8fd5fbb8fd145b8e4fd1cffd569fd58cfd1ce6b0b06fd44fc0fd450d5b8d54fd5edfd081fd5effd081fd5f544fd0d9889f,0xd5f799866b0b0c0b8c0c0b8b8fd1d0fd56afd58dfd0d96b0b06229828822b8fd1c842fd10bfd5f02244224e02baba662e0c22e3b8b8622600fd5f144ba896f02,0xc0c222b0fd5fb22fd600112e3662e7b0e02662e06fd601332262e16ef10064e066cc460f0a0644664e066c006296608626e4316226e1260e0420f0a0244224e0,0x2c0c02082e0906622b8c0c22e2622640770040044ba09024e020bf0e12244224e02baba2082e0906622b8b82e1622620f0a20bfb52c7f0b22b5f38700733110e,0x222040fd5e527befd6030fd604def292c2fd3cbfd45d4bdf022bdbe7bdfd605c6fd1682c6f2afd606c07b827fd603bd7fd607fd15ac02c2fd608d57e5b8fd15a,0x77b547e0b67e0fd0da727b8727b57e3b8fd60977f14d57e227b8727b8b877fd56bfd59077fd113fd592fd55590fd5e620fd604fd605fd607f28c3fd3cefd45eb,0x4080b4b400b4e1b2b4b30e5c6900b6b6020fd180020d20e3f20fd3cf00f75fd45f020fd4b4020fd0eb20f0a20bf22fd0d8fd60b22fd0c1fd60c070020fd60d73,0x3110e4220311347200befd60e0fd60f202fd5e540e022bebf22fd0c3fd61020fd1102e0fd61102e1fd612fd6132c22c22e50be0be0bebf0bebf00bf00bf020b9,0x20bfbee102bf20bfbe02b9be2200220bf22bebf22be0d1202fd56c02fd5930fd1102e3f02422bdfd60bbd2bebf2d5d52bdfd1122e0fd614bd2e1f2afd4512c2,0xc22e6bde2bebfbdbebfbdbdbfbdbdbfbd2bdbfbd2bdbfbebdbebde2bebd2bdbebd2bdbdbf22bfbdbf22bebf22bebdfd1d12bd2fd56dbd2fd594bdfd1122e3b8c,0x227fd60c72fd60efd6102d5bf27fd1112e0fd61572e1fd3ccd52c22c22e57e2d5fd3cd7f14d577fd61677fd1d2727fd617727b8f147d57e2fd514727fd53672,0x772d527d5f1422d5f1422d57fd1d2272fd56e72fd5957fd1112e20e02fd618fd1132e3fd59922fd5562fd5e69220fd60d02fd60ffd61122f20fd61422f75fd61,0x52e1fd61afd61b2e1b4fd113fd61cfd113b40fd1c80b4fd1c8b4f20fd1c8b4f75fd1c82fd1c8fd59a2fd1c8fd54f0e2f20fd61e0f75fd61f020fd620020fd0eb,0xf750f200fd515020fd537020f7522f20f7522f202e1f020400707fd6120bfd5f2abebfbefd3ccf2afd3cd0700fd61a0fd61e733110e0d50e0fd6210f02f2a0f2,0xaf2a0fd56ffd59603113f14fd451bebfbed5f14d5c00c000707fd6130bf0700fd61b0fd61f73311d50e1fd570fd597031132090070720bf22bebf22fd0ccfd61,0x6070020fc6733110e222031133b80b9bffd6170fd62030fd6220211fd621121fd6232112e231ef1023fd6246332e2113ef00711cc11701170711bf11bebf11f1,0x4d571b4fc611701e031e7331e0322440e1420f0a0244224e02baba2082e0906622b8b82e1622672040070e0707204224e02baba070020fd625733110e0220311,0x3024e020bf0e0224e02baba20f362e0dd02e1def292c22e5b42002e70299220fd6252cedd22c6922b6b62e1fd3d3fd46222bd2fd0e1fd5e922bdfd60b2fd1af4,0x2f0bf382bdfd11b2e0fd627bd2e1f0bfd628c22c22e6bde2fd0aff0bbdf0bfd629bde22bdfd0e1bd2bdfd0e1f0bbdfd0afbdbdfd1afbdbdfd1afbdf48bd2bdfd,0x1afbd2bdbdf0b22f0bbdf0b22fd0aff0b22fd0afbdfd1d32bd2fd571bd2fd59bbdfd11b2e272c7fd5ea227fd60c2f99ba2f0bf0b27fd1182e0fd62a7b5b522fd,0x62bf38c222c22e1b522b57e2c7fd62c7b5f387e227c7727b5b57b577f9977f997f99727b57b5772f38b57f38b52b5f38b5e17fd1d4272fd57272fd59c7fd118b,0x5b522b50e02e0cedd2e1fd59d22fd55702fd5e7fd5eb220fd60d2cedd22f94fd62722fd0dcfd62a2e1fd3d6fd4632e10b4f43b40f43b4ddceddb4f94f43b4fd0,0xdcf432f43f392f43f320e2f94fd3d70fd0dcfd464020fd4b5020fd4f1fd0dc0f940ce020ce020fd0dc22f94fd0dc22f942e21fd62f21212e131ef1023fd63023,0x232b522113ef004bebd4fd1af2bafd117fd6312c6bafd60e72f9924fd11afd6322c200fd59efd558fd5f2fd60f02ce2fd631fd632fd5cbf16f160e02ce2ddf16,0xe0fd5a3f16fd5500909f8ccecef5bfd3d9fd46522b6c6c6b6fd19402cece220f0df01f01f0dfd51622cefd53b22cefd5cbfd6334be04ce24ba0ce0fd6343fd63,12994]) c l6 n6
  have l7_12:=lSF2 r_d_7_12 1056 r_x_6 (dH r_P 2266 30 [0x224e02bebf2fd1aff0b2deba2fcdfd1172e0fd635fcd2e1defd6362c2c22e64ef42fcdfd1d52fcd2fd573fcd2fd59ffcdfd1172e4baba22fd603fd6102f99f38,0x2de422fd11a2e0fd6372e2fd638f292c22c22e5bae34baba4ba22baba22baba22bae32ba2bae022baba22baba2ba2bae022baba22ba2fd1d62e0fd57422fd5a0,0x2fd11a2e4f362e0fd639fd1d72e1fd5a222fd55922fd5e8fd5f322fd604fd6112cece22f01fd63522f0dfd63722fd5cc22fd3dcfd4662e2f16f162f16e1fd63b,0x52f01f162f0df162f16fd5a52f16fd551fd63cfd63dfd63efd63ff0df01fd3ddf01f0dfd467fd48922fd4b7fd4d422fd4f2f0df01f01f0dfd64022fd641fd53b,0x22cef0d22f01f0d22f012fd5cc2e0fd642fb14074ba0fd63cdef292c22fd6432f83fd3de4be0e04be4bad1fd63d04404074ba0fd63edef2904be04bad1fd63f2,0xc2fd3df224e02bebf2cece224e02baba22f362e0dd2e2fd3e0fd468c22e64bec834bad1fd6402c2fd50404b904bad1fd641fd528c222b922fd64422112edb9b9,0x2b92b92e1fd64522332e3fd6422e9fd3e1fd4692fd4f32c2224efa0f4b4ef202d12e0dd22f162d12e2024e020bf42b9c80244224e02baba022dd220f4b2e1b9b,0x92b93b9212e1fd5762e582e2f28fd1d822fd5a722fd55a229922fd605fd61422fd116fd62722fd631fd6352c3b62e1f28fd6462e29929929929e2fd1d829f102,0x9f069e2c69c69e022992299c6c69fd51722fd116fd53c22fd116922c6922c62e14fd168bebfbdc044bdb84e0fd606bdbf4fd628bdfd629bdfd63644fd1d9bd89,0xfd64699bd66b0b0c6c6fd1dafd577fd5a6fd1d96b0b0622fd6492e2b022662e7b0b066b02e16fd64a62e0b562e06ef1022fd0da2e2c3fd1db22fd5a922fd55b2,0x2fd0e3fd1cd22fd607fd61522fd119fd62a22fd632fd6372c392e1fd64cc32e17b84e0fd6087fd6094fd62b7fd62c7fd638447c64e0fd15ab8fd15afd1dc789f,0xd64c99766b0b0fd2e3b8c0c0fd48ab8fd4d5b8e2fd1ddfd578fd5a8fd1dc6b0b0622fd64d2e2b022b5b52e7b0b02f422c22e0b5fd64e22b52662e0b5e8662b5e,0x22e1fd64f2e5fd5aa22fd6502edfd3f4fd46a2fd4b82e1fd6512e5fd55222fd6522e2fd633fd6422e9fd3f5fd46b2fd4f5124e021cc421fd1de1244b524e02b5,0xba2882e0983311b8b8331133112e13113720cc0070e070720bfb526bf62b5fc5070020fd1bd733110e3b5b50220311341017441144b5dbfd1be3131124e021bf,0x421f1b1244b524e02b5ba22db2e0fd1be23311fd3f6fd46d33112e131131e02b0fd600221fd623221fd62f12b9fd64422b0fd64922f42fd64d22f1a2e0fd6502,0xe9112fd3f8fd46e2fd4b9223e026fd601623fd624223fd63032fd634fd645b526fd64a62b5fd64e22f1a2e0fd6522e83223fd3f9fd46f2fd4f622323e0fd6533,0xe0fd6543e0fd6553e0fd656336fd657336fd658332fd659332f1a3363326b522113e523fd65363326b522113e1fd65a3eb23fd65463326b522113e46fd65b3e7,0x23fd65563326b5221133fd65a3e46fd65c3e723fd65663326b522113ed23fd65763326b522113e263e723fd65863326b522113e1fd65b33fd65c3e063e723fd6,0x5963326b522113e423e51e544116ba16181e23131771e06bf116fc57b4177110107311331e031e56fd3fb116fd47316161e23131771e06fd15d116fd16d7b417,0x7110107311331e031e26fd65d16fd65e16161e2313b5161b9121e23131b56b56b511636632b7112b732fd5ae2fd1e033b71b72b7fd65a1e34414414141e23134,0x1414141e231314e211434432b7112b732fd5af2fd1e133121e36916916161e2313b5161b9121e23131b56b56b511636632811293292833121e0bf1e0fd65d1e0,0x416fd3fc119911881e031e061e0361e0331e0316fd47011fc51e0fd65e1e04119911881e0361e0331e03bce56fd15ebcbc64bce21bc1bc3bc3bce36fd660bcbc,0x6fc5bce21bc1bc3bc3bc13bc131e569116b61b41b41e23131e36fd3fe116fd4741b41b41e231370071e26bf16bf16161e2313b5161be121e23131b56b56b5116,0x36632d1112b732fd5b22d133121e36bf16bf16161e2313b5161be121e23131b56b56b511636632b7112b732fd5b32fd1e233121bce26fd3fdbc6fc5bce21bc1b,0xc3bc3b5bc6bce21bc1bc3bc3bcbc6b5bcb51163663bcb71bc2b7bc2fd5b4bcfd1e3331b72fd65b1e36fd66116fd6621b41b41e2313b5161b41b41e23131b5b4b,0x46b511636632011b453b452033121e041170711bf116bf116fd3fd71b4fd66111701e031e061e0361e0331e03116bf116fc511ba1170711bf71b4fd66211701e,0x361e0331e031e26fd15d16fd66316161e2313b5161b9121e23131b56b56b511636632b7112b732fd5b72fd1e433b712b71bce26fd664bc6fd16dbce21bc1bc3,0xbc3b5bc6bce21bc1bc3bc3bcbc6b5bcb51163663bcb71bc2b7bc2fd5b8bcfd1e5331b72fd65c1e36fd40016fd4751b41b41e2313b5161b41b41e23131b5b4b46,0xb511636632011b453b452033121eab5161b91b41e23131b5161b9121e23131e0331e24414414141e231341414141e231314e211434432b7112b732fd5ba2fd1e,0x633121e36416416161e2313b5161b9121e23131b56b56b511636632b7112b732fd5bb2fd1e733121e36fd40216fd47616161e2313b5161b9121e23131b56b56b,0x511636632db112f1e32f982db33121]) c l6 n6
  have l7_13:=lSF2 r_d_7_13 1056 r_x_6 (dH r_P 144 62 [0x1e26916916161e2313b5161b9121e23131b56b56b511636632811293292833121e06bf11441e041e0bf1e0fd6631e04119911881e0361e0331e03bc11411bcfd,0x66011bcfd664bc114bc144116fd15ebc19911bc81e031e061e0361e0331e03]) c l6 n6
  have l7:=(LNa (LNa (LNa l7_0 (LNa l7_1 l7_2)) (LNa (LNa l7_3 l7_4) (LNa l7_5 l7_6))) (LNa (LNa l7_7 (LNa l7_8 l7_9)) (LNa (LNa l7_10 l7_11) (LNa l7_12 l7_13))))
  have n7:835=r_d_7.length:=by decide +kernel
  have l8_0:=lSF2 r_d_8_0 835 r_x_7 (dH r_P 5996 104 [0xe2450450e351001cc0055140014cc05404f2d4040e21401401400140040400420b0114b0c0141c044ba42400551002b70055150025b7b602f7a0520e021b72f,0x3c12f441b72f521b70014140014050e01f3d4ccbac014e01c00015e00e2f53f4c1f4dfd24ef541f610e245fd121f5505450e3100104044040e2140514f4e0405,0x4f4500450ba114ba4ba400551005f7b05f4f055f621f56f46f5710e2450450e25404f7c0053003f3f0055340034f3f4040e240403403403400340e0420ba4243,0x4233c0442c03405202f58002f5900553002500353f6322f6433f9c2b72f543b70e234340034050e03f654bb3c044346c0005f7d5b63505053f4cf9db73b7fd26,0x3fd2640e545fd125fd26505450e24040030034040e24054fcc0340534fd267004b50b54b54346305505f7e005f7f005533fcefd26bfd26cfd26d305545fd1e80,0xe25505f5505505fd2654fd1e804050e14054f9e04054f9f00450fd1e84fd1e84fd1e84fd1e8405505fd27005fa0055fd272fd273fd274fd27514410405001441,0x4e010140e144141fd27604404e0da04e00e21cc04104f7c04e104040e110514040544004404114e205105fcf05fd278055fd2791fd27a1344304050034344344,0x4430434434fd27b0e14404e0da04e00e24f2d04403f3f0434404040e140544030534004404e1344305505fd27c05f800533fd27ef8230144cc1404014414041,0x441440441040e014fd2801440440440440e2414014f4e04404fcc04e0f9e04e00e25101405404404404114e205105fd28105fd282055fd2831fd28410344bb34,0x403443404e03434034043fd2854430e1440440440e24404f450434034fd26704e0f9f04e00e25404405303404404e1344305505fa105fd2870533b9fa2305b4,0xfc7b4c1050b4b40b4050b4fc7b4ab490e0b4fc7fa3b4fc7fc705505505a59f2105a5b6b6051b7051f7b055f58055f7e05505050a5fd127fd27005a505101fcf0,0x5a0afd27cafc20a051051fd2810a05afa10fc211afc2afc2afd28a1fd28b105505505b159f2b05b15b6b6055f7a055f4f053f59053f7f05b4c105b4fc7055050,0x50b15fd128fa005b1505b10b1fd27805303f8005b40b4fc7b1fc20b105b105b1fd28203053fd2870b40b40fc2b1fc2b13b1fc239b4b4b13fa4fa53fc7fa6b4b4,0xfc7fc70e03e36f1133b5f3a3b23b273033fd28f73033f4c323f623e0f633e0fce3e2f18fd27233730373343fd27933f183373033473fd2833e04ba37b43fc773,0x3b2fd28a3e001e0331e4b0f2211d0f5f1b31b31e0b71e0f56121fd26b71011b771011fd2901e2f48fd2731e2fd27e71017114b91e1b917101147ba11411fa4b,0x371017b41fc7131e101070fd2910fd29220f540707fd293040070e0707fd29404bafd2954e0fd296baba0700fd2970fc7733110e3c6cb00c0dc0e32f3c00f46f,0x57002f6400fd26cfd26d0e2fd129fd2740e0fd27a0f82b800fd2840fa20fd28bfa50311317011fd29811b71707114117011707114114411baba71b4fc711701e,0x31e36f2611b5f79121c21e23131e2f48fd2751e23b91e1311331e030554b604050e14bb04054bb04054bb04050e1404040400480bb4bb4bb4bb405505fa705f,0x67055fd29bf83fa8fd29eb4c10505b490b4b40b400b4b48b490e0b49fd29fb49905505589058905190519058905890505050550859fa70585051019058089a08,0x1010a0a0b01189898fd2a01f841055055890589058905890539053905b4905b4c10505050550859f67058505808905303905b40b49b1080b10b103030b40b40,0x989838639b4b483f85fd2a339fd2a4b4b4990e03e16363b23b23e047303347306363e76fd29b3373037334363e073734637b4397303b2fd2a03e001e0331e2b0,0x1b01b31b31e2b0121e047101147101e2b0f831e2b0710171141717b011411f85b371017b419131e101204070070b8047b8040070e0707fd2a504baf024e0b8ba,0xba0700fd2a609733110e1c00c60e2b8020b8020e3b8fa80e0b80b80f84fd2a30311311417017011471141170117071141144116ba71b4911701e031e16161616,0x1e23131e36fd29e1e2311331e03050e05e0fd1f20e155bb05505fa95fd1f205050e1505050500550fd1f2bffd1f2bffd1f2bffd1f2bf05505fd2a805fd2a9055,0xf68f47f69f864bb4bb44bbfaafd2af4b64e0bb48485e04bbbb4bbf874bb4e0bb4548454545458484bbbb4bbbb4bb4bb48fd1f3989fd2b189fd2b28fd1f39fd2b,0x3fabfd2b5fac050e05e0fd1f400500505505fd2b755fd09f5fd1f405050e1505050500550fd1f4bffd1f4bffd1f4bffd1f4bf05505fd2b805fd2b9055f6af88f,0x6bfd2bd4bb4bb44bbfadfd2bf4b64e0bb48bb48fd09f4bbbb4bbfd2c05e04bb4e0bb4548454545458484bb4bb4bbbb4bbbb48fd09f989fd2c189fae8fd09f9fa,0xffd2c4fb0f8900451400144bb040e04e10e25101405404414e114e0140015440e2441f5a441fd2c84404040e35140040544004404114e205105fd2c905f6c055,0xfd2cb1fd2cc100144bb14040514414e014e000445f3b1404050e0144fd2cd144fd2ce044f9e00404e10e25101405404e104040e1140e1544040504404114e205,0x105fd2cf05f8a055f8b1fd2d2100453400344bb040e04e10e25404405303434434e034e000445f3b340405344fd2d3344fd2d40e04404040e1405440e05340e0,0x4404e1344305505f3e05fd2d60533b9fd2d7300344bb34040534e134e03400354400443fd2d8443fb10e144f9f00404e10e254044053034e004040e144040534,0xe1504404e1344305505fb205fd2db0533b9fd2dc359c15c155f3bc19c195e0c1f3bfd2ddc1f3bf3b5fd2705e0fa79b6b65fd2a8959fd2b15fd2b8959fd2c1f2,0x1f21595f21fd2c95fd2cf5f3e5fb25f21f219f21f219f219f219fb3fd2dff8cfd2e15fa05e0f679b6b65fd2a9959fd2b25fd2b9959fae5f3bc159f3bf2bf2b59,0x5f2bf6c5f8a5fd2d65fd2db5f3b5c15f2b9f2b9f2b9f2b99c1c19fd2e2fd2e3fb4f6df3bfd2e6c1c1f3bf3b5e03fd2723e0fd29b6fd164f113b23b230fd2e753,0x43034fd2e8bb3f68636fd2b33f6a3e0faff11f11363f11b23b2334303430fd2cb3f8b3e2b26f78b23f11646f1134f116f116366330f78c1fd2e9f3bb20cf53c1,0xb2cff78b2f78fb33f78fd2e2b2cf3f8dfd2ebcb3fd2ecd9fb5fb6fd2eff8dfd2eb3fd2ec1fd2731e0f83b0fd163f221b31b31f471e0fab1f88b01b0fd2c410fb,0x75141014fd2f1bbb9f221b01f22b31b31e2b91b9114101410b3b0d3b3b0f2211f22b0f22b0f22b0b0f22141f22b04b3d311d3fd2dfb3d3fd2e3b3d3d3b30d351,0xc110d3c1f6ef3bfb5fb6fd2eff5bf5c1f5d1d9f5df5bcbf5c00b8fd2f64bbb840fd2f705fd2f840fd2f90500fb8fd2fb4fd2fccbcbc6cb4bbc64cbf6fcbf8e0f,0x905f4ac1f4af50c1f3b00f8dfd2ebcff5bf5cd30fd2740e0fa8b8dccb0e2f69b80b8fd2b50f6bb80b8fb0cbcb0c60cb0e1fd2cc0fd2d20fd2d70fd2dc00c6c6,0xcbcbc6cbcbc6cbc6cbc60f2cf4a0f4af8c0f4afb40f09f09f8dfd2ebf5bf5cf51f8ffd302101f904bb141fd30405141fd30505101fd3064fd3071f266f264bb,0x146fd308f26fb910c1fbac1f3b1c1dbd9051f5dd33fd2eccf1fd2751e0fd29e6fd166f2616161f861e0fac1fd2bd313f89b9f26161f26b91c11e23131db6c16b,0x1163663dbd911c1fd2e13c1f6ddbd933fd2ec1f5df51f8ffd3024e21414e100404404114e200144bb0045140e610104041440015440e2441f70441fd30c0e35,0x140040544005105fd30d05fd30e055f911fd310114e014e00014140014400445b61404050e0144fd311144fd3124e10404404404114e2040040e310104040e11,0x40e1544040505105fd31305fd314055fd3151fd31614e034e234400404404e1344300344bb0045340e6404030334400445b6340405344fd317344fd3180e4405,0x440e05340e05505fbb05fd31a0533b9fd31b34434e0340034340034400354400443fbc443fd31d0e04e10404404404e13443040040e340403030e1440405340e,0x1505505f9205f710533b9fbd39e15995955b65e09b6fbe9b6b69b6f21955b69b69b69b69b65e29595959fd30d5fd3135fbb5f925f72fd323f73fd3259b6f2b95,0x5b69b69b69b69b69e15e295959595959fd30e5fd3145fd31a5f715b6595fbff74f93fc0b6fd32a99b6b65e06f11cf633b5b2d76b2346bf643bf6f186f183663e,0x3b23b23034303436363e1b23b2334303430f913fd3153e30d79fd32bb6b20fd164539b2fd164d7b2d7f723d7fbfb2fd1643fd32cfd32ddc3fc1fd166fd32ffd3,0x30fd331fd32cfd32d3fc1b0f22d3b011b9b3d0b0b3b011b0b0f5fb0f5fb041bf14b0bf1e2b31b31e2b01b010141014b31b31e2b91b9114101410b3fd16311d0f,0xd323b3d0f74b3fd163d0b30fd16351910d09fd332b6fd32ffd330fd331fd333fd3341fd3351fd166fd335fd333dcfd334c04dcfd336bffd337dcbfc0dc4b600b,0x8fd3384bbb840fd33905fd33a40fd33b0500fd33cfd33d4fd33e0fd1f705c39c3fd33f9b600fd32cfd32dfd164fd333fd334fd163b8cbcbc000dc0c3c00c0dcc,0xdcc0dcc0dc0e6b80b80b80b80e1fd3100fd3160fd31b0fbd00fd1f8c30c3f730c3f930fd1f7c3fd32cfd32dfd333fd334fd340fd341fd342146fd343bffd344,0x1bf6f794b6101fd3454bb141fd34605141fd34705101fd3484fd34910f1dfd34a9b619f76fd166051fd335fd1633fc1fd1646f26d9611b56f1d6f1d611b03663,0x1e26161e2313b91b91e23131f76fd16611f1dfd3253f1dfc0f76fd16633fc11fd335fd340fd341fd3420e2b050b050e220b00030030034003450b00e25020303,0x3400340e0220b022b032233c0242c03405202fd34b02fd34c053002500353fd34d22fd34e33cc2d3243d90e23fd34f4340505340505003fd3504fd3513c0643,0x46c0005fd3525b635050534b0d33d9b0cc0e150e05065fd135fa905650e26fd353056003fd34f0053b5060e250b00303006b50b56b56366305b005fd35405fd3,0x550533fd356b0fd357fd35830e2450b050e114415cccc0520b0fd3534040e2101015015040400480b011441bf14bfba42405102b705108bb02fd3590520e0212,0x121bb2fd35a10e2450b050e14e005303fd34f35bbfd35b4040e2404030303503500480b0424342334bf43bf05202fd35c02fd35d0530403322334bb43b70e15b,0x4f9ab4c1050b4f9ab405b400b4b4b0b490e0b4f9afd35eb4f9af9a0550505050505b059f2105b05b6b615905b0fd34b05b0fd354050e050b05fd136fd2a805b0,0x515b705150b0fd35c05b050b0010105050b0f1911f19b0f19b0f19b0fd35f1fd36010550505050505be59f2b05be5b6b6559053fd34c053fd35505b4c105b4f9,0xa050e050be5fd137fd2a905be5e0fd35905e003fd35d0530b40b4be0be0be0be03030b40b40fd170befd170be3bef1839b4b4be3fd361fd3623f9afd363b4b4f,0x9af9a0e03e56f1133b5f3a3b23b273033cc730334363e0fd34d3e0fd3563e0f18f6833733cc7303323e273734ba37b43f9a7303b2fd35f3e001e0331e6b0f221,0x1b0f5f1b31b31e021b011fd3641e0b0f471e321711bb71011717b01b011411fd361b371017b41f9a131e101070fd3650cc2040707fd3660cc0070e0707fd3670,0xbfbafd3684bf4fd369babb0700fd36a0f9a733110e5c6cb00c0dc0e2b8002fd34e00fd357fd3580e0fd138f690e020020b8b80fd360fd3620311311f3f711bb1,0x1701170711bf114bf11b0bb71b4f9a11701e031e56f2611b5f79121b01e03131e0b0f861e331e0331e030e24506500500505101fd36b15bbfd36c4e1040e2101,0x15015040400480ba11441bf14bf646405102fd36d05108bb02fd36e0560e0612161bb6fd36f1001400140040040440440e25101405404414e114e0140015440,0x14150e1441fd370441fd3714404040e110514040544004404114e205105fd37205fd373055fd3741fd37511881a11a28898e025e022fd3762921e28918915b7,0x15191991fd36d8189a181e3fd372151915a1a1b011889191989982815521212fd377192fd37819b18b18e0988955fd35925898996fd36e8689598289b188b1b1,0x2b15b1fd3738589b1562b16b12b159828898989896868982825562262fd37922926fd37a896fd37b89299fd37c8c129c1b6898e066065404643236e24040fd37,0x436364646e10269068622b26cf6b226f006e0266fd37d113316613663024e020542050244224e02baba2082e0906622f3f11b8b80202b82e000fd375020c022c,0x62202f2c2022d422006116b72e13e24bb34bb3434343430343034334334434343434343343034303e1b2484b54b543c0446c0343463b2fd1822b22fd377302c1,0xfd37eb6b20fd18253c132fd37ab2fd18233cf252cb3032b723b7344004bb4cc440fd36f0440e1446c04da4da446bbc0b60fd1fa056c12fd37fc1b6002cb65006,0xcf4e00e24bb04bb0e2fd35a404bb0fd36f44044bb4040e2404040400480ba42464640fd1fb202fd37802fd37b0fd1fa662b726b7]) c l7 n7
  have l8_1:=lSF2 r_d_8_1 835 r_x_7 (dH r_P 5843 25 [0xe2550550e25205cc0053003f3f0055340034f3f5050e250203003003400340e0220b822bf32233c0242c03405202fd38002fd3810530025fd382b600553532b,0x723b73cf242cb3bb0e5650650e260600340034003003b5060e250203400340030030e06b50b56b563c0646c034366305202fd3830025fd384b600553502fd385,0x533cf2bb2cb3432b723b70e035bbfd35b040e040454da04b050050054e003f3f05330503bb343408bb3053fd03e23b0cc0e04040e2404030300480b04243423,0x5202fd38602fd3870533223b45fd172f030550505050505b059f2105b05b6b6159052fd380052fd3830b4b40b400b4b4b0b490e0b42fd388b4fd17220e2b050,0xb05051515b70520b0fd38650b0010105020b0f1911f19b0f1922b021210550505050505be59f2b05be5b6b6259053fd381053fd38505b45c1b605b45fd172fd3,0x890e2be50be50525e0fd03e05303fd38705b40b4fd172be0be0be0203030b40b40fd17022be32239b4b4be32232fd38ab4b4fd17220e03e56f1133b5f3a33b2f,0x33b2cf33f3f363e37303733fd03e3e023e073734237b43fd1727303b223e001e033120fd37d720cc0070e070720bf224bf42babb070020fd172733110e5c6c,0xb00c0dc0e0d40e0f2c0202020e2202b82022031130014140014414e014e00045140e31415144fd38b144fd38c0404040404e0faa04e00e21010404e004e00404,0x50408140514054405440504404114e205105fd38d05fd38e055fd38f1fd39014e6948454f3d4fd3914fd39244bbbbfd2af4bb4bb8484545454548484ba4ba4b,0xa4ba48fd1fd989fd39389fd3948fd1fd9fd395fd396fd397fd3981e24bb14bb14141e2441441014101441414141e24141141014108484ba11464646c0141c044,0x8fd1fe112fd39982fd39a8fd1fe6801c1106c16fd39b12fd39c1151d3101d94e01014bbbb10f3f141fd2761e0bb14bbbbf871bb4bb141411cc1cc1134bb1f3f3,0x4141010141c04da4da146bbc0b6109fd39dc1b61c18fd1ff05101d31d91534e01414141e231318484b511434638fd1ff119fd39e39fd39f8fd1ff33fd3a01fd3,0xa1fd3a2115bbfd36c040e040454da04650e21cc0514e010501bb41410140e14fd0eb141f3f4040e2101040400480ba114646405102fd3a302fd3a405661218c1,0x191585189819a11a98898e099fd3a59e019919195f231519fd38dfd39389198919155891fd399891fd39e1fcf1e091899fd2b11989151915b71891fd3a38a181,0xe2a1a1b01189898fd3a61fd3a7189989b195f1285b19fd38efd394898989895e0896fd39a896fd39f899c18c199b1fd2788b1898899fd2b28989558955fd03e6,0x896fd3a485858b188b1b15b1565b16b15b159898686898986fd3a8fd3a969fd3aa9e18e06e13df36fd38ffd3956e1b226b24341654640303e016fd39b613fd3a,0xfd2796e0fd2b366046406543632664040646409690686fd202fd3a66e0b81e0661e3f0c1e0fd396b01b01b3121e0b0121e0f3f1e0b0fab1e32101140151e101,0xb011411fd3a8fd0fa01810919161e1b81244fd3ab150e0b8440b84e0fd3ac054fd3ad050fd3ae44baf024e0b8babafd203089fd3af990661122b8b80c80b8fd,0x390fd397c0c6c6c00220e0b812fd39c21fd3a1fd3a2fd27ab8e0fd2b5b8b80202e000fd204fd3a7fd3a9fd2036116fd3b011fd36401141105110501141144116,0xba019911081e061e2f1b1e0fd39861616161e03161e16fac1e361e0661e06fd3b00e2b050b050e3100100140014020b050b00e21001001400140050200220b01,0x1b0b0c0141c0b04f4222b005102b70055150025b7b602fd3b10520e02fd3b2121b72bb1d32cb14001fd36b4140505140505001fd3b34fd3b4b8c014bf41c0050,0x5155fd3b55b60e2b841d3fd3abcb1cc050e05055fd140fd2b705e00e31fd36b005105fd3b605e0050e210010050500550b811bfb8bfb8bf05105fd3b705fd3b8,0x55fd3b9fd3ba1fd3ab1fd3bb0e24506500500505205fd3b634435bbf3f4040e2404030303503500480b54b54346334bf43bf05202fd3bc02fd3bd0530403322,0x334bb43fd3be0e15b4f975fd3bfb4c15b6050b4f97b405b400b4b4cab490e0b4f97fd3c0b4f97f970550505050505e09f2105e0b6b6051b7051fd3b7559050e0,0x5055fd141fd2b805e001fd36d05155fd3bc05e105010105050f1911caf19caf19cafd3c11fd3c210550505050505659f2b0565b6b6055fd3b1055fd3b8359b45,0xf97fd205050e05065fd142fd2b9056506fd36e05635fd3bd05350b40b4b5060be0be03030b40b40b56b563663b5b4b463fd3c3fd3c43f97fd3c5b4b4f97f970e,0x3e56f11336f3a33b2f0033b2cf73033bb730334332fd3b233fd3b9fd3ba3e26f6a33733bb730363e373734637b43f977303b2fd3c13e001e0331e6b0f2211d0,0xf5f11b3fd20611b3d31e2b011fd3c61e0fd143f881e2211711bb71011717b511411fd3c3b371017b41f97131e101fd3c70cc7fd3c80bb0070e0707fd3c90bfb5,0xfd3ca4bf4fd3cbb5bb0700fd3cc0f97733110e5c6cb00c0dc0e0d40e0f2c020fd3ab0b80e0fd145f6b0020020e0fd3c2fd3c40311317011cc114170711bb1170,0x1170711bf114bf116bb71b4f9711701e031e56f26116f79112f0711c2d91e0b71e0fd3bb131e06fd2bd1e231e1331e03003400340040040440440e2540440530,0x3434434e034e000453400344b7344fd3cd34350e14404040e140544030534004404e1344305505fd3ce05fd3cf0533b9fd3d032885a52a28898e022fd3d12922,0xc1898c129a8a8e09889b0fd35c828955fd3bc2589899a88aa2a5a2a5afd3ce8589a5b08289828898989892e2fd3d289892b72553e2893893fd35d838935fd3bd,0x3539399398389b1383b13b13e3fd3cf353935b13b139828386339898939982832233fd3d389893fd3d42fd3d522923558e0398c135853303530334363e40303e,0x4463366302390383223e06b23323e1fd3d623e1663e0b0b0221212b0202540424b91214040b022b0b04242e1b32b3202820229232323fd3d71213b7331122325,0x414010424024e020542050244224e02baba2082e09033220e0244244235b8b8220202b8200fd3d0020c022c62e102023223fd3d823fd3d92e03fd3da0e033433,0x5330503343344336ba03293308323e1cc3e061313e11313663223e0663e023fd3d83161e03e24bb34bb3434303430343443443e143434343343034304343e2b,0x24843c0442c034b04243423302c1b203c1b2fd2072b22fd3d232fd3d3b2fd20734e03cf35303d932fd3d72fd3d93101bb4bb141b70141010141c04da4da14b0b,0xbc0b6102b7c1b61c18b7051441d935103cf1e24bb14bb14141b714114bb1fd3be313bb41414141e231318484b011434238b7112b732fd3d48fd208331b72fd3d,0xa10e2650650e351001cc0055140014cc05606f3f5060e210101400140060200620b01166c0141c0646e105102b70055150025b7b602fd3db0560e061b72fd3dc,0x16cf146bb1d90e2650650e314001400100106065060e2140014001010602006206c0141c064fd209116e20015006505102fd3dd02fd3de0560e06cf1cc641d96,0x1fd3df2fd3e0105b4fd1b105b4c10550505050505e09f2105e0b6b6051b7051fd3dd2590b4b40b400b4b4cab490e0b42fd3e1b4fd1b120e25505505101fd3a30,0x525e0fd183505010105020f1911caf1922ca21210550505050505659f2b0565b6b6056fd3db056fd3de35905b4c105b4fd1b10e26506505606fd3a4053535fd1,0x8405b40b4fd1b1be060be0203030b40b40fd17062636639b4b4632232fd3e2b4b4fd1b120e03e56f11336f3a3b23b233cc36363e17303733fd0eb363e2737346,0x37b43fd1b17303b223e001e0331e6b0f2211d0f5f1b31b31e0b71e0fd3df1271011471011cc1e427101711bb1717ba114112b371017b41fd1b1131e10170e02b,0xb70e0240e5c6cb00c0dc0e32fd3dc002fd3e002720bb0070e070720bf224bf42babb070020fd1b1733110e020e020220311311fd3d61e56f26116f7916161e23,0x711bb11701170711bf114bf116bb71b4fd1b111701e031e4311331e030034340034e134e03400354400443b7443fd3e30e134350404040404e0fad04e00e2404,0x3034404e00404050408440544053405340504404e1344305505fd3e405fd3e50533b9fd3e634e6d2484fd3e74fd3e8454f6544bbbbfd2bf4bb4bb8484545454,0x548484ba4ba4ba4ba48fd20ad28d2fd3e98d2fd3ea8fd20ad2fd3ebfd3ecfd3edfd3ee1e24bb14bb141411411410141014141441414141e3410141041418484b,0xba11ba4b0c0141c044ba4248fd173112b780fd17351c1102c1b7b682fd3ef8fd17321442fd3f0121b7251d32cb10e04cc4cc440cc0440e144b0c04da4da44b0,0xbbc0b60fd20b05b0c19fd3f1c1b6004e000b0d3fd365cbb050fd27b0e0bb04bbbbfd2c00bb4bb0e244cc0cc4404bb0f3f44040e2404040400480b0ba4b0ba4ba,0x4ba40fd20bb009fd3f209fd3f30fd20b9fd3f4fd3f5b0fd365b0fd3f68c19e0fd3f7d2c19b689589859a55ad28898e0d29fd3f8d29989989a95f2385a9fd3e4f,0xd3e98989898989b0b789b0fd3f25e0afd27c8a898899fd2c18989b089b0fd3868558955fd183a88aab0a5a5a5b08b089898fd3f9b0fd3fab039939395f123539,0xfd3e5fd3ea39893989399fd3ef399fd3f335e33f803e093899fae39893893fd3878353935fd1843838b1383b13b13e2b13b13b58b583863b58b583fd3fbfd3fc,0x39fd3fdd2d2998e03e2df3e0fd3eb3636332f0033b2cf334335334030332fd3f033fd3f4fd3f53e26faf330334035363e30303e04630d2390383fd20cfd3f93e,0xb833b03e022b0b01f0c1b0b9fd3ecb0e1b3b02fc82b0b3d3b011b011b0b0ccfd27eb0e0fd2c4b0b0221212042402544040b54b54b0b0fd3fbfd1850b08b00d2,0xb09b03b03e0b8b0fd3feb8fd3c60b84e0fd18d054fd3ff050fd40044b5f024e0b8b5bafd18708d2fd401d29033b0b022b8b80c80b8fd3e6fd3edc0c6c6c00b82,0xd42b80f2cb822fd36500f82b8e0fb0b8b822020200fd20efd3fafd3fcfd1873b0b03fd40213433510033403343305330503343344336ba03d2933083b03e31f1,0xb133fd3ee3636332f0733c2d9331b713b0fd3f6113e06f8933631313b0b03e1b03fd4021e2445141414414414514fd40314414114114414414141e2414414141,0x4114544141fd4044e2114e22d1112b722fd4052d122121303430343e244344343434343e24434e034e03044c1b634e00544c834fd1954343434343df443e0df3,0x434e53443b2fd196b9b2fd194fd4063fd194fd407b2fd19633b9fd40831e30101e041414141e1441441e0fd1951e44410151140411411fd409d1010f0f1e1014,0x1e34f5a14f7014141e24141014101441414141e244144114101410b3424ba114ba424bac0141c044b3fd20f112fd40ab32fd40bb3fd20f2b301c1102c12fd40c,0x12fd40d1151d3101d94e0004e0cc4404054e0fc94e2da4e2b6004c1440044df44f0c0e2440440e240404044040e24040404004404e50d1202fd40f02fd4100d1,0x2e2011011f0c11050114141401f0ffd211110501e141e5fd40441414141e13411441e44411fd411fd1951e00141410141f1b0101fd4124f1e1c044146c010f0f,0xfd414c1b61c1fd195fd19505101d31d9153441e24fd2c814fd30c14141e231341414141e0f1b1fd4041341f1b34fd4151b54b54b51143463fd195fd19511f0ff,0xd4163f0ffd417fd195fd19533fd4181fd419fd41a14e5f1e4ecb74e354ef0154e4fd4154e92d12e0fd41b22fd41c2d12e21aa1ac11f0315a5a1f231af9bf0faa,0xfd19f5e0f0ff9bfd41df0ff9bf9b151915191e2afd2c91afd30d1e2a1a1b7b7ab619a91b6155afd4061fd40aafd40f1fd416a1a115b71b715a1f23afd41b1f48,0x11afd19fafd19fafd41efd41f1fd4201fd421b15b19b15b19b1e3f6cb1b1fd30ebeb1beb1beb1beb1beb1beb1b1fd405f12b1b6b19b19b1b65e0b1fd407fd409,0xfd40bb1fd410fd411fd417b1f9bf0fc1b1c1f9bf9bb1e155f12b1fd40555b15f12b1fd41c5b15b15f31b1f31b1f31b1f31b1f31b1f0fb1fd422fd423fd424fd4,0x25f9bfd426f0ff0ff9bf9b5e0]) c l7 n7
  have l8_2:=lSF2 r_d_8_2 835 r_x_7 (dH r_P 5345 53 [0x3636fd2cbf91040422b566b5b222b24341254240303e012fd40c213fd41840254240322322ba4ba40f0ffd427fd2110fd19d5f0ffd19de0fd41efd41ffd422fd,0x19dfd428c81e0fd429fd4281e40101e0b91b01b3121e0b9121e0f1b1e2210151140ba11411fd423fd19c01510f0f1f9b1fd4291e1c810fd42a4e0fd42b05244c,0x8150e0fd4084e0c8050fd42c44bafd42d4e0fd42ebabafd21305f0ffd42ff0ff9b0fd428df110b80b8fd2ccfd31022c0c6c6c00220e0fd40812fd40d21fd419f,0xd41a022022fd214fd420fd424fd213fd42811fd4300114110511f0c11050114114411baba01f0ffd21111051e0df1e5b5161b9121e03121e3211fd0f41fd421f,0xd425fd1a01e0fd4301414141414414e014e255145144fd431144fd43214114114414414141e241441414141141414b744141f234e2114e225112b722fca2d122,0x12110144bb141405144f1e14e1da14e1b61044c1b614e00514f0c34df1e24414414141e231341414141e231314e211434432d1112b732fd4332d133121044044,0xfd4034e1042fd431440fd21600144144242df4e3025404e10024e124e0040254e02ba4e22e1022fca0252112021e00fd28000c8004fd2cd04fd3110e24040440,0x4400fd4345440044fd435bb4040e24fd403040c844fd4360440c844fd437fc9004400c80420ba424ba44244bac0fd438b6442c044fd439da0fd216202fd43a02,0xfd43b0fd2162002c1fd43cb600fd21652c122b722b72cf002cb254e01014141014414e014e01044c1b614e00514b744c814114114414414141e2414414141411,0x41e0f0c44141f0c4e2114e2b3d1112b7b32fd43db3d12212134434e52fd43244b2fd1a73342c8134214e30404e13324e0040254e124e322022fca0252e11201e,0x13e24fd2ce34fd312343434343034303433433443434343434334303430343343b24b54b54b543c0446c034344634b2fd1a72b22fd43e302c1fd43fb6b20fd1a,0x753c132fd440b2fd1a733cf252cb3032b723b734e7fc94ed54e0fd4364efb1fd4414454e92d12e0fd44222f952d12e35e0151919151b7f231b6a919ab61551b7,0x2fd43a1b72fd43e1aa1a11a2aac225522fd4442fca21fd28111f2311afd2cf1afd3131e2a1aa1a11b71515b7afd4421a1f23b011af42a2a2fd445121b7b15b19,0xb19b15b1fd405f12b1b6b19b19b1b6255b1fd4332fd43bb1fd43d2fd440b1fca2fcac1b6b1c12fd446fcafd447b1fd282b1b1f12b1e0f8ab1b1fd314beb12b1b,0xeb12b1beb12b1e3fd40525e0f12b1f952b15f12b1fca2b15f12f31b12b1f31b12b1f31b12b12e2fd44822fca225536632dfb566b5b222f0022b2cf22c83e0223,0xfd283dff8bfd3150404424040252332e0ba424022fca0252e2fd4452e11e022122df024e020542050244224e02baba2052e0fca022110b8202c82c62c0022d42,0x20f2c002e1fd284c8fd2d2fd3162002e51123e24454343434343fd449443345343343344344343434343e243434434434434fd44a3454e534432d12e0fd44b32,0xfd44c2d133223343434343e244344343434343e24434e034e255344fd44d344fd44e3454343434343f1244334f123434e63443d1d1b9b9f04f343f04f125533b,0x9fd44f31414e20404e62fd44d44b3fd218344314b94b9c811424e10254e0012414e3b9b90b95b90f04b9f34fd450d13e2b9c801e24fd2d314fd3171414114114,0x10141014141441414141141141141014104141b3424b0ba11ba4b0c0141c044ba424b3b7112b7b30b751c1102c1b7b6b32fd451b3fd21821442fd452121b7251,0xd32cb100440b94f0c4b90504e4b905b9b9f04f340330b9c830404e4fd44a4e104d1fd44e440fd219344b9344004b94e00c84044b9b9fd453d133004e100440c8,0xe04fd4544fc9bac04e1b9c00fd21905b9c1fd1acfd455c1b6004e000b9d3c8cbb950e24fd2d404fd3180e24404404044040e2440c844fd441040c84fd44a004,0xba0baba4b9ba4ba4ba40fd219b90fd1acfd4560fd1acfd4570fd219fd1acfd458fd459b9c8b9fd45a5aa5ac1f34f34fd45bfd45cf04c1f34b6af34a5f235af34,0xf04aaf045e0f04f34fd45df04f34f34a5a9a5a9ae3f3eaafbb5a5a5a5aafd44bf23ab6a9a9ab6afd406b9b7ab7b9fd4565e0ae25f23afd4425e0f23afd44b55f,0x4ab9af04af04afd45eb9fd45fb9353935393e26fd2d636fd31a36363e26363fd44cf123b669396b63fd407fd450fd4513fd433fd453fd45735e3b1363b13f12,0xb1f95335f123fd44c35b13b13b56b563663b56b563fd460fd4613f34fd462f04f04f34f345e03e30303e1636332f0033b2cf334335334030332fd45233fd458f,0xd4593e00353340323e24630f043f340353fd21afd45e3e0c833b93e01b01b0b9b9040422b9b0b0d0b3b92fc82b9b3d3b911b911b9b9c822122140254240b54b5,0x4b9b9fd460fd21b0b95b90f04b9f34b93b93e0c8b90fd4634e0fd46405fd465f0cf0c4c8050fd46644b5fd4674e0fd468b5bafd21c05f04fd469f04f34033b9b,0x90b80b8fd2d7fd31b22c0c6c6c00fd44f2d42fd21d0f2cfd40822c800220220fd21dfd45ffd461fd21c3b9b9303343305134335100334330503343344336ba03,0xf04f3433053b9331313e3636332f0733c2d9331b713b9fd45a11321331b9b93e1b93133133fd449434343433443143e0df113e1035303343443e140303531134,0x3ba33434220353023fcb3343e10331fd28511f1b114fd2d814fbc14141e20b75141014b7bb13134141414114b71141b714b7f1e101410b73fd449131f1bb54b5,0x4b5114b5c0b7b6141c044b7da34b532b7112b720b751c1102c1b7b632fd46a2fd21f314431b72fd46b13cf10351d93e343434343e0b734433443e30303e04030,0x353443e44430203223e043303e54fb134fd31d34343034303434343e14343434334303430443443e2b24b543c044b5c034b54b5434b53302c1b203c1b2fd2202,0xb22fd46c32fd46db2fd22034e03cf35303d932fd46e2fd46f3ac12fcbafcb2c1a5a9a9a5afd44bf23ab6a9a9ab6afd40f2b7ab72fd46c2552aa5a52a2aac2255,0x22fd4702fcb2afa1aaf23ae0fb2aaf925a2a5a2ae3fd41b2a5f23afd44b25e0f23fd1bba2afd1bba2a2e1353939353fd44cf12b1b639b193b6b1fd4103fd46ab,0x1fd43d3fd46d355b1535b1c13f033fd28733f1233b1fd2db3b1f713b13b13e2b13b1b13b13b1fd41c3b13f123fd44c3535f12b1fcb3b13f12b5b1b5b13b1b53b,0x5b1b5b132232fd47122fcb22553e3b5363b2323e0f1b2323e40303e040303523e34b53023fcb0353223e023323e01b0212b92b02d0b322b3231b7132fd46e114,0x24010414325b9e104042e011242404025b54b542e10252022fcb2323e0224243254240e1b8202c82c62c00220232fd46b232fd46f0e024e020542050244b524e,0x2b5ba2052e0fcb03322fa2c8fd2dcfbd2e0002e23223e0df133133b536323232113110334330533050334334433b5ba032fcb3305323e3233113223e123fa3f,0x32f32fd29fb6f06fd2ddf06b6fbefd35efd376fd388fd3a5fd3c0fd3d1fd3e1fd3f8fd472fd473fd474fd475b6f06f06b6fd41df32fd444f32fd45df32fd470f,0x32fd476f32fd477f32b6f06b6f06b6f06b6f06b6f06b6f06fd478fd479fc8fd47afd47bfd47cfc8f03fc8fd0fa5fd47cb6e02c22c22c22c22c22c22c12f00fd2,0x21f032c1f00b6252cfcf22f00fd478fd4792f002f00fd28afd17bfd17bfd2a0d7f40fb3f40d7f72fd47d52925fd47e9fd35f22fd3a6fd3c122fd3f9d7f40f40d,0x7fd47ffd406252fd480fd17b5fd41efd41f22fd445fd17bfd45e22fd17bd7b6292b6f409d722f40d722f402fd481d42b7f072b7fd4822fd4812b71b021211b92,0xb02c22d3d322fc82f6022f60b7fc81e2b0fd2df1b0fd3231e221b015191519b91b01e2b91211fd483151b715b011b0d022b0b0b6191b6b092b7fd4822b71b71f,0x7b72d4b72d4c1b62d42f09552c125fd484fd4859fd48629fd487fd4885fd4892fd40ffd17cfd48a5f2325fd48bfd48cfd48dfd48e2b6f25fd48f9f2129c3fd4,0x90b6b62fd481f002b7b72c22c22c22c22c22c22d4f2c22d4fd47afd47b2d42d4fd28bfd17cfd17cf84c3f25f8cf25c3f73fd36022fd3a7fd3c222fd3fac3f25f,0x25c3fd42022fd17cfd45f22fd17cc322f25c322f252fd4812b72b7fd4912b7f07fd223151b79fd492191b75fd4931b71b75f23151b7fd494fd4951b6b0b79f21,0x19b0b7b6b61b7b72b7f001b021211b92b02c22d9d922fd47c2f0721e2b0fd2e11b0fd3251e221b0b91b011fd42111b71b9121b011b0f1d22b02b71b72b7fd491,0x3e26fd2e236fbf3539353936363e2636b53633fd407353fd49635fd422323e2f003233b6696b639b56b563663b56b562fd497d43fd498f072fd499f00fd2242f,0xd49afd49b2fd4973fd4982fd22122f0022cfcffa4fd17dfd17df85d0f41fd2e3f41d0f74fd36122fd3a8fd3c322fd3fbf6022f60fd49c52925fd49d9d0f41f41,0xd0fd42322fd17dfd46022fd17df6022fd17dfd49efd49f252fd43dfd17d5d022f41d022f41d022d0d0b6292b6f4192fd49afd49b2fd4a02fd4a12fd4a2f60fd4,0xa322f602f602f07fd4a12fd0fafd0fa2d4fd4a02f03fc8f032c1252c1f60b625fd4a4fd4a59fd4a629fd4a7fd4a85fd4a92fd410f33fd4aa5f1225fd4abfd4ac,0xfd4adfd4ae2b6f37fd4af9f2b29c3fd4b0b6b62fd497f002fd4a0fc82f09552c12d4c1b62d4fa5f33f33fd2a3c3f37fb4f37c3f93fd36222fd3a9fd3c422fd3f,0xcd422d4c3f37f37c3fd42422f33fd46122f33d422f33c322f37c322f37c322c32fd4972fd4a02fd4b1fd4b22fd4b3d4fd4b422d42d42f09f09353fd4b59fd4b6,0x393fd4b75fd4b83fd4333fd4b95f12353fd4bafd4bbfd4bc3b66fd4bd9f2b396fd4beb6b62fd4a1fc83fd498f002fd4bff07fd2213e26f6d36fc036363e2636b,0x5363fd425323e2f07323b56b563663b56b563fd4982fd4a12fd4b1fd4b22fd4c022f0722d9d9fa6f39f39fd2a4b6f10fd2e6f10b6fd32afd4c1fd4c2fd4c3fd4,0xc4fd363fd379fd38afd3aafd3c5fd3d5fd3e2fd3fdb6f10f10b6fd4c5f39fd4c6f39fd426f39fd448f39fd462f39fd471f39b6f10b6f10b6f10b6f10b6f10b6f,0x10b6e0fd221fd221f03cf5fd4c0fd221fd4a2fd4a3fd4b3fd4b4fd4c03e56f11336f3a33b2f0033b2cf3343fd3b9fd3ba33fd3563e06fd2e73e1fd4c7730363e,0x173736637b43fd4c87303b2fd47d3e001e03313e1fd4c73e04363ea46336633239b23832236b23e123303e066323ec6f11336f3a3b23b233436363e37303e0fd,0x1c5363e073736637b43fd4c97303b223e001e03313e2df3e0fd4ca3636332f0033b2cf3303fd3f4fd3f533fd3a03e06fd2e83e2433fd1c563e54633939b2383f,0xd188fd47e3e0b833b03ed636332f0033b2cf3303fd458fd45933fd41833df3343323e04633fd1943fd4cbb23fd1963fd196fd47f3e0fd40833b93e6b5363b232,0x3e002323ec43e0df23e14b53323fd4ccb23d13223e023323e1034343034e134e034403c144304430443df3430343df343343344344343434343e143434343443,0x43df343e0df4e53443b2d12b22fd48032fd496b2d133223e36fd2e936fd32b3fd4c8393fd4c939363636363e1b53633fd4cb3f433fd4cc3f43fd427323f00323,0xe3b6696b639b56b56b56b5636632fd4cdd42cfcf53fd4cef072fd22122f0022fd4cffd4d02fd4cd3fd4ce32f002cf3326fd4d1623fd4d2223df32fd4d3fd4d4b,0x526f1162b5f3a2b2cf2e0f00b222f0ef8dfd32c020b83636fd408020fd428323c022c6b56b56022d402f2c2e0fd2252e1fd4812e1b722fd4d523fd4d636fd4d7,0x63fd4d823fd4d93fd4dafd4dbb56fd4dc6b5fd4dd2fd1c222fd4de22cbcf52fd4d5f0e3e26fd2eb36fd32d36363e5b5363c2323e6b56b563663366332fd4cd2f,0xd225332fd4972fd1c233fd4d6fd2263e0fd4e13e0fd4e23e0df3e0fd4e3336f11336f3a332f0033b2cf32f0e33131313133131313136633663323f0723d93223,0x23fd49823fd227332fd22613b723fd4d611b711b711b711b716b716b712b712b73d9cf51b7f0e1e26fd2ec16fc1161613131e1b5161b91213131e2b56b563663,0xb511632fd4ce2fd22732b7112b72fd4d6b7fb5fd32f121b03636121b03636b9121fd429323b9121fd4e4323d022b0b56b56f4222b0b56b56b322fc8b32d32e0f,0xe2e1fd4822e0fd49a22f0e2b22cf2b222f00221122fd4e522fd4d513b733221e2b0fb61b0fd330121b0121b01e5b91b01b9121b9121e6c222b0f4222b0b011b,0xb011b022fd4cf2f0e22f24f0ef0e11f242b72f0e112b72fd4d5b72fd4e6b7fd4e71b7b73e26fd2ef36fd33136363e6636b5363c2323e6fd4e8323b56b563663,0x3663b56b5632fd4d02f0e33f242fd49b2f24f0ef0e32f0e2e0fd4e93b7fd1c02fd4eafd4ebfd4ec2fd225fd4d51e5b0f2211b0f5f1b31b31e221b01141e0b0fb,0x71e121e0b771011717b011be11fd49cb371017b41fd4ee131e101]) c l7 n7
  have l8_3:=lSF2 r_d_8_3 835 r_x_7 (dH r_P 3704 8 [0x1e2f0c1e0fd4efb01b01b3121e2b0121e001e0b0fd2f11e121e1411fd18d1e1b011411fd49dfd22881811919161e1b81eab91b01b3121e2b9121e001e0211f0c,0x1141ba11411fd49efd1b7b31d111fd1b81fd4f01fd4e81e1fd4f11101410141e24414414141e241414e114e014401c14410141f0c1410441f0c441041414141e,0xf0c14141f0c4414e2114e2b3d111d1fd483b3d1fd49fb3d1d1fd4e41fd4f111b021211b92b02c22b7112d322fc82f6022d3d351e2b0f6e1b0fd3321e221b01f,0xd4ee191b719b91b01e2b91211fd4f01f431b71f43b011b0d022b0b0b6191b6b092b7fd4e92b71b71f07b72d4b712b0fd4f2221fd4f3221f0c12b9fd4f422b0f2,0x222d0f5f2b3fd0fa2e0f60b322f0ef5bfd333121b0020b8b9121fd4f1020f4222b0c022c62e2fd4a022fd1b6202f2c2022d422fd4d512b722fd2261b0fd4f521,0xfd4f621fd4f71b9fd4f82b0fd4f92f42fd4fa2fd1b622fd4fb22fd4d5f0e2cbd351e2b0f5c1b0fd334121b01e5b91b01b9121e6c222b0b011b0b011b02b7112b,0x72b7112b71b7b711b711b711b711b716b716b712b712fd1c03b7f0e1d9d351e26f5d16fd335161613131e1b5161b91213131e2b56b563663b511632fd4a12fd1,0xc032fd1c0112b72fd226b702400fd2290e0c80e0fd4fd00c6cb00c0dc0e22fd3e002fd34e20fd22a0070e070720bf22bebf22b8fd4fe070020fd4ff733110e02,0x20311320fd22a244fd5000fd5010e04fd5020fd5030fd50444c0f024e0b8c0bafd113089fd50599066b0b022fd293b8f0ab8c0b8b8fd2f6b8b8c0fd338c222c2,0xfd36622b8fd3c822b8fd50600b8c0b8c6cbc6b8c0dcb80f2c2b82d40fd36520b8022b8fd22bfd484fd4a4fd1136b0b06fd500fd229fd501524f0afd507f0afd5,0x82f0afd509fd50a4fd50b2c0f02fd50c4da24c0fd50dc0bb2fd1138fd113292fd50e9fd50f282fd4d7fd4d12fd4f5fd4f2fd510b8f0ab8c0b8fd511b8c0fd51,0x2c2fd22b22fd513c2fd51422b8fd3c822b8c0f02f02c0c222c2fd42a22f0afd46322f0ac022c2c022f02c022f022fd22b2e0fd48522fd4a52fd11322fd4d72fd,0x4f52fd515fd5164e3bb44bb8bb48bb4cc4cc4bb4bb4e39484f0a4f0a4f0a4f0a8484c04c04c04c048fd22b989fd48689fd4a68fd1139fd4d1fd4f2fd22bfd517,0xe02b8fd22b220c802fd519fd51a22c6cb22c0dc022022fd3d922fd39c024420fd22c420fd51b0244224e02baba2082e0906622b8b82e16226b804070fd5000f,0xd50120fd22c00707fd51c0bfb8fd51dbebfbefd51eb8fd51f0700fd5200fd521733110e5c6cb00c0dc0e0d40e0f2c020fd3ab020b80e3f2afd2f700d5fd3390e,0x220fd3ac020fd18d0fd487fd4a703113fd500fd22bfd501cc2bf0fd5220500fd523fd524bffd5252d5f2afd526bffd5272bfd5fd528d5fd5290fc6052fd1c82f,0xd52afd1c8fd52b002fd4d8fd4d22fd4f6fd4f30e2f2afd52c0d5fd52d00fd52e00fd229020fd52f020fd18dd50f2a0e2fd42b020fd4640200220d522f2ad522f,0x2a0fd229202fd48802fd4a80fc622fd4d82fd4f62fd530fd5310e255055005005050505055050e2505050500550d5bfd5bfd5bfd5bf05505fd48905fd4a9055f,0xd4d2fd4f3fd229fd5320e12b8fd533220fd5342c8fc922c6cb22c0dc022022fd46f22fd40d024e020bf20c80244224e02baba20d12e0fd53602e1fd2f8fd33a2,0xe500fd502fd507fd503fd5082fd51b0fd52205c8fc9c8fc92f38f0bfd537f0bfd5382f0bf38fd539f38fd53a0fd1d7052f432fd53bf43fd53c002fd4d9df2fd4,0xf7f0c0e2f0bfd2f90f38fd33b0e220fd3ad020fd3fff380f0b00c800c80c8020c80200220f3822f0bf3822f0b0fd22d202fd48a02fd4aa0fd1d722fd4d92fd4f,0x72fd53dfd53e0fd5094e0fd5230bf0e0244c80c820c8bafd53f4e0fd540babadd0ddf16fd541f16fd5420fd4dafd4d3b9b90b80b8fd294c8c8fd2a5fb8fd33c2,0x2c0c6c6c00fd5432d42fc90f2cfd40802c8c8220f29dedef29c222c2fd42c22c8fd46622c8fc9fd48bfd4abddfd4dab9b9fd5442bffd504fd50a4fd50b24fd51,0xcfd524bffd525c8e052badefd5454fd54624f29fd547bafd5482ddf4bdd2f162fd549f16fd54a2f4b2fd4dbfd4d42fd4f8fd4f4fd54bfd54cfd54dfd54ef29de,0xfd2fbdef29fd33dc222c2fd36722fd3aefd3c922fd400f29dedef29c22fd54f2c2fc9fd55022fd551fd46622c8c222c2f2922def2922de2fc92e0fd48c22fd4a,0xc2dd22fd4db2fd4f82fd552fd55300440044040404040440440e24040404e90044c1b644040544004e0c84e0c844004404e004040c8040f4b440c8440c8440c8,0x440c804404e50d1b90d1fd48d0d1fd4ad0ddddfd4d3b9c8b94e3fd2fc44fd33ebf4bf4bf4bf4bf4bf4e3d1fd5544f4bfc94c84fd4544fd4374c8ba4ba4ba4ba4,0xba4ba4f4bfc9f16f4bf16fd48ef4bf16fd4aef4bddddfd4d4fd4f4fc9fd5552bff02fd50c4da24fd51dfd526bffd52724fd1affd537fd1affd5382fd1affd53f,0xfd5454fd546cbdccbb62fd1db8fd1db292fd5569fd557282fd4dcf112fd4f9f22fd295f02fd1aff02f02c6cbc6f02fd558c622c6fd36822f02fd3ca22f02cbc6,0xc6cbc622c6fd42d22fd1affd46722fd1afc6cb22cbc6cb22c6cb22c62fd22e2e0fd48f22fd4af2fd1db22fd4dc2fd4f92fd559fd55a2fd4feb8fd50dbabb2baf,0xd51efd528fd51ffd5292baf99fd539f99fd53a2f99fd540fd547bafd548cbe0da2fd1d8fd0dafd1d82b62fd55bb6b62fd0da2fd4ddf3a2fd4faf5ffd296b8f99,0xb8c0b8fd55cb8c0dcc222c2fd36922b8fd3cb22b8c0dcdcc0c222c2fd42e22f99fd46822f99c02dc2c2dcc022dcc022cb2fd22f2e0fd49022fd4b02fd1d822fd,0x4dd2fd4fa2fd55dfd55e2f09f0952d4d42d4d42ced42d4d42c3d42c3d42d4fd4b3fd4b42d4fd47afd47b2fd4fffd505fd50e9fd50f29fd520fd52afd521fd52b,0x2fd536cefd53bcefd53c2cefd541fd549fd542fd54a2b6f28fd5569fd55729c3fd55bb6b62fd4def002fd4fbf60fd297cecefd2a6c3f28f50f28c3fd33ffd36a,0x22fd3affd3cc22fd401c3f28f28c3fd42f22cefd46922cec322f28c322f282fd4de2fd4fb2fd55ffd56022fd4e5126fd517621fd532221f1b12b9fd555b526f2,0x662b5f7922d92e0f072331102b8fd561220fd562220c802fd563fd56422c6cb22c0dc022d4220f2c2e1f51fd3403636121b0fd430323b9121b56b56f4222b022,0xfd2262e1fd4912e0fd4b122fd1bf223fd4d612b72fd565b7fd4e71b0fd51521fd53021fd53d1b9fd5522b0fd5592f42fd55d2fd1bf22fd55f22fd4d6b711b711,0xb711b711b71b0b71b0b712b712b71b7b71e2b0f8f1b0fd341121b011b711fd3b0b91b01b9121e2c222b0b011b02b7112b72fd566fd567fd4ec36fd51663fd531,0x23fd53e3fd544fd553b56fd55a6b5fd55e2fd1bf22fd56022b7fd1c033fd56833fd56933fd56a33fd56b36fd56c36fd56d32fd56e32fd2263fd4d6fd2253e26f,0xd30236fd342363633fd3d833fd402b5363c2323e2b56b56366332fd4b22fd1bf311b711411fd56f1101e0fd5701e041144116ba119911881e031e56f90116fd3,0x4516161e23131e36f26116f7916161e231311331e031b7fd56f5141b7fd1defd5711b71b74fd5721ba6b74da146b7babb182b79fd573192b78fd2301b7b73b7f,0xd4e11e26fd57416fd57516161e2313b5161b9121e23131b56b56b511636632b7112b732fd4b52fd23033b71b72b7fd5684e3bb44bb8484bb4bb4bb4bb4e39484,0xb74fd1de4fd1de4fd1de8484ba4ba4ba4ba48fd230989fd49289fd4b68fd2309fd4e1b7fd561b711417011fd56f11b71170711bf116bf116fd57671b4fd57711,0x701e031e56f26116f7916161e23131e36fd304116fd34616161e231311331e031b7fd56fbb1bf1b705101b7bffd5781fc56b7bffd5791bf6b7fc5fd57a102b7f,0xd1bdfd57b1fd1bd2b7051b7b73b7fd4e21e26fd57c16fd57d16161e2313b5161b9121e23131b56b56b511636632b7112b732fd4b72fd23133b71b72b7fd5690e,0x2550550e250505055050e2505050500550fc5bffc5bffc5bffc5bf05505fd49305fd4b8055fd4e2b7fd562b7101b7fd570fd5711b71b7051f1ef1bf1e1fd16d6,0xb7fd15dfd57e1fd15d6b7fd16dfd57f102b7f43fd5801f432b7051b7f0c3b7df1e26fd30516fd34716161e2313b5161b9121e23131b56b56b511636632b7112b,0x732fd4b92fd23233b71b72b7fd56a1e041e0bf11011411f1b11b7114411b5ba11f1efd58111dbf1e1e031e9b5161b9121e23131b5161b9121e23131e0331e031,0xbf1b74fd572141b7bffd5781b7f1b51ba6b74fd582146b7bafd5831db2b7f1efd5841f982f1edbf1e1b7b73b7fd4e31e26fd30616fd34816161e2313b5161b91,0x21e23131b56b56b511636632f1e112b732fd4ba2f9833b71b72b7fd56b101410141414141414414414141e231314e114e014401c14410141b714103410341fd1,0x954414e014e01f1e441db141b7141f1b341f1b341f1b4e21143443dbf1e11f1efd4943f1efd4bbdbf98331fd56314e3fd30744fd349bf4bf4bf4bf4bf4bf4e3f,0x1e4db4b74f1b4f1b4fd412ba4ba4ba4ba4ba4ba4dbf1ef1edbf1efd495dbf1efd4bcdbf98f98fd4e3b7fd564f1e1bf1b74da141b7bffd579141b7fd233fd57e1,0xb71b74fd5826b7f26b6182b79fd585192b78fd2341b7b73b7f111e26f2616fd58616161e2313b5161b9121e23131b56b56b511636632b7112b732fd4bd2fd234,0x33b71b72b7fd56c1b71b7babb1ba1b7fd576fd57a1ba1b7fd235fd57f1b71b7bafd5836b7f26da1fd0da2b7b6b61b62b7fd0dafd2361b7b73b7f3a1e26fd5871,0x6f7916161e2313b5161b9121e23131b56b56b511636632b7112b732fd4be2fd23633b71b72b7fd56d1b71b79fd573191b7fd577fd57b1b71b7f43fd5801f431b,0x7fd581fd5841b66b79fd585196b7b6b62d9d951b7b73b7f001e26fba16fd34a16161e2313b5161b9121e23131b56b56b511636632d9112f0732f072d933b71b7,729797998]) c l7 n7
  have l8:=(LNa (LNa l8_0 l8_1) (LNa l8_2 l8_3))
  have n8:233=r_d_8.length:=by decide +kernel
  have l9:=lSF2 r_d_9 233 r_x_8 (dH r_P 2195 48 [0x550550545daf1f0545b6f3505050505055f2d055f7a055f3c055f440550505045fd1e8f5205450e25404f3d05404f534bb04050e14054f4c04054f4d00450ba,0x4ba4ba4ba405505fd24e05f54055f61f55f4ef450550554b6054bb05050505054cc054bb054bb054bb050505055045bbf7b05450e25404bb05404bb4040e2404,0x40400480ba4ba4ba4ba405505f4f05f62055f56f46f57f7c5f525e0f7bbbf35f1f5e2f58bb5bbf595f63bb5bbf64f1ff1f5bb5f1f5e1f9c5f655f7d5f9d55bb,0xf3b5f1fbbf1fbbf1fbbf1fbb5fd239f3b5f3bfd2635f3bfd2645fd239f3bfd265fccfd267f7ebbf1ff1fb655f355b6b65b6f35b6f35b6f35b6f355e6bb5bb5bb,0x5bb5e1f7f5fce5fd26b5fd26c55fd23ab65b6fd26d5b6f9e5fd23ab6f9ffd270fa0fd2720550505050505e0daf1f05e0b6f3505050505e0cc055fd273055fd27,0x4050e05055fd1f2f5805e00e155fd27505e005fd27605e0050e2505050500550bbbfbbbfbbbfbbbf05505fcf05fd278055fd279fd27afd27bfd27c4e3bb44bb8,0x48455fd275554cc4cccc5f80454bb4e254845454fd27e454bb4545458484ba4ba44b64bb4b64bbba4ba48f03989f8285bbf034b6458b6bbf1389fd2808f0395e,0xfd281b7fd282b7bbfd2834bbbbfd2844bb0550505050505e0daf1f05e0b6f3505055f1305055f0355bb055fd285055fa10e2550550e25e2cc05505fd2875050,0xe2505050500550bbbfbbbfbbbfbbbf05505fa205fa3055fd28ab7fd28bb74ccbb4cc4cc5f27454ccfa4fa54b64bb4cc4b6458b64b685e14ccccfa64ccccfd28f,0x4f3d4e0bb44bbbbf594bb4bb8484554cc55cc54bb5fd2904e3548454545458484ba4ba4ba4ba48fd23d989fd29189fd2928fd23d9fd293fd294fd295fd296055,0x505050505e0daf1f05e0b6f3505055f1305055f03055fd297055fd29855bb050e05055fd1f4f6305e00e25f8005e1fa705e1050e2505050500550bbbfbbbfbb,0xbfbbbf05505f6705fd29b055f83fa8fd29efd29f4e3bb44bb84845fd276454bb55fa7554bb4bbbb4e2548454545454fd2a0454bb458484ba4ba4ba4ba44b64bb,0x4b64bb8fd23e989f8489f858fd23e9854b6458b6fd2a3fd2a4fd2a5fd2a6bbfa94bb4ccbbfd2a85e00550505050505e0daf1f05e0b6f3505050505055fd2a905,0x5f6855bb0e2550550e25505fd29005e2f3f5050e2505050500550bbbfbbbfbbbfbbbf05505f4705f69055f86faafd2aff874bbbb4bb4bb5f27454bbfd2b1fd2b,0x24b64bb4bb4b6458bbb6f134b68bb5f034ccbbfd2b34bbbbfab5e04f534e0bb44bbbbf644bb4bb848454bb5fd2874554bb55f3f4e2548454545458484ba4ba4b,0xa4ba48fd205989fd2b589fac8fd2059fd2b7fd2b8fd2b9f6a454bb454cc4e3f9c44f7f5454545454544f88f274b64da4da4b645d1b64b65e24f6bfd2bdfad4fd,0x2bffd2c0fd2c14e2545e0f274f885545f274fae554ba4ba4ba4ba4ba45fd23ff9b5f9bfaf5f9bfd2c45fd211fd211fb0f89f5afd2c8454bb4bb454f88f274b64,0xda4da4b645d1fd2c9b6f134b65fd2405f035e04f6cfd2cbfd2cc4fd2cdfd2cefd2cf4f4c44f274e0f6544fce545454545454e35454f885e1f274f8a545f2754b,0xa4ba4ba4ba4ba45fd240b75fcaf8b5fcafd2d25fd240fcafd2d3b7fd2d4b7454bb454bb4e3f7d44fd26b5454545454544f3ef274b64da4da4b645d1fd2d6b6f1,0x34b65fd2415f034f6bfd2d7fd2d84f6cfb1fb25e04e254545f274f8a5e0f274f3e5e04ba4ba4ba4ba4ba45fd241f345f34fd2db5f34fd2dc5fd241f34fd2ddfb,0x3fd2dff8c454bb4bb454f3ef274b64da4da4b645d1b64b6554fd2bffd2e1fd2e24fd2cdfd2e3fb45e04f4d44f274e0f9d44fd26c545454545454e35454fae545,0xf274f3e5e1f2754ba4ba4ba4ba4ba45fd242fcb5fcbf6d5fcbfd2e65fd242fcbfd2e7fd2e8fd2e9f8db6f13b6f13b6f23b6f13b6e1f03e0b6f13fd2ebb6f13f1,0x3fd24ef23f23f4fb6f21fd263f21b6fd26dfcff82fa2fd291f67f84f47fd2b5b6f21f21b6faff23f8bf23fd2dbf23f6df23b6f21b6f21b6f21b6f21fd2ecfb5f,0xb6fd2eff54f12f12f62b6f2bfd264f2bb6f9efd278fd280fa3fd292fd29bf85f69facf13b6b6f13b6f2bf2bb6fd2c4f12fd2d2f12fd2dcf12fd2e6f12f13b6b6,0xf12b6f2bb6f2bb6f2bb6f2bb6e1fb7fd2f1f6ef5bf13f5cb6b6f13f13f03e0f61dfdff56f3af11fd265f11f3af9fcff00f00cff5d5fd2f6bbfd2f75fd2f8ccfd,0x279fd281fd28afd293f83fd2a3f86fd2b7f3adff11dfcfdff00cffd2f9f6bdf5fb8fd2fbdf5fb0dffd2d3dffd2dddffd2e7dfcff11f3acff3ab6f11daf3ab6f1,0x1daf3af11f3af11f3af11f3af11cf5f00b6fd2fcf13cf5fd221f03f00b6cffd221f00cff00fd2eccff00fb7cffd221f00f6ff8efd243f50f51fd224f8ffd302f,0x90f6ff8ef50f51f55f0cf0cf46f5ff22fccf22f5ffd270d3f60fd206d3fd27ab7b7fd294fa8fd2a4faafd2b8fd3045b7bbb75fd305bbf5ff0cf22f0cd3f0cf60,0xd3f89f0cb7f0cfb3f0cfd2e8f0cfd306fd307f0c5b7fd2cdf0c5d3f22f5fd3f5fb7b7f22f5ff22f5ff22f5fb6b7dab7b6f22dad3fd223b7d3f60fb5d3f60fd2f,0x1d3fc8fc8d35fd223f03b7b6d35f60b6fd308f13f8ffd302f90fb9fbab7f70b7fd224f70fb9fd243fbafd30c5fd30dfd30ebbf91fd310ccfd311fd3125fd313f,0xd314fd2bfc8fd3155f27c85fd316fd317fd318fbbdcb6cbfd31adaf1fcbdadcfd31bb6f35f2cfd2435f03d4b6d4fbcb6f13f2c5f6ff8efd221fb9fbafd223f4e,0xc8c8f57dccbfd267cbdcfa0f2cd4d4f2cfd27bfd282fd28bfd295fd29efd2a5fd2affd2b9dccbcbdcf2cc8d4c8f5ac8fd2d4c8fd2dfc8fd2e9c8dccbdccbdccb,0xdccbdccbdccbf2cfd243d4f2cd4fb6f2cd4f6ef2cfd243d4f6ff8efb9fbafd31df92f71b75fbdfbebbf72b7bbfd323f735fd325b7f6cf1bfbf5f27b75f74f93f,0xc0fd32ab7b6f26fd32bdaf1fb7daf79fd32cb6f35d95f07fd32db6f13f07b6d9fd2245f03b7f70fd223f50f51fd221f45f1bf1bf7cf79f26f7ef26f79fd272d9,0xf07f07d9fd27cb7b7fd296fd29ffd2a6f87f6af79f1bf26f1bd9f07f07d9fd2c8b7b7f1bf8cf1bf8df1bd9f07f07d9f79b7b7f26f79f26f79f26d9fd224f07d9,0xf07fd2efd9f07f5bd9fd224f07f50f51b7f70fd31df92f71]) c l8 n8
  have n9:22=r_d_9.length:=rfl
  have l10:=lSF2 r_d_10 22 r_x_9 (dH r_P 66 76 [0xf2df27f27f7af35f1ff3cf1ff35f44f03f13f13f03f52f3df53f4cf4dfd24ef54f61f35f1ff1ff35f03f13f13f03f55f27f4ef27f45f27f7bf27f03f1ff35f03,0xf35f1ff35f1ff35f1ff35f1ff03fd244f13f03f13f4ff03f13f62f03fd244f13f56f46f57f7c]) c l9 n9
  exact lSr2 r_B l10

def T_raw:=10200090201762547912
def wit:Circuit:=⟨[⟨.or,[0,2]⟩,⟨.and,[6,4]⟩,⟨.not,[7]⟩,⟨.and,[8,5]⟩,⟨.and,[1,6]⟩,⟨.or,[9,10]⟩,⟨.and,[0,5]⟩,⟨.or,[12,8]⟩,⟨.and,[13,11]⟩,⟨.or,[3,5]⟩,⟨.not,[15]⟩,⟨.and,[4,16]⟩,⟨.or,[17,14]⟩],18⟩
theorem wit_legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxHeartbeats 0 in
theorem wit_ok:∀ x:Fin 6 → Bool,wit.eval (List.ofFn x)=fO T_raw x:=wOK wit_legal (by decide +kernel)
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) 13:=⟨wit,wit_legal,by decide,wit_ok⟩
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) t):13 ≤ t:=by
  by_contra! hlt;exact tS2 (T:=T_raw) (Tp:=r_T) (V:=13) (p0:=16) (p1:=24) (p2:=56) (p3:=60) (by decide +kernel) (by decide +kernel) r_B (by change Lw true r_R r_T 11;exact r_L) h hlt
end PEqualNP.Outside.V_meta_128293__k13
theorem PEqualNP.Outside.V_meta_128293__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10200090201762547912 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10200090201762547912 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_128293__k13.upper, PEqualNP.Outside.V_meta_128293__k13.lower⟩
