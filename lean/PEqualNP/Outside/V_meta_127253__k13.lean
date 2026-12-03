import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127253__k13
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


def WD:=[[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xff00ff00ff00ff00,0xffff0000ffff0000,0xf0f0f0f0f0f0f0f0,0xffffffff00000000,0xa0a0a0a0a0a0a0a0,0xaaaa0000aaaa0000,0xffffffffffff0000,0xaaaaaaaa00000000,0xa0a0a0a0a0a0a0a,0xf000f000f000f000,0xf0f00000f0f00000,0xffff00000000,0x5500ff005500ff00,0x5f5f00005f5f0000],[0xecececececececec,0xffff000000000000,0xaaaa0000aaaa,0xc0c0c0c0c0c0c0c0,0xaaaa0000aaaaaaaa,0xf0f0f0f000000000,0xcc00cc00cc00cc00,0xffffff00ffffff00,0xfffff0f0fffff0f0,0xff000000ff00,0xeeeecccceeeecccc,2863311530,4294901760,0xeeeeeeeecccccccc,0x5555ffff00000000,0xff000000ff000000],[0xaaaaaaaaaaaa0000,0xa0a0ffff00000000,0xfffffffff0f0f0f0,0xcccc0000cccc0000,0xfcfcfcfcfcfcfcfc,0xc0c0c0c0c0c0c0c,0x8888888888888888,0x4444cccc4444cccc,0xaaaa000000000000,0xff00ff0000000000,0xffaaff00ffaaff00,0xffffffff5f5f0000,0xf0f0f000f0f0f000,0xffffccccffffcccc,0xaaaaa0a0aaaaa0a0,0x2222222222222222],[0xaaa0aaa0aaa0aaa,0x4444444444444444,0xaa00aa00aa00aa00,0x5555ffff55550000,0xffffffffcccccccc,0xffffa0a0ffffa0a0,0x5f5f5f5f00000000,0xf0f00000f0f0000,0xa0a00000a0a0a0a,0xaaff0000aaff0000,0x5500ff0055005500,0xffffffffaaaa0000,0xff00ff00ff000000,0x2a2a2a2a2a2a2a2a,0xf000f000f000f0,0xcc00cc00cc00cc],[0xff00ff00ff0000,0xf000f000f000f00,0xa0a0ffffa0a0a0a0,0xaaffaaff00000000,0xff000000ff0000,0xffff0000ffffaaaa,0x3333333300000000,0xccc0ccc0ccc0ccc,0x44444444cccccccc,0xa0a00000a0a0a0a0,0xffff0000cccc,0x3030303030303030,0xaa00aa00aa00aa,0xeeeeeeeeeeeeeeee,0xf0f00000f0f0,0xaaaa0000ffff0000],[0xfff00000fff0000,0x5555ffffffff0000,0xffffaaaaffffaaaa,0xffff5500ffff5500,0x55550000ffff0000,0x30f030f030f030f0,0xf5f50000f5f50000,0xaaaa0202aaaa0202,0xeeee0000eeee,0xaaaaaaaaa0a0a0a0,0x4c4c4c4c4c4c4c4c,0x3f003f003f003f00,4244438268,0x5500ff00ff00ff00,0x5555000055550000,0x5050505050505050],[0xffccffccffccffcc,0xfcccfcccfcccfccc,0xcf0f0000cf0f0000,0xa0a0a0aaaaaaaaa,0xffffaaaaffff0000,0xaaaa00aaaaaa00aa,0xfaaafaaafaaafaaa,0xfcfcccccfcfccccc,0xa8a8a8a8a8a8a8a8,0x33ff000033ff0000,0xecec0000ecec,0xf5f5fffff0f0f0f0,0xfcfc0000fcfc,0x5500550055005500,0xeeeeeeee00000000,0xf0f0000ffff0000],[0xaaaaffff00000000,0xfafafafafafafafa,0xfff0fff0fff0fff0,0xa0aaaaa0a0aaaaa,0xc0c0ccccc0c0cccc,0xaaff00ff00000000,0xa0a00000f0f0f0f0,0xf0fffff00000000,0xffff0a0affff0a0a,0xa0a00000a0a00000,0x5f0aff005f0a5f0a,0xa0a0aaaaa0a0a0a0,0xffffffff0a0a0a0a,0xaaaaaaaaaaaa,0xa0a0a0a000000000,0xffaaff00ffaaffaa],[0xf500f500f500f500,0xc0ccccc0c0ccccc,0x3f3f00003f3f0000,3974950124,0x5f5f5f5f5f5f0000,0xffffff00ffff0000,0xaaaaaa00aaaaaa00,0x444444444444cccc,0xa0a0a0a0ffffa0a0,0x22aa22aa22aa22aa,0xeeaaeeaaeeaaeeaa,0x3300330033003300,0xf0f0f000f0f0f00,0xf0f0f0f0f0f0000,0xffff00ff00000000,0xaaaaaaaa0000aaaa],[0x5555555500000000,0xcccccccc00000000,0xffc0ffc0ffc0ffc0,0xff00ff005f0000,0xaaaa0000aaaa2222,0xbbbb0000bbbb0000,0xffff0000f0f0,0xf5f5f5f500000000,0xffff3333ffff0000,0xff0000ffff0000,0xffff5555ffff0000,0xffffff00000000,0xfff0f000fff0f00,0x5555550055555500,0x5050f0f05050f0f0,0x3300ff003300ff00],[0xcf0fcc00cf0fcc00,0xeeeeaaaaeeeeaaaa,0xfcf0fcf0fcf0fcf0,0xaaaaaaaa0a0a0000,0xf5f5fffff5f5f0f0,0xa0affff0a0a0a0a,0xffffffff55550000,0xffffffffa0a0a0a0,0xfafaf0f0fafaf0f0,0xf0f0f0f0f0f00000,0xaaaaaaaa88888888,4008636142,0xfffff000fffff000,0xf000f0f0f000f0f0,0xffff0f00ffff0f00,0xc0c0ccc0c0c0ccc],[0xa0f0a0f0a0f0a0f0,0x3030f0f03030f0f0,0x5500ff00550000,0xa0a00000a0a0f0f0,0xaaaaaa00aaaa0000,0x4444eeee4444cccc,0xeeffeeffcccccccc,0x33ff33ff00000000,0xee00ee00ee00ee00,0xffff000055550000,0xffffffffaaaaaaaa,0xb0b0b0b0b0b0b0b0,0xc000c000c000c000,0x5f005f005f005f00,0xf00ff000f00ff00,0xcccccc00cccccc],[0xc0c00000c0c00000,0xfcfcf0f0fcfcf0f0,0xcc000000cc000000,0x2a2a22222a2a2222,0xccc0ccc0ccc0ccc0,0xffff5f00ffff5f00,0xa0a0ffffa0a0ecec,0xeeeeeeeeeeeecccc,0x5500ff00ffaaffaa,0x5500ff0055000000,0xf0f0000fffff0f0,0xa0aaaaa0a0a0a0a,0xaaaa0000aaaa0a0a,0x5555555555550000,0xaaaa00000000,2863267840],[0xfff0fff00000000,0xafaf0000afaf0000,3435973836,0xffaaffaaffaaffaa,0xf0f0f000f0f0f0,0xf050f050f050f050,0xc0ccc0ccc0ccc0cc,0xeaeaeaeaeaeaeaea,0x7777000077770000,0xf0ff0000f0ff0000,0xcccc0000cccc,0xe0e0e0e0e0e0e0e,0xf0f0a0a0f0f0a0a,0xa0a0000aaaaaaaa,0xffffffffffffa0a0,0xafaf0f0f00000000],[0xf0f0f0fffff0000,0xffff5f5fffff0000,0xa0a0a0affff0a0a,0x5555ffff4444cccc,4294954188,0xffff555500000000,0x88888888aaaaaaaa,0xcececececececece,0xff0aff0aff0aff0a,0x50f050f050f050f0,0xf300f300f300f300,0xf0a0f000f0a0f000,0xfff0ff00fff0ff00,0xaaaa0a00aaaa0a00,0xaa000000aa000000,0xaa88aa88aa88aa88],[0xcf000f00cf000f00,0xffff0000fffffcfc,0xfcfc0000fcfcfcfc,0xa0a0ececa0a0ecec,0xff00ff005f000000,0x4444ecec4444ecec,0x5f5f00005f5f0a0a,0xf0fffff0000f0f0,0xf0f0fffff0f0fcfc,0x4444ffff44444444,0xa000ff00a000ff00,0xa0a0ffa0a0a0ffa0,0x5500ffff00000000,0xeeffcccceeffcccc,0xffffffff5500ff00,0x5555aaaa5555aaaa],[0x5555ffff5050f0f0,0xa0a0f0f00000f0f0,0x55555f5f00000000,0xbbbbbbbb00000000,0xffffffff0000aaaa,0xffffcccc00000000,0xa0a0f0f0a0a0f0f0,0xaa00aa0000000000,0xa0a0a0a0f0f0f0f0,0xff0f0000ff0f0000,0xd0d0d0d0d0d0d0d0,0xaa22aa22aa22aa22,0x7070707070707070,0xa000a000a000a000,0xfcfc0000fcfc0000,0xf3f30000f3f30000],[0xffffcc00ffffcc00,0x3333000033330000,0xc000ff00c000ff00,0xc0c00000c0c0000,0xc000cc00c000cc00,0xc000cc00c000cc,0xa0aaa0aaa0aaa0aa,0xaaaaaaaaaaaaa0a0,0xffaaff00ffaa0000,0xececccccecececec,0xffffff00ffff5500,0xa0a0a0a0a0a0000,0xffff0000ffffecec,0xecec0000ecececec,0xa8a80000a8a8,0xaaaa0a0aaaaa0000],[0xcccceeeecccccccc,0x5f5fffff5050f0f0,0xf0f00000f0f0a0a,0x5500ff005500dd00,0x5f00ff005f005f00,0xf0f00000f0f03030,0xecececec00000000,0xa0affff00000000,0xeeeeececeeeeecec,0x5f00ff005f00ff00,0x5f5fffff00000000,0x5454fcfc5454fcfc,0xaaaa8888aaaa8888,0xf2f2f2f2f2f2f2f2,0xe0e0e0e0e0e0e0e0,0xaaa0aaa0aaa0aaa0],[0xa0a0aaa0a0a0aaa,0xf0a0f0a0f0a0f0a0,0x44cc44cc44cc44cc,0xcc0ccc0ccc0ccc0c,0x8080808080808080,0x2aaa2aaa2aaa2aaa,0x7700770077007700,0xf030f000f030f000,0xf0c0f0c0f0c0f0c0,0xff000f00ff000f00,0xff550000ff550000,0xfc00fc00fc00fc,0xffcc0000ffcc,0xff00cc00ff00cc,0xff0fff00ff0fff00,0xf000ff00f000ff00],[0xffff0000ffff00,0xf0000000f0000000,0xaaaaaa00aaaaaa,0xc8c8c8c8c8c8c8c8,0x3232323232323232,0x5454545454545454,0xa8a8a0a0a8a8a0a0,0x5f5fff005f5fff00,0xaaff00ffaaff0000,0x4e4e4e4ecccccccc,0xffff0000ffffa0a0,0xf5f5ffff00000000,0xffffffff55005500,0xf0f00000fcfcfcfc,0xa0a0ffffa0a0f0f0,0x5f5f0000ffffaaaa],[0xecececececec,0x5f5f5f005f5f0000,0xa0ff0000a0ff0000,0xa0ffa0ff00000000,0x4e4e4e4e4c4c4c4c,0x5f0aff005f0aff00,0xaa00aaaaaaaa,0xa0a0aaaaa0a0a8a8,0x5f5f5050fffff0f0,0x4444eeeecccccccc,0x4c4ccccc4c4c4c4c,0xff0aff00ff0aff0a,0x4400ff004400ff00,0xf5f5f5f5f5f50000,0xaaaa2222aaaa0000,0x5f5f000000000000],[0xec00ec00ec00ec00,0xecec0000ecec0000,0xa0a00000ffff0000,0x5f5f5f5f4c4c4c4c,0xb3b3b3b3a0a0a0a0,0xffa0ffa0a0a0a0a0,0xa0a00000aaaaaaaa,4294904330,0xffff00000a0a,0xffaaff00aaaa0000,0xffffffffaaff0000,0xbbbb3333aaaa0000,0xeeeecccccccccccc,0x4444cccccccccccc,0xf0f00000f0f0a0a0,0xfff0fff0fff0000],[0xee00ee00cc00cc,0xeeee0000cccc,0xee00ee00cc00cc00,0xf5f5f0f0fffff0f0,0x54545454fcfcfcfc,0x44444c4c44444c4c,0xfafaf0f0fafafafa,0x5050f0f050505050,43690,4294963440,0xfafa0000fafa,0xafafafaf00000000,0xaaff000000000000,0x50505050f0f0f0f0,0xaa00aaaaaaaaaa,0x55555555ffff0000],[0xf0f0f0f0a0a0a0a,0x3333ffff00000000,0x3333333333330000,0xdcdcdcdcdcdcdcdc,0xf0f0a0a0f0f0a0a0,0xfafaaaaafafaaaaa,0xffff00f0ffff00f0,0xf0f000f0f0f000f0,0xf4f4f4f4f4f4f4f4,0xc4c4c4c4c4c4c4c4,0x8c8c8c8c8c8c8c8c,0xaeaeaeaeaeaeaeae,0xa2a2a2a2a2a2a2a2,0x8a8a8a8a8a8a8a8a,0x80aa80aa80aa80aa,0xcc44cc44cc44cc44],[0xaaeeaaeeaaeeaaee,0xf030f030f030f030,0xaa0aaa0aaa0aaa0a,0xa888a888a888a888,0xc0f0c0f0c0f0c0f0,0x3000300030003000,0xcf00cf00cf00cf00,0xaaafafa0aaafafa,0xf555f500f555f500,0xfcfc0cccfcfc0ccc,0xfdccfdccfdccfdcc,0xfdfdccccfdfdcccc,0xfff5ff00fff5ff00,0xf5f5f500f5f5f500,0xa0f0f000a0f0f0,0xcfc0ccc0cfc0ccc],[0xf0f0ff00f0f0ff00,0xfffff500fffff500,0x55ff000055ff0000,0xffc0c0c0ffc0c0c0,0xc0ffc0c0c0ffc0c0,0xffff0c0cffff0c0c,0xffcc0000ffcc0000,0xfff0ccc0fff0ccc,0xf0f0c0c0f0f0c0c0,0xff33ff00ff33ff00,0xa000a000a000a0,0xfff00000fff00000,0xff00fff0ff00fff0,0xff00f000ff00f000,0xfcfcfcccfcfcfccc,0xaaa0a0a0aaa0a0a],[0xffffc0c0ffffc0c0,0xaf00af00af00af00,0xefafeeaaefafeeaa,0xe0a0eeaae0a0eeaa,0xefafaaaaefafaaaa,0xe0a0e0a0e0a0e0a,0x33ff30f033ff30f0,0xccccc0c0ccccc0c0,0xfcf00cc0fcf00cc,0xc000ccccc000cccc,0xcccc0c0ccccc0c0c,0xff330000ff330000,0x2a2aaaaa2a2aaaaa,0x2222aaaa2222aaaa,0x222a222a222a222a,0xa0a0aaaaaaaaa0a0],[0xa0f500ffa0f5f0f0,0x4400ff0044004400,0xf4f4fffff4f4f4f4,0xfffffffffffff0f0,0x4c4c0000ecececec,0x5f5f0000ffffecec,0x44444444ecececec,0x2aa02aa02aa02aa,0xaaaaeeeeaaaaeeee,0xeeeeeecceeeecccc,0xececffffecececec,0x4e4ecccc4e4ecccc,0x5f5fffff5f5f0000,0xf5f5fffffffff0f0,0x5500ff00ff0000,0x5500ff004400cc00],[0xf5f5fffff4f4fcfc,0xa0a00000a0a0202,0x4444eeee4444eeee,0xeeeeeeee0000eeee,0xffffffffbbbb0000,0xf0fffff0c0ccccc,0xf0f0fffff0f0f0f0,0xececffffcccccccc,0xa0a0ffff8080cccc,0xfcfcfcfcfcfc,0x5f5f13135f5f0000,0xffff0000a0a0,0xa0a00000a0a02020,0xaa00aa00aa000000,0xa000a000aaaaaaaa,3469659854],[0x5f5fffff0a0a0a0a,0xcccceeffcccccccc,0x55ffffff00000000,0xf5f0fff0f5f0fff0,0x5500ff00ffaaff00,0xaaff00ff88cc00cc,0xaaaaffffaaaa0000,0xffaaff00ff00ff00,0xeeeeeeeeecececec,0x444444444c4c4c4c,0x5f5f0000ffff0000,0xafaf00000f0f0000,0x55ff0000ffff0000,0xaaff000000ff0000,0xaa00ff000000ff00,0xffffffffaaaaa0a0],[0x33ff33ff33ff0000,0xa0a0a0a0a0a00000,0xf5f5f5f5f5f5f0f0,0xa0a0a0a0a0a0f0f0,0xa0a0a0a00000a0a,0xaa00aa000000aa00,0xaa000000aa00aa00,0xa0f000f0a0f0a0f0,0x7777777700000000,0xeeee00000000,0xffff0000ffffeeee,0x4444ffff00000000,0xffffffff44444444,0x5f5f4c4c5f5f4c4c,0xffa0a0a0ffa0a0a0,0xffffa0a0a0a0a0a0],[4210752250,0xff0a0a0aff0a0a0a,0xa0aff0a0a0aff0a,0xff0aff0a0a0a0a0a,0xffff0a0a0a0a0a0a,0xffff0a0a00000000,0xff00ff00ff00,0x5050ffff00000000,0xaaff00000000,0x55000000ffff0000,0xaaaaffffaaaa,0xaaaa00008888,0x55005500ff00ff00,0xfafafafaf0f0f0f0,0xaaaa00aa00000000,0xcc00ffff00000000],[0xffffffffcccc0000,0x33330000ffff0000,0xaa000000aaaaaaaa,0xffffaaaaaaaaaaaa,0xcccccccccccc0000,0xfc00fc00fc00fc00,0xaafaaafaaafaaafa,0xbabababababababa,0xaa2aaa2aaa2aaa2a,0xa222a222a222a222,0xff88ff88ff88ff88,0xffa0ffa0ffa0ffa0,0xc000c000c000c0,0x2a0a2a0a2a0a2a0a,0x8800880088008800,0xdd00dd00dd00dd00],[0x88aa88aa88aa88aa,0xffaaf500ffaaf500,0xc4c0ccc0c4c0ccc,0xf555c444f555c444,0x4c4c4ccc4c4c4ccc,0x7777770077777700,0x8888ff888888ff88,0xa000f0f0a000f0f0,0xf050f0f0f050f0f0,0xaaf0fa00aaf0fa,0x3f3f3f003f3f3f00,0xc0c0ffc0c0c0ffc0,0x8aa08aa08aa08aa,0xf3f3f300f3f3f300,0xcff0c0c0cff0c0c,0xf0cffcc0f0cffcc],[0xffcc0f0cffcc0f0c,0x30f0f00030f0f0,0x3333ff003333ff00,0xffcccc00ffcccc,0xf000f030f000f030,0x7070505070705050,0xf333f000f333f000,0xceeeceeeceeeceee,0xaaaaaaa0aaaaaaa,0xff00ff00ff00ff0,0xfff00f00fff00f00,0x5454444454544444,0xff00f0f0ff00f0f0,0xf0505050f0505050,0xa0a0a000a0a0a000,0xc0c0c000c0c0c000],[0xfaaafafafaaafafa,0xaa000000aa0000,0xff003300ff003300,0x8888aaaa8888aaaa,0xc0c0f0f0c0c0f0f0,0xfff00000fff0,0xf0000000f00000,0xff00f000ff00f0,0xffccccccffcccccc,0xccccffccccccffcc,0xcccc00cccccc00cc,0xaa00aaaaaa00aaaa,0xf0fff0f0f0fff0f0,0xc444c444c444c444,0x20a0eeaa20a0eeaa,0xff3fff00ff3fff00],[0xffff30f0ffff30f0,0xf0f0c000f0f0c00,0xf3fff0f0f3fff0f0,0xcc00fcf0cc00fcf0,0xf3330000f3330000,0xcc000c00cc000c00,0xf0f0fcfcf0f0fcfc,0xf0f03030f0f03030,0x3f00ff003f00ff00,0xcc00cccccc00cccc,0x3322332233223322,0x5d0c5d0c5d0c5d0c,0xfbaafbaafbaafbaa,0x88cc88cc88cc88cc,0xff0cff0cff0cff0c,0x5550555055505550],[0xd500d500d500d500,0xd5d50000d5d50000,0xe2eae2eae2eae2ea,0x2f22afaa2f22afaa,0xcfcc0f00cfcc0f00,0xc0cc00ccc0cc00cc,0xc000c000c000c00,0xf0fcf0fcf0fcf0fc,0xb0f400ffb0f4b0f4,0xa0aaa000a0aaa00,0xa0f500ffb0f430fc,0x5f0aff005f0adf02,0x4e4eeeee4e4e4e4e,0x5c5c0000fcfcfcfc,0x5f5f0000fffffcfc,0xaa0aaa000a0a0000],[0xeeeececeeeeecccc,0x4444c4c44444cccc,2694900972,0x4e4e4e4e4e4e4c4c,0xf0f0fefff0f0fcfc,0x5f0a55005f0a5f0a,0x5500ff00ff000000,0x5555ffffaaaa0000,0xf4f4fefef4f4fcfc,0xb0b01010b0b03030,0x4400ee004400cc00,0x5f5faaaa5f5f0a0a,0xf4f4fefefcfcfcfc,0x5a5af0f05a5a5a5a,0x5f5f55550a0a0a0a,0xa0aaa0a0a0a0a0a],[0xe0e0e0effff0e0e,0xe0effff0e0e0e0e,0xff00ee00ff000000,0xe0e0f0f00000f0f0,0xb0b0b0b0ffffb0b0,0xb0b0ffffb0b0b0b0,0x4444ffff4444f4f4,0xb0b00000b0b0b0b0,0xa0a0a0a0fffff0f0,0xffffec00ffffec00,0xa0ffa0ffa0ff0000,0x5f005f00ffff5f00,0xffffa0a0ffffaaaa,0x5f5f00004c4c,0xffffffa0ffffa0a0,0xff5fff005f5f0000],[0x5f5f0a0a5f5f0000,0xa0a0a0a0ffffecec,0x5f005f0000005f00,0xf0f0a0affff0a0a,0xf0fffff0a0a0a0a,0xaaaa2020aaaa2020,0xaaaa0a0a00000000,0xa0a0aaaaaaaa,0xffff00ff0a0a000a,0x5f5f0a0affff0a0a,0xa0a0a0affffcece,0xa0affff0a0acece,0xff0a0a0a00000000,0xa0f0a0f0ffffa0f0,0xa0f0ffffa0f0a0f0,0xffffffff0f0f0500],[0xf0f0f0f0fffff5f0,0xa0f00000f0f0f0f0,0xeeff0000cccc0000,0xeeff0000cccc,0xa0f0f0f00000f0f0,0x4444cccceeeecccc,0xa0a0aaa0a0a0aaa0,0xeeffccffcccccccc,0x5500ff00ffffff00,0x5454fcfcfcfcfcfc,0xa8a80000fcfcfcfc,0xaaaa0000fefefcfc,0xa0a00000b0b03030,0xf0fffff0f0f0a0a,0xa0a0f0f0fffff0f0,0xf0f0fefef0f0fcfc],[0x5f5f0a0affff0000,0x5f5f5f5fffff0000,0xf0fffff0f0f0000,0xa0a0fffff0f0f0f0,0x5700ff005700ff00,0xa8a80000a8a8a8a8,0xf0f0fcfc0000fcfc,0xaaaa020202020202,0x5454fcfc54545454,0x5500ff007700ff00,0xa0aaaaa0000a0a0,0xa0a0000aaaaa0a0,0xaa000000aa0a0a0a,0xffaaff00ffaaff0a,0x5500ff005500f500,0xeeeecceecccccccc],[0xe0e0c0c0e0e0e0e,0xdd00ff00dd00dd00,0xffa0ff00ffa0ffa0,0xf500ff00f500f500,0xf5f0fff0f5f0f5f0,0x7777000000000000,0x8888ffff00000000,0x88880000ffff0000,0xf8f88888f8f88888,0x7777707077777070,0xf8f8f8f888888888,0x7777777770707070,0xffff888888888888,0x7777777777770000,0x88888888ffff8888,0x8888ffff88888888],[0xf0f01010f0f01010,0xffffffff0000eeee,61166,0xffff111100000000,0xe0e0e0e000000000,0x10101010f0f0f0f0,0xeeee000000000000,0xffffeeeeffff0000,0x11110000ffff0000,0xf0f0f0f010101010,0xffff000011110000,0xe0eeeee0e0eeeee,0xe0e0e0eeeeeeeee,0xeeeeeeeeeeee,0xeeeeeeeeeeee0000,0xeeee0000eeeeeeee],[0xbbbb000000000000,0x44440000ffff0000,0xf4f44444f4f44444,0xbbbbb0b0bbbbb0b0,0xf4f4f4f444444444,0xbbbbbbbbb0b0b0b0,0xffff444444444444,0xbbbbbbbbbbbb0000,0x44444444ffff4444,0xffffececffffecec,0x5f0000005f00,0xffffa0a000000000,4294942880,0x5f5f00000000,0xffff0000a0a00000,0xffff0000fffffafa],[0xfafafafafafa,0xfafafafafafa0000,0xfafafafa0000fafa,0xfafa0000fafafafa,0xcece0000cece,0xcececece00000000,0xaff00000aff0000,0xaff0aff00000000,0xffffffffffff0a0a,0xf5f5000000000000,0xfffffffff5f50000,0xffff00000a0a0000,0xfffff5f5ffff0000,0xa0a0000ffff0000,0xafaf000000000000,0xffffffffafaf0000],[0x50500000ffff0000,0xffff505050505050,0xafafafafafaf0000,0x50505050ffff5050,0x5050ffff50505050,0xf0f05000f0f05000,0xfffff5f0fffff5f0,0xf0f05000f0f0500,0xffff550000000000,0xffffffffffff5500,4294923520,0xa0f00000a0f00000,0xfafff0f0fafff0f0,0x5000f0f05000f0f0,2868838400,0xa0f0a0f000000000],[0xfafffafff0f0f0f0,0x50005000f0f0f0f0,0xffffaaffffff0000,0xf5f05500f5f05500,0xaaffa0f0aaffa0f0,0xf5f0f5f055005500,0xaaffaaffa0f0a0f0,0xffff550055005500,0xaaffaaffaaff0000,0x55005500ffff5500,0x5500ffff55005500,0xddccffccddccffcc,0xddddffffcccccccc,0xfaaaf000faaaf000,0xaaa00000aaa0000,0xfafaf0f0aaaa0000],[0xa0a0000aaaa0000,0xaa0000aaaa0000,0xf0f0a0affffaaaa,0xffffaaaaf0f0a0a0,0xcc00ee00cc00ee00,0xf0f0f0f00000a0a,0xfcfc5454fcfc5454,0xffff5555cccc4444,0x3333bbbb0000aaaa,0x88880000aaaa,0xf000faaaf000faaa,0xf0f0fafa0000aaaa,0xaaaa0000a0a0,0xffff5555f0f05050,0xff00ffaa0000aaaa,730144484010],[0xf0f0f0f050500000,0xf0f0f0f05050000,0xff00ff0055000000,0xa0a0f0f000000000,0xfafafffff0f0f0f0,0x50500000f0f0f0f0,0xf5f5f0f055550000,0xaaaaffffa0a0f0f0,0xe0e0e0e0c0c0c0c,0xeeee0000cccc0000,0xeecceecccccccccc,0xffffaa00ffff0000,0xffff5500ffffff00,0xaaaa888800000000,0x55554444ffffcccc,0xfaaafaaaf000f000],[0xaaa0aaa00000000,0xfafaaaaaf0f00000,0xa0aaaaa00000000,0x55555050fffff0f0,0xffaaaaaaff000000,0xaaaaaa00000000,0xaaaaffaa0000ff00,0xaaaaaaaaffff0000,0xf0fffff0a0aaaaa,0xfffff0f0aaaaa0a0,0xffffaaaaaaaa,0xffff0000aaaaaaaa,0xfcfcfcfc54545454,0xffffcccc55554444,0xf000f000faaafaaa,0xf0f00000fafaaaaa],[0xfffff0f055555050,0xff000000ffaaaaaa,0xff00aaaaffaa,0xf0f05050f0f00000,0xfffff5f5fffff0f0,0xf0f05050f0f0000,0xa0a00000f0f00000,0xfafaf0f0fffff0f0,0x5050f0f00000f0f0,0xf5f55555f0f00000,0xaaaaa0a0fffff0f0,0xc0c0ffff00000000,0xc0c00000ffff0000,0xa8a80000a8a80000,0xffffa8a8ffffa8a8,0xfcfcfc00fcfcfc],[0xfcfc00fcfcfc00fc,0xfc00fcfcfcfcfc,0xfcfcfcfcfcfc0000,0xfcfcfcfc0000fcfc,0x33ff000000000000,0xffffffff33ff0000,0xcc000000ffff0000,0xfcf0cc00fcf0cc00,0xfcf0fcf0cc00cc00,0x33ff33ff30f030f0,0xffffcc00cc00cc00,0xcc00cc00ffffcc00,0xcc00ffffcc00cc00,0xfcfcf0f0cccc0000,0x3333ffff3030f0f0,0x5555777700000000],[0xf0f0c0cffffcccc,0xff00ccffffcccc,37532287543978,0xfcfcccccf0f00000,0x33333030fffff0f0,0x33333333ffff0000,0xa0a0a0a080808080,0xaaaa000088880000,0xffffaaaaffff8888,0xfff0fff0ccc0ccc,0xffffff00cccccc,0xffff00ffcccc00cc,0xffffcccccccc,0xf0f00000fcfccccc,0xfffff0f033333030,0xffff8888ffffaaaa],[0xf333f333f000f000,0xf3f33333f0f00000,0xff333333ff000000,0x3333ff330000ff00,0xf5550000f5550000,0xf555f55500000000,0xa000aaaaa000aaaa,0xfff000000000000,0xf000ffff00000000,0xf0000000ffff0000,0xfffff000f000f000,0xf000f000fffff000,0xf000fffff000f000,0xf5f5555500000000,0xfff0ff00f0f00000,0x55005f0055005f00],[0xff00f0fffff0f0,0xf5f5000055550000,0xa0a0aaaa0000aaaa,0xfff0f0f0ff000000,0xf0f0fff00000ff00,0xffffaaaaffffa0a0,0xffffff00f0f0f0,0xffff00fff0f000f0,0xaaaaffffaaaafafa,0xff55555500000000,0xccffffffcccccccc,0xa0a000a0a0a000a0,0xa0a000a0a0a000a,2863268010,0x5555ff5500000000,0xffff00aaffffaaaa],[0xff55000055550000,0xaa00aaaa0000aaaa,0xf0f0a0a0a0a0a0a0,0xf0f0a0a0a0a0a0a,0xa0a0f0f0f0f0f0f0,0xf0f0303030303030,0xaaaa00aa00aa00aa,0xa0a0a0a00000a0a0,0xeeeecccceeeeeeee,0x2222000022222222,0xffffffff88888888,0xffffaaaa00000000,4294945450,0xcccceeeecccceeee,37529424241186,0xf0f0fafaf0f0fafa],[0xa0a00000a0a,0xf0f05050f0f05050,0xaa000000aa00,0xff005500ff005500,0x2222222200000000,0xffff0000aaaa0000,0xffff0000aaaa,0x3f3f3f3f00000000,0xffff000033330000,0x5555000000000000,0xcccc000000000000,0xffffcccccccccccc,0xcccccccccccc,0xf0f0000000000000,0xfffff0f0f0f0f0f0,0xf0f0f0f0f0f0],[0xff00000000000000]]
def WP:=[[16,17,20,18,0,19,21,5,6,7,22,4,23,2,3,26],[25,24,27,29,28,30,31,34,8,33,35,36,37,32,38,41],[43,44,40,46,47,42,48,39,49,45,50,53,52,54,51,55],[56,57,62,58,64,66,63,65,67,60,70,71,72,61,74,77],[78,79,73,76,80,81,84,87,82,68,89,83,90,88,86,91],[92,75,94,85,93,96,95,97,69,100,104,105,107,101,102,108],[109,103,59,115,110,111,98,106,120,121,114,122,124,123,127,112],[130,131,125,133,135,116,99,129,113,137,139,141,117,128,118,138],[142,119,145,146,132,147,148,144,150,151,134,140,126,149,153,156],[152,143,157,158,155,163,165,166,167,169,159,160,171,161,162,172],[173,174,175,179,180,184,168,185,187,191,176,193,194,195,196,197],[181,164,199,136,201,170,186,188,189,204,154,205,206,207,192,178],[208,210,211,212,215,198,216,217,218,219,200,183,221,222,223,224],[225,226,228,203,231,232,233,234,177,209,237,213,239,240,220,243],[244,246,247,227,249,229,250,230,190,253,254,255,235,256,236,257],[258,259,260,261,262,238,263,241,264,265,266,267,242,268,270,271],[272,273,274,275,245,277,279,202,281,282,248]]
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

def s1T:=0x2828282828282828
def s1R:=[0,1,2]
def s1E:=[(0,2,3),(1,1,3),(2,1,5)]
theorem s1B:bOK s1T s1R s1E=true:=by decide +kernel
def s1Z:List SD:=[]
def s1C:List (Nat×List (Nat×Nat×Nat)):=[]
def s1t:Tb:=(s1C.map (mC true s1Z),[],[[]],[3,5],[0,1,2,4,6,7])
def s1C1:=t16 s1t.cuts
def s1K1:=t16 (s1t.kws.map mK)
def s1P:=[[0,1,2,3]]
def s1d1:=mD WD WP 6 9 [56544153012]
def s1x1:=t16 s1d1
def s1d2:=mD WD WP 12 17 [0xd2024dbb2a014b4b2]
def s1x2:=t16 s1d2
def s1d3:=mD WD WP 4 4 [292]
set_option maxHeartbeats 0 in
theorem s1L:Lw true s1R s1T 4:=by
  have z:∀ s∈s1Z,SP true s1R s1T s:=zN
  have tp:TP true s1R s1T s1t:=mTP2 z
  have c:=mDC2 s1B tp 0 63 2 6 64 65 4095 [8,32] [1,2,4,16,64,128] s1C1 s1K1
  have l1:=lSF2 s1d1 0 [] (dH s1P 0 0 []) c (LN0 true s1T 0)
  have n1:2=s1d1.length:=by decide +kernel
  have l2:=lSF2 s1d2 2 s1x1 (dH s1P 4 4 [257]) c l1 n1
  have n2:4=s1d2.length:=by decide +kernel
  have l3:=lSF2 s1d3 4 s1x2 (dH s1P 4 4 [291]) c l2 n2
  exact lSr2 s1B l3

def s2T:=0x3e3e3e3e3e3e3e3e
def s2R:=[0,1,2]
def s2E:=[(0,0,1),(1,0,2),(2,0,4)]
theorem s2B:bOK s2T s2R s2E=true:=by decide +kernel
def s2Z:List SD:=[]
def s2C:List (Nat×List (Nat×Nat×Nat)):=[]
def s2t:Tb:=(s2C.map (mC true s2Z),[],[[]],[1,2,3,4,5],[0,6,7])
def s2C1:=t16 s2t.cuts
def s2K1:=t16 (s2t.kws.map mK)
def s2P:=[[0,1,2,3]]
def s2d1:=mD WD WP 6 12 [34983537256228]
def s2x1:=t16 s2d1
def s2d2:=mD WD WP 15 22 [0x1f1924db1b312f3c4b4124]
def s2x2:=t16 s2d2
def s2d3:=mD WD WP 4 4 [292]
set_option maxHeartbeats 0 in
theorem s2L:Lw true s2R s2T 4:=by
  have z:∀ s∈s2Z,SP true s2R s2T s:=zN
  have tp:TP true s2R s2T s2t:=mTP2 z
  have c:=mDC2 s2B tp 0 7 5 3 8 4681 32767 [2,4,8,16,32] [1,64,128] s2C1 s2K1
  have l1:=lSF2 s2d1 0 [] (dH s2P 0 0 []) c (LN0 true s2T 0)
  have n1:2=s2d1.length:=by decide +kernel
  have l2:=lSF2 s2d2 2 s2x1 (dH s2P 2 2 [1]) c l1 n1
  have n2:4=s2d2.length:=by decide +kernel
  have l3:=lSF2 s2d3 4 s2x2 (dH s2P 4 4 [291]) c l2 n2
  exact lSr2 s2B l3

def s3T:=0x2eea2eea2eea2eea
def s3R:=[0,1,2,3]
def s3E:=[(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
theorem s3B:bOK s3T s3R s3E=true:=by decide +kernel
def s3Z:=[(61680,3,[0,1,3],false),(21845,4,[1,2,3],false),(52428,4,[0,2,3],false),(65280,3,[0,1,2],false)]
def s3C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s3t:Tb:=(s3C.map (mC true s3Z),[],[[]],[1,3,5,6,7,9,10,11,13],[0,2,4,8,12,14,15])
def s3C1:=t16 s3t.cuts
def s3K1:=t16 (s3t.kws.map mK)
def s3P:=[[1,2,0,4,3]]
def s3d4:=mD WD WP 6 7 [1798708]
def s3x4:=t16 s3d4
def s3d5:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s3L:Lw true s3R s3T 6:=by
  have z:∀ s∈s3Z,SP true s3R s3T s:=zS 4 s3B s0B s0L (zS 0 s3B s1B s1L (zS 2 s3B s2B s2L (zS 8 s3B s0B s0L (zN))))
  have tp:TP true s3R s3T s3t:=mTP2 z
  have c:=mDC2 s3B tp 4 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) [2,8,32,64,128,512,1024,2048,8192] [1,4,16,256,4096,16384,32768] s3C1 s3K1
  have l4:=lSF2 s3d4 0 [] (dH s3P 1 1 [2]) c (LN0 true s3T 3)
  have n4:1=s3d4.length:=by decide +kernel
  have l5:=lSF2 s3d5 1 s3x4 (dH s3P 16 19 [0xe2220e211221e53242]) c l4 n4
  exact lSr2 s3B l5

def s4T:=0x2c2c2c2c2c2c2c2c
def s4R:=[0,1,2]
def s4E:=[(0,4,5),(1,0,2),(2,1,5)]
theorem s4B:bOK s4T s4R s4E=true:=by decide +kernel
def s4Z:List SD:=[]
def s4C:List (Nat×List (Nat×Nat×Nat)):=[]
def s4t:Tb:=(s4C.map (mC true s4Z),[],[[]],[2,3,5],[0,1,4,6,7])
def s4C1:=t16 s4t.cuts
def s4K1:=t16 (s4t.kws.map mK)
def s4P:=[[0,1,2,3]]
def s4d1:=mD WD WP 6 14 [8955789835342628]
def s4x1:=t16 s4d1
def s4d2:=mD WD WP 11 19 [0x1f1924db1b3ab2f2ab2]
def s4x2:=t16 s4d2
def s4d3:=mD WD WP 4 4 [292]
set_option maxHeartbeats 0 in
theorem s4L:Lw true s4R s4T 4:=by
  have z:∀ s∈s4Z,SP true s4R s4T s:=zN
  have tp:TP true s4R s4T s4t:=mTP2 z
  have c:=mDC2 s4B tp 0 31 3 5 32 1057 32767 [4,8,32] [1,2,16,64,128] s4C1 s4K1
  have l1:=lSF2 s4d1 0 [] (dH s4P 0 0 []) c (LN0 true s4T 0)
  have n1:2=s4d1.length:=by decide +kernel
  have l2:=lSF2 s4d2 2 s4x1 (dH s4P 2 2 [1]) c l1 n1
  have n2:4=s4d2.length:=by decide +kernel
  have l3:=lSF2 s4d3 4 s4x2 (dH s4P 4 4 [291]) c l2 n2
  exact lSr2 s4B l3

def s5T:=0x6a6a6a6a6a6a6a6a
def s5R:=[0,1,2]
def s5E:=[(0,0,1),(1,4,6),(2,2,6)]
theorem s5B:bOK s5T s5R s5E=true:=by decide +kernel
def s5Z:List SD:=[]
def s5C:List (Nat×List (Nat×Nat×Nat)):=[]
def s5t:Tb:=(s5C.map (mC true s5Z),[],[[]],[1,3,5,6],[0,2,4,7])
def s5C1:=t16 s5t.cuts
def s5K1:=t16 (s5t.kws.map mK)
def s5P:=[[0,1,2,3,4]]
def s5d1:=mD WD WP 3 4 [3060]
def s5x1:=t16 s5d1
def s5d2:=mD WD WP 19 25 [0xbf140bf240bf4d0014f14024]
def s5x2:=t16 s5d2
def s5d3:=mD WD WP 4 4 [292]
set_option maxHeartbeats 0 in
theorem s5L:Lw true s5R s5T 4:=by
  have z:∀ s∈s5Z,SP true s5R s5T s:=zN
  have tp:TP true s5R s5T s5t:=mTP2 z
  have c:=mDC2 s5B tp 0 15 4 4 16 4369 65535 [2,8,32,64] [1,4,16,128] s5C1 s5K1
  have l1:=lSF2 s5d1 0 [] (dH s5P 0 0 []) c (LN0 true s5T 0)
  have n1:1=s5d1.length:=by decide +kernel
  have l2:=lSF2 s5d2 1 s5x1 (dH s5P 2 2 [0]) c l1 n1
  have n2:5=s5d2.length:=by decide +kernel
  have l3:=lSF2 s5d3 5 s5x2 (dH s5P 5 5 [4660]) c l2 n2
  exact lSr2 s5B l3

def s6T:=0x2cf02cf02cf02cf0
def s6R:=[0,1,2,3]
def s6E:=[(0,12,13),(1,8,10),(2,0,4),(3,2,10)]
theorem s6B:bOK s6T s6R s6E=true:=by decide +kernel
def s6Z:=[(21845,4,[1,2,3],false),(43690,4,[2,1,3],false),(65280,4,[0,1,2],false)]
def s6C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,0,1),(0,3,2)]),(1,[]),(0,[]),(0,[(1,0,1)]),(2,[]),(0,[(2,0,1)])]
def s6t:Tb:=(s6C.map (mC true s6Z),[],[[]],[4,5,6,7,10,11,13],[0,1,2,3,8,9,12,14,15])
def s6C1:=t16 s6t.cuts
def s6K1:=t16 (s6t.kws.map mK)
def s6P:=[[1,4,2,6,0,3,5,7,8,9]]
def s6d3:=mD WD WP 5 9 [318579284]
def s6x3:=t16 s6d3
def s6d4:=mD WD WP 18 24 [0xbf1234012d17d00127f14b2]
def s6x4:=t16 s6d4
def s6d5:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s6L:Lw true s6R s6T 6:=by
  have z:∀ s∈s6Z,SP true s6R s6T s:=zS 0 s6B s4B s4L (zS 1 s6B s5B s5L (zS 8 s6B s4B s4L (zN)))
  have tp:TP true s6R s6T s6t:=mTP2 z
  have c:=mDC2 s6B tp 6 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) [16,32,64,128,1024,2048,8192] [1,2,4,8,256,512,4096,16384,32768] s6C1 s6K1
  have l3:=lSF2 s6d3 0 [] (dH s6P 1 1 [4]) c (LN0 true s6T 2)
  have n3:1=s6d3.length:=by decide +kernel
  have l4:=lSF2 s6d4 1 s6x3 (dH s6P 12 12 [2551261963808]) c l3 n3
  have n4:4=s6d4.length:=by decide +kernel
  have l5:=lSF2 s6d5 4 s6x4 (dH s6P 17 21 [0xe120020e220e137891e7]) c l4 n4
  exact lSr2 s6B l5

def s7T:=0xacacacacacacacac
def s7R:=[0,1,2]
def s7E:=[(0,4,5),(1,0,2),(2,1,5)]
theorem s7B:bOK s7T s7R s7E=true:=by decide +kernel
def s7Z:List SD:=[]
def s7C:List (Nat×List (Nat×Nat×Nat)):=[]
def s7t:Tb:=(s7C.map (mC true s7Z),[],[[]],[2,3,5,7],[0,1,4,6])
def s7C1:=t16 s7t.cuts
def s7K1:=t16 (s7t.kws.map mK)
def s7P:List (List Nat):=[]
def s7d2:=mD WD WP 4 4 [292]
set_option maxHeartbeats 0 in
theorem s7L:Lw true s7R s7T 3:=by
  have z:∀ s∈s7Z,SP true s7R s7T s:=zN
  have tp:TP true s7R s7T s7t:=mTP2 z
  have c:=mDC2 s7B tp 0 15 4 4 16 4369 65535 [4,8,32,128] [1,2,16,64] s7C1 s7K1
  have l2:=lSF2 s7d2 0 [] (dH s7P 0 0 []) c (LN0 true s7T 1)
  exact lSr2 s7B l2

def s8T:=0xaec0aec0aec0aec
def s8R:=[0,1,2,3]
def s8E:=[(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s8B:bOK s8T s8R s8E=true:=by decide +kernel
def s8Z:=[(43690,4,[1,2,3],false),(13107,4,[0,2,3],false),(52275,4,[0,1,2],false),(3855,3,[0,1,3],false)]
def s8C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,0,2)]),(0,[(2,0,2)]),(1,[]),(2,[]),(0,[]),(3,[])]
def s8t:Tb:=(s8C.map (mC true s8Z),[],[[]],[2,3,5,6,7,9,11],[0,1,4,8,10,12,13,14,15])
def s8C1:=t16 s8t.cuts
def s8K1:=t16 (s8t.kws.map mK)
def s8P:=[[2,0,4,6,5,1,3,7,8]]
def s8d3:=mD WD WP 5 9 [67935081012]
def s8x3:=t16 s8d3
def s8d4:=mD WD WP 17 23 [0x23f3440123f354f0a01234]
def s8x4:=t16 s8d4
def s8d5:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s8L:Lw true s8R s8T 6:=by
  have z:∀ s∈s8Z,SP true s8R s8T s:=zS 1 s8B s2B s2L (zS 0 s8B s1B s1L (zE 1 3 s8B s1B s1L (zS 0 s8B s7B s7L (zN))))
  have tp:TP true s8R s8T s8t:=mTP2 z
  have c:=mDC2 s8B tp 6 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) [4,8,32,64,128,512,2048] [1,2,16,256,1024,4096,8192,16384,32768] s8C1 s8K1
  have l3:=lSF2 s8d3 0 [] (dH s8P 0 0 []) c (LN0 true s8T 2)
  have n3:1=s8d3.length:=by decide +kernel
  have l4:=lSF2 s8d4 1 s8x3 (dH s8P 8 8 [290468192]) c l3 n3
  have n4:3=s8d4.length:=by decide +kernel
  have l5:=lSF2 s8d5 3 s8x4 (dH s8P 23 25 [0x10122122121210e330e04748]) c l4 n4
  exact lSr2 s8B l5

def s9T:=0x2ce02ce02ce02ce0
def s9R:=[0,1,2,3]
def s9E:=[(0,4,5),(1,4,6),(2,1,5),(3,2,10)]
theorem s9B:bOK s9T s9R s9E=true:=by decide +kernel
def s9Z:=[(43690,4,[2,1,3],false),(21845,4,[1,2,3],false),(65280,4,[0,1,2],false),(52275,4,[0,1,2],false),(61680,3,[0,1,3],false)]
def s9C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,1,2)]),(1,[(0,0,1),(0,0,2)]),(1,[]),(1,[(0,0,1)]),(2,[]),(3,[]),(1,[(0,0,2)]),(0,[]),(4,[])]
def s9t:Tb:=(s9C.map (mC true s9Z),[],[[]],[5,6,7,10,11,13],[0,1,2,3,4,8,9,12,14,15])
def s9C1:=t16 s9t.cuts
def s9K1:=t16 (s9t.kws.map mK)
def s9P:=[[0,4,2,9,10,6,7,8,1,3,5,11]]
def s9d3:=mD WD WP 8 13 [0xbfc324f140b3]
def s9x3:=t16 s9d3
def s9d4:=mD WD WP 14 19 [0xbf1234f140b30c3124]
def s9x4:=t16 s9d4
def s9d5:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s9L:Lw true s9R s9T 6:=by
  have z:∀ s∈s9Z,SP true s9R s9T s:=zS 1 s9B s5B s5L (zS 0 s9B s1B s1L (zS 8 s9B s4B s4L (zE 1 3 s9B s4B s4L (zS 4 s9B s0B s0L (zN)))))
  have tp:TP true s9R s9T s9t:=mTP2 z
  have c:=mDC2 s9B tp 9 1023 6 10 1024 0x4010040100401 0xfffffffffffffff [32,64,128,1024,2048,8192] [1,2,4,8,16,256,512,4096,16384,32768] s9C1 s9K1
  have l3:=lSF2 s9d3 0 [] (dH s9P 3 3 [128]) c (LN0 true s9T 2)
  have n3:2=s9d3.length:=by decide +kernel
  have l4:=lSF2 s9d4 2 s9x3 (dH s9P 21 22 [0x293201a4050e050501134]) c l3 n3
  have n4:3=s9d4.length:=by decide +kernel
  have l5:=lSF2 s9d5 3 s9x4 (dH s9P 24 26 [0x206220220206202037741b01e5]) c l4 n4
  exact lSr2 s9B l5

def s10T:=0x8f8faaa08f8faaa
def s10R:=[0,1,2,3,4]
def s10E:=[(0,0,1),(1,17,19),(2,8,12),(3,4,12),(4,1,17)]
theorem s10B:bOK s10T s10R s10E=true:=by decide +kernel
def s10Z:=[(3435973836,6,[0,2,3,4],false),(2857740885,6,[1,2,0,4],false),(808464432,4,[0,3,4],false),(3422604288,3,[0,2,4],false),(3342387,3,[2,0,4],false),(286331153,4,[2,3,4],false),(2863267840,3,[1,2,3],false),(858993459,6,[2,0,3,4],false),(2863289685,6,[1,2,0,3],false)]
def s10C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,1,2),(1,0,4),(0,1,3)]),(0,[(0,1,2),(2,0,4),(0,1,3)]),(0,[(0,1,2),(0,1,3),(1,0,5)]),(1,[(0,1,3)]),(0,[(0,1,2),(0,1,3),(2,0,5)]),(1,[(3,1,2)]),(2,[]),(0,[(0,1,2)]),(3,[]),(2,[(1,0,2)]),(4,[]),(0,[(0,1,2),(0,1,3)]),(1,[(3,2,3)]),(0,[(0,1,2),(1,0,4)]),(1,[(2,1,2)]),(2,[(1,0,1)]),(0,[(0,1,2),(2,0,4)]),(2,[(2,0,1)]),(5,[(0,0,1),(0,0,2)]),(0,[(0,1,3),(1,0,4)]),(5,[]),(0,[(0,1,3),(2,0,4)]),(6,[]),(7,[(1,2,3),(0,0,4)]),(7,[(1,1,3)]),(0,[(1,0,3)]),(1,[]),(1,[(0,1,2)]),(5,[(0,0,1)]),(8,[(0,1,3)]),(5,[(2,0,1)]),(0,[(2,1,2)]),(8,[(2,1,3)]),(0,[(0,1,3)]),(8,[]),(5,[(0,0,2)]),(0,[(2,1,3)]),(0,[(0,2,3)]),(7,[(1,2,3)]),(0,[(2,2,3)]),(7,[(3,2,3)]),(7,[]),(0,[])]
def s10t:Tb:=(s10C.map (mC true s10Z),[],[[]],[1,3,5,7,9,11,12,13,14,15,19,20,21,22,23,27],[0,2,4,6,8,10,16,17,18,24,25,26,28,29,30,31])
def s10C1:=t16 s10t.cuts
def s10K1:=t16 (s10t.kws.map mK)
def s10P:=[[6,8,10,22,7,20,3,9,43,45,49,11,0,5,44,46],[50,51,52,13,47,48,30,33,15,16,53,28,31,37,40,41],[42,2,12,14,17,18,19,21,23,26,54,55,58,60,61,34],[35,1,4,24,25,27,29,56,57,59,62,63,64,32,65,66],[36,67,38,68,69,70,39,71]]
def s10d3:=mD WD WP 5 10 [0xf1a1b9f434]
def s10x3:=t16 s10d3
def s10d4:=mD WD WP 58 101 [0x1b7fd1945401b7fcd701b7de7f1a12f4371b7b9b0d91b7b9701b7b9f7c4f1a01b7b941b7b9fd19554f361b7b97fd1401de37]
def s10x4:=t16 s10d4
def s10d5:=mD WD WP 159 122 [0x1b72fa85401fd14123801b725f2b4f0501b001fd1942354f1a01b0f0501b7801b7b93701b725cc4f0b01b725401b72f438b2d91b72701b725f7c4f1a01b7254,0x1b7b980123fcd7f05012c98c4f050128f050fd226b0f050125fd1964f05012fcd541b92fd19538f361b927f9701b001deb001de701fd1972b001f7db0]
def s10x5:=t16 s10d5
def s10d6:=mD WD WP 74 96 [0xf2a0123540123fa8801235f2b401b7235401b728f0501237f05012801b9237f1701b0012c9701235cc4c4012354f0bb2]
def s10x6:=t16 s10d6
def s10d7:=mD WD WP 6 6 [74580]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10L:Lw true s10R s10T 8:=by
  have z:∀ s∈s10Z,SP true s10R s10T s:=zS 2 s10B s3B s3L (zE 0 3 s10B s6B s6L (zS 4 s10B s2B s2L (zS 10 s10B s0B s0L (zS 0 s10B s7B s7L (zS 0 s10B s1B s1L (zS 17 s10B s0B s0L (zS 0 s10B s8B s8L (zE 0 4 s10B s9B s9L (zN)))))))))
  have tp:TP true s10R s10T s10t:=mTP2 z
  have c:=mDC2 s10B tp 43 65535 16 16 65536 (oL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,65535]) [2,8,32,128,512,2048,4096,8192,16384,32768,524288,1048576,2097152,4194304,8388608,134217728] [1,4,16,64,256,1024,65536,131072,262144,16777216,33554432,67108864,268435456,536870912,1073741824,2147483648] s10C1 s10K1
  have l3:=lSF2 s10d3 0 [] (dH s10P 0 0 []) c (LN0 true s10T 2)
  have n3:1=s10d3.length:=by decide +kernel
  have l4:=lSF2 s10d4 1 s10x3 (dH s10P 11 18 [0x8b18d6b1b18c6c66d7]) c l3 n3
  have n4:11=s10d4.length:=by decide +kernel
  have l5:=lSF2 s10d5 11 s10x4 (dH s10P 173 97 [0xb2046400170480701740804010e01b3012210016b01104901c72b8b20422b822b82b82c82b22b4b9bd2beb22e0be22be2c9bac9042a900410b4b50b0b9bab6b7,0xcacab00b000b1b1b0b091ab50e04b301100101b3101cb7cb5b67cc5ccb7400223b2401cd091313bf1cd31913140024001]) c l4 n4
  have n5:29=s10d5.length:=by decide +kernel
  have l6:=lSF2 s10d6 29 s10x5 (dH s10P 415 21 [0xe03040e15061123e10550e33003051bdbd516e115010404145181b30106631313157d857e05e0353d9553050404349b4b903021615504232ce525628da20044,0xe8410e0232ba0e01a0b502b62b70e1402bfcfc0d020e1c09c0db0040eb40a02dc2dd0d10e1631501040e110e0131de01bb11c80e4101a0e0d21d311df1bb00c,0x10e1a01f001f010e1c10e2bbb4bbf020e8c10e2bc53f03d45f045303d5d500bc40e6bcbc3021120e0b5d10e130533503040e13021120e03e00e23f050030e02c,0x2235632c2204042c220f0602d2221e03213151631f073101040414b61f081f0901010131e1212365024e0200200f0a221123f0b2232d3211363150440100f0c1,0xe02c311c71c3c31b71e13]) c l5 n5
  have n6:13=s10d6.length:=by decide +kernel
  have l7:=lSF2 s10d7 13 s10x6 (dH s10P 48 66 [0xc444c5050085b35ce595d400c50c4004040c4404c5b4b90baa0b50b60b7bfcfd0]) c l6 n6
  exact lSr2 s10B l7

def s11T:=0x7e7e7e7e7e7e7e7e
def s11R:=[0,1,2]
def s11E:=[(0,0,1),(1,0,2),(2,0,4)]
theorem s11B:bOK s11T s11R s11E=true:=by decide +kernel
def s11Z:List SD:=[]
def s11C:List (Nat×List (Nat×Nat×Nat)):=[]
def s11t:Tb:=(s11C.map (mC true s11Z),[],[[]],[1,2,3,4,5,6],[0,7])
def s11C1:=t16 s11t.cuts
def s11K1:=t16 (s11t.kws.map mK)
def s11P:=[[0,5,10,1,2,3,4,6,7,8,9,11,12,13,14]]
def s11d2:=mD WD WP 51 106 [0xd2f192401fd13d401fce401fd19840f9814a1f3c40fa7240fd199b30fd193b3fd19a0b30bfd14fd19b124fd19cb2fd227b2fd19db2]
def s11x2:=t16 s11d2
def s11d3:=mD WD WP 44 66 [0xd2012401f19b0db01b0dcb2ab2012f3c4b40124f2ab20bfb3012d14d00124f14b2]
def s11x3:=t16 s11d3
def s11d4:=mD WD WP 4 4 [292]
set_option maxHeartbeats 0 in
theorem s11L:Lw true s11R s11T 5:=by
  have z:∀ s∈s11Z,SP true s11R s11T s:=zN
  have tp:TP true s11R s11T s11t:=mTP2 z
  have c:=mDC2 s11B tp 0 3 6 2 4 1365 4095 [2,4,8,16,32,64] [1,128] s11C1 s11K1
  have l2:=lSF2 s11d2 0 [] (dH s11P 0 0 []) c (LN0 true s11T 1)
  have n2:15=s11d2.length:=by decide +kernel
  have l3:=lSF2 s11d3 15 s11x2 (dH s11P 18 22 [0x345611789a22b0b1b2b3]) c l2 n2
  have n3:12=s11d3.length:=by decide +kernel
  have l4:=lSF2 s11d4 12 s11x3 (dH s11P 12 13 [57544366727856]) c l3 n3
  exact lSr2 s11B l4

def s12T:=0x6e6e6e6e6e6e6e6e
def s12R:=[0,1,2]
def s12E:=[(0,0,1),(1,0,2),(2,3,7)]
theorem s12B:bOK s12T s12R s12E=true:=by decide +kernel
def s12Z:List SD:=[]
def s12C:List (Nat×List (Nat×Nat×Nat)):=[]
def s12t:Tb:=(s12C.map (mC true s12Z),[],[[]],[1,2,3,5,6],[0,4,7])
def s12C1:=t16 s12t.cuts
def s12K1:=t16 (s12t.kws.map mK)
def s12P:=[[0,1,2,3]]
def s12d1:=mD WD WP 6 14 [0xfd1994fd19c14]
def s12x1:=t16 s12d1
def s12d2:=mD WD WP 12 18 [0xa014b4b20bfb3d00b3]
def s12x2:=t16 s12d2
def s12d3:=mD WD WP 4 4 [292]
set_option maxHeartbeats 0 in
theorem s12L:Lw true s12R s12T 4:=by
  have z:∀ s∈s12Z,SP true s12R s12T s:=zN
  have tp:TP true s12R s12T s12t:=mTP2 z
  have c:=mDC2 s12B tp 0 7 5 3 8 4681 32767 [2,4,8,32,64] [1,16,128] s12C1 s12K1
  have l1:=lSF2 s12d1 0 [] (dH s12P 0 0 []) c (LN0 true s12T 0)
  have n1:2=s12d1.length:=by decide +kernel
  have l2:=lSF2 s12d2 2 s12x1 (dH s12P 2 2 [1]) c l1 n1
  have n2:4=s12d2.length:=by decide +kernel
  have l3:=lSF2 s12d3 4 s12x2 (dH s12P 4 4 [291]) c l2 n2
  exact lSr2 s12B l3

def s13T:=0x28ec28ec28ec28ec
def s13R:=[0,1,2,3]
def s13E:=[(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem s13B:bOK s13T s13R s13E=true:=by decide +kernel
def s13Z:=[(43690,4,[1,2,3],false),(61455,4,[0,1,2],false),(52275,4,[0,1,2],false),(61680,3,[0,1,3],false),(65280,4,[0,1,2],false)]
def s13C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(0,[(0,0,2)]),(3,[]),(4,[])]
def s13t:Tb:=(s13C.map (mC true s13Z),[],[[]],[2,3,5,6,7,11,13],[0,1,4,8,9,10,12,14,15])
def s13C1:=t16 s13t.cuts
def s13K1:=t16 (s13t.kws.map mK)
def s13P:=[[0,2,1,4,5,6,3,7,8]]
def s13d3:=mD WD WP 5 7 [251925044]
def s13x3:=t16 s13d3
def s13d4:=mD WD WP 14 19 [0xbf1234f140b30c3124]
def s13x4:=t16 s13d4
def s13d5:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s13L:Lw true s13R s13T 6:=by
  have z:∀ s∈s13Z,SP true s13R s13T s:=zS 1 s13B s12B s12L (zE 2 3 s13B s4B s4L (zE 1 3 s13B s1B s1L (zS 4 s13B s0B s0L (zS 8 s13B s1B s1L (zN)))))
  have tp:TP true s13R s13T s13t:=mTP2 z
  have c:=mDC2 s13B tp 6 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) [4,8,32,64,128,2048,8192] [1,2,16,256,512,1024,4096,16384,32768] s13C1 s13K1
  have l3:=lSF2 s13d3 0 [] (dH s13P 0 0 []) c (LN0 true s13T 2)
  have n3:1=s13d3.length:=by decide +kernel
  have l4:=lSF2 s13d4 1 s13x3 (dH s13P 8 8 [86074897]) c l3 n3
  have n4:3=s13d4.length:=by decide +kernel
  have l5:=lSF2 s13d5 3 s13x4 (dH s13P 15 17 [0xeb53374841e04322]) c l4 n4
  exact lSr2 s13B l5

def s14T:=0x8e8e8e8e8e8e8e8e
def s14R:=[0,1,2]
def s14E:=[(0,0,1),(1,0,2),(2,1,5)]
theorem s14B:bOK s14T s14R s14E=true:=by decide +kernel
def s14Z:List SD:=[]
def s14C:List (Nat×List (Nat×Nat×Nat)):=[]
def s14t:Tb:=(s14C.map (mC true s14Z),[],[[]],[1,2,3,7],[0,4,5,6])
def s14C1:=t16 s14t.cuts
def s14K1:=t16 (s14t.kws.map mK)
def s14P:List (List Nat):=[]
def s14d3:=mD WD WP 4 4 [292]
set_option maxHeartbeats 0 in
theorem s14L:Lw true s14R s14T 4:=by
  have z:∀ s∈s14Z,SP true s14R s14T s:=zN
  have tp:TP true s14R s14T s14t:=mTP2 z
  have c:=mDC2 s14B tp 0 15 4 4 16 4369 65535 [2,4,8,128] [1,16,32,64] s14C1 s14K1
  have l3:=lSF2 s14d3 0 [] (dH s14P 0 0 []) c (LN0 true s14T 2)
  exact lSr2 s14B l3

def s15T:=0x8ac08ac08ac08ac
def s15R:=[0,1,2,3]
def s15E:=[(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem s15B:bOK s15T s15R s15E=true:=by decide +kernel
def s15Z:=[(52428,4,[2,3,0],true),(255,3,[0,1,2],false),(43690,3,[1,2,3],false),(52275,4,[0,1,2],false)]
def s15C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s15t:Tb:=(s15C.map (mC true s15Z),[],[[]],[2,3,5,7,11],[0,1,4,6,8,9,10,12,13,14,15])
def s15C1:=t16 s15t.cuts
def s15K1:=t16 (s15t.kws.map mK)
def s15P:=[[0,1,5,4,2,7,8,9,6,10,3]]
def s15d2:=mD WD WP 8 16 [0xd00fcf4d0fd13f34]
def s15x2:=t16 s15d2
def s15d3:=mD WD WP 33 52 [0xf2c0234d0a0b0012fcf4b4d0034d003f354f05d0034fd13f12b0]
def s15x3:=t16 s15d3
def s15d4:=mD WD WP 25 36 [0xa01234b4b2f15b2d00b00123f354f0501234]
def s15x4:=t16 s15d4
def s15d5:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s15L:Lw true s15R s15T 6:=by
  have z:∀ s∈s15Z,SP true s15R s15T s:=zS 2 s15B s14B s14L (zS 0 s15B s7B s7L (zS 1 s15B s0B s0L (zE 1 3 s15B s1B s1L (zN))))
  have tp:TP true s15R s15T s15t:=mTP2 z
  have c:=mDC2 s15B tp 4 2047 5 11 2048 17600780175361 0x7fffffffffffff [4,8,32,128,2048] [1,2,16,64,256,512,1024,4096,8192,16384,32768] s15C1 s15K1
  have l2:=lSF2 s15d2 0 [] (dH s15P 0 0 []) c (LN0 true s15T 1)
  have n2:2=s15d2.length:=by decide +kernel
  have l3:=lSF2 s15d3 2 s15x2 (dH s15P 4 4 [13090]) c l2 n2
  have n3:7=s15d3.length:=by decide +kernel
  have l4:=lSF2 s15d4 7 s15x3 (dH s15P 19 19 [0x3281510025679460a7]) c l3 n3
  have n4:6=s15d4.length:=by decide +kernel
  have l5:=lSF2 s15d5 6 s15x4 (dH s15P 19 22 [0xe1342414810e150e21671]) c l4 n4
  exact lSr2 s15B l5

def s16T:=0x80ae80ae80ae80ae
def s16R:=[0,1,2,3]
def s16E:=[(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem s16B:bOK s16T s16R s16E=true:=by decide +kernel
def s16Z:=[(52428,3,[3,2,0],true)]
def s16C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s16t:Tb:=(s16C.map (mC true s16Z),[],[[]],[1,2,3,5,7,15],[0,4,6,8,9,10,11,12,13,14])
def s16C1:=t16 s16t.cuts
def s16K1:=t16 (s16t.kws.map mK)
def s16P:=[[0]]
def s16d4:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s16L:Lw true s16R s16T 5:=by
  have z:∀ s∈s16Z,SP true s16R s16T s:=zS 2 s16B s0B s0L (zN)
  have tp:TP true s16R s16T s16t:=mTP2 z
  have c:=mDC2 s16B tp 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff [2,4,8,32,128,32768] [1,16,64,256,512,1024,2048,4096,8192,16384] s16C1 s16K1
  have l4:=lSF2 s16d4 0 [] (dH s16P 2 2 [0]) c (LN0 true s16T 3)
  exact lSr2 s16B l4

def s17T:=0xaae0aae0aae0aae
def s17R:=[0,1,2,3]
def s17E:=[(0,0,1),(1,0,2),(2,2,6),(3,2,10)]
theorem s17B:bOK s17T s17R s17E=true:=by decide +kernel
def s17Z:=[(52428,4,[2,3,0],true)]
def s17C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s17t:Tb:=(s17C.map (mC true s17Z),[],[[]],[1,2,3,5,7,9,11],[0,4,6,8,10,12,13,14,15])
def s17C1:=t16 s17t.cuts
def s17K1:=t16 (s17t.kws.map mK)
def s17P:=[[0]]
def s17d4:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s17L:Lw true s17R s17T 5:=by
  have z:∀ s∈s17Z,SP true s17R s17T s:=zS 2 s17B s14B s14L (zN)
  have tp:TP true s17R s17T s17t:=mTP2 z
  have c:=mDC2 s17B tp 1 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) [2,4,8,32,128,512,2048] [1,16,64,256,1024,4096,8192,16384,32768] s17C1 s17K1
  have l4:=lSF2 s17d4 0 [] (dH s17P 2 3 [227]) c (LN0 true s17T 3)
  exact lSr2 s17B l4

def s18T:=0x8a8f8fc08a8f8fc
def s18R:=[0,1,2,3,4]
def s18E:=[(0,10,11),(1,0,2),(2,0,4),(3,2,10),(4,2,18)]
theorem s18B:bOK s18T s18R s18E=true:=by decide +kernel
def s18Z:=[(3422604288,3,[0,2,4],false),(2852170240,3,[1,2,4],false),(3425946675,6,[0,2,1,4],false),(2863267840,3,[1,2,3],false),(4042264335,6,[0,1,2,3],false),(3435973836,5,[4,3,2,0],true),(2779096485,5,[0,1,3,4],false)]
def s18C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[(3,1,2)]),(3,[]),(4,[]),(5,[]),(6,[])]
def s18t:Tb:=(s18C.map (mC true s18Z),[],[[]],[2,3,4,5,6,7,11,12,13,14,15,19,21,23,27],[0,1,8,9,10,16,17,18,20,22,24,25,26,28,29,30,31])
def s18C1:=t16 s18t.cuts
def s18K1:=t16 (s18t.kws.map mK)
def s18P:=[[0,1,3,5,4,7,8,2,6,9,10,11]]
def s18d4:=mD WD WP 9 13 [0xf2c02354d91b3]
def s18x4:=t16 s18d4
def s18d5:=mD WD WP 23 31 [0xa012354d00b001b7b3f0a01b0012c97]
def s18x5:=t16 s18d5
def s18d6:=mD WD WP 6 6 [74580]
set_option maxHeartbeats 0 in
theorem s18L:Lw true s18R s18T 7:=by
  have z:∀ s∈s18Z,SP true s18R s18T s:=zS 10 s18B s0B s0L (zS 9 s18B s0B s0L (zE 1 3 s18B s13B s13L (zS 17 s18B s0B s0L (zE 2 4 s18B s15B s15L (zS 2 s18B s16B s16L (zE 0 2 s18B s17B s17L (zN)))))))
  have tp:TP true s18R s18T s18t:=mTP2 z
  have c:=mDC2 s18B tp 7 131071 15 17 131072 (oL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) [4,8,16,32,64,128,2048,4096,8192,16384,32768,524288,2097152,8388608,134217728] [1,2,256,512,1024,65536,131072,262144,1048576,4194304,16777216,33554432,67108864,268435456,536870912,1073741824,2147483648] s18C1 s18K1
  have l4:=lSF2 s18d4 0 [] (dH s18P 0 0 []) c (LN0 true s18T 3)
  have n4:2=s18d4.length:=by decide +kernel
  have l5:=lSF2 s18d5 2 s18x4 (dH s18P 12 12 [5497927696960]) c l4 n4
  have n5:5=s18d5.length:=by decide +kernel
  have l6:=lSF2 s18d6 5 s18x5 (dH s18P 39 41 [0x3001518110012121303360e23020900a4224b0020]) c l5 n5
  exact lSr2 s18B l6

def s19T:=0x8282828282828282
def s19R:=[0,1,2]
def s19E:=[(0,0,1),(1,1,3),(2,1,5)]
theorem s19B:bOK s19T s19R s19E=true:=by decide +kernel
def s19Z:List SD:=[]
def s19C:List (Nat×List (Nat×Nat×Nat)):=[]
def s19t:Tb:=(s19C.map (mC true s19Z),[],[[]],[1,7],[0,2,3,4,5,6])
def s19C1:=t16 s19t.cuts
def s19K1:=t16 (s19t.kws.map mK)
def s19P:=[[0,1,2,3]]
def s19d1:=mD WD WP 6 9 [48538901412]
def s19x1:=t16 s19d1
def s19d2:=mD WD WP 12 17 [0xd2024dbb2a014b4b2]
def s19x2:=t16 s19d2
def s19d3:=mD WD WP 4 4 [292]
set_option maxHeartbeats 0 in
theorem s19L:Lw true s19R s19T 4:=by
  have z:∀ s∈s19Z,SP true s19R s19T s:=zN
  have tp:TP true s19R s19T s19t:=mTP2 z
  have c:=mDC2 s19B tp 0 63 2 6 64 65 4095 [2,128] [1,4,8,16,32,64] s19C1 s19K1
  have l1:=lSF2 s19d1 0 [] (dH s19P 0 0 []) c (LN0 true s19T 0)
  have n1:2=s19d1.length:=by decide +kernel
  have l2:=lSF2 s19d2 2 s19x1 (dH s19P 4 4 [272]) c l1 n1
  have n2:4=s19d2.length:=by decide +kernel
  have l3:=lSF2 s19d3 4 s19x2 (dH s19P 4 4 [291]) c l2 n2
  exact lSr2 s19B l3

def s20T:=0x802e802e802e802e
def s20R:=[0,1,2,3]
def s20E:=[(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem s20B:bOK s20T s20R s20E=true:=by decide +kernel
def s20Z:=[(43690,4,[3,1,2],true),(61680,4,[0,1,3],false),(52428,4,[2,3,0],true),(61455,4,[0,1,2],false),(255,3,[0,1,2],false),(43605,4,[1,0,2],false)]
def s20C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,1,2)]),(1,[(0,0,1)]),(2,[]),(0,[(2,1,2)]),(1,[(2,0,2)]),(2,[(0,2,1)]),(1,[(2,0,1)]),(3,[]),(4,[]),(1,[]),(5,[]),(0,[]),(2,[(0,2,0)]),(1,[(0,0,2)])]
def s20t:Tb:=(s20C.map (mC true s20Z),[],[[]],[1,2,3,5,15],[0,4,6,7,8,9,10,11,12,13,14])
def s20C1:=t16 s20t.cuts
def s20K1:=t16 (s20t.kws.map mK)
def s20P:=[[2,0,1,8,9,7,11,14,5,18,22,15,16,17,19,20],[21,23,24,3,27,28,29,10,4,6,25,26,30,32,33,34],[35,38,39,40,47,12,13,31,36,37,41,42,43,44,45,46],[48,49,50,51,52,53,54,55,56,57,58]]
def s20d2:=mD WD WP 4 11 [0xf06fd19ebf4]
def s20x2:=t16 s20d2
def s20d3:=mD WD WP 74 28 [0xf15d0d234f15f06d224f2c0bf34fd142b2f06da0bf40bffd19f34f15f060bf4f0c0bf340bffd143b00f7e1f634f060bfb0fd228bf134fd19eb2f06f210bf4f06,0xfd1a0bf34f06fd11bb3fd22912b0]
def s20x3:=t16 s20d3
def s20d4:=mD WD WP 191 94 [0xfd14401234fd11cb20123fd22a4f15d21234d0d207f06d202b0f2c01b00123fd22b4f15a1234a0bf17f05a0b0fd1420127fa9b2da0bf17d0da0b0f06da01240f,0xd19f123401faab0f150bf17f15d00b0f150c3124f15f060b0f04012340123f634f060bf2340bf1b77f050bf17fd144b2f04b20f7eb30bf13f634fd22c0bf134f,0x21b2f060bf7f53012b0f22b2f06fd1a0b3f06fd11bb3fd11b0b3fd11bb301fd1a1b3d901b0f0cb2fd1a2b20fd143b3]
def s20x4:=t16 s20d4
def s20d5:=mD WD WP 38 60 [0xd201234ab2dab2f15b20bfb30bf17d00b30c312b0f060b301b7b0f0501b0]
def s20x5:=t16 s20d5
def s20d6:=mD WD WP 5 5 [4660]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20L:Lw true s20R s20T 7:=by
  have z:∀ s∈s20Z,SP true s20R s20T s:=zS 1 s20B s5B s5L (zS 4 s20B s19B s19L (zS 2 s20B s12B s12L (zE 2 3 s20B s14B s14L (zS 0 s20B s0B s0L (zE 0 3 s20B s19B s19L (zN))))))
  have tp:TP true s20R s20T s20t:=mTP2 z
  have c:=mDC2 s20B tp 14 2047 5 11 2048 17600780175361 0x7fffffffffffff [2,4,8,32,32768] [1,16,64,128,256,512,1024,2048,4096,8192,16384] s20C1 s20K1
  have l2:=lSF2 s20d2 0 [] (dH s20P 0 0 []) c (LN0 true s20T 1)
  have n2:1=s20d2.length:=by decide +kernel
  have l3:=lSF2 s20d3 1 s20x2 (dH s20P 5 6 [1967985]) c l2 n2
  have n3:17=s20d3.length:=by decide +kernel
  have l4:=lSF2 s20d4 17 s20x3 (dH s20P 103 11 [0x2107b02e100b871b022b12bd10b1118b210b2198189b310b31b471b0b411be501223050b50ab1121e0beb5b6b6b7021bfa1c004b9ba1e0bb42009b4b7b98ba1b,0xb881c12b52a]) c l3 n3
  have n4:45=s20d4.length:=by decide +kernel
  have l5:=lSF2 s20d5 45 s20x4 (dH s20P 256 76 [0x11722b03b1bc310016b2020290b322700b4113b5536ca12216ab644b73bc300bf322c011881331b9ba3bbcb3e0bc00c1522cc11b26a63113c2c3c4c5bdbd71,0xcd1e0b614122003ce530202400c6c74c84cf1d01011011b91c21040d1d2d3d40e1c902b842440402424090e1bab8c3b80e131d513c430322d60e330bcd7161d8,0xd9da30522db00b30bbc50c6c90030e031dc130dd0c74552e0352511de500df5322b74c845225]) c l4 n4
  have n5:11=s20d5.length:=by decide +kernel
  have l6:=lSF2 s20d6 11 s20x5 (dH s20P 26 34 [0x7006b0446b16b269b304b40b50a0b64b74]) c l5 n5
  exact lSr2 s20B l6

def s21T:=0x80008afa80008afa
def s21R:=[0,1,2,3,4]
def s21E:=[(0,0,1),(1,13,15),(2,0,4),(3,4,12),(4,1,17)]
theorem s21B:bOK s21T s21R s21E=true:=by decide +kernel
def s21Z:=[(13107,3,[0,2,3],false),(3435934515,7,[0,2,3,1],false)]
def s21C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s21t:Tb:=(s21C.map (mC true s21Z),[],[[]],[1,3,4,5,6,7,9,11,15,31],[0,2,8,10,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30])
def s21C1:=t16 s21t.cuts
def s21K1:=t16 (s21t.kws.map mK)
def s21P:=[[1,0]]
def s21d6:=mD WD WP 6 6 [74580]
set_option maxHeartbeats 0 in
theorem s21L:Lw true s21R s21T 7:=by
  have z:∀ s∈s21Z,SP true s21R s21T s:=zS 0 s21B s0B s0L (zE 1 4 s21B s20B s20L (zN))
  have tp:TP true s21R s21T s21t:=mTP2 z
  have c:=mDC2 s21B tp 2 4194303 10 22 4194304 (oL [17592190238721,0x4000010000040,72057611217801216,262144]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) [2,8,16,32,64,128,512,2048,32768,2147483648] [1,4,256,1024,4096,8192,16384,65536,131072,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824] s21C1 s21K1
  have l6:=lSF2 s21d6 0 [] (dH s21P 34 38 [0x10e110e510011001001001001e10e310011001]) c (LN0 true s21T 5)
  exact lSr2 s21B l6

def s22T:=0xeac8eac8eac8eac8
def s22R:=[0,1,2,3]
def s22E:=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s22B:bOK s22T s22R s22E=true:=by decide +kernel
def s22Z:List SD:=[]
def s22C:List (Nat×List (Nat×Nat×Nat)):=[]
def s22t:Tb:=(s22C.map (mC true s22Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
def s22C1:=t16 s22t.cuts
def s22K1:=t16 (s22t.kws.map mK)
def s22P:List (List Nat):=[]
def s22d3:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s22L:Lw true s22R s22T 4:=by
  have z:∀ s∈s22Z,SP true s22R s22T s:=zN
  have tp:TP true s22R s22T s22t:=mTP2 z
  have c:=mDC2 s22B tp 0 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [8,64,128,512,2048,8192,16384,32768] [1,2,4,16,32,256,1024,4096] s22C1 s22K1
  have l3:=lSF2 s22d3 0 [] (dH s22P 0 0 []) c (LN0 true s22T 2)
  exact lSr2 s22B l3

def s23T:=0x2cea2cea2cea2cea
def s23R:=[0,1,2,3]
def s23E:=[(0,0,1),(1,4,6),(2,2,6),(3,1,9)]
theorem s23B:bOK s23T s23R s23E=true:=by decide +kernel
def s23Z:=[(21845,4,[1,2,3],false),(43690,4,[3,1,2],true),(65280,4,[0,1,2],false),(52428,4,[0,2,3],false),(3855,3,[1,0,3],false),(61680,3,[0,1,3],false)]
def s23C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,0,1),(0,0,2)]),(1,[(0,1,0),(3,2,0)]),(1,[(0,1,0)]),(2,[]),(0,[(0,0,1)]),(1,[(3,2,0)]),(0,[(0,0,2)]),(3,[]),(4,[]),(1,[]),(0,[]),(5,[]),(0,[(2,0,1)]),(1,[(0,2,0)])]
def s23t:Tb:=(s23C.map (mC true s23Z),[],[[]],[1,3,5,6,7,10,11,13],[0,2,4,8,9,12,14,15])
def s23C1:=t16 s23t.cuts
def s23K1:=t16 (s23t.kws.map mK)
def s23P:=[[3,7,8,2,4,11,9,10,14,5,15,16,18,6,17,21],[0,1,12,19,20,13,22,23]]
def s23d3:=mD WD WP 5 9 [64593067060]
def s23x3:=t16 s23d3
def s23d4:=mD WD WP 49 76 [0xf21012340bfc3b0f0a0bf17012fab7d001b77c31f7f27f53c31b0f0a0c3124f0c012340facb3]
def s23x4:=t16 s23d4
def s23d5:=mD WD WP 20 30 [0xbf1234d00b30c3b301b7b0f0a01b0]
def s23x5:=t16 s23d5
def s23d6:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s23L:Lw true s23R s23T 7:=by
  have z:∀ s∈s23Z,SP true s23R s23T s:=zS 0 s23B s1B s1L (zS 1 s23B s19B s19L (zS 8 s23B s4B s4L (zS 2 s23B s2B s2L (zS 0 s23B s7B s7L (zS 4 s23B s0B s0L (zN))))))
  have tp:TP true s23R s23T s23t:=mTP2 z
  have c:=mDC2 s23B tp 14 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [2,8,32,64,128,1024,2048,8192] [1,4,16,256,512,4096,16384,32768] s23C1 s23K1
  have l3:=lSF2 s23d3 0 [] (dH s23P 2 4 [46518]) c (LN0 true s23T 2)
  have n3:1=s23d3.length:=by decide +kernel
  have l4:=lSF2 s23d4 1 s23x3 (dH s23P 11 12 [53346048389656]) c l3 n3
  have n4:10=s23d4.length:=by decide +kernel
  have l5:=lSF2 s23d5 10 s23x4 (dH s23P 111 5 [0x432642734421e020081121a12b0433421e0500b3b7521e0b1543b864b973e0b20e0255210a10e010b44343ba221bb12b10020e1245363547511bc002099b05b4,8416]) c l4 n4
  have n5:5=s23d5.length:=by decide +kernel
  have l6:=lSF2 s23d6 5 s23x5 (dH s23P 24 27 [0x71167676700681a1b0001b300b1]) c l5 n5
  exact lSr2 s23B l6

def s24T:=0x28c828c828c828c8
def s24R:=[0,1,2,3]
def s24E:=[(0,2,3),(1,1,3),(2,2,6),(3,5,13)]
theorem s24B:bOK s24T s24R s24E=true:=by decide +kernel
def s24Z:=[(61680,4,[0,1,3],false),(43690,4,[1,2,3],false),(65280,4,[0,1,2],false),(52428,3,[0,2,3],false)]
def s24C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(0,1,2)]),(0,[(2,0,1)]),(2,[]),(2,[(0,0,1)]),(2,[(0,0,2)]),(1,[(2,1,2)]),(3,[]),(2,[(2,0,2)]),(1,[]),(2,[(2,0,1)]),(0,[(0,0,2)])]
def s24t:Tb:=(s24C.map (mC true s24Z),[],[[]],[3,6,7,11,13],[0,1,2,4,5,8,9,10,12,14,15])
def s24C1:=t16 s24t.cuts
def s24K1:=t16 (s24t.kws.map mK)
def s24P:=[[0,3,1,7,9,2,12,14,5,17,18,13,15,16,19,20],[24,26,21,22,28,30,4,6,23,25,27,40,8,29,31,34],[35,42,43,48,51,10,32,33,11,36,37,38,39,41,44,45],[46,47,49,50,52,53,54,55,56,57,58,59]]
def s24d2:=mD WD WP 4 10 [0xfd1a3bfb74]
def s24x2:=t16 s24d2
def s24d3:=mD WD WP 84 32 [0xfd11c01b74d2abf34f05d2a14d20bfb7401fceb0db0bfb0fa901b0bf1f99b0f04bf1b0fd14512340bfb7f3d4f0c0bfb74f2201b0fd22d12340fd1a41b74f0cf5,0x9024fd1451b7b0fd1a3b2f0cfd1a50b0]
def s24x3:=t16 s24d3
def s24d4:=mD WD WP 202 98 [0xfd14401234fd11cb2fd22eb2fd146b2d2ab3d2dab3d20bfb0f14d20b0d201b724f05d201701fce23401fd22fb0db0bfb0db01b724f05db017f2c01234fd11db2,0xf80b2a0bf17f05a014fd14201234fa9b2da0c3124da01b77bf1f99234f0401b0f04bfb3f04b30f7eb2f210b30bf1b770bf1b74fd19d0123401fd1a6b0f5301b0,0xf22b20c31b724fd230012340fd1a4b3f5901b724d901234f0cb2fd11d01b724d9b20f7eb301b72f3d4f0c01b724fd1a5b2]
def s24x4:=t16 s24d4
def s24d5:=mD WD WP 37 59 [0xd201234dbb2ab2dab20bfb3f140b30c3b3f590b301b7b001b724f0501b0]
def s24x5:=t16 s24d5
def s24d6:=mD WD WP 5 5 [4660]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24L:Lw true s24R s24T 7:=by
  have z:∀ s∈s24Z,SP true s24R s24T s:=zS 4 s24B s4B s4L (zS 1 s24B s5B s5L (zS 8 s24B s1B s1L (zS 2 s24B s0B s0L (zN))))
  have tp:TP true s24R s24T s24t:=mTP2 z
  have c:=mDC2 s24B tp 12 2047 5 11 2048 17600780175361 0x7fffffffffffff [8,64,128,2048,8192] [1,2,4,16,32,256,512,1024,4096,16384,32768] s24C1 s24K1
  have l2:=lSF2 s24d2 0 [] (dH s24P 0 0 []) c (LN0 true s24T 1)
  have n2:1=s24d2.length:=by decide +kernel
  have l3:=lSF2 s24d3 1 s24x2 (dH s24P 6 6 [140838]) c l2 n2
  have n3:19=s24d3.length:=by decide +kernel
  have l4:=lSF2 s24d4 19 s24x3 (dH s24P 108 15 [0x5620b071bb0b0b1062b175b222590b2295822b08e1007bc10a200a25b32b4552b721132b32b42b190011b8bd0b50b52be0b600b6bf20c10bfa28022c12b9b5c2,0x2b81010babdb6ba]) c l3 n3
  have n4:48=s24d4.length:=by decide +kernel
  have l5:=lSF2 s24d5 48 s24x4 (dH s24P 234 61 [0x3322600b0711b12332b2494ab3bbbbb4b73422300b8311bd322355b533cabeb600633bf20b911c2b240e02ba0e18c311733cbb900cc22944cd2112c41c5162ce,0x4cfd0d12ab5ba0e030c011d20e030c6c700322d30030311d4b3330e272d52c41e0c000d631e13c81322d711300d83131e0c91b92d9202c5212c03da3c60c811c,0x910e3110b42be2db2dc20e22dddedff000c70e2101e7010b7bcb6bc0c30e5]) c l4 n4
  have n5:11=s24d5.length:=by decide +kernel
  have l6:=lSF2 s24d6 11 s24x5 (dH s24P 26 33 [0x64b047004b1114b2009a11b3b4b701b80]) c l5 n5
  exact lSr2 s24B l6

def s25T:=0x2ac02ac02ac02ac0
def s25R:=[0,1,2,3]
def s25E:=[(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem s25B:bOK s25T s25R s25E=true:=by decide +kernel
def s25Z:=[(43690,4,[3,1,2],false)]
def s25C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s25t:Tb:=(s25C.map (mC true s25Z),[],[[]],[6,7,9,11,13],[0,1,2,3,4,5,8,10,12,14,15])
def s25C1:=t16 s25t.cuts
def s25K1:=t16 (s25t.kws.map mK)
def s25P:=[[0]]
def s25d4:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s25L:Lw true s25R s25T 5:=by
  have z:∀ s∈s25Z,SP true s25R s25T s:=zS 1 s25B s5B s5L (zN)
  have tp:TP true s25R s25T s25t:=mTP2 z
  have c:=mDC2 s25B tp 1 2047 5 11 2048 17600780175361 0x7fffffffffffff [64,128,512,2048,8192] [1,2,4,8,16,32,256,1024,4096,16384,32768] s25C1 s25K1
  have l4:=lSF2 s25d4 0 [] (dH s25P 2 3 [228]) c (LN0 true s25T 3)
  exact lSr2 s25B l4

def s26T:=0x8a8f8cc08a8f8cc
def s26R:=[0,1,2,3,4]
def s26E:=[(0,10,11),(1,0,2),(2,8,12),(3,2,10),(4,2,18)]
theorem s26B:bOK s26T s26R s26E=true:=by decide +kernel
def s26Z:=[(2863311530,6,[1,2,3,4],false),(21845,3,[2,1,3],false),(15728880,3,[0,1,4],false),(2694881440,4,[1,3,4],false),(3422604288,3,[0,2,4],false),(2863267840,3,[1,2,3],false),(572662306,4,[2,3,4],false),(808464432,4,[0,3,4],false),(4042264335,6,[0,1,2,3],false),(2863289685,7,[1,2,0,3],false),(3425946675,7,[0,1,2,4],false),(2852170240,3,[1,2,4],false),(3435973836,5,[4,3,2,0],true),(3435934515,5,[0,2,3,1],false)]
def s26C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,1,2),(2,0,4),(0,1,3),(1,5,6)]),(0,[(0,1,2),(0,1,3),(1,0,5)]),(1,[]),(0,[(0,1,2),(1,0,4)]),(2,[]),(0,[(0,1,2),(2,0,4)]),(0,[(0,1,2),(0,1,3)]),(0,[(0,1,2),(2,1,3)]),(3,[]),(0,[(0,1,2),(1,0,4),(0,1,3)]),(0,[(0,1,2),(2,0,4),(0,1,3)]),(0,[(0,1,2),(0,1,3),(2,0,5)]),(4,[]),(5,[]),(6,[]),(7,[(0,0,2)]),(8,[]),(0,[(0,1,3),(1,0,4)]),(7,[]),(7,[(2,0,1)]),(6,[(0,0,1)]),(9,[(0,1,3),(2,0,4)]),(8,[(2,1,2)]),(0,[(0,1,3),(2,0,4)]),(10,[]),(9,[]),(10,[(3,0,1)]),(11,[]),(10,[(0,0,1)]),(6,[(2,0,2)]),(12,[]),(0,[(0,2,3)]),(10,[(0,0,3)]),(10,[(0,1,3)]),(9,[(0,0,1)]),(9,[(2,0,1)]),(9,[(1,0,3)]),(10,[(2,1,3)]),(13,[]),(9,[(0,1,3)]),(8,[(2,2,3)]),(10,[(0,2,3)]),(10,[(2,2,3)]),(9,[(2,1,3)]),(9,[(3,1,3)]),(8,[(1,1,2)]),(10,[(0,0,2)]),(0,[]),(9,[(3,0,1)])]
def s26t:Tb:=(s26C.map (mC true s26Z),[],[[]],[2,3,6,7,11,12,13,14,15,19,21,23,27],[0,1,4,5,8,9,10,16,17,18,20,22,24,25,26,28,29,30,31])
def s26C1:=t16 s26t.cuts
def s26K1:=t16 (s26t.kws.map mK)
def s26P:=[[2,4,8,12,14,13,18,3,15,30,16,24,25,27,47,6],[81,1,5,19,171,31,50,55,40,223,51,7,56,65,68,78],[49,52,53,61,62,63,66,67,80,95,17,57,58,60,64,72],[75,76,77,84,86,89,92,94,98,99,170,173,190,255,54,59],[69,70,73,79,83,22,87,88,90,97,102,103,169,189,238,240],[74,82,85,93,96,178,188,192,193,194,201,202,203,227,228,245],[254,20,71,91,100,101,104,105,109,110,111,117,124,126,127,128],[39,130,139,143,144,145,147,149,152,157,158,159,176,177,179,180],[181,182,183,184,185,186,187,195,196,200,204,205,207,211,212,213],[215,216,217,218,219,222,225,226,231,233,239,241,242,243,33,107],[108,112,113,114,115,116,118,119,121,122,125,38,129,131,132,134],[135,136,137,138,140,141,142,146,148,150,151,153,154,155,156,160],[161,162,163,164,165,166,167,172,174,175,191,197,209,210,214,220],[221,224,229,230,234,235,236,237,244,256,259,32,106,120,36,123],[37,133,168,41,42,198,199,43,206,208,45,232,246,247,248,249],[250,251,252,253,257,258,260,261,262,263,0,9,10,11,21,23],[26,28,29,34,35,44,46,48,264,265,266]]
def s26d3:=mD WD WP 20 41 [0xfd1a712cc41defd1a854f640b9f3d40b7fd1a9cc4]
def s26x3:=t16 s26d3
def s26d4:=mD WD WP 279 19 [0x12f4cd85401def4c712f4cfd2317b12f4cfd1aa701b7f23cc40b7f23fd1ab3401b7f23fd1ac4b41fd0fb35401b7fd1ad7fd1ae012cc4fd1401fd0fb354fd2320,0xb312fd233b0f0c0fd147b0b9f43f3db0b7f43f46b01b7b9f43cc4d92f3d57d9f0c2b0d91de354d9b7f46b0d91b7b9cc4fd1a712354f17d912cc412fd1a857d91,0xdeb0d9f541b00b7b9f3d7f6402f3d54f0c0de370b7fd1a9b0f0c0b7b9cc401b3fd1af02354f810b7f4670b7b9f46cc4fd1af0b7354c40b7f467f470b7b9cc4f6,0x401b934f4d1b7b9cc4f65b2f6401b7b94f6401b9cc401b7fd1b054f54f4d1b77f651b7de7f6401b00b9f463fad4f54f4d1b934f651b9de7f6ef4d2354f6ef4dd,0xeb0f6ef65b3fd2340b3]
def s26x4:=t16 s26d4
def s26d5_0:=mD WD WP 368 95 [0xfd146b112354c4f9a01234d2b123f3454fd23501238d201de7fd2360127d9b3f3e01b7b0a01fd1487d9a1b77a0b7f3d7f0ca0b77a01b75cc4c4a01b754a01fd1,0x4938a01de701b7fcf8b112f4c37012f4c5cc4d912f4c54b1b202f4cfd1aa7012f4c5fd1b1401b7f23354012f233cc402f23fd1ab3401b7f237012f233fd1ac4b,0x4123d854b4b11b738b401b75cc4012fd1ad354b401de7fd2370127f17fd1b201234d91faa235401faa25cc4c401faa25401fd238238fd1ae01b0f170123fd14a,0x4012fd14acc4fd23901235401b72d8801fd0fb23801fd0fb7f0bf2101270123fd1b38f970bf138fd23a01270bf1de70fd23b1270fd1b4b3f2d1b77fd14b01b77,0x1b7fd11e3701b7fd11e34fd23c12354012fab5cc4f0b0123fd1b54012fd11f3cc4fd14cd002354fd14db2012fd23d7]
def s26d5_1:=mD WD WP 362 91 [0xd001de354fd23e0127f141b7f437d9f141b77c4f1401b78d9123f34801fd148b938fd23f0127fd14c01b9234012fd149f34540123fd2408f170123fd1b64fd24,0x1012354fd242b20d31de7d91235f024fd1b701235401b7fd1b87fd14d01b728fd2430123801fd244b0fd24501b001b72fd1b9801fd14723801fd1477012fd246,0xb012f43f3d7b2f1a12f43b01b7b9b01b72f435cc4d902f3d354d9f0c027fd1bad91b77d912f3d7d9b3d9f0c2b0d91235f7c4d91b7b9354d91b725cc4d91fd247,0x2354f17d91b0d91235cc4d9127c4d9125402f3d35f7c4f1a02f3d3540b7b9b00b72f3d5cc4f0c0235f7c4f0cf1a02354f0c0b7b97f0c0b725cc4f0c0237f0bf0,0xc02354fd2481b001b7b93f7c401b7de35401b725cc4f1a01b7b93401f7d2354fd24901701b73fd1bb70b72f4638]
def s26d5_2:=mD WD WP 378 96 [0x1b72fd0fc5401b7b92cc4f3601b73540b7b9f4670b7b0f470b7b9b001b7b9fd0fc8f8101b7b9801b7b93cc401b7b95801b7b98c401b7b954f0b01b7b93401b7,0xb935401b72fd1bc8f1701b72cc401b7fd14e54f0001b75cc4f64012354f4d1b725cc4f65b2f6401b7254f640125cc401b7de7f5401b77f0501b928f17f050170,0x1b93fad4f0b012b0faeb3012f9b3cc401b93fd24a54f0a0b9f4638f0a0b0f0a01b93cc4f0bf0a01b934f0a01de354fd24bb92f467f810b30b92f463cc4c402f4,0x6354f47023fd0fc8f47f810238f470b923cc4f4702358c4f470235401b923cc401b9fd1bd354f4d1b923cc4f65b201b9de7f5401b97012fd1b0354012fd24c70,0x1fd14f25cc401fd24d2354f970125cc401dec9354fd1500127fd15001234fd15001254f4d1de237f4d1de7f54f4d12b0]
def s26d5_3:=mD WD WP 98 49 [0xf54f4d1354f651de2b0f651de7f6e0235cc4f5401de3540de2fd1be7f6e0de27f6e0de35cc4fd24e01de354fd140b20fd24fb30defd1be7f6e01deb0f6e0b001,0xf7d25cc4c401f7d2541f7d2fd25038fd1bf1f7d27fd1bf1b0]
def s26d5:=((s26d5_0++s26d5_1)++(s26d5_2++s26d5_3))
def s26x5:=t16 s26d5
def s26d6_0:=mD WD WP 348 7 [0xfd146012354f9ab2f15d2b3d2b1b3d2023f348d20235f024d201235cc4c4d2012354db01b77f17db017c4b2fd11db3fd1bab2f3eb2a0123f348a01235f024a01,0xb7354f17a017a01235cc4c4a0123540123fcf90127012f4c37012f4c8012f2337012f2334f15b412354b4b1b3b401b77f17b4017b401235cc4f15da12354fa90,0xb3fafb2fd1b2b2dab1b3f14da0b3da01235f024f17da012354da0125cc4c4da01254f1501faa238b2fd25101b00123fd14a8f1501b7238f17f15017f150125cc,0x4c4f15012354c4f150129f66012380123d88ba01238f14b1b2b10123f349b101b7239f05b1017f21b301235fd1c04f480123540bf12c970bf1235cc4c40bf123,89066418]
def s26d6_1:=mD WD WP 357 41 [0xf2d1235401b7d1b0fd14b0127fd14b0128012fd11e37012fd11e34f31012354f3101234012fab35401235fd1b54012fd11f354d0023f348d00235f024d001235,0xcc4f0bd0012354f1401b78f14012c97c4f14012801235fd1204f2e012354fb0b201b723f34801fd14823901b923f348f1701b0012c97c401270123fd1b69fd14,0xc01238f67b20d3235f0240d31235cc4c40d31235401b7235f02401b9b001fd1b82354012c935f024fd14d012354012fd2527f9c012c97f9cf0b0128fd253b30f,0xd254b30123fd1b98fd12101b7238f17fd121017c4b21b72f438d901b727d9017d91b7b0d91b001b72f3db00b3f0c0b727f0c0b0f0501b7b0f05012701fd151b0,0x1b7235f7c401b0f1a01b72354f1a01701b73f358]
def s26d6_2:=mD WD WP 382 53 [0x1b7b9235401b7b98f1701b727f0001b7801b7235cc401b728c401b7254f0b01b72380123fd1bb9fd25501238fd1a2b201b7b0fd25601b001235fd19640123fc,0xd54f05f0a0138f0501b927f17f05017f050125cc4c4f050125401235fad401238012f9b354012f9b34f0a01b9354f0a01235cc4f0bf0a012354f36b301b92f46,0x70b30b3f470b92b0f470b001b923fd0fc701b0f8101b9238f8101701b935c7401b9235cc401b9239c401b92354f0b01b9234f0b01235c74012fd1bd354fd2570,0x12701b9b00123fd1bc8012fd14938f17012c97f170123cc4f17f0b012354f17f0b012340123fd14e54012701fd14f23701fd14f28f0001235cc4fd1520123540,0x12c93fd2588f82012c939f970128c4012c98c401238f0b012c934]
def s26d6_3:=mD WD WP 159 99 [0xf0b012354012c935cc4012c939012c958f4d1237f65b201deb301de235401de35cc401de354f5401235cc4f54017f5401354c40123cc4f0b01258c401fd25923,0x54c40fd25a1701fd1977012c9701235cc4c4f0b012354c4f0b01234c4f0b01254fd25b01238f0b012fd25c7f0b01f7d28b2]
def s26d6:=((s26d6_0++s26d6_1)++(s26d6_2++s26d6_3))
def s26x6:=t16 s26d6
def s26d7:=mD WD WP 124 53 [0xd2012354dbb2ab2b4b2dab2f15b2b1b20bfb3012d17d00127f14b20c3b30123f3480d3123801235f024f9c012354fd121b201b7b00123f358f0501238f0ab201,0xb9b001235c74f17012354f00b2012c9701235cc4c4012354f0bb2]
def s26x7:=t16 s26d7
def s26d8:=mD WD WP 6 6 [74580]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26L:Lw true s26R s26T 9:=by
  have z:∀ s∈s26Z,SP true s26R s26T s:=zS 1 s26B s3B s3L (zS 0 s26B s7B s7L (zS 4 s26B s7B s7L (zS 5 s26B s2B s2L (zS 10 s26B s0B s0L (zS 17 s26B s0B s0L (zS 1 s26B s1B s1L (zS 4 s26B s4B s4L (zE 2 4 s26B s15B s15L (zE 0 4 s26B s23B s23L (zE 1 3 s26B s24B s24L (zS 9 s26B s0B s0L (zS 2 s26B s16B s16L (zE 1 4 s26B s25B s25L (zN))))))))))))))
  have tp:TP true s26R s26T s26t:=mTP2 z
  have c:=mDC2 s26B tp 49 524287 13 19 524288 (oL [0x200004000080001,0x40000800010000,0x8000100002000,281475513582592]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,127]) [4,8,64,128,2048,4096,8192,16384,32768,524288,2097152,8388608,134217728] [1,2,16,32,256,512,1024,65536,131072,262144,1048576,4194304,16777216,33554432,67108864,268435456,536870912,1073741824,2147483648] s26C1 s26K1
  have l3:=lSF2 s26d3 0 [] (dH s26P 1 3 [4031]) c (LN0 true s26T 2)
  have n3:4=s26d3.length:=by decide +kernel
  have l4:=lSF2 s26d4 4 s26x3 (dH s26P 32 60 [0xb6b60b671b7b4c5c5c0bb2bb2fc0bfbfc6c6fc1b6b6fc2b6b6bfbb3b63b6]) c l3 n3
  have n4:55=s26d4.length:=by decide +kernel
  have l5_0:=lSF2 s26d5_0 55 s26x4 (dH s26P 189 104 [0x25770e233727b7272271e171c54007bb107001100bf0e0c6871c6718007bb1351c710b4c7a10cf00f0360811b6b611f03618a1e0bc10b4bca1c5c15c7d077034,0x3d05003bb5a70e470d10c00350030d13303705017c134335f043d20131121e231361131e43631e021e03613113100110e0212143]) c l4 n4
  have l5_1:=lSF2 s26d5_1 55 s26x4 (dH s26P 147 87 [0x3074b88330300c80713e17013031313c913f26177ca11f261cad35c201c217e11b721b8171e1b8cb1b711b8cc1c310f05c3f062cbcc1f061f270d402c3110e2f,0x720d4f15d501001031ca33d6cb7d7d61c411f08c4cdccb7cd1fc3b7c4100b55c33c4307b51b570cf03f166]) c l4 n4
  have l5_2:=lSF2 s26d5_2 55 s26x4 (dH s26P 189 56 [0xb413133f09d8d3f0533b6b63f1763e3d93f0af0b3b5b5f09b4f0cb431c2f06dab6b6f0db4d6cdd8f0b88f28db11f18b5d9ab533b53b51d4c01e3b5f1820711,0xf0c07dadcf07f0dce2711d7f280dbf19f15ce3f19b51b5d5dc2b502112e052f0e61152e25202a162f0e63663e1b5a2f0c5a3430f09cfd86d9f0a00fc4f0b804f,0xa8b4b51b4daddf0dde2de1b51b5dd23f18002a1003f293f2a05dcdd]) c l4 n4
  have l5_3:=lSF2 s26d5_3 55 s26x4 (dH s26P 58 85 [0x3dc5dd347b4ce3de535353f0fce3de53533f294f0a835381143f2af0f83f103bb5af0a33f0a3e70e170e3]) c l4 n4
  have l5:=(LNa (LNa l5_0 l5_1) (LNa l5_2 l5_3))
  have n5:211=s26d5.length:=by decide +kernel
  have l6_0:=lSF2 s26d6_0 211 s26x5 (dH s26P 1162 2 [0x17710b071311221e10e05100101c541141e00e530022010603010e340060bb00b00e030e0b8020e0210e11330e3b10e02200c50e230e0830e0bf400331e14fc,0x564337337bf4e0550060e150530e3525b205030c600255c720f031020fc645bb0040131f261203460450205fc7504103400bc003b0004401010e830302020e22,0x10e0320e33900440203010e0220e0c1200340202602d0234020200211232e0372232c126272d17e0f04d2662255c8c92020020e05ca20e520e0550e120202c85,0xd3202105200c90201070713311331e0c21e371e020e031003100202010202010e12112133103801c21e020120031007101bc70712017cb2131b041411681e171,0xe10e05100cc10070707070720c370f050e02211216f0686106801e0701200f2710e7309404006800102200d4201020a003010e0f07100b40b4010b40e2b40121,0x1206f1586016810122a01d51e020d60100bc0e21010e04010e0100110e3a0e04020e0cbf050e42d70e0c42001231e2c21e2d4d5712177117c421e081151f0815,0x202001e00e6a20e35503cc5f07030cd002f085b51002010e0310010e077041310071e00150e021e0b210e03040101010e6304010f1600300120e2f090010e0b,0x10e0420020e230e4830030b2020b250205f09250e0b20e050e25205e0011020010e010e110e31007100b820710d8bc701017743432300127105502300f17d90e,0x303010f0b030e03b20030e0baba00ba0e43403001f0c00da020210030f0d0e12317201340f2850205da050e0f170e1f0d0e0320350e13053303ba0350e030e1,0xd90e0510027750a53340013310120820202c0c000335d7030303b17073e2db3f183dc131320e2310077013141e10e0310e0110e0530200305bf02050501c11db,0x120c42fa04013020312077013121e305101413141e0ce070764452310a5a1301313550e2302010603010e04060f1940f6312f0efc82433ddde21f29140f2a043,206]) c l5 n5
  have l6_1:=lSF2 s26d6_1 211 s26x5 (dH s26P 1263 74 [0x202010202010e121121393610394601f0f1e02012003101121f0f1121e031431e031361e5f101f2bf2c113107703131e121e2013012211331e0f101e2313212,0x13131e0211f1031312e2112e3112838321210e630950e03080600120f2b2012003010e0310020201020e22012112039860133101201f2c1e0203010770533021,0x101331e02e18353212113132e15338211213312e2112122121121331e2071201fa1721131314141e041e60510f6412205b1707224543501101215f651313110e,0x4304040e040012010030100f2d0141e291e049f2e0033004994669f2f443f645f2d131f66fc9294f6710f680194f65036113643e46f69f6a223e0633223f3008,0x301813f3003b1707323e206365a131e1310110e2303010603010e0306010e0307010b203070e1300430e04f6b34181380707d06239b01e031138833133105503,0x3f6c634030fa2f6c20f6d4fa3343f6e533fa4f315fa5f630e43503001f6f00f31031030e17705310511a1330335e19f2e33f6d533077013141e10e0310e01411,0xe2560e15f700504f32f338305f34f352343131f71f3611f72023488070723991603663883313310550f366550baf7307703301311fa6330530b233f2f33f723,0x350707510341141e50510513f7350e0307010f7403010e1300430e370700233100133101203388330e27073313e0f753f763f77131320e23100f780131f75140,0x348408f321f371f7941411f691f261e02bc1e051f7a21e2f7b177f38173171021d1121f39f3a0e0304070200700120e2202010200220010e3212f7c1211f3b1f,0x7db81f3c11f6a1b81e10f7e101e1f7f1f3d10f800b8010d802201c30e1b811b81f6bb810f34b801e101f8100f82f831f3e0f37f3b161131641318171f79f391f,0x7d7f041771e0641e0f3f1f40131e1f84116f85161b016181b714f3a1f3c1d21b71e3f861f871e1f881f8914b7b7441414414414e211b71b7414b74b71e161611,0xf8a1f8b31131121131e021e13113107703131e2013021131e1310e0200fa70030b0404001010010e05f7ef3ff86110f11df11b915507074353a5e0a5a13051e0,0x31011531b91f7a0f40f8701f8c10e2304010f0000300120e0bd00101121e131e1f8d11f8e1]) c l5 n5
  have l6_2:=lSF2 s26d6_2 211 s26x5 (dH s26P 1322 104 [0x20fa86f4160a10a0f42121f1af7bf7fc1f43b4e1f84f883f44f45f4636e1dfaa5322f1155f8cf4733f4811f49f4af4bf1bf122f351f0030f01f8f12f81fa965b,0xdf1c1231e2f1d1e0f011121e181151f1e15f82f3523f8a11f4c3f49df1e00f380f3df83c8f08f4d77f902f85f893388331010faafabf1af4af4bf1cf1ef4e11f,0x1f2117718112101e2b90101f3ec91e1f30110110f1b1a31b9b203f8b01f120e434008f8e2012010031030e17705334211013301122852211330e030407010012,0x70e21010e1110e071201bc72177131b0414113181e105101e1f011b910e33900340f000300330e070741131e201101e0310e234011011001010210010e211f,0x8d21131131e20130f01103631f2031102fac31e0f21003b90110011323223233f20f2131131e121181e030011002e305b170722855643532e05f4f1212051212,0x2151f501310112e3112212212fad2e2112168185561211212f4f1212151f500e634006800120012003010e0f5110020201020e220121120680168101201e10f5,0x1012fae2f0125f4f2e33f91f9263883311f52f53b95f51afca2f52f541f4c31f500f530e0304070203010e320220e2f4320e02060064080e2f930e0faf064030,0xf5500f44f9160e16f5600cf0cf0930cf9030cf0e19336f41f45336f9206faf03e109366003f570609080e460f580f5900f46680e0f94004404e5044004040404,0xe1686808600f95f5a03f58001f47a20be0e17073e1f423e0a3a13130e2310352be0f55f5900f480077013141e10e013110200110110e52af96202023f95001f,0x4a5a20e1f5bb4b4f5c2f56f9488550101e0f1af49f4bf20f52f2211f23200f9752bef57f5a00f1b0e080020e010e0be0e0bd0e01f12f53f98bd2107072113411,0x81e0011f961e005105107703131e001e0013021131e1310e430940400802030100f01210e0be007073e3f8f3f001013e050120ca107071341f6e101e2a1e0012,0x21101511ba0f98bd5e1be1551e02525e2c0c05285f1cf215115bd51b200511bdbd0011c0c08811550e0201070713311331e0f1d1e72110e03100310020201020,0x2010e12112133103801f1d1e0202122003100707020113411681e20e03101e10f5d100202020101020e11681211206801e10f5d1001203f5dbef9702f1ea10e0,0x304010fb007010e2ba10010e3430e07704131001e10120e0f0e1e0001f5e1e00210e110e077013141e1001300110110e02010101]) c l5 n5
  have l6_3:=lSF2 s26d6_3 211 s26x5 (dH s26P 482 22 [0xe2303010f00030e0bd00100baf991f9a1031331e131e13f9b0e450f5e05e00e05f9c01005323e1f4d3f5b5f133f5f33f143f603030e053353553b13e1f903f5,0xc5f613f6223232353e153f13f613f9db90be11f4e3f22533f240707d35b5543fb194fb243de3f673e013010510df33f54a55a5353f5f3353f623fb33e1f4e3f2,0x25f2432353e153c7335fb45fb55b2335e2fb63fb7fb8f253e2f33353df33f54a55af993533b95beaf142f1f3f235f24133f1f5f23f243a5353f60232323e1151,0x3e01e0212121211211212212e312212e11331835313131e23213e01131130e0f020e03203053303114311070741131101e001301e05110e23400110010010e33,0xb1707323e1b93be5a3a131321010e011f9a0313f9b1100311350f9c30e1f9e0e050e0304010b203070e130e4f0000bd100f02b200bd007fb920fbaf9f7004343,0xe000133101203300f02f9e]) c l5 n5
  have l6:=(LNa (LNa l6_0 l6_1) (LNa l6_2 l6_3))
  have n6:219=s26d6.length:=by decide +kernel
  have l7:=lSF2 s26d7 219 s26x6 (dH s26P 2108 126 [0x442e004220246044b0044c5040b1040bb22404220620240240bf20c60e044224e0c74e004f03440626202600bcc100442e0092202440b034093409040b10404,0x2e14020202020e14223e09343039440d023202d1003f0400220422092e20d2220c8220c9020a0206202e202e002020e12e14ca4fcb0d3402c22e102e0cb00ccc,0x30022022602241220212f05f060212f27d40202b1b10202f07f1502020212e10220d510d60e022112164106401d71e020122c400f08100cdb304b2b00b0440d2,0x12021b51220f160b10b10f0902020102e0b30cd120d80e0b3411f171b2410d9401e101f0b00b2f0c1da00cdb3043909340c82202f0df282e00db0b10b10f180b,0xf202b302b30d520cd2e1b30e14223e20340dc23202ce003f19f0edd00b1b1045909540c922025de0f165f290db5f2a0220c6202b302b30d620d8202b302b10b1,0x2422f0f4f104fa00550f2b2f2c202500550442244224242e242424242e14464e0b04e0fa14e0f644e0f65242e04e762626262f2df2ef2ff662e2112e1f67121,0x2e1b312212e24212e1621393614394631221f681e02212112b0b01212f69f6a12e0f30f6b12e0f6cfa212131312e012e24122121b0121f6d122f6e122fa42e21,0x1212212e31224214f3144144f6f4e01e121211f321f33392e1862e04e03b036393639863a864232e2f17232f0f2fcc2442e0423e143436f3423266262f713f36,0x3143234124334411413314e13441412121614b0143f72143f73411334b034144343161161616113134c73394ca464b2334b2fa6323942f104fa344394f31334b,0x343b03b0b04343f743369f75323962f766f776344f783f3739f79399f7a39040204020404040404040e14e004420246044b0044f7b0494e7f38440468680686,0x600f39f3a04f033395d3565d9335e3b19b1323b1529b34394f6f3e244f385439399f7c336f3b5569f7d323a62f3c3533b0393b03f7e54454525254e154425246,0x544b0544f7f54944544545454545e24464e654e0f706868665568f3d55f800902020f813990962029f820b03f83093b00440304040403040e14343e2043944f7,0xf3e33606f3f003f40062d021d222f84b3f85f86f87f88122c211d72122dc12f2b2f35214f89b0f8ab064f8bfa71b061f6816f3416f746616f7c6f3e1f11df12,0x21b9f8cf001af8df8e12f411f1112f42f1a1f431f441f45f461f47f482e21121221221212e5112133124121226838312f41121212e01211df213132f49122f4a,0x123c812e01f4b341939141f11f1b1223f121f013a1f8f62322112122312f2c2fac2611316336163631f111212f1cf1d1f1e113f4c1f4d312e012e01226122412,0x212f1b12e0f90faa12e0fabf4e2e3112212212e21212616818686121212f1c2f1f12121f201f2102020c9020f4f020202020200200204f509fadf5164faef910,0x962266f766fa806f3b660ae00b9f92f520f12f53f54022f42f1a2f1d2f1f22f93aa020f55f56f570f582e3112212212e31212e111216818556241212261e122f,0x932212122151f591f9412121f952a25a2a2b3225ab1b154a95aa4aaf5a5aabe5aaf962e062d122cb22c42f0b2ce252252262266f776fa966556f3ff432f1e2aa,0x2e1af5b5f5c5f22f2302020202022602241220212f97f980212f5dfb002f5a0202010202010e12112168106801f441e020212e0a0f5e100ba0ba010ba0f16020,0xf99020ba010e1f2d11f7104f9ab0f9b40b01f78f6310f3cf3d00b9121f9c021e101f5b01f13f5f0f14f60f61f62f9d1f130f14bc335cc5f085b2f0c33f195e3b,0x1f24b1323b152fb1b3f2e3f323e2f3935334393439f45f4633f4cf20f55f5655f5cf5efb2fb3fb4fb5323afb62fb7fb8f61f62f9d5f253f023f60f025f5ff251,0xb152125b114f9eb01b0fb941a12121fba1f13f9f5f25fbbc15f045c31151da5f0edd15e1f2f11f361f37fa51f3a55f401f4711f4d1f571511f135f25fbcfbdfb,0xe0db02020fcd043909340f12fce202fcffd10b3f02fbb0f14f9f030b20b20b2030b20e1f663f333e203f800f4833f210f58f59f22f2300f143f02fbcfbdfbe]) c l6 n6
  have n7:29=s26d7.length:=by decide +kernel
  have l8:=lSF2 s26d8 29 s26x7 (dH s26P 40 87 [0xc5b3bbb3bfb3c6b3c7b3f03b3bcb3b1b1c1d0d1f04d2c8b0b0c9cad3c2cbccc3f05f06f27d4f07f15d5d6d7]) c l7 n7
  exact lSr2 s26B l8

def s27T:=0xe8e8e8e8e8e8e8e8
def s27R:=[0,1,2]
def s27E:=[(0,2,3),(1,1,3),(2,1,5)]
theorem s27B:bOK s27T s27R s27E=true:=by decide +kernel
def s27Z:List SD:=[]
def s27C:List (Nat×List (Nat×Nat×Nat)):=[]
def s27t:Tb:=(s27C.map (mC true s27Z),[],[[]],[3,5,6,7],[0,1,2,4])
def s27C1:=t16 s27t.cuts
def s27K1:=t16 (s27t.kws.map mK)
def s27P:List (List Nat):=[]
def s27d3:=mD WD WP 4 4 [292]
set_option maxHeartbeats 0 in
theorem s27L:Lw true s27R s27T 4:=by
  have z:∀ s∈s27Z,SP true s27R s27T s:=zN
  have tp:TP true s27R s27T s27t:=mTP2 z
  have c:=mDC2 s27B tp 0 15 4 4 16 4369 65535 [8,32,64,128] [1,2,4,16] s27C1 s27K1
  have l3:=lSF2 s27d3 0 [] (dH s27P 0 0 []) c (LN0 true s27T 2)
  exact lSr2 s27B l3

def s28T:=0xe8a8e8a8e8a8e8a8
def s28R:=[0,1,2,3]
def s28E:=[(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
theorem s28B:bOK s28T s28R s28E=true:=by decide +kernel
def s28Z:=[(65280,4,[0,1,2],false)]
def s28C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s28t:Tb:=(s28C.map (mC true s28Z),[],[[]],[3,5,7,11,13,14,15],[0,1,2,4,6,8,9,10,12])
def s28C1:=t16 s28t.cuts
def s28K1:=t16 (s28t.kws.map mK)
def s28P:=[[0]]
def s28d4:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s28L:Lw true s28R s28T 5:=by
  have z:∀ s∈s28Z,SP true s28R s28T s:=zS 8 s28B s27B s27L (zN)
  have tp:TP true s28R s28T s28t:=mTP2 z
  have c:=mDC2 s28B tp 1 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) [8,32,128,2048,8192,16384,32768] [1,2,4,16,64,256,512,1024,4096] s28C1 s28K1
  have l4:=lSF2 s28d4 0 [] (dH s28P 2 3 [227]) c (LN0 true s28T 3)
  exact lSr2 s28B l4

def s29T:=0xeac8eaf0eac8eaf0
def s29R:=[0,1,2,3,4]
def s29E:=[(0,8,9),(1,12,14),(2,0,4),(3,1,9),(4,3,19)]
theorem s29B:bOK s29T s29R s29E=true:=by decide +kernel
def s29Z:=[(11141290,3,[1,2,4],false),(4294901760,4,[0,1,2,3],false),(808464432,3,[4,3,0],true),(13107,3,[0,2,3],false),(4027576335,5,[2,0,1,4],false)]
def s29C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s29t:Tb:=(s29C.map (mC true s29Z),[],[[]],[4,5,6,7,9,11,13,14,15,19,22,23,25,27,29,30,31],[0,1,2,3,8,10,12,16,17,18,20,21,24,26,28])
def s29C1:=t16 s29t.cuts
def s29K1:=t16 (s29t.kws.map mK)
def s29P:=[[0,1,2,5,3,6,7,4,8,9]]
def s29d3:=mD WD WP 5 8 [4211158212]
def s29x3:=t16 s29d3
def s29d4:=mD WD WP 12 17 [0xfb012354012f34cc4]
def s29x4:=t16 s29d4
def s29d5:=mD WD WP 27 34 [0xdb012354ab20123f3480123cc4f0b01234]
def s29x5:=t16 s29d5
def s29d6:=mD WD WP 6 6 [74580]
set_option maxHeartbeats 0 in
theorem s29L:Lw true s29R s29T 7:=by
  have z:∀ s∈s29Z,SP true s29R s29T s:=zS 1 s29B s7B s7L (zS 16 s29B s22B s22L (zS 4 s29B s0B s0L (zS 0 s29B s7B s7L (zE 2 3 s29B s28B s28L (zN)))))
  have tp:TP true s29R s29T s29t:=mTP2 z
  have c:=mDC2 s29B tp 5 32767 17 15 32768 (oL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) [16,32,64,128,512,2048,8192,16384,32768,524288,4194304,8388608,33554432,134217728,536870912,1073741824,2147483648] [1,2,4,8,256,1024,4096,65536,131072,262144,1048576,2097152,16777216,67108864,268435456] s29C1 s29K1
  have l3:=lSF2 s29d3 0 [] (dH s29P 0 0 []) c (LN0 true s29T 2)
  have n3:1=s29d3.length:=by decide +kernel
  have l4:=lSF2 s29d4 1 s29x3 (dH s29P 2 2 [51]) c l3 n3
  have n4:2=s29d4.length:=by decide +kernel
  have l5:=lSF2 s29d5 2 s29x4 (dH s29P 15 15 [0x305001050110110]) c l4 n4
  have n5:5=s29d5.length:=by decide +kernel
  have l6:=lSF2 s29d6 5 s29x5 (dH s29P 37 39 [0x20305020e240102e10620211402704112018049]) c l5 n5
  exact lSr2 s29B l6

def s30T:=0x2cee2cee2cee2cee
def s30R:=[0,1,2,3]
def s30E:=[(0,0,1),(1,0,2),(2,9,13),(3,1,9)]
theorem s30B:bOK s30T s30R s30E=true:=by decide +kernel
def s30Z:=[(43690,4,[3,1,2],true),(65280,4,[0,1,2],false),(61680,3,[0,1,3],false)]
def s30C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(2,0,1)]),(2,[]),(1,[])]
def s30t:Tb:=(s30C.map (mC true s30Z),[],[[]],[1,2,3,5,6,7,10,11,13],[0,4,8,9,12,14,15])
def s30C1:=t16 s30t.cuts
def s30K1:=t16 (s30t.kws.map mK)
def s30P:=[[0,1,3,2,4,5,6]]
def s30d3:=mD WD WP 10 16 [0xf04123401fd1a624]
def s30x3:=t16 s30d3
def s30d4:=mD WD WP 11 17 [0xdb12340bfb2f140b3]
def s30x4:=t16 s30d4
def s30d5:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s30L:Lw true s30R s30T 6:=by
  have z:∀ s∈s30Z,SP true s30R s30T s:=zS 1 s30B s19B s19L (zS 8 s30B s4B s4L (zS 4 s30B s0B s0L (zN)))
  have tp:TP true s30R s30T s30t:=mTP2 z
  have c:=mDC2 s30B tp 4 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) [2,4,8,32,64,128,1024,2048,8192] [1,16,256,512,4096,16384,32768] s30C1 s30K1
  have l3:=lSF2 s30d3 0 [] (dH s30P 0 0 []) c (LN0 true s30T 2)
  have n3:2=s30d3.length:=by decide +kernel
  have l4:=lSF2 s30d4 2 s30x3 (dH s30P 8 8 [1115157]) c l3 n3
  have n4:3=s30d4.length:=by decide +kernel
  have l5:=lSF2 s30d5 3 s30x4 (dH s30P 18 21 [0xe140e653362112e01132]) c l4 n4
  exact lSr2 s30B l5

def s31T:=0xeaeceaeceaeceaec
def s31R:=[0,1,2,3]
def s31E:=[(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s31B:bOK s31T s31R s31E=true:=by decide +kernel
def s31Z:=[(3855,3,[0,1,3],false)]
def s31C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s31t:Tb:=(s31C.map (mC true s31Z),[],[[]],[2,3,5,6,7,9,11,13,14,15],[0,1,4,8,10,12])
def s31C1:=t16 s31t.cuts
def s31K1:=t16 (s31t.kws.map mK)
def s31P:=[[0]]
def s31d4:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s31L:Lw true s31R s31T 5:=by
  have z:∀ s∈s31Z,SP true s31R s31T s:=zS 0 s31B s7B s7L (zN)
  have tp:TP true s31R s31T s31t:=mTP2 z
  have c:=mDC2 s31B tp 1 63 10 6 64 0x41041041041041 0xfffffffffffffff [4,8,32,64,128,512,2048,8192,16384,32768] [1,2,16,256,1024,4096] s31C1 s31K1
  have l4:=lSF2 s31d4 0 [] (dH s31P 2 2 [0]) c (LN0 true s31T 3)
  exact lSr2 s31B l4

def s32T:=0x6868686868686868
def s32R:=[0,1,2]
def s32E:=[(0,2,3),(1,1,3),(2,1,5)]
theorem s32B:bOK s32T s32R s32E=true:=by decide +kernel
def s32Z:List SD:=[]
def s32C:List (Nat×List (Nat×Nat×Nat)):=[]
def s32t:Tb:=(s32C.map (mC true s32Z),[],[[]],[3,5,6],[0,1,2,4,7])
def s32C1:=t16 s32t.cuts
def s32K1:=t16 (s32t.kws.map mK)
def s32P:=[[0,1,2,3,6,4,5,7,8,9,10,11]]
def s32d1:=mD WD WP 9 21 [0xd2fd13e4afd1534f2dbf4]
def s32x1:=t16 s32d1
def s32d2:=mD WD WP 33 62 [0xd2f192401fd13e4fb1014a1f3c40fd15324fd1540b30bfd14f2d124fd155b2]
def s32x2:=t16 s32d2
def s32d3:=mD WD WP 44 66 [0xd2012401f19b0db01b0dcb2ab2012f3c4b40124f2ab20bfb3012d14d00124f14b2]
def s32x3:=t16 s32d3
def s32d4:=mD WD WP 4 4 [292]
set_option maxHeartbeats 0 in
theorem s32L:Lw true s32R s32T 5:=by
  have z:∀ s∈s32Z,SP true s32R s32T s:=zN
  have tp:TP true s32R s32T s32t:=mTP2 z
  have c:=mDC2 s32B tp 0 31 3 5 32 1057 32767 [8,32,64] [1,2,4,16,128] s32C1 s32K1
  have l1:=lSF2 s32d1 0 [] (dH s32P 0 0 []) c (LN0 true s32T 0)
  have n1:3=s32d1.length:=by decide +kernel
  have l2:=lSF2 s32d2 3 s32x1 (dH s32P 6 6 [4386]) c l1 n1
  have n2:9=s32d2.length:=by decide +kernel
  have l3:=lSF2 s32d3 9 s32x2 (dH s32P 12 12 [78170703748]) c l2 n2
  have n3:12=s32d3.length:=by decide +kernel
  have l4:=lSF2 s32d4 12 s32x3 (dH s32P 12 13 [20020528192176]) c l3 n3
  exact lSr2 s32B l4

def s33T:=0x6ae86ae86ae86ae8
def s33R:=[0,1,2,3]
def s33E:=[(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s33B:bOK s33T s33R s33E=true:=by decide +kernel
def s33Z:=[(43690,5,[1,2,3],false),(61680,4,[0,1,3],false),(52428,4,[0,2,3],false),(255,4,[0,1,2],false),(52275,5,[0,1,2],false),(61455,5,[0,1,2],false)]
def s33C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,0,1)]),(1,[]),(2,[]),(3,[]),(4,[]),(4,[(0,1,2)]),(5,[(0,1,2)]),(0,[]),(5,[])]
def s33t:Tb:=(s33C.map (mC true s33Z),[],[[]],[3,5,6,7,9,11,13,14],[0,1,2,4,8,10,12,15])
def s33C1:=t16 s33t.cuts
def s33K1:=t16 (s33t.kws.map mK)
def s33P:=[[0,1,2,3,7,4,5,6,9,8]]
def s33d5:=mD WD WP 6 7 [12522036]
def s33x5:=t16 s33d5
def s33d6:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s33L:Lw true s33R s33T 7:=by
  have z:∀ s∈s33Z,SP true s33R s33T s:=zS 1 s33B s11B s11L (zS 4 s33B s12B s12L (zS 2 s33B s12B s12L (zS 0 s33B s27B s27L (zE 1 3 s33B s32B s32L (zE 2 3 s33B s32B s32L (zN))))))
  have tp:TP true s33R s33T s33t:=mTP2 z
  have c:=mDC2 s33B tp 9 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [8,32,64,128,512,2048,8192,16384] [1,2,4,16,256,1024,4096,32768] s33C1 s33K1
  have l5:=lSF2 s33d5 0 [] (dH s33P 17 19 [0xe7112135531e122617]) c (LN0 true s33T 4)
  have n5:1=s33d5.length:=by decide +kernel
  have l6:=lSF2 s33d6 1 s33x5 (dH s33P 26 26 [0x40204010340440811232523191]) c l5 n5
  exact lSr2 s33B l6

def s34T:=0x6eea6eea6eea6eea
def s34R:=[0,1,2,3]
def s34E:=[(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
theorem s34B:bOK s34T s34R s34E=true:=by decide +kernel
def s34Z:=[(61680,4,[0,1,3],false),(42405,4,[0,1,3],false),(52428,5,[0,2,3],false),(65280,4,[0,1,2],false),(43605,4,[0,1,2],false)]
def s34C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(2,0,2),(3,3,1)]),(0,[(0,0,2)]),(1,[]),(2,[(3,0,1),(3,3,2)]),(3,[]),(2,[(3,0,2),(3,3,1)]),(0,[(2,0,2)]),(2,[(0,0,1)]),(0,[]),(3,[(0,0,2)]),(2,[(3,0,1)]),(2,[(0,0,2)]),(4,[]),(2,[(3,0,2)]),(2,[(0,1,2)]),(2,[])]
def s34t:Tb:=(s34C.map (mC true s34Z),[],[[]],[1,3,5,6,7,9,10,11,13,14],[0,2,4,8,12,15])
def s34C1:=t16 s34t.cuts
def s34K1:=t16 (s34t.kws.map mK)
def s34P:=[[4,1,2,3,7,8,15,12,16,11,5,10,13,14,20,17],[18,19,24,0,6,9,21,22,23,25,26]]
def s34d3:=mD WD WP 5 9 [4247114292]
def s34x3:=t16 s34d3
def s34d4:=mD WD WP 50 82 [0xfd11d01234f80b20fd1c1b30fd1c1124f2a01b734fa90127f83b2f83017f3701b724012f4334d90127]
def s34x4:=t16 s34d4
def s34d5:=mD WD WP 16 26 [0xa01234f2ab2dab2f37b201b7b0]
def s34x5:=t16 s34d5
def s34d6:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s34L:Lw true s34R s34T 7:=by
  have z:∀ s∈s34Z,SP true s34R s34T s:=zS 4 s34B s12B s12L (zE 0 2 s34B s5B s5L (zS 2 s34B s11B s11L (zS 8 s34B s12B s12L (zE 0 3 s34B s5B s5L (zN)))))
  have tp:TP true s34R s34T s34t:=mTP2 z
  have c:=mDC2 s34B tp 16 63 10 6 64 0x41041041041041 0xfffffffffffffff [2,8,32,64,128,512,1024,2048,8192,16384] [1,4,16,256,4096,32768] s34C1 s34K1
  have l3:=lSF2 s34d3 0 [] (dH s34P 1 2 [184]) c (LN0 true s34T 2)
  have n3:1=s34d3.length:=by decide +kernel
  have l4:=lSF2 s34d4 1 s34x3 (dH s34P 17 20 [0x123e01001ae1113801b9]) c l3 n3
  have n4:11=s34d4.length:=by decide +kernel
  have l5:=lSF2 s34d5 11 s34x4 (dH s34P 111 14 [0x11433422800b451124e15ba11232b024220022b5b62121b05b0b0b35009339811bb70e179e001100733b1271517bcbd7070e0b1e00b708bebf25b30b7b23b23b,0x25b20e01e00e01]) c l4 n4
  have n5:5=s34d5.length:=by decide +kernel
  have l6:=lSF2 s34d6 5 s34x5 (dH s34P 28 32 [0x6446855b4b500b6664564660064b3005]) c l5 n5
  exact lSr2 s34B l6

def s35T:=0x6aec6aec6aec6aec
def s35R:=[0,1,2,3]
def s35E:=[(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s35B:bOK s35T s35R s35E=true:=by decide +kernel
def s35Z:=[(61680,4,[0,1,3],false),(52428,4,[3,0,2],true),(43690,5,[1,2,3],false),(3855,3,[0,1,3],false),(65280,4,[0,1,2],false)]
def s35C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(1,[(0,2,0)]),(2,[(0,0,1)]),(3,[]),(4,[]),(4,[(0,1,2)]),(2,[(0,0,2)]),(0,[(0,1,2)]),(2,[(0,1,2)]),(2,[])]
def s35t:Tb:=(s35C.map (mC true s35Z),[],[[]],[2,3,5,6,7,9,11,13,14],[0,1,4,8,10,12,15])
def s35C1:=t16 s35t.cuts
def s35K1:=t16 (s35t.kws.map mK)
def s35P:=[[0,1,3,4,5,7,10,2,11,12,6,8,9,13]]
def s35d4:=mD WD WP 8 13 [0xf2101234f0cb2]
def s35x4:=t16 s35d4
def s35d5:=mD WD WP 13 18 [0xbf12340c3b301b7b0]
def s35x5:=t16 s35d5
def s35d6:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s35L:Lw true s35R s35T 7:=by
  have z:∀ s∈s35Z,SP true s35R s35T s:=zS 4 s35B s12B s12L (zS 2 s35B s19B s19L (zS 1 s35B s11B s11L (zS 0 s35B s7B s7L (zS 8 s35B s5B s5L (zN)))))
  have tp:TP true s35R s35T s35t:=mTP2 z
  have c:=mDC2 s35B tp 11 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) [4,8,32,64,128,512,2048,8192,16384] [1,2,16,256,1024,4096,32768] s35C1 s35K1
  have l4:=lSF2 s35d4 0 [] (dH s35P 3 3 [23]) c (LN0 true s35T 3)
  have n4:2=s35d4.length:=by decide +kernel
  have l5:=lSF2 s35d5 2 s35x4 (dH s35P 52 59 [0x2e20e01034380e011a035252544130031e1414b032b123031910730e230]) c l4 n4
  have n5:3=s35d5.length:=by decide +kernel
  have l6:=lSF2 s35d6 3 s35x5 (dH s35P 24 25 [0x61126002624280019141b2040]) c l5 n5
  exact lSr2 s35B l6

def s36T:=0x2ceceeea2ceceeea
def s36R:=[0,1,2,3,4]
def s36E:=[(0,0,1),(1,4,6),(2,2,6),(3,2,10),(4,1,17)]
theorem s36B:bOK s36T s36R s36E=true:=by decide +kernel
def s36Z:=[(983055,3,[1,0,4],false),(1145324612,5,[2,3,4],false),(2852170240,4,[4,1,2],true),(4278255360,6,[0,1,2,4],false),(2863267840,4,[1,2,3],false),(4027576335,7,[0,1,2,4],false),(4042264335,6,[0,1,2,3],false),(4026593280,3,[0,1,4],false),(16711935,5,[1,0,2,4],false),(2863289685,7,[1,0,2,3],false),(4042260480,3,[0,1,3],false),(4278190080,4,[0,1,2],false),(2779096485,7,[0,1,3,4],false),(2857740885,7,[1,0,2,4],false),(4278190335,7,[0,1,2,3],false)]
def s36C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(3,1,0),(3,3,2)]),(1,[(3,0,2)]),(2,[]),(3,[(3,1,2),(3,4,3)]),(4,[]),(1,[(3,1,0)]),(1,[(3,1,2)]),(4,[(0,0,2)]),(1,[(3,1,0),(1,3,2)]),(1,[(3,0,2),(1,3,1)]),(3,[(0,1,2)]),(1,[(1,0,2)]),(1,[(3,0,2),(2,1,3)]),(2,[(3,2,0)]),(3,[(3,2,3)]),(4,[(2,0,2),(3,3,1)]),(1,[(0,0,2)]),(5,[(0,1,3),(1,0,4)]),(6,[(3,1,2)]),(1,[(3,2,0),(3,3,1)]),(3,[(0,1,3),(3,2,3)]),(3,[(2,1,2),(3,4,3)]),(4,[(2,0,2)]),(6,[(2,1,3)]),(6,[(0,1,3)]),(7,[]),(5,[]),(1,[]),(8,[]),(9,[(0,0,2)]),(6,[(0,1,2)]),(1,[(3,2,0)]),(10,[]),(2,[(0,2,0)]),(11,[]),(3,[(3,1,2)]),(1,[(1,1,0)]),(1,[(1,1,2)]),(9,[(0,0,3)]),(5,[(0,1,3)]),(1,[(0,2,1)]),(1,[(3,2,1)]),(1,[(0,0,1)]),(12,[]),(6,[]),(13,[]),(3,[]),(9,[]),(14,[]),(14,[(3,2,3)])]
def s36t:Tb:=(s36C.map (mC true s36Z),[],[[]],[1,3,5,6,7,9,10,11,13,14,15,18,19,21,22,23,26,27,29],[0,2,4,8,12,16,17,20,24,25,28,30,31])
def s36C1:=t16 s36t.cuts
def s36K1:=t16 (s36t.kws.map mK)
def s36P:=[[0,2,5,3,1,28,26,29,8,17,35,12,15,33,19,27],[7,47,45,53,23,31,32,51,10,14,6,24,52,54,60,11],[13,25,55,58,59,62,56,57,61,63,64,41,43,65,68,78],[79,86,89,21,22,34,69,73,74,75,76,77,80,81,82,83],[84,85,40,88,90,91,92,93,44,48,4,16,66,67,38,70],[71,72,87,94,46,96,100,103,49,105,9,18,20,30,36,37],[39,42,95,97,98,99,101,102,104,50]]
def s36d3:=mD WD WP 14 33 [0x1f2ffd1c224fd25e1f2fb0f221fd1c354]
def s36x3:=t16 s36d3
def s36d4:=mD WD WP 61 124 [0x1f2ffd1c42341f2ff7f2541f2ff7f24fd1c5f221f7f54f00b21f6ff7f27c31fd1c3b001f2f2fd1204c31f2ffd1c42401f2ff6f71f6ffd1c22541fb2f9db0]
def s36x4:=t16 s36d4
def s36d5:=mD WD WP 226 27 [0xf481f992354f00bf1f997f48012fd25f8f480fd12212801f2f23801f2f234f00f220135401f6f27f221f7f28f2eb2fd1c5c3b2f00b2f2e012f848f000c3170c3,0x12fd26040c31f2f2540c31f2f24f220125fd1204f00f220c3154fd2610c31280c312fd2628fd1c60c31280c3fd1c770fd2631b00c31f6fb00b3fd1c801b0f851,0xf9d2371f9d2f9e7fd1231f9d27f70b2f86b2f67b2f00d31f9d2340f851f9e3540f49d3270d31fb228f00f700d3134f1a0d3128012fd2643540fd1c91270fd265,0xfd1ca1280fd124f49b0fd1250b3]
def s36x5:=t16 s36d5
def s36d6:=mD WD WP 289 72 [0xfb3012354bf1f99b0d00bfb00f851b00bf1235fd1c04f480bf12354f480b00bf1b970bf1235c74f000bf12354f000bf18012fd11f7d001b97d0f00017d0012c9,0x7f220128f2eb2f000c3b3c31f7f290c312f847f220c31280c3125fd1204f2e0c312540c31b970c3125c74f170c31254f00b2f0601b97f06f00017d31f9d2380f,0x85d31b00d312f9e80b3fd1230d3127f70b2f700b00f86d3b3f670b30d31b770d31b970d3123c74f000d312354f000d31234012fd26635401fd26727f9cf00012,0x34f0c012354f1ab2f47b201b923c740fd1c7123540fd1cab301b9b00f491b0f00012c934]
def s36x6:=t16 s36d6
def s36d7:=mD WD WP 73 101 [0x12f3c35401235f2b40bf12354d00b30c3b30c3128f060b30d31237f9c0b301b7b001b9b001235c74f17012354f00b2012c97]
def s36x7:=t16 s36d7
def s36d8:=mD WD WP 6 6 [74580]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36L:Lw true s36R s36T 9:=by
  have z:∀ s∈s36Z,SP true s36R s36T s:=zS 0 s36B s7B s7L (zS 2 s36B s11B s11L (zS 9 s36B s19B s19L (zS 8 s36B s30B s30L (zS 17 s36B s12B s12L (zE 2 3 s36B s23B s23L (zE 2 4 s36B s3B s3L (zS 12 s36B s0B s0L (zS 0 s36B s31B s31L (zE 0 4 s36B s33B s33L (zS 20 s36B s0B s0L (zS 24 s36B s4B s4L (zE 0 2 s36B s34B s34L (zE 0 3 s36B s35B s35L (zE 3 4 s36B s23B s23L (zN)))))))))))))))
  have tp:TP true s36R s36T s36t:=mTP2 z
  have c:=mDC2 s36B tp 51 8191 19 13 8192 (oL [4504149450301441,0x200100080040020,563018681287680,0x40020010008004]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,127]) [2,8,32,64,128,512,1024,2048,8192,16384,32768,262144,524288,2097152,4194304,8388608,67108864,134217728,536870912] [1,4,16,256,4096,65536,131072,1048576,16777216,33554432,268435456,1073741824,2147483648] s36C1 s36K1
  have l3:=lSF2 s36d3 0 [] (dH s36P 0 0 []) c (LN0 true s36T 2)
  have n3:3=s36d3.length:=by decide +kernel
  have l4:=lSF2 s36d4 3 s36x3 (dH s36P 9 15 [0x4bcc1b80b8bce0]) c l3 n3
  have n4:12=s36d4.length:=by decide +kernel
  have l5:=lSF2 s36d5 12 s36x4 (dH s36P 169 109 [0x13001003343f0f0bc4400404f0f0e1234030e13010e2c1b80bf0c20c733410e1b5b5880010c2cb03ccc70e7f1f8808c134bdc8040b800c9404c30e14c8bd008c,0x734bd00c44034088b08b033880308cbbd340e0cdbd33bde1c30e0c50beb1c5e3f10f10193f2093ca1b519b30caf21d804d903b93c00c6]) c l4 n4
  have n5:44=s36d5.length:=by decide +kernel
  have l6:=lSF2 s36d6 44 s36x5 (dH s36P 1224 33 [0x431311014413303e160b411401e231e13322050110e420bc10e15010c110110e110e0603034010090e4109002b0001001201c40bc10e04114144102100b83e0c,0x207001e10e12020e04090010e2220040e19012b00011f221b0c4021006004ba141bab044baba001c121161bebe02021e10043439904949e101046b30330b31d9,0xd92200bbb2dab2224e19961e1241161bebe6226461411446e191e1660a60036030404030e51002200c7cbbf00bf0bf0e2ccf2304334344306b300833b50100b5,0xe3a70e0808310c8b300330216cc00b1e0003e01e0070e0c907807c351310150518103cd08383080ca0e0340060070e2ce0f240430e1cf080c603040e040bf0e1,0x8d200f11f12bf0c90e0bf0e1d300bf0db8743437b97d308708b58f138f134340e080f1400433488344b50f15c60e0b57c3b5b57b5ce70808b5b50e234080090e,0x6490090e0108008b043436b00e080f16b08b08dc484810808180e03040e0dd0e07040bb0e080e0b90e284c61f2511410c6dedfc6c60714418800ca1e0b11cfdb,0x1e10808003a3adada43439e049499b9b9c016b9b9c03b1c0f003b13b1b11bebeb1b14c01311411441b9b0c091e3c0b9c0b9221e0d4d5f01f02f0333f041122,0x551221212f0521d491b21f060d5b0f06b30ba244343b0b02420b0b01b366b2b303301204210d6af079f011b3b3b0af1721f02bb0b3f08030404020e230e07002,0x110bb0bb0e2b321f03d03ab5a03f04f260a3d1066060302d7290110b201b212b02244220e1bb2b0b0441221e0401d6af0721b3b32e04ba141e140144ba22ba,0xbaf051e2210baf080e01e1d8d8114141e14101122662260b4363300411034020049009090e5110010e022002b2212020e0421414422b2b21e3b2a43340e04106,0x46110622f096700707606e074334644f0a02100b13360b400b177b1d7ab1bebe60e0b10743340e0410033014190099b29b2b2020b260060e22b30243234b013,0x2e10b01003301204b06b0adcb0b02e14343220e0410f0b073a330122400bbbb2e1b32034020049009090e410e02004141b310120f0c073f18330041e0611d616,0x620b10300b10e02020060a0b10e3b10e1]) c l5 n5
  have n6:55=s36d6.length:=by decide +kernel
  have l7:=lSF2 s36d7 55 s36x6 (dH s36P 998 123 [0x113151e05113e2131313135161351133113513312121e13e12e33e623e023e31131511531331313112113e251513513312121351133113e12e13f0d3e2bc3e91,0xe00153c1f0d1155031e10151100c41015155b85011070303070c2c7202cbcc1155b801051c45051510e2c8c90c3cd0c40c4115363115b851e06b463636b46b7b,0x2262b2ca1e36115161515155b81e15e0165151516e1b2ce6b26cfd26b2601337f191155031e10310013511051313e1070b40b40f110110772027f12015011335,0x3b6015151070b60b6070a0d3073b6073b615db1551e251515155b657f147f157f167dc51515151dddedff0013315b653b63b63a3a1e2313131351515151d4aad,0x51123f01f0e11552311211212121212112112e1f02c2f03f04f05b7f06d6f177a3a3f0871e05151551551e02e011d7aaf07f092f0a2f0bf0ca22a11232311225,0x2e0f182e0f272e0323271e521212121121125151551551221e12ab2ab22e2f1a2e1d13d1301336103036003b6307d13a307616f280106600733b60d7aad10330,0xb4b40762026f290b43030b4060603b607392920123910302290202902e10c291b2f2a010c89b2ce00dd9ad40f0922902207030307b2b7b700a0a02f1b202b2b7,0x20a2ee1232123c9b06b0adeb06ab02f0a2e2f2b212e016e12f1b2e3b722a2e2b4232e032e0012303210221012f2c02f1c02023b403027f1d2e4022002202e10,0xbbb200dfbbaa02e10e22e1b320202112b73f0e231b715b3b71e1b7f2d2e0b3b4b1b73b6b136b7b4b4b2b7f1c1e22212212121212c3cd16cf1d3f001b1d51f0bf,0xc12f1a16b1e16b2b72e0b32af1e22f2eb1d03d0303d000133710303230223230d0d2007717a010733a0a22a070b40a0b400a00702a0af1e0223e220233]) c l6 n6
  have n7:15=s36d7.length:=by decide +kernel
  have l8:=lSF2 s36d8 15 s36x7 (dH s36P 39 70 [0x5e2bc5f0d5b65f195c15f0eb85c25c7cb5b6cc5c85c95c3b6b4b4cdcacecfd2b6f1db6]) c l7 n7
  exact lSr2 s36B l8

def s37T:=0x2ac82ac82ac82ac8
def s37R:=[0,1,2,3]
def s37E:=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s37B:bOK s37T s37R s37E=true:=by decide +kernel
def s37Z:=[(43690,4,[1,3,2],false),(61680,4,[0,1,3],false),(52428,3,[0,2,3],false)]
def s37C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,0,2)]),(1,[]),(2,[]),(0,[])]
def s37t:Tb:=(s37C.map (mC true s37Z),[],[[]],[3,6,7,9,11,13],[0,1,2,4,5,8,10,12,14,15])
def s37C1:=t16 s37t.cuts
def s37K1:=t16 (s37t.kws.map mK)
def s37P:=[[1,0,2,5,3,4,6]]
def s37d3:=mD WD WP 9 16 [0xf04bf134f060bfb0]
def s37x3:=t16 s37d3
def s37d4:=mD WD WP 13 19 [0xbf1340c312b0f060b3]
def s37x4:=t16 s37d4
def s37d5:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s37L:Lw true s37R s37T 6:=by
  have z:∀ s∈s37Z,SP true s37R s37T s:=zS 1 s37B s12B s12L (zS 4 s37B s4B s4L (zS 2 s37B s0B s0L (zN)))
  have tp:TP true s37R s37T s37t:=mTP2 z
  have c:=mDC2 s37B tp 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff [8,64,128,512,2048,8192] [1,2,4,16,32,256,1024,4096,16384,32768] s37C1 s37K1
  have l3:=lSF2 s37d3 0 [] (dH s37P 0 0 []) c (LN0 true s37T 2)
  have n3:2=s37d3.length:=by decide +kernel
  have l4:=lSF2 s37d4 2 s37x3 (dH s37P 9 9 [5654970931]) c l3 n3
  have n4:3=s37d4.length:=by decide +kernel
  have l5:=lSF2 s37d5 3 s37x4 (dH s37P 22 24 [0x412101014141050e132620e1]) c l4 n4
  exact lSr2 s37B l5

def s38T:=0x1818181818181818
def s38R:=[0,1,2]
def s38E:=[(0,2,3),(1,1,3),(2,0,4)]
theorem s38B:bOK s38T s38R s38E=true:=by decide +kernel
def s38Z:List SD:=[]
def s38C:List (Nat×List (Nat×Nat×Nat)):=[]
def s38t:Tb:=(s38C.map (mC true s38Z),[],[[]],[3,4],[0,1,2,5,6,7])
def s38C1:=t16 s38t.cuts
def s38K1:=t16 (s38t.kws.map mK)
def s38P:=[[0,9,1,2,3,4,5,6,7,8,10,11,14,12,13]]
def s38d2:=mD WD WP 52 100 [0xd2f192401fd13d401fce401fd19840f98140c224f2c0b30fd153b3fd1540b3b4f2a141f9924f041b3f2db2fd155b2d0f1404]
def s38x2:=t16 s38d2
def s38d3:=mD WD WP 44 66 [0xd2012401f19b0db01b0dcb2ab2012f3c4b40124f2ab20bfb3012d14d00124f14b2]
def s38x3:=t16 s38d3
def s38d4:=mD WD WP 4 4 [292]
set_option maxHeartbeats 0 in
theorem s38L:Lw true s38R s38T 5:=by
  have z:∀ s∈s38Z,SP true s38R s38T s:=zN
  have tp:TP true s38R s38T s38t:=mTP2 z
  have c:=mDC2 s38B tp 0 63 2 6 64 65 4095 [8,16] [1,2,4,32,64,128] s38C1 s38K1
  have l2:=lSF2 s38d2 0 [] (dH s38P 0 0 []) c (LN0 true s38T 1)
  have n2:15=s38d2.length:=by decide +kernel
  have l3:=lSF2 s38d3 15 s38x2 (dH s38P 18 23 [0x2345678911ab0b2b3b1b1]) c l2 n2
  have n3:12=s38d3.length:=by decide +kernel
  have l4:=lSF2 s38d4 12 s38x3 (dH s38P 12 13 [38780996754096]) c l3 n3
  exact lSr2 s38B l4

def s39T:=0x8b808b808b808b8
def s39R:=[0,1,2,3]
def s39E:=[(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem s39B:bOK s39T s39R s39E=true:=by decide +kernel
def s39Z:=[(43605,5,[0,1,2],false)]
def s39C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s39t:Tb:=(s39C.map (mC true s39Z),[],[[]],[3,4,5,7,11],[0,1,2,6,8,9,10,12,13,14,15])
def s39C1:=t16 s39t.cuts
def s39K1:=t16 (s39t.kws.map mK)
def s39P:=[[0]]
def s39d4:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s39L:Lw true s39R s39T 5:=by
  have z:∀ s∈s39Z,SP true s39R s39T s:=zE 0 3 s39B s38B s38L (zN)
  have tp:TP true s39R s39T s39t:=mTP2 z
  have c:=mDC2 s39B tp 1 2047 5 11 2048 17600780175361 0x7fffffffffffff [8,16,32,128,2048] [1,2,4,64,256,512,1024,4096,8192,16384,32768] s39C1 s39K1
  have l4:=lSF2 s39d4 0 [] (dH s39P 2 3 [225]) c (LN0 true s39T 3)
  exact lSr2 s39B l4

def s40T:=0x2ac8efc02ac8efc0
def s40R:=[0,1,2,3,4]
def s40E:=[(0,12,13),(1,4,6),(2,2,6),(3,0,8),(4,3,19)]
theorem s40B:bOK s40T s40R s40E=true:=by decide +kernel
def s40Z:=[(202116108,3,[0,3,4],false),(4042260480,4,[0,1,3],false),(4294901760,6,[0,1,2,3],false),(4026593280,3,[0,1,4],false),(21845,3,[1,3,2],false),(4027576335,7,[0,2,1,4],false),(2863311530,7,[3,1,2,4],false),(1431655765,5,[1,2,3,4],false),(2290649224,5,[2,3,4],false),(3435921408,3,[0,2,3],false),(4278255360,5,[4,2,1,0],true)]
def s40C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(2,0,1)]),(2,[(0,1,2),(2,0,4)]),(3,[]),(1,[]),(4,[]),(2,[(0,1,2),(2,1,3)]),(5,[(0,2,1),(2,0,4)]),(6,[]),(6,[(0,1,2)]),(7,[]),(8,[]),(5,[(2,1,2)]),(6,[(0,1,2),(1,4,0)]),(6,[(0,1,2),(3,4,0)]),(8,[(3,0,1)]),(6,[(0,1,2),(3,4,3)]),(9,[]),(2,[(0,1,2)]),(6,[(0,1,2),(0,2,0)]),(6,[(0,0,3)]),(5,[(0,1,3)]),(6,[(3,0,3)]),(5,[(0,2,1)]),(2,[(0,1,3)]),(6,[(0,1,0),(3,4,2)]),(2,[(2,1,3)]),(8,[(0,1,2)]),(5,[(0,2,3),(3,4,1)]),(5,[(0,2,3)]),(6,[(1,2,0),(0,1,4)]),(6,[(3,2,3),(3,4,1)]),(10,[]),(5,[]),(2,[]),(6,[(0,2,0)]),(6,[(1,2,0)]),(6,[(0,2,3)]),(8,[(3,0,2)]),(8,[(3,1,2)])]
def s40t:Tb:=(s40C.map (mC true s40Z),[],[[]],[6,7,8,9,10,11,13,14,15,19,22,23,25,27,29],[0,1,2,3,4,5,12,16,17,18,20,21,24,26,28,30,31])
def s40C1:=t16 s40t.cuts
def s40K1:=t16 (s40t.kws.map mK)
def s40P:=[[0,4,1,3,5,11,8,32,9,10,12,2,24,17,20,23],[34,27,26,40,42,46,22,60,33,50,51,52,30,41,43,44],[45,48,49,18,19,54,63,64,31,68,15,47,53,59,65,66],[67,35,75,37,6,7,21,55,56,57,58,61,62,29,71,72],[73,77,36,80,13,14,16,25,28,69,70,74,76,78,79,38],[81,82,83,84,85,39]]
def s40d4:=mD WD WP 6 10 [0xf82f210254]
def s40x4:=t16 s40d4
def s40d5:=mD WD WP 163 19 [0xf04123f6354f04f211238f06f04bfb0f04bfd3b0f06f210bf28f21012c98f0bf210128fd26801238f480bfd32340fd122123540bf23fd1cb80bfd3b7380bfd32,0xc9340123fd1b354f820bf2380fd1b41b0fd145c3b30c31f2f2340b3f00f2201354f820c32701f6fb001fb2b0f6701b728f00f67012340fd1c912354f87f49b30,0xf4912c934f82f000128]
def s40x5:=t16 s40d5
def s40d6:=mD WD WP 225 104 [0xf04bf12354f04b30f7eb20bf123f638f210bf1239f210b00f85b3f480bfb3f480b0f060bfb00bfd3b00bf1b770bf12c97f0b0bf128d001b780f7ec31270c312f,0x848f220c3128f220b00f86c3b30f86b0f2e0c3b3f2e0b00c31b7b00c31b97f000c3170c312c980123fd1cb9f0601b9238f70017f67b20d31b7b0f000d312340d,0x312c98f0c01235401fd151b0f1a01b001b72c970f881280f49b3f00012c934f82012c9354f820128f97012c97f9701280fd269b3]
def s40x6:=t16 s40d6
def s40d7:=mD WD WP 49 70 [0xbf12354d00b30c3b3f060b30d3b301b7b00123f35801b9238f0001b0012c97f0b0127]
def s40x7:=t16 s40d7
def s40d8:=mD WD WP 6 6 [74580]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40L:Lw true s40R s40T 9:=by
  have z:∀ s∈s40Z,SP true s40R s40T s:=zS 2 s40B s7B s7L (zS 20 s40B s4B s4L (zS 16 s40B s37B s37L (zS 12 s40B s0B s0L (zS 0 s40B s7B s7L (zE 2 3 s40B s24B s24L (zS 1 s40B s34B s34L (zS 0 s40B s39B s39L (zS 3 s40B s11B s11L (zS 18 s40B s0B s0L (zS 8 s40B s16B s16L (zN)))))))))))
  have tp:TP true s40R s40T s40t:=mTP2 z
  have c:=mDC2 s40B tp 40 131071 15 17 131072 (oL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) [64,128,256,512,1024,2048,8192,16384,32768,524288,4194304,8388608,33554432,134217728,536870912] [1,2,4,8,16,32,4096,65536,131072,262144,1048576,2097152,16777216,67108864,268435456,1073741824,2147483648] s40C1 s40K1
  have l4:=lSF2 s40d4 0 [] (dH s40P 0 0 []) c (LN0 true s40T 3)
  have n4:1=s40d4.length:=by decide +kernel
  have l5:=lSF2 s40d5 1 s40x4 (dH s40P 29 38 [0x2e0b00b8b0233b030124b8d92da020e026464]) c l4 n4
  have n5:29=s40d5.length:=by decide +kernel
  have l6:=lSF2 s40d6 29 s40x5 (dH s40P 765 24 [0x8062080e3b80c202040e2b9c300dab002008028208494942240e15050402002020202422406064090e3a020403f09b800a30200130101f0ac200c4046642300a,0x110220e04224cf3cf300c5ba04064090e330d0010b000220b00f0b400c604e120010b022405433c700410b00b04135311233223003be5b93553e0c43e1d95c35,0x515151e02251122c6122b23300bf11b0c8b01c0100c9080e250e030e43bf001b00b340d104dbc5140cac010c80dc303010bb43ba0e2330e12205dd23cf3b40b4,0x202b1de30a06040e42050021004df0f0c0e030a0d22bcb2b14e3b702204b244b1424b14e1300b1022002354e0b14b1032030330220202f002b42d2424120145b,0xc4e3beb640b704b702023313203e1022006040e430f0100200150e21466420010220440224b2b2cbf0db2cc4403303cbbf1441145001001e1f022201404cc114,0xe11133445304334c0b604401e13030e420303020e0300440e5203003434300d3022022330041003303023e004646c1c122022053001221223311b4146cd64d49,0x644220220b433a0021223311b0b0d51343d53e04a303e14ce0304220314e1664e0022020313024e0cab6bcb644b7ce23401406040e4201002001a010e010e014,0x6463302205320402433447b1]) c l5 n5
  have n6:46=s40d6.length:=by decide +kernel
  have l7:=lSF2 s40d7 46 s40x6 (dH s40P 781 70 [0x8868688b8c206880088018108e31180110550b9c370ac4c50ba1101d0c605101055055c705be01050bf101b401c80c81c011d1210621090180112107210bd21,0x121015005021205533512210101051503010200ca20210210121223595659565ee75dcb9dd1b41dedf5e0d2bcb11b11f00f015e575e3cb7b4b4ccb1b1d3d4b1,0xb17395636595753a31313bd35537b71317d55e23355335e3c7335e0735e53e1ce3b7373b73494649464545411545454151451e04ba1e1b2f0e4bcb2747b2f0f4,0x5e0be115e3151e045f031f021e0b511f044f0511b54d600c9093639060330d633c9d611c90b9050f10050bf00ca0cb030f030100aa3110d731013f113170a310,0x303f06313f07c1f07c11221733c1192121161221122173371f12212115122131731212112e13a1122321212121400d80921210602204d84d812210ba0101050e,0x1cc0ce010200110d7210a21211020221101211221211621192115211f132112137213bd2114cd4cd1221433cd12211221d333f141f0422113232212121e0f082,0x2134b34b3411b3494649464b34b34b311b34c011b64bcb65f15f1645d4b67b64f0511b544d711f17f1811f061db1e0b511f081e047bb171e0473946364937753,0x57f193a31313bd31147b34bb4bb433bb433bb4114d133f1a733741143e113134731171]) c l6 n6
  have n7:11=s40d7.length:=by decide +kernel
  have l8:=lSF2 s40d8 11 s40x7 (dH s40P 26 45 [0x6edb85c25b95c35c45b55c5babdbdd0b5b5c6c7b5b5be]) c l7 n7
  exact lSr2 s40B l8

def s41T:=0x2c202c202c202c2
def s41R:=[0,1,2,3]
def s41E:=[(0,0,1),(1,1,3),(2,1,5),(3,6,14)]
theorem s41B:bOK s41T s41R s41E=true:=by decide +kernel
def s41Z:=[(43605,5,[1,2,0],false)]
def s41C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s41t:Tb:=(s41C.map (mC true s41Z),[],[[]],[1,6,7,9],[0,2,3,4,5,8,10,11,12,13,14,15])
def s41C1:=t16 s41t.cuts
def s41K1:=t16 (s41t.kws.map mK)
def s41P:=[[0]]
def s41d4:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s41L:Lw true s41R s41T 5:=by
  have z:∀ s∈s41Z,SP true s41R s41T s:=zE 0 3 s41B s38B s38L (zN)
  have tp:TP true s41R s41T s41t:=mTP2 z
  have c:=mDC2 s41B tp 1 4095 4 12 4096 68736258049 0xffffffffffff [2,64,128,512] [1,4,8,16,32,256,1024,2048,4096,8192,16384,32768] s41C1 s41K1
  have l4:=lSF2 s41d4 0 [] (dH s41P 2 3 [229]) c (LN0 true s41T 3)
  exact lSr2 s41B l4

def s42T:=0x9898989898989898
def s42R:=[0,1,2]
def s42E:=[(0,2,3),(1,1,3),(2,0,4)]
theorem s42B:bOK s42T s42R s42E=true:=by decide +kernel
def s42Z:List SD:=[]
def s42C:List (Nat×List (Nat×Nat×Nat)):=[]
def s42t:Tb:=(s42C.map (mC true s42Z),[],[[]],[3,4,7],[0,1,2,5,6])
def s42C1:=t16 s42t.cuts
def s42K1:=t16 (s42t.kws.map mK)
def s42P:=[[0,1,2,3]]
def s42d1:=mD WD WP 6 14 [0xfd15404fd15514]
def s42x1:=t16 s42d1
def s42d2:=mD WD WP 16 23 [0x1f3c4f2a01401d14f14014]
def s42x2:=t16 s42d2
def s42d3:=mD WD WP 4 4 [292]
set_option maxHeartbeats 0 in
theorem s42L:Lw true s42R s42T 4:=by
  have z:∀ s∈s42Z,SP true s42R s42T s:=zN
  have tp:TP true s42R s42T s42t:=mTP2 z
  have c:=mDC2 s42B tp 0 31 3 5 32 1057 32767 [8,16,128] [1,2,4,32,64] s42C1 s42K1
  have l1:=lSF2 s42d1 0 [] (dH s42P 0 0 []) c (LN0 true s42T 0)
  have n1:2=s42d1.length:=by decide +kernel
  have l2:=lSF2 s42d2 2 s42x1 (dH s42P 2 2 [1]) c l1 n1
  have n2:4=s42d2.length:=by decide +kernel
  have l3:=lSF2 s42d3 4 s42x2 (dH s42P 4 4 [291]) c l2 n2
  exact lSr2 s42B l3

def s43T:=0x606060606060606
def s43R:=[0,1,2]
def s43E:=[(0,0,1),(1,0,2),(2,1,5)]
theorem s43B:bOK s43T s43R s43E=true:=by decide +kernel
def s43Z:List SD:=[]
def s43C:List (Nat×List (Nat×Nat×Nat)):=[]
def s43t:Tb:=(s43C.map (mC true s43Z),[],[[]],[1,2],[0,3,4,5,6,7])
def s43C1:=t16 s43t.cuts
def s43K1:=t16 (s43t.kws.map mK)
def s43P:=[[0,1,2,3]]
def s43d1:=mD WD WP 6 11 [0xf3cd14b4d04]
def s43x1:=t16 s43d1
def s43d2:=mD WD WP 16 21 [0x12f3c4b412402d14d0024]
def s43x2:=t16 s43d2
def s43d3:=mD WD WP 4 4 [292]
set_option maxHeartbeats 0 in
theorem s43L:Lw true s43R s43T 4:=by
  have z:∀ s∈s43Z,SP true s43R s43T s:=zN
  have tp:TP true s43R s43T s43t:=mTP2 z
  have c:=mDC2 s43B tp 0 63 2 6 64 65 4095 [2,4] [1,8,16,32,64,128] s43C1 s43K1
  have l1:=lSF2 s43d1 0 [] (dH s43P 0 0 []) c (LN0 true s43T 0)
  have n1:2=s43d1.length:=by decide +kernel
  have l2:=lSF2 s43d2 2 s43x1 (dH s43P 4 4 [257]) c l1 n1
  have n2:4=s43d2.length:=by decide +kernel
  have l3:=lSF2 s43d3 4 s43x2 (dH s43P 4 4 [291]) c l2 n2
  exact lSr2 s43B l3

def s44T:=0x28e828e828e828e8
def s44R:=[0,1,2,3]
def s44E:=[(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
theorem s44B:bOK s44T s44R s44E=true:=by decide +kernel
def s44Z:=[(43690,4,[1,2,3],false),(255,4,[0,1,2],false),(65280,4,[0,1,2],false),(52428,3,[0,2,3],false),(61680,3,[0,1,3],false)]
def s44C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s44t:Tb:=(s44C.map (mC true s44Z),[],[[]],[3,5,6,7,11,13],[0,1,2,4,8,9,10,12,14,15])
def s44C1:=t16 s44t.cuts
def s44K1:=t16 (s44t.kws.map mK)
def s44P:=[[0,1,2,3,5,4]]
def s44d3:=mD WD WP 5 7 [251925044]
def s44x3:=t16 s44d3
def s44d4:=mD WD WP 6 7 [12522036]
def s44x4:=t16 s44d4
def s44d5:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s44L:Lw true s44R s44T 6:=by
  have z:∀ s∈s44Z,SP true s44R s44T s:=zS 1 s44B s12B s12L (zS 0 s44B s27B s27L (zS 8 s44B s1B s1L (zS 2 s44B s0B s0L (zS 4 s44B s0B s0L (zN)))))
  have tp:TP true s44R s44T s44t:=mTP2 z
  have c:=mDC2 s44B tp 5 1023 6 10 1024 0x4010040100401 0xfffffffffffffff [8,32,64,128,2048,8192] [1,2,4,16,256,512,1024,4096,16384,32768] s44C1 s44K1
  have l3:=lSF2 s44d3 0 [] (dH s44P 0 0 []) c (LN0 true s44T 2)
  have n3:1=s44d3.length:=by decide +kernel
  have l4:=lSF2 s44d4 1 s44x3 (dH s44P 5 5 [16675]) c l3 n3
  have n4:1=s44d4.length:=by decide +kernel
  have l5:=lSF2 s44d5 1 s44x4 (dH s44P 13 16 [0xe943531e121e221]) c l4 n4
  exact lSr2 s44B l5

def s45T:=0xbcbcbcbcbcbcbcbc
def s45R:=[0,1,2]
def s45E:=[(0,6,7),(1,0,2),(2,0,4)]
theorem s45B:bOK s45T s45R s45E=true:=by decide +kernel
def s45Z:List SD:=[]
def s45C:List (Nat×List (Nat×Nat×Nat)):=[]
def s45t:Tb:=(s45C.map (mC true s45Z),[],[[]],[2,3,4,5,7],[0,1,6])
def s45C1:=t16 s45t.cuts
def s45K1:=t16 (s45t.kws.map mK)
def s45P:=[[0,1,2,3]]
def s45d1:=mD WD WP 6 12 [0xfd11c14f2c24]
def s45x1:=t16 s45d1
def s45d2:=mD WD WP 10 17 [0xd2124dcb2ab2f2ab2]
def s45x2:=t16 s45d2
def s45d3:=mD WD WP 4 4 [292]
set_option maxHeartbeats 0 in
theorem s45L:Lw true s45R s45T 4:=by
  have z:∀ s∈s45Z,SP true s45R s45T s:=zN
  have tp:TP true s45R s45T s45t:=mTP2 z
  have c:=mDC2 s45B tp 0 7 5 3 8 4681 32767 [4,8,16,32,128] [1,2,64] s45C1 s45K1
  have l1:=lSF2 s45d1 0 [] (dH s45P 0 0 []) c (LN0 true s45T 0)
  have n1:2=s45d1.length:=by decide +kernel
  have l2:=lSF2 s45d2 2 s45x1 (dH s45P 2 2 [1]) c l1 n1
  have n2:4=s45d2.length:=by decide +kernel
  have l3:=lSF2 s45d3 4 s45x2 (dH s45P 4 4 [291]) c l2 n2
  exact lSr2 s45B l3

def s46T:=0x80bc80bc80bc80bc
def s46R:=[0,1,2,3]
def s46E:=[(0,6,7),(1,0,2),(2,0,4),(3,2,10)]
theorem s46B:bOK s46T s46R s46E=true:=by decide +kernel
def s46Z:=[(21845,4,[1,2,3],false),(43690,4,[1,2,3],false),(255,4,[0,1,2],false),(52428,3,[3,2,0],true),(61680,3,[3,1,0],true)]
def s46C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s46t:Tb:=(s46C.map (mC true s46Z),[],[[]],[2,3,4,5,7,15],[0,1,6,8,9,10,11,12,13,14])
def s46C1:=t16 s46t.cuts
def s46K1:=t16 (s46t.kws.map mK)
def s46P:=[[0,2,1,3,5,4]]
def s46d3:=mD WD WP 5 7 [1242676]
def s46x3:=t16 s46d3
def s46d4:=mD WD WP 6 7 [12522036]
def s46x4:=t16 s46d4
def s46d5:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s46L:Lw true s46R s46T 6:=by
  have z:∀ s∈s46Z,SP true s46R s46T s:=zS 0 s46B s43B s43L (zS 1 s46B s14B s14L (zS 0 s46B s45B s45L (zS 2 s46B s0B s0L (zS 4 s46B s0B s0L (zN)))))
  have tp:TP true s46R s46T s46t:=mTP2 z
  have c:=mDC2 s46B tp 5 1023 6 10 1024 0x4010040100401 0xfffffffffffffff [4,8,16,32,128,32768] [1,2,64,256,512,1024,2048,4096,8192,16384] s46C1 s46K1
  have l3:=lSF2 s46d3 0 [] (dH s46P 0 0 []) c (LN0 true s46T 2)
  have n3:1=s46d3.length:=by decide +kernel
  have l4:=lSF2 s46d4 1 s46x3 (dH s46P 5 5 [9235]) c l3 n3
  have n4:1=s46d4.length:=by decide +kernel
  have l5:=lSF2 s46d5 1 s46x4 (dH s46P 14 18 [0xe220e220e143531e5]) c l4 n4
  exact lSr2 s46B l5

def s47T:=0xead8ead8ead8ead8
def s47R:=[0,1,2,3]
def s47E:=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s47B:bOK s47T s47R s47E=true:=by decide +kernel
def s47Z:=[(61680,4,[0,3,1],true),(13107,4,[0,3,2],false),(61455,4,[0,1,2],false),(255,3,[1,2,0],false)]
def s47C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(3,0,2)]),(2,[]),(1,[]),(3,[])]
def s47t:Tb:=(s47C.map (mC true s47Z),[],[[]],[3,4,6,7,9,11,13,14,15],[0,1,2,5,8,10,12])
def s47C1:=t16 s47t.cuts
def s47K1:=t16 (s47t.kws.map mK)
def s47P:=[[0,1,3,5,4,2,6,7]]
def s47d3:=mD WD WP 5 9 [67954672180]
def s47x3:=t16 s47d3
def s47d4:=mD WD WP 17 23 [0xf2a01340123fa84f1501234]
def s47x4:=t16 s47d4
def s47d5:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s47L:Lw true s47R s47T 6:=by
  have z:∀ s∈s47Z,SP true s47R s47T s:=zS 4 s47B s43B s43L (zS 0 s47B s42B s42L (zE 2 3 s47B s27B s27L (zS 0 s47B s7B s7L (zN))))
  have tp:TP true s47R s47T s47t:=mTP2 z
  have c:=mDC2 s47B tp 5 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) [8,16,64,128,512,2048,8192,16384,32768] [1,2,4,32,256,1024,4096] s47C1 s47K1
  have l3:=lSF2 s47d3 0 [] (dH s47P 0 0 []) c (LN0 true s47T 2)
  have n3:1=s47d3.length:=by decide +kernel
  have l4:=lSF2 s47d4 1 s47x3 (dH s47P 7 8 [1966853]) c l3 n3
  have n4:3=s47d4.length:=by decide +kernel
  have l5:=lSF2 s47d5 3 s47x4 (dH s47P 21 24 [0x12210e2346740e11221220e1]) c l4 n4
  exact lSr2 s47B l5

def s48T:=0x8acf8ac08acf8ac
def s48R:=[0,1,2,3,4]
def s48E:=[(0,4,5),(1,0,2),(2,1,5),(3,2,10),(4,12,28)]
theorem s48B:bOK s48T s48R s48E=true:=by decide +kernel
def s48Z:=[(808464432,3,[0,3,4],false),(2852170240,3,[1,2,4],false),(1431655765,5,[1,2,3,4],false),(21845,4,[2,3,1],false),(4294901760,6,[0,1,2,3],false),(52428,4,[2,3,0],true),(3425946675,6,[0,1,2,4],false),(3435973836,6,[4,2,3,0],true),(255,3,[0,1,2],false),(65535,6,[2,0,1,3],false)]
def s48C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[(1,0,1)]),(3,[(2,2,0)]),(4,[(2,1,2)]),(5,[]),(4,[(3,0,3),(3,4,2)]),(6,[]),(7,[(0,1,2)]),(4,[(2,1,2),(2,2,3)]),(7,[(0,1,2),(1,3,4)]),(8,[]),(4,[(0,2,3),(1,0,4)]),(7,[(3,3,1)]),(3,[]),(4,[(3,0,2)]),(7,[(1,3,2)]),(4,[(1,0,3)]),(7,[(3,3,2)]),(4,[(3,0,3)]),(9,[(2,2,0)]),(4,[(0,2,3)]),(7,[(2,1,2)]),(9,[(2,0,3)]),(4,[(2,2,3)]),(7,[]),(9,[]),(4,[])]
def s48t:Tb:=(s48C.map (mC true s48Z),[],[[]],[2,3,5,7,11,12,13,14,15,18,19,21,23,27],[0,1,4,6,8,9,10,16,17,20,22,24,25,26,28,29,30,31])
def s48C1:=t16 s48t.cuts
def s48K1:=t16 (s48t.kws.map mK)
def s48P:=[[0,1,4,3,5,11,14,2,31,8,25,28,29,30,7,35],[20,32,33,34,36,39,40,26,27,6,9,10,12,13,15,16],[17,18,19,37,38,41,42,21,43,22,23,24]]
def s48d4:=mD WD WP 18 38 [0xd00fd141354fd26b02b0d02fd26cb0d02f43b0]
def s48x4:=t16 s48d4
def s48d5:=mD WD WP 73 3 [0xfd19a02354d0f2ab2d0023fa8801b72701fd141238fd26d0b0f8301b3d0f370b0d00fd19bb0d0023fd26e8d002fab38d00b727f05d00b012f437f0c02b0fd26f,435]
def s48x5:=t16 s48d5
def s48d6:=mD WD WP 45 64 [0x12f3c354f2a01270123fa88f3701238d00b001b7b30123f358f0501238f0ab2]
def s48x6:=t16 s48d6
def s48d7:=mD WD WP 6 6 [74580]
set_option maxHeartbeats 0 in
theorem s48L:Lw true s48R s48T 8:=by
  have z:∀ s∈s48Z,SP true s48R s48T s:=zS 4 s48B s0B s0L (zS 9 s48B s0B s0L (zS 0 s48B s41B s41L (zS 0 s48B s42B s42L (zS 16 s48B s15B s15L (zS 2 s48B s43B s43L (zE 1 3 s48B s44B s44L (zS 2 s48B s46B s46L (zS 0 s48B s7B s7L (zS 0 s48B s47B s47L (zN))))))))))
  have tp:TP true s48R s48T s48t:=mTP2 z
  have c:=mDC2 s48B tp 28 262143 14 18 262144 (oL [0x40001000040001,281476050456576,4398063288384,0x40001000040001]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) [4,8,32,128,2048,4096,8192,16384,32768,262144,524288,2097152,8388608,134217728] [1,2,16,64,256,512,1024,65536,131072,1048576,4194304,16777216,33554432,67108864,268435456,536870912,1073741824,2147483648] s48C1 s48K1
  have l4:=lSF2 s48d4 0 [] (dH s48P 0 0 []) c (LN0 true s48T 3)
  have n4:4=s48d4.length:=by decide +kernel
  have l5:=lSF2 s48d5 4 s48x4 (dH s48P 62 77 [0xe1117b0033273140b0320e1110e11140beb10332b2332b38332923bfc085c11e10e35510e411]) c l4 n4
  have n5:16=s48d5.length:=by decide +kernel
  have l6:=lSF2 s48d6 16 s48x5 (dH s48P 285 80 [0x10e010110e7101003400220110e0144110b0171e221300101011c2b16c31161161e3c4b2010481b60106c51e0361e03411221e00144110b7100b81e021361e2c,0x6b4515c7136110b9030440c80c902203b5300b13b23b43e1ba0bb03b502203b52e03715ca756185049405cb49ba0011005342522301105cc551060010cd0e410,0xe31011034002201e10144110b319001122113411cebb001001cfd01101070e49002200340e210055]) c l5 n5
  have n6:9=s48d6.length:=by decide +kernel
  have l7:=lSF2 s48d7 9 s48x6 (dH s48P 46 59 [0x644a6b06b16b2684224a4aab64a4b344224b7b8b4b94bc22bd44bc22bd4]) c l6 n6
  exact lSr2 s48B l7

def s49T:=0x28e8ece028e8ece0
def s49R:=[0,1,2,3,4]
def s49E:=[(0,4,5),(1,4,6),(2,1,5),(3,2,10),(4,3,19)]
theorem s49B:bOK s49T s49R s49E=true:=by decide +kernel
def s49Z:=[(2863311530,7,[2,1,3,4],false),(4278255360,6,[0,1,2,4],false),(202116108,3,[0,3,4],false),(4027576335,7,[0,2,1,4],false),(16711680,4,[0,1,2],false),(2290649224,5,[2,3,4],false),(4026593280,3,[0,1,4],false),(4042260480,3,[0,1,3],false),(65535,4,[1,2,0,3],false),(1145324612,3,[2,3,4],false),(3435921408,3,[0,2,3],false),(4278190335,7,[0,2,1,3],false),(4042264335,6,[0,1,2,3],false),(4294901760,6,[0,1,2,3],false),(4278190080,4,[0,1,2],false)]
def s49C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,1,3),(3,0,3),(3,5,1),(0,6,2)]),(0,[(3,0,3),(3,4,1),(2,5,2)]),(0,[(3,0,3),(3,4,1),(0,5,2)]),(1,[(0,1,2),(2,0,4)]),(0,[(0,1,0)]),(2,[]),(3,[(0,2,1),(2,0,4)]),(0,[(0,1,0),(3,4,3),(3,5,2)]),(1,[(3,1,2),(3,4,3)]),(4,[]),(1,[]),(5,[(3,0,2),(1,3,1)]),(5,[(3,0,2),(2,1,3)]),(5,[(1,2,0)]),(6,[]),(7,[]),(0,[(0,1,3),(3,0,3),(3,5,1)]),(8,[]),(9,[]),(10,[]),(1,[(0,1,3)]),(11,[(3,1,3),(3,4,2),(2,0,5)]),(12,[(0,1,3)]),(13,[(0,1,2),(2,0,4)]),(5,[]),(0,[(0,1,0),(3,4,2)]),(1,[(0,1,2)]),(0,[(0,1,0),(3,4,3)]),(13,[(0,1,2)]),(5,[(3,0,2)]),(3,[(0,2,1)]),(0,[(0,2,3)]),(14,[]),(0,[(0,1,2),(3,4,0)]),(0,[(0,1,2),(1,4,0)]),(5,[(1,1,0)]),(3,[(0,2,3)]),(0,[(0,1,3),(0,2,3)]),(0,[(0,1,3),(0,4,2)]),(0,[(0,1,3),(3,4,2)]),(0,[(3,0,3),(0,2,3)]),(12,[]),(3,[]),(13,[]),(0,[(0,0,2)]),(0,[(0,0,3)]),(0,[(3,0,3)]),(5,[(0,1,2)]),(0,[])]
def s49t:Tb:=(s49C.map (mC true s49Z),[],[[]],[5,6,7,10,11,13,14,15,19,21,22,23,27,29],[0,1,2,3,4,8,9,12,16,17,18,20,24,25,26,28,30,31])
def s49C1:=t16 s49t.cuts
def s49K1:=t16 (s49t.kws.map mK)
def s49P:=[[5,9,13,24,14,4,17,10,3,18,20,29,11,1,15,43],[32,19,41,31,6,28,51,53,49,50,54,56,57,26,52,55],[23,63,36,2,22,59,62,66,45,48,30,58,60,64,65,67],[69,70,71,73,42,44,8,12,33,34,35,61,68,72,78,46],[82,47,0,7,16,21,25,27,37,38,39,40,74,75,76,77],[79,80,81]]
def s49d4:=mD WD WP 48 97 [0xf04fd122125401f2ff6f24f87f49d32340fd124f49d324fd1250b3fd156f861234f87fd1241254fd125f87b3f8712c934]
def s49x4:=t16 s49d4
def s49d5:=mD WD WP 122 101 [0xf04f2112354f04f48b3f041fd270b0f041fd271b0f00f041b0f0412c97fd1cc1270fd122bf12701f2f2340c31f2f2401f6f254fd1c801b0fd1561237f470d323,0x40f49b3fd1ccd31b0fd156b20f8612f9e7fd123f6701280d31fb224f87f4912354f87b30fd124f49127fd1250b30f4912c934]
def s49x5:=t16 s49d5
def s49d6:=mD WD WP 165 8 [0xf04bf12354f04b3d00bfb3f210bf1b00f85b0f480bfb3f480b0f000bfb30bf12c98012fd11f8d0012c97f2201280c312f848f220c31280c31b97f000c317f060,0x1b97f06f00017012f9e38f7001270d31b9234f000d3170d312c980f85d31280d312f9e8fd1230d3128f70b20f86b3f670b30d31b77f0c012354f47b20f49b3f0,1231156]
def s49x6:=t16 s49d6
def s49d7:=mD WD WP 56 77 [0xbf12354d00b30c3b30c3128f060b30d312370d31234f9c0b301b7235401b9b0f0001b0012c97]
def s49x7:=t16 s49d7
def s49d8:=mD WD WP 6 6 [74580]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s49L:Lw true s49R s49T 9:=by
  have z:∀ s∈s49Z,SP true s49R s49T s:=zS 1 s49B s34B s34L (zS 8 s49B s13B s13L (zS 2 s49B s7B s7L (zE 2 3 s49B s24B s24L (zS 16 s49B s27B s27L (zS 3 s49B s11B s11L (zS 12 s49B s0B s0L (zS 20 s49B s0B s0L (zS 0 s49B s22B s22L (zS 2 s49B s0B s0L (zS 18 s49B s0B s0L (zE 3 4 s49B s24B s24L (zE 2 4 s49B s9B s9L (zS 16 s49B s44B s44L (zS 24 s49B s1B s1L (zN)))))))))))))))
  have tp:TP true s49R s49T s49t:=mTP2 z
  have c:=mDC2 s49B tp 49 262143 14 18 262144 (oL [0x40001000040001,281476050456576,4398063288384,0x40001000040001]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) [32,64,128,1024,2048,8192,16384,32768,524288,2097152,4194304,8388608,134217728,536870912] [1,2,4,8,16,256,512,4096,65536,131072,262144,1048576,16777216,33554432,67108864,268435456,1073741824,2147483648] s49C1 s49K1
  have l4:=lSF2 s49d4 0 [] (dH s49P 3 7 [252162760]) c (LN0 true s49T 3)
  have n4:9=s49d4.length:=by decide +kernel
  have l5:=lSF2 s49d5 9 s49x4 (dH s49P 86 9 [0x8bd508b90e1f08bd0e1db100db0be10e17b2b11be11c8dcdc2e34401b30f09bb01c3bc6e00e029b32bfb62e1bfa10e2b2c4c09bb9e5c1f0ac8c4b241c3c8c9b2,51725978640]) c l4 n4
  have n5:25=s49d5.length:=by decide +kernel
  have l6:=lSF2 s49d6 25 s49x5 (dH s49P 769 98 [0x5e0050e288bd0c50be0e595e005e0988bb9c59c350e0338830330c530088b90c50bcbf8c580550e24008f0bbd0e0b20590c4b20e2881060e31c2c0f0cbe006b2,0xb29400ba01101687861100b0b06ba006ba2c2cfb0bc00b8bf0b50171160b2b3b20ec88104b904017410b2b2980e4880110011001c10dd0e6101e0dede9b19b11,0x410b90e011cfdf7070df1b9b91e30b109010e511001d00dd10e010110e210b19010011010e7101009b1b19b9c91ca1e1c900b01100141e1b010101108b5800b1,0x90e740100844d18474114e0b1b19400b01100b0b0010124f00b22b2252210102e1440b304188b92e010e0440b2b290e587801100100220e660b1901002026006,0xe5cb0e3a016b1b1966220e066006b0c61e06aa661c711066011b0b06f0d1b191e04412176806881101b51b501a0b501a1e00b10290d200600cb0e0a016060e2,0x2b6d3b12b122b326060e0ccb62e001022661b6a16b1b19006b0c66216aa661c7b3b306606d4b0b00b109020e5aa001f01b60e060e21b1916f0e161b5b50c7101,0xe1cc661e1aa11b1191b6100b60c71011f0fb611b6d411611b61a0b190100b660a10e6101004b2b20e080e1b9808701010e1110e311b3b2b20e418800400110e3,0xb3cb0e19b2b059d5d6b2b0b0445110d7118f028710e0ba11644b0e06c6ba600d8ba4f104d8114178048811b514010141e0]) c l5 n5
  have n6:34=s49d6.length:=by decide +kernel
  have l7:=lSF2 s49d7 34 s49x6 (dH s49P 666 101 [0x5e5bdbe5ef200bb302201c2707c310bcba101bfc40230bb023303303303300c20cf0ba0c0c1c2bac2430525030bb5022410747014b701410d020020324303242,0x32b320bb02023e00430330b33004040404ca4b341e0513152e132321e07171e571e0d91e0d11e8323217117171e031e47171ec2312e1323231127e01f001cb1e,0x13232331132c611d27e337e52e1323232323232332332d3b5b5cc6325b63252e1323212a1631213221e06bcb6d46b7b6f0111b6767112e03232132a31121131b,0x4221aa16d51b41b46d61d71a1b41a3232e2323232a23b43f02d8f11f12f13aaf143232332a32f03aac712313b43b431b41b41e12e13232123132321323311b5b,0x51da00da01151da0504401e501020f15010e11101701f0301100171e001e001e17101e00101e4cd00cd0cdb35b3cd050b3b301b5b5161160bc020f16020e11c6,0xb5d306d501b4001101b370711b3b7b70b3011b4101b3b71e14b7b0545b7f044b7b0242b7f171e24b777471b71d9b3b7b4b0e1f0444b014416116c044b01d244,0xcc16d611b461441b3b71e0c911f0511b41b8e51e051b8151e2b81e1c1f06caf061e021b51e3711d71e4b51b51e171e5f051ea]) c l6 n6
  have n7:12=s49d7.length:=by decide +kernel
  have l8:=lSF2 s49d8 12 s49x7 (dH s49P 44 66 [0x3535ce5ce5ce575ce5b45bd3be3bbc377bc3bfc43b4c03c177d9d0b4b4cad17b47]) c l7 n7
  exact lSr2 s49B l8

def s50T:=0x88bab80088bab8
def s50R:=[0,1,2,3,4]
def s50E:=[(0,2,3),(1,1,3),(2,0,4),(3,1,9),(4,4,20)]
theorem s50B:bOK s50T s50R s50E=true:=by decide +kernel
def s50Z:=[(168430090,3,[1,3,4],false),(15728880,3,[4,1,0],true),(2863289685,5,[2,0,1,3],false),(3435934515,6,[0,2,3,1],false),(255,3,[0,2,1],false)]
def s50C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[(2,1,3)]),(3,[(2,1,3)]),(3,[(1,1,3)]),(3,[(0,2,3)]),(4,[]),(2,[]),(3,[])]
def s50t:Tb:=(s50C.map (mC true s50Z),[],[[]],[3,4,5,7,9,11,12,13,15,19,23],[0,1,2,6,8,10,14,16,17,18,20,21,22,24,25,26,27,28,29,30,31])
def s50C1:=t16 s50t.cuts
def s50K1:=t16 (s50t.kws.map mK)
def s50P:=[[0,1,9,3,6,10,11,12,13,4,14,2,5,7,15,16],[17,8,18,19]]
def s50d3:=mD WD WP 5 9 [64776504148]
def s50x3:=t16 s50d3
def s50d4:=mD WD WP 32 51 [0xd2da1254f1501d17f15015c74f1403f3454f06f14037fb012b0]
def s50x4:=t16 s50d4
def s50d5:=mD WD WP 58 77 [0xd2012354dbb2da0128f1501237f15012801d137f1401b00123f347f06012380135c74f1701354]
def s50x5:=t16 s50d5
def s50d6:=mD WD WP 6 6 [74580]
set_option maxHeartbeats 0 in
theorem s50L:Lw true s50R s50T 7:=by
  have z:∀ s∈s50Z,SP true s50R s50T s:=zS 1 s50B s0B s0L (zS 4 s50B s0B s0L (zE 0 4 s50B s41B s41L (zE 1 4 s50B s8B s8L (zS 0 s50B s7B s7L (zN)))))
  have tp:TP true s50R s50T s50t:=mTP2 z
  have c:=mDC2 s50B tp 9 2097151 11 21 2097152 (oL [4398048608257,35184388866056,281475110928448,1073742336]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffffff]) [8,16,32,128,512,2048,4096,8192,32768,524288,8388608] [1,2,4,64,256,1024,16384,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648] s50C1 s50K1
  have l3:=lSF2 s50d3 0 [] (dH s50P 0 0 []) c (LN0 true s50T 2)
  have n3:1=s50d3.length:=by decide +kernel
  have l4:=lSF2 s50d4 1 s50x3 (dH s50P 3 3 [34]) c l3 n3
  have n4:6=s50d4.length:=by decide +kernel
  have l5:=lSF2 s50d5 6 s50x4 (dH s50P 63 70 [0x10200101e002010101100b050601500130e010090e278a07103b1816130090e110e111]) c l4 n4
  have n5:11=s50d5.length:=by decide +kernel
  have l6:=lSF2 s50d6 11 s50x5 (dH s50P 43 51 [0x2050e216078040b2001a10b31b4b514b633010101b70b811414]) c l5 n5
  exact lSr2 s50B l6

def s51T:=0x2acceac02acceac0
def s51R:=[0,1,2,3,4]
def s51E:=[(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,2,18)]
theorem s51B:bOK s51T s51R s51E=true:=by decide +kernel
def s51Z:=[(2863311530,7,[3,1,2,4],false)]
def s51C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s51t:Tb:=(s51C.map (mC true s51Z),[],[[]],[6,7,9,11,13,14,15,18,19,22,23,25,27,29],[0,1,2,3,4,5,8,10,12,16,17,20,21,24,26,28,30,31])
def s51C1:=t16 s51t.cuts
def s51K1:=t16 (s51t.kws.map mK)
def s51P:=[[0]]
def s51d7:=mD WD WP 6 6 [74580]
set_option maxHeartbeats 0 in
theorem s51L:Lw true s51R s51T 8:=by
  have z:∀ s∈s51Z,SP true s51R s51T s:=zS 1 s51B s34B s34L (zN)
  have tp:TP true s51R s51T s51t:=mTP2 z
  have c:=mDC2 s51B tp 1 262143 14 18 262144 (oL [0x40001000040001,281476050456576,4398063288384,0x40001000040001]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) [64,128,512,2048,8192,16384,32768,262144,524288,4194304,8388608,33554432,134217728,536870912] [1,2,4,8,16,32,256,1024,4096,65536,131072,1048576,2097152,16777216,67108864,268435456,1073741824,2147483648] s51C1 s51K1
  have l7:=lSF2 s51d7 0 [] (dH s51P 2 5 [61377]) c (LN0 true s51T 6)
  exact lSr2 s51B l7

def s52T:=0x2aeaeeea2aeaeeea
def s52R:=[0,1,2,3,4]
def s52E:=[(0,0,1),(1,4,6),(2,2,6),(3,2,10),(4,10,26)]
theorem s52B:bOK s52T s52R s52E=true:=by decide +kernel
def s52Z:=[(2863289685,7,[0,1,2,3],false)]
def s52C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s52t:Tb:=(s52C.map (mC true s52Z),[],[[]],[1,3,5,6,7,9,10,11,13,14,15,17,19,21,22,23,25,27,29],[0,2,4,8,12,16,18,20,24,26,28,30,31])
def s52C1:=t16 s52t.cuts
def s52K1:=t16 (s52t.kws.map mK)
def s52P:=[[0]]
def s52d6:=mD WD WP 6 6 [74580]
set_option maxHeartbeats 0 in
theorem s52L:Lw true s52R s52T 7:=by
  have z:∀ s∈s52Z,SP true s52R s52T s:=zE 0 4 s52B s34B s34L (zN)
  have tp:TP true s52R s52T s52t:=mTP2 z
  have c:=mDC2 s52B tp 1 8191 19 13 8192 (oL [4504149450301441,0x200100080040020,563018681287680,0x40020010008004]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,127]) [2,8,32,64,128,512,1024,2048,8192,16384,32768,131072,524288,2097152,4194304,8388608,33554432,134217728,536870912] [1,4,16,256,4096,65536,262144,1048576,16777216,67108864,268435456,1073741824,2147483648] s52C1 s52K1
  have l6:=lSF2 s52d6 0 [] (dH s52P 2 5 [61409]) c (LN0 true s52T 5)
  exact lSr2 s52B l6

def s53T:=0x3cfe3cfe3cfe3cfe
def s53R:=[0,1,2,3]
def s53E:=[(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
theorem s53B:bOK s53T s53R s53E=true:=by decide +kernel
def s53Z:=[(39321,4,[0,2,3],false),(21845,4,[1,2,3],false),(43690,4,[3,1,2],true),(52275,4,[0,1,2],false),(61455,4,[0,1,2],false)]
def s53C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(2,[(0,1,0)]),(1,[(0,0,2)]),(2,[(0,2,0)]),(1,[(0,1,2)])]
def s53t:Tb:=(s53C.map (mC true s53Z),[],[[]],[1,2,3,4,5,6,7,10,11,12,13],[0,8,9,14,15])
def s53C1:=t16 s53t.cuts
def s53K1:=t16 (s53t.kws.map mK)
def s53P:=[[1,0,2,3,4,9,5,6,7,8,10,11,12,13,14,15],[16]]
def s53d3:=mD WD WP 5 7 [12570932]
def s53x3:=t16 s53d3
def s53d4:=mD WD WP 39 52 [0xbf1234012d17d00127f14b20c3b30123f34401b72340123f354]
def s53x4:=t16 s53d4
def s53d5:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s53L:Lw true s53R s53T 6:=by
  have z:∀ s∈s53Z,SP true s53R s53T s:=zE 0 1 s53B s12B s12L (zS 0 s53B s12B s12L (zS 1 s53B s19B s19L (zE 1 3 s53B s2B s2L (zE 2 3 s53B s2B s2L (zN)))))
  have tp:TP true s53R s53T s53t:=mTP2 z
  have c:=mDC2 s53B tp 9 31 11 5 32 0x4210842108421 0x7fffffffffffff [2,4,8,16,32,64,128,1024,2048,4096,8192] [1,256,512,16384,32768] s53C1 s53K1
  have l3:=lSF2 s53d3 0 [] (dH s53P 0 0 []) c (LN0 true s53T 2)
  have n3:1=s53d3.length:=by decide +kernel
  have l4:=lSF2 s53d4 1 s53x3 (dH s53P 26 26 [0x10521510342143106721208920]) c l3 n3
  have n4:8=s53d4.length:=by decide +kernel
  have l5:=lSF2 s53d5 8 s53x4 (dH s53P 25 34 [0x21e00020e220e05ab0b1b2b333b4b544]) c l4 n4
  exact lSr2 s53B l5

def s54T:=0xa8eca8eca8eca8ec
def s54R:=[0,1,2,3]
def s54E:=[(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem s54B:bOK s54T s54R s54E=true:=by decide +kernel
def s54Z:List SD:=[]
def s54C:List (Nat×List (Nat×Nat×Nat)):=[]
def s54t:Tb:=(s54C.map (mC true s54Z),[],[[]],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
def s54C1:=t16 s54t.cuts
def s54K1:=t16 (s54t.kws.map mK)
def s54P:List (List Nat):=[]
def s54d3:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s54L:Lw true s54R s54T 4:=by
  have z:∀ s∈s54Z,SP true s54R s54T s:=zN
  have tp:TP true s54R s54T s54t:=mTP2 z
  have c:=mDC2 s54B tp 0 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [4,8,32,64,128,2048,8192,32768] [1,2,16,256,512,1024,4096,16384] s54C1 s54K1
  have l3:=lSF2 s54d3 0 [] (dH s54P 0 0 []) c (LN0 true s54T 2)
  exact lSr2 s54B l3

def s55T:=0x8ea08ea08ea08ea
def s55R:=[0,1,2,3]
def s55E:=[(0,0,1),(1,4,6),(2,2,6),(3,1,9)]
theorem s55B:bOK s55T s55R s55E=true:=by decide +kernel
def s55Z:=[(52428,3,[0,2,3],false)]
def s55C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s55t:Tb:=(s55C.map (mC true s55Z),[],[[]],[1,3,5,6,7,11],[0,2,4,8,9,10,12,13,14,15])
def s55C1:=t16 s55t.cuts
def s55K1:=t16 (s55t.kws.map mK)
def s55P:=[[0]]
def s55d4:=mD WD WP 5 5 [4660]
set_option maxHeartbeats 0 in
theorem s55L:Lw true s55R s55T 5:=by
  have z:∀ s∈s55Z,SP true s55R s55T s:=zS 2 s55B s0B s0L (zN)
  have tp:TP true s55R s55T s55t:=mTP2 z
  have c:=mDC2 s55B tp 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff [2,8,32,64,128,2048] [1,4,16,256,512,1024,4096,8192,16384,32768] s55C1 s55K1
  have l4:=lSF2 s55d4 0 [] (dH s55P 2 2 [0]) c (LN0 true s55T 3)
  exact lSr2 s55B l4

def s56T:=0x2ce0ecea2ce0ecea
def s56R:=[0,1,2,3,4]
def s56E:=[(0,0,1),(1,4,6),(2,2,6),(3,1,9),(4,1,17)]
theorem s56B:bOK s56T s56R s56E=true:=by decide +kernel
def s56Z:=[(1431633920,4,[1,2,3],false),(3855,3,[1,0,3],false),(2863311530,7,[4,3,1,2],true),(1145324612,4,[2,3,4],false),(4294901760,6,[0,1,2,3],false),(4278190080,4,[0,1,2],false),(3435973836,6,[0,2,3,4],false),(16711935,4,[2,0,1,4],false),(4026593280,3,[0,1,4],false),(65535,5,[1,0,2,3],false),(4042260480,3,[0,1,3],false),(4027576335,5,[0,2,1,4],false),(4042264335,7,[0,1,2,3],false),(4278190335,7,[0,1,2,3],false)]
def s56C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[(0,2,1)]),(3,[]),(2,[(0,2,3)]),(2,[(0,2,3),(1,4,1),(0,2,1)]),(2,[(1,3,1),(0,2,4)]),(4,[(0,1,2),(0,1,3)]),(2,[(0,2,3),(3,4,1),(0,2,1)]),(5,[(2,0,1)]),(2,[(0,2,3),(0,2,1),(1,5,3)]),(2,[(0,2,1),(1,3,1)]),(6,[(3,1,2)]),(6,[(1,1,2)]),(2,[(0,2,1),(3,3,1)]),(2,[(0,2,1),(3,4,3),(3,5,0)]),(2,[(0,2,0),(3,4,3),(3,5,1)]),(7,[]),(8,[]),(2,[(0,2,3),(1,4,1)]),(4,[(0,1,2)]),(2,[(0,2,3),(3,4,1)]),(9,[]),(2,[(0,2,3),(0,2,1)]),(5,[]),(4,[(0,1,3),(2,0,4)]),(2,[(0,2,1),(1,4,3)]),(10,[]),(2,[(0,2,1),(3,4,3)]),(6,[(3,2,1)]),(2,[(0,2,1),(3,4,0)]),(4,[(0,1,3)]),(2,[(0,3,0)]),(2,[(0,2,0),(3,4,3)]),(6,[(3,3,1)]),(4,[(3,1,2)]),(11,[]),(2,[(2,3,1),(3,4,2)]),(2,[(3,3,1),(3,4,2)]),(2,[(3,3,1),(1,4,0)]),(6,[(3,1,2),(1,4,3)]),(2,[(3,3,1),(3,4,0)]),(6,[(3,1,2),(3,4,3)]),(6,[]),(2,[(2,2,3)]),(12,[(0,1,3)]),(2,[(2,2,1)]),(12,[]),(4,[]),(2,[(0,3,1)]),(2,[(2,1,3)]),(2,[(1,3,1)]),(13,[]),(2,[(2,3,1)]),(13,[(3,2,3)]),(6,[(0,1,3)]),(2,[(0,1,0)]),(6,[(0,2,3)]),(2,[])]
def s56t:Tb:=(s56C.map (mC true s56Z),[],[[]],[1,3,5,6,7,10,11,13,14,15,21,22,23,26,27,29],[0,2,4,8,9,12,16,17,18,19,20,24,25,28,30,31])
def s56C1:=t16 s56t.cuts
def s56K1:=t16 (s56t.kws.map mK)
def s56P:=[[1,0,3,17,24,18,9,2,22,12,6,43,13,27,14,4],[7,61,48,59,11,62,65,50,69,47,49,58,60,20,66,67],[68,71,29,32,63,64,70,31,33,36,84,44,90,72,73,74],[75,77,79,80,81,82,83,85,41,56,16,23,76,78,37,39],[86,88,91,51,52,101,5,8,10,15,19,21,25,26,28,30],[34,35,38,40,42,45,46,87,89,92,93,94,53,95,96,97],[98,99,100,54,102,55,103,57]]
def s56d4:=mD WD WP 21 39 [0xf04f882354c3fd272b3f531f2f234fd27312354]
def s56x4:=t16 s56d4
def s56d5:=mD WD WP 158 26 [0xf04123f6354f04f211238f04bfc3b0f04123f358f0af0412380bfc32f6380bff88238f210bfc328f53bfc32380bfc3f847f220bfc370bfc32f358f0a0bfc328f,0x5312f8438f53f22127f53f2eb3f53c312f3580c31f2f234f0afd1cd1235401fb22801fd274237fd1cef881b0fd1cef88b0fd126fac1b3fd12612f9b340fac123,0xfad40fac12f9b340fd27512354]
def s56x5:=t16 s56d5
def s56d6:=mD WD WP 209 96 [0xf04bf12354f04b3d00bfb30f7e1b00bf123f638f210bf1239f210b00bfc3b00bf123f358f0a0bf1239fd2760b0012fab7d0012c97f53c3128f53b30c312f84b0,0xb3f220c3127f220b0f2e0c3b30c312f359f0a0c31280c31b9238012fd277801fd1a127f06f0a0128fd1cd1238f700b2f67b2f0a0d3b3f0c0b0f0a01b72801b7,0x2f3580f8812380f88b00fd1431b3f0afd126b3b2f0a0facb2b2f0a0123fad4f0a012f9b34f0a012c954f4701238f81b2]
def s56x6:=t16 s56d6
def s56d7:=mD WD WP 46 68 [0xbf12354d00b30c3b3f060b30d3b301b7b00123f358f0501238f0ab201b9b0012c97]
def s56x7:=t16 s56d7
def s56d8:=mD WD WP 6 6 [74580]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s56L:Lw true s56R s56T 9:=by
  have z:∀ s∈s56Z,SP true s56R s56T s:=zS 16 s56B s1B s1L (zS 0 s56B s7B s7L (zS 1 s56B s20B s20L (zS 2 s56B s12B s12L (zS 16 s56B s9B s9L (zS 24 s56B s4B s4L (zS 2 s56B s53B s53L (zS 0 s56B s54B s54L (zS 12 s56B s0B s0L (zS 0 s56B s31B s31L (zS 20 s56B s0B s0L (zE 2 3 s56B s55B s55L (zE 2 4 s56B s23B s23L (zE 3 4 s56B s23B s23L (zN))))))))))))))
  have tp:TP true s56R s56T s56t:=mTP2 z
  have c:=mDC2 s56B tp 59 65535 16 16 65536 (oL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,65535]) [2,8,32,64,128,1024,2048,8192,16384,32768,2097152,4194304,8388608,67108864,134217728,536870912] [1,4,16,256,512,4096,65536,131072,262144,524288,1048576,16777216,33554432,268435456,1073741824,2147483648] s56C1 s56K1
  have l4:=lSF2 s56d4 0 [] (dH s56P 0 0 []) c (LN0 true s56T 3)
  have n4:4=s56d4.length:=by decide +kernel
  have l5:=lSF2 s56d5 4 s56x4 (dH s56P 60 85 [0xb8107b8b82b4110f0bab8b5f0cc16f0db992b1b5b3621b622f0eb6ba110df30df30e0710107aa23353363]) c l4 n4
  have n5:28=s56d5.length:=by decide +kernel
  have l6:=lSF2 s56d6 28 s56x5 (dH s56P 892 83 [0x20702020e0b80c1011020e0b621ed02202e11e10ba0c91e520120550e020017071010050e090110e0f0fb8009cabb2652c20f10c100c3177192290a90e131e03,0x8990e17f007b67f00c42e1bb4a6522ca66c3c555bd22cbc6b5b5aba009cbbb2b42b152c20b3c900c6137e0311393b133031e030859171755025235020253390,0x11006607e227623d23d322311d4c42e062d53f1131ef002e172e01e136631e5f12d2330c5423b921717b15b1b1a5a260b193e0b252a020110b162b924f01f13d,0x303bd3170102040e1a0022001e00080c70e03001b52f14d4033b9d5b9b9226600c7400cbb1422b1293b5b52b332292e0092233b93b5ccb53b339b3390330e0c6,0x9c810b230b201043cc17179e02906e1022901101710025005e00e12200901100640055390e12552e166564651ed02202e11e1060d61e670112010e164003f020,0x110020cd0f150e1f160177112210530e13113028434480330cd10d73010b3d60e017710e022092230110e03355339013030050e250550550e05ce0e0317a71d,0x817ae1660b19076020110bbb15b1466b1466b1ae1d9aeabb55b1466b146645a6546656e11717c7f030e022076620110e0664ceb3b37322da353e11e03b2db353,0x353351ed2e71e135531e5f17da239cfdc093171739096002290110953913f04f0433113f183cf663e0483536563533dddd33dddb3f193dc35341003503030033,0x6031e00311004040e51771001221366301108b20e1b28b281771322f051a910e0311308843400550330]) c l5 n5
  have n6:45=s56d6.length:=by decide +kernel
  have l7:=lSF2 s56d7 45 s56x6 (dH s56P 815 20 [0x1b47b4721b8c1072e102b42202b42b40b420b0b6b00220bac9404cabb0801010822b0b0b602b0c32b02b002c200c40c50e2c2c2021d075721b0b6b42e05bd54,0x545cb58b2151b282e3522d0252d02b22d0b0b62e1b0b0252b02b225e1b25b25c65b25717e21d2d37ef404e03bad4d53bdf01d62e0384131f028b0c32b02b0224,0xe022b024234d743d8d944f1a34cc3cc421476721447645da645db2e0686161682e252f1b2262242624b0252442e14426256465cf4665664646118787118dc071,0x2121cd10141cd121121e1080be080f050884088f1c02202b00b0242121e002040f0601b710801b7108bfe1015751070550355304400ba525f1d0205503553044,0x443d1bc080101085f074043d10e2530f08ab1af08a5a4a6a41a761a74a6ac4b15b14d7664b14f1e4f1f6264b124b0466b15f07464545bc44665644646e0468,0x616168014707410442024f2004bf64408041be01048f09f21c7c7f0305504664066005504664066004645ce40e266031b3bc77b37bcf221f233bd9292f24f255,0x443d1bf384f261b731b2f278bebc99b3bcb35b33b35b3bcb34b3c59593d895cf9f069493d1545ce4b25453f0a535f281c81c8118711071b210141c81811c8108,0x828f29020b2b20d944f2a01101e00884088f2b088040b21be1e00801b71081de1de1de101167110716131811410f2cc6008626402366301100804040806403f0,0xa0141081e0088141e008]) c l6 n6
  have n7:11=s56d7.length:=by decide +kernel
  have l8:=lSF2 s56d8 11 s56x7 (dH s56P 40 73 [0xc07b07c07c07c07c07c07b77b8b0c1b0b6b0bab0c9b0b7b0cabbc3c4c5b7bebebdb7b7f09]) c l7 n7
  exact lSr2 s56B l8

def s57T:=0x8f8fafa08f8fafa
def s57R:=[0,1,2,3,4]
def s57E:=[(0,0,1),(1,17,19),(2,0,4),(3,20,28),(4,1,17)]
theorem s57B:bOK s57T s57R s57E=true:=by decide +kernel
def s57Z:=[(3425946675,6,[0,2,1,4],false)]
def s57C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s57t:Tb:=(s57C.map (mC true s57Z),[],[[]],[1,3,4,5,6,7,9,11,12,13,14,15,19,20,21,22,23,27],[0,2,8,10,16,17,18,24,25,26,28,29,30,31])
def s57C1:=t16 s57t.cuts
def s57K1:=t16 (s57t.kws.map mK)
def s57P:=[[0]]
def s57d5:=mD WD WP 6 6 [74580]
set_option maxHeartbeats 0 in
theorem s57L:Lw true s57R s57T 6:=by
  have z:∀ s∈s57Z,SP true s57R s57T s:=zE 1 3 s57B s30B s30L (zN)
  have tp:TP true s57R s57T s57t:=mTP2 z
  have c:=mDC2 s57B tp 1 16383 18 14 16384 (oL [72061992352890881,4503874522055680,281492157628480,0x400100040010004]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) [2,8,16,32,64,128,512,2048,4096,8192,16384,32768,524288,1048576,2097152,4194304,8388608,134217728] [1,4,256,1024,65536,131072,262144,16777216,33554432,67108864,268435456,536870912,1073741824,2147483648] s57C1 s57K1
  have l5:=lSF2 s57d5 0 [] (dH s57P 2 3 [233]) c (LN0 true s57T 4)
  exact lSr2 s57B l5

def s58T:=0x2eeeeeea2eeeeeea
def s58R:=[0,1,2,3,4]
def s58E:=[(0,0,1),(1,4,6),(2,2,6),(3,2,10),(4,2,18)]
theorem s58B:bOK s58T s58R s58E=true:=by decide +kernel
def s58Z:=[(4042260480,3,[0,1,3],false),(4026593280,3,[0,1,4],false),(1145324612,5,[2,3,4],false),(4027576335,6,[0,1,2,4],false),(4042264335,6,[0,1,2,3],false),(4278190080,3,[0,1,2],false),(4278190335,6,[0,1,2,3],false)]
def s58C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(2,[(0,0,1)]),(3,[]),(4,[(0,2,3)]),(2,[(1,0,1)]),(2,[(0,0,2)]),(3,[(0,2,3)]),(4,[]),(2,[(1,0,2)]),(2,[(0,1,2)]),(5,[]),(6,[]),(2,[(1,1,2)])]
def s58t:Tb:=(s58C.map (mC true s58Z),[],[[]],[1,3,5,6,7,9,10,11,13,14,15,17,18,19,21,22,23,25,26,27,29],[0,2,4,8,12,16,20,24,28,30,31])
def s58C1:=t16 s58t.cuts
def s58K1:=t16 (s58t.kws.map mK)
def s58P:=[[0,2,1,11,3,7,6,10,14,15,4,9,13,5,8,12],[16,17,18,19,20]]
def s58d5:=mD WD WP 7 11 [136655741780]
def s58x5:=t16 s58d5
def s58d6:=mD WD WP 40 47 [0x1b723540123f35801b923801235c74012c935401235cc4]
def s58x6:=t16 s58d6
def s58d7:=mD WD WP 6 6 [74580]
set_option maxHeartbeats 0 in
theorem s58L:Lw true s58R s58T 8:=by
  have z:∀ s∈s58Z,SP true s58R s58T s:=zS 20 s58B s0B s0L (zS 12 s58B s0B s0L (zS 2 s58B s11B s11L (zE 2 3 s58B s3B s3L (zE 2 4 s58B s3B s3L (zS 24 s58B s0B s0L (zE 3 4 s58B s3B s3L (zN)))))))
  have tp:TP true s58R s58T s58t:=mTP2 z
  have c:=mDC2 s58B tp 15 2047 21 11 2048 (oL [0x80100200400801,0x4008010020040,72092795598278658,1100048760960]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffffff]) [2,8,32,64,128,512,1024,2048,8192,16384,32768,131072,262144,524288,2097152,4194304,8388608,33554432,67108864,134217728,536870912] [1,4,16,256,4096,65536,1048576,16777216,268435456,1073741824,2147483648] s58C1 s58K1
  have l5:=lSF2 s58d5 0 [] (dH s58P 3 3 [32]) c (LN0 true s58T 4)
  have n5:1=s58d5.length:=by decide +kernel
  have l6:=lSF2 s58d6 1 s58x5 (dH s58P 164 57 [0x1224242442214242442200900202a202b2001006606260016002a0e320e4100505055001505e00e09020e1b300b00e021007707270700120e0b00e1202002001,0x313e51313e190b40e022002e00b102100880828080010e520b10020e0]) c l5 n5
  have n6:6=s58d6.length:=by decide +kernel
  have l7:=lSF2 s58d7 6 s58x6 (dH s58P 14 26 [0x1ef019b5aab6b7b0b0b8b9b1b1]) c l6 n6
  exact lSr2 s58B l7

def s59T:=0x8a8f8a808a8f8a8
def s59R:=[0,1,2,3,4]
def s59E:=[(0,2,3),(1,1,3),(2,1,5),(3,4,12),(4,12,28)]
theorem s59B:bOK s59T s59R s59E=true:=by decide +kernel
def s59Z:=[(2852170240,3,[1,2,4],false),(808464432,3,[0,3,4],false)]
def s59C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s59t:Tb:=(s59C.map (mC true s59Z),[],[[]],[3,5,7,11,12,13,14,15,19,21,23,27],[0,1,2,4,6,8,9,10,16,17,18,20,22,24,25,26,28,29,30,31])
def s59C1:=t16 s59t.cuts
def s59K1:=t16 (s59t.kws.map mK)
def s59P:=[[0,1]]
def s59d5:=mD WD WP 6 6 [74580]
set_option maxHeartbeats 0 in
theorem s59L:Lw true s59R s59T 6:=by
  have z:∀ s∈s59Z,SP true s59R s59T s:=zS 9 s59B s0B s0L (zS 4 s59B s0B s0L (zN))
  have tp:TP true s59R s59T s59t:=mTP2 z
  have c:=mDC2 s59B tp 2 1048575 12 20 1048576 (oL [1099512676353,1099512676353,1099512676353,1099512676353]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) [8,32,128,2048,4096,8192,16384,32768,524288,2097152,8388608,134217728] [1,2,4,16,64,256,512,1024,65536,131072,262144,1048576,4194304,16777216,33554432,67108864,268435456,536870912,1073741824,2147483648] s59C1 s59K1
  have l5:=lSF2 s59d5 0 [] (dH s59P 9 10 [503320832]) c (LN0 true s59T 4)
  exact lSr2 s59B l5

def rT:=0x4e0aee00eeaaecec
def rR:=[0,1,2,3,4,5]
def rE:=[(0,4,5),(1,0,2),(2,1,5),(3,18,26),(4,1,17),(5,2,34)]
theorem rB:bOK rT rR rE=true:=by decide +kernel
def rZ:=[(0xffff00000000ffff,8,[1,3,0,2,4],false),(0x2200220022002200,5,[2,4,5],false),(0xf0f0f0f0f0f0f0f0,7,[3,1,0,4,5],false),(0xa0a00000a0a,3,[3,1,5],false),(983055,3,[0,1,4],false),(0xcccccccccccccccc,7,[5,2,4,0,3],true),(0x8888888800000000,3,[3,4,2],false),(0xc0c0c0c0c0c0c0c0,5,[5,4,0,3],true),(0xc0c00000c0c00000,3,[3,0,5],false),(0xc000c000c000c,3,[5,4,0],true),(0xf0f0f0f00000000,4,[0,3,1,4],false),(37529424241186,3,[3,2,5],false),(0xf0f0f0f00f0f0f0f,9,[3,1,0,4,2],false),(0xf0f0f0f0f0f0f0f,7,[0,3,1,4,5],false),(0xf0f00f0ff0f00f0f,9,[3,1,0,2,5],false),(0xff00ff0000ff00ff,9,[1,0,3,2,4],false),(0xc3c3c3c3c3c3c3c3,9,[3,0,4,1,5],false),(0xaaaaaaaa55555555,8,[3,1,0,4,2],false),(0xcccc3333cccc3333,9,[3,0,1,2,5],false),(0xff00ff00ff00ff,7,[0,4,1,2,5],false),(0xf000f00000000000,3,[1,0,4],false),(0xcccccccc33333333,8,[3,0,4,1,2],false),(0xcccc000000000000,3,[3,0,2],false),(0x2222222200000000,3,[3,4,2],false),(0xcc33cc33cc33cc33,7,[1,0,4,2,5],false),(0xf0000000f0000000,3,[1,0,5],false),(0xf00ff00ff00ff00f,9,[1,0,2,4,5],false),(0xaaaa5555aaaa5555,6,[1,3,0,2,5],false),(0xff00ff00ff00ff00,8,[1,0,2,4,5],false),(9570295239278626,3,[4,2,5],false),(0xffffffff00000000,6,[3,1,0,4,2],false),(0xff00000000000000,3,[1,0,2],false)]
def rC:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,2,3),(1,2,1),(3,5,6)]),(1,[(3,1,2),(3,3,0)]),(2,[(3,2,3),(3,5,4)]),(3,[]),(4,[]),(1,[(3,0,1),(3,3,2)]),(0,[(0,2,3),(1,5,0),(3,5,4),(0,2,4)]),(5,[(0,3,1),(3,5,2),(0,3,2)]),(1,[(2,0,1)]),(2,[(3,2,1)]),(1,[(3,0,1),(1,3,2)]),(6,[]),(2,[(1,2,1),(0,2,3)]),(1,[(1,1,2)]),(0,[(0,2,3),(0,2,4)]),(1,[(3,1,2),(1,3,0)]),(2,[(0,2,4),(3,5,1)]),(0,[(2,2,3)]),(0,[(2,2,3),(3,2,1),(3,6,4)]),(7,[(0,2,1)]),(1,[(3,1,2)]),(8,[]),(9,[]),(10,[]),(0,[(3,2,4),(3,5,3)]),(11,[]),(12,[(0,2,4),(3,5,3),(0,2,3)]),(13,[(1,1,3)]),(14,[(0,2,3),(3,5,4),(0,2,4)]),(5,[(0,3,1),(0,3,2)]),(13,[(2,2,3),(3,5,0)]),(5,[(0,3,1),(3,5,2),(3,6,0)]),(5,[(0,3,1),(3,5,2)]),(13,[(3,3,4)]),(15,[(0,1,3),(1,5,0),(3,5,4)]),(1,[(3,0,1)]),(0,[(0,2,3),(1,5,0),(3,5,4)]),(12,[(0,2,4),(1,5,1),(3,5,2)]),(1,[(2,0,2)]),(16,[(0,1,3),(3,5,2),(3,6,4)]),(7,[]),(1,[(3,0,2),(3,3,1)]),(1,[(3,0,2)]),(14,[(0,2,3),(3,5,1)]),(16,[(0,1,3),(2,5,2)]),(12,[(0,2,4),(3,5,1)]),(13,[(1,1,3),(0,0,5)]),(14,[(0,2,3),(0,2,4),(1,6,1)]),(14,[(3,2,3),(1,3,4)]),(2,[(3,2,3)]),(12,[(3,2,3),(3,5,4),(1,3,4)]),(0,[(0,2,3),(3,5,4),(0,2,4)]),(12,[(3,2,3),(3,5,4)]),(17,[(0,2,4),(3,5,3)]),(14,[(0,2,3),(1,3,4)]),(12,[(0,2,4),(0,2,3)]),(12,[(0,2,3),(1,5,1)]),(1,[]),(18,[(0,1,3),(3,2,4),(1,6,5)]),(17,[(0,2,4),(3,5,3),(3,6,2)]),(15,[(0,1,3),(1,4,2),(0,1,6)]),(19,[(0,0,3),(0,0,1)]),(0,[(0,2,3),(0,1,4)]),(0,[(0,2,3),(3,1,4)]),(16,[(0,1,3),(1,2,4),(0,1,6)]),(0,[(2,2,3),(3,2,1)]),(19,[(2,0,3)]),(2,[(0,3,4)]),(2,[(0,2,3),(3,5,0)]),(17,[(0,4,3),(3,5,2)]),(20,[]),(12,[(3,2,0),(3,5,3),(1,6,1)]),(2,[(3,2,0),(3,5,4)]),(17,[(0,2,3),(1,2,1)]),(19,[(1,2,4),(3,1,5)]),(1,[(1,0,1)]),(2,[(0,2,3),(3,5,1)]),(12,[(0,2,3),(1,5,1),(3,5,4)]),(12,[(0,2,3),(1,5,1),(1,5,0)]),(15,[(0,1,4),(1,5,0),(1,5,2)]),(12,[(0,2,3),(1,5,1),(3,5,0)]),(12,[(0,2,3),(3,5,1),(3,5,4)]),(12,[(0,2,3),(3,5,1),(3,5,0)]),(21,[(0,1,2),(3,5,0)]),(1,[(0,1,2)]),(12,[(0,2,3),(3,5,1),(3,3,4)]),(1,[(0,0,1)]),(14,[(0,2,3),(3,5,0)]),(12,[(0,2,3),(3,5,4),(1,5,0)]),(14,[(0,2,3),(3,5,0),(1,3,4)]),(5,[(0,3,2),(0,5,1)]),(1,[(3,1,0),(3,3,2)]),(1,[(0,1,2),(1,1,2)]),(5,[(0,3,2),(1,5,4)]),(14,[(0,2,3),(1,5,0),(1,3,4)]),(0,[(0,2,4),(3,5,2)]),(0,[(3,2,1),(3,5,4)]),(17,[(0,2,3),(3,5,0)]),(5,[(0,3,2),(3,5,4)]),(0,[(2,2,4),(3,2,4)]),(22,[]),(23,[]),(0,[(3,2,4),(1,5,3)]),(5,[(0,3,2)]),(14,[(0,2,3),(3,3,4)]),(0,[(0,2,4),(3,1,4)]),(0,[(0,2,3),(3,2,4)]),(14,[(0,2,4),(1,5,1),(3,5,3)]),(1,[(0,0,2)]),(14,[(0,2,4),(3,5,1),(3,5,3)]),(0,[(2,2,3),(0,2,4)]),(0,[(0,2,4),(1,2,1)]),(12,[(0,2,4),(2,3,4)]),(24,[]),(16,[(3,2,4),(3,5,1),(1,6,0)]),(25,[]),(0,[(0,2,3),(1,2,1)]),(26,[(3,3,4),(3,5,1)]),(12,[(0,2,1),(3,5,3)]),(0,[(0,2,0),(3,5,4)]),(12,[(0,2,1),(3,3,4)]),(15,[(1,1,0),(2,5,3)]),(12,[(1,2,1),(0,5,0)]),(14,[(1,2,1),(0,5,0)]),(15,[(1,1,0),(2,5,4)]),(12,[(1,2,1),(2,5,3)]),(14,[(1,2,1),(2,5,3)]),(15,[(1,1,0),(0,5,2)]),(12,[(1,2,1),(0,5,4)]),(17,[(0,3,2)]),(14,[(1,2,1),(0,5,4)]),(14,[(1,2,1),(2,5,4)]),(16,[(1,2,4),(0,1,5)]),(17,[(3,2,1)]),(0,[(2,0,2)]),(15,[(3,1,0),(3,5,3)]),(18,[(0,1,2),(3,5,0)]),(12,[(3,2,1),(3,5,3)]),(19,[(1,1,4)]),(15,[(3,1,0),(3,5,4)]),(1,[(2,1,2)]),(14,[(3,2,1),(1,1,4)]),(12,[(3,2,1),(3,3,4)]),(15,[(0,1,3),(3,5,0)]),(15,[(0,1,3),(3,5,4)]),(0,[(0,2,3),(3,5,4)]),(13,[(1,3,4)]),(14,[(3,2,3),(3,5,4)]),(0,[(0,2,4)]),(0,[(2,2,4)]),(12,[(0,2,4),(3,5,3)]),(14,[(3,2,3),(3,3,4)]),(2,[(3,2,4)]),(18,[(0,1,3),(3,5,4)]),(14,[(3,2,4),(3,5,3)]),(14,[(0,2,3),(3,5,4)]),(16,[(2,1,3),(0,1,2)]),(14,[(0,2,3),(0,2,4)]),(15,[(0,1,3),(2,1,3)]),(16,[(0,1,2),(3,5,0)]),(16,[(0,1,2),(0,1,4)]),(1,[(1,0,2)]),(14,[(0,2,3),(2,2,4),(1,6,3)]),(15,[(0,1,3),(1,3,4)]),(5,[(0,3,1)]),(13,[(2,2,3)]),(26,[(0,1,2),(1,3,4),(0,1,6)]),(14,[(0,2,3),(1,3,4),(0,2,6)]),(1,[(2,1,2),(1,3,0)]),(26,[(0,1,2),(2,3,4),(1,6,5)]),(14,[(0,2,3),(3,3,4),(1,6,5)]),(16,[(3,2,4),(3,5,1)]),(14,[(3,3,4),(3,5,2)]),(14,[(0,2,3),(1,5,1)]),(16,[(0,1,3),(3,5,2)]),(12,[(0,2,4),(1,5,1)]),(15,[(0,1,3),(1,5,0)]),(19,[(0,0,3)]),(0,[(0,2,3)]),(15,[(0,1,3),(1,5,4)]),(0,[(0,2,3),(2,2,4)]),(2,[]),(12,[(0,2,4),(2,2,4)]),(14,[(0,2,3),(1,5,4)]),(17,[(0,2,4),(3,3,2)]),(1,[(3,0,2),(1,3,1)]),(17,[(0,4,2)]),(15,[(0,1,3),(0,1,4)]),(18,[(0,1,3),(3,2,4)]),(12,[(0,2,4),(2,2,3)]),(17,[(2,2,4)]),(15,[(0,1,3),(2,1,4)]),(2,[(0,2,3)]),(12,[(1,2,3),(3,4,5)]),(14,[(1,2,4),(3,3,5)]),(15,[(2,1,3),(0,3,4)]),(12,[(2,2,4),(3,3,4)]),(14,[(2,2,3),(0,2,4)]),(15,[(2,1,3),(1,5,4)]),(14,[(2,2,3),(2,2,4)]),(14,[(1,2,3),(2,5,4)]),(12,[(1,2,4),(3,3,4)]),(15,[(2,1,3),(3,5,4)]),(15,[(2,1,3),(0,1,4)]),(17,[(2,2,4),(3,3,2)]),(15,[(2,1,3),(0,2,4)]),(15,[(2,1,3),(2,2,4)]),(0,[(2,2,3),(2,2,4)]),(1,[(2,1,2),(3,3,0)]),(15,[(2,1,3),(3,4,2),(1,6,5)]),(15,[(3,1,3),(3,5,4)]),(19,[(1,3,1),(0,0,5)]),(2,[(0,2,0)]),(14,[(0,2,0),(0,2,3)]),(0,[(0,2,1)]),(14,[(3,2,0),(1,5,3)]),(12,[(3,2,0),(1,5,3)]),(19,[(1,2,1)]),(12,[(3,2,0),(3,5,3)]),(2,[(3,2,0),(3,5,3)]),(19,[(1,3,1)]),(14,[(3,2,0),(3,5,3)]),(16,[(3,1,0),(3,5,2)]),(18,[(3,1,0),(3,5,2)]),(14,[(3,2,0),(3,5,4)]),(12,[(3,2,0),(3,5,4)]),(19,[(1,2,4)]),(14,[(3,2,0),(3,5,4),(1,6,1)]),(16,[(3,1,0),(3,5,4)]),(18,[(3,1,0),(3,5,4)]),(2,[(3,2,0)]),(19,[(2,0,1)]),(18,[(0,1,4),(3,5,2)]),(18,[(0,1,2),(3,5,4)]),(21,[]),(15,[(0,1,4),(1,5,0)]),(18,[(2,1,4),(3,5,2)]),(18,[(3,2,4),(3,5,1)]),(19,[(0,0,1),(3,5,2)]),(12,[(0,2,3),(3,5,1)]),(15,[(0,1,4),(3,5,0)]),(0,[(0,2,4),(3,5,0)]),(16,[(0,1,2),(1,5,0)]),(12,[(0,2,3),(3,5,4)]),(18,[(0,1,2),(1,5,0)]),(14,[(0,2,3),(1,5,0)]),(12,[(0,2,3),(1,5,0)]),(15,[(0,1,4),(1,5,2)]),(19,[(0,0,1)]),(12,[(0,2,3),(3,5,0)]),(19,[(2,0,4)]),(19,[(2,1,4)]),(17,[(3,3,2)]),(0,[(3,2,4)]),(12,[(0,2,3),(2,3,4)]),(12,[(3,3,4),(3,5,2)]),(12,[(3,2,4),(3,5,3)]),(27,[]),(18,[(2,1,4),(1,5,2)]),(18,[(0,3,0),(3,5,4)]),(18,[(0,0,2),(3,5,4)]),(28,[(0,3,4),(1,3,4)]),(14,[(0,2,3),(1,3,4),(3,5,6)]),(15,[(1,1,4),(3,3,5)]),(14,[(1,3,4),(0,2,5)]),(12,[(2,2,3),(1,4,3)]),(12,[(2,2,3),(2,3,4)]),(0,[(0,1,4)]),(15,[(3,1,4),(3,5,3)]),(15,[(3,1,4),(3,5,2)]),(18,[(3,1,2),(3,5,4)]),(17,[(1,3,2)]),(5,[(3,3,2)]),(2,[(0,2,4)]),(14,[(0,2,4),(1,5,1)]),(18,[(0,1,4),(1,5,2)]),(15,[(0,1,2),(1,5,0)]),(14,[(0,2,4),(3,5,1)]),(15,[(0,1,2),(3,5,0)]),(14,[(0,2,4),(3,5,3)]),(14,[(0,2,4),(0,5,0)]),(14,[(0,2,4),(3,3,4)]),(15,[(0,3,4),(2,1,5)]),(15,[(1,3,4),(0,1,5)]),(15,[(3,1,2),(3,5,3)]),(0,[(0,3,4)]),(15,[(3,1,2),(3,5,4)]),(12,[(3,2,4),(3,5,3),(1,3,4)]),(2,[(3,2,4),(3,5,3)]),(18,[(3,1,4),(3,5,2)]),(13,[(0,0,2)]),(16,[(3,2,4),(3,5,3)]),(17,[(0,4,3)]),(16,[(2,2,4),(3,5,3)]),(12,[(0,1,0),(3,5,3)]),(14,[(0,1,0),(3,5,3)]),(12,[(0,1,0),(3,5,4)]),(14,[(1,1,3),(0,2,5)]),(14,[(1,1,4),(0,2,5)]),(15,[(3,4,2),(3,5,1)]),(14,[(3,1,4),(3,5,2)]),(14,[(2,2,3),(0,5,4)]),(5,[(0,1,2)]),(5,[(0,1,0)]),(14,[(0,2,3),(2,5,4)]),(12,[(1,3,4),(0,2,5)]),(12,[(2,2,4),(3,5,3)]),(12,[(2,3,4),(3,5,2)]),(14,[(2,0,3),(3,5,2)]),(12,[(1,3,4),(3,0,5)]),(0,[(3,3,4)]),(16,[(2,0,2),(3,5,1)]),(29,[]),(12,[(2,0,3),(3,5,2)]),(0,[(3,1,4)]),(17,[(1,3,2),(3,0,5)]),(0,[(0,2,0)]),(0,[(3,2,1)]),(0,[(1,1,2)]),(0,[]),(18,[(1,2,4)]),(18,[(3,2,4)]),(14,[(0,2,1),(3,5,4)]),(12,[(0,2,1)]),(18,[(0,3,4)]),(14,[(0,2,1)]),(18,[(0,2,4)]),(15,[(0,1,0)]),(5,[]),(30,[]),(18,[(2,2,4)]),(28,[(0,2,3)]),(18,[(0,3,2)]),(28,[(0,2,4)]),(16,[(0,2,4)]),(28,[(0,3,4)]),(16,[(1,2,4)]),(28,[(1,3,4)]),(15,[(1,1,0)]),(12,[(1,2,1)]),(16,[(2,2,4)]),(28,[(2,3,4)]),(14,[(1,2,1)]),(16,[(3,2,4)]),(28,[(3,3,4)]),(15,[(2,1,0)]),(12,[(2,2,1)]),(14,[(2,2,1)]),(13,[]),(18,[(0,1,2)]),(19,[]),(14,[(3,2,1),(3,5,4)]),(15,[(3,1,0)]),(14,[(3,2,1)]),(12,[(3,2,1)]),(14,[(3,2,3)]),(12,[(3,2,4)]),(14,[(0,2,3)]),(12,[(0,2,4)]),(16,[(2,1,3)]),(14,[(2,2,3)]),(12,[(2,2,4)]),(16,[(0,1,2)]),(12,[(0,2,3)]),(18,[(0,1,3)]),(16,[(2,1,2)]),(16,[(0,1,4)]),(14,[(0,2,4)]),(15,[(0,1,3)]),(16,[(2,1,4)]),(14,[(0,2,3),(2,2,4)]),(16,[(0,0,2)]),(14,[(0,0,3)]),(16,[(2,0,2)]),(14,[(2,0,3)]),(14,[(0,2,3),(2,0,3)]),(16,[(0,0,4)]),(14,[(0,0,4)]),(14,[(0,2,3),(0,0,4)]),(14,[(0,3,4)]),(26,[(0,1,2),(1,3,4)]),(26,[(0,1,2),(2,3,4)]),(14,[(3,3,4)]),(16,[(0,1,3)]),(14,[(1,3,4)]),(12,[(1,3,4)]),(15,[(1,1,3)]),(14,[(2,3,4)]),(12,[(3,3,4)]),(14,[(1,2,3)]),(31,[]),(17,[]),(15,[(2,1,3)]),(14,[(2,2,4)]),(12,[(2,2,4),(2,0,3)]),(14,[(2,2,3),(0,0,4)]),(12,[(2,2,4),(1,3,4)]),(18,[(2,1,3)]),(12,[(1,2,4)]),(15,[(3,1,3)]),(14,[(0,2,0)]),(12,[(0,2,0),(1,4,3)]),(12,[(0,2,0)]),(15,[(0,3,4)]),(15,[(1,3,4)]),(15,[(0,3,2)]),(26,[(0,3,4)]),(15,[(0,4,2)]),(26,[(1,3,4)]),(14,[(3,2,0)]),(12,[(3,2,0)]),(26,[(2,3,4)]),(26,[(3,3,4)]),(15,[(3,4,2)]),(18,[(2,1,2)]),(26,[(0,1,3),(1,5,0)]),(15,[(0,1,4)]),(18,[(0,1,4)]),(18,[(2,1,4)]),(18,[(0,3,0)]),(28,[(1,2,3)]),(28,[(1,2,4)]),(18,[(0,0,2)]),(18,[(2,0,2)]),(18,[(0,0,4)]),(26,[(0,1,3),(1,3,4)]),(12,[(0,2,3),(1,4,3)]),(26,[(0,1,3),(2,3,4)]),(15,[(1,1,4)]),(12,[(1,2,3)]),(14,[(1,2,3),(0,5,4)]),(12,[(2,2,3)]),(0,[(1,2,4)]),(15,[(2,1,4)]),(26,[(2,1,3),(2,3,4)]),(12,[(3,2,3),(1,5,4)]),(14,[(3,2,3),(1,5,4)]),(15,[(3,1,4)]),(12,[(3,2,3)]),(17,[(1,2,1)]),(26,[(0,1,4),(3,5,3)]),(15,[(0,1,2)]),(12,[(0,2,4),(1,3,4)]),(26,[(0,1,4),(1,3,4)]),(14,[(0,2,4),(1,3,4)]),(18,[(0,1,4),(3,2,4)]),(12,[(0,3,4)]),(14,[(1,2,4)]),(12,[(1,2,4),(0,3,5)]),(14,[(2,2,4),(1,5,3)]),(26,[(2,1,4),(3,5,3)]),(14,[(2,2,4),(3,5,3)]),(15,[(1,0,3)]),(15,[(1,0,4)]),(15,[(3,0,2)]),(26,[(2,1,4),(3,3,4)]),(14,[(2,2,4),(3,3,4)]),(14,[(3,2,4),(1,5,3)]),(12,[(3,2,4),(1,5,3)]),(15,[(3,1,2)]),(14,[(3,2,4)]),(12,[(2,3,4)]),(15,[(0,0,3)]),(14,[(2,1,3)]),(12,[(0,0,4)]),(18,[(3,0,2)]),(14,[(0,1,0),(3,5,4)]),(14,[(0,1,0)]),(12,[(0,1,0)]),(12,[(3,1,0)]),(14,[(3,1,0)]),(12,[(0,1,3),(3,5,4)]),(0,[(3,0,4)]),(18,[(3,2,3)]),(15,[(0,0,4)]),(14,[(0,1,3)]),(12,[(0,1,3)]),(12,[(1,1,3)]),(14,[(1,1,3)]),(0,[(2,0,4)]),(12,[(0,1,4),(3,5,3)]),(12,[(3,1,4)]),(15,[(0,0,2)]),(14,[(0,1,4)]),(12,[(0,1,4)]),(18,[(3,1,2)]),(12,[(2,1,4)]),(14,[(1,1,4)]),(12,[(2,1,4),(3,5,3)]),(14,[(2,1,4)]),(14,[(3,1,4)]),(28,[(2,2,3)]),(0,[(2,3,4)]),(15,[(3,2,3)]),(12,[(0,0,3),(3,5,4)]),(12,[(0,0,3)]),(14,[(2,0,3),(3,5,4)]),(12,[(2,0,3),(3,5,4)]),(12,[(2,0,3)]),(14,[(0,0,4),(1,5,3)]),(14,[(0,0,4),(3,5,3)]),(26,[(0,3,4),(2,1,5)]),(12,[(0,3,4),(2,2,5)]),(26,[(1,3,4),(0,1,5)]),(26,[(2,3,4),(3,5,1)]),(18,[]),(16,[]),(28,[]),(14,[]),(12,[]),(26,[(0,1,2)]),(26,[]),(15,[]),(26,[(0,1,3)]),(26,[(2,1,3)]),(26,[(0,1,4)]),(26,[(2,1,4)]),(18,[(1,3,2)]),(18,[(1,3,4)])]
def rt:Tb:=(rC.map (mC true rZ),[],[[]],[2,3,5,6,7,10,11,13,14,15,17,19,21,23,25,26,27,29,30,31,41,42,43,45,46,47,49,51,57,58,59,62],[0,1,4,8,9,12,16,18,20,22,24,28,32,33,34,35,36,37,38,39,40,44,48,50,52,53,54,55,56,60,61,63])
def rC1:=t16 rt.cuts
def rK1:=t16 (rt.kws.map mK)
def rP:=[[3,4,11,8,1,57,21,20,2,25,9,40,13,22,70,23],[27,17,100,66,19,181,348,84,319,115,329,75,15,101,129,148],[108,42,103,328,350,14,140,164,33,35,178,5,67,192,10,86],[390,234,177,248,146,391,38,138,0,68,149,252,55,273,320,358],[360,32,76,253,357,161,45,325,16,335,43,49,54,1328,323,12],[29,507,157,337,186,190,349,52,327,361,48,344,509,95,250,388],[546,31,143,152,165,220,331,505,65,97,182,212,314,367,508,533],[136,147,153,172,1324,326,333,355,356,363,389,544,609,87,92,738],[739,151,187,231,271,341,387,523,545,543,602,603,660,661,150,154],[196,197,905,1029,1325,379,382,526,535,547,548,557,558,579,604,607],[624,659,695,904,943,267,368,521,529,542,530,26,28,30,541,550],[568,570,571,581,583,598,50,613,615,631,632,69,680,684,686,688],[144,155,605,810,214,1028,277,290,312,321,392,1600,522,525,527,7],[540,536,549,551,577,580,588,596,606,614,641,642,668,679,685,687],[697,714,715,721,722,723,730,749,689,767,218,942,996,239,249,251],[256,1171,1172,285,310,377,385,416,420,512,534,532,555,556,559,560],[561,563,573,582,587,594,599,616,617,618,621]]
def rd4:=mD WD WP 169 73 [0xfd2781564cdfd1271354f5abbf68c27bbf26c23f274fd1570b3f5acd0c254bbcdf26c234cdcbc2354cdf26b3bbf26c2364fd279a13f274f4401564ddf3fca37,0xf71f720ca7f1c012fd1284f1cfd1cfb1134f1cf3fb3fd27a01564fd1d0b20fd1581f697f71f3fb117fd1d0016b64fd159d73564f1cfd1cfb5134fd27b01564f4,0x40fd129b0f4401fd15a7f44bb017f4401fd15b54f4401fd12a64f440f0717f44015fd15c4]
def rx4:=t16 rd4
def rd5_0:=mD WD WP 369 16 [0xf1ff0fc01364f1ff03c0128fd27cc01358dc0fd15db0fd1d101fd1d27fd15e0135f274cd0135fd1d34bbfd127135f274fd15701238f5acd01254f24cd0138fd2,0x7db2fd27e013564bb013fb48f24b8bb0134bb01fb5364f24f0d01354fd12bf4ea3564f4acd01354fd1d4b2fd1d5013564bb013fd12c8f4ab8bb0134bb01fd12d,0x364f4af0d01354fb60c235f274fb6cd0c2354cd0c235f274bbf68c23564bbf68c235f274f30bb0c238c4b2bb0c2fb758f5abb0c27f30bbcd0c234f9f0c23564c,0x5cd0c2354f4ab2cd0c235b64f9fcd0c2354fd1d4b2f30b2fb8bb0c2364babb0c28bbb1b5c237fd12ebb0b0fd1d6bb0358fd15f0c2b0bb0c23f188c5b8bb0c234,0xfd1d7bbc23564bbf26b3f30bbfd1d8c238f30bbf26b0bbf260b0bbf26b0fd1d50c2357bb0c23fd12c8f4ab8bb0c234fd160bb0c2364bbcbc2358bbc00c238bb0,0xfd12db0fb8df0358]
def rd5_1:=mD WD WP 368 10 [0xdfb1b5c2354dff26c23564fb8af26b0af26c2b0fb90b3c5f0d0c2354fb6f26c23564f4af0d0c2354fd1610c23564af73b3afae136b64c6afae1364acb13fa08f,0x550b3afd162cb138afd163cb1354fd164035f1d64fd0d601358cd0135fba4acdf681354f5abbaf6818fd157a013f274f5aacd0154f5aaf687acdcb137f9ff0d0,0xb0bbab1ce364afd27f1358afd12ffd280b0fd281afd12fb0baacb17baab1ce7baab1b51b64fd164ab13564f74b2f4bab1b5134ab1fd1303564fb9cd01354cdfd,0xd6b3fd282b2af73fd1d93564f09acb1be54fd283acb3564ab1f89b0f01cd01354cd01fd1da7f0dfd12713564f01f03017b4f250ce7f75b50ce354f76f10f8a2,0x70f10f8afd2847d7f10f8a27fd285c013564f01c0f101354fd1db0356cf4fd1310ca3564f20ca2d87badd0ca280f07f38b0f8b0ca258ba0ca2f188f1b0caf323,609093351063]
def rd5_2:=mD WD WP 396 64 [0xddf720ca364f8cdd0ca28d4fd1310358fbbd4b3fd1650156cf4fd1650126b64fd13101d8564fd1dc012d88bbb1f201380fa112d8b64f1c012d864f1c012d8b64,0xd5012fd1288f4f01d868dd012fd128640f07f3812f164fd166bab112b64f8bc801254f74ba02564f8bb1012b64f8b01258b8f8b01254f1cb1012f084f09f1cb1,0x124f1cb101fd1dd34fd286f1cb10124fd1deb2f1c012f0854f09f1c0128f3fb1136b64f3fb1f1b1364fd28701f32354c6c8f3fb1134f1cb101f328f1c01f323,0x54f740fd2883564f740fd289b0fd28af74027fd1df01fd1e07f11fd167b1138f09fa2b10124f8c01f69564ddf3f137f71f72017f71b101f698b101f693fd0b64,0xddf3fb11364f71f72b1018f8c01f696b64ddf3f137f71f72017f71d50128fd28bc013564fd159035c78fd1680ce358f45d7b3fd1690fd28cb0f1c0ce2354c0ce,0x2f56564f12fd168037f8df12b3dfd7b51354f1cb501fd1dd34fd1def1cb50124]
def rd5_3:=mD WD WP 232 76 [0xb501fd15d354d7b5123fbc4fd132f0301564b8f28f2d1354f8df770b0fd13301fbd564fd167f76137fd1e1fd133017f01fd134b3fd28d0137f440127f8efd16a,0xc037f8efd134c017f8ebbc0138bbc00fd1297f0f0fd129f5658f01fd16a037f0f01f56fd15a8bbf0f01f568f44c00158f44f0fb3f44b3f8ef03c0b3f8ef030b0,0xf3fc01fd16b7f3fc0135f504f0f01fd16b564f01f03015f504f01f0301fd15b54f0f01f56564f3fc0b3f440137f010f381354f01f4401564f03b2f01f0301fd1,0x2a8f01f030f0718f01f03015fd15c4f01f030f38154f01f2501564fd28ec0137fd28ff03c017]
def rd5:=((rd5_0++rd5_1)++(rd5_2++rd5_3))
def rx5:=t16 rd5
def rd6_0:=mD WD WP 408 25 [0xfbbd2013564f8db2fd1e2b11236b64f1fbab11264bab11f1926b64f1fc8b112364b11fd1e37fd29001358fd291b2c01f8f27f1fcb1238f1fc0b301f512fd2925,0x401fd293f5138f0fc01f193564f03c01f1928dbbab1126b64dbf4fb113564dbf0fc0b0dbf03c01280fd2941380fd295b3fd16c01256fd1e44fd16c0f5b126b64,0xf39dc0d13564f24dc0b97dc0235fb49f24b8dc02354dc02fb53564fbe0235f029fd1e5dc02359f11dc0fbd7f11dc0fd1357fbbdc017fd2960127fbe01fd1d27f,0xbe0fd29717fd1d1fbe0128fbf01235f274cdb2bb0135f27cf4bb0135f27fd1d34c4bb0123f274bb012fb759f5abb0128cd0135c764bbcd0135cf4cd0135c74bb,0xcd01fd1e6354b4cd013564c5cd012354cd01d13564cd01235f0e4cd0135cf4cd01235b64f9fcd012354cd01fd1e77cd01fd1e68b4cd017cd01d17b8b4bb01364,0xbabb0129bbb10136cf4bcbbb3]
def rd6_1:=mD WD WP 374 66 [0xbb0ce23564fd15f01b0bb0123f189c5b8bb01234f24bb013564b8bb01d139fd1e8012359f11bb01239bbfd15e01359b2f5cbbb2c4bb013c79b8b2bbc001239df,0x135f789dfb50135c74f31df013564fd298b3c5df0135c74b4baa1564b4ab1136b64b4ab51359c5b8b4a1354b4f4b013564b4acbb0b4f0d0b0b4ac0b0a1fd16d,0x7ab1ce2b0ab1b5123b64f4bb1012364bcf4bb3f4bb5012354a013f18c764c5f0d012354f31af2613564b2a0135fb48f24b8a01354fd1e9a013564f0d01d17a01,0xfb57fd0d60127fd1eab2afd16eb3fc00135c79f4bb2acbb3f0d0b3afa301359fd1610127af73b3acbf89b0f4eacbb0fd12bacb17cd01c27cd01c2354f4abb013,0x564b8bb01c239f30df01359f30af26b0a0135fd12c9f4ab8a01354fd160a013564]
def rd6_2:=mD WD WP 368 95 [0xf0d01c23564a01fd12d7bbfb60c27bbfbfb3fd16fb3bb0c2356f274bb0c2359bbcd0c23564bbcd0c2354cd0c23564cd0c2354bbb10c2364bcbbb3bbb50c2358c,0x5bbb3bb0fd170b0bb0fd171c239f30bb0c2358f30bb0c239bb0fd136c2358f4abb0b0bb0c2c939c4bb0c2358c4bb0c239bb0c2d6358bb0c23be9bb0c2356b64b,0x8bb0c23564b8bb0c239fd1720c2358dfb1b2bcdfb3dfb50c2354c5dfb3df0fd171c23564f30df0b0df0fd136c2354f4adf0b0b4b1c23564fb8a0b3fb8a07baa0,0xc27ab1b5c237f30ab10c239fd12ea0c2359bcf30a0c239fd1d6a0359a0c235f188c5b8a0c2354fd1d7ac23564a0c235fd2998f30a0fd170359f30fb60c27f30a,0xfd1d8b0f30af26b0af260b0af26b0a0c235fd12c8f4ab8a0c2354fc00c23564a0c235f528fd160a0c2359f4bb3acbb3]
def rd6_3:=mD WD WP 391 88 [0xf550c23564f0db2ac0b2a0fd12db0f2cacb7f2cf550b0f2cf0db3afae135fa08afae1359a013fa06b64c6a013fa064afd1620136b64afd16301359afd29a0135,0x64f80acbb0fd29ba0b0f80f55b3bcdf013f1d9dfb50135f1d4c5dfb3a0ce35f1d64a013f188a0135fd29c9c5b8a013f1d4fd1730135f1d64f11a0138fd29da01,0x359fc00135f1d9c4bb0138a0135fd29e9f4b0135f1d9acbb3f0d0b3b8bb0138ac0b3bb01356fba4afd127135f1d64fbfa0135f274acdb3bb0135f27f904bbaf6,0x813564bb0135f27fba4bbaf68135f274c4bba0139bba01fb759f5abba018a01d638ab10139bcab3af681358f91ab3c4a0b3a01fb77a01fb78f5aa017cd0135f1,0xd64bbf0d01359bbcd0135f904cd0135f1d4bbcdf0d01354cd0135f904f9fa013564c5acd01354acd0135f0e4]
def rd6_4:=mD WD WP 398 89 [0xacd0135b64cdf0d01354f9facdb3acd01fd1e78bbb10136f904bcbbb3fd1ebbb013564babba019bbab1b5138bba0ce359fd15fa017bba013f189c5b8bba0134a,0xfd1e8013564f11bba0139bb0fd1741359a013fd29f8bb013fd1758bbacb138bbac00139ab1013fbc9bcab3afd12f01359afd12fb0ab50135fbc4dfab1b51354b,0xcab1136b64baa0ca564c8a0ca37ab1b5b0baa0156f164baab1b51564baab1016b64baa0158ab1b5135f164ab1cb13564c8ab1b51354ab1b5ce3564ab1b0ab113,0x5f3a8ab1b5135b64ab1b5139f4bab101364f55b3f0db101358bcac0b0bca0fd1307f92ab117bcacbb0bcf4ba0139bcf55b0bcf0d01358fd164a07fd2a0a01b0f,0x4bab501354f0db3f0f0135f1864fb9a01359fb90135f189fb901359c5f0db2c5af0d01354c5b3f0d0135f0264]
def rd6_5:=mD WD WP 347 96 [0xfd2a1013564f0d01356f0e4f11fd0d6013564ab2b2f11fd1ecb2fd1eaab3afd16eb0acb1c9b0c4acb17c4f550b0fd161ab3af73135f529af731359acb1d6b0f5,0x50b3acb13be8acb13be5b64a01f087f09a017acb1f083564acb1f088f09acb17acbf8937f4eacbb0afd1edcb1b0f91a1f088fd2a2f550137f01f0db3f0d01fd1,0xda7f0d01356fba4f03ac001564fd2a30138fd2a4b2b4f450ceb0b4f39b501354c5b4f39b0b4fd1ee13564b4fd1760b3fd1ef01f237b4fd2a517b4fd2a60b3fd2,0xa7b4b3fd17701f237fd13701356f504fd17801f23364ab51f23358b4fd137b501354c5b4fd137b0b40135fd2a864b4b50cef5d354b4ba0ca564b4c80ca37b4ba,0x156f164b4bac801564b4bab1016b64b4ba0158b8b4ba01564c8fd1f00138b2f01c8b2fc1b10139bcfc1b3b4d50ce358]
def rd6_6:=mD WD WP 398 21 [0xb8b4b50ce354b40ce3be564f40b4b5138b4f25b5018b4c0b5138fd2a90b0f75b5b2f75b501354c5f75013564c5f7501354fd2aa013564fd2abb2b4013fd2ac7c,0x4fc10138f7501d67b4f03c0018dad7fd138238dad71c17f8dda017f01dac0b0fd2ad0b0fd2aeb2d7123f3b8c0b20123f3bfd2af401fd2b03f3b640fd1f12b0fc,0x20fd10d2358b80f07fd10d239fc2b2fd2b10f0718d7f10123580f10fd2b2f8a2354fd2b30f10b00f10f8a235c740f10fd1f12354fd2b40f1017d7f10127f01f3,0x7c013564bcba0126b64bcb1b51239bcd4b12369bcbab1128bcddb112364fd1db02359fd1390ca27fd13a0ca237f3e0ca356cf40fa1ca23564ba0ca28fd1f20ca,0x2370ca2d856f164c80ca2d8564b10ca2d86b640ca2d856cf40ca2d856b64b80ca2d8564ba0ca256f164bac80ca2564bab10ca26b640f38ca23564baf410ca28b,0xa0f07ca29ba0ca256fc34]
def rd6_7:=mD WD WP 412 4 [0xba0f38ca2564bab50b0c5bab3ba0ca256cf4ba0ca256b64b8ba0ca2564fd2b50238f250ca27c80ca2370ca23f799c00ca2358c80caf327c8f4f0ca7b2c8f1b0c,0xa238c8b50ca2354c5c8b3fc4ca23564b10ca23f188fc50ca2359b1f20b30ca23fd1798b10ca23f529dd0ca2359ddb10ca239ddb3d4fd1390258d4fd13a0237d4,0xf3e0356cf4d40fa123564d4ba0256f164d4bac802564d4bab1026b64d4ba02fd1f3564d4ba0256fc34d4ba0f382564d4ba0256cf4d4ba0256b64b8d4ba02564d,0x4f25b0d4c80f3237d4c8f4f07d4b3d4fc502b0d4b1f20b0f39d40b0d40b9356cf4f5cd4023564fd139b10126b64fd13a012d8564fd1650128f3e01d856cf4f3e,0x12d86b64fd131b1013564f3eb1f20b0fd1dcb101239ba012f6a6b64dd012f6a3640fa112d859b10fa1123b64f66012d869ba01256f164bab10126b64fd1f401,9572]
def rd6_8:=mD WD WP 427 35 [0xd5012d86b64d5012d89c801f32d8564c8f4f017b2c8012d86b64c6c8012d864fc5012d859b1f20b3dd012d86b64b1012fd12880f381235f164b10f38123b64ba,0xfd2b6b112564b10f07f38129ba0f07126f164bab10126fd17a4ba0125fc3f164bab1012fc3b64ba0f38125f164fd166bab112564bab10fd2b77bab10f3812b64,0xbab50125f164bacb012564bafd1f4b3bac0b3baf4f018c5bac801254bafc412564bab10ceb0bab1012f3a9bab1b5012b64f8bb1012564bab1012f189c5bab101,0x2b64fd13bba012564f31bab10129b10fd1f51259bafa40b0f11bab10129ba0fd17b1259bab1012f6b9bab1f201259badd0b0f8cb10126b64b10fd158b0baddb1,0x1264badd0126b64bafd2b8b101264ba0fd1f61259ba0ce7ba0125f3a8bab50125b64f8b012564ba0125f188c5ba0125b64c5b8ba01254f31ba012564f24b20f,0xd1f5b0f11ba0b3ba0125f6b9ba012c76b64]
def rd6_9:=mD WD WP 427 55 [0xf33ba012640fd1581256b64f40b11239f2501256f164f25b10126b64f1cb1012364f1cb10123b64f1cb101234ddd50123b64d5b1012f089f09d5b101290fd17c,0x2fd1f7564f250fd17c27fd17df250b0fd2b901237d5012f085b64f09d50128b101f32369b1f1b01f32364f93c801f32354c8f3fb113564c6c8b101f3234f4fb1,0x136b64fc4c8123564c8f1cb101234c001f323564f4fc0017f1b01f327f1b01f3239c5c801f32354c6b2f4ff1b01364f8ec801358c5c8f4f01354fd2ba012356,0x4c801c1d1354f24c80128f74b5023564f74b1b3f74b3b101fd17e3f188fd132b1017fd13b01c1359f31b101c139fd2bb012359fa401fd1e07fa4fd2bc017fd1d,0xffa40128f11b101fbd39f11b101fd1358fd17fb10128b1f201b9359fbbb1017dd0123c79fa2b101239dd01c123b64fa2b1017b101c12f089f09b101c129b1f20,0xfd1f823564fd1f9b1f20b0b1012f08beb64f09b10128dd012f08564]
def rd6_10:=mD WD WP 382 7 [0xdd01f693564ddf72017f8cdd0128ddb1012f089ddb101f6939ddf72b1018f8cddb10129dd01f6936b64ddf72017f8cdd0128f71b2f57dd012364f09b101f6c29,0xf09f57b1018fd2bd01359f0fc0135f2b8f03c0127bcf0fc01359bcf03c0128bcf4ecb238bcfa201239bcf09cb129fd2be01358f250f421254f29f201b93564fb,0xbf29017f280ce27fd1590b0fd1fa0ceb3f450ce35c79f450ce235b640fd1fbce23564fd1fc0b30fd1fdb3fd1690b3fd1690b0f250ce27fd180d5b2d50ce235b6,0x4c00ce23564c0b3fc60ceb0b8f1e0ce2354fd181b50fd1822564b8fd180b50ce254f76b5ce23564b50cefd2bf7d7b5ce27f1a0b3f33b20ce235f584f5e0ce235,0x64f12f45035c79f12f450235b64f12f2502564f12fc6037f12d7b52b0f120c135c79f120c1235b64fd2c00123564fd168b5017f45d7b5b0fd2c1b5012354f40b,85080932]
def rd6_11:=mD WD WP 417 59 [0xf250125f3a64f25b50125b64f1cb5012354f1cb501234f01c0b513564c0b512f568fd1fe01fd183380f421fd183354fc60f4217fd18401b93564b8fd18401235,0x4f39b501d18f24b501b98b501235fb44b5012fb5354fd17fb50128fd2c2b2d7b5fd13823564fd185d7b5b0d7b51235fd1ff4fc7d7b512354d7b51c13564d7b51,0x235b64b8d7b512354f8db5013564f09b501f6c254f09f57b5018f030125f1864c001fd17e359fd132c0017d70123f189f3f01358c5fc7012354fd2c3013564d7,0x123f7a8f25f1b0128fd2c4f2d01258f36f2d138f39f2d0b3f28f2db0b8f2d01c1354fd2c50123564f24f36017fd17601d1701fd15d7f31f2801b0b8f2801d135,0x401fd2c63564f2601c1b0f24c0012354fd2c70123564fd2c8b2f7701c135c74f8d0c313564fd20001c12354fd2c9f7b012564f7601fbd38f7601fd1357f11fd1,0x330128fd1ecf760138fd1e1b2fd133f760128f11fd1670138f1ac001239]
def rd6_12:=mD WD WP 360 45 [0xfd2ca013564f36f20b2f36f20b0fc70fd1382b0fd185fc70b0d70123fa09d70123fbc9fd2cb01359f28d7b3b8f8d01354f33f41012364f4e0c1235b64f09cb01,0xc1254f09fa2018fd2cc0123564fa301b97f3efa3017fa3012fd2cd8fd2cefa30128f410fd2cf238f41f5f1b0f730fd1d9b0f09cb012be540f892f08564f090f8,0x927f4e0f6c237f57f4e0b0f4e02f088f4efd2010237fd12bf4eb301fd202f088fd20301b0fd204fd2050137fd2d0c0b3c001fd2d128fd134c0017f0f01fd1863,0x8f01f0f017f0f012f568f8ef0fc0138f0fc00fd1297fd16af0fc007f0fc001fd2d28fd134f0fc0018f0fc0013fd15a9bbf0fc00139f0fc001f5659f0fb3f03f0,0xfc0017f03f0fb0f03012fd1867f01fd1870138f01f030128f01f3fc0138f01c001fd16b8f01c001fd2d38f01c00135f504f01c001fd15b354f01fd206013564f,0x1c001f568f01b3f01f03c0017f01f030138f01f03018]
def rd6_13:=mD WD WP 94 42 [0xf01d5013564f01f60c0b0fd187012f568fd207c00138c00123fd12a9c00f3812354f03c001fd2d4564f03fd207c0018f03c0012fd12a9f03c00f07129f03c001,0x25fd15c4f03c00f381254fd188f03012564f25c0b3]
def rd6:=(((rd6_0++(rd6_1++rd6_2))++((rd6_3++rd6_4)++(rd6_5++rd6_6)))++((rd6_7++(rd6_8++rd6_9))++((rd6_10++rd6_11)++(rd6_12++rd6_13))))
def rx6:=t16 rd6
def rd7_0:=mD WD WP 405 13 [0xfd2d50123564fd2d6b2f9a0123be9b8f9a012359b8f9a0123bdfd2d7012359fd20801235c79012fd2d835bdf39d20127d201b9356cf4fd2d90123564d201c135,0xc79012fd2da35bdd201c1235b64b8d201c12354fd2db0123564f5cd2b201235fd2dcbdfd2dd012359fd2deb2fd2dfb2fd1e2b1b3bab11f1928c8b11f19238f1f,0xb117f1fb11239b11f19236b64c6b11f192364fb1013be59fb101356b64c6fb1013564b8b201f8fb92801f8fc1701f8f2be801f8f256b64c601f8f2564b8b2f1f,0x1b9239f1f0123be9f1f01236b64c6f1f012364f1fb8b3f1f01fd2e07fd209f1f017f1f01236fd2e14fd2e2f1f012364f1f0123fd2e39f1f01c123901f51c123,0x5401f5123be901f51235b64c601f512354b8b201fd2e4b0fd2e501b001fd2e6b001f51235fd2e74fd20901f512354fd2e8b201f51b9701235fd20a64f6d01c12,937843959675881]
def rd7_1:=mD WD WP 396 125 [0xf6db8012354f6d01fd2e97f6d01235fd20a4f6d0123fd2ea54f6d01b9239fd2eb0123564fd2ecb2fd2edb2cb1f19b001fd2eeb001fd1e3b0c01f19b001fd2efb,0xdbf66b11b0dbbab1129dbc8b11238dbb11c17dbb11236b64c6dbb112364dbcb12359dbc0b30f9813be80f981356b64c60f9813564b8b2fd16c0f5b1280fd2f0,0x12380f5b12356fd1e44fd20b0f5b123564fd20b0b00f5b12356cf40f5b12356b640f5b1239c60f5b12364b80f5b12359b801235fd20c40fc82356f0e4fd2f101,0x235640fc81235c790fc81235b64b80fc812354dc0b9d13564dc0c1b0f31dc027f24b2b8dc02d17b8dc0235f02bdfa5dc0235bddc0b92356f0e4dc0c1b0dc023b,0xe8b8dc0238f11dc023564012fd2f27f39dc0127dc01b9356cf40fd2f3123564012fd2f470fd2f5127f5cdc0b301235fd2f6bd0fd2f712359fd2f80b3fbeb2]
def rd7_2:=mD WD WP 447 85 [0xf2c023be564f2c02356b64c6f2c023564b8b2bbfbf01b0fd16fb3bb012356f274bb01235bdbbcd0123564bbcd012354cd0123564cd012354b4bb013564bbb101,0x239bcbbb3bbb5012359c5bbb3bb01d18bb012356f0e4f13bb0123564bb01356cf4bb012c9364c4bb012359c4bb0123bdbb012d6359bb0123bebdbb012356b64b,0x8bb0123564b8bb0123bdfd172012359b4df017dfb10127bcdfb3dfb5012354df01d13564df01235f029df0135c7bda0135f789a01356f504b4ab113564bcb4ab,0xb4ab5b0c5b4ab0b4a01356b64b8b4a013564b4a1c98c4b4a17b4a1d67b4a13be8b4a1356b64c6b4a13564b8b2baa0128ab1b51238ab101356cf4ab101236b64,0xbca01356cf4bca01236b64a0ce23564a01235f3a9ab50135c7bdab501235b64a01235f1864c5a0135c7bd]
def rd7_3:=mD WD WP 343 6 [0xc5b8a012354f31a013564f24b2a01d13be8b8a01d139fd20d0128fd173b2f11ab20fd174b0a01235f6b9c4a0135c7bda01d67a0135c76b64b8a0135c764fd189,0xa0135bdf5cb20123fd20e8fc0012380123fd1758a01235f52901235fd20fbdf4b012359acbb2acbb0f550b3f0db2ac0b2b4013be9b401356b64bb01c23564dfb,0x2f30a017a01fd1367f4aa017a01c23be8b8a01c239bb07dfb2ab1b2bcab3ab5b3c5ab3a0fd170b0a0fd171b0f30a0b0a0fd136b0f4aa0b0a0c2c97c4a0c27a0c,0x2d67a0c23be8a0c2356b64c6a0c23564b8b2f2ca03be8f2ca0356b64c6f2ca03564b8b2a0135fa09afd16201359afd163b3f80a01356b64c6f80a013564df013,6233533]
def rd7_4:=mD WD WP 441 95 [0xbca013f1d64ab501358c5ab3a0135f1df02bda0135f1dfd2f9bda0135f1d6f0e4f13a0135f1d64a01c939c4a01358c4a0139fd2faa01358a01d67a013be9a013,0x5f1d6b64b8a0135f1d64b8a0139a0135fd2fb9a0135f1d6fba4a01359fd2fca013564fd2fda0135f1d9bbfbfa0135bdfd16fb3bba01356f274bba0135bda0135,0x69a01359bbacd013564bbacd01354acd013564acd01354bb01356f904bbab101364bcbbab0bbab501359c5bbab0bba01356f0e4f13bba013564bba01c93bdc4b,0xba01359c4bba013bdbba01d6359bba013bebdbba01356b64b8bba013564b8bba013bdab101356f904bcab3a013fd2fe564fd1eba0138a0135fbc9fd172a01359,0xdfab1b3bcdfab0dfab501354c5dfab0dfa0135f0264bcab1135bdab10ca7baab1018baab0ad50137ab101356f164ab3]
def rd7_5:=mD WD WP 444 82 [0xc8ab1013564c8ab0ab1b5b0ab101356b64ab10139c6ab101364b8ab101359f92bcab0a01356fd1144fd188bca013564a0135fc9bdbca01356b64bca0139c6bca,0x1364bcb8a01359ab50ce8ab3a0135f3a8f1ea01359ab50135b64b8ab501354a0135f1864a013f7959c5a013be8c5a0135b64c5b8a013564c5b8a01354fd20da,0x13564b8a0135f029a0135fcabdfa5a01359fd173b2a013be56f0e4b8a0138f11a013564a0fd174b0a0135f6b9a013fd20e59f61a0138a01c9356b64afc00135,0x64a0135f589c4a01356b64c6c4a013564a013fd1759a0135f529f5ea01359a01d6356b64c6a01d63564a0135fd20fbdf40a01359a013be56b64a013be5bda013,0xbe69f4ba013564acbb3acb1356b64acb13564f91a1356b64a01f08b0a01f088f09a017af55013564b2]
def rd7_6:=mD WD WP 396 92 [0xaf5f013564a013be8a01356b64af0d013564b2ac0b2fd18a01236b64c6fd18a01236401235fd2ff9fd210b8012354fd3000123564012fd3017012fd3027012fd,0x3037b10123f789bcb2b501235801c1701b9356f504b8012359fd1780123564b4ba0128b4c801238b4b101236b64b4b50ce23564b4f45b5018b4b501b98b4b501,0xc18b4b501235b64b8b4b5012354c5b401b93564c5b8b4012354b4f1a013564b4f94b3b4f39b3b401b9d67b4f33018c4b401c17b401c135b64b8b401c13564b8b,0x401c13540123fd211564fd21201238b401235f5890123fd2135bd01235fd2149012fd16d359b4cb0127fc1b3f75b2b4c0b201fa7f23801fa7f5d7fd304b4017b,0x401fd3057fd1efb4017b40135fd1b19b4fd30601359b4fd307b301f5d35f789b4b10138bcb4b3b4b501358c5b4b3]
def rd7_7:=mD WD WP 456 52 [0xb401d635f7864b40135fd2159b40135fd215bdb401356fd3084fd177b40135f7864fd177b40135bd01f23356f504b4b101f23364b4b501f23359c5b4b3b401fd,0x3098b401356fd30a4b4fd137013564b401f23d67b4b50135f504c4b4013569b40135f50b64b8b401356f504b8b40135bdb4013fd30b564fd178b40138b4b501f,0x5d7b4b501f5d354b40135fd30c64fd30db401359c4b401f5d7b401f5d35b64b8b401f5d3564b8b401f5d354bcb4b113564b4b10ca7b4bab1018b4bab0b4d5013,0x7b4b101356f164b4b3b4c8b1013564b4c8b0b4b101356b64b4b10139c6b4b101364b8b4b101359b401356fd1144b40135fc964bcb40136b64c6bcb401364b4b5,0xce359b4b3b4d5b501b0b40135f3abdf92b4b501359b4f1eb0b4b5013be8b4b50135b64b8b4b5013564b8b4b501354b40135f1864b4013f7959c5b4013be8c5b,0x40135b64c5b8b4013564c5b8b401354b40135fca64fa5b401359]
def rd7_8:=mD WD WP 402 119 [0xb4013be56f0e4f11b4013564b40135f6b9b4f13013be59b4013fd2119f61b40138b4fd212b3b40135f589c4b4013be59c6c4b40139b4013fd2139b40135f529f,0x5eb401359b401d63be8b8b401d639b40135fd214bdf40b401359fd216b4013be8b4013be56b64b4013be5bdb4013be69b401fd16d3564b4cb017b401f0856b64,0xf09b4017b4fc1013564b2b4f5fb2b4f75b3b2b4c0b20fd30e1270f9512356fd30f4fd2170f95123564fd2170b00f9512356b640f951239c60f9512364b80f951,0x2359fd3100b00fd18b1235b64b80fd18b1235401235fd311640fd31212359f2acbb3fd3130b3fd314b2dad7b3da01c135c79fd189da01235bdf28dab0f33da0b,0x3da01c1235b64da0123be9dac0123564f83013be8f8301356b64c6f83013564b8b201b923f3b90123f3bc790123bef3b90123f3b6b64c60123f3b64]
def rd7_9:=mD WD WP 388 25 [0xb80123f3b6401fd315b00123f3bfd3169fd3170123f3b901c1b00123f3b6cf40123fd318f3b640123f3b6fd3194fd31a0123f3b64fd218b20f07fd10d23590fd,0x18c1b00f0712356fd17a4fc20f07123564fc20b00f071b92390f07123c790f0712356cf40f07123be640f0712356b640f071239c60f0712364b80f0712359b80,0xf07123bd0f07fd10d7fd31b0f071b00f0712fd31c8fd31d0f071280fd18cb30f071236fd17a4fd31e0f0712364fc2b20f071c170f071236cf40f10f8a23564fd,0x21901b00f101235c790f101c123540f101235cf40f10123be540f101235b64c60f1012354b8b20f10f8a7fd31f0f101b00f1012fd3208fd3210f101280fd18cb,0x30f101235fd3224fd2180f1012354fd219b20f101b970f101235c74012fd32335640fd324127f37d7b3012fd3257f28f371270fd326b301235fd32790fd32812,0x359fd3290b3fd32ab2f37c0b3]
def rd7_10:=mD WD WP 397 58 [0xbcba012564bcc801238bcb1b5b0bcb101236b64bcb1ca23564bcd4b1b0bcb112d88bcbab11238bcbab1129bcc8b11238bcb11236b64c6bcb112364bcb112359b,0xc01236b64ba01ca2564c801ca238f3e0b0f66b2fafb2b10ca2d88b2bab10ca237bab10ca29ba0ca238ba0ca28d50ca237b10ca2356f164b2f930ca23564c8b1b,0x2c8b3b1ca235f2b9b1b50ca2359c5b1b3b10ca2356cf4c4b10ca23564b10ca2d68b10ca2356b64b10ca239c6b10ca2364b8b10ca2359d4f3e07d402f6a7d4f66,0x27d4bab1028d4bab0d4d50237d4b102356f164d4b3f93d4023564d4c8b1b3d4c8b0d4b102356cf4d4b102356b64d4b10239c6d4b102364b8d4b102359d40b97,0xd40235c79d40c12359d402356cf4d4023be564d402356b64c6d4023564]
def rd7_11:=mD WD WP 447 22 [0xb8d4023564f36b11b0fd139b10128fd13ab101238f3e012d89baf3e0128f3eb101356cf4f3eb101236b64012f6ad8564ba012f6a38ba012f6a9c8012f6a38b10,0x12f6a36b64b10fa1123564f66012d89f66ba0128f66b101236b64fd152b1123564bab10128fd1f2b101238faf012356f164fafb101236b64d5012d8564b1012d,0x856f164b2f93012d8564c8b1b2c8b3b1012d856cf4b1012d856b64b1012d89c6b1012d864b8b1012d859b10f381239ba012356f164f93ba0123564bab101236b,0x64c6bab1012364bab1f410125bdbab101fd32b8bab1012fd1f39bab10f0712bdbab101256fc34bab10f3812564bad507bab101256f164bab3f93ba012564bac8,0xb1b3bac8b0bab1125f2b9bab1b501259c5bab1b0bab1012d19bab101256f0e4f13bab1012564bab101256cf4bab101256b64bab10129c6bab101264b8bab1012,0x59bab5b0c5bab3ba012d18]
def rd7_12:=mD WD WP 444 109 [0xba0125f0264ba01256f0e4f13ba012564ba01b97ba0125c79ba01c1259ba01256cf4ba012be564ba01256b64c6ba012564b8b2f40b11238f25b10128f1eb1012,0x39c8b1012359d5012356f164d501235bdc8d5012354d5b101236b64d5b10123bdf40d5123564f400b3d50fd17cb0fd17dd50b0d5012fd1f78f25d50128f1ed50,0x1239f1e012359c8b2d5012d17d5012356f0e4d5012356b64d501235bdd5012369c8012356f164b1b501235bdb1cb0123564b1012356b64b101239b1012356f16,0x401c1235bdd50123564b1f5fb3b10123f799b1c0012359c8b101f328c8f4fb1018b2c8b101236b64c8b1f1b012364c8b11235f2bbdc8b1b5012354c5c8b1b0c6,0xc8b1012364c6c8b101234c8c00123564c801fd32c7c801f328c8f4f017c8012356b64c801239c8f1b0123564c8f1b0123bdc8b5012354]
def rd7_13:=mD WD WP 422 106 [0xc8012d13564c801235f02bdc8012356f0e4c801235c764c801c12354c80123be9fc4b1123564fc4b3b1b50ceb3b1b3b101235f3a9b101239b1b501235b64b1b5,0x123bdb101235f1864b101239c5b101235b64c5b10123bdc5b8b1012354fd13bb10123564fd13bb3b101c1d17f31b10128f31b10123bdf24b1012359fa4b2fa4,0xb3f11b1b2f11b10123bdb10fd17b12359b2b101235f6b9b101239012fd32d359fd32e0127f1ab101239f94b1012359b101b7236b64f39b10123564b101b9356c,0xf4b101b9236b64b10123c79012fd32f3564fd3300127f33b101239b101c1236b64b101c123bdfc5b10123564fc5b3b1f20b2b1f20b0f5cb10b3f61b2b1012c93,0x6b64b101235f5864c4b101236b64c6c4b1012364b10123fd1795bdb2fd33101238b101235f529b101239f5eb101239b1012d636b64]
def rd7_14:=mD WD WP 426 126 [0xc6b1012d6364b10123be6b64b10123bebdddb10123564dd012356b64dd0123564b1012f0856b64f09b10128ddb101239ddb1012364dd01236b64b101f6cb0f57,0xb1017b1012f088b1012f089f09b10128b10fd1f6123564d71235f2bbdfb3013be59fb301356b64c6fb3013564b8b2fd332012701235fd3339fd21a012359cb12,0x35f2b9c0b2bc0fd3341259bcfd13c1238bcd7b3bcf41b3bcc00b3bcc0b0bc0fd130b0bc0123f3a9bcfd33501359bc0123fd114b64bccb0123564bccbb0bc0123,0xf189bc0123fc9b64b501235fc94bcb50ce23564bcb3bcf1e01239bcb501235b64bcb50123bdbcb8b5012354bc0123f7964c5bc0123b64fd12e0123564012fd33,0x67bcf3101239fd21b01235901235fd3379bcf1101239fd338012359fd339b2bc0123f6b901fd33a2359bcf1a01239012fd33b359bcf3301239bc01c1236b64]
def rd7_15:=mD WD WP 385 126 [0xbc01c123b64fd33c012356401235fd33d9bcf200123590123fd33e9fd33f01238bc0123f529bcf5e01239bc0123beb64bccb12369bcf91b3bc012f088bcf0901,0x28bcfd21a012364fd116013be59fd11601356b64c6fd116013564b8b201c1235fd0b6401b9b001235c7901fd3402359fd34101b0012fd34280f421235c7640f4,0x21c123540f421235cf40f42123be540f421235b64fd3430f42123540f4212fd3448fd3450f42128d5b2f1eb20f421b970f421235c74f36f29123564f39f290b3,0xf2901b9356cf4b8f290123c764012fd34635bd0fd347127f29f20b3f5cf290b3f40f29b0f29f5fb3d501ceb0b501fd18229fd181b501238b8b501ce2354f450c,0xe23564fd18db2fcbb2fd21cb2d5b20ce235f3a9f920ce2359f1eb2b5ce2356fcc4fd348b50ce23564b50fd182ce29fd180b50b0b50fd349ce238fd181b50b0]
def rd7_16:=mD WD WP 409 5 [0xb50f51ce2354b50ce235c764b50ce235b64b8b50ce2354b50ce235640ceb7b00ceb9b00cec1b00ce2c97c40ce270ce2d670ce23be80ce2356b64c60ce23564b8,0xb2fa6b51b0f12f450b0f1202fd21d7f12fd18d027f12d5b3f120235f3a9f92f1202359f12f1eb3f12b50235c79f12b50235b64b8f12b502354f120b923564f12,0x235c79f120c12359f1202356cf4f12023be564f1202356b64c6f12023564b8b2f28b501b0f28b5b0fd1fab50b3f4501235f3abdf45b50135c7bdf45b501235b,0x64b50fd1fb123564fd18eb5b0b50fd34ab0b501235fd34b9fd1fcb501235bdfcb01235f3abdf1efcb01235bdfcbb501235b64b501235fd34c64b50fd1fd1235b,0xdf40b50b0f40b5b0f25b50128d501235f3a9d501239d5b501235b64d5b50123bdb501235901c1235f3a64c0b501235bdc0b5b0b50fd130b0fc6b5017b8f1eb50,74580]
def rd7_17:=mD WD WP 447 40 [0xb8f1eb501234f1e01fd1833564f1efc6017f1efd1fe0127f1e01235b64c4f1e0123564f1e012d68f1e0123bebdfd184012359b501b9d17f31b50128f24b50123,0x54b8b5012d18fd34d0123564fd34eb2b8b501235f024b501235fca4fa5b5012354b8b501235f0e4f11b50123564012fd34f8fd3500127f1ab5b2f94b5012354b,0x501b7235b64012fd3513564fd3520127f36b5b2f39b5012354b501b9235b64fd3530123564d7b5b2d7b5b0b501c135c79b501235c7b64b8b501235c74f33b501,0x23564b501c1235b640123fd354564fd35501238f61b5012354b5012c935b640fd356123564fd21e0b3b501235f584c4b501235b64b501235f5264f5eb501235b,0xdb5012d635b64b50123be9b50123bebdfd18f0123564fd18fb5012354fd18f01235b64b501f6cb0f57b5017b5012f088b5012f089f09b501280fd357123564fd,0x3580b301235fd3599fd190013be59b8fd1900138]
def rd7_18:=mD WD WP 423 29 [0xfd35a01235640123fd35b8c001235f1890123f18f02bd0123f18c7901fd17e35f189fd13201b001c12b00123f79f02bd0123f79c79012fd35c35901235fd35d9,0xc501235fca401fd35e23564c5f94012354c5b801b7701fd35f23564c5f3601b0c5f39012354c5b801b9701235fd36064c5d7012359c5b801c12354012fd36135,0x64c5f61012354fd3620123564c501235f584fd118013be564fd11801356b64c6fd118013564b8b201b923f7a90123f7ac7901fd36323f7a90123f7afd3649fd3,0x650123f7a901c1b00123f7a6cf4f1b012356b64f1b01b92364f1b0123c79f1b012356cf4f1b0123be64f1b01236b64fd366f1b012364f1b012fd3678fd368f1b,0x128d5b2f1b01c17f1b01236cf4012fd3693564fd36a0127f60d7b30fd36bb30fd36cb3fd36df2d0b301235fd36ebdfd12ef2d012359f2d01b98f2d01c17f2d0,0x123be8b8f2d01239f3601d18f39b2]
def rd7_19:=mD WD WP 399 2 [0xf2401b93564f2801d17f33b2f3101c1701c1d135b64b801c1d1354f31f260123564b201235fb49f24012d6354f24b80128fd36f0123564012fd3707fd3710127,0xfd1e9b2012fd3727012fd3737c0012d17012fb58fd3740127f2e012356fd3754f2e0fd21f123564b2f2e01b9239f2e012356cf4f2e0123be64f2e012356b64b8,0xf2e0123564b8f2e0123bdf7702356f0e40fd376123564f7701235c79f7701c12354f770123be9c6f7701239fa50c323564f11b2012fd3777fd1c601270c31c13,0x5c79012fd37835bd0c31c1235b64fd379012356401235fd37a9fd2000123590fd37bb30fd37cb3f33f590b301c1235fd2204fd19101c12354fd1910123be9012,0xfd37d3564fd37e0127fd37fb2fd13c01c1b0b8fd13c017fd1b7b3f2801235f029fd38001235bdfd381b2c001235f029fd38201235bdfd2210123be9012fd3833,89]
def rd7_20:=mD WD WP 379 117 [0xfd38401235640f621c1235b64fd3850123564fd386f7bb2fd387b201235fd388bdfd21bf7b012359f7b01b97f7b01c17f7b0123be9b8f7b01239fd389b3fd1e5,0xb2f1101c1b0fd38a01701235f58f0e401235fd38b64fd38c012359c0012356f0e4f11f760123564b2f1101fbd7f1101fd135701fd38d2701235fd38e9f96b801,0xc1235401235fd38f64fa601b92359fa601c17fa60123be9b8fa601239fd16eb301c1235f6b9012fd39035bdf1af130127012fd3918f28f130127f33b20123fd3,0x929fd39301238f1301235f584f5ef130123564f13c0b3012fd3948012fd3957fd3960127fd397b201fd398b0f1a0123be9b8f1a01239fd1ee01235901fd399b0,0xf940123be54c6f940123901235fd39a64cb01b72359fd17f01701fd39bb0c001b7b001fd39c7012fd39d7f3601356cf4f36012d63564fd1760128]
def rd7_21:=mD WD WP 421 127 [0xf390123be54f2001b93564f4101b927fd18eb20123fd39e901b923f529f5e01b9239cb01b92359c0b2d70fd1387fd185d70b0fd39fd701b0d7012356fd1ff4fc,0x7d70123564d701c18c4d70127d7012d68d7012356b64b8d70123564f280135c7bdb801c135c74f4101235c764fd3a001235bdcb01235c79c0b2012fd3a135bdc,0x4f280127f2801235b64b8f280123564b8f28012354fd3a20123564f3301235b64f33012c9364c4f33012359c4f330123bdf330123be90123fd3a359f6101c123,0x54f4101c123564012fd3a48cb01c127cb01c1235b64fa201701c12f088f0901c128c001c123564f200fd1f87fd1f9f200b001235fd3a59fd3a6012359f410123,0x56cf401235f58bd01235fd3a764c0012356cf4f5c0fd3a8123564f5cfa30b0b20123fd3a98f61fd22201238b2f6101fd3aab0f610123be54cb012c93564c0b2]
def rd7_22:=mD WD WP 335 77 [0xfd3abf410123564fd3acb2fd21eb2fd3adb2fd3aeb3f410123be8f41012356b64c6f410123564b8b2fd166b3c4cbb2c4f5fb3c4c0b301235fd3afbd0123fd3b0,0x59f7301235f529f7301235bdfd3b1b2f5e0123be9cb012d6359f5fb2c0b2fd17d023be9f250127d51235fd223901fd3b23be59fd3b301b0f4001235b64f40012,0x369fd3b4013be56401fd3b5b0fd3b6012b0cbb2cb0123be5b64012f088f0901270f8923569f4e0b3cb01f6c23564f57cb017cb012f088cb012f089f09cb0128c,0xb0f89238f4ecb0b0fd201cb01b0fd12bb2fd1edb201fd202356b64fd20301b0f57f910123564f91012f0890fd224b3fd1920b3f09fd192012801f6c2f088f090,0x1f6c28f57012f088f09f570128fd3b7f5f0138fd204b2fd205f5f0127c001fd3b87fd3b9c0017]
def rd7_23:=mD WD WP 65 103 [0xf0fc00123564f0fc0018c0012fd1867f01c00128f01c0018fd187c00127fd206b2c0012f569f03c001238f03c00129d5c001238]
def rd7:=((((rd7_0++(rd7_1++rd7_2))++(rd7_3++(rd7_4++rd7_5)))++((rd7_6++(rd7_7++rd7_8))++(rd7_9++(rd7_10++rd7_11))))++(((rd7_12++(rd7_13++rd7_14))++(rd7_15++(rd7_16++rd7_17)))++((rd7_18++(rd7_19++rd7_20))++(rd7_21++(rd7_22++rd7_23)))))
def rx7:=t16 rd7
def rd8_0:=mD WD WP 414 47 [0xf9a0123564012356fd3ba4fd2080123564d201b9b0d201235c7bdd201c1235bdd2012356cf4d20123be564d2012356b64c6d20123564b8b2b11f197fb101701f,0x8f27f1f01237f1f0123901f51235801f512354f6d0123564f6d01235401f19b92356401f19c1701f1923be901f192356b64c601f1923564b8b2dbb117db01b9b,0xdb01c17db0123be9db012356b64c6db0123564b8b20f98180f5b12b0012356fd20c40fc8123564dc02d17dc0235f029dc02356f0e4dc01b923564dc01235c7b,0xddc01c1235bddc012356cf4dc0123be564dc012356b64c6dc0123564b8b2f2c07bb01b3dfb2b4a017b4ab0ab1012b0bcab3ab5b3c5ab3a01d18a01235f029a01,0x2356f0e4f13a0123564a0135c7bda01356cf4a012c93564]
def rd8_1:=mD WD WP 367 120 [0xc4a0123564a012d68a0123be9a012356b64c6a0123564b8b2b4018a01c2b0a0b0f2ca0b0f80a01b0a0135f1d9bba01359a01356f904dfa013564ab1b3bcab3ab,0x5b3c5ab3a0135f029a01356f0e4f13a013564a01c97c4a017a01d67a013be8a01356b64c6a013564b8b2fd18a0127fd210b2012f3c3be8012f3c356b64c6012f,0x3c3564b8b201235f78bd012356f504b4b10123564bcb4b3b4b5b3c5b4b3b401b78b401b97b401c17b4012c97c4b40128b4012d68b40123be9b4012356b64c6b4,0x123564b8b2a018b401fa7b0b401f4c7b40135f789b401f23359b401356f504b401f5d3564b4b1017bcb4b3b4b5b3c5b4b3b40135f029b401356f0e4]
def rd8_2:=mD WD WP 374 20 [0xb4f13013564b401c97c4b4017b401d67b4013be8b401356b64c6b4013564b8b20f951270fd18bb3f2a0123be8f2a012356b64c6f2a0123564b8b2da01b97da01,0x235c7bdda01c1235bdda012356cf4da0123be564da012356b64c6da0123564b8b2f8301801235f3b8012380f07123580f0712390f10123580f1012354f3701b9,0x23564f3701235c7bdf3701c1235bdf37012356cf4f370123be564f37012356b64c6f370123564b8b2bcb1b3bcb1b0bc0b3b101cab0b10b0d4b10b0d4b3f3eb10,0x1b3b1012f6a8f66b10128fafb2b1012d89bab101238bab10129bab3d5b101237d5b3b1012356f164b2f93b10123564c8b2c8b3b11235f2b9b1b5012359c5b1b3,0xb1012d18b101235f02bd]
def rd8_3:=mD WD WP 436 113 [0xb1012356f0e4f13b10123564b101b77b101b97b101235c7bdb101c1235bdb1012356cf4b1012c93564c4b10128b1012d68b10123be9b1012356b64b101239c6b,0x10123564c6b10123bdb8b101235901b9235f2bbd01235f2bc7bdfb30135bd01c1235f2b801235f2b6cf40123be5f2b6401235f2b6b64c601235f2b64b8b20123,0x5fd3bbbdfd3bc012359b1b2bc01fd3bdb0fd3bebc017bc012fd3bf8fd3c0bc0128bc01fd3c17fd3c2bc017bc012fd3c38f92bc0128bc012356fd1144b2fd188b,0xc0123564bc01235fc9bdb2bcf2912359bcb50b3c5bcb3bc012d18bc01235f02bdbc012356f0e4bcf130123564bc01b77bc01b97bc01235c7bdbc01c1235bdbc0,0x12356cf4bc012c93564bcc40128bc012d68bc0123be9bc012356b64bc01239c6bc0123564c6bc0123bdbcb8012359fd116018012356fd0b64]
def rd8_4:=mD WD WP 406 71 [0x1235fd0b640f421235640f4212354f2901b923564f2901235c7bdf2901c1235bdf29012356cf4f290123be564f29012356b64c6f290123564b8b2b501ce7b50,0xb0b2fd3c4b501b3f12b507f12b3f45b501b3b5012fd21d8fd18db50128fcbb2fd21cb2d5b2b501235f3abdb2f92b5012359f1eb2f1eb3b512356fcc4b5012d13,0x564b501235f02bdb5012356f0e4f13b50123564b501b77b501b97b501235c7bdb501c1235bdb5012356cf4b5012c93564c4b50128b5012d68b50123be9b50123,0x56b64b501235bdc6b50123564b8b2b8b501235401b92356fcc401235c7901c12359fd1900135640123be56fcc4b8012380123fd3c5564fd3c601238b5b201235,0xf1890123f7959c5012d138c501235f02bdc5f1301235bdc501b77c501b97c501235c7bd]
def rd8_5:=mD WD WP 425 73 [0xc501c123564c5012c98c5c40128c5012d68c50123be9c501235b64c5b80123564c5b8012354fd11801356401235f7a801238f1b012358f1b01239f6001b92358,0xf6001235c7bdf6001c1235bdf60012356cf4f600123be564f60012356b64c6f600123564b8b2f48b3fd3c7b20bf123be80bf12356b64c60bf123564b8b2f2d0b,0x1b9d1701c1b0f310127f24b2012d1c97c4012d18012d1d68012d13be9012d1356b64c6012d13564b8b2f2e0128f77b20c3235f0290c32356f0e40c31b92356,0x40c31235c7bd0c31c1235bd0c312356cf40c3123be5640c312356b64c60c3123564b8b2f5901b97f5901c17f590123be9f59012356b64c6f590123564b8b2012,0x356fd2204fd19101235640d31b9b00d31235c7bd0d31c1235bd0d312356cf40d3123be564]
def rd8_6:=mD WD WP 384 36 [0xd312356b64c60d3123564b8b2fd13c0b001b7235f02901b9b001c1b0012c97c40127012d670123be801235f026b64c601235f0264b8b201235fcabdfa501235,0x9fd221b20f622356f0e40f621b9235640f621235c7bd0f621c1235bd0f6212356cf40f62123be5640f6212356b64c60f62123564b8b2f7b0b001b72356f0e401,0xb9b001c1b0012c97c40127012d670123be8b801238f1101235640123fd3c88f9601b9238f9601235c7bdf9601c1235bdf960123be9f96b801239fa6b301235f6,0xb9f1301b72359f1301b97f1301c17f13012c98c4f130128f13012d68f130123be9f13012356b64c6f130123564b8b2d9b3f1ab2f94b201b723be801b72356b64,0xc601b723564b8b2f36017f39b201b9356cf4]
def rd8_7:=mD WD WP 400 48 [0x1b92c93564c401b92801b92d6801b923be901b92356b64c601b923564b8b2d701701c135c79012c9b0c40127012d670123be801235c76b64c601235c764b8b2,0xfd18901235bdf28b2f33b201c12c97c401c12801c12d6801c123be901c12356b6401c1235bdc601c123564b8b2b801c12354f200123564012c9356cf4c401270,0x12d670123be8b801238f5c0123564fd152b2f61b2012c93be8012c9356b64c6012c93564b8b2f41012801235f589c40123be59c4012356b64c6c40123564c4b8,0xb3fd18eb301235f529f5e012359012d63be8012d6356b64c6012d63564b8b2d50123be90123be5fd223bdf400123be5bdf4001239fd3c90123be80fd3cab3012,0x3be5fd3cbbdfd3cc0123be5bd01fd3cdb00123be5fd3cebd]
def rd8_8:=mD WD WP 125 47 [0xfd3cf0123be564012fd3d07fd21601270123be56b640123be5bd0123be69cb012358cb0123564f91012356b640fd224b3fd1920b301f6cb0f5701b0012f08701,0x2f088f090127f5f01235640123be8012356b64c00123564]
def rd8:=(((rd8_0++rd8_1)++(rd8_2++rd8_3))++((rd8_4++rd8_5)++(rd8_6++(rd8_7++rd8_8))))
def rx8:=t16 rd8
def rd9:=mD WD WP 208 25 [0xd2012356401f19b0db01b0dcb2ab2a017012f3cb0b40127b4017f2a012b0dab2f37b2b1b201235f2b9bc012359f29b2b5b2012356fcc4c50123564f60b20bfb3,0x12d170c3127f590b30d3b301235f0290f6212359012356f0e4f960123564f13b201b7b001b9b001235c7901c12359012356cf4012c93564c40127012d670123,0xbe8012356b64c60123564b8b2]
def rx9:=t16 rd9
def rd10:=mD WD WP 7 7 [1193316]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem rL:Lw true rR rT 11:=by
  have z:∀ s∈rZ,SP true rR rT s:=zE 4 5 rB s10B s10L (zS 9 rB s11B s11L (zS 4 rB s18B s18L (zS 1 rB s7B s7L (zS 0 rB s7B s7L (zS 2 rB s21B s21L (zS 35 rB s0B s0L (zS 6 rB s16B s16L (zS 22 rB s0B s0L (zS 2 rB s0B s0L (zS 32 rB s22B s22L (zS 1 rB s7B s7L (zE 2 5 rB s26B s26L (zS 0 rB s29B s29L (zE 2 4 rB s26B s26L (zE 3 5 rB s36B s36L (zE 1 2 rB s40B s40L (zE 0 5 rB s48B s48L (zE 1 4 rB s49B s49L (zS 0 rB s50B s50L (zS 44 rB s0B s0L (zE 1 5 rB s51B s51L (zS 50 rB s0B s0L (zS 33 rB s0B s0L (zE 1 3 rB s52B s52L (zS 28 rB s0B s0L (zE 2 3 rB s56B s56L (zE 0 4 rB s57B s57L (zS 8 rB s58B s58L (zS 1 rB s0B s0L (zS 32 rB s59B s59L (zS 56 rB s0B s0L (zN))))))))))))))))))))))))))))))))
  have tp:TP true rR rT rt:=mTP2 z
  have c:=mDC2 rB tp 519 4294967295 32 32 4294967296 (oL [4294967297,68719476752,1099511628032,17592186048512,281474976776192,4503599628419072,72057594054705152,268435456,4294967297,68719476752,1099511628032,17592186048512,281474976776192,4503599628419072,72057594054705152,268435456,4294967297]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,15]) [4,8,32,64,128,1024,2048,8192,16384,32768,131072,524288,2097152,8388608,33554432,67108864,134217728,536870912,1073741824,2147483648,2199023255552,4398046511104,8796093022208,35184372088832,70368744177664,0x800000000000,562949953421312,0x8000000000000,0x200000000000000,0x400000000000000,0x800000000000000,0x4000000000000000] [1,2,16,256,512,4096,65536,262144,1048576,4194304,16777216,268435456,4294967296,8589934592,17179869184,34359738368,68719476736,137438953472,274877906944,549755813888,1099511627776,17592186044416,281474976710656,0x4000000000000,4503599627370496,9007199254740992,0x40000000000000,0x80000000000000,72057594037927936,0x1000000000000000,0x2000000000000000,0x8000000000000000] rC1 rK1
  have l4:=lSF2 rd4 0 [] (dH rP 1 2 [221]) c (LN0 true rT 3)
  have n4:32=rd4.length:=by decide +kernel
  have l5_0:=lSF2 rd5_0 32 rx4 (dH rP 45 90 [0x4880e11d00fd006f6cfd006f91f4c1d0f6cf920d01f5c01d0d010f93f9410e0f94f941101f93f94f91f920f5c1]) c l4 n4
  have l5_1:=lSF2 rd5_1 32 rx4 (dH rP 36 66 [0x3f9400f940a88f6cf6df4cd0d3d32d32d3228f5c2f94f143af142b1ab18ddfd213]) c l4 n4
  have l5_2:=lSF2 rd5_2 32 rx4 (dH rP 26 61 [0x40f940f34e0fbff34caf5df5d4e0c1c1cac1cafd2134f95c1f95f0df0df6e]) c l4 n4
  have l5_3:=lSF2 rd5_3 32 rx4 (dH rP 25 59 [0x4ddb61f40f4dddf25f404f4df25dde0f5eddf5ef5f44f5f4fd0124fd012]) c l4 n4
  have l5:=(LNa (LNa l5_0 l5_1) (LNa l5_2 l5_3))
  have n5:234=rd5.length:=by decide +kernel
  have l6_0:=lSF2 rd6_0 234 rx5 (dH rP 194 4 [0x230030e03b90e040e2220e5447116671e1402240fd20767fd2081211001100f6c41fd20711fd208134e11080e01181c110344ab2ab418144f4cc18144f4c1cad,0xd801d008fd0188fd018f5cf9321d3d00808180088008ca8180808d018f6d801d008188181801d008d01801d008188181088008088f6f00d0808890210e4b2010,8048]) c l5 n5
  have l6_1:=lSF2 rd6_1 234 rx5 (dH rP 181 31 [0x1218820fd213fc0f6df34fbff348802fd01811810b41b50201b4f71b4080010e323003048080082b9384088086310e04b9f14b9230e18048f153f72f7203fc04,0xf5df34448f5d44fbf488408b984e08084141086822b962f962b12082b9f9641f26d01f26fd2191f261d0f26fd21ad00d00d08001d0d0109d0099fd21b0f95fd2,0x19f73f6ef73b4134f15f954f4ef7340]) c l5 n5
  have l6_2:=lSF2 rd6_2 234 rx5 (dH rP 533 46 [0x44d0f4e44f6e040f40f4d060f0601010e0430e01cdf251f5e0fd022ce0fd024010e0f400e0f25cd00f5f00f970f74f98fd2280fd0240f25001010f250e2f260f,0x4d0d0010e010e0fd229011fd0251db0e110fc101f26fc21e20f6001100f611f261fc31e10f6010fd0270f26010d00e21d0d010f26fc400d010e2430e4fc50e01,0xfd232010f94ce0fc60e2fd23401010430e011f06fd23501fc61fd2360cefd022fd2370fc1f75310fd2390110e8f060101b20f76fc40b2b2fd234f77fd23cfc7f,0xd23e001e1b9b0f97fd229411011fd23f0fd2400fc2f990e6b20101e0b51001b51ce1b2001100f741001b210110e4fd2420101f601f620fd022ce1b4101b41f9a,0x1f781100fd02411f751f990e030e0100fd02900100f1402fc8c61f790e0101143121e02f79200112e14340b412fd24812101e02122b22211220e1f140e1b90e2,0xb9302030f15b9fc50303400f0f0e4f0f1010e130e1fd23201f14fc6f792f15230b9b9230f15fd02c0b0321341121f0b1e121fd2370fc90f9bf751e031e0fd239,0x1e00930e03fd24d0f0630f15f77fd24df720fd23c03f14fc700f723f14f1433f72e0f76fd23ef72fd2480fd249fd240090fd24ef991f1414001e0b210fd24ffd,0x2500130fd24262e0430012002e31122f142b12b4f622e3]) c l5 n5
  have l6_3:=lSF2 rd6_3 234 rx5 (dH rP 268 96 [0xe040e010e011f14140011cd001f9b1fd24e0f146f9a31044f782e1aa20e3121c111a101c1448fd02e3fd02efd02e30fd251fcafd251fd2531f9cfcafd2551f7,0xa1244fd253fd2552f7a04f9c00f71fcbfd02fb030c10e0c14b51a41440e011f1f1f1ff10caf25f7b0ddf4f01d001ca2f4ff10f5efd033f7bcaf5cf4ff5cf5ff5,0xfd033f63f741f98d0fd228f5040e820d3d30202d300dd0e2202d32b42b42b42e100d3d32d3d32f9d22ca20e22002d302d3b422b42e1d3d321d3e02b4d32d3e1,0x2f9dd3d322001f7b0ca1f7b101f7b0e18900100caf7b1fd0250018f261f7b18410fd025fd02508d01c1fc1f26f2601d0]) c l5 n5
  have l6_4:=lSF2 rd6_4 234 rx5 (dH rP 241 46 [0xf60f7b0f6401d0001f1c18f261f7b108d01fd260f61f26f2601d01f70b4110e5b2fd23200102f70fc6f41b9321f06f41c10fd236fd0352fd2370f75c1f06002f,0x611fd2624100112f64f10f6220f9a1f114ca424a8b4e1f01e1ca4caf71f790330e53fd0380025f152f7cf7cf9ef7d3f7d013f7c022b1b1f7cf152e2b0b9f15f,0xccfd02ff41f15fcd5f9e33f15e23e0227732b12fce2b1b1f7d72e0004424423402fce0e41cafd03ac1c114caca2ca400200dd0211af0b1e0f0bc6802042fce10,0x1c111c10fc9c14810fd26cc1e01100f9bc101e0c1fd03b]) c l5 n5
  have l6_5:=lSF2 rd6_5 234 rx5 (dH rP 174 57 [0xa82e1921c14f06c10a8fcffd26ec1e4840f06a8f15b1f15b12ca8410fd24f4fd03ca8fd250b1b1fd03dfd26fb1b1fd03db1b1f65cafd03ef65fd03f262b42e0b,0x1262b1b42e4f652e1b92fd2712e0b1f152e5fd040fd0402e2f962b1262e2b1f9c0c110188f261c11f4ef7bfd275c11c1041f2d0e34e1f0d4e10e0b4b444b8640,0xe0b90e024a6d10e3a624e030030030b900de03730de84e3c10e773f7e]) c l5 n5
  have l6_6:=lSF2 rd6_6 234 rx5 (dH rP 166 29 [0xf7f3492f7e94620e364f80f804f7f44f80e044f80440e3440044b60f2d14f14b3b3c1081810e5616710e11212b900fd04703fd0470b234e00044014b980fd048,0x3fd049fd27a1fd04afd27b312141200110e3fd27bc00fd04800fd27c6fd27dc1030335306b20e2f0f0b20e1b20f07fd04d30e13fd04e0e073fd2800fd04f30fd,0x4e0fd050005f9f39030b2fa00e23]) c l5 n5
  have l6_7:=lSF2 rd6_7 234 rx5 (dH rP 154 63 [0xfa0b29b29fd283b2fd2840b25fd050090e2b20e1b2b90e220e0b93b220fd285b90e14e0fd28500907fd284b92b9fd280f140b2b90b230603067f9f043fd286fd,0x287fd2887202e50e0990e04b9fd051fd052003fd0533bc73fd05200990e04c1c14e4c1f14f07f074fd055c1d440e090e0de0f420defd058fd0590fd28e06fd04,0xdfd051fd058186f70b4fd05a40fd28e0c000b3fd290fd290fd05bfd290030e1]) c l5 n5
  have l6_8:=lSF2 rd6_8 234 rx5 (dH rP 153 64 [0xfd2910e4f430fd2920900f66f434c1c1f514e2f510f5104fd2910c1b3fd280b3fd05dfd05e0f52f66f524f43f22334fa0bcfd06013bcfd0601330fd0601fd297,0xbcb23f43fd297b23f7c04410de40e0fd2983b2fd299f9e3f7d43fd283bcf2efd298fd29afd284fd29a03030b234b2bc140de0fd062b20b2dedefd06214de0037,0x40f9f7fd059401b21e25133bcbcfd29bfa10defd29b03fa133b2bcb21de0c000]) c l5 n5
  have l6_9:=lSF2 rd6_9 234 rx5 (dH rP 169 84 [0x10e4b2010110e2fd063b7b7bc42c2fd29110fd292fd29dfd29efd29f0fd2a0fd2a10e4900f43fd063b7fd29df66f43b7fd29e0e190e044fd2a2fd2a31cac1fd2,0x85c1c11cafd0661cacafa2f81fa2f51460f81048c11148b6411c110fd06614e08b64488342e17fd299fcdb9c7fd2aafd2abf827e02266909244c14fa3c1b9841,0x4fd05a47fa31fd062b9f8364a86e1fd055fd0681020fa4fa422f14f15f142f14aab3b7b3b7fd06961142]) c l5 n5
  have l6_10:=lSF2 rd6_10 234 rx5 (dH rP 194 83 [0x4f84c1c1fd06a814e0f8417422f52c1c1fd286fd2b544fd2874f527fd288f67fd06afa57f67f52fa5f4342d34e1fd2bbfd06a41443262b12e1620800ab466b41,0x6b4131211f0df0d1e2f0dfd06bfd2bec52371b91134171fd2bf117171e0b21e0f7e1b2b237fd2c0bc1b9311616fd2c1116171e0212121121fd2c012332e0332e,0xc12fd2beb91e06bc1161716b9fd06d9119211221b92f0dfd2c30b3fd06bfd06db38f712fd2be110012]) c l5 n5
  have l6_11:=lSF2 rd6_11 234 rx5 (dH rP 156 26 [0xbc4fd2c09fd2c511fd2c6121e0286fd06e4fd2c1fd06f080e14e064802f14f14b7aafd2c8ab3b08c0b3b0fd070d31fd2c94841b6841c1fd2c9264c11c11810e5,0x60e1de00604100202fa6d002fa6044124e69fa6009e166908b264e1fa7b3fa71b9c148c1fd2ccb9fd2cd4484166fd2cc186441fd05a4fd2cdb9c1c1fd2ceb947,0x1fd2cefd062c14c1fd2cdf8301]) c l5 n5
  have l6_12:=lSF2 rd6_12 234 rx5 (dH rP 257 23 [0x1b41166168a11f140e0a446e0f110e8b30b30e280e46060e1606b32b3b466b36b4b3b42b4b46fa462266418686c114de144b1fd26f6fd03ff65b762e7b12fd07,0x12e76262e0d32e3b9b2d3f96162212841c1b2411b9410fd2cffd2d0410b9c1c1fd2cf6fd0724fa8b346fa9befaa6fd2d4be1b96fd2d5fd2d61c1fa941c1be414,0x1fd2cffaa66fd2d81cafd2d4fd2d5fd2d91c1befab1be4fd2d64fd2db4fd2dcfd2d8fd2d94e1fd074ddfd0754f2df2d11fd0751e2f2d1e1f2dfd2d0fa81fd2df,0x1fd2e0186b314fd2dfc1f2d11c1f2dfd2e0b3f4401b3f45f2d4fd074fd075f2db3c1b3c1fd075b3b3c1c1fab11c14c1c1fd2e7fd2e8fd2e9fd2dc11f44f45fd2,0xeafd2ebfd2ecfacf2dfd012]) c l5 n5
  have l6_13:=lSF2 rd6_13 234 rx5 (dH rP 40 91 [0xb9c1c1fd2eefd2efb6448b641e0fd2e71c11f2d141f2df2d1fd2ea4fd0601fd2eb41fd2ecfd0601fac3410fd2ee]) c l5 n5
  have l6:=(LNa (LNa (LNa l6_0 (LNa l6_1 l6_2)) (LNa (LNa l6_3 l6_4) (LNa l6_5 l6_6))) (LNa (LNa l6_7 (LNa l6_8 l6_9)) (LNa (LNa l6_10 l6_11) (LNa l6_12 l6_13))))
  have n6:846=rd6.length:=by decide +kernel
  have l7_0:=lSF2 rd7_0 846 rx6 (dH rP 1615 20 [0x4404204088004410e010014424214088014414210e01212210e3304020e020e14402b1fd07600c22e044fd077fd077002dd2e30e04404204088004410042010,0xe120010880e02e0424424008041441034812214214461a1fd07804404804088404410e040201020e22a0fd208002e04244240080414410260134820d06060144,0x248140884144106101104121b0114214c122002e04244240080814140304134124424224088014410b11412042e844242040880144103404221002e444242140,0x8801441427013402e50e2b90e350b9c70e730c7930f6c030e030e1350e190e230fd06290e3f9100f4c0b93b902077fd20c0e030b90e6b930e3360060603e00b9,0xe2603060600b9c70350e23505f910b70fd20c0b9303e2b93b9030b90b90b953532b1f6c2b1f4c0072e1b1224242e600244230e0440040e1f920044020e520e0,0x220e580800404424004b240e070200220080802e24244242b12fd0794242302027200800f5c008a04404204044b20e020e42860f93068a7447422474472200b6,0x100770202040400420b0403060e01104140e21010e110040400420b0403020e01104140e410e010e4404420b04030e01104140e4101002e44242b122422b0423,0x212b8414230e020b90101e00e0440402b0004304410e0b00e0fd07a0e020e3220e01e043417fd210412b011431441011b0110fd07b1200171767110e01010e28,0x8040400424060e1446020660e520e04044240e34b24072262100171420232e3f6d424242420e020b9b12fd07c424230e244042040e0b00e0fd07d044b2020e2,0xdd0e17073224760220774467f6f462274306b9b0b960fd07e7447007e10e840400424060e1446020660227743467f6f462b0274306b9b0b960fd07e744700760,0x2207e10e420e4404404200fd07d0e1b0b240420272243422f6d42240b920224342b1fd07c0022622002e20e620e04044240e34b24070e840400424020e144b20,0xb9020e0404001142040302001031841880e34410e6404114204030010310410e5414002e4424224242001010e120b912fd07f414231104404204020e0b00e0fd,0x8004410e322001dd114417c341211431e0340e011b0110fd0821441121717110e0110040400420b040301120010e04410e110e54404204010e04410e3110010,0xe340400420b0403011010e24410010e02e4424224242001010e120b912fd213414231e143417c3412b011430e011b0110fd0821441121717110e011004404204,0x20e0b00e0fc004410e322001004040011424060011010e14410e377b641477424206b58086a0014142202020047331b9008280e040400424020e144b20e370e,0x20e14044240e34b2400]) c l6 n6
  have l7_1:=lSF2 rd7_1 846 rx6 (dH rP 1386 22 [0x71002dd207447422406b9b0b960fd08374472277b90e020e140400424020e144b20e377002020e07e0474424206fd083b90b96b074742270e020e14044240e,0x34b240e062006040400424060e14460e444040240040830144008400301020e260e2600440402400408301440e3840330e020e120e2440402408801440e04003,0x140330e32004224322042e0b12b12e06fd0842e46f6d2e1fd08524242e3422b042e0b122088021b842431203221421320040e020204040e1f92004042e000b,0x5808a01440e04003001300240e027464fd0867f3467fbf0477676767e11fd210717e06f6f71c37122b64147e142426760b5868a01441703722400473310e0202,0x3e09593003993e193993e2f5d97b9f962379f72696b12e0442b1b1f5d92724462244232e044234e0224422920029e029423242e0b1b12e04224344b631477117,0x6114674fd21967fd21a34220e04040e5424004140e0101002e44242b10e020b4424212fd087414230101e00e0440e1fd21b0e0b5420404410e020e611447011f,0x95110b54214144112001b6171e10e010130330e390e3b2f3500350e4f73010030f6e004040040200430880e043401b80e010100b1b1f730010242fd089020771,0xe0144b64214018a810b5144141211030017170e0101f0718b310881b1b1dc0072fd08b3002e5442b1b1f6e01017244002442300440034040040044020e020e6,0x12fd089027710dd4e1b7b7442200771700b770dd311231e3331e02211304404204008a800b504410040200130e41f0d0808802e34422001010e0442442311441,0x134041141144121717110e0110e3a0e230e0f4e00af400e2a0e2a0e0a00a20e330340a0220eca2e1a3342f4d2aa22a2e1a22f40a2ae0db22f25a0af5e10f25f5,0xf0b002392e2ae02342e4cb2e492f97ac6a7b0fd08d917e1f74ae0f9822347e9b0b0220e0404604240080300400600441004802014b41424461b41f4e61a1afd0,0x8e04840b9004080043003808404410e0402010e4a0e04042042400803004002004410e23480014841a418114310381841441021011041e2a114fd2291424aa10,0xe04044240080804140e04020e034124242e142e14308801441021412042b12204404204008a800b5044100404201002200144b642140fd22a8a8fc10b5fc21b8,0x47431427013407e1f5f722]) c l6 n6
  have l7_2:=lSF2 rd7_2 846 rx6 (dH rP 1519 7 [0x904b240e14040e24140e0101002b1e04b14b1e54b140e0a0a1b4f27414b130101e0004b2040440e1a0e0b504410e0b120e5147141447011a110b514411b10071,0x7117170e01014100f60101084404204408800304410e01cd0090e010200f611fc30f1f0f85ce0fd091010e220d30e3d90d30f600e0f61cd0e190e2fc400fc5fd,0x232fc60fd0912f3610f610f1f001fd2350010f61b680e190d0008f36800cd0d00100fd2370010e190e31144b34214018a81014410210e01f7510fd2390f7611f,0x77d01f361081f1c01cd81e10fc701100fd23e1fd23f1d008f1c80cd1e10fc710d00d000cd88f99010d00e38fd24280cd1d0d0109d00080808f360cd80d010800,0x38040e090e2f10804400a4204044ce0e12b600f75f99060e2ce0f6200340044044004402c40ea1f9a01090090f780e610104e1004402df0e190fc808201121f7,0x99f1000118fd248200f10cef85fd249032fd239fd24a8a4e09933b2b29e0f76fd242009e10099f069f06fc9b2b29f9b32f77020fd24df060f85ce0fd24e0c210,0xf1001218a1e0fc3fd2351f1c1f1ffd24f1f1cf78fc8f53f10f06f061e2f1ff4610e33400440e4b20e2100101e0b5100b71fca001b51ce0e111fca10404fc511c,0xe00b211b21e00b30113b31f1000110e1b60e010e390e210010122fc710f1f0f85ce1b4f1f01ca1f46001b41f9c0110b51100f461fd0911cadd11f621fd24af9b,0x1010104404204008a80e04410e02010e190e2b40fd02900180b438241122fd255f2802208b444b4aa4224c644c60b6b60e0c6b4c6b48b6100f110f37c6f281c6,0x180601f28060113401441441144c411b41101101c621f7a18a4e02b43399b22e4112fcb2e13121b4218a0b4b4002b40f5400f86f28f7afd259221102020e740e,0x30fd2550e3b5404040431404001020e720040e03010e1b54040404214040e3a0e0800b580e0f1550e2f700e1a0080b9fd09c0e5b9b000350035001f4f0e0b40,0x10330f500800b50080e0a80030b901030e01060eb3306031801b5810f71f170110011a0181e5b9b011351e10610e01311f6318b40b50180b4aa8b403b9b931b4,0x353b41fd09e0660e0331001b4e05b4e13e1b4f8700a0a02b10e020f9df506f63b4f64060fd09e3100a0fd260b60100f4100676f62001f87008080e7b930010e0,0x10110e011800801101b91300131e131001e46011031808051e00101e1b9311b21106101e051e1008080e7b9300110e110100220086a0806fd2626b40e060b43b,0x93b916fd09e313650101e00080080e2b90303010e060e41800801101b9131e2600b61001e10e01010110011010e2b2fd09f00350e2f420e0f9a01010e1f4f00b,0x230e3101f17f01fd0a0b4f71fd263f70fd26418f782c2f0a10a01f0102b1002f7cf50fd2640e03a110a0fc802b1002f9e60031b9112b011b2a1e461f791e131b,0x1b01fd263512b211b2131e2b01b01e12b1020f106b40a0a08f7ab0c00a10f173002b12f7d00f63fd26403676fd249060f106fccfd0a20a0aa0c0fd0a3fcc00a,168809049]) c l6 n6
  have l7_3:=lSF2 rd7_3 846 rx6 (dH rP 2043 46 [0xe1fcdf22b77b7fd24af8703e04903344fce3fd26b43041441aa1221a3cc39f29f299f29fcb003e102334202442420414410fd26c20ae12b4b4fc922b42e4b22,0x2fcf9b2990afd26e0fd26fb21a1f657f9bcd1fcf844ab24320044288b20314410340122100b2922b2b2009b222844ab24321144288b203144106601340b2c6b2,0xb0221e1b0b2220fd271600aa0676fd24e6b0b014841b04121143103818414410610110421e1b0116b1060fd2726fd27300a0afd27400410fca0e0a101300fd27,0x5fd2760fd0a3c00e0a01f7e00a10f460e3f540e1440420404410e2a0e620e011f1c110144f7f421414411a11001a1e2f461e10e04844240010038480e1104140,0x110e040101144842141038184144004101e2ceb21e0fd2741e1b314844241e001384811b31e0414061011046b1b1b811060fd2796fd27a0110a0a10e0484424,0xe2384800104140e2101844a42244288b40314410b6101b42b60e0b4f9df7cf9ef7db422fd275b40202110a082b1b230aa02f642a2a28b42fd0842b4226622fd,0x27bfd27cb428fd27d8a2b12b12b4b1b1fd0a6b4fd276b4fd0a7b422b40448420400308a080404410e22010e42900fd0a80fd0a90e220b4011448421410318a18,0x141441021011cd10e01c1fd26011fcd1fd26fc11e3f7e1fd0aa01101cd10a08fd0ab7f38f9c0aa031f410080800404424004b840e0b60200620080802e242442,0x42b12b8424230202b6200b99043909449933b2b29e0fd27efd27f90909e1009f069f0609909f069f0699f069f06fd280b2b29f9f2214321b4442b43399b22e61,0xe02c61c62c6212212fa02e103e049033434fd2833fd26b4cc3b5004144122122163cc39f29f299f29fa0003e10330121101041e042412421b541021e14410210,0x1e12102334202442422b501414410fd2842022b422b4b4fd28022b42e21e0221b222fd2859b299023002fd2860fd287b21213121fd2887f9fcd1fd2850b00e0f,0xd0ad03f060fd28950ce0fd28a0b5b50fd28bfd28cfd28d0fd28efd28ffd290fd291fd0ae0f060ce0ce00fd29200f660f510f520fd296f06cef060fd297f06fd2,0x98fd2990fd29af06fd29bf060fa1cefd29dfd29e0fd29fcefd022fd0220fd2a0fd2a10fd2a2fd2a31fd02521b4fd0af1321b451e2fd28bb41b4fd2a41b5b52e1,0x12c61fd2a52fd2a621fa222f81112c61fd2a92fd2aa21fd2ab22f8211c61c61e222100b50e1b000fd09c030e1fd2920fd2a50e12cc00f83f0f0035001f840e02,0x10f1550e2fad00fd2b23020e1fd0ad0e0b500fd02c0201030e01020e130e1f660fd2a60e2fd2b4302001b51011fd02512131f511e1fa212112cc112f0b1e102,0x10e0fad2011012112102b4fd0af220b5112e11235321fd0b00fd2b620e0b4233b4f5222b42f81100122332f671b00101131e0fd2961e001551fd2b801513110f,0xa5101e121e0b2fd2ba1151e00e1b50e13090e1fd2970fd2a90e4cc03010e020120e1fd2bb553f290b5fd02cfd2bc050fd2bdfd2befd2bf0013312212216633f2,0x9e0fd298fd299f29fd2aa00fd2b2fd2b4fd2bacc02201201b510113121fd29a1e1fd2ab102012121e102101121e22102b45320b520021e03310fd2c02022b42b,0x42b4fd29b22b42f822e11e0221b222fd2c10e030e5fa1010e22b20010e010110e011011fd2c2110b51005121b200131e26131e2fd29dfd29e11001b201101513,0x101e1fd29f1e00502112b211b21b2110fd2c3101e051e10e0900b50e1fd28b0e1fd2a0010e22fd2c400110e11010062b12b4fd2a102d90202b520b42fd2c52e,0x3fd2c6020252e312fd0b0313250101e00e2fd2c70e0b50e220203010e020e020e020e21011fd2c8110b5100fd2c9121fa61e220016171e0fd2a2fd2a301cd011,0xf671fd2c10101904b240e740404140e01010022b1b14b14b1b4b10e0b40b4b1e2b4fa74b14b131b4f27414b130101e0004b2040e0fd2cc0e0b5044004410e0b1,0x20e514714011fd2cd110b5144714411b100717117110017010163b53b5b50403e1fd2cefd2cf4343e143431e040411fd2d0fa812210e040e4440402f37004300,0x4401b50e020100b20e010d7d4fa9001041b81e244c5412cc114304410cf101e0c5b21e0faa1fd2d0fa92faa121fd2d4fd2d53130fd2d601fd2d7131fa806f380,0xb4b4002b40f5400f86fd2d8f86f28fd2d9fab221e30202]) c l6 n6
  have l7_4:=lSF2 rd7_4 846 rx6 (dH rP 1386 42 [0xe3100400310e5fd2d804404e12006fd2d9fd2dbc0010210f17f173121f380c0fd0b3fd2dc00fd2dda0fabfd2de2fd0b4090e02049900f2940fd2dffd0b3c00f,0xd2e0020fd2e10c210e710e010e014411f4400410f450e2110b51c00e041031e061e2f4511001b20440f44b540e010fd2e4101130e810e010e0110e0fd2e5fd2e,0x60fd0b3c010e0201fd2e7002101f460e21101fd2e9110110b500161e0f4601cd011fd2de01010e8404424004140e41f1f0fd2e5fd2eb0fd0b3c01001622b4b4f,0x1f0202b42e4ba4a423424212f27414231e10e2f540e1440420404410e0b50e120e620e21fd2e7b420e0400fd2ec101fd28a0e1440420404410e01cd0e09fd28b,0xe110e0fac1fd28cfd2ee0f1f0fd2ef0f85ce0fd091010e420d30d30fd2ec0e0faccd0e09fd28d0e3fd2f00e0fd2f100fd2f2fd2f3fd2f40fd091b422b4020b4,0x20b42e002022f1742423d32d324242fd2f5d32d312f27414230120ca1ca02b520110e0d9b602d90d3d90d30d90e220b4d30d30d30d300fd2f600fd2f702fd2f,0x8020fd2f9d3e102d30d32d320d3fd2fa0fd2fbfd2fcd32d3fd2fd0d920cacaf3620fac0fae0fd28efd3000010100f360facd90e290d00d00100fd3020e19fd28,0xf0e410e01011f1c01e0f751fd27efd29011f361011f1c01cd1144f2f421414410210e010fd30501fd306d01e20fd3070101f1c0cd10cdf990cdcdfd27ffd2910,0xcdd0cd010100f360cd0100fd3091fd30a1d01e10fd30710d00d0010d00e21d0d0109d000d010b3fd0b71e0fd2eefd3001f1c1f1ffae1f1cfd30bfd30cf53fd03,0x5f53f10f06f061e2f1ff4610e334004404e102fd2f60e69fd29200fd30b0e51fd30e0109ce0fd30f0e61010e1404e202fd2f70e29f6600fd30c00201f71321f5,0x30f51f53fd310901fd30f10fd311200f10cef85fd31202fd305f52fd035fd3132fd306020fd314f06f060f85ce0fd3150c210fd316021f060e13400440e3b2fa,0x10e310e1101e0b500fd2fa1fd29df45001b5001ce0011f4510404fd2f211ce1b2fd29e1e3001b20fd3170113fd2f51fd29ffd31800110e1b50e010e29fd2a00e,0x310e11012fd3071fd2a10f1f0fd3190f85ce1b4fae0ca1fd2a2f46001b40110b51fd31a1100f461fd0911cadd11f621f9ffd2a31101011fd3131b3fd30b2c2f0,0xa10201f01f01020fd0b7110a0fd30c20e9404424004140e010110011f1c110144f7f42141441121100161e2f4601011fd0b8116b6b4e1020b400f11fd31cf01b,0x4f014b44b43fd31fb44242fd0b9fd0b914141e220e2f540e1440420404410e02010e09fd2a40e3b40e0fd0290010b410f700f110f861fd2a5f86f37c6c61fd32,0x10b401f28fd31c0fd2a6fd2d81e134014414e1fd31f101011c612fa211fd2d911b411fd320c600202011b4b4221414e2b4fd0b4b4c6b42f812b4fabb4121b42,0x210e130950e0ca0eb330fd3210eb33003500b2fd3220e020fd3230950e2fd3240033020303fd03d030ecb2fd32200350e0fd32501090e1fd326003fd32700110,0x10051b2130331051e10f4f50b2f8403500f4200fd30e01013030e210500b2301b2310fd328010e9402f3700430043401d70e0101002b1b1fd325001fd329f880,0x24b422b10e020b42e3f194242424214140e024100]) c l6 n6
  have l7_5:=lSF2 rd7_5 846 rx6 (dH rP 1639 112 [0xf0102ca020fd32377100fd32b0011f0b110b5144742141441412110300171e100170101f17f71f01f70fad5f17fd30ff01fd320f882f192cafd32455fd32633f,0xd32922fd32bfd32cf15fd32df155e02fd32eca2003e5fd32f2fd3302ca2b1b1fd328007fd321fd32ff880f47300f5022b1002fd331fd32122b1b1fd327010172,0xe0b12e0fd3302e0442344244230e1fd3320e134004404e1020ea102cb020fd33302ca02fd0bc7710ddca2fd0bd0fd334fd33532ca0e5b50e1f1a0e0404404214,0x40e0400201fd3373fd0bf70ec40400424004140e03004010e01001420fd321fd3370fd0bf300fd3212100114023622b1002fd3382e044244244230e3fd33900,0x4e30200dd0e2102400fd33a00fd33421e221e221331e221211fd32c231e12131121b0e012cc1b2f0b1e2fd2db1fd3101e1232313315fd32d353513211cc3351c,0xc2cc215233113131e2221622b1020f532fd32e2e1f194242424214141e22040e0f0f0e0b50440420404410040200130e6100f6322b12fd33d2e11010e02fd32f,0xfd3302e0442344244231e1fd33e1e134014414e11200171e27110110ca767fd2b67fd2dcfd3120fd33fb5fd2dd0fd340fd341fd3427e041422424214142e1043,0x10e840400f19042402004140e1334010200bc1772002e1022004323b422b12b42e0442442442372071fd343b4120e1117fd0b8dd0fd0b4fd344fd345fd0b4fd0,0xb44e322f877f677fd2defd31322a44b2b2432004144103401221b29b22cc2b29b22200b2b200fd346b223421319121101011424124240211414030421e002b4f,0xd347220b5244242041441034022b422b42e192e1922a44b2b243211414410b2fd2e101340b2b0b22cc2b2fd2dfb222b2c61e2bc7fd348b29170fd349fd34afd3,0x4bfd2e1fd34c0b574474214144122134067cc7fd2e0fd3157e32e11b01e02cc1e0fd3161e04a4412114314410c2101104116b1ccb10c20fd34db1e0c2fd34e4b,0x14b1322424214141e22040e210e2104044240041400110e04010101101447421414414210e0171e100171100fd34f07131e0ce1b2fd2c21e1f441e144a421414,0x4004101e2b61e30101e0bc114bc41bc1bc4241b211bc0414110304cf1e02cf1413fd350313bcfd35111b31e4fd3181e04a4424114140fd2e41011046b1fd2c3b,0x1b1d7110fd2e40fd352b1e2fd353fd3544b14b13b1b142421d71b11d7f27414b11e22040e2440420404410042010e6101fd3553cb13fd3561b1130e610404424,0x4140e21010e34024144004001430e6100200fd35701bcca010e7fd3580f430fd359fd35a0e0caca01121e2212e01e021e02ca0022b4aa4b443b4422414410b,0x4101b42d90e0b4f9db42fd2c52b4fd2e5b40202fd331fd338fd33db411020af6422b122422cc22431441021412042e1b12b12f882fd3372e362b4b42b422b42e,0x532e1fd35b2fd35c22b12fd35dfd3582e0ca2e0b42ba2fd27dab12fd2c62b1fa7b4b1b1fd2d5b4fd2e6b4fd319b422b422fd35e22fd35ffd3602b12f882ca2e2,0xb12b12b12b12e2fd34fb1fd350b1fd35522b1fd35722ca262e3f192b10e020b44242b12fd3614242302027200fd35bb1421b1622b4b42121b42e3fd35c2e1fd3,0x612e1b123fd359121e02e0b1b12f27622b1b42b422b42e3fd35d424234242fd35a2e072e00e32fd2c7009fd2cc0fd0a80fd2d70e220b40440420404410e22010,0xe010f0f0e0a02090fd0a80fd3620e220b42020fd0a80fd0a800fd33200fd33902020929202902e10fd0a8fd3510fd35622fd0a80cf20caca]) c l6 n6
  have l7_6:=lSF2 rd7_6 846 rx6 (dH rP 1473 118 [0xb50e1a0e340241440040010240e020ea404424004140e010100622b10e020b42e3f1942423424212f27414230101e0001e0fd26011fd287fd2c811c1fd2cd1,0xe2fd2e71fae01101cd1144a42141441021011cd10e01fd3441f0bc11fd363a1fd3641c11e2fd3651fae1f1c11cd1c1e11c1c11fd333c1fd33ac11fd33ec1fd34,0x3fd34511c1c11c1fd346c1fd03a1fd348c111c11c11e2cfca10cfb5f0b0ab6af41b6fd2c97fd2e9fd31a11422417434fd3661d70724043177117fd334112e110,0x1140232e14e10088244230e14e108a80440200dd0e077b6414424206b68086a14142e10431007100dd04e168a86442277044040240880144004001430e12002,0x62e0424424208081441021412040e0404404200b68080a1440040010240077b6414424206b68086a144107240431220e28080e34e10e0d244020e0880840030e,0x440440e064402630a100230e620e5fd0c10a0e220e460e2b40e1fd0c20e1a0e068a802060e9dd04404024008800b61440e01080e560e06602010b80e030b20e,0x410de00b8b8030e0f4f0e1530e3de0de8080e1880010e3f500031221213fd3692b9210208b323c6b4fd369c50a06902602fd36a0a0b0c503843b30e3f6330080,0xe11a00620d4fd0c302f550e3f8780840e24404204844a0e020b30e0ce0b380841100c6b444b4c6fd36c4224844a0b6b60e0c6e100806fd0c2860116e10b46064,0x4fd36d4224644b882b60e0fd36af550e0a060660800fd0c180e290e2fd03504404204044b80080200aa0e0b30e0b30b3606b30e020e220e46e0060a0a8006b6b,0x360660a8060e160ea40440430300408030e0be140400b8300841020044040240040830144084001020e060060060bc180801610808660e040440420db0040803,0xe0b314040e110840e040440420e1408030d114040e08001080e0fd2620e04040e12042400803004002004410e0802088080b400b930880f64044040240e0408,0x300b61440e0808020e52900b30b30e220b30e04404024004408300b6144080e01080040400464004460e26068080e18803b8f410e5a04040e06940e030e2fd36,0xe0e060e5a04040e02240e030e220e0a0080034080043400fd09c40846440e0b6020e460e0200606118084002424224a2a4282e1c644202b60e0820342824424a,0x84244b80620e0b42b0fd36e2002e20e18480e140442400604840e06020b680840e2440402b0004380440aa0e020b30e1ce0b8ce0b380841100c6c6434b3c6fd3,0x6c4b32b02c643844a0b6b60e0c6e10e820e5b60a0e428080e2d20e734004e202800800840030e16004404e102a0063f560020e0a3fd0c6200b60e0]) c l6 n6
  have l7_7:=lSF2 rd7_7 846 rx6 (dH rP 1393 102 [0x60b800b3b83a00200118080e0f564fd0c744242b84b84fd05bfd05b0a08b6b60e320e54044042b80b84040300200ab6fd0c80e0820b602824424224244b80a80,0xe0b42b3fd0c82002e1b3260e660e2fd0c90e1b60e3fd0c2a08080e190e0d20e33840e0b94004e2200af1706902602fd376a00620d4fd0ca02f550e090e2d1040,0x44240044b80e0600620080802e24244242b82b8424230e028b600806b6860116e10fd0c960644fd36d4224644b882b60e0fd376f550e0a0606b83608280e4202,0x200204004e20e0a600fd3780e38280e4220e2202a800ad1028068a002060ea8080e14040042400904b84b30e2aa80b60200800b6008044040246440e0b6080e4,0xfd0c260e3660200a02b0c50843b30b380820e020e1b30fd379c530384004004e20e38080e14040042400604640e0b60208800b600804404204044b80080200aa,0xe090e2fd0350e0b30e0b30b3606b30e020e180820e66e0060a0a8006b6b3680680060a8060e160eb30b90ea33060e9330035005fd37a0e020fd37b0b90e2330,0x20e630330e29fd37a00350e0fd37c0fd37d090e23fd37e0b80b800f4f53050e2de0de050053553033505b8e13030e25050093035350fd37f0fd3808080e2402b,0x43004340b8b80e0702002b1b1fd37c007024b420080802e04244242b14240e024b60e0d2220fd37b77fd37d0e080fd381fd3828fd383a01100b644b642247,0x447422b6703007702022b1b1fd37f0076fd0cb300f5020e1622b1b1fd37e020272e24e1244230e1fd3840e134004404e1020e82020d222677fd3800e180a0800,0xf0b0e04044042b84040e040020e08080040400424004b840e03004020e0b662200224023620e12e044244244230e3fd385004e3020020e0b922fd369112fd379,0x223e05332fd3862623e02232e03e02fd387b0b05b922b9b933b0b96b96b922b02323e253632323b0b033b0262622b023e053635323f68226b6f57233fd38a7fd,0x3869202628080e02e04244242b1424b62e03204f56f2f0fd38b230672e0800fd38c80a0e14404204044b80040200330e22f68903b64203f577200f632002e202,0xe0224e12442372fd38df2fb63403fd38b6722fd0cc2fd06e0fd38e0fd06e73340744fd06e4e1220011fd0cc7fd38770220676686a0806f0f0077b64b6422424,0x274742e1043b6008080e14040042402004b840e13340b60200bcfd0cd772002e1022004323b4200b12e144244244237207fd0cef80b3fd0cc20e1fd0cc77fd0c,0xc00fd0cf0f800f554e322f877e0118080242422424022942403042b622820fd391028a24424204244b8034022b42292e192e16]) c l6 n6
  have l7_8:=lSF2 rd7_8 846 rx6 (dH rP 1420 22 [0xfd0cdbc7860fd392068a74474224744722b63406767b9b97e32e16b18080b1e04b14224242b14b1422b6b632040324b60230030e2be004044043340400b83008,0x4fd393020800874474224b644b642b60e011007e10e4660e160440402464408400602011bcb8808066bcb8bc4bc4bcbcb8bc424266b8bc04b84b8b80304b6e1b,0x3bcfd394600db0e2b3004044042db4040e130846b1b16e08080b1e24b14b1b14242b16b1e06b8424b1b6e13204800804404204044b60042030e4b80b303b64b6,0x3b8fd395b3b63403b8b6b30e3d1004044042b84040e0800b60808008004024b84400400b6430e090bc0e0f5700200400fd0cdbcb60b60e560660e0b6b60b611,0x2e2b322b62b62b60e1fd262020e2204040e1424004460e0802088080f642f190022422b02243b144202b6432042e0622622662262e9b12362e062e1b1b12b862,0x2662262e2424424262e072e00e19020b30b30e2b302004404024b8440e0808020e3b60e0b59020b30b30e2b30202020fd0d00b300fd38400fd38502020929202,0x902e10b3fd3940b322b302b60b6b680a0800b50e14024b8440040030240e020e340646440e2606004404024644080e06080e1b6440b540646440e260604e5040,0x4fd38dfd38e4f80f804e364046460464fd3954fd0d140b60b68b6a080cfb5f41700b6b6422477434fd3967b807240437e36fd38b7220404004204088004410e0,0x1010e110242f11020e1144b64214018a810b5144141211030017170e0101001fd0d23002e3440101e0440e124423004400340440e144020e412f11020dd04404,0x204008a800b504410040200130e412e344001010e0440024423114411340440110441217170e0110e14044240080804140e04010e01412424224224088014410,0x2141204002e2b4f1962e28804404204008a800b50441004042010e1144b64214018a810b51441421011401700114a384b9b9880066fd0d3c0fd397c0c0f30c04,0x4fd0d3c0c0fd0d5f30fd398f30b3fd398fd3990441fd0a8043401b30440e211b211b2b31e0b310441e001b360f894b631471e071e1fd39a744117110e4404424,0x4140e010100220e020b42e2424424212b8414230101e00e2fd39b0e0b50440420404410e020e41011fd39c110b514474214144112001b60017010104040042,0x4060e14410e0101800810e2fd39d40404240e560414003040e02010e04044240e34140e0101002e442442420e02061241423010102324110e044042040e0fd0d,0x70e0fd0d804410e020e4dd]) c l6 n6
  have l7_9:=lSF2 rd7_9 846 rx6 (dH rP 1952 57 [0x114417fd39e4214011fd0d8110fd0d7144141211030017170e0101040400424060e14410e01010e110e2fd39d404034240e5604140e0201044042040e04410e1,0x2fd39f001fd0d80060e260040400424020e14410e210e010e11214244241160101e141402010e24044240e34140e0101002e442442420e020612b8414230101e,0xe044042040e0fd3a00e0fd0d804410e020e41e043417fd39e412fd3a11143011fd0d8110fd0d71441120017170e01010e8330e3300b2f350e020fd3a20230e,0x3305b200fd0d95020fd3a3040400402b000430880e04401b80e0101002b1dc001b1b830e02412faf0b834210fd3a27100700144b64214018a810b51441412110,0x30017170e010104040e430840880e04240b20e243401010110110e04040e74240e1fd0db0414f2ac002012c218108811fd0dbf0ab8302010e04040e430040100,0x4240e340310411012b1dc001b1b830012e44242b1b1dc0101e042420e020fd0db2212b8414230e0440e1340042040e0fd0dd0e0faf0043401b8020e812e0faf0,0xb8326710dd71001447124214011faf110fd0dd1141431001717fd3a3771010dd00110e12020050050303020203e00e2350b2fd0d9020fd3a402b20b2332e2030,0xb2020fd047b2fd0d932350440e0402fd0de00430e143401b801010e7b2010110e04040e74240e1fd0db04410201f2ac00440e043040e044101010e81e004040e,0x1402fd0df00430e343401b8010e2100112e44242b1b1dc0101e042420e020fd0db2212b8414230e0440e0402fd0df00430e0fd0dd0e0faf0043401b8020e8122,0x1447124214011faf110fd3a511b841431001717fd3a47710101001104040eb424020e14410101001e0214242c21fd0dbf0a1020142410101e4b8414130013211,0x213211331e62121e021231e722104404204008a800b504410040200130e41fd3a63b9c00808800fd0480201040e0f1a4001101031841880e0424020e14410e31,0x214241e0010e042411fd0481e041402010e040411010310410e04240e3403104002e442422001010e04242020fd04812b8414231104400242040e0fd0e00e0fd,0xe104410e322001dd114417c31e034004214011fd0e1110fd0e01441121717110e01101321232315355113315353e11e621212b211fd0e23351fd3a72fd3a821,0xe2fd3a91fd0e313130043400f1a01402fd0e400430e04410e31e00e220e01214241e0010e04241e1fd0481441021004400142040e04410e3110010e34040e014,0x2fd0e500430e343401b8001e00e02e442422001010e04242020fd04812b8414231e143417c300412fd3aa1143011fd0e1110fd0e01441121717110e01100440,0x242040e0fd0e00e0fd3ab04410e3220010040400110110104240b20e14410e7fd3ac40403fd3a9c00fd04802104240e54140e240460424008030040e1100441,0xe0340801010484004204003808404410030e0402010e2fd0e600f2ac000b9008a800c000fd39d0e2fd3a6fd3ac0e1440e0fd0e600fd0d3c00e0404204240080,0x30040e010e04410e313408110e3440e1b5010e21f1a20e010e01100148412421410381841441021011310041fd0e601010e0404424008080414110e03004010e,0x11340124242e5422b02243088021424312032114213200400b1dc22010104404204008a800b504410e0340040200130e41144b64214018a810b511b841414121,0x1031e0340017170071e001011be71e36fd39e1e3c31fd3ad7434171e2]) c l6 n6
  have l7_10:=lSF2 rd7_10 846 rx6 (dH rP 1388 101 [0x1030e030b20e410f2e00f4830e53fb001024006602001066960f6900402b1b1fb0007fd3216f69b700300b00b90e060e26606009003006090030e130fd3b00e0,0x3090e250e0330be0130550e0509005050e39fd3b101606002e10e16fd3b0befd3b100fd3b263300633650e430030060e020e530b90e633060621001140232e24,0x4244002442300b2e1131b23b290b2090b20b290e0b2b2030b239509b29b20b2b20b205b23301b29132234213b9b237e0190e0b2f0f0e13500b2fd3b40e020fd3,0xb500b200b200fd3b60b20e320b20e030b20e220fd3b70e0b2030e0fd04d30e1330e2b2f350e020fd3b90e0330e1330e25f350e0fd3ba0fd3bb090e4330fd3bc0,0x90900500503030e250500fd05d9093350593309fd05d9fd05d03050e2fd3bd0fd04e035053530fd3be0fd3bf33030505050550e1950e4fd3c00fd3c1090e49fd,0x3c206005332b20b9b90e1336b205b222fd3c3b25b2050b2e230b20b20355b230b25b25b200fd3c4b2e10b2b20055b20fd3c5b2fd3c6b2fd3c790b200fd32200f,0xd37a0e2fd3c80fd3c900b2b200f35b29509b29b20e2fd3ca0fd0500fd3cb0fd3cc0e09fd0e80e33500b2fd3ce0e0fd0e90e29bc00200b1fd3bafd3c000fd0e90,0x202e20202e3320e020b9b23230e02060e22d60e0b00e0fd038003500b2fd0eb00fd0ec020e02002fd0380207fd3bbfd3c120e0600fd0ed32290fd3d2b9b0b9fd,0x3d30fd3d4b233b20226fd3d50500fd323fd37b22fd3d6fd3d7fd0e979900770202030e3fd3d80b90e220635fd3c82fd3d6c7920fd32420fd0ed205fd0ebfd3d9,0x35fd3c92fd3d72f07fd3b6b9fd3bdfd3ca020fd3dafd3db03e05b230fd3dc0b25b2fd3dd05b1fd3befd3cb00fd3de6fd0eb50062b12fd3bcfd3c20202fd3df2,0xfd3e02e3002e0300233250e150e420030020e020e2202002fd038027fd3bffd3cc20090b00990e44340d4fd3e10e0c20fd3e20e1fd3e300c0c004c040e14040e,0x2f07044c00e040f070f07434003300440e144340e1c20fb10e2fd05190f3509900330330e7fd3e50fd3e60e3fd3e7035353050350553050930353550050fd3e8,0xfd0ee0033505fd0eefd3e9fd0eefd3ea050050e25050e3fd3eb0fd0520fd3ec0fd3ed90d60990e64340bcfd3ee0e070e0c2002b1fd3e50070b14b1e34b14b1e3,0x4b140e0f070f07b14b140e0b1470e09fd0e80e2f0f0e0fb2004340cbfd0f00e0b10990e2fd0e9b1fb20b107fd3e60e04747e54470fd3eff07fb2f07fd3f00fd3,0xf174474c2b17703007e10e0c20c22fd3e3f07f0afd3eb0f070fd3f2fd3f302b1fd3ec007fd3b0fd0f030022b1e344fd3b0b1b1fd3e70c20c27c2b1e14400c244,0xb130044003400440e0440b1200990e5c200b1fb20b167fd3ed0e0949409004040e244d40e0c20fd3f40e1fd3f500c0c004c040e14040e4f0704c040e0f070f07,0xc54c540c5004040e244c50e2c60e0c20e1b9c2f07c24f074c2c2f07c24f074fd3f5f070c20f07c6f07f0a4f0740f070fd3f60e09904940e14040e24bc40e070,0xc200b1e12b1e04b14b1e54b140e0f070f07b1c2fd0f04b14b130c20c27c20049040440e1f0f0e0fb2044cb0e0b1099020e5c2]) c l6 n6
  have l7_11:=lSF2 rd7_11 846 rx6 (dH rP 1111 53 [0x477474470fd0f1f07fb2f07fd0f10f0f7447c2b1007e70e0c20c20030e0b90ed6006006060600d4031050d40e2b2fd3b4009fd3e10e4b401090e49fd3f708210,0x20fd3b5fd3e2f861fd3f810e2409fd0f200430e0d4f420e0b30fd3f8090090e0fd3fa0fd3fb010fd07510e2b2f3500350e1f9a010100b20e01086f78fd0f3fd,0x3b6fd3e3fd3fa1b41fd3fd62b1b1fd3f700fd3fefd3fb0d40e04044b340e1b30e0b3044b30e040b30b3800480e0301c00de00310c00e7b2300c00e2de0e2de01,0xfd3ff0800880e2fd3fffd4000e0c00b408fd3b7fb1fd4011b41f110fd402044043040e044340e1b30fd401030e030e0fd058fd403001010e2b2030e41011010e,0x312fd402fd403030030e0b90e610e0330be030330e2b2f3500350e4f8a01090e43f580421020fd3b97710e02b1f8a7be2b1f587300409fd0f400430e2bcfd406,0xe07090e0fd407fd40800fd3bab1f8a0070b14b1e24b144b14b10e0b30b3b1e04b140e0b1470e1409fd0f400430e0fd0f50e0fd0f60b3fd0790e0b10e1b1fd0f,0x60b10fd3bb710e0744747740fd409b3fd0f6b3fd40a0fd40b74474fd40cb17703007e300770fd40c0fd40dfd3bdf0afd3fab310b30fd40efd40f0fd3beb1dc00,0x7befd0f7300beb1fd3bcb1fd3fbfd403f58b10fd407fd4080fd40c7fd410b1e34e100b1b1fd41144b130e134004404400440b10e4cb0e0fd40d0900b1fd0f60b,0x1fd3bf710e0304fd3c3bcbc1fd41210b7c73030bcfd41322fd4121413b11313bcb23f42103010cb2fd41343b133bc0130cb33f48fd3c45503b25030505ceb2fd,0x3e8de10301fd414030330d8fd4150e3b2fd3c500350e2fd416010e290e235fd4170b3fd3c6fd3e9fd41810301fd41930bcfd4150501fd3c7fd3eafd41a10fd41,0xbfd41c950fd41d10fd07910e2b2f3500350e410e0100b1fd3c0fd3e50010f580b1fd416fd418fd41a1315fd325fd37cfd41ef2efd41f0f2e03b23b20e0de0de0,0xe0dc010e0fd420fd4060e1b2f3500350e0f420e0fb30e0f8acb0e27f8afb30f580fd3c1fd3e60e01e600fd4211b213011fb3110fd42201dc1105001fd37d1fd4,0x230e010130e4fd424090e130fd41f01fd3c85fd41e1fd4259fd4260fd326fd427fd428d80fd421f2e0fd42903fd3c95f2efd423fd42a3b25b290b20fd42b00fd,0x42c3d8fd42db250b20fd42efd0620fd42f0fd43010fd43103b25b3fd3cafd3eb1de0de01fd4320b1d85fd3cbfd3ec00fd433fd3b100b1b1fd419fd41dfd43435,0xfd4355fd3b1fb0fd3c2fd3e7fd3fffd0590101fd436fd437f4cf5dfd327fd37efd427fd42a00330e1fd4380e050e430e0f58cb0e710900fd439fb30f587fd3cc,0xfd3ed001e6511b2fd43a113501100fd43b10e015011013fd43c11f2ef23fd43df2ef2e1b8113b2b230dede00fd43ef2e0e035f23f2355100133fd43ffd440b2b,0x21b21b23b200b2550b203030e033b29b2de0b2fd44101b2fd4421]) c l6 n6
  have l7_12:=lSF2 rd7_12 846 rx6 (dH rP 1131 116 [0xb2b23b2131b200b2990b203030e1b20b2331b291e03b2e01b2b8b21b2b2fd443b25b2550b203131e00b20b20b20fd444331e20051b201100fd445101e4511310,0x11010e5b230b20e31010e110de0c000310e7c00b230e5de00fd44600de01011010e5b230b20e3f420e0fd447010e010e11e8de10de01b2311de0101e00de010e,0x11010e5b230e510100b1dce01dcb8315fd4485fd328fd37ff58fb0fd43cfd43ffd41f0f2e03b23b2fd446fd0590e0de0de0101e00e0fb4010e2b2030e0f420e,0xfb30e0dccb0e71e300fd4211b213011fb3110f421dc001e2fd3801fd4400e01010030e0b90ea109bc00b7fd4490e0bc031050bc0e2b2fd3ce009fd3ee0e4fd4,0x4a01090e49fd44b0e03400440440044020e8102002f11020fd0e97710e02b1b1fd44af00010e8f00f0000f430e01031010ecb72b1b1fd44bfd44c2c2fd407101,0xbc0e1fd4490e4fd44dfd44e0e2f43fd4080e0fd44f0900fd450fd4510030e41010e140240880144004001430e210020e2930e31fd452001fd4530e010e010090,0xb090e643401fd4540e010e010e1409fd45200430e21b80e010e01001030e1b2fd453009fd4540e410e010e130e010e610e04404204008a800b50441004020013,0xe41144b64214018a810b5144141211030017170e010123b28088fd4553b2233b271bc2b1b1dcf081bc010e8f08f080e1f430fd456fd45701121e42f0812121e,0x200b3b4200210e02b1b1fd41e10fd3292162b1b1fd41fc7324f882b1b1dc0076f47300622b1b1f58010172e44e10024423002b1b1f8a0010240e120e3b40082,0x80e1402b000430880e043401b80e010e010e130e620e0b90e49cb002c40e22fd0ec0e5304020e09004004e20334026fd0ed77fd4210d23d874b30f11fd459fd,0x3d2fd3effd40911fd066fd45bfd45cf11b4fd45d0fd3d3fd3f0fd40a10e840b2fd3d4004fd3f1004fd40b401fd422440b4010f964004e2fd45d0f11fd45d002c,0x2fd40c1127022fd4590fd3d57710e060fd45e20200fd3d67710fd32b0e022fd3d777fd423fd44c1fd0fe02c2fd40d1020fd45ffd44e0e320fd45c0e5900411fd,0xfffd461271fd38371071e04b9b22171c11fd0ff1b91c111b51e3611fb5fb51e0fd3831fd4641e1fd0661e0a144fd4614b214144141b4110f54001fd467001fd,0x46801016b4120017120121e22312121e02122fb504210e11214474214011fb5110f5414410e0101171700113401441441144121e07110e011017]) c l6 n6
  have l7_13:=lSF2 rd7_13 846 rx6 (dH rP 1156 104 [0x8b2188fd4693fd46a1fd46bb9b2342131911b9b2391780e0880e110a80188010e4fd46a0e6101030010edb90e36fd3d800350e335005fd4240e0b70fd45e3060,0xe25030e2fd1010b7006303e10630363603060e260603605353060612212fd46c5121fd049322fd32c266c7c72b02fd46dc7fd46e1b9b9115353fd4251fd43a33,0x1221b9b95fd263fd32d5536635fd049c75c7c753e02e0b1b1fd43b7fd32e60622b1b1fd42672112e14e320e02b1b1fd43c700fd32f2f6930101f6922b1b1fd42,0x772e20e12e0fd264fd330224224e024423677fd43e2600d267fd3d92fd10227667fd4292e1774e1fd46ffd4704e030e22b1b1fd43f7b73022022002204323b72,0x2b1b1fd42a72e2b1224424424423dd0022b777fd440780343c73993fd42b034433433004038349014414830122103c730330099fd471d22c5b29afd471b3b22f,0xd46a09fd472223639a3fd4410699224e139442263c73b03398983fd42c033033fd472d20fd473203022dbb4adbfd4422fd46bb7220d20d8347c777fd42ec7744,0x77432c7140fd4748a8fd4750b5fd4761b847431427013407b9c7b97e3c72e0d20677fd44466224e1fd477fd478443467c72b027b9b97fd42f227b9b97e21c7b1,0xb1fd4300b14b14b14b1e14c222b143088014410b1141204c2b16b1b1fd445266b1c72b02b1b1fd4312211b1e14e320e1404424008480e1434080e04020100402,0xb0004348808043401a0e02010e134004404e120e71b801090e0b410f110fd103c6c610e02fd479382100206fd3f461be1006fd3f518be1a16fd47afd0682b360,0xe0d4fd446fd47c0c00e34044240080804410e04020800402b00043008800b60043401b800802001a0090e0b30e23400440440044020ea1fd4470e01090090fd0,0xfe01fd0fe20c50e8fd47e060e120e1fd47f20fd480fd481860f11fd3dafd3f21d2fd40e1144c34214018a8101441481011001d21d20101e00a812c21af0a1c73,0x20f01d22c3aa86fd3dbfd3f3fd3fd8fd0a78afd40ffd4322e1fd482b9c7b9fd483f01f702662c2c2fd47afd0a7f01f70f0af0a2e060f116fd3f61abe1421020,0xfd1047710e02be73b7bcbc10304b610b730c42c443b13bc1b3fd3dcb1b1d810b1b14b1e24b14b1b14242080814b131b34d8b1b1b30b114120400402b00043088,0xe043401b6004201006b1b1b876b1f476b1fd3ddb11e0b1d81b87f0811b1e344b1b144d844b120e034004404e120e71010900cb3]) c l6 n6
  have l7_14:=lSF2 rd7_14 846 rx6 (dH rP 1357 14 [0x1b132c2b311201b7bcca0e2b3fd1050e4f08060e3fd44900fd484fd4850ca2f110d834206fd3de77fd43300fd3b2006b4dcb1122006fd4867f0820144b642240,0xfd4878a8fd4880b5fd4891b84743142217017334007e467722fd47cfd1060e02022c2b3dcfd4562fd48663fd4842fd448b1f472b1fd457276fd48527f11f11fd,0x434b12062c2fd410fd437fd44f2fd48a70224e1fd48bfd48cfd48d474373340fd3b27fd3df2fd3e027fd400fd1067fd43602027e30012fd48efd48ffd490fd49,0x112fd44f172e8fd47e22fd4922e10e0fb620fd4922fb74b1622c2fd411fd434fd450121fd48a2e8fd4802b12322fd435b12b12b1b12622b1fd4512e072e54244,0x242fd4812fb622fb722612b1b1fd43900240e340e0b90e0880a06c00e0b70e080800404424004bc40e070200220080802e24244242b12fd10742423020272008,0xfd0c1008a04404204044b30e020e42860fd0c2068a7447422474472200b61007702020440402400408301440e28430e220e020e0126214844241160138481e,0x14140281e0040440402408801440e040e01430e420e120022042e162fd1082262e0fd49667fd49704f087227e11167110010303020e41020e430e03056920033,0x200220336002303e122003800b9088060e060e760e06606003310661001330f480630663e16b7210e163f4874fd3346770b63106611771001fd4986befd49906,0x707e16f226c762271b9b911771221221fd33566226e0767722621402310012e04424e12080080060206060e06020e766020e220e220e0fd109002e00120e0632,0x4fd3376220232022662202206fd49a0220b1e12267226624073022077644744664e030e060010e260e06606101e00e010304004004e20030412212132e065622,0x61b9b911331331221566336e33e0220e1104e10044020e340e0f69031001f692140232e10e12e04424424423040e120e120e22004e3033402002e0002204323b,0x72240232e0442442442363463b500403834601441221221003366b760e0404424008040441004802010338463033068863446443644220033b7667462b617406,0x8a860b514412213407e1220e04044240080804140e0420034107324676227b9b9227446446644347e304404024088014400400102400696b1422408801441224,0x21b1b16b122140b1311b1b1644b14e12004040040420884144804001020e410104e320e340490404200b58080e0b301440040010280e710104e10044020e190,0xb7010fd10a20c5]) c l6 n6
  have l7_15:=lSF2 rd7_15 846 rx6 (dH rP 1436 66 [0xe310e26020e1620661c3412b01143018a810144112110016e0161e10e240442400808041400841001011080f01a16302060e0404404208081404040010246b1,0x422408801b14461b8674021b1e36b11e0b161140b1311b1e1644b1e044644b120e410104e320e360010e260e066062626262e562e0b12fd49c226200402e5002,0x2006212611262f6a2e762b1232262e06272423232b1b12e4fd49c42424242626226220e220e024e430e8404424004140e010100220e020b42e2424424212fd10,0xc414230101e00e2f540e0b50440420404410e020e41011f1c110b514474214144112001b6110017010104040e1424020e144b30e2b4008208b4b40e04040e142,0x4090e144d40e020b40e1b40b4b40e24044240e5b30b304b34b3b30e0b3020ca04040e1424020e144b30e2b40e0200b4b400c644b4422422c644b40b6ca0e0b4c,0x6e022b3b40202b4b43e1b453553535355355323233232323232323232b4b3b4b3b4b3b4b3b422b4f6ab3fd03eb33e0b722fd03e08088008080804040e0103884,0x1880e0424020e14410e318148418e008484118e0148408810e040e0f004010310410e0424008080414002e4424001010e04242080812fd10d414231104408842,0x40e04410e31880e020e018148418e008484188181448081804408842040e04410e48180e3f0001402fd10e00430880e043401fd49e0e110e1440024204008f3,0x6800f1c04410e51004040e011010424090e14418e00080804840808804840808e10484080e020040e2b50e160e0604b414461b41a1b41a16fd49ff46fd47c01b,0x30e14040020424008030040e020e04410e33340800148412421410381841441081011310041f1001012e08a822f0122f492e1fd1102e26fd49ff1022d264c1a1,0xb710e0240e51f000e62b60e020040e0121373b291bc012112b011351e62121e2231e22511315112113403c31f02114672e0313197171fd4a11b2f0b1e461fd4a,0x31e0fd369211b21b2fd4a41e2fd4a51131212121e461fd4a61e221212121fd06b1e121151331e461fd4a71e05211b2131e031213121e461fd4a81e3512121213,0x51e3b71fd4a9fd4aa1e451e0fd4ab121e0fd3861e0fd4ac1911fd4ad1e02e23232e332e0121b913131e22211fd4aefd4af16f351e0b01e0fd1121e221e061617,0x11233232e012b9b0221fd4b01331e12e1152eacb12fd4b1113121e02fd0491212121231f0d22121e2251e22121e2221e12112fd4b21121521323b21133223e0b,0x22b92fd4ac26233223223232fd4b3121392e01212312fd4b4fd4b5113722fd4b22]) c l6 n6
  have l7_16:=lSF2 rd7_16 846 rx6 (dH rP 1284 30 [0x121e0331e621231e1213112112f0dfd4a4b91212fd4b62e2fd4a521fd4ad12e4332e23233251e151e031e0fd1131e221b7171e2fd4b11fd3871fd4b3121331e6,0x2121e0231e1213112113511b012b211b2131e261fd4b71e63611612616116161e4b91e261e23fd4a111b012b21211b21b21e461fd4b811b01e46115135112b21,0x1b2131e431e261e231512161e431e0fd1141e0fd4b9165116131e061513512112311b2131e461fd4ba1e051e2f6813b711b712b71191e821161e02e43232e532,0x62121b912fd114313256121e02e033232e012b9b0221fd0af1331e02eacb1261e03511fd4aefd4af12161e0b01e0fd1121e221e061b716171e1613131131e121,0xe231121c51b0c511c51e04411f8b191e0c5fd4bb1e0fd4bc12142411214241e0f0d1e044112121e0442412114421e04411f8b1941e121fd06d112191f3591191,0xe343411fd4bd121e0991e02e14242e3424121f0d14141e222417fd4aa171e0f0b1e0f8b144112117117114242e344212f0df8b221fd4be1441e042e1132e1129,0x1b9fd4bbf0d1212fd4bf32e34422fd4bc21912e444244231144113411441e044127171171e29174941911494191e04411f0d1e291e1f0dc04f0d4c0c0f0dc04f,0xd4191f0de0fd4c0f0d14141e02214c541c5114c541c51e04411f8b1911fd4c01e2fd4c112142411214241f0d1e44141221e09149411914941e2414121191e02,0xe34242e5424fd4c12121f0d12fd116414239121e0224224244212f0df8b221f0b1441e02e71291471414471e0f0b1e0f8b14411211717117171e191830340fd4,0xa1c5201b30e013101b301101101101100211b3b31e2b318201121fd4a39f5300112b1f5320108b3fd117f7afd4a4fd4bb20fd4c4b32b1fd4c5fd4a5fd4bc201c,0x50218fd4a6920212313112131e951311b3112112b011331e62121e0231e121311216b1b1b81e0240124420121fd4a790112b1cbb1fd1181129b32b1cb3672204,0x132410314fd4a892023131bc213040b79201f57002013100110110110e01911b71fd4c61e6f2e11b2fd4ab119fd4bd01100fd4c710e01fd38a011019fd4c812b,0x1b1fd4c7f0810121e22f081e021e00b72b1b1fd4c8fd4c9fd4ad910bc1e02fd4c61e22fd4ca121e1001212e2001010e02e14e12442311024b3a0100311f2f314,0x1fd4ae7221fd38b712b6131e0fd4cbfd4cc171e16fd4af1e2b61e2711c41c41e02112b011231e62121e0221e1212112101011212112fd4b0112fd4be1e10210e,0x1110121121fd4c90fd1191fd4b1902]) c l6 n6
  have l7_17:=lSF2 rd7_17 846 rx6 (dH rP 1144 104 [0x12fd4ca101e12121121e020e220200b50b30fd4cd0e12002f360e4200a0e22020fd0d0010e12d9001f1c0e414fd4cd10010e3d90e0230e12202bc61001b314b1,0x11310e130e010e612442243210402834201441062048a12e111fd4d0f022e0fd4d169b26afd4d0fd4d2fd4d3122131263f29a224e12244fd4d42e2b02e0828b,0x22262e1fd4d3f0281fd4d5cd1fd4d112412b001430880144103401e022124422432204028a820b51441034042212e192922933431912121121e0314124114e23,0x4224e12244342e1b02e062e1923971713403c3f02114672e0121424424108481448021011041b4412b01143488084410b610e01c6020121fd4b7901e13401441,0x4e1c411b4110011001c62fd4d63121424424108081441021811041b4412b01143018810b614418210e0166161e102030069601e03401441441144211b4110110,0xe01fd36afd4d21fd11910e0fd119d404404204008a80e04410e148010e220e0a0823121b0c00af17f020a2a28fd4d8fd4d9f17f71fd4da22fd4dbfd4b6b9b0b9,0xfd4bffd4c48f028afd0d3fd0d36600c0c0f17f71fd4dcf02c0c0fd4ddfd4deb0fd4c008a0b3fd4dcfd0700e0fd4dd2c080e0fd4de78201121fd4b89b30016fd4,0xc102201b3c5121424424108081414b11e00214110417412b01143088014414210e0171134014414e1211711001100177314241242140880144004101e04211bc,0x412b011430880014411b803401e0bcbc11bcc411bc16fd4b91e5b61e03141bcbc141141bc441bc44342c44336b1b1b81e02401124420121fd4ba90112b3cb369,0x210b7bcca121e500121121fd4c6121204404204008a800b504410e034004020010e420e01024e100440034020220010e8d90e220e322020e0fd4e0202fd4e14,0xb12e1b421fd45612e8b123112b1b12e2b422fd4572e64244242fd4e022fd4e17224242e34224088014412032114120411044040240040830144084001020e260,0xe060e1484b304240e2384800b30414004002080080800404424004bc40e070200860fd0c2068a7447422474472200b6100770202]) c l6 n6
  have l7_18:=lSF2 rd7_18 846 rx6 (dH rP 1456 82 [0x440402408801440040e014030e110e020077b64141142420b7b5808b7a14140724043122fd33f67fd4e2724671f38fd4e42e3724742e06626733242e1fcc6fd,0x4e56220606e0b3660b52022fd33f6fd46f6f38414664646e2a14146e0b404b416fd4e66e1b566fd4706fd4e4c16c166c1b9c1b9bec16c16e0b3d1c1b366b3060,0xb3b30a60e02e1924040e0299229220e120e5b30e120221424424008041441026013482b72214244240080814140304291341e02e162e24e334b4414b4c642420,0x8841b4434b4806600431b4b40011001b4b41b8004e3b4b3b4c6b3e1b4414b4642426e00b586801441072804316e2b4200106d4fd11a300b40011b40b40b4b400,0x4e1b4b44427b4f55b7b4b7b4dd00b30e0404b304240080804140e43480a80f17a0c0fd11bfd4e502332fd4e7b306be1b3b37e04144242080817434b710724043,0x17b7f23700110017f231b8004e327e0bc441422408801bc434b7004301431bce3b7bcb7b7116e11bcb71b8667b7bce144bcbc44b7bc44340e4404424004140e0,0x10100220e020b42e2424424212fd11c414230101e00e2f540e0b50440420404410e020e41011f1c110b514474214144112001b60017010104040e1424060e144,0x10e0101800810e2fd4e94040e04240e560414003040e020104040e1424060e14410e01010e110e2fd4e940403004240e5604140e0201044042040e04410e12b6,0x1fb80e160e26004040e1424020e14410e210e010e1121214244241160101e141402010e11fd11e30010e030840880040400424090e1441010110e74044240e,0x1fd11f041402011808811fd12002010e03004010e240e0f0044240e341401220101e02e242442420e020fd12012fd11e414230e244042040e044101010e39010,0xe74044240e1fd11f044102010e044043040e044101010e410e1f00402fd12100430e343401fd4ea01010ea40400424020e14410101001fd12002011214244241,0x101e14140e24040060424008030040e11004410e03408010104484204003808404410030e0408010e4f2800b9008a800c000fd4e90e0f170e120e1f28147417,0x174214018a81014414210e071b910e24040e14204008a80e044100420160013623943fd4eb0020d2002e1a4844240660238482e0141432e012210c7203960322,0x6aaf8c6b5009636e0b4b406609696fd4ec44aa9fd4edaa22b5002e0b32b72202202e0b3fd4ee4499aa2fd4ef0e02b7020d19a121fd4f0af8c11221b76fd4ef6b,0x2400463668a690096fd4ec6e1006e0fd4f16fd4f2446e1fd1238a6b26f4efd4ed6fd4d2b7116e2b466]) c l6 n6
  have l7_19:=lSF2 rd7_19 846 rx6 (dH rP 1511 1 [0xb4fd12460b46fd1236b466aab7f40b4fd4f1fd4d3b466aab466b4b2b266b224004b32e0998a0022fd4ee22b22e0002fd4f42e0fd4f599449e0b3fd125b2b2869,0xaa009e10099b39b3b3b2b2966b3b7fd4f720b7b3fd125b39aa2200f29fd4f4fd472b7229b3b39aa66002e300b3266b32262e1626aa86e02200cdfd4f5fd4ef60,0xcd6e0cd6e0463390393386fce6634003343904383014410384122103c7303f72fd26b3e0699fd4f7d26f4dfd26c622c3464fd4d4b76642406606b68086b766b,0x314142e108a1dbb2b3b22424b2dbb2dbb2db2e1b2b288b2b32266b2dbd16b7f0006b70dd06fd4f82268a866b2226f25fcf6e0344343040840144148301221003,0x3b29b2be36b23b26d446442400804044103481221db44b2420408401441066048a1b2dbb2dbb2b3b2b3b744fd4f942040d1834901441083018a100fd26ed199b,0x7d1662e04242e142400804144102181208002e04242e1424002b6804299221441083012282623b28fd4f088fd4fa3b26fd0fffd4f86f5ef656fd4f0464fd4d5b,0x74e024006b6804466b761441062808a1044040200430880e04401b00e0100b12001b8300127100b83410147417174214088014414210e83840880e44040b20e3,0x1011011b3108811b83010e3304010e34040e2101101b121b8301b1fd12606371be7101b117440110fd1271e100be7711dd1717001131e33315151e251b313040,0x40e142040880044100420101b30880fd4fb1c21e13841881611c51c54141b21e39fd4fb1e23141b61e09194141e599b199441991fd1281e1b39cadd9e644934b,0x2b1229e3229e1b3b39977bebe64743b2b1347e9b0b076fd04a7b3b316146442400804144103481e104404804088404410e0402010e6b000f2ac0a0b3fd4fbfd4,0xfc1b314b344240080414410610114811606fd4fd144c2481408841441061011041b01e0b01e2914944240080814141103041141b144b14b322b1430880214b14,0x310b1141204b1e522beb1b3b1fd4fdc2b16c2b1919194949e142040880144103404221b391e047417174214088011b0414142101140be71171e19044124110e3,0x4420e360082086600103841880e44460e41030410e44040e5404004240080404410e2348144c2481408841441081011041616010114424214018a810b5144141,0xb111031e021200290a04213b0fd1296219944b24204488084410340122100b29b2b20039020b220944b242040288b20b514410340822100b2922b2b29b222669,0x44b242040880144103404221b29b29b2b223b2b93b2232246276b6911402408801441043014312292112900304010e3404001121424124240080414410348110,1]) c l6 n6
  have l7_20:=lSF2 rd7_20 846 rx6 (dH rP 1326 20 [0x4404804088404410e0408010e22e00124424224088014410b11412042e3118b92312076233fd4fec7202e442442420808141472e012240c723b0fd12a672210,0x260a0103c64a03b310374203b713493c3b0fd12a1221b7c644b242144880b984b243106601340b2c6b2b011b9b9644b24214068860b51441827013406f97b26e,0x11b966b96b20b360a006b3b067447421408806147431427013407e11176b276bcb26bcb2bc6616144116e116b816e0b77b26bcb2bc46461fd0e261424108086,0x6064146303041341744742140b78a8b70b51441427013407e11e12e03b2b93b294376c37fd12b7467fd4fffd50067fd34c67fd501726e074c722743fd5020b58,0xfd5038a017434fd5041b8072404317b9c7b97e36c37226c1c1fd4ffc1b9b9c166b56c1c1beb9b96b3c1d16f74fd5056fd4776be6b9e16e0b3644fd500461466a,0x1441661b4406f98fd34c6fd4786be6e3b469b4464b469b44240661106834601441034802216e0b40e04044840e2384800b004140040020860d02e2414424202b,0x58082a1414b12143102600a3642300a42304013b0fd12c716b14c22b02b143088014410b1141204b1e0fd273fd34eb1e06b1b70b14b3a0101b014b3442410848,0x1448061011040c201161464614241080814410b118110484303b3018b101e0b301b114b14424108081414b11e00b1141104144c242140880144004101e04161b,0xc161e3b61e031416bc1164141164b101041311b6c21b9310e040400424008030040e04410e02010e0404004240080300404410e210040240884144004001020e,0x34404204488084410e010014b341b31b34241018a81014410210e2110e1b60e010e61011b41fd5060110b511001dd1b31b30011422408841b4434b4106600431,0xb4b4c6b4fd36c1104040e14240e08a80e04410e020100fd02900110b60010e710e0b40e3b5010e0dd0e44044240084804840e2101b2302b30b4b344b44224488,0x684b44310b6101200b4b3fd479befd4d6b4660e010104040e14240e08a80404480e2201b30010b3b300a31f38fd50614b341b31b34241018a81414480210110,0x110e4404009042400803004001004410e0340e0100118a1161fd12d6166fd5081fd509616e100310603116060114224b40b58b4801b4434b41b807200431b4f,0xd36d11fd4f2b4f38b4e0]) c l6 n6
  have l7_21:=lSF2 rd7_21 846 rx6 (dH rP 1206 28 [0x101030010e460e61a16fd12e1e3fd12d611011fd5081fd509fd47afd49f1e0a11036403606600a116b31146416424108081414160b11811041616b3161161e26,0x1186181e0600a800880e2b20e110110690264a026b407640ad41760e0b0300cc0e0b000c00b20e220fd50a0f140e1b0fd3970e0fd4d800b00b00e0b0b00b00aa,0xe230e04044c00e040c20fd50b0e1ac00e0fd4d90e1a480a0fd50c0b2c0100fd0e6fd0d32c22b3001b3fd4daa0e0a280a0f110fd50afd50b100f28fd4db0e12f,0xd12f0e3fd1300e020e0b00e1fd50ffd3980e0fd4dc0e1a0e041060a063131160b2310b30131b3fd0d30fd0d32b1220e020f0866fd4ddfd1310e0afd11bc00210,0x60a06711006fd4de0e6fd1300080b30e0fd50f00b3020e22060a80606880e5660e4fd51060e1806084004404204088004410e148010e4b3b9c0080880fd276fd,0x131208b3f2a60880e14040090424008030040e1fd132004410e13340100100b330010e6b30e0d900b30e0b3020e020b3b30b3800b3b30b67011f550b30f55f55,0xb30e8cd0010fd4f50e2402400b58080144004001020e290e0fd1330e6b60e06a0e160e26006e0060e13400440e4b20e210010e01e0b511b31061b51fd5110e1,0x11b3144611b300b211b2110e130e010e390e21001010e0404424008080414110e04010810a801880e4b20e110e4b3b300fd134fd5111b314b34b2142410808b3,0x1e344004101e0861b2c502b34a002b3b46fd5120b32001b3b46fd513b3b402b40b60e1b46fd47f62266020266b36fd51466b4b3b46fd480622662266b466b46e,0x226b36116b36b4b36b4b3b46fd4816fd513622662266b46fd5146e02fd13526e00b3b300ab310b6fb9fb81212311cc1e0fd0251e32121e321b0fd48221e0212,0x121b01121b0a11a1131e04144112121e0411a1afd48321e0a112e0622a2a48424242660238482e014141e2204144fd515421408801441481011001be1be01011,0x811881e16be1161661160101e161161e16be1146416424108081604140384110118b310481e14c3c11a1b7411d2f381abe1e04224fd51708d28a01fd518434fd,0x5191b80a840021b9b9f7fd266f38f38fd0fff38220e0404004240080804140e0340e0141171071e04224088017434f231b807240431771e14171030010e810e0,0xb230274fd34f2be0be07b14317be]) c l6 n6
  have l7_22:=lSF2 rd7_22 846 rx6 (dH rP 1222 35 [0x86fd13733b83cef8d0e010b88f8db82b7fd51a33b8bc1f8d1e03b8f2e2f8d144b64214018a810b5144141b111031e07711717003b343b7dc2c4232476b83034b,0xc3fd51bfd134fd13900b74213fd139fd13411b711422408801bc434b7004301431bce1b7bc11bcbcb7f2214132c46331fd350104bc0fd51b1600141311fd12bb,0x6163117e3b64147742426606b58086a1414b1614310e040400424008080e04140e1334016b1b1b8b114fd3536b16d86b14fd51c2b02b14308801b1434d810b11,0x41204b1e0fd27afd354b1e26b1b3b1b100402408801440040010240e330e010e71001b2312b3431fd3552b31b310b14310b31b3043131e1b6f31904940e14040,0xe24140e01010e0110e5b290e51010e7f00010e24044240e54140e01010e180800404424004bc40e07020e7ca0e2fd44900b70f430b7b70f2211f221212e21fd4,0xc6212e0f43220e6404424004140e01010e24044b240e54140e01010e1bc44bcb7b7902ca410fd3572b7690ca01fd358b76fd51dcafd3596fd456b7fd4846e1b3,0xbe622fd03e6fd03e116beb36be6fd35a6fd457b7fd4856fd51d6e422fd03f6fd03f662ef2062622b9b22fd51e22b12fd51f62e062e84242e5424fd5122fd5202,0x2fd521b12fd5224242392e072e06fd52002842026b482402b42b9fd52182b4b2b1124412b11fd35b2b32e2fd51e2e0fd522126112b11f4721212212e0b4fd35c,0x2e0b32622424b12b12b122422fd51f2243b426223322742332e042e0b4fd35d2e26fd49c2e1fd13bfd5132fd51d2e43b22b92b22b12c7262e5fd27bfd35e2e06,0x2e7b02e3fd5232fd5242b1442327432242fd27cfd35f2e0fd49a22862b1b2fd52320b40b42b120b9fd52482fd27d4b32b1b2b121fd360262e442442420e0808b,0x12fd5254242302027200220e020b42e2424424212fd526414230101e0004b4844b408b46b4b42e3126fd525221fd5261b321226f6a12f47122f6a2212e0b4fd3,0x612e0b32e062ed12b1112b11b121212212b12b12262e416211b221261b112212e0b226224b1422b12442e16263b12432242e4b1226262e012611612b1121e561,0x61e361e06b3464b46b4b4464b46fb66fd4e0b44242e26e1b4226e022622b4b122b1221b4b11661e062f6a261b46226b46e02624b4466b36b4644b44224226e32,0xfd13526b4b46fb76fd4e1b4226e02626b46600a00b60e1202010fd0d00e21020e120e1b500cf002020fd5270b30e22020e12004b31fd52700724b2b97b2671fd,0xabfd5287c2974fd13c7fd52927b2b97b26]) c l6 n6
  have l7_23:=lSF2 rd7_23 846 rx6 (dH rP 233 117 [0x8b6fd0ab77fd52ac3f9cfd52bf390f591f39b6afd52eb6b6fd52ff12fd531fd532fd533fd534114b2b241fd5354fd5364fd5371fd5380fd33fb4404b41f34fd2,0x1911fd496fd49811cfcafd52b80b3fd539b6017fd0750f38f398fd53ab3fd53bf39cfb5fd53ccfcffd53dfd53efd53ffd540b6b6c1b9b9c1fd541fd542c1fd54,0x3c1fd544fd545fd546d266c1fd547c1b3fd38366fd39afd3ad66fd4cbfd548b6b68cf0fd53afd54914befd13d1fd54171fd06f74774fd535f59fd536b3fd542b,0x3fd543fd549fd13d7b837b14bc437e5befd4cc7e0fd13efd06f411fd075fd54afd54b77fd54c1fd5451771177311fd54dfd54efd54ffd550fd551fd552117b2b,0x27fd5371fd538fd539fd544fd53bfd5461d8fd4e2f2e717f2e1fbffd21afd366fd396fd497fd49911fd13df2d3b7fd0ed77fd55420fd547bc10c4]) c l6 n6
  have l7:=(LNa (LNa (LNa (LNa l7_0 (LNa l7_1 l7_2)) (LNa l7_3 (LNa l7_4 l7_5))) (LNa (LNa l7_6 (LNa l7_7 l7_8)) (LNa l7_9 (LNa l7_10 l7_11)))) (LNa (LNa (LNa l7_12 (LNa l7_13 l7_14)) (LNa l7_15 (LNa l7_16 l7_17))) (LNa (LNa l7_18 (LNa l7_19 l7_20)) (LNa l7_21 (LNa l7_22 l7_23)))))
  have n7:1483=rd7.length:=by decide +kernel
  have l8_0:=lSF2 rd8_0 1483 rx7 (dH rP 5201 58 [0xb0030305032b00b0330b50a0a0b5053303550330fd2072bd0b62fd2083053500500503030050050202002303e1032330323203050e220fd076035053230f6c2,0xf91f4c335335b453553e2535325325325332b03e02323e2232332332332b0332b0b4335b4b3b4b3b422b4b4b52a2b5b4a5353532355332533b722b7b7bd2f03,0x2b6b7f8e3e01b0331325132b01b0331b51a1a1b5151313151fd207c2bd1b6c2fd20c13e315355113315353153251123113313232132331e3f921fd1421e23131,0xe2221660040326f5c46320b509abaa90b51d49106601b4b41066094949942429e03944d49e022f93b09e0fd210f8cb9b90e0880c0b3b3c0066040328a48320f6,0xdc0b3b3f920b9b90c0b0c04b044242b09b09e0f6fb0c04b043b0f1322b0b2b2004032b3fd2134b3320b502abaa20b51b3b310fd144c501b4b410b2b20c54c54c,0x5c54242e2c544c59f0cf8c9b0b0f6ff8cb022b0fc0f342e0a188112b31c2262122141328a48321fbf2e44244242fd210b0b02e0b02f0a424922f5d22990e0d19,0x1bc9140329f9649320fd207029f3a920f6c1b79109909e049442429b0f8c994bc4229792292e1b12b12b12b12b12b12e242322f0342322fd2192e84244242fc,0x2f8c22b0b12f1d4242392e072e004322fd21a02b62432442422422b0f0c22f8cf13244cb292e10e0290929202902e102202e392143fd13c2fd21b12b6743744,0x74224f8cfd13cb0f13b0fd13cf8cf0c744722997e116711771726f8e72f91f4c1b7717e5f34fd078929203b9c7035350f9550e23505f730330b70f6e3550b9c7,0x3503e103b9c733503b9c735b9050050350350050505f4ef400550550030b90e2b90b9033603535306f4d0f256a533553b0a3a335abaabaabaaba3e553535353e,0x3b03b03b03b053535353f5ef5ff97f743e5553b05353535353e3b03b03b0c835b03b0c835b053b0353535353f98b0fd07bb0fd228b0fd07ab0fd229fd22afc1f,0xc2050535030f4e5330b06b0030b50a0a0b56503e0050336b60bf6bf0bd3030050050303005f4ef400305035505006303e1036b0330b0363603060f600b00fd07,0xe0b006060533650353530f616fc30fc46fc553535f403b0b03fd07eb0b0fd2325335fc6fd234fd235fd2363e1553b053e253533b03b03e2b03b0533b0fd237b0,0xfd07db05353e215332513153b0511331535315332513132b0d6d63351b0123113313232132b0d633551b01b51a1a1b5151313151f3a2bd1b62fd14a1331e2b01,0xb01f751b01fd0801b01313151315131fd2392f762f771fd23c3e15353553b053e253533b0d635b03b03b03e2b03b0fc7b0b0fd23e5335fd23ffd240f99fd2425,0x33b0f62b0fd082b05353253e125332b02b0332b5b4a2ab4b5253e1552b6b7f9a2bfb7bd3e4b453b053e253532533253e02323e2232332b0332b0b433b0b4b0b4,0xb0b4f782b02bfb4b0535355332533b7fc82bf2bfb7f7953353b0b03bfb0b0fd2485335bffd249bffd24a3e1553b053e253533b03b03e2b03b0533b0fc9b0fd08,0x3b05353060e24040e160420b0403060fd12e0e16900b540300f9b40300b50e0ba001f9800b2f2b0e0fd14c0e0f60001f6200b4fc90e14460e02060e1600b20e2,0x4040e1b20420b0403020fd12f0e1b2c500b540300fd24d40300b50e0ba001fd22800b2f3b0e0fd1440e0fd237001f7500b4f780e144b20e2b90e020e290e4404,0x90e0420b04030e0b7900fd14e0e0f5e001fd22900bcf0e0e0f3a40300fd24e40300f3a0e0f61001fd23900b7fc80e34b240e0702002e66f4d2e3fd24f42423,0x2e0b12b122422b0423226fd150226f5f22b1fd22a22b1f18226f03226fc32e0f762e0bf2e0fd25042322bf4230e020b9b12fd152424230202720e0440402b000,0x4300b604304300fd2510e0b00e0fd153044b20e02020e5f250020e22200fd1540e0f9700cbfc100b3f4a0e0fd14a0e0fc4002f77002bf0e127743467fca462b0,0x274317b674314367fd25306b9b0b960fd156744722007e567e267676771fd157776f74171fc27e0f20176f8e776fc5771fd23c77b7f7910e0202b93355b9c73e,0x55b93b93e2b9335b9c733b93b93e0b9c7b93539b9b9f9c93535fd2553e09b79f7a3b93b93e3b933b93b93b9533b96b96b9fcbb9b7b9933633535396fd2589fd,0x2596690020b546326b040360b5a6aba01b26106601b4616006b2464b26e042426e03b2446b9b9b2226b966b96b2b2c50020b54b232b2b040320b5a2aba01b2b2,0x10c5b201b4b21b200b2b24c54b2b0fcbc54242e2b244b2b2669b9b9b0b2b922b966990e09d1019bc120b049329b0403099019b719009e1494994242b2b9b2b9b,0x24b24226762262e2b12b12b12b12b12b12e3b042322b04232e46fd2582e3f4f42423424262622b9b12fd1594242362e072e002b624304322b02442422422b9b0,0x22b2fd15a244b2292e10e0920292909202e2002e19fd2592e16212b674314362b07743467f50422466b9b0b966fd15b744722697e117611771676717617e367e,0x6e0262b553553e65353535335bbb535b5335b5bbb5bbb5bbb5bb3e2535353553535353f63f87f9df64050305033053500500503030e030035050039f1bb00b0,0x35350b50a0a0b5053535035fd2605c90330f41fd262bd0b6fd263fd26405303e1039f1b3350353503050e2f7c0fd08903350353530f9ef7d0fccfcd3e1b45355,0x3e253532332332533253e02323e2232332332332b0332b0b4335b4b3b4b3b422b4b4b52a2b5b4a535353323355bff1d33253355b72bf2b7fceb7bd2f032b6b7f,0x8e3e015332513e215355113315353133213132fd26bb01b035351b51a1a1b5151313151f412bd1b62fd26c133123113313232132fd26b3351e3fcf1fd15f1e23,0x1311311312fd26e21fd26f0b0b00a0a005abba5a03030e22020500a0a50aa03030e220203e0030a0f650e0a0fd271a0ae033a0ae0fd2720ae1fd273a03505323,0x20fd2740b0b0005005053035050e0f1b25c802020500503030e22502502020030b00e22a09a020b0035093235323e1020fd27522c82fd27623b0b03b0535535,0x3e05353535232fd26b25c8553b053e253532323253253533b0f7eb0fd08db0f7f22b0b02a2b0a535353235c83235fd27922fd27ac82c82c8fd27b3e00e094030,0xfd27c40300b50e0ba0e0b50d4010e2b4010e06040400420c8403090f650e1f7e90e044d40e020fd27d0e1fd27e0e1b0008a800bb0b30c00e140308a48300fd2,0x7f0b30fcf0e0b90e04040e14a0a4030b0c00e4a04a40e0a0a0e0c540300fd28040300b50e0ba0e0b50b3010e2b4010e0b2040400420c8403020fd2710e1f7fc5,0xe044c50e2a0e020e12e11a8a821bb1b321262f7c1221413a8a48321f9f2e2a24a4aa2c2224ae04a32fd27ea020ae0f0a4a40a0fa00e290e0fd14e0e0f630bc0,0x140300fd28340300f410e2b7010e090e040400420c84030e0fd27990e24bc40e0702002e36fd15022b4f872b12b1226f0322f9ef7d2e0bf2e0fd26e42322f034,0x2322fd2842e84242b12b122422c842320e0a0ab12fd160424230202720e04300fd28500b60430440402c800430e0fd1610e0fd162044cb0e020e020e0fd1540e,0xf9d0b30cb0e0fd14a0e0fcc02020e020e5220e02143fd0867fd28617b674374474fd0862c827430fd086afd162afd0860fd161744722007e1176fd157771f64,0x1771767fcd17b7fce771fd26f7e5fd2747fd2757fd27a70e02023e2a53b553e25353535b553a53e253535353b533ab5ab5ab5ab5a53535353fd287fd288fd289,0xfd28a0a03030ba039b00b093030f3ca0a0bbb550b8ce303fd28bb80b5b50fd28cfd28dfd28ebdbd0b6fd28ffd290fd291fd29290900bb00f660ce0ce00f5100f,0x520fd2960fd29700f10fd29890fd0ae9ce9ce09909fd2999fd29a0ce0f100b50f3c0b5f1f00f10fd29b0f53f100fa1cefd29dfd29e0fd29fcef85ce0fd2a0fd2,0xa10fd2a2fd2a31ab4313b4ba13b4b01b0b43131f3da1a1bbb551b813131b81fd28cb4bd1b6b4fd2a41b5b5c6e11bbc6f28fd2a511c6c61fd2a6c6fa2c61f81b4,0xb4f1a11f28fd2a9c61bb1c6c61c6fd2aac6f371b4b41e3f28fd2ab1f86f281b51f3d1b5fb511c61c61e2b4b413305a503a503e0050f0f0f820ba0f09af0b0fa3,0xaba0f0403b0bbb0fd1670b03535053303550bb0f050f560f660bbbbf1e0f2fbbfd2a5350b03b005350535050f83050fa4055f84055fad053e10b0303b03b0035,0x53530fd2b20fd2b35e0ab0ab0a5abaabaabaabaabab5b0bbb55bbb55b5bbb5bbb5bbb5bbb5bb5b05b05b05b05b05b0fd2b45fd2b55fd2b65fd09e5f67fd2b8f,0xa5fd2ba00b500ba00b500a0e15fd16a00350e03050e0f090e0f510f3e0fd2a60e1b2fd16c003500b500ba00f0f00b50035001fd2bb0e0b401050e1f83050e2fd,0x2bc005300303050e2fd2bd0f0130fd2be0e0b500ba00a00b50030b20e0b500ba00ba00b51030e010b40e26fd16d00350e03050e0f050e0f520b70fa20e1fa40e,0x35300303050e2fd2bf0fd0bd30fd2c0001b511ba01b511a15112fd16e11351e4f321fd2961e0f041e0f811b411b2fd2c1113510b511ba11f0b10b51e10fd2c21,0xe03151f841fd2bc501101231131e2fd2c31f171e3fd2c4120b5b4b4ba2aab40b5113b2b2320b5b4aba2abab40b51b4353b41f6b0fd2c5b40e0b453b42fd1712,0xb43533b4335b4b7b4fd297b4b42c32b4b4f1a3b45b4fad31001323233b4335b4fd2c6b4fd172b422b433b4fd2c7ae0332cc235353e0b233b2b2bbbbb2bbfd298,0xb2bb22bbfd2a93353352533a53e3535323232b5b53e22323232b253e1a5ccf09accccfd2c8af0f2f04acc2fd2c9af0bb23b23b2323fa622fa7b9b93b22b02b23,0x533b233b2b26690b2b5b22b002b5b2b2fd2ccb222fd2aa003b9b0b9b0350b203232b2b23030e0b233b2b2b0b290b2b5a2cc02b5ab2bab222b01313e01b2b41b9,0xb93b22b02b23533b233b2b266fd299b222b40b2b5b22b002b5b2b2fd2cdb253b9b0b9b0350b203232113131e0b233b2b2b0b2b0b222b40b2b5a2cc02b5ab2ba1,0xb2f6b313b250b20fd2ce3310b511fd2cf11b010b510051b210b511ba11f0b10b51e10fd2d0101e0b9112b011351e461fd29a1e131b01b011231e031e3b01b01e,0x10aa0b0bb0c0bb0c00bb0bb0e0f3c0bbba0bbbb0bbfd2abc00b00c00c00e3f09030ba03fd2c30fd2c60c0b0c0b00b0c0003acca30ccc0b0c0b00c0fa800d7a3a,0xd703fa9c0fd0a3c00b5b50faa0fd2d40f04aba0fd2d5af0bae012bb1c2bb1e2bbbb1bbfd29b1bb1e0f3d1bbba2e112f0a1fd2bd2fd2bf212211f04a3aba1312c,0x21c22c22122113acca31cc1f0a1f0a1e2d7131f271312211f09abaaf0f1fd2d61b5b50e1b2fd17300350e1b500fd2d700b500b801010e0fd1740e0fa101010e1,0xfd2b40e3b2300b230e0b500ba00b500f0f01010e2101010e010110e011]) c l7 n7
  have l8_1:=lSF2 rd8_1 1483 rx7 (dH rP 5959 77 [0x10b511fd2d811b810b510051b21310b511ba11d710b500131e26116fd17511351e251e0b8116fd17611fd29dfd29e1e13151fd2b51001b2311b21e2fa81fd177,0x1e101101511b2fd17811351101b511fd2d901b511b81e051e0b81fba1fd29f1e13151fd2b611050511b2311b2311b201b511ba01b511f0b1e2fa91fd17a1e30f,0xab101e051e10e1b7fd14e009fd2870e010100b500fd2db00b500fd28c0e0f5a0e0fd2a001010e1f670e3fa6900b230010100b500ba00b500f0f0e21010110e11,0x10066b1b42fd1502b4b1fd28822b4b1b1dcb466fd2a10b4d9202d9b40b4b5b42bf02b5b4b4fd2dc26fd2b26fd2b82fd2befd2c0fd2c4b4fd2ddb4fd2de0b40b,0x45b12b123b23b2b4b1b1fd17cb4faab4f110b4d9202d9b40b4b5a2ba02b5ab4ba1b4f6b313b450101e00e1b600fd2df00b600b50e2b20300b500ba00f0f00b50,0x3010e0b40e12fd154009fd2890e0b30fb40e220b40e1fa50e12900cb0fd17d0e220b40e0110b611fd2e011b610b5100fd2e11b21310b511ba11f0b10b51e2b40,0x1b6116fd157117fd28a1e56f5b11fd2a2fd2a301cd101cd171fd2b31fd2ba11fd2c71fa771e3fd2d41fd06801cd101cd101015ba53b0a3a335abaabaabaaba3,0xe553535353e3b03b03b03b053535353f44f45b6b6b0e03b532b535353e0b233b2b2bbbbb2bbfd2e4b2bb22bbfd2e5353535352533253e3535323232b5b535353,0x535352cc352cc352cc352ccb253e125ccfd16c2ccccfd2e62f372fd2e72cc2fd2e82ccb23b23b2323fd2e922fd2eabbbbfd1675e0b55b5bbb5bbbbb5bbfd2ebb,0x5bbbbb5bbfd2ecfd17f5cc5e2fac5fd2ee5fd2ef5fd2f05fd2f155ccfd2f2ccfd2f3ccfd2f4ccfd2f5ccfd2f65fd2f75fd2f85fd0b05fd2f9fd2fafd2fbfd2fc,0x55bb3e653535355bb5b5335b5bbb5bbb5bbb5bb3e15353535353535353fd2fdfd2fefaefd3001331533135513b2515331b5b51d7d7fd3011d7d7fd3021d71f6b,0x1f271fd3035bb51b2bb1351b5131b531bb1bb1e13e11533515353135113313b23b21b2311351d731d71e051fd304fd30510bbf050bbbb0c0bb0c00bb0b5bb0b5,0xf3c0bbf3c0bbbb0bbfd306c00c00c00c000f0900fd30700f09030ba03fd3080fd3090c0e10fd30ac0003fd30bccc030ccc0fd30cc0fd30d0fd30ec0fd30ffd3,0x1000d7c03fd311d703fd312c0fd0b3c00b5b50fd313fd3140fd315fd3160fd317fd318fd3190fd31afd31bcf0f3cbb0f0f03030f09039cc0f37930d7ce303fd3,0x1cd70b5b50fd31dfd31efd31ffd320fd3210cffd322fd323fd324fd3250bbf660bbbbfd2e4fd2eb0fd0ae9bb0ce0bb0b50f3c0b5f1f0bbfd3260f53bb9090ce0,0xce00fd32700fd3280fd3290f8809ce9ce09909fd32b9fd32c0fd32dcefd32efd32f0fd330cef85ce0fd331fd3320fd333fd334bbbbf1e12bb1c2bb1e2bbbb1bb,0xfd3261b5bb1b51f3d1bbf3d2e112f0a1fd3352fd33621f0422f1911f04232ba1312c21c22c221221132cc231cc1f0a1f0a1e2d7131f271312211fd3372fd3192,0xcf1fd3381b5b51f3dbb1f0bb4313b4f0413b4cc1ccb431d713131d71fd31db4fd3391cfb4fd33a1b5b5bbbbfd2a51bbbbfd2e5fd2ec1bbc6bb1e2bbfd3061f86,0xbb1b51f3d1b5f1ac6e11c6c61fd33bc6fd33cc61fd33db4b4fd33e11c6c61c6fd33fc6f371b4b411c61c61e2b4b410b50f090b50f0f0f83505fac035030500f0,0x900fd3270fd3350fd33b0fd3405039fd3415fd16c053535053535035fd3425fd3430330fd344fd345fd3460cffd347fd3483053503503050350fd340035fd349,0x5053e1039330353503350353530fd34afd34b0fd34cfd34d0b50f090ba0b50fd3405330595035503e005033fd34ecf0fd34ffd350f190fd3510fa4505fd2ee0,0x35030500fd30700fd3280fd3360fd33c303030300fd3400303550503e1039330353503350353530fd352fd3530fd354fd3551b51f041b51f0b5f84512fd2ef13,0x51e2fd3081fd32911f0411fd33d2f195132fd3565fd357153535151313151fd3442fd3581cf2fd35913e313315fd34935353352f191313313232132331131311,0x311312fd35a21fd35b2b5b4f042bab4b52f19533252533253535335f195f6b2cff19fd35c2f19f19fd35d3e05fad532fd2f0235b4335b4fd309b4f88b42f192b,0x4fd33e3e553532f193e1fd0353e22323323325353533233fd35e2fd35f2fd360fd361b0e032cc235b233b2b2fd30ab29b2b52cc2b5b2fd362b222fd33f335335,0x3e19393253325332323353e05335332f3725f373232b23b23b25332533b2323e1922fd3632fd3642cc2fd3652ccb0e032cc235b233b2b2fd30cb2fd32bb222b4,0xb2b52cc2b5b2fd3663353353e1535323232533253e053e053232335332cc25ccb23b23b2323b25ccf6b33253355fd36722fd368ccfd16c2cc2f37ccfd3693e01,0xb51fd36a1cc1b5153313252cc5151313151f37c2fd36b1ccc2fd16c133b0e012cc1351e2fd30d1fd32c1e13e113315353132113313232132cc33513131e22210,0xfd2b450b2fd2f60350b50fd36c0b50d7010100fd30e00fd32d01013030050305031030e2105003b25330513310b2301b2311d750330d71f6b0f271fd36d3351d,0x7031d71e050fd36e011b51fd36f1d71b51533135513b2515331d753e01d71f6b1f271fd3705fd2b551b2fd2f713511511d71fd30ffd3101fd32efd32f1e13e11,0x35315535313511533513b23b21b2311d73e151e2fd371fd37215fd2b651b2fd2f81351b51fd3731b51d711511d71fd3121fd3301e13e11533551313531553531,0x35113b2533151533513b23b21b2311f2751d7d7fd3741d7d7fd3751331d731351351f27131fd376fd37710f67f440fd2e9fd2f909fd2fd01010b50fd3780b50f,0xd31d00fd31300fd3310101909010bc00fd344030fd379030e110fd35e01bc91039cc930f3709901fd367910d7131d7030bc101e10cfcf1cfcffd37afd37bfd37,0xc0cf1cffd2b2fd2b8f45b12fd2fa2b1fd2feb4b1b1fd304b4fd314b4fd332b4d922d9b4b4b52fd3192b5b4fd37d2e1b12b12fd34afd34b2fd352fd35322fd35a,0x22fd35f22fd37efd37ffd380232f1923fd3815b12b12b12b12e332cc232ccfd36eb1fd371b1fd37622b1fd382d7fd383f6b232f27b13fd3845fd37afd37bfd37,0xc2cfe32cfcf0b50cffd385fd3860cf0cfb5bb0cf03030fd387032cc0f37230f27cb303cfd70cff682cff570fa5b602fd2fb09fae0cb0fd3050e220b42020cb0c,0xb00fd34c00fd35402020929202902e10cbfd3720fd37722cb0cf2cfcae01b51cffd38afd38b1cf1cfb5bb1cf7313cffd38c13cfcc1cc731d713131d7cfcff571,0xcff68fd2b3fd2bab61fd2eafd2fc17fd3001e2fd315fd3161fd333fd3341cd11cd17e11771fd34d7fd35571fd35b7fd360fd361117717fd3637fd0bc1fd36871,0x17171e2cfe0cae005030305330b06b0030b50a0a0b56503e0050336b60bf6bf0bd30300500503030e0300350500a303e10363303636030a00a00a0a0a0336035,0x35306fd38d0fd38e6253e125332b02b0332b5ae1b4b5253e1552b6b7fd38f2bfb7bd3e4b453a53e2535323323e0a323e2232332332b433ab4ab4ab4aa2aa5353,0x533233b72bf2b7fd3900e440490094240e0f44080810bc0e0f5a40300fd3914030e110b7004bc40e070200262e64242e1424262f450e0808b12b1226fd180226,0xfd38d2e0fbb2e0bf2e0fd39242322bf423b12fd182424230202720e04404204008a800bb00b604304300fd393044b30e020e5200200b6b30b30e0f4b0e0fd38e,0x2020e1274474224068a860bb17b674314367fd394744722007171e07e3b67b6001771676771f2477b7fd3901020230300f8200ba030300fd39500fd39600f0c,0x30b503fd3970b700a303e10630330b0036b03636030a0f3f0a00aba0b5f3f030b50aba50fd398a0aba0360beb8030b833d53b730aa0606b7bd0bfb7bf0b6202,0xfa300ba0db0db0e22da02c300f13030b5030aa0db2db202db02e230b0032b00a0a0fd3990e0ba0bfaa0aaba0b5bf030b50aba50dbb70b322dbb3b8030b8db3,0x2bf0b7fd39a0bd0bf0b60fd39bae080a00f0c80a00b5003050e05030e1fd3950e0f09f010c30e2b9b0003500bb08a08a00bb0035005fd39c0e0b30fd39d0b90,0xf830e55300303050e2d20d230fd39e008a00bb00b508a0030b90e0f5608a08a00bb6030e0b6060e03060e06030e1fd3960e0f056060e0fa40e56300303060e2,0x606306081a02f1382a01b5113223e01331f17fd397f02f32102da201f04b353fd39fb9b0b9535fd3a00bb28af2f8a20bb533506b60e051f8433105b303232335,0x335fd3a1f02f56f56fd3a222f2f33fd3a3fd3a428ab30bb20b5b38ab353b9b9320f2fb38a28ab30bb55353b35f8f0660e0b4b43223e05335b3b7b3fd189b302c,0x320b3f195b4fad33b455b30053232335335fd3a5b3fd0c7b3b322b333b3fd3a60b5b530a0033a03e00e2a0a03030050305033030e2505003b0b0330b03e10b03,0x3b03b0ae00b80f050b80fd3a70b8b8f1e0b8b8fd3a8035053530b30be0b5b5a0fd12eaba00babba0a0e0f3f0ba0a0fd399aba090600bb030f0503d40d40e2fd,0x3a10fd3a50036b0630b09696066096960b863036b80aa0bb6f1e0b66fd3a90660fd3aad4fd0c3d406060b5b5a0fd12faba00babba0a0e0fd3980ba0a0bfaba0c,0x50b000bb030f1e03c50b30e2fd3a20b3003b0b0b330b0c5b0b3b00b0c50c5b0b3b00b8b3303b3b80bb0f050b60fd3abae00b3fd3ac0b3e10b3fd3ad0fb0f6900,0x30b20e080a00fd3b080a00b81030e210be0e0fd2b40e55300b930e0b880a00bb80a03050e2be0be060e0b30be30e0b8518a60fd3b110b868a60053b9b9360b86,0x8a68a60bb0033b6b36fd3b2113663e01035301b86e11b76151fd2b5331003636e05336e2fd3ac6fd18a60330113b2b23e081a0b8fd3b38b8a01b815353b81b8b,0x3d5b3fba1b3b3151fd2b633150505535353b93b9550b8b88b8a0b8bb8b8a5335fd3aab3fd18bb3e2b8506b6033b8535b830090d10e010d1080a00fd3b480a00f,0x5a0e110d10e0f670e5d1900b9300d10d100bb80a00bb80a0e2d10d103b80e1b60b3006b4b122b1226b1b1b36e202bf20b3fbb86a02bf82a06fd3b5fd2b26fd2b,0x8226fd39e6fd3a3b3fd3b6060b12b123b93b9b3b1b16e20b3fd3ad202fd18c606bb82a02f2f86ab86f8f363650b30b6e00e08a00fd3b700b608a0e2b90300b60,0x8a08a00bb030b80e06009020e0b30b30e2b3020e0fa50e32900b30b30e220b30e0b618ab60fd3b810b6b68ab600fd3b93b9b63b60b6b68ab68ab60bbb633b8b6,0x600117667e017716e110b7fd39a601f24fd2b31fd2ba771fd3a4fd3a67676be776e20fb0f6960f55f5560b60b65ba535bbb535b5335b5bbb5bbb5bbb5bb3e553,0x535353e3535353553535353f68f57cfcf0b053a3aa03033a0300b00e0fd3baab00a0fd3bb3503b0005030b0033030e22020ae03e102b035032b0352b0503e00b,0xfd18d0b00fd3bc0b02fd3bd0b02fd3be0b00360532302060ba530a0033aa033a30e1a0a0303005030503350350e2505003b0b0330b03e10b0303b03b0ae00b,0x80fd3bf0b80fd3c00b8b8f8f0b8b8fd3c10355b805b835350b30be0baf8230a0a0300aba0a0f3f0baf3faba0a0fd3c2303030300fd3c300fd3c400f05030f560,0x3fd3c50fd3c603e10630330b0036b036360360beb8030b833fd3c73fd0c630aa0606fd3c8fd3c90fd3cafd3cbfd3cc0b60baf09a0fd3baaba00baf3fa0a00a0f,0x3f0abaa0fd3cdaba090600bb030f0503d40d400fd3ce00f050fd3cf0fd3d00036b0630b09696066096960b863036b80aa0fd3d16fd3d20b66fd3d30660fd3d4d,0x4fd0cad406060bafa3a0a0a0a00ba0e0fd3cdaabaaa0fd18e0bafd18e2020db0db0e22fd3d502f1a00f1e030f2f03db2db202db02e230b0032b00dbfd3d60b32,0x2dbb3b8030b8db302fd3d70fd3d8fd3d90fd3da0fd3ca0b60fd3dbae00baf04a0fd3bbaba00bafd18ea0a0e0fd3c20ba0aa0fd18eaabac50b000bb030f1e03c5,0xb30e2fd3dcfd3dd0b3f1e003b0b0b330b0c5b0b3b00b0c50c5b0b3b00b8b3303b3b80fd3d10fd3de0b60fd3dfae00b3fd3e00b3e10b3fd3e10fd3e2fd3e30a0,0xf050a0bb0f83530505030e0fd3c300fd3ced20d200fb15039fd3e5b0fd18d0b03535053535035fd3e65fd3e70330fd3e8fd3e9fd3ea0b6fd3ebfd3ec30535030,0x300350fb10350503e1039330353503350353530fd3edfd3ee0fd3effd3f00a0f050f560a0fb15330b06b0036503e0050336b60fd3f16f1a0fd3f20fa45306060,0x30e0fd3c400f056060303030300fb10303550503e10363303636033603535306fd3f30fd3f46f2fa2f1e2afd3a0bb5f84532235335f56fd3c5f02fd3cff2f2fd,0x3d52fd3dcfd3dd2f1a5332fd3f5b0fd3f62b03535e03e125fd3f7fd3e82fd3f8fd3f9b62fd3fa3e85353e052f1a3e42323323325353533233fd3fb2fd3fc2fd3,0xfdfd3fe2ab3f1e2f2fb3a2f1a5332b02b033253535335f1a5f8f2b6f1afd3ff2f1af1afd4003e05fad532235335b3fd3c6b3fd3d0b32f1a2b3f1e3e253e05535,0x32f1a3e153e22323323325353533233fd4012fd4022fd403f8ab0b0532b023b0b933b0b96b96b9a2b02ab9b0b922b033b03353e1936325332b0332323353e0b0,0x335332b02b0b03232936395332b0335323e192262f582b02fd4062b6b0b0532b023b0b933b0b96b96b922b0b9a2b02ab9b033b03353e15363232325332b03e05,0x3e0b03232335332b02b0b053635323b05b0f8f332b033b05fd4072266fd18d2b02b66fd4083e0]) c l7 n7
  have l8_2:=lSF2 rd8_2 1483 rx7 (dH rP 5128 74 [0x2ab9b0b9a2b0e053223b933b0b96b96b922b02b03e1252b0b02b03e1b052b06fd4092b66fd18d3e853632323e3232332b033553635323fd40a2260fd2b453050,0xa0fd40b0a0b85030e2be0be03030050305033030e25050039b0330b03e1093035355b850330b8b8f8f0b6b8fd40c3355b8035b835350be0be6a6fd40d6b86a6,0x53e155336b06b0335b853e06b6b8f8f6b8b8fd40e5fd2b55366363535b86e2fd3d66fd3e03e3533553635353353353363636365b83e155353fd40f6fd41065fd,0x2b653553b8ab8fd411b8ab8b853535b8b3fd3c7b3fd3d4b3e13e15533553e1533553535353e05b0335b0353353353535355b85b8e0fd412b8b6b8fd4133e05b8,0x35353355b833fd414b3b3fd4150f67f6890d10d10d100a0fd4160a0fd3d10e1d10d109090bc0bc00fd3e8030fd417030e1fd3fb0fd40109bc9bc039b0930b009,0x909fd4079fd40a0b8bc3fd418b8030bcfd40f0fd414bcfd0cdbc0b6e2fd419fd41afd41b0b6e0fd2b2fd2b8f57b122b16b1b1b36e22fd3d72b3fd3e16a2fd3ca,0x2a6fd41c2e1b12b12fd3edfd3ee26fd3f322fd3fc22fd40222fd41d232f1a23b12b12b12b12e332b0232b0beb16b1b322b1b3b8fd41ef8f232b8b13fd41f5fd4,0x19fd41afd41b2b6e32b6b60a0b6fd420fd4210b60b6aba0b603030fd422032b00b6230b6b6303b6b80b6f442b6f450fa5cf9020b30b30e2b30202020cb0b300f,0xd3ef00fd3f402020929202902e10b3fd4100b322b30b62b6e2ab6b6fd423fd424b6e1abab6e03b63b6fd425b63b6b0b6e03b6e03b63b6b8b6b6f45b6b6f44fd2,0xb3fd2bacf7667677be6e2fd3d8fd3d96fd3e2fd3e37e5fd3f0767fd3fdfd3fe7fd403f8a7e36767676be767fd4157fd0ce7b6e40503050330300500503030e03,0x35050039b00b0330b50a0a0b5053303550330fd426fd427bd0b6fd428fd42905303e1039330353503050b500b500d20d203350353530fd42afd42b0fd42cfd,0x42d15332513e215355113315353133213132b01b0331b51a1a1b5151313151fd4262bd1b62fd42e133123113313232132331e3f021f361b511b5113131131131,0x2fd42f21fd4300e090900f68010140300fd43140300fd4260e21010e24044240e34140e0101002e4b4f572b12b1226fd18022fd42afd42b2e0bf2e0fd42f4232,0x2bf42322fd4322e062e3fd4334242342420e0a0a12fd18f414230101e00e04300fd43400b6043044042040e0ba0e0b504410e020e020200cf0b30cb0e0f4b0e0,0xfd42c02020e6114311fd43511b614314474214011ba110b51441120017171711cf1e261fd42d1e0f241e0fd4301171170e01011d4161b210b541311b84030110,0xe16101e24d441d401104b241b211b21e04411ce1e2fd1901e1b3b3c0b9b9c00880e166010b848318a403f2ab3b3c0e00b3b30c0f30fd4364c04c03c0c04b24b2,0x1fd1901f30cef30fd437f3014141e0f30fd43811b31b21b210b541311b84030110e1c5101e2413c51fd43941c501104b241b211b21e04411fd1901fd43a11fd4,0x371e2fd43b11b3121c21881e161f0a1e3b848318a4131f0a21e14f0a41c24b2411f301e44141f30f301e1bc1bc190110e010b841311b84030bc101e2bc011014,0xbc4194b241e34141cb11fd43c1e0b1e022b1b4b16b122dcb16b1dc22b11dcb842312b84b13b1b12b1b12b1e24b14b1b14b14b1fd43bfd1911f301f301dcb8414,0xb13fd43c1f891e0cbf8901b6cb43043f891b8cb44cb4b2b241f89f30fd190f30f891fd1921441e0f89b1b3b392290b3b30e1b7b70fb422cbe00b3b30cbcb991f,0x89f891e0b614314311b81143417fd43d47141e0fd1921e0fd19014411b11e0717171e47171e2771e17171e1f891b55335535b53b5335b5bbb5bbb5bbb5bb3e55,0x3535353e3535353553535353fd43efd43ffd440fd441303005005030300503050305030503505006303e103653305036b0330b0363603060fd4420fd4430fd0d,0x70fd0d70b50a0b50a0606053365030533650353530330fd4446fd4450fd4466fd4470bd6bf0bf6b63e1553553e25353535335353e253535355335fd448fd449f,0xd0d7fd44afd44bfd44cfd0d8fd0d853535353fd44dfd44efd44ffd4500503050330300500503030050305035050039fd451b0f030b035350b50a0a0b50535303,0x5c95c90330fd452fd453bd0b6fd454fd45505303e103953305353503050fd4560fd4570fd0dd0fd0dd0fd4580faf05335e1c9035c935350fd459fd45afd45b0f,0xd45cfd45dfd45e5353e2553553e2535335fd45f535fd460fd461fd0ddfd46253535c9fd463fd464fd465fd46635353e25355335fd467fd468faffaf5c9353515,0x332513e21535511331535315332513132fd469b0d61b035351b51a1a1b5151313151fd4522bd1b62fd46a133123113313232132533151e2fd46b1fd0e01fd46c,0x1fd46d1fd0e11fd0e11313151315131fd46e2fd46f2fd4701fd4715353e2553553e2535335fd472535fd473fd474fd0e1fd4755335fd476fd477fd478fd47935,0x353e25355335fd47afd47bfd0e0fd0e053530e060b240300fd47c40300b50e0ba0e0b5010e0fd4420e0fd456001fd193001fd47a04040e214240b20e243401b8,0xe01010e110e0110e0b90c0008a800bb0c00e0fd4430e0fd45740308a48300fd47d00b3fd19400fd46bfd47b0e2b300fd47e404034240e5fd0e60e0414f2ac00,0xe02010e0b20b240300fd47f40300b50e0ba0e0b5010e0fd44b0e0fd467001fd195001fd46c040300fd48040e21424020e14410e210e010e11100121212118a81,0x1bb1e16fd44c11fd458fd4681e0bf1e0fd46d41318a48311fd481121121142442411fd0e60101e0f0a1e2b84141302010e29090e0fd1960e0fd43e0140300fd4,0x8240300fd4520e0fd4440e0fd459001fd197001fd46e0e2104044240e340310b8400110e0101002e56fd19822b4fd43f2b1226fd44522fd45afd45b2e0bf2e0f,0xd46f42322bf42322fd4832e2b12e242442420e020fd0e6b1dc2212b8414230101e00e04300fd48400b6043044042040e0fd1990e0fd19a0043401b80e020e020,0x20e0fd19b0e0fd4400cb0e0fd4460e0fd45c002bf002fd4700e2b30e1220e0114311fd48511b61431143417fd4864214011fd19a110fd19911b8414311200171,0x7171e0fd19c1e0fd4411e16fd44711fd45dfd45e1e0fd19d1e0fd471171171170071e001013090e25030e03c40c30e06fd19e00350e335005fd4870030b70fd4,0x889060e0fd3400e0fb105050e05005fd4890b700330fd48a005e060c76c70e26060055606006fd48b09fd48c0e25fd48d0fd48efd48f0550b70fd49006609696,0x56650969606060e2606065605d55b7506fd4910fd49260fb65330b06b0030b50a0a0b56503e0050336b60bf6c30bd303005005030300fb603035505006303e1,0x36330363603060e2606033603535306fb70df6e003502b09353e0b2b9b9b2b293539b2fd49533922fd49690b9c79b9c7090b959b9c709936630e0c790959530,0x5939509c79c70c790933590593e009c79c733220fd48bfd19e95e00fd4970b00b00fd4980fd4995fd49a5fd49b05fd49cfd49dfd49efd49f0550fd4a0fd4a1fd,0x4a20fd4a3fd4a4fd4a590c79c700fd34100fd3e50505005fd4a60fd48b05fd4a70fd4a800c790959c70f1b99509c79c7050fd19f0e2fd4a90fd038055fd4aa05,0xfd4ab5fd0eb50fd4acfd4ad0fd4aefd4af95f1bf033050350553053e103933035350fd48c50fd4b00fd4b10f0f0fd4b2053535035fd4b35fd4b40330fd4b5fd4,0xb6fd4b70fd4b8fd4b9fd4ba05005030300350fd48c03505003050e2fd4bb0fb203350353530fd4bcfd4bd0fd4befd4bf3353353553553e25353535e03553e253,0x5353535335fd4c0fd4c1f0ff0ffd4c2fd4c3fb2fb253535353fd4c4fd4c5fd4c6fd4c700a00fd4c8009f1b00350e13500d8fd4c900f510f3e0fd4ca0e1b2fd49,0x7009fd4b000f090e0b500d4fd4cb001fd4cc0e0b401090e3900900fd4cd0d40fd4ce0e2b9b000c0fd4b100f0908a0e0b500b3fd4cf00fd4d0fd4d10e0b30fd4d,0x20b90e8c7300c00e2d2030d20e2d20f01c00fd4d30e0a0e2c7030e030d80e2f3e0fd4d40e1b2fd498003fd4b200b50e0f1f003fd4d5001fd4d60e0b4010f9c0e,0x430e0fd0f330fd4d70e0300fd4d8009f1b00350e25fd4d90030fbc0fd4da0e1b2fd49900350e235001b80e0fd4db01090e4330fd4dc00fd48d5039fd49a5fd49,0xb0535350fd4cb0fd4cf0fd0f50fd4d55fd4d95c90330fd4ddfd4defd4df0fd4e0fd4e1fd4e230535005005030300350fd48d03505005303e1039330353503050,0xe2fd4e30fd0f603350353530fd4e4fd4e50fd4e6fd4e73e0500535530d2d20e13e05505d8fbcf47fd4e8fd48e53fd49cb2fd49eb25351fd4d0f42101b8535035,0x331fd4e9fd4ea15e205035fd48e3959533050d80355d8305d85d85fd4ebfd4ec5e1d800fd4ed9fd4eed890fd4efd80055d80fd4f0d8fd4f1d8fd4f20fd48ffd4,0x87059fd49dfd495fd49f0f359fd4b35fd4b40fd4cc0fd4d10f420fd4d60550fd4f3fd4f4fd4f50fd4f6fd4f7fd4f890f739fd25500fd34200fd3e6005fd4f90f,0xd48f05fd4fa0fd4fb00fd4fc900599509fd4fd9fd4fe0e2fd4ff0fb30fd500fd5010fd502fd503b855c95c9b85b8c9b8c95e0b8c9c9b8c9b8c95e1fd2bbfd343,0x5fd39cfd3e75fd4d95fd4875fd5045fd50555fd5065fd09f5fd5075f355fd5085fd509fd50afd50bf42f42fd50cfd50dfb3fb3fd50efd50ffd510fd51100b600,0xfd512009f1b00350e33500d8fd51300fd5140fd5150e19fd4a0009fd4b50e3bcfd4dd001fd4f30e0fd516fd517001fd518090e49bc00fd519fd51a0e0fd51bfd,0x51c039fd51db0d60b09fd51e350b50a0a0b50b81fd51f35031fd520b8c90fd521fd5221fd518fd52390900fd34400fd3e8010bc0e210c300fd524901bc910990,0x1fd5259101010e21010bc101e10fd526fd527fd5280c41c4b7b7b1fd4a12fd4a22fd4b6b1fd4b7b4b3b3b4fd4dbfd4deb1fd4dfb1fd4f4fd4e9fd4f5220fd516,0xfd51702b6fd529fd515fd529fd523b7b7fd345fd3e92b7b72fd52ac3fd52b0c30b1b13c73c70e0d20d2b1b1d83f4730202c40f392f59023c4002e1b4fd3462b3,0xfd3ea2b12b12fd52e2b722da22c322da232c323b12b12b12b12b12b12e332b0232b0b4b1b1b3b4b3b4b3b4fd52f22bfb4b4b52a2b5b4ad5b1b7b1b322b1b3b82,0x32b8b13b7bd22b6b6b752bd23b6b62b6b600f1200fd531009f1b00350e0f090e0f3e003500d8fbc00fd5320fd52e0e12fd4a3009fd4b80e3b3fd4e000fd4eafd,0x4f60e12b60f00f00090e49cb002c400fd529fd52ebdc400fd5333c7c730fd534d2f3ef01fd5350fd536d833d80fd537f39f59c4fd5380500fd490fd4887fd4a4,0xfd496fd4a5fd0e9fd4b97fd4ba1fd4d2f8611fd4e17fd4e27fd4f71fd4f87701fd518fd5290f00f00f6ef7afd347fd3eb7fd539fd4907fd53afd53b7700770fd,0x5370fd53cfd53d1b67313fd53ebd13fd53fb01b0731b51fd540aba1a1fd541b5bb1b813131b813fd542fd543bd1b6fd544fd545551fd518f127e11fd3487fd39,0xdfd3ec11771fd5157fd48871fd5467f00f0011fd5477117717fd5487fd0e91fd54971e3fd54a1f861fd54b11fd0f3117171e2fd54cfd542fd543f08e0106fd4a,0x60350e23505fd4f90330fd54d5fd54e0b70fd53906303e10630305035363603060e250e0506060360300353530fb650606505001f12fd52b2da02b6c41b6fd48,0x953fd4a72fd1a125351f02f17115353fd4fa1fd504331fd52a2da2fd53a1fd546c353fd54f5fd55055350d2f010533502fd551fd552c420fd514005e0fd2bcfd,0x3495535fd489305c303e5fd5532fd5542c420b6c3fd533bd2c3e00f12c3535530d2c3055353c35fbc0c3fd555fd556c3c30fd53200b753fd4a82fd1a22535b4b,0x3b3b455353fd4fb5fd50533c3c32c32fd53bf00f005e335b73c30053e5fd5572fd5582fd559663c72b025359b2bb898ab20c7f1bc78a08afd55ac7fd55bb2535,0x3fd4fcb2fd50633fd52422fd5470b9c7b905e005036633030e03e199fd55cd25335c70f1bc7c7fd55dfd55e0f3ec7fd55ff01332266392b02935b2b9b9b2b293,0x539b2fd5073e2922fd5480b9c7b9099366390b959b9c70953030e1c709339353e1229c79c7]) c l7 n7
  have l8_3:=lSF2 rd8_3 1483 rx7 (dH rP 4540 83 [0x663c72b02535b2b9b9b2b25353fd4fdb2fd50833fd52522fd5490c7f1bc72b002b6fd560c7fd5615b9c7b95e036635050553e053c75c70c70d2335c7fbc35355,0x220c7f1bc70fd562c7fd5633310b0c2fd564fd5651c7b0c20f1b5005c750d2f01053350c2fd566fd567c7c20f1b33663c72b025351b9b9115353fd4fe1fd5093,0x31221b9b9553663e1c73533220e1b2fd1a3003500b500fd56800fd56900b50e335001b80e0b401050e8530030e050e0f090e0fd56a0f3e0fd56b030030fd56c0,0xe26fd14c009fd4c000b500500a0030e0ba0e0b500d4f2b001fd50a0e0b401060e0500fd4c80e593090090e030d80e0f3e0fd56d0e1fd56e0d40fd56f0e2b9b00,0xc0fd4c100bb808a0e0b3fbd00f2afd50b0e1f3c0b30fd54a0b90e8c00c730e5d2c0003d20e0fd57000d20f010e1b2fd14400c5fd4c200b500fd57100fd57200,0xb50e0ba0e0b500b3f3b001fd50c0e1b4fd52f001fd54b0fcb0e8c730fd55c00c50e030d80e0f090e0fd5730f010e0f3e00c500fd574fd5750066c2fd4a92b02f,0xd4bbc2fd4c3fd4cd1bb8f118a11fd4e3b3fd1a5b3fd4ff1fd50d22122101f09d28a08afd5761fd577b9b9fd2bdd22662fd578d2fd5790c30d25c2c23c73c7fd5,0x6ef110f3e0f01e0f0af0ad83f473220d20fd57a0e3b2fd1a600350e350050030030035001b80e0d501090e2500fd4d80e3930030e250030fbc0fd57b30e0d85f,0xd57c03e0500535530d2d20e03e0c4fbcf47fd57d663fd4aa6fd1a76535166115353d81b8331b7b71665500366399330330fd57efd57fd553fd4abb2fd1a8b253,0x51b3b3101b8fd580b3fd5810b3fd582d81b815353d81b8331b3b315e20505535d533535e0330d20f01f4750d8fd583fd584c4d80fd58533d8335535f473fd586,0xfd5870e19f3a009fd4c40e3bcf0e001fd50e00f1200500b60030e1b7bd001fd54c090e2500fd5120e3930090e23d80bc0e0c40c40fd588fd5890066b1fd4ac2f,0x32fd4bcb1fd4c5b466b4dcfd4e4b1f18b1fd500dcfd50f220fd526fd527202b6fd542fd58afd58bfd58c66fd34afd3ed26fd48a6fd4912fd553fd557fd52b0c,0x30b12b123c73c7fd56ffd570f11f110e0d20d2fd57cb1fd57eb1d8fd58dfbc3f473fd58e50fd588fd58902c4e100fd48afd491fb7b12fd4ad2b1fd4bdfd4cefd,0x4d3f11fd4d7fd4dcb1fd4e5b1fd4ebfd501fd519fd51afd52822c4fd537fd543fd58ffd590fd59122f4d2fd2582fd2befd34b2fd39efd3ee2b12b122fd55422f,0xd5582e03223b12b12b12b12e332232fd56cb1b1fd1a9fd574fd57522fd1aafd1aafd59222fd593fd58622b1fd594fd595232b13fd59652c4c400b600500300f1,0x20e050e0fd53109030e0f090e0f3e030d80e0f390e12fd14a009fd4c60e3b3f4a00fb4fd5100e12b600f08f08090e3fd49200290e3cbfd57f0e02c40ca00c455,0x30c400c43030c403202300c400c40cb303c42c4f590fd492df02fd4ae09fd4be0e2cbfd4e60fd4ecfd5020c42c40fd53cfd53df0820f252fd25900fd34c00fd,0x3ef0cb0cb0202002909292e20cb0fd1ab020fd0fefd58722cbc4fd597dac400fd5333c7c730c4d2f3ef01c40f09c433d8c4f39f5900667fd4af6f8e6fd4bf7fd,0x4c716611fd4e77f207fd5031fd5117701c4b60caca166fd34dfd3f07667c4fd5597700770c40ca04040e542406060060e04460e1f0502060e3b50e1ba60100d4,0x10b40e8fd59840403600b94240e4f0c8080a0e0606c000b304640e2600f0c48308a403b70b300206a533553b0a3a335abaabaabaaba3e553535353e3b03b03,0xb03b053535353fd599fd59afd59bfd59c04040e5424020c500b20e044c50e3b504304300fd59d060e1b50e1ba0200100b30e110b402e062e24242e142426612b,0xb8182a020262121b3be424620206122121fd59e48328a4130e24040e342402090090e5f5a0e1fd59904bc4100bc0e1fd59f070e020010b702e062e5fd5a04242,0x32e1424262fd1802262fd59a0e0206b122b1b12fd1ac4242362fb7020272e0bd2e0bf2e0bd42322c34230e044042040e0f3f0e0fd1ad044cb0e1da020e520020,0xf4b0e1fd59bcb00b300df0e0220207743467fd5a14224066fd1ad660f3f74472217b674314367da007e067e3227e16617f5b7167fd59c00171767020271b677,0xb7df13e11535511331535315332513133213123113313232132b0331b0132331e3b71fd1ae1b51a1b51a1e2313151315131131131bd2bd2b61b612bd21b61332,0x53e125332b02b0332b5b4a2ab4b5253e1552b6b7da2c3b7bd3e4b453553e255355323323e02323e2232332332b4335b4b3b4b3b422b45353533233b72bf2b7df,0xfb65039f1bb0f030b035350b50a0a0b5053535035fd4d95c90330f12fd52ebd0b6fd515fd52330535005005030300350fb603505005303e1039330353503050,0xe2d20f0103350353530f39f590c4c400c703502b00e030e16030e06020ea60e2305690e25fd5a200350e030e050b70b7030203e069fd5a30e066063393e06969,0x69c7302b00356b9b96633b2336229009663363e1220060b90e0fd0c808a0e0b56060e06060e8603006060e160be030e2fd1af0b706060e0b500fd5a43060e060,0x30e0fd3966060e060b90e08a00f056060e06060e560e066060e06060e0a00b50e0f051060e01060e963060060e03060e2606006060603e065fd5a536630660e0,0x3e06b76b76536631661035301b8331b76156006336e03e16b70030b20e4301b800350010be0eb630030e260e050e030b70be30500f485be066c36fd5a6fd5a73,0x66fd5a86635066fd1af660f05633be66fd5a9006c4766716611771770b7fd1b0601b6fd34e667767e16f22009020e2b70b30e1b7fd1b002c30e0bd0ea9300600,0xfd1af0e1fd5aab70f4800302fd5ab0e2300df06020200fd34f00fd3f10cb0b30e22da02c300bd030b6030290929202902e230b0032b00b30b30e220b40b5bff1,0x30a0b50abfba0b3b70b322b3b3b8030b8b3302bf0b7fd1b00bd030b6052c3c366b66fd5acfd5ad36630660663536befd1b166fd5ae006c3b122b16e2b1b1be22,0x602c30b7c3fd35066226b1e122009090e210bc0e2bf01b600b7c30ea90630e2bc003b70e1500df00b7fd5af0e0690900fd35100fd3f2010bc0e3f12030fd51c0,0x31fd5b00b7c300b7901bc910990039b0930b01b79101010e2b50a0b50a01010bc100b8131b8031e10bd05bd50b6b6030b7bdbd0b61b61b6b60fd1015fd54e305,0x650e2603003360600303005005030305fb605505506303e10630363603060e260603605353060661b602bd62c301f12fd489532231f02f021133133102da201f,0xd5b0b753fd5b16fd5b2653506605335026fd5a9620fd5b30055fd48933505b703e5fd5b42fd5b52fd5b626c3b70fd51c20b6b76b6b753663066055353b75fd1b,0x10b76fd5ae6b70fd5b700b753223b4b3b3b4533533b702c320b7c355b7335b70053e5b72fd5b82b765302b02035668a866bb66fd5b908a68a06fd5ba633b2336,0x22b70056506063363030e03e166b76533660f056e0fd5bb0b76b76332269302b020356b9b96633b23e203362b006562290096633696fd5a306065963030e1606,0x339363e122969665362b026356b9b96633b233622b766fd5bc02b062b006fd5bd655663365060563e0536e006063356fd1b1363652206fd19e6066fd5be3361b,0x606fd5bf66fd5c001b06532231b9b91133133122160056606606335066fd5c1660fd19e335663363e063533220030b20e0b500fd5c200f0500b50e11030e010b,0x40e9630030e060e0f050e0fd5c30b70be030030be0e06060e0f3f00b50e0ba01060e01060e963060060e03060e06060e1606060e060b90e08a800f0c6060e2b5,0x8308a0056060e6fd5a40e15060630e56600360e060060600c50b20e0b600fd5c400f0500b500b50e0ba010b30e010b40e9630b700c50e030f480e0f050e0fd5,0xc5060e0b700c500fd5c6fd5c7006d26226168a861bb1b36122122161fd5c808a68a01fd5c9fd2bf66226fd5ca060663636e00b706e1bebe3632206060e130b20,0xe431030e010be0e9630030e260030b70be30e0f485be06150653e001365366316611035301b8331b7616605065fd5a536630660e03e06b76b756006336e03303,0x306b7d553b2b231b3b3161b60b3fd5cb6b3fd5cc01b815353f481b8331b3b315e005055d5335363655330606b750f486fd5cd6f480fd5ce33f48335535b73d5d,0x5009090e210bc0e0da0010b70e9630090e23b70bc0e0df060b7fd5cf006f39b122b16e2b1b1be22b602bf20b7bd6b6b602362c3065fd3526fd48a6fd491226fd,0x5b4b7fd5ac6fd5ad06065b12b123636e20e0606beb16b1be6fd1b1363650b7fd5cf02df6e000fd48afd491f59b122b16e2b1b1be6b62fd5ab2b7fd5afbd6b623,0x265bd52e1fd2c0fd35326fd3f32b12b122fd5b522fd5b822fd5d023223fd5d1b12b12b12b12e332232beb1b16fd5c6fd5c722fd10966226d522b1befd5d2232b,0x13fd5d352dfdf00fd59f0e26030e0f050e0fd1af030f480e06009020e2b70b30e0ca020e2fd4920e1290e3b7b70e02df0f220dffd5d400303003202300df00df,0xcb303df2dffb70fd492c49020e2b70b70f22ca020b620200fd35400fd3f40cb0cb0202002909292e20cb0fd1b2020fd10ad522cb61b606566c30136c4766716,0x6117717710b7fd1b0601b6660506fd5a6fd5a73663066fd1af660f05633be66fb700fd35566776fd5b6b7770077060f22b55335535b53b5335b5bbb5bbb5bbb5,0xbb3e553535353e3535353553535353fd5d5fd5d6fd5d7fd5d83e1b453553e2553553253325332533253e02323e223233253325332b0332b0b4335b4b3b4b3b4f,0xd5d92bf2bfb4fd1b3b4b52a2b5b4a53535533253355bff1d33253355b7bd2bd2b6e0b7bd2bd2b6e03e0]) c l7 n7
  have l8_4:=lSF2 rd8_4 1483 rx7 (dH rP 4538 44 [0x3e1553553e2553553535335353e253535355335fd5dafd5dbfd1b4fd1b4fd5dcbfbffd5dd53535fd5de3535bdbdb6b615332513e215355113315353153325131,0x32b01b0331b51a1a1b5151313151f122bd1b62fd522133123113313232132533151e2fd5df1f361fd5e01fd5e11f1c1f1c1313151315131fd5e22fd5e32c41c4,0x5353e2553553e253533553fd5e4fd5e5f1cfd5e65335fd5e7fd5e3c4fd5e835353e25355335fd5e9fd5eaf36f3653530e060940300ba40300b50e0ba0e0b50d4,0x10e1b4fd5da001fd5e906040300fd5eb40e3424090e144d40e020fd5ec0e1fd5ed0e1b90c0008a800bb0b30c00e1f0900b3fd5db00fd5dffd5ea060e4404424,0xe5f100c004f1040e0fd5ee020f100e0b20c540300fd5ef40300b50e0ba0e0b50b3010e1b4fd5d9001fd5e00c504040e3424020e144c50e2c60e020e12e3128a,0x821bb1b3212d2122bf221fd5e141328a48321fd5f02e4622fd5f1424234242fd5edf1f0202c62f0a424020fd5f20e29090e0f5a0e0fd5d50bc0140300bd40300,0xf120e1b7bd001fd5e2090e040300fd5f340e1424020e54bc40e0702002e56fd18022b4fd5d62b12b12f39f592e0bd2e0fd5e322da2e462e042442420e020f10b,0x12fd1b5424230202720e04300fd52200b60430043400fd5f442040e0f3c0e0fd1b6044cb0e020e02020e0f4b0e0fd5d70b30cb00c4002b6002c4020e62f087fd,0x58c744742240f08f10fd1b6f10f080f3c744722007e3176f5b771fd5d817717c417b6b6ca71c47e467722fd5eef460e0202e013512b02353e0b22b92b2332fd5,0xf5262332e23232232231e0251125152523152325112f02121fd5f632351fd1a12fd5f7221523e01332fd5f82fd1b7fd1b725e01fd5f91b01b01fd5fa1fd5fb15,0x151fd5fc1fd5fd2fd5fe1fd5ff2fd6001552e11fd3562fd39ffd3f511251fd54f2fd5b1225fd6012fd1b71512fd60211fd60325fd6041fd6052fd60621fd6072,0x251e3fd6081fd1121e251511511512fd60921fd60ac8b0b05fd2c1fd357b0b0fd3f65e2fd5505fd5b25fd60b5fd1b75b0e1c8c8b05c8b0c8b0c8b0d6d6b055b0,0xfd60cb05b0fd60db0fd112b0fd60eb0fd0afb0fd60f5fd6105fd6115fd1145fd612fd613fd614fd61511312fd61612fd60b1e6c21c211312112b01351e62121e,0x231e13112125fd60bd63e1155315133135351323312fd08551fd6171fd6181f0b1fd619151313151fd61a2fd61b1fd61c2fd61d13315355113315353e052fd0,0x85131e2fd61e1f8b1e231311311312fd61f21fd6203e2553553e25353535e03553e2535353535335fd621fd622f8bf8bfd623fd624f0bf0b53535353fd625fd6,0x26fd627fd62811a1fd629fd62a112fd16e11351e4f321fd62b11f811b411b2fd5f911c5fd61711f04110b51e10fd62c10e01fd3a00110211c5fd62d1e2fd62e1,0x12112b0112fd61811f0418a1e0b51e22121e02132121e1231121e0f021e42121e321e0a131212131e4f321fd62f1e22112fd5fa112fd61910b51e0fb51e10210,0xe0120110121fd1171e121e0315fd630112fd63111351e4fd6321fd6331131511b2fd5fb11351e351e0b81fd6341fd6351e052131e151311fd6361e0313121213,0x1e4fd6371fd6381e031e0512112fd5fc11351e3b81e0512121e021231e1351e2521e0b61fd639fd63a112fd1a111351e451e0fd63b1211fd5461c311fd5f5fd5,0xfd119fd61a01101e2fd63cfd63d110fd521001fd3f701101911fd63e1fd63f112e2fd5fe2e0fd61bfd62c262fd6342b121fd63cfd63d1b6b62e0fd5222e43232,0xe13232e0121f0213132b11e02c41c4122f9022132e1fd2c2fd35826fd3f82b12b12fd551fd55226fd5a922da232c3232e1b12b12b12b12b12b12232b0232b02e,0x1beb1b16e3b52a2b56afd641226beb16b1beb8232b8b13d522b1b6e0b7bd22b6b6252bd2b62311f121fd642fd643112fd64411351e0f041e0f321e2211fd5b01,0xb7116fd5ff117fd61c1e7b6b61f08f081e0fd3f971e1711c41c41122bd2332322312f02f32221fd6451331e122f9022152e2fd6002e0fd61d02f530fd6352cb2,0x10fd52121f08f08002e102202e0cb12fd6461fd6470b603030bd032b00b0230b50fd648aba0a0fd649b5bb0b8cb303fd64ab80fd521f12032fd64bbd0b62fd5e,0x85520200fd35900fd3fa0cb0cb00fd51400fd5b3020200290929202902e10cb0fd1b80e220f530cbfd64c0fd64d22cb0fd64e2fd64b0f08e012fd6011351e621,0x21332c35c312311331323212313e11e2b31b31e2531b4513131e2313122153352c3522322b022352b2bb828a212f0428a18a22fd64fb2332fd524262332e2323,0x32233131e03e1fd650f02221331f322fd651221f042e0fd6521332fd65322322b02235b22b92b2332926212fd65422b012b622fd655332e23233223523532e03,0x3121f021313e22fd65621fd6572e0fd658122322b02235b22b92b2332fd5252623e22e132232323113131e121f023312fd1b9313252fd659fd1a122fd65a3e01,0x1b01151131131135112fd616121e6c21c211312112b011351e62121e0231e231e0211b411b2fd60c113510b511fd65b11fd65c10b501101e10be10e013511501,0x101231131e2f321fd65d1e0f041e0fd65e1e3fd65f11b4116fd60d119fd62110b511fd66011fd66110b5011ba110b51e10610e013fd66211fd3a101101231fd6,0x501191e4f171e0f041e0fd6631f321e3fd6641b3b3c0fd608b9b0b9fd61ec0fd622fd62d0bb8f028a0f2ab3b3f2a066010f0428a18a20fd66500fd2c3f02fd66,0x6f02fd6673f023f0250b3b303232c0c01f321f17e0fd668f021313c0c011fd669fd66a12211b411b2fd60e11c5fd62310b511511a103011ba110b51e10fd6411,0xe01315fd6291fd62a11fd3a201101231211c51e4f321fd66b11fd6681e4fd66c112112b0112fd62411bb818a1e32121e1f3d1221e13211212311f021e921122,0x1e1511b2fd60f1135011010b811fd66d11fd66e10b81e10be10e015135101101231131e431e0fd1b91e0fd66f151e35fd6701e0b611fd67111b811fd67213151,0x2131e431e0fd1b91e0fd67315116fd61011351e451e0b8161fd64c1e055131e15131e0511fd67411511b2fd61111351e351151131131e051e0b81d51fd64d1e0,0x5131551fd63012131e123115131e4fd6751fd676113151e1fd67711b711b7fd612119fd62501101e20f1211511b610301b7bd110fd64e001fd3fb1315fd6391f,0xd63a101101231191e8211c4fd6781fd679112e2fd6132e0fd626b4262dc2b121fd526fd52821b6b62e2fd67a2e5f49223232e13232fd66c22fd1ba121f02fd67,0x722b112fd1b931325fd6781fd6792c41c4112e0f49f4922fd60922fd61ffd62ed92fd1ba2d9fd6362b12fd63efd63ffd5272c4c42fd64b2fd67bfd67c2e1fd2c,0x4fd35a2fd3a3fd3fc2b12b12fd553fd5542fd5b4fd5b52e03223b12b12b12b12b12b12232232fd65fb1b1fd1bbfd664fd669fd1bcfd1bcfd67d22fd67efd670b,0x1fd674b1fd67ffd680232b13fd6815c4e022fd6822332322312f02f32221f041331e022f902e2fd6142e0fd62702b30fb42b3210c421caca0e02e102202e0cb1,0x2ca1e0b611511311f12113511fd642fd64312131e0f041e0f321e221e0b7116fd615117fd6281e7b6b611f08f081e0fd3fd71f001f0011fd65971e7c41c4ca1e,0xc455131c417c4313c4c413c417311c411c4113131c4c4f90f00f00df1fd5f8fd60a17fd6201cd1e0cd1e2c4e01fd646fd647f087e11fd35b7fd3a4fd3fe1177,0x1c47fd5b671fd6537117717fd6567fd1bd1e2fd66a1fd119171704040e010e142409090060e044d40e020b400b504304300fd6830e1b40e0b50e1ba100d40e1b,0x40e14040b30e14240c000b90e4b300bb8080a04b34b300b30e420b300fd68484304380ab3004040e010e1424020c500b20e044b30e2b400f1e0e020e1b50e1ba,0x100b30e3b40a533553b0a3a335abaabaabaaba3e553535353e3b03b03b03b053535353fd685bfbffd6860e0404010e1424090090e3fd1be0e1fd68504bc4100b,0xc0e0700fd687020e3b70744742240b7b3fd18eb3b70fd1bf74472200b77fd6887e0171e07e10017f247167fd68617170202b67ca6b77df303005005030300503,0x503003003505005303e1039b0330b0039330353503050b50a0b50a0e2b70fd1c00533550303350353530330bdb7bd0b6e00b7bd0b6b605030305330b06b0030,0xb50a0a0b56503e0050336b60bf6c30bd30300500503030e0300355055006303e1036330363603060e2606033603535306bf0df62c35132fd60bb0d61b035351b,0x51a1a1b5151313151f122bd1b62fd52213e315355113315353e052c313123113313232132331e3f021f171e231311311312f9021c47e1fd2c5fd35c76fd3ff7e,0x2fd555fd55676fd5ae7fd689bd736b673da7b7776767e26fd68a76fd102736b0736b07676be776e0fd68b66fd1c16b5fd68cf0c6a6b56afd68dbafd68e6b76be,0x767beb8736b873d57b776c3c3b76bfb7bf6b7bd73b756b690900fd35d00fd4000bc0bc00f12030fd51c030fd53200fd5b70da0b700b7909bc9bc039b0930b009,0xfd68f90fd0ec9b79b70bc0fd1c20b50a0b50a00fd69000fd1c30b70fd1320b8bc3b7b8030bcb70d5bcb7bc0b6b60bdb7bd5503b6e00b7bdbd0b6e022322b0223,0x5228a82b2bb22c328a28a22fd691223532b2fd1c4262b7332e232323323b432e03e1b7b3225332b72b72e0f1e2e0bf2332b722322b022352b92b2223532b2fd1,0xc5226fd68a229fd68f22c322b022b022fd692332e23232332523532e033b422b35323e22b722fd6932e0bf23e01132231b9211235321fd1c6262b7332332e1b3,0x2b423352b72b73e02213313232332b7113b2b2320b5b4b4fd6942b4c3b40b50aa01b4353b41b80beb40e0b4353b45100132323e1b45b4b3b4b3b4b42bf2b4b4f,0xd695b433b433b4fd69611b466920b6b46fd69726c3b40b5b40b5ab4aba01b4d4f2bb4b41fd1930660e0b43fd6983b4fd3a510013232b7b49b4e133f23b4b3b4b,0x42bf2b4b4fd699b4b7b4e2d4b4fd69ab3f02b3b9b9c00b38a8b30bbb3e0fbdb3e0fd1940b36fd68b6b30fd69020c3b38a28ab30fd69b00fd2c6b3fd69c3b33b3,0xb33232c0b3b4b7b4b3e33b33b3b3b4b4b3b7b322b3]) c l7 n7
  have l8_5:=lSF2 rd8_5 1483 rx7 (dH rP 4848 4 [0x11b4b2b2c5b4b4fd18e20b5a2aba01b4b3f3bb4b41fd1950fd68eb40e0b43b33b4b310013232e0c5b422b433b3b4b3b4b3b4b4b3b4b422b4b4b3b4fd69d113b2,0xb230bebe020b6d5befd69e2bec3f230b815353f231b80bebe0e05e03531001323233b4b3b4b3b7533f23f232bf2f23d5fd69f35b73f233355d5d521b8b7b7fd6,0xa02b7c3b71b8113663166115353b71b8b766b73353353223b4b3b3b4b7533b7b72bf2b7b7fd6a15e113315533b733533b7b7113b2b231b3b313e015353b31b8b,0x3d5b3d5335e035322133132325533b4b3b4b322f23b3b7b33e0f2353223b3d5119b7b790d1d101b7bcf0ebcb71fd197b7b7fd6880b7b70e0fd35efd401c33b73,0x1001323299b4b3b4b3f233b73bcbc22b7b7dfb72bf2b72f49f902e2d9b42b4d92b1f492b3f492b6b7f492b7f49bd2b623225bd52e1b4fd35f2b3fd4022b12b12,0xfd557fd5582b7fd5b822f4923223bfb12b12b12b12b12b12232232b4b1b1b3b4b3b4b3b422b4d5b1b7b1b3bf232b13bf5b7dfdfb7b7fd68711766716611b77f2,0x7b71fd19dca66b677b733c33223b4b7b3f1eb3b7b4fd189b733f2322b7b7fd360fd403f001f007717b77b7fd69db7b7f55d57b77b7b72dff222b7f00dff00f0,0xc47b7b77b7cdf00b7f00cdb77f007f00f00f22cab7e0b6f227373df73b7f2273f22dfdff22dfdff227373dfb7dff497e1fd2c7fd3617fd3a6f8a7e2fd5597b7,0x77b77b77e2b77b7fd69677fd1c7fd69ab7b7fd1c8d57b77b55335535b53b5335b5bbb5bbb5bbb5bb3e553535353e3535353553535353fd6a2fd6a3fd6a4fd6a5,0x30300500503030050305030503050355055006303e103653305036b0330b0363603060fd6a60fd6a70fd1c90fd1c90b50a0b50a0606053365030533650353530,0x330bd6bd0b6e00bd6bd0b6e03e1553553e2535355355335353e253535355335fd6a8fd6a9fd1c9fd6aafd6abfd6acfd1cafd1ca53535353bdbdb6b6050303050,0x39b00b0330b50a0a0b5053303550330f12fd6adbd0b6fd544fd5233030050050303005030503505005303e103953305353503050fd6ae0fd6af0f540f540fd6b,0xfb50533550353530fd6b1fd6adfd6b20c4e053353553fd6b3fd6b4f54fd6b55335fd6b6fd6b2c4fd5453e1553553e2535335353e25355335fd6b7fd6b8fb5f,0xb553530e060940300fd6b940300b50e0ba0e0b501010e0fd6a60e0fd6ae0104040e21424090e14410e01010e110e1b90c0008a800bb0b30c00e0fd6a70e0fd6a,0xf40308a48300fd6ba0f020e1fd6bb404030e0b34240e5f2804140e02010e0b20c540300ba40300b50e0ba0e0b501010e0fd6ab0e0fd6b701040300f1a40e2142,0x4020e14410e210e010e1121212118a811bb1e36fd6ac11fd6b0fd6b81e1f04121121142442411f280101e141402010e29090e0fd1be0e0fd6a2010140300bd40,0x300f120e0bd0e0fd6b1010e040300f0040e014240e34140e0101002e56fbb22b4fd6a32b12b1226bd22fd6adfd6b222f9022fd6822e642442420e020f2812fd1,0xcb414230101e00e1fd67a044042040e0fd1cc0e0f3d04410e020e02020e0fd1cd0e0fd6a40b30cb0e0b60e0c4020e420e0114311fd52311b61431143417c3421,0x4011f3d110fd1cc144112001717171e0f241e0fd6a51e3b6b611c4c411c41711710e01010b003030503b9b00b0330b50a0a0b50b03303b050330b0b0bd0b6b0f,0xd6bc30300500b003030e250500b9b030b03e103b93303b93b9030b90b500b500b90b90360535306061b03313b4513b9b01b0331b51a1a1b51b01313151b06bd1,0xb66fd6bd13e3153b9b011331536313b411b9b031b013313b93b913b9331e3b91b91b511b5113131e26b410e4404090e010140300b040300b00e210190e04b940,0xe34140e010100b12b12b1e44b14b1b122b1e26b16b12264b13b12b0423b16b026b124b14b10e0a0a16fd1ce414b130101e00e044004300b000b60434b9040e0b,0xe0b504410e0b10e690e0b30cb0e220b420e31144714311b011b61434b914011b0110b514411b10017711717171e46161e171e00e0101ae0332c8b0c82b5353,0x55b55aa3e2553e125fd6bef1b2fd6bffd6c0fd5b92f3c2f042bf2c32f3d335b03b035e03aa5aba3e253532323e0a3323e22323232533abafd6c1abaababafd6c,0x2a2aba53535323fd6c322fd6c496fd12e69f65b2bb66fd6c5b2bafd6c1aaba9b29d4b29669fd6509b796366366b5b5b26b26e296966bbbab26b26ae0b2bb6b26,0xfd6c6b2ab2a6aba6fd1cfab7abab7fd6c7ab2669b2d4b2d4969622fd12f22fd271b2bb2b3fd6c822fd6c2aaba2b22b32fd55c2b72e2b232b2322b5b5b22b22b7,0x2b72e2b2bbbab2e2bbb3b2b3fd6c9ae0b2ab2ab7abab7fd6caa2aba2bfab2b3b2b3b222b3b72fd6cb2b7fd6cc6fd5b93e1fd6cdfd6ce336b06b5336b5abaa533,0x6fd1cfb56b83e1beb8ae06b6b7bf6bfb7bd33c833fd272f29fd2c83aba3e2fd55dfd55e36fd5bb3fd6513b733a363e26b036b03636be33a6fd1cfaa6aabaf29f,0xd6caab7ababe363d53b73b76b762c323232da232b02b5232b5abaa5a3b4bfb52b8db323b3b82b6b7fd6cf2bfb7bdae022c822fd273b4fd2c9aaba2db2db2fd55,0xf2b722fd65222bf2b4aa2db2db2db2db2e0b022b0b4ab4ab4fd6c7ab4abab4bfaa2aabad5dbb7dbb3fd6d022bfdbb72bf2b7fd6d100b2550b20b23533030e032,0x3233b28b28b29b2beb20b88b2ab2b2fd6d280a13310b2be01b2d516633b222be3663b2563353223668a866bb16b868a18a66fd6d36b233622b765b2653635b23,0x131e0663366b2661b8363516e116b716336b25b2553b23b2353223131e03232b2b233b28b28b2b3b2b3b21b88b2ab2b2fd6d481ab21b83b2351fbab2d5b2b21f,0xd1d0b2b2b3fd6d0122b266b333b25322300fa6d1fd6c30d10fd5243b739090e0323299b29bb8b289a99b7d11d1bc1d10f3a8d1ad1b7fd6d580a0d1b701d1b71b,0x23b23226e02262ea323262e13232b126e02fd6cb2262bb8282ab32b126262e0fbb2e0bf2e0fd6d682a22bf82ab22fd1c43232562e062e13323223228a82b2bb0,0x2b628a08a22fd6d7233b22d122002e00202e0020e0929922b32b3202b702e362633fd6d83223668a866bb16b668a18a66fd6d9633b2226d16fd274fa76fd6c47,0x67fd653b77171e0776e0b7fd6cc6617716e21f2466b7fd6d11626205030305039fd1d1b00b035350b50a0a0b50b0353035c95f030330fd6dafd6dbbd0b6fd6dc,0xfd6dd30300500503030050050505005303e1039fd1d13350353503050fd6de00fd12700fd6df0fd1260535e0c905c935350fd6e0fd6e10fd6e2fd6e315331355,0x135fd6e4b01b035351b51a1a1b51b01313151fd6dac2bd1b6c2fd6e513e315355113315353153551153113313535135fd6e43351e3fd6e61fd1d21fd6e711fd1,0x28113131511511fd6e8c2c2fd6e91335335b253b053353353939393b2353533b23b23b0b035939fd1d1b25c83535b233b2b2b0b29b2e2b0b2b0b235b2fd0d93b,0x233b0b2b033b2fd0d93b2353e09be9be9b2c89fd6eab2135315153b0511533515353135153b231e2b0b01515151e0fd6e4b25c81e2b01b01e2b21b21351fd0e2,0x31fd0e21e051fd0e233133551b3b31c8b2c8b2c8fd6eb3e01090149419191b240311fd6ec41310b5011ba110b511016fd14c110fd6de1e14b21c84131b2161e0,0xb291e343411b8191e291e161e0c00c00c0b0c0e04b04b3b00880b9b90660403b08a483c00fd6edc0b3b3fd6e6b9b0b3b9b0c04b24b2b0b31919e0fd6eeb06614,0x14f2ac01e0b0c2110c5014c541c51c51b240311fd6ef41310b5011ba110b5110fd144101e0fd1951e0fd6e74b21c84131b21b21e0b2c51e24411fd1d31911fd6,0xee1e2c51e0fd6f0112c211b01c214b041b01881e161fd6df1e141318a48311fd6f121e0b0c2114b2411b01e361e2b8414131b091e10901919149419011011403,0x11fd6f241310fd6da019f3a110fd6e01e0fd1971e0fd6e891e04b21c84131991e441311b8491e191191e0b12b12b1e64b14b1e06b1b422b16b1fd6e1b122c24b,0x13b12f03423b1c2fd6f32b1b12beb1b3b14b1b3c84b13b1fd6f0c21b01b0b16c2b11c2b8414b139191e09e044904399fd6f409b694349b2c8b294319b0fd1d39,0x91fd1d41943491b8119b190909e50b390220990992bf29c2fd6e92b39299b39e0c2c21991144714311fd6f511b6143417c811431e0fd1d41e0fd1d311b841431,0x1b11e0771171717171e56f8e11fd6e2fd6e31e171e0be71e171e291100d41610b541311b040301101106101e246416421b0413161e061661e24411b91e261e20,0xc51b210b541311b04030110110c5101e24c541b0421b0413121e0b21b2c51e2441161fd6f611b01e261100bc1bc01101e00b041311b04030bc101e2bc14bc41,0x191421b04131b7bc1e4414121161e02e4b12b12b12b12b12e112b042312b04232e44242e0b12b122422b0423262121b912b8414236121e02201b624304321b02,0x442422b0224312b9b0221fd1d51441e02e0002e00b320290b7202e8b32b7221261e0b614314311b01447412b011431e0b01e0fd1d61441121e0717171e47171e,0x27171171671e3613e1b453653e25536532532532533253e02323e2232332332332b0332b0b4336e2b4fd6f722bf66b52a2b56a5363532355bff1d33253355b7b,0xd22b6b66bd2bd2b6e03e015331355136b01b0331b51a1a1b5151313151b06bd1b66d613e315365113315363153551163113313636136331e36161fd6f811fd1d,0x7113131e2fd6f96b7fd1d810e24040e2640300ba40300b50e0ba0e0b506010e0601460f0340306060e34460e06060e160e740406088006060e1fd1d90606b90e,0x4640e560604640e0606060e24040e2c540300fd6fa40300b50e0ba0e0b50b3010e1b4fd6f7001fd6f84640b70b20e344c50e260e0b70e1c2262c26c26c24646,0x6188116b3122122141368a48361fd6fb26624646e00b706e0f0a46406060e64040e090e2bc0140300bd40300b00e1b7bd001fd6f9460f03403090e74bc40e070,46848]) c l7 n7
  have l8_6:=lSF2 rd8_6 1483 rx7 (dH rP 4617 90 [0xb12b12b1e44b14b1e06b16b1e122b1226b16f8e26b124b14b10e0606b16fd1da4b14b130b706760e044004300d600b6043406f0300430e0fd1db0e0fd1dc044c,0xb0e0b10e690e2b30b70e12b600b7fd1d820e3b7744767d64774066fd1dc660fd1db74476b1007e916711771761b6ca17677660e060b72b0b0332c8b0f032b035,0x39b52a9a2b5953e12595253e12fd6542bf2c32fd6fc335b03b035e03b053e29359fd5a33232332323e323323232533b09b0fd1299fd6fd22b093535323922fd6,0xfe00b2353b2b050b203232b2b23030e033b9b9b26690b2b5b22b002b5b2b2fd6ffb222beb933b90a0a1313e01b2b4100b2363b269060323266b266060e066b23,0x36b9b966fd1cfb2226b966b90a6ba06b5a6b26b2161b26616b4100b23fd7003b2b0fd6fd0b203232e0b2e00b20e022b233b2b26690b2b5b22b002b6b2b2fd701,0xb9b9b0b20a2ba02b5ab922b91b21b2c5b2661b2b4100b29b239390b203052320b0b2b23030e0b2b9b2b90b20b2663e2b222be36631313b25331b2916335362b0,0x26356b9b966b23313e212b0665622b765b269b253636b2fd0d9663636e01616633616b8313653316b71b25b25b23532253b233232b2b2fd0d9b2b2353b2e1b9b,0x2b91b21b222b26691b2b8b22b012b6b2b2fd70233b251b2b8313b253223e01b2b31009e03932290909b732329090e0b2b9b2b90d109b23b23bc91bc192299fd1,0x4a669962261b7912ea323be2262e13252322b0622662622b9be22b1b22fd1c532325b1262e062e0bd2e0bf2e0522b032322b62e0332322322b9b022b2fd1dd23,0x3b22922d622002e2020922020e1209922992e062e2633fd703362b0263566b9b0b966fd1de633b22213362b012b6665696fd275fd363622fd6fe767fd656b7be,0x67676e01616e0771717e0626261b666b7fd1df12e11fd3642b0f58112bc192921fd654232fd704131fd65722fd6931129112919292132b0231b012b021b01e2b,0x191b51a1b51a1e2bc191b8131b8131e2bd252b61312bd21b61b6b62c323232da232b02b6232b5b4bfaba2ab4bfb5f132b8b3323b3b82b695239bd2b0b022c82,0x2fd276b4fd3652b0fd4062cb2b3292922fd65822bf2b42929fd6ea292c89292e0b022b0b4b0b4b0b4b0b49b422b49b3b79b322b392bf2b7fd1df05030305032b,0xb0330b50a0a0b5053303550330b02bd0b62d630300500503030050050202002303e1032330323203050e220fd1e0035053230fd70520b7fd1d8135315153b0,0x5113315353132123231e251e0512121b0b025d6d61e2b01b01e221b413131e2c831351221b722b73e01090149419191b440311fd70641310b5011ba110b51e10,0x6101142419161e3441191e291e1c00c00c0b0c04b04c0c0b3b00880c0b3b3c0066040328a48320fd707b9b94242b9b0b3b91919e0b7b014141e022110c5014c5,0x41c51c51b440311ba41310b5011ba110b51e10fd1441011421d6413121b21e34411b71911b71e4fd7081122112121424121881e32121e1fd1e121e042411b01e,0x44141221e1090191494191901101e140311d641310b0019bd110fd70511421d6413191e5414121191e02e842422b12b12b12b12b12b12e2fd7092e14242fd708,0x2121b012fd1e2414239121e02e0442e0f03422412b0fd1e3221fd1e41441e02e00202e50290929202ca02e31291144714311d611b6143412d611431e0fd1e41e,0xfd1e31441121e07711717171e7b6b611b7fd1d81171e4912b0b0332c8b0d62b0353fd70ab52ab0a2b5553e125fd70bf1b2fd70cfd70dfd5bc2fd1e525253e35,0xb03b035e03b053e253532352c3332323e2232332332533b0fd70eb0fd12ab0fd70f22b053535323fd71022fd711b25b2353b2b050b203232113131e033b9b9b2,0x66b3b222b40b2b5b22b002b5b2b2fd712b933b90a0a1b2b8313b250b20be336f7eb2363b26fd70e060323266116161e066b2336b9b9b222606b562b002b666fd,0x713b966b96b20a6ba06b5a16fd19361b26f2b0606b46b2f7fb23b33b2b0fd70f0b203232e011b21b21e022b233b2b266b3b9b9b2b2fd1e6b0b2b922b90a2ba02,0xb5ab2b21b2fd195b21b2b2f3b660b20fd714b4b2b25b25b235350b203232113131e0b2b9b2b90b20b26633b222d50b2b8b22b002b6b2b2fd7153663b251b2b83,0x13b250b20be33633532236b9b966b233662bf26b7fd71616b862b012b066fd71765b265b2536361fd0e2613131e1616633616b8313656e133b25b25b23532253,0xb233152321b0b21fd0e2b213131e0b2b9b2b91b21b222b266b33e2b2532231b2b8313b25d5b2b2d533b7fd279fd367fd407fd5253b73fd7100b701132329191e,0xb2b9b2b90d10d1b23b23bcbc1b7fd197bc1bcb7f0e2266b7b7fd71862260b70b799633fd719322366b9b0b966fd1e7633b2226b766f036fd27afd3686fd659b,0x7fd711767117171e066161616fd19d7176f206262b66ca6776fd5bc7373fd71afd71b736b06b6736b56fd71caba6a6fd71db5f0c6b87373beb86b0b06b6b7573,0xb7bd77c877fd27bfd2cefd36976fd4087e2fd562fd56376fd5be7fd65a7b7776767fd6eb7e0c876b076b07676be776e0b066b0fd7146b76be767d57b77b76bfb,0x7bf63030050050303005030503003003505005303e1039b0330b0039330353503050b50a0b50a0e2b70fd1e80533550303350353530330bdb7bd0b6e00b7bd0b,0x6b6b400911403b46fd71e463b40b50b4abaab40b51d4b4106606699b4494b499b442429b41e0661b43b444d4b49b422b4b49b4e1b300c0b3b00b08a8b30bbb3e,0x10660403b08a483b30fd71fb9b9b0c0c0b0c04b04c0b3b3b04242b3b9b9b0b49b49e0b3b0b34b043b4b322b0b400c511b4b4b00b4abaab40b51b3b410fd144b4,0xb2b2c5c5b44b34b4b3c5b44242e01e0b2b2122b444b3b4b3b49b4b4b3b4b422b4b2b2b4fd72090091109d1fd14e990fd1be1bc9199f0309909b79e249499114,0x2421991b4b0b4994bc4229792297b7fd7187e11e076fd157771f241771ca67b67674474224b4b7b0fd1e6b0b7b4fd1e9744722997e31e0771fd720b792922b0b,0x332b02b033c2b52ab0a2b5553e125c2f1b2fd721c2fd5c02fd1e53e1252533b03b03553b053e253532fd616323532323e2232332332533b0fd722b0fd12cb0f,0xd72322b053535323fd72422fd725b1e1fd2d0fd36bb16fd409b1e2fd566fd567b16fd5c1b1c2fd726b136fd5c0b13c2b1b7b1b16b16b1e26b0b16b0b136b0b13,0x6b0b16b16beb1b16e3b56a6b56afd7276b76beb16b1beb8b136b8b13d5b1b7b1b6e0b7bd6b6e0b756bdb6b6b1310051b210b511fd72811b010b501101e10be10,0x1e03511b01231e031e361fd7291e600fd7221610b511fd72a11b010b5011ba110b51e106101e036116123161e061e5b91e261e200fd7231b210b511511a10301,0x1ba110b51e10fd727101e03fd72b11b0121b0315121e0b21e561fd72c11b01e46110051b2011010b011fd72d11b010b81e10be101e0513511231e031e531e261,0xe3b611fd72e11b811b0131512131e431e0fd1c61e0fd72f1315161e451e0b816161e0651161131e1613151b21e3b01151131131e051e0b81d51fd1a81e051351,0x21121b031511b21131e561fd7301e051e200fd7241b701101e20b011511b610301b7bd110f3a1e0fd40a13b71121b03151e091e921161e02e46262b12c226262,0xe1f032e43232e1323262121b912fd1c6313256121e02e1fd7092332322312b9b0221fd1e11331e02e0002e00b3202b32c20b6202e8cb1261e0b611511311b013,0x1fd731112b011351e0b01e0fd1ea1e221e071fd725161e7b6b6116f8e1e061b71171e2610b5b5330b05b0030330305a50b55a03e0050fd5690f3f0f050fd732b,0x3fd65c0bfb3c30fd733303005b5bb0050b53503050e1505005303e1053035350330350e2b30b3035053530b30be0fd56903030fd734039b00b093030a0a0b50a,0xce303b8b80b5b50fd735b3bd0b6b3fd73690900bb00fd3a70ce0ce00fd56a00fd5c30fd65d0b300b3909ce9ce09909b39fd7290ce0b80b500b500b30b30b8ceb,0x8b80b8ceb8ce0fd737b30befd7381fd65cb4313b4fd73913b4b01b0b43131a1a1b51a13131b81fd735b4bd1b6b4fd73a1b5b5c6e11bbc6b3fd3a811c6c61fd56,0xbc6bec61fd65eb4b4fd69511b3c611c6c61c6bec6fd1031b4b41e3b31b31b511b511c61c61b811b811fd73bb4b4fd73c10e8b7900b230e1100b500fd73d00b50,0xfd7350e0f5a0e0fd737001fd197001fd73b010e4110e110100b42b32b4b3fd56cbefd65fb4fd73e0b40b12b123b23b2b1b166b466b3b422b40b4b5b42bf02b5,0xb4b4fd73f6b1b160e0a0a1b4b8313b450101e00e4b20300b600fd74000b600b50e0ba0e0b503010e0b40e6290e1b30e32bf00b4fd73c0b30e21100fd7411b213,0x10b611fd74211b610b5011ba110b51e2b40017be11be1fd6961671e46f5b11befd7381e50e01010b5b5630b06b0030f56b5030f05a50b56b803630b80a03050b,0xa6fd6610bf6c30fd74390600bbb5bb00f050b5d40d400fd4c80e0fd5ebfd6620fd698006fd6c560bb969606609696060600f050f56006fd7440bb60660fd745d,0x4fd11ad406061fd661b4313b4fd746136b01b0631b61f24a1a1bbb5bd1b813131b81a6bd1b66ba1b5b5f9366fd27d1bb66fd3a911bebe1fd56d66fd5ec1fd663,0xb4b4fd699116fd6c661bb16be16e116b41e36f5b1fd06861b51f241b5fd0781161be1e2fd7476b4fb91fd21066fd27e1bb66fd74411bebe1fd56e66fd5ed1b4b,0x411fd748aaba1166116be16e116b411abaa1fd12e1e1ae01bb1e0f241bbbaf5b161be1e66b411abaa1f5b1b5b5]) c l7 n7
  have l8_7:=lSF2 rd8_7 1483 rx7 (dH rP 4578 82 [0xe8b230b2006b20e2b500500300a0015001b80e01010e0ba00b50e210010e010110e01e000fd749161611fd1960110e0161e23611600163161161e461e261e10,0x11013fd74511fd3aa10fd74a0f2b11b231b2116b211b21101b511fd74b01b511b81e2b31e1011ba01b511fba1e3016fd74c110fd74d1e0f2b1e10e8990900690,0xe110100b500ba00b600a0e11bd001fd7470e0ba00b50e2100110e110100b4262b46fd56f6fd664b4fd74e060b12b126e5b4b1b16e00b4d9202b66e0f5b6e1060,0xb4d90a6ba06b5a6b316fd19361d46f2b0101e00e460900b600ba00a00b50e0ba0e0b50d4010e060e629090e1b30fb40e12b600b4fb90e1b40b30e11100fd74f1,0x61611f13011ba110b51e26001761161fd69a167161e5601cd101ca116110101cd01010aa03b0fd750b0c80b0c0fd751350f09b550a0f0fa030b8c0303fd752b8,0x50f0c0b5030f04fd753bf0c3fd754f3dc00b0e000f090a0baaba0c0fd4360c00fd47e00fd5980fd5a40fd666fd6670fd69c0fd6bb0aa0c0b0c0b00b0c00c0b0,0xc0b00a0a0f090e0f0f0fd755a0aba0c0fd7560fd757c0fd11bc00fd7580fd759f6f0b000bb00fd75a0fd4370b30e3fd75500ba0fd6680b300b0b30fd6eeb0b3b,0xb0b700abaa0fd12fb7b0b3b00b30b30bb0e0f4b0bbbaf4bae00b3b700aa0b3e10b5b50b3fbb0b7fd75b0aaba0bfaa0eab9c000c00b23008080e4be060e1fd1,0xeb0b30beb30e1310f2abe00b300be01600fd75c6b9b96068a860f0c006610b538318a6056b36b7fa86006c0fd7563636e136361616e0b7606b3010b831305116,0xb316b71fa9b3f2a0b30b3f2afd7573b33c0b9b3b9f2ab33b23b208081fba1b3e4066010b8b38a18ab30fd75db3b3f2ab31b3b8313b35b3e11e0b3b310eab9c00,0xb70d190e0bb8080a0e4d10b3b70b300d110e2f4b060e0b30e0d101faa6fd5706fd758262fd669b3fd75e060b12b126b96b96e30b3fbb0606f0c8086ab36b3b1,0x6b1b36fd19466b36fbd660b306e00b3bd202bfb606bd82a02b58b6a0e4b90c0008a800bb0b30b30e1f13060e6290e5b30b30b3b30e3b3020ca600fd75f6b9b96,0x68a860f0c6b36be6610b668a18a60f1300fd2d466fd5eefd759767fd66ab76676761616e00b7fd75b066b3171711060b301b660b7fd1ec10c303030da032b00,0xb0230b50baaba0a0bfb50b8b3303b3b80b60f130b50bdae020200fd2d500ba0fd4380b30e220200aa0c22b3202b702e10a0a0f4b0e0ba0bfaa0aafd0700b3b70,0xb322b302bf0b7fd1ec0b5b5b330b0b3b0030f2fb5030f1ea50b5b3b803b330b80fd5720f3f0f050fd760b3a03b350bac50c500bbb5bb00f1e0b5c5fd4390b30f,0xd4800e1fd629fd62a0b30f1a0b3fd6c8b30bbc5b3b3c50fd700c50c5b3b3fd72b0b30b300fd75a0bb00b3f1e0f2fb30b3fd7610b3e10b3fd7620fd763fd7640f,0xd57203030fd765039b00b0930b60f4ba0a0bbb5bd0b8b3303b3b80b5b50ab3fd766bd0b6b3f4bbaba90900bb00fd3ab0fd43a0b300fd57300fd5c50fd66b0b30,0xb3fd6c990bb9b39fd6f609909b39fd72c0b30b30b50f4b0b5bb00b3fd1cd0fd070b30fd767b3fd768fd7690b3e10fd76ab3fd7660fb9e00e8b230b200b2b20e,0x2b500fd76b00b500b801010e0fd1740e0fd767010e0ba00b50e110e010e11fd195001fd76c10e01100100fd76d1b21b210b611fd76e11b810b50110e01b51e23,0xfd76111fd3ac001631b211b21e56fd17611fd768fd76911b71e201106113b311b310b30b311b231b211b2b211b21b21101b511501311a1e051e0b81b31b31101,0x1ba01b51b31e40b3101e0b31e1b310e8b790b700b2c50e110100b500ba00b600a0e0bd0e0fd76a010e0ba00b50e110e0110e11cd0100b42b32b4b3fd574fd5c6,0xfd66c0b40fd76f0b40b12b12e0fd7086b46c5b2b4b222b4b1b1b3b46b6b366b4b4fd1cdb3b462bf02d960a2ba02b5ab3b4b4b31b4fd195b41b3b4f3b01061fb8,0x1100fc00600d900fd76200d900fd3ad0fd43b0b300fd57500fd5c70fd77006006b3006fd6cb60d9fd6f06b3606606e10d9d90b30b30d90e0fd766b4d9fd77106,0x600fbb0d9006abf0d96a0660b3fd77266b3fd7736cdfb80e2b20c500f0c0e0ba0e0b50b3010e0b4d90e629020e1b30b30e2b40e020e21100fd7741b21c510b6,0x11ba11a10b5011ba110b51e2b40017fd76311fb010fd69d01671b7116fd7201e6b6b611fb9fb911b71e0f2401cd1e2061fb801100fb8161601fb8cdba1a0cd01,0xfb8a1a0cd1e16fb8d9f340600cd00fd76400cd00f69010be0e36cd006fd6cc60cd16be106600cdcd01010cd0cd00cdfb9010100fd75b0cd00610ae0132fd775b,0xc81b02fd776351f04b551a1f0ba131b813131b81f092fd7771fd5c82f3c151f131b5132e11f04ae0baaba112f0a1fd578fd5792fd5ca2fd5f112bf2c311aa11,0x2c21c22c221221e3fd748a1aba1f041e0f0b1f0a1f0a1e22211be12be110be012c211b23118181be0101e3b31e101b818a08a11fd778161e3b81e150be010012,0x1fd7791216118a811bb1e061e0bf1e0fd77a11b818a18a11fd77b16be11361161631161e661e2661e1b312b312113b3112b311b31b23118181b31e661b31e1fd,0x1ed1b31e6b3b31e1d112b7110d1012b711d191e0bb8181a1d10101eb21e1f2461e00d10100121fd77c1216118a811bb1e221e1f0c161b7176116711611f241e7,0x6116ca1e0cd1fd5c8fd77d313fd77efd77f136b01b0631b51baaba1a1f5bb51b813131b8ae01b61f131b51bdf5d66fa01fd2d6aaba11bebe1fd57a66fd5f21b7,0xb711aa116be16e116b71e3f5baa1aafd0681cdf2411cd1fd078161be1e26bfb7bf10b85330b09b0030b50a0a0b55503e00503030505befd66e0bfbec30fd7803,0x300500503503050fd4d80e05505005303e10930353503050e2be0be03350353530be0be1fd66e7313fd781fd78213fd783b01b0731b51a1a1b51b613131b813,0xbebd1b6be51b8b87e11fd36d7befd40c11771fd57b7be71fd66f7d5fd69f11be7117717be7fd1041d571e3be1be1fd76c11fd1ee117171b811b811fd784bef31,0xf3110e89900b230e7100b800500b60030e11bd001fd784010510b8010e0110e010100fd36ebedc2be2fd57cbefd670d5fd7850be0b12b123b23b2b46b46b3b30,0xe0be0be66b1b1dc22bee0f20b166b1dcbe1beb8313be50101e00e4b2030e0fd1740e0fd1ef00b600500300b80035001b80e0be0e6290e5b70e12b600f31f31b3,0xe0fb4f4a0e01100fd7861b213011fd1ef110fd17411f1d11b81e0511be001be17be11d51671e2001e071e261e101015b85335b05b033fd787b5f8dafd788af8,0xdb555353e05c95c95e13e1fd789fd672f8dbffd78ac3f8dfd78b3353535535533535335e0355fd5a5353533535353353353535355335fd749fd75cfd134fd134,0xfd76dfd779fd139fd1395335335353fd78cfd78dfd78efd78fbce11fd370bcfd3b2fd40e11bcf0ebc1c9fd57dbcb7bc1fd672bc3b7fd790131fd673bcb7fd6a1,0x11b7bc11c9bcbcf0e1bcb7bcb713b7b0bc31b01b7fd716bc1fd72f1e2b71fd1f01b51a1b51a11fd77a11fd1f11c9bc1bcf0e1b8131b8131b811b811bdb75b6b6,0x131b7bdb61b61b6b6100fd78c1b7190110e011f1d1bc1e2fd40f0013b71191631e601101b71161e0622fd78db122b16e2beb1b1b662bf26b7bd1b6b632312b86,0x65fd3716bedcfd57e6fd674b7fd791363663636e216166b1b1616b8313656161e0b76b7b7f0eb733fd79236631b76fd1766b71fd1f21331e066b700fd78e9229,0xb3b30e0b3b3ca22b6fd372fd41000fd57fb799b3b30b3b301661e0b611511b8113171fd78f16171e471e0fd19d1e0b6131fd79316131e0fd1f21e0fd1761e05,0x1e0b8161e06be11b7161e2611615b85335b05b033b3b5b3ab3ab3b555353e05c95f1db3fd582f8dfd794b3fd5ccf8dfd7953e15e13e15535533535335e03535f,0xd63035353535353353353535355335fd74ab3d5b3e25353533533d5b3b3d5b1e1fabfd374b16fd412b1e0f18b1b1c9fd583fd584b16fd5cdb1fd796fd797b136,0xfd5ccb13fd675b1b3b1b16b16b1c9b1b1f18b1b16b16b136b0b136b0b16b16b8b1b166fd74c66fd1f366b56a6b56ab36b36b8b8c9b16b8b1f18b8b8c9f1db136,0xb8b13f18b8b1b8b1b6e0b7bd6b6e0b356bdb6b6b130fd58203030fd798039b00b0930b50a0a0b50b6b3303b8b80b8b803b3bd0b6b3590900fd37500fd4130b80,0xb300fd58500fd5ce0fd6760b300b3909b39b809909b39fd7300b30b80fd74d00fd1f400b30b30b8b3b8b80b8b3b8b30fd799b30f31f311fd41410d50f0e113d5,0x11b7911f0e1b2310101e50b811511b610301b7bd110fd7991e2511b811f0e1e2b311d51e0fd376b3dc2b32e0fd586d5fd677b3fd79a3b33b12b12c2b33b23b2b,0x46b46b3b31b31b322dc6b6b3b1b1b3b3f4adcb3b122b11b3b8313b35d51b31e0b3e033fd79b3b2b231b3b3fbab3b31fd1d0b3b3f1821b832351e0b3b3fd377b3,0xfb40b3022fd587d59292c2b30b30b3220b6ca0b3b3fb4b3b322b31b3fd03e1131fd79c1b2131e0fd1d01e0fba11b611511311b81e051e0b81b31e0fd41517d51,0xf2011d516711f201e7b6b611f31f311e0f201e3fd03e10e19f3a009fd79d0e31f0e001fd79e00300fd64e01fd54c0e1fd79f00fd51b00990e3110e0c401c4010,0xe3fd79f04030e110424090090e3fd7a00e1fd7a104bc4100bc0e1fd51c070e220010b70e09090e210bc0e030e110b70e2fd51b0e0f0000100990e3bcb70e0df0,0xb7df0b70e0fd51bf12930b09b0030b50a0a0b5b7b803bc30b80b603050bdb7b603b750bd90900fd37900fd4170bc0bc00fd5120e0fd5f3fd639fd63a0b70f000,0xb7909bc9bc09909b79b70bc0fd1f50e2b70fd1f60bcb70d5bcb7bc0b7fd7a2fd7a30dfb7df0e09090e0f5a0e0fd7a4010100f1200fd6b101fd5e20e040300f00,0x4240e34140e01010e6404090e210100b000fd70501fd6f990f3a4030e34140e01010e19e029290901190f3a920b00e111b2b9b2b90d109b2bcb291bc19229936,0x6090962261b79190090e09d1fd14e990fd7a51bc9199b009901b791009e049411403990fd14a00119b7b7994bc49e079b7990e8990900b290e110100a00fd76a,0x1fd74700f5a00b50e0100110e11cd010eab9b700d190e0f5a080a0e2101100110e2b5010e210e0101]) c l7 n7
  have l8_8:=lSF2 rd8_8 1483 rx7 (dH rP 1538 17 [0xe2b7090e010100a0e21010e4b2b70e0b50e0fd0780e010110e11cd010ea9900b290e7100300fd79901fd78410f0e10b80e110100100fd7a61b7190110e01130,0xbc101e2fd418001bcb71191b2bc1e30b8110fd0ce001e0b711b71e0fd37afd419fd5262b72fd5882b72fd6780b70fd7a70b70b12b12b72b7296969b79b7b46b4,0x61b31b306060d10d1dcb1b7b11b31b3d5b7b7be1b7fd197bc1bcb7f0e22b6e202b6b61b6110090600fd37b00fd41a0fd43c0be00fd52700fd7a200fd58900fd5,0xcf0fd7a806006609696069006606e106060d900d90e36060b7b7006fd10560fd105befd7a966befd7aa0b6e62e11fd37c2b3fd41b112b311fd5282b7fd7a311f,0xd67922bf12e112b3112b3112b7112212e11ea21b41e3fd10511fd1051bf21b3bf1b6e32b6b62e2fd7ab2e0fd7acb4262dc2b122f39f5922b6b62e0f902e0b62e,0x32e0b4fd37f2e26fd5d02e1f4922bf22c32e2fd7702fd7ad22fd7aefd7af2fd7b022b12fd7b1fd7a82e0c42e1c3c3232fd7b2b0c82b02fd7b335fd7b4b52afd,0x7b5a2b5fd7b6b823b132b8fd52b52bdc4b623252bd2b62322fd24f2f4f2fd2ddfd37efd2defd3802fd3b6fd41d2fd433b12b12fd52b2fd5a0fd5acfd5ad2e0bf,0x2c32b12b12b12b12b12b12e2fd73eb1b1fd1f7fd74efd75efd108fd108fd76f22fd131fd785b1fd791b1fd79a22b1fd7a722c42e56fd7b722b4fd7b82b12b122,0x6bd22f39f592e0bd2e0f9022da2e0b4fd3812e26fd5d12e1bf242322bf42420e020fd7b9b12fd7ba42423020272002e842422b12b12b12b12b12b12e4b02b12e,0x1f034232626226b12fd7bb4242362e072e76262b12c2262b12e332e862e2b022fd0bc62622b9b22fd7bc22b12fd7bd62e062e0b4262b46fd5926fd67db4fd7ad,0x60b12b12e06e122b4b1b16e0b660b4d9202b66e0a660202d962bf02b5616fd7be61b36fd7bf0101e000622b4b122b1226b1b1b466b66e02bd26b4d966b5b46f,0xd5936fd67eb4fd7ae66fd7b9226b96b96e0262bf682a62fd068b36fd7c066b36fd7c16b46e1b46fd382b3dc2b32dc2b32fd594befd67fb3fd7afb1b3b1b12b12,0xc22b32b1b2b1b2b46b46b46b46b3b31b31b322be6b6b1b322b1e03be66b3b322b3b12bf12b8b1b3f18be1b31e0b3b32e1b4fd38326fd41e2dc2b32fd58dfd595,0x26fd5d222fd68022bf22fd7b02bf2bf2fd7ba6262c22b326262e3fd7bb2bf2bf2fd7bcb46b46e2b4fd77222bf66fd7be2bf2bf6fd7c0be66b3b322b3b3f18bf5,0xb7fd7a9bf2f6a6f6a6f6af6a2f6af6ab122b1b12f182b1f18b16b1b4b16b1beb122b3b3f18bff1d2e1b4fd38426fd41f2fd58efd59626fd5d322fd68122bf22f,0xd7b1232bf23b12b12b12b12e332bf232fd7bd6e1b4fd77322fd13566fd7bf2bf2fd1356fd7c1b7fd7aabf2f316f316f31f312f31f310b6b6230b02b0030fd7c2,0xb5bb0a0fd7c3aba0b5fd7c4b803cb30b80f1203050fd522250bf2c30320200fd38700fd4220cb0cb00fd5310e0fd5f420bf2c300290929202902e10cb0fd1f80,0xe220fd1330cbfd7920fd79b22cb02bd0b6b690900f6800f44010bc00f12030fd51c030e110b700d1901bc91039b0930b009901b79101010b50a0b50a0e21010b,0x8131b8030bc101e10b6b61b6b6b7bdbd0b61b62e1b4f5726f452b12b12f39f5926fb722f9022f4922da232c323b12b12b12b12b12b12e332b0232b0b4b1b16e2,0xb4d922d966b52a2b56abeb16b1b322b1b3b8bff1d232b8b13bf5b7bdbd2b6e32b6e273fd7c5b0fd7c6b073fd7c7fd7c8b5bbfd7c9afd7cafd7cbabafd7ccb5fd,0x7cdb87fd7ce3573fd7cffd7d0b8c9fd5335fd689dac3c373fd7d1f1273c35fd53efd52377fca7f507fd2e1fd38c7fd3b9fd42577fd43d7e0fd486fd5337fd5a1,0xfd5a6fd5a77fd642fd6437c37c37fd6d87fd0ab7e2fd7037fd0ed7fd7197fd731fd74177fd075fd74ffd75ff38f38fd774fd77cfd0fffd0fffd7867fd7937fd7,0x9c7fd12b7bde0b6e0]) c l7 n7
  have l8:=(LNa (LNa (LNa l8_0 l8_1) (LNa l8_2 l8_3)) (LNa (LNa l8_4 l8_5) (LNa l8_6 (LNa l8_7 l8_8))))
  have n8:532=rd8.length:=by decide +kernel
  have l9:=lSF2 rd9 532 rx8 (dH rP 4163 86 [0x355355355ba355bb35353535355f2c355fd207355fd208355f6c3553535e03553e25353535335353e253535355335f91f4cf0cf0cfd20cf92f13f1353535353f,0x5cf93fd210f6d355353535e13b053e25f6f353553533553b0c835b03e2b0c835b03b0c835b0b05bbfd1fa35b05bafd21335355fc035355f1635e0f2cf2c35e0f,0x34fbf35e0f5df9635e0fd219fd21a35533b0fd21bb0fd156b0f95b0fd153b053535353f73f6ef4ef40355355b0c835b0ba3535353535b0f0335b0c835b0d635b,0xc835353535e13b053e25f4d353553533b03b03e2b03b03b03b0533b0f25b0fd15bb0f5eb0fd15ab053535353f5ff97f74f9835535535e0bafd1fa35e0bbfd22,0x835353535355f2c355fd229355fd22a355fc1353535e13553e25353535335fc23553e25f6035535f6135e0335fc3fc4fd161fd161fc5fd232fd162fd16253535,0x353fc6fd234fd235fd236bae0b55bbbbc8fd1fab5c85bb5fd237b555b5bb55b55bbc9b5bbbbf33b5f0cbbf75b5bbbbf21b5f13bbfd2395e3babaf76baf77b55e,0x2fd23c5fc75fd23e5fd23f5b55bafd24055b5bb5e2f995fd16c5fd2425f62b5bb55b55bafd1feb5bbbaf9ab5bbbaf09b5bbbaf78b5bbbaf04fc85f795fd2485f,0x6b5fd249fd24afc9f9bf76f77fd24d5fd24efd24fbb5fd250bb55fd251bbfcabbfd253bbf9cbbfd2555e5f7a5fcb5fd2585fd2595e3f4f5fd16c5f505f63f875,0xf9d5f645f6b5fd260f41fd262fd2633e155baa5353553e1535353533a3b0353535353e2b03b03b03b0aba5fd24d533abaabaabaabaa353535355f33355fd2643,0x55f21355f7c3553535353f9ef7dfccfcdbababba5b0c8abab05a55aba55a5bac9ababafceababaf33ababafd26bababaf215b0b05baf76baf77a5e0ba5e1fd26,0xc5fcf5fd26e5fd26f5b05abaa5b0fd1675b05b05b05b05b05b0baf65a5e0ababafd271ababaf05ababafd272ababaf1eabafd2735fd2745fd2755f8f5fd276f7,0xef7ffd279f76f77fd27a5fd27bba5ba55fd27cbafd27dbafd27ebafd27fbafd2805e5f9f5fa05fd2835fd2845e3fd2855fd18d5fd2865fd287fd2885fd2895fd,0x28a5f8f5fd28bfd28cfd28dfd28e35535353535b55bbfd27a35353535355f33355fd28f355f21355fd2903e1b5535e0ba3e153535353353b53e25353535b5335,0xb5bab5bab5bab5ba53535353fd291fd292f66f51355353535355bb355ba3535e0c9355c9355c9355f1d353e15535533553535535353533535353353353535355,0x335f52fd296fd190fd190fd297fd298fd192fd19253535353fd299fd29afd29bfa13553535353535e0bafd1ff35e0bbfd29d35535e0fd29efd29f35e0fd2a0fd,0x2a135e0fbefbe35e0fd2a2fd2a33e1553553353535e0353535335353e253535355335fd2a4fd2a5fd199fd199fd2a6fa2fd19afd19a5355c935c93535f81fd2a,0x9fd2aafd2abf82fa3f8355fa4f84c8f2cf1bf035fad5fd2b2fd2b3bbfd2b4baf09bafd2b5bbfd2b6c95f675f1655fd2b8fa5c9fd2ba5e0fd2bbfd2bcfd2bdfd2,0xbefd2bfbdfd2c0fd2c155f6f5f4d5fd23cf7a5fd26cf9f5e4fd2c2f82fa355fd2c35fd2c455fd2c55fd16a5e3fd2c655f1b5fd2c75fd2c8fd2c955fd201fa6fa,0x7f09f09fd2ccfd2cdf3ef3efd2ce55fd2cf55fd2d05fbc5fa8fa9faafd2d4fd2d5fd2d63e1553553e255fd2c2553535e035335353e25353535353535355335fd,0x2d7fd2d8f3ff3f5bb5f3335355ba5fd2d9fabfd2dbfd1adfd1ad53533535353553535f835fd2dcfd2ddfd2defd2df5fd2e0355fd2e135f82fa3f4455f45c8fd2,0xe4c855f05f0cfd2e5bafd2e6bafd2e7bbfd2e8c95e1fd2e9c95e0fd2eabdfd2ebfd2ecfacdafd2eefd2ef5e1fc7fcb5fcffa05e2f82fa35e1fd2f0fd2f15fd2f,0x255fd2f35fd16d5e3fd2f455fd19e5fd2f55fd2f6fd2f755fd202fd2f8fd2f9f05f05fd2fafd2fbfd1affd1affd2fc55fd2fd55fd2fe5fd1b15faefd300fd301,0xfd302fd303fd3043553535353535e0baf3335e0bbfd30535353535e0f4435e0fd306fd30735e0fd308fd309335353553553e25535e0fd2f0535335353e253535,0x355335fd30afd30bf3cf3cfd30cfd30dfd1b6fd1b653535353fd30efd30ffd310fd311dae055fd312fd313c8fd314fd315d65fd3165fd317fd318bbfd319baf0,0x4bafd31abbfd31bc95e1fd31cc9fd31dfd2bcfd31efd31ffd320bdfd321fd3225e4fd23efd2585fd26efd2835e2fd2c35fd2f15e0fd323dada5e0fd3245fd16e,0x5e2fd3255fd1a155fd32655fd327fd32855fd203fd329f88f32f32fd32bfd32cf04f04fd32d5fd32e5fd32f55fd1b955fd330fd331fd332fd333fd334fd3353e,0x1553553e2535355fd323553535535353e25353535353535355335fd336fd337fd1bffd1bffd338bfbffd18e5bb5f2135355ba5fd3395353535335353535fd33a,0xbfbffd33b5fd33c35355fd33d5da5dadafd33e55dac8c3c855c3f13dabac3badabbc3f1d5da5f1655dadac9fbec3bddafd33fc3dadafd3405e4fd23ffd2595fd,0x26ffd2845e2fd2c45fd2f25dada5e1c35fd3415fd1715e2fd3425fd1a255bf55fd343fd34455fd204fd345fd346fd189fd189fd347bfbff1efd3485fd3495fd3,0x4a55bf55fd34bbffd34cbffd34dfd34e3553535353535e0baf2135e0bbfd34f3535353535e0fd350fd35135e0fd352fd35355fd33e3e1553553e253535535e0c,0x335353e253535355335fd354fd355fd1ccfd1ccfd356fd357f3df3d53535353fd358fd359fd35afd35b353535353e1b553b053e253535353355b55c835353535,0x35b0f2c35b0fd35c35b0f2135b0fd35db05ba35b553e2b03b03b03b0b533b0b5b0b5b0b5b0b5b053535353fd35efd35ffd360fd3615b0c8b05fc2bafd240aaba,0x5bafd362a5aba5e3fd2c55fd2f35fd3245fd3415b05baa5b0bab0c8ba5b05b05b05b05b05b0a55baa5abafd363abaababafd364abaababac9a5e0ababaf2caba,0xbafd365ababaf21ababafd366abafd3675fd3685fd3695fd1c45fd36afd36bfd36cfd36d353535353e155355335335353535353355355ba355bb355355f2c355,0xfd36e355fbe355fd36f3535355353535fd37035535fd37135e0335fd372fd373fd1d3fd1d3fd374fd375fd1d4fd1d45355c935c93535fd376fd377fd378fd379,0x35353535355b0c835b0ba35355b0f0335b0c835b0d635b0f1d353e1553b053e2535353533b03b035353553b0c835b03b0c835b0533b0fd37ab0fd1d6b0fd37bb,0xfd1d5b053535353fd37cfd37dfd37efd37f353535353e1553553e25535535353355355ba355bb35353535e0f03355fd380355fd38135353e155f2c35e035355,0x335fd382fd383fd1dbfd1dbfd384fd385fd1dcfd1dc53535353fd386fd387f68f575b0c8b05f60f99f4fb0b0fd2855e2fd2c65fd2f45c8fd38ab05b0c855fd32,0x55fd3425b0e15fd370b05b0c855f2c55b0f03b0f03f035b05b0fd38bb05b0fd38cb0fd1deb0b0bbb0bab0f0cb0bafd38db0fd1ddb0fd38e5fd38f5c8c9b05b0c,0x855fd3905fd1c55e1fd391fd392fd393fd394c8fd395b0c8c8fd396b0d6353535353e1553553e25353553553355355ba355bb35353535355f2c355fd39755d63,0x5353e2535e0fd39835e1335fd399fd39afd1e3fd1e3fd39bfd39cfd1e4fd1e453535353fd39dfd39efd39ffd3a05b0c8b05f61fd242f50b0b0fd2865e2fd2c75,0xfd2f55fd3265bf5c8fd3a1b05b0c855b0e15fd371b05b0c85b05b055fd39855b0d6b0d6d6fd3a2b05b0fd3a3b0fd1e7b0fd3a4b0bfb0b0bbb0bab0f13b0bafd3,0xa55fd3a65fd3a75bf5c8c9c8fbeb05b0f1d55c8f16fd3a8bfbffd3a9c8f2cb0c8b0bdc8fd3aa5e03535353535535e0bafd1fa35e0bbf2135353535355f2c355f,0xd3ab55c8335335e03553e253535535533535353e05353535e2d65335fd3acfd3adfd1e9fd1e9fb0bfbffd1e653535353f69bfbffd3b0b0d655b05d6fd3b1b0d6,0xc8b0d6b0bab0bab0bbb0d655b05d6c9b0d6d6fd3b2b0d6d6f2c5e1b0b05f62f63b0b0fd2875e2fd2c85fd2f65fd3275fd3435b0e15b05b05b05b055b0d655d6f,0xd3b3b05b0fd3b4b0fd1eab0fd3b5b0fd1e1b0fd3b65fd3b75fd3b85fd1c65fd3b9fd3bafd3bbfd3bc5e1b5bb55bbfd3bdb55b5bb5baf65b55e1fd2c95fd2f75f,0xd3285fd3445b55bbc855b5c8b5ba5b55e2fd38b5fd1a35fd3a25fd3b3b555b8babab5bbbbf33b5f0cbbfd3beb5bbbbf21b5f13bbfd3bf5ba5b55b8bab5bab5ba,0xb5bab5bab85b85b85b85fd3c0fd3c1fd3c2fd3c3f91fd21bf25fc3b5bbbb5bbfd3c4b55b5bbbabafd271b5f52f2bf2bfd2a4fa6fd2d7fd2f8fd30afd329fd336,0xfd345fd354b55bbc8bb5b5f03b5bafd363bab5bbfd372f2bf2bfd37afd382fd38cfd14cfd14cfd399fd3a3fd3acfd3b4b5f0cf0cb5bbf2b5b55bbc9bae0b5bbb,0xbf21b5bdbbfd3c5b5bab5bae0f33b5f0cbabab5bafd3c6b5bbbafd3c7f2bfd3c8f2bfd3c9f2bfd193f2bfd3cafd3cbfd3ccfd3cdf4cb0b0fc4baf9aaababafd2,0x96fbdfbdfd2a5fa7fd2d8fd2f9fd30bbafd3cea5ababa5f88fd337fd346fd355b0aab0fd373b0fbdb0fd383b0fd205b0b05abaa5b0c8fd39ab0fd3adb0baabaa,0xbabaf33babaabaabae0fd3cfabaabafd3d0fbdfd3d1fbdbac9a5ababa5fd3d2fbdfd194fd194baf0cbafd3d3fd3d4fd3d5fd3d6baf21ababafd3d7abafd20cf9,0x5f5efc5b5bbbb5bbfd3d8b55b5bbbabafd272b5fd297f3bf3bfd2a6fd2ccfabfd2fafd30cfd32bfd338fd347fd356b55bbc8bb5b5d6b5bafd364bab5bbfd374f,0x3bf3bfd37bfd384fd38dfd144fd144fd39bfd3a4fb0fd3b5b5f13f13b5bbf3b5b55bbc9b5bbbbf33b5bdbbfd3d9bae0b5bab5bab5bafd3cfb5bbbae0f21b5f13,0xbabafd3daf3bfd3dbf3bfd3dcf3bfd195f3bfd3ddfd3defd3dffd3e0fd3e1fd3e2f92b0b0fd232baf78aababafd298fd1a5fd1a5fa2fd2cdfd2dbfd2fbfd30df,0xd32cbfbffd357bafd3e3a5ababa5b0aab0fd375b0fd1a5b0fd385b0fd206b0fd39cb0bfb0b05abaa5b0c8baabaabafd3c6abaabae0f21babaabaababafb1fd1a,0x5fd3e5fd1a5fd3e6bfbffd1a5bac9a5ababa5fd3e7bfbffd3e8baf33abaababafd3e9baf13ba5e1fc8f875fd273fd2885b8c955c9fd3ea5e3fd2ce5fd2fc5fd3,0x2d5fd34855fd3675fd17355c9c855b8f035e2fd38e5fd1a65fd3a55fd3b6b8bbc9bac9bbb8bab855b8fd3c7fd3d0fd174fd174fd3dafb1fd1effd1efb8c9c95e,0xb8c9c9fbeb8bdc9fd3eb55f16b8c955b8c95b85fd197fd3ecfd3edfd3eefd3efb8c95e1c9fd3f055c9c8b8c855b8f0cc9bab8bac9bbb8c9c95e0b8bdc9fbeb8,0xf1dc9fd3f15e1f79f9d5fd274fd2895e0f1655c9fd2cf5fd2fd5fd32e5fd34955fd3685fd1755c955f1655fd38f5fd1a75fd3a65fd3b7b855b8fd3c8fd3d1fd1,0x76fd176fd3dbfd3e5fd1f2fd1f2b8c95e1f16b85b85fd3f2fd3f3fd3f4fd3f55e1fd248f645fd275fd28a5b8c955c9fd3f65e1f1655c9fd2d05fd2fe5fd32f5f,0xd34a55fd3695fd17855c9c855b8d65c955f1655fd3905fd1a85fd3a75fd3b8b8bbc9bac9bbb8bab855b8fd3c9fd3d2fbafbafd3dcfd3e6fd1d0fd1d0b8f1df1d,0xb8c9c9fd3f7b8bdc9fd3f85e0b8c95b85f1655f16b8f1d55fd3f9fd3fafd3fbfd3fcf5cf73f5ffc6fd249fd260f9efd276fd28bfd291fd299f0ef0ef81fd3fdf,0xd2bcfd3fe5fd3fffd400fd4015fa8fd2dcfaefd30efd330fd33afd34bfd358fd35efd36afd14efd14efd376f0ef0efd37cfd4025fd403c8f8a5f3ad6fd386fd3,0x91f3af3afd39dfd3a8f69fd3b9fd3c0f0ef0efd196f58bbfd406bafd407bbf5abafd3cafd3d3f5af5afd3ddfd3e7fd1befd1befd408c9f0e5fd409c9f0e5fd3e,0xcf0efd3f2f0efd3f9f0efd197f0ebde3fd40afd40bfd40cbde1f93f6ef97fd234fd24af41f7df7efd28cfd292fd29af18f18fd2a9fa9faafd2ddfd300fd301fd,0x30ffd331fd332bfbffd34cfd359fd40dfd40ebf5bfdafd40f5fd35ffd36bfd150fd150fd377f18f18fd37dfd387fd392f03f03fd39ebfbffd3bafd4105bfc8f0,0x35fd411c8fd3c1f18f18fd198fd3cbfd3d4fd180fd180fd3defd3dfbfbffbbfbbfd412bbbfbabff13fd413bafd3edf18fd3f3f18fd3fabfbff18fd414c9fd415,0xfbebf5bff1df185fd416f16fd40afd40bfd40cbde7b6bdbd5b65bdfd417b65bdc8b6bdbd5b6bde0baf33b6babdbdbbf21b6bdbd5b65bdc9bdbdfd418bdbdfd41,0x9fd210f4ef74fd235fc9fd262fccf7ffd28df66fd29bf4af4afd2aafd2d4fd2d5fd2defd302fd303fd310fd333bfbffd35afd360fd36cfd154fd154fd378f4af,0x4afd37ef68fd393fd14afd14afd39fbfbffd3bbfd3c2f4af4afd19bfd3ccfd3d5f4bf4bfd3e0bfbffd1cdfd3eef4afd3f4f4afd3fbbfbff4abde1b6e1bdbd5b6,0x5bdfd41ab65bdc8b6d6bd5b6bde0baf21b6babdbdbbf33b6bdbd5b65bdc9bdbdfd419bdbdfd418f6df40f98fd236f9bfd263fcdfd279fd28ef51fa1f20f20fd2,0xabfd2d6fd2dffd304fd311fd334fd335fd33bfd34dfd34efd35bfd361fd36dfd157fd157fd379f20f20fd37ff57fd394f8ef8efd3a0fd3a9fd3b0fd3bcfd3c3f,0x20f20fd19cfd3cdfd3d6f5bf5bfd3e1fd3e2fd3e8f24e0fd3eff20fd3f5f20fd3fcf20fd19df20bde1b6e0]) c l8 n8
  have n9:42=rd9.length:=by decide +kernel
  have l10:=lSF2 rd10 42 rx9 (dH rP 62 86 [0xfd207fd208f6cf91f4cfd20cf92f5cf93fd210f6df16f16f6ffd213fc0f34fbff5df96fd219fd21afd21bf95fd1fafd1faf73f16f16f6ef4ef40f2cf2cf4df25,0xf5ef5ff97f16f16fd1fff74f98f33f33fd228fd229f21f21fd22af16fc1f16fc2f16fbef16f60f61fc3fc4]) c l9 n9
  exact lSr2 rB l10

def T_raw:=5623568772497075436
def wit:Circuit:=⟨[⟨.or,[4,5]⟩,⟨.not,[6]⟩,⟨.or,[3,7]⟩,⟨.and,[0,4]⟩,⟨.or,[8,9]⟩,⟨.and,[9,2]⟩,⟨.and,[11,5]⟩,⟨.not,[12]⟩,⟨.and,[10,13]⟩,⟨.or,[2,6]⟩,⟨.and,[0,15]⟩,⟨.or,[16,1]⟩,⟨.and,[17,14]⟩],18⟩
theorem wit_legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxHeartbeats 0 in
theorem wit_ok:∀ x:Fin 6 → Bool,wit.eval (List.ofFn x)=fO T_raw x:=wOK wit_legal (by decide +kernel)
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) 13:=⟨wit,wit_legal,by decide,wit_ok⟩
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) t):13 ≤ t:=by
  by_contra! hlt;exact tS2 (T:=T_raw) (Tp:=rT) (V:=13) (p0:=5) (p1:=37) (p2:=45) (p3:=61) (by decide +kernel) (by decide +kernel) rB (by change Lw true rR rT 11;exact rL) h hlt
end PEqualNP.Outside.V_meta_127253__k13
theorem PEqualNP.Outside.V_meta_127253__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5623568772497075436 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5623568772497075436 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127253__k13.upper, PEqualNP.Outside.V_meta_127253__k13.lower⟩
