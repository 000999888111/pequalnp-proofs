import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127809__k14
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
def y2:=0xf0f0f0f0f0f0f0f0
def y3:=0xffffffff00000000
def y4:=0xff00ff00ff00ff00
def y5:=0xffff0000ffff0000
def y6:=0xfff0fff0fff0fff0
def y7:=0x5555000055550000
def y8:=0xfcfcfcfcfcfcfcfc
def y9:=0x5550555055505550
def ya:=0xeeeeeeeeeeeeeeee
def yb:=0xffccffccffccffcc
def yc:=0xc000c000c000c
def yd:=0xffffaaaaffffaaaa
def ye:=0xffaaffaaffaaffaa
def yf:=0xcc00cc00cc00cc
def yg:=0xc0c0c0c0c0c0c0c
def yh:=0xfafafafafafafafa
def yi:=0xccc0ccc0ccc0ccc0
def yj:=0xcccc0000cccc0000
def yk:=0xf000f000f000f00
def yl:=0xfffafffafffafffa
def ym:=0xffff000000000000
def yn:=0xfffcfffcfffcfffc
def yo:=0x4444444444444444
def yp:=0xf0c0f0c0f0c0f0c
def yq:=0xeeeeaaaaeeeeaaaa
def yr:=0x5454545454545454
def yt:=0xf000f00000000
def yu:=0xffffaaaaaaaaaaaa
def yv:=0xfcf0fcf0fcf0fcf0
def yw:=0xcccccccc00000000
def yx:=0x3330333033303330
def yy:=0xc0c0c0c0c0c0c0c0
def yz:=0xfffff0f0fffff0f0
def yA:=0xff000000ff0000
def yB:=0xf0fcf0fcf0fcf0fc
def yC:=0xff00ff00000000
def yD:=0x2222222222222222
def yE:=0xfff00000fff00000
def yF:=0x3333000033330000
def yG:=0x3333333300000000
def yH:=0xfc00fc00fc00fc
def yI:=0xf000f000f000f0
def yJ:=0x4444000044440000
def yK:=0xaaaeaaaeaaaeaaae
def yL:=0xfffcfffcfff0fff0
def yM:=0xf0000000f0000
def yN:=0xa0a0a0a0a0a0a0a
def yO:=0xfffcfff0fffcfff0
def yP:=0xfefefefefefefefe
def yQ:=0xffffff00ffffff00
def yR:=0x3030303030303030
def yS:=0xee00ee00ee00ee
def yT:=0xaa00aa00aa00aa
def yU:=0xf0f00000f0f0
def yV:=0xf0f00000f0f0000
def yW:=0xaaaa0000aaaa
def yX:=0x5555555500000000
def yY:=0xbbbbaaaabbbbaaaa
def yZ:=0xfcfcfcfcf0f0f0f0
def y00:=0xfcfcf0f0fcfcf0f0
def y01:=0xcccc0000cccc
def y02:=0xffccff00ffccff00
def y03:=0xa0a0a0a0a0a0a0a0
def y04:=0x5050505050505050
def y05:=0x3232323232323232
def y06:=0xe0e0e0e0e0e0e0e
def y07:=0x888c888c888c888c
def y08:=0x55000000550000
def y09:=0xf000f000f000f000
def y0a:=0xfcfc0000fcfc0000
def y0b:=0xcc00cc00cccccccc
def y0c:=0xfefeaaaafefeaaaa
def y0d:=0xaaafaaafaaaaaaaa
def y0e:=0x1111000011110000
def y0f:=0x5555000000000000
def y0g:=0xffeeffeeffeeffee
def y0h:=0xaaa0aaa0aaa0aaa0
def y0i:=0x5454000054540000
def y0j:=0xffccffccff00ff00
def y0k:=0xfff3fff3fff0fff0
def y0l:=0x333f333f00000000
def y0m:=0xeeee0000eeee0000
def y0n:=0xcccccccccccc
def y0o:=0x3330fff03330fff0
def y0p:=0xfff0fff000000000
def y0q:=0xf0f0f0f00000000
def y0r:=0xf0a0f0a0f0a0f0a
def y0s:=0x5544554455445544
def y0t:=0x8888888888888888
def y0u:=0xf4f4f4f4f4f4f4f4
def y0v:=0x3300330033003300
def y0w:=0xff0cff0cff0cff0c
def y0x:=0xff33ff33ff00ff00
def y0y:=0xf0fff0fff0f0f0f0
def y0z:=0xccc0ccc0cccccccc
def y0A:=0xfa00fa00fa00fa
def y0B:=0x3322332233223322
def y0C:=0xf0c0f0c0f0c0f0c0
def y0D:=0xff00f000ff00f0
def y0E:=0xf0f0a0a0f0f0a0a0
def y0F:=0xeeeaeeeaeeeaeeea
def y0G:=0xfff5fff0fff0fff0
def y0H:=0xbbbb0000bbbb0000
def y0I:=0xffffff00ff00ff00
def y0J:=0xfffffff0fff0fff0
def y0K:=0x5554555455545554
def y0L:=0xcfcccfcccfcccfcc
def y0M:=0x5500550055005500
def y0N:=0x3333303033333030
def y0O:=0xfffaaaaafffaaaaa
def y0P:=0xa8aca8aca8aca8ac
def y0Q:=0xdddcdddc55505550
def y0R:=0x333c333c333c333c
def y0S:=0xff33ff00ff33ff00
def y0T:=0x5000000050000
def y0U:=0xeaeaeaeaeaeaeaea
def y0V:=0xccfcccfcccfcccfc
def y0W:=0xddccddccddccddcc
def y0X:=0xffffccccffffcccc
def y0Y:=0xffa0ffa0ffa0ffa0
def y0Z:=0xffffc0c0ffffc0c0
def y10:=0xffc0ffc0ffc0ffc0
def y11:=876173328588
def y12:=0xaaafaaaaaaafaaaa
def y13:=0xccc0ccccccc0cccc
def y14:=0xfff4fff0fff4fff0
def y15:=0x5554555455505550
def y16:=0xf8fcf8fcf8fcf8fc
def y17:=0xff44ff00ff44ff00
def y18:=0x5550000055500000
def y19:=0xfffff0f0f0f0f0f0
def y1a:=0xfff3fff0fff3fff0
def y1b:=0xccccc000ccccc
def y1c:=0xbbbbffff00000000
def y1d:=0xff55ff00ff00ff00
def y1e:=0xdddcdddcdddcdddc
def y1f:=0xc000ccccccccc
def y1g:=0xfcfcfcfc00000000
def y1h:=0xff44ff44ff44ff44
def y1i:=0xeeeeeeeeaaaaaaaa
def y1j:=0xbbbbbbbbaaaaaaaa
def y1k:=0xf2f2f2f2f2f2f2f2
def y1l:=0xb0b0b0b0b0b0b0b0
def y1m:=0xf0e0f0e0f0e0f0e
def y1n:=0xee00ee00ee00ee00
def y1o:=0xbbaabbaabbaabbaa
def y1p:=0xecececececececec
def y1q:=0xa8a8a8a8a8a8a8a8
def y1r:=0xfc00fc00fc00fc00
def y1s:=0xff00aa00ff00aa00
def y1t:=0x5555505055555050
def y1u:=0xccccc0c0ccccc0c0
def y1v:=0xff00f000ff00f000
def y1w:=0xf3f3f0f0f3f3f0f0
def y1x:=0xfffffff0fffffff0
def y1y:=0xf0000000f0
def y1z:=0xf0f5f0f0f0f5f0f0
def y1A:=0x303c303c303c303c
def y1B:=0xeee0eee0eee0eee0
def y1C:=0xbbb0bbb0bbb0bbb0
def y1D:=0xf4f4f0f0f4f4f0f0
def y1E:=0xaaafaaaf00000000
def y1F:=0x33303330fff0fff0
def y1G:=0xffffffffccc0ccc0
def y1H:=0xbbbabbbabbbabbba
def y1I:=0xfff0fff0fff0
def y1J:=0xf0c0f000f0c0f00
def y1K:=0xf0c0f0c0f000f00
def y1L:=0xe000e000e000e
def y1M:=0xfff4fff4fff4fff4
def y1N:=0xf3f3f3f3f0f0f0f0
def y1O:=0x505000005050000
def y1P:=0xffcc0000ffcc0000
def y1Q:=0xdcdcdcdcdcdcdcdc
def y1R:=0xc4c4c4c4c4c4c4c4
def y1S:=0xa2a2a2a2a2a2a2a2
def y1T:=0xcececececececece
def y1U:=0xd0d0d0d0d0d0d0d0
def y1V:=0xaeaeaeaeaeaeaeae
def y1W:=0xfcccfcccfcccfccc
def y1X:=0xfef0fef0fef0fef0
def y1Y:=0x1100110011001100
def y1Z:=0x4c4c4c4c4c4c4c4c
def y20:=0x2a2a2a2a2a2a2a2a
def y21:=0xff0aff0aff0aff0a
def y22:=0xfaf0faf0faf0faf0
def y23:=0x300030003000300
def y24:=0xaa00aa00aa00aa00
def y25:=0xffff5050ffff5050
def y26:=0xf0f0a0a0f0f0a0a
def y27:=0xff00aa00ff00aa
def y28:=0xf0f00000f0f00000
def y29:=0xf0f0f000f0f0f00
def y2a:=0xf8f8f8f8f8f8f8f8
def y2b:=0xff30ff30ff30ff30
def y2c:=0xc0c0eaeac0c0eaea
def y2d:=0xffff0c0cffff0c0c
def y2e:=0xffffffc0ffffffc0
def y2f:=0xf000fc00f000fc
def y2g:=0xfff0ff30fff0ff30
def y2h:=0xf0f0fcfcf0f0fcfc
def y2i:=0xf0f03030f0f03030
def y2j:=0xff00ffccff00ffcc
def y2k:=0xfcf8fcfcfcf8fcfc
def y2l:=0x5450545054505450
def y2m:=0xccc8ccccccc8cccc
def y2n:=0x7773777355505550
def y2o:=0xeeeaaaaaeeeaaaaa
def y2p:=0xf0fef0faf0fef0fa
def y2q:=0xf040f040f040f04
def y2r:=0xf0f4f0f4f0f4f0f4
def y2s:=0x4440444044404440
def y2t:=0xfffffafafafafafa
def y2u:=0xff11ff00ff11ff00
def y2v:=0xfff1fff0fff1fff0
def y2w:=0xcc88cccccc88cccc
def y2x:=0x8888cccccccccccc
def y2y:=0xf5f5f0f0f0f0f0f0
def y2z:=0xccc00000ccc00000
def y2A:=0xccc0fff0ccc0fff0
def y2B:=0xccc8ccc8ccc8ccc8
def y2C:=0xfffa0000fffa0000
def y2D:=0xaaaf0000aaaf0000
def y2E:=0x333f0000333f0000
def y2F:=0xcccf0000cccf0000
def y2G:=0xfcf0fcf0fcfcfcfc
def y2H:=0xee00aa00ee00aa
def y2I:=0xb0b0a0a0b0b0a0a
def y2J:=0xb0b0b0b0a0a0a0a
def y2K:=0xf0f0f000f000f00
def y2L:=0xf0f0a0a0a0a0a0a
def y2M:=0xf0f0fcfcfcfcfcfc
def y2N:=0x44004400440044
def y2O:=0x4000400040004
def y2P:=0xffffcccccccccccc
def y2Q:=0xccffccffcccccccc
def y2R:=0xaaeeaaeeaaeeaaee
def y2S:=0xcc000000cc0000
def y2T:=0xff330000ff330000
def y2U:=0xfffc0000fffc0000
def y2V:=0xfff30000fff30000
def y2W:=0xaaffaaffaaaaaaaa
def y2X:=0xe0e0e0e0e0e0e0e0
def y2Y:=0xccfeccfeccfeccfe
def y2Z:=0xcae0cae0cae0cae
def y30:=0xafaeafaeafaeafae
def y31:=0x8c8c8c8c8c8c8c8c
def y32:=0xbabababababababa
def y33:=0x8a8a8a8a8a8a8a8a
def y34:=0xeefeeefeeefeeefe
def y35:=0x2202220222022202
def y36:=0xefeeefeeefeeefee
def y37:=0x2022202220222022
def y38:=0xf222f222f222f222
def y39:=0xcf00cf00cf00cf00
def y3a:=0xc0f0c0f0c0f0c0f0
def y3b:=0xaaa0aaa0aaa0aaa
def y3c:=0xf0fef0fef0fef0fe
def y3d:=0xd0c0d0c0d0c0d0c
def y3e:=0xf5f0f5f0f5f0f5f0
def y3f:=0xf3f0f3f0f3f0f3f0
def y3g:=0xafaaafaaafaaafaa
def y3h:=0xc8c8c8c8c8c8c8c8
def y3i:=0x2aa02aa02aa02aa
def y3j:=0xaaa8aaa8aaa8aaa8
def y3k:=0xf0faf0faf0faf0fa
def y3l:=0x202020202020202
def y3m:=0xa0aaa0aaa0aaa0aa
def y3n:=0xff50f000ff50f0
def y3o:=0x3333101033331010
def y3p:=0xfcfcececfcfcecec
def y3q:=0xf0ff0f00f0ff0f0
def y3r:=0xfafa0000fafa
def y3s:=0xf5f5f0f0f5f5f0f0
def y3t:=0xa0a0f0f0a0a0f0f0
def y3u:=0xf0f0c0c0f0f0c0c
def y3v:=0xfafaaaaafafaaaaa
def y3w:=0xafafaaaaafafaaaa
def y3x:=0xaaffaaaaaaffaaaa
def y3y:=0xf0fff0f0f0fff0f0
def y3z:=0xff000000ff000000
def y3A:=0x7070707070707070
def y3B:=0xaafeaafeaafeaafe
def y3C:=0xf050f050f050f050
def y3D:=0xa000a000a000a0
def y3E:=0x3f3f2a2a3f3f2a2a
def y3F:=0xffffff0cffffff0c
def y3G:=0xf030f030f030f030
def y3H:=0xffff00ccffff00cc
def y3I:=0xfff00000fff0
def y3J:=0xffff00f0ffff00f0
def y3K:=0xff00fff0ff00fff0
def y3L:=0xf0f0f000f0f0f000
def y3M:=0xffff8888ffff8888
def y3N:=0x4444cccc4444cccc
def y3O:=0x2222aaaa2222aaaa
def y3P:=0xaaaa0000aaaa0000
def y3Q:=0x323e222a323e222a
def y3R:=0xddd5ccc0ccc0ccc0
def y3S:=0x555d000c000c000c
def y3T:=0x30c030c030c030c
def y3U:=0xfe00fa00fe00fa
def y3V:=0x888ccccc888ccccc
def y3W:=0xfcf8fcf8fcf8fcf8
def y3X:=0xfcf00000fcf00000
def y3Y:=0x3000300fff0fff0
def y3Z:=0xfcf0fcfcfcf0fcfc
def y40:=0xfe00aa00fe00aa
def y41:=0xe000a000e000a
def y42:=0xff54ff50ff54ff50
def y43:=0xf0fcfcfcf0fcfcfc
def y44:=0xffeeff00ffeeff00
def y45:=0xeeeeeeeeeeee
def y46:=0xf400f400f400f4
def y47:=0xff04ff04ff04ff04
def y48:=0xffff444444444444
def y49:=0x504050405040504
def y4a:=0xfefefafafefefafa
def y4b:=0xfefefefefafafafa
def y4c:=0x54005400540054
def y4d:=0xffeeffaaffeeffaa
def y4e:=0xffeeffeeffaaffaa
def y4f:=0xffffffaaffaaffaa
def y4g:=0xf1f1f0f0f1f1f0f0
def y4h:=0xcdcdcccccdcdcccc
def y4i:=0xc8c8ccccc8c8cccc
def y4j:=0xff05ff00ff05ff00
def y4k:=0xccddccccccddcccc
def y4l:=0xddddcccccccccccc
def y4m:=0xff54ff54ff54ff54
def y4n:=0xfffcff00fffcff00
def y4o:=0xfcfcfcfcfcfc
def y4p:=0xae00ae00ae00ae
def y4q:=0x5504550455045504
def y4r:=0xf5f4f5f4f5f4f5f4
def y4s:=0xffeeaaaaffeeaaaa
def y4t:=0xaabbaaaaaabbaaaa
def y4u:=0xffccffccffcc
def y4v:=0xa0e0a0e0a0e0a0e
def y4w:=0x5054505450545054
def y4x:=0xaaeeaaaaaaeeaaaa
def y4y:=0xe0e0a0a0e0e0a0a
def y4z:=0x5454505054545050
def y4A:=0xfc00f000fc00f0
def y4B:=0x5544550055445500
def y4C:=0xbb00aa00bb00aa
def y4D:=0xe0e0e0e0a0a0a0a
def y4E:=0xee00ee00aa00aa
def y4F:=0x5544554455005500
def y4G:=0xbb00bb00aa00aa
def y4H:=0xccc0ccc0fff0fff0
def y4I:=0xfffcccccfffccccc
def y4J:=0xfffafffaaaaaaaaa
def y4K:=0xa0f0a0f0a0a0a0a
def y4L:=0x4455445544444444
def y4M:=0xeeaaeeaaeeeeeeee
def y4N:=0xff00aa00aa00aa
def y4O:=0x5555444444444444
def y4P:=0xaaaaeeeeeeeeeeee
def y4Q:=0xff00ffccffccffcc
def y4R:=0x5555550055005500
def y4S:=0xeeeeeeee00000000
def y4T:=0x404040404040404
def y4U:=0xf3f30000f3f30000
def y4V:=0x33000000330000
def y4W:=0xffccffcc00000000
def s0_T:=0xe8e8e8e8e8e8e8e8
def s0_R:List Nat:=[0,1,2]
def s0_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s0_B:bOK s0_T s0_R s0_E=true:=by decide +kernel
def s0_Z:List SD:=[]
theorem s0_Z_ok:∀ s∈s0_Z,SP true s0_R s0_T s:=zN
def s0_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s0_t:Tb:=(s0_C.map (mC true s0_Z),[],[[]],[3,5,6,7],[0,1,2,4])
set_option maxHeartbeats 0 in
theorem s0_tp:TP true s0_R s0_T s0_t:=mTP (cG s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM:List Nat:=[8,32,64,128]
def s0_QM:List Nat:=[1,2,4,16]
def s0_C16:=t16 s0_t.cuts
def s0_K16:=t16 (s0_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s0_cfg:DC true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 4369 65535 s0_PM s0_QM s0_C16 s0_K16:=mDC s0_B s0_tp (by decide +kernel)
def s0_P:List (List Nat):=[]
def s0_d_3:List (List Nat):=[[y1,y0,y2]]
set_option maxHeartbeats 0 in
theorem s0_l_3:LN true s0_T 3 s0_d_3:=lSF (nl:=0) (nx:=[]) (dH s0_P 0 0 []) s0_cfg (LN0 true s0_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L:Lw true s0_R s0_T 4:=lSr s0_B s0_l_3 (by decide +kernel)

def s1_T:=0x2c2c2c2c2c2c2c2c
def s1_R:List Nat:=[0,1,2]
def s1_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B:bOK s1_T s1_R s1_E=true:=by decide +kernel
def s1_Z:List SD:=[]
theorem s1_Z_ok:∀ s∈s1_Z,SP true s1_R s1_T s:=zN
def s1_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s1_t:Tb:=(s1_C.map (mC true s1_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp:TP true s1_R s1_T s1_t:=mTP (cG s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM:List Nat:=[4,8,32]
def s1_QM:List Nat:=[1,2,16,64,128]
def s1_C16:=t16 s1_t.cuts
def s1_K16:=t16 (s1_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s1_cfg:DC true s1_R s1_T s1_E s1_t 0 0 31 3 5 32 1057 32767 s1_PM s1_QM s1_C16 s1_K16:=mDC s1_B s1_tp (by decide +kernel)
def s1_P:List (List Nat):=[[0,1,2,3]]
def s1_d_1:List (List Nat):=[[y0,y2X],[y1Q,y2]]
set_option maxHeartbeats 0 in
theorem s1_l_1:LN true s1_T 1 s1_d_1:=lSF (nl:=0) (nx:=[]) (dH s1_P 0 0 []) s1_cfg (LN0 true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1:=t16 s1_d_1
theorem s1_n_1:2=s1_d_1.length:=rfl
def s1_d_2:List (List Nat):=[[y0,ya,y2],[yD,y0,y2],[y03,y0,y2],[y04,y0,y2]]
set_option maxHeartbeats 0 in
theorem s1_l_2:LN true s1_T 2 s1_d_2:=lSF (nl:=2) (nx:=s1_x_1) (dH s1_P 2 2 [1]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2:=t16 s1_d_2
theorem s1_n_2:4=s1_d_2.length:=rfl
def s1_d_3:List (List Nat):=[[y1,y0,y2]]
set_option maxHeartbeats 0 in
theorem s1_l_3:LN true s1_T 3 s1_d_3:=lSF (nl:=4) (nx:=s1_x_2) (dH s1_P 4 4 [291]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L:Lw true s1_R s1_T 4:=lSr s1_B s1_l_3 (by decide +kernel)

def s2_T:=0x2e2e2e2e2e2e2e2e
def s2_R:List Nat:=[0,1,2]
def s2_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s2_B:bOK s2_T s2_R s2_E=true:=by decide +kernel
def s2_Z:List SD:=[]
theorem s2_Z_ok:∀ s∈s2_Z,SP true s2_R s2_T s:=zN
def s2_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s2_t:Tb:=(s2_C.map (mC true s2_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp:TP true s2_R s2_T s2_t:=mTP (cG s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM:List Nat:=[2,4,8,32]
def s2_QM:List Nat:=[1,16,64,128]
def s2_C16:=t16 s2_t.cuts
def s2_K16:=t16 (s2_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s2_cfg:DC true s2_R s2_T s2_E s2_t 0 0 15 4 4 16 4369 65535 s2_PM s2_QM s2_C16 s2_K16:=mDC s2_B s2_tp (by decide +kernel)
def s2_P:List (List Nat):=[]
def s2_d_2:List (List Nat):=[[y1,y0,y2]]
set_option maxHeartbeats 0 in
theorem s2_l_2:LN true s2_T 2 s2_d_2:=lSF (nl:=0) (nx:=[]) (dH s2_P 0 0 []) s2_cfg (LN0 true s2_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L:Lw true s2_R s2_T 3:=lSr s2_B s2_l_2 (by decide +kernel)

def s3_T:=0x6e6e6e6e6e6e6e6e
def s3_R:List Nat:=[0,1,2]
def s3_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s3_B:bOK s3_T s3_R s3_E=true:=by decide +kernel
def s3_Z:List SD:=[]
theorem s3_Z_ok:∀ s∈s3_Z,SP true s3_R s3_T s:=zN
def s3_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s3_t:Tb:=(s3_C.map (mC true s3_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s3_tp:TP true s3_R s3_T s3_t:=mTP (cG s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM:List Nat:=[2,4,8,32,64]
def s3_QM:List Nat:=[1,16,128]
def s3_C16:=t16 s3_t.cuts
def s3_K16:=t16 (s3_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s3_cfg:DC true s3_R s3_T s3_E s3_t 0 0 7 5 3 8 4681 32767 s3_PM s3_QM s3_C16 s3_K16:=mDC s3_B s3_tp (by decide +kernel)
def s3_P:List (List Nat):=[[0,1,2,3]]
def s3_d_1:List (List Nat):=[[y1,y1R],[y1S,y0]]
set_option maxHeartbeats 0 in
theorem s3_l_1:LN true s3_T 1 s3_d_1:=lSF (nl:=0) (nx:=[]) (dH s3_P 0 0 []) s3_cfg (LN0 true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1:=t16 s3_d_1
theorem s3_n_1:2=s3_d_1.length:=rfl
def s3_d_2:List (List Nat):=[[y03,y1,y0],[yN,y1,y0],[y1,yy,y0],[yg,y1,y0]]
set_option maxHeartbeats 0 in
theorem s3_l_2:LN true s3_T 2 s3_d_2:=lSF (nl:=2) (nx:=s3_x_1) (dH s3_P 2 2 [1]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2:=t16 s3_d_2
theorem s3_n_2:4=s3_d_2.length:=rfl
def s3_d_3:List (List Nat):=[[y1,y0,y2]]
set_option maxHeartbeats 0 in
theorem s3_l_3:LN true s3_T 3 s3_d_3:=lSF (nl:=4) (nx:=s3_x_2) (dH s3_P 4 4 [291]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L:Lw true s3_R s3_T 4:=lSr s3_B s3_l_3 (by decide +kernel)

def s4_T:=0x606060606060606
def s4_R:List Nat:=[0,1,2]
def s4_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s4_B:bOK s4_T s4_R s4_E=true:=by decide +kernel
def s4_Z:List SD:=[]
theorem s4_Z_ok:∀ s∈s4_Z,SP true s4_R s4_T s:=zN
def s4_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s4_t:Tb:=(s4_C.map (mC true s4_Z),[],[[]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp:TP true s4_R s4_T s4_t:=mTP (cG s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM:List Nat:=[2,4]
def s4_QM:List Nat:=[1,8,16,32,64,128]
def s4_C16:=t16 s4_t.cuts
def s4_K16:=t16 (s4_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s4_cfg:DC true s4_R s4_T s4_E s4_t 0 0 63 2 6 64 65 4095 s4_PM s4_QM s4_C16 s4_K16:=mDC s4_B s4_tp (by decide +kernel)
def s4_P:List (List Nat):=[[0,1,2,3]]
def s4_d_1:List (List Nat):=[[yh,y8],[yN,yg]]
set_option maxHeartbeats 0 in
theorem s4_l_1:LN true s4_T 1 s4_d_1:=lSF (nl:=0) (nx:=[]) (dH s4_P 0 0 []) s4_cfg (LN0 true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1:=t16 s4_d_1
theorem s4_n_1:2=s4_d_1.length:=rfl
def s4_d_2:List (List Nat):=[[y0,y2,yh],[yN,y0,y2],[y1,y2,y8],[yg,y1,y2]]
set_option maxHeartbeats 0 in
theorem s4_l_2:LN true s4_T 2 s4_d_2:=lSF (nl:=2) (nx:=s4_x_1) (dH s4_P 4 4 [257]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2:=t16 s4_d_2
theorem s4_n_2:4=s4_d_2.length:=rfl
def s4_d_3:List (List Nat):=[[y1,y0,y2]]
set_option maxHeartbeats 0 in
theorem s4_l_3:LN true s4_T 3 s4_d_3:=lSF (nl:=4) (nx:=s4_x_2) (dH s4_P 4 4 [291]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L:Lw true s4_R s4_T 4:=lSr s4_B s4_l_3 (by decide +kernel)

def s5_T:=0x6fe06fe06fe06fe
def s5_R:List Nat:=[0,1,2,3]
def s5_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s5_B:bOK s5_T s5_R s5_E=true:=by decide +kernel
def s5_Z:List SD:=[(21845,3,[1,2,3],false),(13107,3,[0,2,3],false),(3855,4,[0,1,3],false),(65280,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem s5_Z_ok:∀ s∈s5_Z,SP true s5_R s5_T s:=zC (mS (w:=0) s5_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=0) s5_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=0) s5_B s3_B s3_L (by decide +kernel)) (zC (mS (w:=8) s5_B s4_B s4_L (by decide +kernel)) (zN))))
def s5_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s5_t:Tb:=(s5_C.map (mC true s5_Z),[],[[]],[1,2,3,4,5,6,7,9,10],[0,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s5_tp:TP true s5_R s5_T s5_t:=mTP (cG s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM:List Nat:=[2,4,8,16,32,64,128,512,1024]
def s5_QM:List Nat:=[1,256,2048,4096,8192,16384,32768]
def s5_C16:=t16 s5_t.cuts
def s5_K16:=t16 (s5_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s5_cfg:DC true s5_R s5_T s5_E s5_t 4 4 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) s5_PM s5_QM s5_C16 s5_K16:=mDC s5_B s5_tp (by decide +kernel)
def s5_P:List (List Nat):=[[2,0,1,3,4]]
def s5_d_4:List (List Nat):=[[y1,y0,ya,y2,y4]]
set_option maxHeartbeats 0 in
theorem s5_l_4:LN true s5_T 4 s5_d_4:=lSF (nl:=0) (nx:=[]) (dH s5_P 1 1 [1]) s5_cfg (LN0 true s5_T 3) rfl rfl (by decide +kernel)
def s5_x_4:=t16 s5_d_4
theorem s5_n_4:1=s5_d_4.length:=rfl
def s5_d_5:List (List Nat):=[[y1,y0,y2,y4]]
set_option maxHeartbeats 0 in
theorem s5_l_5:LN true s5_T 5 s5_d_5:=lSF (nl:=1) (nx:=s5_x_4) (dH s5_P 26 27 [0x1412100100131320020023230e1]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L:Lw true s5_R s5_T 6:=lSr s5_B s5_l_5 (by decide +kernel)

def s6_T:=0x1e1e1e1e1e1e1e1e
def s6_R:List Nat:=[0,1,2]
def s6_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B:bOK s6_T s6_R s6_E=true:=by decide +kernel
def s6_Z:List SD:=[]
theorem s6_Z_ok:∀ s∈s6_Z,SP true s6_R s6_T s:=zN
def s6_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s6_t:Tb:=(s6_C.map (mC true s6_Z),[],[[]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s6_tp:TP true s6_R s6_T s6_t:=mTP (cG s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM:List Nat:=[2,4,8,16]
def s6_QM:List Nat:=[1,32,64,128]
def s6_C16:=t16 s6_t.cuts
def s6_K16:=t16 (s6_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s6_cfg:DC true s6_R s6_T s6_E s6_t 0 0 15 4 4 16 4369 65535 s6_PM s6_QM s6_C16 s6_K16:=mDC s6_B s6_tp (by decide +kernel)
def s6_P:List (List Nat):=[[0,1,2,3,4]]
def s6_d_1:List (List Nat):=[[ya,y2]]
set_option maxHeartbeats 0 in
theorem s6_l_1:LN true s6_T 1 s6_d_1:=lSF (nl:=0) (nx:=[]) (dH s6_P 0 0 []) s6_cfg (LN0 true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1:=t16 s6_d_1
theorem s6_n_1:1=s6_d_1.length:=rfl
def s6_d_2:List (List Nat):=[[y1,ya,y2],[y0,ya,y2],[ya,y2],[yD,y0,y2],[yo,y1,y2]]
set_option maxHeartbeats 0 in
theorem s6_l_2:LN true s6_T 2 s6_d_2:=lSF (nl:=1) (nx:=s6_x_1) (dH s6_P 2 2 [0]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2:=t16 s6_d_2
theorem s6_n_2:5=s6_d_2.length:=rfl
def s6_d_3:List (List Nat):=[[y1,y0,y2]]
set_option maxHeartbeats 0 in
theorem s6_l_3:LN true s6_T 3 s6_d_3:=lSF (nl:=5) (nx:=s6_x_2) (dH s6_P 5 5 [4660]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L:Lw true s6_R s6_T 4:=lSr s6_B s6_l_3 (by decide +kernel)

def s7_T:=0x8e8e8e8e8e8e8e8e
def s7_R:List Nat:=[0,1,2]
def s7_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s7_B:bOK s7_T s7_R s7_E=true:=by decide +kernel
def s7_Z:List SD:=[]
theorem s7_Z_ok:∀ s∈s7_Z,SP true s7_R s7_T s:=zN
def s7_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s7_t:Tb:=(s7_C.map (mC true s7_Z),[],[[]],[1,2,3,7],[0,4,5,6])
set_option maxHeartbeats 0 in
theorem s7_tp:TP true s7_R s7_T s7_t:=mTP (cG s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM:List Nat:=[2,4,8,128]
def s7_QM:List Nat:=[1,16,32,64]
def s7_C16:=t16 s7_t.cuts
def s7_K16:=t16 (s7_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s7_cfg:DC true s7_R s7_T s7_E s7_t 0 0 15 4 4 16 4369 65535 s7_PM s7_QM s7_C16 s7_K16:=mDC s7_B s7_tp (by decide +kernel)
def s7_P:List (List Nat):=[]
def s7_d_3:List (List Nat):=[[y1,y0,y2]]
set_option maxHeartbeats 0 in
theorem s7_l_3:LN true s7_T 3 s7_d_3:=lSF (nl:=0) (nx:=[]) (dH s7_P 0 0 []) s7_cfg (LN0 true s7_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L:Lw true s7_R s7_T 4:=lSr s7_B s7_l_3 (by decide +kernel)

def s8_T:=0x6a6a6a6a6a6a6a6a
def s8_R:List Nat:=[0,1,2]
def s8_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s8_B:bOK s8_T s8_R s8_E=true:=by decide +kernel
def s8_Z:List SD:=[]
theorem s8_Z_ok:∀ s∈s8_Z,SP true s8_R s8_T s:=zN
def s8_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s8_t:Tb:=(s8_C.map (mC true s8_Z),[],[[]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s8_tp:TP true s8_R s8_T s8_t:=mTP (cG s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM:List Nat:=[2,8,32,64]
def s8_QM:List Nat:=[1,4,16,128]
def s8_C16:=t16 s8_t.cuts
def s8_K16:=t16 (s8_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s8_cfg:DC true s8_R s8_T s8_E s8_t 0 0 15 4 4 16 4369 65535 s8_PM s8_QM s8_C16 s8_K16:=mDC s8_B s8_tp (by decide +kernel)
def s8_P:List (List Nat):=[[0,1,2,3,4]]
def s8_d_1:List (List Nat):=[[y1,yy]]
set_option maxHeartbeats 0 in
theorem s8_l_1:LN true s8_T 1 s8_d_1:=lSF (nl:=0) (nx:=[]) (dH s8_P 0 0 []) s8_cfg (LN0 true s8_T 0) rfl rfl (by decide +kernel)
def s8_x_1:=t16 s8_d_1
theorem s8_n_1:1=s8_d_1.length:=rfl
def s8_d_2:List (List Nat):=[[y1,yy,y0],[y1,yy,y2],[y1,yy],[yg,y1,y0],[yR,y1,y2]]
set_option maxHeartbeats 0 in
theorem s8_l_2:LN true s8_T 2 s8_d_2:=lSF (nl:=1) (nx:=s8_x_1) (dH s8_P 2 2 [0]) s8_cfg s8_l_1 s8_n_1 rfl (by decide +kernel)
def s8_x_2:=t16 s8_d_2
theorem s8_n_2:5=s8_d_2.length:=rfl
def s8_d_3:List (List Nat):=[[y1,y0,y2]]
set_option maxHeartbeats 0 in
theorem s8_l_3:LN true s8_T 3 s8_d_3:=lSF (nl:=5) (nx:=s8_x_2) (dH s8_P 5 5 [4660]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L:Lw true s8_R s8_T 4:=lSr s8_B s8_l_3 (by decide +kernel)

def s9_T:=0x3e3e3e3e3e3e3e3e
def s9_R:List Nat:=[0,1,2]
def s9_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B:bOK s9_T s9_R s9_E=true:=by decide +kernel
def s9_Z:List SD:=[]
theorem s9_Z_ok:∀ s∈s9_Z,SP true s9_R s9_T s:=zN
def s9_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s9_t:Tb:=(s9_C.map (mC true s9_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s9_tp:TP true s9_R s9_T s9_t:=mTP (cG s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM:List Nat:=[2,4,8,16,32]
def s9_QM:List Nat:=[1,64,128]
def s9_C16:=t16 s9_t.cuts
def s9_K16:=t16 (s9_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s9_cfg:DC true s9_R s9_T s9_E s9_t 0 0 7 5 3 8 4681 32767 s9_PM s9_QM s9_C16 s9_K16:=mDC s9_B s9_tp (by decide +kernel)
def s9_P:List (List Nat):=[[0,1,2,3]]
def s9_d_1:List (List Nat):=[[y0,y1k],[y1T,y2]]
set_option maxHeartbeats 0 in
theorem s9_l_1:LN true s9_T 1 s9_d_1:=lSF (nl:=0) (nx:=[]) (dH s9_P 0 0 []) s9_cfg (LN0 true s9_T 0) rfl rfl (by decide +kernel)
def s9_x_1:=t16 s9_d_1
theorem s9_n_1:2=s9_d_1.length:=rfl
def s9_d_2:List (List Nat):=[[y0,ya,y2],[yD,y0,y2],[y0,y2,yh],[yN,y0,y2]]
set_option maxHeartbeats 0 in
theorem s9_l_2:LN true s9_T 2 s9_d_2:=lSF (nl:=2) (nx:=s9_x_1) (dH s9_P 2 2 [1]) s9_cfg s9_l_1 s9_n_1 rfl (by decide +kernel)
def s9_x_2:=t16 s9_d_2
theorem s9_n_2:4=s9_d_2.length:=rfl
def s9_d_3:List (List Nat):=[[y1,y0,y2]]
set_option maxHeartbeats 0 in
theorem s9_l_3:LN true s9_T 3 s9_d_3:=lSF (nl:=4) (nx:=s9_x_2) (dH s9_P 4 4 [291]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L:Lw true s9_R s9_T 4:=lSr s9_B s9_l_3 (by decide +kernel)

def s10_T:=0x1a1a1a1a1a1a1a1a
def s10_R:List Nat:=[0,1,2]
def s10_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s10_B:bOK s10_T s10_R s10_E=true:=by decide +kernel
def s10_Z:List SD:=[]
theorem s10_Z_ok:∀ s∈s10_Z,SP true s10_R s10_T s:=zN
def s10_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s10_t:Tb:=(s10_C.map (mC true s10_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s10_tp:TP true s10_R s10_T s10_t:=mTP (cG s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM:List Nat:=[2,8,16]
def s10_QM:List Nat:=[1,4,32,64,128]
def s10_C16:=t16 s10_t.cuts
def s10_K16:=t16 (s10_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s10_cfg:DC true s10_R s10_T s10_E s10_t 0 0 31 3 5 32 1057 32767 s10_PM s10_QM s10_C16 s10_K16:=mDC s10_B s10_tp (by decide +kernel)
def s10_P:List (List Nat):=[[0,1,2,3]]
def s10_d_1:List (List Nat):=[[y1,y1l],[y0U,y2]]
set_option maxHeartbeats 0 in
theorem s10_l_1:LN true s10_T 1 s10_d_1:=lSF (nl:=0) (nx:=[]) (dH s10_P 0 0 []) s10_cfg (LN0 true s10_T 0) rfl rfl (by decide +kernel)
def s10_x_1:=t16 s10_d_1
theorem s10_n_1:2=s10_d_1.length:=rfl
def s10_d_2:List (List Nat):=[[y1,ya,y2],[yo,y1,y2],[y1,yy,y2],[yR,y1,y2]]
set_option maxHeartbeats 0 in
theorem s10_l_2:LN true s10_T 2 s10_d_2:=lSF (nl:=2) (nx:=s10_x_1) (dH s10_P 2 2 [1]) s10_cfg s10_l_1 s10_n_1 rfl (by decide +kernel)
def s10_x_2:=t16 s10_d_2
theorem s10_n_2:4=s10_d_2.length:=rfl
def s10_d_3:List (List Nat):=[[y1,y0,y2]]
set_option maxHeartbeats 0 in
theorem s10_l_3:LN true s10_T 3 s10_d_3:=lSF (nl:=4) (nx:=s10_x_2) (dH s10_P 4 4 [291]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L:Lw true s10_R s10_T 4:=lSr s10_B s10_l_3 (by decide +kernel)

def s11_T:=0x9898989898989898
def s11_R:List Nat:=[0,1,2]
def s11_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s11_B:bOK s11_T s11_R s11_E=true:=by decide +kernel
def s11_Z:List SD:=[]
theorem s11_Z_ok:∀ s∈s11_Z,SP true s11_R s11_T s:=zN
def s11_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s11_t:Tb:=(s11_C.map (mC true s11_Z),[],[[]],[3,4,7],[0,1,2,5,6])
set_option maxHeartbeats 0 in
theorem s11_tp:TP true s11_R s11_T s11_t:=mTP (cG s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM:List Nat:=[8,16,128]
def s11_QM:List Nat:=[1,2,4,32,64]
def s11_C16:=t16 s11_t.cuts
def s11_K16:=t16 (s11_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s11_cfg:DC true s11_R s11_T s11_E s11_t 0 0 31 3 5 32 1057 32767 s11_PM s11_QM s11_C16 s11_K16:=mDC s11_B s11_tp (by decide +kernel)
def s11_P:List (List Nat):=[[0,1,2,3]]
def s11_d_1:List (List Nat):=[[y05,y1],[yr,y0]]
set_option maxHeartbeats 0 in
theorem s11_l_1:LN true s11_T 1 s11_d_1:=lSF (nl:=0) (nx:=[]) (dH s11_P 0 0 []) s11_cfg (LN0 true s11_T 0) rfl rfl (by decide +kernel)
def s11_x_1:=t16 s11_d_1
theorem s11_n_1:2=s11_d_1.length:=rfl
def s11_d_2:List (List Nat):=[[y1,y0,yh],[y04,y1,y0],[y1,y0,y8],[yR,y1,y0]]
set_option maxHeartbeats 0 in
theorem s11_l_2:LN true s11_T 2 s11_d_2:=lSF (nl:=2) (nx:=s11_x_1) (dH s11_P 2 2 [1]) s11_cfg s11_l_1 s11_n_1 rfl (by decide +kernel)
def s11_x_2:=t16 s11_d_2
theorem s11_n_2:4=s11_d_2.length:=rfl
def s11_d_3:List (List Nat):=[[y1,y0,y2]]
set_option maxHeartbeats 0 in
theorem s11_l_3:LN true s11_T 3 s11_d_3:=lSF (nl:=4) (nx:=s11_x_2) (dH s11_P 4 4 [291]) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L:Lw true s11_R s11_T 4:=lSr s11_B s11_l_3 (by decide +kernel)

def s12_T:=0xbf20bf20bf20bf2
def s12_R:List Nat:=[0,1,2,3]
def s12_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B:bOK s12_T s12_R s12_E=true:=by decide +kernel
def s12_Z:List SD:=[(21845,4,[2,1,3],false),(3855,4,[0,3,1],false),(43690,4,[2,3,1],true),(13107,4,[0,2,3],false),(52428,4,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem s12_Z_ok:∀ s∈s12_Z,SP true s12_R s12_T s:=zC (mS (w:=0) s12_B s10_B s10_L (by decide +kernel)) (zC (mS (w:=0) s12_B s7_B s7_L (by decide +kernel)) (zC (mS (w:=1) s12_B s11_B s11_L (by decide +kernel)) (zC (mS (w:=0) s12_B s9_B s9_L (by decide +kernel)) (zC (mS (w:=2) s12_B s1_B s1_L (by decide +kernel)) (zN)))))
def s12_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[(1,0,1)]),(4,[(1,0,1)]),(3,[(2,0,1)]),(4,[(2,0,1)]),(4,[]),(0,[(1,1,0)]),(2,[(1,2,0)]),(3,[]),(0,[(2,1,0)]),(2,[(2,2,0)])]
def s12_t:Tb:=(s12_C.map (mC true s12_Z),[],[[]],[1,4,5,6,7,8,9,11],[0,2,3,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp:TP true s12_R s12_T s12_t:=mTP (cG s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM:List Nat:=[2,16,32,64,128,256,512,2048]
def s12_QM:List Nat:=[1,4,8,1024,4096,8192,16384,32768]
def s12_C16:=t16 s12_t.cuts
def s12_K16:=t16 (s12_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s12_cfg:DC true s12_R s12_T s12_E s12_t 13 13 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) s12_PM s12_QM s12_C16 s12_K16:=mDC s12_B s12_tp (by decide +kernel)
def s12_P:List (List Nat):=[[1,0,2,3,4,7,10,13,5,6,8,9,11,12,14,15],[16,17,18]]
def s12_d_4:List (List Nat):=[[yk,y1,y0,y4,y6]]
set_option maxHeartbeats 0 in
theorem s12_l_4:LN true s12_T 4 s12_d_4:=lSF (nl:=0) (nx:=[]) (dH s12_P 1 1 [1]) s12_cfg (LN0 true s12_T 3) rfl rfl (by decide +kernel)
def s12_x_4:=t16 s12_d_4
theorem s12_n_4:1=s12_d_4.length:=rfl
def s12_d_5:List (List Nat):=[[y0,y2,yh,y4],[yN,y0,y2,y4],[y1,y2,y8,y4],[yg,y1,y2,y4],[y1,y0,y2,y4,y6],[yk,y1,y0,y2,y4]]
set_option maxHeartbeats 0 in
theorem s12_l_5:LN true s12_T 5 s12_d_5:=lSF (nl:=1) (nx:=s12_x_4) (dH s12_P 94 114 [0xe32e134341e00e12e11e301e10e389890e75445ab0ab00050e15454363605036360e3b1b2b1b20e312120034340e0707001221344370e5700]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_x_5:=t16 s12_d_5
theorem s12_n_5:6=s12_d_5.length:=rfl
def s12_d_6:List (List Nat):=[[y1,y0,y2,y4]]
set_option maxHeartbeats 0 in
theorem s12_l_6:LN true s12_T 6 s12_d_6:=lSF (nl:=6) (nx:=s12_x_5) (dH s12_P 28 33 [0x12121271b30121205b46b5065650b60b7]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L:Lw true s12_R s12_T 7:=lSr s12_B s12_l_6 (by decide +kernel)

def s13_T:=0x35e035e035e035e
def s13_R:List Nat:=[0,1,2,3]
def s13_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B:bOK s13_T s13_R s13_E=true:=by decide +kernel
def s13_Z:List SD:=[(13107,4,[0,3,2],false),(21845,4,[1,2,3],false),(255,4,[1,0,2],false),(3855,4,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem s13_Z_ok:∀ s∈s13_Z,SP true s13_R s13_T s:=zC (mS (w:=0) s13_B s6_B s6_L (by decide +kernel)) (zC (mS (w:=0) s13_B s6_B s6_L (by decide +kernel)) (zC (mS (w:=0) s13_B s9_B s9_L (by decide +kernel)) (zC (mS (w:=0) s13_B s9_B s9_L (by decide +kernel)) (zN))))
def s13_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,0,1)]),(1,[(1,0,1)]),(2,[]),(3,[]),(1,[(2,0,1)]),(3,[(1,0,2)]),(2,[(1,0,2)]),(0,[(2,0,1)]),(1,[]),(3,[(1,0,1)]),(0,[]),(2,[(1,1,0)]),(3,[(2,0,2)]),(2,[(2,0,2)])]
def s13_t:Tb:=(s13_C.map (mC true s13_Z),[],[[]],[1,2,3,4,6,8,9],[0,5,7,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp:TP true s13_R s13_T s13_t:=mTP (cG s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM:List Nat:=[2,4,8,16,64,256,512]
def s13_QM:List Nat:=[1,32,128,1024,2048,4096,8192,16384,32768]
def s13_C16:=t16 s13_t.cuts
def s13_K16:=t16 (s13_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s13_cfg:DC true s13_R s13_T s13_E s13_t 14 14 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) s13_PM s13_QM s13_C16 s13_K16:=mDC s13_B s13_tp (by decide +kernel)
def s13_P:List (List Nat):=[[0,1,2,3,5,8,10,6,4,16,18,22,7,14,15,20],[27,19,21,23,24,25,17,28,29,43,26,30,31,34,37,38],[39,41,42,47,9,11,32,33,35,36,12,40,44,45,46,48],[49,13,50,51,52,53]]
def s13_d_3:List (List Nat):=[[yS,y0,y2,ye],[y06,y1,y8,y4],[y0A,y0,y2,ye],[y1,y2Y,y2,y4],[y1,y8,ye,y6],[y0r,y1,y8,y4],[y0,y8,ye,y6],[yH,y0,y2,ye],[y8,ye,y6],[y0r,y8,y4,ye],[yH,y2,y8,ye],[y0r,y0,ye,y6],[y2Z,y2,y4],[yp,y1,y8,y4],[yH,y1,y8,y6],[y30,y0,y2,y4]]
set_option maxHeartbeats 0 in
theorem s13_l_3:LN true s13_T 3 s13_d_3:=lSF (nl:=0) (nx:=[]) (dH s13_P 9 11 [73250496513]) s13_cfg (LN0 true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3:=t16 s13_d_3
theorem s13_n_3:16=s13_d_3.length:=rfl
def s13_d_4:List (List Nat):=[[y0,ya,y2,y4,ye],[y1,ya,y2,y8,y4],[y1,y0,y2,yP,y4],[y06,y1,y0,y2,y4],[y1,y0,y2,y4,y0g],[yS,y1,y0,y2,y4],[y0,y2,yh,y4,ye],[y05,y1,y0,y2,y4],[y1,y0,y2,y4,yl],[y0A,y1,y0,y2,y4],[y1,y2,y8,y4,ye],[yg,y1,y2,y4,ye],[y0B,y1,y0,y2,y4],[y1,y0,y2,ye,y6],[y0r,y1,y0,y2,y4],[y0,y2,y8,y4,ye],[y2,y8,y4,ye],[yg,y2,y4,ye],[y0,y2,y4,ye,y0g],[y0B,y0,y2,y4,ye],[y0,y2,ye,y6],[y0,y2,y4,ye,yl],[y0r,y0,y2,y4,ye],[yT,y0,y2,y8,y4],[yT,y2,y8,y4],[yT,yg,y2,y4],[yr,y1,y0,y2,y4],[y1,y2,y8,y4,yb],[y1,y0,y8,y4,y6],[y1,y0,y2,y4,yn],[yH,y1,y0,y2,y4],[y1,y2,y8,yP,y4],[yr,y1,y2,y8,y4],[y1,y8,y4,y6],[y1,y2,y8,y4,yn],[yH,y1,y2,y8,y4],[y0s,y1,y0,y2,y4],[yp,y1,y0,y2,y4],[y9,y1,y0,y2,y4],[yx,y1,y0,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4:LN true s13_T 4 s13_d_4:=lSF (nl:=16) (nx:=s13_x_3) (dH s13_P 135 49 [0x2b2013b3100b311b23921bb091e0a3b68001a12b60e0b42b70047b04e0b87b911040e144880b20e0b44b044004ba22414921b8bab11e248b1778b1bf8e00b11,0x10b522b4003b71b31e0a7b077117bc7033b5730b9bcbd10b5]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_x_4:=t16 s13_d_4
theorem s13_n_4:40=s13_d_4.length:=rfl
def s13_d_5:List (List Nat):=[[y1,y0,ya,y2,y4],[y1,y0,y2,yh,y4],[y1,y0,y2,y4,ye],[y0,y2,y4,ye],[yT,y0,y2,y4],[y1,y0,y2,y8,y4],[y1,y2,y8,y4],[yg,y1,y2,y4],[y1,y0,y2,y4,yb],[y1,y0,y2,y4,y6]]
set_option maxHeartbeats 0 in
theorem s13_l_5:LN true s13_T 5 s13_d_5:=lSF (nl:=40) (nx:=s13_x_4) (dH s13_P 245 67 [0x1010e05c9b2511b366ca39bb32ab621313e0b4533090b7112b0b820b2504b454121252e0b9ba0e0a0bfb523b03bc110bdc00c140020020cb0cc22c22e04cd4ce,0x2251551b151515252b1c3c4b1c5cf2e51b3161e091d0bdc3030363e07c66700c732bed121131131d21d31b9c01c4733633c83e07d4d5706608636306063e18ba,0xc18c5d63e1221a1d7c660202e03be3d800b52c2221b01d9c73c8330be0da2232e13]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_x_5:=t16 s13_d_5
theorem s13_n_5:10=s13_d_5.length:=rfl
def s13_d_6:List (List Nat):=[[y1,y0,y2,y4]]
set_option maxHeartbeats 0 in
theorem s13_l_6:LN true s13_T 6 s13_d_6:=lSF (nl:=10) (nx:=s13_x_5) (dH s13_P 28 36 [0x5b2563b35329bb5a23b6b46b732b0622b832]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L:Lw true s13_R s13_T 7:=lSr s13_B s13_l_6 (by decide +kernel)

def s14_T:=0x7e7e7e7e7e7e7e7e
def s14_R:List Nat:=[0,1,2]
def s14_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s14_B:bOK s14_T s14_R s14_E=true:=by decide +kernel
def s14_Z:List SD:=[]
theorem s14_Z_ok:∀ s∈s14_Z,SP true s14_R s14_T s:=zN
def s14_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s14_t:Tb:=(s14_C.map (mC true s14_Z),[],[[]],[1,2,3,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s14_tp:TP true s14_R s14_T s14_t:=mTP (cG s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM:List Nat:=[2,4,8,16,32,64]
def s14_QM:List Nat:=[1,128]
def s14_C16:=t16 s14_t.cuts
def s14_K16:=t16 (s14_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s14_cfg:DC true s14_R s14_T s14_E s14_t 0 0 3 6 2 4 1365 4095 s14_PM s14_QM s14_C16 s14_K16:=mDC s14_B s14_tp (by decide +kernel)
def s14_P:List (List Nat):=[[0,5,10,1,2,3,4,6,7,8,9,11,12,13,14]]
def s14_d_2:List (List Nat):=[[y0t,ya,y2],[y1,y0,y1k],[y1,y0,y1U],[y1,y0,y0u],[y1,y1l,y0],[y03,y0,yh],[y1,y1T,y2],[y1,y1R,y2],[y1,y1Q,y2],[y31,y1,y2],[y1,yy,y8],[y1V,y0,y2],[y1S,y0,y2],[y32,y0,y2],[y33,y0,y2]]
set_option maxHeartbeats 0 in
theorem s14_l_2:LN true s14_T 2 s14_d_2:=lSF (nl:=0) (nx:=[]) (dH s14_P 0 0 []) s14_cfg (LN0 true s14_T 1) rfl rfl (by decide +kernel)
def s14_x_2:=t16 s14_d_2
theorem s14_n_2:15=s14_d_2.length:=rfl
def s14_d_3:List (List Nat):=[[y0t,y1,y0,y2],[y1,y0,ya,y2],[yD,y1,y0,y2],[yo,y1,y0,y2],[y03,y1,y0,y2],[y1,y0,y2,yh],[yN,y1,y0,y2],[y04,y1,y0,y2],[y1,yy,y0,y2],[y1,y0,y2,y8],[yg,y1,y0,y2],[yR,y1,y0,y2]]
set_option maxHeartbeats 0 in
theorem s14_l_3:LN true s14_T 3 s14_d_3:=lSF (nl:=15) (nx:=s14_x_2) (dH s14_P 18 22 [0x345611789a22b0b1b2b3]) s14_cfg s14_l_2 s14_n_2 rfl (by decide +kernel)
def s14_x_3:=t16 s14_d_3
theorem s14_n_3:12=s14_d_3.length:=rfl
def s14_d_4:List (List Nat):=[[y1,y0,y2]]
set_option maxHeartbeats 0 in
theorem s14_l_4:LN true s14_T 4 s14_d_4:=lSF (nl:=12) (nx:=s14_x_3) (dH s14_P 12 13 [57544366727856]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L:Lw true s14_R s14_T 5:=lSr s14_B s14_l_4 (by decide +kernel)

def s15_T:=0x1ff21ff21ff21ff2
def s15_R:List Nat:=[0,1,2,3]
def s15_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B:bOK s15_T s15_R s15_E=true:=by decide +kernel
def s15_Z:List SD:=[(61455,4,[0,2,1],false),(13107,5,[0,2,3],false),(21845,4,[2,3,1],false),(43690,4,[2,3,1],true)]
set_option maxHeartbeats 0 in
theorem s15_Z_ok:∀ s∈s15_Z,SP true s15_R s15_T s:=zC (mEq (src:=2) (dst:=3) s15_B s4_B s4_L (by decide +kernel)) (zC (mS (w:=0) s15_B s14_B s14_L (by decide +kernel)) (zC (mS (w:=0) s15_B s3_B s3_L (by decide +kernel)) (zC (mS (w:=1) s15_B s11_B s11_L (by decide +kernel)) (zN))))
def s15_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(0,1,2),(1,1,2)]),(1,[(0,1,2)]),(2,[]),(3,[]),(1,[(1,1,2)]),(1,[(2,1,2)]),(1,[(3,1,2)]),(1,[])]
def s15_t:Tb:=(s15_C.map (mC true s15_Z),[],[[]],[1,4,5,6,7,8,9,10,11,12],[0,2,3,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp:TP true s15_R s15_T s15_t:=mTP (cG s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM:List Nat:=[2,16,32,64,128,256,512,1024,2048,4096]
def s15_QM:List Nat:=[1,4,8,8192,16384,32768]
def s15_C16:=t16 s15_t.cuts
def s15_K16:=t16 (s15_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s15_cfg:DC true s15_R s15_T s15_E s15_t 9 9 63 10 6 64 0x41041041041041 0xfffffffffffffff s15_PM s15_QM s15_C16 s15_K16:=mDC s15_B s15_tp (by decide +kernel)
def s15_P:List (List Nat):=[[0,2,3,4,1,5,8,9,10,11,12,6,7,13]]
def s15_d_3:List (List Nat):=[[y0V,y34,y2,y4],[y35,y0V,y2,y4],[y0L,y36,y2,y4],[y37,y0L,y2,y4]]
set_option maxHeartbeats 0 in
theorem s15_l_3:LN true s15_T 3 s15_d_3:=lSF (nl:=0) (nx:=[]) (dH s15_P 0 0 []) s15_cfg (LN0 true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3:=t16 s15_d_3
theorem s15_n_3:4=s15_d_3.length:=rfl
def s15_d_4:List (List Nat):=[[y1,y0,y09,y2,y6],[y1,y0,y09,y4,y6],[y1,y0,y09,y6],[y1,y0V,y2,y4],[y1,y0L,y2,y4]]
set_option maxHeartbeats 0 in
theorem s15_l_4:LN true s15_T 4 s15_d_4:=lSF (nl:=4) (nx:=s15_x_3) (dH s15_P 10 10 [1140881562]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4:=t16 s15_d_4
theorem s15_n_4:5=s15_d_4.length:=rfl
def s15_d_5:List (List Nat):=[[y1,y0,y09,y2,y4],[y1,y0,y2,y4,y6],[yI,y1,y0,y2,y4],[yk,y1,y0,y2,y4]]
set_option maxHeartbeats 0 in
theorem s15_l_5:LN true s15_T 5 s15_d_5:=lSF (nl:=5) (nx:=s15_x_4) (dH s15_P 76 87 [0x11232341410e17890055232345457890e533002200b0a00410105b0b00e333002200b1b200410501b1b10e1]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_x_5:=t16 s15_d_5
theorem s15_n_5:4=s15_d_5.length:=rfl
def s15_d_6:List (List Nat):=[[y1,y0,y2,y4]]
set_option maxHeartbeats 0 in
theorem s15_l_6:LN true s15_T 6 s15_d_6:=lSF (nl:=4) (nx:=s15_x_5) (dH s15_P 26 26 [0x1362612323232316161616789a]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L:Lw true s15_R s15_T 7:=lSr s15_B s15_l_6 (by decide +kernel)

def s16_T:=0x3ae03ae03ae03ae
def s16_R:List Nat:=[0,1,2,3]
def s16_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B:bOK s16_T s16_R s16_E=true:=by decide +kernel
def s16_Z:List SD:=[(3855,4,[0,1,3],false),(21845,4,[1,3,2],false),(43605,4,[0,1,2],false),(13107,3,[0,3,2],false)]
set_option maxHeartbeats 0 in
theorem s16_Z_ok:∀ s∈s16_Z,SP true s16_R s16_T s:=zC (mS (w:=0) s16_B s9_B s9_L (by decide +kernel)) (zC (mS (w:=0) s16_B s4_B s4_L (by decide +kernel)) (zC (mEq (src:=0) (dst:=3) s16_B s4_B s4_L (by decide +kernel)) (zC (mS (w:=0) s16_B s2_B s2_L (by decide +kernel)) (zN))))
def s16_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,0,2)]),(0,[(2,0,2)]),(1,[]),(2,[]),(0,[]),(3,[])]
def s16_t:Tb:=(s16_C.map (mC true s16_Z),[],[[]],[1,2,3,5,7,8,9],[0,4,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp:TP true s16_R s16_T s16_t:=mTP (cG s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM:List Nat:=[2,4,8,32,128,256,512]
def s16_QM:List Nat:=[1,16,64,1024,2048,4096,8192,16384,32768]
def s16_C16:=t16 s16_t.cuts
def s16_K16:=t16 (s16_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s16_cfg:DC true s16_R s16_T s16_E s16_t 6 6 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) s16_PM s16_QM s16_C16 s16_K16:=mDC s16_B s16_tp (by decide +kernel)
def s16_P:List (List Nat):=[[2,0,4,6,5,1,3,7,8]]
def s16_d_3:List (List Nat):=[[yp,y1,y0,y4]]
set_option maxHeartbeats 0 in
theorem s16_l_3:LN true s16_T 3 s16_d_3:=lSF (nl:=0) (nx:=[]) (dH s16_P 0 0 []) s16_cfg (LN0 true s16_T 2) rfl rfl (by decide +kernel)
def s16_x_3:=t16 s16_d_3
theorem s16_n_3:1=s16_d_3.length:=rfl
def s16_d_4:List (List Nat):=[[y0,y2,y4,ye],[y1,y0,y2,y4,yb],[y0v,y1,y0,y2,y4]]
set_option maxHeartbeats 0 in
theorem s16_l_4:LN true s16_T 4 s16_d_4:=lSF (nl:=1) (nx:=s16_x_3) (dH s16_P 8 8 [290460512]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_x_4:=t16 s16_d_4
theorem s16_n_4:3=s16_d_4.length:=rfl
def s16_d_5:List (List Nat):=[[y1,y0,y2,y4]]
set_option maxHeartbeats 0 in
theorem s16_l_5:LN true s16_T 5 s16_d_5:=lSF (nl:=3) (nx:=s16_x_4) (dH s16_P 23 26 [0xe110010030e012e1147481212]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L:Lw true s16_R s16_T 6:=lSr s16_B s16_l_5 (by decide +kernel)

def s17_T:=0xeac8eac8eac8eac8
def s17_R:List Nat:=[0,1,2,3]
def s17_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s17_B:bOK s17_T s17_R s17_E=true:=by decide +kernel
def s17_Z:List SD:=[]
theorem s17_Z_ok:∀ s∈s17_Z,SP true s17_R s17_T s:=zN
def s17_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s17_t:Tb:=(s17_C.map (mC true s17_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s17_tp:TP true s17_R s17_T s17_t:=mTP (cG s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM:List Nat:=[8,64,128,512,2048,8192,16384,32768]
def s17_QM:List Nat:=[1,2,4,16,32,256,1024,4096]
def s17_C16:=t16 s17_t.cuts
def s17_K16:=t16 (s17_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s17_cfg:DC true s17_R s17_T s17_E s17_t 0 0 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) s17_PM s17_QM s17_C16 s17_K16:=mDC s17_B s17_tp (by decide +kernel)
def s17_P:List (List Nat):=[]
def s17_d_3:List (List Nat):=[[y1,y0,y2,y4]]
set_option maxHeartbeats 0 in
theorem s17_l_3:LN true s17_T 3 s17_d_3:=lSF (nl:=0) (nx:=[]) (dH s17_P 0 0 []) s17_cfg (LN0 true s17_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L:Lw true s17_R s17_T 4:=lSr s17_B s17_l_3 (by decide +kernel)

def s18_T:=0x3eec3eec3eec3eec
def s18_R:List Nat:=[0,1,2,3]
def s18_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s18_B:bOK s18_T s18_R s18_E=true:=by decide +kernel
def s18_Z:List SD:=[(61680,4,[0,1,3],false),(21845,4,[1,2,3],false),(13107,4,[0,2,3],false),(65280,4,[0,1,2],false),(43690,5,[1,2,3],false),(50115,4,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem s18_Z_ok:∀ s∈s18_Z,SP true s18_R s18_T s:=zC (mS (w:=4) s18_B s9_B s9_L (by decide +kernel)) (zC (mS (w:=0) s18_B s8_B s8_L (by decide +kernel)) (zC (mS (w:=0) s18_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=8) s18_B s9_B s9_L (by decide +kernel)) (zC (mS (w:=1) s18_B s14_B s14_L (by decide +kernel)) (zC (mEq (src:=1) (dst:=2) s18_B s1_B s1_L (by decide +kernel)) (zN))))))
def s18_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(2,0,1),(1,3,2)]),(1,[]),(0,[(2,0,1)]),(2,[]),(3,[]),(0,[(1,0,2)]),(0,[(2,0,2)]),(4,[]),(3,[(2,0,1)]),(5,[]),(0,[]),(4,[(0,1,2)])]
def s18_t:Tb:=(s18_C.map (mC true s18_Z),[],[[]],[2,3,5,6,7,9,10,11,12,13],[0,1,4,8,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp:TP true s18_R s18_T s18_t:=mTP (cG s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM:List Nat:=[4,8,32,64,128,512,1024,2048,4096,8192]
def s18_QM:List Nat:=[1,2,16,256,16384,32768]
def s18_C16:=t16 s18_t.cuts
def s18_K16:=t16 (s18_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s18_cfg:DC true s18_R s18_T s18_E s18_t 12 12 63 10 6 64 0x41041041041041 0xfffffffffffffff s18_PM s18_QM s18_C16 s18_K16:=mDC s18_B s18_tp (by decide +kernel)
def s18_P:List (List Nat):=[[3,1,2,4,7,10,12,11,9,14,13,15,16,0,5,6],[8,17,18]]
def s18_d_3:List (List Nat):=[[y0,y2,y38,y4]]
set_option maxHeartbeats 0 in
theorem s18_l_3:LN true s18_T 3 s18_d_3:=lSF (nl:=0) (nx:=[]) (dH s18_P 1 2 [178]) s18_cfg (LN0 true s18_T 2) rfl rfl (by decide +kernel)
def s18_x_3:=t16 s18_d_3
theorem s18_n_3:1=s18_d_3.length:=rfl
def s18_d_4:List (List Nat):=[[yD,y0,y09,y2,y4],[y1,y0,y39,y2,y4],[yR,y1,y0,y09,y4],[y1,y3a,y0,y2,y4],[y0v,y1,y0,y09,y2],[y3b,y0,y09,y2,y4],[y1,y0,y2,y1W,y4]]
set_option maxHeartbeats 0 in
theorem s18_l_4:LN true s18_T 4 s18_d_4:=lSF (nl:=1) (nx:=s18_x_3) (dH s18_P 11 13 [0x6120322b3b441]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_x_4:=t16 s18_d_4
theorem s18_n_4:7=s18_d_4.length:=rfl
def s18_d_5:List (List Nat):=[[yD,y0,y2,y4],[yR,y1,y0,y2,y4],[y0v,y1,y0,y2,y4],[y1,y0,y09,y2,y4]]
set_option maxHeartbeats 0 in
theorem s18_l_5:LN true s18_T 5 s18_d_5:=lSF (nl:=7) (nx:=s18_x_4) (dH s18_P 79 91 [0x1101e50220e262b5214412200833a0e020295144130822b00e2300b137614741b61475730b708593b1332e03e02]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_x_5:=t16 s18_d_5
theorem s18_n_5:4=s18_d_5.length:=rfl
def s18_d_6:List (List Nat):=[[y1,y0,y2,y4]]
set_option maxHeartbeats 0 in
theorem s18_l_6:LN true s18_T 6 s18_d_6:=lSF (nl:=4) (nx:=s18_x_5) (dH s18_P 26 27 [0x14416014141314050a0309b0335]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L:Lw true s18_R s18_T 7:=lSr s18_B s18_l_6 (by decide +kernel)

def s19_T:=0x18e018e018e018e
def s19_R:List Nat:=[0,1,2,3]
def s19_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s19_B:bOK s19_T s19_R s19_E=true:=by decide +kernel
def s19_Z:List SD:=[(13107,4,[0,3,2],false),(255,4,[0,1,2],false),(21845,4,[1,3,2],false),(3855,4,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem s19_Z_ok:∀ s∈s19_Z,SP true s19_R s19_T s:=zC (mS (w:=0) s19_B s4_B s4_L (by decide +kernel)) (zC (mS (w:=0) s19_B s7_B s7_L (by decide +kernel)) (zC (mS (w:=0) s19_B s4_B s4_L (by decide +kernel)) (zC (mS (w:=0) s19_B s6_B s6_L (by decide +kernel)) (zN))))
def s19_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(0,[(1,0,2)]),(2,[(2,0,2)]),(3,[]),(2,[(1,2,1)]),(0,[(1,2,1)]),(3,[(1,0,1)]),(2,[(1,0,2)])]
def s19_t:Tb:=(s19_C.map (mC true s19_Z),[],[[]],[1,2,3,7,8],[0,4,5,6,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp:TP true s19_R s19_T s19_t:=mTP (cG s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM:List Nat:=[2,4,8,128,256]
def s19_QM:List Nat:=[1,16,32,64,512,1024,2048,4096,8192,16384,32768]
def s19_C16:=t16 s19_t.cuts
def s19_K16:=t16 (s19_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s19_cfg:DC true s19_R s19_T s19_E s19_t 10 10 2047 5 11 2048 17600780175361 0x7fffffffffffff s19_PM s19_QM s19_C16 s19_K16:=mDC s19_B s19_tp (by decide +kernel)
def s19_P:List (List Nat):=[[0,1,2,5,3,10,12,14,11,20,27,6,7,8,13,15],[16,17,19,25,26,4,18,21,22,23,9,24,28,29,30,31],[32]]
def s19_d_3:List (List Nat):=[[y1m,y1,y0,y4]]
set_option maxHeartbeats 0 in
theorem s19_l_3:LN true s19_T 3 s19_d_3:=lSF (nl:=0) (nx:=[]) (dH s19_P 0 0 []) s19_cfg (LN0 true s19_T 2) rfl rfl (by decide +kernel)
def s19_x_3:=t16 s19_d_3
theorem s19_n_3:1=s19_d_3.length:=rfl
def s19_d_4:List (List Nat):=[[y0,ya,y2,y4,ye],[y1,ya,y2,y4,yb],[y1,y0,y2,yP,y4],[y06,y1,y0,y2,y4],[y1,y0,y2,y4,y0g],[yS,y1,y0,y2,y4],[y0,y2,yh,y4,ye],[y1,y0,yh,y8,y4],[y05,y1,y0,y2,y4],[y1,y0,yh,y4,y6],[y1,y0,y2,y4,yl],[y0A,y1,y0,y2,y4],[y0B,y1,y0,y2,y4],[y0r,y1,y0,y2,y4],[yr,y1,y0,y2,y4],[y1,y2,y8,y4,yb],[y1,y0,y8,y4,y6],[y1,y0,y2,y4,yn],[yH,y1,y0,y2,y4],[y0s,y1,y0,y2,y4],[yp,y1,y0,y2,y4],[y9,y1,y0,y2,y4],[yx,y1,y0,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4:LN true s19_T 4 s19_d_4:=lSF (nl:=1) (nx:=s19_x_3) (dH s19_P 24 27 [0x10211402ba351404b0131b1033]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_x_4:=t16 s19_d_4
theorem s19_n_4:23=s19_d_4.length:=rfl
def s19_d_5:List (List Nat):=[[y1,y0,ya,y2,y4],[y1,y0,y2,yh,y4],[y1,y0,y2,y4,ye],[y1,y0,y2,y8,y4],[y1,y0,y2,y4,yb],[y1,y0,y2,y4,y6]]
set_option maxHeartbeats 0 in
theorem s19_l_5:LN true s19_T 5 s19_d_5:=lSF (nl:=23) (nx:=s19_x_4) (dH s19_P 127 34 [0xe020e02b252020b28036b3317b41242e0323b52b63060bb22b7319bc152b521121e0070bd393be120bfb63262c00e0303b80e0b931ac1180272c2b80e11013a,0x3c300b731b0292c4b931b10a0c51131e13]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_x_5:=t16 s19_d_5
theorem s19_n_5:6=s19_d_5.length:=rfl
def s19_d_6:List (List Nat):=[[y1,y0,y2,y4]]
set_option maxHeartbeats 0 in
theorem s19_l_6:LN true s19_T 6 s19_d_6:=lSF (nl:=6) (nx:=s19_x_5) (dH s19_P 24 26 [0x520282316210b30307011b431]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L:Lw true s19_R s19_T 7:=lSr s19_B s19_l_6 (by decide +kernel)

def s20_T:=0x7fe07fe07fe07fe
def s20_R:List Nat:=[0,1,2,3]
def s20_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s20_B:bOK s20_T s20_R s20_E=true:=by decide +kernel
def s20_Z:List SD:=[(21845,4,[1,2,3],false),(13107,4,[0,2,3],false),(3855,5,[0,1,3],false),(43605,4,[1,2,0],false),(52275,4,[0,2,1],false)]
set_option maxHeartbeats 0 in
theorem s20_Z_ok:∀ s∈s20_Z,SP true s20_R s20_T s:=zC (mS (w:=0) s20_B s9_B s9_L (by decide +kernel)) (zC (mS (w:=0) s20_B s9_B s9_L (by decide +kernel)) (zC (mS (w:=0) s20_B s14_B s14_L (by decide +kernel)) (zC (mEq (src:=0) (dst:=3) s20_B s6_B s6_L (by decide +kernel)) (zC (mEq (src:=1) (dst:=3) s20_B s6_B s6_L (by decide +kernel)) (zN)))))
def s20_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(2,0,2),(1,3,1)]),(1,[]),(0,[]),(1,[(1,0,2)]),(2,[]),(0,[(2,0,2)]),(2,[(3,0,2),(1,3,1)]),(2,[(3,1,2),(1,3,0)]),(2,[(1,0,1)]),(3,[]),(2,[(1,0,2)]),(2,[(3,0,2)]),(0,[(1,0,2)]),(2,[(1,1,2)]),(4,[]),(2,[(3,1,2)])]
def s20_t:Tb:=(s20_C.map (mC true s20_Z),[],[[]],[1,2,3,4,5,6,7,8,9,10],[0,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s20_tp:TP true s20_R s20_T s20_t:=mTP (cG s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM:List Nat:=[2,4,8,16,32,64,128,256,512,1024]
def s20_QM:List Nat:=[1,2048,4096,8192,16384,32768]
def s20_C16:=t16 s20_t.cuts
def s20_K16:=t16 (s20_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s20_cfg:DC true s20_R s20_T s20_E s20_t 16 16 63 10 6 64 0x41041041041041 0xfffffffffffffff s20_PM s20_QM s20_C16 s20_K16:=mDC s20_B s20_tp (by decide +kernel)
def s20_P:List (List Nat):=[[1,2,4,9,14,6,10,13,3,16,8,19,11,15,7,17],[18,20,0,5,21,22,23,12,24,25,26]]
def s20_d_3:List (List Nat):=[[y1,y0,y3c,y4]]
set_option maxHeartbeats 0 in
theorem s20_l_3:LN true s20_T 3 s20_d_3:=lSF (nl:=0) (nx:=[]) (dH s20_P 1 2 [183]) s20_cfg (LN0 true s20_T 2) rfl rfl (by decide +kernel)
def s20_x_3:=t16 s20_d_3
theorem s20_n_3:1=s20_d_3.length:=rfl
def s20_d_4:List (List Nat):=[[y0M,y0,ya,y2,y4],[y0v,y1,ya,y2,y4],[y1,y0,y1n,y2,y4],[y1,y0,y2,y4,y0g],[yS,y1,y0,y2,y4],[y0B,y1,y0,y2,y4],[y1,y0,y0W,y2,y4],[y1,y0W,y2,y4],[y0s,y1,y0,y2,y4],[y1,y1o,y0,y2,y4],[y1o,y0,y2,y4]]
set_option maxHeartbeats 0 in
theorem s20_l_4:LN true s20_T 4 s20_d_4:=lSF (nl:=1) (nx:=s20_x_3) (dH s20_P 16 20 [0x1180192b885e2b3e08]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
def s20_x_4:=t16 s20_d_4
theorem s20_n_4:11=s20_d_4.length:=rfl
def s20_d_5:List (List Nat):=[[y1,y0,ya,y2,y4],[y1,y0,y2,y4,ye],[y0M,y1,y0,y2,y4],[y1,y0,y2,y4,yb],[y0v,y1,y0,y2,y4]]
set_option maxHeartbeats 0 in
theorem s20_l_5:LN true s20_T 5 s20_d_5:=lSF (nl:=11) (nx:=s20_x_4) (dH s20_P 114 11 [0xe010e0a11901a00b42aa2b5b0b631861e1313660b00b92626113103babb33002b1321191b111311b1b10bc771b01bd70e140427270014bebf3411402b24200b,4446062904320]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_x_5:=t16 s20_d_5
theorem s20_n_5:5=s20_d_5.length:=rfl
def s20_d_6:List (List Nat):=[[y1,y0,y2,y4]]
set_option maxHeartbeats 0 in
theorem s20_l_6:LN true s20_T 6 s20_d_6:=lSF (nl:=5) (nx:=s20_x_5) (dH s20_P 26 31 [0x9101221221b41b50220220b00b62e1]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L:Lw true s20_R s20_T 7:=lSr s20_B s20_l_6 (by decide +kernel)

def s21_T:=85006740066533678
def s21_R:List Nat:=[0,1,2,3]
def s21_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s21_B:bOK s21_T s21_R s21_E=true:=by decide +kernel
def s21_Z:List SD:=[(3855,4,[0,1,3],false),(13107,4,[0,2,3],false),(21845,4,[1,3,2],false),(255,3,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem s21_Z_ok:∀ s∈s21_Z,SP true s21_R s21_T s:=zC (mS (w:=0) s21_B s6_B s6_L (by decide +kernel)) (zC (mS (w:=0) s21_B s10_B s10_L (by decide +kernel)) (zC (mS (w:=0) s21_B s4_B s4_L (by decide +kernel)) (zC (mS (w:=0) s21_B s2_B s2_L (by decide +kernel)) (zN))))
def s21_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,0,1)]),(1,[]),(2,[]),(3,[]),(2,[(1,0,2)]),(2,[(2,0,2)]),(0,[(2,0,1)]),(1,[(3,1,2)]),(2,[(1,2,1)]),(0,[]),(1,[(1,0,1)]),(2,[(3,2,1)])]
def s21_t:Tb:=(s21_C.map (mC true s21_Z),[],[[]],[1,2,3,5,8],[0,4,6,7,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp:TP true s21_R s21_T s21_t:=mTP (cG s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM:List Nat:=[2,4,8,32,256]
def s21_QM:List Nat:=[1,16,64,128,512,1024,2048,4096,8192,16384,32768]
def s21_C16:=t16 s21_t.cuts
def s21_K16:=t16 (s21_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s21_cfg:DC true s21_R s21_T s21_E s21_t 12 12 2047 5 11 2048 17600780175361 0x7fffffffffffff s21_PM s21_QM s21_C16 s21_K16:=mDC s21_B s21_tp (by decide +kernel)
def s21_P:List (List Nat):=[[1,0,2,3,9,7,12,4,13,14,18,20,15,16,19,28],[30,17,21,22,27,25,26,6,8,29,35,44,5,23,24,31],[32,34,42,43,47,48,55,10,33,36,37,38,39,40,41,45],[46,49,50,51,52,53,54,56,57,58,59,11]]
def s21_d_2:List (List Nat):=[[ya,y1X,yb]]
set_option maxHeartbeats 0 in
theorem s21_l_2:LN true s21_T 2 s21_d_2:=lSF (nl:=0) (nx:=[]) (dH s21_P 0 0 []) s21_cfg (LN0 true s21_T 1) rfl rfl (by decide +kernel)
def s21_x_2:=t16 s21_d_2
theorem s21_n_2:1=s21_d_2.length:=rfl
def s21_d_3:List (List Nat):=[[y05,ya,y2,y4],[y0B,ya,y2,y4],[y0W,ya,y2,y4],[yS,y0M,y0,y2],[y1m,y1,y0,y4],[y1n,ya,y2,yb],[yS,ya,y2,yb],[ya,y2,yb,y6],[yk,ya,y2,yb],[ya,y0C,y4,yb],[yp,ya,y4,yb],[y0,ya,y1X,y4],[y1m,y0,ya,y4],[yS,y1Y,y0,y2],[yx,ya,y2,y4],[y0L,ya,y2,y4],[yD,y8,y4,y6],[y3d,y1,y0,y4],[y1,y8,yb,y6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_3:LN true s21_T 3 s21_d_3:=lSF (nl:=1) (nx:=s21_x_2) (dH s21_P 5 6 [1449478]) s21_cfg s21_l_2 s21_n_2 rfl (by decide +kernel)
def s21_x_3:=t16 s21_d_3
theorem s21_n_3:19=s21_d_3.length:=rfl
def s21_d_4:List (List Nat):=[[y0,ya,y2,yh,y4],[y0,ya,y2,y4,ye],[y0M,y0,ya,y2,y4],[y1,ya,y2,y4,yb],[y1,y0,y2,yP,y4],[y06,y1,y0,y2,y4],[y1,y0,y2,y4,y0g],[yS,y1,y0,y2,y4],[ya,y2,y4,yb],[y0,ya,y2,yP,y4],[y06,y0,ya,y2,y4],[y0,y1n,ya,y2,y4],[y0,ya,y2,y4,y0g],[yS,y0,ya,y2,y4],[y1Y,y0,ya,y2,y4],[y0,ya,y2,y4,y6],[yk,y0,ya,y2,y4],[yD,y2,y8,y4],[yD,y0,y2,y4,y6],[yk,yD,y0,y2,y4],[y0,y2,yh,y4,ye],[y05,y1,y0,y2,y4],[y1,y0,yh,y4,y6],[y1,y0,y2,y4,yl],[y0A,y1,y0,y2,y4],[y0B,y1,y0,y2,y4],[y0r,y1,y0,y2,y4],[y1,y0,y0W,y2,y4],[y1,y0,y2,y3e,y4],[yr,y1,y0,y2,y4],[y1,y2,y8,y4,yb],[y1,y0,y8,y4,y6],[y1,y0,y2,y4,yn],[yH,y1,y0,y2,y4],[y0s,y1,y0,y2,y4],[y1,y0,y2,yb,y6],[yk,y1,y0,y2,yb],[y1,y0,y0C,y4,yb],[yp,y1,y0,y2,y4],[yp,y1,y0,y4,yb],[yp,y1,y0,y4],[y1,y1o,y0,y2,y4],[y1,y0,y2,y3f,y4],[y0v,y1,y0,y2,y6],[y9,y1,y0,y2,y4],[yx,y1,y0,y2,y4],[y1,y3g,y0,y2,y4],[y1,y0,y0L,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4:LN true s21_T 4 s21_d_4:=lSF (nl:=19) (nx:=s21_x_3) (dH s21_P 108 15 [0x106180900b12321711c11b20b1b6a22b3b01b711b80071611c1120b6c2181c302aba9ba1b30bbb901b07e100b4bcb451026bd208901be1b51b4b505b3b51b051,0xb751b8551bb1b95]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_x_4:=t16 s21_d_4
theorem s21_n_4:48=s21_d_4.length:=rfl
def s21_d_5:List (List Nat):=[[y1,y0,ya,y2,y4],[y0,ya,y2,y4],[yD,y0,y2,y4],[y1,y0,y2,yh,y4],[y1,y0,y2,y4,ye],[y0M,y1,y0,y2,y4],[y1,y0,y2,y8,y4],[y1,y0,y2,y4,yb],[y0v,y1,y0,y2,y4],[y1,y0,y2,y4,y6],[yk,y1,y0,y2,y4]]
set_option maxHeartbeats 0 in
theorem s21_l_5:LN true s21_T 5 s21_d_5:=lSF (nl:=48) (nx:=s21_x_4) (dH s21_P 244 70 [0x2020e0162128290211b101b2b613ab3300211001100b00e01b7b81c2c3babb1b91b40202e700be0e4bcb5bcc4622121e0c524cc0b20cd22c643bfce382c52e,0x13230a0cf1bf1d022320d1301d231229223220070be2b22d30101e0c70e0c843c0d43b10b0002a2d5c70e1303c9ca1d64c01d7d8d9002da32301db310e2300cb,0x3b9b5c64bdbd2bf2dcc84c9cb0c00dd1313e0112de320df303411b4c43f0055ca31313]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_x_5:=t16 s21_d_5
theorem s21_n_5:11=s21_d_5.length:=rfl
def s21_d_6:List (List Nat):=[[y1,y0,y2,y4]]
set_option maxHeartbeats 0 in
theorem s21_l_6:LN true s21_T 6 s21_d_6:=lSF (nl:=11) (nx:=s21_x_5) (dH s21_P 26 33 [0x682902b1242b22b60a040b30b04b74b8]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L:Lw true s21_R s21_T 7:=lSr s21_B s21_l_6 (by decide +kernel)

def s22_T:=0x1818181818181818
def s22_R:List Nat:=[0,1,2]
def s22_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s22_B:bOK s22_T s22_R s22_E=true:=by decide +kernel
def s22_Z:List SD:=[]
theorem s22_Z_ok:∀ s∈s22_Z,SP true s22_R s22_T s:=zN
def s22_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s22_t:Tb:=(s22_C.map (mC true s22_Z),[],[[]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s22_tp:TP true s22_R s22_T s22_t:=mTP (cG s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM:List Nat:=[8,16]
def s22_QM:List Nat:=[1,2,4,32,64,128]
def s22_C16:=t16 s22_t.cuts
def s22_K16:=t16 (s22_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s22_cfg:DC true s22_R s22_T s22_E s22_t 0 0 63 2 6 64 65 4095 s22_PM s22_QM s22_C16 s22_K16:=mDC s22_B s22_tp (by decide +kernel)
def s22_P:List (List Nat):=[[0,9,1,2,3,4,5,6,7,8,10,11,14,12,13]]
def s22_d_2:List (List Nat):=[[y0t,ya,y2],[y1,y0,y1k],[y1,y0,y1U],[y1,y0,y0u],[y1,y1l,y0],[y1,y1p,y2],[y1Z,y1,y2],[y1,y3h,y2],[y05,y1,y2],[yN,y04,y0],[y0,y0U,y2],[y20,y0,y2],[y1q,y0,y2],[yr,y0,y2],[yg,yR,y1]]
set_option maxHeartbeats 0 in
theorem s22_l_2:LN true s22_T 2 s22_d_2:=lSF (nl:=0) (nx:=[]) (dH s22_P 0 0 []) s22_cfg (LN0 true s22_T 1) rfl rfl (by decide +kernel)
def s22_x_2:=t16 s22_d_2
theorem s22_n_2:15=s22_d_2.length:=rfl
def s22_d_3:List (List Nat):=[[y0t,y1,y0,y2],[y1,y0,ya,y2],[yD,y1,y0,y2],[yo,y1,y0,y2],[y03,y1,y0,y2],[y1,y0,y2,yh],[yN,y1,y0,y2],[y04,y1,y0,y2],[y1,yy,y0,y2],[y1,y0,y2,y8],[yg,y1,y0,y2],[yR,y1,y0,y2]]
set_option maxHeartbeats 0 in
theorem s22_l_3:LN true s22_T 3 s22_d_3:=lSF (nl:=15) (nx:=s22_x_2) (dH s22_P 18 23 [0x2345678911ab0b2b3b1b1]) s22_cfg s22_l_2 s22_n_2 rfl (by decide +kernel)
def s22_x_3:=t16 s22_d_3
theorem s22_n_3:12=s22_d_3.length:=rfl
def s22_d_4:List (List Nat):=[[y1,y0,y2]]
set_option maxHeartbeats 0 in
theorem s22_l_4:LN true s22_T 4 s22_d_4:=lSF (nl:=12) (nx:=s22_x_3) (dH s22_P 12 13 [38780996754096]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L:Lw true s22_R s22_T 5:=lSr s22_B s22_l_4 (by decide +kernel)

def s23_T:=0x22e022e022e022e
def s23_R:List Nat:=[0,1,2,3]
def s23_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s23_B:bOK s23_T s23_R s23_E=true:=by decide +kernel
def s23_Z:List SD:=[(43690,4,[1,2,3],true),(255,3,[0,1,2],false),(42405,4,[0,1,3],false),(3855,3,[0,1,3],false),(43605,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem s23_Z_ok:∀ s∈s23_Z,SP true s23_R s23_T s:=zC (mS (w:=1) s23_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=0) s23_B s2_B s2_L (by decide +kernel)) (zC (mEq (src:=0) (dst:=2) s23_B s4_B s4_L (by decide +kernel)) (zC (mS (w:=0) s23_B s2_B s2_L (by decide +kernel)) (zC (mEq (src:=0) (dst:=3) s23_B s4_B s4_L (by decide +kernel)) (zN)))))
def s23_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s23_t:Tb:=(s23_C.map (mC true s23_Z),[],[[]],[1,2,3,5,9],[0,4,6,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s23_tp:TP true s23_R s23_T s23_t:=mTP (cG s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM:List Nat:=[2,4,8,32,512]
def s23_QM:List Nat:=[1,16,64,128,256,1024,2048,4096,8192,16384,32768]
def s23_C16:=t16 s23_t.cuts
def s23_K16:=t16 (s23_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s23_cfg:DC true s23_R s23_T s23_E s23_t 5 5 2047 5 11 2048 17600780175361 0x7fffffffffffff s23_PM s23_QM s23_C16 s23_K16:=mDC s23_B s23_tp (by decide +kernel)
def s23_P:List (List Nat):=[[0,1,5,6,3,7,8,9,10,2,4]]
def s23_d_2:List (List Nat):=[[yH,yD,y2],[yp,yD,y4]]
set_option maxHeartbeats 0 in
theorem s23_l_2:LN true s23_T 2 s23_d_2:=lSF (nl:=0) (nx:=[]) (dH s23_P 0 0 []) s23_cfg (LN0 true s23_T 1) rfl rfl (by decide +kernel)
def s23_x_2:=t16 s23_d_2
theorem s23_n_2:2=s23_d_2.length:=rfl
def s23_d_3:List (List Nat):=[[yD,y2,y8,y4],[yg,yD,y2,y4],[yD,y2,y4,yb],[yf,yD,y2,y4],[yH,y1,y0,y2],[yp,y1,y0,y4]]
set_option maxHeartbeats 0 in
theorem s23_l_3:LN true s23_T 3 s23_d_3:=lSF (nl:=2) (nx:=s23_x_2) (dH s23_P 4 4 [8995]) s23_cfg s23_l_2 s23_n_2 rfl (by decide +kernel)
def s23_x_3:=t16 s23_d_3
theorem s23_n_3:6=s23_d_3.length:=rfl
def s23_d_4:List (List Nat):=[[yD,y0,y2,y4],[y1,y0,y2,y8,y4],[yg,y1,y0,y2,y4],[y1,y0,y2,y4,yb],[yf,y1,y0,y2,y4],[y1,y0,y2,y4,y6]]
set_option maxHeartbeats 0 in
theorem s23_l_4:LN true s23_T 4 s23_d_4:=lSF (nl:=6) (nx:=s23_x_3) (dH s23_P 19 19 [0x23562170935480a61]) s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
def s23_x_4:=t16 s23_d_4
theorem s23_n_4:6=s23_d_4.length:=rfl
def s23_d_5:List (List Nat):=[[y1,y0,y2,y4]]
set_option maxHeartbeats 0 in
theorem s23_l_5:LN true s23_T 5 s23_d_5:=lSF (nl:=6) (nx:=s23_x_4) (dH s23_P 17 19 [0xe120e6435416711841]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L:Lw true s23_R s23_T 6:=lSr s23_B s23_l_5 (by decide +kernel)

def s24_T:=0x36e036e036e036e
def s24_R:List Nat:=[0,1,2,3]
def s24_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s24_B:bOK s24_T s24_R s24_E=true:=by decide +kernel
def s24_Z:List SD:=[(61680,4,[0,1,3],false),(3855,4,[0,1,3],false),(255,4,[0,1,2],false),(43690,4,[1,2,3],true),(21845,4,[1,2,3],false),(13107,3,[0,3,2],false)]
set_option maxHeartbeats 0 in
theorem s24_Z_ok:∀ s∈s24_Z,SP true s24_R s24_T s:=zC (mS (w:=4) s24_B s4_B s4_L (by decide +kernel)) (zC (mS (w:=0) s24_B s9_B s9_L (by decide +kernel)) (zC (mS (w:=0) s24_B s3_B s3_L (by decide +kernel)) (zC (mS (w:=1) s24_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=0) s24_B s10_B s10_L (by decide +kernel)) (zC (mS (w:=0) s24_B s2_B s2_L (by decide +kernel)) (zN))))))
def s24_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(1,[(1,0,2)]),(0,[(1,0,2)]),(2,[]),(3,[]),(4,[]),(1,[(2,0,2)]),(0,[(2,0,2)]),(0,[(1,1,2)]),(5,[]),(0,[(2,1,2)])]
def s24_t:Tb:=(s24_C.map (mC true s24_Z),[],[[]],[1,2,3,5,6,8,9],[0,4,7,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s24_tp:TP true s24_R s24_T s24_t:=mTP (cG s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM:List Nat:=[2,4,8,32,64,256,512]
def s24_QM:List Nat:=[1,16,128,1024,2048,4096,8192,16384,32768]
def s24_C16:=t16 s24_t.cuts
def s24_K16:=t16 (s24_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s24_cfg:DC true s24_R s24_T s24_E s24_t 12 12 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) s24_PM s24_QM s24_C16 s24_K16:=mDC s24_B s24_tp (by decide +kernel)
def s24_P:List (List Nat):=[[4,5,6,0,1,2,3,10,7,8,9,12,13,11,14,15]]
def s24_d_4:List (List Nat):=[[y1,y0,y0C,y4,yb],[yp,y1,y0,y4,yb]]
set_option maxHeartbeats 0 in
theorem s24_l_4:LN true s24_T 4 s24_d_4:=lSF (nl:=0) (nx:=[]) (dH s24_P 2 2 [52]) s24_cfg (LN0 true s24_T 3) rfl rfl (by decide +kernel)
def s24_x_4:=t16 s24_d_4
theorem s24_n_4:2=s24_d_4.length:=rfl
def s24_d_5:List (List Nat):=[[y0,y2,y4,ye],[yT,y0,y2,y4],[y1,y0,y2,y4,yb],[yf,y1,y0,y2,y4]]
set_option maxHeartbeats 0 in
theorem s24_l_5:LN true s24_T 5 s24_d_5:=lSF (nl:=2) (nx:=s24_x_4) (dH s24_P 72 81 [0x56650e11e156565165610012e501089980e72121aa0070e04b04343b1307211200433470e0b270700]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_x_5:=t16 s24_d_5
theorem s24_n_5:4=s24_d_5.length:=rfl
def s24_d_6:List (List Nat):=[[y1,y0,y2,y4]]
set_option maxHeartbeats 0 in
theorem s24_l_6:LN true s24_T 6 s24_d_6:=lSF (nl:=4) (nx:=s24_x_5) (dH s24_P 26 30 [0x2121433401b02b1043340b3b404343]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L:Lw true s24_R s24_T 7:=lSr s24_B s24_l_6 (by decide +kernel)

def s25_T:=0x25c025c025c025c
def s25_R:List Nat:=[0,1,2,3]
def s25_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s25_B:bOK s25_T s25_R s25_E=true:=by decide +kernel
def s25_Z:List SD:=[(43605,4,[1,2,0],false),(43690,4,[1,3,2],false),(3855,4,[0,1,3],false),(13107,5,[0,3,2],false),(255,3,[1,2,0],false)]
set_option maxHeartbeats 0 in
theorem s25_Z_ok:∀ s∈s25_Z,SP true s25_R s25_T s:=zC (mEq (src:=0) (dst:=3) s25_B s6_B s6_L (by decide +kernel)) (zC (mS (w:=1) s25_B s4_B s4_L (by decide +kernel)) (zC (mS (w:=0) s25_B s1_B s1_L (by decide +kernel)) (zC (mS (w:=0) s25_B s22_B s22_L (by decide +kernel)) (zC (mS (w:=0) s25_B s2_B s2_L (by decide +kernel)) (zN)))))
def s25_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,0,1)]),(1,[(1,0,2),(1,2,1)]),(2,[]),(3,[]),(1,[(1,0,2)]),(1,[(1,2,1)]),(0,[]),(2,[(0,0,2)]),(3,[(2,0,1),(1,3,2)]),(3,[(1,0,2)]),(2,[(2,0,1)]),(3,[(3,2,1)]),(3,[(1,2,1)]),(3,[(1,2,1),(0,0,3)]),(3,[(2,0,2)]),(4,[]),(1,[]),(3,[(0,0,1)]),(3,[(2,0,1)]),(1,[(3,2,1)])]
def s25_t:Tb:=(s25_C.map (mC true s25_Z),[],[[]],[2,3,4,6,9],[0,1,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s25_tp:TP true s25_R s25_T s25_t:=mTP (cG s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM:List Nat:=[4,8,16,64,512]
def s25_QM:List Nat:=[1,2,32,128,256,1024,2048,4096,8192,16384,32768]
def s25_C16:=t16 s25_t.cuts
def s25_K16:=t16 (s25_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s25_cfg:DC true s25_R s25_T s25_E s25_t 20 20 2047 5 11 2048 17600780175361 0x7fffffffffffff s25_PM s25_QM s25_C16 s25_K16:=mDC s25_B s25_tp (by decide +kernel)
def s25_P:List (List Nat):=[[2,3,4,0,6,15,21,16,20,7,22,23,25,24,27,12],[1,5,26,28,29,30,11,32,14,18,31,17,8,9,10,13],[33,34,35,36,37,38,39,19]]
def s25_d_2:List (List Nat):=[[y0h,y1r,y8],[yH,y0h,y8]]
set_option maxHeartbeats 0 in
theorem s25_l_2:LN true s25_T 2 s25_d_2:=lSF (nl:=0) (nx:=[]) (dH s25_P 1 1 [3]) s25_cfg (LN0 true s25_T 1) rfl rfl (by decide +kernel)
def s25_x_2:=t16 s25_d_2
theorem s25_n_2:2=s25_d_2.length:=rfl
def s25_d_3:List (List Nat):=[[y1,y8,y4,y21],[yT,yN,y8,y4],[yN,y1q,y8,y4],[y1,y22,y8,y4],[y0h,y1,y8,y4],[y0h,y8,y4,y6],[y0h,y8,y4],[y9,y8,y4,y6],[y1,y1r,y8,y6],[yH,y1,y8,y6],[y3i,y2,y8,y4],[y3j,y2,y8,y4],[yH,y23,y1,y2]]
set_option maxHeartbeats 0 in
theorem s25_l_3:LN true s25_T 3 s25_d_3:=lSF (nl:=2) (nx:=s25_x_2) (dH s25_P 8 10 [266965595526]) s25_cfg s25_l_2 s25_n_2 rfl (by decide +kernel)
def s25_x_3:=t16 s25_d_3
theorem s25_n_3:13=s25_d_3.length:=rfl
def s25_d_4:List (List Nat):=[[y1,y0,y2,y4,y21],[yT,yN,y0,y2,y4],[yN,y1,y8,y4],[yN,y1,y0,y4,y6],[y1,y0,y2,y22,y4],[y24,y1,y2,y8,y4],[y1,y0,y2,y3k,y4],[yT,y1,y2,y8,y4],[y1q,y1,y2,y8,y4],[y3l,y1,y2,y8,y4],[y1,y8,y4,y6],[y1,y2,y1r,y8,y4],[y1,y2,y8,y4,yn],[yH,y1,y2,y8,y4],[y23,y1,y2,y8,y4],[y0h,y1,y0,y2,y4],[y0h,y0,y2,y4,y6],[y0h,y0,y2,y4],[y9,y0,y2,y4,y6],[y3m,y1,y0,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_4:LN true s25_T 4 s25_d_4:=lSF (nl:=13) (nx:=s25_x_3) (dH s25_P 71 98 [0x806001183a2262b64b0b009c133601ac2c3b5b5b2b1b73b3b8b911002ba10b8bf2bb01b9bcb4bc03b22b143c49b7994b30]) s25_cfg s25_l_3 s25_n_3 rfl (by decide +kernel)
def s25_x_4:=t16 s25_d_4
theorem s25_n_4:20=s25_d_4.length:=rfl
def s25_d_5:List (List Nat):=[[yN,y1,y0,y2,y4],[y24,y1,y0,y2,y4],[yT,y1,y0,y2,y4],[y1,y2,y8,y4],[y1,y0,y2,y4,y6],[yk,y1,y0,y2,y4]]
set_option maxHeartbeats 0 in
theorem s25_l_5:LN true s25_T 5 s25_d_5:=lSF (nl:=20) (nx:=s25_x_4) (dH s25_P 137 51 [0x1bdbd1205845020076bd0a00b00441c0510b25022992542b1c0451be410b740227be764233b3be0e1a0b82b92b12b3200100ba0e0bfbcc5c60b0b6b6c7c8c9,0x242ca7b40ba001b41b40e050500522cb1bbbb150e0cc50e0500]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_x_5:=t16 s25_d_5
theorem s25_n_5:6=s25_d_5.length:=rfl
def s25_d_6:List (List Nat):=[[y1,y0,y2,y4]]
set_option maxHeartbeats 0 in
theorem s25_l_6:LN true s25_T 6 s25_d_6:=lSF (nl:=6) (nx:=s25_x_5) (dH s25_P 22 27 [0x1e1078067a701b01101e10b20b1]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L:Lw true s25_R s25_T 7:=lSr s25_B s25_l_6 (by decide +kernel)

def s26_T:=926793813150442
def s26_R:List Nat:=[0,1,2,3,4]
def s26_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,5,13),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s26_B:bOK s26_T s26_R s26_E=true:=by decide +kernel
def s26_Z:List SD:=[(572662306,4,[2,3,4],true),(52428,4,[0,2,3],false),(3422604288,4,[0,2,4],false),(5570645,5,[1,2,4],false),(61680,3,[1,0,3],false),(50529027,3,[0,4,3],false),(65280,4,[1,0,2],false),(858993459,6,[0,4,2,3],false),(3284386755,7,[0,1,3,4],false),(4027576335,7,[1,0,4,2],false)]
set_option maxHeartbeats 0 in
theorem s26_Z_ok:∀ s∈s26_Z,SP true s26_R s26_T s:=zC (mS (w:=1) s26_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=2) s26_B s3_B s3_L (by decide +kernel)) (zC (mS (w:=10) s26_B s4_B s4_L (by decide +kernel)) (zC (mS (w:=0) s26_B s22_B s22_L (by decide +kernel)) (zC (mS (w:=4) s26_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=0) s26_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=8) s26_B s1_B s1_L (by decide +kernel)) (zC (mS (w:=0) s26_B s23_B s23_L (by decide +kernel)) (zC (mEq (src:=1) (dst:=2) s26_B s24_B s24_L (by decide +kernel)) (zC (mEq (src:=2) (dst:=3) s26_B s25_B s25_L (by decide +kernel)) (zN))))))))))
def s26_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[(1,1,2),(3,0,3)]),(3,[(1,1,2)]),(1,[(0,2,0)]),(4,[]),(1,[(0,2,1)]),(3,[(1,1,2),(0,0,3)]),(1,[(3,2,1)]),(3,[(2,1,2)]),(5,[]),(6,[]),(3,[(3,1,2)]),(3,[(0,1,2)]),(3,[]),(7,[(2,0,1)]),(7,[(3,2,3)]),(3,[(3,1,0)]),(3,[(1,0,2),(3,1,3)]),(7,[(1,2,1)]),(6,[(0,0,2)]),(2,[(1,1,2)]),(7,[(1,2,1),(0,3,4)]),(7,[(1,2,1),(3,3,4)]),(8,[]),(9,[]),(7,[]),(3,[(1,0,2)]),(3,[(3,0,2)])]
def s26_t:Tb:=(s26_C.map (mC true s26_Z),[],[[]],[1,3,5,6,7,9,11,14,16,17],[0,2,4,8,10,12,13,15,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s26_tp:TP true s26_R s26_T s26_t:=mTP (cG s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM:List Nat:=[2,8,32,64,128,512,2048,16384,65536,131072]
def s26_QM:List Nat:=[1,4,16,256,1024,4096,8192,32768,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s26_C16:=t16 s26_t.cuts
def s26_K16:=t16 (s26_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s26_cfg:DC true s26_R s26_T s26_E s26_t 30 30 4194303 10 22 4194304 (oL [17592190238721,0x4000010000040,72057611217801216,262144]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) s26_PM s26_QM s26_C16 s26_K16:=mDC s26_B s26_tp (by decide +kernel)
def s26_P:List (List Nat):=[[0,1,2,6,4,12,15,3,11,10,27,25,33,34,35,36],[40,41,26,5,30,13,31,32,37,20,39,42,43,44,62,7],[8,38,16,46,47,9,14,21,45,48,28,56,57,66,67,17],[18,19,22,23,24,49,50,51,52,53,54,29,55,58,59,60],[61,63,64,65,68,69,70,71]]
def s26_d_4:List (List Nat):=[[y3n,y0,y2,y5,yd]]
set_option maxHeartbeats 0 in
theorem s26_l_4:LN true s26_T 4 s26_d_4:=lSF (nl:=0) (nx:=[]) (dH s26_P 0 0 []) s26_cfg (LN0 true s26_T 3) rfl rfl (by decide +kernel)
def s26_x_4:=t16 s26_d_4
theorem s26_n_4:1=s26_d_4.length:=rfl
def s26_d_5:List (List Nat):=[[y3o,y1,y2,y4,y5,y25],[y0N,y04,y1,y2,y4,y5],[y0D,y04,y1,y0,y2,y5],[y1,y0,y0E,y4,y5,yz],[y0,y0E,y4,y5,yd,yz],[y0,y2,y1s,y5,yd,yz],[yU,y0,y0E,y4,y5,yd],[yU,y0,y2,y1s,y5,yd],[y0E,y2,y3p,y4,y5,yd],[y3q,y1,y0,y2,y4],[y0N,y1t,y1,y2,y4,y5],[y0D,y1t,y1,y0,y2,y5],[y1,y1u,y2,y1v,y5],[y0D,y1,y1u,y2,y5],[y0N,y1,y2,y1v,y5]]
set_option maxHeartbeats 0 in
theorem s26_l_5:LN true s26_T 5 s26_d_5:=lSF (nl:=1) (nx:=s26_x_4) (dH s26_P 31 39 [0x1274210100b84b9010313e2c43c53e2ca37e0]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_x_5:=t16 s26_d_5
theorem s26_n_5:15=s26_d_5.length:=rfl
def s26_d_6:List (List Nat):=[[y06,y1,y0,y2,y4,y5],[y3r,y1,y0,y2,y4,y5],[y1,y0,y2,y4,y5,y25],[y04,y1,y0,y2,y4,y5,yz],[yV,y04,y1,y0,y2,y4,y5],[y1,y0,y2,y4,y5,yd,yz],[yU,y1,y0,y2,y4,y5,yd],[y1,y0,y0E,y2,y4,y5],[y26,y1,y0,y2,y4,y5],[y27,y1,y0,y2,y5],[y0,y2,y4,y5,yd,yz],[yU,y0,y2,y4,y5,yd],[y0,y0E,y2,y4,y5,yd],[y26,y0,y2,y4,y5,yd],[y0,y2,y1s,y5,yd],[y27,y0,y2,y5,yd],[y0,y2,y4,y5,yd],[yW,y0,y2,y4,y5,yz],[yW,yU,y0,y2,y4,y5],[y1,y0,y2,y3s,y4,y5],[y3t,y1,y0,y2,y4,y5],[yp,y1,y0,y2,y4,y5],[y3u,y1,y0,y2,y4,y5],[yY,y0,y2,y4,y5],[y1,y0,y2,y1w,y4,y5],[y0,y2,y3v,y4,y5],[yU,y1,y0,y2,y4,y5],[y1,y0,y28,y2,y4,yz],[y1t,y1,y0,y2,y4,y5,yz],[y1,y1u,y2,y4,y5,yz],[y0N,y1,y2,y4,y5,yz],[y0N,y1,y2,y4,y5],[yU,y1,y0,y2,y4,yz],[y1,y0,y2,y1v,y5,yz],[y0D,y1,y0,y2,y5,yz],[y0D,y1,y0,y2,y5],[y1,y0,y2,y4,y5,yz],[yU,yV,y1,y0,y2,y4],[y3w,y0,y2,y4,y5],[y29,y1,y0,y2,y4,y5],[y3x,y0,y2,y4,y5],[y1,y0,y2,y3y,y4,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6:LN true s26_T 6 s26_d_6:=lSF (nl:=15) (nx:=s26_x_5) (dH s26_P 827 103 [0xe72e11e10e010022113010e5147172270030e130e03393040e040e2410e6b9188417172720054ba040bb4bc4045ba4404001b134545407040047004983950e2,0x30e0300cb00810e572271471b180e230e47227147130e1300330e220e12e50e950e65e111030101e0351131b231151b354363453514136040011011435431400,0x311351311b43bd51900c610e54554164130b2b40e0300cb0e44534134130e03e00e230e460e84664b8b3bdb80e1464b8050040e25e5050ea5e10e250ee43541e,0x10e11e10e41014e1170741e103c7101e0441131e074e07435137370193991011011739731e239131e0910e410e5441172271e10e772271e10e01003911700701,0xe13011220e0321e2d4d521131e232e01e170070110112e11001d631e122110ef0010ea2e11e6be70701131e003101e422113242e20110ef3083831e10e5101e1,0x7007011011722731e239131e331131e03bf11337040b54b633c503031e13cc3131e0c53c033cc3c1331e03011737b53d71131e073c227232131ed737bb2e11e3,0x2e11e90113e08113e0474743c4d83c033c43c2443e343233534e033434b63cad93c1232323e52ef20434bc4554532e53e111707011030101e0441131e0744272,0x321331bf1e23830ef0010ea53531e5700701102e011214713ba332e1330ef0010ea2e11e57070421e1030101e242e01142e31e3]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_x_6:=t16 s26_d_6
theorem s26_n_6:42=s26_d_6.length:=rfl
def s26_d_7:List (List Nat):=[[y1,y0,ya,y2,y4,y5],[y1,y0,y2,yh,y4,y5],[y04,y1,y0,y2,y4,y5],[y1,y0,y2,y4,y5,yd],[y0,y2,y4,y5,yd],[yW,y0,y2,y4,y5],[y7,y1,y0,y2,y4,y5],[y1,y0,y2,y8,y4,y5],[y1,y0,y2,y4,yb,y5],[y1,y0,y2,y4,y5,y0X],[yF,y1,y0,y2,y4,y5],[y1,y0,y2,y4,y6,y5],[y1,y0,y28,y2,y4,y5],[y1,y0,y2,y4,y5,yz],[yU,y1,y0,y2,y4,y5],[yV,y1,y0,y2,y4,y5],[y1,y0,y2,y4,y5,yQ],[yA,y1,y0,y2,y4,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_7:LN true s26_T 7 s26_d_7:=lSF (nl:=42) (nx:=s26_x_6) (dH s26_P 896 103 [0xef4010e310e210e510b00e0b90e020e020e010e01002e11e50e360ec60ef404043643e1040e020e010e0bb0046430ea40e12b70e1460e0bc0e010e760e560ea,0x46848b18b246460e660e060e060e050e1100660ef7045541b3b410bd0e2c6154104060e220bf0400101010101010e165561b5b61c000c115516c2005cd6e0416,0x16646464e166c8c71c714151e245541c9ce115410e0c80e8da0e0db0e020e040010ef0010e943541e500100a8030140011002020101e00e0b0001e2010101101,0x10e02e11e421e021eb001006404026022014001100101e000a1011002001e2011011262e11b01e2dc1e10e01eb0e1cf0cf02020101e001400110e0110a101102,0x1001001e22e11e2b01e2dd1e221e220e011010de0011461e3df1e0b01e021e020e2100af000302020101e000a1011010100110012e11e52e14346262e24202e0,0x4554532e602120212e262e3423353532e452212e0521e501f0114161083385e11e401e0b0101a1edd01e12b71e1461e083831d11e6411be434b14e11b3b54c9,0x1443044f020be113114151e2be0f03b0113011f04f05435e041d113c31e354144f066324452f07f083d0c394308034801e1301e0943282343c3d2911893389e1,0x1b4b69ce18113119181e2935853113c31d311591e20f09101146101e2011d21e021e041e4ba33b25e11ef0053531e2d31e2211246462e115545124202e002121,0x21121e3201120112e2615512b72e2f0a121221e22421e10f0b101146101e201e0f0c1e0b71121e44346262e11ef00262e11e621]) s26_cfg s26_l_6 s26_n_6 rfl (by decide +kernel)
def s26_x_7:=t16 s26_d_7
theorem s26_n_7:18=s26_d_7.length:=rfl
def s26_d_8:List (List Nat):=[[y1,y0,y2,y4,y5]]
set_option maxHeartbeats 0 in
theorem s26_l_8:LN true s26_T 8 s26_d_8:=lSF (nl:=18) (nx:=s26_x_7) (dH s26_P 39 61 [0x6b96a6bb6bc6e2b1b26b3b4abdb0b06c6a6abfab56b6b76c0c1c2cd6c86c9]) s26_cfg s26_l_7 s26_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L:Lw true s26_R s26_T 9:=lSr s26_B s26_l_8 (by decide +kernel)

def s27_T:=0x1ef81ef81ef81ef8
def s27_R:List Nat:=[0,1,2,3]
def s27_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s27_B:bOK s27_T s27_R s27_E=true:=by decide +kernel
def s27_Z:List SD:=[(21845,4,[2,1,3],false),(43690,4,[1,2,3],false),(13107,4,[2,0,3],false),(52428,4,[0,2,3],false),(3855,4,[0,1,3],false),(65280,4,[0,1,2],false),(61455,5,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem s27_Z_ok:∀ s∈s27_Z,SP true s27_R s27_T s:=zC (mS (w:=0) s27_B s8_B s8_L (by decide +kernel)) (zC (mS (w:=1) s27_B s9_B s9_L (by decide +kernel)) (zC (mS (w:=0) s27_B s8_B s8_L (by decide +kernel)) (zC (mS (w:=2) s27_B s9_B s9_L (by decide +kernel)) (zC (mS (w:=0) s27_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=8) s27_B s6_B s6_L (by decide +kernel)) (zC (mEq (src:=2) (dst:=3) s27_B s22_B s22_L (by decide +kernel)) (zN)))))))
def s27_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[])]
def s27_t:Tb:=(s27_C.map (mC true s27_Z),[],[[]],[3,4,5,6,7,9,10,11,12],[0,1,2,8,13,14,15])
set_option maxHeartbeats 0 in
theorem s27_tp:TP true s27_R s27_T s27_t:=mTP (cG s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM:List Nat:=[8,16,32,64,128,512,1024,2048,4096]
def s27_QM:List Nat:=[1,2,4,256,8192,16384,32768]
def s27_C16:=t16 s27_t.cuts
def s27_K16:=t16 (s27_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s27_cfg:DC true s27_R s27_T s27_E s27_t 7 7 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) s27_PM s27_QM s27_C16 s27_K16:=mDC s27_B s27_tp (by decide +kernel)
def s27_P:List (List Nat):=[[0,1,2,3,4,5,6]]
def s27_d_6:List (List Nat):=[[y1,y0,y2,y4]]
set_option maxHeartbeats 0 in
theorem s27_l_6:LN true s27_T 6 s27_d_6:=lSF (nl:=0) (nx:=[]) (dH s27_P 24 24 [0x10101010101232323234546]) s27_cfg (LN0 true s27_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L:Lw true s27_R s27_T 7:=lSr s27_B s27_l_6 (by decide +kernel)

def s28_T:=0x6aa06aa06aa06aa
def s28_R:List Nat:=[0,1,2,3]
def s28_E:List (Nat×Nat×Nat):=[(0,0,1),(1,8,10),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s28_B:bOK s28_T s28_R s28_E=true:=by decide +kernel
def s28_Z:List SD:=[(52428,4,[0,2,3],false),(3855,4,[0,1,3],false),(65280,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem s28_Z_ok:∀ s∈s28_Z,SP true s28_R s28_T s:=zC (mS (w:=2) s28_B s10_B s10_L (by decide +kernel)) (zC (mS (w:=0) s28_B s8_B s8_L (by decide +kernel)) (zC (mS (w:=8) s28_B s4_B s4_L (by decide +kernel)) (zN)))
def s28_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s28_t:Tb:=(s28_C.map (mC true s28_Z),[],[[]],[1,3,5,7,9,10],[0,2,4,6,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s28_tp:TP true s28_R s28_T s28_t:=mTP (cG s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM:List Nat:=[2,8,32,128,512,1024]
def s28_QM:List Nat:=[1,4,16,64,256,2048,4096,8192,16384,32768]
def s28_C16:=t16 s28_t.cuts
def s28_K16:=t16 (s28_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s28_cfg:DC true s28_R s28_T s28_E s28_t 3 3 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s28_PM s28_QM s28_C16 s28_K16:=mDC s28_B s28_tp (by decide +kernel)
def s28_P:List (List Nat):=[[0,1,2]]
def s28_d_5:List (List Nat):=[[y1,y0,y2,y4]]
set_option maxHeartbeats 0 in
theorem s28_l_5:LN true s28_T 5 s28_d_5:=lSF (nl:=0) (nx:=[]) (dH s28_P 17 23 [0xe11e12e10e110020e11e22]) s28_cfg (LN0 true s28_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L:Lw true s28_R s28_T 6:=lSr s28_B s28_l_5 (by decide +kernel)

def s29_T:=0x3aeff0803aeff08
def s29_R:List Nat:=[0,1,2,3,4]
def s29_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,3,7),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s29_B:bOK s29_T s29_R s29_E=true:=by decide +kernel
def s29_Z:List SD:=[(4294901760,6,[0,1,2,3],false),(168430090,5,[1,3,4],false),(1431633920,4,[1,3,2],false),(13369548,4,[0,4,2],false),(252645135,7,[0,3,1,4],false),(1145324612,4,[3,2,4],false),(3435973836,7,[0,2,3,4],false),(1431655765,6,[3,1,2,4],false),(2863311530,7,[1,2,3,4],false)]
set_option maxHeartbeats 0 in
theorem s29_Z_ok:∀ s∈s29_Z,SP true s29_R s29_T s:=zC (mS (w:=16) s29_B s16_B s16_L (by decide +kernel)) (zC (mS (w:=1) s29_B s14_B s14_L (by decide +kernel)) (zC (mS (w:=16) s29_B s4_B s4_L (by decide +kernel)) (zC (mS (w:=2) s29_B s7_B s7_L (by decide +kernel)) (zC (mS (w:=0) s29_B s18_B s18_L (by decide +kernel)) (zC (mS (w:=2) s29_B s10_B s10_L (by decide +kernel)) (zC (mS (w:=2) s29_B s12_B s12_L (by decide +kernel)) (zC (mS (w:=0) s29_B s28_B s28_L (by decide +kernel)) (zC (mS (w:=1) s29_B s15_B s15_L (by decide +kernel)) (zN)))))))))
def s29_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(2,0,3)]),(1,[]),(1,[(3,1,2)]),(2,[]),(3,[]),(4,[(2,0,1),(3,1,3)]),(5,[]),(4,[(2,0,1)]),(6,[(2,0,2)]),(4,[(0,1,3)]),(7,[]),(0,[]),(6,[(3,2,3)]),(4,[(3,1,3)]),(8,[(3,2,3)]),(8,[]),(4,[]),(6,[])]
def s29_t:Tb:=(s29_C.map (mC true s29_Z),[],[[]],[3,8,9,10,11,12,13,14,15,17,18,19,21,23,24,25],[0,1,2,4,5,6,7,16,20,22,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s29_tp:TP true s29_R s29_T s29_t:=mTP (cG s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM:List Nat:=[8,256,512,1024,2048,4096,8192,16384,32768,131072,262144,524288,2097152,8388608,16777216,33554432]
def s29_QM:List Nat:=[1,2,4,16,32,64,128,65536,1048576,4194304,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s29_C16:=t16 s29_t.cuts
def s29_K16:=t16 (s29_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s29_cfg:DC true s29_R s29_T s29_E s29_t 18 18 65535 16 16 65536 (oL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,65535]) s29_PM s29_QM s29_C16 s29_K16:=mDC s29_B s29_tp (by decide +kernel)
def s29_P:List (List Nat):=[[4,0,1,3,2,8,11,7,9,10,12,13,16,5,18,17],[6,14,15,19,20]]
def s29_d_6:List (List Nat):=[[yT,yA,y0,y2,y4,y5]]
set_option maxHeartbeats 0 in
theorem s29_l_6:LN true s29_T 6 s29_d_6:=lSF (nl:=0) (nx:=[]) (dH s29_P 22 28 [0x1e0244130e12b2b2211010b201e0]) s29_cfg (LN0 true s29_T 5) rfl rfl (by decide +kernel)
def s29_x_6:=t16 s29_d_6
theorem s29_n_6:1=s29_d_6.length:=rfl
def s29_d_7:List (List Nat):=[[yT,y0,y2,y4,y5],[y1,y0,y2,y3z,y4,y5],[yA,y1,y0,y2,y4,y5]]
set_option maxHeartbeats 0 in
theorem s29_l_7:LN true s29_T 7 s29_d_7:=lSF (nl:=1) (nx:=s29_x_6) (dH s29_P 162 56 [0x303b52732e13113207e020e1511027202117011b33030383833020233090230030031130e180eb1100208020e381181e0006101e00033424233aa0e1aa42b0e1,0x421e00e03434e234b63b34311440aab040e161104b0404116001e001]) s29_cfg s29_l_6 s29_n_6 rfl (by decide +kernel)
def s29_x_7:=t16 s29_d_7
theorem s29_n_7:3=s29_d_7.length:=rfl
def s29_d_8:List (List Nat):=[[y1,y0,y2,y4,y5]]
set_option maxHeartbeats 0 in
theorem s29_l_8:LN true s29_T 8 s29_d_8:=lSF (nl:=3) (nx:=s29_x_7) (dH s29_P 40 53 [0x9252e292b79b32929225b1e02b45b45b45652b12b1262b1b866b9]) s29_cfg s29_l_7 s29_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L:Lw true s29_R s29_T 9:=lSr s29_B s29_l_8 (by decide +kernel)

def s30_T:=0x1616161616161616
def s30_R:List Nat:=[0,1,2]
def s30_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s30_B:bOK s30_T s30_R s30_E=true:=by decide +kernel
def s30_Z:List SD:=[]
theorem s30_Z_ok:∀ s∈s30_Z,SP true s30_R s30_T s:=zN
def s30_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s30_t:Tb:=(s30_C.map (mC true s30_Z),[],[[]],[1,2,4],[0,3,5,6,7])
set_option maxHeartbeats 0 in
theorem s30_tp:TP true s30_R s30_T s30_t:=mTP (cG s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM:List Nat:=[2,4,16]
def s30_QM:List Nat:=[1,8,32,64,128]
def s30_C16:=t16 s30_t.cuts
def s30_K16:=t16 (s30_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s30_cfg:DC true s30_R s30_T s30_E s30_t 0 0 31 3 5 32 1057 32767 s30_PM s30_QM s30_C16 s30_K16:=mDC s30_B s30_tp (by decide +kernel)
def s30_P:List (List Nat):=[[2,0,1,5,8,3,4,6,7,9,10,11]]
def s30_d_1:List (List Nat):=[[ya,y2a],[y1p,yh],[y0U,y8]]
set_option maxHeartbeats 0 in
theorem s30_l_1:LN true s30_T 1 s30_d_1:=lSF (nl:=0) (nx:=[]) (dH s30_P 0 0 []) s30_cfg (LN0 true s30_T 0) rfl rfl (by decide +kernel)
def s30_x_1:=t16 s30_d_1
theorem s30_n_1:3=s30_d_1.length:=rfl
def s30_d_2:List (List Nat):=[[y1,y0,y2a],[y3A,y1,y0],[y0t,ya,y2],[y1,y1p,y2],[y1Z,y1,y2],[y03,y0,yh],[y0,y0U,y2],[y20,y0,y2],[y1,yy,y8]]
set_option maxHeartbeats 0 in
theorem s30_l_2:LN true s30_T 2 s30_d_2:=lSF (nl:=3) (nx:=s30_x_1) (dH s30_P 6 6 [1122816]) s30_cfg s30_l_1 s30_n_1 rfl (by decide +kernel)
def s30_x_2:=t16 s30_d_2
theorem s30_n_2:9=s30_d_2.length:=rfl
def s30_d_3:List (List Nat):=[[y0t,y1,y0,y2],[y1,y0,ya,y2],[yD,y1,y0,y2],[yo,y1,y0,y2],[y03,y1,y0,y2],[y1,y0,y2,yh],[yN,y1,y0,y2],[y04,y1,y0,y2],[y1,yy,y0,y2],[y1,y0,y2,y8],[yg,y1,y0,y2],[yR,y1,y0,y2]]
set_option maxHeartbeats 0 in
theorem s30_l_3:LN true s30_T 3 s30_d_3:=lSF (nl:=9) (nx:=s30_x_2) (dH s30_P 12 12 [19792655513668]) s30_cfg s30_l_2 s30_n_2 rfl (by decide +kernel)
def s30_x_3:=t16 s30_d_3
theorem s30_n_3:12=s30_d_3.length:=rfl
def s30_d_4:List (List Nat):=[[y1,y0,y2]]
set_option maxHeartbeats 0 in
theorem s30_l_4:LN true s30_T 4 s30_d_4:=lSF (nl:=12) (nx:=s30_x_3) (dH s30_P 12 13 [317029647424176]) s30_cfg s30_l_3 s30_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L:Lw true s30_R s30_T 5:=lSr s30_B s30_l_4 (by decide +kernel)

def s31_T:=89510408414429502
def s31_R:List Nat:=[0,1,2,3]
def s31_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s31_B:bOK s31_T s31_R s31_E=true:=by decide +kernel
def s31_Z:List SD:=[(3855,4,[0,1,3],false),(13107,4,[0,2,3],false),(255,4,[0,1,2],false),(21845,5,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s31_Z_ok:∀ s∈s31_Z,SP true s31_R s31_T s:=zC (mS (w:=0) s31_B s6_B s6_L (by decide +kernel)) (zC (mS (w:=0) s31_B s6_B s6_L (by decide +kernel)) (zC (mS (w:=0) s31_B s9_B s9_L (by decide +kernel)) (zC (mS (w:=0) s31_B s30_B s30_L (by decide +kernel)) (zN))))
def s31_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(1,0,1)]),(1,[(1,0,1)]),(2,[(1,0,1)]),(3,[]),(3,[(3,0,1)]),(1,[(2,0,1)]),(3,[(3,0,2)]),(3,[(2,0,1)]),(0,[(3,1,0)]),(2,[(1,0,2)]),(3,[(3,1,2)]),(1,[]),(0,[]),(3,[(1,0,1)]),(3,[(1,0,2)]),(2,[]),(3,[(1,1,2)])]
def s31_t:Tb:=(s31_C.map (mC true s31_Z),[],[[]],[1,2,3,4,5,8],[0,6,7,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s31_tp:TP true s31_R s31_T s31_t:=mTP (cG s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM:List Nat:=[2,4,8,16,32,256]
def s31_QM:List Nat:=[1,64,128,512,1024,2048,4096,8192,16384,32768]
def s31_C16:=t16 s31_t.cuts
def s31_K16:=t16 (s31_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s31_cfg:DC true s31_R s31_T s31_E s31_t 17 17 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s31_PM s31_QM s31_C16 s31_K16:=mDC s31_B s31_tp (by decide +kernel)
def s31_P:List (List Nat):=[[0,1,3,2,11,12,17,19,21,9,20,22,23,29,18,24],[26,28,14,15,16,5,8,25,27,13,35,30,33,34,37,4],[6,7,10,31,32,36,38,39]]
def s31_d_2:List (List Nat):=[[yP,yb,y6]]
set_option maxHeartbeats 0 in
theorem s31_l_2:LN true s31_T 2 s31_d_2:=lSF (nl:=0) (nx:=[]) (dH s31_P 1 1 [0]) s31_cfg (LN0 true s31_T 1) rfl rfl (by decide +kernel)
def s31_x_2:=t16 s31_d_2
theorem s31_n_2:1=s31_d_2.length:=rfl
def s31_d_3:List (List Nat):=[[y2,yP,y4,yb],[y06,y2,y4,yb],[yS,ya,y2,yb],[ya,y2,yb,y6],[y06,y0,yP,y4],[y05,y2,yP,y4],[y0,yP,y4,y6],[yx,ya,y2,y4],[y05,y0,y4,y6],[y0,yh,yb,y6],[yp,y0,yh,y4],[y0A,y0,yh,y6],[y1,y8,yb,y6],[y3B,y0,y2,y4]]
set_option maxHeartbeats 0 in
theorem s31_l_3:LN true s31_T 3 s31_d_3:=lSF (nl:=1) (nx:=s31_x_2) (dH s31_P 11 12 [0x6060e0616060]) s31_cfg s31_l_2 s31_n_2 rfl (by decide +kernel)
def s31_x_3:=t16 s31_d_3
theorem s31_n_3:14=s31_d_3.length:=rfl
def s31_d_4:List (List Nat):=[[ya,y2,y4,yb],[y0,ya,y2,yP,y4],[y0,y2,yP,y4],[y06,y0,ya,y2,y4],[y06,y0,y2,y4],[y0,ya,y2,y4,y0g],[yS,y0,ya,y2,y4],[y0,ya,y2,y4,y6],[y0,y2,yh,yP,y4],[y05,y0,y2,yh,y4],[y05,y0,y2,y4],[y0,y2,yh,y4,yb],[y0,yh,y4,y6],[y0,y2,yh,y4,yl],[y0A,y0,y2,yh,y4],[y0,y2,y8,yP,y4],[y1,y2,y8,y4,yb],[y1,y0,y8,y4,y6],[y1,y0,y2,y4,yn],[yH,y1,y0,y2,y4],[y1,y0,y2,yb,y6],[yp,y1,y0,y2,y4],[yx,y1,y0,y2,y4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_4:LN true s31_T 4 s31_d_4:=lSF (nl:=14) (nx:=s31_x_3) (dH s31_P 114 25 [0x6b33732a300110c4080e0101b06108b10e180e020800ba00b3bac51270a1b4b101b0c6101b0b001e0211bb11bcbb16b50bdb1bcb59119b62200c702b600bb1ba,0x26b200b1b211c02ab5b20bdb4]) s31_cfg s31_l_3 s31_n_3 rfl (by decide +kernel)
def s31_x_4:=t16 s31_d_4
theorem s31_n_4:23=s31_d_4.length:=rfl
def s31_d_5:List (List Nat):=[[y0,ya,y2,y4],[y0,y2,yh,y4],[y1,y0,y2,y8,y4],[y1,y0,y2,y4,yb],[y1,y0,y2,y4,y6]]
set_option maxHeartbeats 0 in
theorem s31_l_5:LN true s31_T 5 s31_d_5:=lSF (nl:=23) (nx:=s31_x_4) (dH s31_P 136 53 [0x2e00041001461430b37a803b0b130b4030151101bc71b5bd1b6192e005b20599c0c8944552bec972be2be10410e0c1411c253bfca3b74644b6b72b72b7c14131,0x3e0c3b80bf0cb11b4b9b95b2552b92b9c25c3b81bf1cc0303e000]) s31_cfg s31_l_4 s31_n_4 rfl (by decide +kernel)
def s31_x_5:=t16 s31_d_5
theorem s31_n_5:5=s31_d_5.length:=rfl
def s31_d_6:List (List Nat):=[[y1,y0,y2,y4]]
set_option maxHeartbeats 0 in
theorem s31_l_6:LN true s31_T 6 s31_d_6:=lSF (nl:=5) (nx:=s31_x_5) (dH s31_P 20 25 [0x2262e2b32e447454a4b8585b8]) s31_cfg s31_l_5 s31_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L:Lw true s31_R s31_T 7:=lSr s31_B s31_l_6 (by decide +kernel)

def s32_T:=0xef80ef80ef80ef8
def s32_R:List Nat:=[0,1,2,3]
def s32_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s32_B:bOK s32_T s32_R s32_E=true:=by decide +kernel
def s32_Z:List SD:=[(21845,4,[1,2,3],false),(3855,4,[0,1,3],false),(43690,4,[1,2,3],false),(13107,4,[0,2,3],false),(52428,4,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem s32_Z_ok:∀ s∈s32_Z,SP true s32_R s32_T s:=zC (mS (w:=0) s32_B s1_B s1_L (by decide +kernel)) (zC (mS (w:=0) s32_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=1) s32_B s9_B s9_L (by decide +kernel)) (zC (mS (w:=0) s32_B s1_B s1_L (by decide +kernel)) (zC (mS (w:=2) s32_B s9_B s9_L (by decide +kernel)) (zN)))))
def s32_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[(1,0,1)]),(4,[(1,0,1)]),(3,[(2,0,1)]),(4,[(2,0,1)]),(4,[]),(0,[(1,0,1)]),(2,[(1,0,1)]),(3,[]),(0,[(2,0,1)]),(2,[(2,0,1)])]
def s32_t:Tb:=(s32_C.map (mC true s32_Z),[],[[]],[3,4,5,6,7,9,10,11],[0,1,2,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s32_tp:TP true s32_R s32_T s32_t:=mTP (cG s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM:List Nat:=[8,16,32,64,128,512,1024,2048]
def s32_QM:List Nat:=[1,2,4,256,4096,8192,16384,32768]
def s32_C16:=t16 s32_t.cuts
def s32_K16:=t16 (s32_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s32_cfg:DC true s32_R s32_T s32_E s32_t 13 13 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) s32_PM s32_QM s32_C16 s32_K16:=mDC s32_B s32_tp (by decide +kernel)
def s32_P:List (List Nat):=[[1,0,2,3,4,7,10,13,5,6,8,9,11,12,14,15],[16,17,18]]
def s32_d_4:List (List Nat):=[[yk,y1,y0,y4,y6]]
set_option maxHeartbeats 0 in
theorem s32_l_4:LN true s32_T 4 s32_d_4:=lSF (nl:=0) (nx:=[]) (dH s32_P 1 1 [1]) s32_cfg (LN0 true s32_T 3) rfl rfl (by decide +kernel)
def s32_x_4:=t16 s32_d_4
theorem s32_n_4:1=s32_d_4.length:=rfl
def s32_d_5:List (List Nat):=[[y0,y2,yh,y4],[yN,y0,y2,y4],[y1,y2,y8,y4],[yg,y1,y2,y4],[y1,y0,y2,y4,y6],[yk,y1,y0,y2,y4]]
set_option maxHeartbeats 0 in
theorem s32_l_5:LN true s32_T 5 s32_d_5:=lSF (nl:=1) (nx:=s32_x_4) (dH s32_P 94 114 [0xe32e134341e00e12e11e301e10e389890e75445ab0ab00050e15454363605036360e3b1b2b1b20e312120034340e0707001221344370e5700]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_x_5:=t16 s32_d_5
theorem s32_n_5:6=s32_d_5.length:=rfl
def s32_d_6:List (List Nat):=[[y1,y0,y2,y4]]
set_option maxHeartbeats 0 in
theorem s32_l_6:LN true s32_T 6 s32_d_6:=lSF (nl:=6) (nx:=s32_x_5) (dH s32_P 28 33 [0x12121271b30121205b46b5065650b60b7]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L:Lw true s32_R s32_T 7:=lSr s32_B s32_l_6 (by decide +kernel)

def s33_T:=0x36c036c036c036c
def s33_R:List Nat:=[0,1,2,3]
def s33_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s33_B:bOK s33_T s33_R s33_E=true:=by decide +kernel
def s33_Z:List SD:=[(255,4,[1,0,2],false),(61680,4,[0,1,3],false),(21845,4,[1,2,3],false),(43690,5,[1,2,3],false),(13107,4,[0,3,2],false),(50115,4,[3,0,1],false)]
set_option maxHeartbeats 0 in
theorem s33_Z_ok:∀ s∈s33_Z,SP true s33_R s33_T s:=zC (mS (w:=0) s33_B s8_B s8_L (by decide +kernel)) (zC (mS (w:=4) s33_B s4_B s4_L (by decide +kernel)) (zC (mS (w:=0) s33_B s10_B s10_L (by decide +kernel)) (zC (mS (w:=1) s33_B s30_B s30_L (by decide +kernel)) (zC (mS (w:=0) s33_B s1_B s1_L (by decide +kernel)) (zC (mEq (src:=1) (dst:=2) s33_B s10_B s10_L (by decide +kernel)) (zN))))))
def s33_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,1,2)]),(1,[(1,0,2),(1,1,2)]),(1,[(1,0,2)]),(2,[]),(2,[(3,0,1)]),(1,[(1,1,2)]),(1,[(2,0,2)]),(0,[(3,1,2)]),(3,[]),(1,[]),(4,[(0,0,2)]),(4,[(2,0,1)]),(0,[]),(5,[]),(3,[(3,0,1)]),(3,[(1,0,2)]),(3,[(2,1,2)]),(4,[])]
def s33_t:Tb:=(s33_C.map (mC true s33_Z),[],[[]],[2,3,5,6,8,9],[0,1,4,7,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s33_tp:TP true s33_R s33_T s33_t:=mTP (cG s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM:List Nat:=[4,8,32,64,256,512]
def s33_QM:List Nat:=[1,2,16,128,1024,2048,4096,8192,16384,32768]
def s33_C16:=t16 s33_t.cuts
def s33_K16:=t16 (s33_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s33_cfg:DC true s33_R s33_T s33_E s33_t 18 18 1023 6 10 1024 0x4010040100401 0xfffffffffffffff s33_PM s33_QM s33_C16 s33_K16:=mDC s33_B s33_tp (by decide +kernel)
def s33_P:List (List Nat):=[[0,3,2,8,9,4,10,12,18,19,20,6,21,5,22,13],[7,11,24,17,1,23,14,15,25,26,16,27]]
def s33_d_2:List (List Nat):=[[y0,y0C,y0Y]]
set_option maxHeartbeats 0 in
theorem s33_l_2:LN true s33_T 2 s33_d_2:=lSF (nl:=0) (nx:=[]) (dH s33_P 1 1 [0]) s33_cfg (LN0 true s33_T 1) rfl rfl (by decide +kernel)
def s33_x_2:=t16 s33_d_2
theorem s33_n_2:1=s33_d_2.length:=rfl
def s33_d_3:List (List Nat):=[[yR,y0,y4,y0Y],[y0,y2,y0Y,yb],[y03,y0,y0C,y4],[yT,y0,y2,y2b]]
set_option maxHeartbeats 0 in
theorem s33_l_3:LN true s33_T 3 s33_d_3:=lSF (nl:=1) (nx:=s33_x_2) (dH s33_P 5 6 [759936]) s33_cfg s33_l_2 s33_n_2 rfl (by decide +kernel)
def s33_x_3:=t16 s33_d_3
theorem s33_n_3:4=s33_d_3.length:=rfl
def s33_d_4:List (List Nat):=[[y0,y2,y4,y0Y],[yR,y03,y0,y4],[y03,y0,y2,y4,yb],[y0,y3C,y2,y4],[yT,yR,y0,y2,y4],[y1,y0,y2,y4,y2b],[yI,yR,y1,y0,y4],[y1,y0,y0C,y2,y4],[y3D,yI,y0,y2,y4],[y1,y0,y0V,y2,y4]]
set_option maxHeartbeats 0 in
theorem s33_l_4:LN true s33_T 4 s33_d_4:=lSF (nl:=4) (nx:=s33_x_3) (dH s33_P 47 56 [0x2890e120e1200155220055859b2a210b02b0b55b10b1050a02b52013]) s33_cfg s33_l_3 s33_n_3 rfl (by decide +kernel)
def s33_x_4:=t16 s33_d_4
theorem s33_n_4:10=s33_d_4.length:=rfl
def s33_d_5:List (List Nat):=[[y03,y0,y2,y4],[yT,y0,y2,y4],[yR,y1,y0,y2,y4],[y1,y0,y2,y4,yb],[yI,y1,y0,y2,y4]]
set_option maxHeartbeats 0 in
theorem s33_l_5:LN true s33_T 5 s33_d_5:=lSF (nl:=10) (nx:=s33_x_4) (dH s33_P 114 12 [0x1e330181104242490a60e024001e6b1113b6b0b0b307b600b070133122640bab4054954bbb362424b7abc771313b2b26060e0bd2b4266be113bf3316c0b46002,39889319428640]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
def s33_x_5:=t16 s33_d_5
theorem s33_n_5:5=s33_d_5.length:=rfl
def s33_d_6:List (List Nat):=[[y1,y0,y2,y4]]
set_option maxHeartbeats 0 in
theorem s33_l_6:LN true s33_T 6 s33_d_6:=lSF (nl:=5) (nx:=s33_x_5) (dH s33_P 28 32 [0x1313183133133193b844a7b1b8774b34]) s33_cfg s33_l_5 s33_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_L:Lw true s33_R s33_T 7:=lSr s33_B s33_l_6 (by decide +kernel)

def s34_T:=0x3ec03ec03ec03ec
def s34_R:List Nat:=[0,1,2,3]
def s34_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s34_B:bOK s34_T s34_R s34_E=true:=by decide +kernel
def s34_Z:List SD:=[(21845,4,[1,2,3],false),(43690,4,[1,2,3],false),(13107,4,[0,3,2],false)]
set_option maxHeartbeats 0 in
theorem s34_Z_ok:∀ s∈s34_Z,SP true s34_R s34_T s:=zC (mS (w:=0) s34_B s10_B s10_L (by decide +kernel)) (zC (mS (w:=1) s34_B s6_B s6_L (by decide +kernel)) (zC (mS (w:=0) s34_B s1_B s1_L (by decide +kernel)) (zN)))
def s34_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(0,1,2),(1,0,3)]),(1,[]),(0,[]),(0,[(0,1,2)]),(2,[]),(0,[(3,1,2)])]
def s34_t:Tb:=(s34_C.map (mC true s34_Z),[],[[]],[2,3,5,6,7,8,9],[0,1,4,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s34_tp:TP true s34_R s34_T s34_t:=mTP (cG s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM:List Nat:=[4,8,32,64,128,256,512]
def s34_QM:List Nat:=[1,2,16,1024,2048,4096,8192,16384,32768]
def s34_C16:=t16 s34_t.cuts
def s34_K16:=t16 (s34_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s34_cfg:DC true s34_R s34_T s34_E s34_t 6 6 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) s34_PM s34_QM s34_C16 s34_K16:=mDC s34_B s34_tp (by decide +kernel)
def s34_P:List (List Nat):=[[1,4,2,6,0,3,5,7,8,9]]
def s34_d_3:List (List Nat):=[[y1,y2,y1W,y4]]
set_option maxHeartbeats 0 in
theorem s34_l_3:LN true s34_T 3 s34_d_3:=lSF (nl:=0) (nx:=[]) (dH s34_P 1 1 [4]) s34_cfg (LN0 true s34_T 2) rfl rfl (by decide +kernel)
def s34_x_3:=t16 s34_d_3
theorem s34_n_3:1=s34_d_3.length:=rfl
def s34_d_4:List (List Nat):=[[y1,y0,y09,y2,y4],[y1,y0,y2,y4,y6],[yI,y1,y0,y2,y4],[yk,y1,y0,y2,y4]]
set_option maxHeartbeats 0 in
theorem s34_l_4:LN true s34_T 4 s34_d_4:=lSF (nl:=1) (nx:=s34_x_3) (dH s34_P 12 12 [2555807662118]) s34_cfg s34_l_3 s34_n_3 rfl (by decide +kernel)
def s34_x_4:=t16 s34_d_4
theorem s34_n_4:4=s34_d_4.length:=rfl
def s34_d_5:List (List Nat):=[[y1,y0,y2,y4]]
set_option maxHeartbeats 0 in
theorem s34_l_5:LN true s34_T 5 s34_d_5:=lSF (nl:=4) (nx:=s34_x_4) (dH s34_P 16 19 [0xe120020e5201e73789]) s34_cfg s34_l_4 s34_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_L:Lw true s34_R s34_T 6:=lSr s34_B s34_l_5 (by decide +kernel)

def s35_T:=0xf37e8000f37e8
def s35_R:List Nat:=[0,1,2,3,4]
def s35_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s35_B:bOK s35_T s35_R s35_E=true:=by decide +kernel
def s35_Z:List SD:=[(3342387,4,[0,4,2],false),(3435973836,7,[0,2,4,3],false),(3855,4,[3,0,1],false),(61680,4,[0,1,3],false),(2863311530,7,[1,2,3,4],false),(21845,4,[3,1,2],false),(202116108,4,[0,4,3],false),(286331153,4,[3,2,4],false),(255,4,[0,1,2],false),(16711935,7,[0,1,4,2],false),(65535,7,[0,2,3,1],false),(13369548,4,[0,2,4],false),(572662306,4,[2,3,4],false),(1145324612,5,[2,3,4],false),(1347440720,4,[1,3,4],false),(43690,4,[2,1,3],false),(1431655765,7,[1,3,2,4],false),(858993459,6,[0,3,2,4],false),(52428,4,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem s35_Z_ok:∀ s∈s35_Z,SP true s35_R s35_T s:=zC (mS (w:=0) s35_B s1_B s1_L (by decide +kernel)) (zC (mS (w:=2) s35_B s31_B s31_L (by decide +kernel)) (zC (mS (w:=0) s35_B s8_B s8_L (by decide +kernel)) (zC (mS (w:=4) s35_B s9_B s9_L (by decide +kernel)) (zC (mS (w:=1) s35_B s13_B s13_L (by decide +kernel)) (zC (mS (w:=0) s35_B s8_B s8_L (by decide +kernel)) (zC (mS (w:=2) s35_B s6_B s6_L (by decide +kernel)) (zC (mS (w:=0) s35_B s10_B s10_L (by decide +kernel)) (zC (mS (w:=0) s35_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=0) s35_B s32_B s32_L (by decide +kernel)) (zC (mS (w:=0) s35_B s27_B s27_L (by decide +kernel)) (zC (mS (w:=2) s35_B s9_B s9_L (by decide +kernel)) (zC (mS (w:=1) s35_B s6_B s6_L (by decide +kernel)) (zC (mS (w:=2) s35_B s30_B s30_L (by decide +kernel)) (zC (mS (w:=4) s35_B s4_B s4_L (by decide +kernel)) (zC (mS (w:=1) s35_B s9_B s9_L (by decide +kernel)) (zC (mS (w:=0) s35_B s33_B s33_L (by decide +kernel)) (zC (mS (w:=0) s35_B s34_B s34_L (by decide +kernel)) (zC (mS (w:=2) s35_B s6_B s6_L (by decide +kernel)) (zN)))))))))))))))))))
def s35_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[(2,0,1)]),(1,[(2,0,2),(1,4,1),(1,1,3)]),(0,[(1,0,1)]),(2,[]),(0,[]),(1,[(1,1,2),(1,1,3),(1,3,2)]),(3,[]),(4,[]),(4,[(0,0,1),(1,4,2)]),(4,[(0,0,1)]),(5,[]),(4,[(1,1,2)]),(4,[(0,0,1),(1,1,2)]),(4,[(2,0,1),(1,4,2)]),(4,[(2,0,1),(1,4,3)]),(6,[(1,0,1)]),(4,[(2,0,1),(2,1,2)]),(7,[]),(7,[(1,1,0)]),(6,[(2,0,1)]),(1,[(1,1,2),(1,1,3)]),(1,[(1,1,2),(1,3,2)]),(4,[(1,1,2),(1,2,3)]),(1,[(1,1,3),(1,3,2)]),(8,[]),(4,[(2,0,3),(1,4,1),(2,5,2)]),(4,[(2,0,3),(3,4,1),(1,5,2)]),(9,[(1,1,2)]),(1,[(1,0,2)]),(10,[]),(4,[(2,0,1)]),(11,[(1,0,2)]),(10,[(2,3,2)]),(9,[(1,0,2)]),(4,[(2,0,2)]),(12,[]),(4,[(2,1,2)]),(13,[]),(9,[(2,0,2)]),(13,[(1,0,1)]),(14,[]),(15,[]),(13,[(2,0,1)]),(16,[(2,2,1)]),(1,[(1,1,3)]),(16,[(0,0,2),(1,4,3)]),(17,[]),(1,[(3,1,3)]),(9,[(3,1,3)]),(6,[]),(4,[(1,2,3)]),(16,[(1,1,3)]),(1,[(1,3,2)]),(9,[(1,1,3)]),(11,[]),(9,[(1,3,2)]),(9,[(2,3,2)]),(4,[(1,0,3),(1,1,2)]),(4,[(1,0,3),(2,1,2)]),(10,[(1,3,2)]),(18,[]),(4,[(2,0,3),(1,1,2)]),(4,[(2,0,3),(2,1,2)]),(16,[(2,0,3)]),(4,[(2,0,3)]),(16,[(2,0,3),(1,2,1)]),(16,[(2,0,3),(2,2,1)]),(4,[(1,1,2),(2,1,3)]),(16,[(1,2,1),(1,1,3)]),(4,[(1,1,2),(2,4,3)]),(16,[(2,2,1),(1,4,3)]),(4,[(2,1,2),(1,4,3)]),(4,[(2,1,2),(1,1,3)]),(4,[(1,1,3),(3,2,4)]),(16,[(2,2,3),(1,4,1)]),(4,[(2,1,3),(1,4,2)]),(4,[(1,1,2),(1,4,3)]),(1,[(1,3,2),(1,1,4)]),(4,[(1,2,3),(2,1,4)]),(16,[(1,1,3),(2,2,4)]),(16,[]),(1,[]),(9,[]),(4,[(1,0,3)]),(9,[(2,1,2)]),(4,[(1,1,3)]),(1,[(1,1,2)]),(16,[(2,2,3)]),(4,[(2,1,3)])]
def s35_t:Tb:=(s35_C.map (mC true s35_Z),[],[[]],[3,5,6,7,8,9,10,12,13,16,17,18,19],[0,1,2,4,11,14,15,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s35_tp:TP true s35_R s35_T s35_t:=mTP (cG s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM:List Nat:=[8,32,64,128,256,512,1024,4096,8192,65536,131072,262144,524288]
def s35_QM:List Nat:=[1,2,4,16,2048,16384,32768,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s35_C16:=t16 s35_t.cuts
def s35_K16:=t16 (s35_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s35_cfg:DC true s35_R s35_T s35_E s35_t 89 89 524287 13 19 524288 (oL [0x200004000080001,0x40000800010000,0x8000100002000,281475513582592]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,127]) s35_PM s35_QM s35_C16 s35_K16:=mDC s35_B s35_tp (by decide +kernel)
def s35_P:List (List Nat):=[[3,6,4,0,24,2,29,17,7,27,28,10,40,46,49,15],[37,32,20,35,11,82,1,81,55,56,9,16,31,38,44,59],[22,34,36,8,33,80,39,13,14,89,90,41,43,50,51,63],[64,12,21,25,91,94,97,101,19,92,93,30,96,98,99,104],[52,60,18,23,26,95,100,102,103,61,62,113,128,138,42,107],[108,109,111,112,83,84,132,135,85,45,48,105,106,54,110,65],[66,68,69,73,114,115,116,120,121,125,126,129,130,131,136,137],[87,88,5,47,53,57,58,67,70,71,72,74,75,76,77,78],[79,117,118,119,122,123,124,127,133,134,86,139,140,141,142,143],[144,145]]
def s35_d_5:List (List Nat):=[[y2c,y0,y4,y6,y5],[y1,y0,y6,y0Z,yQ]]
set_option maxHeartbeats 0 in
theorem s35_l_5:LN true s35_T 5 s35_d_5:=lSF (nl:=0) (nx:=[]) (dH s35_P 19 26 [0x3bb53e0bb330032f370e210e03]) s35_cfg (LN0 true s35_T 4) rfl rfl (by decide +kernel)
def s35_x_5:=t16 s35_d_5
theorem s35_n_5:2=s35_d_5.length:=rfl
def s35_d_6:List (List Nat):=[[y0,y2,y4,y10,y5,yd],[y3E,y0,y2,y4,y5],[yy,y0,y4,y6,y5,yd],[y0,y2,y4,y0w,y5,yd],[y0,y2,y4,y2d,yd],[yI,yg,y0,y4,y5,yd],[y2c,y0,y2,y4,y5],[yW,y0,y2,y4,y10,y5],[yW,yy,y0,y4,y6,y5],[yW,y0,y2,y4,y0w,y5],[yW,yI,yg,y0,y4,y5],[y1,y0,y2,y10,y5,yQ],[y1,y0,y2,y4,y5,y2e],[y1,y0,y4,y6,y5,y0Z],[y1,y0,y2,y4,y0Z,yQ],[y1,yy,y0,y6,y5,yQ],[y1,y0,y2,y4,y5,yQ,y2e],[y1,y0,y2,y4,y5,yQ,y3F],[y2f,y1,y0,y2,y4,y5],[y1,y0,y2,y4,y2g,y5],[y01,y2f,y1,y2,y4,y5],[y01,y1,y2,y4,y2g,y5],[y11,y1,y0,y2,y6,y5,yQ],[y11,y1,y0,y2,y4,y5,y1x],[y11,y1y,y1,y0,y2,y4,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_6:LN true s35_T 6 s35_d_6:=lSF (nl:=2) (nx:=s35_x_5) (dH s35_P 529 26 [0x5e305505005e0055050585c83c85c8bf50e15b0b050e2550505e20050050050e150505e21055b9b95e1055d65005d613d65e315155105e1150585b03cc501500,0x5e2115005cd5cd5110b4501010cd101151515cd5cd1e051b005e0050c05e20b455b45053c037bbbb730e0bb377330e23bbbb3bbbb3e2bb030bb30ce0030e1303,0x37b03c853e3033030bb3e0033030f073ce3e0f07d653e2103e003300337b03cc53e313133bb03e1130dd3c0503e003e203030e1330e13030300303300b08b08,0x3bb3bb00bb0e0332b700b90b900303023030e020cf00330101332d70e33302cf0e13030e333c50c5002f080e020100cf0e040e010033033133b088b03bbbb3,0x2331201101d81133121211f090f092b08b080033223bb3bb0e3330e73030332e01b0d8d8b002331201101d81e02113322323220f090f092b0d8b0d80e3330e7,0x101094103bb303d7313bb10d73]) s35_cfg s35_l_5 s35_n_5 rfl (by decide +kernel)
def s35_x_6:=t16 s35_d_6
theorem s35_n_6:25=s35_d_6.length:=rfl
def s35_d_7:List (List Nat):=[[yy,y0,y2,y4,y5,yd],[yg,y0,y2,y4,y5,yd],[yf,y0,y2,y4,y5,yd],[y0,y2,y4,y6,y5,yd],[yI,y0,y2,y4,y5,yd],[yW,yy,y0,y2,y4,y5],[yW,yg,y0,y2,y4,y5],[yW,yf,y0,y2,y4,y5],[yW,y0,y2,y4,y6,y5],[yW,yI,y0,y2,y4,y5],[y1,y0,y2,y4,y10,y5],[y1,y0,y2,y4,y5,y0Z],[y1,yy,y0,y2,y4,y6,y5],[y1,yy,y0,y4,y6,y5],[yI,y1,yy,y0,y4,y5],[y1,yy,y0,y2,y4,y5,yQ],[y1,y0,y2,y4,y0w,y5],[y1,y0,y2,y4,y5,y2d],[yg,y1,y0,y4,y6,y5],[yI,yg,y1,y0,y4,y5],[yg,y1,y0,y2,y4,y5,yQ],[y1,y0,y2,yB,y4,y5],[y1,y0,y3G,y2,y4,y5],[y1,y0,y2,y4,y5,y3H],[yf,y1,y0,y2,y4,y5,yz],[yU,yf,y1,y0,y2,y4,y5],[y1,y2,y4,y6,y5,y0X],[yI,y1,y2,y4,y5,y0X],[y1,y0,y2,y2h,y4,y5],[y1,y0,y2i,y2,y4,y5],[y1,y0,y2,y4,y2j,y5],[y01,y1,y0,y2,y4,y6,y5],[y01,yI,y1,y0,y2,y4,y5],[y01,y1,y2,y2h,y4,y5],[y01,y1,y2i,y2,y4,y5],[y01,y1,y2,y4,y2j,y5],[y01,y1,y2,y4,y6,y5],[y01,yI,y1,y2,y4,y5],[y1,yi,y0,y2,y4,y6,y5],[yI,y1,y0,y2,y6,y5],[y1,y0,y4,y6,y5,yz],[yU,y1,y0,y4,y6,y5],[y1,y0,y2,y6,y5,yQ],[y1,y0,y2,y4,y5,y1x],[y3I,y1,y0,y2,y4,y5],[y1,y0,y2,y4,y5,y3J],[y1y,y1,y0,y2,y4,y5],[yI,y1,y0,y4,y5,yz],[yU,yI,y1,y0,y4,y5],[yU,y1,y0,y2,y4,yz],[y0D,y1,y0,y2,y4,y5],[y1,y0,y2,y4,y3K,y5],[y11,y1,y0,y2,y4,y5,yQ],[y1,y0,y3L,y2,y4,y5],[y1,y0,y2,y4,y5,yQ,y1x],[y1y,y1,y0,y2,y4,y5,yQ],[y29,y1,y0,y2,y4,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_7:LN true s35_T 7 s35_d_7:=lSF (nl:=25) (nx:=s35_x_6) (dH s35_P 3280 82 [0x5010e0505ce505450e050e050e08850e0bfcf0a050e05e2005005bfc85bfbf50d90050e6bf50505c85bf00bf5001e0515de5154501e0df5101065118511b0501,0x10a05e2115105cc5b45110da50e2f00101151505cc5f0011754450c1151c105aa50c1b65b6405b0c1858c1b05a5a545a5a45aa5b645a5a5c9c954b6b64c6e154,0x545c95c97e00d91e004c9c941b81e2a01e10b9e1004001e20010100110b910e11e10b9e1001e1001b01e081e1b90e0a0e0b80e210e880e0b00e1da04b4c9b40e,0x3c7b4c0b40e340e5c00e44c0c0c900c730070f0a0b00b53037e130e137730bf03010e0303f01303430e030e17030e03e20030030db0030e1303031171b031377,0x3011037731713001e0313f0231343011310030110703e2113103110f0330e131303b07e0b03737737e1377377a3773071317037b5307b637703737373737437b,0x63773c2c234b6b643434cbe101e00b14c2c241b01e2b11b910db1e004c2c24171e2b501e10e04001e2001010e21e10e01e10e2d00b000b1ddddf1300d10e04c2,0xc240c70e1b50e070e210e9f0304ddc2dd0e940e732230c870322332282b0320c8ce7f01032303233233232323232c3320302003302100320e130032f0b320302,0xdc32002f1e77f1e20e12b8720e68080b00b50e52e10e220b20e1b709020e2f0c0ef10f0d0e3dc020e3b90b9cb0b102b10110711c80e020e020201f380e120302,0x32320e030e03e00e932b92b9223232e0b133223f0711d60d6d9f07db0322323e02e0f1f30f0c3203e22232232c3320e132f043200110e230e09003030020030,0xe020e130c00c7003032e0b3332230e3302303033023003003e20030030300c50d2b00d302f05007c87c8020e12f0b00240e0f0d0e0430e0f20dc30e04420e232,0x3202f040e33030e03e0223b411cc322332282b0321ccde7f02132323233233232303232b3322321232302120321e13223232302b332202cdb4201102cd7201cd,0x1df1101e181b0110012002e10211221b20221b7190e3110b32001001001100110120221b322112e032b93223223232332232e032219321322322332231e73e22,0xe0322132132e113213221e12b320c00b13220232120e132c0322300323e0232b3320322332230c0dab1f0303e22b332032302c52b000212e1012032e0f21b332,0xe044117cc7cc02201232321212201013030e03327721e2b01e282b8721e3221221221122102e2112112e11e0f3921e1201e0a22101e2021212b4b420e080b00e,0x32b8720e61020e3202e10e9a0e020e7f1f0e827727b87b829727b6b67b647b0c187b0b882c12c1242e04229922b6b24229b7992244029924b6b64f220c11c10f,0x221249249209b722992e0b0d0d0b0440110b7b70b6b60300c111312c100b6b67c67c64b7b74b6b63b73b7bdbdb64b34e03bd3bdb6b30301c110c101327c6c673,0xb7b73443beb33b3b6b0d0d0b0440110b4b40b6b60b6b64b4b44b6b6beb34b3b6401e00f3a49941b01e2d001e10cbb7b7cb004001e20010100c310110e11e104b,0x7b79001e1001c31e0b71e1c30e0d00e0b00e210e8b70e0b300f3b0e049940e3f13b4b4f130e340e8b30e14b4b4900b3277201e00b81b01b51e28182b87201e10,0x20122002216110e22e10112102e00102001010221e0f1422001e10e01202b2b4b4b320e080b00e1b80e02b8720e61002060e42002e10e9f150e020ef4032237,0xb87b8322332282b0327b8c47c443232322332323226323032232c43223223302120324c4c4432232c4322302b732202b92cb00302132202e132e01132e01f062,0x12c3c321f0eb011b811302132202e132e01132e01a021c3200303e0110012011030020f063020e02c02b10030e030202e200b80b003002a0e13233020e12b3b3,0x2f0f0e030e030202e1020b3003003002727020220e22e11b2101e00b81b01d41e2b81d52b87201e102e00102001010221e0f1622001e10e01202b2727f06010e,0x3202e10b20e1b80b00e1b80e02b8720e9f230e020ef4032323232322323232e1c47b87b83223322b82b0327b8c47c443223302120324c4c4432232c4322302a3,0x2202f0e2f240212202e311221f061c3101e00f0e2f0ef2421b01e2b801e10e02002e2001010e211210e01e10e2f0602002f0f2f250e1202e10b30e1b80e0b00e,0x210e7f0f0e02f0ff2520e920e72b9cb22b11b1711b8112230213220220221b701203132e21132e0122313e01121121e10ea180e3b1b4b4b10010e01e10e7101e,0x10e510e7b1b7b7b14b1b141e101e1001e00b94b7bdb71e101e10021120e21e100201120e0101e00e01091120e0110110b91021012002100121e0011b1b3b1f3c,0x4beb141e101e104b3be41e101e10e21e10e01100f26c5f08c501e00c51e101e104c5f26c50f041e001e101e104f08f17f081e0001010e04100110101e0001146,0x10e1119b1e101104b1b1401e101b01e2801104bdbd401e10121e021b701010e11e00110e11e1b01e081e021e0b712001e020012110e11e0b1f27b1f2701104be,0xb1401e1001104bebe401e10010100100101be101f3db3b3f3e0e14bdbd40e680b00e34b3bd40e6b7020ef60bd0e31020e580e0b00e0b70e020e210e0b3b4b4b3,0xe14bebe40e74b4b3b40efc010e6b1b3b1f3f4bdb140e5c00e04b3bd40e720e620e590e3c00e520e420ea10e5b3b4b4b34bebe40e34b4b3b40efa08b1b4b4b10,0xe1b1e10e5b3b4b3b40e310ea80e0b00e0b70e020e710e5b1f28b1f280e14bdb140e74bdbd40ef40f40b3b3f4101104bebe41b01e2801e1001104b3be4121e021,0xb701e10e01001001100120e51e10e01e1002c52b022012022c42492d7b7447b874224232e144f1724f18f10432342433b3b4b4b30e08080b00b50e34e10e6b70,0x20e34b44b40ea460e120e840eb114f42b14b011c5114f43f184212d71104401e3040e31411be0e1c50b00d7020e01100bd011004f44f454004b4f10b40e44400,0x40e141e081e0b0121b71e021e12140e31e0200b1e101104e101e1001104e101e100110410010100110]) s35_cfg s35_l_6 s35_n_6 rfl (by decide +kernel)
def s35_x_7:=t16 s35_d_7
theorem s35_n_7:57=s35_d_7.length:=rfl
def s35_d_8:List (List Nat):=[[y0,y2,y4,y5,yd],[yW,y0,y2,y4,y5],[y1,yy,y0,y2,y4,y5],[yg,y1,y0,y2,y4,y5],[yf,y1,y0,y2,y4,y5],[y1,y2,y4,y5,y0X],[y01,y1,y0,y2,y4,y5],[y01,y1,y2,y4,y5],[y1,y0,y2,y4,y6,y5],[yI,y1,y0,y2,y4,y5],[y1,y0,y2,y4,y5,yz],[yU,y1,y0,y2,y4,y5],[y1,y0,y2,y4,y5,yQ]]
set_option maxHeartbeats 0 in
theorem s35_l_8:LN true s35_T 8 s35_d_8:=lSF (nl:=57) (nx:=s35_x_7) (dH s35_P 831 20 [0xceacfac9ad9a6a6e0a8e1c9dedfc96e18e16e18e268b5e2cab5cab5cab5c28e0dab5f0ab5c2b5f01b56e3c2dbf02c26e50b5bf8b287b5b2ca082b2bf7bc20bf7,0x2bf720bfce7da02b2b20aa092f030b229060f0b0b206aabc2b20a2e10abc2b200dcf0c0f0d20e2f04202b578287b52b2b21aa292f202b229261f212b2162772,0x711f002f00721f00cf7f0a12b21ae0bc2e2abc2b2121f14b3f1521e12f16212b578287b52992b2b2f232b2b2f172aa26b2f182b2b6627727c67c62c6727c6d97,0xf01b62a2a292a2a92abc2b2a2baba2b6f10f29b62ba2b6b5f19b5f199f19b596e3b5aab59f2af2b96e1bcaabc96969a9bc66bc2b578287b52662b2b2f462b2b2,0xf47292f482b229ae02b27d57d42b27b87b82b8727667662b2abc2b2abc2b22bc2b22bc26aa6bcaa62f2cf2d26e12626b2d5b2d4b2f49b2f4ab2f4bb2f1a6bc6d,0x4d5d4d5d4d5d4d56e3f1af2ef2ff1a6e5b1b9b1b9b11b91b9b99b9b1b9b1b5181b5b981b9deb1db1dcf0c11f14c39c3ba9f4cb21a1b2c3a1c3f2af2cf2e19ba9,0xbaf111919911f301f311babaf111baf329ba1161f1b1f4d160b5c7808d1b50b2b3a0ab3b2099baf11ba060f4e0f1c06d1c7d1c70c7c7d10c79c7d190c7dfd1f0,0x200f0db3b3f1509b3ba90b3f2bf2df2f009baf119ba900f330f3400ba90b1f1db1f1d0110b1f1db1bd06e100b5181b5080110bdf4ff10bd06e100b21a1b20a01,0xf300f3310660f12060660660091f1b190f5006f120b518081b50b21a0a1b2066091f510f1c190f126f35b3b3f360110bef36f35be06e100110beb3f29b306e10,0x1f310f341060f120660660d3d2d3d2d3d2d3d24d2d3446e144b5d28d3b548f04f05f16f054f05ba446e144b2f05af52b24a4baf32ba4ba46644f53f54f1bf55,0xf1c4f564964946466499]) s35_cfg s35_l_7 s35_n_7 rfl (by decide +kernel)
def s35_x_8:=t16 s35_d_8
theorem s35_n_8:13=s35_d_8.length:=rfl
def s35_d_9:List (List Nat):=[[y1,y0,y2,y4,y5]]
set_option maxHeartbeats 0 in
theorem s35_l_9:LN true s35_T 9 s35_d_9:=lSF (nl:=13) (nx:=s35_x_8) (dH s35_P 44 78 [0xca8ca8ca8ca8ca8ca868cecacf8d9bcdebcbabcdfbc6bcdaf0af016badbf02ba6f03f0b66dcba6]) s35_cfg s35_l_8 s35_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_L:Lw true s35_R s35_T 10:=lSr s35_B s35_l_9 (by decide +kernel)

def s36_T:=8876254293887208
def s36_R:List Nat:=[0,1,2,3,4]
def s36_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,5,13),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s36_B:bOK s36_T s36_R s36_E=true:=by decide +kernel
def s36_Z:List SD:=[(1145324612,4,[2,4,3],false),(2863311530,6,[1,2,3,4],false),(1347440720,4,[1,4,3],false),(16711935,7,[0,1,4,2],false),(61680,4,[0,1,3],false),(3435973836,6,[0,2,3,4],false),(3342387,4,[4,0,2],false),(808464432,4,[0,4,3],false),(4042322160,7,[0,1,3,4],false)]
set_option maxHeartbeats 0 in
theorem s36_Z_ok:∀ s∈s36_Z,SP true s36_R s36_T s:=zC (mS (w:=2) s36_B s4_B s4_L (by decide +kernel)) (zC (mS (w:=1) s36_B s16_B s16_L (by decide +kernel)) (zC (mS (w:=4) s36_B s4_B s4_L (by decide +kernel)) (zC (mS (w:=0) s36_B s27_B s27_L (by decide +kernel)) (zC (mS (w:=4) s36_B s7_B s7_L (by decide +kernel)) (zC (mS (w:=2) s36_B s16_B s16_L (by decide +kernel)) (zC (mS (w:=0) s36_B s8_B s8_L (by decide +kernel)) (zC (mS (w:=4) s36_B s4_B s4_L (by decide +kernel)) (zC (mS (w:=4) s36_B s19_B s19_L (by decide +kernel)) (zN)))))))))
def s36_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[(1,0,3)]),(2,[]),(3,[(0,0,1),(1,4,2)]),(3,[(0,0,2),(3,4,1)]),(3,[(0,1,2),(2,0,4)]),(3,[(0,0,1)]),(4,[]),(1,[]),(5,[]),(3,[(0,0,2)]),(3,[(2,0,2)]),(3,[(0,1,2)]),(1,[(2,0,3)]),(6,[]),(7,[]),(8,[]),(3,[])]
def s36_t:Tb:=(s36_C.map (mC true s36_Z),[],[[]],[3,5,6,7,11,15,16,17,18,19,20],[0,1,2,4,8,9,10,12,13,14,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s36_tp:TP true s36_R s36_T s36_t:=mTP (cG s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM:List Nat:=[8,32,64,128,2048,32768,65536,131072,262144,524288,1048576]
def s36_QM:List Nat:=[1,2,4,16,256,512,1024,4096,8192,16384,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s36_C16:=t16 s36_t.cuts
def s36_K16:=t16 (s36_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s36_cfg:DC true s36_R s36_T s36_E s36_t 18 18 2097151 11 21 2097152 (oL [4398048608257,35184388866056,281475110928448,1073742336]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffffff]) s36_PM s36_QM s36_C16 s36_K16:=mDC s36_B s36_tp (by decide +kernel)
def s36_P:List (List Nat):=[[0,2,7,14,3,5,9,6,16,8,1,4,13,11,17,12],[10,18,19,20,15,21,22]]
def s36_d_6:List (List Nat):=[[y1,y0,y2,y4,y5,y3M],[y3N,y1,y2,y4,y5],[y3O,y0,y2,y4,y5]]
set_option maxHeartbeats 0 in
theorem s36_l_6:LN true s36_T 6 s36_d_6:=lSF (nl:=0) (nx:=[]) (dH s36_P 39 58 [0xa0e0aa0e410040e3141e14e10efc01e1b01e2b0e30efa01e151e25e3]) s36_cfg (LN0 true s36_T 5) rfl rfl (by decide +kernel)
def s36_x_6:=t16 s36_d_6
theorem s36_n_6:3=s36_d_6.length:=rfl
def s36_d_7:List (List Nat):=[[y0t,y1,y0,y2,y4,y5],[y3P,y1,y0,y2,y4,y5],[yW,y1,y0,y2,y4,y5],[y1,yj,y0,y2,y4,y5],[y01,y1,y0,y2,y4,y5]]
set_option maxHeartbeats 0 in
theorem s36_l_7:LN true s36_T 7 s36_d_7:=lSF (nl:=3) (nx:=s36_x_6) (dH s36_P 255 71 [0xe610e010e070e040e0b60e020e090e610070e510e570e21e171e247470e560e2b70e010e010e0b50e0400a0eb20ed1e1b51e2b02b5b0220eb10e010e0b20e04,0xa0e810090e620e91e1b21e22b2e02b2002a29002b82a0e22020b4050202e062e012122542b422540e020205060e02e00052e0b452e152b452200b1ab1a002e,0x3321213b9343e240e2600b1020b10b10b10b102630206606630220e12323e02e33e023]) s36_cfg s36_l_6 s36_n_6 rfl (by decide +kernel)
def s36_x_7:=t16 s36_d_7
theorem s36_n_7:5=s36_d_7.length:=rfl
def s36_d_8:List (List Nat):=[[y1,y0,y2,y4,y5]]
set_option maxHeartbeats 0 in
theorem s36_l_8:LN true s36_T 8 s36_d_8:=lSF (nl:=5) (nx:=s36_x_7) (dH s36_P 39 51 [0xb6969898979b37b79b89868676b37ba6bb678e0b378e17b37b3]) s36_cfg s36_l_7 s36_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_L:Lw true s36_R s36_T 9:=lSr s36_B s36_l_8 (by decide +kernel)

def s37_T:=0xf667e000f667e
def s37_R:List Nat:=[0,1,2,3,4]
def s37_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,3,11),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s37_B:bOK s37_T s37_R s37_E=true:=by decide +kernel
def s37_Z:List SD:=[(1431655765,6,[1,2,3,4],false),(4026593280,4,[0,1,4],false),(65535,7,[2,3,0,1],false),(286331153,4,[2,4,3],false),(252645135,6,[0,1,4,3],false),(16711935,7,[0,1,4,2],false),(858993459,6,[0,2,3,4],false)]
set_option maxHeartbeats 0 in
theorem s37_Z_ok:∀ s∈s37_Z,SP true s37_R s37_T s:=zC (mS (w:=0) s37_B s16_B s16_L (by decide +kernel)) (zC (mS (w:=12) s37_B s4_B s4_L (by decide +kernel)) (zC (mS (w:=0) s37_B s15_B s15_L (by decide +kernel)) (zC (mS (w:=0) s37_B s4_B s4_L (by decide +kernel)) (zC (mS (w:=0) s37_B s5_B s5_L (by decide +kernel)) (zC (mS (w:=0) s37_B s20_B s20_L (by decide +kernel)) (zC (mS (w:=0) s37_B s16_B s16_L (by decide +kernel)) (zN)))))))
def s37_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(0,[(3,0,1)]),(1,[]),(2,[]),(2,[(1,2,0),(3,3,4)]),(0,[(1,0,1)]),(2,[(1,3,0),(3,2,4)]),(3,[]),(2,[(1,2,3)]),(4,[]),(5,[]),(4,[(1,0,1)]),(5,[(1,0,1)]),(2,[(1,2,0)]),(2,[(1,3,0)]),(6,[])]
def s37_t:Tb:=(s37_C.map (mC true s37_Z),[],[[]],[1,2,3,4,5,6,9,10,13,14,16,17,18,19],[0,7,8,11,12,15,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s37_tp:TP true s37_R s37_T s37_t:=mTP (cG s37_Z_ok (by decide +kernel)) (by decide +kernel)
def s37_PM:List Nat:=[2,4,8,16,32,64,512,1024,8192,16384,65536,131072,262144,524288]
def s37_QM:List Nat:=[1,128,256,2048,4096,32768,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s37_C16:=t16 s37_t.cuts
def s37_K16:=t16 (s37_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s37_cfg:DC true s37_R s37_T s37_E s37_t 16 16 262143 14 18 262144 (oL [0x40001000040001,281476050456576,4398063288384,0x40001000040001]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) s37_PM s37_QM s37_C16 s37_K16:=mDC s37_B s37_tp (by decide +kernel)
def s37_P:List (List Nat):=[[2,0,7,3,8,10,6,1,4,5,9,14,13,12,11,16],[17,15,18]]
def s37_d_6:List (List Nat):=[[y05,y1,y0,y2,y4,y5],[yr,y1,y0,y2,y4,y5]]
set_option maxHeartbeats 0 in
theorem s37_l_6:LN true s37_T 6 s37_d_6:=lSF (nl:=0) (nx:=[]) (dH s37_P 49 52 [0x1771007110e23883778700880e1197110010e136632900696600]) s37_cfg (LN0 true s37_T 5) rfl rfl (by decide +kernel)
def s37_x_6:=t16 s37_d_6
theorem s37_n_6:2=s37_d_6.length:=rfl
def s37_d_7:List (List Nat):=[[y1,y0,ya,y2,y4,y5],[y1,y0,y2,yh,y4,y5],[y1,y0,y2,y8,y4,y5]]
set_option maxHeartbeats 0 in
theorem s37_l_7:LN true s37_T 7 s37_d_7:=lSF (nl:=2) (nx:=s37_x_6) (dH s37_P 119 41 [0x1e421121e741e32e742e30202a2e00202523242e03b3b2b2b3b2b24e51e701101e3b11e00e220e2b40e18b1b12b181e00ef1030e0b10e392920e210e010b50e1,0x9b0b09b06020e3a0e26b0b02b060ef4030e0b00e3]) s37_cfg s37_l_6 s37_n_6 rfl (by decide +kernel)
def s37_x_7:=t16 s37_d_7
theorem s37_n_7:3=s37_d_7.length:=rfl
def s37_d_8:List (List Nat):=[[y1,y0,y2,y4,y5]]
set_option maxHeartbeats 0 in
theorem s37_l_8:LN true s37_T 8 s37_d_8:=lSF (nl:=3) (nx:=s37_x_7) (dH s37_P 34 42 [0x1b41b61b51a1515133133ab7b6a5e13e3a55a553e5]) s37_cfg s37_l_7 s37_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_L:Lw true s37_R s37_T 9:=lSr s37_B s37_l_8 (by decide +kernel)

def s38_T:=0x35efefc035efefc
def s38_R:List Nat:=[0,1,2,3,4]
def s38_E:List (Nat×Nat×Nat):=[(0,8,9),(1,0,2),(2,0,4),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s38_B:bOK s38_T s38_R s38_E=true:=by decide +kernel
def s38_Z:List SD:=[(2863311530,7,[1,3,2,4],false),(168430090,5,[1,3,4],false),(858993459,7,[0,3,2,4],false),(252645135,7,[0,1,3,4],false),(4294901760,7,[0,1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s38_Z_ok:∀ s∈s38_Z,SP true s38_R s38_T s:=zC (mS (w:=1) s38_B s20_B s20_L (by decide +kernel)) (zC (mS (w:=1) s38_B s14_B s14_L (by decide +kernel)) (zC (mS (w:=0) s38_B s27_B s27_L (by decide +kernel)) (zC (mS (w:=0) s38_B s18_B s18_L (by decide +kernel)) (zC (mS (w:=16) s38_B s13_B s13_L (by decide +kernel)) (zN)))))
def s38_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s38_t:Tb:=(s38_C.map (mC true s38_Z),[],[[]],[2,3,4,5,6,7,9,10,11,12,13,14,15,17,18,19,20,22,24,25],[0,1,8,16,21,23,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s38_tp:TP true s38_R s38_T s38_t:=mTP (cG s38_Z_ok (by decide +kernel)) (by decide +kernel)
def s38_PM:List Nat:=[4,8,16,32,64,128,512,1024,2048,4096,8192,16384,32768,131072,262144,524288,1048576,4194304,16777216,33554432]
def s38_QM:List Nat:=[1,2,256,65536,2097152,8388608,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s38_C16:=t16 s38_t.cuts
def s38_K16:=t16 (s38_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s38_cfg:DC true s38_R s38_T s38_E s38_t 5 5 4095 20 12 4096 (oL [281543712968705,281543712968705,281543712968705,281543712968705]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s38_PM s38_QM s38_C16 s38_K16:=mDC s38_B s38_tp (by decide +kernel)
def s38_P:List (List Nat):=[[0,2,1,3,4]]
def s38_d_8:List (List Nat):=[[y1,y0,y2,y4,y5]]
set_option maxHeartbeats 0 in
theorem s38_l_8:LN true s38_T 8 s38_d_8:=lSF (nl:=0) (nx:=[]) (dH s38_P 20 23 [0xed2131121e5232323234e1]) s38_cfg (LN0 true s38_T 7) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_L:Lw true s38_R s38_T 9:=lSr s38_B s38_l_8 (by decide +kernel)

def s39_T:=921038556972462
def s39_R:List Nat:=[0,1,2,3,4]
def s39_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s39_B:bOK s39_T s39_R s39_E=true:=by decide +kernel
def s39_Z:List SD:=[(1431655765,7,[1,3,2,4],false),(65535,7,[1,2,0,3],false),(252645135,7,[0,1,3,4],false),(16711935,6,[0,1,2,4],false),(858993459,7,[0,4,2,3],false)]
set_option maxHeartbeats 0 in
theorem s39_Z_ok:∀ s∈s39_Z,SP true s39_R s39_T s:=zC (mS (w:=0) s39_B s19_B s19_L (by decide +kernel)) (zC (mS (w:=0) s39_B s12_B s12_L (by decide +kernel)) (zC (mS (w:=0) s39_B s13_B s13_L (by decide +kernel)) (zC (mS (w:=0) s39_B s16_B s16_L (by decide +kernel)) (zC (mS (w:=0) s39_B s21_B s21_L (by decide +kernel)) (zN)))))
def s39_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s39_t:Tb:=(s39_C.map (mC true s39_Z),[],[[]],[1,2,3,5,7,8,10,14,16,17],[0,4,6,9,11,12,13,15,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s39_tp:TP true s39_R s39_T s39_t:=mTP (cG s39_Z_ok (by decide +kernel)) (by decide +kernel)
def s39_PM:List Nat:=[2,4,8,32,128,256,1024,16384,65536,131072]
def s39_QM:List Nat:=[1,16,64,512,2048,4096,8192,32768,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s39_C16:=t16 s39_t.cuts
def s39_K16:=t16 (s39_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem s39_cfg:DC true s39_R s39_T s39_E s39_t 5 5 4194303 10 22 4194304 (oL [17592190238721,0x4000010000040,72057611217801216,262144]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) s39_PM s39_QM s39_C16 s39_K16:=mDC s39_B s39_tp (by decide +kernel)
def s39_P:List (List Nat):=[[0,1,2,3,4]]
def s39_d_8:List (List Nat):=[[y1,y0,y2,y4,y5]]
set_option maxHeartbeats 0 in
theorem s39_l_8:LN true s39_T 8 s39_d_8:=lSF (nl:=0) (nx:=[]) (dH s39_P 17 23 [0xeb10e02e134431e12e11e5]) s39_cfg (LN0 true s39_T 7) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_L:Lw true s39_R s39_T 9:=lSr s39_B s39_l_8 (by decide +kernel)

def stop_T:=0x30d575c13145750
def stop_R:List Nat:=[0,1,2,3,4,5]
def stop_E:List (Nat×Nat×Nat):=[(0,4,5),(1,9,11),(2,0,4),(3,0,8),(4,2,18),(5,2,34)]
set_option maxHeartbeats 0 in
theorem stop_B:bOK stop_T stop_R stop_E=true:=by decide +kernel
def stop_Z:List SD:=[(0x5000500050005,4,[1,4,5],false),(0xa0a00000a0a,4,[5,3,1],false),(0xffff00000000,6,[1,3,2,0],false),(1145324612,4,[2,3,4],false),(0x33003300000000,4,[2,4,0],false),(0xf0000000f0000,4,[1,5,0],false),(4785147619639313,4,[2,4,5],false),(0x44004400440044,4,[5,2,4],false),(0xf0f00000f0f0000,7,[5,0,3,1],false),(0x5555000055550000,7,[3,5,1,2],false),(876173328588,3,[5,2,0],false),(0xf0f0f0f00000000,7,[4,0,1,3],false),(13369548,4,[2,4,0],false),(0x404040404040404,4,[5,3,4],false),(84215045,4,[3,1,4],false),(0xc0c0c0c0c0c0c0c,6,[5,4,0,3],false),(4278255360,4,[0,1,4,2],true),(0x3333000033330000,6,[3,5,0,2],false),(0x505050505050505,7,[5,3,1,4],false),(0xff000000ff0000,7,[1,5,0,2],false),(0x1111000011110000,4,[3,2,5],false),(202116108,4,[3,4,0],false),(0xc0c00000c0c,3,[5,3,0],false),(5570645,4,[2,1,4],false),(0xf0f000000000000,4,[1,3,0],true),(0x55000000550000,4,[1,5,2],false),(0xaaaa000000000000,4,[1,3,2],false),(0x3333333300000000,6,[3,4,0,2],false),(13107,3,[3,2,0],false),(0x5555555500000000,7,[1,3,2,4],false),(4294901760,7,[3,2,0,1],false),(0xcc00cc00cc00cc,6,[5,4,0,2],false),(0xa0a00000a0a0000,4,[5,3,1],false),(0xf0f00f0ff0f00f0f,9,[3,5,1,0,2],false),(0x55005500550055,7,[1,5,2,4],false),(0xf0f0f0f0f0f0f0f,9,[5,4,0,3,1],false),(0xaa55aa55aa55aa55,10,[5,4,1,2,0],false),(0xff00ff00ff00ff,9,[1,5,4,0,2],false),(0xff00ff00000000,6,[1,4,0,2],false),(252645135,6,[3,4,0,1],false),(0xffffffff00000000,9,[1,3,4,0,2],false),(0x5555555555555555,9,[5,3,2,1,4],false),(0xffff0000ffff0000,9,[3,5,0,1,2],false)]
set_option maxHeartbeats 0 in
theorem stop_Z_ok:∀ s∈stop_Z,SP true stop_R stop_T s:=zC (mS (w:=0) stop_B s0_B s0_L (by decide +kernel)) (zC (mS (w:=1) stop_B s1_B s1_L (by decide +kernel)) (zC (mS (w:=32) stop_B s5_B s5_L (by decide +kernel)) (zC (mS (w:=2) stop_B s6_B s6_L (by decide +kernel)) (zC (mS (w:=32) stop_B s4_B s4_L (by decide +kernel)) (zC (mS (w:=16) stop_B s7_B s7_L (by decide +kernel)) (zC (mS (w:=0) stop_B s8_B s8_L (by decide +kernel)) (zC (mS (w:=2) stop_B s9_B s9_L (by decide +kernel)) (zC (mS (w:=16) stop_B s12_B s12_L (by decide +kernel)) (zC (mS (w:=16) stop_B s13_B s13_L (by decide +kernel)) (zC (mS (w:=2) stop_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=32) stop_B s15_B s15_L (by decide +kernel)) (zC (mS (w:=2) stop_B s4_B s4_L (by decide +kernel)) (zC (mS (w:=2) stop_B s9_B s9_L (by decide +kernel)) (zC (mS (w:=0) stop_B s8_B s8_L (by decide +kernel)) (zC (mS (w:=2) stop_B s16_B s16_L (by decide +kernel)) (zC (mS (w:=8) stop_B s17_B s17_L (by decide +kernel)) (zC (mS (w:=16) stop_B s16_B s16_L (by decide +kernel)) (zC (mS (w:=0) stop_B s18_B s18_L (by decide +kernel)) (zC (mS (w:=16) stop_B s19_B s19_L (by decide +kernel)) (zC (mS (w:=16) stop_B s9_B s9_L (by decide +kernel)) (zC (mS (w:=2) stop_B s4_B s4_L (by decide +kernel)) (zC (mS (w:=2) stop_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=0) stop_B s8_B s8_L (by decide +kernel)) (zC (mS (w:=48) stop_B s11_B s11_L (by decide +kernel)) (zC (mS (w:=16) stop_B s6_B s6_L (by decide +kernel)) (zC (mS (w:=49) stop_B s4_B s4_L (by decide +kernel)) (zC (mS (w:=32) stop_B s16_B s16_L (by decide +kernel)) (zC (mS (w:=0) stop_B s2_B s2_L (by decide +kernel)) (zC (mS (w:=32) stop_B s20_B s20_L (by decide +kernel)) (zC (mS (w:=16) stop_B s21_B s21_L (by decide +kernel)) (zC (mS (w:=2) stop_B s16_B s16_L (by decide +kernel)) (zC (mS (w:=17) stop_B s1_B s1_L (by decide +kernel)) (zC (mEq (src:=2) (dst:=4) stop_B s26_B s26_L (by decide +kernel)) (zC (mS (w:=0) stop_B s27_B s27_L (by decide +kernel)) (zC (mS (w:=0) stop_B s29_B s29_L (by decide +kernel)) (zC (mEq (src:=0) (dst:=3) stop_B s35_B s35_L (by decide +kernel)) (zC (mS (w:=0) stop_B s36_B s36_L (by decide +kernel)) (zC (mS (w:=32) stop_B s16_B s16_L (by decide +kernel)) (zC (mS (w:=0) stop_B s28_B s28_L (by decide +kernel)) (zC (mS (w:=32) stop_B s37_B s37_L (by decide +kernel)) (zC (mS (w:=0) stop_B s38_B s38_L (by decide +kernel)) (zC (mS (w:=16) stop_B s39_B s39_L (by decide +kernel)) (zN)))))))))))))))))))))))))))))))))))))))))))
def stop_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[(1,0,2),(1,2,1)]),(3,[(1,0,1)]),(4,[]),(5,[]),(2,[(1,0,2),(3,3,4),(1,2,1)]),(6,[]),(7,[]),(8,[]),(9,[(1,2,3),(1,3,0)]),(10,[]),(11,[(3,1,0),(0,2,3)]),(9,[(2,0,3),(1,3,0)]),(9,[(1,2,3),(1,3,0),(0,2,5)]),(11,[(3,1,0),(3,1,2)]),(8,[(1,3,2)]),(9,[(1,2,0),(1,3,0),(3,3,4)]),(8,[(2,3,2)]),(9,[(2,2,0),(1,4,3),(1,3,0)]),(12,[(3,2,1)]),(9,[(0,2,1),(1,4,3),(1,3,0)]),(1,[(0,2,0)]),(11,[(3,1,0),(3,1,3)]),(13,[]),(9,[(1,3,0),(3,0,1),(1,5,3)]),(1,[(3,1,0)]),(14,[]),(4,[(3,2,1)]),(15,[]),(11,[]),(16,[]),(8,[(0,1,3)]),(17,[(1,3,0)]),(18,[(2,2,1)]),(2,[(1,3,2)]),(11,[(1,1,3),(3,1,3)]),(11,[(1,1,0)]),(4,[(1,2,1)]),(11,[(1,1,0),(2,2,3)]),(12,[(1,2,1)]),(3,[]),(19,[(1,0,3)]),(20,[(1,1,0)]),(19,[]),(21,[(3,2,1)]),(20,[]),(2,[(2,0,2)]),(22,[]),(2,[(2,0,1)]),(2,[(1,2,1)]),(18,[(0,2,3),(1,4,1)]),(19,[(2,0,3)]),(19,[(1,2,1)]),(23,[]),(24,[]),(18,[(2,2,3)]),(11,[(3,1,0)]),(20,[(1,2,0)]),(9,[(1,2,0),(1,3,0)]),(11,[(3,1,0),(2,2,3)]),(25,[]),(11,[(3,1,0),(1,2,3)]),(26,[]),(8,[(3,3,0),(1,4,2)]),(9,[(3,2,1),(1,3,0),(1,4,5)]),(27,[(3,2,1),(1,3,0)]),(9,[(3,2,1),(1,3,0)]),(9,[(1,3,0),(1,2,4)]),(9,[(1,3,0),(3,0,1)]),(18,[(1,0,1)]),(9,[(1,3,0),(3,4,1)]),(26,[(1,2,1)]),(28,[]),(8,[(3,2,0)]),(2,[(1,2,1),(2,1,2)]),(29,[(1,0,2),(1,2,1)]),(29,[(1,0,2),(1,2,1),(0,0,5)]),(27,[(1,3,0)]),(30,[(1,3,1),(1,1,0),(3,3,5)]),(11,[(1,2,3)]),(11,[(3,2,3)]),(11,[(2,2,3)]),(30,[(1,3,1),(1,1,0),(0,3,5)]),(30,[(1,3,1),(1,1,0),(0,4,5)]),(12,[]),(30,[(1,1,0),(3,2,4)]),(30,[(1,1,0),(3,1,0)]),(11,[(3,1,3),(1,4,2)]),(11,[(1,1,3)]),(11,[(3,1,3)]),(31,[]),(18,[]),(32,[]),(30,[]),(30,[(1,1,0)]),(33,[(1,4,0)]),(30,[(3,1,0)]),(18,[(0,2,3)]),(30,[(1,2,1)]),(30,[(1,2,0)]),(34,[]),(34,[(1,1,2)]),(11,[(1,1,0),(1,2,3)]),(30,[(2,3,0),(1,1,0)]),(30,[(1,1,0),(2,3,4)]),(9,[(1,2,3)]),(33,[(1,2,4),(1,4,0)]),(17,[]),(30,[(1,2,3)]),(2,[]),(21,[]),(9,[(3,3,0)]),(19,[(1,2,3)]),(18,[(1,1,3)]),(9,[(1,3,0)]),(2,[(1,0,2)]),(2,[(1,0,1)]),(29,[(1,0,1)]),(9,[(3,2,1),(1,4,3)]),(27,[(3,2,1)]),(9,[(3,2,1),(1,4,0)]),(34,[(2,3,2)]),(9,[(1,3,0),(3,2,4)]),(9,[(1,3,0),(0,4,1)]),(9,[(3,0,1),(1,4,2)]),(30,[(1,1,0),(0,3,4)]),(30,[(1,3,1),(1,1,0)]),(35,[(2,4,3)]),(35,[(0,4,3)]),(36,[(1,2,3),(1,3,4)]),(11,[(0,2,3)]),(37,[(3,4,1)]),(29,[(2,0,1)]),(30,[(1,2,3),(1,1,0)]),(37,[(0,0,1),(1,5,4)]),(37,[(0,0,4),(3,5,1)]),(37,[(0,2,1),(1,4,5)]),(35,[(0,4,3),(3,5,0)]),(30,[(1,1,0),(1,2,4)]),(27,[]),(29,[(2,0,2)]),(9,[]),(33,[]),(29,[(1,2,1)]),(38,[]),(11,[(3,1,2)]),(33,[(1,2,0)]),(33,[(2,2,0)]),(29,[]),(8,[(1,1,2)]),(30,[(2,3,1)]),(30,[(2,3,0)]),(9,[(1,2,0)]),(9,[(3,2,1)]),(9,[(3,3,1)]),(9,[(3,0,1)]),(29,[(1,0,2)]),(29,[(3,2,1)]),(30,[(1,3,1)]),(37,[]),(37,[(2,0,4)]),(30,[(1,3,0)]),(39,[]),(40,[(1,0,1)]),(37,[(0,0,1)]),(37,[(0,0,4)]),(37,[(0,4,1)]),(41,[]),(42,[]),(35,[]),(40,[])]
def stop_t:Tb:=(stop_C.map (mC true stop_Z),[],[[]],[4,6,8,9,10,12,14,18,20,24,25,28,34,35,36,38,40,41,42,44,46,48,50,51,56,57],[0,1,2,3,5,7,11,13,15,16,17,19,21,22,23,26,27,29,30,31,32,33,37,39,43,45,47,49,52,53,54,55,58,59,60,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp:TP true stop_R stop_T stop_t:=mTP (cG stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM:List Nat:=[16,64,256,512,1024,4096,16384,262144,1048576,16777216,33554432,268435456,17179869184,34359738368,68719476736,274877906944,1099511627776,2199023255552,4398046511104,17592186044416,70368744177664,281474976710656,0x4000000000000,0x8000000000000,72057594037927936,0x200000000000000]
def stop_QM:List Nat:=[1,2,4,8,32,128,2048,8192,32768,65536,131072,524288,2097152,4194304,8388608,67108864,134217728,536870912,1073741824,2147483648,4294967296,8589934592,137438953472,549755813888,8796093022208,35184372088832,0x800000000000,562949953421312,4503599627370496,9007199254740992,0x40000000000000,0x80000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def stop_C16:=t16 stop_t.cuts
def stop_K16:=t16 (stop_t.kws.map mK)
set_option maxHeartbeats 0 in
theorem stop_cfg:DC true stop_R stop_T stop_E stop_t 172 172 274877906943 26 38 274877906944 (oL [274877906945,0x40000000010000,4294967296,281474976711680,67108864,4398046511120,0x400000000100000,68719476736,4503599627386880,1073741824,70368744177920,16777216,1099511627780,72057594038190080,17179869184,0x4000000001000]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,268435455]) stop_PM stop_QM stop_C16 stop_K16:=mDC stop_B stop_tp (by decide +kernel)
def stop_P:List (List Nat):=[[1,0,3,4,7,8,9,5,27,29,24,30,2,44,94,41],[33,11,92,31,18,16,12,34,10,42,95,108,101,91,110,35],[85,54,50,57,20,23,46,63,111,55,78,37,106,80,142,149],[96,48,28,160,140,43,76,61,115,22,82,97,53,86,93,98],[127,73,89,128,168,170,52,74,15,169,47,172,13,90,129,143],[171,173,174,26,36,177,21,81,179,203,62,232,87,109,175,180],[187,189,198,210,234,38,178,186,190,191,195,201,202,212,60,214],[218,224,225,228,235,243,99,100,118,145,183,188,192,204,205,215],[216,221,223,227,72,233,239,242,161,165,176,182,184,194,196,200],[207,208,213,219,220,229,238,240,107,304,144,159,181,185,45,193],[199,206,209,211,217,64,226,230,236,241,260,278,116,371,373,374],[132,56,197,222,71,231,237,244,105,245,247,249,250,252,266,280],[285,290,291,293,295,298,299,300,306,307,309,313,318,330,135,19],[25,39,248,254,258,259,261,262,271,272,274,279,282,287,292,297],[301,302,303,305,308,120,315,316,320,321,322,327,329,338,339,345],[365,372,377,379,382,133,58,66,67,102,246,251,255,257,263,112],[265,270,273,275,276,277,281,283,284,286,288]]
def stop_d_5:List (List Nat):=[[y7,yq,yv,y8,y6,y3],[y7,yi,y8,y0c,y6,y3],[y7,y0,yv,y0c,y6,y3],[y3Q,y1,y8,y6,y5,y3]]
set_option maxHeartbeats 0 in
theorem stop_l_5:LN true stop_T 5 stop_d_5:=lSF (nl:=0) (nx:=[]) (dH stop_P 5 6 [1116945]) stop_cfg (LN0 true stop_T 4) rfl rfl (by decide +kernel)
def stop_x_5:=t16 stop_d_5
theorem stop_n_5:4=stop_d_5.length:=rfl
def stop_d_6_0:List (List Nat):=[[y0F,y8,y6,yd,y3],[y0i,y1,yi,y8,y6,y5,y3],[y0i,y1,y0,yv,y6,y5,y3],[yr,y7,yi,y8,y6,y5,y3],[yr,y7,y0,yv,y6,y5,y3],[y7,y0,yq,y8,y6,y3],[y7,y1,y0,y8,y6,yO,y3],[y7,yq,y8,y4,y6,y3],[y7,yq,y8,y6,y3],[y7,y1,yj,yv,y8,y6,y3],[y7,yY,y8,y6,y3],[y7,y1,yi,y0a,y8,y6,y3],[y7,y1,y0,yv,y0a,y6,y3],[y7,y0,y8,y0c,y6,y3],[y7,y0,y8,y6,y0O,y3],[y7,y12,y0,y8,y6,y3],[y7,y1,y13,y8,y6,y3],[yf,y7,y0,y2,y6,yu,y3],[y7,yi,y0,y2,y6,yu,y3],[yc,y7,y0,y2,y6,yu,y3],[y7,y1,y0,y8,y6,y14,y3],[yJ,y7,y1,yv,y8,y6,y3],[y7,y1,y0,y2k,y6,y3],[yc,y7,y1,y0,y1z,y6,y3],[yf,y7,y1,y0,y2,y0G,y3],[y7,y1,yi,y0,y2,y0G,y3],[yc,y7,y1,y0,y2,y0G,y3],[y7,y1,y0,y3R,y2,y6,y3],[y7,y3S,y1,y0,y2,y6,y3],[y0i,y7,y1,yi,y8,y6,y3],[y0i,y7,y1,y0,yv,y6,y3],[y2l,y7,y0,y8,y6,y3],[yr,y7,yi,y8,y6,y3],[yr,y7,y0,yv,y6,y3],[y7,y1,y2m,y8,y6,y3],[y9,y7,y07,y0,y8,y6,y3],[y9,y7,y0P,y0,y8,y6,y3],[y7,y0P,y0,y8,y6,y3],[yc,y9,y7,y0,y8,y6,y3],[y7,yK,y0,y8,y6,y3],[yp,y9,y7,y0,y6,y3],[y9,y7,y0,yB,y6,y3],[yf,y7,y0d,y0,y2,y6,y3],[y9,y7,y0,yZ,y4,y6,y3],[y9,y7,y0,yZ,y6,y3],[y15,y7,y0,y2,y4,yL,y3],[y9,y7,y0,y2,y0j,y6,y3],[y9,y7,y0,y2,y4,yL,y3],[y9,y7,y0,y0Q,y2,y6,y3],[y9,y7,y0,y2,y6,yL,y3],[y15,y7,y0,y2,y6,yL,y3],[y9,y7,y0,y2,y0x,y6,y3],[y9,y7,y0,y2,y4,y0k,y3],[y9,y7,y0,y2,y6,y0k,y3],[y9,y7,y2n,y0,y2,y6,y3],[y9,y7,y0b,y0,y2,y6,y3],[y9,y7,y0,y0y,y6,y3],[yC,y7,yK,y0,y2,y6,y3],[y9,y7,y07,y0,y16,y6,y3],[y9,y7,y0,y16,y6,y3],[yc,y9,y7,y0,yB,y6,y3],[y9,y7,y0z,y0,y2,y6,y3],[y7,yK,y0,yB,y6,y3],[yt,y7,yK,y0,y2,y6,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0:LN true stop_T 6 stop_d_6_0:=lSF (nl:=4) (nx:=stop_x_5) (dH stop_P 440 84 [0x1ea01e50e12e11e50e1100b133127010fd0062170e210e34242b1e120114210414410e170e21142524400b1e10ee60e210e010e1f10242b1e5f10201e00ee10e,0x210e010e12e1b1e5012f1610b1bd12f174410e210e1f162b1b120600f172110e0101e4b1b11e201e0010e3401e3b1b1110011004070e011b1b1b6002b120b122,0xb6022b101041441f101e0bb20e4404011b1b111f11001500220021012f161002b1f17441bd201e12110e11e1221127101e202fd00e121e02f0d1127121e021e0,0xbd10121e00011004040e011b1b11e5bd40e121e622112e01e10e2121e4221e341ba1e0fd0111e04112b91e0f941e4c91e1f1bf1b22f1bf1bdede11cae0a1e044,0x12424145125255212122f951e2f951f18ca22ca81e3d71e001e14110e01e451e12121224741101e204d7]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1:List (List Nat):=[[yc,y7,y0d,y0,y2,y6,y3],[y1,yq,yv,y8,y6,y5,y3],[y2o,y8,y6,y5,y3],[y0P,y0,y8,y6,yl,y5,y3],[y1A,y0l,y1,y8,y6,y5],[y1,yi,y8,y0c,y6,y5,y3],[y1,y0,yv,y0c,y6,y5,y3],[y1,y0,y2p,y6,y5,y3],[y3T,y0R,y1,y6,y5,y3]]
set_option maxHeartbeats 0 in
theorem stop_l_6_1:LN true stop_T 6 stop_d_6_1:=lSF (nl:=4) (nx:=stop_x_5) (dH stop_P 46 67 [0x2c902f101ef600e1b1e11e50e1221e377221e10f161f230b11f1711001e9773311]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6:List (List Nat):=(stop_d_6_0 ++ stop_d_6_1)
theorem stop_l_6:LN true stop_T 6 stop_d_6:=(LNa stop_l_6_0 stop_l_6_1)
def stop_x_6:=t16 stop_d_6
set_option maxHeartbeats 0 in
theorem stop_n_6:73=stop_d_6.length:=by decide +kernel
def stop_d_7_0:List (List Nat):=[[y1,y0m,y8,y6,y5,y3],[y1,y1B,y8,y6,y5,y3],[y2q,y1,y0,y6,y5,y3],[y1,y0,y2r,y6,y5,y3],[y1,y0,y2,y17,y6,y5,y3],[yJ,y1,y8,y4,y6,y5,y3],[yJ,y1,y8,y6,y5,y3],[y1,y0H,y8,y6,y5,y3],[y2s,y1,y8,y6,y5,y3],[y1,y1C,y8,y6,y5,y3],[yo,y1,yv,y8,y6,y5,y3],[yf,y0,y2,yh,y4,y5,yu,y3],[yf,y1,y0,y2,y4,y5,y2t,y3],[y3U,y1,y0,y2,y4,y5,y3],[y9,y0,y8,ye,y6,y5,y3],[y08,y1,y0,y8,y6,y5,y3],[y1,y0,yZ,ye,y6,y5,y3],[y1,yi,y8,y6,yd,y3],[yx,y1,y8,y6,yd,y3],[y1,y0,yv,y8,y6,yd,y3],[yp,y1,y0,y6,yd,y3],[y1,y0,yB,y6,yd,y3],[y0,y0F,y2,y6,yd,y3],[y0i,y1,y0,y8,y6,y5,y3],[yr,y7,y0,y8,y6,y5,y3],[y7,y0,yq,y2,y8,y4,y3],[y7,y1,yj,y0,y8,y6,y3],[y7,yq,y2,y8,y4,y3],[y7,y1,yj,y8,y4,y6,y3],[y7,y1,yj,y8,y6,y3],[y7,yY,y2,y8,y4,y3],[yF,y7,y1,y8,y6,y3],[yA,y7,y1,y0,y8,y6,y3],[y18,y1,y0,y8,y6,y5,y3],[y9,y7,y0,y8,y6,y5,y3],[y7,y1,yi,y8,y6,y5,y3],[yx,y7,y1,y8,y6,y5,y3],[y7,y1,y0,yv,y8,y6,y5,y3],[y7,y1,y0,y0a,y8,y6,y3],[y7,y1,y0,y8,yE,y6,y3],[yM,y7,y1,y0,y8,y6,y3],[y7,y0,y2,y8,y0c,y4,y3],[yg,y7,yq,y2,y4,y3],[yg,y7,y0,y2,y4,yu,y3],[yg,y7,y1,y0,y2,y4,y0I,y3],[yp,y7,y1,y0,y6,y5,y3],[y7,y1,y0,yB,y6,y5,y3],[yM,yf,y7,y1,y0,y2,y6,y3],[yf,y7,y1,y0,y2,y6,ym,y3],[yf,y7,y0,y2,y4,yu,y3],[yf,y7,y1,y0,y2,y4,y19,y3],[y7,y0,yq,y2,y4,y6,y3],[y7,y0,yq,y2,y6,y3],[yk,y7,y0,yq,y2,y3],[y7,y1,y0,y00,y4,y6,y3],[y7,y1,y0,y00,y6,y3],[y7,y1,y0,y2,y4,yO,y3],[y7,y1,y0,y2,y02,y6,y3],[y7,y1,y0,y2,y4,y6,yO,y3],[y7,y1,y0,y2,y6,yO,y3],[y7,yY,y0,y2,y4,y6,y3],[y7,yY,y0,y2,y6,y3],[yk,y7,yY,y0,y2,y3],[y7,y1,y0,y2,y0S,y6,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0:LN true stop_T 7 stop_d_7_0:=lSF (nl:=73) (nx:=stop_x_6) (dH stop_P 1988 104 [0xe4bd0ef507010e010e2b10e092420e1b1e10e1b1e10e2b11efd0b91e501e0b1b01e502702e11e5070210013221e220110330233210101e20410410101231023,0x2e11fd0111013120302101010101e2001001010e021e15310e13e11100110e51010131b80e11010e2303131331001033030110e0101102b1b120e250e1110e0,0xb1b00e53252330e3b1e10b10e2fd020010e010e3b1b00ef40b52320e1b1e10e1b1e10e2b10ef7010e02010e010e2b10e02e10e120b1e10e1b1e10e11e2bc1e50,0x1e0b1b01ef800e12e11e50e11efd021e5011b11e42102202e11e5020221e1201e321e0b52e01e621e0bd10121221e0220b68c4130051001311310010e01102b1,0xb120e31e041e121e3005f191e60e120300220051bd01e00b10b1005070e01e100b1b1110511334b84e1113232484e018841e1482bbb1f1b4b12b1b12dede1e1f,0x101eb71e3b91e571e0d0d01e57272e21e527721e821e571121ea71e5212e51e52e11e871e021e321e072e0121e001712122121e17272e214414221e224114477,0x4ba244212121e144ba121211241144272ba2e117171f2a1227ba2141415151e155b915154521e254114b9775545451154115b9775e317171f961fd028b97b971,0xe3b51f101e50e14a4a1ea01e901e90e620112021b5010e0b10b10e5f162020e0b1b1f17220bd00b10020e22020e260020e1200bd0e1200f2320e0220e022f4f2,0x2200bdbd002020e210e74040e04e2b1b150440e3404f1a004e1b4b1b150e220010020e2b1100f1a10e32020020261f2b010b10b1004242b1e1420ef9060eb40,0xe0f1df240e54554b4b1b154b1b1b40e8b100f1d0040e270070e111b1042524400b1e10ef60b10e1f240e2bd0e2bd0e76010e0100b10e0f61242b1e50ef9010eb,0x50e05f500e552522b1b122b1b120e9f500e210e02010e0100b10e820e620e220e52e1b1e50e021e100be0010204002200516010b10b10e25110050701e1b1b11,0xe421e03121b61e001b11b11e500b1b11e100600110da021001060e17001e30e0270e0caca1102701710070271e20101f1622fd00e1e323321e0f231e1771e0b9,0x1e5001b1b111f3f2721e127bb21e3001e001e500b11712e11e32e1121e1771e02e21e12e1b521bd01f1722da201f4f71e0f612161021f512720e020e32001022,0xbd00b100100f6210e02bd0020e12210100f3f2b1b1021f2b010b10b1f5120100101201101e301e0f2c1e7241e2b1b112b61e3b11b10e021e100f2500120022,0x4f40002200b6b2060b10b10e2bd100100bd0701e1b1b1110e410050e2b1b10505f62005060e25e1b4b1b150e8404e50ef414e10e320b6f63cbb60e1828b1da,0xb1c420e010e020e188b48cb0e1f0f84a4b6343421e04e17732231fd011b81e0233277147ba171142421ba1d62bad727735535e11f94b61e0b633f9477157b917,0x1e04545115e11b91b6b6b9b6b9070717177beb611b60e05402b11f260bdbd0b6b60b6cb02e0002b628b1b6b1c4271b6e022b6e0f26b6fd031c9b6b60540e011,0xe540f1d004e50e2110e0110e14404004b1b1c7b4b1b1b40e810ef00f1a0f240e14a4a4b1b1a0e210e010e340e1c7b1b1c70040e04e10e2404e30e810ef004e1,0xef4070114e3010e01101101004b1b1c70efa0bd0e720014a4a4b1b1a010e010e1c7b1b1c70e0101141010e04e01710e04002b1b120e01011010704041714410,0x1044040110e012b1b127010440e2101701fd0331010e0f2b04e017104044002b1b12110ee110e01120500525242420e14504002b1b122b1b120e210efb010e0,0x10e320f500e1a2a22b1b120050e12b1b120e54e10504554550e210efe045450e4101101070201212e01001055040110e012b1b12]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1:List (List Nat):=[[y7,y1,y0,y2,y4,y6,y1a,y3],[y7,y1,y0,y2,y6,y1a,y3],[yc,yA,y7,y1,y0,y2,y6,y3],[y7,y0,y2,y4,y6,yu,y3],[y7,y1,y0,y2,y6,y0I,y3],[y7,y1,y0,y2,y4,y6,y0J,y3],[y7,y1,yi,y0,y2,y6,ym,y3],[yc,yM,y7,y1,y0,y2,y6,y3],[yc,y7,y1,y0,y2,y6,ym,y3],[y7,y0,y2,y6,y0O,y3],[y1b,y7,y1,y0,y2,y6,y3],[y7,y12,y0,y2,y6,y3],[y7,y1,y13,y0,y2,y6,y3],[y7,y0,y2,y6,yu,y3],[y0n,y7,y1,y0,y2,y6,y3],[y7,y1,y0,y2,y6,y0J,y3],[yk,y7,y0,y2,yu,y3],[y7,y1,y0,y1D,y4,y6,y3],[y7,y1,y0,y1D,y6,y3],[y7,y1,y0,y2,y4,y14,y3],[y7,y1,y0,y2,y17,y6,y3],[y7,y1,y1c,y0,y2,y4,y6],[y7,y1,y1c,y0,y2,y6],[yk,y7,y1,y1c,y0,y2],[yJ,y7,y1,y0,y8,y6,y3],[yJ,y7,y1,y8,y4,y6,y3],[yJ,y7,y1,y8,y6,y3],[y7,y1,y0,y2,y4,y6,y14,y3],[y7,y1,y0,y2,y6,y14,y3],[y7,y1,y0,y2,y2u,y6,y3],[y0e,y7,y1,y8,y6,y3],[y7,y1,y0,y2,y4,y6,y2v,y3],[y7,y1,y0,y2,y6,y2v,y3],[y7,y1,y0,y2,y2k,y4,y3],[y7,y1,y2w,y0,y2,y6,y3],[y7,y1,y0,y1z,y6,y3],[y08,y7,y1,y0,y8,y6,y3],[yc,y08,y7,y1,y0,y2,y6,y3],[y7,y2x,y1,y0,y2,y6,y3],[yf,y7,y1,y0,y2,y2y,y4,y3],[y7,y1,y0,y2,y4,y0G,y3],[yg,y7,y1,y0,y2,y4,y1d,y3],[yf,y7,y1,y0,y2,y1d,y3],[y7,y1,y0,y2,y1d,y6,y3],[yf,y0f,y7,y1,y0,y2,y6,y3],[y7,y1,y0,y2,y4,y6,y0G,y3],[y7,y1,y0,y2,y6,y0G,y3],[y0f,y7,y1,yi,y0,y2,y6,y3],[yc,y0f,y7,y1,y0,y2,y6,y3],[y0i,y7,y1,y0,y8,y6,y3],[yr,y7,y0,y8,y6,y3],[y9,y7,y0,y8,y4,y6,y3],[y18,y7,y1,y0,y8,y6,y3],[y0T,y7,y1,y0,y8,y6,y3],[y9,y7,y0,y8,y6,y3],[y7,y1,yi,y0,y8,y6,y3],[y7,y1,yi,y8,y6,y3],[yc,y7,y1,y0,y8,y6,y3],[yx,y7,y1,y8,y6,y3],[y7,y1,y0,yv,y8,y6,y3],[y0K,y7,y0,y2,y4,y3],[y7,yK,y0,y2,y4,y3],[y9,y7,y0,y2,yb,y6,y3],[yp,y7,y1,y0,y6,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1:LN true stop_T 7 stop_d_7_1:=lSF (nl:=73) (nx:=stop_x_6) (dH stop_P 1929 5 [0x7010550e2101701a1010e02022121205055002b1b120770bd001517f0b10e5110020f012f262cb2cb28c70e1b6f010b60e72c7b1c7b1828101010102c7b1c4b1,0x8280e01017010102042420b610010b6c610101002e01127010c6b6001f2d201ce10b1220770bd001b617177f0b02b60ce402b11f2e0e11e301e201e00e111f2c,0x1e8c7b1b1d61ef900e11e44151e52b1b1201e041e20e01e00e1100110e010e61001e000110e110f250101771c7b1b1d610710101b117001010101070e0170b20,0x1e07712b1b1240f400077070ee10e520e0f2d2f2e20e128b1b1c7200f010ea100102b1c7b1280e51001001202001e02412b1b1200202020022040e010170181,0x10e02042420c60c6c6002e01120e1b6e10f010e2b6c9f01b6c980ea10ebc98b6c9ceb60ef8040e1114e3010e01101101004b1b1c70efa0bd0e720014a4a4b1b,0x1a010e010e1c7b1b1c70e210100141010e04e01410e04002b1b120e010100101040e1404141441001044040110e012b1b120ec440e22b12b12b12b1204242424,0x20e144040ef0180e12b12b10e12b12b10020e042420040e54e7040efa04e10e9f1a0202f761f410100b1c800b120e020e2b10e12020e04242b1e1420e1f1d050,0xe1110b1c80e6b140e24042524400b1e10e3f2400f76010e010e0b1c80ef20b10bd0e2bd0e5f64242b1e54010440e4101fd0330e11fd0331010e0f4104e014104,0x44002b1b120e010100101050e1201212e01001055040110e012b1b12b1b10e3f50010e02010e0100b10e820e620e220e52e1b1e55010550e4101a0e11a1010e,0x202212120505500b1b12b1b120e31010e0141010e140101b1b10404f520014412b1b12001010e01010e040e0140f52001e0bd412b1b1240b1b1040e61e10011,0xe1101010101f111e001010e020e01d6f2f1c7b1b1d61100110e11b11c71100be020400220051bd010b10b10e25110050501e1b1b1110bd40bd00157f2f10e51,0x1001202001e02412b1b1200202020042e0040540f5310e210100181010e0c6f5342420e0b6002e0112b6fbb4a4b60e1b6e0fbb0250022b6fd028b622b6f53b,0x60e010100101080e1204242fbbfbb10010b6c60b60110e012112e00540b6002b1f26f5318010c6b60e410180e1181010e020f77f2742420c60c6c6002e0112f2,0xd1f6501a4f77120b1220f544002b62b1f2ef2710e1f620e020112021f41010b10b10e020e12200bd00b10e02bd0020e0f302b1b1f312002060e02002e10f1e20,0x22020200200202202bd0bd0bd02020e02f422e8f432e961e141e3001bd01bd1e1251e0415ca11251e341e1ca12121011f2c1e021e04121b61e0b11b1010e01e3,0x1e3b1b11e100f250022004f66002200b6f520bd0b10b10e2bd100100bd0bd01e1b1b11e00616011211f551f1e21f56f671221ca1200200bd020bd1bdbd01bd0,0xbd021e22f281122ca2ca2112f28112e11ca12711bd0142241e621e0212bc1e1b1c811221121e22e1121e071e201f3022fd00e1e12bbbb21e8f421e9bc1e3b1c8,0x1e52e11e10bd40140f6802121e32e0b1b12b9242e3f281e02212e01221e301e821e2b11e1712e11e12e11e221eb212e11e171f6421bd01f3122da1e121e1f1e1,0xe32f431e221e321e022121e0b1122121e12e10e51e000110010e5100110010e1100112412e1110110101015120e7100110010e31e000110010e1100114414e11,0x1011010101414ba1e40bd0bdfd03b121e241e34f321e34118cacaa124e114414221e2241124424ba442241fd011d612fd011d721212141e0f3212121124112e1,120594]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2:List (List Nat):=[[y7,y1,y0,yB,y6,y3],[y0T,yf,y7,y1,y0,y2,y6,y3],[yf,y9,y7,y0,y2,y6,y3],[yt,yf,y7,y1,y0,y2,y6,y3],[y7,y1,y0,yZ,y4,y6,y3],[y7,y1,y0,yZ,y6,y3],[y7,y1,y0,y2,y4,yL,y3],[y7,y1,y0,y2,y0j,y6,y3],[y9,y7,yw,y0,y2,y4,y6,y3],[y9,y7,yw,y0,y2,y4,y3],[y7,y1,y0,y2,y4,y6,yL,y3],[y9,y7,yw,y0,y2,y6,y3],[y7,y1,y0,y2,y6,yL,y3],[y7,y1,y0,y2,y0x,y6,y3],[y7,y1,y0,y2,y4,y6,y0k,y3],[yG,y9,y7,y0,y2,y4,y6,y3],[yG,y9,y7,y0,y2,y4,y3],[y7,y1,y0,y2,y6,y0k,y3],[yG,y9,y7,y0,y2,y6,y3],[y9,y7,y0,y2,y4,yn,y3],[yc,y9,y7,y0,y2,y4,y3],[yC,y9,y7,y0,y2,y6,y3],[yt,y9,y7,y0,y2,y4,y3],[y9,y7,y0,y1e,y2,y4,y3],[y9,y7,y07,y0,y2,y4,y3],[y0K,y7,y0,y2,y4,y6,y3],[y7,yK,y0,y2,y4,y6,y3],[yc,yC,y7,y1,y0,y2,y6,y3],[y7,y1,y0b,y0,y2,y6,y3],[y7,y1,y0,y0y,y6,y3],[y7,y0d,y0,y2,y4,y6,y3],[y7,y3V,y1,y0,y2,y6,y3],[y7,y1,y2m,y0,y2,y6,y3],[y0T,yc,y7,y1,y0,y2,y6,y3],[y9,y7,y0,y1e,y2,y6,y3],[y9,y7,y07,y0,y2,y6,y3],[y9,y7,y1E,y0,y2,y6,y3],[y9,y7,y0,y2,y6,yn,y3],[yc,y9,y7,y0,y2,y6,y3],[yt,y9,y7,y0,y2,y6,y3],[y0l,y7,y1,y0,y2,y6],[y0K,y7,y0,y2,y6,y3],[yc,y7,yK,y0,y2,y6,y3],[y7,yK,y0,y2,y6,y3],[yc,y7,y1,y0,yB,y6,y3],[yc,yt,y7,y1,y0,y2,y6,y3],[y1f,y7,y1,y0,y2,y6,y3],[y7,y0d,y0,y2,y6,y3],[y7,y1,y0z,y0,y2,y6,y3],[yX,y1,yi,y8,y6,y5,y3],[y2l,y1,y0,y8,y6,y5,y3],[yr,y0,y8,y6,yl,y5,y3],[yr,y1,yi,y8,y6,y5,y3],[yr,y1,y0,yv,y6,y5,y3],[y1,y0,yq,y8,y6,y5,y3],[y1,y0,y8,y6,yO,y5,y3],[y0o,y1,y0,y8,y6,y5,y3],[y1,yq,y8,y4,y6,y5,y3],[y1,yq,y8,y6,y5,y3],[y1,yj,y8,y02,y6,y5,y3],[y1,y2z,y8,y6,y5,y3],[y1,yj,y8,y6,yO,y5,y3],[y0o,y1,yj,y8,y6,y5,y3],[y0o,y1,y8,y6,y5,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2:LN true stop_T 7 stop_d_7_2:=lSF (nl:=73) (nx:=stop_x_6) (dH stop_P 2081 27 [0x5b9545545e11f94b61b6f94b6f9414141515151e0f5715154521e2541145451154115e11f331c90504754dcb61e30bdbd01e051f571e251e28caca8b91e0da15,0x1151e22524f34154d7c911bb2b54b1f1bb148c824244f44441142424e0b1b144188411411214bb2b1b12e0f1bb58b12b14b1f1bb1f1bb1f1bb1f1bb18b1b1c8b,0x12e282828828f452b18b128422b12142422b1ab1e02a8182412b1b122b1b12b540bd0bd8f1f141010f6904e21b114484e182e0112b540bd048f1f10104f35442,0x241b114e114814e31182212112e1f4411f35811f58414b5b51cc14ca20bd04da4dede441ca411441454ca44ca44f58104482b5b51f5918220bd0bddadadedeca,0xca18caf45caca1e0f4681aca22cae0a44b580bd0bd8f1f8f46181010f78088224e01b11f1f84e22e2112f6a50bd05fbbfbb10105f47221b112e015a15e044511,0xa2212112e05f361055a21f47a11f365125ca8ca81cc510bd50551ca51155144cbb5ca2ca8cc5ca8454caca5caca55f6aafd041fd0410bd0bdaf371a1010fbc02,0xe11b1125e22e21121f6ba10bdbd0caca1caca11f37a1acafbdb522ca8fbdfbdca822acae055cae08ba1e144fd0441050bd151e244151285ca54150bd40114141,0x4ca48b91e0da14141e241e10bdbd08aaf48181f381e1ca1e4b21e2fd0451f18ca2121ca81e2ca1181fd0460bdbd0455481ca1e0f791e2f791f18ca2121ca81e1,0xc611ca101e1414110e41e885ca5110114141e30e41e84ca4811001001e1001e100110012112511241e351e2f49121cc1200100110011001e1001e04114411441,0xe341e2fbc1f5a1d71f062bbb12f5a15bb2a4d71b520204242bb10102f482e112e0421e02b1112b1b12112e042242e144f95f0c8d722f958f958f951f95fd04b1,0x28bbbbc8212121818181e0f3812812882282212d7122c822811bb21128bb1e2bb11200100110011001e1001e02112f34112f061e3c61e2ca121ca120e21001e4,0x4151e52b1b121e141e2001010e01010e040e0140f52001e0bd412b1b1240f6600d64b1b1040bd047a4f2fbd001b601e1a1a110e41e021e88cacaa11011a1a1e3,0xe41e1f6c1f7a1e58caca8f551e2011ca1e0ca110e21008aaf491e721ca81e3ba1e1abcfd04410bd0bd21e0a1e3af321a128cacaaa1a0bdbd011f201f57a18ca,0xca8b91e0da1f2811a1e2481fd0460bdbd08aaf4a81f38ca1e0f791e2f791f18ca2121ca811c61e0ca1128281e12e11e67142241ef6021e70e51e0001e000110e,0x5100110010e110201012a12e110510101f49120da401e24bcf294a4fbc4fbc7411441441440e7100110010e31e0001e000110e110f680101a414a4a10410101f,0xbc1f394f944b6144f2944151e3454f334c9b944f2021144114412bbb12f391c9bb2f6d1a4d702401e42121e52b1b1271e02121e122110e7100110010e51001e0,0x11001e00201012f6d12e110c610101ca12b520204242bb10102f4a2e112e0421e02b1112b1b12112e042242e14421121db1e12e11e1272fd04d1e221e021e0,0x21e001b1b011221e421e02121e00101b1121e60f1e1e100221101e1001100121e2021200221e0021220e02021e20101e4f16272e21101e021e4f23f4212121e0,0x12db1121e32121e12121e1f17272e31e7f4ff43120121e002bd0e420020e1f1a0b12060e210e04242020e22b1b12201010410e0210020b104202001010baf2b,0x37373ba62317100b1b1b57b5336ba6231310e27102b1b121e421e1361e021e031e07101b1121e931b510770b5b1b1cf1e03110e040e34bd0040e1f1d0b170e,0x2110e2b14252430e32b1b12020e1bd0e5bd0e6f240e1b10060e210e010e9b10f7b2420e12b1b120e12b1b120e220e67030700b103272330e5b1e10b11e1f5b1e,0xf60b91e201e0b1b01e50e1b1e11e50ea70e0707100b10b5362320e5b1e10b10e17072230e3b1e11010e1701170e3b10b1730e0b11e861e5011b11ef70b510770,0xfd04fb1b1fd04f1e201e10b10b1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3:List (List Nat):=[[y1,yj,yv,y8,y6,y5,y3],[y1,yj,y8,y6,ym,y3],[y1,yY,y8,y6,y5,y3],[y1,y2A,y8,y6,y5,y3],[y1,y0,y8,y6,yL,y5,y3],[y1F,y1,y0,y8,y6,y5,y3],[yC,y1,yi,y8,y6,y5,y3],[yA,y1,y0,y8,yE,y6,y3],[y1,y0b,y8,y6,y5,y3],[y9,y0,y8,y6,yl,y5,y3],[yc,y1,y0,y8,y6,yl,y5,y3],[y1,y2B,y8,y6,y5,y3],[y1,y0,y3W,y8,y6,y5,y3],[y1,y0,y8,y6,y2C,y5,y3],[y9,y07,y1,y0,y8,y6,y5,y3],[y9,y0P,y1,y0,y8,y6,y5,y3],[y0P,y1,y0,y8,y6,y5,y3],[y1,y2D,y0,y8,y6,y5,y3],[yc,y9,y1,y0,y8,y6,y5,y3],[y1,y0,y0F,y8,y6,y5,y3],[y0l,y1,y0,y8,y6,y5],[y1,y0F,y8,y6,y5,y3],[y1A,y1,yi,y8,y6,y5,y3],[y1A,y1,yi,y6,y5,y3],[y2E,y1,y8,y6,y5,y3],[y1,yi,y8,y6,y5,y1G],[y0l,y1,yi,y8,y6,y5],[y1,yi,y0a,y8,y6,y5,y3],[y1,yi,y1g,y8,y6,y5,y3],[yt,y1,yi,y8,y6,y5,y3],[y1,yi,y8,y6,ym,y5,y3],[y1,yK,y0,y8,y6,y5,y3],[y1,y1H,y8,y6,y5,y3],[y1,y2F,y8,y6,y5,y3],[y1,y0,y3X,y8,y6,y5,y3],[y1,y0,yv,y0a,y6,y5,y3],[y1,y0,yv,y1g,y6,y5,y3],[y1,y0,y8,y0c,y6,y5,y3],[y1,y0,y0a,y8,y6,yO,y5,y3],[y3Y,y1,y0,y8,y6,y5,y3],[y1,y0,y8,y6,y0O,y5,y3],[y1,y12,y0,y8,y6,y5,y3],[y1,y13,y8,y6,y5,y3],[y1,y0,y3Z,y8,y6,y5,y3],[y1f,y1,y8,y6,y5,y3],[y1,y0z,y8,y6,y5,y3],[y1,y0,y2G,y6,y5,y3],[y0n,y1,y8,y6,y5,y3],[y1,y0,y8,y6,y5,y0J,y3],[y1I,y1,y0,y8,y6,y5,y3],[y40,y1,y0,y2,y4,y5,y3],[yp,y1,y0,y6,yl,y5,y3],[yp,y9,y1,y0,y6,y5,y3],[yp,y1,yi,y6,y5,y3],[yp,y1,y0,yE,y6,y5,y3],[yM,yp,y1,y0,y6,y5,y3],[y1,y0,yB,y6,yl,y5,y3],[y9,y1,y0,yB,y6,y5,y3],[y1,yi,yB,y6,y5,y3],[y1,y0,yB,yE,y6,y5,y3],[yM,y1,y0,yB,y6,y5,y3],[yf,y1,y0d,y0,y2,y6,y5,y3],[yf,y1,y0,y2,y6,y5,yu,y3],[y1,y0,y2,y2p,y4,y5,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3:LN true stop_T 7 stop_d_7_3:=lSF (nl:=73) (nx:=stop_x_6) (dH stop_P 1973 20 [0xf7bb520207f6101160711771b571122bbbb332207702b1b12273277cf9220ef8020e590e4b10e12e10e1b12b1e10e1b1e2200b10ef10f500e210e210e010e9b1,0x2e10e1202b1b120e12b1b120e11efb0b91e501e0b1b01e502702b1b121e201e10b10b12210102e4b52e0b5b02b1121b52e0d22e0b5b52e0b5b02b11212e1077,0x2b1122b51e421e021e021e021e07101b1121e62172e01e021121e221f1c1e12e11e123231e621e0b11b1b011221123110e0121101eab1b11b61e12202202ef6,0x12e01202e002e0b12b12ebb5e12e5b521e0f4b1e121e300f19f191e4001e1001eff001e8011b11e402fd00e02e11e503021ec01e40022101e27101b1121e102,0xb502e11e001ec231e000b1b11e02b61e501b11b121e1f552f4b1e3f5610012e11e422107702b1b120e1f4b2e1daf671e100221100221010e422003702071701e,0xb10b11e100b1b111071121e1f281e4001e001e00b51e201001e60e12e110101e201010101e02212e712212e112212212121e2221221e222112b52e11122112,0xe117171e501e60f101ea01e801101e40e12e11e50e11e57e123321e92171711f96df112f5c1e17e1cf3391e2b91e27e1cf33cf1ef51733710e110e2711001e20,0xb10e010101e200100101017710e170b1e11101101b11b10e11efa0df1e371e0b111cf1e17e1cf33cf1e573371e2cf1b02e11e123231ef40f5c1e571e172721e,0x1001f6e1f167f3f101717007b922077007b1e07e017312e03322772772e11212e21cf2b01b112cf2e0b1b1cfb1b0b12e01b521272fd0532e3cf22cf1e121f1c2,0xe2127271e621e0b11b1b01122121127001212e072e0172ce1212007b1e02e6171272232272e00020e120020e1f680220e01e1201e00210e120b101e100221e70,0x1ef3001e801101e40e12e11e50e110010010101e2001001010e3711001e200b10e012710e170b1e11101101b11b10e2b11ea231e400b1b11b61e001b11b11100,0x11221f4c1f177f510031312e11766173227e11b57b537112e0332772e31212e512122122cf2e09221b52b01b12e0cfb1b1212b5b52211272fd05422cf22cf0e0,0x20e5f620b10020600101f6e2020e0b1b12060010f4c22010410e0210020b10bd00200620e01b5620601e421e021121e021e071011b111221e72132e01e021221,0xe021001e001e40f2c01e5001e000b1b11e2001e8021101010e370e1f2530e020e0402010710e021e020b101e100b1b111071130070040407070e0700f4040b10,0xe13173710173003b1e1377330770cfb1b1b607707b1b170b10b100101040407b63770101007700b1b100173112202b1b1277330770cfb1b1b6120201e3221120,0x2e0022b12b1212121e22212212121122112e517171212e402202ef6012e01202e002e0b12b12ebb5e12e5b52efc012ec12e012e5b5e12e5b5220e120e0212e01,0x22002b1e1220202020e0200220b102e102202b1b120b5b502b1b120b10b100221010e072002ceb52e2b1b172e1ceb52e40e12207012b1121e421e0212121e0,0x71011b111221e500b1b11e001e021001311310010e051e0002b1b120e31e141e1231ea41e1231e32171b813121231e241e12131e071713121e47f321141121eb,0x3e51ef513e11e0ba31e7231e371312171137e0273317b81372727337711233271e07d61e07171ec531e5531e371b6131c91e051315141e0717131c91e47f571e,0xf127e1b83351e573371e6531e15b61e37131c9171e07b6137e0573737e057e211b63377b601e3717012002c511f3402c50020022d0f261211010e3431310404f,0x3a0010e11101102b1b12]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4:List (List Nat):=[[y2H,y1,y0,y2,y6,y5,y3],[y41,y1,y0,y2,y6,y5,y3],[y0,yq,y2,y4,yu,y3],[y1,y0,y00,y02,y6,y5,y3],[y0o,y1,y0,y00,y6,y5,y3],[y1,y0,y2,y4,y42,y5,y3],[y1J,y1,y0,y6,y5,y3],[y0,y2o,y2,y6,y5,y3],[y1J,y1,y0,y6,yO,y5,y3],[y2I,y1,y0,y6,y5,y3],[y9,y1,y0,yZ,y4,y6,y5,y3],[y1,y0,yZ,y6,yl,y5,y3],[y9,y1,y0,yZ,y6,y5,y3],[y15,y1,y0,y2,y4,yL,y5,y3],[y9,y1,y0,y2,y0j,y6,y5,y3],[y1K,y1,y0,y6,y5,y3],[y1,y0,y0Q,y2,y4,y6,y5,y3],[y9,y1,y0,y2,y4,yL,y5,y3],[y1,y0,y0Q,y2,y4,y5,y3],[y9,y1,y0,y0Q,y2,y6,y5,y3],[y1,y0,y0Q,y2,y6,y5,y3],[y9,y1,y0,y2,y6,yL,y5,y3],[y15,y1,y0,y2,y6,yL,y5,y3],[y1K,y1,y0,y6,yL,y5,y3],[y2J,y1,y0,y6,y5,y3],[y9,y1,y0,y2,y0x,y6,y5,y3],[y9,y1,y0,y2,y4,y0k,y5,y3],[y9,y1,y0,y2,y6,y0k,y5,y3],[y9,y2n,y1,y0,y2,y6,y5,y3],[y1,y0b,y0,y2,y6,yl,y5,y3],[y1,y0,y0y,y6,yl,y5,y3],[y9,y1,y0b,y0,y2,y6,y5,y3],[y9,y1,y0,y0y,y6,y5,y3],[y0R,y1,y2,y4,y5,y3],[yC,y1,yK,y0,y2,y6,y5,y3],[yt,y1,yK,y0,y2,y4,y5,y3],[yc,y0R,y1,y2,y4,y5,y3],[yc,y1,y0d,y0,y2,y4,y5,y3],[y2K,y1,y0,y6,y5,y3],[y1,y0z,y0,y2,y6,yl,y5,y3],[y07,y1,y1E,y0,y2,y6,y5,y3],[y9,y07,y1,y0,y16,y6,y5,y3],[y9,y1,y0,y16,y6,y5,y3],[yc,y9,y1,y0,yB,y6,y5,y3],[y9,y1,y0z,y0,y2,y6,y5,y3],[y1,y0,yv,y6,y5,y1G],[y0l,y1,y0,yv,y6,y5],[y0R,y1,y2,y6,y5,y3],[y1,yi,y0,y2,y6,y5,yu,y3],[y1,yK,y0,yB,y6,y5,y3],[yt,y1,yK,y0,y2,y6,y5,y3],[yc,y0R,y1,y2,y6,y5,y3],[yc,y1,y0d,y0,y2,y6,y5,y3],[yc,y1,y0,y2,y6,y5,yu,y3],[y1,y0,y43,yE,y6,y5,y3],[y2L,y1,y0,y6,y5,y3],[y1,y0,y2M,y6,y5,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4:LN true stop_T 7 stop_d_7_4:=lSF (nl:=73) (nx:=stop_x_6) (dH stop_P 1125 92 [0x10013113140f3a00110e111041e0002b1b120e140031001311340f3a0e041e0002b1b120e140040e7f2a2f2a20e12b422b420ef212c4ccc42b40e7303e30e231,0xe130e83b1b130e33ba7310101010e47b1b1c700101013370e111010e07001010e0443131001010e31102b1b123003e0231331300103303e20307040e0400430,0x303e103303e107703e103031e3b51f5b1e50e13b1b131ef310e13e10e114040443e30e27703e10e520010e010efa02e10e12e10e12e10e138bb2b88f4411282b,0x88b888dede113232a88a118118241122b1f1bf1bb12b1b12dedeb8832238832e0b1f1bf1bb12b1b12882b828e1f02f45dede11acacaa11dede104f694181201f,0x35413e32313313e013eb4e73e243ebf21b8f21b83e2c63e11881132148201f58410104e131b1144133114410770211284dede201f59101088dede31b1122fd05,0x88183118210770211244dede201f464108f784223e08381334e3343e9f21b8f21b83e1b830e520010e010ef802e10e12e10e12e10e11312f4751a2f3652f3755,0x2f6b212100112241e7221231f0781e2321e771b81e031e02f18f18121323f482121221e021313121e07171e031e021e47f381122f1281e3771e97e1b833b81ef,0x61733701200331f5a332012004f063321e3313137373e1a1e4012002f06b6008b6b62b62b671b80010770b6c9c67e080b607080e0c600c6c90807b6b870770c9,0xb6c9b607707b87c907072121001122442cab12c91ca2a351e1f6c1e251e0315141e0010131c91e60f7a1e10011511f201e021323f4a21212241ef60b01b01e3b,0x51e237373e11ef1073371e12e11e523231ef2021e221e032321ef10f7c1e27e1b8cfcfb81ef317e102f2d201012d0221213e145b84e1b5f293e0411451e05414,0x77b6433c901e20120043f39f18bb21e3b81c2a17e1b8e1131a1e5012002c5f6d02c520022d0f2e121e9531e20015b61e301b11b110110e520010e010efa02e10,0xe12e10e12e10e1202020202020e0200220b102e00012e10022002b1b12212e0102202b1b120b5b502b1b120b10b1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7:List (List Nat):=((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ (stop_d_7_3 ++ stop_d_7_4)))
theorem stop_l_7:LN true stop_T 7 stop_d_7:=(LNa (LNa stop_l_7_0 stop_l_7_1) (LNa stop_l_7_2 (LNa stop_l_7_3 stop_l_7_4)))
def stop_x_7:=t16 stop_d_7
set_option maxHeartbeats 0 in
theorem stop_n_7:313=stop_d_7.length:=by decide +kernel
def stop_d_8_0:List (List Nat):=[[y1,y0m,y2,y8,y4,y5,y3],[y1,ya,y8,y6,y5,y3],[yg,y1,y0m,y2,y4,y5,y3],[y1L,y1,y0,y2,y4,y5,y3],[yS,y1,y0,y2,y6,y5,y3],[yS,yV,y1,y0,y2,y4,y5,y3],[y1,y0,y2,y4,y44,y5,y3],[y1,y0,y0m,y2,y4,y6,y5,y3],[y1,y0,y0m,y2,y6,y5,y3],[yk,y1,y0,y0m,y2,y5,y3],[y1,y0,y1B,y2,y4,y5,y3],[y1L,y1,y0,y2,y4,y6,y5,y3],[y1,y0,y1B,y2,y6,y5,y3],[y1L,y1,y0,y2,y6,y5,y3],[y0,ya,y2,y4,y5,yu,y3],[y45,y1,y0,y2,y4,y5,y3],[yo,y1,y0,y0u,y6,y5,y3],[y1,y0,y0u,y4,y6,y5,y3],[y1,y0,y0u,y6,y5,y3],[y1,y0,y2,y4,y1M,y5,y3],[y46,y1,y0,y2,y4,y5,y3],[y1,y0,y2,y4,y47,y5,y3],[y1,y0,y2,y1h,y6,y5,y3],[y2q,y1,y0,y2,y4,y5,y3],[yV,y1,y0,y2,y4,y1h,y5,y3],[y1,y0,y2,y2r,y4,y5,y3],[y2N,y1,y0,y2,y6,y5,y3],[y1,y0,y2,y4,y17,y5,y3],[yJ,y1,y2,y8,y4,y5,y3],[yJ,y1,y0,y2,y4,y6,y5,y3],[yJ,y1,y0,y2,y6,y5,y3],[yk,yJ,y1,y0,y2,y5,y3],[y1,y0H,y2,y8,y4,y5,y3],[y1,y0H,y0,y2,y4,y6,y5,y3],[y1,y0H,y0,y2,y6,y5,y3],[yk,y1,y0H,y0,y2,y5,y3],[yo,y1,y0,y8,y6,y5,y3],[yo,y1,y8,y4,y6,y5,y3],[yo,y1,y8,y6,y5,y3],[y1,y0,y2,y4,y6,y1M,y5,y3],[y2O,y1,y0,y2,y4,y6,y5,y3],[y1,y1C,y0,y2,y4,y5,y3],[yC,yo,y1,y0,y2,y6,y5,y3],[yt,yo,y1,y0,y2,y4,y6,y5,y3],[y2s,y1,y0,y2,y6,y5,y3],[y1,y0,y2,y6,y1M,y5,y3],[y2O,y1,y0,y2,y6,y5,y3],[y1,y1C,y0,y2,y6,y5,y3],[yo,y1,y0,y2,y0p,y6,y5,y3],[yt,yo,y1,y0,y2,y6,y5,y3],[y1,y0,y2,y4,y5,y48,y3],[yp,y1,y0,yh,y4,y5,y3],[y49,y1,y0,y2,y4,y5,y3],[yf,y1,y0,y2,yh,y4,ym,y5,y3],[y0,yq,y2,yh,y4,y5,y3],[y1,y0,y2,y4a,y4,y5,y3],[y1,y0,y2,yh,y4,y02,y5,y3],[y1,y0,y2,yh,y4,y0S,y5,y3],[y1,y0,y2,y4b,y4,y5,y3],[y1,y0,y2,yh,y4,y0j,y5,y3],[y1,yw,y0,y2,y4,yl,y5,y3],[y1,y0,y2,yh,y4,y0x,y5,y3],[yG,y1,y0,y2,y4,yl,y5,y3],[y9,y0,y2,y4,yl,y5,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0:LN true stop_T 8 stop_d_8_0:=lSF (nl:=313) (nx:=stop_x_7) (dH stop_P 3964 23 [0xe890ef1010e010e270e6bb0e240e0c2f100e945540e19b1b150e14b1b1b40e2b40b792902092020e0b700b720202602069f1609090f100e092092b00929202b,0xd02e10bdbd02dbdb20bd020e340010404e10040e04e10ef7010e010e630ef304e10e2cb110e11143441e14450e24747004e03434810101e30110104104101014,0xe01414e01404404e111911410101919141014140da0b8110e1114b94a1e3559c249151e00e049151600574700485bb4bb5810101e3011010bc10bc1010155415,0x15541505404545144101019191b8101b81b80da0b80e05074070e010017b61e00010e38b1b1b610010503001b601e0030c90e1b6b60010104040e24040410041,0xe14004404004404e234e034104404e104f03044014cc01440e2c40b80e244004e1004741004e0343480c40b81010e913140c2004e60100101104f030e111011,0xb8cc0e1110e03080e144040e34b1b1c70e1b4b1b1b40c70e210e010ef50a07010090f100e14a4a00a0e04b1b1a010e21010f030e010e3bb0e080040e9c7b1b1,0xc70e2c70e14e10104010e040e040e04e30e210e010ef10403010e540e04e1010e210e330e080eac51ef114131e141e441e007704e11ea61e571e001e13b01e18,0xb31ef4007071e5415010010077043381e74114411441e341e2b8101b81b81b8101b81b81ef11a1b91e191f161e3a1e007704a4a1eb71e001e1bbb01e18bf1ef1,0x707110e1114b94a1e19c29c20e2da7470048b8bb4bbb8810101e3011010bc10bc10101a94191aa41a0a404a4a144101019191b8101b81b80da0b8080e4b62b,0x620e1b40030e32b422b420e7c50e9b30e480eff02c9ccb62b40e5b40e510e21030e010e010e21010e04010e670e030efc042420e12e10ef0024420e620e060e0,0x20e020e820e020e320ef2020b70e12e10e12e10e220e92e10e1101010101210121011011010510510100251e1522351213233102302e11012200121be101be20,0x110e2202100105bd1500123db15221bd10131203022020e22020e0b700b72020026206b52b5202bd02e10b2202be0e22020bdbd02dbdb20bd0210101e301101,0x10011001051051010123115235123251e102302e111a1153e0101013120e01510131200275700282323250302110e1110e051e30e1110050e830e0510101e600,0x1001010100113310e13e111011010101010101013130e110101e30110110011001041041010133113e113e11e103303e111a11311351133101013130e0131013,0x13003733003e5030310101e300110011011010a10a10101223122a2ba1e23233102302e11132a113a3f171331010131213162a0e01100273700282bb2bb2a1b8,0x1013120302110e1113e11e13351316330e011003733003e510101e301101041041010133113e1103303e111a3f1713131010131313101313030310010203001b,0x8010e1270e133110302001010e0ae07110010101010e48b1b1a1010110110110011001e200100101010e0310e051e23310e13e10e01105f23101010101010110,0x50010160e830e05101013130e41e20e0f230010161100a0010160e8bb0e0810101e600100101010501015310e13e1103101010101010131b80e13030e230030,0x3100310e14004303003303ea103303e103f4f033013d501330e23030e233003e1003731003e503030e110e0100fd0200e7bbb00efa030e0f1af2b0e935530e1,0xb4b1b150e13b1b130e2b40e03100d5001101103f4f0e1110110b8d50e1110e13b0003bf0e730f1a003e60e233030e33b1b130e13b1b13030e2bd010e0d50e116,0x10d50e010e4bbb00e18bf0ef60b50f2b0e13a3a00a0e03b1b130030e9c7b1b1c70e2b50103010e33e1030e030e03e30e23010e210e43b00e13f000ef8030e03,0xe10ea30efb010e01010e050e6bb0e250e05f1d0e952520e1502b1b120e12b1b120e11010e81701100101105b50e1110110b8b50e1110e0308205005252323203,0xe135030e32b1b120e12b1b12010e010ef701070e0a010e21010b50e010e3bb0e080020f1d0e1a2a20e1a02b1b120050e92b1b120e610501003e1050e2335335,0x10e010ef301070e03010e210e330e080e7303e10ea2e5bc0b5220b5220b502060202e002e200292e10202020e020022020e12b52e0b522002e0bd002e6b52e1,0x2202e10bdbd02e102020551e102200121120110f1a0e050250b021010121012101e20510510101522551215233102502e1100105bd1500123db15221bd10131,0x203020992bcbc0f24202f610f2b0e0f1d02b00b0220202020e0b700b72020f502b5202bd02e10bdbd02dbdb20bd021eb2112511231e751e0331e0001b8101b81,0x21001b81013120770833501e001501a0150e23031e73113311331e331e20101313101013131ef1151e031ea61e571e001e031e081e75102302e11ef400302200,0x22a22a20010012e112332211232210032011221e02e0321212313232e1b02e081212e532e0331e02122305503f0d32112b811231b08231e4b51e2b21e261e301,0xe001e1bbb01e18bf1ef60b51f241e50e13e11ef100e110101e301101100110010a10a1010122a121a2aa12a2ba1e102a02e1155ae0f1710101a120e01b8101b8,0x120027a700282bb2bb2a0b5020e01e00e0f2300a0e8bb0e0810101e600100101010b50101a310e13e1103101010101010131b80e11ef11ba1e0a1e061e2be1e5,0x71e001e0bb1e081121f611e5a102702e11ef10070221e12121e421a0101e4c7272e2121e52121e0221e9bd1012121120022a22a20010012e233230bd2011221e,0x2e0821212b81c7272e1b02e081212e582e0331e02122f180e150ed10e010e932320e130e1501002522520e810e010ea10501002353250e0b00ed30e07114e01,0x41441e14e0141914e114e5141414ba1e244144141414e01414e114e51141411ba1a1a1a14141414b4bad2ba0e331e10e0110300110e830e0310101e600100101,0x100113310e13e111011010101010101013130e1300b605408b0f3f11f511b60e830e14e100a0e04a4a0010e1100160e110ef11f040e830e24c44cc0e2cc0efc,0x30e214e10e14a4a0ef0010e0f62010e210e080e030e34c44cc0e71010e03004e11710e1101030401310e01410e4b8030e31104bb480e31010e03005e017150e,0x1101030501510e01510e4c9030e31105bb580efc030e214e10e14a4a0ef0010e08010e680e010e348480e14e084810104e13434e11414e184141814e03443131,0x401410308b58f3bc933c94e08077041158d21010224b84e3184114412114002004110770453232484484e1ac4b8b5b82332dede454a5a1010553535e0151544,0xa51a153553151030131050b6f6aab6c933c95e08077051141001551a511551211300200311077044225b85532324548a544aa5a55b6b8b5b623321ee61ef200e,0x1b8f19f19b81eff001e10e1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1:List (List Nat):=[[y1,y0b,y0,y2,yh,y4,y5,y3],[y0,y2,yh,y4,y5,yu,y3],[y1,y0,y2,y4,y5,y2t,y3],[yr,y0,y2,y4,ye,y5,y3],[y1,y0,y8,ye,y6,y5,y3],[y4c,y1,y0,y2,y4,y5,y3],[y08,y1,y0,y2,y8,y4,y5,y3],[y08,yg,y1,y0,y2,y4,y5,y3],[y0,yq,y2,y4,ye,y5,y3],[y1,y0,y2,y4,y4d,y5,y3],[y1,y0,y2,yZ,y4,ye,y5,y3],[y1,y0,y2,y4,y4e,y5,y3],[y1,yw,y0,y2,ye,y6,y5,y3],[y1,y0,y2,y1N,y4,ye,y5,y3],[yG,y1,y0,y2,ye,y6,y5,y3],[y9,y0,y2,ye,y6,y5,y3],[y1,y0,y2,ye,y6,yn,y5,y3],[yc,y1,y0,y2,ye,y6,y5,y3],[y08,y1,y0,y2,y6,y5,y3],[yt,y1,y0,y2,ye,y6,y5,y3],[y0,y2,y4,ye,y5,yu,y3],[y1,y0,y2,y4,y5,y4f,y3],[y1,y0,y8,y4,y6,yd,y3],[y1,y0,y8,y6,yd,y3],[y1,y0,y2,y4,yn,yd,y3],[yH,y1,y0,y2,y4,yd,y3],[y1,y0,y2,y4,y0w,yd,y3],[y1,y0,y2,yb,y6,yd,y3],[yp,y1,y0,y2,y4,yd,y3],[y1,y0,y2,yB,y4,yd,y3],[yf,y1,y0,y2,y6,yd,y3],[y1,y0,y2,y4,y6,yn,yd,y3],[yc,y1,y0,y2,y4,y6,yd,y3],[yx,y1,y0,y2,y4,yd,y3],[y1,yi,y0,y2,y6,yd,y3],[y1,y0,y2,y6,yn,yd,y3],[yc,y1,y0,y2,y6,yd,y3],[yx,y1,y0,y2,y6,yd,y3],[y0i,y1,y0,y2,y8,y4,y5,y3],[yr,y7,y0,y2,y8,y4,y5,y3],[yr,y7,y0,y2,y4,y5,y3],[y7,y1,yj,y0,y2,y8,y4,y3],[y7,y1,yj,y2,y8,y4,y3],[yF,y7,y1,y2,y8,y4,y3],[y7,y1,y0,y8,y4,y6,y5,y3],[y7,y1,y0,y8,y6,y5,y3],[y7,y1,y0,y2,y4,yn,y5,y3],[yH,y7,y1,y0,y2,y4,y5,y3],[y7,y1,y0,y2,y0a,y8,y4,y3],[yA,y7,y1,y0,y2,y8,y4,y3],[y7,y1,y0,y2,y4,y0w,y5,y3],[yg,y7,y1,yj,y2,y4,y3],[yg,yF,y7,y1,y2,y4,y3],[yA,yg,y7,y1,y0,y2,y4,y3],[yg,y7,y1,y0,y2,y4,ym,y3],[y7,y1,y0,y2,yb,y6,y5,y3],[yp,y7,y1,y0,y2,y4,y5,y3],[yV,y7,y1,y0,y2,y4,yb,y3],[y7,y1,y0,y2,yB,y4,y5,y3],[yf,y7,y1,y0,y2,y6,y5,y3],[yf,yV,y7,y1,y0,y2,y4,y3],[yf,y7,y1,y0,y2,y4,ym,y3],[y7,y0,yq,y2,y4,y3],[y7,y1,y0,y2,y00,y4,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1:LN true stop_T 8 stop_d_8_1:=lSF (nl:=313) (nx:=stop_x_7) (dH stop_P 4466 122 [0x1010242bb4bb4e3128b4421131120030021e0441077014544118432324e28228434438b58cb23328cb0e68c6b4f3fb40e1ce0e28e1d080eb10e010e980e51060,0x10e080e988d08e00e580ef21c6b4f51b40e230e258e10ef4010e0108e20e410e260e010e11e0001e00e0101e00e010190e51001144110e0150e145451101101,0x10110101010101501010151510010015010e3100100150105155151e0f2c10510510101e150205121124110024002252db21510205121911241102502e1151b7,0x12161506150f25120b015021bd101db120bd020e351e30e1110050e830e0510101e6001001010100114410e1454511011010101010101015150e420310010e12,0x50e15dc051103020015dc010e3141e000b1b10405f250015510e150be0b8b1b15110e14a0e1330e04031001041103081001e04014410e14b1b1b80e1140100f0,0xf400110e73e1030e340e03e10e310e11001be0e110efd040e23e10e730e3cc0efb03e1030e210e13e10e410e010e840e23e10e210e040e030e310104343e04e1,0x3e0131343448443384f404e08bb4881441411800800411077051154e0b54f3c4338dede0efb03e1030e210e13e10e410e010e840e23e10e640e010e310103324,0x2b84e3148f40441121140020041e0b841077045223232484e18bb4e0334e0822bb4b84b82332dede10103353e055331313e453a35abb53313313113003003110,0x3703113355ce5f0f3e11001551a5121130020031e0b85107704433252b855223232454854abb54533aa455a22bb5b85b82332b881ed61eaf2c1e80e1b8f19f19,0xb81e5c11ef6001e90e11e95011211251e041e651e0441151e5201e150171b81b8121412077085b8514101e34151e04103101e04107704b8481e5411431141e64,0x1e141e271b8131b80e3a0e0b5110e0d500101e000bd0010161e00e0bb0e0810101e271e00100100101010f250101b8b810e1b8b1b1b810be101010101101101b,0x11b80e118101e1455481fbe1e0bb102101e08107701e92112b8121f0781e3c61e381e271b81bb121811f18f180e1f01b8b8b40e2b40e1f010e28c6b4b4cc80ef,0x9080e310e01008b8f01b88f010e410be0010e080e9f010ef21f01b8b8b40e230e258b4b480e810e010e8808b8b880e410e260e01001251251212121512151e15,0x5612121e15224512141244114627252252d021512255121be151be244115627252e115615761576125d0152217171d0122762e0b722b72e2b72b76b762e266b5,0xf262b52f2d66262622d02d02f2eb22b52be6626262e16e12d0d02266212121e720112055ba12121241152451e14ba27252e111ba1154e017171ba125e0171715,0x125ba20702528252d02527ba21150501144551e35544115e1b970705e085e0d05514141e555b9151515411454154b97755454511b911517171b91b917171515b,0x97b9714141e740114044ba141414e01414e114e11e144774ba4e111ba1141145114417171ba1ba4e017171414e070704ba4e0a4e0aba7ba712121e32011201e1,0xbaaba12121224121e141244114ba272ba2e11142ba114ba4f411441ba717ba1ba1214162ba44b9114ba20702ba282a2d02a17171fd0671227ba2114040114e11,0xe144514164e2114470704ba4e0a4e0a14141141141e144ba141414e01414e1144774ba4e111ba4f41141417171ba1ba17171414ba7ba714141e35011501e155b,0x9151514544144551e2454154b9775545454e011b95f64151517171b91b9115e215165b970705e085e0d05517171515b97b971140401e455b9f644b915161155b,0xa4b915164b970705b9485d04b55814141e5b9bcb91bc1bc155415115541514b9775b945451441b9717b91b91b917171f961fd068b97b971ea7211251e141e277,0x1e251e044171e05b917171fd0671214417171fd06712700785d051e341541ba41570074d0481e67411441e141e0771e241e071e07171f961f7d17171f2a1f7d1,0xe751ea61e501e071e0d01e081eb71ec5117272e21ef4027721e2f521e0bc1ed71e3b91e2b21e261e301e071e1d0d01e18bf11b51f261e2a1e27e14a4a1e571e9,0x7e112121e7201120baaba1212122ba121a1aa1e2baba272ba2e1155babaaf411ba717ba1ba12ab9a17171fd06712baba20702ba282a2d02a27ba21140401e2b9,0xb5b9f64aaba4b97070b9b948b5d04b5b5814141e5b9bcb91bc1bc1b9b541b911aa1a14b977b9b94a4a1441b9717b91b91b917171f961f7db97b971e7ba1e061e,0x2be1e501e071e0d01e081eb71e321f2d1e6a17272e21e571e927720e220113100105bd15010e03020e750e120e0b1b10505f2f0e15e102050e1b4b1b15500200,0x50e25bd0e260020e4250e150e120050e3250e05f0d0505f530e35e10e020550cc0e0b45f0d505500f0d020e160ef6060e550e8d10e8b40e15e10e050cc00b45f,0xd50ef30cc05005f0d5b40e0f0d0e0b40e250010020e62100f7710e4440e34100105614010bb02004040e04e2b1b150404f27004e1b4b1b150efc0b40e1f650e,0x6f040ea10e010060e3bb0e240e0f54f300e54554b4b1b154b1b1b40e9f310e210e21010e2560e3bb0ee50ea50eb50e05f1e0e552522b1b122b1b127703f1a202,0x535225015bd5bd05f255151bdb61e023320055202077157617115252414140f5424205b1b1512521be51be4152520010556615e00f422b1b12161b626b620660,0xb5f2b220029bdbd0f2f2202bdbd0f43bdbd0f5dbdbd02202b1bd0b0b122002002bd020f532bd020f660206e002620b10e1b5f552b52f560f270f302266020f1,0xe2b1e12f67b22b52be0f282266022b1b120f686e10f322b1b1202b160c8b127732231bab611551050525020bd5bd11233215bd01050157ba1755114242ba5441,0xba1b65515155002755762008b1b152bab625005e1bdbd5001001401e05415e0005755765008b1b157735531b9b611551e0b633c9157b917554545b951b91b615,0x15b6b9b6b90e020e5500100250e1500200100f5710e05f040e450e12410100b1b110100505f280e05615010bb025e1b4b1b150e051e100be001020410010e125,0xe15be050bb020e75dc10010015dc010e1141e0b1b10405f42001551c6b1b157734431baba11441030bd4bd04043311b833b81010147ba174e104114e1ba4151,0x41ba1ba4414144004764744004b1b1af63bad7ba004090e74060e010404e50ef60cb0e1f340ee10e210e3bb0ea4e1060e9504e2a4a0e9c00e210e010e3bb0ef6,0x14f0f4b40e14a0e1440e031e100f0b00104041001040bb080e11001e04014414b1b1f0f0e11001001401f0f40e920b6f63cbb60e0a0a4040e0828b1b5b1c420e,0x330e03001030e1100f4410e020e050a40408bbb5bbcb001010e01f4510f0f8067732231baba1030bd2bd020bd3bd1b8b81e023321010771ba7ba172211414142,0x4214ba1ba4f69441ba1ba410ba4b914002764762008b1b1a1ba1d62bad623004bdbd34340010010411454104e014004764744004b1b1a7734431baba11441e0b,0x433b444147ba174e5ba4f69441ba1ba1414b4bad7bab67441e17babab6714224b6ba1b6b610407250207442bab62771b6b610bd0bd1010b61b61e0bab61b61ba,0xb6b68b1b1b67735531b9b610505e0050bd5bd1551e0b633c91010157b9174e001155454544b95f35551b91b615e1105005755765008b1b151515b6b9b6b93005,0xbdbd3bdbd5001001e15b9f35b951015bab95104005764765008b1b187735531b9b911b8b81e0b833b8771b97b9175515514545441b91b91b91f58f59b9f33b94,0x57547450e0bdbd01001e1b6b91b6b68b1b1b6b67441e17b9b9b6714554b6b91b6b61b6b9b6b9771b6b611b6b61b9b60bdbd02002b6b60b6cb0224005b654b6,0x4500b628b1b6b1c42b6b933b6433b631b633b61b4b6f461b6e022b64545b6b6f59b61f781b6fd031c91b61b6e1b90cbd104d10060060e2cb040c40c440040f77,0xf654f3404e2c44f220e1404040400f47f3604f370c40f224c44f220ef0010ee10e010eb40e1504014e2a4a0e3f6bf480e610f380e010e0bb0e084c44c3]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2:List (List Nat):=[[y7,y1,y0,y2,y4,y02,y3],[y7,y1,yj,y0,y2,y4,y6,y3],[y7,y1,yj,y0,y2,y6,y3],[yk,y7,y1,yj,y0,y2,y3],[y7,yY,y0,y2,y4,y3],[y7,y1,y0,y2,y1w,y4,y3],[y7,y1,y0,y2,y4,y0S,y3],[yF,y7,y1,y0,y2,y4,y6,y3],[yF,y7,y1,y0,y2,y6,y3],[yk,yF,y7,y1,y0,y2,y3],[y9,y7,y0,y2,y4,y5,y3],[y7,y1,y0,y2,y4,y6,yn,y5,y3],[yc,y7,y1,y0,y2,y4,y6,y5,y3],[yx,y7,y1,y0,y2,y4,y5,y3],[yA,y7,y1,y0,y2,y6,y3],[yM,y7,y1,y0,y2,y4,y6,y3],[y7,y1,y0,y2,y4,y6,ym,y3],[y18,y1,y0,y2,y6,y5,y3],[y9,y7,y0,y2,y6,y5,y3],[y7,y1,yi,y0,y2,y6,y5,y3],[y7,y1,y0,y2,y6,yn,y5,y3],[yc,y7,y1,y0,y2,y6,y5,y3],[yx,y7,y1,y0,y2,y6,y5,y3],[y7,y1,y0,y2,yE,y6,y3],[yM,y7,y1,y0,y2,y6,y3],[y7,y1,y0,y2,y6,ym,y3],[yk,y7,y1,y0,y2,ym,y3],[y7,y0,y2,y4,yu,y3],[y7,y1,y0,y2,y4,y2P,y3],[y0n,y7,y1,y0,y2,y4,y3],[y7,y1,y0,y2,y4,y19,y3],[y7,y1,y0,y2,y4,y0I,y3],[y7,y1,y0,y2,y1D,y4,y3],[y7,y1,y0,y2,y4,y17,y3],[y7,y1,y1c,y0,y2,y4],[yJ,y7,y1,y0,y2,y8,y4,y3],[yJ,y7,y1,y2,y8,y4,y3],[yg,yJ,y7,y1,y2,y4,y3],[yJ,y7,y1,y0,y2,y4,y6,y3],[yJ,y7,y1,y0,y2,y6,y3],[yk,yJ,y7,y1,y0,y2,y3],[y7,y1,y0,y2,y4g,y4,y3],[y7,y1,y0,y2,y4,y2u,y3],[y0e,y7,y1,y2,y8,y4,y3],[yg,y0e,y7,y1,y2,y4,y3],[y0e,y7,y1,y0,y2,y4,y6,y3],[y0e,y7,y1,y0,y2,y6,y3],[yk,y0e,y7,y1,y0,y2,y3],[y7,y1,y0,y4h,y2,y4,y3],[y7,y1,y4i,y0,y2,y4,y3],[y7,y1,y0,y2,y4,y4j,y3],[y1O,y7,y1,y0,y2,y4,yb,y3],[yf,y1O,y7,y1,y0,y2,y4,y3],[y7,y1,y0,y4k,y2,y4,y3],[y7,y1,y2w,y0,y2,y4,y3],[y7,y1,y0,y2,y1z,y4,y3],[y08,y7,y1,y0,y2,y8,y4,y3],[y08,yg,y7,y1,y0,y2,y4,y3],[y08,y7,y1,y0,y2,y6,y3],[y7,y1,y0,y4l,y2,y4,y3],[y7,y2x,y1,y0,y2,y4,y3],[y7,y1,y0,y2,y2y,y4,y3],[y7,y1,y0,y2,y4,y1d,y3],[yg,y0f,y7,y1,y0,y2,y4,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2:LN true stop_T 8 stop_d_8_2:=lSF (nl:=313) (nx:=stop_x_7) (dH stop_P 4532 24 [0xba404040e2404004bd00410d70c44040e2404041004100404004404ea14e104f5a044014f3801440d70c30e04e4bb4e080e0101001040e8c7100f4710e4740e,0x37100f6b001101104f5a0e1110110f6cf380e1110bb0840f54004e50e14404004b1b1c7b4b1b1b40e590e110e0a0eec7010e0f36010e9f040e76010e0f480e11,0x6010f7a0e010e0bb0e0800f270f300e14a4a4b1b1a0040e1c7b1b1c70040e510401004e10404e30e590e110e040eac5010e0f37010ee4010e210e0bb0e080e34,0xe10e3600605d10b5d10e2cb050c40c45050e25050505005f31ac005e1b55b550f20f4a05f290c40b45c45b40ef0010ee10e010e950e110504005e1a5a50eb10c,0xb0e010e0bb0e085c45b40b9505040e2504005bd00410c40c94040e24040410041004040054044544541554455454505f39045015cb01550c40c90e04545e1bb5,0xe08001e000100f2000107100101105f390e1110110f6dcb0e1110bb080e230ea750e220500525242420e14504002b1b122b1b120e2bc010e110e0f4a0e110060,0x10e21010f7b0e010e0bb0e080e7a0ef30a0e720f1e0e1a2a22b1b120050e12b1b120105010e74e10504554550e2bc010e110e0f290e11005010e210e0bb0e080,0xe730ef8045450e110e0610e010101e30110110e01106001010e210e11100700101e00e1100117710e070700cccacacc1101101100110010101107110017170e0,0x70e071b8b811b8b61050bd771071154b91ba1d641ba1b607700bd30015ba507701b8b811b8b817e01141b91f5b1b91f061e1bdbd1e1001e251e401e4761e1001,0xb1187132231e7233211771e35142721e727b620e2bc1e40e0b2001010e0a0e0b2110e0b200101e00060010160e0bb0e080e41001e00e01010e110101e271e001,0x1010f420101d6f5b1c7b1b1d610be10101b11c71e50171e1070701be0160160707011001e1001e671e10b611d6f5811b6f061e3b21e2b11c71b11c70e030e61,0x1001030e4780e2100f4b10020b22f592cb2cb205408c70e1b6b20b61010e2101b20f5c1010e02b2b1c7b1828101f6e0cc1010e02c7b1c4b1828071e3a1e0b51,0xea01e0bb1e081ef60f431e40e1c7b1b1d61ef500e110e0610e010101e207110e01106001010e210e11100700101e00e110f6601017710e070700f02cacaf0210,0x71100110010101107110017170e070e0771e1bd1bd0101e03aa31e7cd33da1e5771e0b91e0b21e001e3761e10011b1c7118bfb51f5511a1e0477a1e7f4c7bb7e,0xa22a1baba11b8b810a0bd2bd020bdabd112f1fd62771abd010a01ba7ba1722a1a1e0a2ba255baaf691ba1bab9a1ba1d6a00276ba762008b1b1a2bad62300b5b,0xdbd3bdbdb5001b50e0b51bd11b5b9f35aba400b976476b5008b1b18773aa31b9b911b8b81e0b833b8771b97b917b5b91aa14b94a441b91b91b91f3af7cb9f33b,0x91e1bdbd1e1001e2ba1101e0be1e4761e1001b11871a22a1e72cfd621e1771121f561e1a1a2721e727d621010e11e601bc101e201e20e11eaf7e1eef681e3a1f,0xbf1e3c7b1b1d61ef30bb1e081e10e2bc1e40e0f7f00101bc0e0a0e0f970e0b20060e0bb0e080e41001e00e01010e110101e271e00101010f320101d6f3a1c7b1,0xb1d610b210101b11c70e5cf0eab00e110e0bb0ea80e210e0f80010e620e0f4c2f7c20e0a0f810028b1b1c7200b2010e010e610fc001002b1c7b1280060e5b6e1,0xb20010b20100b6bbb2b6c980e530e6b00e110e030ea10e0f82010eb50400c98b6bbc8b6010e010e760b40d10e2d10f010060060c4d108b30b4f440f01b4f46b,0x480088b3c4c4c380f4bf800f01f820e28c308b380088c4c3c48b380800ce50320530e2505005c825005450c4cb02b42020e220202100210020200255a052520e,0x2582252505a0550125015a0aa02a5125215525e0252566252542500254400210e1210e112b444014124e021242524260b5402040e24040d7022020e22020202,0x2b44404242242e0804f81044080224420ef4010ee10e010e7c6b4f78b40e0504008bbbb80eb8010cc01008bbbb80e0601060bebe0b60b60e2b60b600b6bd00,0xb610c40c980b60e2b6080b61008100c90800b6f450b6e24b65b64b65c9b6c9b60b2f5c0b6b201c6cc01b6c6080c90e0b68c9b6c98b66c9bbb61c960ef2010ef1,0x10e010eb40e1504014e2a4a0e3fd0fdf980e610fc10e010e0bb0e084c44c30c0404040e34004004bd00410d70c44040e240040041004100404004404ea14e10,0x4fd100044014fc101440d70c30e04e4bb4e080b3b30c4080b4040e2cb0440404040e240404c48408804c4840b4404e10fc2f9904f9a0e1f7704100105f761401,0xbbc8002b40e020e620e2440e44040e04e2b1b150404f6f004e1b4b1b150e3f65010e0100f760e4bbc80ef80b40e2f040eb40e0f9bf9c0e54554b4b1b154b1b,0x1b4004060e010040d10e6404e50e3f34010e210e4bbc80ef20cb0ef404e10e1f4704100fd0fd001101104fd1000e1110110fc3fc10e11100bbc8008fc20e040e,0x8c70e2440e240f9b004e50e14404004b1b1c7b4b1b1b40e3f3600bd010e0f980e116010fd1080e010e1bbc80e18f990e2a0eec70e6f040e7f6f0f9c0e14a4a4b,0x1b1a0040e1c7b1b1c70104010e140e44e10404e30e3f37004010e210e1bbc80e18f9a0e240eafc40ef004e10ef6010ef1010e010e950e110504005e1a5a50eb1,0xcb0e010e0bb0e085c45b40cb505040e35004005bd00410c40c94040e2400400410041004040054044544541554455454505fc5045015cb01550c40c90e045c4,0x45e2bb5e080e3f31010e21010e2560e3bb0ee50ea50eb50e05f830e552522b1b122b1b120a0e9504e2a4a0e3c0010e010e3bb0ef614f0f4b40e1f20051001011,0x5fc50e1110110fd10bcb0e1110bb080e240ea550e220500525242420e14504002b1b122b1b120e3f4a00bd010e21010fd10c0e010e0bb0e080e6a0ef30a0e72,0xf830e1a2a22b1b120050e12b1b120105010e74e10504554550e3f29005010e210e0bb0e080e640ef8045450e2c35002005002501540e25050c4022002002100,0x210e320202020e2255a05252e201255a015125e02128252bb2505a0550a0225520fd0204014500440040040e24040d70c44100410040040e340404040e214f76,0x4401414e214e0bb4e0804f764404e504f760440d70f764e10c3fd0710b60b6100110b600100b6bd1e10c40c410101e301101100110010101b6fd07211b6b61b6,0x4b65b64b65c3b6c4b611fd07211fd07211dcbd11b6d11c41c30e01c41c3b68c4bbb6bbc3811b6baba4224b6a1b6b61040b625020b6442d7b62b6ba1b6b610bd0,0xbd1010b61b61e0ab61b61ab6b68b1b1b64005b654b6450e0bdbd01001e1b6bc1b6b68b1b1b611b6b9b94554b6bc1b6b61b6d7b6c9b6b91b6b611b6b61bcb60dc,0x5002004002501440e25040c4022002002100210e320202020e2240425452e052c4201255a014125e02128252bb2505a0450a0225420b54014500440040040e24,0x40d70c44100410040040e340404040e214fd10d4401414e214e0bb4e0804404e5c44e004fc60440d70f064e10e410e110e11e20e010e2101011011011001100,0x1e201010010e0504001d6dc1c3c4c4d60e0110dcf9d101010101100bd0010160e0bb0e081c41dc1100be020410010e1250e15dc050bb020e75dc10010015dc01,0xe1141e0b1b10405f9e001551c6b1b150e14a0e1441100f0b04041001040bb080e11001e04014414b1b1f0f0e11001001401f0f4001e00e0b20e0a0e0fc6110e,0xf9d00101e000bd0010160e0bb0e080e41001e00e01010e110101e2c11e00101010f9e0101d6fc71c7b1b1d610b210101b11c70b3500520055005c825005450e,0x25050c4cb02b42002002100210e320202020e2255a05525252582252501255a015125e021258b3252542505a0550aa02a25e025002500440b540020040e24040,0xd702210e1210e112b444014124e0212425242820020e32020202002b4440442424242e0804f9f044080224420ef2010ef1010e010ee50400c6b4fc8b48bbbb80,0xeb8010fc90e010e06010bd8bbbb80b3c60b60b60e3b600b600b6bd00b610c40c980b60e2b600800b61008100c90800b6fca0b6c6b6b6f70b6b64b65b64b65c9b,0x6c9b60c6fa00b6c601c6fc901b6c6080c90e0b68c9b6c98b68c9bbb61c9bd0e0a0a4040ea20b6f63cbb6828b1dab1c420e1f44005a004410011fca01080e3d70,0xbb0e22008bbb4bbcb0e1f0f8]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3:List (List Nat):=[[yf,y0f,y7,y1,y0,y2,y4,y3],[y0f,y7,y1,y0,y2,y4,y6,y3],[y0f,y7,y1,y0,y2,y6,y3],[yk,y0f,y7,y1,y0,y2,y3],[y0i,y7,y1,y0,y2,y8,y4,y3],[yr,y7,y0,y2,y8,y4,y3],[yr,y7,y0,y2,y4,y3],[yg,y7,y1,y0,y8,y4,y3],[y7,y1,y0,y8,y4,y6,y3],[y7,y1,y0,y8,y6,y3],[y7,y1,y0,y2,y4,yn,y3],[yH,y7,y1,y0,y2,y4,y3],[y7,y1,y0,y2,y4,y0w,y3],[yc,y7,y1,y0,y2,y4,y3],[yC,yg,y7,y1,y0,y2,y4,y3],[yf,y7,y1,y0,y2,yb,y3],[y7,y1,y0,y2,yb,y6,y3],[yp,y7,y1,y0,y2,y4,y3],[y7,y1,y0,y2,yB,y4,y3],[yf,y7,y1,y0,y2,y6,y3],[yf,y0q,y7,y1,y0,y2,y4,y3],[y7,y1,y0,y2,yZ,y4,y3],[y7,y1,y0,y2,y4,y0j,y3],[y7,y1,yw,y0,y2,y4,y6,y3],[y7,y1,yw,y0,y2,y6,y3],[yk,y7,y1,yw,y0,y2,y3],[y7,y1,y0,y2,y1N,y4,y3],[y7,y1,y0,y2,y4,y0x,y3],[yG,y7,y1,y0,y2,y4,y6,y3],[yG,y7,y1,y0,y2,y6,y3],[yk,yG,y7,y1,y0,y2,y3],[y0T,y7,y1,y0,y2,y4,y6,y3],[y9,y7,y0,y2,y4,y6,y3],[y9,y7,y0,y2,y4,y3],[y7,y1,yi,y0,y2,y4,y3],[y7,y1,y0,y2,y4,y6,yn,y3],[yc,y7,y1,y0,y2,y4,y6,y3],[yx,y7,y1,y0,y2,y4,y3],[yC,y7,y1,y0,y2,y6,y3],[yt,y7,y1,y0,y2,y4,y6,y3],[y18,y7,y1,y0,y2,y6,y3],[y0T,y7,y1,y0,y2,y6,y3],[y9,y7,y0,y2,y6,y3],[y7,y1,yi,y0,y2,y6,y3],[y7,y1,y0,y2,y6,yn,y3],[yc,y7,y1,y0,y2,y6,y3],[yx,y7,y1,y0,y2,y6,y3],[y7,y1,y0,y2,y0p,y6,y3],[yt,y7,y1,y0,y2,y6,y3],[y7,y1,y0,y2Q,y2,y4,y3],[y7,y1,y0b,y0,y2,y4,y3],[y7,y1,y0,y2,y0y,y4,y3],[yr,yX,y0,y2,y4,y5,y3],[yX,y1,y0,y8,y6,y5,y3],[yf,yX,y1,y0,y2,y6,y5,y3],[yX,y1,yi,y0,y2,y6,y5,y3],[yc,yX,y1,y0,y2,y6,y5,y3],[yr,y1,y0,y8,y6,y5,y3],[y1,y0,y2,y4,y4m,y5,y3],[y1,y0,yq,y2,y8,y4,y5,y3],[y1,yj,y0,y8,y6,y5,y3],[y1,yq,y2,y8,y4,y5,y3],[y1,yj,y2,y8,y4,y02,y5,y3],[y1,yj,y8,y4,y6,y5,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3:LN true stop_T 8 stop_d_8_3:=lSF (nl:=313) (nx:=stop_x_7) (dH stop_P 5026 121 [0x4005b654b6450e0bdbd02002b6b60b6cb022b628b1b6b1c42b6e0b4f4645541fc8b611b6b6f70b6b614b6c9b6fd028b6e0c9b6e022b6e0f84b6fd031c9b6b60e,0x1f4b050410010110c6fa00e1110110fcbfc90e1110bd0e0dd0e6bb0e4880e220c62f842cb2cb28c70e1b6c60b60e12c7b1c7b18282c7b1c4b18280e3f800e0a0,0xe0f9f010e21010fa10e0100bd0e5dd0e7bb0ea80e720e0fcc2fcd228b1b1c7200c60e32b1c7b128010c6010e7b6e10c60b6bbc6b6c980e3f820e050e04010e21,0xf110e5fc40e3bb0ef20c98b6bbc8b60e7f570e020114100105bd15010bb020e020e3250e150020e05f040e450e0b1b10505f85005e1b4b1b15005060e02002,0xe1255bc020202020020050e325005d105050f0d02050550e25252e052f0d25a505a5fce05e00f0d025525e0252b4252f0d25255200606005050e25050505050,0xd10e2d1050f0d0b405a05e1b45f0d50b7b705b70f0d0f0d5f0d5b44e124424e2564e32442464e0225452254e12d7b62e04224242e0524242e2454242e0524242,0x42e34425654f9b22545225155bd5f9e151bdb612bdb6212512515212512151215151e0fa212121e15224512141244112252c821512255121b2151b2244112e11,0x56125c815221c8126e0f6ff9c22f83bdf8522bdfcfbdfd121bd2bdc82e0b722b72b72e0fce2b7b72b7f862e266f87fa32f882fd12622c82c82f89c12f882b22e,0x2c8c825ba542241ab6115515025205bd2b4b6212121e75bc2011205fd12812121241152451e12e111a1154e01a125e0151228252bb25505e0bd5011505011445,0x51e35544115e185e0bb5e0b9545541bcb611551b6f33b6c914141e65151541145415454511bc1151bc1c915154ba4e21aa11441404bd4044f63d7d7f6314141e,0x7401140141414e01414e114e11e14e111a114114511441a1a4e01414e1bb4e0a404bd4e0011440fa440141bc1e04454e3bb4e084b94e21bcbc11441cbd7d7da1,0x4141e641414e01414e014e211bc1141d71bc141424484a24a4e00d7801001484a4e11881bb4114f634c41441e022144124bbc84428f0b44b48d74e112214bbc8,0x44841e0bb14e224424e254e3624424b544224b6ab6a42242d7b62e34242e542422442e14252442aa2e2bae042241aa1402bd204bd1fd03bd612fd03bd6212121,0xe32011201a1e0f8a12121224121e141244112e11142a114a4f8b1441a1214162a44bc11282bb2bb2a1f1f12404bd4e00114040114e11e144514164e2114e0bb4,0xe0a4ba4e21aa11441b4d7d7b414141141141e241414e01414e114e111a4f8b14141a1a14145b9545541bcb61505e005bd1551b6cbb6c914141e35011501e2515,0x14544144551e24541545454e011bc5f8c15151bc1c9115e21516585e0bb551515405bd4bd501140401e455bcf8c4bc15161155a4bc1516485bb4bb58b9e04554,0x1bcbc11dafa51f84daf33da14141e2bc1e0fa61bc1bc1554151155415145451441bc1bc1f331fa74245bb54bb45250c9f0601001e1c9bc12e0c9bbe0c928b6da,0xc9b61bcc914554c9d71c9c91e0b9b9c9f33bcc91221c9c9bcc91c91c98b384aa4bb88bb808bd808bd4cbf71488bbbbc884e2a4bb418041804e2bb848844a44bb,0x44a544bb14e2bbabb4bbaa4e188f5efa8bb848bb8bbe08418f8d884188bb6bb1a54bb484b34e28cbfd07584e204bd4044c9c6d7d7f3dc94ea14041404ef5014e,0x5f8e4e114f8d4144c988c94e584e0bb4145b540bd044dac74c4dac4da8c81010242424e024fa9f8f4e1148f5e441121144f8e2484112114fd136f8d24e011452,0x2424242424bb4e1bb4e3bb2bb422bbbb28b58208bd802bd4224bb88bbc7dac7da28bbbbc82212021202e2a2bb28828fd1372282282bbbb218e0fa828bb816218,0xfd13828812aa42242242422abb2bb2a4e02bbbb22bbbb24e614e014e584e4f214404f11404e3bb88bbc98bbbbc8c9414041404ef001484e014454e3bb4e1bbe1,0xab3aa55abbaabba0abda0abd5fd077f0f58bbbb85e2a5bb51a051a05e2bb5abb55a55bb155a45e3a5bbe05e2aabb5abbabbe0851afaaaa51aabb6bb1a45bb585,0xb354554b6fd079b6a45fd079545505bd5055b6d7b6c94e25454e215041504545454544544541554455454545f90545515faa5155c98ac95e04554585e0bb4144,0xbd501001551a5121155f9025a5112115fd13afaa25e01144f0255fbdd65b6cbb6cbc88252525e025fabfac2252524242454bb54bb54544aa5bb25bbc855282c,0x8bbc8bb82820abd2bda0212020212bbbb21aa2abb121afd13d2aa12a8af02aa22abbaabbd6fbdd6fbd2bbc8bb282e2a2bb2aa2af912e1bb22a22a2a22a2bb2ab,0xb5e02bbabb2a2bbc8bb284155415545454e555a45545e005f115e00415050415e115a5e014e05f2154554b6ab6bbb6bbc8b6c984e254545454545445544bbe0a,0xbbbba11017050401dc01fd07201bd0bb08011001e101e6dd1e10b611d6fa511b6f061e3fd07a1e2b11c71b11c71161ef40bc1e10dd0dd1e4dd101e2dd10110ca,0xdd11fa21e3f8a1fa61e2fd13f1fad11fa9cacafab1e5c11eaca1e0fae1e0ca1e0faf1061601fd1431fd1441e3b711bc1ca1cc0dd0dd10011c1dd01c10ca0cc1,0xb7b711c1c11f8fcacafac11b711b71ca1ca1ca1c1171e1bd10114e11e5cbbbbbda1ef8041e2b21e761e6bbc81e18b31141e441e24e11eb711fd044d611fd044b,0x61050bd1e351e1fd13f1e35fd145211251e141e751e0441e05bc1f1f121441f1f1285bb50bd40141fd1461e341541a4154bb48711dafc711daf061e441e1fad4,0x11441e141e541e2f331fb01d71f061e0bd1e001e751ea61e5bb1e0817142241e52b4b621ef905112e11eb208bd2bd8011202011282a2a2fd148118e0fb128181,0xe0bbe02818161e08b28c722fd04518811fd045c7128bbbbc8212121e281e0fae12812812281212fb0122c822818b211bb11211bbbb11bb20bdbd0181f921e145,0x5481fbebb1bbbb1bb11711f79c711f79c718c81e381e1faf112112fa7112f061c881e2c61e4bb121e0bb1e201e0f7e1e0a1e0fd14b1ebbb1e081010e11e401e2,0xe11ef20fcf1e4c7b1b1d61eb0e0f7f0e0a0e0fd14c0e0f9d00bd0e0bb0e080e41001e0001010e110101e2dd1e00101010fd1210101d6fd14d1c7b1b1d610fd0,0x7a10101b11c71061601fd14e1fd14f1e2bcbc1ca1fd1500dd0dd10011dddd01dd0ca0dd1b7f86b71b71fd151fb21fd137cacaf911b7c11ca1ca1ca1fb3171e1b,0xd10114aa41e5fccbbbbda1efa0bc1e2c11e261e4bbc81e18fd15411f871fa31e2a1e24bb4a1e8bae0a22a1aa11fd044d61a02bd20abd2f1fd6212121e2a1e0fd,0x15111abc201120afd1551212122a121a1aa1e22e1155ae0f8b1a12abca1f1f12282bb2bb2a40dabd4bdda0114fd1560fd157401bc1bc1e0bcfd158bcf8cae048,0xf33bb4bbfbc8b9e04aa41bcbc11dafd14d1fcddaf33da14141e2bc1e0fb21bc1bc1af8841bc11aa1a14a4a1441bc1bc1f331fb41e0bd1e001e7a1e061e2b21e5,0xbb1e08171a22a1e52fd07bd621ef2021fd1261e6a12e11e971c722fd07c1e4bd101e32bbbb21efa021e3a1fd15a1e32e11ef40811bb1e1208bd2bd8011280fd1,0x5b20181bc282a2a2fd15c8e0fb1bbe01e08f0c8c722f7918811f79c7128bbbbc8212121e281e0fb312812812281212fb4122c822818c611bb11211bbbb11bb5b,0x3542524fd07d5025205bdb6ab6a45542d7b62e31202120252524242e2554254a2425452282e0551255a214125e0212825242145a5452aa225424b54402bd204e,0x2b4244bbdacbbb4e12b4bbbbcb2212021202e2424242422422424e012b444214124e0212124524248b242b4442424e022424224844fd1484e02bbbb224428f0,0xc8d7b4b4d71881808bd808bd1fbefbe188bbbbc8818181e38011801e2bb81881881848584851d7d718bbc8bb8e2118fbefb11818118bb11bb811bbe08818168e,0xb2bb61e3bbbb1bb80e190ef5030e450e9c50e850e152520e12b422b420ef202f0dcc52b40e22202e1902e1db02e002e0022db022db0206020db2e1002002202,0x22020e02002e002e10e02fd15d2e10022002e4b022c12e102202e30bdbd022b02e002023005b8db3b8b55001001e15bcc5b8510122b85100bdbd0428bb4bbb0,0x23e05531bcb811b8b81b877fd06811bcbc13132212214433bcb8e031e1db1db0101e03aa31e5cd77fd07e1e631e0b81e0c11e001e0bd1011bbb0112821fd15d1,0x121e0441e3300b8b8db3b8b5b8001001e0b8bcc5220bdbd0428bb4bbb023e0aa31bcb811b8b81b877f7d11bcbc13132212214433bcb8e0022002b72200262e20,0xfd15e220b5220f2f02060202e002e1002922002202e20fd15f2200202002f53fce2202020e02fd1602e10022002e4fd1612e102202e10bdbd02e1020210101e3,0x110110011001051051010124115245123251e102402e111a1151125114310101a120e01510151200275700282323250b40203f040e7440e340e1f77033060e2,0x10e03040e04e1020e2454510010440e1110e010410e0510020300304fd1620034430e1b433502020fd162020b52bd002bd0020202020e0600f2720b1036e30b5,0xb5fd1630b5b5fd16402202b1b00b0b120e03b5293b5292263602092b5b1e1299b5232302602b1b1206602b1b1202b10b120e7f040e5f040e6f650e1f040010e0,0x1060ef20bb0e040e0fd165fd1660e945540e1b45b450e14f714b40e2b40e870e030300300303fd1670e33b635730e73b1b130300fd16500f1a40403bd004bd00,0x7040e0600f5440b107e0003fd167003be01be0710550b1b00b0b13be595c2397be53e00770c5b1b150e27636003beb1e13f0507707b1b1c50c5b10b16]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4:List (List Nat):=[[y1,yj,y8,y6,y5,y3],[y1,yj,y2,y8,y4,ym,y3],[y1,yY,y2,y8,y4,y5,y3],[yF,y1,y8,y6,y5,y3],[y1,yw,y0,y8,y6,y5,y3],[y1,y0,y8,y4,y6,yl,y5,y3],[y9,y1,y0,y8,y4,y6,y5,y3],[y1,yi,y8,y4,y6,y5,y3],[yA,y1,y0,y8,y6,y5,y3],[yC,y1,y0,y8,y6,y5,y3],[y1,y0,y8,y4,yE,y6,y5,y3],[yM,y1,y0,y8,y4,y6,y5,y3],[y1,y0,y8,y6,yl,y5,y3],[y9,y1,y0,y8,y6,y5,y3],[y1,yi,y0,y8,y6,y5,y3],[y1,yi,y8,y6,y5,y3],[yc,y1,y0,y8,y6,y5,y3],[yx,y1,y8,y6,y5,y3],[y1,y0,yv,y8,y6,y5,y3],[y1,y0,y0a,y8,y6,y5,y3],[y1,y0,y1g,y8,y6,y5,y3],[y1,y0,y8,yE,y6,y5,y3],[yM,y1,y0,y8,y6,y5,y3],[y1,y0,y8,y0p,y6,y5,y3],[yt,y1,y0,y8,y6,y5,y3],[y1,y0,y8,y6,ym,y5,y3],[y0K,y1,y0,y2,y4,y5,y3],[y1,y0,y2,y8,y0c,y4,y5,y3],[y1,y0,y2,y0c,y4,y5,y3],[y1,y0,y2,y4,y4n,y5,y3],[y1,y0b,y2,y8,y4,y5,y3],[y0n,y1,y2,y8,y4,y5,y3],[y4o,y1,y0,y2,y4,y5,y3],[y4p,y1,y0,y2,y4,y5,y3],[y4q,y1,y0,y2,y4,y5,y3],[y1,yK,y0,y2,y4,y5,y3],[yg,y1,yq,y2,y4,y5,y3],[yg,y1,y0,y2,y4,y5,yu,y3],[yg,y1,y0,y2,y4,y5,y0I,y3],[y1,y0,y2,y4r,y4,y5,y3],[y0s,y1,y0,y2,y6,y5,y3],[y1,y0,y2,yb,y6,yl,y5,y3],[y9,y1,y0,y2,yb,y6,y5,y3],[y1,yi,y2,yb,y6,y5,y3],[yp,y1,y0,y6,y5,y3],[y1,y0,y2,y1P,y6,y5,y3],[y1,y0,y2,yb,yE,y6,y5,y3],[yM,y1,y0,y2,yb,y6,y5,y3],[y1,y0,y2,y4,y4s,y5,y3],[y1,y4t,y0,y2,y4,y5,y3],[y4u,y1,y0,y2,y4,y5,y3],[y4v,y1,y0,y2,y4,y5,y3],[y1,y2R,y0,y2,y6,y5,y3],[y4w,y1,y0,y2,y4,y5,y3],[y1,y0,yB,y6,y5,y3],[y1,y4x,y0,y2,y4,y5,y3],[y2S,y1,y0,y2,y6,y5,y3],[y1,y0,y2,y2T,y6,y5,y3],[yf,y1,y0,y2,y6,yl,y5,y3],[yf,y9,y1,y0,y2,y6,y5,y3],[yf,y1,yi,y2,y6,y5,y3],[yf,yx,y1,y2,y6,y5,y3],[yf,y1,y0,y2,yE,y6,y5,y3],[yM,yf,y1,y0,y2,y6,y5,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4:LN true stop_T 8 stop_d_8_4:=lSF (nl:=313) (nx:=stop_x_7) (dH stop_P 4571 6 [0xfd16600f2bbd0bd0bd0bd0e0600f30bd0b106e00fd168fd1690fd16afd16b0960b1b00b0b1fd16c9b590660f05b1b190660f05b1b1f050fb5b10b160ef0160,0xe590e4bb0e330e0c5fb50eb32b620e32b4b1b1b420e12b1c5b12b40060ef50f310e210e01010ef2050e050e05fd16e0e952520e1502e10e125520e3fd16e0900,0x6202609909fd16f0960b1b009b120202020e0600f1e20b1092920926602b1b1206602b1b120b10b12ef31b02e0b02e0fd1702e0fd1712e062e0b52e4b52e2b52,0xe492e2b52e9b5e12e5b021e051ec251e041e1231e0005db11251e341e1231e4a1bd101db121e02171b613121e221e0312141151161161121e071713121e2f2c1,0x1b71e57fa21e0251e041005db11251e341e17101db12121ef01c21ed71e0b0b01e491c21e3317e1c53351e371e071e0cf1e0fd1721e57337020be0f25020b572,0x27b50c277290277be0676067605502b1b00b0b1250050050507050e0600f4250b10e1775b577007700b5b1e15775b5770c27760c5b1b150f7277607b1b1c50b,0x10b12ea92e2fb62e292e5b02e062e062e0f052eff0fd1722e2f052e5b02e2b22ebf05bebef052e1b02e2b021ecb6b61e1231e2b6100b1b111b6b61e12b61e1b6,0x1e051161151161e176110f721b11f051e071312171e07b6137272737372727e26771123320070bd07b6117b6b6771b6100b1b171b6b6717717b61b670e07707b,0x1b1f0517171001001b7010fd15f12b7121f731b7f7310b710b710101e22f741e0b51fd177020b51219002bd0022db2db2112f741e0fd1781c1020b5121902bd0,0x2e11221bd101db121fb706160f5d120b01b0020bd021f73b711b5f24221129fd17ab51fd15e2212fb8fd17c1221f4306160fd17d12dbb01b0221001001010121,0xf7312b71b70b710b7f66f8610101e22fb91100270022db2db2112fb91102702e117101db120702121fd17f121b51129112b512121e27b51b5f8712123b599b59,0xf081221b576167b5123b5b0b01b02b52fd1801e02293b512193b52737292b5292b529112231219272e217171312233211fd18111f24191fd1601e27f261f55fa,0x31cf1fd15dfd182fd183f081991fd168717fd1841cffd185b0b01b0cffd18619b51fd187779fd1889cf917171cf1fd189fd18a7cf7224fd18b3b5223b59f139b,0x59b22e03b5b9636b5b5223b03b02e1922b52e2f742fb92b9b52b5f882e2b9b93b52e1993b523292292b529b52e1392b92e2b5b9b9b52332233211fd18c191162,0x12619f1319717fd18d12b019212121e27f2d1f56fd12612121929919272e217171f1c1227f1c212912f50121fd082121fd15e1129112fd1611e27f2e1f67f891,0x212191f139912161e222912199fd16c27292292fd08329b591221fd18e76167f5d12cfb01b02e19e0b512199fd18f27e0292fd190292cf2917171cf1227cf220,0x20e020fd191020f2f2bd02bd02020e0600f2820b100606226602060e09fd18729290022602092b1e126e00fd18efd192fd1630b5bebe02202b1b00b0b129fd1,0x8f2929226e0022b1b1206e00f5d2b1b1202b10b12ef8162e0b02e3fd1882e2f052e592e7fd1702e0fd1932e062e0f052e1fd1902ecf05fd04ffd04ff0522b02e,0x4b021001001010121fd194121f431e20610f6810101e1b51fd168b62b6b5121911b6b511007700b5b1e1b61fd18eb62b6b51211b6b5110770f05b1b1b61660f5,0xd612b1b01b0b12766160f5d1b11f050b10b1020fd1950f5d020b577290277b5fd1960b577290277fd197b27660f5d602b1b00b0b12bd00bd00bd0bd070bd0e06,0xf32bd0b10e177b6b577007700b5b1e1b677b6b5770f5d7760f05b1b1b60f5d767667b1b1f050b10b11221221212121212121e22212212121e12e192e0fd198,0x121122112f052e712e2121122112e512b01226122f052e017172b0212ef2092e2fd1992e292e2fd19a22b02e062e0f052eff0fd1892e2f052e5b02e2f752ebf0,0x5f0cf0cf052e2b02e2b02200200202020200202020200200220b10e12fd18a2e102e192e0fd19b02020fb52e00022b1e02b1b022b22e102e20202e1022b1b122,0x22fd19c2fd19d0206602b1b0b122026b122b16202b120e351e30e11e10500110e830e05100150110101e0015110e010e0fd128150100100112410e12e111011,0x10101010101015120e45f040e8f57050050e030600101020e05b405101005fd1910e15060e31015e102050e1b45c4510510e05100203050020ef50c30e1c40e,0x330e215e10050e0b45c45010e010ef1010e0fd19e010e26010e180e030e1cc0e05c45b40e2b45050e270505100510e1ba00c3505005ba07b555b57b635573710,0x770b85b5507ba07ba01baba01b630e2ba0ba0e277007b87b8007e0100b68b83b63b880707220220282bb2e24232b5b42b4b422b422b431232128832323023202,0x2552bb2b43e1c5cdc5fb6bbc53c5bbb5bbc0233232b45c52b42b52282e083b53c523322b433c0220e120123010e032320023002252bb20e120202020e0b400b4,0x20203e00cecec5fd19b0ce3ce0e230232b62002b600282e080b63023320302210e1212325010e012b4b4301b612b4b6ce210027b6700272323262020e22020e0,0xb400b4202002b40b62b62002b6002e10cece0b6ce0e28ce02b40b6b602c9ceb62b40b402110e11133441e34544110e2474700443e14810101e30110104104101,0x143113431404303e11191141010131914101313030b80e331e30e11e10300110e830e0310101e301311001001010100113310e13e1110110101010101010131,0x30e4130100110101e0014110e010e0fa410013003001e30e11e10e04110e640e0300100113310e13e111011010101010101013130e230e610403e10040e03e10,0xea40e6f340e130010e010ed30ef103e10e2cb0e28080020cbcdcbf010e13030e3a0a8288d08d020e080e180e1f440080020e2f2a030e3588d08d0001010e0101,0x8d080e040018060103008003b63e107303e1b8a3e1b6a3e100f0bf4510100330e03e3ce31ce1ce0e133030133131010110110110011001e200100101010010e0,0x51e22310e12e10e011011010101010110500110e830e05101013120e7a1e30e11e10a00110e8bb0e0a1001a01e600100101010201012310e12e1103101010101,0x1013120e11e921e241e1231e54fd19f1e141e141e22103101e007708ab8a1e02171b813121e02131e52ba1e13bc1e071713121ea7f8a21e241e34fd1a01e341,0x107708cacaa121ef0191ef203fd1a11ed31137373e11e331e07337343433939336a3ba63ba3a3e24434fd19f4fd1a04baf414f69f8b433cd3fd1a1a3a93ba3a3,0xe1fd1a2babafd1a3cd33cdcd33ba0e610e010ef0090e3ba07013ba3700ba0e03b1b13010e010e130e610ba0e010e3bb0e080e17b1b1c70e2ba1e7b61e1231e0b,0x51e3d6fd1a21e821ba31b91e4b5110770f02b1b1d61e071312171e07b8137272737e0be030727020737e011233210107d6b671171b8117717b8fd1a37e0107b8,0x710770b8b1b1b817170ef50c30e130e23e1030e210040e03e10e410e010e810e01040040e03e10e26010e140e030e4b40e450e650e6c30e210e050e010e21010,0xe05010e26010e150e030e342420e12e10ef0025420e12120202123232120312b433213123e02130273320232323232e242423232442442e1323232323232e233,0xce3e0b6d6f63b623323e123e0232332110e11103001e10e0110e04110e640e030010101101101e200100101010401014410e14e111011010101010101014140e,0x41b501001e60010010100b5001e30e11e10e09110e680e0bb0010501015410e145451041010101010101f491c50e751e30e11e10050010160e830e0510101101,0x1e3001001010100114410e1454511011010101010101015150e15e6fd1a45fd1a55b9f645f35f8c5cf5c5556556b5fd1a65b55c2b55b95b55b55b965b556c25,0xb95c55cf5fd1a7b9b9fd1a8c5cfcfc5c5b9cfb90e130eb40e6c30e130030e010e010e21010e04010e26010e140e030e33e10e13e10ef003e10e210e21007010e,0xd50e1160100ba0e1160e3bb0e080ef60b50e03b8370e13b1b130030e97b1b1b80ea10e010ef0050e11070b90075b970e1b90b5b1b15010e010e150e610b90e0,0x10e3bb0e080e17b1b1c70e11e451fd1a41e251e55103101e007708b8b881e551151e3531e441e071b8131b81e051a31b91e751fd1a51e251e207708caca81e05,0x131e4717131b81e67fa651151e8b9161e3b51fd1a61e391e237373e11efa273371c21e451c21e351e27e1b85b851efa27e11e4b61fd1a71e451ba31b91e1b61e,0x20770b5b1b1f021e3b6115311b61ea7131b817110307e005073717b8137e05737e0be7711b83371001e1b67fd1a877101b67e0100770b8b1b1b87f58b671b671,7804695]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5:List (List Nat):=[[yf,y1,y0,y2,y0p,y6,y5,y3],[yt,yf,y1,y0,y2,y6,y5,y3],[yf,y1,y0,y2,y6,ym,y5,y3],[yf,y1,y0,y2,y4,y5,yu,y3],[yf,y1,y0,y2,y4,y5,y19,y3],[yF,y1,y0,yq,y2,y4,y3],[y4y,y1,y0,y2,y4,y5,y3],[y2H,y1,y0,y2,y4,y5,y3],[y0e,y1,y0,yq,y2,y4,y3],[y1,y0,yq,y2,y4,y6,y5,y3],[y1,y0,yq,y2,y6,y5,y3],[yk,y1,y0,yq,y2,y5,y3],[y1,y0,yq,y2,y4,ym,y3],[y1,y0,y2,y00,y4,y02,y5,y3],[y1,yj,y0,y00,y4,y6,y5,y3],[y1,yj,y0,y00,y6,y5,y3],[y1,yj,y0,y2,y4,yO,y5,y3],[y4z,y1,y0,y2,y4,y5,y3],[y1,y0,y00,y4,y6,y5,y3],[y1,y0,y00,y6,y5,y3],[y1,y0,y2,y00,y4,yO,y5,y3],[y1,y0,y2,y4,yO,y5,y3],[y4A,y1,y0,y2,y4,y5,y3],[y1,yj,y0,y2,y02,y6,y5,y3],[y4B,y1,y0,y2,y4,y5,y3],[y1,y0,y2,y02,y6,y5,y3],[y1,y0,y2,y4,y02,yO,y5,y3],[y1J,y1,y0,y2,y4,y5,y3],[y1,yj,y0,y2,y4,y6,yO,y5,y3],[y1,y0,y2,y4,y6,yO,y5,y3],[y0o,y1,yj,y0,y2,y4,y5,y3],[y0o,y1,y0,y2,y4,y5,y3],[y1,yj,y0,y2,y4,y6,ym,y3],[y1,y2z,y0,y2,y6,y5,y3],[y1,yj,y0,y2,y6,yO,y5,y3],[y1,y0,y2,y6,yO,y5,y3],[y0o,y1,yj,y0,y2,y6,y5,y3],[y0o,y1,y0,y2,y6,y5,y3],[y1,yj,y0,y2,y6,ym,y3],[yk,y1,yj,y0,y2,ym,y3],[y1,yj,y0,y2,y4,yu,y3],[y2I,y1,y0,y2,y4,y5,y3],[y4C,y1,y0,y2,y4,y5,y3],[y1,yY,y0,y2,y4,y6,y5,y3],[y1,yY,y0,y2,y6,y5,y3],[yk,y1,yY,y0,y2,y5,y3],[y1,y0,y2,y0S,y6,y5,y3],[y1,y0,y2,y4,y6,y1a,y5,y3],[y1,y0,y2,y6,y1a,y5,y3],[y1,y2A,y0,y2,y6,y5,y3],[y4D,y1,y0,y2,y4,y5,y3],[y4E,y1,y0,y2,y4,y5,y3],[y1,y0,y1i,y2,y4,y6,y5,y3],[y1,y0,y1i,y2,y6,y5,y3],[yk,y1,y0,y1i,y2,y5,y3],[y1,y0,yZ,y4,y6,y5,y3],[y1,y0,yZ,y6,y5,y3],[y1,y0,y2,y4,yL,y5,y3],[y4F,y1,y0,y2,y4,y5,y3],[y1,y0,y2,y0j,y6,y5,y3],[y1,y0,y2,y4,y0j,yL,y5,y3],[y1K,y1,y0,y2,y4,y5,y3],[y9,y1,yw,y0,y2,y4,y6,y5,y3],[y9,y1,yw,y0,y2,y4,y5,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5:LN true stop_T 8 stop_d_8_5:=lSF (nl:=313) (nx:=stop_x_7) (dH stop_P 3986 65 [0x1e4c91c51e451d231b91e121e27e12bbbb21e3211531121ea7171b81311238b05925abb3bb1fd1a9b813b8595b83b53e2b877fd0681e0c5b81e1c9dfc5b8c918,0x122b8c918b877c72b8bbb0bbb828fd068fa7cfb8221221cfb8331e0313b8cf2002770b6b9c5b9b60e022b9b6003005b8ce3b8b550e0770b828b1b8b1b021fd1a,0xa1b8b9f59227227353533b8b5331b91b9e01b81b8e0337e03372b60e0b628cbb40c5cb0220bdbd0323500300525b428c4dac4d02b6b6f3fb4b8b8b6b4b4b6f46,0xb6b6c9c9cb22b4f2af2a3535b4b4fd1aaf011f511b4fbab41b81b8f01b437b443f2a1f2af2ab93178008770b9b90b4ba07703005ce53ce35008bbbb8b9f781f5,0x11cd7b4b473535b9b9b6e1b9c91b81b83731b93170e1c00e340e160eeb4030ee40e230030e73232e20ef402332010e21030e010e310e04010e26010e140e030e,0xfc04e10e14e10ef004e10e1410e131334e0133014fd1ab44010e2447641040443e1483040e230040e14004403004303e104303e104fd1ac0340e230b804303e1,0x30b80e0c00040e060eab4040ee40e240040e74242e20ef40244230e74f040e3440e2f4703310140fd165004e134344010010110e14fd1ac0110110e14401100,0x1e0004030e234030e34c74fd0860e1b433b40f030b50eef040e6f360e1c70060e2100fd1620fd1660e14a4a00a0e04a4a010e21010e0fd1ad010e26010e180e0,0xbb0e140e9fd086c7c7fd0860e2f030e243e1010e0104040e040e0334334030ef30f370e130030e210e540e03e1010e210e26010e140e030ecf03030eeb40e2fd,0x1ae0e530030e732320050e02b422b420e9d00e530ef3023cc32b400b40e8303303e30e03fd1af0e5330e230e030e13ba0010310e23030e53e10e830010e13fd1,0xaf0e13be0e0be0e070e0303306003e40e5330e130e33b1b130e030efe060e060e0d50e0fd1b00e3c70e0c7006060e13939060e23b1b130e230e9c7b1b1c70e26,0xe830e430e030710e0303003e40e330e53b1b13030e350103010e21010fd1b10e010e210e230e080efa04e10e14a4a0ef004cc4cc0e13040e23bd004bd007040,0xe0600f6b40300653013b5393b53933933707303e1001bed5003be1be001bebe00310e230f050e27636003be3c73be3f05007700733f050307bd0bd0e2bd0bd0e,0x600f48bd0bd006e006b59b590660b59b590b2d50bebe0e2c70f050660f05c7c7f0506060e830ba30b5b53ba370e0bed50e0330e530310e230b80e5cd33cd304,0xe230404100410e1ba00f3840300ba303b533b53e0ba5337107303e107ba03ba3e00e230ba0e273003e1007e0100b883e1b880307010e210e050103010e2100b,0xa0e210e230e080ef803e10e13e10ef003e10ec30e0fd1af0e0ba0310e0ba0e070e030330fd167003e40e533030e83b1b130e030e330103010e2101030e010e21,0xe230e030e930ec3e10e13e10ef003e10e13040e2310041007040e0ba00f5a40300bac230ba363ba373133ba33707303e1013baba013ba3fd1b23e00e230ba33,0x16baba0e1100773100383bb3bb38007700733b8030730404040443e7ba303303e20e7107303e107703e210e1313e213e1ba3316330e11003731003e6030e2303,0xe04004303003303e303303e103ba3fd1b203e00e23030033003e10303be70ba070071be330070b80704010107f6cbe77bab873ba37313103073be3e20e37707,0xb87b80e1770733b8011083380e170ba3e10ec3b1b131010e13100101130e010e0303003e00e531e851e031ea61e571e001e031e081efe0b5107303e11ef1001e,0x103070ea30e990e030020c5003232323230e0330e133030e523b1c7b132bf0e123b13b1c52b4031e2fd1b31e0bc1ef80b91e2b21e261e201e1bbb01e18bf11b5,0x1fd1681e50e13b1b131ef100ec70e0d50e0ba0e370710e0c70b8b50fd169003e0ba37ba0e130330e5c7b1b1c70bab50fd0330e270b80fd033100b810e1ba00f7,0xab80c700bafd163ba0ba7b5bab8b57ba6baba7e010770b8c7b5b87babebabafd1b4fd1b20e2ba0ba0e277007b87b8007e0100b88b8bbb8bbb8807070e170ba3b,0xa730e13030e47b1b1c71010e17100fd1b0001101170e3c70c7b50fd16a003370e130e071e8ba1e061e061e2be1e571e001e0bb1e081ef60fd1641fd16b1e5b51,0x770b5c7b5cf1ed01e107070efc060eb90e4bb0e320fb50e1323200a0e22b5b1b1b520030eb2b1c7b12bf0060e53e1030e030e03e30ef8030e590e430e930e23,0xe30e930e1fd1ae0e5b40e8b40e2b40e3b40e9d00e3d00e6f2a2f2a20e252b422b420ef202c4c3c42b4060e210e21010e050e310e05010e26010e150e030efc05,0x2520e12e10e05fd1b50ed25520e1210e12121272523015a25010e2557621040252323282020e220020e1500520200240424202402e105a0450e2a02054025420,0xb5020e050e9f2010710110e0510110e15a0110110e155011001e00050302050052524242040e145040e32c7520e12c4c420e4a0eef4a0e210e060e1160e2fd1b,0x501010e0a010e26010e1a0e0bb0e120fd16e0e1a2a20e1a02e10050e92c7c720e65010e01054e1050e24554550e450eaf290e210e050e010e210e26010e150e0,0x30e94045450e95050e2510051007050e0b900f395050055b90571775b956755b97507709595015b9b9015b95c27550e2b90b97516b9b90e11007e010058b8bb5,0xbbb880077007b87b8070770a0705010107f6d577ab9775b97171707077f0b7e0550e37707b87b80e17707b87b801108338a0a0e270a0a100a10e1b900f7ba0a0,0xb99b90b97aab97a7177b9e0607709a9a7b9f0bb9b9b5c20e2b90b90e277007b87b8007e0100b88b8bbb8bbb8807071eff061e0b91eb71e001e1bbb01e18bf11,0x91fd16f1e3a1e007709a9a1ed01e10707010e21030e010e310e04010e640e010efc042420e12e10ef0024420e1210e12123242123014824010e2472700242321,0x252020e220020e1400420200230323202302e10480340e230204302332030230e5440e4bf00403101204242323210010110e1480110110e1440110e14110e234,0x30e328420e12332080e980e5bf0e280e280e210020e042420e12e1010e21010e08010e680e010e140e928820e53e1010e0104040e2334334030ecf000e240e2,0x30e210e53e1010e210e640e010eb34434848384f40483f934b84fd1b64b5bf4bff5e43b038bf3953813b5393b5393393393939339b03b039381b8bf883f931be,0x881beb83e018b58bf8338e13bfb8b53b5b8bf383b03b038bfb8b5b888338e0bf33b08898b58e2fd1b78fd1b88b5bf8bffa888b088bf896b086b59b59b59b5989,0x9b0e0898b2bf8f93be8b58bf8e1bfb5b5bf8b0b088bfb0e0834434848344341b8041fd1b904b5bf4bff8d43d238bf3d2383b533b53e0b8533c513b53b533d233,0xbf3b8d283d23e08b58d28338e13b83b8383e08bf0b87b57b80883e01858bf33d280e330103010e2101030e010e8301030e930ec3e10e13e10ef003e10e134434,0x848314041304b84fd1ba4b5bf4bff8e43d238bf3d2c538d23b03ba3bb3133b833c53b53b533d233c2313b8d2813d23fd1bb3e08b58d283383316b8d23388130b,0x8737b80383bb313abfb8b5b888338e0bf33d2834434e3343e9b83e183e483883e0813b83b83e1bfb8b5b83e1b83313030313e213e1d233163e3130373e003e2b,0x313e44e33e14e33e243ef40d23fd1bb3e18d28d23ecc63e11fd1bc1338bb2201b88b84fa9fd1b611fd1ba811fd1bd414b84121cc4fd1be14142332234332384,0x8422c4b5b5c4233210401410842424e1ccf8f4e1184114410770454ca4484dede]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6:List (List Nat):=[[y1,y0,y2,y4,y6,yL,y5,y3],[y1F,y1,y0,y2,y4,y5,y3],[y1,yw,y0,y2,y6,yl,y5,y3],[y9,y1,yw,y0,y2,y6,y5,y3],[y1,y0,y2,y6,yL,y5,y3],[y1F,y1,y0,y2,y6,y5,y3],[y2J,y1,y0,y2,y4,y5,y3],[y4G,y1,y0,y2,y4,y5,y3],[y1,y1j,y0,y2,y4,y6,y5,y3],[y1,y1j,y0,y2,y6,y5,y3],[yk,y1,y1j,y0,y2,y5,y3],[y1,y0,y2,y0x,y6,y5,y3],[y1,y0,y2,y4,y6,y0k,y5,y3],[yG,y9,y1,y0,y2,y4,y6,y5,y3],[yG,y9,y1,y0,y2,y4,y5,y3],[y1,y0,y2,y6,y0k,y5,y3],[y1,y4H,y0,y2,y6,y5,y3],[yG,y1,y0,y2,y6,yl,y5,y3],[yG,y9,y1,y0,y2,y6,y5,y3],[y1,y0,y2,y4,yl,yn,y5,y3],[yc,y1,y0,y2,y4,yl,y5,y3],[yC,y1,y0,y2,y6,yl,y5,y3],[yt,y1,y0,y2,y4,yl,y5,y3],[y07,y1,y0,y2,y4,y6,y5,y3],[y9,y1,y0,y2,y4,yn,y5,y3],[yc,y9,y1,y0,y2,y4,y5,y3],[yC,y9,y1,y0,y2,y6,y5,y3],[yt,y9,y1,y0,y2,y4,y5,y3],[y9,y1,y0,y1e,y2,y4,y5,y3],[y9,y07,y1,y0,y2,y4,y5,y3],[y0l,y1,y0,y2,y4,y6,y5],[y1,yi,y2,y4,yn,y5,y3],[yC,y1,yi,y0,y2,y6,y5,y3],[yt,y1,yi,y0,y2,y4,y5,y3],[y1,y0,y0F,y2,y4,y5,y3],[y0K,y1,y0,y2,y4,y6,y5,y3],[yA,y1,y0,y2,y6,yn,y5,y3],[y1,y0,y2,y4,yE,yn,y5,y3],[yM,y1,y0,y2,y4,yn,y5,y3],[y1,y0,y2,y4,y6,y2U,y5,y3],[y1,yK,y0,y2,y4,y6,y5,y3],[y1,y0,y2,y4,y6,y2V,y5,y3],[yc,yx,y1,y2,y4,y5,y3],[yc,yA,y1,y0,y2,y6,y5,y3],[yc,yC,y1,y0,y2,y6,y5,y3],[yc,y1,y0,y2,y4,yE,y5,y3],[yc,yM,y1,y0,y2,y4,y5,y3],[yc,y1,y0,y2,y4,y0p,y5,y3],[yc,yt,y1,y0,y2,y4,y5,y3],[y1,y1H,y0,y2,y4,y5,y3],[yA,y1,y0,y2,yE,y6,y3],[y1,y2W,y0,y2,y6,y5,y3],[y1,y0b,y0,y2,y6,y5,y3],[y1,y0,y0y,y6,y5,y3],[y1b,y1,y0,y2,y4,y6,y5,y3],[y1,y0,y2,y4,y0O,y5,y3],[y1f,y1,y0,y2,y4,y6,y5,y3],[y1,y0d,y0,y2,y4,y6,y5,y3],[y1,y0z,y0,y2,y4,y6,y5,y3],[y1,y0,y2,y4,y6,y5,yu,y3],[y0n,y1,y0,y2,y4,y6,y5,y3],[y1,y0,y2,y6,y5,y0I,y3],[y1,y0,y2,y4,y6,y5,y0J,y3],[y1,y0,y2,y4,y5,y0J,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6:LN true stop_T 8 stop_d_8_6:=lSF (nl:=313) (nx:=stop_x_7) (dH stop_P 4043 15 [0x8b88f934b84fd1bd1010bffd136d2b8c5d2b5b8b8cd3b83c53131d2b8838d23f933e28e2bfb8b5b88b8b883e0bfb8b5b8833807708115b8d21e851e031ea61e5,0x71e001e031e081efc0b5137373e11ef50873371010282b88b888dede8f19188fd1b7881e0b8812118002008110770aa223232a88a4e222c7b8b5b82332dedeb8,0x8121fd1bf8fd1c01818283223bb832e0c7b5b5c7233210801810882b828e1f02fd137dedecaca188fd1b8881e0fd1c1810770aa22acacaa44dede8cd8b58e2b8,0x8fd1c181b8081fd1c208b5bf8bffd13888d288bf8d2fd170b58d2b5b5b8b8b5cdb5b0b8bab8bbcd1b5e18f1fd2b58bfd2d2f93d2d2fd1c3fd1bb8b58d28e4bfb,0x8b5b888b8b888bf0b87b57b8088b8bbb818a8bfb5f1fd281e8ba1e0b01e061e2be1e571e001e0bb1e081ef60fd1711e4b517e18cfb581ef2087e1010e21010e0,0x50e310e05010e650e010efc032320e12e10e05fd1c40ed23320e1210e12121232323013325010e2332700232321232020e220020e1500520200230323202302e,0x103a0330e23020330233203020e030e73010310110e0510110e13a0110110e1550110e131102032323232330e133030e5233cf33280e123e18280e4a0eda0e21,0xe0a0e1160e2fd1c401010e0a010e6a0e010e120e032320e12a22a20030eb23cf3280e63010e0103e2030e23e30e430e930e210e030e010e210e630e010e73e3,0xeb35535a5a513031505b85fd1c55f6abf5bff905338355355313bb3b93a35535535353e15153931595c23e0a9a9a33855163955a3150375730383bb3138bfb8,0xf6ab888338e03383b8a35b85fd1c61010bffd13a3e71313e0a3e25353a33a3b83b83e1535bfb8f6ab83e10370311313511fd1c5a11fd1c6513abb2238b8ab85f,0xab5f128cc82113cc325531e0001551a511551077044b85322353323a5a522b6b5b5b62cc3e0828a52525e1ccfac454caa5aa553aa3ae2b8afd1c7a13031cf0af,0x6abfabffd13da3383a93a93aa3aa313bb3b93a3a3a3e499cfc2a9a9a338ae0bfb8f6ab8883388cf037f6a730383bb313883381eff0a1e0b91eb71e001e1bb1e1,0x8bf1191e2a1e037373e11ef60873371001aa1aa11b8a12113002003110770a82a2b8ab8aa223232ae085e2aa22b88d6b8b5b823322113fd1c8cf2aa31e0001ca,0xca1aa11fd1c7a10770a8b8a3223bba32e0d6b5b5d62f123b03828aa2b82ae1f02f9122acaaca55aaf1281e7501e051e0231e7441e05121e1201e130171b61312,0x77085b8514101e34141e14103101e007704b8481e34141e1431e441e271b8131b81e18aafd1c9181fd1ca1e181e53102101e007701e921211231f0781e1c61e,0x281e071b81e031e02f18f1818101e145548181e13102101e007701e721211231f0781e1c61e381171b81e031e02f18f181e43151e431ba31b91e33153131e007,0x303e11e9311331e1331e0001e231e27101313171013131e02131e4ba1e144171713121ea7fd13f151e2441512077085ca54151e3414107704ca481e04131e4b9,0x1e1717131b81e67fad4141e241e031fd0462181e48aafd1cb181fd1cc1e1ca1e207701e22131e47171e031e021e67fae112121f1281e2ca117781fd0461e1455,0x481ca107701e22131e481e17171e031e021e67faf112121f1281e1c611ca1771e541431e4a1e10101cc121ec0fd14311001e50e185ca51e0451e241e7bc1e101,0x131cc1eb0e14ca481e80fd144001e33e11e4cf181e23181173731efe0c51e3cd1b51e2b4131137371e5fd0881ea71e071e071e071ef619fd1cd1ef0031e791e,0x3cf1e07e1933573371e431f1c2181e03e113131e131e273731e831e0b21e021e0717113b0112821fd1721121e0331e2311731e1f061f1c3e21bb17e11e831e0c,0x61e381e1717113b0112821e021e0331e131731e201eb0c01e80101e90e13e11ef1001e001e001e001ef400e21e901a0101e30150101e00e230501e3011a1e101,0x151e10fd145102112511241e351e20101f491210101cc1217b81b8227177be77117e11ba0b807270207e01127b8210107d65771b81e07e0b8f0b7b81717b8007,0xe10b8b1b1b81e8b61231e7b61e2ba1e1b6171e0b6b91713120770f06b1b1b617b6137272737e20307270207e011233210107b67b6117e0b67b677b6007e10b8b,0x1b1b60e51010e0507ba977597013170e27be071010e210170ba1010e170ba0e17b1b1c710170ba1010e170ba0e17b1b1b40e03080710101e2011bc1e101141e1,0xfd14601e90100191e30100141e00e140304114411431e341e20101f491fd1ce1010131fd1cf0e51010e0b607b5b973b6371710030e13f0b031010e210170b91,0x10e170b90e17b1b1c710170b91010e170b90e17b1b1c70e0308301fd1d01fd1cd1e2511a137373e11efe273373007e0377a001001e0b87beb8707e1b800b8b1,0xb1b817b8137a3177f0b77117e11b911b83377f5bb571b87133171732833933bb32a1fd1ce31e03dfc522373c7233b0332813b813e093e0b513e0b831133b8313,0xb837311f7dfb03b82212213e11e0313b831e3b61b51b51ba0770b5b1b1f061e3b61b511531e9b91e171e07131b83007e03735001001e0b67b8707e1b800b8b1b,0x1b817b8137e057337e111b83377f06b67b87e21e3313131d2373723321e321211331e9b91e131e0717133233b093e1251fd1cf31e03c93e073c7233b033281fd,0x1d1b813b8393e3b83b877f0611f7df063b82e133b831133b831e201ef8001e001ef1001e001e001e001e70e12e11ef400e11e30e11101b21e30161e301e20e11,0xef60f721e8b8b1b1b81ef400e010101e60010018010e080e0a00110e11e10e08110e68001e20201012310e12e110310101010101013120e1212021202e282bb2,0xfd1c92fd1cb2b5b52b5fd14822cf22bf2883122cdfd19a3b52216312b03bb2130273720212b5bb2bb2b58b2322cdfb63b52232cd3b523232282b522b583e0bbb,0x5bbb52332b5e123322b533b523cd8383388fd1ca8fd1cc8f0cbf8bffb183b038bf3393393cd3cd3f0c3bf33b033bf86383683833bf33b03bff0cf0cbf8bf33b0,0x88bf33b081e43151e431ba31b91e33153131e007303e11e7311331e1331e0001e231e27101313171013131101ef500c31101eb010110e1ccc4c4cc1efc1061e1,0x1e001e00e21e42151e421ba31b91e32153131e007303e11e721c51e2231e3231e0331e231e27171312171713121001e301181e101181e10f921030501e40100,0x181e30100181e00e11e12112fd1a9112fd1d11e3c61e20101ca1210101ca12101024232424e0343312c5c5321131123b033bb2113112b0b03e0211073013e111,0x2c5c532323cd33b5232b8b43e023e3bb3e3bb3b53b52332b5e12332b53080e4880e3880e2f4b008020f012fd1aa2cb2cb20f0130058d00e1f01f010f01101010,0xc60e51010e01018082d08d088280e11010e01018082d08d08828010100180711010010012cec5321131123cd33b52113112b8b43e021107303e120202020442,0xcec5323232323200330303e20e0b53023320b5b5023328080e27080e0b200f5c8100810080800cec5ce0ce7b8b870770c6b5b8ab8b5c6a8c7c787bebe0e21c6b,0x8ce01c6cec6fd1d2080800770071c66b8ce010e078b878800770071070786b8bb717e008070807f6e1010c577b8b877b8b87353507077fd0897e0b8c60e0770e,0x17b8780770e17b878010171178080e27080e0ce00cc8100810080800cece07b8b870770ce3b85b83ce58c7c7807ce07ce0e1c6e0080800770e278b8788007700,0x71070786b837177]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7:List (List Nat):=[[y1I,y1,y0,y2,y4,y5,y3],[y9,y0,y2,y6,yl,y5,y3],[y1,y0,y2,y6,yl,yn,y5,y3],[yc,y1,y0,y2,y6,yl,y5,y3],[y1,y2B,y0,y2,y6,y5,y3],[yt,y1,y0,y2,y6,yl,y5,y3],[y1,y0,y2,y6,y2C,y5,y3],[y9,y1,y0,y1e,y2,y6,y5,y3],[y9,y07,y1,y0,y2,y6,y5,y3],[y07,y1,y0,y2,y6,y5,y3],[y1,y2D,y0,y2,y6,y5,y3],[y9,y1,y1E,y0,y2,y6,y5,y3],[y9,y1,y0,y2,y6,yn,y5,y3],[yc,y9,y1,y0,y2,y6,y5,y3],[yt,y9,y1,y0,y2,y6,y5,y3],[y1,y0,y0F,y2,y6,y5,y3],[yc,y1,yi,y2,y6,y5,y3],[y1,yi,y0,yv,y6,y5,y3],[y2E,y1,y0,y2,y6,y5,y3],[y1,yi,y0,y2,y6,y5,y1G],[y0l,y1,yi,y0,y2,y6,y5],[y0l,y1,y0,y2,y6,y5],[y1,yi,y2,y6,yn,y5,y3],[yt,y1,yi,y0,y2,y6,y5,y3],[y1,yi,y0,y2,y6,ym,y5,y3],[y0K,y1,y0,y2,y6,y5,y3],[y1,y0,y2,yE,y6,yn,y5,y3],[yM,y1,y0,y2,y6,yn,y5,y3],[y1,y0,y2,y6,y2U,y5,y3],[yc,y1,yK,y0,y2,y6,y5,y3],[y1,yK,y0,y2,y6,y5,y3],[yc,y1,y0,yB,y6,y5,y3],[y1,y0,y2,y6,y2V,y5,y3],[yc,yx,y1,y2,y6,y5,y3],[yc,y1,y0,y2,yE,y6,y5,y3],[yc,yM,y1,y0,y2,y6,y5,y3],[yc,y1,y0,y2,y0p,y6,y5,y3],[yc,yt,y1,y0,y2,y6,y5,y3],[yc,y1,y0,y2,y6,ym,y5,y3],[y1,y1H,y0,y2,y6,y5,y3],[y1,y0,y2F,y2,y6,y5,y3],[y1,y0,y2,y6,y0O,y5,y3],[y1,y0,y2,yE,y6,y4I,y5,y3],[y1b,y1,y0,y2,yE,y6,y5,y3],[y1b,y1,y0,y2,y6,y5,y3],[y1,y12,y0,y2,y6,y5,y3],[y1,y13,y0,y2,y6,y5,y3],[y1,y0,y2,y6,y4J,y5,y3],[y1f,y1,y0,y2,y6,y5,y3],[y1,y0d,y0,y2,y6,y5,y3],[y1,y0z,y0,y2,y6,y5,y3],[y1,y0,y2,y6,y5,yu,y3],[y0n,y1,y0,y2,y6,y5,y3],[y1,y0,y2,y6,y5,y0J,y3],[y1I,y1,y0,y2,y6,y5,y3],[yk,y1,y0,y2,y5,yu,y3],[y0n,yk,y1,y0,y2,y5,y3],[y4K,y1,y0,y2,y4,y5,y3],[y4L,y1,y0,y2,y4,y5,y3],[y1,y0,y4M,y2,y4,y5,y3],[y1,y0,y2,y2G,y4,y5,y3],[y2L,y1,y0,y2,y4,y5,y3],[y4N,y1,y0,y2,y4,y5,y3],[y4O,y1,y0,y2,y4,y5,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7:LN true stop_T 8 stop_d_8_7:=lSF (nl:=313) (nx:=stop_x_7) (dH stop_P 3962 103 [0x1e851e031ea61e571e001e131e1661efc007708c7c781ef3001e4807071eb61e7f731e80e1b8f19f19b81e3c11ef6001e10e11e9a01121e0a1e12a1e651afd19,0xf1e0a121e1201e1a0171b81b81207708ab8a1b8101e3b81fd1a4a1e1a103101e007708b8b881e5f7411a1e3a31e241141e071b8131b81ef0101e2c11e261e871,0xe001e0bb1e0811b51fd1771e70a303e11ef10030b518101e18aafd1d381fd1ca81e1bb102101e007701e9212112b81f07811c611c61e281e071b81e0bb1e02f1,0x8f181ef01fb71e7a1b5110e1c7b1b1d61ef7101e0bb1e080e11e5a1ab51e40101fd058121ec0fd14e1121e0001e50e18cacaa1e0aa1e2a1e7010131fd1d41e4f,0xd1d51fd1d61e50e18caca81e80fd14ffd17a1e0001e10e11e4b5b5bcc23b51b51611aba3b91100773700383bb3bb381001001e60b510bc10101ab531b511a311,0x73003e11331010131bc1710131cf03071100110010101e6001001010e170e07110e11e107001e20e070e0710fd17d01017710e1c7b1b1d6107101010101101,0x101b1170e11e0cabb121fd1d41e40101e0ca1ed0fd150118aaf491e50e11121f4981e3001e021a1e4abc17171f1f121ea7fd15121e0a1e3afd1a01a1207708ca,0xcaaa1a1e3fd1d71fd1a5a107708caca81e0a131e4717131b81e67fb2fb911a1e2481fd0461e18aafd1d881fd1ccca107701e221cf1e47171e0bb1e021e67fb31,0x12121f12811c61e0ca11771e201ed0f521e80101e1fd17f1fd1811e50e14a4a1ef1001e001e001e001ef100e11e2b9161b51fd1a619137373e11efa273371efe,0xb51e061e091e071e071e1cffd1d91e1cffd1da191f131e291e237373e11ef107337110e1110e070e07110e11e107001e20e070e0710101e600100101010b50f,0xd184001017710e170b5b1b1b5107101010101101101b1170e11efe0b51e2fd1d91e2b01e371e0711cfbf11b51fd1851e2b51e237373e11ef1073371e2cf1b03e,0x11e573731efa0b51e2fd1da1e2fd08a1e371e0711b51fd1861e2b51e237371e98818cf8b518811cf81877cf1cd1b51e67bf1bffd1541cdfd180b51fd08a1cdb5,0x1b577b51f00fd088171717171ef319fd1db1ec9fd1a11e791e3cf1e07e19a9a7e11e1f1c1f1c3aa3313317e11e8b81e0f751e021e071711bbb0112821fd18911,0x21e0cfcf1e23117720201fd1dc1cd7f4c7b9077b27200221017cece17170e077027b1b0b172827fd18a7227723a3a33b5b5331717e01717e0337e03370e3a1e3,0xe11e10a00110e8bb0e0a1001a0110101e001a110e010e0fd1551a010010201012a10e12e11051010101010101f49120e11e7b6112b51e0b51e7d6fd1a21e2b5,0xb9171f1f121b517110770f02b1b1d617b81b872727e2be770b807270207e01127b8210107d6b6771b81e07e0b8fd1a37b81717b8007e10b8b1b1b80ea10e010e,0xb90e07ba970e0ba070100ba0e09b1b1a00be010e010ea10ba010e1ba0e07b1b1c70e3bb0e080e2ba31b53001e34bcfd1dd4a0b5404f494cf3e1bc4b84e1b5fd1,0x563e041e0bc411a41477b5433b8441441330e01b50100110101e001bc110e010e0fd1571001bc00b5001e30e11e10e09110e680e0bb0010fd18b0101a410e14a,0x4a1041010101010101f491fd1de0e1354fd1dd3b5453b5b5fd1a6b9e065e03b5b9b93b9b5b53b53cf3b53cf344345454b84fd1d74b9b54b5fd158433b835935b,0x93b55e1c235353e1b9b9553e0b55b95b8335b5b9b9b8b833b8b833b90ea10e010ebb50e07b5b9701070b90e3b90b5b1b1b500f0b010e010ea10b9010e1b90e07,0xb1b1c70e3bb0e0800b90e01fd1df1fd1db1e2c21c21a17e1b8e11efa27e11e3b51fd1a7b51bab510770b5b1b1f021e3b511a311b51ea7131b817113007e0377a,0x1001e0b87fd1a8b8707e1b800b8b1b1b817b8137e0a737e0f0b7711b83377f3ab571b8717717171e3b81c5b81d2217e12bbbb21e3211a31121ea7171b81311,0x3289b093bbbba2a1fd1deb81e0b8dfc522b877c72b8bbb0bbb8281fd1e0b813b8a9ab83b53e2b877f7d11f7dfb4cfb8221221cfb8331e0313b8cf200277b8b9c,0x522300b8b8ce3b8b5b80e0770b828b1b8b1b021fd1e11b8b9f7c2272273a3a33b8b5331b91b9e01b81b8e0337e03371e201efa001e001e061e2c11ea01e001e0,0x1e001121fd18c1e50e12e11ef100e11010110011001e6001001010e1707001090fd18d001017710070e09b1b1a110e0be0010161107001e20e070e071071101,0x1010101101101b1170e271101ef700f7e1101e2fd1941e7010110e1fd08bc7c7fd08b1e361e4c11efe0061e101e001e00e21e7b61e1b51e4001ecb5b9101c712,0x1e20110e1c7b1b1d61e4b61fd1e21e1b51ba1e10e1b5b1b1d61e3b61e1b51e2001e80131c7101e10e11e4b9b5b9c23b91b91611b5ba3b91100773700383bb3bb,0x3810101e60b910fbf10101b9b531b911b53110073003e11331010131b91710131cf03070e01010110101e0017110e010e0f7f10100b50e0a00110e11e10e0711,0xe261e2080e0bb0010fd19501017710e1f02c7c7f021071010101011011017170e1310071003040e27070e0700f974030e217e0b237071631773771017737003,0x73bb373807b57fd19637073773770073003e40e23070770733703071ef200bf1e601121e7010110e12e11e361e4c11efd001e001e001e00e21120201e422dfc2,0x3b51216112ba3b91130273720282bb2bb2812121e67b51b5fd15a1212122dffd1983b5121123113232282e08133171713121717131223320e0100180110101e0,0x18110e010e0fd15b18010e080e0a00110e11e10e08110e68001e20201012fd1e010e12e110c61010101010101ca120e1212021202e282bb2fd1d32fd1d82b5b,0x52b5fd15c22cf22bf2883122cdfd19a3b52216312b03bb2130273720212b5bb2bb2b58bf322cdfd1993b52232cd3b523232282b522b583e0bbb5bbb52332b5e1,0x23322b533b520e180e880e6f800e180e320e0fd1dc2fd1e120e1ce0080e2a2822d0200f010e21060e010e0fd1e30e810e010828d08280e260e110080e160e010,0x210e1210e1122cefd1e43b50216312cd3b52100273700272bb2bb262020e22020e0b500f812020022cefd19b3b5023232002300282e083e00e23020b5b50233,0x203028080e27080e0ce00fc08100810080800cefd19cce0ce7b8b870770ceb5b8ab8b5cea8c7c787cefd0890e1cee0fd1d2080800770e278b878800770071070,0x786b8bb71771e8a1e0b51eb71e001e1bb1e1661ef60fd19d1e407708c7c781ef0001e4807070e28f01e10f010e310e0108e0d08e00e180ecf820e180e9f01003,0xe258e1d080e210e010ea60e110080e160e0100313e21310e1310e113ce3301003733003e6003e4b503303e4030e44004303003ce330e033003e30e230303031,0x10e111030e050e2110e08110e68001e20101101101e2001001010100112310e12e111011010101010101013120e750e01010e2101050e010e830e010e150ef90,0x32320e12e10ef0023320e230ef8030e210e332320e12e1010e21010e04010e610e030ef2023320e12e28b42bbb42120212024232b5b42b4b422b422b43323322,0x325232132323232e0b422b43e1c5cdc5fd19abbc53c5bbb5bbc023e12312b0bbbb21b4027b5720212323283b53c523322b433c02010e21030e050e310e08010e,0x26010e160e010efc0b42b420e12e10e0c6fd1e30ed28820e1210e12123252523018828010e2887621080282321272020e220020e1800820200280b42b8202b40,0x2e10880880e28020b8f010288208020e350e01010e2101050e010e0c80e730e050e150ef9052520e1502522520ef2025e0250e1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8:List (List Nat):=[[y1,y4P,y0,y2,y4,y5,y3],[y1,y0,y2,y2M,y4,y5,y3],[y1,y0,y2,y4,y4Q,y5,y3],[y4R,y1,y0,y2,y4,y5,y3],[y2K,y1,y0,y2,y4,y5,y3]]
set_option maxHeartbeats 0 in
theorem stop_l_8_8:LN true stop_T 8 stop_d_8_8:=lSF (nl:=313) (nx:=stop_x_7) (dH stop_P 398 7 [0xe130ef5030e010e010e21010e04010e640e030e532320e12e10ef0023320e12020e2210021002020e0b400b4202003233023250e0132320023002e13e00cece,0xc5fd1e40ce3ce0e2302312b4b6ce210027b6700272323260b63023320302e34242323212021202442442e13232332332232320213232e233cd3e112b42133b6b,0x5b5b623323e42332302733202323232323320e350e03010e21010c60e010e210e23010bd0e9c60ecb6e10e1c9b6c9b60ef00b6c9b6c90e1b610e181b63b65b65,0xb63c6c6ce7c616b6c60e11007e0100b66c9c63b0717e080b60e27080e0c600c6c90800b6ce07b6b670770c9b6c9b607cec6fd1d20c67c60e280c900770078c97,211289863]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8:List (List Nat):=(((stop_d_8_0 ++ stop_d_8_1) ++ (stop_d_8_2 ++ stop_d_8_3)) ++ ((stop_d_8_4 ++ stop_d_8_5) ++ (stop_d_8_6 ++ (stop_d_8_7 ++ stop_d_8_8))))
theorem stop_l_8:LN true stop_T 8 stop_d_8:=(LNa (LNa (LNa stop_l_8_0 stop_l_8_1) (LNa stop_l_8_2 stop_l_8_3)) (LNa (LNa stop_l_8_4 stop_l_8_5) (LNa stop_l_8_6 (LNa stop_l_8_7 stop_l_8_8))))
def stop_x_8:=t16 stop_d_8
set_option maxHeartbeats 0 in
theorem stop_n_8:517=stop_d_8.length:=by decide +kernel
def stop_d_9_0:List (List Nat):=[[yo,y0,ya,y2,y4,y5,y3],[y1,ya,y2,y8,y4,y5,y3],[yg,y1,ya,y2,y4,y5,y3],[y1,yj,y0,ya,y2,y4,y5,y3],[y1,yw,y0,ya,y2,y4,y5,y3],[y1,y0,y2,yP,y4,y5,y3],[y06,y1,y0,y2,y4,y5,y3],[y1,y0,y2,y4,y0g,y5,y3],[yS,y1,y0,y2,y4,y5,y3],[y1,y0,y0m,ya,y2,y4,y5,y3],[y1,y0,y0m,y2,y4,y5,y3],[y0e,y1,y0,y2,y4,y5,y3],[y1,y0,y4S,ya,y2,y4,y5,y3],[y1,y0,ya,y2,y4,y6,y5,y3],[y1,y0,ya,y2,y6,y5,y3],[yk,y1,y0,ya,y2,y5,y3],[yV,y1,y0,ya,y2,y4,y5,y3],[y0q,y1,y0,ya,y2,y4,y5,y3],[yA,y1,y0,ya,y2,y4,y5,y3],[yC,y1,y0,ya,y2,y4,y5,y3],[y1,y0,ya,y2,y4,ym,y5,y3],[yo,y1,y0,y2,y0u,y4,y5,y3],[y1,y0,y2,y0u,y4,y5,y3],[y4T,y1,y0,y2,y4,y5,y3],[yo,y1,y0,y2,y4,y1h,y5,y3],[y1,y0,y2,y4,y1h,y5,y3],[y2N,y1,y0,y2,y4,y5,y3],[yJ,y1,y0,y2,y4,y5,y3],[y1,y0H,y0,y2,y4,y5,y3],[yo,y1,y0,y2,y8,y4,y5,y3],[yo,y1,y2,y8,y4,y5,y3],[yg,yo,y1,y2,y4,y5,y3],[yo,y1,y0,y2,y4,yb,y5,y3],[yo,y1,y0,y2,y4,y6,y5,y3],[yo,y1,y0,y2,y6,y5,y3],[yk,yo,y1,y0,y2,y5,y3],[yV,yo,y1,y0,y2,y4,y5,y3],[y0q,yo,y1,y0,y2,y4,y5,y3],[yA,yo,y1,y0,y2,y4,y5,y3],[yC,yo,y1,y0,y2,y4,y5,y3],[yo,y1,y0,y2,y4,ym,y5,y3],[y1,y0,y2,yh,y4,yb,y5,y3],[yf,y1,y0,y2,yh,y4,y5,y3],[y1,yj,y0,y2,yh,y4,y5,y3],[yF,y1,y0,y2,yh,y4,y5,y3],[y1,yw,y0,y2,yh,y4,y5,y3],[yG,y1,y0,y2,yh,y4,y5,y3],[y1,y0,y2,y4,yl,y5,y3],[yA,y1,y0,y2,yh,y4,y5,y3],[yC,y1,y0,y2,yh,y4,y5,y3],[y1,y0,y2,yh,y4,ym,y5,y3],[y1,y0,y2,y8,y4,ye,y5,y3],[yg,y1,y0,y2,y4,ye,y5,y3],[y1,yj,y0,y2,y4,ye,y5,y3],[yF,y1,y0,y2,y4,ye,y5,y3],[y1,yw,y0,y2,y4,ye,y5,y3],[yG,y1,y0,y2,y4,ye,y5,y3],[y1,y0,y2,ye,y6,y5,y3],[yV,y1,y0,y2,y4,ye,y5,y3],[y0q,y1,y0,y2,y4,ye,y5,y3],[y08,y1,y0,y2,y4,y5,y3],[y1,y0,y2,y4,ye,ym,y5,y3],[y1,y0,y2,y8,y4,yd,y3],[yg,y1,y0,y2,y4,yd,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_0:LN true stop_T 9 stop_d_9_0:=lSF (nl:=517) (nx:=stop_x_8) (dH stop_P 7154 7 [0x3b790b7960e23030e23034990593903e105303e10e13040e240300990390e23090b5303e1030b50b790e15bc9059095050e0b700b75050096009065966059065,0x500f100e099099b00a99099c2f1609590e29095e1059095950c2505c55b40f030b44bc0049499a994e10a404a4a0b790e14040e0b700b74040060e0640400f1,0x70e094094b000990490e29090cb404d94cd0cb0cb0e730ef9040e0d10e840e040e3cc0e0b4040e43e1040e23e10e630e040e460e29040e030ef203e10e2b4242,0x2420243242323324242423244244224224244244f3d2049244024342434204cb244024524432934234232432322492424e02944283324e02344294429242439,0x232489349434a9a92332343423322b433cb25050e3b795050e0b700b7505005a05995e1059095950990990590e29095be095c2090c30606099b3099b0090cc50,0x5cc5b40cc0b406090b706460949060994be094f23090d50606094b3094b0094040e0b70094040e0b700b740400a94094e10a404a4a0990490e29090cb404fd08,0xd4cd0cb0cb4040e240400c1900c100c1404005404e29905404545099049060906090e29094c290cc404cc4b40c30606094b3094b0090cc0b44bc4c24c14bc4b2,0x49494be465c24f23564994c356465c24b35b04b05c24e2bc4944c144c24cbc14cbc14c14c54545449449454545454c2f4f94c29cb9f1a9fba9c54cb4c24c54c5,0xc5cbfbacb0040ef214040e040e44e10040e04e10e060e840e040e3cc0e0b40e640e040e290e29040e040ef204e10e2b44040060d3060c00e14040e0d300c3404,0x649460909f104f1704e10994094949060f140d5060be4f2b0c34be0990b3c4b00b0c4b30f1df2404f610e2c40f220cb404c44f220c3c40c4c309c059906090,0x906095c2095be09c3099b0099b35050e25050e0d300c35050059a905e109599095950990590e29090cb505c45b40c40c424424042400240e0440e12020e04004,0x2002002424242424402944042420240224224244b00049240024e024e0004cb240e340904084404e0040409040900992400890490440e28020440244200b4002,0x11911090b791e2a101a101410141010b710b710101e1559c24915194a491a14554415054045451109091e091b2009949c2f4f1019141f50009944f3ff2310190,0xf1d0707094bf094b00910410194c21441010191910010c2f031c2001c2c5f5f1c2c5cd10f03cb1cb001b4f5fcc1ccc5b40f030c5abc9a9090b790e1a0a0e0b70,0xb7a0a0a990a99f16a9099a9a0a909a9a060909069f51099f62090f240606099bf099b009e0c20e29090f03f030cdf5ff5fcd0f030f034004e3be09094c29c29,0xc2404c5c24c5c24bc949090b790e3b700b7404049905949005404545060909060f610606094f00094b0090e29090f030c50e850e040e0d50e060e090e060e3f,0x30e040e3cc0e0b40090ef8090e4b6e10e19b69b60e670e0f1a0e8b30e0b00ef50b6ccb6f220e1240e12424252524284b30bb0908092bb4b08b4924c9c52b4c9,0x400b4cb2b40e228928090b490e12020e0b400b4200200288029a90c92c92029022a22a06090906c9c609c9c5090f220606092800bb92bb00890990c990e38b40,0x90ccc902c9c9200b40020e850e040e0c30e090e090e0be0e7cb0e3cc0e0b400c20ef80dc0e44e10e145450e670e0c20e8b30e0c40ef30404cc4c50e12420202,0x424252524284b323092809234f3e203cd2b4303b4cc203cb2b4302442832823233282824232b4b42b4b422b422b428832b43cd232323232e05225482b44cd283,0x32b44c5234f222b44be2b428253b023258c23c5cd83c58cc8f222b433cd23cc3c5243b434b42b433f22200b40ef20f2c0e0b70ea80e4b62b620e05040e3b402b,0x422b420e6be0e0c50e2b30e090e0f250e090e0c30e260e18b30e1b0b00efb0cc040e32c9ccb62b40e2b400b40e650e0b70e0c00e260e050e050e850e050e350e,0xff030c00e150b7030bc0032320e12e10e35f400ec50e030e830e050e123320e15050e0b700b70609060b75050e0b700b750500b75ac000b7565bc065e105f030,0xb45b450b7c00b7b7f26f2d0b75b70e2b70b40be5f2e0f415be0c306060d50b35b00b05b30f03505d95b40f030b40993bcbc0c0b70be3f640c03be0d506060c00,0xb33b00b03b33040e23040e0b700b740300a303e10a303e10b7b703b70e230b70b5303e1030b503423303050305003c1003c023233be030503050323032323032,0x430e12002002300240e1400420200253303323322323232302302e103a033002500330e23020e133023320025330023232323030234434a4a34c143c13bc494b,0xc3c14c1c14c1c1433b435353c133c033b7393bc3935353e2c1f52a3c1365f2e563f2fac0af53a33b43c1c03c13c13e2c356365c33b33b03b03b3b433b40c2c23,0xc1c1060f770c0063c0c10c006060c00b33b00b03b33040e23040e0c100c1403005303e105303e10c1f2703c10e230d90b5303e1030b50c0d33d1d1060f140d50,0x60be3f650c03be0c0c00b33c0b0b00b03c0b3b33040e23040e0c000c340300c0f543c003e10b5c030c03e10f30f3103f1e0e230c30b5303e10c330b5c0060c00,0x6095050e25050e0c000c350500bc56065b7060c00d5060be5c00c35be0c0c00b3b5b00b0b5b305f42ac005e10c05b5c00b55b550f43f6605f550e2c40b40b550,0x5c45b40b50b505525506050a05255bc052505250c00506050b4250b0252500592550e1240024002020e05005202003033ac00e23525352500253f03002b4252b,0x4253e005a5f5605350e23023325e02300255b5002b4232325053023320302099060e065bcbc05050f540e0f4205b00b050e15bc05bc05050e0b700b75050ab7c,0xb7b7f67f280b75b70e2b70b45e105f030b45b450f03505d95b40f030b4036b763bc063bc09049bcac0b73e10a303e1099060c000b7603030c00e0c003b00b0,0x30e13040e0b700b740300b7b703b70e230b70b5303e1030b523423e12533253323e023233c13325332523232323232324324242323232024202442442e132533,0x23e22323e0232e233a3e10252033ae123323e42332302533202323232323320991e205b7f260b71516101b23ac1f5200c1f271a1b2101c055f68f2e00f32c015,0x1f570f3007070f430bf3b00b03bf11091191e2a101a101410141010b710b71010155b7f673b7151b53a3b51a1355331505303e1103101b73c11331010131b710,0x10b5b51b5001c13cf1cf3f3410b5b51b5001b43313f44b4030b5099abcbc060f40b7f2d0b70b7660f45af690f35af580f3106060f660bfab00b0abfabc09abc,0x90e1a0a0e0b700b7a0a00af56b7f28ab70b7b5ab5a0ab50b5ab5ab7b7c10e2cf0b70b5b50f59cfcff460b50b50be3c13be0c130c104b73e1b7c1b70f033033c1,0x33c10993bcbc060b70b7060f1e06060f550f003b00b03f003bc094bc90e3b700b7403005b73b7005303e10e230b7030f030e0d50e060e0d50e060e850e030e3f,0x30e030e330e0b40e2fd0200e8f530e070e8b00e0b30e390ef60b5ab5a0e1b5ab5a0ef30f06ccccf060e280b32bb5b0285b30bb0b0240e12423252523e123f0d,0xfd0922b43300f0db52b50e399288060b40b7060c62b40d92b40c306060b4082abbb00bb2a8b328092890e12020e0b400b420020e02b43b703232023022a22a0b,0x7b703b70e3330030cc3023320030020e0c00e0be0e0c30e0be0e850e030e7b50e330e0b40e2dc0e8c10e070e8c40e0b30e3c20ef603e10e13e10ef10303e10e1,0x230b3233f3e233b3230c0242020232323232320332b4303e020332b53023323b423e12b433283323e023e02b4332b423233b023233b32323283282823232b4b4,0x2b4b422322b432b433232323232e03223e0f343e08cc8f062b43e023e123e32b43e020e280e8b40e0b40e0b30e0f780e0c00e0b30e0c30e260e2b00e080e3b40,0xefe032320e05030e3302b522b520ef90cc030e323cc32b40e2b50030e1141414ba141ba1baba1e34011401baa1aa1a1a1541135543151a14a1e2454545451441,0x1a11a11465a114a4f471ba1ba1a1a131c11a13113bc50591159403f361ababa1baafd0931aa313ab44bca1ba1c11d21b440564650485a4b05ab4bad2ba114040,0x1e45bc4bc1e031bc550c2430c0151bc4aa40564650485b04b058141414b9141b91b9b91e2b9bc1bcbc1bc1bc154113554315114a1a14545454514411bc11bc1b,0x91b91bc1bc131c11bc131bcb9b91b9bcfd0941bcbc313bcc51b91c11df1c1f37b9dfb9010e0f6b010bc0efe06010e21001bc0e0f480e0d5001bc010f380e010e,0x3b00e080e430e294e1060e24a4a0ef0030e0f040e8b30e030e34c44f3b0e26010e21006010e2100190e0c00e09001bc010f5a0e010e3b00e080ef11a0e25e20e,0x260a5a50ef0050e0a0e8a0e0a0e35c45b40e1414041404e3844a8a884e28848848848848b0418848a1431bc880f6c430b3a81bc414f7a484140864680ae04a4a,0x43a943a84e2a4ae0848aa4e188a48a8a8a8a8438f20a843a88b5a88f3ba883a3884cb4f3b4848e2b08515050515aa51aa5aa15519a30d95509a31bc515f4a5a5,0x150a656a0aa85e3a55ae25e2aa5aa5a5aa5a5a355a35e3a5a5aa5ae085e1ae05ae853af29aa53ae0f02ae0f3bae03a3a85cc5f3b58b058e310101e2bc11bc11b,0x7f3910b710b710101b7b711c1c111c0090c0190cccc0f20ccccf2911b711b71b7c110101cc1f071bcbc1cc101cc1c11c306160d51b30b01b00b30cc0cc110e11,0x10e0a0e0fd071110e11e001bc0e0be0e0d5101bc0061e00e0b00e08101010010101001e200100101010011c00e11c21c1c110e1f3bc4c4f3b100110110101010,0x1017101c11010e010e01b3001c40011001101c41f3b0e1118080118e0a8a8f6d118e11e081bc830f3e880b3131bc88b0808686801e181818818181881e288188,0x1881881881138b483181b4c11f3bb4ccb488b08e01881181181818118118131c11813188be188f3b118b383113b0881cc1f3b1188118e2b080ef1010e0f7b010,0xbc0ee80e28c6b4f37b40e0a0cc0e3608e1b080e710e010ea80e080e010bc0e0f5b010bc0e0b30e680e080e010cc010e388b08e00e260060e11001001e35b7001,0x1005f4b15515151551051051010141441e3441150505150054004554f0754e011b75f5c1515151b7161510101f071b4115e11e051c10509050f6e1519005e0be,0x5c65e0cc55155151015151506150f4c150b0150b40be0b4110e11e24451134341e031c10409030c01419004be3400343cc343c61001001e243141313310410,0x41010114414113311304031400430033f0734311b7114141b716141010131f07144141013131406140f3a1403130cd030cb010e0f7c010b70e930ef104010e21,0x1040e01001c10e0f7e0e0c0001c10e3cc0e0c60e33e1030e24040e23e10ef5040e23e10e640e030e4b2010e21005010e2101050e0100190e0c00e09001c10e3,0xcc0e0c60e750ef504e1050e250e24045450ef5050e245450e650e050e33140413034434e1343443e24e434344344314fbf344131343431331b3440f7f330b344,0x1c1304be344034534343e3443344343434c6343434f97434e1f2048448cb8f3c83384e034343e14e0b54e0f3c443e1488c633f3c84130503135e013f80553131,0x3535314519330d95509331c1503be553034434434545353453e2455455433535353e34533453535343534c635f81535455f295a45accaf3ca3d438c645535353,0x35335455f02455f3c453e158833810101e2b2b21bcb711bc1fc010b710b710101b7f5cb71b71c1090f27191f82fd0fd10b2b20f97f07f07f8116b71b7161b7c1,0xc11b2b210101f071f071b7661b71bcbc161c106160f981bf0b01b00bf1b2101f071fc10b20b2110e0fd09600101b70e050e040e0110b2001e001d50e060e0d51,0x161e00e0cc0e0c610101e2071010100100100101010011b2b211c00e1190e1f3cccccf3c11011010101010110011010101bc010101b21b210e010e01b3001b0,0xe3110e11184f19585f1948c6cc11b8c68c61e081b30bb0b0080b31bb1b000f19be8be001e10101e28c6181c61c6c610c610c61001001b4f0711b8b811c6090d,0x9190b4cc08f19f07f198c611f0711c6161f07161c61010118c611c61881b8101b8181c606160f3c180bb1bb0800f190080bebe0c0dc909dcc0060f140d506b2d,0x1b20c1b20b3c4b00b0c4b3dc0dc0e2be0b20e0b200c1dc0c400f4cf3a0beb2b2be0bebe0f3cc4c4f3c0b2f980beb20e2c40f3c0b2bebeb20bec4c4b20c40c40e,0x7be0e510e0fd100010b70edbeb8b8b40c60e2b40e05040e3b208c6b4b4cc80ec10e010ea80010b2010e38b8b2b88b2010b30e0fc2010c10e0b30e680e0b00e4b,0xe00b20e155b755b756565bc5b75bc5b75e16b765d05b46e1c0565665e1665656b45d0e0566c0566f99f9a6656e65be5f6f5f9b5be6656e056b4b35d0e05b3565,0x65d05b46e14bc4b74b74bc46e0c064be4f9c4c04be46e046e04b3ad04d0ab344b744b746464e16b764d04b7466c06e04e2664664ad04d0a46e046e646464d04f,218724065]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1:List (List Nat):=[[y1,y0,y2,y4,yb,yd,y3],[yf,y1,y0,y2,y4,yd,y3],[y1,y0,y2,y4,y6,yd,y3],[y1,y0,y2,y6,yd,y3],[yk,y1,y0,y2,yd,y3],[y7,y1,y0,y2,y8,y4,y5,y3],[yg,y7,y1,y0,y2,y4,y5,y3],[y7,y1,y0,y2,y4,yb,y5,y3],[yf,y7,y1,y0,y2,y4,y5,y3],[y7,y1,yj,y0,y2,y4,y3],[yF,y7,y1,y0,y2,y4,y3],[y7,y1,y0,y2,y4,y6,y5,y3],[y7,y1,y0,y2,y6,y5,y3],[yk,y7,y1,y0,y2,y5,y3],[yV,y7,y1,y0,y2,y4,y3],[yA,y7,y1,y0,y2,y4,y3],[y7,y1,y0,y2,y4,ym,y3],[yJ,y7,y1,y0,y2,y4,y3],[y0e,y7,y1,y0,y2,y4,y3],[y1O,y7,y1,y0,y2,y4,y3],[y08,y7,y1,y0,y2,y4,y3],[y0f,y7,y1,y0,y2,y4,y3],[y7,y1,y0,y2,y8,y4,y3],[yg,y7,y1,y0,y2,y4,y3],[y7,y1,y0,y2,y4,yb,y3],[yf,y7,y1,y0,y2,y4,y3],[y7,y1,yw,y0,y2,y4,y3],[yG,y7,y1,y0,y2,y4,y3],[y7,y1,y0,y2,y4,y6,y3],[y7,y1,y0,y2,y6,y3],[yk,y7,y1,y0,y2,y3],[y0q,y7,y1,y0,y2,y4,y3],[yC,y7,y1,y0,y2,y4,y3],[yX,y1,y0,y2,y8,y4,y5,y3],[yg,yX,y1,y0,y2,y4,y5,y3],[yX,y1,y0,y2,y4,yb,y5,y3],[yf,yX,y1,y0,y2,y4,y5,y3],[yX,y1,y0,y2,y4,y6,y5,y3],[yX,y1,y0,y2,y6,y5,y3],[yk,yX,y1,y0,y2,y5,y3],[yr,y1,y0,y2,y8,y4,y5,y3],[yr,y1,y0,y2,y4,y5,y3],[yg,y1,y0,y8,y4,y5,y3],[y1,yj,y0,y2,y8,y4,y5,y3],[y1,yj,y2,y8,y4,y5,y3],[yF,y1,y2,y8,y4,y5,y3],[y1,yw,y0,y2,y8,y4,y5,y3],[y1,y0,y8,y4,y6,y5,y3],[y1,y0,y8,y6,y5,y3],[y1,y0,y2,y4,yn,y5,y3],[yH,y1,y0,y2,y4,y5,y3],[y1,y0,y2,y0a,y8,y4,y5,y3],[y1,y0,y2,y0a,y4,y5,y3],[y1,y0,y2,y1g,y8,y4,y5,y3],[yA,y1,y0,y2,y8,y4,y5,y3],[yC,y1,y0,y2,y8,y4,y5,y3],[y1,y0,y2,y8,y4,ym,y5,y3],[y1,y1V,y0,y2,y4,y5,y3],[y1,y0,y2,y4,y0w,y5,y3],[yc,y1,y0,y2,y4,y5,y3],[y1,y0,y2,y4U,y4,y5,y3],[yg,y1,yj,y2,y4,y5,y3],[yg,yF,y1,y2,y4,y5,y3],[yA,yg,y1,y0,y2,y4,y5,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_1:LN true stop_T 9 stop_d_9_1:=lSF (nl:=517) (nx:=stop_x_8) (dH stop_P 7604 120 [0x4e2a4ba4e2bc4c14bc4c1b2c1b24b44b445454b2be4c04be4bebe4b2545b245454b2fc3ba4b2465f6f564fd108bae2f3dbab44b2c04ba4be4b24b44b256465b2,0x4b35d04d05b3b4bab2ba4bc4c14c14bc4bebe465fc54c0564c0b24b256465b24b35d04d05b34e2bc4b94e1b2c1b24c14c145454be4c04b2be4b2545b245454b2,0xf83b94b2b9e2fbab9fd0984b94be4b24b2b2b9b2b91b71b71e2bc1b71bc1b21bc1b71bc1b76b761d01b716f996161b2b2fc3b2f831b21c0fd10bf6ffd10cc01f,0xd10d6776bfd0d0bf1661616beb216be1671761616166167616761b2d0d01d0b2bf167616761b3d0d01d0bfb36767bcb7bcb76e1bcb7bcb76b76bcd0bcb766f9a,0x6e0fc6f9df9efc76e1bfd0d0bf66b26ebbfd0d0bf6e1bcb2b2bebcb2beb2beb26b26e2bed0b2d0b2b2bcb7bcb76e2b76bcd0bcb76e5f00d0d0f006e906600c0f,0x54550059bdd10606060600f9fc35bd590059bdbdd1d105bdd10f4c550550b4bdb00b0bdb450050e35bdb7b7005bd00fc8fc950500506e005650500606cb0e25e,0x10fca0f705566050fa0b45c8b4c8566cb066f84fcb06560606060606065be5fa15fcc5be0fcd0c3556e3050c3b4b35c4b4c45b30566550f855c85b40b4660c86,0x6030d5aabd943bdd10a094bd0e14bd0e06cb64be4fce4cb4be040c36e144660a0c34cbac44c4ab3066003c0aa00a9430606060603dacb0f3a430440cdda303da,0xcb40040e340400406e00464040e06cb0604e1040fa266440a0fcf4af0f4cba0660460606060606060466440fd1214f0f4f060f86660c866bae0435e143b6bacb,0xfd099b6fd093baba43b6b2b6b243403c35bd5950594bd3d14e0b6b4cb3b63b4b44e2a4ba4e2bd404bd4044bab2bab244ba4b44b445454b2be4cb4be4bebe4455,0x445545454b2f87ba4b2405fa1504fa3b6abab2baab6f88bafd075bab44b2cb44b6b244b6b24b24b4440c355664466550c34b35c44c45b3b6b4bab2b6f3dbab44,0x30c055bdc243bdd1550c24bd40404bd4bebe405fd1264cb504cbb2440c355664466550c34cb5c44c45b3b9e0435e143b6b9dacbb6fd094b9b943b6b2b6b2434e,0xb6c5da3b63dacb4e2bc4b94e3b9b2b9b244b94cb4cb45454be4cb4b2be4455445545454b2f89b94b2b6bcb9b2b9bcb6fd128b9fd031b9f0644b6b244b6b24b2,0x4b2b6fa4b9b2b6faab9b20660c30b7c3b70c390bc0cbd19094d10e2cb040b3c40c4b30bc0d3c3f8a0bcc30c34040e240404040466060f8b0c3060b24f8c0c34b,0x20b3c4c80c8c4b30fcaf704fa204e2c44b30fa5fa604fa70c40b34c44b30c30c0b7b70bc0c0c30bc0c0d3f5e0c30c0bc566060fa80c3060b25f8d0c35b20b3c4,0xc80c8c4b30660c05d10cbd1c00e2cb050c40c45050e25050505005fa0afcf05e1b45c450f8efa905f8f0c40b45c45b40770f30bd909bddd1106061e001b2bdbd,0xb2dd00b2f981bd1b2101c3bdbdddd100d5d51bd1d11e00bfbdb00b0bdbf10101e2bd101bd101bd7b7101bd107fd136110676117101016f846161b2b2f87b2f89,0x1b21cbfd137fa1fd138cb1f900fa576760f8ebfc7c7bf1061016beb216be110611061616100110c176e011660b20fd13a1b2b2c71b2b2bf110c376e011660fab,0xc31b3c7c41c4bfb30fac760c8760660f31bd909bddd060606060fd13dbddd0d5bddd0bc60bfbdb00b0bdbfbd0bd0e2bdb70bd0f910bc06e0066bd0bd006fcb6,0x6fd13ffadfaefaf0fa66e10fa9bfc7c7bf66b20606060606060fd1436e10fd144bfc7c7bf0fd145660c8660bef11b2f11be0b2f1100f11beb2beb26b260b26e,0x10b2beb2b2beb2b20660f1ef11909f11fc4060606060bc60f00f11b00b0f11f00f110f110e3bc06e0066f110f11006600fa76e10f8ff00c8c8f0006060606060,0x60fd146660c8660b706e00bc0660bc06e00b70660c3660c3660660b2660c3660b3660c8660660d10d1060d100660d10b20c40c4bc0bc0e2bc0bc0bc0bc00660b,0x2f88fd128b2b3c4c4b30660660606b2c4c4b30c10beb2b20bc0beb20bc0beb2b20c10bebc0c3beb20c3beb2060b20c306e10b3c4b20c8c4b20660dc0dc0e2beb,0x2d10beb2be0c40c4dc0dc0e2be0b20dc0c400f85fd1210beb2b2beb3c4c4b30b2fd13a0beb20c40b3bec4c4b20660c3b40d1d90e2d10b20b30b7b0b00c8b00bc,0xc4d1b00b08b38080e280800bc0d3b3fb00bcb30b380800b4f860b2b4fa4b40b3b4fd148b4fb10b38b3c4c4c380facfd1450b2fd146060f92060b308c308b30b,0x2c6fd14bb2b20b38c4c3c48b36e00c3c30c3d3f8a4d1d1060fd14c0c3060b24fd14d0c34b20b3c4c3c8d40c8c4c3b3fd14e0c0c0cbd1d30c34d10e2cb040c3c4,0xc4c34040e2404040400fd14ffd1504fd15104e2c44c30fb2fb304fd1540c40c34c44c30c3c30c3d3f5e5d1d1060fd1550c3060b25fd1560c35b20b3c4c80c8c,0x4b30c3d30c35d1cbd1d30e2cb050c40c45050e25050505005fd157afd15805e1b45c450fb4fd15a05fd15b0c40b45c45b406606e00c3c3fd15c0c3c3fd15d0d1,0xb70b2c3fd15e0c3c3b20b3c4c80c8c4b30660d10d1060d10b760d10d10c40c4bc0bc0e2bc0bc0bc0bc00b7b70fd07afd15ffd160fd07ac3c4c4c30b7b70b7b70,0xc40c8c3c4c4c30b2b20b2e00c3dcfd1610c3dcfd162060fd1630c306dcd1c10b3c4c80c8c4b30b2b20dc0dc0e2b2dcd1b2c1b20c40c4dc0dc0e2b20dc0dc0c40,0xfd164fd1650b2c1c1b2c3c4c4c30c1fd1660b2c10c40c3b2c4c4c10c8c80b3d3fb00b3b4fd1670b3b4fd168060fd1690b3060b2c6fd16a0b3c6b28b3b30b3b3,0xc3b40d1d30e2d10c6c4d1c80c88b38080e2808080800b4fd16b0c6b4fd16cb48b3c4c4c380fb5fd16e0c6fd16f08c308b38c4c3c48b36e0fd14ffd15055fd15,0x7d16b7b76fd170c35d15c3d1d15d1fd1645b4c8c8b455b755b75a565bcb7b75b75bc5b7fd171fd1725e2b45b46b76af72565665e1b45c8b4c85ab7f725b7b7fb,0x6f736b75b76c86b45b25f745fd1775b2b4b35c8b4c85b35c85b44c3ad14d1ac34bc4b74b74bc466af72b74b24fd1784fb74b24b3ac84c8ab36e04fd151aafd15,0x846cbb764cbfd1654fd16bcbc8cb44b744b74a464e2c84b746af726b764e2ac84c8a4b7b764b76c86c84c84fd17ab2e04554afd099fd15fa4c1c144c35d15c34,0xd1b4f3df3db44e2a4a4e2bc4c14bc4c14b44b445454c1b24fb84b24b2b245454c1fd17ca4c1465f74564fd17daf3dab44c1fb84c14b44b35c84c85b34c35d14d,0x15c34bc4c14c14bc4b2b2465fb94fb7564fb8c14b35c84c85b3b2e04554bccbfd160bc4cbc14fd16ccbfaacb4e2bc4bc4e2c14c145454b24fb84c1b245454c1f,0xd17fbc4c1bcfaabcfd1804c14c1cbb3b34b3cbd1cbc34b34b4b448cbc384cbc348b3cbc8d484bc4d44bc4b34e28484e28d448b34c8c8468fd1814b3864b24fd1,0x824b34b28b3b34b4484e1b4d4c84c88b34fd183fd18484fd1858e14c6485b3b3d15b3b3c35bc5d45b35bc5c8c856afd1865b3a65b25fd1875b35b28b3e2c355f,0xaaafd09ac3a5fd09ac358c8d4c88b35e2a5a5e2858a5a5e28b35c8b4d4c85fd188fd189a5fd18aa8d4a8b35c6d458b36e0fb2ddfb4dd1b7b711c1c1ddc1fd166,0x1c11c3ddd1fd18bc31d1fb5c8c8dd1b71b71e2bc1b71bc1b71bcb7b71b71bc1b7fd18cfd18d1c81b71b7fb6b71b71c1c1fd17cc1fd17f1c11fd18efd18ff74fd,0x190fb71fd191fd183c8c8fd18816b2161b7b2c11b2b21c81c81661c1c8c81c8c1fd1921b3c8c81c8fd193b36e0fb3ddfd15add6b7b76fd194ddfd195ddfd16ec,0x8c8ddbcb7bcb76bcbc6bcb7b7bcb7fd196bcc8bcb76b7f73b76b7fd197fd198fd199fd19afd184c8c8fd189b7b7c16c86c8fd19bc8c8fd19cb2c1b2c1bcb7b2b,0xcb2c1b2c1b7c1b7b2c8c1b2c1c16e0fd154fc4fd15bfc46b7b76fd16fc8c8fc4bcb7bcb76bcbc6bcc8bcb76b7b76fd185c8c8fd18a6c86c88b3bbc88b3bbc88b,0xcbbc88b7bbbc8b3bbc88b3bbc8bbc8c88b2bbc88b3bbb26e3c3b4b4fd09b6c8c86c6fd09bc3c68b3bbbbc888b48b468868c68c68bbc8bb8b76b4c86c6b4fd180,0xb48bbc8bb8b36c8c86c6c866bbc866c88bbbb88b3b3d18b3b3c38bc8c18b38bc8b3b4fd19d8b3b4fd19e868fd19f8b386c6c8c88b2e2c3b4b4fd09c8fd09cc38,0xb2c1c1b28b3c8c8d488b48b48e2c68b288c188b38b4fd17a8b2b4c1b48b4d4b48b38c1fd1928b2c18b388d488b2c6c8b2b2c80b0b00b42b459052b4b4fd09d06,0xb00b00600b4b32b45900592b4b4f3d05c9c50b4550b406060fd09d25520020e328b4b7002800b4fd1a02020e0b400b4250b025b00b00ab40e25252002b4002b,0x42b02b0e02ab0b40b0b0c5fd1a10b05b00e28b002b05c62b45c52b4002b4b4cc002b48b32b02b0e0280c5502c9b052b40b002030b3aadb933dbc00a09380e148,0xe0ab4b03c63cd3d93c600acc3cc00348b33b034b0b03803303acda90a3cd3c0060b00b00603c5fd08d0cd330cd06060fd08d4e030040e33040e0b700b744033,0x4300ab40b003e100a300343b034b0b030b0b003b00e23b008b00cb3033b033cd0308233232525232bab4cd2b4aba23c9c52b433203b32b45920592b43f3d2b4b,0x4ba2bab4f3d2442e2a2a2423282028202b4b42b4b4242324332323b4c63b42b42b4b432322422423b8cda3c5302b4203cdacdacd23cd32b43c5b43b83b823c53,0x2b4302b43cc20248b32b024b0b0282332330b355dbc233dbc0550c2384030483c6c6305c53d9503b4b4305cc3cc50348b33b034b0b0383e25e133c9b9c5fbac9,0xc5bcb933c9c5c9c533c9c5cbb9c9b9f06fba4e034434bc4bc34434cbc14cbc1443e04335353c63b43b4c635353433433b8fd1a2b83c5bccbbcf06c93fba3c9c5,0x3b83b833c533c5c933c90b0b00bfdb909dbf5f110b00b01e001b2b8dbc1f5f00bfbf1db1b2101b3b8dbf5ff3d00bfb31db1f3d0bf07070bf1e10101e28101810,0x1810181010b710b7110b011b01b0c5b01b01c1b8cdb8fd1a21c11d9b8b4b8d91b40c5f0208bfb0e0810b0101b0c6c11b0c6101018b018b010010b8f021f02001,0x8b0e11b08bf8bf10b8cc1cc0018b0e11b08bf8b30b0080b0b00bfdb909dbf5f060b00b0060bfdbf5f0bfdbf5f0bf06060bf8bcb08080e28080e0b700b78bc0b0,0x8b0b00b0fd1a1b00b0fd1a3cdfd1a4cd0f02f0208bfb0e08b0b0c10e28b008b00f02f0208b0e08bf0b0080bec6c1c6be0f008008c6c5c6c5b0c1b00f21c608b0,0xe08f000b0b00f00c5909c5fd09e060b00b0060f0006060f008bcb08080e4b700b78bc0b08b0b00b0b000c5f2108f00b0e080e28b008b00b008055005b7250056,0x2506050a05255bc052505250f9f0506050b4250b02520059250e1a05025005925592052500505005fc8fd17125020b4050550e252520025002252b425a505a5f,0xd1a505e00e2a025525e02500255cc002b4252b425055025520b4020990b756065bc060b70b7060be5fd1a60f6e5be0c306060c30b35b00b05b3509590e0b70b7,0x50f4b5b700b70b700b7fc9fd1725b7050fd1a005a05e105cc0b45b450b7b705b70e2cc0b40cc505cc5b40cc0b4343436e33393c23363a3e24943c0454534434,0x6c04cbf72433b45663e2c053593393b03355395659335363c23e1b4336050fd1a7050c03f0400490e3440044003040e0600fca403036606060606e2053c20c23,0x50550b43b00b03b4030336c00e23be393c2395563605093c0393c0393e0066c2fd1a806360e230633595c2330056e0009b33e15906303e10b4306600fd1a900f,0x540e1f04090be0f040e0600f70f040f040060e06e10fd1aa0be0960f71b00b0f7166c0066fd1abfd1ac06e00e2606be9c2906e10f609f7190660bef71bef600f,0xd1ad606600fd1ae090060900660656056e0050509609b00990e150505050e0600fa05050669066c2fd1af06560e26065e10956e10959506505c55b40606252b4,0x252b422922b42a2a2429242b424232b5b42b4b422b022b42b09b0268929a62b09b0253c52b4352b4b5626b5c0255338332828832323c0232925992b0253e199c,0x5fd1b0a939a9a9233233295c5239c0299b529282323283b53c523322b433b0255c255f675e2c25f5c5b75c25fd1b15fd1b256f995f84fb65b05c55665c2595c2,0x59c2c2fd1b35c2c25c2c2fd1ab565c2c55b0e055c2be595c259beb2c2c2b2b25c2c25bec2565c55b056e05c26656befd1b45c2b0b05b0c5fd1b5fd1b666fd1b7,0xc5b0b0c5c56b06b79f169f56f28b799fd1a5b7fd1b8b7fd1b9b76f9a6fcbf73b7b0b0fd1a16e0fd1bafd1bb9fd1bc9fd1bdfd1a8fd1ac669fd1affd1b09b0e09,0xfd1bed89fd1bc9b2fd1bf669fd1c09b09fd1c166fd1c2fd1c3b0b0fd1c4fd1c56b065e2a5ba5e2bc59595fd1c65baf6f5fa1f745b45b4ba5a559559559e05ba5,0x9595599ba59a99bae29ba95c295ba5be5d25b49c356ba6599b3599b059b4bad2ba5bc5c25f6e5bc5b256565beb965c2c2c056599c2c356b965c2c5b35b0dfb05,0xc25e2bc5b95e2b9f9b5fccfd1775df5c5b9595e09559c25b95c55df55c2f08b95c2b9e2dfb9df5b95be5df5c5c5b9dfb950050e450fd1c7050f9f5f040059005,0x50e0600fcd5050060690e0606556605060e05e10055605099599f71506060606e09066c2fd1bf06560060060606e205b6c20c2550550b4f71b00b0b4b45be59,0x5c259556e105099f60599c45906650c25c55b40b46066f04090e3bc0fd1c80bc0c3be0f040e0600c3f040c40066006e206be9c2906e009c09c49060606060660,0x6600600606060bec3fd1c90c3bebe0960b3c4b00b0c4b306e00c3bec4c4c30c3606622922b42a2a252b4252b42829282b425252b4b42b4b422b022b4a98a9282,0x9259629b0b02528852529f602929225992b0252689a629a99599c5fd1c0a959a9a9289a292b09b025c9c52b4552b4b4626b4f6025e0c6295c5299f60299f0229,0x25992b025895c55c52c9b052b42b4b0e02050be0f4c050c275057be0606060600c2c37759005977bebe7660550b47b00b07b450050e35dc005dc007050e0600f,0x8550500606c20e27557007700c55c2c5f71566c2076befd1b406760e2606775be5be770c20c37e067600c5b35c4c5c45c205767567be7be0707252b42b4252b4,0x2b459252b4b4fd1ca263b02b03628b4b32359285923b4f3e3b0b02b436263f6025522b422b42828282b4282b425232b4b42b4b422b022b4338332828832323f6,0x232b4225b0b02b0253e1b0b0c5fd1b58b03b08b08b02b033b02332b45c523b4c32b4b4be2b42b48b3232b03b0283be3be253b035b02b433b0220020e3280028,0x2020050b4050b400600b420200606b40e2b62b620b425b492b4b4fd1cb050b40fd1ad266002b42b02b0e0266b4066c5fd1c506e0060606060e266026b6be2b,0x4b6c52b40b40b325b492b4b4fd1cc05090b40c326e2002b48b32b02b0e02805b6c5b650b406602c9b0b62b40b0626e20b0260b794904090090904040e0b700b7,0x404046094906060909064be094fd1cd090c30606094b3094b0090a404e10a404a4a0990490e29090cb404cc4cd0cb0cb34434a4ba34433bc49493fd1ce4baf9c,0x4fcefd178433cd3a93ba9393393363936393ba3a3e299ba3936a9ba639bae23393c093ba3f0b3e2c3ba636a93b3393b039cd33ba3bc4fd1cf3c04bc3c0c0c2e0,0x3993d5b9636b5c03b33b03b03b334434bc4b934434b9c04cbfb7433d939c23b9c23393393b9393e2f08f08b93f08b9e233df3b93f0b3e1c033b9a0a0e390c00b,0xc09a0a0e0600c3a0a0066006e2069a9a096e009a9a060606060660660060060606099c0099be096099b0099b30660f0bc4c4c306063004036e036066c063e106,0xe036093e100fd1d000c00e13040e0600fa24030060c00066030309603b00b030660360e230606303e10d9306e2a00a6969a9a06e109a9a00c0090060e0609090,0x9609b00990e1a0a0e0600fcfa0a00660660e26060660f0bf0ff0fcd0606003d577a900a9373be040f0b0f3a04037a0a33060606067660330cd33037f0b3dc0e1,0x4dc0e06c26373f0b3f0b37007737003b33c43c43b330040e33040e0600fd1214030e06c20603e100730033f0f3f0f30760360e230603763363e10307]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_2:List (List Nat):=[[yC,yg,y1,y0,y2,y4,y5,y3],[yg,y1,y0,y2,y4,ym,y5,y3],[y0s,y1,y0,y2,y4,yb,y5,y3],[y0s,y1,y0,y2,y4,y5,y3],[yf,y1,y0,y2,yb,y5,y3],[y1,yj,y0,y2,y4,yb,y5,y3],[y1,yw,y0,y2,y4,yb,y5,y3],[y1,y0,y2,yb,y6,y5,y3],[yp,y1,y0,y2,y4,y5,y3],[yV,y1,y0,y2,y4,yb,y5,y3],[y0q,y1,y0,y2,y4,yb,y5,y3],[y1,y0,y2,y4,y1P,yb,y5,y3],[y1,y0,y2,y4,y1P,y5,y3],[y4V,y1,y0,y2,y4,y5,y3],[y1,y0,y2,y4,y4W,yb,y5,y3],[y1,y0,y2,y4,yb,ym,y5,y3],[y1,y2R,y0,y2,y4,y5,y3],[y1,y0,y2,yB,y4,y5,y3],[y2S,y1,y0,y2,y4,y5,y3],[y1,y0,y2,y4,y2T,y5,y3],[yf,y1,y0,y2,y6,y5,y3],[yf,yV,y1,y0,y2,y4,y5,y3],[yf,y0q,y1,y0,y2,y4,y5,y3],[yf,y1,y0,y2,y4,ym,y5,y3],[y1,yj,y0,yq,y2,y4,y5,y3],[y1,y0,yq,y2,y4,y5,y3],[y1,yj,y0,y2,y00,y4,y5,y3],[y1,y0,y2,y00,y4,y5,y3],[y1,yj,y0,y2,y4,y02,y5,y3],[y1,y0,y2,y4,y02,y5,y3],[yF,y1,yj,y0,y2,y4,y3],[y1,yj,y0,y2,y4,y6,y5,y3],[y1,yj,y0,y2,y6,y5,y3],[yk,y1,yj,y0,y2,y5,y3],[y1,yj,y0,y2,y4,ym,y3],[y1,yY,y0,y2,y4,y5,y3],[y1,y0,y2,y1w,y4,y5,y3],[y1,y0,y2,y4,y0S,y5,y3],[yF,y1,y0,y2,y4,y6,y5,y3],[yF,y1,y0,y2,y6,y5,y3],[yk,yF,y1,y0,y2,y5,y3],[y1,y0,y1i,y2,y4,y5,y3],[y1,y0,y2,yZ,y4,y5,y3],[y1,y0,y2,y4,y0j,y5,y3],[y1,yw,y0,y2,y4,y6,y5,y3],[y1,yw,y0,y2,y6,y5,y3],[yk,y1,yw,y0,y2,y5,y3],[y1,y1j,y0,y2,y4,y5,y3],[y1,y0,y2,y1N,y4,y5,y3],[y1,y0,y2,y4,y0x,y5,y3],[yG,y1,y0,y2,y4,y6,y5,y3],[yG,y1,y0,y2,y6,y5,y3],[yk,yG,y1,y0,y2,y5,y3],[y1,y0,y2,y4,y6,yl,y5,y3],[y9,y1,y0,y2,y4,y6,y5,y3],[y9,y1,y0,y2,y4,y5,y3],[y1,yi,y0,y2,y4,y6,y5,y3],[y1,yi,y0,y2,y4,y5,y3],[y1,y0,y2,y4,y6,yn,y5,y3],[yc,y1,y0,y2,y4,y6,y5,y3],[yx,y1,y0,y2,y4,y6,y5,y3],[yx,y1,y0,y2,y4,y5,y3],[yA,y1,y0,y2,y6,y5,y3],[yC,y1,y0,y2,y6,y5,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_2:LN true stop_T 9 stop_d_9_2:=lSF (nl:=517) (nx:=stop_x_8) (dH stop_P 7382 70 [0x3e0b33e093e093e0c0343e0cd3e493e2c0363e0b03e3cd3e063e5cd3e083e2b03e8be3e0c33e2b03e2b333cd3e048483e14f0bfd0974f06fd17a3e2cd3e383e6,0xcd3e1b03e3b03e08b08b03b03edcd3e280e1880e06b463be3cd3c03be030b3f63ace933cec00a09006636003b58b33b03b0e03830080e33080040fd1d1040cd0,0x600f868030e06b40603e103b4ace933cec00a030d9633003b53b03b0e03066036060606060e23606603cefd1d2330cd063033b033cd0336e036303662342323,0x2323e02533253323e023233bc3325332523232323223232242423323323203924392442442e132323e22323e0232e233a3e10252033ae123323e423323025332,0x2323232323320990b739093bc060fd1d30f36060be3c10c13bc0c306060c30b33b00b03b3309490e230c14c10e0c100c1403005303e105303e10c1fd1d403c1,0xe230b40cc303e1030b434343b293593953b29635353e24434a4a34434b5c04cbfb8433b4353539935353e259539a9a9a33935353e1b433b53e04343e3434e13,0xe4034304e33e793e0ba3e8be3353e793ecba3e793e10393033b6babab63ed0363e003eb232424232e24242323232424232442442232242332339233ba23e023e,0x233f3e233ba233c023e02323e22323e02322332323e093e2292833a9a923323e4233233293329232323232b43e02ae1baaabaabca9a9afd1d4afd1d5afd1d6a,0xbafc3baf87fd17cad2acdbaa9aba9a9e1fd1d7a99a99babaa9a9aba69a9ba6a99fd1d899b2bae29ba9e066a9e0f08ba69fd1d9ba6ba6a99bfa99b0a9fd1dabab,0xafd1dbcdd2d2cdcdbad2ba3bc493f364936393936a9939663939c0363d5ba636a93b3393b03934434af474ba934434bafd1084fa3fd17d433cd3a93ba9393393,0x3ba3a3e299f4dfd1d8ba939bae23393ba3f0b3e1cd33bab647bab6fd09374b6375b65737baba737ba7b273b603d57756b605977367babab6b473b637baab6b6a,0x7baba77b2a7abcb60b69a0b67ba7b6f88ad2acd7b6ba7797b697e2b677b69b69b677ba77ba70b6ba70baba7ba7ba7baba7ba7bab6b997e2b27b2b607e1b609b3,0xb699b0b69b67b67242b42b42423252523e123c9d22b433283b32bb5928592bb3b02b4baba2bab4d22baba2e2a2ba2b8232829282b42bab42b4b422b422b43232,0x39c639292993232e0a22a399ba3936292639bae12ba3e0ba33df93ba3b823323c3263629282bb2bb282b433d223e14e13e44343e2034304e33ef4193e393ba3e,0x393033b6babab63efa063353e7ba93e1093ec040e230400bc0fd1dc0bc0c300b200c3403009303e1063936090ba93093e10b2fd1d903b2060f14060d50e230,0xc3063b2360b20bab230b23e10990b33b00b03b30c330bab2090fd1dd090bc5990609090659b209b2099b0099b35050e25050e0b200c3505005a05e105ba09595,0x990590e29090ba505c45b40ba0ba2e24242323232424232324242324424422322432323e2232323232323e0232e03223e093e023393ba23e0292833a9a92332,0x23e223e523e023233b0233ba233fd0a223e129332923392323392b43e02e3b42ba2b82328202820242b4242b42bab42b6b42e132323b4be3b42b42b4b4232523,0x253323322b422b423b8cdba3b2302b4203cd2bab4cdbaba2b4b6babab623cd32b43b2b423b6b2332b43b63b623b232b4230b325b4923b4fd1de2509330c32633,0x66202b48b32b02b4b0b0283e02baba3ba3e02ba0c1c24c2040c20e140c24c20e0c100c140404b209490be060c20fd1df064bc094c20be0c306060c24b30b04b0,0xc205404e1054045450c2fd1e004c20e2cc0c50cb404cc4c50cb0cb5e2bc5b95bc5c25bc5fd1e15e2b9fc55fd126fb95df5c5b9c259c255b2565be56559559c2,0x5b95c55df5c2c0c25c2f08c2fd1e2b9c25c2b9e2dfb9df565995c25c266c2c356b965c2c5b35b0dfb05c25b95be5df5c5c5b9dfb90bc0fd1e30c00bc3bebe060,0xf140d5063c0b20c2b20b33b00b03b33040e23040e0b200c340300c2303e10b9303e10b2fd1e403b20e230c30b9303e1030b95050e250500bc0c00bc0c200b200,0xc3505005b505e10be565b2060c25b9b20b55b550b2fd1e505b2060c0060c20e2c40c5065b256090b9b250b25c45b20c2b20c2b5b00b0b5b30b90b9b5bcc2fd1e,0xb5f27bcbcb5b2b2b96c2c2f08fd1e2b5f08b9c266b969e0b5f08c2c266b5fd1e4b96b96b5fd1e5b5bfcfb0b5b0cfbfb599b5b9bcbcb9bcfd1e6bcfd1e7bcb9f,0x83b9f89fd17fbccfbcfd1a2b99c29b9c2b5fd1e899b599fd1e9b5b9b99b59b59b2e0b9e2cfb9dffd1eab9b9fd1ebfd1eccfcffd1edfd1eeb9cfb9b630d575767,0x376b650c2b5bcb60b50b6bc7e10b6b9e070b69bab607e1b60b5b3b6b0b5b0b6b3b647b9b6fd09474b6375b65737b9b9737b97b2737b9b9b6c573b637b9b5b6b6,0xb57b9b977b2bc7b67b97b6fd128bcfd031bcf067b6b97e0b69797b677b6b5b6b5b677b977b97b97b97b9b97b97b97e2b27b2b67b67338b3c95bbb033bbb0c958,0xc238c9c53d9c983c6c636c9df3dfb963993c3b9636c9c5383dfbbb03bb3c58b3c94f96dfc9c5bc433c95c953e4c9dfc9c533c9c5b9e1f96dfb9e03c9c93b9bcb,0xcb93b8b83bcb9fd098b9f06fd180c93df3c9c53c93b93c63939c63b93c93393393b8dfb93dfb9e33e0b933b93b83e1c9c533dfb938b6030b683bebe30b6c53c0,0xb603b4b4330b3b65cec233cec0b650c230b6636b603b58b33b03b5b0b0383b6b63b9f37b4b93b8b83b64b4fd1efb44b6c5b6b9b2b9b6fa4c933c93b63b63be3b,0x43b4be33b6533b6533b633b63b533b533b8fd1eeb93b2b6b9c5fd1f0b9b9b6c5b6b9b9b6b93d93c9c533b6b233b6b23b63b633b233b23e0b9e03b93e0b9b90e0,0xc00e2c0030ee40e6c30e130e040e0bc0e840e040e0fd1f10e0cc0e0f22030e240e33e1040e23e10e630e040e460e29040e030ef203e10e2cb4c0040c00c0c000,0xf6b0d3040f7c4d300c30d300d3c3f8a40c34c30460906490fd1a7fd1a94fd1d004e10cbd340fd1f14cc4f22060f480fd1f2064be0f7e4fd1f30be0c30d366060,0xfd1f494b30b04b00b30fd1f5fd1f604fd1f70e2cc0f220cb404cc4f220fd1f8cb0cbd30ef6160e060e0d50e260e0fd1f90e0be0e3c30e0c30e230c00e1606030,0x6003e1060e23e10e3fd1fafd1fb0eefd1fc0e030e830e0b30e13e10e26f04090e3bc0f480bc0fd1fdbe0f040e0600f8bf040f04006e0c0006e206be9c090660c,0x9c0906d5066fd1fefd1ff06e0060e0606060befd200fd2010fd202bebe060606060b3c3b00b0f60b30660bec3bef600606030404033030e230303300340e140,0x430303e0030fd1f9030ba003b2003c03e2be03b203e003e003fd1aa3303edba3303e203fd203033003fd1fc00330e23030e233003e1003633003e503303e044,0x34f384ba34433bc4f7e4bc3fd2044bab24b2f8c433fd0a23c23ba3b233c03363936393ba3b23e2b2fd205ba3b236fd206fd201ba63fd207bae233fd0a23b2c03,0xb2ba3beb23e2b2ba636b293b33b03b03b3b233ba00c009006e05660e250309309b300fd1f100c03040e2304040303660e230303030593903e509903903093e10,0x10fd1f5010f303040e23b2004f04007400440e1600fa54030377010fd1fa6fd1fe060616001b23fd203b2fd20500b2fd1e43b21b2001c0fd208fd1fcfd209fd2,0x100d5d57fd20a1fd20b0960bf3b00b03bf06c26fd1ab36063b5393b5393399337976737093e100300363b23e00e23060e27636003b23c73b23bf007676007b3,0x3e1bfb30fd20c30760bc0fd1f60bc0f31b5090e2f040f040e0600fa6bf0c706e0060fd1fb6fd1ff0606e00fd20dfd20efd20f0d5fd210fd2110960bfc7b00b0c,0x7bf06fd1a86fd1ac6606b59b596e209b59b5966b20e26060660bfc7c7bf0fd212606630040be3b23be0b23e16b2606630b233b233b20bc0fd1f70bc0f1e3040e,0x4600fa74030366060606060960f003b00b03f000663606e036093e10e23060fd213306600fd1f800c330b40e230b40e0fd21400b3b40303660e230300c3b0b00,0xb00903c3b00b03b30b4fd1ad3d903e10b49b33b3093b333c030fd20cfd21203fd2130e23c30b4b30c53033c333b36e0099509590e250500c00c000d3c0f5e505,0x5bc06560b7060c00fd215065be0c05fd2160be0c00c066060c0c05b30b05b00b305fd1aeac005e10c05b5c00b55b550fd217fd21805fd2190e2cc0b40b5505c,0xc5b40b50b5a0a0e390c00bc09a0a0e0600fa8a0a006960606e2069a9a06609a9a069066066060e060606099c0099be06060606099b0099b30660f0bc3f0bcd06,0x65e2f5a5b95e2bc5c05bc5c25b9b25b2f8d5c35c5b9595e095595be565b256b55b95b55b555b2fd21ab95b256b5c0b965c2b9e2c3b9c55995b2b95beb25b25b,0x25b2b9656b5b25c2b5b05b0b5b3b2b9b2b9010fd21709017e001060601001959b2fd21a0099791b20019e0fd21bc00099791c0096099b0099bf5050e27a005a0,0x7500550e1600f8e50500556c26605795a597a79559975097e067959500500765b27550e26060e27676007b2b2c77b2b2bf007676007b4c7c47c4c5b40707090,0xfd218090bc6e006060606099fd21c099fd21d096099b0099bfa0a0e2a0a0e0600fa9a0a00696fd1af66069a9a096e29a9a66b20e26060660bfc7c7bf0606095b,0x25be095005e26b2606505b2b25b2b2090fd219090bc56606060606096099b0099f005050e4600f8f5050056e000956e195950e260606064c0040c00b3b30e140,0x40e0b3e00b30d44b3040b34b0090b0490b4404e10b4404b448060f6c0fd21e064be0f7f4fd21f0be0b306060b34b30b04b0090fd220fd22104fd2220e28080cb,0x404c6480cb08898c08e2bc8f6c8bc8fd0a38fbf8f938b3b38b3fd18188b088b38b099c088b096b0b086c09c09b39b39899b0e0898b0b38b0b0fd223fd2248b0e,0x8b08b08b08e0b08befd0a3fd2258fd0a3f93be8b3b3686b3b38b0868689b3e18b0b088b3b0e0834434f7a4d234433bc4f7f4bc3fd2264b3b34b3fd18243fd0a,0x43c6b33c53d23c033c033b0393b0393c53c533c233c23f4efd227d23f4e36fd228fd225d263fd229d2b3d2b3c633c63b3b33b33b33b33e0b33b3b3636b3b33b3,0x3b03b039c6b333b3c6314fd220413bf34434848384f97483f4e44b8f2044fd22afd22b4b5bf4bffd18343b038bf3b0b0318bfb0fd2233b08b016381b23bff4ef,0xd22738bfbf3bf1b2331b3b8bffd22cfd22533bfb3b8bf1fd22d3bfb5737b5bf39939c538b03b5393b53933993399393939b03b039383883b03f4e3e08b08b083,0x38e13bfb8b53b5b8bf383b03b038bfbfb8b5e0b8bf883e18e0bf33b088bc8fd2218bc8bf898b58e2fd22e8fd22f8b5bf8bffd18488b088bfb0e0868bfb0fd224,0x8b08b0668bfbffd2308bfbffd2318bfb5686b5bf89989fd1b098b0b59b59b59b59e0b0e089b0b0f4e8b08b08e1bfb5b5bf8b0b088bfb0e0834343be3f4e3be3f,0x3e1b0f4eb03f213f0033b033f003bc4fd2224bc3f00344348484f21f004f00fd18543b038f003b0b0368b03b0863f00f21636f21f003993938393939b03b03,0x98b08b083388f0033b08099309590e23050e0b300d45b3030b33bc09390b7060d90fd232063be0d93fd2330be0b306060b33b30b03b00b305303e105303b333d,0x930fd234fd23503fd2360e23d908b30cc3033d933b303083aa3ae293d93bca93f80a3ab3b3ab3fd186a3383a93a9363936393e2a3a3393b03a99399a39a9a9a9,0x338b0393d9393bea936a63b33936363b03b33b33e1833835535f4a5935535bc3d93bc5c25b3b35b3fd187533c635353393393be393b23935353e2c2fd23793c2,0x563d9365c29b39b3933c63993c23c23c23e0b35c236563b33c23b03b03b3c633c6513fd2345931399513959313a1939c2fd2373a99391b2551933fd238d95599,0x331d95937573bf39b035535a5a3a5f815a3c255b8f2955fd239fd23a5f02bf5bffd1885338355355393a393a335533553535393939b03a3aa393c23e0a9a9a39,0x389ae03c2b8f023f02b8bf383b0e03b03c28bfe0b8f02e0b8bf883b03b0338bf8b38338a9afd235a9abca99a6a9a9a6a99fd23ba99fd23ca996a69bf89b0ae6f,0xd23dafd23eaf02bfabffd189a8a8aa9aa99a9a9a9a89a9e0b099c2a9a9a89a89bff02f02bf8b0e08bf8b0b08393c23be3935353e19c293f213c233b033c2593f,0xd236593bc399563959365936563f0039b035535a5a5f21f005f00fd18a533835353535393939b0a9a9a3938983381ef10b71e2f391ecfd1b11e3fd1d51fd1e61,0xe2fd23f1fd2401e291f32110770b8f07f07b81e5c11e3c11ebbc1e0f031e001e0f071e0fd2411e0bc1e0cc1e001e0cc1e0fd2421e071e0d51e0b01e0bf07071e,0x391e0fd2431e8b21e061e061e0bc1e0bc1e071e071e0b01e0bf1ecfc01e0b71e4f391e0b71e47fd18c1e3fd1b21e3fd1d61fd1e71e2fd2441fd245110770fd22,0xaf12f12fd2391e5c11ee71e001e0f121e0fd2461e071e001e0cc1e0fd24707071f39b71c0fd248919fd249c0161b21be161be1b766161bcbc1c306160c31b3cc,0xb01b0ccb3101011b71b711bc1c11bcb711b70b710b7fd136fd18d10101b7b711c1c110770fd22bccccfd23a11b711b710101cc1f1217101cc1c107071efa1f08,0x1e2b21e261e0b21e061e061e091e091e071e071e1b0b01e1bffd24a11c21fd1b31e491fd1d71b51fd1e81e091fd24b131c01137373e11e5fd0a61ee71e071e0c,0xf1e0fd24c1e071e071e031e0fd24d73371bc1fd24e1bc1c014131e67c01cbfd18e131d93c0c0161c0b2b21be1c261be1c066161991c076167c01b33c0b0b01b0,0x3c0b3b319c2f133c01c2139fd0a63c01937393e111f1311f131717131f1317171313c033715151e2a1f821a1c2151fd23f151fd2441159115fd24f17fd10b1fd,0x137fd18f1d21b8155a15195a591a191fd24b9915191e0977595951ba51ba195c2155a99f4d171719191baba5c29f081c27ba1ba7fd2501c2b8d21d2b8cd9f089,0xc01fd2517ba1ba7fd2521b4b8d21d2b8b49fd2537e1599bf599b059b87d27114fd2543f321e2c2e139e43d57737b5fd2553bf3b03b03bf14131e2bc1fd0fd1bc,0x1f4d141fd240141fd24517fd10c1fd138fd190131b819c231c21b5393b519131c099191fd25637393e11b931b91f083f4d1331717131b81b9b91f4d7b91b97fd,0x2571f4d3cf1cf3fd2581fd2597b91b97fd25a1fd25b3313b8fd25cb83371e791e061e2be1e291e061e061e0b21e0c01e071e071e0b01e0bf1ef2151c21e4a191,0x91fd1e91e2519191fd2567e195951e5c21ee71e071e0f1c1e0cd1e071e071e0f1c1e0b47e1191fd25d191bc599161919161919661619be1976167c3199b0199b,0x315151e67fd10d1f90fd1911b41b4159a91195959c21977595951191191717191917171f1c1b4b47f1c70bc0b20f980bc0fd1e479097b2060be6b20606606766,0x676e00b260bf7b00b07b2c10c10e270c10e0600fd13abf0c7006fd1b46067fd250fd25770770bfc7c7bf76be0e26060fd25e7676607c77bf07078bc8fd25f8b,0xf8bc8bfbf989bffd260868bfb0fd2618b08b0686b0e08b0e0668bfb2686f02bf8b2b08cd8f348e2fd2418fd2468b2bf8bffd19288b088bf8b0fd1b5b08b0fd24,0xccdfd258cdbfb2b2bf8b0e08bfb0b0b28b08b08b088b08bfb2b2bf8bfb0e288bfb0e08]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_3:List (List Nat):=[[y1,y0,y2,y4,yE,y6,y5,y3],[y1,y0,y2,y4,yE,y5,y3],[yM,y1,y0,y2,y4,y6,y5,y3],[y1,y0,y2,y4,y0p,y6,y5,y3],[yt,y1,y0,y2,y4,y6,y5,y3],[y1,y0,y2,y4,y6,ym,y5,y3],[y1,y0,y2,y6,yl,y5,y3],[y9,y1,y0,y2,y6,y5,y3],[y1,yi,y0,y2,y6,y5,y3],[y1,y0,y2,y6,yn,y5,y3],[yc,y1,y0,y2,y6,y5,y3],[yx,y1,y0,y2,y6,y5,y3],[y1,y0,y2,yE,y6,y5,y3],[yM,y1,y0,y2,y6,y5,y3],[y1,y0,y2,y0p,y6,y5,y3],[yt,y1,y0,y2,y6,y5,y3],[y1,y0,y2,y6,ym,y5,y3],[yk,y1,y0,y2,ym,y5,y3],[y1,y2W,y0,y2,y4,y5,y3],[y1,y0,y2Q,y2,y4,y5,y3],[y1,y0b,y0,y2,y4,y5,y3],[y1,y0,y2,y0y,y4,y5,y3],[y1,y0,y2,y4,y5,yu,y3],[y1,y0,y2,y4,y5,y2P,y3],[y0n,y1,y0,y2,y4,y5,y3],[y1,y0,y2,y4,y5,y19,y3],[y1,y0,y2,y4,y5,y0I,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_3:LN true stop_T 9 stop_d_9_3:=lSF (nl:=517) (nx:=stop_x_8) (dH stop_P 2977 26 [0x1efa1fd1b61e3fd1da1fd1ea1e291fd2621e2fd2511fd259110770bfc7c7bf1e5b21ef6061e061e061e061e4761e10fd25e1e0c71e0bf1e061171e0b01e0bf11,0x761e10d51e0c41e0bf070710101e6bc1fd2631bc1c310610c3101016611b2b211c0c39c3c0190770bfc4c4bf1161161616161610610616161616e01661617661,0x60b21c41b20d561b3c4b01b0c4b3070711070d5110d5770977077be7e067e061e00bf770b07710101e27101dd1017101dd1010710fab101017fd1b7717177fd1,0xdb7fd1eb17177fd2527fd25a170770b8c7c7b810710177b21771010171710010771700177c7177bf110d5771176177c4177bf07071efa1c51e3cd1fd1ec1e291,0xfd2641e2b41fd25b117e18b0b081e5fd0a71ef60b01e061e0b01e061e371e071e1b0b01e18bf1e0b01e071e0711b01e071e0711b0b01e18b37e1118fd2658bf1,0x18bfc5989c5fd2668bfb0f3eb0e58bf7e1f02bf1e1c51f441e281fc1181f75181fd242181fd24717bf1bffd19318b018bf1b0c5b01b01f75b8cdb8fd1ed1cd1f,0xd24db8b4b8fd25c1b4bf77c58b0e08bf18b0181b0c6f751b0c617171181181881bf7f0c1f0c7bf18b0b01b0881bf7f0c1f0c7bf118b3b0b011b0b08bf7b0b078,0x80e2780088007800880e010fd267010bf00600fac808006c56067b2b8cdb8fd1ee7b27c0b8b4b8c07b40bfce9cefd268090fd20c77608bfb0e080060076beb2,0x76be010601060e2660660e110b2b8b2cefd26971b2b20b20bf0076760078b0e17b08b28bf010b3b8fd26acefd26b71cefd26c0bf0b30076760078b0e17b08bf8,0xb30b067e260b07710101e2bcb71bc1fd26d1b7fd26d10b710b710101b7fd1b8b71b71fd26efd26f11fd270090f35190f03f030fd22ef07f07fd23d1b7c11b7c1,0xc110101f071f071bcbc1f03101f071fd2711fd27206160d51bf0b01b00bf0f070f031fd26db71f45fd273919fd274fd275161b71b2161bcbc1fd13d06160fd27,0x61bff12b01b0fd277bf101011b71b711bc1fd26d1bcb71b70b710b7f91fd19610101b7fd1b9b71b71fd278fd27910770fd22ff12f12fd23e1b7c110101f121f1,0x217101f121fd27a07071bc1fd27b1bc1f45191b51e67fc61fd13ffd1971cf1fd1a3b5fd27cf08161fd27df13d81b21f13661991fd20d76167fd27e1bfcffd27f,0xb0b01b0cffd280bffd28119fd1baf13fd1bb9f131f1399fd282b5fd27c19b5779b59b591f13fd0a617171cf1f1317171cf1fd283fd2847cf7ae1baaabaafd26e,0xafd278abca9a9afd285abaf9dbafadfd198ad2acdbaa9aba9e0fd28299a9a9e0babaa9a9a99c2a99fd1d8bae29ba99f089fd286babafd287cdd2d2cd9fd288ba,0x6ba6a99bfa99b0a9cdbad2bab5bcfd289fd28ab5f35bcbcb5fd27cf13f08fd28bf08fd1e29e0b5d5b96b96b5fd28cb5bfcfb0b5b0cfbfb599b5b9bcbcb9bcfd2,0x6fbcfd279bcb9f9eb9faefd199bccfbcfd1a4b99fd1bc9b9f08b5fd27c9e1fd28db5b9b99b59b59f08f08f4db9e2cfb9dffd28eb9b9fd28ffd290cfcffd291fd,0x292b9cfb9191fd293191bca99196619199b21619f131976167fd294199b0199bf1a1a1e67fc71faffd19a1f1c1cd1a99fd1bda91919a9e0fd28d977a9a9a19c2,0x1717191917171f1c1cdcd7f1c710101e2bc1fd2951bc1fd13d1e20610fd143101016fd1c16161fd20dfd2969fd297fd298191fd286fd28e10770bfc7c7bf1616,0x161616b210610616161660d561bfc7b01b0c7bf766160d51c71bf07070bc0fd2990d50bc0d579097fd29a0b26b27660d560bf7b00b07bfdd0dd0e270dd0e0600,0xfd144bf0c7006fd1c26067fd287fd28f70770bfc7c7bf76b20e26060d5767667c77bf07071cd1f591e2bc1fd29b1bc1bf1e27bf1bffd19b18181b0fd1c3b01b0,0x1bfbf9bffd29c191cdfd2901bf77bf8b0b08161b0161b01b0fd0a7171718b018b01b0b01bf76167bf8bfb01717b0e01b08bf87b078bc8fd29d8bf8bc8bfbf989,0xbffd29e8bfb0fd261b0e08bff0c686f02bf8bfb08cd8f468e2fd2718fd27a8f0cbf8bffd19c88b088bf8b0fd1c4b08b0fd283cdfd291cdbff0cf0cbf8b0e08bf,0xb0b0f758b08b08b088b08bff0cf0cbf8bfb0e28bfb0e088080e280800bc0fd29f0bc0bf00600fd145808006fd1c5606fd284cdfd292cd0bfce9cefd2a0090fd2,0x126e008bfb0e0866b2060606060e2660660bfcefd2a1cefd2a20bf06608b0e08bf0b06e40b0668008beb2beb26b260beb2b2bebe0b206608b0e08b28080e3bc0,0xfd2a30bc0f0000600fd146808006600f00ce9cefd2a4090fd2136e008f00b0e08060606060e2660660b06e40b0660b3b33080e230c18c10e0b300c18b3030b33,0xc009390c0060f3e0fd2a5063bc0b03b00be0b306060b33b20b03b00be0b4303e10b4303e10c1fd25f03c10e23080f01303e1030835535bc39395fd2a65a5a355,0x35b3b35b3fd19d533b43993593953393c2335353b33e09a639a9363be393b0399b33696393b2393b039399a39a9a9a3393c23c23e1b433b43bc4fd2a74bc3c03,0x4434f6d4cd34434b5b34cbfd19e43d93b4b33b3b336b4fd2a83c0b463be3b03b0393b3b5636b5b33be3c293b03b3b2b23b4fd1ca3c0b433f3e3c033b53b53b33,0xc233c2b33f3efd260cd3f3eb3b5b5b3b433b43b53b33e1b4b333b3b53cd838e2bc3f3e3bc8fd0a33fbe838f0cb38b3fd19f83b038b33b0383c0393c0393e2f0c,0x3b333b033b38b0b33b0b0f3efd2618b03b08b08b08b0b033b08b0363b0b03b03b0668b336863b33b3b0b2363b063b03f0c3b333b03b038b333b0880f2c8d30e0,0xf7b0d3080fd1008d300b30b300d3b3fb00b3b38b3080b30b4fd1d10f01b4fd1efb40fd214b4f01b308c0090c0898b3d0d0d480fd267fd29f0f01fd2a30e260f5,0xb060fd2a908d408b30f01f0108be0fc20be8fd2aa8d0d4d08b30b006b360b0d0060d0d00d08860b08b0065e2a5a5e2ceb35ccfd1485bc59595fd2ab5b45b4a59,0xa95e299b35995959e1b359959599a59a9a9a65956a9a99a995ce5c25be59595c25cec25b4c29b09b05659969b4ceceb4996659e0b0563bc4fd2ac3c04bc3b3b3,0x36b4fd2ad3c0b463be3fd2ae3c03be3b0b5636b5b036393b03634434cc4ce34434b5b34cbfb1433b43b4fd1cb3c0b43e2b3b53b5b33b33e0b33fd268fd2a0ce3,0xfd2a4ceb5b5ceb433b43b53b33e1b433b58080e28080e0600f920bc0f5b0bc0fd0a380800660fd089cdfd1f0cd06600c0ce9cec0098b0b08066066060e0606b3,0x6606b006600becefd26bcebe0fd0a38b0b0806060606060606e006e0c6ccc6ccc6ccc6cebeb2b2beb2beb2beb2fd14bc6bcc6fc2c6bcc6fd2afc6e1cec5fd1d,0x2cebeb2b2beb2bebeb2c6c0ce9cec0c69c6cecec6beb2fd269b2beb2b2bebeb2c66cefd26bce6c6fd2b0c6cecec6beb2bee0b2e0b3beb2b2beb2b3b2b0be6b2b,0xbe6b2beb2beb26b2b0beb0be6]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9:List (List Nat):=((stop_d_9_0 ++ stop_d_9_1) ++ (stop_d_9_2 ++ stop_d_9_3))
theorem stop_l_9:LN true stop_T 9 stop_d_9:=(LNa (LNa stop_l_9_0 stop_l_9_1) (LNa stop_l_9_2 stop_l_9_3))
def stop_x_9:=t16 stop_d_9
set_option maxHeartbeats 0 in
theorem stop_n_9:219=stop_d_9.length:=by decide +kernel
def stop_d_10:List (List Nat):=[[y1,y0,ya,y2,y4,y5,y3],[yo,y1,y0,y2,y4,y5,y3],[y1,y0,y2,yh,y4,y5,y3],[y1,y0,y2,y4,ye,y5,y3],[y1,y0,y2,y4,yd,y3],[y7,y1,y0,y2,y4,y5,y3],[y7,y1,y0,y2,y4,y3],[yX,y1,y0,y2,y4,y5,y3],[y1,y0,y2,y8,y4,y5,y3],[yg,y1,y0,y2,y4,y5,y3],[y1,y0,y2,y4,yb,y5,y3],[yf,y1,y0,y2,y4,y5,y3],[y1,yj,y0,y2,y4,y5,y3],[yF,y1,y0,y2,y4,y5,y3],[y1,yw,y0,y2,y4,y5,y3],[yG,y1,y0,y2,y4,y5,y3],[y1,y0,y2,y4,y6,y5,y3],[y1,y0,y2,y6,y5,y3],[yk,y1,y0,y2,y5,y3],[yV,y1,y0,y2,y4,y5,y3],[y0q,y1,y0,y2,y4,y5,y3],[yA,y1,y0,y2,y4,y5,y3],[yC,y1,y0,y2,y4,y5,y3],[y1,y0,y2,y4,ym,y5,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10:LN true stop_T 10 stop_d_10:=lSF (nl:=219) (nx:=stop_x_9) (dH stop_P 2199 28 [0xb7b7f099b7f09f10f09f09f109b7b79c2c1b7c2b7d3f09b7d3f09b7d4b7d49b7b799f169f179c29c29f239d39f4f9d49969f1a9f2b96c2b29f1dc2f249b2f61f,0x5096d369f3ff51b39b0d4b09b39f62f2c9c2f259d39f409d49f26c2d3c2f2dc2d4c2f2ef41d3d4d3f09f10f09b7e16f64f52c0f2fb76c1b2f53f77c0f27c1b2c,0xf65c06c06c0f54c0b3d9b0c0b0d9b3b7b7f09f10b7b7f09b7e2c1b7c1b7c0f09b7d3f09b7d9b7d4b7f30f31c0f1eb7c1f42c0c1c0e2d9c0d9b7f43f66b7c1f5,0x5b7c0b7f56b7d9b7f67c1c0c1f28c1d9c1f68f32c0d9c0bcb7bcb76b76bcb76e2bcb7bcb7bc6b76b7b7bcb0b0b76b7b76bcb7b7f1ab7f2fbcb7c1f57f34c1f44,0x66f45f69b0b0f35bcb7b76b7b76b7b76e2b06b0bcb2b7f58bcb7b7b2bcb76e1b7f14bcb7b0e1b7b3c166f59c1b0b0f46f786b06b7c1b7c1b7e1b2b7b2b7b7b2e,0x2b7b2c1b2c1c1b7c1b7c1b7f47f36b7b2c1c1b2c1e0f1dc1f27c1c1f37b2b2f6bf48d4d4f38b2c1f5ab7b2c1b76c1f58b76c1c1b7b2b2f6cb7d4b7f7ab7e0b2e,0x2c1b2c1e0b26b26c1f20c1b3c1b0c1b0c1b3f4ab2d4b2b7f09b7f096b7b76b2c1b7b2d3f09f0eb7d4b7b36f29f396b2f6df7bb2f0e66f0eb3d4d4b36f5bf4b6b,0x2f5c6e2d46b3b266b2b2d4b2b3b36b36e1c3f65d1d3c3f3fd1d366d1d3c3f1466b2b2d1d3c3f20b2b2b7e0b3b3d1b0c3b0b3b3b7d3b7d36b7b76b2c1b7b2b7b7,0x6d36f0e6b76b7c3b7b36f6ef4c6b2f3af7cb2c3f7e6d36d3c3fbfb3c3c3b36f7ff976b2f806b76d36b76f816c36b3b2c16d36c1b2fc0b2c3b2b3b3f826d3b3d4,0x6d3d3f0ef09fd0fdd3f98d3b7d3fc1b7c1d3fd100c1fc2d3d4d3b7f09b7f09b7e2c1b7c1b7d4b7d4b7f99f9ab7c1f6ff9bc1f9cd4d4fc3b7fd108fc5b7c1f83b,0x7d4b7fd10bc1d4c1fd10cb0e0b3e0d4b3e0d4b06b3d4b3b3b06b3b2b3d4b3e0b2b3e06b36b3b3b7e1d4b7d4b0b7b7b0b7c1b7c1b7b3b3b7b3d4b7b7b0e0b7b0b,0xfd10dfc6b0c1f9df9ec1b3e3b0b0d4b3b0fc7f9fb0c1fc8b0b3b0b3b0b0d4b0b0b3e3b0d4b0b3e0b0b0b3b79f169f30f316b7b76b7b79f1a9b7fc9fcac2f47b,0x7c2b76f296f6ef99b7b0b0fd10d6f0a69f706e2c29c29fa0f84669fcbfa19b0e099f0af706f0af0afccfcd6f0ac2f0a6e2b06b0c2b29f85c2fce9b2fa2fcf6e1,0x9f14fd121b39b0e09b3c266f86c2b0b0f87fa36b06b7b79f88c0f2f9b76e09f70f0ac0b29fd126c0f899b2c0f146e19fd128c0b39b0e09b3b79f179c0f1e6b7b,0x76b7f36b7f4db76f396f4cf9ab7b0b0fc6669f706f0a6c09c09c0fa4669f8ac09b0e096f0af0a6f4df0a6e2b06b0f4d66f8bf4db0b0f8cfa56b06c199f429f57,0xc19b2c1c1b2c1b79f1d9b7fa6fa7c1b2f6db2f3af6fc1fd0a4c1f9d9e1b2d8b2c2f5e9b29b2b2fa89b29f8d9fd0a499d8f8e9b2d8969f85969fa99b29f8f9fd0,0xa49fd136c2d8f5eb2e2d8b2d8fd137fd13896b269f90fd13ab39b0fd0a4b09b3fabb2fd0a4b2c1b7c2facc0f27c2b7b2e0c06c2fd13dc0f89c26c2f5ed8c0f91,0xb26b26c2fd13fc0b3c2b0c0b0c2b3c1c2c2c0c1f34c1f08b2c1c1b2c1b2f7bb2f7cf9bc1d9c1f9ec0c2c0c2b2b2c2f5eb2d8b2c0b2b2c2c0c2c0c2b2d8fadf08,0xb2d8f08b2b2faef08d9f08fafb2e2d9b2d8fd143b2d9b2c0b7fd144fd145d3b7c0f65c0f23d3c06f44d36b2f37d3b2c36f0e6c3f7eb3c3c3b36e2fd146fb0c0f,0x1466b2b2fd148fb1c0f91b2b2c0f92f0eb3b3c3b0c0b0b3b36fa0f84c0fa46b2fa8c0b26f0e6e0c0f92b3c3c0b36fd14bfd14c6b2fd14d6e2c36b3b266b2b2c3,0xb2b3b3fd14e6b36f0e9b7c0fd14f9f3fc0b76e29fd1509f14669b2c2fd1519f90b2b2c0f92f0e9b3c0b09b0b3b3c099c06f45d36b2f6bd3b2c36f0e6c3fbfb3c,0x3c3b369fcb9f8a6b29c29c0f926e0f0e6b39c096fb2fb36b2fd1546e2c36b3b266b2b2c3b2b3b36b36b3b7b3fd155b3b7b3b3c0f4fd4c0b0f69d4b0d4f48d4f4,0xeb3e2f9cb3b0f15b0b3b3b0e16b3fd156b3b3b06b3b2b3fd157b3e0b2b3e06b36b3e2b0fa1c0b0c0f8dc0f4eb3e1b0f15b0e0b3b3b0fd158fb4b0f4efd15ab0b,0x3b0b3b0e1b3e2b0b0b3e0b0b0b3b39b7b3fd15b9b3b3b79b0b0969fd15c9b3969b2c2fd15d9b3c2b29b3b3696b3e2d999d99f35d49c2f38d4c2b3e2fc3b3b0b0,0xb39e1c29c29b39b39b3b39b0b0f15b09fd15efd15f9c2fd1609b39b39b0f159b0b3c2b3c2b3c2b0f15b0b3e0b0b0b3b7f62b7f436b7b76b2b7c1f5ab7b7b2d8b,0x7b7fd161f58b7b7fd162fd163b76f5b6f7ffd108b7b0b0fc76f0afccf0a6f0ab2d8d8f8ed8fadb2d8fd164fd165fd166f85fd167f89fd168fd169fd14b66fb2f,0xd158b0b0fd15e66b266b2d8b2d8b2e06e2b06b06e0b2d86e1b2fd16ab2d8b0e1d8fd16bfd16cfb56e1fd16ef14fd16fb3b0e1fd170b3fd1716b06b7f2cb7f666,0xb7b76b7fd172b7f72b76f4b6f97fc5b7b0b0f9f6f0afcdf0a6f0afb6f73f74fd177fd14c66fb3fb4b0b0fd15fd8e06e2b06b0fd17866fb7fd17ab0b0fb8fd17c,0x6b06b2c1b2b7b2d8b2d8e0f0ab266b2b2b0d8b0d8d8b7f25b7f556b7b76b76f5c6f80f83b7b0b0fc86f0af0a6fd14d66fd154fd15ab0b0fd1606e2b06b0fd17d,0x6b066b76e0f146e0f146e0f146e3b26e0f146e3b36e0b066b7f40b7f566e1b2f6cb7b26e2f81b7b0b0b36e1b2f8ffaeb26e1b3b0b0b36ef30b2b0b0b36e1b0b7,0xb0e0b3b0e0b3b0e0b3b0e3b2b0e0b3b0e0b36e1b0b06e0b7f26b7f676b0b06b7f7ab7f75b76b36b3fd10bb0e2b36b0b06f75fd136faff75b366b3b0e2b36b0b0,0x6b0b06e3b0b066b0b366b3b0e2b36b0b06b2b7beb2b2f20beb2b2f91beb2b2f90beb266beb2b2f146e2beb2e0b3beb0b2b0beb2c1f2dc1f286f59c16beb2b2be,0xb26b26b2fc0b3c3c1b36f86f8b6beb2b2beb266b2b3c3c3b36b2fd16a6beb26e2c36b3beb26e0b26beb2beb2b26b26b3b7b3fb9b3e0b7b3e0fd17fb3e0fd180b,0x6b3fd181b3b3b06b0e0b3b3b26b26b3b3b2e0c1f2ec1f68b0f46c1b0b2c1c1b2b3b2b3b2b3fd10cb3b0f15b0b3b3b0f87f8cb0b2d8d8b2b3b2b2b3b3b0f15b0,0xb3b3b0d8fd16bb0b2d8b0b2b0b3b0b3b0b0f15b0b2e3b0e0b2b0b3b3b0b0b3b2d3f41d3f326f78d36b2f4ad3b2b3b7b3fd182b3b7b3e06b36b3f82b3b0b0b36f,0xa3fa56b2fabfd143b2b3e0fd183b3fd184b3e0fd14e66b3e1b0b0f15b36fd171fd17c6b2fd17d66b3fd18566b3b36e2b0f156b0b3b2b2b3fd186b2b2b3b3b266,0xb2b2b0f15b0b3b3b0e06e2b0e066]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_x_10:=t16 stop_d_10
theorem stop_n_10:24=stop_d_10.length:=rfl
def stop_d_11:List (List Nat):=[[y1,y0,y2,y4,y5,y3]]
set_option maxHeartbeats 0 in
theorem stop_l_11:LN true stop_T 11 stop_d_11:=lSF (nl:=24) (nx:=stop_x_10) (dH stop_P 64 54 [0xf09f10f09f16f09f17f09f0ad8f23f09d8f09f0ef4ff09f1af2bf09f15f09f1df0af24f61f0ad8f50f3fd8f51f0ef0ef62f2cf15f15f25d8f40f26f0ad8f2df0,0xaf0ef0ef2ef0af15f0af41d8f0ed8f64d8f15d8f52f2ff0ef15f0e]) stop_cfg stop_l_10 stop_n_10 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L:Lw true stop_R stop_T 12:=lSr stop_B stop_l_11 (by decide +kernel)

def T_raw : Nat := 219928009779730256
def wit : Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [10, 9]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [13, 12]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [15, 14]⟩, ⟨.and, [11, 12]⟩, ⟨.not, [17]⟩, ⟨.and, [18, 16]⟩], 19⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fO T_raw x := wOK wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) 14 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) t) : 14 ≤ t := by
  by_contra! hlt; exact tS2 (T := T_raw) (Tp := stop_T) (V := 14) (p0 := 48) (p1 := 49) (p2 := 57) (p3 := 61) (by decide +kernel) (by decide +kernel) stop_B (by change Lw true stop_R stop_T 12; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127809__k14

theorem PEqualNP.Outside.V_meta_127809__k14 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (219928009779730256 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (219928009779730256 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127809__k14.upper, PEqualNP.Outside.V_meta_127809__k14.lower⟩
