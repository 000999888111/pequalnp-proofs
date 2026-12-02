import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_130077__k13
abbrev F:=List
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
lemma g3 {u target k S} (h:es u target k S):∀ a ∈ S,ei a:=by
  induction h using es.ind with
  | stop hp=>exact fun a ha=>(Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h=>ih a (Finset.mem_insert_of_mem h)⟩
lemma gC {u target k S} (h:es u target k S):S.card≤k + 1:=by
  induction h using es.ind with
  | stop hp=>simp only [Finset.card_singleton,Nat.zero_add,Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu:bin d a b ∉ U:=fun hm=>hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1:=Finset.card_insert_le (a:=a) (s:=insert b U)
    have h2:=Finset.card_insert_le (a:=b) (s:=U)
    omega
def bit (i:Row) (a:Sig):Bool:=a.getLsbD i.val
lemma eB (i):bit i zero=false:=by simp only [bit,zero];exact Nat.zero_testBit _
lemma eK (i):bit i one=true:=by simp only [bit,one,BitVec.getLsbD_allOnes,i.isLt,decide_true]
lemma fk (i) (a:Sig):bit i (neg a) = !(bit i a):=by simp only [bit,neg,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
lemma f6 (i d) (a b:Sig):bit i (bin d a b) =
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
def gv (w:F Sig) (g:Gate):Sig :=
  let xs:=g.inputs.map (fun i=>w.getD i zero)
  match g.op with
  | .and=>xs.foldr (f3 false) one
  | .or=>xs.foldr (f3 true) zero
  | .not=>neg (xs.headD zero)
  | _=>zero
def eZ:F Gate→F Sig→F Sig
  | [],w=>w
  | g::gs,w=>eZ gs (w++[gv w g])
def ep (w:F Sig) (v:Sig):Prop:=v ∈ w∨¬ei v
def fy (u:Bool) (w:F Sig) (v:Sig):Prop:=ep w (nrm u v)
lemma hF (a:Sig) :
    bin 0 a one=a∧bin 1 a zero=a∧
    bin 0 a zero=zero∧bin 1 a one=one∧
    bin 0 a a=a∧bin 1 a a=a∧bin 2 a a=zero∧bin 3 a a=zero∧bin 2 a zero=a∧
    bin 3 zero a=a∧bin 2 zero a=zero∧bin 3 a zero=zero∧bin 0 zero a=zero∧bin 1 zero a=a∧
    bin 0 one a=a∧bin 1 one a=one:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply eA <;> intro i <;>
    simp only [f6,eB,eK,Nat.reduceEqDiff,ite_false,ite_true,
      Bool.and_true,Bool.or_false,Bool.and_false,Bool.or_true,Bool.false_and,Bool.false_or,
      Bool.true_and,Bool.true_or,Bool.and_self,Bool.or_self,Bool.not_true,Bool.not_false,Bool.and_not_self,Bool.not_and_self]
lemma jK:neg zero=one∧neg one=zero:=by decide
lemma fD {w:F Sig} {a:Sig} (h:ep w a) :
    a=zero∨a=one∨a ∈ w∧ei a:=by
  by_cases hz:a=zero
  · exact Or.inl hz
  by_cases ho:a=one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x=>x ⟨hz,ho⟩),hz,ho⟩)
def fu (u:Bool) (w:F Sig) (z:Sig):Prop :=
  ∃ d a b,ej u d∧a ∈ w∧b ∈ w∧ei a∧ei b∧a≠b∧z=bin d a b
lemma jo {u w a b} (d:Nat) (hd:ej u d) (ha:ep w a) (hb:ep w b)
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
lemma fK {u} (w:F Sig) (i:Nat):fy u (w.map (nrm u)) (w.getD i zero):=by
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
lemma jM (u:Bool) (w:F Sig) (g:Gate)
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
lemma gE {u target} {w:F Sig} {z:Sig} {k S c} (h:es u target k S)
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
lemma jZ {u target} (gs:F Gate) (w:F Sig)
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
lemma jN (i) (w:F Sig) (j:Nat) :
    (w.map (bit i)).getD j false=bit i (w.getD j zero):=by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none=>exact (eB _).symm
  | some a=>rfl
lemma k0 (i) (g:Gate) (w:F Sig)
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
lemma gO (gs:F Gate) (i) (w:F Sig)
    (hg:∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (eZ gs w).map (bit i) =
    gs.foldl (fun (l:F Bool) g=>l++[g.op.eval (g.inputs.map fun j=>l.getD j false)]) (w.map (bit i)):=by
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
noncomputable def ga {R} (xs:F (ed R)):Nat:=(xs.map f0).sum
def e4 {R} (u:Bool) (pool:F (ed R)) (v:ed R):Prop :=
  v ∈ pool∨e8 v∨(u=true∧inv v ∈ pool)
def gg {R} (u:Bool) (pool xs:F (ed R)):=∀ a ∈ xs,e4 u pool a
def eg {R} (u:Bool) (roots:F (ed R)):Nat→F (ed R)→Prop
  | 0,b=>b=roots
  | p + 1,c=>∃ (op:Bool) (bank:F (ed R)) (a b:ed R),eg u roots p bank∧e4 u bank a∧
      e4 u bank b∧c=eh op a b::bank
theorem eg.start {R u} {roots:F (ed R)} : eg u roots 0 roots:=rfl
theorem eg.two {R u} {roots:F (ed R)} {p bank a b} (op:Bool) (h:eg u roots p bank)
    (ha:e4 u bank a) (hb:e4 u bank b):eg u roots (p + 1) (eh op a b::bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem eg.ind {R u} {roots:F (ed R)} {motive:∀ p bank,eg u roots p bank→Prop}
    (start:motive 0 roots eg.start)
    (two:∀ {p bank a b} (op:Bool) (h:eg u roots p bank) (ha:e4 u bank a)
      (hb:e4 u bank b),motive p bank h→
      motive (p + 1) (eh op a b::bank) (eg.two op h ha hb))
    {p bank} (h:eg u roots p bank):motive p bank h:=by
  induction p generalizing bank with
  | zero=>obtain rfl:=h;exact start
  | succ p ih=>obtain ⟨op,bank,a,b,h,ha,hb,rfl⟩:=h;exact two op h ha hb (ih h)
def kept {α : Type} (save:Bool) (x : α) (xs:F α):=if save then x::xs else xs
def Run {R} (u:Bool) (goal:ed R):Nat→F (ed R)→Prop
  | 0,zs=>List.Perm [goal] zs
  | s + 1,zs=>∃ (op:Nat) (ka kb:Bool) (a b:ed R) (rest:F (ed R)),ej u op∧(a::b::rest).Perm zs∧
      Run u goal s (fY op a b::kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal:ed R} : Run u goal 0 [goal]:=List.Perm.refl _
theorem Run.perm {R u} {goal:ed R} {s:Nat} {xs zs:F (ed R)} (p:xs.Perm zs)
    (h:Run u goal s xs):Run u goal s zs:=by
  cases s with
  | zero=>exact List.Perm.trans h p
  | succ s=>obtain ⟨op,ka,kb,a,b,rest,hd,q,h⟩:=h;exact ⟨op,ka,kb,a,b,rest,hd,q.trans p,h⟩
theorem Run.two {R u} {goal:ed R} {s:Nat} {a b:ed R} {rest:F (ed R)} (op:Nat) (hd:ej u op) (ka kb:Bool)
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
theorem fg {R u} {bank:F (ed R)} {a} (hu:u=true) (h:e4 u bank a):e4 u bank (inv a):=by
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
theorem j9 {R u} (roots:F (ed R)) {p bank a b} (op) (hp:eg u roots p bank)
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
theorem gh {R u} {bank:F (ed R)} {d a b} (hd:ej u d) (ha:e4 u bank a) (hb:e4 u bank b) :
    ∃ op x y,fY d a b=eh op x y∧e4 u bank x∧e4 u bank y∧f0 x=f0 a∧f0 y=f0 b:=by
  rcases ek hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,fg hu hb,rfl,hG b⟩
  · exact ⟨false,inv a,b,rfl,fg hu ha,hb,hG a,rfl⟩
theorem hH {R u} (roots:F (ed R)) {p bank a b} (d) (hd:ej u d) (hp:eg u roots p bank)
    (ha:e4 u bank a) (hb:e4 u bank b) :
    ∃ q next,eg u roots q next∧e4 u next (fY d a b)∧
      (∀ v,e4 u bank v→e4 u next v)∧q + f0 a + f0 b≤p + 1 + f0 (fY d a b):=by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩:=gh hd ha hb
  rw [e,← cx,← cy]
  exact j9 roots op hp hx hy
theorem fL {α : Type} {k:Bool} {x a : α} {xs} (h:x ∈ kept k a xs):x=a∨x ∈ xs:=by
  cases k;exact Or.inr h;exact List.mem_cons.mp h
theorem g5 {R u} {goal:ed R} (nc : ¬e8 goal) {s ws}
    (h:Run u goal s ws) (roots:F (ed R)) {p bank}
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
theorem hJ {α β : Type} (f : α→β) (d:Bool) (a : α) (l:F α) :
    (kept d a l).map f=kept d (f a) (l.map f):=by cases d <;> rfl
theorem fv {α : Type} (k:Bool) (a : α) (l:F α)
    (hn:l.Nodup) (ha:a ∉ l):(kept k a l).Nodup:=by cases k;exact hn;exact List.nodup_cons.mpr ⟨ha,hn⟩
theorem fM (k:Bool) (a:Sig) (l:F Sig) :
    (kept k a l).toFinset=if k then insert a l.toFinset else l.toFinset:=by cases k;rfl;exact List.toFinset_cons ..
lemma f7 (a b:Sig) (U:Finset Sig) :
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
theorem hK {u} {T:Sig} {k S} (h:es u T k S) (v:F Sig)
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
theorem fb {u} {bank:F (ed Row)} {a} (h:e4 u bank a) :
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
theorem gi {u} {roots:F (ed Row)} {p bank}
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
theorem jq {u} {w:F Sig} (h:w.all et=true):w.map (nrm u)=w:=by
  have e:w.map (nrm u)=w.map id:=by
    apply List.map_congr_left
    intro a ha
    exact j6 (by have hw:=List.all_eq_true.mp h a ha;simp only [et,Bool.not_eq_true'] at hw;exact hw)
  rw [e,List.map_id]
theorem jc {u} {roots:F Sig} {p bank T} (hp:ei T) (nT:et T=true) (nR:roots.all et=true)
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
theorem fN {u T k S} (h:es u T k S) (roots:F Sig) (a:Sig)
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
def kh (u:Bool) (roots:F Sig) (T:Sig) (L:Nat):Prop :=
  ∀ p bank,eg u (roots.map e6) p bank→e4 u bank (e6 T)→L≤p
def e7 (u:Bool) (T:Sig) (cap:Nat) (S:Finset Sig):Prop:=∀ k,k≤cap→¬es u T k S
def fZ (T:Sig) (roots:F Sig) (a:Sig):Prop :=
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
def ex (R:F Nat):F Sig:=R.map fun i=>W (xN i)
def Lw (u:Bool) (R:F Nat) (T L:Nat):Prop:=kh u (ex R) (W T) L
def bOK (T:Nat) (R:F Nat) (E:F (Nat × Nat × Nat)):Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0)&&(E.map Prod.fst == R) && !R.isEmpty&&decide (ex R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e=>decide (e.2.1 < 64)&&decide (e.2.2 < 64)&&(T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i=>i == e.1||(xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev kq (T:Nat) (R:F Nat):Prop :=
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
def eD (ws:F Sig) (a b:Sig) (d:Nat) (ka kb:Bool):F Sig :=
  bin d a b::kept ka a (kept kb b ((ws.erase a).erase b))
theorem gG {l:F Sig} (h:l.Nodup) (a:Sig):(l.erase a).toFinset=l.toFinset.erase a:=by
  ext x;simp only [List.mem_toFinset,h.mem_erase_iff,Finset.mem_erase]
theorem jB {u} {T:Sig} {cap:Nat} {ws:F Sig} (hn:ws.Nodup) (out:T ∉ ws)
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
def eR (rest:F Nat) (a b z:Nat) (ka kb:Bool):F Sig:=W z::kept ka (W a) (kept kb (W b) (rest.map W))
def f1 (z:Nat) (l:F Nat):Bool:=l.any fun x=>Nat.beq x z
def ez (rest:F Nat) (a b z:Nat) (ka kb:Bool):F Nat :=
  z::(bif ka then a::(bif kb then b::rest else rest) else bif kb then b::rest else rest)
theorem fG (rest:F Nat) (a b z:Nat) (ka kb:Bool) :
    ((ez rest a b z ka kb).map W).toFinset=(eR rest a b z ka kb).toFinset:=by
  ext v;cases ka <;> cases kb <;> simp only [ez,eR,kept,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,List.mem_map]
theorem gj (rest:F Nat) (a b z:Nat) (ka kb:Bool) :
    (ez rest a b z ka kb).length=(eR rest a b z ka kb).length:=by
  cases ka <;> cases kb <;> simp only [ez,eR,kept,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.length_cons,List.length_map]
theorem je {rest:F Nat} {a b z x:Nat} {ka kb:Bool} (hx:x ∈ ez rest a b z ka kb) :
    x=z∨(ka=true∧x=a)∨(kb=true∧x=b)∨x ∈ rest:=by
  cases ka <;> cases kb <;> simp only [ez,Bool.cond_false,Bool.cond_true,List.mem_cons] at hx
  · exact hx.elim (fun h=>Or.inl h) (fun h=>Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h)))))
theorem gH {rest:F Nat} {a b z:Nat} {ka kb:Bool} (nk:(eR rest a b z ka kb).Nodup) :
    ((ez rest a b z ka kb).map W).Nodup:=by
  apply List.dedup_eq_self.mp;apply (List.dedup_sublist _).eq_of_length
  have c1:((ez rest a b z ka kb).map W).toFinset.card=(eR rest a b z ka kb).length:=by
    rw [fG,List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1;rw [c1,List.length_map,gj]
def nth:F α→Nat→Option α
  | [],_=>none
  | x::_,0=>some x
  | _::xs,n + 1=>nth xs n
theorem gd:∀ {l:F α} {n:Nat} {x : α},nth l n=some x→x ∈ l
  | [],_,_,h=>by cases h
  | _::_,0,_,h=>by cases h;exact List.mem_cons_self ..
  | _::_,_ + 1,_,h=>List.mem_cons_of_mem _ (gd h)
def asc:F Nat→Bool
  | []=>true
  | [x]=>Nat.blt x (2 ^ 64)
  | x::y::l=>Nat.blt x y&&asc (y::l)
theorem jQ {l:F Nat} (h:asc l=true):l.Pairwise (· < ·)∧∀ x ∈ l,x < 2 ^ 64:=by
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
theorem jC {l:F Nat} (h:asc l=true):l.Nodup∧(l.map W).Nodup:=by
  obtain ⟨h1,h2⟩:=jQ h
  have nd:l.Nodup:=h1.imp (fun h=>Nat.ne_of_lt h)
  refine ⟨nd,nd.map_on fun x hx y hy e=>ki (h2 x hx) (h2 y hy) e⟩
def LN (u:Bool) (T k:Nat) (Ws:F (F Nat)):Prop :=
  ∀ s ∈ Ws,e7 u (W T) k (s.map W).toFinset
theorem LN0 (u T k):LN u T k []:=fun _ h=>by cases h
theorem LNa {u T k D1 D2} (h1:LN u T k D1) (h2:LN u T k D2):LN u T k (D1++D2):=by
  intro st hst;rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
lemma eJ {z:Nat} {s:F Nat} (hnot0:W z≠zero) (hnot1:W z≠one) (hfresh:W z ∉ s.map W) :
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
    (nc : ¬e8 (e5 rows goal)) {roots:F (ed S)} {p bank L}
    (hp:eg u roots p bank) (hs:gg u bank (ws.map (e5 rows)))
    (hl:∀ q bs,eg u roots q bs→e4 u bs (e5 rows goal)→L≤q) :
    L + ga (ws.map (e5 rows))≤p + s:=by
  obtain ⟨q,bs,hq,ht,hle⟩:=g5 nc (gS rows h) roots hp hs
  have hqle:=hl q bs hq ht
  omega
abbrev SD:=Nat × Nat × F Nat × Bool
def SP (u:Bool) (R:F Nat) (T:Nat) (s:SD):Prop :=
  (∃ (f:Row→Row) (roots:F Sig),(∀ r,bit (f r) (W s.1)=true)∧
    (∀ a ∈ ex R,e4 u (roots.map e6) (e5 f (e6 a)))∧
    ¬e8 (e5 f (e6 (W T)))∧
    ∀ p bank,eg u (roots.map e6) p bank→e4 u bank (e5 f (e6 (W T)))→s.2.1≤p)∧
  ∀ v ∈ s.2.2.1,v ∈ R
def gk:F Nat→Bool
  | []=>true
  | x::xs => !(xs.contains x)&&gk xs
theorem gI {l:F Nat} (h:gk l=true):l.Nodup:=by
  induction l with
  | nil=>exact List.nodup_nil
  | cons x xs ih =>
    simp only [gk,Bool.and_eq_true,Bool.not_eq_true',List.contains_eq_mem,decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1,ih h.2⟩
def eQ:F Nat→Nat→Nat→Nat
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
theorem hS (vs:F Nat) (w r:Nat) (hw:w < 64) (hv:∀ v ∈ vs,v < 6) :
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
theorem eS (vs:F Nat) (w r i:Nat) (hi:i ∉ vs) :
    (eQ vs w r).testBit i=w.testBit i:=by
  induction vs generalizing w r with
  | nil=>rfl
  | cons v vs ih =>
    have hne:i≠v:=fun h=>hi (h ▸ List.mem_cons_self ..)
    have hni:i ∉ vs:=fun h=>hi (List.mem_cons_of_mem v h)
    rw [eQ,ih _ _ hni,ey,fl,decide_eq_false hne,Bool.and_false,Bool.or_false]
theorem fm (vs:F Nat) (w r j:Nat) (hj:j < vs.length) (nd:vs.Nodup)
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
def hU (u:Bool) (R:F Nat) (T:Nat) (R':F Nat) (G d:Nat) (vs:F Nat) (w:Nat) (flip:Bool):Bool :=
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
def av (u:Bool) (d:Nat) (P:F Nat) (v:Nat):Bool :=
  let m:=Nat.land v d
  Nat.beq m 0||Nat.beq m d||P.any (fun x=>Nat.beq x m||(u&&Nat.beq x (Nat.xor d m)))
def cn (d v:Nat):Nat :=
  let m:=Nat.land v d
  bif Nat.beq m 0||Nat.beq m d then 1 else 0
def hV (d:Nat):F Nat→Nat
  | []=>0
  | v::l=>Nat.add (cn d v) (hV d l)
def jf (u:Bool) (P:F Nat):F (Nat × Nat × Nat)→F Nat
  | []=>P
  | c::cs=>jf u (bif gR u c.1 then P++[nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def hX (d:Nat) (vs:F Nat):F Nat:=vs.map fun v=>Nat.land (xN v) d
abbrev RF (f:Row→Row) (v:Nat):ed Row:=e5 f (e6 (W v))
def PS (u:Bool) (f:Row→Row) (bank:F (ed Row)) (P:F Nat):Prop:=∀ v ∈ P,e4 u bank (RF f v)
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
theorem jD {u} {f:Row→Row} {roots} (cs:F (Nat × Nat × Nat)) {bank p P} (hr:eg u roots p bank)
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
abbrev fB:=Nat × Nat × Nat × F Nat
def avD (u:Bool) (d:Nat) (P:F Nat) (m:Nat):Bool :=
  let dm:=Nat.xor d m
  P.any (fun x=>Nat.beq x m||(u&&Nat.beq x dm))
def fp (u:Bool) (d:Nat) (P:F Nat):F Nat→Nat→Option Nat
  | [],acc=>some acc
  | v::vs,acc =>
    let m:=Nat.land v d
    if Nat.beq m 0||Nat.beq m d then fp u d P vs (Nat.add acc 1)
    else if avD u d P m then fp u d P vs acc
    else none
def g6 (d:Nat) (ka:Bool) (a:Nat):Nat:=bif ka then cn d a else 0
def gV (u:Bool) (k:Nat) (rest:F Nat) (a b z:Nat) (ka kb:Bool) (c:fB):Bool :=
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
    ∀ (l:F Nat) (acc s0:Nat),fp u d P l acc=some s0→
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
theorem k5 {f:Row→Row} {d:Nat} (dom:∀ r,bit (f r) (W d)=true) (l:F Nat) :
    hV d l≤ga (l.map (RF f)):=by
  induction l with
  | nil=>exact Nat.le_refl 0
  | cons v l ih=>rw [List.map_cons,ff];exact Nat.add_le_add (jS dom v) ih
theorem gJ {f:Row→Row} {d:Nat} (dom:∀ r,bit (f r) (W d)=true) (ka:Bool) (a:Nat) (l:F (ed Row)) :
    g6 d ka a + ga l≤ga (kept ka (RF f a) l):=by
  cases ka
  · simp only [g6,kept,Bool.cond_false,Bool.false_eq_true,ite_false,Nat.zero_add,Nat.le_refl]
  · exact Nat.add_le_add_right (jS dom a) _
theorem jt (f:Row→Row) (rest:F Nat) (a b z:Nat) (ka kb:Bool) :
    ((eR rest a b z ka kb).map e6).map (e5 f) =
      RF f z::kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))):=by
  cases ka <;> cases kb <;> simp only [eR,kept,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.map_map,Function.comp_def,RF]
def k6 (u:Bool) (_R:F Nat) (T:Nat) (c:fB):Prop :=
  ∃ (f:Row→Row) (roots:F Sig) (bank:F (ed Row)),(∀ r,bit (f r) (W c.1)=true)∧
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
def mC (u:Bool) (Z:F SD) (c:Nat × F (Nat × Nat × Nat)):fB :=
  let s:=Z.getD c.1 (0,0,[],false)
  (s.1,s.2.1,c.2.length,jf u (hX s.1 s.2.2.1) c.2)
theorem cG {u R T} {Z:F SD} {C:F (Nat × F (Nat × Nat × Nat))} (hZ:∀ s ∈ Z,SP u R T s)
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
def fF (vs:F Nat) (src dst r:Nat):Nat :=
  if tbF (eQ vs 0 r) src then Nat.lor (eQ vs 0 r) (Nat.pow 2 dst) else eQ vs 0 r
theorem jU (vs:F Nat) (src dst r:Nat) (hv:∀ v ∈ vs,v < 6) (hd:dst < 6) :
    fF vs src dst r < 64:=by
  have hq:eQ vs 0 r < 2 ^ 6:=hS vs 0 r (by decide) hv
  unfold fF
  split_ifs
  · exact Nat.or_lt_two_pow hq (Nat.pow_lt_pow_right (by omega) hd)
  · exact hq
theorem gW (vs:F Nat) (src dst r i:Nat) (hi:i≠dst) :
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
theorem gX (vs:F Nat) (src dst r:Nat) (hd:dst ∉ vs) :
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
def gl (u:Bool) (R:F Nat) (T:Nat) (R':F Nat) (G d:Nat) (vs:F Nat)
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
def eT (l:F Nat) (v:Nat):Nat:=l.foldl (fun v i=>fi i v) v
theorem gL:∀ (l:F Nat) (_hl:∀ i ∈ l,i < 5) {a b:Nat},W (eT l a)=W (eT l b)→W a=W b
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
def j0 (T:Nat) (l:F Nat):Bool:=l.all (fun i=>Nat.blt i 5)&&Nat.beq (eT l T) T
theorem ji {u T k} (l:F Nat) (hT:j0 T l=true) (s:F Nat)
    (h:e7 u (W T) k ((s.map (eT l)).map W).toFinset):e7 u (W T) k (s.map W).toFinset:=by
  simp only [j0,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hT
  have hp:∀ (l:F Nat) (hl:∀ i ∈ l,i < 5) (T:Nat) (s:F Nat)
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
def jV (_:F Nat) (_:KwM):Bool:=false
theorem jW {T k:Nat} {l:F Nat} (_nd:(l.map W).Nodup) (_size:l.length=k + 1) (_lt:∀ x ∈ l,x < 2 ^ 64) (q:KwD)
    (hT:k7 T q=true) (_h:jV l (mK q)=true):e7 false (W T) k (l.map W).toFinset:=by
  cases hT
def oL:F Nat→Nat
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
def eO (blkM pow2N:Nat) (w:Nat):F Nat→Nat
  | []=>0
  | m::ms=>Nat.lor (bif gQ w m then blkM else 0) (Nat.mul (eO blkM pow2N w ms) pow2N)
theorem j1 (N w:Nat):∀ P:F Nat,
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
theorem j2 (N w:Nat):∀ (P:F Nat) i j (hi:i < P.length) (_hj:j < N),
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
def ef (w:Nat):F Nat→Nat
  | []=>0
  | m::ms=>Nat.lor (bif gQ w m then 1 else 0) (Nat.mul (ef w ms) 2)
theorem ft (w:Nat):∀ Q:F Nat,ef w (Q.map (Nat.pow 2)) < 2 ^ Q.length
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
theorem g9 (w:Nat):∀ (Q:F Nat) j (hj:j < Q.length),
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
theorem gn {T k:Nat} {uB:Bool} {P Q l:F Nat} {mask:Nat}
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
def go:Nat→F α→F α→F (F α)
  | _,acc,[]=>bif acc.isEmpty then [] else [acc.reverse]
  | 0,acc,x::xs=>acc.reverse::go 15 [x] xs
  | n + 1,acc,x::xs=>go n (x::acc) xs
def t16 (l:F α):F (F α):=go 16 [] l
theorem jF {l:F α} : ∀ {k:Nat} {acc:F α} {b:F α} {x : α},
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
theorem jG {l b:F α} {x : α} (hb:b ∈ t16 l) (hx:x ∈ b):x ∈ l:=by
  rcases jF hb hx with h | h
  · cases h
  · exact h
def fR (cs:F (F α)) (i:Nat):Option α :=
  match nth cs (Nat.div i 16) with
  | some blk=>nth blk (Nat.mod i 16)
  | none=>none
theorem g2 {l:F α} {i:Nat} {x : α} (h:fR (t16 l) i=some x):x ∈ l:=by
  unfold fR at h
  cases hb:nth (t16 l) (Nat.div i 16) with
  | none=>rw [hb] at h;cases h
  | some blk=>rw [hb] at h;exact jG (gd hb) (gd h)
abbrev Tb:=F fB × F KwD × F (F Nat) × F Nat × F Nat
def Tb.cuts (t:Tb):F fB:=t.1
def Tb.kws (t:Tb):F KwD:=t.2.1
def Tb.perms (t:Tb):F (F Nat):=t.2.2.1
def Tb.mts (t:Tb):F Nat:=t.2.2.2.1
def Tb.xts (t:Tb):F Nat:=t.2.2.2.2
def gZ (u:Bool) (k n0 n1 nl:Nat) (cuts:F (F fB)) (kwms:F (F KwM))
    (perms:F (F Nat)) (nx:F (F (F Nat)))
    (rest:F Nat) (a b z:Nat) (ka kb:Bool) (i:Nat):Bool :=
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
def en:F (Nat × Nat × Nat × Nat)→F Nat
  | []=>[0]
  | (_,_,_,kw)::ws=>match en ws with | []=>[kw] | sf::sfs=>Nat.lor kw sf::sf::sfs
def fS (u:Bool) (allM k rlen n0 n1 nl:Nat) (cuts:F (F fB)) (kwms:F (F KwM))
    (perms:F (F Nat)) (nx:F (F (F Nat)))
    (prefWs bsWs:F Nat) (a b z:Nat) (ka kb:Bool) (m:Nat) (hs:F Nat):Option (F Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | h::hs'=>if gZ u k n0 n1 nl cuts kwms perms nx (prefWs++bsWs) a b z ka kb h then some hs' else none
    | []=>none
def eo (u:Bool) (allM k rlen n0 n1 nl:Nat) (cuts:F (F fB)) (kwms:F (F KwM))
    (perms:F (F Nat)) (nx:F (F (F Nat)))
    (a b z kaM kbM kRest kz:Nat) (prefWs bsWs hs:F Nat):Option (F Nat) :=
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
def eV (u:Bool) (allM k rlen n0 n1 nl:Nat) (cuts:F (F fB)) (kwms:F (F KwM))
    (perms:F (F Nat)) (nx:F (F (F Nat)))
    (s:F Nat) (a ua va kaM b ub vb kbM kRest:Nat) (prefWs bsWs hs:F Nat):Option (F Nat) :=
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
def jj (u:Bool) (allM k rlen n0 n1 nl:Nat) (cuts:F (F fB)) (kwms:F (F KwM))
    (perms:F (F Nat)) (nx:F (F (F Nat)))
    (s:F Nat) (a ua va kaM:Nat) (prefWs:F Nat) :
    F (Nat × Nat × Nat × Nat)→F Nat→F Nat→Nat→F Nat→Option (F Nat)
  | [],_,_,_,hs=>some hs
  | (b,ub,vb,kbM)::bs,_::bsWs,_::sfs,prefK,hs =>
    let sfAfter:=match sfs with | x::_=>x | []=>0
    let kRest:=Nat.lor prefK sfAfter
    match eV u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs with
    | none=>none
    | some hs'=>jj u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b::prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _,_,_,_,hs=>some hs
def jH (u:Bool) (allM k rlen n0 n1 nl:Nat) (cuts:F (F fB)) (kwms:F (F KwM))
    (perms:F (F Nat)) (nx:F (F (F Nat)))
    (s:F Nat) (prefWs:F Nat) :
    F (Nat × Nat × Nat × Nat)→F Nat→F Nat→Nat→F Nat→Option (F Nat)
  | [],_,_,_,hs=>some hs
  | (a,ua,va,kaM)::as,_::asWs,_::sfs,prefK,hs =>
    match jj u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none=>none
    | some hs'=>jH u allM k rlen n0 n1 nl cuts kwms perms nx s (a::prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _,_,_,_,hs=>some hs
def kt (u:Bool) (blkM pow2N repM allM:Nat) (PM QM:F Nat) (w:Nat):Nat × Nat × Nat × Nat :=
  let uw:=eO blkM pow2N w PM
  let vw:=Nat.mul (ef w QM) repM
  let vw':=bif u then vw else Nat.sub allM vw
  (w,uw,vw',bif u then Nat.xor uw vw' else Nat.land uw vw')
def k8 (u:Bool) (T:Nat) (k n0 n1 nl blkM pow2N repM allM:Nat) (PM QM:F Nat)
    (cuts:F (F fB)) (kwms:F (F KwM))
    (perms:F (F Nat)) (nx:F (F (F Nat)))
    (s hs:F Nat):Option (F Nat) :=
  if !(asc s && !(f1 T s)) then none
  else
    let winfo:=s.map (kt u blkM pow2N repM allM PM QM)
    jH u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (en winfo) 0 hs
def fw (u:Bool) (T k n0 n1 nl blkM pow2N repM allM:Nat) (PM QM:F Nat)
    (cuts:F (F fB)) (kwms:F (F KwM)) (perms:F (F Nat)) (nx:F (F (F Nat))) :
    F (F Nat)→F Nat→Bool
  | [],_=>true
  | s::ss,hs =>
    match k8 u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none=>false
    | some hs'=>fw u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev TP (u:Bool) (R:F Nat) (T:Nat) (t:Tb):Prop :=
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
            have hgen:∀ kr:F Nat,(kr.map W).Nodup→((kr.map (eT l)).map W).Nodup:=by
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
def fT (u:Bool) (P Q:F Nat) (x:Nat × Nat × Nat × Nat):Prop :=
  x.2.1 < 2 ^ (P.length * Q.length)∧
  x.2.2.1 < 2 ^ (P.length * Q.length)∧
  x.2.2.2 < 2 ^ (P.length * Q.length)∧
  x.1 < 2 ^ 64∧
  ∀ i j (_hi:i < P.length) (_hj:j < Q.length),
    x.2.1.testBit (i * Q.length + j)=x.1.testBit P[i]∧
    x.2.2.1.testBit (i * Q.length + j)=(if u=true then x.1.testBit Q[j] else !(x.1.testBit Q[j]))∧
    x.2.2.2.testBit (i * Q.length + j)=(if u=true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def e9 (u:Bool) (P Q:F Nat) (mask:Nat) (l:F Nat):Prop :=
  mask < 2 ^ (P.length * Q.length)∧
  ∀ i j (_hi:i < P.length) (_hj:j < Q.length),∀ w ∈ l,
    mask.testBit (i * Q.length + j)=false→
    if u=true then w.testBit P[i]=w.testBit Q[j] else (!(w.testBit P[i])||w.testBit Q[j])=true
theorem gq (u:Bool) (P Q:F Nat):e9 u P Q 0 [] :=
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
theorem k9 (u:Bool) (P Q:F Nat) {w:Nat} (hw:w < 2 ^ 64) :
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
theorem gM (u:Bool) (P Q:F Nat):∀ (ws:F (Nat × Nat × Nat × Nat)),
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
theorem gr {u:Bool} {P Q:F Nat} {z kz:Nat}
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
theorem h6 {u:Bool} {P Q:F Nat} {z uz vz:Nat}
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
theorem eF (rest:F Nat) (a b z:Nat) (ja jb:Bool) :
    ((rest++z::kept ja a (kept jb b [])).map W).toFinset=(eR rest a b z ja jb).toFinset:=by
  ext v;cases ja <;> cases jb <;> simp only [eR,kept,Bool.false_eq_true,ite_true,ite_false,List.map_append,List.map_cons,List.map_nil,List.toFinset_append,List.toFinset_cons,List.toFinset_nil,Finset.mem_union,Finset.mem_insert,Finset.notMem_empty,or_false] <;> simp only [or_comm,or_left_comm,or_assoc]
theorem fU {u:Bool} {R:F Nat} {T0:Nat} {t:Tb} {k:Nat}
    {next:F (F Nat)} {s:F Nat} {a b o:Nat} {ja jb:Bool}
    {m:Nat} {prefWs bsWs hs hs':F Nat} {extra:F Nat}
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
theorem h7 {u:Bool} {R:F Nat} {T0:Nat} {t:Tb} {k:Nat}
    {next:F (F Nat)} {s:F Nat} {a b o:Nat} {ja jb:Bool}
    {kaM kbM kRest kz:Nat} {prefWs bsWs hs hs':F Nat}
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
theorem j3 {u:Bool} {R:F Nat} {T:Nat} {t:Tb} {k:Nat}
    {next:F (F Nat)} {s:F Nat} {a ua va kaM b ub vb kbM kRest o:Nat} {ja jb:Bool}
    {prefWs bsWs hs hs_out:F Nat}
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
theorem ju {u:Bool} {allM k rlen n0 n1 nl:Nat} {cuts:F (F fB)} {kwms:F (F KwM)}
    {perms:F (F Nat)} {nx:F (F (F Nat))} {s:F Nat} {P Q:F Nat}
    {a ua va kaM:Nat} :
    ∀ (ws:F (Nat × Nat × Nat × Nat)) (wsWs prefWs:F Nat) (prefK:Nat) (hs hs_out:F Nat),
    wsWs=ws.map Prod.fst→
    (∀ x ∈ ws,fT u P Q x)→e9 u P Q prefK prefWs→
    jj u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (en ws) prefK hs=some hs_out→
    ∀ w ∈ ws,∃ (pW bW:F Nat) (kRest:Nat) (hs' hs_r:F Nat),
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
        have:∀ l:F (Nat × Nat × Nat × Nat),en l≠[]:=fun l=>by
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
theorem kc {u:Bool} {allM k rlen n0 n1 nl:Nat} {cuts:F (F fB)} {kwms:F (F KwM)}
    {perms:F (F Nat)} {nx:F (F (F Nat))} {s:F Nat} {P Q:F Nat} :
    ∀ (ws:F (Nat × Nat × Nat × Nat)) (wsWs prefWs:F Nat) (prefK:Nat) (hs hs_out:F Nat),
    wsWs=ws.map Prod.fst→
    (∀ x ∈ ws,fT u P Q x)→e9 u P Q prefK prefWs→
    jH u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (en ws) prefK hs=some hs_out→
    ∀ x ∈ ws,∀ y ∈ ws,x.1≠y.1→
      (∃ (pW bW:F Nat) (kRest:Nat) (hs' hs_r:F Nat),
        (x.1::y.1::(pW++bW)).Perm (prefWs++ws.map Prod.fst)∧
        e9 u P Q kRest (pW++bW)∧
        eV u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest pW bW hs'=some hs_r)∨
      (∃ (pW bW:F Nat) (kRest:Nat) (hs' hs_r:F Nat),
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
        have:∀ l:F (Nat × Nat × Nat × Nat),en l≠[]:=fun l=>by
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
    ∀ (Ws:F (F Nat)) (hs:F Nat),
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
def jX (t:Tb) (n0 n1 blkM M N pow2N repM allM:Nat) (PM QM:F Nat):Bool :=
  Nat.beq n0 t.cuts.length&&Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length&&Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (ew t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2))&&(QM == t.xts.map (Nat.pow 2))
def DC (u:Bool) (R:F Nat) (T:Nat) (E:F (Nat × Nat × Nat)) (t:Tb)
    (n0 n1 blkM M N pow2N repM allM:Nat) (PM QM:F Nat) (cuts:F (F fB)) (kwms:F (F KwM)):Prop :=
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
    (hs:F Nat) (hC:DC u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI:LN u T k next) (hnl:nl=next.length) (hnx:nx=t16 next)
    (h:fw u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs=true) :
    LN u T (k + 1) Wpart:=by
  obtain ⟨hB,ht,e0,e1,_eM,_eN,epow,eblk,erep,eall,ePM,eQM,ecuts,ekwms⟩:=hC
  subst e0 e1 epow eblk erep eall ePM eQM ecuts ekwms hnl hnx
  exact fV hB ht hI Wpart hs h
def jl (cs:F (F Nat)) (i:Nat):Nat :=
  match fR cs i with | some v=>v | none=>0
def kp:Nat→Nat→F Nat→F Nat
  | 0,_,a=>a
  | k + 1,w,a=>kp k (Nat.div w 16) (Nat.mod w 16::a)
def uWs (lk:Nat):F Nat→F Nat
  | []=>[]
  | [w]=>kp lk w []
  | w::ws=>kp 128 w (uWs lk ws)
def h8 (v:Nat):Nat→F Nat→F Nat
  | 0,acc=>acc
  | n + 1,acc=>h8 v n (v::acc)
def fW (pal:F (F Nat)) (prev:Nat):Nat→F Nat→F Nat→F Nat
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
def dH (pal:F (F Nat)) (tokens lk:Nat) (ws:F Nat):F Nat :=
  fW pal 0 tokens (uWs lk ws) []
def fO (T:Nat) (x:Fin 6→Bool):Bool:=T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def h9 (T:Nat):Nat:=if T.testBit 0 then T^^^full else T
def ec:F Sig:=ex [0,1,2,3,4,5]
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
theorem jJ (g:Gate) (hg:g.op=GateOp.and∨g.op=GateOp.or) (a b:F Bool)
    (hle:∀ i,a.getD i false=true→b.getD i false=true) :
    g.op.eval (g.inputs.map fun i=>a.getD i false)=true→
    g.op.eval (g.inputs.map fun i=>b.getD i false)=true:=by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval,List.all_eq_true,List.mem_map,id_eq];rintro h1 _ ⟨i,hi,rfl⟩;exact hle i (h1 _ ⟨i,hi,rfl⟩)
  · simp only [GateOp.eval,List.any_eq_true,List.mem_map,id_eq];rintro ⟨_,⟨i,hi,rfl⟩,h1⟩;exact ⟨_,⟨i,hi,rfl⟩,hle i h1⟩
theorem eG (gs:F Gate) (hgs:∀ g ∈ gs,g.op=GateOp.and∨g.op=GateOp.or)
    (a b:F Bool) (hlen:a.length=b.length) (hle:∀ i,a.getD i false=true→b.getD i false=true) :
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
lemma f5 (gs:F Gate)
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
lemma gc (gs:F Gate) (h:gs.countP el=1) :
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
lemma fx (gs:F Gate) (a:F Bool) :
    (gs.foldl (fun w g=>w++[g.op.eval (g.inputs.map fun j=>w.getD j false)]) a).length=a.length + gs.length:=by
  induction gs generalizing a with
  | nil=>exact Nat.add_zero _
  | cons g gs ih=>simp only [List.foldl_cons,ih,List.length_append,List.length_cons,List.length_nil];omega
lemma fj (p q:Nat) (hle:p&&&q=p) :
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
lemma gx {wa wb:F Bool} {va vb:Bool} (hlen:wa.length=wb.length)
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
lemma fd (g:Gate) (hg:g.op=GateOp.not) {wa wb:F Bool}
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
lemma fq (gs:F Gate) :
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
      let stepW:=fun (w:F Bool) (q:Gate)=>w++[q.op.eval (q.inputs.map fun j=>w.getD j false)]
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
theorem zN {P:SD→Prop}:∀ s∈([] : F SD),P s:=fun _ h=>by cases h
theorem zC {P:SD→Prop} {a:SD} {l:F SD} (ha:P a) (hl:∀ s∈l,P s):∀ s∈a::l,P s:=fun _ h=>Or.elim (List.mem_cons.mp h) (fun e=>e ▸ ha) (hl _)
def uCO:Nat→Nat→F (Nat×Nat×Nat)
| 0,_=>[]
| k+1,v=>(v&&&3,(v>>>2)&&&15,(v>>>6)&&&15)::uCO k (v>>>10)
def uC (l:F Nat):F (Nat×F (Nat×Nat×Nat)):=l.map fun v=>(v&&&63,uCO ((v>>>6)&&&7) (v>>>9))
def K0:=t16 (([]:F KwD).map mK)
def R3:=[0,1,2]
def R4:=[0,1,2,3]
def R5:=[0,1,2,3,4]
def R6:=[0,1,2,3,4,5]
def mDGo (W:F (F Nat)) (p c:F Nat) (a:F (F Nat)):F Nat→F (F Nat)
| []=>a.reverse
| x::r=>if Nat.blt x 16 then let s:=c.reverse++(if Nat.beq x 0 then [] else p.drop (x-1));mDGo W s [] (s::a) r else mDGo W p (jl W (x-16)::c) a r
def mD (W P:F (F Nat)) (t k:Nat) (ws:F Nat):F (F Nat):=mDGo W [] [] [] (dH P t k ws)
theorem zS {u R T E R' E' G d L vs flip l} (w:Nat) (_hB:bOK T R E=true) (hB':bOK G R' E'=true) (hL:Lw u R' G L) (hl:∀ s∈l,SP u R T s) (h:hU u R T R' G d vs w flip=true:=by decide +kernel):∀ s∈(d,L,vs,flip)::l,SP u R T s:=zC (mS (w:=w) _hB hB' hL h) hl
theorem mTP2 {u R T} {Z:F SD} {C:F (Nat×F (Nat×Nat×Nat))} {mts xts:F Nat} (hZ:∀ s∈Z,SP u R T s) (hC:C.all (fun c=>Nat.blt c.1 Z.length)=true:=by decide +kernel) (hp:gp T (C.map (mC u Z),[],[[]],mts,xts)=true:=by decide +kernel):TP u R T (C.map (mC u Z),[],[[]],mts,xts):=mTP (cG hZ hC) hp
theorem mDC2 {u R T E t} (hB:bOK T R E=true) (ht:TP u R T t) (n0 blkM M N pow2N repM allM:Nat) (PM QM:F Nat) (C16:F (F fB)) (h1:C16=t16 t.cuts:=by rfl) (h2:K0=t16 (t.kws.map mK):=by rfl) (hc:jX t n0 n0 blkM M N pow2N repM allM PM QM=true:=by decide +kernel):DC u R T E t n0 n0 blkM M N pow2N repM allM PM QM C16 K0:=h1 ▸ h2 ▸ mDC hB ht hc
theorem lSF2 {u R T E t k next n0 n1 blkM M N pow2N repM allM PM QM cuts kwms} (Wpart:F (F Nat)) (nl:Nat) (nx:F (F (F Nat))) (hs:F Nat) (hC:DC u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms) (hI:LN u T k next) (hnl:nl=next.length:=by decide +kernel) (hnx:nx=t16 next:=by rfl) (h:fw u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs=true:=by decide +kernel):LN u T (k+1) Wpart:=lSF hs hC hI hnl hnx h
theorem lSr2 {u R T E K W'} (hB:bOK T R E=true) (hI:LN u T K W') (h:W'.contains (R.map xN)=true:=by decide +kernel):Lw u R T (K+1):=lSr hB hI h
theorem zE {u R T E R' E' G d L vs flip l} (src dst:Nat) (_hB:bOK T R E=true) (hB':bOK G R' E'=true) (hL:Lw u R' G L) (hl:∀ s∈l,SP u R T s) (h:gl u R T R' G d vs src dst flip=true:=by decide +kernel):∀ s∈(d,L,vs,flip)::l,SP u R T s:=zC (mEq (src:=src) (dst:=dst) _hB hB' hL h) hl


def WD:=[[0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xffffffff00000000,0xcccccccccccccccc,0xaaaaaaaa00000000,0x8888888888888888,0xfffffffff0f0f0f0,0xfff0fff0fff0fff0,0xf0f0f0f00000000,3435973836,2863311530,0xffffffff88888888,0xff000000ff0000,0xff000000ff000000],[0x55550000ffff0000,0xfff00000fff00000,0xfffff0f0fffff0f0,0xfff0fff000000000,0x8f8f8f8f88888888,0xf0f00000f0f0,0xff00ff00000000,0xffffffffff00ff00,0xf0f00000ffff0000,0xfff00000fff0,0xfff0f0f0fff0f0f0,0xffffaaaaffff0000,0xff00fff0ff00fff0,0xffffffffffff0000,4294901760,0xf0f0f0f0fffff0f0],[0xfff0fff0f0f0f0f0,4278255360,0xf000f000f000f0,4293984240,0xf000f000f000f00,0xa0a0a0a0a0a0a0a,0xaaa0aaa0aaa0aaa0,0xfafafafaf0f0f0f0,0xffff0f0fffff0000,4042322160,0xff0fff0fff00ff00,0xfcfcfcfcfcfcfcfc,0x55505550fff0fff0,0xff00ff0000000000,0xaaaaaaaaa0a0a0a0,0x55005500ff00ff00],[0xaa00aa00aa00aa,0xff00ff00f000f0,0xffaaffaaff00ff00,0xa0a0a0a0aaaaaaaa,0xff888888ff888888,0xa0a0a0a0a0a0a0a0,0xaa00aa00aa00aa00,0xf0f0f0f000000000,0xffffffff0000f0f0,0xffffffffff000000,0xff00ff00ff0000,0x8888f8f88888f8f8,0xffff000000000000,0x555f555f00000000,0xff00ff00f000f000,0xff0000ffff0000],[0xf0f0f0f0fff0fff0,0xf000f000f000f000,0xffffff00ffffff00,0xff0f0f0fff000000,0xfff0fff0ff00ff00,0xffaaffaaffaaffaa,0xffccffccffccffcc,0xf0f00000f0f0000,0xff00f0f0ff00f0f0,0xf0fff0f0f0fff0f0,0xfff0fff055505550,0xc0c0c0c0c0c0c0c,0xffffff00f0f0f0,0xff00000fff0000,0x50505050f0f0f0f0,0xc000ccccccccc],[0xeeeeeeeeeeeeeeee,0xc0c0c0c0c0c0c0c0,0x3300330033003300,0xff00f000ff00f0,0xf5f5f0f0fffff0f0,0xaaaafafa0000f0f0,0xc0c0c0c0cccccccc,0xffff00000000,0xf0f0f0f0fafafafa,0xaaa0aaa000000000,0x7070000077770000,0xaaffaaaa00ff0000,0xffffffff00f000f0,0xf000f000ff00ff00,0xff00aa00ff0000,0xffffffff00ff0000],[0xff00ff00fff0fff0,0xf0fffff0000f0f0,0xf0f00000f0f00000,0xf0f0f0f0f000f00,0xfffffffff000f000,0xff0fff0f00000000,0xffffff00000000,0x2222222222222222,0xfffffffff8f8f8f8,0xfff00000fff0000,0xf0f0f000f0f0f0,0xf0f0f0f00000f0f0,0xfffffffffff0f0f0,0xf0f0f0f0f000000,0xf0fffffff0f0f0f0,0xaaaaaaaa000a000a],[0xfffffffff0f00000,0xff00ffff00000000,0xfffffffffff0fff0,0x3030303030303030,0x5050505050505050,0xfff0aaa0fff00000,0xfffff000fffff000,0xff000f00ff000f00,0xf000f0f0f0f0f0,0xffffff00ffff0000,0xaaaaaaaaaa00aa00,0xf0fff0fff0f0f0f0,0xff00ff00ff000000,0xff00ffffff00ff00,0xfff0fff00000000,0xf0fffff00000000],[0xffff0f0f00000000,0xaa00aa00aaaaaaaa,0xff000000ff00,0xfafafafafafafafa,0xa0a0f0f00000f0f0,0xf0f0f0f0f7f7f0f0,0xff00ff00880088,0xff0fff0ff000f000,0xf0f0f00000000,0x4444444444444444,0x5500550055005500,0xf5f0f5f0fff0fff0,0xff88ff8888888888,0xffaaaaaaff000000,0xa000aaaaaaaaa,0xaa00aaaaaa00aaaa],[0xaaaaaaaa00aa00aa,0x88ff88ff88888888,0xf0f0f0f0ff00ff00,0xfff0fffff0f0f0f0,4294963440,0xfaf0faf0faf0faf0,0x55ff55ff00000000,0xff00ff00ffaaffaa,0x5454545454545454,0xeecceecceecceecc,0xff88f8f8ff88f8f8,0xff88ff88f888f888,0xff8fff8fff88ff88,0xffff8f8fffff8888,0xaa00aaa0aa00aaa0,0xffffffffffff8888],[0xaaaaaaaaf0f0f0f0,0x55555050fffff0f0,0xfff8fff888888888,0xaaaaaaaaaaaa0000,0xaaaaaaaa0000aaaa,0xff00aa00ff000000,0xaafaaafa00f000f0,0xff00ff00f0f0f0f0,0xf0f0f0f000f0000,0xaaa0aaa0a0a0a0a0,0xff00ffff00ff00,0xf0f00000fff0,0xff00fffff000f0f0,0xfff0f0f00ff0000,0xffffffff0f000f00,0xffffffff0000ff00],[0xfffff0f0f0f0f0f0,0xa0a0a0a00000000,0xb0b0b0b0b0b0b0b0,0xa8a8a8a8a8a8a8a8,0xfc00fc00fc00fc,0xf0c0f0c0f0c0f0c,0xf2f2f2f2f2f2f2f2,0xff0cff0cff0cff0c,0xffffccccffffcccc,0xffffffff8888f8f8,0xfff0fff0f8f0f8f0,0xffa0fff0ff00fff0,0xaaa0fff00000fff0,0xfffaaaaafff00000,0xaaaaaaaa0a0a0a0a,0xf0f0f0f08080808],[0xfa00fa00f000f0,0xff50ff50fff0fff0,0xfafaaaaaf0f00000,0xf8f8f8f888888888,0xffff888888888888,0xffff0000fff00000,2862656160,0xff00fff000000000,0xffffffffaaa0aaa0,0xf000f00000000,0xf0fff0ff00000000,0xfffff0f000000000,0xffff00ff00000000,0x5f5f5f5f00000000,168430090,0xf5f5f5f500000000],[251662080,0xffff0000f0f00000,252641280,0xaa00aaaaaaaaaa,0xaaaa0000aaaa0000,0xaaaa0000aaaa,0xeaeaeaeaeaeaeaea,0xdcdcdcdcdcdcdcdc,0xf3f0f3f0f3f0f3f0,0x3330333033303330,0xcfcccfcccfcccfcc,0xd0d0d0d0d0d0d0d0,0xf4f4f4f4f4f4f4f4,0xcececececececece,0xc4c4c4c4c4c4c4c4,0xa2a2a2a2a2a2a2a2],[0xf300f300f300f300,0xcc00cc00cc00cc00,0x4c4c4c4c4c4c4c4c,0x3232323232323232,0xf0faf0faf0faf0fa,0xfaf00aa0faf00aa,0xff00cc00ff00cc,0xfffffff0fffffff0,0x3333000033330000,0x44cc44cc44cc44cc,0xaa88aa88aa88aa88,0x88aa88aa88aa88aa,0xf0a0f0a0f0a0f0a,0xa8a8f8f88888f8f8,0x8f8fffff8888f8f8,0x8080f0f08080f0f0],[0xff8f8f8fff888888,0x888f8f8f88888888,0x8f8f8f8f8f888888,0x55500000fff00000,93802085810160,0xaaaafffa0000fff0,0xff8fff8f88888888,0x8f8fffff88888888,0x7000700077007700,0x55505550f0f0f0f0,0x55ff555f00000000,1886417008,0xffffffffff88ff88,2004287488,0xff00ff00ff0088,0xfffafffafff0fff0],[0xf888f888f888f888,0x8888ffff88888888,0x55555555fff0fff0,0xf000f000fa00fa,0xfff0fff0ff50ff50,0xfff0fff0f5f0f5f0,0xf0f0ccccfcfc,0xff000000ffcccccc,3435924492,13421772,0xcc000000cccccccc,0xcc0000cccccccc,0xa0a0a0a0aaa0aaa0,0xffa0ffa0ffa0ffa0,0xfaf0faf000000000,4210096880],[0xf5fff5fff0f0f0f0,0xff55ff5500000000,0xfafaf0f0fafaf0f0,0xf0f0f0f050505050,0xff00ff0055005500,4278255600,0xaaaaaa00aaaaaa,0xaaaa0000aaaaaaaa,0xe0e0e0e0e0e0e0e0,0xfca8fca8fca8fca8,0xfc54fc54fc54fc54,0xfffcfffcfffcfffc,0x8c8c8c8c8c8c8c8c,0xaeaeaeaeaeaeaeae,0xbabababababababa,0x8a8a8a8a8a8a8a8a],[0xecececececececec,0xc8c8c8c8c8c8c8c8,0x2a2a2a2a2a2a2a2a,0x5f005f005f005f00,0xcf00cf00cf00cf00,0x323002203230022,0xff00fffcff00fffc,0xfcfcfc00fcfcfc,0xfcfc0000fcfc0000,0xfcfc0000fcfc,0xffcc0000ffcc,0xccff0000ccff0000,0xf0ff0000f0ff0000,0xff00f000ff00f000,0xf0f0f000f0f0f00,0x7070707070707070],[0xe4ece4ece4ece4ec,0xdd00dd00dd00dd00,0xcceecceecceeccee,0x54fc54fc54fc54fc,0xa8fca8fca8fca8fc,0xfc00fc00fc00fc00,0xfa00fa00fa00fa,0xff50ff50ff50ff50,0xffc0ffc0ffc0ffc0,0xfcf0fcf0fcf0fcf0,0xf0fcf0fcf0fcf0fc,0xccc0ccc0ccc0ccc,0xcc00cc00cc00cc,0xffffffff70707070,4176541936,0xffaafafaff00f0f0],[0xfffffffff888f888,0xfff0fff08880888,0xffff0f0f88880808,0xfff0fff0ff80ff80,0xff00ff00f800f8,0xff00ff00ff70ff70,0xff0fff0fff08ff08,0xffff0f0fffff0808,0xf0f00000f7f70000,0xffffffffff888888,0xffffff00888888,0xf000f070f070f0,0xffffff00ffff8800,0xff000077ff0000,0xf0f0f0f0f080f08,0xf0f0f0f0f7f0f7f0],[0xf0fff0fff0f8f0f8,0xff00ff00ff008800,0xf0f0f0f08080f0f0,0xff00ffffff00ff88,0x8fff8fff88888888,0x888f888f88888888,0xf8fff8ff88888888,0xfffff8f888888888,0xffff8f8f88888888,0x88ffffff88888888,0xffff88ff88888888,0xff88ffff88888888,0xf5f5f5f5ff00ff00,0x55000000ff0000,0xaaaaaaaafff0fff0,0xaaaaaaaa0f000f00],[0xf000fcccccccc,0xff00ff0ff00ff0,0xf0f0f0f080808080,0xff00ff0088008800,1996519168,0xffff000088880000,0xffff00008888,0xffa0ffa000000000,4288741280,0xa000a000ff00ff00,0xffa0ffa0a0a0a0a0,0xa0a0a0a0ffa0ffa0,0xff0aff0a00000000,4278910730,0xfffffffffaf0faf0,0xf0f0f0f0a000a00],[0xa000a000f0f0f0f0,0xfaf0faf0aa00aa00,0x55ff55ff50f050f0,0xaa00aa00faf0faf0,0xaf0faf0faa00aa00,0xf0f0f0f000a000a,0xfff5fff5f0f0f0f0,0xff55ff55f050f050,0xff00ffaa00000000,4278255530,0xfaaafaaaf000f000,0xff000000ff00aa,0xf000f000faaafaaa,0xf000f0aafaaafa,0xf0f00000fafaaaaa,0xf0f0aaaafafa],[0xff000000ffaaaaaa,0xff0000aaffaaaa,0xf000f000fcccfccc,0xaaaaaaaaa000a000,214699212,0xc000c000cccccccc,0xaaaaaaaa00a000a0,0xc000c0cccccccc,0xf00000ffff0000,0xaaaaaaaaa0a00000,0xc0c00000cccccccc,0xffffffff00ff00f0,0xff00ff0f00000000,0xaaaaaaaa0000a0a0,0xc0c0cccccccc,0xfffffffff0fff0f0],[0xaa00aa0aaa0aaa,0xaaaaaaaaaaa0aaa0,0xaaaaaaaaa0aaa0aa,0xaaaaaaaaa0a0aaaa,0xa0a0a000a0a0a,0xaaaaaaaaaa000000,0xa000a0a0a0a0a,0xfafafafafaf0faf0,0xfaf0faf0fafafafa,0xaa00aa00aa00aaaa,0xa0a0a0a00000a0a,0xffffffffa0a0a0a0,0xff0aff0aff0aff0a,0xffffffff0a0a0a0a,0xffffffffaa00aa00,0xffffffff00aa00aa],[0xffffffffaaaa0000,0x5555ffff00000000,0xff00ffaaff00ffaa,0xffffffff0000aaaa,0xffff555500000000,0xffff0000ffffaaaa,0xffff000055550000,0xaaa0aaa0aaa0aaa,0xaa0aaa0aaa0aaa0a,0xa0aaa0aaa0aaa0aa,0xa0aaaaa0a0aaaaa,0xaaaaa0a0aaaaa0a0,0xaaaa0a0aaaaa0a0a,0xa0a0a0aaaaaaaaa,0xaaaa00aaaaaa00aa,0xcc00cc00cccccccc],[0xaaaaaaaaaaaa]]
def WP:=[[17,18,16,21,0,19,20,22,23,6,7,5,26,25,27,28],[24,2,4,30,3,31,32,33,8,36,37,35,38,34,39,41],[40,45,29,46,42,49,50,51,52,43,54,53,57,44,47,58],[61,56,55,59,60,48,62,63,64,65,68,66,67,69,71,70],[74,72,75,73,76,77,78,79,80,81,83,84,86,82,87,88],[89,85,91,92,93,94,95,97,98,99,100,90,102,103,105,106],[101,109,110,96,112,108,113,114,115,117,118,111,119,120,121,122],[107,123,124,125,127,129,130,104,131,132,126,134,135,136,137,138],[139,140,141,116,142,128,143,144,146,147,133,148,150,151,152,145],[153,149,155,156,157,158,159,160,162,164,166,168,154,170,171,172],[173,174,175,176,177,179,180,181,161,183,184,163,185,186,187,188],[190,191,192,193,165,194,195,196,197,198,199,200,201,203,204,178],[206,207,208,209,182,211,212,213,214,215,189,216,217,218,219,220],[221,222,223,224,225,226,167,227,228,229,230,231,232,233,234,235],[236,237,238,239,240,241,242,243,244,245,246,247,248,169,249,250],[251,252,253,254,255,256,257,258,202,259,260,205,261,262,263,264],[265,266,267,268,269,270,271,272,210,273,274]]
def s0T:=0xacacacacacacacac
def s0E:=[(0,4,5),(1,0,2),(2,1,5)]
theorem s0B:bOK s0T R3 s0E=true:=by decide +kernel
def s0t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[2,3,5,7],[0,1,4,6])
def s0C1:=t16 s0t.cuts
def s0P:F (F Nat):=[]
def s0d2:=mD WD WP 4 4 [788]
set_option maxHeartbeats 0 in
theorem s0L:Lw true R3 s0T 3:=by
 have tp:TP true R3 s0T s0t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s0T s)
 have c:=mDC2 s0B tp 0 15 4 4 16 4369 65535 [4,8,32,128] [1,2,16,64] s0C1
 have l2:=lSF2 s0d2 0 [] (dH s0P 0 0 []) c (LN0 true s0T 1)
 exact lSr2 s0B l2
def s1T:=0x1a1a1a1a1a1a1a1a
def s1E:=[(0,0,1),(1,4,6),(2,0,4)]
theorem s1B:bOK s1T R3 s1E=true:=by decide +kernel
def s1t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[1,3,4],[0,2,5,6,7])
def s1C1:=t16 s1t.cuts
def s1P:=[[0,1,2,3]]
def s1d1:=mD WD WP 6 10 [66476547860]
def s1x1:=t16 s1d1
def s1d2:=mD WD WP 13 24 [0xf2814f550b90f1cb9f3d0b9]
def s1x2:=t16 s1d2
def s1d3:=mD WD WP 4 4 [788]
set_option maxHeartbeats 0 in
theorem s1L:Lw true R3 s1T 4:=by
 have tp:TP true R3 s1T s1t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s1T s)
 have c:=mDC2 s1B tp 0 31 3 5 32 1057 32767 [2,8,16] [1,4,32,64,128] s1C1
 have l1:=lSF2 s1d1 0 [] (dH s1P 0 0 []) c (LN0 true s1T 0)
 have l2:=lSF2 s1d2 2 s1x1 (dH s1P 2 2 [1]) c l1
 have l3:=lSF2 s1d3 4 s1x2 (dH s1P 4 4 [291]) c l2
 exact lSr2 s1B l3
def s2T:=0x2c2c2c2c2c2c2c2c
def s2E:=[(0,4,5),(1,0,2),(2,1,5)]
theorem s2B:bOK s2T R3 s2E=true:=by decide +kernel
def s2t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[2,3,5],[0,1,4,6,7])
def s2C1:=t16 s2t.cuts
def s2P:=[[0,1,2,3]]
def s2d1:=mD WD WP 6 12 [70167557021716]
def s2x1:=t16 s2d1
def s2d2:=mD WD WP 11 22 [0x3f2814f313b9f02b6f3eb6]
def s2x2:=t16 s2d2
def s2d3:=mD WD WP 4 4 [788]
set_option maxHeartbeats 0 in
theorem s2L:Lw true R3 s2T 4:=by
 have tp:TP true R3 s2T s2t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s2T s)
 have c:=mDC2 s2B tp 0 31 3 5 32 1057 32767 [4,8,32] [1,2,16,64,128] s2C1
 have l1:=lSF2 s2d1 0 [] (dH s2P 0 0 []) c (LN0 true s2T 0)
 have l2:=lSF2 s2d2 2 s2x1 (dH s2P 2 2 [1]) c l1
 have l3:=lSF2 s2d3 4 s2x2 (dH s2P 4 4 [291]) c l2
 exact lSr2 s2B l3
def s3T:=0x3d803d803d803d8
def s3E:=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem s3B:bOK s3T R4 s3E=true:=by decide +kernel
def s3Z:=[(43690,4,[1,2,3],false),(21845,4,[2,1,3],false),(3855,4,[0,3,1],false),(13107,4,[3,0,2],false),(255,3,[1,2,0],false)]
def s3C:=uC [0,1,2,3,2627,33346,4,3139,33858,2625,33344,69185,69184]
def s3t:Tb:=(s3C.map (mC true s3Z),[],[[]],[3,4,6,7,8,9],[0,1,2,5,10,11,12,13,14,15])
def s3C1:=t16 s3t.cuts
def s3P:=[[0,1,2,3,6,13,14,4,5,15,7,16,17,18,23,8],[19,21,22,9,10,20,24,25,26,11,27,28,12]]
def s3d3:=mD WD WP 9 18 [0x31fd1292431fd12ab7]
def s3x3:=t16 s3d3
def s3d4:=mD WD WP 84 2 [0x31d82f164312f16f114312f16b24dd31d824dd312f114dd312b24f7b31d824f60b601d82f11403d82b240312fd12b4f7c03124f7db6031fa1b0fa2031b003fa3,183]
def s3x4:=t16 s3d4
def s3d5:=mD WD WP 39 50 [0x312f164dd3124031d8b70312f114f1d031240312b24cd03124]
def s3x5:=t16 s3d5
def s3d6:=mD WD WP 5 5 [12580]
set_option maxHeartbeats 0 in
theorem s3L:Lw true R4 s3T 7:=by
 have z:∀ s∈s3Z,SP true R4 s3T s:=zS 1 s3B s1B s1L (zS 0 s3B s1B s1L (zS 0 s3B s2B s2L (zS 0 s3B s1B s1L (zS 0 s3B s0B s0L (zN)))))
 have tp:TP true R4 s3T s3t:=mTP2 z
 have c:=mDC2 s3B tp 13 1023 6 10 1024 0x4010040100401 0xfffffffffffffff [8,16,64,128,256,512] [1,2,4,32,1024,2048,4096,8192,16384,32768] s3C1
 have l3:=lSF2 s3d3 0 [] (dH s3P 0 0 []) c (LN0 true s3T 2)
 have l4:=lSF2 s3d4 2 s3x3 (dH s3P 12 12 [88055438577680]) c l3
 have l5:=lSF2 s3d5 16 s3x4 (dH s3P 144 53 [0x757876740e389840e2101e70e0ab0ab44b1a44b2b443b8b921b51010ba05b02232e0b6323b724b3bb46b11010b63e14342b32bc33140e0411432bd423e0be443,0x4339b21010b723b33bf2e042422140e04113c04342e0c12442422]) c l4
 have l6:=lSF2 s3d6 7 s3x5 (dH s3P 26 30 [0x1010101010516029323b03b12b22b5]) c l5
 exact lSr2 s3B l6
def s4T:=0x7e7e7e7e7e7e7e7e
def s4E:=[(0,0,1),(1,0,2),(2,0,4)]
theorem s4B:bOK s4T R3 s4E=true:=by decide +kernel
def s4t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[1,2,3,4,5,6],[0,7])
def s4C1:=t16 s4t.cuts
def s4P:=[[0,5,10,1,2,3,4,6,7,8,9,11,12,13,14]]
def s4d2:=mD WD WP 51 98 [0x8f281403f7e403fa4403fa540f7a34f023f4e40fa6140fa7b90fa0b9fd12c0b90f1cd84fd12d314fa8b6fd12eb6fd12fb6]
def s4x2:=t16 s4d2
def s4d3:=mD WD WP 44 71 [0x8031403f28b7f3103b7f55b6f02b6031f4e4d00314f3eb60f1cb9031d84f170314f3db6]
def s4x3:=t16 s4d3
def s4d4:=mD WD WP 4 4 [788]
set_option maxHeartbeats 0 in
theorem s4L:Lw true R3 s4T 5:=by
 have tp:TP true R3 s4T s4t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s4T s)
 have c:=mDC2 s4B tp 0 3 6 2 4 1365 4095 [2,4,8,16,32,64] [1,128] s4C1
 have l2:=lSF2 s4d2 0 [] (dH s4P 0 0 []) c (LN0 true s4T 1)
 have l3:=lSF2 s4d3 15 s4x2 (dH s4P 18 22 [0x345611789a22b0b1b2b3]) c l2
 have l4:=lSF2 s4d4 12 s4x3 (dH s4P 12 13 [57544366727856]) c l3
 exact lSr2 s4B l4
def s5T:=0x3e3e3e3e3e3e3e3e
def s5E:=[(0,0,1),(1,0,2),(2,0,4)]
theorem s5B:bOK s5T R3 s5E=true:=by decide +kernel
def s5t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[1,2,3,4,5],[0,6,7])
def s5C1:=t16 s5t.cuts
def s5P:=[[0,1,2,3]]
def s5d1:=mD WD WP 6 10 [272702088724]
def s5x1:=t16 s5d1
def s5d2:=mD WD WP 15 23 [0x3f2814f313b931f4e4d0314]
def s5x2:=t16 s5d2
def s5d3:=mD WD WP 4 4 [788]
set_option maxHeartbeats 0 in
theorem s5L:Lw true R3 s5T 4:=by
 have tp:TP true R3 s5T s5t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s5T s)
 have c:=mDC2 s5B tp 0 7 5 3 8 4681 32767 [2,4,8,16,32] [1,64,128] s5C1
 have l1:=lSF2 s5d1 0 [] (dH s5P 0 0 []) c (LN0 true s5T 0)
 have l2:=lSF2 s5d2 2 s5x1 (dH s5P 2 2 [1]) c l1
 have l3:=lSF2 s5d3 4 s5x2 (dH s5P 4 4 [291]) c l2
 exact lSr2 s5B l3
def s6T:=0x2e2e2e2e2e2e2e2e
def s6E:=[(0,0,1),(1,0,2),(2,2,6)]
theorem s6B:bOK s6T R3 s6E=true:=by decide +kernel
def s6t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[1,2,3,5],[0,4,6,7])
def s6C1:=t16 s6t.cuts
def s6P:F (F Nat):=[]
def s6d2:=mD WD WP 4 4 [788]
set_option maxHeartbeats 0 in
theorem s6L:Lw true R3 s6T 3:=by
 have tp:TP true R3 s6T s6t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s6T s)
 have c:=mDC2 s6B tp 0 15 4 4 16 4369 65535 [2,4,8,32] [1,16,64,128] s6C1
 have l2:=lSF2 s6d2 0 [] (dH s6P 0 0 []) c (LN0 true s6T 1)
 exact lSr2 s6B l2
def s7T:=0xbf80bf80bf80bf8
def s7E:=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem s7B:bOK s7T R4 s7E=true:=by decide +kernel
def s7Z:=[(21845,4,[2,1,3],false),(43690,4,[1,2,3],false),(52428,3,[0,2,3],false),(52275,4,[0,2,1],false),(3855,3,[0,3,1],false)]
def s7C:=uC [74976384,73958529,33345,2624,3136,2,3,33857,67648,0,1,4]
def s7t:Tb:=(s7C.map (mC true s7Z),[],[[]],[3,4,5,6,7,8,9,11],[0,1,2,10,12,13,14,15])
def s7C1:=t16 s7t.cuts
def s7P:=[[2,3,5,4,7,11,0,6,12,13,14,9,10,1,8,15],[16,17]]
def s7d3:=mD WD WP 15 25 [0x31fa94f1701f7f4f1701fa94]
def s7x3:=t16 s7d3
def s7d4:=mD WD WP 29 41 [0x1d824f17031b7f170b70faa3b90312b24cd03124]
def s7x4:=t16 s7d4
def s7d5:=mD WD WP 5 5 [12580]
set_option maxHeartbeats 0 in
theorem s7L:Lw true R4 s7T 6:=by
 have z:∀ s∈s7Z,SP true R4 s7T s:=zS 0 s7B s1B s1L (zS 1 s7B s5B s5L (zS 2 s7B s6B s6L (zE 1 3 s7B s2B s2L (zS 0 s7B s0B s0L (zN)))))
 have tp:TP true R4 s7T s7t:=mTP2 z
 have c:=mDC2 s7B tp 12 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [8,16,32,64,128,256,512,2048] [1,2,4,1024,4096,8192,16384,32768] s7C1
 have l3:=lSF2 s7d3 0 [] (dH s7P 3 4 [27430]) c (LN0 true s7T 2)
 have l4:=lSF2 s7d4 3 s7x3 (dH s7P 22 23 [0x11032107834234209a43b3]) c l3
 have l5:=lSF2 s7d5 6 s7x4 (dH s7P 30 37 [0x1b0010b110b11b0010105289a2b42725b55b6]) c l4
 exact lSr2 s7B l5
def s8T:=0xafeca000afeca0
def s8E:=[(0,4,5),(1,8,10),(2,1,5),(3,2,10),(4,0,16)]
theorem s8B:bOK s8T R5 s8E=true:=by decide +kernel
def s8Z:=[(3435973836,6,[0,2,3,4],false)]
def s8C:=uC [0]
def s8t:Tb:=(s8C.map (mC true s8Z),[],[[]],[5,7,10,11,13,14,15,16,17,18,19,21,23],[0,1,2,3,4,6,8,9,12,20,22,24,25,26,27,28,29,30,31])
def s8C1:=t16 s8t.cuts
def s8P:=[[0]]
def s8d6:=mD WD WP 6 6 [201300]
set_option maxHeartbeats 0 in
theorem s8L:Lw true R5 s8T 7:=by
 have z:∀ s∈s8Z,SP true R5 s8T s:=zS 2 s8B s7B s7L (zN)
 have tp:TP true R5 s8T s8t:=mTP2 z
 have c:=mDC2 s8B tp 1 524287 13 19 524288 (oL [0x200004000080001,0x40000800010000,0x8000100002000,281475513582592]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,127]) [32,128,1024,2048,8192,16384,32768,65536,131072,262144,524288,2097152,8388608] [1,2,4,8,16,64,256,512,4096,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648] s8C1
 have l6:=lSF2 s8d6 0 [] (dH s8P 2 5 [61377]) c (LN0 true s8T 5)
 exact lSr2 s8B l6
def s9T:=0x1818181818181818
def s9E:=[(0,2,3),(1,1,3),(2,0,4)]
theorem s9B:bOK s9T R3 s9E=true:=by decide +kernel
def s9t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[3,4],[0,1,2,5,6,7])
def s9C1:=t16 s9t.cuts
def s9P:=[[0,9,1,2,3,4,5,6,7,8,10,11,14,12,13]]
def s9d2:=mD WD WP 52 97 [0x8f281403f7e403fa4403fa540f7a340fd13014fab0b90fd131b9fac0b9d0f3e343f9f14fd1323b9f7bb6f60b6f17f3d04]
def s9x2:=t16 s9d2
def s9d3:=mD WD WP 44 71 [0x8031403f28b7f3103b7f55b6f02b6031f4e4d00314f3eb60f1cb9031d84f170314f3db6]
def s9x3:=t16 s9d3
def s9d4:=mD WD WP 4 4 [788]
set_option maxHeartbeats 0 in
theorem s9L:Lw true R3 s9T 5:=by
 have tp:TP true R3 s9T s9t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s9T s)
 have c:=mDC2 s9B tp 0 63 2 6 64 65 4095 [8,16] [1,2,4,32,64,128] s9C1
 have l2:=lSF2 s9d2 0 [] (dH s9P 0 0 []) c (LN0 true s9T 1)
 have l3:=lSF2 s9d3 15 s9x2 (dH s9P 18 23 [0x2345678911ab0b2b3b1b1]) c l2
 have l4:=lSF2 s9d4 12 s9x3 (dH s9P 12 13 [38780996754096]) c l3
 exact lSr2 s9B l4
def s10T:=0x6e6e6e6e6e6e6e6e
def s10E:=[(0,0,1),(1,0,2),(2,3,7)]
theorem s10B:bOK s10T R3 s10E=true:=by decide +kernel
def s10t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[1,2,3,5,6],[0,4,7])
def s10C1:=t16 s10t.cuts
def s10P:=[[0,1,2,3]]
def s10d1:=mD WD WP 6 10 [67231524916]
def s10x1:=t16 s10d1
def s10d2:=mD WD WP 12 22 [0xf02034d0b60f1cb9f170b9]
def s10x2:=t16 s10d2
def s10d3:=mD WD WP 4 4 [788]
set_option maxHeartbeats 0 in
theorem s10L:Lw true R3 s10T 4:=by
 have tp:TP true R3 s10T s10t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s10T s)
 have c:=mDC2 s10B tp 0 7 5 3 8 4681 32767 [2,4,8,32,64] [1,16,128] s10C1
 have l1:=lSF2 s10d1 0 [] (dH s10P 0 0 []) c (LN0 true s10T 0)
 have l2:=lSF2 s10d2 2 s10x1 (dH s10P 2 2 [1]) c l1
 have l3:=lSF2 s10d3 4 s10x2 (dH s10P 4 4 [291]) c l2
 exact lSr2 s10B l3
def s11T:=0x1bf81bf81bf81bf8
def s11E:=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem s11B:bOK s11T R4 s11E=true:=by decide +kernel
def s11Z:=[(43690,4,[1,2,3],false),(61455,5,[0,1,2],false),(42405,4,[0,1,3],false),(13107,4,[2,3,0],false),(21845,3,[2,3,1],false),(39321,5,[0,2,3],false),(65280,3,[2,1,0],true),(3855,3,[0,3,1],false),(52428,3,[0,2,3],false)]
def s11C:=uC [0,1,68161,2,3,4,5,65601,6,66625,7,33344,8,69185]
def s11t:Tb:=(s11C.map (mC true s11Z),[],[[]],[3,4,5,6,7,8,9,11,12],[0,1,2,10,13,14,15])
def s11C1:=t16 s11t.cuts
def s11P:=[[0,4,1,5,8,3,6,10,12,15,16,19,21,2,14,17],[18,20,7,9,11,13,22,23]]
def s11d4:=mD WD WP 43 69 [0xfd13303124f02032b24d0b6031fad2403fd1341b003f0e1f114f7d03124f1d03f0e14]
def s11x4:=t16 s11d4
def s11d5:=mD WD WP 44 66 [0xf0203124d0b6f04b6ddb6031d8b0f3d031b00312f114f1d0312403f0eb70312b24]
def s11x5:=t16 s11d5
def s11d6:=mD WD WP 5 5 [12580]
set_option maxHeartbeats 0 in
theorem s11L:Lw true R4 s11T 7:=by
 have z:∀ s∈s11Z,SP true R4 s11T s:=zS 1 s11B s5B s5L (zE 2 3 s11B s9B s9L (zE 0 2 s11B s1B s1L (zS 0 s11B s10B s10L (zS 0 s11B s6B s6L (zE 0 1 s11B s4B s4L (zS 8 s11B s0B s0L (zS 0 s11B s0B s0L (zS 2 s11B s6B s6L (zN)))))))))
 have tp:TP true R4 s11T s11t:=mTP2 z
 have c:=mDC2 s11B tp 14 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) [8,16,32,64,128,256,512,2048,4096] [1,2,4,1024,8192,16384,32768] s11C1
 have l4:=lSF2 s11d4 0 [] (dH s11P 6 7 [2142754]) c (LN0 true s11T 3)
 have l5:=lSF2 s11d5 8 s11x4 (dH s11P 189 83 [0x501366331100322b330e0509b75056510024520350e030ab83013663311322700300300303016312b4520030e0b91386050801e071718112442300371e0722b5,0x171181346030401e0414b0b2242b61130034172271e08811411b1ba30301817b0b12e59a305014182e5]) c l4
 have l6:=lSF2 s11d6 10 s11x5 (dH s11P 24 32 [0x1060b3090a0b401b51b01b61b1bbbc22]) c l5
 exact lSr2 s11B l6
def s12T:=0x3cfeac003cfeac0
def s12E:=[(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,0,16)]
theorem s12B:bOK s12T R5 s12E=true:=by decide +kernel
def s12Z:=[(2863311530,7,[1,2,3,4],false)]
def s12C:=uC [0]
def s12t:Tb:=(s12C.map (mC true s12Z),[],[[]],[6,7,9,11,13,14,15,16,17,18,19,22,23,24,25],[0,1,2,3,4,5,8,10,12,20,21,26,27,28,29,30,31])
def s12C1:=t16 s12t.cuts
def s12P:=[[0]]
def s12d7:=mD WD WP 6 6 [201300]
set_option maxHeartbeats 0 in
theorem s12L:Lw true R5 s12T 8:=by
 have z:∀ s∈s12Z,SP true R5 s12T s:=zS 1 s12B s11B s11L (zN)
 have tp:TP true R5 s12T s12t:=mTP2 z
 have c:=mDC2 s12B tp 1 131071 15 17 131072 (oL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) [64,128,512,2048,8192,16384,32768,65536,131072,262144,524288,4194304,8388608,16777216,33554432] [1,2,4,8,16,32,256,1024,4096,1048576,2097152,67108864,134217728,268435456,536870912,1073741824,2147483648] s12C1
 have l7:=lSF2 s12d7 0 [] (dH s12P 2 5 [61345]) c (LN0 true s12T 6)
 exact lSr2 s12B l7
def s13T:=0xaefcaefcaefcaefc
def s13E:=[(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem s13B:bOK s13T R4 s13E=true:=by decide +kernel
def s13Z:=[(21845,3,[1,2,3],false),(13107,3,[0,2,3],false)]
def s13C:=uC [0,1]
def s13t:Tb:=(s13C.map (mC true s13Z),[],[[]],[2,3,4,5,6,7,9,10,11,13,15],[0,1,8,12,14])
def s13C1:=t16 s13t.cuts
def s13P:=[[0,2,3,1]]
def s13d3:=mD WD WP 9 13 [0xf61312401d8b7]
def s13x3:=t16 s13d3
def s13d4:=mD WD WP 5 5 [12580]
set_option maxHeartbeats 0 in
theorem s13L:Lw true R4 s13T 5:=by
 have z:∀ s∈s13Z,SP true R4 s13T s:=zS 0 s13B s6B s6L (zS 0 s13B s0B s0L (zN))
 have tp:TP true R4 s13T s13t:=mTP2 z
 have c:=mDC2 s13B tp 2 31 11 5 32 0x4210842108421 0x7fffffffffffff [4,8,16,32,64,128,512,1024,2048,8192,32768] [1,2,256,4096,16384] s13C1
 have l3:=lSF2 s13d3 0 [] (dH s13P 0 0 []) c (LN0 true s13T 2)
 have l4:=lSF2 s13d4 2 s13x3 (dH s13P 4 4 [291]) c l3
 exact lSr2 s13B l4
def s14T:=0x3dfffd803dfffd8
def s14E:=[(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,0,16)]
theorem s14B:bOK s14T R5 s14E=true:=by decide +kernel
def s14Z:=[(4278190335,7,[0,1,2,3],false),(286331153,5,[2,3,4],false),(255,3,[1,2,0],false),(168430090,5,[1,3,4],false),(3342387,3,[4,2,0],false),(2863267840,3,[3,2,1],true),(16711935,5,[1,4,2,0],false),(202116108,4,[0,3,4],false),(808464432,3,[4,0,3],true),(4042264335,6,[1,0,3,2],false)]
def s14C:=uC [105481344,67137,98880,2,105450112,3,33347,4,103383680,5,66115,67139,6,68161,33345,66113,37446,7,8,33857,33859,110168704,65601,66625,67649,67651,69185,103488,68675,69187,1,99392,68160,100928,0,102976,9,104000,68163]
def s14t:Tb:=(s14C.map (mC true s14Z),[],[[]],[3,4,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,22,23,24,25],[0,1,2,5,21,26,27,28,29,30,31])
def s14C1:=t16 s14t.cuts
def s14P:=[[5,3,1,17,9,2,12,0,30,7,6,15,18,16,11,14],[13,34,25,40,39,10,45,24,41,42,44,46,47,36,43,48],[27,29,49,26,35,62,4,19,20,21,22,50,51,52,53,32],[54,33,57,59,60,66,67,71,38,8,23,28,31,55,56,58],[61,63,64,65,68,69,70,37,72,73]]
def s14d4:=mD WD WP 6 12 [0xfd135fae1254]
def s14x4:=t16 s14d4
def s14d5:=mD WD WP 65 102 [0xfaf312f1654dd3125fb04c4dd31254ddf1eb9faeb9c403d8b703d8ba2c24f1e03d8254f7c0315f1240312fd13654fd13703129]
def s14x5:=t16 s14d5
def s14d6:=mD WD WP 234 80 [0x312f16f1154312f165f804fb1312f1654312f165f124dd312b254dd3125c24ddf1331254dd3125f12403d82b25403d825c24f7c031254031fd138b0fd139031b,0x31d8bab0031d825f1240312f119fd13a03125403fd13bb7031ba25f804faf031254f13032b290312b25f1240312bcb25403125fb04c40312b254c40312a031,0xfd13cb0031ba25c24031ba2a031fd13d259f1e031b0f1e031254f13031ba240312c954fd13e03129]
def s14x6:=t16 s14d6
def s14d7:=mD WD WP 80 103 [0x312f1654dd312b0031d8b70312f119f1d0312903125f804fb10312540312b29cd0312903125c24f13031254031bab003125f124]
def s14x7:=t16 s14d7
def s14d8:=mD WD WP 6 6 [201300]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14L:Lw true R5 s14T 9:=by
 have z:∀ s∈s14Z,SP true R5 s14T s:=zE 3 4 s14B s3B s3L (zS 0 s14B s4B s4L (zS 0 s14B s0B s0L (zS 1 s14B s4B s4L (zS 0 s14B s6B s6L (zS 17 s14B s0B s0L (zS 0 s14B s13B s13L (zS 2 s14B s5B s5L (zS 4 s14B s0B s0L (zE 2 4 s14B s7B s7L (zN))))))))))
 have tp:TP true R5 s14T s14t:=mTP2 z
 have c:=mDC2 s14B tp 39 2047 21 11 2048 (oL [0x80100200400801,0x4008010020040,72092795598278658,1100048760960]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffffff]) [8,16,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,1048576,4194304,8388608,16777216,33554432] [1,2,4,32,2097152,67108864,134217728,268435456,536870912,1073741824,2147483648] s14C1
 have l4:=lSF2 s14d4 0 [] (dH s14P 0 0 []) c (LN0 true s14T 3)
 have l5:=lSF2 s14d5 1 s14x4 (dH s14P 12 15 [0x7e12b95711cb720]) c l4
 have l6:=lSF2 s14d6 11 s14x5 (dH s14P 701 86 [0xaa2121aa1e10a0a2e19dea0225495442121e0040ba22545b9404022141b310115e0116155b32211b3b32121221b54424211401145e445525e0b40e02020b402b,0x42b40101e200671b8bd700b0b02b02b0b002b02b0010121b271b87be00721c32e412e3101171e401e045b5170212b5211b801e067e300b400b40e13b42b42331,0x3126221e000b1bf00b000b00e13b02b02331312b0221bbcbb1c000cc220cd002200202213a7445cdcc3e1c1cecf3cf32021e02021e03112120121131e1571121,0x12002200202217c4454e0df43434cebcb70232b10bb13c71b54b101c11414412195924272002295571203907225949919914399c832021e02527113113102572,0x1e031142c84200225720330447225b9c83311441131e5651e100101e1b11e05454071e04b174b82020b1b124231e1b27c54e0615b14b12002234204557117005,0x4e0bdbff0014b114c52021e0232119150711b111571e20b01c57b2e1bbb7001177b2c6b2b20b0b27c57470b2514e0200223320571447c60e0b25c6bec0c6b1b1,0x11b24b241e0b21557115571b7b71e301e2662020b1b123231e3507050072100112e03121415712571441e5]) c l5
 have l7:=lSF2 s14d7 35 s14x6 (dH s14P 813 104 [0xe16b9860e38b88bd0ea806be550e052e2820e128282820282628280c3060bf0bb6c06f01202202200200223800220e12002802020220220e223328323232e00,0xc10e2c40e0363e0c7363d03e0d133d2d3d4d42e2a2a2ab928a22a022a02a2a23323a2262296966283233a3a9a033a093a3a32e09d59d69b6339f02352266001,0x2628963106316602e0161b6151f032822322323266261282123232296226232116611331e22e242424b8284242422402240232ba2323228223e2ba3ba3ba443,0xba0434033d744d63643453f042e2b3010223e0103313b30161b615162e1822322b32b32b3bd2812b321232b3233281223322813b3113b31e20e9c30020e020e5,0xc10e063b46b4233b4233b43b430e360060e2d80e06d96c9f05b6b1caf06f07b15120e110062812931692060100161b6151f080e510e06110010e119911391100,0x60e01001e20e9bf0e320e020e1c40e0b03b03b0443b024342330e7c200c2dadb44c9c9f0964ca45f0af0b0e0220e1102c228223313220c20161b615161002e20,0x2002002bb1202120202321232110d8001100c20e01dc11f0c19bcbc9bcb7bcb712606062681016e111b7bc19d29b71293921619911d791106f0d601616611da,0xdbb71dc5e316b65e1b54b54b54b5414beb5c01144112404210b5d3b5dd1d5b511441124342131d9dd11441104ca401f0e16b65e7]) c l6
 have l8:=lSF2 s14d8 13 s14x7 (dH s14P 39 55 [0x8080e280b98b8080800bd808be8c38bf8bb0c00c10c40c7d0d1b6b6]) c l7
 exact lSr2 s14B l8
def s15T:=0x6a6a6a6a6a6a6a6a
def s15E:=[(0,0,1),(1,4,6),(2,2,6)]
theorem s15B:bOK s15T R3 s15E=true:=by decide +kernel
def s15t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[1,3,5,6],[0,2,4,7])
def s15C1:=t16 s15t.cuts
def s15P:=[[0,1,2,3,4]]
def s15d1:=mD WD WP 3 5 [61892]
def s15x1:=t16 s15d1
def s15d2:=mD WD WP 19 29 [0xf1c340f1c140f1c4f17034f3d014]
def s15x2:=t16 s15d2
def s15d3:=mD WD WP 4 4 [788]
set_option maxHeartbeats 0 in
theorem s15L:Lw true R3 s15T 4:=by
 have tp:TP true R3 s15T s15t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s15T s)
 have c:=mDC2 s15B tp 0 15 4 4 16 4369 65535 [2,8,32,64] [1,4,16,128] s15C1
 have l1:=lSF2 s15d1 0 [] (dH s15P 0 0 []) c (LN0 true s15T 0)
 have l2:=lSF2 s15d2 1 s15x1 (dH s15P 2 2 [0]) c l1
 have l3:=lSF2 s15d3 5 s15x2 (dH s15P 5 5 [4660]) c l2
 exact lSr2 s15B l3
def s16T:=0xbcbcbcbcbcbcbcbc
def s16E:=[(0,6,7),(1,0,2),(2,0,4)]
theorem s16B:bOK s16T R3 s16E=true:=by decide +kernel
def s16t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[2,3,4,5,7],[0,1,6])
def s16C1:=t16 s16t.cuts
def s16P:=[[0,1,2,3]]
def s16d1:=mD WD WP 6 12 [0xfd13f34fab14]
def s16x1:=t16 s16d1
def s16d2:=mD WD WP 10 19 [0x8314f55b6f02b6f3eb6]
def s16x2:=t16 s16d2
def s16d3:=mD WD WP 4 4 [788]
set_option maxHeartbeats 0 in
theorem s16L:Lw true R3 s16T 4:=by
 have tp:TP true R3 s16T s16t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s16T s)
 have c:=mDC2 s16B tp 0 7 5 3 8 4681 32767 [4,8,16,32,128] [1,2,64] s16C1
 have l1:=lSF2 s16d1 0 [] (dH s16P 0 0 []) c (LN0 true s16T 0)
 have l2:=lSF2 s16d2 2 s16x1 (dH s16P 2 2 [1]) c l1
 have l3:=lSF2 s16d3 4 s16x2 (dH s16P 4 4 [291]) c l2
 exact lSr2 s16B l3
def s17T:=0x1e1e1e1e1e1e1e1e
def s17E:=[(0,0,1),(1,0,2),(2,0,4)]
theorem s17B:bOK s17T R3 s17E=true:=by decide +kernel
def s17t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[1,2,3,4],[0,5,6,7])
def s17C1:=t16 s17t.cuts
def s17P:=[[0,1,2,3,4]]
def s17d1:=mD WD WP 3 5 [993300]
def s17x1:=t16 s17d1
def s17d2:=mD WD WP 13 23 [0xf28143b6b6f313b6f550b9]
def s17x2:=t16 s17d2
def s17d3:=mD WD WP 4 4 [788]
set_option maxHeartbeats 0 in
theorem s17L:Lw true R3 s17T 4:=by
 have tp:TP true R3 s17T s17t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s17T s)
 have c:=mDC2 s17B tp 0 15 4 4 16 4369 65535 [2,4,8,16] [1,32,64,128] s17C1
 have l1:=lSF2 s17d1 0 [] (dH s17P 0 0 []) c (LN0 true s17T 0)
 have l2:=lSF2 s17d2 1 s17x1 (dH s17P 2 2 [0]) c l1
 have l3:=lSF2 s17d3 5 s17x2 (dH s17P 5 5 [4660]) c l2
 exact lSr2 s17B l3
def s18T:=0x1bec1bec1bec1bec
def s18E:=[(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
theorem s18B:bOK s18T R4 s18E=true:=by decide +kernel
def s18Z:=[(13107,4,[3,0,2],false),(3855,4,[0,1,3],false),(61680,4,[0,1,3],false),(43690,4,[1,2,3],false),(39321,4,[0,3,2],false),(65280,3,[2,1,0],true)]
def s18C:=uC [67648,68672,1,33858,3,2,65601,66115,4,5,0]
def s18t:Tb:=(s18C.map (mC true s18Z),[],[[]],[2,3,5,6,7,8,9,11,12],[0,1,4,10,13,14,15])
def s18C1:=t16 s18t.cuts
def s18P:=[[4,0,2,3,9,1,5,7,8,11,6,12,13,14,10,15],[16,17,18,19,20,21,22,23,24,25]]
def s18d2:=mD WD WP 4 10 [0xf04fd14024]
def s18x2:=t16 s18d2
def s18d3:=mD WD WP 16 39 [0xf02f04fb224fb3f02f04b7f02fb43b7fb5f02b9]
def s18x3:=t16 s18d3
def s18d4:=mD WD WP 67 122 [0x3fd141124d0f313b0f31f0431b7f02f043b0f02032f114f1df020324d0032f114d0f1d0324f040fb21b003b90b9fb3f040b903fd142b7fb403b7fb5b6]
def s18x4:=t16 s18d4
def s18d5:=mD WD WP 31 47 [0xf3103124f0203b0d0b6f04031b7ddb60312f114f1d03124]
def s18x5:=t16 s18d5
def s18d6:=mD WD WP 5 5 [12580]
set_option maxHeartbeats 0 in
theorem s18L:Lw true R4 s18T 7:=by
 have z:∀ s∈s18Z,SP true R4 s18T s:=zS 0 s18B s15B s15L (zS 0 s18B s16B s16L (zS 4 s18B s17B s17L (zS 1 s18B s5B s5L (zE 0 1 s18B s10B s10L (zS 8 s18B s0B s0L (zN))))))
 have tp:TP true R4 s18T s18t:=mTP2 z
 have c:=mDC2 s18B tp 11 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) [4,8,32,64,128,256,512,2048,4096] [1,2,16,1024,8192,16384,32768] s18C1
 have l2:=lSF2 s18d2 0 [] (dH s18P 0 0 []) c (LN0 true s18T 1)
 have l3:=lSF2 s18d3 1 s18x2 (dH s18P 2 2 [25]) c l2
 have l4:=lSF2 s18d4 4 s18x3 (dH s18P 32 40 [0x523505163ae119b011001b100b27197e0b07b1b2]) c l3
 have l5:=lSF2 s18d5 15 s18x4 (dH s18P 144 49 [0x11002332848910010303b0b1022012e012e21100110b20e11b41b52e05635363650e0b050e15b65b7401b8b9ba8bb1b323320e0b10ab20e140401bc8123320e1,0x40e077b4b6bd0801414b34232311800be44233211b5b71414]) c l4
 have l6:=lSF2 s18d6 7 s18x5 (dH s18P 26 35 [0xb30902b006b12b20b402662b3b5b3b62626]) c l5
 exact lSr2 s18B l6
def s19T:=0x1bfc1bfc1bfc1bfc
def s19E:=[(0,10,11),(1,0,2),(2,0,4),(3,0,8)]
theorem s19B:bOK s19T R4 s19E=true:=by decide +kernel
def s19Z:=[(21845,4,[2,1,3],false),(43690,4,[1,2,3],false),(3855,4,[0,1,3],false),(13107,4,[2,3,0],false),(65280,3,[2,1,0],true),(52275,4,[0,2,1],false)]
def s19C:=uC [0,1,2,3,36931,65602,4,38467,67138,33345,2624,5,66113,66112]
def s19t:Tb:=(s19C.map (mC true s19Z),[],[[]],[2,3,4,5,6,7,8,9,11,12],[0,1,10,13,14,15])
def s19C1:=t16 s19t.cuts
def s19P:=[[0,1,2,3,6,14,15,4,5,16,7,17,18,19,11,8],[20,22,23,9,10,21,24,12,25,26,13,27,28]]
def s19d3:=mD WD WP 7 16 [0xfd1433124fd144b6]
def s19x3:=t16 s19d3
def s19d4:=mD WD WP 63 113 [0xf0431d824f1df0431b0cdb6f6131d8b0f1df6131b0cdb6f7b31d8b0f60b6f1d0b9cd03b7031fd145b0f7d031b0031fa1b0fa2031b003fa3b7]
def s19x4:=t16 s19d4
def s19d5:=mD WD WP 36 49 [0xf043124f61b6031d8b70312f114f1d031240312b24cd03124]
def s19x5:=t16 s19d5
def s19d6:=mD WD WP 5 5 [12580]
set_option maxHeartbeats 0 in
theorem s19L:Lw true R4 s19T 7:=by
 have z:∀ s∈s19Z,SP true R4 s19T s:=zS 0 s19B s5B s5L (zS 1 s19B s5B s5L (zS 0 s19B s16B s16L (zS 0 s19B s10B s10L (zS 8 s19B s0B s0L (zE 1 3 s19B s2B s2L (zN))))))
 have tp:TP true R4 s19T s19t:=mTP2 z
 have c:=mDC2 s19B tp 14 63 10 6 64 0x41041041041041 0xfffffffffffffff [4,8,16,32,64,128,256,512,2048,4096] [1,2,1024,8192,16384,32768] s19C1
 have l3:=lSF2 s19d3 0 [] (dH s19P 0 0 []) c (LN0 true s19T 2)
 have l4:=lSF2 s19d4 2 s19x3 (dH s19P 10 10 [21844992769]) c l3
 have l5:=lSF2 s19d5 15 s19x4 (dH s19P 145 50 [0xe917578747684891e70e0ab0ab4a44b1b444b2b832b90b50101ba15b02232e03b6232b7bb44b3bc344040101413e0434242bd330110432beb32336b1b633433,0x2bf4404010141343c02e04242201103c1b3342e09b2b722422]) c l4
 have l6:=lSF2 s19d6 7 s19x5 (dH s19P 26 30 [0x101010105101629323b03b12b22b5]) c l5
 exact lSr2 s19B l6
def s20T:=0x3cffaf003cffaf0
def s20E:=[(0,8,9),(1,20,22),(2,0,4),(3,1,9),(4,0,16)]
theorem s20B:bOK s20T R5 s20E=true:=by decide +kernel
def s20Z:=[(2576980377,7,[0,2,3,4],false),(168430090,4,[3,4,1],false),(2863311530,7,[1,2,3,4],false)]
def s20C:=uC [0,1,2]
def s20t:Tb:=(s20C.map (mC true s20Z),[],[[]],[4,5,6,7,9,11,12,13,14,15,16,17,18,19,22,23,24,25],[0,1,2,3,8,10,20,21,26,27,28,29,30,31])
def s20C1:=t16 s20t.cuts
def s20P:=[[2,1,0]]
def s20d7:=mD WD WP 6 6 [201300]
set_option maxHeartbeats 0 in
theorem s20L:Lw true R5 s20T 8:=by
 have z:∀ s∈s20Z,SP true R5 s20T s:=zE 0 1 s20B s18B s18L (zS 1 s20B s10B s10L (zS 1 s20B s19B s19L (zN)))
 have tp:TP true R5 s20T s20t:=mTP2 z
 have c:=mDC2 s20B tp 3 16383 18 14 16384 (oL [72061992352890881,4503874522055680,281492157628480,0x400100040010004]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) [16,32,64,128,512,2048,4096,8192,16384,32768,65536,131072,262144,524288,4194304,8388608,16777216,33554432] [1,2,4,8,256,1024,1048576,2097152,67108864,134217728,268435456,536870912,1073741824,2147483648] s20C1
 have l7:=lSF2 s20d7 0 [] (dH s20P 34 38 [0x2e1110101001010010e0110010e710101010e2]) c (LN0 true s20T 6)
 exact lSr2 s20B l7
def s21T:=0x9898989898989898
def s21E:=[(0,2,3),(1,1,3),(2,0,4)]
theorem s21B:bOK s21T R3 s21E=true:=by decide +kernel
def s21t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[3,4,7],[0,1,2,5,6])
def s21C1:=t16 s21t.cuts
def s21P:=[[0,1,2,3]]
def s21d1:=mD WD WP 6 10 [0xfac04f6034]
def s21x1:=t16 s21d1
def s21d2:=mD WD WP 16 23 [0x3f4e4f3e03403d84f3d034]
def s21x2:=t16 s21d2
def s21d3:=mD WD WP 4 4 [788]
set_option maxHeartbeats 0 in
theorem s21L:Lw true R3 s21T 4:=by
 have tp:TP true R3 s21T s21t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s21T s)
 have c:=mDC2 s21B tp 0 31 3 5 32 1057 32767 [8,16,128] [1,2,4,32,64] s21C1
 have l1:=lSF2 s21d1 0 [] (dH s21P 0 0 []) c (LN0 true s21T 0)
 have l2:=lSF2 s21d2 2 s21x1 (dH s21P 2 2 [1]) c l1
 have l3:=lSF2 s21d3 4 s21x2 (dH s21P 4 4 [291]) c l2
 exact lSr2 s21B l3
def s22T:=0xaeff0c00aeff0c
def s22E:=[(0,16,17),(1,0,2),(2,2,6),(3,0,8),(4,1,17)]
theorem s22B:bOK s22T R5 s22E=true:=by decide +kernel
def s22Z:=[(2290649224,4,[3,4,2],true)]
def s22C:=uC [0]
def s22t:Tb:=(s22C.map (mC true s22Z),[],[[]],[2,3,8,9,10,11,12,13,14,15,17,18,19,21,23],[0,1,4,5,6,7,16,20,22,24,25,26,27,28,29,30,31])
def s22C1:=t16 s22t.cuts
def s22P:=[[0]]
def s22d5:=mD WD WP 6 6 [201300]
set_option maxHeartbeats 0 in
theorem s22L:Lw true R5 s22T 6:=by
 have z:∀ s∈s22Z,SP true R5 s22T s:=zS 3 s22B s21B s21L (zN)
 have tp:TP true R5 s22T s22t:=mTP2 z
 have c:=mDC2 s22B tp 1 131071 15 17 131072 (oL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) [4,8,256,512,1024,2048,4096,8192,16384,32768,131072,262144,524288,2097152,8388608] [1,2,16,32,64,128,65536,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648] s22C1
 have l5:=lSF2 s22d5 0 [] (dH s22P 2 3 [234]) c (LN0 true s22T 4)
 exact lSr2 s22B l5
def s23T:=0x7e207e207e207e2
def s23E:=[(0,0,1),(1,1,3),(2,2,6),(3,0,8)]
theorem s23B:bOK s23T R4 s23E=true:=by decide +kernel
def s23Z:=[(21845,4,[1,3,2],false),(52428,4,[2,0,3],false),(43690,3,[3,1,2],true),(39321,5,[0,2,3],false),(43605,5,[1,2,0],false),(3855,3,[3,0,1],false),(255,3,[2,0,1],false),(50115,4,[0,1,3],false),(13107,3,[0,3,2],false)]
def s23C:=uC [0,1,2625,2,3,4,5,65600,6,7,33859,8,68676]
def s23t:Tb:=(s23C.map (mC true s23Z),[],[[]],[1,5,6,7,8,9,10],[0,2,3,4,11,12,13,14,15])
def s23C1:=t16 s23t.cuts
def s23P:=[[1,0,6,3,8,11,4,13,14,5,15,16,19,9,21,22],[17,18,20,23,26,2,7,10,24,25,12]]
def s23d3:=mD WD WP 10 16 [0xcbfb6034cd03f7f4]
def s23x3:=t16 s23d3
def s23d4:=mD WD WP 77 126 [0xfd146031240312fd147403f0e1f164cb03b7fb6031240312fd1484cd0f1c3240312f7f4f1703f0e24f17cd03b0031fd149b0031fd14ab0fd14b01b00312b24]
def s23x4:=t16 s23d4
def s23d5:=mD WD WP 50 77 [0x31f4e24f3e031b00312f1640f1c3124f170b90faab9fd14c0b903f0eb70312b24cb03124cdb6]
def s23x5:=t16 s23d5
def s23d6:=mD WD WP 5 5 [12580]
set_option maxHeartbeats 0 in
theorem s23L:Lw true R4 s23T 7:=by
 have z:∀ s∈s23Z,SP true R4 s23T s:=zS 0 s23B s2B s2L (zS 2 s23B s1B s1L (zS 1 s23B s0B s0L (zE 0 1 s23B s9B s9L (zE 0 3 s23B s9B s9L (zS 0 s23B s6B s6L (zS 0 s23B s0B s0L (zE 1 2 s23B s5B s5L (zS 0 s23B s6B s6L (zN)))))))))
 have tp:TP true R4 s23T s23t:=mTP2 z
 have c:=mDC2 s23B tp 13 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) [2,32,64,128,256,512,1024] [1,4,8,16,2048,4096,8192,16384,32768] s23C1
 have l3:=lSF2 s23d3 0 [] (dH s23P 0 0 []) c (LN0 true s23T 2)
 have l4:=lSF2 s23d4 2 s23x3 (dH s23P 10 11 [1198682279432]) c l3
 have l5:=lSF2 s23d5 14 s23x4 (dH s23P 211 119 [0xba1e13133163603030119373313006113839131e0331e13136030ab0233b51e03261213bb020e02b62400202b1133120e04b7b240bc20e15b3b41313402b8420,0xe14015363511402bdb2200500540e013291213a4202052be02b32e042422131350b202424e022133120052e0b9b0bf2e04133140054b922b1b42424]) c l4
 have l6:=lSF2 s23d6 11 s23x5 (dH s23P 24 32 [0x101617181a19b00b50b60b10b7b3b4b8]) c l5
 exact lSr2 s23B l6
def s24T:=0x3ffe0c003ffe0c
def s24E:=[(0,8,9),(1,0,2),(2,2,6),(3,1,9),(4,0,16)]
theorem s24B:bOK s24T R5 s24E=true:=by decide +kernel
def s24Z:=[(1431655765,7,[1,2,3,4],false)]
def s24C:=uC [0]
def s24t:Tb:=(s24C.map (mC true s24Z),[],[[]],[2,3,9,10,11,12,13,14,15,16,17,18,19,20,21],[0,1,4,5,6,7,8,22,23,24,25,26,27,28,29,30,31])
def s24C1:=t16 s24t.cuts
def s24P:=[[0]]
def s24d7:=mD WD WP 6 6 [201300]
set_option maxHeartbeats 0 in
theorem s24L:Lw true R5 s24T 8:=by
 have z:∀ s∈s24Z,SP true R5 s24T s:=zS 0 s24B s23B s23L (zN)
 have tp:TP true R5 s24T s24t:=mTP2 z
 have c:=mDC2 s24B tp 1 131071 15 17 131072 (oL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) [4,8,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,1048576,2097152] [1,2,16,32,64,128,256,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648] s24C1
 have l7:=lSF2 s24d7 0 [] (dH s24P 2 5 [61409]) c (LN0 true s24T 6)
 exact lSr2 s24B l7
def rT:=0x550f555fff88f8f8
def rE:=[(0,2,3),(1,1,3),(2,0,4),(3,16,24),(4,4,20),(5,0,32)]
theorem rB:bOK rT R6 rE=true:=by decide +kernel
def rZ:=[(1145324612,3,[3,2,4],false),(0x2222222222222222,7,[4,3,2,5],false),(0x3333000000000000,3,[0,2,3],true),(876173328588,5,[0,2,5],false),(0xc0c00000c0c0000,5,[0,3,5],false),(0xf0f0f0f00f0f0f0f,7,[3,1,4,0,2],false),(0xf0f00f0ff0f00f0f,8,[1,3,2,0,5],false),(0xaa000000aa0000,3,[1,5,2],false),(0x44004400440044,3,[5,2,4],false),(0x202020202020202,4,[4,5,3],false),(0xf0000000f00,4,[1,5,0],false),(0xc0c00000c0c00000,3,[3,0,5],false),(0xc000c000c000c00,4,[4,0,5],false),(56075093029632,3,[2,5,0],false),(0x1111111111111111,5,[3,5,2,4],false),(0xcccccccccccccccc,9,[4,3,2,0,5],false),(572662306,3,[3,2,4],false),(219043332147,4,[2,5,0],false),(730144440490,4,[1,2,5],false),(0xffff00000000ffff,8,[1,3,2,0,4],false),(0xc000c000c000c0,3,[5,4,0],true),(0x300030003000300,3,[4,5,0],false),(0x303000003030000,4,[3,5,0],false),(0xa0a00000a0a0000,4,[1,3,5],false),(0xa0a00000a0a,3,[1,5,3],false),(0xff00ff0000ff00ff,6,[1,2,4,3,0],false),(0xaa55aa55aa55aa55,8,[1,2,4,0,5],false)]
def rC:=uC [0,9998465,8426113,138938497,139462785,2,67175043,77078145,67175044,66627,145266821,105450113,145234054,69188,7,8,65603,65604,143485049030,0xaea168601906,9,32835,34111620,33348,4170,100929,101441,98881,104001,102977,3649,66115,68163,11,9474689,109089409,142119553,66116,69187,12,13,139036801,137894529,76121217,99918,37454,105913985,3657,105389697,67139,218544871631,142309202127,109579905,16,32836,38981,2134657,149790659265,139991174,4169,185360455878,17,18,148214651585,137299,178786439873,109126881985,137286,20,138310,3762852545,33866,4,134213,132166,67651,10,67652,0x8e8082a8150f,37441,38410895,38465,66113,5697,172628623,173677199,2113,2625,101953,99905,99393,14,78256271,12195983,38410383,139073679,140122255,136976527,106496641,137990785,42571393,9016961,140085889,21,76123777,6227,22,103846529,76123265,67140,23,68675,137979534543,101191297,12426287311,98382,138025107,140134455503,142282987727,42539649,142086785,137285,140122246,37444,141035649,136321665,139074703,78257295,142309203151,142309727439,143349390543,143349914831,140123270,4756097,3707521,144741007,109614721,3674753,137892481,140117126,140120719,10065537,104335489,109579393,76025473,3710081,9013377,10061953,136972431,139034753,132179,136846465,5,3,112858758,131141,68676,24,25,1,137807,137295,144776335,145300623,145824911,146349199,145267855,146316431,100417,98369,112859279,11147407,3137,38411407,38935695,140123279,136783,134735,174101135,138973839,145789583,26,136774,174199439,112858767,12195471,174197391,112856719,72783,40015,138319,37455,135759,133711,15]
def rt:Tb:=(rC.map (mC true rZ),[],[[]],[3,4,5,6,7,11,12,13,14,15,19,23,24,25,26,27,28,29,30,31,32,33,34,35,36,38,40,42,44,46,48,49,50,51,56,58,60,62],[0,1,2,8,9,10,16,17,18,20,21,22,37,39,41,43,45,47,52,53,54,55,57,59,61,63])
def rC1:=t16 rt.cuts
def rP:=[[0,5,9,13,20,39,1,24,14,72,15,33,61,17,6,25],[32,2,153,16,8,3,76,62,11,91,38,40,29,7,28,53],[27,30,4,31,68,159,79,41,34,26,43,12,152,110,45,75],[88,21,42,90,36,47,71,67,44,126,89,35,37,82,64,160],[55,111,92,101,195,23,203,196,206,54,83,205,208,210,211,212],[213,214,215,217,224,59,86,216,218,225,372,406,197,200,202,204],[207,209,49,283,298,77,10,198,199,201,220,226,227,249,278,320],[321,375,403,405,98,222,223,228,238,240,241,245,247,248,263,265],[273,276,277,287,299,300,304,307,316,319,322,323,324,325,333,339],[340,345,346,347,349,352,353,356,360,363,364,371,373,374,379,387],[404,407,408,411,417,102,221,230,232,234,237,254,255,257,258,264],[269,275,279,280,282,286,297,301,311,315,317,318,326,331,334,335],[338,342,343,344,354,358,361,56,368,369,57,378,386,390,398,399],[409,412,413,73,415,416,420,421,81,446,181,18,219,236,242,244],[251,252,256,259,260,48,267,268,272,274,281,285,288,290,293,296],[302,303,306,310,313,327,329,330,336,337,341,348,350,351,355,357],[359,362,370,376,382,392,393,395,397,402,410]]
def rd3:=mD WD WP 10 17 [0xb172f624f0772f0f4]
def rx3:=t16 rd3
def rd4:=mD WD WP 209 79 [0xb80c0c2c74dc81f4f64872f4fb54be7f1f254b1bbf07724bbbe7f1fb0b1bbfb77b0bbbef50b78f232bcb54d9be12547dfb25b54f1887b2547f63b25b54f1987b,0x2b0be712bc4be7d3254b187f1424712f6264b1fb87254b1f077ba2471d2df64bf872f0f4bfb172df4be7c5d324f24712f324712f64f654be7f56254f24be7f56,0x24f24fb9be7b0712fba54be72c9b0fbbb6fbc712b0f0a1df56402c05f814b102f6264f0702f0fb0]
def rx4:=t16 rd4
def rd5_0:=mD WD WP 395 58 [0xdc12ce6c74d1bb7129bb712c7c34f337126c74d9125b0d172b259712bc69712f1059712f29b072c9569f3472b7c171ba59f3512569b8c171597f362b0cf12bc6,0xb0c4cf12b0cccf1259cf1ba569b8cf1b7b80b2c2b002c05c2902b256f814bf02c05c7402b25fd14d901bac059b801b7012bcc09cc012bc9c4012c0901f142690,0x1bad2b0f661d25b0b8f51016f674fd14e02fbd5c74be71d7254d9812564f1adc8b2b0872b25b5487f00b7be712f005487f5725b54dc81b2ce64dc87b25b54dcb,0xe71254d9812ce64872b2ceb548712f4f64be712ce4b187f1f254b1bb872c24bbf0771264bb871d29bb8712f064bfb1bb8724bbbe71254f05bb87164b1bb87f1f,0x24bbfb771264bb871f829b1bb8f507248f8371264d9bb8b7bb872b2b54]
def rd5_1:=mD WD WP 387 30 [0xbb8712f2a4cbbb872b54bb8f681264bbbe71248f232b25b548f2312bc64c48f23129d982b25b54d9812bc64c4d98129fbeb6fbfb6d98125b54b1d981254b887b,0x2c264f0772b259872b25f0648712bcb5487bab259b887b787f0bb7de87b7872bcb29c4872b0872da598f682b2564be712b254b18712bc471dfb25648f351b787,0x12fc0987fc1129712fc254872f525b54cdbe71254fc3b9b1f6987b7b1be725c24b187c529b187d3254b8b1872c24871f14264b1f077254f0771ba264b187f252,0x54871bad264b1f2b87254bfb1beb7bfb187ba24bf712df64be7125b5487c5129872d459712f58b0f0c87129712df59872c9b0f18871254712f635b54f1987129,0xbe7125c34cabe71254c8b6be712d49]
def rd5_2:=mD WD WP 401 76 [0xbe7f261254be712d64be7c51254be7c5124be7125f324be712f6454fc4be7129be712f654f24be71254f24be7124be71ba254b8be71b08712d4d64b187c5d324,0x8712f0f54b1712df9b1872c99b187f1529c171df564872c95f374f53872c954f3887129871f3fb0c18f351564b8c1871c64fc582da564f0a812bc9c4f0a8129c,0xcf0a812548cf2bc6b54f0a81ba564b8f0a81b0cf1dfb0b880c0c2b0f0702c0598db12bc90dfb256b54f1880b25640f63b256b54f1980b2b0802bcc098f392b25,0x9be012bc64ccbe0125401dfc0564012bcf8498f3912bc9c4012f849be0d3259b180f1429012f629b1fb8025b0b1f070ba2901d2df9fc681d25b0bf802f0f9bfb,0x102df9be0c5d329f240126f324012f64f6564be0f56259f24be0f5629f24fb9be0b0012fba59]
def rd5_3:=mD WD WP 227 99 [0xbe02c9564fbbb6fbc012b0bb03d7f829f8303d729031f00f4f9dc031b07032f4fb54f23032bc9f18703b254f19703b2b54b1703f14240312fd14f640f25312f0,0x84031d2f59647031d2f084f2bf0173254bf7032f0f4032bcf20b54b803f20c264032f205f064b4cf32bcb54b4f1803b254b4f1903b2b54b4b103f1424b4bf032,0xf0f4b3b80c0c264b3f180b259b3f190b26b54b302bcc09b3b10f14264b3bf02f0f9f1bb80c0c29f5a032bcb54f1b02bcc09]
def rd5:=((rd5_0++rd5_1)++(rd5_2++rd5_3))
def rx5:=t16 rd5
def rd6_0:=mD WD WP 363 3 [0x71d7256c74f1a71b7712f00b0dc712b0712ce9bb7125b0bb71297f0e125b0712b2b0cb712b0cdb67f2cb9f137b97f03125ad17b971ba2569b871b77125c7c34c,0x17125c74712f09b0c8712b0012f4069f33012b001256fd1504fd151012564cf12b256c74cf12b002b25c2b0bf02b25902b256c7b54d102b256c7402b256c7f32,0x4fc702b256c7401bab7b801b7012bcb29012bc9c4012b2b0c40129012c0b259012c09cc012b2b0cc0129cb0256c7b54cb0256c7f324b8012c26c74f1e0125901,0x2d2b001b701f41b701256f8140125fd15264bf01ba26c74012f1059ca0f03125adb1256ade0b6f85b9012f29b7d101d525a012d456a012d690c512b0012fd153,1456]
def rd6_1:=mD WD WP 325 20 [0xf5101256f324fd15401256c74012fd155b0012fd156b0012fd15790fd15812b0f8601256fc84fc9f86012564012c956c740b9f3402b701256fd1594fd15a0125,0x64c101ba56c74f51b6f5b12b001f15b9b8c101b0b8f51b9b80126c7c64b80126c7f674012da56c740b9f4202b7012f43b0f0c012b0f44125b0f2d0b6f5cb901f,0xdb901f45b7012fbdb00b9fd15b02b7012fd15cb0fd15d012b0fd15e0125b001fd15fb701fd160b7f5101256f674f6a1256c7401f46b7f05012b7f0501b0f6b1,0x2b701d3b90b90f36b9012f47b701fd161b0fca012b7fca01b001f562b70b90fd162b9012fd163b787d72b2564cb87d729b1871d7254b187b08712fcb564f8787,0x1298712f889f1adc8129]
def rd6_2:=mD WD WP 441 60 [0xf1a872b2564b1f1a87254871f00b25648712f005b54b18712f0054871f572564dc812ceadc871b259dc87125b54b1dc871254bb812ce64b887b9871f6c5af278,0x712b0f2787198712b2ce98712ceb54b18712ce4871f6cce64f278712b0f278719871f1f259bb8712c2abfbb8712abb87125b54b1bb871254bb87126c64bb871f,0x1f264bb8f50719bb8712b2acbbb8712abb87126b54bb8712ad1bb871264b1bb87124bb87126c3471fcc25648712f409f338712987125f484f498712548f2312b,0x2564d987129d9812b29d98129872b25c29bf872b25a8712b25b54872b256a872b25ad1872b2564b18712b254871bab2564b8871b08712bcb2a8712bcac48712b,0x29c48712a87f89125987125f2a48712f2e54cb87256b54cb8725acd871b7]
def rd6_3:=mD WD WP 388 4 [0xcdb1871254871fcd256487125f4a4f4b871254f698712564b18725c24b88712c264f1e87125af07b987f25b98712d29871b0871f41b087125f06487125f4c4bf,0xb187254bf871ba26471f8a25a8712f10b0b187125b54b187b0871d5b7c1871b0de8712564871ba25b54b8871b0871f0bb0de871b08712f29564be71298712d4b,0x8712d6a87c5129b187125c34cab1871254c8b6b1beb7b6b18712d4b0b187f2612ab18712d64b187c51254b187c5124b1871ba254b8b18719712df5648712c9b,0x87b7f34872b087125f084f2f871254c1871ba56487f351298b9871f15b7b8c18719b887126c64712f585648712dab087b7f42872b08712f439f0c87129f2d87,4697]
def rd6_4:=mD WD WP 383 26 [0x871f0d2564f6d71b0871f45b7c187125c647125f8b64871f4659f058712b0f058719871d32b087b787f36b7fce71b78712f47b0fd1640129f0a812b2b08cf2b2,0x56b548cf12bc64c48cf129cc8cf1259f0a8b78cf1256b548cf1ba564b88cf1b0b880b2c29802c05b0f0702b25a802b256f064bf802c05648db12b298012bc6b5,0x48012c05a8db2b256a80bab7b880b780f0bb7de80b7802bcb29c4802b0802c0b25acc802b0802da56a802b2b0be012b2564b18012bcaccb180125401dfb25648,0x1bac0b0b8801b08012bcc0acc8012bcac48012c0a012b2f845a012b08f3912b2b0fd1650129012fc2b0802f5256b54cb8db2b001fd1662564cdbe01b7fc3b9b,0x1be025c29b180c529b180d325a]
def rd6_5:=mD WD WP 401 56 [0xb8b1802c264801f142a0125fd1679b1f070259f0701ba29c8f0701b0801bad298f661d259c8801d290125fd1689b1f2b80259bfb1beb7bfb180ba2abf012dfac,0xa01f8a259802f1056b54801f5d2564de8db1b0b8b6be01256b5480c5129802d459012dfb0802c9b0f1880125648f5b1256b54012f58b0f0c80129f6d01259801,0xf6e2564012f6356b54f1980129d1012f58564be012d49be0f26129be012d6abe0c51259be0c512abe01256f324be012f64564fc4be0129be012f65af24be0125,0x9f24be012abe01ba259b8be01b0be01256c34cabe012564c8b68012d4d6ab180c5d32a8012f0f5ab1012df9b1802c99b180f1529c101df9802c956f374f53802,0xc9564f3880129fd169b9801f3fb70125fd16aaf6f801259012fd16b9]
def rd6_6:=mD WD WP 451 5 [0x8012f70564b8c18016c648f7112da5648f71b7f72801b0f73801f0d29f6d01256c64012f8b9031fd16c2564b4d931b0b4732b25b54b47312bc64b4cb7325b54b,0x4f3531256403d7f00b29f870312ceabb03f1fd72abbf5003b0bb0f25319bb03d72b2acbbb03d72ad903125a03d72f109dc031f889f1a03f5729f1adc03b29703,0x2b25b54031f00b2ce64f27031f009703f00b25b5403f00da564703f5725b54dc031b2ce64dc703b25b54d90312ce647032b2ceb5470312f4f64fd16df27031ce,0xa032da9b1703f1f254b1bb7032c24bb7031d264bb70312f064bfb1bb70324f05bb703164b1bb703f1f24bb7031f8264b1bbf5070324f837031264d9bbb9bb703,0x2b2b54bb0f8931264bb70312f2a4cbbb7032b54bb0f6831264f23032b25b54f230312bc64c4f230312ad9032b25b54d90312bc64c4d90312afbeb6fbfb6d9031,154452]
def rd6_7:=mD WD WP 451 97 [0xb1d9031254b8703b2c2640f2532b25a7032b25f06470312bcb54703bab25ab8703b0703f0bb0de703b07032bcb2ac4703297032da5a0f6832b2564b170312bc4,0x31f59b25640f3531b070312fc0ab670fc13129fcf03125a0fd16eb97032f525b54b1f69703254b1f017325c24b1703c52ab1703d3254b8b17032c247031f142,0x64b170f253254b10f25325640f2531ba2ac80f253197031bad2ac870319b1f2b703254bfb1f017b0bfb1703ba24bf0312f5964bf70312f084703c512b547032d,0x45af0c70312af2d70325a703f0db0703d3b07032c99703125f374f187031254f1970312b54fcf03125a70312f8cafd16f03125a70312d6c3470312d4d64b1703,0xc5d32470312f0f54b17032c9ab1703f152ac1031f595647032c95f374f537032c954c170315f084f3870312547031f3f9]
def rd6_8:=mD WD WP 462 31 [0xc10f3531564b8c17031c64fc5032da564b4fd1130325b54b4032fd1149b4032fd1159f8d032b29f8d0312bc64032f20b25b540312bcf2064c403129032f205c2,0xabf032f205a0312f205b54031baf20564b8031b0b4cf32b25b54b4cf312bc64b4c4cf312ab4b803b2c2ab4032b25f064b40312bcb54b4db32b25ab403bab0b4b,0x803b0b403f0bb0b4de03b0b4032bcb2ab4c40329b4032da5ab4032b29b4b10312bc4b4032f525b54b4cbdb329b4b103c52c24b4b103d3254b4b8b1032c24b403,0x1f14264b4031bad2ab4f6631d25ab4b1f2b03254b4bfb103ba24b403c512b54b4032d45ab4f0c0312ab4032c95ab4f18031254b4f190312b54b40312d4d64b4b,0x103c5d324b40312f0f54b4b1032c9ab4b103f152ab4032c95f374b4f53032c954b4f380312ab4031f3f9b4b8c1031c64b3b80b2c264b302c05b0b302b256f064,0xb3bf02c0564b3012bc6b54b3012c05a]
def rd6_9:=mD WD WP 433 12 [0xb30bab256b54b3b80b7b30f0bb7b3de0b7b302bcb29b3c402b0b302c0b25ab3cc02b0b302da56ab302b2b0b3b1012bc64b3ccb101254b301bac0564b3b801b0b,0x3012bcc0ab3cc012bcab3c4012c0afd1700125ab302f5256b54b3b10c52c264b3b10d325ab3b8b102c2ab301f142ac8fd11601b0b301bad29b301f8ed259b3c8,0x1d2ab3b1f2b0259b3bfb10ba2ab302f1056b54b301f5d2564b30c5126b54b302d45901fd1172b0b302c9b0b3f18012564b3012f3a5b54b3012f74564b3f0c01,0x26b54b301f6e2564b3f190126b54b3012d4d664b30f26129b3b10c5d32ab3012f0f5ab3b102c99b3f8f0129b3b10f15b0b3b10125f304b302c956f374b3f5302,0xc9564b3f380129b301f3fb0b3f6f01b0b3012f709b3b8c1016c64b3f7201564b3f7301f0d290312bc6f904f0a0312bc64c4f0a0312accf0a031254cf032bc6b5,86904420410724]
def rd6_10:=mD WD WP 325 119 [0xb8f0a031564b803c0c2af1b02c05b0fd11802b256f064bff1b02c0564db0312bcaf1b012c05b54f1803b256403bac056b54b803b7f1903b29032bcc0b0032bcc,0xac4032c069cc032c05af5a032b29f1b02c0b0f39032b0f010312bc64f1b01bac05af1bb801b0f5a0312bcaf1b012bcc0af390312bcac4f5a0312ac4f1b012c0,0xac4032c0daac4f390312af0103c52c2af0103d325ab103f142a031d26f084fc6031d2564f2bf010329c8b1f2b032abf032f0fa03f0bf1056b54db0312f8c64db,0x3d325ab1032f749fd1710319f0103c5d329f8f0f21125a0f211f5db0fd119f3801b00fd11a1f3fb0fd11b012f709b8f540316c64f73fd11c031264]
def rd6:=(((rd6_0++rd6_1)++(rd6_2++(rd6_3++rd6_4)))++((rd6_5++(rd6_6++rd6_7))++(rd6_8++(rd6_9++rd6_10))))
def rx6:=t16 rd6
def rd7_0:=mD WD WP 344 100 [0x71256c740f0eb6012b2b0cb012b0cdb60f2cb90125c29bf01259f13b60f03b901256c7b54d101256c74b1b60fd172b901256c7f324fc701256c74f86b601bab7,0x125f129f4d01259b8b601d5b701256c7c34ca01256c74c1b601fd173b701256c7fc84fd17401256c74f51b6012f09b001256c7c64c801256c74f22b6012fd17,0x5b001256c7f674fc901256c74fd176b6871d72564f1a871b08712f009dc8712987125cea87129bb871259bb8712a87f0e12598712b29cb87129cdb687f2cb787,0x125c2abf87125af13b687f03b7871256b5487125ad18712564b1b6b1871254871ba256487125f12af4d87125ab8b6871d5b0]
def rd7_1:=mD WD WP 422 32 [0x871256c34ca8712564c1b68712f099871256c64c88712564f22b601fccb08012f409f3380129801256f484f4980125648cf12b298cf129802b25c29bf802b25a,0x8012b256b5480b7d1802b2564b1801b7801ba9b8801b08012bcb2a8012bcac48012b29c48012a8012c0b2598012c0a801256f3b4cc8012b2564cc8012af91b68,0x1256f2a48012f2e564cb80256b54801256f754801f922564cd801256b54cdb18012564801256f4a4f4b8012564b18025c2ab880129f1e80125a80125f93af5e,0x80125af07b98012d2b0801b0801f41b0801256f06480125f4c64bfb18025abf801ba2ac8bf801901f8a25a8012f10b080f03256b54ca80f03125648db1256b54,0x8db12564b1801256b54b180b0801bab7]
def rd7_2:=mD WD WP 379 4 [0xb8801256b54801d5b0c1801b0801f0bb0de801b0de80125648f85b78012f29b0d1801d529b1be019b6b18012d4b0b6b180f26129b18012d6bdb6b180c51259b1,0x80c512bdb6b1801ba259b8b18019b1801256c34cab18012564c8b6012dfa8012c9b080b7f34802b0801256f084f2f8012564c1801ba9801256f76480125f9464,0x8f5b125a801f15b7801256f3048012f3a564b8c18019b880126c64012f585648012dab080b7f42802b08012f439f0c80129801d556c348f4412b08f4412564f2,0xd80b9c180156c348f5c12564801f0db7cac18019c1f6d0129b6801f45b7c1801256c640125f8b6480125f7798012f096c648f6a12564801f46b0f058012b0f05,32793]
def rd7_3:=mD WD WP 399 116 [0x8f6b12564801d3b780b780f36b7fce01b78012f47b0ca031fd11d90312fd1779fd17803129f95fd179b6caf95b90312fd17aaf02032da9fd17b031290312fd17,0xc9fd17d03129b8f78b6f78031256c34c8f780312564f96b8b9031f97256c34ca031f972564d00312bcbdccd003125ad003c512bdd0032c95ad0031256f084d00,0x31256f304d0032da564f0cd00312ad003d325a03f79256b54d103f792564031fd11eb7031fd11e9031256fd17e4fd11f031f792564fd11f0319fd17fb6f5f031,0xfd120b0b6f5ffd180031b0f5f031256b54d1f5f0312564031fd1819fd182031b0fd183b60fd184b9f04031d49f040312d6afd18503125a0312fd18690312fd12,0x156b540312fd1879dd0312d664ddb80316c64b103fd12225640312fd1889fd18903129b47312b29b4cb7312ab473f2cb0b4f1373b0b473125b54]
def rd7_4:=mD WD WP 480 117 [0xb4b1731254b4b87312564031d72f00a031d72cebdbb031d725abb031d72bd703d72b25acb703d72ab17031d7254b1703970312fcb564f8770312a03d72b2acb0,0x3d72903f03b7b8031b7031d7256c34c1031d72564031d72f09ac8031d72a70312f88af1adc0312af1a7032b2ab1f1a7032540312f005ce640312f00a7031f00b,0x25a70312f005b54b170312f0054031d5f005647031f5729dc0312cebddc7031b25adc703125b54b1dc7031254bb0312ce64b87b67031f6c5bdf27703129f2770,0x31a70312b2cea70312ce6b5470312cebdb170312ce47031f6cce64f27703129f277031a70312ce6c34031d52ce640312ce6c34ca0312ce64c1b67031f1f25abb,0x70312c2bdbfbb70312bdbb703125b54b1bb7031254bb703126c64bb7031f1f264bbf507031abb70312b2bdcbbb70312bdbb703126b54bb70312bd]
def rd7_5:=mD WD WP 475 88 [0xd1bb7031264b1bb703124bb703126c34bb03126b54b1bb031264031fd18a25a70312f40af3370312a7031256f484703125bdf497031254f230312b2564d97031,0x2ad90312b2ad90312a7032b25c2abf7032b25bd70312b25b547032b256bd7032b25bdd17032b2564b170312b2547031bab2564b87031970312bcb2bd70312bcb,0xdc470312b2ac470312bd7031256f3b4cc7031256470f89b7b67031256f2a4703125bd70312f2e54cb703256b54cb70325bd7031256f754cd703125b54cdb1703,0x12547031fcd2564b67031256f4a4703125bdf4b7031254f6970312564b170325c2bdb170325c24b870312c264f1e703125bdf5eb670f25b7b670312d29703197,0x31f4197031256f064703125bd703125f4c4bfb17032564bfb1703254bf7031ba264c8bf7031a70312f105bd]
def rd7_6:=mD WD WP 461 72 [0xb1703125b54b170397031d5b0703125b5c34ca703125b54c1b6de7031256470312f095b54c870312a7031ba9b8703197031f0b9703125b5f3b4f98703125b54d,0xeb670312f99af9a70312a70312f2956470312d4a70312d6bd703c512ab1703125c34cab17031254c8b6b1f017b0b170312d4ab1703f2612bdb170312d64b1703,0xc51254b1703c5124b17031ba254b8b17031a0312f5956470312c99703b0f34703297031256f084703125bdf2f7031254c17031ba5647031256f76470f3531256,0x4b67031f15b07031256f304b8c17031564b8703126c6470312da564703b0f427032970312f43af0c70312af2d703125a703125c3c64f22703125c347031f0d25,0x647031f459c1703125c64703125f77647031f465bdf05703129f057031a7031d329703b0]
def rd7_7:=mD WD WP 477 46 [0x703f36256470312f479b4031f3c25b54b403b0b4fd113031256403f3c25c2bdbf03f3c25a03f3c256b54d103f3c2564b8031b7031f3c256c34c8031f3c2564b4,0x312fd114ab403fd12325b54b40312f9b9b4b8031f9b564cab9b40312fd1159b4031fd12425b54b4fd18b031256403fd18cb0b40312f40ab4f330312ab403125,0xf484b4f49031254f8d0312b25640312f2090312f20ab4cf312b29b4032b25c2bdb4bf032b25bdb40312b25b54b4032b256bdb4032b25bdb4d1032b2564b4b103,0x12b254b4031bab2564b4b80319b40312bcb2bdb40312bcbdb4c40312b2ab4c40312bdfd18d03125ab403125f2a4b40312f2e54b4cb03256b54b4cb0325bdb4cd,0x31b0b4cdb103125403fd18e12564b403125f4a4b4f4b031254b4b10325c24b4b80312c264b4f1e03125bdfd18fb9b40312d29b40319b4031f419b403125f064,0xb403125f4c4b4bfb103254b4bf031ba264b40312f105bd]
def rd7_8:=mD WD WP 441 114 [0xb4b103125b54b4b1039b4031d5b0b4c10319b4de0312564b4db3125b54b4031bab0b4b80319b4031f0b9b4de0319b40312f29564b40312d4ab40312d6bdb403c,0x512ab4b103125c34b4cab1031254b4c8b9b4b10312d4bdb4b103f2612bdb4b10312d64b4b103c51254b4b103c5124b4b1031ba254b4b8b1031a031fd1902564b,0x40312c99b403b0b4f340329b403125f084b4f2f031254b4c1031ba564fd1910312ab4031f15b0b4b8c1031ab4b803126c64b40312da564b403b0b4f420329b40,0x312f43ab4f0c0312ab4f2d03125ab4031f0d9b4031f459b4c103125c64b4031f46564b4f0503129b4f05031ab4031d329b403b0b403f36b0b40312f4790fd192,0x12ab3012f409b3f330129b301256f484b3f49012564b302b25c2ab3bf02b25ab3012b256b54b30b7b3d102b2564b3b101b7b301ba9b3b801b0]
def rd7_9:=mD WD WP 411 92 [0xb3012bcb264b3012bcab3c4012b29b3c4012ab3012c0b259b3012c0ab301256f3b4b3cc012b2564b3cc012ab3f91b9b301256f2a4b3012f2e564b3cb0256b54b,0x301256f754b301f922564b3cd01256b54b3cdb1012564b301256f4a4b3f4b012564b3b1025c2ab3b80129b3f1e0125ab30125f93ab3f5e0125afd116b9b3012d,0x2b0b301b0b301f41b0b301256f064b30125f4c64b3bfb1025ab3bf01ba2ab3c8bf019b3012f105ab30f03256b54b3ca0f0312564b3b101256b54b3b10b0b301b,0xab7b3b801b0b301d5b0b3c101b0b301f0bb0b3de01b0b3de012564b3012f299b3d101d529b3b1012d4ab3b9b3b10f26129b3b1012d6bdb3b9b3b10c51259b3b1,0xc512bdb3b9b3b101ba259b3b8b1019b3b101256c34b3cab1012564b3c8b901fd1179b3012c9b0b30b7b3f3402b0]
def rd7_10:=mD WD WP 437 101 [0xb301256f084b3f2f012564b3c101ba9b301256f764b30125f9464b301f1525ab301256f304b3012f3a564b3b8c1019b3b80126c64b3012da564b30b7b3f4202b,0xb3012f439b3f0c0129b301d556c34b3f2d012564b3c10156c34b301f0d2564b3cac1019b301f4529b3c101256c64b30125f7764b3012f096c64b301f46564b3,0xf05012b0b3f05019b301d32b0b30b7b30f36b7b3012f47b0fd193031256f484fd1940b7f490fd195125640312b256f904f0a0312b2564cf032b256b54cf0312b,0xc64c4cf0312acccf03125a031256f904f0a0312564cf031256b54cf031ba564b8cf0319b803b2c2a032c05b0032b256f064bf032c0564db0312b290312bc6b54,0x312c0590312c05bdcc03129db032b256a03bab0b803b703f0bb7de03b7032bcb29c4032b0032c0b259032c0b25bd032c056a]
def rd7_11:=mD WD WP 438 126 [0xcc032b256b54cc032b25bd032da56a032b2b0f010312b2564b10312bcbdccb103125accb1031254031bac0564b8031b00312bcc0acc0312bcac40312c0accc40,0x312af5a0312b25af1b012c09032c0da9cc0312c0acc0312af1b012c090312c0da903b7f390312b290312c0accf3903129cc031f0d9fd196031256f2a4fd19701,0x2f2e564032f2e56b54fd1980312f2e64032f5256b54cbdb032b0fd199031256f4a4f4b0fd19a12564b1f010325c2ab10f21b0b103c529b103d325ab8b1032c2a,0xf5eb10325a031f142a031256fd19b40312fd19c564031bad2a0312f8e59fd12503129f66031d29031f8eb0fd125031b0c8031d2afd19d031256f064fd1180b7f,0xd19e0125f4c64b1f2b0325abfb1f01b9bfb10f219bfb103ba2ac8bfb1039bf03126f084032f1056b54031d5f1056403f03f0b256b5403f032da564031f5d29]
def rd7_12:=mD WD WP 455 128 [0xdb031256f3b4dedb0312564db0312f99af9adb0312ab8b6db031256c34c8db0312564f01031256b5403c512a032d459b8b1032b0fd126031b0032c99f2f0312b,0x31256f374f180312564f5b031256b540312f3a9031256fd19f40312f7456b540312f74564f9c031256b54f0c0312af44031259f2d03b0f5c031b703f0db0ca,0xde031564f54031256b54031f6eb0031f6e2564fd1a0031256b54f190312a031f0b56f3b4fd1a1031256b540312f8cafd1a2031259f98de031564f6b031256b54,0x3d3b0fd1a3031b7ca031f29564d1f9c03129d1f5cb9d103f0d9f010312d49f010312d6bdf0103c5125af0103c512bdb8f0103125af01031256c34c8f0103125,0x640f2112d4a0f2112d6a0f21c5129b8b10f211259b10f211256c34c8b10f21125640312d4d6bd031d5d45a03f2612d6ab10312d66c34031d52d6640312d66c34]
def rd7_13:=mD WD WP 327 111 [0xca0312d664c1b6b103c5d32a0312f0f5ab1032c99b1031256f084b1f8f0312564b6b103f15b0b1031256f304f0cb1031264b1031f5d25afd1a4032c9a032c956,0xf374f53032c9564fd1a5031256f084fd1190b7f3803b9f380312564c103156f084f2f0fd11a12564f2f031f3fb0b6f54031ba9f6f031256f304f6f0312564c10,0x3156f304f05b6fd11b012f3a5640312f3af709031290312f3a6c64b8f54031564b8c10316c64f710312da564f7103b0fd1a6b6f7203156c34f72031564031fd1,0xa72b0f44031256c64f6a031256c34fd127b6fd11c031f0d2564f73031f0d2bd031fd1a825af54031256c64f05fd1a9031564fd1aa03d329]
def rd7:=(((rd7_0++(rd7_1++rd7_2))++((rd7_3++rd7_4)++(rd7_5++rd7_6)))++((rd7_7++(rd7_8++rd7_9))++((rd7_10++rd7_11)++(rd7_12++rd7_13))))
def rx7:=t16 rd7
def rd8_0:=mD WD WP 408 41 [0x1256c74871256480f0eb98012b29cb80129cdb680f2cb780125c2abf80125af13b680f03b7801256b54d18012564b1b6801bab080125f12af4d80125ab8b680,0x1d5b0801256c34ca8012564c1b68012f099801256c64c88012564f22b60312fd11d9031256fd1ab4f950312564f02031d5b0caf0203190312fd1acaf78031290,0x31256fd1ad4f960312564031f97b0d00312b29d0cd0312ad0031256b54d0b10312564d0031ba9b8d00319d0031d59d0031256c34cad00312564c1b6d00312f09,0xac8d00312a031f799031256fd1ae4f5f0312564f0403f03b7f04031256b54d1f040312564b1b6031fad9031256fd1af40312fd121564dd031256b54ddb103125,0x64dd031baaddb80319dd031256c64f22dd0312564]
def rd8_1:=mD WD WP 401 42 [0x31fd1222564031256fd1b04fd1b10312564f9d031256b54b1f9d03125640312fd1b2a031256fd1b3403125fd1b464f9e031256c34f9ec10312564b47b77031d,0x7b0b6f1a7031b070312f00ab6dc703129703125cebd70312ab6bb7031259bb70312bdbbb9703f0e125970312b2acb70312acdb6703f2cb0703125c2bdbf70312,0x5bdf13b6703f03b07031256b54703125bdd170312564b1b6b170312547031ba2564703125f12bdf4d703125bdb8b67031d597031256c34ca70312564c1b67031,0x2f09a7031256c64c870312564f22b6b4031f3c9b6b403fd1231b0b40312f9bab6b4031fd12429b403125fd1b5bdb40312fd1b65bdb403f0e12ab40312b2ab4cb,0x312ab4cdb9b403f2cb0b403125c2bdb4bf03125bd]
def rd8_2:=mD WD WP 401 46 [0xb4f130312564b403f03b0b4031256b54b403125bdb4d10312564b4b1b9b4b1031254b4031ba2564b403125f12bdb4f4d03125bdb4b8b9b4031d59b4031256c34,0xb4ca0312564b4c1b9b40312f09ab4031256c64b4c80312564b4f22b9b30f0eb0b3012b29b3cb0129b3cdb9b30f2cb7b30125c2ab3bf0125ab3f13b9b30f03b7b,0x301256b54b3d1012564b3b1b9b301bab0b30125f12ab3f4d0125ab3b8b9b301d5b0b301256c34b3ca012564b3c1b9b3012f099b301256c64b3c8012564b3f22b,0x9fd1b703b70312f40af3303129031256f484f490312564cf0312b29cf0312a032b25c2abf032b25a0312b256b5403b7d1032b2564b1031b7031ba9b8031b0031,0x2bcb2a0312bcac40312b29c40312a0312c0b2590312c0a]
def rd8_3:=mD WD WP 405 43 [0x31256f3b4cc0312b2564cc0312af91b6fd1b8b6031256f2a40312f2e564cb03256b54fd1b90312564031256f754031f922564cd031256b54cdb10312564fd1b,0xab9031256f4a4f4b0312564fd1bbb6b10325c2ab803129f1e03125a03125f93af5e03125afd1bcb60312d29031b0031f41b0031256f06403125f4c64bfb10325,0xabf031ba2ac8bf0319fd1bd03125a0312f10903f03256b5403f031d52564ca03f0319db031256b54db0312564f96031256b54b1b6b103b0031bab7b8031b0031,0xd5b0031256b5c34ca031256b54c1b6031f0bb0031256b5f3b4f98031256b54deb6de03125640312f0956b54c8031290312f999f9a03129f8503125640312f299,0xd1031d529d1ca0319b1f01b9b6b10f21b7b10312d49]
def rd8_4:=mD WD WP 392 29 [0x312d4564b103f26129b10312d6bdb6b103c51259b103c512bdb6b1031ba259b8b10319b1031d59b1031256c34cab10312564c1b6b10312f09ac8b10312afd12,0x6b90312c9903b7f34032b0031256f084f2f0312564c1031ba9fd1be03129031256f76403125f9464f5b03125a031f15b0031256f3040312f3a564b8c10319b80,0x3126c64f9c03125640312da903b7f42032b00312f439f0c03129031d556c34f440312b0f440312564f2db6c103156c34031256c3c64f22031256c34f5c031256,0x4031f0db0cac10319c1f5403129b6c10fd1bfb7031f45b0c1031256c64f22c10312564fd1c0b903125f77a0312f096c64f6a0312564031f469f050312b0f0503,0x19f6b0312b0031d3b003b703f36b7]
def rd8_5:=mD WD WP 14 20 [0xfd12703125640312f479]
def rd8:=((rd8_0++(rd8_1++rd8_2))++(rd8_3++(rd8_4++rd8_5)))
def rx8:=t16 rd8
def rd9:=mD WD WP 156 92 [0x8012564f0203b9d0b6f04b6ddb6f9db6f9eb67b6b4b6b30b703f0eb90312b29cb03129cdb603f2cb703125c2abf03125af13b603f03b7031256b54d10312564b,0x1b6031bab003125f12af4d03125ab8b6031d5b0031256c34ca0312564c1b60312f099031256c64c80312564f22b6]
def rx9:=t16 rd9
def rd10:=mD WD WP 7 7 [3220836]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem rL:Lw true R6 rT 11:=by
 have z:∀ s∈rZ,SP true R6 rT s:=zS 2 rB s0B s0L (zS 1 rB s3B s3L (zS 48 rB s0B s0L (zS 2 rB s4B s4L (zS 18 rB s4B s4L (zE 2 5 rB s8B s8L (zE 2 4 rB s12B s12L (zS 17 rB s6B s6L (zS 2 rB s6B s6L (zS 1 rB s2B s2L (zS 8 rB s2B s2L (zS 22 rB s6B s6L (zS 10 rB s5B s5L (zS 8 rB s6B s6L (zS 0 rB s13B s13L (zS 2 rB s14B s14L (zS 1 rB s0B s0L (zS 0 rB s10B s10L (zS 1 rB s5B s5L (zE 4 5 rB s20B s20L (zS 6 rB s0B s0L (zS 8 rB s6B s6L (zS 16 rB s10B s10L (zS 17 rB s5B s5L (zS 1 rB s6B s6L (zE 3 5 rB s22B s22L (zE 0 3 rB s24B s24L (zN)))))))))))))))))))))))))))
 have tp:TP true R6 rT rt:=mTP2 z
 have c:=mDC2 rB tp 195 67108863 38 26 67108864 (oL [4503599694479361,17592186306560,68719477760,0x40000010000004,70368745226240,274877911040,72057595111669776,281474980904960,1099511644160,0x400000100000040,0x4000001000000,4398046576640,17179869440,4503599694479361,17592186306560,68719477760,4]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,268435455]) [8,16,32,64,128,2048,4096,8192,16384,32768,524288,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648,4294967296,8589934592,17179869184,34359738368,68719476736,274877906944,1099511627776,4398046511104,17592186044416,70368744177664,281474976710656,562949953421312,0x4000000000000,0x8000000000000,72057594037927936,0x400000000000000,0x1000000000000000,0x4000000000000000] [1,2,4,256,512,1024,65536,131072,262144,1048576,2097152,4194304,137438953472,549755813888,2199023255552,8796093022208,35184372088832,0x800000000000,4503599627370496,9007199254740992,0x40000000000000,0x80000000000000,0x200000000000000,0x800000000000000,0x2000000000000000,0x8000000000000000] rC1
 have l3:=lSF2 rd3 0 [] (dH rP 0 0 []) c (LN0 true rT 2)
 have l4:=lSF2 rd4 2 rx3 (dH rP 8 24 [0xf09f09f0cf09f0cf09f09f0c]) c l3
 have n4:37=rd4.length:=by decide +kernel
 have l5_0:=lSF2 rd5_0 37 rx4 (dH rP 49 97 [0x6b6bac710b31b3c211b92f09f09f2bf2bbd0f0922d01f0cf213f0cf210e2b9e0f2cf2d2f2df2cb9b92f22f2e2f23f2e2]) c l4 n4
 have l5_1:=lSF2 rd5_1 37 rx4 (dH rP 78 49 [0xb90f22f2300f0bb3f0bb9f2482f10f0df25f11f0b0f24f26b9f261af108b8b20e91f12f121f132f14f13f1511fa0b21e1f2df161f14fa0f161b212f17fa011,0xf15f15fd013f16f13f1cf18f17f14f18f10f0df25f11f12b9]) c l4 n4
 have l5_2:=lSF2 rd5_2 37 rx4 (dH rP 111 120 [0xe3b9b9f12fd0130e3f1dfd013fa14f2f00f2f00b900b9b9f6b1b9b90e0f3af3b00fa10f190f1eb9f1d1f19f1cf19f18f1e1f30f310f0bf3caf3caad6fd016aa,0xf09f2bf1028f0df25f11f0bf260a2b3b9f12f6cf1388f148f0a8e0f0af6c87f15fd0e7f6cf1688f17811fd0e7f1cf6cf18f1dfa10f2ff6bf3af3bf19]) c l4 n4
 have l5_3:=lSF2 rd5_3 37 rx4 (dH rP 13 33 [0xf1ef30f31f0cf21f0bf0df11f131f1c33]) c l4 n4
 have l5:=(LNa (LNa l5_0 l5_1) (LNa l5_2 l5_3))
 have n5:227=rd5.length:=by decide +kernel
 have l6_0:=lSF2 rd6_0 227 rx5 (dH rP 410 121 [0xbd0010140b401010f09ce00f09010e1c501e10010e011c20b3100b30e1c20f0cf210e061f2c10100f2db6f22f2e101014b9104401b31040e61f2300b300c3110,0x1c100f0b1e0001f0c41f22b900baf24f101010f0df25001c6f11b31f21b41ce1b910e1110e2b9010b30e5f0df110e6110010e11c51e0b9f26b310e11b3c21b3,0x11b300a1e021211c84116f2c6e0c82664466a1e001201c84110e56f12f130f140e3f15f16002f17baf1cc8f182d0f1db500f2230b0004bd30f15241f2f1f162f,0x17f6bf12b621f3af3bb6f2eb6e0c82b6b6d0d0b6e0f13cd3f191e0cd1e03131e10f001f3af190e5f1cf1d00f2ff6b0e0f14d9f3b10110e0113f014f1e2f17206,0x2f3011f31441e03131e0d0f301e4a1e021211c841141e001201f1841e30e9f1ef302d0106f2330e610030e3f0b31f2bbf0e3300110e5200d010e06301]) c l5 n5
 have l6_1:=lSF2 rd6_1 227 rx5 (dH rP 341 98 [0x5350e33001e00010e5200d0100100412d0d0b6baf24bae0c82babac8c8d0d0baba44c7f10c7e0c82c7e1a1e001201c811c81e30e52f0d21c810e3212f1121c8,0xf3cc52c8c53f3cc8c0062f2b00cc0e3200c8c80f2b0e520e72001100c80e420e7b00e4110e02d0113062010cc0e3200c8e000fd0e50e520e72001e00e0c80e42,0xe1b02d01b00f3cc80e6100a1e021211c8e011c81c8112d71e03131e10e5210cf1e021211d011c811c21f2611c2121e0411062a1e021211c8e011c81c8113d71,0xe03131e1210cf1e021211d011c811c21e0c2121e0411063b00bd0b2b2f6cbd100b20ecb20011b0d9b811053d9b81d98f6d]) c l5 n5
 have l6_2:=lSF2 rd6_2 227 rx5 (dH rP 503 121 [0xbd3f6d00b20e3b20110e350f6e0f6efd0eb2d9fa2b81a80088002b3f09af6f8e0002f6d0f6ff3dfa2b2f3dfd0ef811880e11e4b21100803a1a211a1e5a81aab8,0x11b21a1a8038a881a1b231e6dd811b21b2113f6f0f3ef3ffa31b21e2d31d31f3fb211001100fd0f30e210e8b211b2b21a311a1e488a181aab211b2a11a80388a,0x88a11b231e5dd1811b21b2112fa402f40fd0f60f41af4202f321fd0fafa4b2b2f40f3228c2afa52fa6fd0fd02f70af420f71b8fa720f72f73fa802fa9b5d3fd0,0x2e0b2d311d3e2daf73fa900faad3b2f0c0e1fd1060e2d300b20fa6f710e32f21f27ae166b2ae0b2b2ae011a1a21e6a81aa1b266aa6a26e0f2c6e1b2ab2b2a1e5,0xa81aa10e410e42d9f43f74f44b81fd032d9f3ef720fd10afabfacf0ad9f75fd10e00d9e0f2dd9d9fd10ffad2f45bafaeaf762b8d3fd10fb2f461b5bd400fd033,0xbde4f6ef3df43fd10af3ff7344b2b2f47f33f77f78faff79f280bdbd3f22fb0bd0fadf7ab22f48ab2f471fb112ddf45f332f74fabfaf1b6b82b6e2f2eb6b6fd1,0x21b8b6b6b8b8f46f7ab8b8b63f44facf7911fb21e1b231e3811b2e010b21e3fa84110e4fd1230e710e0b2b20e0344b2bdb2fd124b24b24e0b2fa944bd]) c l5 n5
 have l6_3:=lSF2 rd6_3 227 rx5 (dH rP 539 105 [0xfb3b8b8010b81e3b84110e0fd1260e110e6110b21fd127fb411f7b1f29b21e3f401fd1271f49118f4a2f45f492b21e5fd0f681faeb21b211b21f7cfb51e0b2b2,0x1010fb6208f4b1e0b231e5881f41811b21b2f4b1e1a21e6a81aa1b2b21e5f4281f76b211010e910e01fd13111f7c11fb61e2fb711fa0b21e1f32f4c1fb5f4af,0x4b2fd134fa0f4c10e53f2308fd13511fb8400f7d0e110e61e0fd1381f28b21fb91013fd13a1f7eb2f471f4df33f7f1f28b2f771f80b20f783f0b0ecfd135b900,0xf4ef3400b9f350bff7d0e030e9101e00010020e9b81b80fb80f4e1f34f29b2f3510e4fd1350f4f0f5000b9f5100f52f810e7fb4fb700b40600fba0b90fd1480f,0xbb0b9fbc0f82fd14c0f6c0b90fd0eb0fd0ef0b9fd0f30fd0fafd106b9fb0b9fb3b9e1f53b9b9f83f4ff7df84f5000f510e21f8400b20e711b2b2f52b2f291f7b,0xfa000f810e2b20fb80e7fbdfa0f53fbe0f850f54b2f4cf55b2f83f49ae3babaf48ab8fd134fd13af85ae0fbfae011a2b8fa0f7ef54b610baa2bae2f24babaaab,0xabaaab8fa0f86f87b2ab2b2c7a2c7e2f10c7c7aac7c7a1e5a81b811f881a110e3f560e42fbff0d1b8fd03488b8102b38b8f25fd0348e100fb188b88e0f578b82,0xf551f572f11f5882f27f58a0e3fd1380a0e4204f28010020eafc00e1ab8a0f280b20e020eb20e9101e00e080c50e120e5fb900b01]) c l5 n5
 have l6_4:=lSF2 rd6_4 227 rx5 (dH rP 367 33 [0x21b810e6301f58a0e91a211a1e5a81aab811b21a1a21b231e6fa5811b2211f29001b821e6b8cf1b811f291b81e0b8211b21e2f261e0c2c211b20e91010e01020,0x80e6b6f59fc10fc2f43f5a0b6e5f12b6f74f59d67d6d6f5a7d6d67cd773b9cd77cdf13cdf44fc1b60f14fc20ebf5bf89d30c4ae1fc3ae1f15aaf5baad67ad6c0,0xd688aac07c0d6f16c0ddf897d6f0ed6878838e02287f17c078f45872f5c787f1cf5c4884f18478fae8338e178fc4787f18f76f052fc42f05f1d08f8a1f46f8ab,0x627d3bd0fc5f47f5d28f3328f8bf77fc6f78f5afaff5e2f798f43f5ef5ff2808bd004fb0fd16df010fd16efd16db612f7a0fd16ea7fc3a7f48f8cc0f0a22f0a8,0xf0a8fc5f0af0a77f0afd16f7fd16ff2fa2f6bdd2f5c1f8db6f3af74b62f5eb6f8ef3bfc71f19f44880f002f8dfc70020e4d9f5ff8e10ebfd1230e3fd124b20e3,0xfb30e5fd1260e1f60fb42f7bf60112f29]) c l5 n5
 have l6_5:=lSF2 rd6_5 227 rx5 (dH rP 364 34 [0xf1f72f4922f8f8f6188f1ef8f88f4a88278e07f1f81870e3f621771fd03a31e241f7c11f361e0f1a8f618e1fb58d08d08d078e07f361e1871e2d0d01e081e177,0x1122c08fc888f30c088f4b8d08d08d01e13b94884f3148e0fd179848e271e2d0d01e081e021177110e91f62fd131f62fd03cfb7f36f1ff90f63f4c2288fc88e0,0xb1f618e1fd1348f0a8e0f0af6387114080fd13504fb80daf7dfd13aabafc52728f7eaba7028c7f4df5d0bcfd13808fb9080c40f7fa8f8bf80a8fc680f4ff500e,0x5f5100f01f01f52f60fd03c0e5f8100fd17cfd03cfd17dfba044fc9fd148fbb00fc900f010e1fbc00f01f01fd17f1f01f82f010fd180fd18100fd17d0e2fd14c,0xf910f53f64440f83f4e0440f3440f604f35f84fd17cc01fbdf910fbec7f901027f91a82f85f63f64ba182f541f55aa771722fbfbc77c0711f86aba2728fd18,0x4ba82f87fd18500f880e5f560e420020e7]) c l5 n5
 have l6_6:=lSF2 rd6_6 227 rx5 (dH rP 148 50 [0x62f5860e8800ad60e520c4c870e01e00e01d9bdb6b64fd0340e0f920c2fd1870b31d9f6dbd0fca0af6e0e1b3b3fa2f6ffcbf3db31f3ef3ffd18a3fd03fb03fc,0xafcbb8b3fa3fd18aab30e188b2fa4f4012c0f411f42f3212c0fa57fa6b92c0f92b2f70c2b9f71b212c0fd187772fa7b31f72f73fa8fa9faaf43fccb3b6b333b3,0xf74fcc21b912b9f44fd10ab31fab1b3fac1f75b3fd10efd10f]) c l5 n5
 have l6_7:=lSF2 rd6_7 227 rx5 (dH rP 129 63 [0xfad822c037f45b33f76f46f47fd18cf33f77fcdf78fccfaff79f28bdb6f03f7ab9b9fb18b8fd041b3fd121bcb8b8fd041b8b01b2c0fb2b31e0fd124fd042b2fd,0x1271f7b3b2f29f93f492f8ff94827f4af93b2fb6b2f94dcfd190dc2c0fd1912f4bdcfce8dc211f37b2fd131f371f93f65f4cfd191f941fd190fce1fb8f7dfb91,0xe0f7e1f4dfd18cf80fcd1e1f847b2fbdfbef65baf54f551f86baf8721f88f56]) c l5 n5
 have l6_8:=lSF2 rd6_8 227 rx5 (dH rP 85 37 [0xddf57f580fc08f38b3b6f38b91f20f66f20f677b6f677cdc027f20f66b6f95fcff38f67811f68f8f2c9372f68c02fd0451741f68f9638baf958fcf1f96bac0fd,0x465c022345db52f9759db3f97f98232f9825]) c l5 n5
 have l6_9:=lSF2 rd6_9 227 rx5 (dH rP 159 4 [0xfd19e2929f99f9a2b1f9a03123232f971b02f9a3b10e1c0500c050323123f6952f8fe05dbf8f5f8f22f8f5b125e2f6951b151e00c0f1ac0c0225c0fd04a551e1,0x3b131c01da1e0dafd04a1e0c011313f69fd1a2c0029c7fd19e0620f999106c7fd1a2103192103122c029d49206002e00e127b3b6b6f597b91fc1fc2fccf5af67,44891]) c l5 n5
 have l6_10:=lSF2 rd6_10 227 rx5 (dH rP 176 101 [0x7f895bbf5c55fd1a35f97d4bb73f2abbfd1a33f98b5b1f98f8ab9b3f5d3fd18cf953fd19eb53b0b03f2a3bbf2ab5b0fc6b5fcdfcfb5f99b0b02b377b0f9a7f5e,0xb0fccf9bb0f9cb0e3773f9bf9cf5fb6b3b1b1fd1a31b6b3f9bb3b1f9c8b3f8e1b9b9b12b171e0b3bfc9c9b5bfbfb07b0733f1fbfbf5f93f68bfbbbff6951bf51,0xfd04efce1e3b08131e07b9112fd179f373bfbbbbbfb5c9f90bfbfbbf65f96bfc9bffd1a2bfb0bfbbbb11b511b511c0b310b91]) c l5 n5
 have l6:=(LNa (LNa (LNa l6_0 l6_1) (LNa l6_2 (LNa l6_3 l6_4))) (LNa (LNa l6_5 (LNa l6_6 l6_7)) (LNa l6_8 (LNa l6_9 l6_10))))
 have n6:689=rd6.length:=by decide +kernel
 have l7_0:=lSF2 rd7_0 689 rx6 (dH rP 2682 31 [0xf090f0c0f210f2c01f2d0f22f2e0b4b40b4e0f23f0bf24f10f0d11f250f1111f2600110f1211f1301f1410f1501100f1611f17001100b4b40606af23a42c82b,0x34e1c8441f1c14c8f180110041f1d140fa14c844660f2ff6b606cbb4cbf0bcbcb5fd05052cb4c84c8e0f3af3bf19f1ef30f3144f3cfd0e5f6cc8fd0e71f6d1fd,0xe9d0f6e0fd0eb1fa21f6f00110b6b606604e0cb411c8011001104f24443f013b94e1c8f014f3d4fd0ef4e00660c8cb44d011c801100110af10af9d2c82b3f9d,0x4c84c8e02a06064f0d442c82b34114c84c8d0d001100110411d0c8c8f01c8f01c8240606f021e031311f3af0141e0d01e3f3ec811f3f11011001101106601411,0xfa3fd0f311c8fa4110110011f40110fd0f641e031311f3b411d01e2f411e4066011d0c8d0c8d0401100110f0ff25f0ff0f2c82b3f0fd01d01c8c8240e3f110e1,0x30e010f420c8010c80e1c31140e3f3200c11e0c1191101fd0fa6061b4f19f3d4010e2c811fa51e50101016b4610fa6001fd0fd1c81e3011041f261131311f1e4,0x1f2b0e0f701e00e210f710c8001fa700c8f720e140e39001100f2b0ec30e010f730c8010c80e3110040e2c11e0c11fd0541101fd0506061b4f30fd0ef004010,0xe01fa8c811fa91e7411016b4610fd050001fd1051c81e3c11141e031311f3140e0140110e210fd1060c8001f4300c8f740e9fd05500110e140f4400fd10a0e06,0x6c8f1baf12af1b2c82b3f1b4fabc8fac4c8f75d0f3cc8c8f4111c8c601100c81fd10e1c80fd10fc811c8c8fadc8f45baba0606fd0571e02121e0c8411c8c81e,0xc61e4011001101106601f01141c81101100110a1e021211c81e0c81e00c66b46c80fae4f76d0411c8c801100110c6e0f13c6c62c82b3c6fd0e5c8f3ec8c81c8,0x1c8f46c8f47f33c8f77c82c60e720e0f780faf40f7900f7001001f2800c8fd11c0e1d5c8e00e4b41f1411b4151101fb06061b4411f7ac8010e21e50101016b46,0x10f481fb114001e30110a1e021211f32101c80e0110e2fd1210401010c80e1b100f150e1500fadf4600c80ec20e0fb20fd12340fd124001001fb300c8fd1260e,0x3c8c800c80e2b41e0b4151101fd0506061b41f44411fd12700c8010e01e7ce11016b4610fd0501fb414001e3b411a1e0212110e01c80110e2f7b0401010c80e9,0x500fa80f45f470e1c80f290e6f160e120e01100110010e1df10e41c5c51e03131101f496061b4f011411f011f33c81f4a11f7c1fb51010e21e10101016b4610f,0xb611f4bfd131114fb71c81c8001101101c2d81f171121211c811c80110e0110e2f01040f4c0c8010e1b10e330e110ec20e0110100110010e510e21c5c51e0313,0x1101fd0506061b4f011411f011f771f29c81fd13411fd1351fb8001010e01e1b111016b4610fd05011f7dfd138114fb91c81c80011c51e0c2d81e021211c811f,0xd10a1c80e0110110e2f01040fd13a0c8010e930010e210e0c1bef07c1b20c10b2c1e0f09c1c10b20b2e0bebebdbd00f7ef4d0c1f7f0f80af4ef34ab811b80c11,0xc11bd0604b20b2c100af35b2ab811b80b21c11b20b43b234b9b244f0c440b20b2bef4fb2be44f50b20b2b20f51aa5aa0a0ae1f21aa0a0ae3b4f52aaf4eb2af81,0xfba0e1a11b801100aa0ae0fd148ab200a11b801102a2ab3ae0f2cae0f4f0a0aa8fbb8a88fbcaf82fd14c001b231101010101e288010be1f53b8181b211b2b211,0xb21b2a11f83a1f8411fbd1fbe0e01100110e0c5be90c5030c50b20a0a01c501c500c5f2d0c50c50be0b20bea0afbbbed8f530c5c5af85b2ab211b201f5410f55,0xafbf11f86f87011001100b2b8011b8f88b8b2ab8b8a0e01102b82d8b30d80b8d8f22d8d80be1f5301c2c2b8f56f57b8f58fc0ab8ab80f59b800d8d8b8d80bef5,0x3c5b8fc1b8fc2ab8b8a0f59b80e0d8befd05d0d8020d80d80a0a00d8f2e0d80d80be0be0a0a0c2c2af5af5ba0f89fc3f5c0fc40f8aa02a2ab30aafc50ab4ae1f,0x23aa0a0ae066ab2ae11f5d1ab8f8b0a1fc61a0f5eb2ae0b2b25fd05e5cb2cbe10cb0cbe1f0bcbcbf7ef50f52fbc0f5fbef4e0fd16dfd16efd16ff85f5ab6b6b2,0xab2ae0f8df8efc7f60f1ff61f62b2b2f36fc8fd179b8f901f631fd17cb8011004b200fd17db20aab2cbb811b80b21fc91b20fd17f3b234b94b2b244f2444f4db,0x2b2f5b44ab2b2ab2e0fd180fd181b2b20aa00aa0acbae011b801102a2ab3ae2f10ae388aab2af91f64ab82b824b3040b8b2b84f0d440fd1840b8b2b84411ab8b,0x8ab8b80b81fd1851b80f92b211b8b2b2b8b8b2b81b231e10101e3f56010fd18781f8db2b21e0b81e0b21fca1fcba11fd18a110110011fcc110b40fd18c101b81,0x1fcdf9311af9411011fd190110fd1911b231e6f5781f8eb211b21e0b21fcef371e00b2b800b2b8011ab8b8ab8b801102b82f0fb3b2b8f0ff25f0ff0fb2b844b8,0x1b21b2b2b8b80030e2f6500b40e4f110ea10f380a010b800c311b20e01fd05f91e6c1101011f89bd1414f60fd180b201f200f6600f6711f95a11fcf1e8c1fd05,0xf1c1b2141b21c11c111c111c111c111c1b2c1d3b2d3f81d3f82d31f541f58fc34e0b2fc7f1fb2fd181f91b211b2f20c3f66f6811f96f9711fd19e1e101101c1c,0x1001f991a1e3c11b231e3f261e0f5c41f61b201b20e1f9a0e0b40e210f690a001fd1a200b8fd1a30e190e8c30e4110f200f66b200f9bf9c00b2fd1a60e0fd1a7,0xc3fd1a80c30c300b4060f20f66c10fd1a90fd1aa0b2fd1ab0fd1acfd1ad00fd0600c3004c30b2c30c30c30b2c30c3c30f7ff800b2f510fba0fd14c0b2f550fc0,0xfc4b2f62b2f64b2b2fcab2fceb2fd1aeb2b2fd1af2a2ab30aafd1b00ab4ae1f12aa0a0ae2babaafd1b1afd1b2b2afd1b3af36ab8f37f68fd1ae11ab80a1fd1b4,0x1a0fd1b5a11aafd1b61b821e10101e3b8010b8811b8b811b81b2a1e0b81e2011001100a101b21b21a1101101a21e6a81b811b211a10c6b8008fd1b7fd1b8b880,0xbeb8fd1b9b8b211aa01102b82c6b3c6b8c6f13c6c6b8ddf83b888fc8b8fcbb8f96fd1afa1a1b8fd1bafd1bbb80020e2fd1bc00b40ef20fd1bd0f9eb20fd1bf0f,0x67001001fd1c000b8fd1c100ab8a0e0]) c l6 n6
 have l7_1:=lSF2 rd7_1 689 rx6 (dH rP 2299 101 [0x1fd06151e3f141101011f8ab41ce1ce1f9bb211fd1c2a010e01e501101ab41fd1c31b2001e4a21e6a811f9c01a0e1fd1c40e0b40e2fd1c50b201010b80e150e5,0xf150e5f950fd1b6fd1ba00a0fd1c60e020e2fd1c700b40e2f160e8110100110010010e01b231e501011f5981bc1bcb211b2b211b21fd1bb1fd1c6a1fd1c811fd,0x1c91fd1ca1010e01101101c5c511fd1cbfd1cc11b2fd1cd1b81a001e0b821e3f171e0b8c21b811fd1a61b80110e1fd1ce0e0b40e2b20b20fd1cf0a010e130e91,0x10e01036a6a4622626862636afc56a643436244b13424233234342a62234324a4f1da442e272723232e014131a1211411411f1c14138a328822112af5d11842,0x4b134221123114211221171e16e723232e23236eaf186e9f8b6e24432434342727121e1011f1d0161a1fc61101be60616b143131102121101e30e0fd1d00e060,0xe2103010201020e7f5e0e030272c077c0070c0c07f2fc0b6b66f5ffd1d14a4ae077fd1d27447e0d6fd1d37e0fd1d4d607fd1d50e0900204cb04cb0acb0acb0c0,0xcb0d6cb00f6b0cb00cb0b60a0b60f0e0d60be0e0fd1d6a74a474d60fd1d740afd1d8d6ad6fd1d907a00f0ed6022788787f3ac078f8d8338e1fd1da2828728278,0xba22fd1db78e0784fd1dc882882b12288fd1dd8224884f3b478f8e8338e172d082fd1de787fd1d7bdfc7fd1dfb644b17fd1e01fd1e11cc110bde3f19bde0fd1d,0x2bdbdf60f1fbdbdfd1e2bd44fd1e3fd1e42fd1e52fd1e6fd1e7fd1e8fd1e90fd1ea0b1fd1ebcc20884e32247884bd334e1f1e474f614337e100fd1edb6bd7b10,0x10b19704f62fd1ee90fd1ef22c07c07fd1f077c07f3cc0a7fd1d8a7f36f8c37374227878fd1e37337e01719fd1f17c07e03883318447722c07c07fd0e5c0dd7f,0xd1d977fc8bc2278fd1da87fd1e477171fd1f2797b6e9f6cb6b67fd1d3b6e2fd179b672727722fd1e77e4cdfd1f37fd1f47b6ef10fd0e7b6edf90b6e12b67227b,0x1d0d027fd1e07fd1ee2e27272b12b17cd887e0b6b633cd77cd171cdf6dcdcd7fd1d48787cdf63cd3838e0fd1e8733fd1f511711cd1cd1181813131891891e13e,0x1cd13171811fd0e91cd138cd38e1cdfd17c118cd373831198117fd1f6b6f6ef5fb60f00b14fd1e91fd1f3fd1f570e7fd1f70060e2fd0eb0e1be0e160e0cc0cc,0x100fd1dbfd1defd1e10e1410fd1f1fd1f2700102001b51e10101e001be606167171e0b11e1911b6fd1f8420fa2fd1d5d9fd1eafd1f41170110016e010be1b110,0x14101e4d91e1f6f1e2fd1ef170e0fd1f90e060e060e0be07070019002b10eb770077131e1010141fc91101be606163131101701171e30e4fd1fa0060e8fd17f0,0xe0103040940030071070e019002b1004bd004fd1fb3344f3d4e1fd180fd18144fd1fc4223e1121e10101e001be60616771701172121101e30e2fd1fd0060eb71,0x7001020102007702bd170117f91a827071070fd1fea7282f64121e1010141fd1851101be6061631311021171e20110e0fd1ff0e060e21030702001002b10e7f,0x920011030020fd20017711fd2011e0fd2021cf31131e3f391fca1e0fd2031e3878823231188fd2042287f3eb188fcb878fd1da88227fd2032121878708700660,0x382611211ba01102287f3fc088fd18a87811870e4fd2050060e7110100110011010e1110016e010be117cf11017121e001e031e37e01e071171e048132141314,0x1811411411f4014138438e21184fcc118434fd1dc3483141d0d034114fd2068fd207119881171191fd2081221418040884fa348e108be60686fcd834383b6228,0xd01188fd2091819881178ba181cd20110873e01413141811411411fd0f314138438fd20a8e0481184f93118434383141d0d031148fd209119881171191fd20b1,0x2e014131a1211411411fa414138a328822112af94118424b134221123114211221171e231e1011f40016141fd1901101be60616fd1dd431e0c21c21101211711,0x1e20e4fd20c0060e6fd1910e0110010110010910010e21fd20d11fd2061e5fd20e17711fd03a1d031131e141fce11fd20f1e08f1afd207882288fd20488fd20,0x98822f1a8fd21088f41f1a88f378d08d08d078e07fd20f1e1871e4d0d01e081e1fd20811c211217fd20b1100121e177110403040020040403040f650e0404303,0x4343e104300404030400b4060733707fd21100370334e10404e0f424e007be60646f3843e0b61274fd212400770021120110eb1fd2120e11f05110140fd213fd,0x2111f321e30101c11c111bd16fd1e2fd1fcb2010e0a11fd2141e300c1002040b20a0a01c101c100fd0fa0c100c10bd0a0a010be0b40e06afd1dfb2ab211b2011,0xa11fd21501100110fd21611fd2173f200401f2b00fd2180e3160e7f660e01e001fd2191f68abafd21a4fd1e3211fd21b2728]) c l6 n6
 have l7_2:=lSF2 rd7_2 689 rx6 (dH rP 2339 8 [0xbdfd21c2118f96fd2158fd1e42782fd21d1f6708fd1eb41fd21e7fd21f100fd220f950c4fd2211f97a8fd1eb4fd1e51fd222711402fd19efd214fd063fd1e611,0xc070066037061121120110337c0c07fa5c0fcffd0637e11100400204030a0a01401400fa604004030a0a01040b40e06343a3113014104a11701100110334404,0x4e0fd0fd40606f9943e0b6021177112112011080fd220fd2231f70f053170060e2fd2160fd2240fd22500f01fd22600fd227fd2280e9fd1a700fd200fd20e00,0xf2b00c30e020fd229040fd22a0fd22b0f01fd22c0fd22dfd22e00b40600404040404040c3f9afd1a800c30c34fd1ed4fd1fe4f014f010fd21640fd22ff01f01f,0xd2300fd231fd23200f01fd2330fd224c0fd218002fd2347fd1a9bfbfc07070c0c07f71c00e0606f69fd064776137e0fd21870e121120110fd225a70082fd1aa0,0xe0fd2260e0f080e210fd2340809b10e9fd1ab001100f2b09903309030f080801901f0800fa70f0800803080801080fd1a20e0f08393831130110891189011001,0x10fd227c01090fd1acfd2021fd201fd03a0e0fd2280e0b10e2990fd21707020e9fd1ad00fd235fd03a00f2b00220c0b102b10da07070200f720b100da020da07,0x7020fd1a30e0bc27b12d0d02e10b12027720fd217700720fd22fba0fd236022782fd2370fd1aefd2384fd20f082040fd2394fd230c62782fd1affd203fd2311,0x17fd213f9b04740fd232112f9c340fd2024fd233112fd1a61abaaba2b1ba8bcbaab1ba22ba2ba8baafd1b0baababc27fd1f0f0a2b1ab1f0aa2b188fd2102f0af,0xd219f0afd2372a2ba22b122b12b1727fd23a28b1ba2b1ab1fd10eab1b12828bae30ba0bae0fabbae20606fd1b1ba2772e072b18d0e027fd21a7fd2382b6137e0,0xb6b61d0120110baef10facbaedfd1b2bae12727ba2b122b127272b18d0d027fd23b7fd23c2828c7e524432423323434c7ecf75c7e9fd1b3c7e22e17272323121,0xe1011fd10e0161a1fd1b41101be60616b11311fd23d1b121e021b11101e30110e0fd23e0e060e2fd23f03010201020e7fd1b50e020277aa771e12e1c07fd23a7,0x7c07fadc0fd1b6bc7e31e021e10101e001be60616713117172121101101e20e4fd2400060e711011011001011010e2c60020c6070a0208c602c600fae0c600bc,0x7080208020be0e0bc277228820fd21c702e10720082022080787f76b10606fd1b982288227fd239618221120110121e10101e001be60616311fd241118101e0,0x81d71e20110e2fd2420060e4be0e160e0fd24330081080e01002b10e12087d711c07e281187e0dd7e01172e1c07f46c0fd1babc77fd24478b188c58833110088,0x22f33b18b188fd1bb8e098898fd24428b12822080808020b1002008020fd1bc0e0bc2b1b120b1b1028820fd21dfd22300a202e10b12008b102b100b406008202,0x20cc0cce00cc0cce0f78cc08080fd245be606cc6fd1bdcc2b1b120028820fd1ebf0502b613b1b1211201100220acc02cc0cc0cc08cc02cc00faf0cc008020fd2,0x46808cc08020f9e0e0cc2b12b12b12e0b10b12028820fd1ebf0500820043008302432233204300220a0203402400f79040080203020fd1bf0e042e1072003200,0x220b1030a0201b101b100f280b100803080201020fd1c00e0bc2b132211201102b1112b10110011008b12b1008b120b128282e108200220b1070a0200fd11c0b,0x10080808020fd1c10e0bc27720fd21e700720eb10e41fd2471101e40101e0b4167117a010e01e300b40020b4070a0a01b401b400fb00b400be070a0a010b80b4,0xe06a77ab811b80110a11b80110011007f6a0066011270621120110b0b0f6a7f6a7f7af6afd1c2f6a771e10e2160e81e00100ce0020ce0ce0a0201ce01ce00f4,0x80ce00808080201020b40e062b1b122112011021120110011022b1b10b10b1e0fb1b10606fd1c3bc11221e12b630b12b11fd248192011010fd24700101e00ec6,0xe27070707070e7770070090e020fd06707070c80c00700b40600c407070c80c4070fd1c40e0d57e50fd21f707e107c800fd24970330fd067077fd067fd0677f,0xd121fd0670606fd1c5fd06800770061722112011077fd2491002fd1c60c4fd244b170c407070201020b100200fd1c70e0bc27722112011001102112011001100,0x1b11b1001fd24a1b10e0b406012110101e006061177110e121171e10110e2fd24a0e810110110e01fd0690100c50020c5030a0801c501c500f490c5008030808,0x1c508c50b40e063938311301108118011001102e01b1131ab11b1211b111b111f4a1b1138a328822112afd1c8118bc2b1b13b122b11192311921b112b1211b1,0x1e108700660387311210ba011022171887f7cc08e1fd1c9837388118811718718e13873811871183e01d71311d711d711fb51d7138d738118d7fd1ca118d7311,856789473]) c l6 n6
 have l7_3:=lSF2 rd7_3 689 rx6 (dH rP 1308 126 [0xb10020b10b20a0201b101b100fb60b100bc0b20a0201c202b10b40e0627b2221120110211201100110221cf170cf07cf7f4bcf7cfcf70606fd1cbcf1127727,0x21d01d02711fd202277272b11d0100110772e01cf17171211cf11cf11fd1311cf17cfcf727722112cffd1cc11cfcf27722b111d02711fd20221b112b121171e1,0xc2e01c241c2c21c21c211c211c211fb71c21c2e611c2c2fd1cd11c2c2243221123114211221171e1090e0209030fd06a0801901df00b40600803080801080fd1,0xce0e0df393831130110811801100191fd069022070887f4cc00e08be60686fd1cf8783738001100ba1120110870e1b9b900ad6a7ae0fd06b0e820060e1202b90,0x500303100a5a0e21300b320e06606006121b913001e4a1e051a7b3b1007b310ee20260e0b610ad60e010b30e8a0b308080b30e7ad6066060066216b3b600b31,0x1b30110aa5aafd06c0e620060e1bd0b90200a10a0e01300b320e06606006141b91a001e4a1e0a08b30b3c6b373b32112fd24bfd06db0b2b311b3080b37b321af,0xd24bb31a3b6e4b37b6b3b3b0b0b3b0f1ab0f1ab6b63b6e0b0b6b0e050410e5b00b30b0070b30e6300b0b0003bae2b3aab3b36baba6ba6b3a393ab32ad2ad2bab,0xaa66baabaaab0b012010406301040630e4a0b30080026080b30e6b000ab008b30e580a0b30e6700331b3b3116b0b0626b377b3b3b0191b0b3b011d2cfb07667b,0xcfb0e0bcbde100b5bd00bd3b00b002b5200b5b5b3b388440e3b3b3884bd44543b900f0e52b624b01b00e720060e1202100d4d4b00e130b3010b300d4d41b5d3,0x10606116060e061631e3400b01b0066060061200131b31e4d91e0b00e610706010b30e71100b5fd06800b9fd068b50606d3d36060b5fd06800b5b500613b3b31,0x1b30110b5e0b94003100f06b5b910eeb610f0e40e0306010b30e1f0e506606006b9b5006136b311b30110fd063b5d3d3b5fd063b5b506606006b9b6006316b31,0x1b301104e0754f0e50ea10b90706010b30e3bfbf0e1b00050e270e1bfbf00b3b30e4b00b90801080e480e1880e61040b3001300b320e71100ccb0880606cccc6,0x60b0ccb0500b0b000b3b614b0b0b311b30110317310e580b90801080e68008e03318228b0bb8e2bc8e5fd070fd0718bb220e42270e1b30e5110070e720060e1,0xb0b90031080e01300b320e066060061b01b911230e01e42110120b6cb0fd24cfd24dfd24e1b9410fd24fb3410b3f0f1bd11c11e161d311d341fd24dfd24f00]) c l6 n6
 have l7_4:=lSF2 rd7_4 689 rx6 (dH rP 1023 31 [0xe3c30e410e511b3c6fd2500fd251ae07a7b9b3beb20e030b91010b2be00b0b2e0008b0fd2528b211b80110b2b2b0b2b31b3b2b3b2b2b3fd253fd254b3b2b3fd,0x255faafaa0e0c20c2c20c20fd072faa00fd256fd25700b377b30b5b20b0bd3fd251c900b0fd256f7e0bd0e0b24b9b2fd257f4db2bdbd00b2b9f7f0ecb20e1f80,0xb2b2b0c0d9b07f4eb8b20b2b90b205c07c9fd2527f34bdbd00b0bdb0b3b0b3b0220b333bd3b2b2b0e10e1aab2bd004b2b24b3b3b9b93b90e6f05fd2590e011,0xb38b38b0b373b3b2b027b2118b2bd0e0bd0f06b2bd0110b0b2181b2b31347fd25a070d937f35b8b2b3d9b9b3fd25ab38fd25bb9f4ffd25cbdbd347fd25c003,0x7f500b20e5b20b2b20e5f5100a7a11b8a11b3aa0e08081010abefd25eab9b0b9a00afd25f00a11b801105c0fd2517200fd25e7f52fd2600f81fd2607fba0e550,0xfd2610e0a0e1b3b3002b1b0fd25b070d9b02fd148fd262b8b208801001b9b08b900811801108afbb88008aabefd2638e00072b1c9fd25c00fd2632fbcfd264fd,0x262b2f82fd2648fd14c01301001b9b2b8b98b8b880e0110bc1f53b810c20b38118c20c20b8beb2e3b3b82b8b3b8b2bb02b3008b803fd06a8ddb3f83a1e0ab32b,0x3a1b1b9b2ab9b3aab3b3a131ab3288a1f84a1aa8118ae0fd073aab8b2e0ae108b3003c087783b8fbda78b88b2a1e0b2b93b9d71d7b9b2b2b9b8b2131ddb8bb88,0xd71fbeb218118b2d7b2e2fd0743fd06ab03fd25efd2630b00fd2652f85fd266fd267b231b5fd06d11b2d3011b2d3b9b9d3b2d3fd06dd31f54b2188fd266b2e00,0xb2b20030e6b20e6b90b200f5500b2e11e0ab93b9a1fd06ab9b2ab98aa8ab8288a1fbfa1aa8118ae0fd073aab2e1ab2aa08b803d78fd25fdd8b8f86add8fd268,0x8aa1e0b2b93b9d71d7b9b2b2b9ddb2bb88d71f87b218118b2d7b2e2fd074fd07512810e6300c50e1b00fd269b9030010013008bb008e00e01fd07501081e0010,0xb911b0118010e01e3081010011b01b9001e481e10180e1c50e0be0e030e0c5030b90101030e33300802cfb0b2010b2b22f88fd26a012b10b207f56fd26b0fd25,0x5b20c200c2fd26cafd26d012daf57fd26eb2f58c2fd26ab2b2fc0fd26bfd26e12b18c2f59afd26fb22cffd25370b207fc1fd270b90fd255b20c200c2fd271afd,0x26d02c2fd254b2fc2fd2723b8fd2732c0fd256772070fd274f5afd2750fd276b20fd2770b92c0fd257b2f5bfd2781b5faafd02ef89d3fd076d30b2b2d3e1b2b2,0xd3dad3d3fc3d3d3c2c2fd275fd27800]) c l6 n6
 have l7_5:=lSF2 rd7_5 689 rx6 (dH rP 1167 117 [0xfaad31b2fd02ef5c0e1c20e6d3b20fd270fd2720e4b200fc40012c0f27f8ab2b5b3b2b3b5faab5d3d30c20c2b5faac20c20b5b5b20b20e0b37b37b2b200b2300,0xb3c20e420e0c20b5070b300bfbfb20e6b20aa060660a26a60a4b9bdb90b2ae0b3a0b3b3a131ab3201101e0ab32b3a14b9b2ab9b3aab3b3a131ab3288a1f5da18,0x118a4aab2b2b3b9a3b3a2b9a66a626e1b9b2ab9b3aab36e1f8b6e1a6a6b2ab2b2211281e060a40611aab9b9b3b3aa88a1fc6a16116a4aabd0e060e5bd0e3b90b,0x30e1f5e002b62332d932f5ffd27afd27bfd27c7b8b2fd24cfd032d9fd265fd274fd16d3b32b9023fd16efd27dfd27efd27f06606006b92b30b33b90fd280b321,0xfd28113b30110d9d9fd16fd9e0fd24cfd032d9fd282fd2832c0723237f8dfd284bafd2853afd286247232f8eb83d3fd282fc7b2fd287b2b5bd5b5b0b54f60fd2,0x4dfd033bd00fd24dbdfd033bdfd260fd264fd27afd27dfd266fd27544bdbdf1fbdbdb2b2fd288fd289fd28afd28bfd28cfd28dfd28e0bdbd347f0637f61b6bd0,0xfd283f62fd290b22c0b03fd2912aa32f36b2fd288b2fd2922b22c0b03dd732fc8fd284fd2892b6b0772b02fd27b77fd27efd179fd28cb2fd24eb6b6b8b62b6e1,0x3b0b03b3b8b8b3b3fd293b8fd294b8b8b32b6e1f90b6e1fd24eb6b8b6b8b8fd287fd290b8b873b63cdb037c9fd27c77fd27ff63fd28d1b2fd295bb1b23b2e01e,0xb2b93b9cd1cdb9b2b2b9277288cd1fd17cb218118b2cdb2b2b5117d91b8b2fd077511bb1b9b24b2fd276fd17db2006064b26006b9bd0b3077b3b311b30110b2,0x4b2b2311b5411b2411b24b9b977b2fd2774e01fc9b2166bd0e5b970e060e3fd17f0e5bd0e0b2b20e0343b54fd180fd24fb24b2bdb2fd298fd24f4b24b2fd2784,0xe0b2fd181b2b221128177bdf91703f64b84b3b2b8fd1840b804b806066060b84b9bd10b2b8b3b8b8b3b3b2130b8b30110b8b8b2b82112411b8411b84b9b9b3b2,0xb8b324e01fd185b8166bd0e060e5bd0e5b90e0b300f9200b8b810b2fd078b27fd187fd299b8311bf1bb11b2f39b23b9f39fd29ab2f39b2fd29bb2fd29c11b2f3,0x9b2fd26bb2b2fd299b2f391fcab21b2fd29db2b282fd29e2b12737fcbfd284fd29d08702c02732fd18a8b8311711b24b2fd25560fd18c060b20fd29f06064b26,0xb2020466c2bd0b3b377b30b211fd255b3c20110b24fd285b2e1fd2a0fd2a1b2b2fd2a2242772070832fcdfd2a3b2b21e0b2b93b9414b9b2b2b987782b2131fd2,0x6c2bb8841f93b218118b24b2e1fd2a3b2b2fd2a41e0ab32b3a14b9b2ab9b3aab3b3a131ab3288a1f94a18118a4aab2b2311b581e060b2406b2fd079c211b24b9,0xb9b2131fd26d8841fd190b216116b24fd286b2b2bd0fd0790e2b9010e160e1fd1910e5bd0e0fd2a01fd079b8311bf11b24b2b2fd2a5fd29fb2e63b94fd2a6b24,0xb2fd07a11b24b2fd26e41fceb21fd2a7b2fd2a13fd29efd2a32f1afd2a8227f37dcfd2a7fd2a98dcfd2a21c2fd2a4021134fd25937d4070837f38]) c l6 n6
 have l7_6:=lSF2 rd7_6 689 rx6 (dH rP 970 37 [0xbdb9bdd3b2bdb2fd2aa034f200e3fd2ab0e1bd0e4400f6600b2b2bdf67bdd3b2bdfd28eb2b2fd2ac1fd2adafd2aeb2b21bdd3b2bd0f950440b23c07b537fcf1e,0xb2bdfd2afb211f68bdd3b2bdfd2b0b2fd288fd2b1fd2b2f96fd289f97bdd3b2bdfd28eb2fd28ab2fd2b3fd2b41fd2adfd2b5b2fd2b6fd2ae1b20fd19efd28b1,0xfd06dfd2af1347f06070d937f99bfc0c970e0708fd07b7f69fd2ab0e330e0f080b20b90bb08001300b2c20e1fd1a20e5b20b2b2fd2b700b20e220e0b100b8c50,0xb3c20b0030b80b30e1fd1a30e5b8e00fd2aa07fd2b7f9b8f9cfd29cb2c2b23fd1a60e4d30e3c30e5fd29afd2a67fd2abfd2b8fd1a98fd1aa0030e6b2fd2b800,0xb20e4b90e1fd1ab00b2e13b2fd1acfd29cb2fd29bfd07a00bc0e6b20fd2aa0e6300fd1ad00fd2b9fd07abafd2ba0fd1ae4004fd2bbb2fd2a7fd2bcb23fd1affd,0x29dae1060660a26a60afd07cfd291ab9b0b9ab8fd2a8b3a2a10ae1fd2bdb3a130ab301102ba3b0a30b00732fd1b1b8dcfd2b0fd2bbb6fd2b10ababaaba2bae1b,0x3aab3ab0a7b3a393ab32bae1fd1b2bae1abaabaaab8dcfd2befd2bfb9b2b9ab2ab2b2ac7c7ac72c7e1b3aab3b3ab93b9ab32c7e1fd1b3c7e1ac7ac7211281e06,0xafd07c06fd2c0a11aab3e0aab3288a1fd1b4a16116afd07cb8fd2a9fd2b1fd2c1ae0fd2c00060e5fd2c20e3b30e0b300fd1b500ab3a2c0fd2bd232fd1b6fd2c,0x211281fd250b3b8fd0348dd8b8fd1b7b2006068b8fd1b88e2fd2506006b98b0b9801833b3b381308b30110b8fd034fd29288b88e0fd2c38b82b1080732fd1b9,0xfd2bc2112f271b2b2fd2c32b8b3dd2c032fd1bafd2c4822b12bbf27fd1bbfd2c4a2cc0b005520bd04b02fd1bdfd28e0bd0e220e0cc00afd26100b320b00fd2c5,0x8fd26900b320e1f9e0e5ab8a0fd28e00b2b90b20e320e040a0b300b9300b320e1fd1bf0ea20e0b10b20b90a0b3001300b3c20e1fd1c00e5b20ab8a0080c5b3,0xc20e320e0b10c9070a0b30e1fd1c10e5fd2ac007800b0f6ab07b07fd1c2fd2ad21a212b1b050b00d9b02fd1c3fd2aeb8b203fd0670bd047b537fd1c50bd22fd,0x1c6fd2c4a2112010410bd1e0ab32b3a1b1b9b2ab9b3aab3b3a131ab3288a1fd1c8a1aa8118ae0fd07daab8b2e0ae102702c0277232fd1c978721e0b2b93b9d71,0xd7b9b2b2b92b2131fd26f2bb88d71fd1cab218118b2d7b2b22cf3b0b03080332fd1cbdcfd2affd29c001e0b8b32b3cf1cf3b0b07b3b8b8b3b3f031f031b8b32c,0xfe01fd1ccb81cf11cfb8cfb8dcb2fd29cb8e1]) c l6 n6
 have l7_7:=lSF2 rd7_7 689 rx6 (dH rP 992 86 [0x1e0b8b32b3c21c2b9b2b2b9b3b8b8b3b3b2131c2b3c2e11fd1cdc21c2b2c211c2b8c2b8c2b2b22c00e020832fd1cf14b941de601d31e041e0d31e0c4c4fd2c61,0x40b9c057c410fd2c61b0001b0001177b01e0b01201e1c91e10010fd07f011b01e441b011771e1c91e1b0d3101011b01100b054010416001e10e31e241c4117,0x700b04b38b38c6b3c97b312d4614b04136b91b31b31437c4070f0006fd2c71b21e041e041141fd2c740071dec4400c02b30e51e22121100cc2b0c4070f0006fd,0x2c88de1fd2c84020b3c027260a20606a46a60602e04b940b9b320b3b311b306601a1141e021141b9121b31e421181e02214b3b9b9b3a6e22626b94ab9b322b36,0xe1a6e02642441a1e0b91b316616121661e02210e5b90b30e110e0f00fd2c9fd2ca12b6fd2cb0fd2ccfd2cdf00f00060660c426f0060c4f00b920b3fd2cefd2cf,0xfd2d0c4e0b330b9fd2d1fd2d2b311b306607c0706fd2d3fd2d4fd2d5c027fd2cefd2d6ba427fd2cf2fd2d7231fd2d0b6d3bd4fd2d81bdb5b0c4fd24dfd080bd0,0xfd24dbdbdfd080fd2c9c4c4fd2cb3bde0fd2d3bdfd2d9bd44fd2dafd2dbfd2dcfd2ddfd2defd2dffd2e00437c4bd0c4bd04fd2e2d2c027fd2d1a4fd2da1c027,0xfd2d21ddfd2d6fd2dbb62fd2ca77fd2ccfd2d4b6fd2de1fd24eb6e22b62b63b0b03b322b3b322b3b6e1fd24eb6e02b622fd2d8fd2e222cd3171fd2cdb6fd2d5c,0xdfd2df1e2b211cd1e0311b01b917121e2cd1181e1d206604660c4026b940b3077b3b311b3066044c44c94c441b21e0b9711661614166110e3b970e610e0d2400,0xc43430fd24ffd0814c44fd24fb24fd081b934bd4fd2e344fd2e44713bd704206066460602e04b9401b322b3b310b3066011b021b81e0b91e0661612166110e5b,0x90b30e110e21e041b21e1fd08211fd2e51fd2e61f391fd2e711b12c9372fd2e8fd2d6fd2e70807c0272066016601026140b3171b301e00660141e34217120708,0x6fd2e91e0b21141e031141b917181e44fd2ea41181e1414fd2e91e1a1141e021141b9121b31e421181e022141b21e2b91e06616141661e0fd2d7411010e2b91,0xe610e0141b21e0fd2eb1e3fd08311fd08414fd2ec1f1a2c9372fd2e8fd2e9fd045fd2ec1437c4070f0006]) c l6 n6
 have l7_8:=lSF2 rd7_8 689 rx6 (dH rP 1124 26 [0x40303de11fd2ed040e4100fd2ee0e110e01e08de1fd2e041fd2ef3de100803c031e6bd1fd2d9fd2e400bade1fd2f04fd2da1fd2f13bdd3fd2db8de1fd2e04fd2,0xdc1fd2f2340fd2dd430708c0bf7bf0404fd2ee0e2f080e0300b00b90c40801010e7101e00010e1b10e020020b30b003020b30e72120fd2ed04104030fd2e641f,0xd2eefd2f30e4b90e21fd2f300d20011d2e0fd2e61fd2e5fd0840e430e2d20fd2ed00fd2f4fd084fd2f5004fd2f64fd2ec40fd2f74fd2e7a206062aac46a60602,0xe0c4b9b0b9ab3201b310b30660ba23b0a30b0072fd045fd2f0fd2f6b610abae22ba2bab322b3ab0a7b322b3bae1abae02ba2e0fd045fd2f8fd2f9b94ab9ac7e2,0x2c72c7b322b3b3b9b9b3c7c74244c7c7ac7e02c71a1e2b31e06616121661e0211fd2fa12110e4b30b30e1fd2fb0e08c021066086602026b98b0b9012b3b310b3,0x66082282c482b12b030807fd2f78c021fd2fc82b12bb2c5fd2fc2cc20b0050b00f0006fd2e0010e1cc0e020020b30b00c4020b30e2cc0e32e00fd2e00040b90,0xe140e020020b30b90b30040eab10e0200b00b9020b301010e7101e00020b30e1b10e0200c407020b30020e6fd2ef00404f6ab001b1204041210fd0673b030803,0x12fd2fc21a11b11e0211b01b9121b31e42118121e02e011d212120802c02171218171b211d71e0311b01b91e4d71181e1d2cf21b013030411fd2e6001b811cf,0x1e0211b017121b31e4211cf1e0211fd2e6121e0c211c21e021141b9121b31e4c211c2121e14c02720702060400400606060606060e1306020602030e02040243,0x2233204302e105200320144144141314121e222344324422112411424b134221123114211221151e16ef2026e123232e23236ea4432434342525141160126160,0x410606b143131102121101e30020e6103010201020e2302c0fd085c0c02233c055c0fd2fd2b12c0c02c02c0b1ba22fd2fec0449db4e32e0442b1224c0fd2ff43,0x35c05e02b152fd30059c044b15fd3011fd3021cc110bdbd00bdb5bdbd44fd303fd3042fd3052fd306fd307fd308fd3090fd30a0b1fd30bcc20994e100332245d,0xb44bd33db5e0003bd5b1010b19c0fd30d90fd30ec0f8cc0e122f8cc03c03c04225c05c0fd303db3355c01c019fd30fc0c0fd0865c0223553315445c0dd5225c0,0xfd2fd55fd30455151fd31059c0]) c l6 n6
 have l7_9:=lSF2 rd7_9 689 rx6 (dH rP 1638 49 [0xb6e42b6e15252c0522fd3075c05e0c0cdcdfd3115fd3125b6ef202b6ed2b6522b1b15b125fd3015fd30d2e25252b12b1cdcd1cd1cd335c05c0c0b6b6cde13535,0xe0fd308533fd3131151e2cdcd1cdcd1cd131cd1cd1331cd1cd13131591c091e13cdcd3cde211cd3cd353119b1115b0b14fd3091fd311fd31350e250e4cc0cc10,0xfd2fefd300fd3020e1410fd30ffd310500102001fd07711606006065151e0b11e1911420fd30afd31211560601d91106601b11014101e4fd30e1500fd0870e4,0x60e0be05050019002b100c0500c05141160604106063131101501151e50e130e6103040940030051050e019002b10030e044334bd004fd31544223e11fd08811,0x60600606551501152121101e30e120e4510500102010200b1502bd1501152530510505292141160604106063131102121151e20110020e61030502001002b10e,0x111030200201331f3911c0c011fd3161e0fd3171cf31f3911fd3181e3b1fd089b155b12e0323115dbfd319b15e0fd2fd55225fd3182121b159db6060c0fd08a5,0xc0220660352611211ba0110b15e011b150e130e4110100110011010e060601fd0781e1066011cfcf11015121e0011dbdbda1e0db11db11040e04101010101010,0xe020400403040401040e1343431130110bf11bf01100191fd31a04414146060224e1060634343b62244115c0fd31b15195b11155ba151cd201109c0144144141,0x314141e23e04434e2114411434343141343114c0fd31b1195fd31c1151191fd31d1144144141314121e222344324422112411424b134221123114211221151e2,0x41e160126160410606fd2ff431e0c21c2110121151101e20e130e6110010110010910010e21e033141e0fd31e1e35511fd08b1b13141fd31f1e055f1ae05b1f1,0xa5f1a2e15b1fd31955fd31b55f1a55b1fd04a5e4fd31f1e1b1501fd31a101da1e4dafd04a1e0b111c21121c0fd31d1100c0c01144006060334406063e0b612c0,0x4fd320400c050021120110e2fd08c00fd3200e11f981101bffd32131fd32230130090e1fd3230e316001101fd3241fd3254fd303211fd3262c0291fd327211fd,0x328fd30425925fd30b41fd3295b500fd32a51fd30b4fd3051fd32b511402fd306116060c0fd0633306603506112112011055c05114460603306063e0b60211c0,0x511211201103fd32af9831db5fd323002fd32cc0c0fd064006060bfbf0e0606556135c05fd32350e1211201105500fd32d20030e610fd32c0fd32d09b10e1110,0x30990f080e0f081010101010100330c4030c40c4010c40e13939311301109911990110011031090fd3171fd316fd08b0090e6990fd3220c0020e1fd32efd08b,0xda00b10e0fd08d20c00c00c0020c000220da020da0da0c0020e12b1b12dab12e10b1202c0c020fd322da00c0203040fd32f022c092fd3304fd31f30fd33120,0xfd3324fd33302592fd31851c0fd321551233fd31741210ba0ba0b100f1b00ba0ba0ba0ba0e1300c02c03223320fd3243020ba020ba0e020b102e10c0200320ba,0xe36060ba2bae106062c0c02e052b1b15b1fd04a2dbfd325dbfd3302b61355b1b6b615120110baef202baed2c02c0ba2b122b12c02c02b1e0fd04a2dbfd334dbf,0xd3352b12b1c7ef202c7e124432423323434c7ea2e15252323]) c l6 n6
 have l7_10:=lSF2 rd7_10 689 rx6 (dH rP 1852 45 [0x1fd07c1e160126160fd07c10606b11311fd3361b121e021b11101e30110020e6fd33703010201020e2202e1c0fd08ec0c022c0fd073dbc01e122c0c05e11e0fd,0x8f1160600606c01311db1c02121101101e20e120e411011011001011010e0b1fd090b1560602206062255225fd3326152211201101fd0341e1606006061fd33,0x3311fd338115101e051d71e20110e120e4fd33930fd3270051050e01002b10e1202e0c0fd0912255d7115c051155dd5e01152255fd33ac000b1fd071b1b122c5,0xc5331100b19b1fd0719b199b1fd33a2b1b12922cce00cc06060220cc0cc06062b1b12002b1b120fd30bf9802b613b1b1211201100cc0e0cc20cc0cc0cc020cc0,0x220cc020cc0cc0cc020e12b12b12b12e0b10b1202b1b120fd30bf9800b1203040040e04204020300220430243223320430040203020e12e1052003200b10e0f,0xd0921010101010100220c4030c40201020e12b132211201102b1112b10110011020c000b10e0fd093c00c0020c000220c4202b12b12e10b1200c40c40c0020e1,0x2c0c020fd329db00c020e250e61fd33b11016060f6af6ab0b0066011250621120110551e100fd0940e4161101b1fd06c606022060611221e12b630b12b11fd33,0xc1920110e020e110fd33b1e00e0fd067fd068006060330606005500615221120110db52002fd33ab151fd095006060110606c0c0110e121151e10110e230e211,0x110e01fd096011b1b11b1fd07d1b1131b1b11b121e22239932b1b122112fd07d11fd07d2b1b13b122b11192311921b112b1211b11e16060c0d7151c02206603,0x55311210ba0110d755d73535c0115b11151c0151d7d71d7d71d7131e2335d75d73553511c0511b13d7d73c011c0d711d7311331191e1cfcf1cf1cf606022cfe1,0x606112c0c02da21da1fd04a2db11fd3172552b12b11da100110b1b11cfcf1cfcf1cf1cf1c0121e222cfe12c0c022112cf11cf2c0c022b111fd04a2db11fd317,0x21b112b1211c01e2c2c21c2c21c241c2c21c21c21e2c22c2e611c2c211c2243221123114211221151e1c0fd097006060220e0606553535001100ba11201109c0,0x2112a161e000414112112414616b143131142121151e30e320103010201020e6302fd33d101016072b6b5b6010b6fd1d1fd33efd33f0fd340fd27afd2c9fd1d2,0xfd2d3fd34107b6e4b3b6e03b6e03b6fd27bfd33dfd2cafd33eb6b6fd1d3b6e0b0b6d6b6d6b6fd2d4d6b6d65d6d6fd3415d6d61712775f0e771b9b91b9b02b923,0xb92fd27c11fd33fcdcdfd1d4cdcdb0b077cdfd2d55cd0b660b601fd340fd1d50ec16001600110e650e020e060b5060706010b30e1fd1d60e5fd342fd343bdd31,0x10c4fd1d7d3b60aa2b33b911afd342aafd1d8aab0ae0f8cae1f8caad65ad688aa772b311ddfd343ddd6fd1d9d6d6b0b0bcddd6dd5d6f0ed628282e233285859,0x28285fd1da225858788338fd2848fd2d68b027232325255fd2fd27532e05fd34475757397bb3fd1dbd4d4fd345d4fd2fe3b9d455d4fd344d4bb77b3b37d4bb77,0x355f2abbfd1ddb5fd286fd2d7b5fd2ffb5fd34633b5b5b3b3b555d1d1552b52b353e35e12d425b35d45d1d155fd1de55fd3475fd3003b95d45577b3f2ad4b373,0xf2ad4bd0708fd1dffd348b2fd1e0b55b0fd287fd2d8fd348b6b0b6b5fd301b6b3b6b3b5e1353b0e0b3b527b37b05b3b5b3b53e01b0fd3020b5503fd1e1b0d3d3,0xb0fd349b05b9b015b0b000b0b07e031d31e0b91e161b0b05b01e071bd3fd1e2fd2d90fd1e3b5fd288fd2dab5e0fd30333b5e2b0fd34ab5b0b0fd34bb0b02b52b,0x3b0b533b093e0b0b5e088b0fd1e4b5fd289fd2dbb5fd304b5b0b0fd34cb0b02b52b3b0b0b53b09b53e0fd1e5b5fd28afd2dcb5e0fd305b5b0b5e1fd34db5b0b5,0xb0e02b35b03bdb5e1fd1e6b0fd28bfd2ddb0fd306b0e2b53e1fd1e7b5fd341b0fd28cfd2deb5fd307b5e0b0b3b5b3b0b5b0b5b5b0fd34efd34fb0b02b52b3b07,0x7b0b0b5b532fd1e8b0fd28dfd2dfb0fd308332b02b0b0fd350b0e1b72b033b5bdb0fd3097fd34efd350fd35100fd1e9b0fd27afd352b0fd3535b0e2fd351b077,0xb0b0fd34fb0e00e450fd34bfd34c50e1550bbf2af2a05]) c l6 n6
 have l7_11:=lSF2 rd7_11 689 rx6 (dH rP 1590 57 [0x3b3b0fd30afd351b0f06fd2c9fd354fd351b03bdfd1eab05b0e6fd1ebb5fd28efd2e00808b5fd30bb50b50bd3b5b5b3b5b3b5b00b00e0b38b385b0bde1b5bd3,0x3b5b5b3b5b3b0b5b0b00b002b52b303e1b62070804fd355d2b0b6b6fd355b6b0b32b3b0b6b6b0b5b377b3b3b0b0f03b0b0b3233fd1eeb0fd290fd2e2b0fd30db,0xb03b03570511bbb0fd30e17700b90b0b01177b0b0fd1efb0fd1f1d4aad4e0fd356d4fd30fd4d42d42bbb35d45d4b0fd34bbbb03b955d4d4117355185d4fd1f2,0x5dddd5fd3575fd3102d425b35d4fd34455b0fd34c5b0f2a131d473f2ad4fd1f35fd27bb6fd358b6b6b352b6fd359b6b35fd31155d4532d4235b3b0fd34efd34f,0x5b0d45b37b3377b3b0b33b0b077fd2cab6b6fd35ab6b3b3b632b33b373b3b3b03b377fd1f455fd312bb5b0b077b0b05d45bb171277fd1f55fd27c8fd35b81b95,0x31fd35ccdb95fd31355b9b0fd35db7152b0fd3505b0231b97e031e281fd35e1e2b01b913121e451e0b017b62060f000f00fd352fd358fd35b2b14fd3531fd359,0xfd35c502b13f06b0d4fd35db000b6751f06fd351706606006121013101e4d91e0b0170e120e4cc0cc100fd345fd347fd3490e1410fd356fd35750010c0002cc0,0x50b001b00e7200cc0e15b30d4d45005080b300d4d4b00e08342060d932fd1f80d9fd354fd35afd35e0e620060e1202100d45b00e1310d4570010b3006011bb1e,0x1bb11b0b2161e00e220e6103040c940030051050e01900bfb10e75050e3323303bfbf3030e8200b10e1b502020e03007b3070e0fd1fbc9fd298fd2e3c9e0fd,0x3155055c9c9003e3b2b9fd1fcfd2e412b8161e00e4201030502001002b10e511030020fd35ffd36013b91fd29a31c0b011b01e0b01cf311b0f391e1c91e3b0fd,0x35fb0b01177b3b0b02233fd201b0fd29bfd2e5b0fd316b0bfb0b07b07bbb0cfb0fd3601b0b32b3b01cf11b377b3b3b01f031b0b3233fd202b0fd29cfd2e6b0fd,0x317b01b013171b0bfb3c9b3bf11bfc9fd361bfc9b07b075b3c9bf2233fd203bfbf5fd29dfd2e7bffd31811bf57c97bb1331e191771bb31191e0bb115fd204225,0x838538e12b78852fd29e8fd2e8832328255bb2e25255fd319237bb2e1755352535535fd3612853238bb8bb2b77275180606116060b911b0118101e03131e30e6,0x20060e1b50b9020031080e01300b32005fd2092258385328828e1fd2a38fd2e983232e052bb282725255fd31b2275bbdc352d0372235353e02bbfd3622bbbb87,0x870e620060e1202b90e03031008e00e2100b320e26606006121b911331101e481e181881b9b91b942b9882112811fd36384fd20a8e4fd2ea54848e2bb8e31b98,0x3184b95fd31cb9b08b7b983285112813182bb838e21188bb18181e2b01b91811bb1e031e181e0581e081e1da1bc1e27bbdcdc1d0391bb717bb1331fd20b22913,0xdada3bb77dafd2a411da121212121191fd31d137223119bb117311b5b2161e0004b2141e13112414616fd346431e0c21c21141b51151e50e120e611001011001,0x910010e211b0fd364b0b05b0b0191b033b0e011b011fd20db0fd2a5fd2ebb0fd31ec9b0b0fd365fd364fd09a13b91fd2a61b01e5315b011b01b1311441e0c91,0xe0b5c9bf55bffd3615bfbfc9c9bffd366bfbfb07b0733fd20fbfbf5fd2a7fd2ecbfe0fd31f1e1bf51e0331bf1e0fd3651e1bf177311bf1e221bbfd3621e4fd07,0xbfd2a91e2bbbb1e1b0121e02131e1fd2125445fd320009500fd367500d153e10e7b903d450e050e07bb00b3b30e01d10fd367fd09b1bb0e6200cc0e150b30f05,0x80b300d451100fd2135060660605fd321b921e3b3300b311b30110e0]) c l6 n6
 have l7_12:=lSF2 rd7_12 689 rx6 (dH rP 1165 13 [0x81fd368b20bd60bd07b5fd21401061b31108fd369108b30b373b3fd215010810810fd369b21b31131b910603d304fd217b500fd2aafd2ed0b00dab5fd322b50b,0x50b51b33b3b5e03030e0b37b3733fd218500fd2abfd2ee5fd3230e1c9500c93c9bb771fd36ab0b3c9130108d30bafd21ab5fd2b0fd2f0abaabab5fd325bab3ba,0xb3bd3b5b5b3b57b37b0bbb5b070702b52b5b3b00b3b523b33b093e010071b5fd2b110606116060b5e01e0b011b5b3121131e021e3066060063c7c73c90b3113b,0x3b311b30110fd21b3fd2b2fd2f13fd3263b5fd34a3e0c9010bcfd21cd331fd327b531806061160608811b01b31e03131e331b0fd36ab5b38b588060660826860,0xb5fd328b08e0b9b5b308b55fd36ab331188b38118b3201108b51310608d308b38b38fd21eb5fd2acfd2ef0808b5fd329b50b50b5b57070e0b37b37e0bd010411,0x500170017161b0fd2ad1e271e2bd01081e001b5fd2ae1e0bd3b51b001021610b31e55b01e2001b51e03b031060c4d30c4b50010fd2205060660605fd32ab92f0,0x620e05500b3311b311b30110bb51e030608d308b38b38fd222b5fd2b3fd2f2a8a8b5fd32bb5b3b5b3b0b5fd34db5b57bb7c9bfc9b37b37e01b5b51e0b5b5b011,0xb5b51fd36b1121e1bd101061e001b5fd2b51fd36811bc1e3b5b571e0b01b312117151e3bd101061e0015fd36b1b01e2b511b5bd01041e0b5fd2af1fd36911cf1,0xe3b5e01301021611b001b5b31171e3911bd101061e001b9151e25110e0860801b908108011d41b31e25113b9bb100c0bf7bf06040040e1f080e0300b00b90c40,0x8010c40e3b000c40c40e1d2d2c0b30306030b340fd360fd35ffd09a0e1b10e0200b00b30b003070b30e3b00b000c40e1fd36cfd09a0e08b3040c6b37b3dd1272,0x60404036040fd36041b31b3c0c90e0606006060bf5b0b0613b0c05c950e1bf11bf01100f0800f0800b0030c40c4010c40e1101010101010e030903b03b03113,0x110c991199011001100b100fd08d00b00bf0b00da0c00bf0e1b00b00b00b00bf0c00e020b10b0b0b1b0b0b1bfb0bfb00b0bf0bfb0c0b00b0da00c0bf00fd36d,0xbf0b04b3b0b09bfc921c0fd36e3b04b31bf1fd234c90e0808fd2b8fd2f31010c9fd32cb0b0b91b9b0c9bbc9f0500c9bb00c911bf0110e6b00d100bfbf0e050e1,0xb3b300880808001010bffd32db9b01b90081180110b08e000fd07b12fd09c0e6300f080e1b00d1b9030010013008bb008e00e01fd07bfd2b7101081e0010b911,0xb0118010e01e3]) c l6 n6
 have l7_13:=lSF2 rd7_13 689 rx6 (dH rP 1166 49 [0x81010011b01b9001e481e10180e530e0f08030b90101030e5330080b0bcb0fd36cb0b0b32b3b0b0b1b0b0f03b0b5b377b377fd235b0fd2b9fd2f4b0fd32eb0e,0xbf7b07bbfd236bfbfbb0606fd2bafd2f560bf26c960bffd32fb0b0b31c9c7bfc7b0bfbfc9bffd366c9bbb3bf2710b0bfe0bbb3c9130bfb30110ababaabab0b3,0x2b3b0babab377b3b31b5b0b022b3b0393b0b3233fd238b0fd2bbfd2f6b0fd330b0bfb01b01717121127041e03b3bffd36d8b08bf1330c906606006b31b0b9801,0x833b3b381308b301108e1bffd331b088bf8e058bfb0b0b31b02277b3b0b0b333fd239b0fd2bcfd2f7b0fd33211717121127fd3331130803b3020bfbf0e420e0b,0x10b5070b30e7705fd36e11fd09cd40abae2b3aab3babab3a393ab32afd09dafd09dbabaabae0abaaab0b0fd23bb5fd2befd2f8abaabab5fd334bab3bab3b5e1b,0x3b527b37b0bbb5b07bb7b0e0b3b523b33b0977ababaabab0b32b3b0babab377b3b0b5b3b0393b0b3277fd23cb0fd2bffd2f9b0fd335b0bfb03b037b07bb2112a,0x161e000dda1fd07c1e12112fd07c1dd616b11411fd36f1b121e021b111c01e62112b9b0fd36f1e0b006606b0020b06611b370b3b3b0130b0b30110fd23db0fd2,0xc1fd2fab0fd336b01b01e0b0bfbb1212121b7fd2c01e2bb1e40e320fd37003010201020e62023fd37000b9fd23f30606fd2c2fd2fb60603fd33700b5300b313b,0x3b311b30110ae02b0a21e0b32a2a72e1abc2e0fd0732e052212b911b006606006110b93b3b3b0130b0b320110fd241b0b0fd3381e15121212151e581e0211881,0x181e3b911b01e50e120e4fd37140081080e01002b10e120b5fd37100b9b5fd243b50e06066060b5fd339b5b5008800b331b9b311b30110e7b93080880e02202e,0x47b8dd2b0b011b32dd27722ddbc2dd52fd37223188bb3bbfd3723bb332e2fd2443fd2c4fd2fc3fd33a332202086fd245b00b00e5a0b308080b30e3fd2460e0b0,0xe3ad60e4a0b308080b30e6b000ab07010e015010c41e001051151e30c4c4010015fd09efd09e5211201100fd24700b700c40501020e110101010e0b70fd33b0,0x211201100110beb00e06066060b0be006776b311b3011012010f271a5101081120602086b00d6fd373112e0b0b0fd248b0fd3738b081b91b9b0fd33c11221123,0xb92b9113c4b007070b056067006b06060b02b0c400b0e056776b311b30660b0b01b9120602c40c4fd372258e322881b9b91b9b08b92112211b7885d77d61b3b3,0x1b0b0b377b3b3b0191b0b32b011d2cfb07b0cf7b0cfb0e0bc]) c l6 n6
 have l7:=(LNa (LNa (LNa l7_0 (LNa l7_1 l7_2)) (LNa (LNa l7_3 l7_4) (LNa l7_5 l7_6))) (LNa (LNa l7_7 (LNa l7_8 l7_9)) (LNa (LNa l7_10 l7_11) (LNa l7_12 l7_13))))
 have n7:881=rd7.length:=by decide +kernel
 have l8_0:=lSF2 rd8_0 881 rx7 (dH rP 5943 111 [0xcab4cab4cab4cab4cab4cab4cacaf09b4cacab4cae0f04f04b4fd0509b4caf0cf21f2cf2df22f2ef23f0bf24f10f0df25f11f26f12f13f14f15f16f17f1cf18f,0x1dfa1f2ff6bf3af3bf19f1ef30f31f3cfd0e5f6cfd0e7b4e1becafd0a1f04b4cabe9b4cab4cab4cab4cab4cacab4cacab4cacaf09b4cae0bef6dbefd0e9bef6e,0xbefd0ebbefa2f6fbef3dfd0efb4e0f3ef3ffa3fd0f3fa4f40fd0f6f41f42f32fd0fafa5fa6fd0fdf70f71fa7f72f73fa8fa9fd105fd106f43f74f4462266a44f,0xd10a664b42464636a6263462464f0c6442466846636a626862636af3e6a6434424b12424b1fab2424b1fac244f75244fd10e44b13424233234342e27272323b6,0x55b64cbb64cbb67cbb6c0cbb667cbb66c0cbb6c0cbb67cbb6cbf21b6cbcb4b64b6b1b67b6cbcbfd10ffadb667cbb66cbb47b6bcb6cbf3fb6cbb6cb44b1447b17,0xb1b147f454fae74f76f464f47f334e07f777e0f78b17b177fafb1f79797f289fd11c7b1fb0f7a7f48fb1fd1217fb27979364434463446364434e1cb3439343b1,0x344fd123344fd1243e14e034e33434e1f2c4e034434e23344fa34e134e2b133934334fb33447337b17b17737326ab12b1a62b186268bc7b1cb2442b12b12b12b,0x12b17fd1262b17fd1272e0a4a42ab1a2b128b182b1ab1f2dab1b1a8a828822882afd0f38a8bc247b144b128824fb44f7b2b12e0b1272728282e164e062434432,0x442234324e0f224e0244644263443244223324fa44e1344242b1242b124b1244f29244f49243234b1342434342b122b1227272392b13e11413171811911f0216,0x19161f0211f2e1f02138438e21188f02161986f02f40118f0237f4539834b1143b13b1b139119f4a81918f7c8b1191b18fb581171441e2fb6191f4b1916144fd,0x13114146b4148616843441484fb7f4c1484b1fd134149141fd135141fb83e01413141811411411f2314138438e21184fd0f6118434fae3483414d0e034114f7d,0x8fd138119881171191fb91263b12b1362b136263bc3b192b12b12b12b12442b1392b1392e03443274223b132b14b1f0b4b1b1344324722332bcf414bc4bc2732,0x243b1d0e0393922b122b12727232303306044fd13a064b404044034040403404400f24040040604060403040403040f420e04344044f7e044b10439043b104c3,0x343433934344f4d3404733707f7f00370bdc1c114141c11c111c111c111f101c11161c1161c14bd4bdc1bdc1bdc111bdc1c1f32fd0fa11c1bdc1e0f80f4e161c,0x1bd6c1b44f76f464fb3fb4411944f4d14f34f35f34c3f35f4f11f50f5111f52f81b11f481b1fbafd1481e2b1191b1191441614141614e06b4164e0fbb344144f,0xbc144b11419141b114c13e01413141411411411f0d14134434e21144fa5114434f4734431133414e0f057117f821171e1060fd14cc3f530c30c36b40c306060c,0x3f34f35c10b1f83f840fb2fbdb10b19fbe9f8509f54f55b1fbf0440c3c304c304c30c30c30c3c30c3c300f250c300404040404040c3fa6fd0fd00c30c34f334f,0x7b49f4a4f7d904f34f3544f05f8699f870f88f56009f570ba22bab1ba7ba6ab1b1f58ba6b1b42b1baaba2ba8b1ba2b1bab1f14bab1b1abaaba2b1ba68bcba62b,0x1ba8bcba2ba8baaf70baababc247fc0b1f5974b1fc12b127f7772b12b188fd13827f4f7f862b1b12b1c62b1b1fc22b1b1f5a2b1b12b12b12b1727f5b28282e01,0xb113171211b111b1161b1161b111f151b1138bc3288221122b1161bc26bcf71118bc273221912b12419142b131192b1b11b12b12c6b121171b1b11191b111b11,0x91b119161b11b1161b186168bc14391b1342b1b11b1b11b11f891b11fc32e01b1131a1211b111b111f161b1138a328822112afa7118bc27322b1119231192b11,0xb12b1b121171e1268c62c6862c68c66b4268b1c6f5c248fc42b1842b1b12b1b12b18f8a2b18fc52e07c6c67277228c682c6e0f17c6e078c682c688c622882c6f,0x728c68c627f7872b128f7c82b17f507f872b12b12b1b12b1727f5d28f8b2b180220b10b1060b1b1fc606b1b40b10ab102b108b102b100f1c0b1008080b1060bc,0x6080208020f730e0bc04b1f5eb1f5fb14b1fd16d0b12b1b1228820f51f8202b1ce0b12b1b1fd16e0b12b1b1fd16f0b1d52b12e0b1e0f8d2b10b10820b4e01b4,0x17171b411b411b411f181b41161b4161b47b4b47b477b47117b4fa811b4e1f8efc7161b4b46b4b47e2117711f88741f48147f607117b1b1f8d1b17f1f7d5f1f1,0xe2b1191b1191ceb1161ce1ce161ce8ce6b4168b1cef6114b1f621b1b142b1b11b11b11b11b11b1b42e01ce1ce1a1211ce11ce11f1d1ce1a8a828822112afa911,0x8ce2b1b122112f7f11f5621122b11b1e0f361e1060fc8d5fd1790d50d56b40d506060d5047f900fb2747f1fb40b179097b10b1b10550d50707d50c0d50c0d507,0xd500fa10d500c407070c40c4070fd1050e0d57e50f52707f5b7e0f5d0b17f1fb1b1f360f63700220b1070702060b1b1fd17c06b1b40b101b101b100f190b100c,0x40707020b1060bc0601020fd1060e0bc2772041fd17d140b1211201100b11b11b10b1211201101b1b10b191b1fc91b10b13e01c5131c51811c511c511f1e1c51,0x161c5161c538c538e21c518c5c5f43118c58c59fd17f161c586c5b4393839119331193419143981918f8b811f638b19fd180191b18fd1819f911b1fc91b11919,0x91b1b1161b11b1161b1c2b16b416b1b1bcf64147b1fd184fd1851b17b14f921b12b11b12b11b1b11b1c5c2221b117171211b111b111f301b117c2bcc22c27c22,0x1c21c2c2bcf7411c2bc27722b111fb92711f5721b112b121171b11b11b1fd0690609dffd18709096b40906060df043909340b18fca098b119c50b1b103309030,0xb10801901df00f310df00803080801080f440e0df393831130110811801100b1191b1fd069b6cbb6b65b63b6ab6acbb6a5b6acbb66a5b66ab63b6ab6ab6b63b6,0x3b633b633b6632b6632b63b63b635b6cb3e0733a3375b66a23e25353e0a933d65a75afcb7a23e1d62afd18a75afcc75d63d630c100c100bd0bd0bd0bd010bd0c,0x100c100c1060c106101010101010e090c100602060235353113031130031c1160c391150110021512050110021312030330c306060c3060929020c36b4069c10,0xc333025505fd18c2023303920330c300c300403040403040c300c30303040403030e090c3035353e1039330933505fcd00390e5800200f930030020a0b3080b3,0xe450e630040e150f94b90300a00b9300d6bb00ad6a0e0102aafd1901a2a0306606006b95ab900ab9b9d6a7aa1b3b3188b3aafcbaab32b311b3a11fcdaa8cea8,0xace0aa0a4aa4aa4a4a4aa4aa4a6a3a6a4a4a4a44a4ae36a2a6a24a4a4a544aa4e0a4a24643a4e6a54af0aa7a7a7a243a342afd19144afce447f0a7f0a0bec306,0xbe29020c36b4b0bec102a505a202b2be3903b0be2b70440c300c30040b20a0a0b2040e1b20b20a0a0b20b20e0fd0a20c30ab0b2ab2e10b0b20ab2af370f65a0,0xb2f38004004004040404010404004004060306101010101010e0fd0a3040060206024e211401410403161304d211d20110021412050110021312030c140bec1,0x6020206b0bec302a505a2021303120440c100c100bd0bd0bd0bd010bd0e1101010101010e0fd0a40c10ab04a411b00110a11f20011001100400400404030604,0x6040404040400404040060249064b40240404040e0fd0a5040034e03064e504e004024504420243034204c3d2fd06dfd06dd20f66f6700fd06dd2033b622b6e,0x24e074240226b660754e02332b04b04e03b6b630b0be606446060b043a3ae0b04b0433b0e1f953b039b00b0fcf00b32aa40a56b3633ab3b3a88b3aa4aab32b3,0x33b3a4a40a646a056006a433a33b005a0aa3883a43a3aab0331331bdbdb54b04b5114b041414e00b0c361601c14e23bdbd3440b0be60644b046060b044b03030,0xe0ab0a5b03b03e000c300400c10060e44040403040e040e040e040e0be0e090e0404050a003900b0f680e430e1b04003033bab3b3bae00b32aa40abeab32ab32,0xae0bbb3b3a393ab32ad2ad2aa3baba30606aa60a96a40af1b3b0af963a4ab0a5533ac60f97a0a33aabbb302844b34280be066060063b0b03e0aa0fd19e5033c6,0xb3b3c688b0b327b075b3b333b3f37d2f20d2c6c63883c6c65c6b0b055a3a3bc59bc0e4800200400be0020a0b3080b30e650e490040e1b00f9930400a003900bc,0xf9a00abca0e0771221b4b427722112f6511f6605be414015454b4b47b4b4706065b460603b03b0a0a0e0bc353aa102aa41a2a0be0a646a0be60063b0a300a33b,0xcab4aa1b3b3188b3aab3b311b3a11f67ae088ceace0aa0e0500400400be0e490e040b0030b4030bc0e65070203020e6300bb500a0e5c4070b300200400be0020,0x10b30e630e490040e1b03005a00bc0030e0102bc44142bc0be066060063bcb0f69b0bc34a55a003e11b3b31c2c2b377b3b3da191dab32f3811d2bcbc3c2c23c2,0xc29d8dadabcbc0330b6cbb6b6cbb64cbb64cbb6cbcbb66b05b662b65b62b6b0b6cbb6cbb6b622b622b6622b6622b62b62b62b62b62b7b6cb2e3b042e0b0b74b7,0x24b0fd1a24fd1a3b022b0543b6622b03b0322f9bf9cb0fd1a6fd1a7fd1a8b0d12b72e0b725252b02b00b400b400b40b40b40201020b400b400b4060b40610101,0x101010e0b70b40060206022b7b7221120110031fd1a6130fd1a92112021120021b416050110021312030220506060d5060b729020d56b403fd1aafd1ab0d1fd,0x1ac306b7b4052202b7303220220d500d500c40c40c4020c4020d500d50c40c4020202020e0b70d502b7b722b7b720fd1adfd1ae02b72e0b702b72200b720e620,0xfd1af002003040b9040b9070e840e2200b40e14050b3080b300f0e440e0f0e5b5c113313b5b0fd1a2b5b539bdbdb511b5b511fd1ad0b52b51fd1a6012b5c9fd,0x1b0c1c1bdc1b5bdc1c10606b5c16060b5b54040e0b5b5b3b5b3b5b38b38441024f06fd1b11434020660600600b354b3b388b34c1741b9b91b9f064fd1a344b93,0x447117f0611fd1ae4e17454540440f0e500200fd1b200d10020e0b40e0be0e020e0b40c100bffd1b300b32008fd1b400b320e6b00304030bf0e4c30e3bfbf004,0xbfbf4bc84584584bc8858682868e5bc8bc84e26828672874848874b054f9db075587545848874b04b082868b48282838382758bc758bc8bc8e05878778780ce,0xce00808080801080ce00ce00ce060206101010101010e0fd0a60ce0060206028558c811c80110031bc130fd1b581180151050216120b40110021312030b450,0xbc00bc00808080802060bc0608080bc00bc0505080500602bc906bcb402cc080e0fd0a70fd0a80855803bcfd1b6530bc588f270fd1b750028b482068bc8e0bc0,0x558050283038205508f270b5c113313b0b03bdbdb511b5511fd1b705581bc0158fd1b8bcc1c1b5bdbdc1e006065c16060554040e0bb5272728284400500bc005,0xbc0e4b00304030bf0e850e0b40c10075002bc008fd1b9002bc0e4c30e1bb50040bb52e0ba22baa8bcabb88bcbc283832abb8a8bcbabcbababcbaabaaba2ba6,0x8ba62ba8baabaababa2ba2ba2bcbabc2ba2ba2ba2b7baf1b227bc7bc22588527bb7bb25c62bc2bc282828b4c6b483262e072287857582853832575878bc28c66,0x26852e282825bc2828c6c622c6878c682882c68c6872c62e2c625c6c62285825757528fd1ba2bc8221b9b91b98b0b9882813182b7bb11808581301388bc88288,0x2880606b7c56060bc8488bb8e1fd1ba28bc828852020e02200300bc0030050e450e0b40bb040085002bc080e680b90801020e6200880020]) c l7 n7
 have l8_1:=lSF2 rd8_1 881 rx7 (dH rP 5314 83 [0x4f0222983984f02389863e0628822332f028f02832324622862e74294f022e27bb392e0332239b03b0fd1bb2285852e13e1267bb8d27bb8d22e272723230c500,0xc500808080201c502c50c500c500c5060306101010101010e0b70c50060206022bbf01221120110031d2130d2211201100215120502112002131603022030606,0x9060d229020df6b403d2d20d2bb302850522068303220220df00df00808080208020df00df0c40c4020202020e0b70df02bbbb228820d2bb02e10bb20028220,0x1e03313b0b53b5e1bdbdb511d20b5281d20128d2d2c1c1bd11bdc1c10606b5c16060b5b53030e0b37b37b33b33e000200d200d20020e420e0b40c1070b300390,0xb320e7b0fd1bb00390bf0bf040e430e3bfbf0030ac622c6838a32c688c628c6862e062332a8a83232e28622a62e3c625c6c6227532533753385233235353e02,0x232322bc7275223633228fd1bc758fd1bd7523230bc00bc00c20c20c20c201c20c2c20bc00bc00bc060206101010101010e090d80060206023bc3c8311301100,0x31bc1309c811c8011002151205013103021612030330bc00bc00c4030c40f27010f2702060bc060bc00bc01010101010100602bc906bcb4020090fd0a903bc3f,0x2731130319130bc0110f2711f2702151205011002131206013103033121e2bc1717121e301311501311bc1b411b410606116060b911b02010e01e300300bc003,0x50e43030075002b7030e4b40e0be0e030e0b4030b90101020e42003300200b4e00beb4ca00be0b40c40c40a0a01010b4b400be00be0be0be0a0a01be0bebe0,0xb4b4101010101010e0fd0aa0be0af9efd1bfafd1c011fd1c101fd1c210fd1c3a11fd1c401100110bec1bdbeb2f07b2c1bdc10b2be0b0beb2e03c9fd1c5bec9be,0xbeb2fd1c6b2befd1c7fd1c8bdbdc1c1f6dc1c10e0606bdc1bebd6060f07c100fd1c9fd1ca0c1fd1cb0fd1ccafd1cdfd1ceab8b2b2b80c1e0b2bd06bdc1bdbdc1,0xbdb2c1bd4c1bdc1c1bd6c1c1bd6c1bdc1bdc1bdb2bdc1bdc1bdbdb2bdb2bd6b22bd6b22bdb2bdb2bdb2bdb2bdb2f07bdc1b2b0c3beb2b0fd1cfb2fd1d0b0b2e2,0xfd1d1c1b2b0d1c92b05c95b02b02b23b23b02c1b4c1c1b23bd6c9b2b2fd1d2c9fd1d3c9fd1d4fd1d5b2fd1d6b2b2c1c10660600600afd1d7b2ab8b2b2b80b2c1,0xc1b2b20b4be4b2b2b93b94b240b93b20b2bebe77fd1d8b2b2b93b9beb2bb4e0b2fd0e9b2b20044be4b24fd1d9b20b2b20fd1daae25ae0b4afd1c5a70abe0a5ae,0x2aafd1dbfd1dcaab8bbab4aaf6eaa0e0606ab4aa6060ab4fd1ddaafd1cdb2afd1defd1df0e1ab2ab80b4a0ab4aab4aab4a7ab4aab4aab4a6ab4a6ab4ab8ab4a,0xb47ab4ae36a2a6a2b8ab8ab4a5b4b4aa757a5a37573a5b877b87575a55ab8ab8afd1e07a75a273a3b82ab47b4a276b8bbb8bbaab406606006afd1e1ab200ab8a,0xb80b4a0a2aab32b3aaceac9afd1d80b32a0abeb3a8fd1e28ab3288aafd0ebaa008cea8acefd1e3afd1e4fd1e5001e0b2b93b9c51c5b9b2b2b98fd1dbbe80b8be,0x13beb8fd1e6b8b8288c51fa2b210b20c506068118b20b206060b2c5b2e7ab2afd1e7ab2fd1e8b2afd1e9b2fd1ea0e0b2f0300b2b800bec50c50be39030c5e00,0x3befd1c60beb230beafd1dc0beafd1e2bed8fd1e6d80c5c50c5c5f6f00c50c50c50b20a0a0b20c50c5c50be0c5b20b20a0a0b20b20e0fd0ab0c50afd1ebb2ab2,0xe10fd1ecfd1edb20fd1eeafd1efb2afd1f0fd1f10fd1f2a00b2f030c5c533c5c53c5c53c5e233c5e23e1c53c53e2c539c5c5339393e2939e03399fd1f3fd1f4f,0xd1f5fd1f6c53f033b8b2306606006b8fd1f7b8b2ab8b8a0e0b2b80be2c2b8b32b3d8c2b1b2fd1c7beb2b3b8b8b30b32beb8fd1e60b8bec2c2bcb8f3db8b80c20,0xc2c2bcbec2c20c20b8d8b8fd1f8fd1f9b8fd1fafd1fbab8ab80fd1fcb80befd1e6c5c50c2c20c200c2b8fd1fdb8fd1feab8b8a0fd1fcb800bed80c20be2fd05d,0x20d8c2d80bbbefd1c80bebebb02abb0bba20c2c20d8d8fd0ef00d80d80c20c20c20c20c2d80be0c2c20c20c20c20e0fd05d0d80afd1fffd200a0fd201fd202f,0xd2030fd2040fd205a02c2c2bcc222c22bb2bb2e1c2b72d8c2d8c2c2d8c2bbc2d8c22c2bcc2d8c2d8c2c22c22c22c22c22fd05dc2d822bbbb2bbfd206bbfd2072,0xbb2bba26ab32b3a640b32aafd2080abeab32b9b2ab9b3aab3b3ab93b9ab3266aaf3eaa06ab40abe664a660af076ab40a4ab2ae1b8fd209aab8fd20a0afd20bfd,0x20caa0fd20db2ae0b2b2f9ecbb6fd05e252cbb6cb3fd1c9b0fd1cfb0fd1d9352fd1dd757fd1e32b70fd20ebefd1cd75075fd20ffd210fd2112fd1eb393fd1ff2,0xbbb6b6cbcbf3fcbcb0606b6cbf9eb66060fd05ecbb2ab2ae0fd212fd213fd214fd215fd216fd217fd218b2b2fd219fd21afd21bb8fd21cb2fd21db2fd21eb80f,0xd21ffd2200b903b2fd221fd222b9b23b20be06606006aab2cbb8b2b2b80b2fd223fd224b2b20fd225fd1bf4b2b2b93b94b24b9fd1cab2fd1d0b2b2b9327722b2,0xb93b9fd2002bb4e0b2fa3b2b244fd1bf4b24ab2b2ab2e0fd226fd227b2b2b302aa5b3a2a0506606006acbae0b8ab80fd228a0a2aab32b3aab13b0a3b3aa5aab3,0x2b3a393ab3288aafd0f3aa8bca8af9daab2afd229fd22aab8fd1c02b8b8b32b34b840b32fd22bb8fd22c0b8beb8b32b9b2b2b9b3b8b8b3b3b2b93b9b8b324e0b,0x8fa4b8b8060644fd1c046060b84b8b2ab8b8ab8b80b8fd22dfd22eb8b80fd22fb2b8e0b2b2b8b8b2b81e0b2b93b9f021f02b9b2b2b927722b2131fd1f82bb0b2,0xbbb213013fd230b2bb88f021f40b21060681186060b2f02fd212b2b2b8b2b8e0b2e0fd231fd232b2fd233ab2afd234b2b20b2fd2350103b2fd236fd2371b23b2,0xbe0b26b46b20be6b20f070b26b4b8b8ab2fd238fd239b2b2afd23ab2b20b2fd23bfd23cb2b20fd23d1e0b2b93b9414b9b2b2b927722b2131fd1f92bb8841fd0,0xf6b218118b24fd213b2b8b2b2b8b2e0fd23efd23ffd240b2b2fd241b302b9b23b3b82b90306606006b8b2ab8b8ab8b80b2b80fd1c12b8b8b32b3f0fb8b1b9b2b,0x2b9b3b8b8b3b3b2b93b9b8b3244bcb8f41b8b84bcfd1c14b8f0fb8b8b2b8b2b2b8b80e230e0400300b400c300600b2fd1d100b93070d400b9300b2bb0e1f420e,0x2b400be0e5f0700b40e1b20fd2420a0b20b800c3b2e00e01e0fd05f393c11c13c1b03b555b5b5fd1ec191fd201b5fd206bdbd4e0c11f32c11bd1c11fd1c2bd06,0x6bdb2fd05ffd05fbdc1c1b26060fd215fd226b20b2fd2430fd24400fd245fd246fd247fd248afd21fafd249fd24ab2fd24bb2b8b2b8b2e0c1fd1c2c1bdb2fd0,0x5fb2bdc1b23c1d3b23d3fd1ded3fd1e4d3b2fd1edb2fd1fafd2024e0bdc1c1fd0fabdbdc1bdc1b2bd4bdc1bdc1bdc1bdb2bdc1bd6c1bd6bdb2bdb2bdb2bdb2bd,0xb2bdb2bdb2bdb2b2fd214fd216b2fd227fd229b2e1fd243c3fd244fd24cb2b2fd24dfd24efd24ffd250fd251fd252b2fd253b2b2c1c10660600600afd254b2ab,0x8b2b2b8b2c1c11e0b2b93b9414b9b2b2b9f0677f06b2b2131fd203b2bb4e01fa5b214114b24fd217b20b2b20e0c300b40060030e0b40e0be0e0f070e0b40c10f,0xd2550a00b2fd25600b8fd2570e490e0c300b0d10039050bf003900bffd2070e1fa60e3fd1c30e1fd06000c30fd231fd23e0fd2430fd244b200fd258fd25900b2,0xfd25a0e0c3b4b4060300c36060fd25b00fd06000c3fd243fd244c10fd25c0fd25d0b2fd25e0fd25ffd2600fd1c3c300fd06000c303fd1cbfd1cc0b2fd1da30fd,0x1df0fd1e50b2fd1ee0fd1fbfd2040c3c3fd0fd00c30c3040b204040b204b20b204040b20b20b2fd218b2fd22ab2b2fd232b2fd23fb2fd261b2b2fd262a2baab3,0x2b3abab13c9a30b32aafd2630abeab32ab32ae0bbb3b3a393ab32babaaaf70aa06ab40abe6aababcaba60af076ab40af1bafd264afd265b2afd266afd219ab8f,0xd240fd24cfd261ae0b80afd267fd268aa0fd269ab8ae0fd26a1e0b8b32b3fd0571b1b9b2b2b9b3b8b8b3b3b2131b8b320b32b213013b8b3288bc1f71b8106068,0x1186060b8fd057b2b8b8b2b2b8b2b2ab8ab8e0aab2b80b2b80102aabb1a2a0bb06606006ab2ab2ae0b80fd26ba01e0ab32b3a1b1b9b2ab9b3aab3b3a131ab328,0x8a1fa7a18118afd0acb8b2e0ae0b8b3028fd26cfd26db3b8280be06606006b8fd26eb8b2b8b8aa0fd26fb80fd1c42b8b8b32b3c6b8c63fd1d2f373b8b32b8ddb,0x85b3b3fd1e7393b8b3288c6b8f72b8e0c68c6fd1c48b8c6fd21ab8fd233b8fd24dfd262ab8ab8b8fd270fd271b80e220e0b10c90500200b400500600afd1e000,0xb32008fd1f300b320e1f730e2b400be0e5f0700b40e1fd2720fd273b20fd2740fd24500a00b8fd27500b8fd27600ab8a0e01e0fd061252b41b47fd1d3f657277,0x22fd1f21fd1f41fd2052bbb4b4cebcceb41fa8b41b411b40606fd061b46060fd246fd258b2fd21fb2fd277a0a0e0fd278fd279b8b2b8b2ae1b406606006afd27,0xaab200ab8ab8ab41e0ab32b3a1ceac9a5b3aab3b3a1fd1f51ab3288a1fa9a18118acefd247fd2590aa0e0500b40060020e0b40e0be0e0f070e0b40fd27b0b20b,0x40b20b80e450e0d50fd1d4030075002b7003fd1f6002bb0e1fd1050e5fd2480fd26afd27000a0fd27c0e320e0b10fd1d5030b80b300200b4003006001900b320,0xe1fd1060e2b400be0e5f0700b40e1fd27db20fd24a00b8a00b800b80e01e0b2b93b9c51c5b9b2b2b92bbbb22b2131fd1fc2b788bcb2bcc51f43b21b2c5811806,0x6b2c56060b2e6fd271fd278fd27cab2fd27eb2afd27fb2fd280b80b80e0b8e0c5c506606006b8b8fd281fd282b8b8b2fd283ab8b8a00b8b21e0b8b32b3d81b1,0x3fd1d6f383b3b8b8b3b3f031f031b8b32c2c2bc1f74b81c2e011c2b8d8b8fd241fd24bfd25ab8b80b8b80e0300b40060020e0b40e0be0e0f070e0b40b20b20fd,0x2840a0b20e430e0df0b20b90bb020013002b70e1f440e5b20fd2790e0b80c4c3c34c3c3c4c3fd07f404be0b0be4e03c9c4bec4beb0b0c444c3c30e0606c444c3,0x6c3b4060c4dec4c30011fd2851fd2861c32c4fd2872211204661c30c34c344c344c344c34c3c346c3c346c34c34c34c34c34c34e0c344c346c3b4c3246c32f,0xd07f94c34c34c34c34c3fd07f4c3c3b0c1be4b04b04b0fd2884fd289b04b0fd28a4fd28bc3c92b05c95b02b02b03b03b024346c3b4c3c3c9b0b0fd28cc4fd28d,0xc9c4c4b0fd28eb0c4b24e0b9c4b934c34c30b93404bebe77c47b9b974e1060600c44e0604de64b40e0c44002fd28f422112041b4640c31141fd29014ae1d52a2,0x5aac4a702be0a52e2c4a2ac4aa0e0606ae0c4006ab4060adeac4ac44afd291c400afd2921121120610ad5225aa5a72d5aa52ad5a6a5262c4a2ac4ac47252e052,0x25a65b422a622592e15255d522772a37573a527727575ab452bb2e052752fd29372273a32e176ab4752bb2c4ae02b1b32b322ac4ac4a250b32202beb322b388a,0x2060600a88c4602de62b40e02c42fd29442fd295c40021120160221e0b211df1e0311b01b91c41201be0131e021e0c40e060611810061b40601de11411d21c42,0x11fd296001106101b811b11e0211c417121b3113012101be1e0206060011c41601de61b40e01121121c421120e016011ae064b32b3260b32a2fd29702be2b32b,0x94ab9b322b3b3b9b9b366a20606a664602de62b4024242e11fd298122fd299021fd29a120fd29b42e044f9ecbcbb6cb2fd0ad25b63b0b0327720fd29cbec4750,0x75c4fd29dfd29e2332b6b6cbcb0fd29fbe606cbb4f9eb6b6cb6060fd0adcb4242e0fd2a0fd2a1fd2a2fd2a3fd2a4fd2a5fd2a644fd2a7fd2a8fd2a92fd2aa1fd,0x2ab1fd2ac201100b93c44fd2ad04be4b93fd1bfb24e0b9fd0aeb934b944b927722b9b924406606006224cb2112041fd2ae140fd2af44fd1bf4e0fd0ae42442d2,0x44fd2b0fd2b1440b32a250252b32ae02b1b32b3223b0a3b322b3b322b388066060062cb2e01120110a2a88bc2f9d2242fd2b2fd2b322fd1c0b8424b32b3220b3,0x2c42fd2b402be2b32b944b9b322b3b3b9b9b34e020606fd1c04e0606024112e3021fd2b5120fd2b641124422d221b211f021e031e0b0fd28811b9317121e101b,0xb11301311bb1e0f0206061181606011fd2a0d241e021e0d21fd2b71fd2b8211fd2b911011001311fd2ba01be1131b21141e031e04fd28911b9317121e3066061,0xde016b41211fd2bbfd2bc112fd2bd11011fd2be110fd2bf141181e0fd2a141141e041fd2c0fd2c11e0]) c l7 n7
 have l8_2:=lSF2 rd8_2 881 rx7 (dH rP 5662 65 [0xb32c4b930b932b32fd1c1b8f0f2b1b32b322b9b0b0b9b322b3b3b9b9b34406606006112e30110bc2fd1c144bc2f0f2141d2d2220e140e030e0c3040b9070c40,0xb9070ecde00b40e110fd2c202010200c31140e01c111c11e091e0b0fd28a1139151b51e301361601c111b41c1c11fd1c21bd101be6061b41e0de11c116060fd2,0xa3fd2b0401fd2c30fd2c400fd2c511fd2c6211fd2c71e7c1fd1c2c11c111de113fd285fd28614fd29031fd2911fd2951e231611b4c1b41c1bdbdc114bd4bdc1b,0xdc1bdc111bdc1fd2c8161bd6c114141c11c11e54fd2a2fd2a44fd2b1fd2b2411d2fd2c3c3fd2c4fd2c911fd2cafd2cb11fd2cc1e101311b401c16161b21141e0,0x31e04fd28b11b93171f061e3016b4610be6006001fd2cd121e3c1141141e0fd2a540140e040e1c30e0900c303050bf030bf0e6de0e0b4010fd2ce02001fd2cf0,0x2fd2d00e3fd1c30e3fd0af00c30110fd2c30fd2c4400fd2d1fd2d200d2fd2d300440fd1c3c30c300fd0af003c30430c40c40c40c4006060e0fd0af00c3fd2c3,0xfd2c4c10fd2d40fd2d50d2fd2d60fd2d7fd2d80c300c300404040404044040404040404fd2a64fd2b34d2fd2b74fd2c0d2fd2d9d2d2fd2daae0bab1b32b32ba3,0xc9a30b32a2fd2db02be2b32b3a2bb22b32b322b3babaa206062aabababc602de62b402f1b2fd2dc2fd2dd42fd2de2fd2a722fd2c1fd2c9fd2d91122021fd2df1,0x20fd2e021122fd2e11b811b11e0211b01b9121b31e10121130131121e020606118160601e0221121d221e021e2011001211bb01bb1121a11b11e0211b01b9121,0xb31e3066060061d21412110110121181e0211d211210b32c42fd2e202be2b32fd1c4b8c62c6b32b3223fd28cf203b3fd2922522b32b322b388026b4620be6006,0x2fd2e32411220110c622c6fd1c488c62c6fd2a82fd2b82fd2cafd2da21212fd2e4fd2e520e1b10e0200c40500d5020b3020b30ecde00b40e1fd2e60fd2e740fd,0x2e80fd2c5001001fd2e9002fd2ea002e00e01b411b41e0511fd28d171175112b71e301261601b411b41b411b4101be6061b41160601fd2d1411fd2eb2010e01e,0x501211b401b46161a11ce1e0211c915112fd29311b321e3016b4610be60061fd2ec14001e421181e1fd2d20120e0bc0e1d50e0500c403070203020e6de0e0b40,0xfd2ed040101020e7fd2c60fd2e1fd2e40020fd2ee0e2b10e0200c403020b300df01010ecde00b40e1110100110010010e01b211c51e0311b01b91bb121e031e0,0xb71101261601311b41c51c5118101be6061b4116060d211d2411d21fd2e51fd2ee21fd2ef11fd2f01fd2f11010e01101211b40136161b811b11e0211fd28e131,0x21b31e091e0211016b4610be600611fd2f2fd2f3114fd2f41212001e021c211c21e0211fd2d3120110e0bc0e1df0e0300b00b90c40201010e6de0e0b40d2040f,0xd2f502010e71010e010646e04664e0fd2f6664b424646364626362e24664466364626462636464634424b12424b1fd2f72424b1fd2f8244fd2f9244fd2fa44b1,0x3424233234342e25252323b6cbb6e0cbb64b64b65b6c0b665cbb66c0cbb6c0b6c05e04b64b6b1b65b6cbcbb665cbb66c0b69b6cbb6cbb644b1445b15b1b14dbf,0xd2fb4fd2fcc04fd2fdfd2fe4fd2fffd3004e0c0fd3015c05fd302b15b15c0fd303b1fd30459c0fd3059fd3065b1fd307fd3085fd309fd30afd30b5fd30cc09c0,0x9364e0634e434434e23343e1446364434e1cb3439343b1344fd30d344fd30e34434e2334e234e2b133934334fd30f344c0335b15b15c03c03265b1462b14b14e,0xf9d4e125422b142e2b146265f9d5b1cb2442b12b12b12b12b15fd3102b15fd3114e1245224b12f9d4f9d4245b144b12b1424fd3124fd3132b12e0b125252b12,0xb14e3264e0624344324422332e244644263443244223324e1344242b1242b124b1244fd314244fd315243234b1342434342b122b1225252392b131f02414f021,0x4f021391b11b11e2619161f0213e0443b14db4b1114dbf02161946f021143dbfd2fb39b134b1143b13b1b139119fd316b1191b1fd317b1b1191b1dbfd318b111,0xdb1441e2fd319191fd31a1916144fd31b164b41414414414413414141e2331446164434414e0fd31cfd31d14e0b1fd31e149141fd31f141fd32034434e211441,0x1434fd2fc344341434b134114fd321b1fd3221195b11151191fd3231263b1362b14b14e0f0f34432c0422332e2b13626393b192b12b12b12b12442b1392b1393,0x44324c022332f0f4f0f42c032243b134b1393922b122b12c02c02323040e04044fd0b0304040404030033040604060403040403040e1344044fd324044b10439,0x43b104c3343433934344fd3253404db33505fd326003db01c1bd1bdc114c114c11c11c11e2c19161c1161c14bd4bdc1bdc1bdc111bdc1c111c1bdc1c1161c1b,0xd64fd2fdfd2fe4fd30ffd312411944fd32514fd327fd328fd327c3fd328fd32911fd32afd32b11fd32cfd32db11fd3091b1fd32efd32f1e2b1191b1191441614,0x161414414414413414141e23314461644344144fd330144b11419141b114c134434e2114411434fd2ff34431133414e0f98db115fd3311151e10c3990c30e0c3,0x4040404040400c390c306060c3fd327fd328c10b1fd332fd3330fd30cfd334b10b19fd3359fd33609fd337fd338b1fd3390440404040404040c300c304fd3004,0xfd31349fd3164fd321904fd327fd32844f98fd33a99fd33b0fd33cfd33d009fd33e0bab1bae0f1bbab1bab1ba6c0b1b1fd33fba6b1b42b1bac0b1ba2b1bac0ba,0x2e1dbbaf1bba2b1ba6b1f1bba62b1bac0f1bba2bab1baf1bbaf1bba24b1fd340b1fd341b14b1fd3422b12c0fd301c02b12b1e0fd3222dbfd329dbfd33a2b1b12,0xb1c62b1b1fd3432b1b1fd3442b1b12b12b12b1c02c0fd3452b12b11b1b11b1fd0571b11315121e261b1161b11223993255221122b1161926fd05711fd0572532,0x21912b12419142b131192b1b11b12b12c6b121151b1b11191b111b1191b119161b1161b11b1b11b1fd0ac1b1131c0121e2221b1c0616c0be14391b1342b1b11b,0x1b11b11fd3461b11fd34739932c0c022112fd0ac11fd08f2c0322b1119231192b11b12b1b1211c01e126c6e062c6e82c6e02c62c6c62e2c6c6626c6c6245fd34,0x82b1542b1b12b1b12b1b1fd3492b1b1fd34ac6e12c6e122c6c62c6e125fd30252b12b1fd31752b15fd32a5fd33b2b12b12b1b12b1525fd34b2b1fd34c2b1b10b,0x10e0fd0a8cc0cc00b1b1fd0b120cc020cc00220cc0cc0b1060be060cc020cc020e24b1fd34db1fd34eb14b1fd34f0b12b1b122b1b120fd32bfd33102b1ce0b12,0xb1b1fd3500b12b1b1fd3510b1d52b12e0b1e0fd3522b10b10b1201b4b41b4b41b41b41b4b41b4b41e2b45161b4161b4e711b4b411b4e0161b4b465e211c0511f,0xd33c541fd309145fd353c0115b1b1fd3521b15fd3545d5fd3541e2b1191b1191ceb1161ce161ce1cece1cece1ce1ce1cece12ce1e2221cece616cece14b1fd35,0x51b1b142b1b11b11b11b11b11b1b4cee12cece22112ce11ce2b1b122112fd32611fd33d21122b11b1e0fd3561e10d5b7b70d50e0d550c00c0050c00c000550d5,0x6060d5045fd3570fd30c545fd354b40b1c0909c0b10b1b10c405050c40c40c00e15e2db5c00fd32c50c0fd3455c05fd34b0b15fd354b1b1fd3560fd358c000b,0x10e0fd0a9101010100b1b1910100220c40c40c0020b1060be0601020e12c0c02041fd359140b1211201100b11b11b10b1211201101b1b10b191b1fd35a1b10b1,0x1c5c51c5c51c5131c51c511c511c5133161c5161c53c5c53c5e21c51c5e011c5e0161c5c56393b1391193311934191439b1191b1fd34cb111fd358b1b19fd35b,0x191b19fd35c9fd35d1b1fd35a1b1191991b1b1161b1161b11b1c21c2d81b11b11c01211b111b11221b1c2616b1d814b1b1fd35efd35f1b1e04fd3601b12b11b1,0x2b11b1b11b1c5dbc2d8c22c2c0c221c21c2c2d811c22c0c022b111fd3232db11fd33e21b112b1211c01b11b11b1fd0960df9b70df0e0df101010101010033090,0x6060df043909340b19fd36109b1b119c50b1b10c4030c40c4010c40e1393b131130110b111b101100b1191b1fd096022046b4020429060366043302660b42202,0x3303220be040be0404004003606302606206060be0e04606060606060e090402432233204302e1052003204fab2294344324522332fd2094fd29843232e64294,0xfd2f7225b7392233239392e252523232663622623232e23236fac669636462656fd20a6fd2996626262626296fd2f82259329393925251f75229134432452211,0x2fd20bfd20c11fd29a4fd362be161be46121212121e391fd2f9116129916fd363b41225b73922112331139331c1139c32112e01125221b412551e22131213122,0xbe06060be060929020fd3646b4039c10c333025b40522023303220220fd10e00900403040203020fd20d00fd29b0303020202020e090fd2fa02532233203933,0x2e1025220032077b622b63b02b6273b6e062332fd20efd365fd29cfd366cb5fd10f55b0b077b675075b6cbfd29fb60b605cb4a4ae0bb5fd367544bb55d6fd36,0x855f0efd369d605fd36a00550602020603cbcb02b6602a503b6602f0e303d620be0fd36b0be0fd36c0cbcbfad00cb0cb0b6cb0beb60b6505b60b60b600cb0be0,0xb60b60b60b60b60b60e0fd0b20cb0a54a4f0e4d60fd36d40afd36ed6ad6fd36f05a00f0ed60c0f4522982882bb87823328338fd2128fd2a082e1b0272e23232c,0x29c0fd2fb23e029252259fd3702293228927272bb2339227bb9b732e1bbfd3717bb7bb35523237397bb3383832523522853252b72e035935fd3723554fae225,0x8288258782332fd2138fd2a182e14242e24254fd2fc23e0259225252727252dc335225fd37375752392bb3f76b05bdb0bdfd36dbdb0bdfd214fd2a2fd374b6b0,0xb6bdb5bdb51313b0fd2fdb62b623b5359b5e1b0b0b535355b0e033b0b02b0b7727b05b0b5fd3751b019b5b0fd376fd3771b01fd378b0e0b77152127b052323e0,0xbdf46bdbdfd0b3bdb5bd5bdfd367bdb0bdb5bdb0bdfd215fd216bdfd2a3fd2a4bdfd379bdb0bdbdb5bdb5bdb5bdb5bdb5bdb5bdb5fd0b3bdfd2feb5bdb5bdb55,0x99b5fd37ab5e0fd37bb55b55b52fd37cb0b525fd37db5fd37eb0b0fd37fb5fd380fd381fd382b0fd383fd384b0d1b0b7fd385b7b0b52b0d1b5b0b5b0b5b09b5b,0x95e034343e22737275533935355fd0b34f473354547454747334fd2174fd2a5443434343e24354fd2ff3e179337557577533575d175757373b0b6b6fd387b6b,0x252b0b6cbb0b0fd0b32b0757b02b7022b075075b0b0b72b0393b02bb33f33b00404fd218fd2a64040b0fd3003bf3b0e23b03533b0e1fd3883b039b0b00d1b0b,0xfd389fd38a0c0f77229c03b0b032f8cbc2bbfd36e77bbf8c2332fd219f8cfd2a7f8c3232e092bb2b0272e2c029c0fd3012237bb33992e253935923b0fd37a39,0xb03e02552bb2bb2bb3e09392bbfd38b7bb7bb232325252e2375235323e02755925925255f7822553b0b035fd36f77552332fd21abcfd2a8bc3232b0272e25255,0xfd3022e2359fd37035253b0fd37b35b0253e05325fd38c75752392bb3b6fafb6b65b67b6b0b62b67b62b6b0b65fd368b6b675b6b6fd21bb6fd2a9b6b62b62b62,0xb62b62b62b6b622b6b622b625b6fd3032252752e07bb752e17b0fd37e75b02bb2e05755272779592b02b05fd38d755fd38e75b6f79b6b6b7b65b6f95b62b65b6,0x2b6bcb6fd21cb6fd2aab6b62b62b62b62b62b62b62b7b6fd304225522bbb75dc25fd3755fd3882e25252b72b737373e253393375379795b73737cdf28335cd3b,0xb03577cd5fd3697cd75cdcdfd21dcdfd2abcd3e1cd373b0cd337cd33cd35cdfd3053e0533757553b0fd37f35b03e057575fd38f755fd390753cd393e6593993,0x939cdfd11c339cd3cd93b7cd5cdfd21ecdfd2accd3e1cd3cd3cd39cdfd306335353939b75b75fb05fd20eb6fd391b60f000f00b6255b6fd392cb2f000f0005fd,0x3075e13b0fd393b7355255bb5b0fd380fd3815b0272355bb577fd3945fd0b42332775d4fd38d55bbfd38f5755fd3947050f7a00fd08700f000f000f000f000be,0x60be060f000f000e1f000f000f000f0000602fd087906fd396b402f000f000e0fd0870fd30805e103fd397b7fd398b753d1025bbfd3715fd373d40fd376fd37,0x7fd3825d10d10255d4203d4fd38b5d45fd38c055d40502f2a303d420550f2ad40]) c l7 n7
 have l8_3:=lSF2 rd8_3 881 rx7 (dH rP 5658 33 [0x1f48b5b5517b0b07b577b57117fd21f11fd0775be1615561b517171b51e351fd3091161216127e2117711b07557117b51177551e225b7131213591fd0b45fd29,0xcb6b6fd399b622b6535b0f062232732fd3945fd087233277fb15fd36ad95d915155fd30a5e3bb5b0fd383fd3845b055bb5775bbfd38e151fd3905fd394715755,0x1bed9616fd39bbe1612121613fd39cb71253125513f062121313121551fd121d9d9fd0b415d9fcfd9f06d95d9bb11d9fd22011d9151515151e3fd0b41fd30b15,0xe211bb51fd3781fd389fd38abb115f06151551e105056b40605bef9f06052902056b475575502353903752b705fd0870fb200500b003070bf03070e13030bf07,0x3030e050fd30c0373733bb3530b0d13507bb337507bf00370033060202060246043302a405a6023303420be040be040400400340330a405a03040e13030a0a0,0x3030e09040343a3e10430a33505a003bc01fd12333913443b5454b5114fd223fd22411fd2ae4fd39dbe161be46131313131e391fd30d116121612353b53113e0,0x113c9331c112c9c3b511b5b515155b521512551e221312131330fd1240090040304040be060be0603040fd22500fd2af03030404006029906fd39eb4023030e0,0x90fd30e0353bf02c9c1fd39f33990c333939303c9fd39f33900255bf205bf33bf055bf0502393903bffd3a02b703303bf034343e159fd0b33e29c93c9fd39fc9,0x9fd3a14fb33394b5454b5334fd226fd2274fd2b0fd2b14fd3a24c944343e24394fd30f34343b533b5b55b55b525b525b53b53b533b53e2022060202060385058,0x602860b42202830322050bc050bc0bc005008505802802208020e1404020202020e050f9d02742288205402bc2e05072008201fd1262251755727722112fd228,0x11bc5be161556121212121e351fd3101161216122757522112715155731513752112e01127221b412751e221312131220fd1270050050305060be06070203020,0xe13030060259065b40220202020e050fd31100375330527322332055305027b405220233032202e0bb2e050272200320b5bdbd51331b5b0fd0b333b511b5b571,0x51755b3b52715b3127b05fb4b5fd229fd2b2a8a8b5fd3124b34b33b53b5353b0e0b5b5b3b527b37b05b33b33e0b3027b05b3b0270504404004b0b033b033b007,0x55b0705a88a4b0b32b3b04b1b0b5b3b0757b0b32b3b0393b0b3233f7bb0fd22afd2b3b0fd3133b03bfb0b03b035b0b0022060202060346043302a40522023603,0x220be040be040400400340330a020230220e1303020202020e090402432233204302e1052003201f292291344324522112fd22dfd22e11fd2b54fd3a3be161be,0x46121212121e391fd3141161216122b032211233113b0331c113b0c32112211522151255121121121312131220be06060be060929020fd3a46b403b0c10c3330,0x255052202393032b72b70220f4900900403040203020fd22f00fd2b60303020202020e090fd31502b03223939203b03302e10520023922b70033060202060389,0x23602850582023303860bb0d20bb0d20f02009008909308080330380e1303080a03030e090f02037383e109308338078003d60b0f39b0fd3a513931fd3a6b0c,0x9bbb0bbbfb02191b0fd3a72b02191b0fd3a89b73e01f4a3391bfbbbbbfbf11bf9119fd231fd23211fd2b7f3913131e791fd3161bf191bffd3a9bf11c9bf11bb1,0x991e291919fd3aa128282e3382233233859fd3ab28285f7c225838532b788528338fd2338fd2b883232e232325255fd31722755fd37035252e035535fd3a9223,0x322382b772757397bb38586868be762e18633852e13e0223e122758fd3ac758fd3ad5fb5225838532b788522332fd2348fd2b983232e65255fd3182275325233,0x235352232322b7727523230fb600900c403070c401070bb060be060e110101010101006029906bbb4020090fd319037373113031913020191097117021512050,0x110021312030131030331bbbb616bbbe16121216137bb9b71239312751572121313121331f4b33913993bb77bb7117fd23511d2131313131e391fd31a137bb39,0x73911933919199fd3aa71917bbbb117113113033046b4020429060286043302840582023303860be040be0404004003803308080330380be0e04303080a03030,0xe0904034383e104308338058003bc04fb7225838432b78485248be8685862332fd2388fd2bb83232242324238622462e34254fd31c22375332533752e2353253,0x5353e0259fd3ae232539252b7752b7752523e0539228fd3af758fd3b0752392bb34f4c33943443fd3b14549334fd2394fd2bc43e14343e24394fd31d33535339,0x33dc39399fd3ae3395fd3b25fd3b359399fd3b434fd1342294344324522332fd23a4fd2bd43232e64294fd31e225b7392233239392e252523231fd1353391344,0x3b5454b5114fd23bfd23c11fd2be4fd3b5be161be46131313131e391fd31f116129916fd3b6b41235fd37239b53113e091139d133991c1129c3d1b511b5b5115,0xb52151255113113121312131330fb800900403040401040be060be060fd23d00fd2bf010101010101006029906fd3b7b4020090fd3200353bf3113021c1130c3,0x31130bf11bf02151205011002139912f030301391f0303033b09fd3b814141191191591bf919911d11f051b044fd3b913931fd3bab055b05bfb02191b0fd0b6,0x2dc3e01f7d3391bf454bf114fd23efd23f11fd2c0413131e391fd3211bffd3bb119bfbf1151191fd3bc138383252352e085bbfd3ab2855fd3ae352535355fd13,0x82258385328822b78852fd2408fd2c183232e052bb2e25255fd3222275bbdc352d02755352535535fd3bb2332bbfd3bd2bbbb2b772751bb91da1bc1e27bbdcdc,0x1d0391bb212bb1331dac21c2da1191192e0179bbfd3b419291f031e0f031fb922913dada32772fd24111da121212121191fd323127bb39239119fd3bc2117033,0x46b4020429060346043302a405a2023303420c3060b4040400400340330a0a03040be0e043030a0a03030e09040343a3e1044304a33505a003904f7e3354344,0x35447445be4675467334fd2424fd2c243e14343463246323e14354fd3243e073373375337233935335fd3be3553e07933755fd3bf7575723e1725fd0877b4527,0x573730f4d0090e340401040e210400909010101010e090fd3250101005fd3be095010309fd08c99d1d191150110fd3c011501101131131330ea200b10e130040,0xe1500200fd087003002005fd3bf00b32080b30e050fd3c1b9030d4550e1500b93007bb00d4570e14404004d45fd3c2b955b9007b9b97e0f7f5a8a81b35215ceb,0x35fd32611b355b3b311b35bf11511507701e03313c1b0bdb555b5b511b5c1e01b213bde06c11f80c11c1b0c11c11fd2c8bd1c101bebdfd0b7c1bd0bd0fd379fd,0x3a2b20b20e0afd3c3afd3c4fd3c5b2fd3c6b2e00bec10602020603c1c10c3bd602a505a202b2303be20b40c103060c1c1f4e00c10c10bdc10bebd0bd0bd0bd0b,0xd00c10be0bd0bd0bd0bd0bd0bd0e0fd0b70c10afd374b2ab2e10c1b20ab2afd3c70fd3c8a00b2fd3c901c11e2b0fd28a151b51e341161c1c1101be1bd1c11e00,0x10b0c94010e0a11c91e3b0bdbdfd3ca1b0393b01c1b55b0b5b5b0191b0b5fd3cb3e0f34b00b00c4fd243fd2c304041010b0fd3274040c9b0c9b0b011b030931f,0x5bfb0b05b03b03e10e3fd08c00d10c9fd3cc0d1c901d10b0d1099b0c3c1b40f3500fd08c00c40c4010c40fd24400fd2c40010c410101010e0fd08c0fd328010,0x10c911fd3cd0110c911c901101191191f05f05f4fb5b5bdfd3cebdb5bbfd24cfd2c9abaaba13b591b5c13b5fd329bab3bab33b0b5fd3cf3b59b5b0b5fd37ab5e,0x5393c9bfc911b5e011fd3d0b3b52b51fd3d1b312b5c9fd3d2b511b5b5bbb3b527b37c9bbb3b523b33c9933b5bdbdfd3d313313b0b5311b5e011fd3d4b3b5281,0xfd3d5b3128fd3d6fd3d7f50b5b55fd24dfd2cafd3c78f208b5fd32ac6b3c6b3b0b5fd37bb5b55b5353fd3cdbffd3cdb51b51b55b3b527b37559b5b33c99b3b52,0x3e0f51b5b5bdfd3d8bdfd245fd2c5080813b591b5c13b5fd32bb50b503b0b5fd3853b59b5e05050e011b5b5191b5b5fd3d9b55b555b5e011b5b3b5b3b5b38b38,0x5515fd2461fd3c811b4fd3da11bd1e75571e05131911b01fd3dbb51e021b71171551ec91151131121bd1fd3dc1e3b0fd3dd11391b51e521151121191b5fd2471,0xa1181e3b5b551e0bf1e0b51b31211b51fd3de1e35bdbdfd3df1539351c1039b00b0d1311b511b5e05fd3e0fd3e1f525fd248fd2c60c40c45fd32c5050553030e,0xbb5b51b5127272323e0f81b5b5bdfd3e2bdfd24efd2cba8a813b591b5c13b5fd32db5b3b5b33b0b5fd3853b59b5b0b5fd37cb5b55fd3c05c9bfc911b5b5191b,0x5b5fd3e3b5115b555b5b511b51fd3e4b312b5b38b38551b0fd24f1fd3c311fd077fd3e511bd1e7b0571e0b01b01fd3dbb51fd3e4171551e4fd3e61e191e1fd37,0x81121bd1fd3e71e2b0fd3dd1b51e351151b5fd2501a1181e3b5b5b01e0b01b3121b51fd3e81e35bdbdc91331539b05b0d1311b511b5511b5e02fba5fd251fd2c,0xcfd3c4c9c9fd0635fd32e5353b05fd37d5b0353c95c9c9511b5715b51fd3e87373e07556765be7632325633757532755723e172755933b525fd14833553553b5,0x77b57337fd249fd063fd2c7fd0633e1b5373e25355fd32f33753753e25357bb3375b575b5fd3de773731b5b511bdfd24a1010c41e0911c11e1010b5b5311b530,0x10e0b511b5b31171e331e8bd1fd3e91e3b0fd3ea11391b51b51e321131121191b51b5fd24b1fd3c911c21e3b5e0131e0bf11b5b31171e321e191e0b5b511bdfd,0x2521fd3c511bc1e7b5b5311b51b531e0b01b511b5b51b31171e531e191121e1bd1fd3eb1e2b0fd3ea1b51b51e131131b5fd2531fd3c611bc1e3b5e0131e0b011,0xb5b31171121e0911033060202060346043302a405a2023303420b4040c106044fbb004040340330a405a0930440040be03030a0a03030e09040343a3e1044304,0xa33505a003904fbc3354344354745be4675467334fd2544fd2cd43e14343463246323e14354fd3303e07337337533723e25353e07933755755fd3ec7723e1725,0x2755fd0b475737308805005005f06fd3e1b355b3b388b35b5f825f064fd3ed41b9531f064b95fd331b95f06d1b9535e00550117f2a131bb7bb73bb5711711211,0xfd0b4113112181a1e25115fd3ec11b321e441fd3ee1e35fd3ef11b93151e4511551151e07100600be0e0c30e0fd0b80e0c30fd3ca0fd3f00a00d2fd3f100fd3f,0x2fd3f30e3c30e0900c303050bf030bf0030e0c30e0c300c300fd25b0e1fd3a5fd3b900400bec30c36b4020be290603c3c30c14602a505a202c4303c4203060b4,0xc30c300c3004c30be40bea0ac304040be0e0c34040a0a04040e0fd0b80c30afd3874a4d24d20fd3ca40ad2afd3f40fd3f5a00d2fd3f600c306060c309c39b0d,0x1c10b1c9fd3f70d1c9b10b1b0d19fd3f809b0d1b1fd3f90440c300c300404040404040c300c30404040404040e090c304b04b04b0fd3a64fd3bab004b0d144f0,0x5c9b0b0fd3fa0fd3fbc900b0fd3fc0c9fd064c9fd3f055bf5bfc95fd3f7c95fd3cc0bfd1075bfe027c9bbfd3fdc9c97bb77f8350e0404fd25cfd2d440405fd33,0x2b0b03b03b0c957c9750e1bf33bf05bf0]) c l7 n7
 have l8_4:=lSF2 rd8_4 881 rx7 (dH rP 5705 106 [0x5f84bfbf557557bffd1b3775bf5be7675567bbbb7fd255fd064fd2cefd0647bf57bf77bf567276bf27bfbf75bf55fd333bf7757757275737577bb75775fd3cc7,0x557557e1bffd3fe7bf7572737372597b4bf2737bb7bba88abfbfb32b3c9bfb15bf5c9b50b32bf0bfd1b3c98fd3ff8bfb3255fbdbf040400fd25dfd2d54040bff,0xd3343b0b0300bf33bf05bf0b0b0bfbf5c95f050e0d10f080f080fd3f1090939030d19fd3f8b0d190d1c9fd3fd0d1c9fd3ffb0d19b70330fbe00900b0030c40c4,0x30c40fd25e00fd2d603030c40c403030e090fd33503b03b033939303b0d133f05c9933990fd400c9003909f8533993993fd1b4f08fd1b9f089339fd256f08fd,0x2cff083e19393e29399fd336339393e2939e03399fd401fd402fd403fd40493f033b0bcb0fd3f2b0b0b32b3b0b0b13e0b0b5b377b30b32b03903933f54b00404,0xb00bffd25ffd2d74040b00b00b0fd3373b0b0fd3a8b0b039bfb0bfb00e03bf0b0e0fd3a7b0b0fd0b6b03b03f05bfb0b0bf0b0bf00d10bc0bc0fd3f30b10d12b,0x7020d1b1fd3f9b09e0b0d1fd3cb02c9bb0bbbf20990f5500fd0b900b00bf0b00c40c40bf0fd26000fd2d80b00b00b00b00bf0bf0e0fd0b90fd3380b0b0fd405b,0xb0fd0b6bfb0bfb00b0bf0bfb0c9b009b0d1f05e00bbbf0b1fbf22b7b12bcbc29bcf68bc2bcbc2fd257bcfd2d0bc2e1b12b12e2b12b7b1fd33922bbb72dcdc2e,0x292b72bb929fd3cb9d12bb2bbababaababfb32b3c9bab1c9b50b32c9bffd4060bfd1bfb32b0b327b07bbb3b3c9393bfb3233f86bf0404bfbbfd261fd2d940bf9,0x4bfc30bffd33a3b0bffd4073bf9b0e0bfbf5bffd3bb3c93933bfbf0fd408bf0bf33bfbfbbb3028fd409fd40ab3bf280d1044040043bfb0fd40bb0bf3933bfbf0,0xfd40cbf0f3788fd3f4c6bfb32b3fd3fac6c6fd3cdb5b0b327b075b3b39393bfb3233f87bfbf5fd262fd2dabffd33bb0b05bffd3a9bfbf3fd3cd35bf3bf3bf59b,0xf0e420e0b10b500200900500200bffd3fe00b32008fd40100b320ea900c30e1b00d13090bfbf00500bf003900bffd40d00bfe00e0f65b4b4fd3f515252fd3fb1,0xb41127722fd4001fd4021bb2bb77fd40e5fd3c2f885fd258fd2d104045fd33c40401171713b03b0bf0bf0e0bf3bf3bfe055044040043b0b0300bf33bfbf5a88a,0x1bfb32b3c91ce11b3bfbfb3b3c91fd4031bfb3255f56bffd259fd2d2bffd33d1151510bfbf0e050090030020e490e0c300b0d1003905030bf0e650e0d5050075,0x2b7003fd404002bb0e5bb50030bb500bf0e520e0b101070b3002009003002001900b320ea900c30e1b00d130901100300bfbf00bf0030e03e0044040043bfb,0xfd3a8b0bf39bfe10033f38c2c2fd3f61bfb32b3fd3fc1b111b377b3b391f031bfb3233f57bfc4bffd25afd2d3bffd33ebf191fd3bc3131bfbf03300220bc6b4,0x20bc2906038bc0be8302ba60b42202ba603220be0bc0be0bc0bc00bc00ba0ba02ba0ba202ba0ba20be0e0bcba0ba0ba0ba0ba0ba0e0b70f1b02bcbc228820fd,0x3cebb02e10bc200820bafc0baba9ba39babab0f96baba2ba7ba7bbba6b0beba62ba3bafd264bafd2dcbae022baba22ba2ba2ba622ba622ba2ba2ba29bafd3402,0xe07bb392e352b73935dcdc2239b0fd3cf39b0fd4072275223322522527272bb2b73e053227bbb0fd3d17bbb0d12323baf59babab7ba2babcbabbbafd40fba2ba,0xbcbafd265bafd2ddbaba2ba2ba2ba2ba2ba2ba2b7bafd34122bb2922b722b72bb2bb2b79dcdc2bbfd410bbfd41129293c7c74c722c725932923323939c7fc1c7,0xc79c72c75c72c73c7fd266c7fd2dec7c72c72c72c72c729c7fd3422e352523231fc222b71bbbcf97bc2bcbc22112fd267fd26811fd2dfbcfd412be161bebc612,0x1212121e3b71fd34311612b7916fd413b4122bbbb22b711fd3bd2bb11fd408bb31fd3d113fd414fd41521b712b722b7112bbfd41622b791b412bb5fd41612112,0x1121312131220be06060be060b729020fd4176b403fd418fd4190d13302bbb40522023303220220f5a00b700c4030c40203020fd26900fd2e00303020202020e,0xb70fd34402bb3223320fd3d0302e102bb2200232207bbbc7bbfd41a72bb25bb37bb7bb37bbbb23e12e1c0f5b22b7c03bcbb32bcbc22332fd26abcfd2e1bc323,0x2e0bb2bb2e2c02b7c0fd345227bb3bb22533523bb3bb2552bbfd4162bbbb232302206020206038bc093302860b422023303260bb0bc0bb0bc0bc00bc00803028,0x220330320e1303020202020e090be02732233209302bc2e0bc072003201f8922913bc9327722112fd26b11bcbbbe161bbbc6121212121e391fd346116121612,0x273229119231193319137921912bb221127221b41275113113121312131220fc300900c403070201020bb060be060e110101010101006029906bbb4020090fd3,0x47027322112031913090110291129021b41205021120021312030131030220220602020603bcbc0be53028c60326028603220be0bc0be0bc0c6c6f5c00c60c60,0x80808c605202802200c60be0c60c6020202020e0b70c60255228820fd3d3502e1052008205fc4225838b0385868be8628822332fd26e8fd2e3832327622862e7,0x5255fd3482e275352e0332235b03b0fd40b2233852e13e122758fd3d5758d12e272723231f8a22b7158fd19e828822112fd26f1188be161be86121212121e3b7,0x1fd34911612161225522112511fd40c531fd3d513fd41bfd41c21122b715155fd41d22b7131285fd41e9121121121312131220fc500b70080808020be060be06,0x8020e1505020200602b7906fd41fb4022020e0b70fd34a0255203fd420fd421530d128820fd3d450028522032e1055205028fd4223032b72b7022028fd42222,0xb7027559253325252e272325bb255fd41d25e075575fd4237252553757532353e0252e05f5d225535532332fd270bcfd2e4bc3232e25255fd34b223532535352,0x3fd4242bb328c52c582e2382332332b7828fd4228b79b1f8b229838932b788fd1ba2fd2718fd2e5883383232e2b129b1fd34c2323229932939393393392b7bb2,0xbbfd424229b7322892e00220bc6b4020bc2906038bc0be8302860b4220283032205060b40bc0bc00bc0080802802208020be0e0bccc0cc020202020e0b70be02,0xbcbc228820fd3d8fd3ed02bc2e0bc0bc200820ccf5e22b7cc5f94b0ccb0f995cc2552fd425beb06b0becc62b0b02fd272ccfd2e6ccb0cc22b0cc2e3b0622b062,0xe3cc2b7ccfd34d2e0b0b75b72e4b0b7b0b7225fd3c1b0fd3855d1b0d122b0522532b72e0b7252522b03b0322fd397fd087b0c153b052b02b0ccf5f22b7cc2ccb,0xc2fd426ccfd427cc2ccbc2fd273ccfd2e7cc2e1cc2cc2e2cc2b7ccfd34e22b72b72b72e0b72b72b72b7b72fd398fd385d1d12b72b7343432232532233239394f,0xd16d229424522332fd2744fd2e842e54294fd34f2e35252323b1fd16e229b13bc932bcbc22332fd275bcfd2e9bc3232e6b129b1fd3502293223323939292e092,0xb72b723232bc2bc2e2bb2bb2e2b72b7b1fd16f22b7b1bbbcf9abc2bcbc2fd276bcfd2eabcb12b12e2b12b7b1fd35122bbbb2bbfd3d9bbfd40d2bb2bb0f8d00fd,0x9400c4050e21020e210c41010e0fd0940b701010e0fd0940fd352010100b7b75b7021120110511501b702b7055b7b7fd428fd42901101211211221e02217557,0x27722112b411b4e06b41f8eb417711b41b4015b45b4b40b405e1a0a0e0b85b8bbaa05b40602020603befd42a0be5302ab405a602be303b820b40b402060b4b4f,0xc700b40b40b40b40ab405a0b40b800b40be0b40b40a0a0b80b80e0fd0ba0b40a55ab8bb5b80fd3da50ab8ab80b4a00fd42bb80b0be76b0675b0672b027675572,0x75757272737372b0c375b02735f60b0b0557b0b07bf77bf7b0b07fd277f6afd2ebf6a7b0b07bf77b07b0b075b055fd353b0775757e0bb7577b0fd3db75b07e1b,0xf7bf77b07b00e350050707010705fd09475b4b40f1f0050050701070e210510101010e050fd3540101071170110711701101bb11511b751fd07b1bbfd2781fd4,0x2b118fd42c11b41e7bb1b911b0711bb1bb21e03121b7117151e3b71e131e5b71131121121b41fd42d1e051e0b41bb1717121e321fd07bfd279101081e0010b91,0x1b02010e01e702206020206038bc0be8302860b422028303220b40ce0b4060cecef6100ce0ce08ce0be802802208ce0bc200ce0be0ce0ce020202020e0b70ce0,0x2bcbc228820fd3dcfd3ee02e10bc200820b1f6222b7b15b0b05fd42ebeb06b0bebc625522b0b02fd27abcfd2ecbcb02b02b0622b062e7b12b7b1fd3552e3b052,0xe0b0b7b0b725b0fd3dd5fd3efb022b05532e0b72b7b03b0fd42f392253b05fd39cfd0b4b0c32e25252b02b0b7b7fd09efd4290c41010011b7151bb1e0bb1550e,0x3b700fd09e050501020220f3600b700c40501020e110101010e0b70fd3560211201100110e060050e050e0fd0bb0e0d50505050bb020e3d50e05005030702030,0x20e4770c40e2bb500200550d56b4020be290603c4fd4300be5302a50b42602c43032202060b40d50d500d5005c40550a50520c4d50be20be0e0d550502020202,0xe0fd0bb0d5025522bb520fd3df502fd41a2e0fd42305200fd431200506060d505590475057475b4057bb057b105b10d50050050707050c4070e170505070705,0xe050d507e505707bb7e050575e0fd09e0bb705f9033553b0b0375b06b0be76b577b57337fd27bfd068fd2edfd0683e17632b0632b5373e25355fd3573755375,0x3573e25b03b0d132757572723e17275b0c133b527bb3375b57b577373bb88fd43113b93b9bb1c5b933b91102b710132e3f6333c4fd27cfd2ee030c43fd358303,0x3e5bb3fd424212123b7327352020e02200300b70020020e450e0d503030075002b7030e630e0df030b9010013002b70e5330020e0200220bc6b4020bc290603,0xc4bc0bec4302a505220216031203060b40bc0bc00bc00c40c402a0220210220be0e0bc101010101010e0b70be02bcbc2211201102112011001101fd17d22913b,0xb03277221127bb161be76fd27d11bc121212121e261216121191fd359127bb392e0112e23911b0d12112e01512752117121312131e291c113130fc900900c40,0x30c40200c500c50e210c410101010e090b70e090fd35a0101029320311300110311301b710b701102911990331f03e0122033060202060389093302850582023,0xc53c5038c560b40c502060c5c5fd17f00c50c508c5093080803c53038c500c50be0303080a03030e090c5039383e1093083380fd42c8003b80b1fd180229b13b,0xc932bcbc22332fd27ebcfd2efbc3232e092b72e2b129b1fd35b229b7392293392393922922b72b72b723238586868be762e1863385753e2223e122758b72e15f,0xd181225838532b785852d72332fd27f8fd2f083232252325232e15255fd35c22375332523323535292323252b7752b77523235d75fd4325335355353395fd41e,0x5b7d7f91339d73d793933d7fd280d7fd2f1d73e5d739d7fd35d3e393993930220602020603bcbc0beb2302a5052202c2c26032bc2d80b40bc03060bcb1f6400b,0xc0b10c20c20c2bc0bcc202c2c20c2c2200bc0be0c20c20c20c20c20c20e0b70d802bcb222b2b220fd3e9b202e10bc200b220cffd184229cf39b0cfb0f693cf7b,0xbb06b0be7627722332fd281cffd2f2cf3cf223cf227622b062e7cf29cffd35e2e37bb392e092393dce02239b0fd3ea39b0fd3a82275752e0bb2b73e0dc3223e1,0x79b0c322922bb27272323cffd18522b7cfbbcffd433cf2cfbc22cfbc2fd282cffd2f3cfcf2cf2e6cf2b7cffd35f22bbbb22b79dcdc299bbfd3a822b722b72bb2,0xbb292f03c2f92c2c29c23c24c22c25c22c23c2fd283c2fd2f4c2c229c292c22c22c22c22c229c2fd36022532233239392e25252323]) c l7 n7
 have l8_5:=lSF2 rd8_5 881 rx7 (dH rP 215 128 [0x330df6b40209290603890933028505220233032602060b40df0df0090080308020330320be0e0df303020202020e090df02932233209302e10fd42d2003205f,0xca225838532b788528be8685862332fd2848fd2f583232e28622762e35255fd361227532533753385233235353e02232322b77275223e1228b77b42e2392f033]) c l7 n7
 have l8:=(LNa (LNa l8_0 (LNa l8_1 l8_2)) (LNa l8_3 (LNa l8_4 l8_5)))
 have l9:=lSF2 rd9 322 rx8 (dH rP 3413 93 [0xb4cacab4cab4cab4cab4cab4cacab4cacab4caf09b4cae0b4cab4cab4cab4cab4cab4caf0cb4cab4caf21f2cf2df22f2ef23f0bf24f10f0df25f11f26f12f13f,0x14f15f16f17f1cf18f1dfa1f2f49ca3b439393b43b4b4395f6b395b739393939399f3a399f3b4ca33944b49493b4be4549334be4be43e14343e24394ca335353,0xe29399335f195f1e593934994b449494b44b4b4beb74f30bef9f4b7beb749e04b7bef314f3cbefd0e54f6c4ca44ca4494b44b49be4be4be494be4be4e3949494,0x949fd0bc4ca94fd0e74f6d49494fd0e94f6efd0eb99fa2f6ff3dfd0eff3ef3f9fa39bcb7ca2b429292b429b7fd0f32b7b792b4b42b729292b72b7b7fa42b7b7f,0x40b4ca22b7b4beb4beb4e0b7bcb72b42b4bc2beb4beb4b42b42e6b42b7b4ca22b7b722b7b72fd0f6f41f42f322b72e0b72b72b72b72b7bcb7b7b4b45959b4b45,0x95fd0fa5f9f59b4e05b7bc959bcb75f9fbcfa55f9fbcfa6b4cab4b4cab45b4beb4bcb7b4e1b7bcb4bcb4beb4beb4b45b45b45b45b45b45b45fd0bdb4ca5e3bb5,0xbc5fd0fd5f70bcf715bc5fa7bc5bc5bcf72bcf73bc992b429292b429bbfa82b7992b72b72b72b72b4b42b7d2fa92b7d2fd105b4ca22b7b49b4beb42b4bc2b4b4,0x9bc92b4beb4beb4b42b42e6b42b7b4ca22bb9229929fd1069f432e2bb2bb2929bc9b73b439393b43939393939bcf7439bcb73b4b439bcf4439bcfd10ab4ca339,0xb43b493bcb4bcb4bc93b4e09beb4beb43e1b43b43e2b439b4ca3393bc3e2939bc33bcbcfabbcfacbc3bc3bef75cab4b4befd0a19f04be9b4cab4cabe9fd10efd,0x10fbef31fad9beb7f45faebef9ff76b7beb7f46f479f33be9f77f78b7fafb4e1cacaf0cb4b4cab4cabeb4beb4beb4beb4beb4beb4e0cabef75b4e0f07b4f07b4,0xf07b4f07b4f07b4f07b4f07fd0a1b4caf07f79f28fd11cfb0f7af48fb1fd121fb2fd123fd124fb3fd126fd127fb4f7bf29f49f4af7cfb5fb6f4bfd131fb7f4cb,0xef75cab4cab4cabe9befd0be9f04b4b4be9fd134fd135befd0e5fb89beb7f7dfd138bef9ffb9b7beb7fd13a9be9f7eb7b4e1cab4b4cab4beb4beb4beb4beb4be,0xb4beb4bef75b4e1cab4deb4deb4deb4deb4deb4deb4defd0beb4cadef4df7ff80f4ef34f35f4ff50f51f52f81fbafd148fbbfbcf82fd14cf53f83f84fbdfbef8,0x5f54f55fbfb4cab4e0cab4cab4cab4cab4cab4cab4cae0f04cab4cab4cab4cab4cab4cab4cab4cab4f86f87f88f56f57f58fc0f59fc1fc2f5af5bf89fc3f5cfc,0x4f8afc5f5df8bfc6f5ef5ffd16d4f212294294b44fd16e2b4344324522332f794f4d42b4299f042b49ca293232e64294f86239929b729299fd16f29299f8d299,0xf8e299fc759b73929233239392e25252323cbf2c55fd0bfcb5cbfd0e75b755cbf60f1f5b45f9fcbb4bb99bbf28cbf7fcb5e6b4595b4599595cb5fd0bfcbf8755,0x9b7595b75b7b759f615f6295f36fc85fd179f90599bbf63595fd17cb75b75bbfd17db7fc9599fd17f9fd1805b7fd181f915f64fd184fd1855f92bb9bb9394b43,0xb44fd1873b439393b439959fd0bf39393939399fca399fcb4f2d33943443b74549334fd11c4f8043e14343e24394f883395959b733939339fd18a39e0335b75b,0x7593932b75b42b45fcc2b429292b45b7fd0bf2992b729292b72b75fd18c2b75fcdb1f2222b7b15bcf6d525522bcbc2fb0bcf4ebc5252e6b12b7b1f562295b759,0xb729525f935f942b72e0b7252529294f2e2294294b44fd1902b4344324522332f7a4f3442b4292b4293232e64294f572399292b7292b7299299fd191299fce25,0x32399392939392b7229225252392b739f2333993993b7bbbbf0293399f373b4399b4f48f02f35f023e19393e3b4393b4399399f58339f6139939939393993993,0x9f6593939f389b739399f20b7bbb7bb39e03939f66399f6739394b43b44f953b4399f043939b4ca3993959fcff683959b7f96399399f97399fd19e4f0b339434,0x43b74549334fb14f4f43e14343e24394fc0335f6239539393dcdc39939f999f9a3395b75b759399f6932b73b42b4392b429292b43992b7292b7292992b7392b7,0x39b1f24229b13bc932bcbc22332fd121bcf50bc3232e6b129b1f592293229393dcdc393922922b72bb2bb23234f103394394b44fd1a23b43443fd0f64549334f,0xb24f5143b4399f043b49ca393e14343e24394fc13399395fd1a3395b739393939e0fd0b0353533939399f9b39e1335f9c5fd1a659393c1f0dc1c1fd0c0c19c1f,0xd0e9c1f41c1fd0fdc1fd106c19c1fd123fd124c1f52f81c1fd1a7fd1a8c1b4fd1a9fd0e5c1b4c19c19c19c19c19c19c19fd0c0c1fc29c1b499c1b49e0f36fc89,0xfd18af939e3f9b99fd1aafd1abfd1aafd0b0fd1abfd1ac99fd1adfd1aefd1affd1b0fd1b1fd1b2b7fd1b3f64fd1b4b7fd1b5fd1b6fd1b79fd1b89fd1b9b799fd,0x1bab79e2394b43b44fd1bb3b439393b4399395fd1bc395b739393939e0fd0c04f2533943443f424549334fb34fba43e14343e24394f5a335fd1793953e29e2d1,0x9335fd1bd5f9e59393d1f31c3b4c3b4fd1bffd1c0c3b49fd0b09f0499c3fd1c1b4cafd1aafd1abfd0c0d1b7fd1c2fd1c3d1f92fd1c4b7d1b79fd1c59fd1c699f,0xd1c7fd1c8b7fd1c99e0c3f11c3c3fd0b0c39c3f6ec3f32c3f70c3f43c39c3fd126fd127c3fd148fbbc3c39c39c39c39c39c39c39fd0b0c3f5b99f909f9499f65,0x9f999e0fd1aafd1ab99d1fd1ca99fd1cbfd1ccfd1cdfd1cefd1cffd1d09fd1d19b1f2622b7b19bcfd0ebbc2b7bcb4bcfd1d22b42b7bcbcf7122bcbc2fb4bcfbc,0xbcb12b122b429b7f042b4b7ca292e5b12b7b1f89229bbfd1d3b7fd1d499b7fd1d52b72bbf6392b72b799f9a29fd1ac9fd1ca2992b7b72b7b7fd1d62b7b7fd1d7,0x2b79292b72b7bb2bbfd1d82929b1f12229b13bc93255223322b73b4392b4f7bbcf82bc3232e7b4292b429b129b1fc3225322393292939392939392b7929292b7,0x925252992392b732b7392b73929bcb42b4bcfd1d92b429292b42939293929b7299299fd1da299fd1dbb1f13229b13bc932bcbc22332f29bcfd14cbc3232e6b12,0x9b1f5c22932293392393929292b792bb2bb23232b7c6b42b4bcfd1dc2b429292b4295fd1dd2b7592992b7b72b7b7fd1de2b7b7fd1dfc6f1422b7c65c6fa2c62b,0x7c65fa722c6bc2f49c6f53c6c62c62e6c62b7c6fc4225fd17c52b729f3852b75fd1ad5fd1cb2b7292b792b7525fd1e029fd1e12b79b1f1522b7b1f19bcf6fbc2,0xb7bcb4bcfd1e22b42bcbc22bcbc2f4abcf83bcb12b122b429b7f042b4b7ca292e5b12b7b1f8a229b7fd1e3b7fd1e4b79b7fd1e52b72b7b722b7b72f9cfd1aefd,0x1bdfd1cc2b7b72b72b79fd1e6292b7b7fd1e7b7b7fd0b12b72e0b7e0fd1e82b7e02b72b7b4f16b4b4fd0c1b45b4f3db4b7b45b4bbb4fabb4f7cb4f84b4fd1e9f,0xd1eab4b45f9fb4e05b45b45b45b45b45b45fd0c1b4fc55b4b459b4b4595e2bb5bb5fd1af5fd1cd595f64595fd1ebbb5bb5b7b7fd1e8b7b75fd1ec5fd0b1fd1ec,0xbbfd1edbbfd1eebbb7595b7bb9b7e02b7ceb42b4bcfd1ef2b429292b429b7fd1f02b7b792b7b72b729292b7e0fd0c1cef1722b7cef1ecefd0efce2cebc22cebc,0x2fb5cefbdcece2ce2e6ce2b7cef5d22b7b722b7b72fd1a6fd1b0f9efd1ce2e2b7e2fd1f12b72b75f9fd5b45b4fd1f2fd1f35b45fd0b19f04595fd1f4b4ca595f,0xd1f55f92595fd1ecfd0c15b7bb959bbb7e1d5f1c55fd0b1d55d5f3e5b755d5bbd5facbbfb6d5fbed55e5bb5d55d55fd0b1d5f8b5e3bb5bb5fd1b15fd1cfbbfd1,0xd85bb5fd1e0b7b75fd1ecb7b7fd1f1bbfd1f6bbfd1f7b1f1822b7b19bcf3fbc2bcbc22b7bcb4bcfd1f82b42bcbc2f4bbcf85bcb12b12e3b429b7f042b4b7ca29,0x2e1b12b7b1fc622bb9229bbfd1f9992b729929fd1b79fd1d02b72b72b72b72e2bb2bb2b7b79e2fd1fa2b799c5f1d339c53c593b7c5f72c593c53c5c5fd131c5f,0x54c59fd1fb3b439c5b43e1c53c53e2c539c5f5e33b4393b439393939339339393939393993939fd1e1b7fd1edb7fd1f69b79fd1fc39399fd1fd9fd1fe99fd1fa,0x993939e0b792b7bcb42b4bcfd1ff2b429292b429bbb7fd200fd2012b79b79fd2022b72b72b72b72b7b79e0b1fa122b7b19bcfa3bc2bcbc22bcd8bc2d8fb7bcf5,0x5bcb12b12e6b12b7b1f5f22bb922b799f6929fd1b89fd1d122b722b72bb2bb2b799f03e0399b43b49fd2033b4399f043939b4ca39393939399fd204399b739e1,0xb79f2f33993993b7dff73df9339f4cdffbfdf3e19393e29399fd16d339393e29399339b7fd1eeb7fd1f79939f03e0]) c l8
 have l10:=lSF2 rd10 34 rx9 (dH rP 64 48 [0xcaf09cacafd0c2caf0ccaf21caf2ccaf2dcaf22caf2ecaf23caf0bcacaf04caf04caf04caf04caf04caf04caf04fd0c2caf24f04f10f0df25f11f26f12f13f14,0xf15f16f17f1cf18f1dfa1f2ff6bf3af3bf19f1ef30f31f3c]) c l9
 exact lSr2 rB l10
def T_raw:=6129211488671955192
def wit:Circuit:=⟨[⟨.or,[2,3]⟩,⟨.and,[2,4]⟩,⟨.not,[7]⟩,⟨.and,[6,5]⟩,⟨.and,[0,9]⟩,⟨.not,[10]⟩,⟨.and,[0,1]⟩,⟨.or,[2,5]⟩,⟨.and,[8,13]⟩,⟨.or,[14,12]⟩,⟨.and,[3,4]⟩,⟨.or,[15,16]⟩,⟨.and,[17,11]⟩],18⟩
theorem wit_legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxHeartbeats 0 in
theorem wit_ok:∀ x:Fin 6 → Bool,wit.eval (List.ofFn x)=fO T_raw x:=wOK wit_legal (by decide +kernel)
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) 13:=⟨wit,wit_legal,by decide,wit_ok⟩
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) t):13 ≤ t:=by
  by_contra! hlt;exact tS2 (T:=T_raw) (Tp:=rT) (V:=13) (p0:=4) (p1:=20) (p2:=28) (p3:=61) (by decide +kernel) (by decide +kernel) rB (by change Lw true R6 rT 11;exact rL) h hlt
end PEqualNP.Outside.V_meta_130077__k13
theorem PEqualNP.Outside.V_meta_130077__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6129211488671955192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6129211488671955192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_130077__k13.upper, PEqualNP.Outside.V_meta_130077__k13.lower⟩
