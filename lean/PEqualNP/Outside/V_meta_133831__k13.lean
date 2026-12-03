import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_133831__k13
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


def WD:=[[0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xffff0000ffff0000,0xf0f0f0f0f0f0f0f0,0xffffffff00000000,0xfafafafafafafafa,3435973836,0x5500550055005500,0xffccffccffccffcc,0xcccccccccccc,0xffff000000000000,0xffff00000000,0xff000000ff000000,0x4444444444444444,0xffffffffcccccccc],[0xffaaffaaffaaffaa,0xff000000ff0000,0xcc00cc00cc00cc,0xeeeeeeeeeeeeeeee,0xfff0f0f0fff0f0f0,0xcccccccc00000000,0xffffffffffff0000,0xffffcccccccc,0x5544554455445544,0xfff0fff0fff0fff0,4294901760,0xfffff0f0fffff0f0,0xffff0000cccc,0xcc00cc00cc00cc00,0xf000f000f000f0,0xaaaaaaaaeeeeeeee],[0xffffffffaaaaaaaa,0xcccc0000cccc0000,0xff000000ff00,0xffffffffff00ff00,0x3300330033003300,0xffffff00ffffff00,0x3333333300000000,0x5555000055550000,0x5555555500000000,0xfffff0f0f0f0f0f0,0xffff0000ff000000,0xffffccccffffcccc,0xaaaaeeeeeeeeeeee,0x404040404040404,0xffffaaaaffffaaaa,0xff00ff0000000000],[0x3030303030303030,0xf0f00000f0f0,0x5050505050505050,0xf000f000f000f00,0xff00ff00000000,0xf0c0f0c0f0c0f0c,0xaaeeaaeeaaeeaaee,4278255360,0xcc00cccccccccc,0x2222222222222222,0xfcfcfcfcfcfcfcfc,0xf000f000f000f000,0xff00ff00ffccffcc,0xff44ff44ff44ff44,0xa0a0a0a0a0a0a0a,0x504050405040504],[0xff00ffccffccffcc,0xff00ff0033003300,0xf040f040f040f04,0xcccccc00cccccc,0xffffff00000000,0xaaaaffffaaaaaaaa,0x3232323232323232,0xaaaafafaaaaafafa,0xfffffafafffffafa,0xaa00aa00aa00aa00,0xfffafafafffafafa,0xffffffff00cc00cc,0xfa00fa00fa00fa,0x5500554455445544,0xf000f0c0f0c0f0c,0xffffcccccccccccc],[0x5555550055555500,0xfffafffafffafffa,0xffffffff44444444,0xffff333300000000,0xff00ff00aa00aa,0xffff0000ff00,0xfffffafafafafafa,0xffff000033330000,0xff00ff00ff00,0x5454545454545454,0x5550555055505550,0xff00ffffff00ff00,0xfffffffffafafafa,0x88888888cccccccc,0xaa00aa00aa00aa,0xaafaaafaaafaaafa],[0xf0f00000f0f0000,0xbb00bb00bb00bb00,0xaa00aa00ff00ff00,0xee00ee00ee00ee,0xddccddccddccddcc,0x500050005000500,0xaaeeeeeeaaeeeeee,0x5555555555005500,0xc0c0c0c0c0c0c0c0,0xfa00fa00fa00fa00,0xfff0f000fff0f0,0xf0f0f0f0c0c0c0c,0xcccccccc00cc00cc,0xff00ff00aa00aa00,0xff00f000ff00f0,0xaa00ff00aa00ff00],[0xffcc0000ffcc0000,0xf0f00000f0f00000,0x3333000033330000,0xfafafafafafa,0xff00ffff00000000,0xffffff00ff00ff00,0xcccccccccc00cc00,0xcccccccc88888888,0xc0c0c0c0c0c0c0c,0xcfcccfcccfcccfcc,0xccfcccfcccfcccfc,0xffff0a0affff0a0a,0xaaaa0000aaaa,0xaa00aa00ee00ee00,0xaaeeaaeeeeeeeeee,0xffffff00cccccc],[0xffffaaaaaaaaaaaa,0xffccffcccccccccc,0x3322332233223322,0xff32ff32ff32ff32,0xffccccccffcccccc,0xff00aa00ff00aa00,0xff005500ff005500,0xffccffccffcc,0xf0f0c0c0c0c,0xffffffff04040404,0xfffff0f0fff0f0f0,0xff000000ff00ff00,0xffff0000aaaa,0xffffffffcc00cc00,0xffff000000ff0000,0xeeeeeeeeaaaaaaaa],[0xe0e0e0e0e0e0e0e0,0x30f030f030f030f0,0xf5f0f5f0f5f0f5f0,0xaaffaaaaaaffaaaa,0xaaff0000aaff0000,0xff55ff00ff55ff00,0xf0f0f000f0f0f0,0xfaaafaaafaaafaaa,0xffaa0000ffaa,0x5555444455554444,0xeeaaeeaaeeaaeeaa,0xfbfbfbfb00000000,0xaaffaaffaaaaaaaa,0xfefefefefefefefe,0x505050500000000,0xffffffffff000000],[0xa0f0a0f0a0f0a0f0,0xf0c0f0c0f0c0f0c0,0xdcdcdcdcdcdcdcdc,0xfac8fac8fac8fac8,0xafaaafaaafaaafaa,0xffccf0c0ffccf0c0,0xffff00f0ffff00f0,0xff00aa00ff00aa,0xccffccccccffcccc,0xff00ffaaff00ffaa,0xa0a00000a0a,0xffffffff0000,0x505050504040404,0xff00ffffff000000,0x5550505055505050,0xff00330033003300],[4008636142,0xffff00ff00000000,0xcc00cccccc00cccc,0xffccffccff00ff00,0xb0b0b0b0b0b0b0b0,0xff00ff00ff00ff0,0xff50ff50ff50ff50,0xff0cff0cff0cff0c,0xfffcf0f0fffcf0f0,0x5555505055555050,0xff00cc00ff00cc,0xeeeeeeeeeeee,0xff000000ff003300,0xcc000000cccccccc,0xcccc00cccccc,0xccccccccc8c8c8c8],[0xffff0000ffffcccc,0xff00ffff00ff00,0xff0000ffff0000,0xccffcc00ccffcc,4291624908,0x5555555544444444,1145324612,0xff55ff55ff00ff00,0x88cc88cc88cc88cc,0xff30ff30ff30ff30,0xfcf0fcf0fcf0fcf0,0xff00fff0ff00fff0,0x55000000550000,0xffff5500ffff5500,0xfafaaaaafafaaaaa,0xffcc0000ffcc],[0xaaaaffaaaaaaffaa,0xeeee0000eeee,0xccccfcfcccccfcfc,0xff00cc00ff00cc00,0xaaaa0000aaaa0000,0x33333333cccccccc,0x33333333ffff0000,0xf0c0f0c0f0c,0xffffffffcccc0000,0x3333ffff00000000,0xffffcccc00000000,4294954188,0xffff3333ffff0000,0xcccccccc0000cccc,0xff330000ff330000,0x4444444400000000],[0xcc00cc44cc44cc,0xffffffff33003300,0x3333333333003300,0xcc00cc00cccccccc,0xbbbbbbbb00000000,0x33ff000033ff0000,0x33ff33ff00000000,0xff00ff00ff000000,0xffff0000aaaa0000,0x5555555555550000,0xaaaaaaaaffaaffaa,0xee00ee00ee00ee00,0x8888888888888888,0xeaeaeaeaeaeaeaea,0xa0a0a0a0a0a0a0a0,0x4454445444544454],[0xf0a0f0a0f0a0f0a0,0xffc0ffc0ffc0ffc0,0xbbaabbaabbaabbaa,0xbafabafabafabafa,0x3330333033303330,0xfaf0faf0faf0faf0,0x5500000055000000,0xff0f0000ff0f0000,0xf5f5f0f0f5f5f0f0,0xf0ff0000f0ff0000,0xf0fff0f0f0fff0f0,0xeeeeee00eeeeee,0xffff00000404,0xffffffff0000cccc,4294966010,4418662354124],[0xfffffafa00000000,0xfafffaff00000000,0x5544554411001100,0xffffffff05040504,0xfafbfafb00000000,4294639610,876186697932,0xaa00ff00aa00aa00,75059993789508,0xfffff0f0f3f3f0f0,0xc0f0c000c0f0c,0xf0f0f000c0c0c,0xffff00cc00cc00cc,0x5500550055445544,0xff00ccccffcc,0xff33ff3300000000],[0xfefefefefafafafa,0xffffffff00ff0000,0xaaaaffffaaaaeeee,0x505050505050000,0xbbbbbbbbaaaaaaaa,0x3333333322222222,0xddddddddcccccccc,0xff00ff00cc00cc,0x4400440044004400,0xffffff0000000000,0x33003300ff00ff00,0xffff0000ffffff00,0xee0eee0eee0eee0e,0xcc0ccc0ccc0ccc0c,0xdc50dc50dc50dc50,0xfc00fc00fc00fc],[0xbabababababababa,0xfcccfcccfcccfccc,0xf500f500f500f500,0x30f0f00030f0f0,0xaa00fa00aa00fa,0xfafa0000fafa0000,0x505000005050000,0x3333303033333030,0xffaa0000ffaa0000,0xffaaaaaaffaaaaaa,0xaaffaa00aaffaa,0xee00eeeeee00eeee,0x3333222233332222,0x3300ff003300ff00,0x202020202020202,0xaaaaa0a0aaaaa0a0],[0xaaaa00aaaaaa00aa,0x3333020233330202,0x8c8c8c8c8c8c8c8c,0xbb00bb00ffccffcc,0xff44ff44ff00ff00,0x40004cccccccc,4294638330,879609302220,0xaa00ff00aa00aa,0xff000000ffcccccc,0xcc0000cccccccc,0x55005500ddccddcc,0x5500550011001100,0xccffff00cc00cc,0xff00ffcccccccc,0xffff0000fafa],[0xfafafafafefefefe,0xffff0000cc000000,0xfafefafefafefafe,0xccc8ccc8ccc8ccc8,0xc8ccc8ccc8ccc8cc,0xff0000ccffcccc,0xfafafffafafafffa,0xcccccc00cccc,0xffffaaaa00000000,0xfffff0f0fafaf0f0,0x44cc44cc00cc00cc,0xc0c0c000c0c0c,0xffffffff00cccccc,0xfffffffffff0f0f0,0xf0c0f0c0c0c0c0c,0xff000000ffff0000],[0xccffccff00000000,0xff00ff00ff0000,0xffaaffaaaaaaaaaa,0x7070707070707070,0xf2f2f2f2f2f2f2f2,0xf4f4f4f4f4f4f4f4,0x4c4c4c4c4c4c4c4c,0x4f444f444f444f44,0xf030f030f030f030,0x7350735073507350,0xc0f0c0f0c0f0c0f0,0xf300f300f300f300,0x50f050f050f050f0,0xffffa0f0ffffa0f0,0xaaffa0f0aaffa0f0,0x5500f5f05500f5f0],[0xff05ff00ff05ff00,0xfafafa00fafafa,0xaa00fa00aa00fa00,0x32003200320032,0xffaafffaffaafffa,0xfff00000fff00000,0xf0000000f0000,0xffff0f00ffff0f00,0xfff0ff00fff0ff00,0xff000f00ff000f00,0xaaaaffeeaaaaffee,0x2232223222322232,0xffff0000ffff00,0xaf00af00af00af00,0xf0a0f0a0f0a0f0a,0xffffffaaffffffaa],[0xccc0ccc0ccc0ccc,0xccc0ccc0ccc0ccc0,0x55ff550055ff5500,0xaaaaaa00aaaaaa,0xbbbbbb00bbbbbb00,0x44ff444444ff4444,0xf0f0a0a0f0f0a0a0,0xffff3030ffff3030,0xffcccc00ffcccc,0xffff4444ffff4444,0xddddccccddddcccc,0xffffcc00ffffcc00,0x3030f0f03030f0f0,0x2200220022002200,0x2222000022220000,0xffff00aaffff00aa],[0xffff00000f04,0xaa00ff00ee00ee00,0xffffffff0f040f04,0xf0fbf0fb00000000,0x4040f0404040f04,0xf040f0404040404,0x5500000055001100,0x5500ddccddccddcc,0xfefefefe32323232,0xfafffaffc8ccc8cc,0xfbfbfbfbfbfb0000,0xffff040404040404,0xffff000005040000,0xffff050405040504,0xaa22ff33aa22aa22,0xaaaaffffeeeeeeee],[0xaa00ff00aa00ee00,0xaa00aaaaee00eeee,0x3333ffffcccccccc,0xfffafffafffa,0xaaaaeeeeaaeeeeee,0xfffffafafffafafa,0x500050405040504,0xaaaaaaeeaaeeaaee,0xc0c0c0c0c0c,0x5555505055505050,0xaa00aa88aa88aa88,0xee00eeeeeeeeee,0xeeee00eeeeee,0xffff00004444,0x4444ff444444ff44,0xff44ff4444444444],[0xfefe0000fefe,0xfefefefe00000000,4278124286,0xc8c8c8c8cccccccc,0xffff0505ffff0000,0x5500ffff55005500,0x5500000055005500,0xffff000004040000,0xffff0000cc00,0xffccffcc33003300,0xfafb0000fafb0000,0xff33ff33ff330000,0x5555110055551100,0x5555555511001100,0xffffcccc33330000,0x505040405050404],[0xffffcccc00ff00cc,0x5544554455005500,0xffffffff05000500,0xffccccccff000000,0xccffcccc00ff0000,0x33333333ff00ff00,0xaaaa0000eeee0000,0xaaaa0000eeee,0xfbfbfbfbfafafafa,0xff333333ff000000,0x5555555550505050,0xcccccccccc000000,0xffffff00ff0000,0xcccccccc00cc0000,0xffffff00ff00,0x5555000055555500],[0xaaffaaffaaffaaaa,0x8888cccc88888888,0x5500555555005500,0xfffffafaf3f3f2f2,0xffccffccaa88aa88,0xccffccff88aa88aa,0xffccffcceecceecc,0xff000055ff0000,0xff555555ff000000,0x55ff555500ff0000,0x5544554400000000,0xfff0f0f0fff0f3f0,0xff00cc00ff00,0xbb00bb00ff00ff00,0xf0f0f0f04040404,0x44004444444444],[0xffccffcc00000000,0xffff3300ffff3300,0xcccc000000000000,3435921408,0x33330000ffff0000,4294967040,0xffffffff0000ff00,0xffffff00ffff0000,0xffff00ffffff0000,0xfafafffffafafafa,0xcc88cc88cc88cc88,0x440044cccccccc,0x88cc88cccccccccc,0xffffaaaa33332222,0xffffff00aaaaaa00,0xff00ffffaa00aaaa],[0xaa88aa88ffccffcc,0x55dd55dd00cc00cc,0xcc000000cc000000,0xff33ff33ff00ff00,0xffffff0033333300,0xcccccccccccccc,0xaaaaffffaaaaffaa,0xccccccccffccffcc,0xff88ff88ff88ff88,0x7700770077007700,0xcceecceecceeccee,0xcc44cc44cc44cc44,0xf050f050f050f050,0xd0d0d0d0d0d0d0d0,0xecececececececec,0xc8c8c8c8c8c8c8c8],[0x2a2a2a2a2a2a2a2a,0xa8a8a8a8a8a8a8a8,0x7754775477547754,0xcffccffccffccffc,0xcf0ccf0ccf0ccf0c,0x330033003300330,0xeee0eee0eee0eee,0xeee0eee0eee0eee0,0xe0eee0eee0eee0ee,0xf444f444f444f444,0xbbb0bbb0bbb0bbb0,0x44f444f444f444f4,0xcacacacacacacaca,0x32fa32fa32fa32fa,0xfa32fa32fa32fa32,0xc8fac8fac8fac8fa],[0xccfeccfeccfeccfe,0x3310331033103310,0xaf8caf8caf8caf8c,0x50dc50dc50dc50dc,0x3f2a3f2a3f2a3f2a,0xfca8fca8fca8fca8,0xf3a2f3a2f3a2f3a2,0xcf8acf8acf8acf8a,0xfcecfcecfcecfcec,0xecfcecfcecfcecfc,0xd5c0d5c0d5c0d5c0,0xa8fca8fca8fca8fc,0x5d0c5d0c5d0c5d0c,0x7530753075307530,0xaaccaaccaaccaacc,0xfc0cfc0cfc0cfc0c],[0x5504550455045504,0xcfc0cfc0cfc0cfc0,0xfcc0fcc0fcc0fcc,0x33f033f033f033f0,0x88a888a888a888a8,0x30003000300030,0xcf00cf00cf00cf00,0xcececececececece,0xdcfcdcfcdcfcdcfc,0x2322232223222322,0xa0aaa0aaa0aaa0aa,0x5554555455545554,0xfffcfffcfffcfffc,0xf0fcf0fcf0fcf0fc,0x5f005f005f005f00,0x7732773277327732],[0x5510551055105510,0xff323232ff323232,0xfac8ffccfac8ffcc,0xaafff0f0aafff0f0,0xf5f4f0f0f5f4f0f0,0x33303000333030,0xfa00fafafa00fafa,0x50ff000050ff0000,0x3332333233323332,0xffff0050ffff0050,0xffaf0000ffaf0000,0x55005000550050,0xfffaf0f0fffaf0f0,0x5f0f00005f0f0000,0xffccaa88ffccaa88,0xf500f000f500f0],[0x5544000055440000,0xaa88ffccaa88ffcc,0xaaa0fff0aaa0fff0,0x5f550f005f550f00,0xfaeafaeafaeafaea,0xf0c00000f0c0000,0xffeeaaaaffeeaaaa,0xfa00aa00fa00aa,0x5550550055505500,0xaaffaafaaaffaafa,0x33003000330030,0x5500050055000500,0x5500555055005550,0x3033303030333030,0x50005000500050,0xf00ff000f00ff00],[0xff00f000ff00f000,0xfeeefeeefeeefeee,0x444044404440444,0x4440444044404440,0x1110111011101110,0x55aa55aa55aa55aa,0xf0f0f000f0f0f000,0xf0f0f000f0f0f00,0x1010f0f01010f0f0,0xe0eeeee0e0eeeee,0xeeee0e0eeeee0e0e,0xeeeeee00eeeeee00,0xf4f44444f4f44444,0x4444f4f44444f4f4,0x3333101033331010,0x7373505073735050],[0x7575303075753030,0xaaaaccccaaaacccc,0xff00c000ff00c000,0xeeee0000eeee0000,0xffffeeeeffffeeee,0xffff5050ffff5050,88304527626320,0xa0a0f0f0a0a0f0f0,0xffffc0c0ffffc0c0,0xeeeeaaaaeeeeaaaa,0xf0f0c0c0f0f0c0c0,0xaaaaeeeeaaaaeeee,0xf0f03030f0f03030,0xff003300ff003300,0xbbbbaaaabbbbaaaa,0xc0c0f0f0c0c0f0f0],[0xfcfcccccfcfccccc,0xcccc0c0ccccc0c0c,0x3333330033333300,0xcccc0000cccc,0xff000a0aff000a0a,0x3302020233020202,0xccccfdfcccccfdfc,0xffff0202ffff0202,2207613190658,0xff00ff22ff00ff22,0xff00dd00ff00dd00,0x2222202022222020,0x2200222222002222,0x3302330233023302,0xff0a0000ff0a0000,0xff0a0000ff0a],[0xff0a0a0aff0a0a0a,0xaff0a0a0aff0a0a,0xf0a00000f0a,0xf5f00000f5f0,0xfff0f5f0fff0f5f0,9570295239278626,37529424241186,0xff0aff0aff0aff0a,0xf5f50000f5f50000,0xffffaa00ffffaa00,0xaa000000aa00,0x5500ff005500ff00,0xf0f0a0a0f0f0a0a,0xaaaaaa00aaaaaa00,0xaa00aaaaaa00aaaa,0xf400f400f400f400],[0x7300730073007300,0x3f003f003f003f00,0xaeaeaeaeaeaeaeae,0x40404cccccccc,0xffff00000f0c,0xffff00000f040000,0xffff0f040f040f04,0xbbbb88888888,0xfbfbfbfbcccccccc,0xfffbfafafffbfafa,0xfafac8c8c8c8,5519100347396,0xfffafafafffafbfa,0xaaaeaaaeeeeeeeee,0xaaaaaeaeeeeeeeee,0xfffafafa00000000],[0xaaaaaaeeeeeeeeee,0xaaaaaeaeaeaeaeae,0xfffaf0f0fffaf3f2,0xf0a0f0e0f0e0f0e,0x5000d0c0d0c0d0c,0x4040404cccccccc,0xff33cc00cc00,0x3000f0c0f0c0f0c,0xfffafafaccc8c8c8,0xa0a0f0f0e0e0e0e,0xaa00ff00ee00ee,0xaaaaafafaeaeaeae,0x5500555555445544,0xf000f0f0f0c0f0c,0xfff0f0f0f3f0f3f0,0x5550505055505150],[0xf000f040f040f04,0xafaaafaeafaeafae,0xffffffff0f0c0f0c,0xf0fff0f300000000,0xee00eecceeccee,0xff000000ffeeeeee,0xff0000eeffeeee,0xee000000eeeeeeee,0xee0000eeeeeeee,0xeeeeee00eeee,0xff44ff4433003300,0xffff0f04ffff0f04,0xf0fb0000f0fb0000,0xbb00ffffbb00bb00,0xbbbbbbbb44444444,0xffffff00444444],[0xffff00ff44440044,0x4040f0f04040404,0xfefefefefefe,0xaaaaaaaaaeaeaeae,0x404ffff04040404,0x5054505450545054,0xfaffc8ccfaffc8cc,0xffffccccfafac8c8,0x33323332fffafffa,0xcdcccdcc05000500,0xfafa0000fbfb0000,0xfafafffffafafefe,0x5050505054545454,0xfffafffa33323332,0x5000500cdcccdcc,0xfffffafa33333232],[0x3733373305000500,0xcccccccc00040004,0xfffafffafffa0000,0xfffa0000fffafffa,0xcccccccc04000400,0xffff000005000000,0xffff00000500,0x4000400cccccccc,0xfafffafffaff0000,0x500ffff05000500,0x5555555555555050,0xaaffffffaaaaaaaa,0xc8c8c8ccc8c8c8cc,0xc8c8ccc8c8c8ccc8,0xcc00cccccccc,0xccc8ccc8c8c8c8c8],[0xafafafafafaaafaa,0xc8c8c8c8c8ccc8cc,0xfafa00fafafa,0xc8c8c8c8ccc8ccc8,0xc8ccc8ccc8c8c8c8,0xfafafefefefefefe,4415293752324,0xc8c8c8c8c8c8cccc,0xc8c8ccccc8c8c8c8,0xffaa0000ffaa3322,0xffaaffeeffeeffee,0x88ccffff88cc88cc,0xfff3faf2fff3faf2,0xffffaaee00cc00cc,0xff00aa00ffcceecc,0xfffffafafff0faf0],[0xcc00ffff8800aaaa,0xccffff0088aaaa,0x55dddddd00cccccc,0xff000000ffccffcc,0xffff00ff00cc00cc,0x55dd55dd55dd00cc,0xff00ffff33003300,0x3300ffccffccffcc,0xee00eeeeaa00aaaa,93824705905732,0xff00cc00cc00,0xff00ffffffccffcc,0xff00cc00cc,0xff00000033003300,0xffaaaaaaffaabbaa,0xfffffafafbfbfafa],[0xeeaaeeeeeeaaeeee,0xffffffff000c0c0c,0xfff0fffffff0f0f0,0xffaaffffffaaaaaa,0xfff3f0f0f3f3f0f0,0xcc00cc0000cc00cc,0xaaffaaffffaaffaa,0xaa00ee00ee00ee,0xff00ff44ff44ff44,0x44cc00cc44cc44cc,0xeeeeeeee22222222,0xeeeeeeeeee00ee00,0xeeeeeeee00ee00ee,0xee00ee00eeeeeeee,0x44ff44ff00000000,0xfbfbf0f0fbfbf0f0],[0x4444ffff00000000,0xffff000044440000,0xff444444ff444444,0x4444444444004400,0xbbbbbbbbbb00bb00,0x44444444ff44ff44,0x4444444400440044,0x44ff44ff44444444,0x4400440044444444,0xffff444444444444,0xbbbbbbbbbbbb0000,0x4444ffff44444444,0xffff0404ffff0404,0xfbfb0000fbfb0000,67372036,0xfefafefafefafefa],[0xfbfafbfafbfafbfa,0xfffa0000fffa,0xfffafffa00000000,0xffff0500ffff0500,0xfffffffffffffafa,0x3333333332323232,0xffff0000fafa0000,0x505050005050500,0xfffafffafafafafa,0x505050505000500,0xfafafafafffafffa,0xfafffafffafafafa,0xffaaffaaffeeffee,0xffaaffaa33223322,0xffff0000ffaa,0xcccccccc00440044],[0xffaaffffffaaffaa,0xffaa0000ffaaffaa,0xcccccccc44004400,0xffff00005500,0xcccccccc88cc88cc,0x44004400cccccccc,0x33ff22aa33ff22aa,0xff33aa22ff33aa22,0xfff0faf0fff0faf0,0xffffaaaaff00aa00,0xffffaaaa00ff00aa,0xff00ff00ff00aa,0x33ff33ff22aa22aa,0xff33ff33aa22aa22,0xffffccccaaaa8888,0xffffff00aaaaaa],[0xffff00ffaaaa00aa,0xd0d0d0d0c0c0c0c,0xff88ff88ffccffcc,0x7700770033003300,0xdd55dd55cc00cc00,0x7755775533003300,0xcc00ffff00000000,0x5555555544004400,0xbbffbbffaaaaaaaa,0x33ff330033ff3300,0x33ff33ff33003300,0xccffccffcc00cc00,0xffffcc00cc00cc00,0x33ff33ff33ff0000,0xcc00ffffcc00cc00,1430541636],[0xcc00ccffccffcc,0xffccffcc00cc00cc,0xffeeffeeaaaaaaaa,0xaaaaaaaaffeeffee,0x5555555500440044,0xffbbffbbaaaaaaaa,0xeeffeeffaaaaaaaa,0xffff330033003300,0xffffccccff00cc00,0xffffeeeeaaaaaaaa,0xee00ee00aa00aa00,0xee00ee00aa00aa,0xeeee0000aaaa0000,0xbbaabbaaffaaffaa,0xff00ffffcc00cccc,0xff00ffffff00ffcc],[0xaa00aa00ee00ee,0xffaaffaabbaabbaa,0xffffff00ff33ff00,0x5555111155550000,0x33ff333300ff0000,0xfffcfcfcfffcfcfc,0xf0f0f00000000,0xcccccccc00cccccc,0xffff00ffff000000,0xffffff0000ff0000,0xffffffaaaaaaaaaa,0xffffaaffaaaaaaaa,0xcc0000cccc0000,0xff33000033330000,0x5555550055550000,0xeeeeeeeeeeaaeeaa],[0xffffaaaaffaaaaaa,0xffffccccffcccccc,0xeeeeeeeeaaeeaaee,0xeeaaeeaaeeeeeeee,0x5555005555550000,0xcc00cc00cc00,0xfffffcfcfcfcfcfc,0xfffffff0fff0fff0,0xf000f000f00,0xcccc00cc00cc00cc,0xff55ff55ff55ff00,0xaa00aa00aa00ff00,0x888888888888cccc,0xffaaffaaffaaaaaa,0xcc00cccccc00cc,0xffaaaaaaffaaffaa],[0xeeeeeeee00000000,0x44004400440044,0xbbbb0000bbbb0000,0xffaaffaa00000000,0xffffffffffaaffaa,4289396650,0x55005500000000,0x5500550000000000,0xffffffff55005500,1426085120,0xaaffaaff00000000,0xffffffffffffaaaa,4294945450,93823560581120,0xffff5555ffff0000,0xcc00cc0000000000],[3422604288,0xffccff00ffccff00,0xff00ff00cc00cc00,0xcc00cc00ff00ff00,0xff00000000000000,4278190080,0xffffffffffffff00,0xff00000000,0xccffccffcccccccc,0xff00ff00ffffff00,0xff00ff000000ff00]]
def WP:=[[17,18,16,20,0,19,6,22,21,7,5,23,4,24,2,26],[28,3,27,25,29,30,8,33,34,32,37,35,36,31,39,40],[38,42,44,45,46,43,50,52,49,54,41,55,47,56,53,58],[60,61,57,63,64,51,65,66,67,68,69,71,70,72,75,59],[73,74,62,79,80,76,78,81,82,83,84,77,86,48,85,89],[90,92,93,94,87,88,96,100,101,97,104,105,95,110,112,99],[107,109,115,117,106,113,91,102,119,114,116,120,121,122,118,103],[125,111,126,128,129,130,131,132,123,134,136,137,127,140,141,143],[108,133,124,146,149,150,151,98,152,156,135,160,161,138,148,166],[168,169,142,172,173,155,174,158,144,145,176,177,178,179,162,180],[181,147,182,163,164,165,183,167,184,186,170,187,188,190,191,192],[193,175,194,159,196,201,202,185,139,203,204,189,205,206,154,207],[208,209,157,210,211,212,213,214,195,216,197,218,220,221,222,223],[224,225,227,228,171,229,230,153,231,232,233,234,235,236,237,238],[239,240,241,242,245,246,247,248,249,250,251,252,253,254,255,198],[256,257,199,258,259,260,262,219,200,263,265,226,267,268,269,270],[271,272,273,274,275,276,277,278,279,280,281]]
def s0T:=0xacacacacacacacac
def s0E:=[(0,4,5),(1,0,2),(2,1,5)]
theorem s0B:bOK s0T R3 s0E=true:=by decide +kernel
def s0t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[2,3,5,7],[0,1,4,6])
def s0C1:=t16 s0t.cuts
def s0P:F (F Nat):=[]
def s0d2:=mD WD WP 4 4 [308]
set_option maxHeartbeats 0 in
theorem s0L:Lw true R3 s0T 3:=by
 have tp:TP true R3 s0T s0t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s0T s)
 have c:=mDC2 s0B tp 0 15 4 4 16 4369 65535 [4,8,32,128] [1,2,16,64] s0C1
 have l2:=lSF2 s0d2 0 [] (dH s0P 0 0 []) c (LN0 true s0T 1)
 exact lSr2 s0B l2
def s1T:=0x8e8e8e8e8e8e8e8e
def s1E:=[(0,0,1),(1,0,2),(2,1,5)]
theorem s1B:bOK s1T R3 s1E=true:=by decide +kernel
def s1t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[1,2,3,7],[0,4,5,6])
def s1C1:=t16 s1t.cuts
def s1P:F (F Nat):=[]
def s1d3:=mD WD WP 4 4 [308]
set_option maxHeartbeats 0 in
theorem s1L:Lw true R3 s1T 4:=by
 have tp:TP true R3 s1T s1t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s1T s)
 have c:=mDC2 s1B tp 0 15 4 4 16 4369 65535 [2,4,8,128] [1,16,32,64] s1C1
 have l3:=lSF2 s1d3 0 [] (dH s1P 0 0 []) c (LN0 true s1T 2)
 exact lSr2 s1B l3
def s2T:=0x8aea8aea8aea8aea
def s2E:=[(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
theorem s2B:bOK s2T R4 s2E=true:=by decide +kernel
def s2Z:=[(61680,4,[0,1,3],false)]
def s2C:=uC [0]
def s2t:Tb:=(s2C.map (mC true s2Z),[],[[]],[1,3,5,6,7,9,11,15],[0,2,4,8,10,12,13,14])
def s2C1:=t16 s2t.cuts
def s2P:=[[0,1,2,3,4,5,6,7,8,9,10,11,12,15,13,14]]
def s2d3:=mD WD WP 63 113 [0xfd1630124013fd1f84fd1f9013401f502401faf34f2701b10fd1fa3240fd1fbb601fd1fcb10f2f3b1f8e0b6f5f01b1f51b301f60b1bdcc034]
def s2x3:=t16 s2d3
def s2d4:=mD WD WP 49 72 [0xfb00132401c0b1f0501b1bab3f14b30132be4f2201324b2b30c8b60132b84bd01324ccb3]
def s2x4:=t16 s2d4
def s2d5:=mD WD WP 5 5 [4900]
set_option maxHeartbeats 0 in
theorem s2L:Lw true R4 s2T 6:=by
 have z:∀ s∈s2Z,SP true R4 s2T s:=zS 4 s2B s1B s1L (zN)
 have tp:TP true R4 s2T s2t:=mTP2 z
 have c:=mDC2 s2B tp 1 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [2,8,32,64,128,512,2048,32768] [1,4,16,256,1024,4096,8192,16384] s2C1
 have l3:=lSF2 s2d3 0 [] (dH s2P 0 0 []) c (LN0 true s2T 2)
 have l4:=lSF2 s2d4 15 s2x3 (dH s2P 22 28 [0x12340567809ab00b10b3b40b2b2]) c l3
 have l5:=lSF2 s2d5 12 s2x4 (dH s2P 18 23 [0x12340e156780e39ab0b10e3]) c l4
 exact lSr2 s2B l5
def s3T:=0x1818181818181818
def s3E:=[(0,2,3),(1,1,3),(2,0,4)]
theorem s3B:bOK s3T R3 s3E=true:=by decide +kernel
def s3t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[3,4],[0,1,2,5,6,7])
def s3C1:=t16 s3t.cuts
def s3P:=[[0,9,1,2,3,4,5,6,7,8,10,11,14,12,13]]
def s3d2:=mD WD WP 52 107 [0xfb0c03401fd164401fd1fd401fd16540f79140fd1fe34fd1660b60fd1ffb6f110b6f0bdc141fb134fd2001b6fd201b3f20b3f3fd904]
def s3x2:=t16 s3d2
def s3d3:=mD WD WP 44 69 [0xfb0013401c0b1f0501b1bab3fb2b301374f0b0134dcb30f30b6013f064f3f0134d9b3]
def s3x3:=t16 s3d3
def s3d4:=mD WD WP 4 4 [308]
set_option maxHeartbeats 0 in
theorem s3L:Lw true R3 s3T 5:=by
 have tp:TP true R3 s3T s3t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s3T s)
 have c:=mDC2 s3B tp 0 63 2 6 64 65 4095 [8,16] [1,2,4,32,64,128] s3C1
 have l2:=lSF2 s3d2 0 [] (dH s3P 0 0 []) c (LN0 true s3T 1)
 have l3:=lSF2 s3d3 15 s3x2 (dH s3P 18 23 [0x2345678911ab0b2b3b1b1]) c l2
 have l4:=lSF2 s3d4 12 s3x3 (dH s3P 12 13 [38780996754096]) c l3
 exact lSr2 s3B l4
def s4T:=0xbebebebebebebebe
def s4E:=[(0,0,1),(1,0,2),(2,0,4)]
theorem s4B:bOK s4T R3 s4E=true:=by decide +kernel
def s4t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[1,2,3,4,5,7],[0,6])
def s4C1:=t16 s4t.cuts
def s4P:=[[0,1,2,3]]
def s4d1:=mD WD WP 6 9 [59257436788]
def s4x1:=t16 s4d1
def s4d2:=mD WD WP 15 19 [0xc034ba0b60174dc014]
def s4x2:=t16 s4d2
def s4d3:=mD WD WP 4 4 [308]
set_option maxHeartbeats 0 in
theorem s4L:Lw true R3 s4T 4:=by
 have tp:TP true R3 s4T s4t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s4T s)
 have c:=mDC2 s4B tp 0 3 6 2 4 1365 4095 [2,4,8,16,32,128] [1,64] s4C1
 have l1:=lSF2 s4d1 0 [] (dH s4P 0 0 []) c (LN0 true s4T 0)
 have l2:=lSF2 s4d2 2 s4x1 (dH s4P 4 4 [272]) c l1
 have l3:=lSF2 s4d3 4 s4x2 (dH s4P 4 4 [291]) c l2
 exact lSr2 s4B l3
def s5T:=0x2c2c2c2c2c2c2c2c
def s5E:=[(0,4,5),(1,0,2),(2,1,5)]
theorem s5B:bOK s5T R3 s5E=true:=by decide +kernel
def s5t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[2,3,5],[0,1,4,6,7])
def s5C1:=t16 s5t.cuts
def s5P:=[[0,1,2,3]]
def s5d1:=mD WD WP 6 10 [134491365684]
def s5x1:=t16 s5d1
def s5d2:=mD WD WP 11 20 [0x1c034f051b6fb2b3dcb3]
def s5x2:=t16 s5d2
def s5d3:=mD WD WP 4 4 [308]
set_option maxHeartbeats 0 in
theorem s5L:Lw true R3 s5T 4:=by
 have tp:TP true R3 s5T s5t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s5T s)
 have c:=mDC2 s5B tp 0 31 3 5 32 1057 32767 [4,8,32] [1,2,16,64,128] s5C1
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
def s6d2:=mD WD WP 4 4 [308]
set_option maxHeartbeats 0 in
theorem s6L:Lw true R3 s6T 3:=by
 have tp:TP true R3 s6T s6t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s6T s)
 have c:=mDC2 s6B tp 0 15 4 4 16 4369 65535 [2,4,8,32] [1,16,64,128] s6C1
 have l2:=lSF2 s6d2 0 [] (dH s6P 0 0 []) c (LN0 true s6T 1)
 exact lSr2 s6B l2
def s7T:=0xe8e8e8e8e8e8e8e8
def s7E:=[(0,2,3),(1,1,3),(2,1,5)]
theorem s7B:bOK s7T R3 s7E=true:=by decide +kernel
def s7t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[3,5,6,7],[0,1,2,4])
def s7C1:=t16 s7t.cuts
def s7P:F (F Nat):=[]
def s7d3:=mD WD WP 4 4 [308]
set_option maxHeartbeats 0 in
theorem s7L:Lw true R3 s7T 4:=by
 have tp:TP true R3 s7T s7t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s7T s)
 have c:=mDC2 s7B tp 0 15 4 4 16 4369 65535 [8,32,64,128] [1,2,4,16] s7C1
 have l3:=lSF2 s7d3 0 [] (dH s7P 0 0 []) c (LN0 true s7T 2)
 exact lSr2 s7B l3
def s8T:=0x9a9a9a9a9a9a9a9a
def s8E:=[(0,0,1),(1,4,6),(2,0,4)]
theorem s8B:bOK s8T R3 s8E=true:=by decide +kernel
def s8t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[1,3,4,7],[0,2,5,6])
def s8C1:=t16 s8t.cuts
def s8P:=[[0,1,2,3,4]]
def s8d1:=mD WD WP 3 4 [55556]
def s8x1:=t16 s8d1
def s8d2:=mD WD WP 19 26 [0xf303401f064d9014d9034d904]
def s8x2:=t16 s8d2
def s8d3:=mD WD WP 4 4 [308]
set_option maxHeartbeats 0 in
theorem s8L:Lw true R3 s8T 4:=by
 have tp:TP true R3 s8T s8t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s8T s)
 have c:=mDC2 s8B tp 0 15 4 4 16 4369 65535 [2,8,16,128] [1,4,32,64] s8C1
 have l1:=lSF2 s8d1 0 [] (dH s8P 0 0 []) c (LN0 true s8T 0)
 have l2:=lSF2 s8d2 1 s8x1 (dH s8P 2 2 [0]) c l1
 have l3:=lSF2 s8d3 5 s8x2 (dH s8P 5 5 [4660]) c l2
 exact lSr2 s8B l3
def s9T:=0x8be88be88be88be8
def s9E:=[(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
theorem s9B:bOK s9T R4 s9E=true:=by decide +kernel
def s9Z:=[(21845,5,[1,2,3],false),(43690,4,[1,2,3],false),(3855,3,[0,3,1],false),(61680,4,[0,1,3],false),(13107,4,[0,3,2],false),(65280,3,[2,1,0],true),(255,4,[0,1,2],false),(42405,4,[0,1,3],false)]
def s9C:=uC [33587840,1,68224640,2,3,4,67137,102304384,33345,5,101255296,6,102826624,7,73959040,70847616,0,32832,66624,33344,68160,34368,34369,66112,66113,67136,67648,67140,73958528,41484416,2628,68672,33856,65600,69184]
def s9t:Tb:=(s9C.map (mC true s9Z),[],[[]],[3,5,6,7,8,9,11,15],[0,1,2,4,10,12,13,14])
def s9C1:=t16 s9t.cuts
def s9P:=[[4,1,5,3,11,9,0,16,6,36,35,43,38,105,37,8],[41,44,19,25,42,21,23,40,45,46,47,51,52,113,39,15],[48,49,50,54,56,62,65,67,68,69,70,71,78,81,84,85],[94,96,99,101,104,106,110,111,31,7,10,17,18,53,55,57],[58,59,60,61,63,64,66,20,22,76,77,79,80,83,24,26],[86,87,88,90,91,93,97,98,100,102,103,107,112,115,118,120],[121,2,12,13,14,72,73,74,75,82,89,92,95,27,108,28],[109,114,29,116,30,117,119,122,123,125,32,33,34,124]]
def s9d2:=mD WD WP 8 19 [0xf40fd12c4c9fb3f404]
def s9x2:=t16 s9d2
def s9d3:=mD WD WP 59 117 [0xdd01fd12c4c90f40c04c9fd167014c9ba0f404fd2021324f8f0f3614c9ddfb3b1c90f52f404c901fd2034c901fd2044c90fd12df404c9fd205014]
def s9x3:=t16 s9d3
def s9d4_0:=mD WD WP 321 54 [0x1f50f0624f27cc0134dd01f5024f27dd0134fd2060132401fd207b10f52c0b101fd12cb1c9dd01c040f40c032401fd208b10f7912cf401f033f104013fd2092,0x40fd20a13afd20b0b6ba0f52b1c9ddba014fd16701324ba0f40b1d90fd20c1af16d90b1f110c83af11cc0b1f51017afd20d013a013f62a01fd1687a013fd20ea,0xfd20f13af16cc013401fd2103240f6132b84bd0f6132401f062fb44d901b10c813afd2110132401fd12eb10fd2121b1fd2130b6fd169b3fd214b3f480f30b10,0x13fd215a013fd216af3f01fb5a01fd2173ad9f480b101fb53b84cc01fb534013fd218240f2f3f06af3f0f2f3a01fd219b1f5f01f06af5f013b8401fd21a324b2,0x13fb64fd21b01324fd21cb3b2013fb74fd21d013240fd21e13b84]
def s9d4_1:=mD WD WP 149 2 [0xf20132b84ccf201324c901f06b8401f60f0624fb813b10fd16a1b101f523ac9cc01f064fd12fcc0134c901fd21f24fd220013fb74cc013fd0d94c9d901b84d9f,0xb81324c9d9cc014d901fd22124f510fb91afd222013b84c9fd2230134c9dd0f3614c9fb31324c9dd01f524fd2241f52324fb3b3c9dd0fd12d14c9f8f0ac901f4,4]
def s9d4:=(s9d4_0++s9d4_1)
def s9x4:=t16 s9d4
def s9d5_0:=mD WD WP 343 111 [0x1c03f0624d901c03601c032b84cc01c032401f50af2701b101c0f03b101c032cf4c901c0324ddb30f791a0132f104ba01f03324ba0132cf4c9ba01324ddb3d9,0x176f11013a0c8137a01372b84bd013724ccb3f16013601f61b10132fb44dc01f0624d9dc01adc0c813adc0132b84bddc01324ccb30f30132be4013f06af3f01,0x3ad9b3013beb84cc013be4f480132401fb5b101f2fb1f5f01b1b20f30b6b2013f066f3fb20136d9b3b2013b84d9013240132fb64f201324013f062b84cc013f0,0x624c901afd12f013a0132fb74013a013fd16b4d90fd1301324d90132fd0d94b3fd22501324d901fd226b1d90132b84d9cc01324d9012cf4]
def s9d5_1:=mD WD WP 119 52 [0xc9d9012401f90af51013b1f5101ac40132b8401f0336c901b101f6032a01f60324df0132b8401fd1683240132b84fb813240fd16ab3c9cc0134013fd13124c90,0x13afbab3c90f36b6c901f52ab3c90fd12d1b1c9dd01401f40324]
def s9d5:=(s9d5_0++s9d5_1)
def s9x5:=t16 s9d5
def s9d6:=mD WD WP 82 110 [0x1c0324ba01b10137adc013a0132be4b2013240f30b6013f06af3f013ad9b30c8b60132b84bd01324ccb301f03b10132cf4c901324ddb3]
def s9x6:=t16 s9d6
def s9d7:=mD WD WP 5 5 [4900]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9L:Lw true R4 s9T 8:=by
 have z:∀ s∈s9Z,SP true R4 s9T s:=zS 0 s9B s3B s3L (zS 1 s9B s4B s4L (zS 0 s9B s0B s0L (zS 4 s9B s1B s1L (zS 0 s9B s5B s5L (zS 8 s9B s6B s6L (zS 0 s9B s7B s7L (zE 0 2 s9B s8B s8L (zN))))))))
 have tp:TP true R4 s9T s9t:=mTP2 z
 have c:=mDC2 s9B tp 35 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [8,32,64,128,256,512,2048,32768] [1,2,4,16,1024,4096,8192,16384] s9C1
 have l2:=lSF2 s9d2 0 [] (dH s9P 0 0 []) c (LN0 true s9T 1)
 have l3:=lSF2 s9d3 2 s9x2 (dH s9P 4 4 [43673]) c l2
 have n3:12=s9d3.length:=by decide +kernel
 have l4_0:=lSF2 s9d4_0 12 s9x3 (dH s9P 60 72 [0x611f26336a3a966916b30b1b3b1601136161123861de0262600b45312df61e0461160f26]) c l3 n3
 have l4_1:=lSF2 s9d4_1 12 s9x3 (dH s9P 50 73 [0xc3100f27f28161200f29220020040bc3b53b9b00c4b516b60bd30bc3b0beb9bdb0b69b100]) c l3 n3
 have l4:=(LNa l4_0 l4_1)
 have n4:91=s9d4.length:=by decide +kernel
 have l5_0:=lSF2 s9d5_0 91 s9x4 (dH s9P 811 35 [0x271a071611761103071454161176117249f0016161e03706a31135343b361162762300311f011e0595b131c313045bc10117b52311b9b0b62011bdb304b1b061,0x61e0603211353432be31161612e162bf530301e0c513bf4170be101c6711c73171c020354c11f020117c82c16600f03033200c9611611306345541100f04f050,0xf06211f072f0445f08151170ca211f0917411f0a2f054cb61162f0b5230631e10c95cb00b71e06b7161e233cccd30064554f0c1e06161cecfd05252f2a3e0060,0x110022b40ceb4b7b460f28603e1263633630303e02cf3baf0d1f2b12d0403cc245151f2c711f2d2103cd2541f0e41178854311f0f2d130710b4f1011054011f1,0x1d2017311f2e2f1203bbf13456565252585d3552262684675548b88e022d4861e1b861130032562b81e0d1f1255f1416161e03f15233d2d3d411356053116161,0xe0f16f17443003422661163f2f3211603411f183f194341f301317f1a4f1620f18101d5711f3101d64f1721f1b310355224f194f1c66846116303e053403e003,0x35f1a61612e102023e0030331e90e1f32d7f32f1d0e1bbd7d8f1e0454030f1fb70d9300b2b8f1d22da4f20b4b422f330e233d8da40e161162b2323003005f20,0xf3455d6616102e4320e13030e02e10e1f3455f350e22e20e12e10e14e10e12e10e1316303e04303f29561615db20203e00303361163b23e05533033543030d,0xc303030db4f21ba03c20044f3600f0d2033]) c l4 n4
 have l5_1:=lSF2 s9d5_1 91 s9x4 (dH s9P 378 101 [0x33233f0d3e1230303e044dcc22e10e14e10e12e10e1611630323e00343f06f37332232234343f223f37323234342e14e12e3426515f1342244554f3800f13525,0x525420020d8dc455005042055361613f273403f1e3e1230532435056161ca3302332e03e0530535461612e0525453030221e9f39f1ff39f214e561613b2303e0,0x32d9334f3a488224e15540400dac2dfdf61613e144303044022061163b2323e0003543e00061160030032532dede005500316f23332ddf3b350304f24b5c06f,0x257161f3c13e15530032002b233030435f3d0f4203f233c43f243f3d0e3f3e0e0c4b0c4c1b6c861610e144300342230e04f3e]) c l4 n4
 have l5:=(LNa l5_0 l5_1)
 have l6:=lSF2 s9d6 88 s9x5 (dH s9P 679 114 [0x1121ed712a292b32b11c31e001e041e0bc11b5b9b0b61e221e001e0bd1e0be1e041e32171e5712e5bfc5c6c71e301e80e2c0121e2c1f02c8f03c91010e1141e0,0xf041e5f051e021171e0f061e04171e701e130f0703f08caf09f0acb3030171e741e4f0bcccdce45cf54d0121e2f2a45541f2b1e20171e4f2c1e021e001e0f2d1,0x141eb4f0ef0fd1f1044f114e4322127312e13003f00f0bf00f0e0e032d2322f2e3224020e032e230302ab720e2f070707010e010f12b7ccb7f0f020e3d202d32,0xd40e4f150040e0f160e2101070020e4f17f2f0e14f182e10e1f3fcdf3fd10e2202e10e137f19131ba70e032234f30f1a3d5f31429ba230c003f08bacebaf1032,0xe0202d62f1b30f1c3d702e0127212e1f40f02f40ca4e12e40f1d2022d8f1e2242e342e14e12b3bb2bbc8bbf0945cf54f11bb75157f1f12d32d6224224e3d955,0xb24daf20505d5f3302e3121272e30202f3522db2e1f01f03f01f0a45542e744554e21dc41447744db4e00404f212e1b1b82b8c9b8cb44d04e02d42f1b2244224,0xe2c24f14b5f14bf3441473130034e1324f364234300344d94e034f220e243400f0cb9f0cc50e1455407010e010e2f1c4554020e2f380040e5f22037f3a131dd7,0x32f23f3b3d5f2423440e0ddb0ddc63003455430f1503d745b254c2340e14f250e0101070e0f3c0e020e24f41b6f41c70e14e10e14e10e34f25]) c l5
 have l7:=lSF2 s9d7 18 s9x6 (dH s9P 24 40 [0x7a797b37b17c37bcb5b9b0b6bdbebfc5c6c7c0c1]) c l6
 exact lSr2 s9B l7
def s10T:=0x88fbfe8888fbfe88
def s10E:=[(0,2,3),(1,1,3),(2,8,12),(3,1,9),(4,0,16)]
theorem s10B:bOK s10T R5 s10E=true:=by decide +kernel
def s10Z:=[(252645135,8,[0,1,3,4],false)]
def s10C:=uC [0]
def s10t:Tb:=(s10C.map (mC true s10Z),[],[[]],[3,7,9,10,11,12,13,14,15,16,17,19,20,21,22,23,27,31],[0,1,2,4,5,6,8,18,24,25,26,28,29,30])
def s10C1:=t16 s10t.cuts
def s10P:=[[0]]
def s10d8:=mD WD WP 6 6 [78420]
set_option maxHeartbeats 0 in
theorem s10L:Lw true R5 s10T 9:=by
 have z:∀ s∈s10Z,SP true R5 s10T s:=zS 0 s10B s9B s9L (zN)
 have tp:TP true R5 s10T s10t:=mTP2 z
 have c:=mDC2 s10B tp 1 16383 18 14 16384 (oL [72061992352890881,4503874522055680,281492157628480,0x400100040010004]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) [8,128,512,1024,2048,4096,8192,16384,32768,65536,131072,524288,1048576,2097152,4194304,8388608,134217728,2147483648] [1,2,4,16,32,64,256,262144,16777216,33554432,67108864,268435456,536870912,1073741824] s10C1
 have l8:=lSF2 s10d8 0 [] (dH s10P 2 5 [61313]) c (LN0 true s10T 7)
 exact lSr2 s10B l8
def s11T:=0x180018001800180
def s11E:=[(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
theorem s11B:bOK s11T R4 s11E=true:=by decide +kernel
def s11Z:=[(39321,5,[0,2,3],false),(42405,5,[0,1,3],false),(50115,5,[0,1,3],false)]
def s11C:=uC [0,66624,1,66625,67136,67137,2,68674,69186]
def s11t:Tb:=(s11C.map (mC true s11Z),[],[[]],[7,8],[0,1,2,3,4,5,6,9,10,11,12,13,14,15])
def s11C1:=t16 s11t.cuts
def s11P:=[[0,2,6,9,10,11,1,3,4,5,7,8,12,13,14,15],[16,17,18,19,20]]
def s11d3:=mD WD WP 14 22 [0xf22b2134bdcc0b1c9dd014]
def s11x3:=t16 s11d3
def s11d4:=mD WD WP 55 75 [0xf14013240132be4f2201324b2b30c8b60132b84bd01324ccb301f03b10132cf4c901324ddb3]
def s11x4:=t16 s11d4
def s11d5:=mD WD WP 5 5 [4900]
set_option maxHeartbeats 0 in
theorem s11L:Lw true R4 s11T 6:=by
 have z:∀ s∈s11Z,SP true R4 s11T s:=zE 0 1 s11B s3B s3L (zE 0 2 s11B s3B s3L (zE 1 2 s11B s3B s3L (zN)))
 have tp:TP true R4 s11T s11t:=mTP2 z
 have c:=mDC2 s11B tp 9 16383 2 14 16384 16385 268435455 [128,256] [1,2,4,8,16,32,64,512,1024,2048,4096,8192,16384,32768] s11C1
 have l3:=lSF2 s11d3 0 [] (dH s11P 0 0 []) c (LN0 true s11T 2)
 have l4:=lSF2 s11d4 3 s11x3 (dH s11P 30 32 [0x617081933062a082b044172a192b055]) c l3
 have l5:=lSF2 s11d5 12 s11x4 (dH s11P 18 30 [0xe11e1345b12e1b2b3b4b5b6b7b8b9]) c l4
 exact lSr2 s11B l5
def s12T:=0x1a1a1a1a1a1a1a1a
def s12E:=[(0,0,1),(1,4,6),(2,0,4)]
theorem s12B:bOK s12T R3 s12E=true:=by decide +kernel
def s12t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[1,3,4],[0,2,5,6,7])
def s12C1:=t16 s12t.cuts
def s12P:=[[0,1,2,3]]
def s12d1:=mD WD WP 6 10 [66459775284]
def s12x1:=t16 s12d1
def s12d2:=mD WD WP 13 21 [0xc034ba0b60f30b6d90b6]
def s12x2:=t16 s12d2
def s12d3:=mD WD WP 4 4 [308]
set_option maxHeartbeats 0 in
theorem s12L:Lw true R3 s12T 4:=by
 have tp:TP true R3 s12T s12t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s12T s)
 have c:=mDC2 s12B tp 0 31 3 5 32 1057 32767 [2,8,16] [1,4,32,64,128] s12C1
 have l1:=lSF2 s12d1 0 [] (dH s12P 0 0 []) c (LN0 true s12T 0)
 have l2:=lSF2 s12d2 2 s12x1 (dH s12P 2 2 [1]) c l1
 have l3:=lSF2 s12d3 4 s12x2 (dH s12P 4 4 [291]) c l2
 exact lSr2 s12B l3
def s13T:=0xad80ad80ad80ad8
def s13E:=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s13B:bOK s13T R4 s13E=true:=by decide +kernel
def s13Z:=[(13107,5,[0,3,2],false)]
def s13C:=uC [0]
def s13t:Tb:=(s13C.map (mC true s13Z),[],[[]],[3,4,6,7,9,11],[0,1,2,5,8,10,12,13,14,15])
def s13C1:=t16 s13t.cuts
def s13P:=[[0]]
def s13d5:=mD WD WP 5 5 [4900]
set_option maxHeartbeats 0 in
theorem s13L:Lw true R4 s13T 6:=by
 have z:∀ s∈s13Z,SP true R4 s13T s:=zS 0 s13B s3B s3L (zN)
 have tp:TP true R4 s13T s13t:=mTP2 z
 have c:=mDC2 s13B tp 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff [8,16,64,128,512,2048] [1,2,4,32,256,1024,4096,8192,16384,32768] s13C1
 have l5:=lSF2 s13d5 0 [] (dH s13P 2 5 [61344]) c (LN0 true s13T 4)
 exact lSr2 s13B l5
def s14T:=0x9898989898989898
def s14E:=[(0,2,3),(1,1,3),(2,0,4)]
theorem s14B:bOK s14T R3 s14E=true:=by decide +kernel
def s14t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[3,4,7],[0,1,2,5,6])
def s14C1:=t16 s14t.cuts
def s14P:=[[0,1,2,3]]
def s14d1:=mD WD WP 6 10 [0xf1104f2014]
def s14x1:=t16 s14d1
def s14d2:=mD WD WP 16 20 [0x174dc01401f064d9014]
def s14x2:=t16 s14d2
def s14d3:=mD WD WP 4 4 [308]
set_option maxHeartbeats 0 in
theorem s14L:Lw true R3 s14T 4:=by
 have tp:TP true R3 s14T s14t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s14T s)
 have c:=mDC2 s14B tp 0 31 3 5 32 1057 32767 [8,16,128] [1,2,4,32,64] s14C1
 have l1:=lSF2 s14d1 0 [] (dH s14P 0 0 []) c (LN0 true s14T 0)
 have l2:=lSF2 s14d2 2 s14x1 (dH s14P 2 2 [1]) c l1
 have l3:=lSF2 s14d3 4 s14x2 (dH s14P 4 4 [291]) c l2
 exact lSr2 s14B l3
def s15T:=0x3e3e3e3e3e3e3e3e
def s15E:=[(0,0,1),(1,0,2),(2,0,4)]
theorem s15B:bOK s15T R3 s15E=true:=by decide +kernel
def s15t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[1,2,3,4,5],[0,6,7])
def s15C1:=t16 s15t.cuts
def s15P:=[[0,1,2,3]]
def s15d1:=mD WD WP 6 14 [8955953044137780]
def s15x1:=t16 s15d1
def s15d2:=mD WD WP 15 21 [0x1c034f051b61374f0b134]
def s15x2:=t16 s15d2
def s15d3:=mD WD WP 4 4 [308]
set_option maxHeartbeats 0 in
theorem s15L:Lw true R3 s15T 4:=by
 have tp:TP true R3 s15T s15t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s15T s)
 have c:=mDC2 s15B tp 0 7 5 3 8 4681 32767 [2,4,8,16,32] [1,64,128] s15C1
 have l1:=lSF2 s15d1 0 [] (dH s15P 0 0 []) c (LN0 true s15T 0)
 have l2:=lSF2 s15d2 2 s15x1 (dH s15P 2 2 [1]) c l1
 have l3:=lSF2 s15d3 4 s15x2 (dH s15P 4 4 [291]) c l2
 exact lSr2 s15B l3
def s16T:=0x89a889a889a889a8
def s16E:=[(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
theorem s16B:bOK s16T R4 s16E=true:=by decide +kernel
def s16Z:=[(3855,4,[0,1,3],false),(13107,5,[0,2,3],false),(65280,4,[2,0,1],true),(42405,4,[0,1,3],false)]
def s16C:=uC [67136,40899200,40435841,75007105,2,4672,0,3,33345,2626,33857,65601,67137,69185,1]
def s16t:Tb:=(s16C.map (mC true s16Z),[],[[]],[3,5,7,8,11,15],[0,1,2,4,6,9,10,12,13,14])
def s16C1:=t16 s16t.cuts
def s16P:=[[4,0,2,6,7,8,14,16,11,12,10,24,13,3,15,19],[17,18,25,1,5,9,20,21,22,23,26,27,28]]
def s16d3:=mD WD WP 9 20 [0xf140fd22824fd22903b1]
def s16x3:=t16 s16d3
def s16d4:=mD WD WP 66 110 [0x13f3124f28013a013fd132a013fd1324f0bdd0124f1401fd105a013b101b1fd16cf1401b1b2f140134ddb3013f63240f6413afd22a0b6]
def s16x4:=t16 s16d4
def s16d5:=mD WD WP 17 26 [0x13724f0b013af14b3b2b3ddb3]
def s16x5:=t16 s16d5
def s16d6:=mD WD WP 5 5 [4900]
set_option maxHeartbeats 0 in
theorem s16L:Lw true R4 s16T 7:=by
 have z:∀ s∈s16Z,SP true R4 s16T s:=zS 0 s16B s14B s14L (zS 0 s16B s3B s3L (zS 8 s16B s15B s15L (zE 0 2 s16B s8B s8L (zN))))
 have tp:TP true R4 s16T s16t:=mTP2 z
 have c:=mDC2 s16B tp 15 1023 6 10 1024 0x4010040100401 0xfffffffffffffff [8,32,128,256,2048,32768] [1,2,4,16,64,512,1024,4096,8192,16384] s16C1
 have l3:=lSF2 s16d3 0 [] (dH s16P 2 3 [440]) c (LN0 true s16T 2)
 have l4:=lSF2 s16d4 2 s16x3 (dH s16P 19 26 [0x21b21b2b20012e2b31e32701b9]) c l3
 have l5:=lSF2 s16d5 14 s16x4 (dH s16P 115 15 [0x3141e0532525e034ba3b3007112a4243440e04b5b61431a3aa3b40028821bbbcbd4be13b00e1b088080b70029921bf71b00b00e09909114c07c12b1b1200113b,0x4b70b130b110100]) c l4
 have l6:=lSF2 s16d6 5 s16x5 (dH s16P 28 32 [0x56653b373b500b6366536506066300b4]) c l5
 exact lSr2 s16B l6
def s17T:=0xaefcaefcaefcaefc
def s17E:=[(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem s17B:bOK s17T R4 s17E=true:=by decide +kernel
def s17Z:=[(21845,3,[1,2,3],false),(13107,3,[0,2,3],false)]
def s17C:=uC [0,1]
def s17t:Tb:=(s17C.map (mC true s17Z),[],[[]],[2,3,4,5,6,7,9,10,11,13,15],[0,1,8,12,14])
def s17C1:=t16 s17t.cuts
def s17P:=[[0,2,3,1]]
def s17d3:=mD WD WP 9 13 [0xb2132403f06b1]
def s17x3:=t16 s17d3
def s17d4:=mD WD WP 5 5 [4900]
set_option maxHeartbeats 0 in
theorem s17L:Lw true R4 s17T 5:=by
 have z:∀ s∈s17Z,SP true R4 s17T s:=zS 0 s17B s6B s6L (zS 0 s17B s0B s0L (zN))
 have tp:TP true R4 s17T s17t:=mTP2 z
 have c:=mDC2 s17B tp 2 31 11 5 32 0x4210842108421 0x7fffffffffffff [4,8,16,32,64,128,512,1024,2048,8192,32768] [1,2,256,4096,16384] s17C1
 have l3:=lSF2 s17d3 0 [] (dH s17P 0 0 []) c (LN0 true s17T 2)
 have l4:=lSF2 s17d4 2 s17x3 (dH s17P 4 4 [291]) c l3
 exact lSr2 s17B l4
def s18T:=0xeac8eac8eac8eac8
def s18E:=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s18B:bOK s18T R4 s18E=true:=by decide +kernel
def s18t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
def s18C1:=t16 s18t.cuts
def s18P:F (F Nat):=[]
def s18d3:=mD WD WP 5 5 [4900]
set_option maxHeartbeats 0 in
theorem s18L:Lw true R4 s18T 4:=by
 have tp:TP true R4 s18T s18t:=mTP2 (zN:∀ s∈([]:F SD),SP true R4 s18T s)
 have c:=mDC2 s18B tp 0 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [8,64,128,512,2048,8192,16384,32768] [1,2,4,16,32,256,1024,4096] s18C1
 have l3:=lSF2 s18d3 0 [] (dH s18P 0 0 []) c (LN0 true s18T 2)
 exact lSr2 s18B l3
def s19T:=0xbcbcbcbcbcbcbcbc
def s19E:=[(0,6,7),(1,0,2),(2,0,4)]
theorem s19B:bOK s19T R3 s19E=true:=by decide +kernel
def s19t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[2,3,4,5,7],[0,1,6])
def s19C1:=t16 s19t.cuts
def s19P:=[[0,1,2,3]]
def s19d1:=mD WD WP 6 14 [0xfd16314fd16634]
def s19x1:=t16 s19d1
def s19d2:=mD WD WP 10 19 [0xfb0134bab3fb2b3dcb3]
def s19x2:=t16 s19d2
def s19d3:=mD WD WP 4 4 [308]
set_option maxHeartbeats 0 in
theorem s19L:Lw true R3 s19T 4:=by
 have tp:TP true R3 s19T s19t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s19T s)
 have c:=mDC2 s19B tp 0 7 5 3 8 4681 32767 [4,8,16,32,128] [1,2,64] s19C1
 have l1:=lSF2 s19d1 0 [] (dH s19P 0 0 []) c (LN0 true s19T 0)
 have l2:=lSF2 s19d2 2 s19x1 (dH s19P 2 2 [1]) c l1
 have l3:=lSF2 s19d3 4 s19x2 (dH s19P 4 4 [291]) c l2
 exact lSr2 s19B l3
def s20T:=0xabe8abe8abe8abe8
def s20E:=[(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
theorem s20B:bOK s20T R4 s20E=true:=by decide +kernel
def s20Z:=[(21845,5,[1,2,3],false),(50115,4,[0,1,3],false),(13107,3,[0,3,2],false),(255,4,[0,1,2],false),(3855,3,[0,3,1],false)]
def s20C:=uC [34111616,1,2,73958528,3,73959040,32832,4,33344,33856,34368,66112,66624,68160,68672,0]
def s20t:Tb:=(s20C.map (mC true s20Z),[],[[]],[3,5,6,7,8,9,11,13,15],[0,1,2,4,10,12,14])
def s20C1:=t16 s20t.cuts
def s20P:=[[1,4,2,0,7,8,17,16,6,22,23,20,21,11,13,15],[18,19,24,5,9,28,10,31,32,12,35,14,3,25,26,27],[29,30,33,34,36,37]]
def s20d2:=mD WD WP 8 16 [0xc9f20b84bdf20cf4]
def s20x2:=t16 s20d2
def s20d3:=mD WD WP 45 79 [0xf062fb64f20f30f0624f2032b84bdf20324f2012cf4c9f20124c90f06b84bd0f06cf4fd22b1324]
def s20x3:=t16 s20d3
def s20d4:=mD WD WP 120 48 [0x132fb640f30f0624f2013b6f2013a03f062b84bd03f062401f062cf4c901f06240132fd22c4fd12f013240132fb74013af3f032b840132fd0d94013ad9012cf,0x4c9013b84df01324013fd22dabd013cf4fba0132401f52b1]
def s20x4:=t16 s20d4
def s20d5:=mD WD WP 42 54 [0xf301324013f06af3f013ad9b30132b84bd013240132cf4c901324]
def s20x5:=t16 s20d5
def s20d6:=mD WD WP 5 5 [4900]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20L:Lw true R4 s20T 7:=by
 have z:∀ s∈s20Z,SP true R4 s20T s:=zS 0 s20B s3B s3L (zE 1 2 s20B s19B s19L (zS 0 s20B s0B s0L (zS 0 s20B s7B s7L (zS 0 s20B s0B s0L (zN)))))
 have tp:TP true R4 s20T s20t:=mTP2 z
 have c:=mDC2 s20B tp 16 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) [8,32,64,128,256,512,2048,8192,32768] [1,2,4,16,1024,4096,16384] s20C1
 have l2:=lSF2 s20d2 0 [] (dH s20P 0 0 []) c (LN0 true s20T 1)
 have l3:=lSF2 s20d3 2 s20x2 (dH s20P 6 6 [7759734]) c l2
 have l4:=lSF2 s20d4 9 s20x3 (dH s20P 46 59 [0x73e06007236b5b6b0b1b59002b6ab0a002b193b7c12001b8b80010900a0]) c l3
 have l5:=lSF2 s20d5 22 s20x4 (dH s20P 167 90 [0x38320e12721246005e1358535b5b62460e1b0b1009a1b7c213b903020500c3c40011b920e1ba23bb03050200c5c60011bb40e1bc4b2e013b23b2b0ba2121e1bd,0x4b70c7223be232e0c80421be2b12e11bf1b3e013b33b39bc1bf2b70c91141e143c0432ca021141c04a4bd11411]) c l4
 have l6:=lSF2 s20d6 8 s20x5 (dH s20P 24 33 [0x8b48b48b48b41b48176b5b61b0b1119a1]) c l5
 exact lSr2 s20B l6
def s21T:=0xadf0adf0adf0adf0
def s21E:=[(0,8,9),(1,9,11),(2,0,4),(3,0,8)]
theorem s21B:bOK s21T R4 s21E=true:=by decide +kernel
def s21Z:=[(52428,4,[0,2,3],false),(13107,4,[2,0,3],false),(65280,4,[2,1,0],true)]
def s21C:=uC [75006080,0,1,2,32832,34368]
def s21t:Tb:=(s21C.map (mC true s21Z),[],[[]],[4,5,6,7,8,10,11,13,15],[0,1,2,3,9,12,14])
def s21C1:=t16 s21t.cuts
def s21P:=[[1,3,2,6,0,4,5,7,8,9]]
def s21d3:=mD WD WP 5 9 [67950739764]
def s21x3:=t16 s21d3
def s21d4:=mD WD WP 18 24 [0xfb2013240137af0b013adcb3]
def s21x4:=t16 s21d4
def s21d5:=mD WD WP 5 5 [4900]
set_option maxHeartbeats 0 in
theorem s21L:Lw true R4 s21T 6:=by
 have z:∀ s∈s21Z,SP true R4 s21T s:=zS 2 s21B s19B s19L (zS 0 s21B s8B s8L (zS 8 s21B s12B s12L (zN)))
 have tp:TP true R4 s21T s21t:=mTP2 z
 have c:=mDC2 s21B tp 6 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) [16,32,64,128,256,1024,2048,8192,32768] [1,2,4,8,512,4096,16384] s21C1
 have l3:=lSF2 s21d3 0 [] (dH s21P 1 1 [4]) c (LN0 true s21T 2)
 have l4:=lSF2 s21d4 1 s21x3 (dH s21P 12 12 [2282003496998]) c l3
 have l5:=lSF2 s21d5 4 s21x4 (dH s21P 20 25 [0x20e137891e30e120020e11e1]) c l4
 exact lSr2 s21B l5
def s22T:=0xaac0aac0aac0aac0
def s22E:=[(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem s22B:bOK s22T R4 s22E=true:=by decide +kernel
def s22Z:=[(52428,3,[0,2,3],false)]
def s22C:=uC [0]
def s22t:Tb:=(s22C.map (mC true s22Z),[],[[]],[6,7,9,11,13,15],[0,1,2,3,4,5,8,10,12,14])
def s22C1:=t16 s22t.cuts
def s22P:=[[0]]
def s22d3:=mD WD WP 5 5 [4900]
set_option maxHeartbeats 0 in
theorem s22L:Lw true R4 s22T 4:=by
 have z:∀ s∈s22Z,SP true R4 s22T s:=zS 2 s22B s0B s0L (zN)
 have tp:TP true R4 s22T s22t:=mTP2 z
 have c:=mDC2 s22B tp 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff [64,128,512,2048,8192,32768] [1,2,4,8,16,32,256,1024,4096,16384] s22C1
 have l3:=lSF2 s22d3 0 [] (dH s22P 1 1 [0]) c (LN0 true s22T 2)
 exact lSr2 s22B l3
def s23T:=0xaacdfac0aacdfac0
def s23E:=[(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,0,16)]
theorem s23B:bOK s23T R5 s23E=true:=by decide +kernel
def s23Z:=[(252641280,4,[3,1,0],true),(1145324612,3,[2,4,3],false),(1431655765,6,[2,1,4,3],false),(858993459,7,[3,0,2,4],false),(202116108,3,[0,4,3],false),(3435973836,5,[0,2,4,3],false),(4042260480,3,[0,1,3],false),(65535,4,[2,3,0,1],false),(5570645,3,[1,4,2],false),(858980352,4,[2,0,3],true),(1347440720,3,[1,3,4],false),(2576980377,7,[0,2,3,4],false),(3425946675,7,[1,0,2,4],false),(4027576335,6,[0,1,2,4],false),(4278190335,4,[0,1,2,3],false)]
def s23C:=uC [0,1,76121218,104401539,75074178,4,99909,42472579,101442,99394,98882,3738243,66626,108015454915,6,8456835,109579906,68165,67636866,68161154,134318722,114358815427,7,8,114430578371,115504320195,137986691,73282,104337027,72258,110630019,9,2624,10,32835,8981643,110630531,139034755,4163,34371,139559043,45739938499,37952,68163,5,3650,100930,4786819,5311107,105450115,105974403,68172,8981123,9505411,65602,109120131,110692995,8982147,4787843,2627,110627459,76025475,77074051,13,110628483,4684,102988,104012,98892,99916,76123779,9014915,101964,106532483,102338179,5699,98371,137892483,105386627,105910915,109056643,110629507,77169794,136941699,9015427,102338691,100767363,14,42567299,76121731,2,69187,3651,12,101955,4675,5187,102467,104003,99907,3]
def s23t:Tb:=(s23C.map (mC true s23Z),[],[[]],[6,7,9,11,12,13,14,15,16,18,19,22,23,25,27,29,31],[0,1,2,3,4,5,8,10,17,20,21,24,26,28,30])
def s23C1:=t16 s23t.cuts
def s23P:=[[0,23,1,5,14,31,22,3,8,44,10,90,32,33,26,34],[63,27,6,7,11,59,37,17,29,46,9,36,105,106,102,104],[43,12,101,103,149,47,76,2,108,112,114,116,119,123,142,152],[169,92,107,109,113,117,15,124,38,4,110,111,118,121,122,126],[131,133,135,136,139,140,141,30,151,153,155,156,158,198,233,93],[115,128,21,134,137,138,144,147,148,150,154,157,40,159,57,173],[196,65,69,95,99,100,127,129,130,132,28,143,161,164,168,171],[172,174,183,185,186,187,200,209,238,75,120,125,145,160,162,165],[45,54,170,175,176,177,182,184,189,193,197,206,207,208,210,211],[212,213,221,223,224,72,236,237,239,254,20,146,163,53,166,178],[179,181,188,190,191,192,195,199,201,202,203,204,205,214,215,216],[217,218,220,67,222,225,227,229,230,231,232,234,235,240,241,249],[250,251,252,262,264,268,270,280,281,301,304,313,316,332,333,94],[13,16,18,48,51,167,180,61,194,64,219,226,228,242,243,245],[246,247,248,253,255,256,257,258,259,260,261,265,266,267,269,271],[272,275,276,277,278,279,282,283,284,285,286,287,288,289,290,291],[292,77,300,302,303,82,309,311,312,315,320]]
def s23d3:=mD WD WP 28 51 [0xf37f41174d072f654f32f11024f16f32014f320b8cf4bcf19b6]
def s23x3:=t16 s23d3
def s23d4_0:=mD WD WP 354 89 [0xb2172fd16d4fbb172ca4f11b23f3154b2fd22f32ab232f66af11b225ca4dbf11b2254b27b8cfab2172f674fd16e17254fd16fb3b213fd170af41172ca4d072b8,0xad03f62254f37d01724bcd013f31403f31f6654f1603b1fd23032b102f665ca4db02f6654f110b92ca4dbbcf11024032fd23154f11f6832a0f622cfa072b8f67,0x4c90f62254072f65a07fbcb8a03fd2322af1601b9ca4fd171012af3201724dbf16bc014f16f681354f1bf2f32a0fd2331324f19f69b6b23f6ab854b2d03b8d34,0xf6b03f38b8402b8fbdf074f37f4101340fd2342b854d0032f654d002b8fbd40b9b8cfca402f65cf54f192b8b1dbbc0b8cf4f32032b8402f65fbd54bcf1932b84,0xf1b32f38afd133bc02af32012cf4bcf19b6f3632f6654f32032f534f32012c14fd235f320324bcfd172f19134]
def s23d4_1:=mD WD WP 6 13 [0xfd134bcf19134]
def s23d4:=(s23d4_0++s23d4_1)
def s23x4:=t16 s23d4
def s23d5_0:=mD WD WP 357 33 [0xb2f2f37254b21f63b1b2f5f1b1b2132f1e6b2f361326fbb137af69b3f11b2b6f11b23ab2372b8ab2172cf6c9b21726b21725ca4dbb217254b213f3176f16b213,0xaf16b21326b213fd135afd136b213af41137ad0372b86d0172ca4d013f31254bcd0137240372f6654fd17303726c9f110b1f1103f31af16f1103a032f666f110,0x25ca4dbf110254f1103b9b1bcf1103ac4372b86072b8cf6c9072b860f60b6df0b6072b85ca4db072b854032b8f1e6f16032b8603f6272603f622b8603f6226f0,0x8032b8a03fd135b1fd13603b10172f674f160125ca4017b926f370172540172fbc6dbf160126dbbc01724bc013f3154f16f361326fd173f160b1f16013b96f16,0xbc01360132fd1706fd17101326f68137a]
def s23d5_1:=mD WD WP 391 112 [0x13fd236254032fb4b86fd23701324dc02b8cf54f91b21326c432beb8603beb8cf603beb85d34f91032b854f29132be6f36b30132bef6740132fbebe4fd23803,0x2be540132befd23940132befd23a4fd137032be540132fd138ca4fd23b013254f19132be60132fd1746f1b132be6f68b3012fd23c60f2f3f632a0f2f325f9240,0xf69f2f3254b2d0b603f632b86b20132fd16d4b2fd23d01324fbb0132ca4b2d0132f924b2f1b13254b2d0f6913240f6932b854db0f691324b213fd108254b2d01,0x3f6a6b2132ab2d0f41136b2d032b86b2d0132ca4f23b2d01324b2d0132d34bcb2d01324b203b8cf54b203b85d34b20132f674b20132fbe4b213f932540fd16e1,0x3ab2f7ab6fd137b20b1fd16f01b1b2f19b6bc032b8f07403f49b854f6b032b1f6b03a032f38b8f074032fd23eb85403fd1082afd23f01326]
def s23d5_2:=mD WD WP 349 49 [0xf1b132f6a54032f6ab86f410132ca4f23f4101324fd240032b854fd241b3c4d0b6d0032b8ca4f23d0032b84d0032b8d34bcd0032b84d0032f386f94d00326fd2,0x42013254f29d0b6fd2430b6f37d001324f29032b8540f602b8cf6df0b602b8cf5ca4db02b8cf5403b9b1bc03b1032b8fd1756fd176032b860f36b6b3032b8f67,0x4032fbeb84032b8fd177403fbf2b85403fbf2b84bcdd03b85403fd2442afd24503b1dff230b103f93b1032b8fd1786bc0f3932b84f7a032b85403b92b8ca4f37,0x32b854032f38b8ca4032f65b854032f6560f1932b8ab3032fbcb103b103fd179b1dbbc032b84f2303b9af23032f386032b8c1540b6f5402b8af1b03b6f1bb60,0x32f38b8d340f6832b85403fd10ab1bc032f38b84f94bc0326]
def s23d5_3:=mD WD WP 246 35 [0x32b8fd24654032b8fbd602f38b102b1fd13302f38b8afd13302a0fd17a3b6dbf29012601b92cfca40f1912cf54b3dbbc012cf4fd17b0f363254fd17bb6f3613,0x2f1eafd24701326bc013f9324fd2480132540132fd139ca403b92f53601b92c16f32013b924f320136f37013b9a0fd24913254fd24af370b1fd13401b1bc0f19,0x1324fd172f1913254f19132fd1746fd134f191326fd24bb3bcf191324fd24c013254bcf3201324f230132fd1394032f53c1540b6f5402f53af54bc0124013fd1,0xab9afd17c0136f91f1b13254bcfd24d0b1]
def s23d5:=((s23d5_0++s23d5_1)++(s23d5_2++s23d5_3))
def s23x5:=t16 s23d5
def s23d6_0:=mD WD WP 374 15 [0xb2137254d0b3f110b6f1103a0372b8a0172cf6c90172601725ca4db017254013f31b1013f3160132f1e6f16013726f160136013fd135afd136013a0137b9abc0,0x13760132fb490fd17d1326dc032b86dc012cf6b2132be6032beb860132becf6c90132be90132bef1e9fd24e0132be9fd17e0132901f3932be60132be5ca4db01,0x32be54f23b30132be5d34bc0132be540132fd13890132be5fd17f4f910132be54f9101329b20f2fb1b2013f63ab3b2f5f013afbbb6b201325f924b20f6913254,0xb3b2d0b6b2032b86b20132cf6c9b201329b201f39ab201325ca4dbb2013254f23b3b201325d34bcb2013254032b85f074bc01326013f49254f6b013ad0013fd1,0x8ab3d00132f6a6]
def s23d6_1:=mD WD WP 352 121 [0x132f6a54d0f4101326b3d0032b86d00132cf6ddd001329d00132ca4f23d001324d00132d34bcd001324c4032b8540f03b6032b8cf6c9032b86ddb30f60b6df0,0xb60f39b6032b85ca4db032b854f23b303b9b1032b85d34cb032b854bcb3032f38af94032a013f6c2601f032cf6f2901326012cf5ca4db012cf54013b9b1bc013,0xa0132fd1759fd176013260f36b6b30132f6740132fbe40f64132540132fd1774013fbf254013fbf24bcdd013254013f9360132fd1786fd24f01326bc01f39324,0xf7a013254fd1370b1013b92ca4013fd250254f37013a0f19b6b30132fbca013fd17926dbbc01324f23013b960132fd1395403b92f536013b92c16013a]
def s23d6_2:=mD WD WP 69 101 [0x1b92c15401b1f5401b92af5401abc013b924013b92d34f1b013254f1bb60f95b3cbbc01324bc0f6813254b3bc013fd10aab3]
def s23d6:=(s23d6_0++(s23d6_1++s23d6_2))
def s23x6:=t16 s23d6
def s23d7:=mD WD WP 104 2 [0x137254dc013a0132be6b20132601325f074d0013254032b8601f0332a0132cf6c901326ddb301f39b101325ca4db013254f23b3013b9a01325d34cb013254bc,179]
def s23x7:=t16 s23d7
def s23d8:=mD WD WP 6 6 [78420]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23L:Lw true R5 s23T 9:=by
 have z:∀ s∈s23Z,SP true R5 s23T s:=zS 16 s23B s12B s12L (zS 2 s23B s6B s6L (zS 0 s23B s13B s13L (zS 0 s23B s16B s16L (zS 2 s23B s0B s0L (zS 2 s23B s17B s17L (zS 20 s23B s0B s0L (zS 0 s23B s18B s18L (zS 0 s23B s0B s0L (zS 16 s23B s15B s15L (zS 4 s23B s6B s6L (zE 0 1 s23B s20B s20L (zE 1 3 s23B s16B s16L (zE 2 3 s23B s21B s21L (zE 3 4 s23B s22B s22L (zN)))))))))))))))
 have tp:TP true R5 s23T s23t:=mTP2 z
 have c:=mDC2 s23B tp 101 32767 17 15 32768 (oL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) [64,128,512,2048,4096,8192,16384,32768,65536,262144,524288,4194304,8388608,33554432,134217728,536870912,2147483648] [1,2,4,8,16,32,256,1024,131072,1048576,2097152,16777216,67108864,268435456,1073741824] s23C1
 have l3:=lSF2 s23d3 0 [] (dH s23P 0 0 []) c (LN0 true s23T 2)
 have n3:6=s23d3.length:=by decide +kernel
 have l4_0:=lSF2 s23d4_0 6 s23x3 (dH s23P 28 51 [0x2ccc7c3cc7c7c8c8c3c40c8c4c4dec7c3c1c2c1c2c1c2c1c22]) c l3 n3
 have l4_1:=lSF2 s23d4_1 6 s23x3 (dH s23P 0 0 []) c l3 n3
 have l4:=(LNa l4_0 l4_1)
 have n4:65=s23d4.length:=by decide +kernel
 have l5_0:=lSF2 s23d5_0 65 s23x4 (dH s23P 229 5 [0x3b7c70b73b8b70c303c8c4b7e0c1b722c2d738cdb7bfcdad80c3dfc2b98f000d7c8ab780b7ce08d93cff1500c3d9c60f954cff9570700800d080da840daf01d1,0x77db2472f012c822732d1f96c1f96f3ff02f0322f02bc44bc4f97c24f97d2433773e04f033e0fd013d74dcf40243d2f04243dc22cdf2b22f16f2cf5f22cfbc2f,0x2d2f053723722f5ff15f2bf2c77db22f2e00ccd80044f16f170e0bc6f06c3d2f18f06f07270d0f0503f08f07dcf08dab837d1324f060f19f08ce0270720f180f,20249]) c l4 n4
 have l5_1:=lSF2 s23d5_1 65 s23x4 (dH s23P 96 26 [0x1102e1001b70e11011461144f1af1a3fd018c73fd0190f09c3f1ab32f0af09b6f0bb38f0bd34f2fb6d3bdcdded323f17d83f0c0df7200520f00035400f0a11,0x5115b1151177f305f1bf301700]) c l4 n4
 have l5_2:=lSF2 s23d5_2 65 s23x4 (dH s23P 148 116 [0xf0bb3ccd9f410f6032cff1c2d322de2f1d240b200cc7f41d0b22c9f1e1f0d1d43c93d41b42fd0233e2b13b83f163f17353e0b13e0f0c31e051e05151c05dbbc2,0x13c95f0e72332bce0f2db15f1cf1eb1f1fbc5577f0d3e0535f0ff0537713e01311f0ef0f1d43352b11bb3e31311b3b3f105f10b1dededd212f20]) c l4 n4
 have l5_3:=lSF2 s23d5_3 65 s23x4 (dH s23P 115 72 [0x1fd027bc53f1bf1dbbbcf1fbcbc3e3f213b1f20c90f11f0dfd0290e0f2204f11f22d473b833f423e02b7fd02a3b831003f310f43f315f4305f6106f07050f0e5,0xf110e0720753035c600c6f32f4435400f0a0e1f32f44f0f5f22060113e21160e311001e0]) c l4 n4
 have l5:=(LNa (LNa l5_0 l5_1) (LNa l5_2 l5_3))
 have n5:236=s23d5.length:=by decide +kernel
 have l6_0:=lSF2 s23d6_0 236 s23x5 (dH s23P 1202 15 [0xc7b90c3c800c4c10088c2d7b9e0b7b7cdd8dfb988f00ced9cff15c4d0daf01d1040e4c2f3f800774f027700840e0f0300d2440e1dc47e1f40f042323e0b2cd44,0x224f2b44f164f2c4e22e23c527729f2d299242924232f45f452f45d8242f45343434f053f2e4f0644f182323e0bedfbef07bef0222f08f19f1af09f0af0b1d3f,0x301f1bf41f602f0429f1cf1d55c97700af002a24a4e0f08ca7741448a8240e62807010a00f1e0e1bfce00f98f2bf19f98110e1b2d900b20f0320e044bc4f05f0,0xafd031707004f0d40e080800d400f0e0e2280704f1f0e2c6cf004334f2ef0bfd0324f0f0e0f1080f15f997dbf16804bf4420201e0d272197db721db081801241,0x14e060061f20ac4a4d3fd034747272494e1bf44004087f0402dbd0f62f2c4e02f110e0bf2f62772f2229708204a6006bfe0daf30f6244f0df0ff42f310e1f46f,0x1067272f1dfd03700480e4646440060074292477404f434140b2d1c9fd038008c25f06f99740d464f6141f42f32840644f44dc5f18f10f20f3160aa2a2af63f,0x2372720eb2124001171292177010e910f9a1101003c5223f63313223353b12323f333e0b13830a01010022f33fd03af23b20e1118e1011b7b7c41881d52121e1,0xf47f3413d331228baf3511227151f248f36f34040a20f4880a08f49f4a01c4f36baf6414bf0f48aaf65f9b01014072274a0820400441e2410404baf6640f4b01,0xf37f4c80f3801404040608f39f35108006f3a820606011010616117272046f670604f4b6080216e0f39b6106f3abd0d5616b6722704406bd66b6d5f24fd03c,0x118b973f4d13221f681f69b7b7c7121211f6a18f4df9c140c3c48aa0a0aa47272f4ef9c4414e080024004a3fd03e01c18f9df6bc86176292677064b546006166,0xc21e0f25616f685106f4f8f120f69f9e618d5f6c0b606d7b6b6672270440200866f3bf9e6f6d61f120e0d5f6af2f4488f4f00f6cb7b7f6ed1f6ff70d5f7188f5,0xf2fe0f51f52f3cf53113f4e13228b48151f3bdf12121b7b71f50f5418b9f551f26ca04bff00c48f54ac18f56f723b801ce35044006f738fd042540f250100f7,0x4d9f518f75b9f760f9f01f77835400f6dcf40408d1f78560f52fd044b310b6f3c8f12f55bd8d5f27560f532525be55b1353b1855f5715f7951f585f59f7a5fa0,0x252e2550e11060f5750010212611007219717251f7911001b50ec10e112b66272270e7b6b65f58f59550e24040060240e2b2f6e407272f7bfd0460440e014fa1,0x40e1661f6f80602]) c l5 n5
 have l6_1:=lSF2 s23d6_1 236 s23x5 (dH s23P 1507 98 [0xbde0f702bd020f7c0f7dfd047727204046e18002bd6680f5a708f7162002712921770440662100188f3f1e2f7ef7f6116553f7bc931f7df241f1322f8022f02b,0xebef50bef812525f5bf5c77f3df5df82f8340644fa248fa3b2064fd0f44684f5a7060e160f25f7ec60b20f0300b2f5120e050f5b570700b20e1fa40e02020e07,0xe160e06006f7f00b2f52f5cfd0490e11e00e0bdf3c20800f3d570e06068826266277b260e36e01dcb6b6f53f5dfd04a2232f1c21272e0f13252f072f472e3f8,0x1b922123e1133f3e353b1313313f08f33f34f542d32fa53131fa6fa711f84f85caca33f86f87b4272fa855f5e23fa9faa332be3e0f267223e05fab33b1facf19,0x3e1133b13b8321121f26331dddd115fad11faefaf1131311c01f882fd10723f1a3f5f3223b4713e053b1fa6332233b1dd3b1323f1c2e01373e0f89353f093fa7,0x332323fb0c032fb123e1fb23132233b13e053353b1f8af0ab15f5b252fb3f84b1bcbc3535b15e0f8b5151fb4fb55fd1115fd112252593323fb6fb7332be3e1fb,0x8fb9331fba322335f0b3f853e35535f8c2b1c92551b1f5e1f8922b133b1f5cb1fb03535e0f8db1fbbb12121e03fbc1fbd31fbe1f861f8bf8d1e0551f27151511,0xf35f555f3d25be52fbf5fc0b15353b1b3b31515f275fc15b42721121123b1131e0cbcb15115b1151e052fc2f2423fc3f5e355722b411dedef57f5df87f88f8af,0x8c551515fc4fc52fd1252f13f7af823fd126fd127fd1283fd129fd12af89b1b1fb5fbb1b41755fc1fc4552e05522fd12b523b1531b47159225f835b15e0fc552,0x250e111007272110e110db8240e110e011040b5b50e14a72270a4080026006fc6a4af36aafa3fa5fc6b2fc74b20b20b2f84fd04e4bc0e1f8e010e040e040bb0e,0x2fc8fc90e0104004fc7f85fd04f330e0f8f0040f26caf8640f8e00640e2f87f8f602426fa8fd0507272004bb0e96402b242722740e04006f5efd0510e160e0b8,0x33b80e1bff48bfc10e1b8772fd1312970e12abf80e1fa9b800b8b833fd132b80e1bffd133f11c10e5b83faab8b830ef00cc3ccf1700f1e0e0ccf49ccf560e5f1,0x73fabf17530ef00f0c33f0c0e1fcaf4afcaf720e5f0c3facf0cf0c30ef004e11172270a40082060061e25150e11e10e715fad5510e3b50e8242660067272faec,0x60060e94060061c01c0044064461e1044064461c0fafc0c010404040400640f27506f880e1f46f73007272fb1fd0530e514fd13440e2fcb242fd136fb2fd054,0x72720ed2142742924770e740c0110e31060c00060e2fcb0f8afd0550e210072270e11b2f3710e3b2f7500fb35b202e10e12552950e52f662f760edd40fccf255,0xfcd5f8b50e0f900e0f8e0e2fd13a0fce0f912121e07219717211001bb0e110e72fd13df3725772fd13e2970e8f910f0e0b2b20fa4fb450e1f910e2c63350e1c,0x6f4cc6f770e172270e11f38fd13f10e1fb65fc80e1fcf53350e1fd141fd142fd143fd1440e553fb75530e3fc90ebfd145f1f02f382fd1463fb8fb95372720eb2,0x1217219717231fba130010e210e810e110fd147fce0fcffd1450e210060e0f10050f8c5f8f0e360e060fd1486e0f8dfd056060e2116e11172720404fccfd1480,0x80211600621263fd1496fd14a36fd14b6fcd661657661e06e0fd149bb004f9060060440242b20440fbcbb72720404040e9]) c l5 n5
 have l6_2:=lSF2 s23d6_2 236 s23x5 (dH s23P 288 54 [0x61166bb6fd14abb6bb6110e2661006f9061bb1bb1e244b260061bbfbdbbbb1bb44bb60061400600640040e06bb006116636fd14bf216f213110060f920e060ef,0x20133f211e10e113fbef21f2130e6f92f9360e216e0110606f920011001e1010e410fd14e60e072270e18bd620e1b3e10e1bdf39bdf120e1fbfb3e20e1f12f7c,0xfd14fbd0e5b3b3fc0b3e00ef20110072270e118260e1110e010fd057fd14e10e360e111662606e0fd058b6f32b6f3ab6667227044020086006fc2fd058040f93,0x5fd15066040242b20b24074727249fc3fd0590440e640c00e1f930]) c l5 n5
 have l6:=(LNa l6_0 (LNa l6_1 l6_2))
 have l7:=lSF2 s23d7 142 s23x6 (dH s23P 1100 84 [0x7c587080880e28b0b08b0c78b000b0c307477077c5b44c577c5c5c8c47c5c17c5c5700c58e004c20d7400cd0d80dff004ced9cf4b54f150e14d0da00f0100c50,0xe090e070e3d10e0f3f0e5833f230e2808b08b00e5f230f233f02f23fd05b30e3f030ea8ba8ba8b08b088b0881d21b0d28b08b0bae11badcbaba117ba9ba719ba,0xe11f40f04110f2bcef1601f2cf2df05f2ef068e01f181f071f08f19010f1af091d2bab97d6f0a9f1419b9d67b410f0bd31b5f3008e01f1bf41010f60f1c8b0d6,0x8b0b98b0c78b0b0881d288b08b0b08b0f1db9d6b9d6b9d6c9b9d61b9d6b9d61f1ef0d1d4f0ef1ff0f1f101f2085850e18b08b0080e3b00e255f115e0050e270e,0x250ef50f220f420e2f310e377f949697700f43f616d0006f1bf32f446f09f63f9a8e07b0870b0c38b008b0b08b0f1d880e0800f94707f94f337f5af5a7700760,0xd50f4700f3400f3560f2406f36bec1bef02bedcbec9be99f48bef11bef33f49f4af64f65f9b99f66f4bf37f4cf38b4e0f39f3af67f4df689f699133dd0e0f6a0,0x80e31e10e4dd0f14070b40e313f49dddd30e6b50e7f4e0e9af28aca04c2a0f03af40af1ea84cea8b2f9da00d50440caf28f4acaf26f26ca74947f289ca00f280,0xf4e004b54b5b500f6b0f250e1f4f00f124f6c0e14f3b0e1f6df6e0e18b00e090e070e2f280e2f6f0e2f70b833b800d70e0bff04bff0d0e5b83f64b8fd06030e,0x7b50e7481f714b51847b5b59f1449c0b57b44b5f280e04b50b50f50004b5f51f521f3e1c004401e200f4704401f3ef65c0f3e1c000f3e004b500b50e1100f3c5,0x3350e0f53080e3f46f2df46d40e49070e353f4b5fd06130e7f540e0f550ef10f565e100cd0e0b2f05b2f0e0e2f34080e2f720050e055f375e00e270b40e250f7,0x300f6b0ebf740e2f750e2f760e4f9ff770e18b00e050e070e3f570e0f790e0c633500d80e0c6f2ec6f1f0e350e053f4c5530e3f250ecf58080e0d00e070e090e,0x3b50e0f3b0e25fd062b250e1b2f06b2f0f0e2f350e15fd062f385f78f780edf590e11cb150da10681f7a186f1b1e160060cb5067cb9fa0f1457cbb4691cbf395,0xcb1600600f7bfa1f7cf7d00f7ef7f6b50f4f0100f7400f590e06f13f290f800e06f13b35bdb30e1bdf18bdf100e2f24080b00e2f810f5b0e1b35f3ab3550e270,0xe250ef10f800e3f290e4f5c0e080e15f140e17b40e7cb0e015150e11e10e515f675510ef10f3d068f5df826f09b6867f299695700f83fa26f3b0e26f13cbb6f2,0x9b650f01b60b6f07b6f2060f2206f360f29505f29f4d5f27f2760060f120f3c0f5600f5806f130e0f3d0]) c l6
 have l8:=lSF2 s23d8 19 s23x7 (dH s23P 42 95 [0xb4f2ab0b4b0c7b0c3b0c8b0c4b0c1b0c2b4f2ab4f2ab4f2ad7b4f14f14b4f2ab4f2acdd8dff00ced9cff15d0daf01d1]) c l7
 exact lSr2 s23B l8
def s24T:=0x88fa88fa88fa88fa
def s24E:=[(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
theorem s24B:bOK s24T R4 s24E=true:=by decide +kernel
def s24t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
def s24C1:=t16 s24t.cuts
def s24P:F (F Nat):=[]
def s24d3:=mD WD WP 5 5 [4900]
set_option maxHeartbeats 0 in
theorem s24L:Lw true R4 s24T 4:=by
 have tp:TP true R4 s24T s24t:=mTP2 (zN:∀ s∈([]:F SD),SP true R4 s24T s)
 have c:=mDC2 s24B tp 0 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [2,8,16,32,64,128,2048,32768] [1,4,256,512,1024,4096,8192,16384] s24C1
 have l3:=lSF2 s24d3 0 [] (dH s24P 0 0 []) c (LN0 true s24T 2)
 exact lSr2 s24B l3
def s25T:=0xaaafae00aaafae
def s25E:=[(0,0,1),(1,0,2),(2,2,6),(3,0,8),(4,2,18)]
theorem s25B:bOK s25T R5 s25E=true:=by decide +kernel
def s25Z:=[(3435973836,4,[4,3,2,0],true),(50529027,3,[0,3,4],false)]
def s25C:=uC [0,1]
def s25t:Tb:=(s25C.map (mC true s25Z),[],[[]],[1,2,3,5,7,8,9,10,11,13,15,17,19,21,23],[0,4,6,12,14,16,18,20,22,24,25,26,27,28,29,30,31])
def s25C1:=t16 s25t.cuts
def s25P:=[[1,0,2,3]]
def s25d4:=mD WD WP 12 13 [25448756173988]
def s25x4:=t16 s25d4
def s25d5:=mD WD WP 6 6 [78420]
set_option maxHeartbeats 0 in
theorem s25L:Lw true R5 s25T 6:=by
 have z:∀ s∈s25Z,SP true R5 s25T s:=zS 2 s25B s24B s24L (zS 0 s25B s6B s6L (zN))
 have tp:TP true R5 s25T s25t:=mTP2 z
 have c:=mDC2 s25B tp 2 131071 15 17 131072 (oL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) [2,4,8,32,128,256,512,1024,2048,8192,32768,131072,524288,2097152,8388608] [1,16,64,4096,16384,65536,262144,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648] s25C1
 have l4:=lSF2 s25d4 0 [] (dH s25P 0 0 []) c (LN0 true s25T 3)
 have l5:=lSF2 s25d5 2 s25x4 (dH s25P 12 12 [17729894486064]) c l4
 exact lSr2 s25B l5
def s26T:=0xac80ac80ac80ac8
def s26E:=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s26B:bOK s26T R4 s26E=true:=by decide +kernel
def s26Z:=[(43690,3,[1,3,2],false),(52428,3,[0,2,3],false)]
def s26C:=uC [0,1]
def s26t:Tb:=(s26C.map (mC true s26Z),[],[[]],[3,6,7,9,11],[0,1,2,4,5,8,10,12,13,14,15])
def s26C1:=t16 s26t.cuts
def s26P:=[[0,2,1,3]]
def s26d3:=mD WD WP 8 12 [0xf0b1324bd0b6]
def s26x3:=t16 s26d3
def s26d4:=mD WD WP 5 5 [4900]
set_option maxHeartbeats 0 in
theorem s26L:Lw true R4 s26T 5:=by
 have z:∀ s∈s26Z,SP true R4 s26T s:=zS 1 s26B s6B s6L (zS 2 s26B s6B s6L (zN))
 have tp:TP true R4 s26T s26t:=mTP2 z
 have c:=mDC2 s26B tp 2 2047 5 11 2048 17600780175361 0x7fffffffffffff [8,64,128,512,2048] [1,2,4,16,32,256,1024,4096,8192,16384,32768] s26C1
 have l3:=lSF2 s26d3 0 [] (dH s26P 0 0 []) c (LN0 true s26T 2)
 have l4:=lSF2 s26d4 2 s26x3 (dH s26P 4 4 [291]) c l3
 exact lSr2 s26B l4
def s27T:=0xbe00be00be00be0
def s27E:=[(0,4,5),(1,4,6),(2,1,5),(3,0,8)]
theorem s27B:bOK s27T R4 s27E=true:=by decide +kernel
def s27Z:=[(21845,5,[1,2,3],false),(13107,4,[0,3,2],false),(52428,4,[0,2,3],false)]
def s27C:=uC [0,101255296,101779584,70847616,100731520,102304384,67648,1,2,68672,69184,68160]
def s27t:Tb:=(s27C.map (mC true s27Z),[],[[]],[5,6,7,8,9,11],[0,1,2,3,4,10,12,13,14,15])
def s27C1:=t16 s27t.cuts
def s27P:=[[0,7,8,6,11,3,17,9,10,24,12,13,18,19,16,25],[14,15,20,1,2,21,22,4,5,23,26,27,28]]
def s27d3:=mD WD WP 50 110 [0x3f6cfd13124fd1803f6cb13f6cfd251b1fd2523f6cb1c9dd014f8f0134f8f0124f29fd1813b1fbaf29b6fd253b3fd254b3c9f8f014ddb3]
def s27x3:=t16 s27d3
def s27d4:=mD WD WP 85 7 [0x1f033f6c241b60f033fd131b1fd1800f033ac901f03add01f033401f033cf401f032af2913b1f2913240fd18132cf4fba0b6c9013add012ac9dd0134c9dd0124,211669012]
def s27x4:=t16 s27d4
def s27d5:=mD WD WP 20 26 [0x1f033240132cf4c901324ddb3]
def s27x5:=t16 s27d5
def s27d6:=mD WD WP 5 5 [4900]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27L:Lw true R4 s27T 7:=by
 have z:∀ s∈s27Z,SP true R4 s27T s:=zS 0 s27B s3B s3L (zS 0 s27B s5B s5L (zS 2 s27B s5B s5L (zN)))
 have tp:TP true R4 s27T s27t:=mTP2 z
 have c:=mDC2 s27B tp 12 1023 6 10 1024 0x4010040100401 0xfffffffffffffff [32,64,128,256,512,2048] [1,2,4,8,16,1024,4096,8192,16384,32768] s27C1
 have l3:=lSF2 s27d3 0 [] (dH s27P 0 0 []) c (LN0 true s27T 2)
 have l4:=lSF2 s27d4 13 s27x3 (dH s27P 38 59 [0xab00b5b6ab8b9b8b0b905056b10b2b7babbbcb2bdbcbdb705056b1be955]) c l3
 have l5:=lSF2 s27d5 17 s27x4 (dH s27P 90 115 [0x3303ab0030312b521b612b3768b1b2b3644040404b7ba1bb1212be2b1b29b48b47907701221b339477b39bfc0c108801221b4463886b4bfc0c1]) c l4
 have l6:=lSF2 s27d6 4 s27x5 (dH s27P 14 18 [0xeb12121212ab0b5b6]) c l5
 exact lSr2 s27B l6
def s28T:=0x8b808b808b808b8
def s28E:=[(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem s28B:bOK s28T R4 s28E=true:=by decide +kernel
def s28Z:=[(43605,5,[0,1,2],false)]
def s28C:=uC [0]
def s28t:Tb:=(s28C.map (mC true s28Z),[],[[]],[3,4,5,7,11],[0,1,2,6,8,9,10,12,13,14,15])
def s28C1:=t16 s28t.cuts
def s28P:=[[0]]
def s28d4:=mD WD WP 5 5 [4900]
set_option maxHeartbeats 0 in
theorem s28L:Lw true R4 s28T 5:=by
 have z:∀ s∈s28Z,SP true R4 s28T s:=zE 0 3 s28B s3B s3L (zN)
 have tp:TP true R4 s28T s28t:=mTP2 z
 have c:=mDC2 s28B tp 1 2047 5 11 2048 17600780175361 0x7fffffffffffff [8,16,32,128,2048] [1,2,4,64,256,512,1024,4096,8192,16384,32768] s28C1
 have l4:=lSF2 s28d4 0 [] (dH s28P 2 3 [225]) c (LN0 true s28T 3)
 exact lSr2 s28B l4
def s29T:=0xa8aca8aca8aca8ac
def s29E:=[(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem s29B:bOK s29T R4 s29E=true:=by decide +kernel
def s29t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[2,3,5,7,11,13,15],[0,1,4,6,8,9,10,12,14])
def s29C1:=t16 s29t.cuts
def s29P:F (F Nat):=[]
def s29d3:=mD WD WP 5 5 [4900]
set_option maxHeartbeats 0 in
theorem s29L:Lw true R4 s29T 4:=by
 have tp:TP true R4 s29T s29t:=mTP2 (zN:∀ s∈([]:F SD),SP true R4 s29T s)
 have c:=mDC2 s29B tp 0 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) [4,8,32,128,2048,8192,32768] [1,2,16,64,256,512,1024,4096,16384] s29C1
 have l3:=lSF2 s29d3 0 [] (dH s29P 0 0 []) c (LN0 true s29T 2)
 exact lSr2 s29B l3
def s30T:=0x188018801880188
def s30E:=[(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
theorem s30B:bOK s30T R4 s30E=true:=by decide +kernel
def s30Z:=[(3855,5,[0,1,3],false)]
def s30C:=uC [0]
def s30t:Tb:=(s30C.map (mC true s30Z),[],[[]],[3,7,8],[0,1,2,4,5,6,9,10,11,12,13,14,15])
def s30C1:=t16 s30t.cuts
def s30P:=[[0]]
def s30d5:=mD WD WP 5 5 [4900]
set_option maxHeartbeats 0 in
theorem s30L:Lw true R4 s30T 6:=by
 have z:∀ s∈s30Z,SP true R4 s30T s:=zS 0 s30B s3B s3L (zN)
 have tp:TP true R4 s30T s30t:=mTP2 z
 have c:=mDC2 s30B tp 1 8191 3 13 8192 67117057 549755813887 [8,128,256] [1,2,4,16,32,64,512,1024,2048,4096,8192,16384,32768] s30C1
 have l5:=lSF2 s30d5 0 [] (dH s30P 2 5 [61376]) c (LN0 true s30T 4)
 exact lSr2 s30B l5
def s31T:=0xa8cd8800a8cd88
def s31E:=[(0,2,3),(1,1,3),(2,8,12),(3,0,8),(4,5,21)]
theorem s31B:bOK s31T R5 s31E=true:=by decide +kernel
def s31Z:=[(2863289685,7,[1,2,0,3],false),(4042322160,5,[0,1,3,4],false),(202116108,3,[0,3,4],false),(4042264335,6,[0,1,3,2],false),(858993459,6,[0,2,4,3],false),(252645135,5,[1,0,3,4],false),(2694881440,3,[1,4,3],false),(65535,4,[1,3,0,2],false),(3435934515,6,[0,1,2,3],false)]
def s31C:=uC [74552448,66625,2,66113,102467,103491,103488,4,1,5,6,102464,98372,98884,102976,104000,99396,99908,7,71748,8,72260,72772,103493,73284,0]
def s31t:Tb:=(s31C.map (mC true s31Z),[],[[]],[3,7,8,10,11,14,15,19,21,23],[0,1,2,4,5,6,9,12,13,16,17,18,20,22,24,25,26,27,28,29,30,31])
def s31C1:=t16 s31t.cuts
def s31P:=[[2,7,10,18,1,6,0,11,8,9,26,29,15,27,30,32],[14,16,43,22,3,28,5,31,33,19,4,12,13,34,35,36],[37,38,39,40,21,44,24,25,17,20,41,42,23]]
def s31d4:=mD WD WP 39 66 [0xfd25513254fd182013afd18313beafd13a013af55013b94f55bc0134fd17c01324]
def s31x4:=t16 s31d4
def s31d5:=mD WD WP 115 44 [0xf22f1413254f1401fd105afd16cf1401af14132be6f140135d34cbf1401354f480326013b9beabc013af22b21326f220135d34cbf2201354b2013b96bcb20136,0x13b92d3401fd256256fd25701b1cb01326cbbc01324]
def s31x5:=t16 s31d5
def s31d6:=mD WD WP 42 54 [0xf140132540132be6f2201326b2b3013b9a01325d34cb013254bcb3]
def s31x6:=t16 s31d6
def s31d7:=mD WD WP 6 6 [78420]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31L:Lw true R5 s31T 8:=by
 have z:∀ s∈s31Z,SP true R5 s31T s:=zE 0 4 s31B s27B s27L (zS 4 s31B s26B s26L (zS 2 s31B s6B s6L (zE 2 4 s31B s13B s13L (zS 0 s31B s11B s11L (zS 0 s31B s28B s28L (zS 5 s31B s6B s6L (zS 0 s31B s29B s29L (zE 1 4 s31B s30B s30L (zN)))))))))
 have tp:TP true R5 s31T s31t:=mTP2 z
 have c:=mDC2 s31B tp 26 4194303 10 22 4194304 (oL [17592190238721,0x4000010000040,72057611217801216,262144]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) [8,128,256,1024,2048,16384,32768,524288,2097152,8388608] [1,2,4,16,32,64,512,4096,8192,65536,131072,262144,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648] s31C1
 have l4:=lSF2 s31d4 0 [] (dH s31P 2 2 [102]) c (LN0 true s31T 3)
 have l5:=lSF2 s31d5 7 s31x4 (dH s31P 30 43 [0x64404b9ab2600bab0b366a6b06e0b2bfb44bb06bbb4]) c l4
 have l6:=lSF2 s31d6 19 s31x5 (dH s31P 241 54 [0xa510010b2484ba092275652b0a2c0c0b3bc2c1b9b92b02e2b52c11210102b40294042852bdc225522b1b16a710010440225567b6b644a22c356b6b6c4c522100,0x10440276b5252e0c32cdc6c775755356bdc677bebe103ce1310be3043803943bf3b135c83e0b3c45262c9c910100cf9404d08c83b7353b1b762251001044037b,0x7b5bcc5b16b8e1d1bb3b7ca35567100104403b537c2c7cbcb33ca3]) c l5
 have l7:=lSF2 s31d7 8 s31x6 (dH s31P 28 39 [0x1e19889ab2bab0cccc551eb98989898b3bcb4bd]) c l6
 exact lSr2 s31B l7
def s32T:=0x8ad88ad88ad88ad8
def s32E:=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s32B:bOK s32T R4 s32E=true:=by decide +kernel
def s32Z:=[(13107,5,[0,3,2],false)]
def s32C:=uC [0]
def s32t:Tb:=(s32C.map (mC true s32Z),[],[[]],[3,4,6,7,9,11,15],[0,1,2,5,8,10,12,13,14])
def s32C1:=t16 s32t.cuts
def s32P:=[[0]]
def s32d5:=mD WD WP 5 5 [4900]
set_option maxHeartbeats 0 in
theorem s32L:Lw true R4 s32T 6:=by
 have z:∀ s∈s32Z,SP true R4 s32T s:=zS 0 s32B s3B s3L (zN)
 have tp:TP true R4 s32T s32t:=mTP2 z
 have c:=mDC2 s32B tp 1 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) [8,16,64,128,512,2048,32768] [1,2,4,32,256,1024,4096,8192,16384] s32C1
 have l5:=lSF2 s32d5 0 [] (dH s32P 2 5 [61312]) c (LN0 true s32T 4)
 exact lSr2 s32B l5
def s33T:=0x88abe8a888abe8a8
def s33E:=[(0,2,3),(1,1,3),(2,1,5),(3,6,14),(4,0,16)]
theorem s33B:bOK s33T R5 s33E=true:=by decide +kernel
def s33Z:=[(65280,4,[0,1,2],false),(252641280,3,[3,1,0],true),(3284386755,6,[1,0,4,3],false),(4026593280,4,[0,1,4],false),(3342387,3,[0,4,2],false),(1431655765,6,[1,2,3,4],false),(572662306,3,[2,4,3],false),(3425946675,7,[0,1,2,4],false),(858993459,5,[0,2,4,3],false),(983055,3,[0,4,1],false),(4042322160,6,[0,1,3,4],false),(2857740885,7,[0,1,2,4],false),(4027576335,8,[0,1,2,4],false)]
def s33C:=uC [0,1,3650,3,4,5,6,33351,32840,2,9,33354,101959,98379,34378,98891,99915,33866,99402,101445,137986695,42567306,99914,8,101450,109610629,100935,43614341,77168773,100938,138510981,140083845,73288,99909,101962,100426,134842501,135893637,42567307,11,33356,34380,10,98890,98887,32837,69196,7,34373,65605,66117,2635,98373,98885,100939,100940,100421,103500,102476,102469,102981,103493,101447,104005,12]
def s33t:Tb:=(s33C.map (mC true s33Z),[],[[]],[3,5,7,11,13,14,15,16,17,19,21,23,27,31],[0,1,2,4,6,8,9,10,12,18,20,22,24,25,26,28,29,30])
def s33C1:=t16 s33t.cuts
def s33P:=[[0,1,3,4,6,5,23,10,9,2,7,42,13,11,14,26],[29,39,47,77,34,65,66,68,74,80,87,92,40,67,70,75],[78,79,81,82,83,16,84,88,19,89,94,95,96,97,98,33],[57,8,69,71,72,73,76,85,86,93,31,46,53,22,90,91],[24,27,99,100,35,36,37,43,104,105,48,110,111,113,114,122],[123,125,126,55,136,56,58,60,63,12,15,17,18,20,21,25],[28,30,32,38,41,44,101,102,103,106,45,107,108,109,49,112],[50,51,115,116,52,117,118,119,54,120,121,124,127,128,129,130],[131,132,133,134,135,137,138,139,140,141,142,143,59,144,145,61],[62,146,147,64]]
def s33d5:=mD WD WP 198 92 [0xf7b01c0354f96f3a01324fd25801c0254f96bc01324fd2590132540fc0c0b101fd25ab1fc101b1f5401c0a01fd25b3a0f6dc0b101fd13bb1dbbadc1a013fd25c,0xafd25d013aba0fc0b10fd1841b1fd1850b6ba0f6db1db01f61afd25e013afd25fb3dbf3adc0124dc01fc0254f3a01fd186324fd2600132540fd261132f044d00,0x13f976013fd26254db0fd13012af3a0132fd1874dbd9f3a0124f56013f9754f7bf560136f54012f044fd188013b1]
def s33x5:=t16 s33d5
def s33d6_0:=mD WD WP 383 64 [0xd901c0325401c032b8901c0325f044f3a01c0325401f50b101f50a01fafc0b1f2701b101fd263b101325fd2644f9601c03254f9601a01c0f39b1db01c0a01c03,0xb9601c0325d34cb01c03254bcb30f791a01325fd1894badc13254ba01f39b1dbba01aba01325d34bcba01325401f61a01325fd2654fd266013254d9dc01af3ad,0xc013adbdc016f48013a0132f07f044f3a0132f074fd13c01325401fd186b1013f4925f07401fd18a3254fd26701b1d9d0b3d00132f04401fb1325401325fd268,0x40fd1301325401325fd1874d9f3a013254dbd901601325fd18b40c813b954bc0c8136c40132601fd269b1fd18c01b1fd18c01afd13d013af5601325f044f5601,0x325401f3932f044db01b101fd26a3254013b92f044cb013a013f97256013f976]
def s33d6_1:=mD WD WP 85 23 [0xf7b0135f044f7b013540fd26b132a01fd26cb1013fd26da0fd26e13a0fd26fb6dbf3a01324013f93254013fd270adb0f1913ab3db01fc0b1b3db0fd2711b1f1b,0xb1fd272b30f68b601f6db1]
def s33d6:=(s33d6_0++s33d6_1)
def s33x6:=t16 s33d6
def s33d7:=mD WD WP 99 8 [0x1c03254ba01b1dcb30132be601325f074d00132540f30b6d90b60c8b60132b860cd132601325f044fd273013254f3ab301f39b1db01b1013b9a01325d34cb01,844414131]
def s33x7:=t16 s33d7
def s33d8:=mD WD WP 6 6 [78420]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33L:Lw true R5 s33T 9:=by
 have z:∀ s∈s33Z,SP true R5 s33T s:=zS 8 s33B s7B s7L (zS 16 s33B s6B s6L (zE 1 2 s33B s32B s32L (zS 12 s33B s1B s1L (zS 0 s33B s0B s0L (zS 0 s33B s11B s11L (zS 1 s33B s6B s6L (zE 1 3 s33B s20B s20L (zS 0 s33B s28B s28L (zS 0 s33B s0B s0L (zS 4 s33B s2B s2L (zE 0 3 s33B s16B s16L (zE 2 3 s33B s9B s9L (zN)))))))))))))
 have tp:TP true R5 s33T s33t:=mTP2 z
 have c:=mDC2 s33B tp 65 262143 14 18 262144 (oL [0x40001000040001,281476050456576,4398063288384,0x40001000040001]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) [8,32,128,2048,8192,16384,32768,65536,131072,524288,2097152,8388608,134217728,2147483648] [1,2,4,16,64,256,512,1024,4096,262144,1048576,4194304,16777216,33554432,67108864,268435456,536870912,1073741824] s33C1
 have l5:=lSF2 s33d5 0 [] (dH s33P 34 37 [0x11009290210130e095300313101e10010e13]) c (LN0 true s33T 4)
 have n5:36=s33d5.length:=by decide +kernel
 have l6_0:=lSF2 s33d6_0 36 s33x5 (dH s33P 989 21 [0x451212123e10300354010110aba4501050bbd6241d6d6142141159181e1003011071e00433041b2c2404141e081e1231a0101011014041005101e20031e041bb,0x1e0bc04d7012c34141d82104d9030b2da01bd0041010c44040dbf1e00bc14214112131e0003011013131e0401043130101e33131b1010101142299554294e094,0x5549b3b80c530101c613be32110b80f1f300c70c803c93ca04e134252421e1471e029130030110f20cb140102f21141311dc1e00107131b1010101e0414131e0,0x31141141151e25121e021e031311490dd01452104bf010101e05cc1e12cb10e01100cdb81bf1254330012210e544220e351e031e0001131e25110501040033,0xce40050031e02213003011044114f221e0020411831141ce1e00030110171100144315400f2340e112210e5141218130e741f02110e3f0310210103010e0f045,0x500c00331e1259544122130030110145114613120101e00103131de010101e144113223122130030110b3cff051f24151141d001021e0010713010110210d002,0x1d10101041e131311cf1120e01101d11210511406010e21e20e21a0e21b13001130a0030e02230e030e020e1b4e00e0caca0011002202003e112210e53322003,0x30e135154012210e5141512130e714f061163110e6141f0616130e534430eb60ef50344374f2540e136370060e5151e0d2d3113003122130030110441e140030,0xe010e01e10e141e1300131e12b51b510e11e2001214511b5109081e100301101140030330e210f0710220e0f0830e2110e010e010e23001e00e110310101c0f2,0x611d23010e01e3310e011]) c l5 n5
 have l6_1:=lSF2 s33d6_1 36 s33x5 (dH s33P 340 21 [0xe01a10df11d30010e11e2010ef00dfbadff2712210e112210e520113311055012213003011044145141020113161e0003011013113453030e1303012121010e,0x644d440e1314312210e51451b9118190e7810e1f09044330e21020e1b9bfb9d100110e134344012120e7f0af0a5454110e312190e71151201e33443022030030,0x1104e1113112010c3be5454b9cc1e177110290300301108112007101100344312210ea40054450012210e5f0bf0b220e220e5344312210e5c4c954540f280022,0xb40e21221b40e720020e1]) c l5 n5
 have l6:=(LNa l6_0 l6_1)
 have l7:=lSF2 s33d7 83 s33x6 (dH s33P 1086 111 [0x5e365565ec4b24ba4bb4a4c24bcd7c342b2248d8b640d904ada04bdc4db40c1b2c1b2b8b2c5b2c6bec7c856535536b32326c93b130303b6306cb366035565e5d,0xc35535e13b3363e26363b3f293ddb3bfb33cc3ce2e0164f0318461551b120107b6101f041c0105e2dc152e0525225511512b021de4227411cf121211b01d0171,0x125e12e1050e350e22e10e2a060e2d10e620e220ef305e115515005050150e21f0c41400f2a01d210d3461bd164f07100f0c01101f08121c0120e1f2bb6001b1,0x1550050e0f2c0e060e020e0f2d0e85e50e6504f024f0d0e3f0e0ec154f2e4516344312213223f2f1142e01881620103f00101f301610262e01832233116121,0x21e13112158f3118852e01861a20108b7101f3218106baf0f612b021de7227f0f11f0d18229e07227611f101f00212b011b01f1117112354b6453b1344372243,0x304f330e1362e17f003aa006f34360032e17060e03a0630200202700f120e0f133bbf3532e10e2f36050e2f370e12e1060e3a0e320e220e220ef60f3805003,0x443f394f0940e760e12b00e1f3af3b0e2b70e2f3c0e036360e260ee6c2f0161b5b51f0100f3d01d210f0ef0151bd15f3ef3f1b561600b4060160e2100b50f141,0x1f1501f401218120f1600f170f41b7f42b7001a00f43f44166154f4516450e01612121f46160e13f4716f18344314f0513003011016313003001606010030110,0xe5f480e0500f180e020e0f490e86bcd46d4b9d4cf0e3d30e06b96f100e660e6f190e4f1ab8f1add0e0f4a050012210e8f4b060012210e3f140e2b00ed20e815f,0x4cf4d1c0cd516f4ef4f18f5060e01d50e17f1b122cdc5cdbf12b021d07007011012b021f11700701f1510f1910e120012020e020023c6f51372270e0b6050e4b,0x10e132270e0b7060e0f120e3f160e320c10d50d50e0f1b0e320edf1cbef1ccc12210e650e2f5212210e2b40e260e2f530e520020e220eb50e0b10e060e0a0e0d,0x50e020e53c7f54312210e512210e2f5500f170e620eaf560e050e0f570e060e020e020e3f1dc8f1dce2e10e2ca0e12e10f130e620e520e5]) c l6
 have l8:=lSF2 s33d8 20 s33x7 (dH s33P 40 73 [0x5ba5bb5b05c25bc5b65d75c3d8b0b0d9dabdb7b7c4dbb8c5f58b0c1c1c6b0beb0c7c8c9cb]) c l7
 exact lSr2 s33B l8
def s34T:=0xeef8eef8eef8eef8
def s34E:=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s34B:bOK s34T R4 s34E=true:=by decide +kernel
def s34Z:=[(21845,3,[1,2,3],false),(13107,3,[0,2,3],false),(61455,4,[0,1,2],false),(3855,4,[0,1,3],false)]
def s34C:=uC [0,1,2,3]
def s34t:Tb:=(s34C.map (mC true s34Z),[],[[]],[3,4,5,6,7,9,10,11,13,14,15],[0,1,2,8,12])
def s34C1:=t16 s34t.cuts
def s34P:=[[0,3,2,1,5,4,6,8,9,7]]
def s34d2:=mD WD WP 7 12 [0xf480cf4c41b6]
def s34x2:=t16 s34d2
def s34d3:=mD WD WP 28 39 [0xf48032401becf4b201b1c4132401b8cf4cc01b1]
def s34x3:=t16 s34d3
def s34d4:=mD WD WP 35 41 [0x1c03240132be4b2013240132b84cc01324012cf4]
def s34x4:=t16 s34d4
def s34d5:=mD WD WP 5 5 [4900]
set_option maxHeartbeats 0 in
theorem s34L:Lw true R4 s34T 6:=by
 have z:∀ s∈s34Z,SP true R4 s34T s:=zS 0 s34B s0B s0L (zS 0 s34B s0B s0L (zE 2 3 s34B s7B s7L (zS 0 s34B s7B s7L (zN))))
 have tp:TP true R4 s34T s34t:=mTP2 z
 have c:=mDC2 s34B tp 4 31 11 5 32 0x4210842108421 0x7fffffffffffff [8,16,32,64,128,512,1024,2048,8192,16384,32768] [1,2,4,256,4096] s34C1
 have l2:=lSF2 s34d2 0 [] (dH s34P 0 0 []) c (LN0 true s34T 1)
 have l3:=lSF2 s34d3 2 s34x2 (dH s34P 4 4 [21828]) c l2
 have l4:=lSF2 s34d4 6 s34x3 (dH s34P 19 19 [0x354216097218467822]) c l3
 have l5:=lSF2 s34d5 6 s34x4 (dH s34P 25 26 [0x50301010406313139371182e0]) c l4
 exact lSr2 s34B l5
def s35T:=0x88e8efe888e8efe8
def s35E:=[(0,2,3),(1,1,3),(2,1,5),(3,0,8),(4,8,24)]
theorem s35B:bOK s35T R5 s35E=true:=by decide +kernel
def s35Z:=[(858993459,5,[0,2,3,4],false),(255,4,[0,1,2],false),(4026593280,4,[0,1,4],false),(1431655765,5,[1,2,3,4],false),(572662306,3,[2,3,4],false),(3435934515,7,[0,1,2,3],false),(65535,6,[0,1,3,2],false)]
def s35C:=uC [32832,103488,1,2,0,3,4,33861,33350,99910,101958,34371,103491,6]
def s35t:Tb:=(s35C.map (mC true s35Z),[],[[]],[3,5,6,7,8,9,10,11,13,14,15,19,21,22,23,27,31],[0,1,2,4,12,16,17,18,20,24,25,26,28,29,30])
def s35C1:=t16 s35t.cuts
def s35P:=[[2,3,0,5,6,1,4,13,15,14,10,7,8,9,11,12],[16,17]]
def s35d5:=mD WD WP 14 18 [0x1f503254cb01c0324]
def s35x5:=t16 s35d5
def s35d6:=mD WD WP 19 25 [0x1c03254dc01b1d9b3cb01324]
def s35x6:=t16 s35d6
def s35d7:=mD WD WP 6 6 [78420]
set_option maxHeartbeats 0 in
theorem s35L:Lw true R5 s35T 8:=by
 have z:∀ s∈s35Z,SP true R5 s35T s:=zS 0 s35B s28B s28L (zS 0 s35B s7B s7L (zS 12 s35B s1B s1L (zS 0 s35B s28B s28L (zS 1 s35B s6B s6L (zE 1 4 s35B s20B s20L (zS 0 s35B s34B s34L (zN)))))))
 have tp:TP true R5 s35T s35t:=mTP2 z
 have c:=mDC2 s35B tp 14 32767 17 15 32768 (oL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) [8,32,64,128,256,512,1024,2048,8192,16384,32768,524288,2097152,4194304,8388608,134217728,2147483648] [1,2,4,16,4096,65536,131072,262144,1048576,16777216,33554432,67108864,268435456,536870912,1073741824] s35C1
 have l5:=lSF2 s35d5 0 [] (dH s35P 4 4 [9473]) c (LN0 true s35T 4)
 have l6:=lSF2 s35d6 2 s35x5 (dH s35P 98 112 [0x62632e0639114011004b00b181124423101100b2403431e141e13443112201100aa06b3142121e20e150050e458b451e10e151515050e210]) c l5
 have l7:=lSF2 s35d7 4 s35x6 (dH s35P 42 44 [0x6936311801100730611b501100760011001700700b60]) c l6
 exact lSr2 s35B l7
def s36T:=0x88aafda888aafda8
def s36E:=[(0,2,3),(1,1,3),(2,1,5),(3,0,8),(4,1,17)]
theorem s36B:bOK s36T R5 s36E=true:=by decide +kernel
def s36Z:=[(252645135,6,[0,1,3,4],false),(858993459,6,[0,2,3,4],false),(251662080,3,[4,0,1],true),(50529027,5,[0,4,3],false),(572662306,3,[2,4,3],false),(4042264335,6,[0,1,3,2],false),(808464432,3,[0,3,4],false),(3855,3,[1,3,0],false),(13107,3,[2,3,0],false)]
def s36C:=uC [33856,134318721,68191361,110134401,32832,77169792,2,3,4,66625,65601,99393,33861,98369,6,109610113,109641856,7,42534528,103493,137986688,76121217,77169793,104958593,106007169,135368833,8,65600,67136,5,98880,99392,103489,102977,103488]
def s36t:Tb:=(s36C.map (mC true s36Z),[],[[]],[3,5,7,8,10,11,12,13,14,15,17,19,21,23,27,31],[0,1,2,4,6,9,16,18,20,22,24,25,26,28,29,30])
def s36C1:=t16 s36t.cuts
def s36P:=[[8,6,0,17,7,1,14,2,3,5,32,15,26,10,11,13],[36,42,35,37,39,12,47,48,61,62,38,40,41,43,44,46],[49,56,82,19,24,9,45,50,54,59,60,63,65,66,68,70],[71,72,73,76,78,79,83,84,86,29,33,4,55,57,58,64],[67,74,75,77,80,85,87,88,89,90,31,51,52,53,81,21],[22,23,27,97,98,99,105,106,107,108,34,16,18,20,25,69],[28,30,91,92,93,94,95,96,100,101,102,103,104,109,110,111],[112,113]]
def s36d3:=mD WD WP 29 53 [0x1f7cf7d40f6d2b101fd27424fd2750254fd13a01ca40fd276254]
def s36x3:=t16 s36d3
def s36d4:=mD WD WP 294 32 [0xf05025fd2774fd278f050254fd13efd18db6fd13efd18eb6f0503fd279af0503fd27aaf05025f7d4f6ef050254f0503f7caf0503f4aafd27bf0502af05fd13fb,0x6f050b92ca4cbf050b1f05fd1403254fd27c0b6f0bfd27d0b1f0b012fd27e4fd27ff0b0124f0bfd1410254f98012f7d4f42b3fd141025afd1410254012f7dd34,0xbc012f7d4f6e01b924f6ecb01af0b01f7c54f0b01f4aa012fd280af0bfd14012afd2810b6f0b0f6db1013f4aacbf1401ca4fd18201354f48025ca401b9beaf55,0x12afd13a01354f55013b94fd282f550124012fd18fca4cbf2201a0f2f25afd28301254b201b9ca4b20f6d354fd13c025ca4f6e01f7c54f6e01f4aa01f7c5ca4,0x1f4afd2845401f4a5ca4cbfd13f0124]
def s36x4:=t16 s36d4
def s36d5_0:=mD WD WP 344 57 [0xfd13ef050254fd18df0503b1fd285b3fd18eb3fd286b3f0bf050af05f1403b1f22f05b6f05f98b6f42f05b6f05025ca4f0503b9254f050325d34cbf0503254bc,0xb3f0b012fd2876f0b01fd13226f0b0125f7d4b3f6e01254f0b01fd288b1f0bf1401af22f0bb6f0bf98b6f42f0bb6f0b01b9af0b0125d34cbf0b01254bcb30132,0x5fd2894fd28a013254f140125ca4f140135d34cbf1401354f480326fd17e01b1012be5ca4013b9be540132fd1384f55013254f550132401325fd18f4f220125c,0xa4cbf22013540f2f32601f63b101325f924b20125ca4b2013b954bcb20136fd28b01326cbf9801324fd13c032540125f07ca4fd28c01254013f49b1f6ef4201a,0xf42013f7c6b3f42013f4aa013f4a26013f4a6f420125ca4f42013b924]
def s36d5_1:=mD WD WP 75 121 [0xf42cb013240fd18a3254013f6aaf410132af410136fd13f012a01b92ca40125cad34cb0125ca4cb0126fd183013254fd28db3fd140b3fd28eb30f6db1]
def s36d5:=(s36d5_0++s36d5_1)
def s36x5:=t16 s36d5
def s36d6:=mD WD WP 76 104 [0xf0503254f0b01b1f14013b10132be6f2201326b2b3f98b301325f074f42013254d0b30125ca4013b925401325d34cb013254bcb3]
def s36x6:=t16 s36d6
def s36d7:=mD WD WP 6 6 [78420]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36L:Lw true R5 s36T 8:=by
 have z:∀ s∈s36Z,SP true R5 s36T s:=zS 0 s36B s32B s32L (zS 0 s36B s13B s13L (zS 8 s36B s6B s6L (zS 0 s36B s3B s3L (zS 1 s36B s6B s6L (zE 2 4 s36B s32B s32L (zS 4 s36B s6B s6L (zS 0 s36B s0B s0L (zS 0 s36B s0B s0L (zN)))))))))
 have tp:TP true R5 s36T s36t:=mTP2 z
 have c:=mDC2 s36B tp 35 65535 16 16 65536 (oL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,65535]) [8,32,128,256,1024,2048,4096,8192,16384,32768,131072,524288,2097152,8388608,134217728,2147483648] [1,2,4,16,64,512,65536,262144,1048576,4194304,16777216,33554432,67108864,268435456,536870912,1073741824] s36C1
 have l3:=lSF2 s36d3 0 [] (dH s36P 0 0 []) c (LN0 true s36T 2)
 have l4:=lSF2 s36d4 6 s36x3 (dH s36P 22 37 [0x257228f00b72f00b5b8b8b7bfb5b9e0c09b71]) c l3
 have n4:56=s36d4.length:=by decide +kernel
 have l5_0:=lSF2 s36d5_0 56 s36x4 (dH s36P 263 33 [0x224e0b7b577b80bf0cab8b2b3ba2bfb42b5b9c02e1c1b677ba22b6c2c355cbb5c4b6bbbc22ba2bb0c5bc0ccba27f10f11f1267cdb0c1f01c622b0e2f02f03cec,0xf8665886e0b08b6bdbeb0728f0182d0f04c6d16bdce0d2bef056d37cff209d4d50d4251010d61221016005d6d73f0636d7f07d800100131261f061d811f081d8,0x10010110d9d93daf07da520e1f09f210022006f13629f09563c79c7d5dbc8250e1dcf2235dc282200b080023c6f0add1f0a9f14c21d0f141e2f0b1e09dd162,0xf15c39f04f159f0c9f0d9f0bf0d283bd1]) c l4 n4
 have l5_1:=lSF2 s36d5_1 56 s36x4 (dH s36P 81 119 [0x1be520e133001001310e7336855225c43e0f0ef16bbd7c73bdf1633c811c83e022c9bcd4daf0ebec9e133269f23c5d25cc261b1cc1d31dbb1131e13]) c l4 n4
 have l5:=(LNa l5_0 l5_1)
 have l6:=lSF2 s36d6 79 s36x5 (dH s36P 532 26 [0x44f002e1b72b50b80bf0b902e1c02c10b60c20c302e3cb2e0c4bbbcc52e074e176cc6f106f11f126cdf0174e0c07c60f020f030ce074747474cfbdbed0115b2b,0x252662003f04d13b2c1f17c60110b2b2d2f17f05d3001001e00101105141501f242121211d4d51e0d6113d711f06f0711b25ca1521121e0d813cab61f021101c,0xa1f0811d911500da0054206f0900220b20f13030e21010e1c7f25dbdc3b35b4b45236deba322311f0a00b4c23f030330b4b43e0dd0e230e55040500f0bf0cf26,0x2020260f0df0e101b303b45b3b35f0f226f276cd2d1f281f291f2af2bf2c00b3c3f0fce3003b3b3f18f0ff19f1a00500f2d0054206de0022001f2e10f2ff300b,0x40e430e13354e0cb5d2d5f08c73f0cf1833f3166cd3545454545445443f1bf1cf1df1e336632e0b1c43cf30f320d6db3f19b135b153b13263de232ba33f1b3e0,0xa1e0331dfbb1bdf051f33110df11df515dff1c12121131e1a1d100f345aa526623311abcf1fbed3d9ddf1aae3f1ff1df1ec8c83113101f3551b1f361154211de,0x11221e03b1c51d01dcb1131e13]) c l5
 have l7:=lSF2 s36d7 15 s36x6 (dH s36P 37 56 [0x4e1b7424e0b52b8bfb9c0c1b6c2c324e024e6242424cb244c4bbbcc5]) c l6
 exact lSr2 s36B l7
def s37T:=0x8efa8efa8efa8efa
def s37E:=[(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s37B:bOK s37T R4 s37E=true:=by decide +kernel
def s37Z:=[(21845,4,[1,2,3],false),(65280,4,[0,1,2],false),(52428,4,[0,2,3],false),(13107,3,[0,2,3],false),(43605,4,[1,0,2],false)]
def s37C:=uC [0,1,2,3,33346,3648,67138,67136,66114,65600,4,34370]
def s37t:Tb:=(s37C.map (mC true s37Z),[],[[]],[1,3,4,5,6,7,9,10,11,15],[0,2,8,12,13,14])
def s37C1:=t16 s37t.cuts
def s37P:=[[1,2,3,0,16,13,15,20,10,12,14,17,18,19,21,6],[22,9,48,4,7,24,26,8,23,25,11,27,28,29,30,33],[34,42,46,5,31,32,35,36,37,38,39,40,41,43,44,45],[47,49]]
def s37d2:=mD WD WP 7 17 [0xfd12ef034fb9c8b6]
def s37x2:=t16 s37d2
def s37d3:=mD WD WP 70 125 [0x13fd28f4fd1423724ccb2374b21f03b10c8b60c83f314fd29003240fd12eb6dc0c8f034fd169032401f03f904fb913240c8f03f904fb9c8324f510c8f034]
def s37x3:=t16 s37d3
def s37d4:=mD WD WP 172 21 [0x13fd165240f7913a0f2ab6ba137adcb3b2b30c8b6cc0b601f03b1dd01b1013f31adc0f613adcfd1420b1b30fd17d1b6dc0c8b1ccdc0b1dc01f03adddc01a013,0xf63af5f013accb2034b201f03b101fb1324fd29101b10fd292b6013fd16ba01f6f3a013f90af51013a0c81f03340c8f6f3240c83f90af510c83a0c8f0334013f,0x6c24dd01f03340f641324]
def s37x4:=t16 s37d4
def s37d5:=mD WD WP 41 62 [0xba013240137adc013ab2b30f30b6f3f0b60c8b60c8b1cc0b601f03b6dd01b1]
def s37x5:=t16 s37d5
def s37d6:=mD WD WP 5 5 [4900]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37L:Lw true R4 s37T 7:=by
 have z:∀ s∈s37Z,SP true R4 s37T s:=zS 0 s37B s5B s5L (zS 8 s37B s1B s1L (zS 2 s37B s4B s4L (zS 0 s37B s6B s6L (zE 0 3 s37B s19B s19L (zN)))))
 have tp:TP true R4 s37T s37t:=mTP2 z
 have c:=mDC2 s37B tp 12 63 10 6 64 0x41041041041041 0xfffffffffffffff [2,8,16,32,64,128,512,1024,2048,32768] [1,4,256,4096,8192,16384] s37C1
 have l2:=lSF2 s37d2 0 [] (dH s37P 0 0 []) c (LN0 true s37T 1)
 have l3:=lSF2 s37d3 2 s37x2 (dH s37P 4 4 [39253]) c l2
 have l4:=lSF2 s37d4 15 s37x3 (dH s37P 94 117 [0x3901021b8530a64b00a6430b02152e0b15c821b227b313372130b42b4b400ab9360220220bc0b51bd3021b512bcba10beb6102bb4711babb00321]) c l3
 have l5:=lSF2 s37d5 38 s37x4 (dH s37P 235 51 [0x13e02925200a3133632121363e04343b0b8b82121b1b2337b3b5008432bd1e0ba2be33800bb3433bfbfc0c1c2c30321128c98ca33b03303300b40c4c503cb321,0x221e0200cc1121213cd2321e0200ce2121e0213cf322112002d02d11021210e0101c602d2b62b6b1b6c00e12d32d40100c70e11e5010b9b2b9c10e2c40e13d53,0x87c20c52121c60c70e1b70e1b73d683211200b70b3c300b70e0]) c l4
 have l6:=lSF2 s37d6 11 s37x5 (dH s37P 26 31 [0x3139353a303641b01b1b20017b300b5]) c l5
 exact lSr2 s37B l6
def s38T:=0x88e8ffa888e8ffa8
def s38E:=[(0,2,3),(1,1,3),(2,1,5),(3,0,8),(4,6,22)]
theorem s38B:bOK s38T R5 s38E=true:=by decide +kernel
def s38Z:=[(4042322160,7,[0,1,3,4],false)]
def s38C:=uC [0]
def s38t:Tb:=(s38C.map (mC true s38Z),[],[[]],[3,5,7,8,9,10,11,12,13,14,15,19,21,22,23,27,31],[0,1,2,4,6,16,17,18,20,24,25,26,28,29,30])
def s38C1:=t16 s38t.cuts
def s38P:=[[0]]
def s38d7:=mD WD WP 6 6 [78420]
set_option maxHeartbeats 0 in
theorem s38L:Lw true R5 s38T 8:=by
 have z:∀ s∈s38Z,SP true R5 s38T s:=zS 4 s38B s37B s37L (zN)
 have tp:TP true R5 s38T s38t:=mTP2 z
 have c:=mDC2 s38B tp 1 32767 17 15 32768 (oL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) [8,32,128,256,512,1024,2048,4096,8192,16384,32768,524288,2097152,4194304,8388608,134217728,2147483648] [1,2,4,16,64,65536,131072,262144,1048576,16777216,33554432,67108864,268435456,536870912,1073741824] s38C1
 have l7:=lSF2 s38d7 0 [] (dH s38P 2 5 [61313]) c (LN0 true s38T 6)
 exact lSr2 s38B l7
def s39T:=0xaaeefbc8aaeefbc8
def s39E:=[(0,2,3),(1,1,3),(2,2,6),(3,0,8),(4,1,17)]
theorem s39B:bOK s39T R5 s39E=true:=by decide +kernel
def s39Z:=[(252645135,7,[0,1,4,3],false)]
def s39C:=uC [0]
def s39t:Tb:=(s39C.map (mC true s39Z),[],[[]],[3,6,7,8,9,11,12,13,14,15,17,18,19,21,22,23,25,27,29,31],[0,1,2,4,5,10,16,20,24,26,28,30])
def s39C1:=t16 s39t.cuts
def s39P:=[[0]]
def s39d7:=mD WD WP 6 6 [78420]
set_option maxHeartbeats 0 in
theorem s39L:Lw true R5 s39T 8:=by
 have z:∀ s∈s39Z,SP true R5 s39T s:=zS 0 s39B s20B s20L (zN)
 have tp:TP true R5 s39T s39t:=mTP2 z
 have c:=mDC2 s39B tp 1 4095 20 12 4096 (oL [281543712968705,281543712968705,281543712968705,281543712968705]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) [8,64,128,256,512,2048,4096,8192,16384,32768,131072,262144,524288,2097152,4194304,8388608,33554432,134217728,536870912,2147483648] [1,2,4,16,32,1024,65536,1048576,16777216,67108864,268435456,1073741824] s39C1
 have l7:=lSF2 s39d7 0 [] (dH s39P 2 5 [61377]) c (LN0 true s39T 6)
 exact lSr2 s39B l7
def s40T:=0xeeeaeef0eeeaeef0
def s40E:=[(0,8,9),(1,8,10),(2,0,4),(3,1,9),(4,1,17)]
theorem s40B:bOK s40T R5 s40E=true:=by decide +kernel
def s40Z:=[(1431655765,4,[1,2,3,4],false),(3342387,3,[0,2,4],false)]
def s40C:=uC [0,1]
def s40t:Tb:=(s40C.map (mC true s40Z),[],[[]],[4,5,6,7,9,10,11,13,14,15,17,19,21,22,23,25,26,27,29,30,31],[0,1,2,3,8,12,16,18,20,24,28])
def s40C1:=t16 s40t.cuts
def s40P:=[[1,0]]
def s40d5:=mD WD WP 6 6 [78420]
set_option maxHeartbeats 0 in
theorem s40L:Lw true R5 s40T 6:=by
 have z:∀ s∈s40Z,SP true R5 s40T s:=zS 0 s40B s29B s29L (zS 0 s40B s0B s0L (zN))
 have tp:TP true R5 s40T s40t:=mTP2 z
 have c:=mDC2 s40B tp 2 2047 21 11 2048 (oL [0x80100200400801,0x4008010020040,72092795598278658,1100048760960]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffffff]) [16,32,64,128,512,1024,2048,8192,16384,32768,131072,524288,2097152,4194304,8388608,33554432,67108864,134217728,536870912,1073741824,2147483648] [1,2,4,8,256,4096,65536,262144,1048576,16777216,268435456] s40C1
 have l5:=lSF2 s40d5 0 [] (dH s40P 4 5 [69857]) c (LN0 true s40T 4)
 exact lSr2 s40B l5
def s41T:=0x8bf88bf88bf88bf8
def s41E:=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem s41B:bOK s41T R4 s41E=true:=by decide +kernel
def s41Z:=[(21845,4,[2,1,3],false),(43690,4,[1,2,3],false),(50115,4,[0,1,3],false),(3855,3,[0,3,1],false),(65280,3,[2,1,0],true)]
def s41C:=uC [2624,1,67648,2,3,69184,0,4]
def s41t:Tb:=(s41C.map (mC true s41Z),[],[[]],[3,4,5,6,7,8,9,11,15],[0,1,2,10,12,13,14])
def s41C1:=t16 s41t.cuts
def s41P:=[[0,1,4,3,7,2,5,6,8,9,10,11]]
def s41d4:=mD WD WP 16 23 [0x13f06240c813acc0b6ddb3]
def s41x4:=t16 s41d4
def s41d5:=mD WD WP 5 5 [4900]
set_option maxHeartbeats 0 in
theorem s41L:Lw true R4 s41T 6:=by
 have z:∀ s∈s41Z,SP true R4 s41T s:=zS 0 s41B s12B s12L (zS 1 s41B s4B s4L (zE 1 2 s41B s19B s19L (zS 0 s41B s0B s0L (zS 8 s41B s6B s6L (zN)))))
 have tp:TP true R4 s41T s41t:=mTP2 z
 have c:=mDC2 s41B tp 8 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) [8,16,32,64,128,256,512,2048,32768] [1,2,4,1024,4096,8192,16384] s41C1
 have l4:=lSF2 s41d4 0 [] (dH s41P 10 10 [355602530]) c (LN0 true s41T 3)
 have l5:=lSF2 s41d5 4 s41x4 (dH s41P 26 27 [0x71011010101012833944a242b0]) c l4
 exact lSr2 s41B l5
def s42T:=0x88abf8a888abf8a8
def s42E:=[(0,2,3),(1,1,3),(2,1,5),(3,4,12),(4,0,16)]
theorem s42B:bOK s42T R5 s42E=true:=by decide +kernel
def s42Z:=[(252641280,3,[3,1,0],true),(983055,3,[0,4,1],false),(65535,4,[0,2,3,1],false),(2857740885,7,[0,1,2,4],false),(3425946675,7,[0,1,2,4],false),(858993459,6,[2,0,4,3],false),(808464432,3,[0,3,4],false),(1431655765,6,[2,3,1,4],false),(4027576335,6,[0,1,2,4],false),(3284386755,6,[1,0,4,3],false)]
def s42C:=uC [0,1,2,3,66627,4,68676,98373,4675,37444,6,98375,65605,98887,8,99399,66629,9,98371,71749,99907,100932,101956,101444,72773,98883,7,5]
def s42t:Tb:=(s42C.map (mC true s42Z),[],[[]],[3,5,7,11,12,13,14,15,16,17,19,21,23,27,31],[0,1,2,4,6,8,9,10,18,20,22,24,25,26,28,29,30])
def s42C1:=t16 s42t.cuts
def s42P:=[[0,1,2,7,11,3,5,10,26,14,16,20,21,27,28,29],[15,17,30,4,6,8,9,12,13,18,19,22,23,24,25,31],[32,33,34,35,36,37]]
def s42d5:=mD WD WP 17 23 [0xf37013254f370136f54012a]
def s42x5:=t16 s42d5
def s42d6:=mD WD WP 56 71 [0x1f0332540132cf601f3932601325ca4db013254f23b3013b9a01325d34cb013254bcb3]
def s42x6:=t16 s42d6
def s42d7:=mD WD WP 6 6 [78420]
set_option maxHeartbeats 0 in
theorem s42L:Lw true R5 s42T 8:=by
 have z:∀ s∈s42Z,SP true R5 s42T s:=zS 16 s42B s6B s6L (zS 0 s42B s0B s0L (zS 0 s42B s18B s18L (zE 0 3 s42B s16B s16L (zE 1 3 s42B s20B s20L (zS 0 s42B s13B s13L (zS 4 s42B s6B s6L (zS 0 s42B s30B s30L (zE 2 3 s42B s41B s41L (zE 1 2 s42B s32B s32L (zN))))))))))
 have tp:TP true R5 s42T s42t:=mTP2 z
 have c:=mDC2 s42B tp 28 131071 15 17 131072 (oL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) [8,32,128,2048,4096,8192,16384,32768,65536,131072,524288,2097152,8388608,134217728,2147483648] [1,2,4,16,64,256,512,1024,262144,1048576,4194304,16777216,33554432,67108864,268435456,536870912,1073741824] s42C1
 have l5:=lSF2 s42d5 0 [] (dH s42P 10 11 [68737188353]) c (LN0 true s42T 4)
 have l6:=lSF2 s42d6 3 s42x5 (dH s42P 224 11 [0x5b8006b9030310e010e210e11ba511bb610101e07100100204400bc30020e01010e4170400bd70300770e41010900b30b40e0b50400ab600330e010100b50a0,0xa10e3120202020e01020e4101541be11631bf2011901b71001100121001500b0b1b1600c00e310e020e150406030e2100c110c20e1102c3252b1260720e011b,755916210192]) c l5
 have l7:=lSF2 s42d7 10 s42x6 (dH s42P 36 52 [0x384348485e148483b23b66e13b23b2b3b499b7c4c5c6c7c8c9ca]) c l6
 exact lSr2 s42B l7
def s43T:=0xaac8fac8aac8fac8
def s43E:=[(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,12,28)]
theorem s43B:bOK s43T R5 s43E=true:=by decide +kernel
def s43t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[3,6,7,9,11,12,13,14,15,19,22,23,25,27,29,31],[0,1,2,4,5,8,10,16,17,18,20,21,24,26,28,30])
def s43C1:=t16 s43t.cuts
def s43P:F (F Nat):=[]
def s43d4:=mD WD WP 6 6 [78420]
set_option maxHeartbeats 0 in
theorem s43L:Lw true R5 s43T 5:=by
 have tp:TP true R5 s43T s43t:=mTP2 (zN:∀ s∈([]:F SD),SP true R5 s43T s)
 have c:=mDC2 s43B tp 0 65535 16 16 65536 (oL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,65535]) [8,64,128,512,2048,4096,8192,16384,32768,524288,4194304,8388608,33554432,134217728,536870912,2147483648] [1,2,4,16,32,256,1024,65536,131072,262144,1048576,2097152,16777216,67108864,268435456,1073741824] s43C1
 have l4:=lSF2 s43d4 0 [] (dH s43P 0 0 []) c (LN0 true s43T 3)
 exact lSr2 s43B l4
def rT:=0xaa00fafbeec8eac8
def rE:=[(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,10,26),(5,0,32)]
theorem rB:bOK rT R6 rE=true:=by decide +kernel
def rZ:=[(3311419785987,3,[0,5,3],false),(0xc0c0c0c0c0c0c0c,6,[0,3,4,5],false),(0xcccc3333cccc3333,9,[0,3,2,1,5],false),(0x505050505050505,6,[1,3,4,5],false),(0xc0c00000c0c0000,4,[0,3,5],false),(0xaaaa5555aaaa5555,9,[3,2,1,0,5],false),(252641280,4,[0,1,3],false),(365072220245,3,[2,5,1],false),(0xffffffff00000000,6,[4,1,2,3,0],true),(0x5000500050005000,3,[1,5,4],false),(0x4400440044004400,3,[2,4,5],false),(0x5500550055005500,5,[1,2,5,4],false),(0xa000a000a000a0,3,[1,5,4],false),(0x5555555555555555,8,[1,2,3,5,4],false),(0x55005500550055,5,[2,1,5,4],false),(64424509455,3,[0,5,1],false),(0xf0f0f0f0f0f0f0f,9,[0,3,1,4,5],false),(0xf00ff00ff00ff00f,8,[0,2,1,5,4],false),(0x303030300000000,3,[4,3,0],true),(0xf000f000f000f,5,[0,1,5,4],false),(0xcccccccc00000000,4,[0,3,2,4],false),(0xcc33cc33cc33cc33,8,[1,0,2,5,4],false),(65535,4,[0,1,2,3],false),(0xf0f0f0f00f0f0f0f,8,[0,3,1,2,4],false),(0xff0000ffff0000ff,8,[0,1,2,5,3],false),(0xffff0000ffff,6,[0,2,5,1,3],false),(0xf0f00f0ff0f00f0f,8,[0,3,1,2,5],false),(0xff00ff0000ff00ff,5,[0,1,2,3,4],false)]
def rC:=uC [0,102465,0x87a1c2190302,135368835,139035777,137986691,4,144020380357,0xcfa188489b05,6,0x878328710302,145633641154,140083843,0x432878328710342,137465987,116643109573,7,4680,145536720066,101953,9,41544,10,66635,33347,212108674754,12,207341322957,3144,186403357389,99405,73294,145527210690,98883,99395,144990339778,99393,139560065,98369,102335619,33859,13462733506,33345,109610115,14,141623938,218607747277,218576289997,185291342029,145630468805,218616135885,214350469829,135366787,74312,182108390093,182109438669,142148226,13563396802,145631517381,108109,0xeca1e8710302,144021428933,207341323981,102467,104003,15,217005492941,218616106701,106534019,105421445,142121605,100931,212737786562,13594925264,218616144077,145633608386,0xe18b2a521910,145633609410,177836689,43615873,177834632,173640328,138975877,18,8,186434851525,145503165634,145537768642,142220418,51863481357061,0xeaa1e0aa1d02,139500165,87078993534210,73299,47954663632,44702850,11,101441,12157069,1,100417,20,212737786576,168927373,32853,142315423440,142852294352,44664450,22,109150861,142305986256,142842857168,35227266,110199437,109675661,110724237,35193474,3,65603,66115,98371,144453468866,98381,99907,143916597954,7903877,102979,107085,103491,145499921093,139527824,145785485,140548741,11146384,141073029,175178370,44107408,32835,45155984,39912066,77104259,110658691,40960642,34371,109610627,110659203,111804557,112853133,110755981,101843597,111280781,112329357,78217357,79265933,101286029,138446480,138445456,138451589,109674637,110723213,146342530,171541133,67651,100419,177832589,99905,145819280,145327245,117715305154,102335629,139495056,139494032,145327757,140024453,109151885,110200461,212645511874,101443,141067920,142116496,101955,141066896,142115472,140575362,169482896,172065431,212746175170,145293954,66136,68163,110693507,10030723,109645443,110694019,134842499,207905948354,134318723,145261200,138513027,140085891,145786512,117712159426,134844547,109682829,172073613,173646477,110731917,12166285,110732429,171577989,33346,175772293,142115458,141591170,211667682000,142116482,34369,141592194,103505,106577,108113,175641221,171446917,170492037,212746146000,174197378,25,142983303877,144057045701,175696253637,69201,144052851397,170500237,142818710736,11050114,138842,142217349,103511,144052982469,19,140644997,175245442,11148418,172591234,101464,142218373,217574939842,140646021,111812229,185362647248,27,186434847429,45751426,140642960,132173,131653,106573,107597,21,44631696,45713026,73285,98893,145294992,137285,138818,99917,35194512,131149,98901,99413,99906,108117,67152,66114,39493,98903,131661,141099650,34384,44630658,33360,45679234,99920,132688,131664,68675,101968,69187,136905346,137429634,35160706,171999888,104891024,141066882,135749,145785488,140542594,140542608,141591184,138821,79201936,145262224,34370,141067906,99397,140543618,40002,17,171541136,137282,138306,23,24,131650,4677,172098192,137797,170001026,171573904,171573890,174195344,79300240,44697232,132674,168335490,168333456,112758928,173148304,145264784,145232005,79301776,142086277,139465349,145756805,140513925,11048080,112759952,26,145265808,145233029,138941573,98389,139498640,5189,142087301,111679109,145233541,134744,102241925,133698,145854608,132677,140611728,102981,168431760,44699792,135237,133186,134722,44700816,45749392,136261,112860290,112858256,38978,101323909,136773,173115536,101445,145328272,142182544,140609680,169446032,144802437,175770256,11111568,79269520,145329808,146376325,168429712,172621957,173146245,111804549,169478800,169478786,172100240,140640901,142213765,174197392,175768197,11144336,11144322,111805573,112856208,112856194,134210,142214277,11144848,79302288,168433808,168403085,173152400,170530960,98370,171580048,11148944,11148933,44703376,12197509,13,5,2,98896,36944,4165,37968,5701,102480,135248,136272,137794,100432,100944,98885,101456,99909,133200,131141,134224,134736,133712,132165,137296,138320,138832,137808,16]
def rt:Tb:=(rC.map (mC true rZ),[],[[]],[3,6,7,9,11,13,14,15,19,22,23,25,26,27,29,30,31,32,33,35,36,37,38,39,41,43,44,45,46,47,57,59,61,63],[0,1,2,4,5,8,10,12,16,17,18,20,21,24,28,34,40,42,48,49,50,51,52,53,54,55,56,58,60,62])
def rC1:=t16 rt.cuts
def rP:=[[0,6,9,16,1,20,22,26,44,96,84,99,17,83,3,24],[30,23,226,53,19,31,101,59,108,117,7,45,69,34,410,239],[98,122,258,21,65,15,33,12,210,165,313,127,103,100,114,28],[256,70,71,255,273,97,311,262,287,40,63,64,120,274,328,412],[32,80,270,57,188,275,257,402,441,42,102,266,268,389,445,448],[450,451,29,81,112,132,180,420,438,444,454,499,514,519,561,94],[253,276,279,285,300,431,439,4,442,447,462,463,467,521,522,530],[533,553,557,563,76,79,93,95,126,271,371,411,433,11,465,485],[497,517,520,552,554,562,570,572,587,589,605,613,614,645,646,667],[164,177,281,307,422,449,452,453,440,446,460,461,476,496,498,501],[502,506,510,518,524,528,534,536,539,564,565,567,73,571,574,581],[582,583,592,593,602,612,619,620,638,639,644,647,652,116,857,871],[216,261,277,338,429,437,2,27,464,470,471,473,474,480,481,483],[486,487,491,505,512,516,525,529,531,532,535,542,546,547,569,579],[591,594,604,610,82,617,618,621,623,633,636,637,91,643,651,654],[656,104,109,560,123,575,133,671,677,694,717,778,820,823,850,242],[272,284,308,331,360,375,414,434,435,443,456]]
def rd4:=mD WD WP 95 37 [0xc3f0d0254b0fd190f0d024b4c7b27ab0f08f43584c3f017254c3012f154f3bd525c24c3d57254b4c7d5724c3fd1911754b0b5f33724b5fd29302f154c3f17325,0x4c3f180b1b4c7f17324b4c7f180ab4fd294b6]
def rx4:=t16 rd4
def rd5_0:=mD WD WP 400 21 [0xf7e0325f2b4f0d02b75c24c6f0d02a0f10c1586c3032f1054b0f0d025fd1924b0f0d0fd193254b0f0d025c54b0b5f0d0254f0d012fd29584fd190f0d01260125,0xfd2966b4f0d0256b501f10c16bab2fd143356f4b0325f4c4c3bab23254fd297c30b1f4dc3ba0ab0fd19402584b0fd195b6fc2b21726b0b27f99254f9ab272584,0xf9bb217254b4b2725c24c3b217254c7b2172b74c6c7b21724c7fd19617284c7b217f7f6c7b2172fc34b4ceb27254fc4b5b21724fc5b272584b4fd197b6b4b27f,0x9ab4b2725f244f70b217284d17fd198256b0fc2d607240125fc6f9c4b407256b0d17f99254b007fd298ad60fd1992584c3d607254b0d60fc7ab007fd19aa012,0xfd19bf1a84b0fc87256b4c4b6b0f437b8ab0f08d12ab0f08025fc94b0f080fca254f08012fd19c840125fd19d6b4f080256f0172b75c24c6f0172ab0f5772584,0xb0f017f0cab0f01725c54]
def rd5_1:=mD WD WP 383 118 [0xb0b5f017254b4f0172584b5012fd2996b40725f2b4c3bd07254fd19e172584b4d5b6b50bf12f154b4f7102584f337258c24f440172b74012f15b7c24c3017b92,0x4c7012f1584f577258c24d5b3d572b756b4025f2c6b4f3b0256b4c307254b4d5725c24b4c70724c30125f2c4f3bc301254c3fd19f17afd29ac301afd29bb3c7f,0xd1a017284c7012fd29c6f4317f0a56b0d17fd144ac3d117254fd1a1172584b0f33b6b0b5f0e0724b0b5012f154ce012f15b74b4fd1a207254b4ced5b1fcbb501,0x2f1a4fd1a3012f1a84fd145fd29d7256fc5fd29eb6f33172b76b5f331726f13172f806b5f1312f156b5012fd29ff154fd146b50126fd147fd2a072584b4f2db6,0xf13172d46fd1a4b3b5012fd1a56d5725f216f3bd51256d51725f244b0d572584b4d1b6b4d525f2c6b4f3bd5256b4b5d57254d572f09584fccd572a]
def rd5_2:=mD WD WP 384 13 [0xb4d5725f244b4d5725c54b4fd2a172584b4f17b6b4fd1a60b1b4fd1a77b1fcd17f25ab4c7032be4c7012fd2a284b4f173256b4fd2a30b1b4c7b20324b4fd2a40,0x2584fceb23f09af1c01c1b76b5f1c01c16b0c4f2e356b0dff2e0ab0c4f433ab0f08c425fc94f08c412fd19c84fd2a5f08c4256b0f08c4fca254b0f08fc82584c,0x4125fd19d6b4f08c4256b0c425fcf6b0c42c156b0f0fc43254b0c425d784c412c1b76c4f813256b4c425d76b0dff43056b0fd11a02ab0f0fdf0254b0f9d02584,0xdf0f81b1fd11a012b76f9db40256c30f013254fd2a6c30b1f4dc3bd0ab4fd2a702584fd11b012b76012fd2a856c7f720126c3012c16c3012c14fd11bf44012b7,0x4f4dc301b924c30d53254f1732b75c24f180b6c3032f0954f4db4c3026b4c70d5324b4f17325c24b4f180b1b4c7032f094b4c703f7324c3fd2a901254c3fd191,21355648166582]
def rd5_3:=mD WD WP 184 75 [0xc30fd2ab1254fd1a8f4dc30ac3fd2ac13ac3fd2ad01ac3012fd2ae6c7fd2af01284b501f0ac16b0b50f33324b4cef173254b4f18ce0afd146b5012c14b5fd148,0x1c184b5fd1a90126f171325f244f1801b1b4f1725d784b4b5f173254b4b5f180ab4fd2b002584b4f17325f244b4f180b1b4f18fd1aa2584b4f18f17b1b4fd1a,0x6b6b4f17325c54b40fd2b12584b4f18025fd2b24b4f180fd2b3254b4f18025c54b4f1802584]
def rd5:=((rd5_0++rd5_1)++(rd5_2++rd5_3))
def rx5:=t16 rd5
def rd6_0:=mD WD WP 400 17 [0xc032b75f2b40c0325fd11c84f7ebd03259b0fd2b4b6b0f2703f0c6b00c025fcf9b0f2703d8590c03fd14926b0fc103ab00c02c16b0f0f0c03254b00fd13b325,0x84b00c032f3c54b0fd1ab032584b0f7eb6b00c025d79b4f2703259013fd2b5af74012c16f74f0f013254fd2b60132584f740132f3c54f0e0c032b784fc101b10,0x1c02c160f81c0325901fd2b7b1fd14a0c0b1fd2b801b1f820c0b1fd1ac01b1f820c032d49fd1ac01b101c02d4f839fd2b9013259b40c025d79f7e01b1b0bab23,0xf1059b0f0dba026f0d0cd1af0d0bfb1f0d0258c2403b9f10b1032f10b759c6032f106b0f0d012584b0032fd2ba6b0f0d026b0032f105c54b0b5032f1054f0d01,0x25fd2bb84f0d01fd2bc259f0d01258fd1924f0d01fd1932584f0d012b76f0d01258c54c6f0d012584b5b301f10c16b5013b9f106b4032f1059b0bab2f2a36ba0,0xfd1433260fd1431b1]
def rd6_1:=mD WD WP 414 17 [0xf2a13d4840fd2bd132560fd2be13254b0fd1adba032403b9b858f4c4032b8b759012c1589fd2bf013258401325f75f4c401325fd2c084cb0132b7f4c4b40325,0x9bab232b75c24c6bab2326b0bafd14b32584b0bafd14cb1b0bab23f0a6b0bab23f0c6b0bab2325c54b0b5bab23254b4bab232584f4bba0b1fd14db3ba02c158c,0x24f44ba032584fd14eb3ba025d78c24c3ba032584c3ba03254bad132f0a584b0baf43326b0bafd11db1b0baf1bb1fd11eba0b1b0fd1aeb6b0032fd1af6b0baf5,0x8326b5ba012c19fd19401259fd195b3fd2c1b3b0b27f59b1fd1b0b217ab217fd1b1afd1b2b217ab217258f9c4b217f992584d6b27258c24b0d6b272584b21725,0x8f9e4f9fb2172584b5b2cd1729b0b2725f049b21725fa09fa1b217259b0b2bfb1b2bf7258c24b2bf1725c54b5b2bf17254f71b212584b2172b75c24c6b21726c,0x7b2172584c7b21729]
def rd6_2:=mD WD WP 401 117 [0xb0fd14b172584b0fd14cb6b0b217f0a6b0b217f0c6b0ceb2726b0b21725c54b0b5b217254b21725fa284ceb2172b754c6ceb21729b2172b7f1a84b5b21726b21,0x725fc69fc4b217259b2f84b6fd14fb2b6b2fd1b3b6b21725fd1b49b4b217259b4b2b1b2172b78c54b5b21726b2fa3172584c6b5b21729b5fd1b517259b5fd1b6,0xb6b5b217f256b5b217f5a6b0d17f5926b007fd198ab0f207ab407f59b1fd2c2017ab0d60725f9c4d60172fd1b784fc2d6017290bf1725f9c40125f1a890172b7,0x590172fd1b784fc201726fd2c317256b0d607f99254b001b1b00b1d6f280258c24d6f5bb6d6072b759c6d60726b0d6d172584b0d60fd150ab0d6f280ab0d6025,0xf1a9b0d6f5b0259b0d60725c54b0b5d607254d601fc72584d6012b7f1a9d60125fc6901725fd19b9b4d607259017fd19aafd2c4017a0172fd1519]
def rd6_3:=mD WD WP 364 67 [0xfd1b8017284b0c47256c4172b7ac6c41726b0d172b86b3b0072fd1b9ab0f080726b0f080ab007b9b8af0801fd1ba26f0801258fc94f0801fca2584f08012b76c,0x6f080126017b9b8b79b4072b859f4b01726f01cdb6f01bfb6f017258c24b0f01172584b0f01b1f01172b7af0117258c54c6f01172584b5b3fd2c5b607fd15225,0x8c24b007fd1522584b50172fa490bf1725f2b40172b76b00172fd11f54bd072b75c24c6bd0726bdd1172584b0f020b1b0bdd1b1b3b0bd07f0cab0bd0725c54b0,0xb5bd0725401725fd11c84b4bd072590172fd1bb6fd14d01726bdf13b6fd1bcb6fd1bdb3b40b3b40b1d1cd1b60cdf84b1f2dcd1b1f58b3b0d1725f049b00725fd,0x1be9b0fd1bf07259017fd2c6a01725fd2c79fd18801725901725fd1c09d1bf17259]
def rd6_4:=mD WD WP 415 126 [0xb007fd120258407fd120258c24fd1c1bf172584f9a0b1f29bf1b6fd2c80b60fd153bfb1f64bf1b101fd2c9b10bf1725fd1c240172fd1c35840bf1725f764b50b,0xf17b92401fd1c4725840bf1725fd1214f2dbf172584fd1c50b60bf172d49f9b0172540fd1547258c24017fd1992584c7f2801729f7101fd2ca259f71012b76f0,0xe07258c24f440172584017b92b7c24c7017b9284f0207258c24fd14e0172584b407258c24c30172584b4072b75c24b40726012b75f2c6f3b012b759c30172b75,0x4c301729c70172b74c6c701724fd122172584c7fd1221726c7017fd2cbac7017f7f6c70172fc34d1172f0a584d11725f859d1172f3459b0fa5d1726b0f431b1b,0xb5d117254fd1c6d1172584fd1c7b3d11725d39bcd117259deb3d1172b76b5d11726fd2ccb6b0fd11db30172f34f1a9b007fd1c82590172fd2cd6b0f291726]
def rd6_5:=mD WD WP 385 105 [0xfd2ce0172584b0f64b6b00fd154b1b0017fc725401725fd2cf84017fd149259b0f0e07ab0f0f017254b0b5017b924b0f1b172584fd11e0b6fd155b3b00f77b1b,0x172f3c54b0f58172584b0f13b6b0c3017254fd2d001725840172fd1c96ce017b92b74b4ce072540fd153125f1a84fcb0b6012f1eb76b5012f1e6fd14501725,0x9fd1450b10fd2d11b6fcbb5017254b4072f1e584fd1a301726f2917258c540172fd2d25840172fd2d36b5f2917260fd2d4b60172fd2d59fd2d601726fd2d7017,0x256f6417258c54017fd2d82584fd2d9017ab5f64b60f84125f1a9f7a172b79b5f7a1726fc4b501724fc50172584fc50b1fd2da1b6fd1caf84b3b407258f454f0,0xef33172584b3f0e0172b76b5f0e017290fd1cb17259fd2dbb60f81b3012f15b79012f1558c54fd1cc01725840172f806b5012f156]
def rd6_6:=mD WD WP 356 72 [0xb5f1317b9284b50172f809b5012f1590fd2dc17256fd1470b6fd1470b10fd2dd1b6017fd1562b79b5017fd15629fd2de0172590fd1cdb6fd14a0b6bcf13b6f02,0xf57b6b3f02f57b60fd2df1b6f860176f2d172b7ab5f2d1726fd2e0b60fd2e1b3b407258da4fd1ce0172584f1317258da4b50172d484f82017259f820172d4901,0x2d4fd1a59fd2e2012d460fd2e317256fd1cfb6fd1570b30fd2e4b6b40725f2190125f21f2c9f3b0125f2190725f21f2c90b6f3b025f216d5172b756b40125f2c,0x9b4f3b01259b4d517ab3b401725f244b0b4072584b4d572b76b40725f2c9b40b1b4f3b0256b4b507254b4d572584b407fd2e5b1fd2e6b407ab4072f096fccb40,0x726b40725f244b40725c54f70017254fd1230172b784f7001729b5fd123b30fd2e717259]
def rd6_7:=mD WD WP 435 54 [0xfd1d017258c54f13172f25584b5fcd1726fd1d1f13b60fd2e8b6b5fd1d2b6f9a032be6f9b0132be54b4032be5c24c30132be54c70132beb74c6c70132be4c701,0x3f7fbe84c70132fd2e99c70132befc34b4ce032be54b403f09be584b4032fd2ea6b4032be5f244f700132be84fd2eb013259b0b2f56b1f9ab20b1f9bb2013254,0xb4b20325c24c3b2013254c7b20132b74c6c7b201324c7fd196013284c7b2013f7f9c7b20132fc34b0b2fd12432584b4ceb203254b4fd197032584fceb4b2b1b4,0xb203f096b4b20325f244b2125f2c84f70b201326012fd2ec590132b7f07f2b401325fd158901325fd2ed84b00125fd1d39b3fd1550132f076013fd2ee2590125,0xfd2ef90fd2f013256013b9fd1d46fd2f101326bc01fd1d536fd1250125fd1599f1c01c159012c1b78f124b5012c16f4e012c184f1c013b9b76b5f1c013b99bc0,0x3fd1d658f124f4efa6032584f4efd1d701329b5fa603259b4f1cb6]
def rd6_8:=mD WD WP 372 89 [0xfd15a0fd12632584f26f2e03b86fd11df261326c4f26b1dff260b1c4f2e13ab0f2e03b8adff2e016b0c4d232ab0dfd20a013fd1d8b86ccfd1d90136fd2f20132,0x6b40325f874b0fc8032584b0c4d1b1b4c40b1f08c41fd1baaf08c41258fc94f08c41fca2584b0f08c4af08c412b7ac6f08c4126b0fd1dac43ab0fc8b6b0c43f0,0xcab0c432f346b0c43b926b0c43d8ab0c432b76c412c16f0fc4132ac413b92b79f02c43259f88c41b6c4132f5c6b4c432b76b4c4326c412b75d76c412ab0f4303,0xb856b0df0d126b0df0f0cab0df02f346b002b85fcf9b0df0b9259b0df0d8ab0df02b76b002b8c16b0f890326b0f0f032b854b002b85d784b0f4b03259f0fdf01,0xadf01b92b79f02df0259f88df01b1df012f5c6f9d012b76f9d0126b4df02b7ab4df026f8a012c1a012b8c1b79]
def rd6_9:=mD WD WP 439 19 [0xfd11af89012584f890132b790f8132b859013fd2f326f8af0f013254f0f01b8c1584fd11af8901b96fd157032b86b402b85d79b4f4b03259f4b0125d79f9df4b,0x12590f0132b75c24c60f01326b00f5732584b00f013f0c6b00f01325c54b0b50f013254b40f0132584012c158f2b4f0f01325901325f75901325fd2f484cb01,0x32b7f2b4b403259bd02c158c240325fd11c6bd025d76c3bd032584c3bd03254b5bd012c184fd2f5013259fd19eb30132f3c5fa740132fd2f6584b4fd2f703260,0x12f155f04901fd2f832590bf12f156b50bf12c14b4f8b032584fd11b01af3d01b92b76f02f3d0259b4b3f0e02c158c240f3332af44012c1584c701b92c19012f,0x1558c24f72012afd15b02c1a012c1b76012c1b79c7012c184fd11bf4401256f440132b79f440132b74c3013b9284c3013b9240f573258c24b4fd127032584f1f,0xfd12701360d53258c24]
def rd6_10:=mD WD WP 445 38 [0x125f2c8c24f4dc3012584b40325f5dc24c301325f5d40d532b75c24032f09ab4025d79b40325f466b4f1f03259b4c303254b40d5325c24b4032f096b403f732,0x6b4c70324c30125d74c301325f464f1fc3013254f4dc3012b79c30fd19f1329fd2f9c30b1f4dc3016fd2fac3013ac30132fd2fb9fd2fcc301329c3013fd2fd6c,0x7fd1a0013284c70132fd2fe9c701f7f2fd1db9c701af43013f0a56b00d13fd1446c30d113254fd1a10132584fd1dc013f0a6c30132f0a5401f0ac1584b5013b9,0xf0a6f1f013f0a59013f5aac3013f0c254013f0cf25584b00125fd2ff9b00f333259b0b5f0e0324b0012f15584b0b5012c19b0b5012c14b00fd30032584b00125,0xf2c9b0f4dc301254ce012f15584cef720126ce012c1b74b4fd1a203254b4ce0d5b1b4ce032f099b4ce03f7329012c158fd15c4f0f013259b5f0e012c1840f331,0x32b79b50f331329fd146012c159012c1f15b79]
def rd6_11:=mD WD WP 434 45 [0xb5012c1f1584012c158fd3014b5fd15b012c184012c1b78da4b5012c16f1d012c184012c1b78fd15d4b5012c16f72012b784f7201258c54b5f72012584b50f13,0x12c19b5012f256b5012c1fd3029b5f7201290f13132f806b50132fd3039b5fd148013b99f02fd15e0259032f5ed46f0202fd30456f02032d46f860fd30513254,0xf860fd30613584b4f2d0326fa80125f839fa8012d460f13132d49f1d012d4f839f1d01260fd1a4132d46fd1a901ab4d5325f5d60d5325f219f17132b759f1801,0xb1f1f013f0960d51325f2440132f096b4f17132584b4f1801a013f7325f244b40d525d784b4b50d53254b4f1732b7584b4f180b1b402f095d79b403f095f469b,0x4f1f03f0959b4b5032f09540d532f09584fcc0d5326b0b3b40d5325f244b4fd307032584b40d5325c54b4032fd308584fce032f096b4032f095f244b4fd1aa32,0xf09584b4f170326b4f1732f096b4f17326b4f1802f09a]
def rd6_12:=mD WD WP 51 80 [0xb4f1802584b4032f095c54b40fd1a732584b4032f096b403f7325f244fcd013f25584b5fd3090326]
def rd6:=(((rd6_0++(rd6_1++rd6_2))++(rd6_3++(rd6_4++rd6_5)))++((rd6_6++(rd6_7++rd6_8))++((rd6_9++rd6_10)++(rd6_11++rd6_12))))
def rx6:=t16 rd6
def rd7_0:=mD WD WP 396 90 [0xc03258f2b4f74bd032584bd0c032b76c6bd0c0329b00fd30aab00c032f0a6b00c03f0c29b00c032f349b0f270329b00c03b9ab0bc0c036b00c03d86b0de0c03,0x6b00c032b79de01faf39f27013d86f270132b76c6f2701329f74013b96f74bc0136f0e0c0afc101b101c02c16f0f01c032601c03b92b7bb01fd13b325bb01c03,0x2f3c6f020c0329fd1ab01b1f8801c0b101fd30ba01c032d4601c032d4bb0f47c0325901fd30cb101c032f5c60fd0f3c032901fd30db101c03fd15fab40c032b7,0x9b40c0329f7e0132b76f7e0132901c02b75d7901c026ba1f6f3259fd128013f106b5fd12801326bab213f109b0ba032af0dba01290cd132f1060bfb6032f1058,0xc24b00132f10584b00b1f0d0126013b9f10af00013a0132f10b760132f1058c54c60132f10584b5b3baf011329]
def rd7_1:=mD WD WP 444 21 [0xbab2f2a13584bafd30e01326bdba0f2a39b0ba0f2a3260f2abf1ab00f2ab1bc0f2a1390f2a1358da40f2a13258c54b50f2a132584ba01fd30f6bafd310013aba,0x1f78aba013fd1446ba0fd1dd136fa501325f4c40fd1dd13584b0ba0325f4c4fd1deba012584ba0132fd3119fd1adba01329032b858f4c4bd032a0bf13259fd1d,0xe012584013b9258f4c4cb013a0132b75bbbad1132584f8c0fd0f413254f8c032b8584f8cbd0326f8c01325d39b0ba0fd0f43254b00fd0f41abab2cd132584bab,0x2bfb1bab23258c24b0bab2132584b0bab2abab2132b76bab213258c54c6bab2132584b5b3ba03b9b89f8aba0326ba032b8b76c6ba032b89ba03258f2b4b5bdba,0x32584ba03b9258c24ba03d8aba032b76ba032b75bbc6ba0326b0bad132584b0ba032f0a6b0ba03f0c29b0ba0325d3bbb0cbba0325bbb0ba03d86b0deba036b0,0xba0325c54b0b5ba032584]
def rd7_2:=mD WD WP 372 80 [0xb0b5ba032540132fd312584f0eba0326ba012c16f0fba01326b5ba013b92bb0fd1841325bbbaf1bb6ba01325fd1299fd1ae01325bbba01325f759cbba0132b7b,0xbfd18501325bbba0132f3c60132fd1af9fd1df01326f02ba0b1fd31301b10fd314b6baf2db6ba0132d49f1dba01329fd315013259fd316b3ba0f47b1fd31701b,0x1fd318b3baf58b6ba0fd0f3b101325fd3199b4ba03259ba0125d790fd31a13259fd31b0b6b217f59ad6b217ab2cdb6b21725f049b2bf17259b217258c24b0b21,0x72584ceb3b21725f1a9b217258f454f5bb2172584b2172b76b217258c54c6b2172584b5b3b007f59afd1b0017a017fd1b1afd1b2017a017f592b76c6017f5929,0xd601725fd31cbbd6017fd31d25bbd6017258f9c4b3fd31e0172584d6017f99ab3d60cd17ad60bfb1]
def rd7_3:=mD WD WP 416 71 [0xd607258c24b0d60172584b0d60ad6f2801ad60125f1a9d6f5b01259d60172b76d6017258c54c6d60172584b5b3017fd31f6fa9017a017258f874faa01725840c,0x8bfb6b00c8b10c817258c54b50c8172584c4b1b0072b8af0801726f0801a017b9b8af94017260172fd1e06f8a017260172b8b76c60172b89f011729017fd152b,0x10172fa46017258f2b40172fd11f584bd0cd1726bd0bfb1bd07258c24b0bd0172584b0bd0abd0172b76bd017258c54c6bd0172584b5b3017fd320601725fd1e1,0x9017258fa7401fd16072584bccc01760fd1e21726017258f9e4fd1e30172584f9fb30cdbfb6b00cdb10cd172f1e90cd17258f454f5b0cd1725840cd17258da4d,0xe0cd1725840cd172b7bbb50cd1729b00725f049f2801b6fd1bf01725bb01725f048f454]
def rd7_4:=mD WD WP 426 76 [0x17b925f0484f00017a01725fa0bbfa1017259b00bfb6b00bfa0bf17fd120a0b60bf172f8d6fd12a0bf1729fd1e40b10bf7258c240bf172f1e584f280bf17290,0xbf17258f4540bf17b92584bc0bf1760bf17258da4f000bf1725840bf1725c54b50bf17254f28017258c24f5bb3f710172584f7101a017b9258c24017d8a0172b,0x760172b75bbc601726c70172584c701729b0d117256b3b0017fd150b1b3b00172f0a6b0017f0c29b001725f85bbb00172f345bbb3b0ce0726b00172f1e6b0f28,0x1729b001725f1abbb0f5b01725bbb0017b96b001725d3bbb0cb01725bbb0bcb6b0017d86b0de0176b00172b79b001725c54b0b50172584b0b5017254017fd1c,0x8258401725fa29f28ce017259ce017258f454ce017b92584f00ce0176ce0172b754c6ce01729]
def rd7_5:=mD WD WP 443 123 [0xfd153172584012f1e5f1a9fd3210172590172fd3226fcb017260172f1eb760172f1e58c54c60172f1e584b5b30fd154172901725fd3239017258fd1c24017fc,0x72584f28017258c54b5f280172584f7a1725f1abb0125f1a8f4540172b7f1a84b50172601725fc69017258fd3244fc40172584fd1ca17258f4540f84b30f8417,0x2584fd325017258f4540172b76b5017260172fd3266fd14f01726fd14f01725840fd1b3b601725fd1b49f0e017259017258f764f0f0172584017b95d39017b92,0xb79017b9258c54b5017b92584b5017b92bbf1b17259fd3270b301725fd1299fd1e5017259017fd156a017258fd1e6401725f7584cb0172b79cbb5017290f7717,0x259017258fd12140172f3c584bc017258c54b5bc0172584072f5e9f020172af020b10172fd328a01725fd1e79f88017259017d858da4f2d1725840f3eb3]
def rd7_6:=mD WD WP 432 96 [0xfd32901725840172b758da4b5017260172d45840172d49f1d017256f1d017290f4717256017fd32aa01725fd12b90172f5c59f00de0176f00b501726f58b10fd,0xf3b3017fd32ba01725fd1e89017fd15f2590172b75f2190b6b40172b759b401729b4072b76b407260172b75f2c601b1f3b012b759c60172b79b50172b754017,0x2b75c540172b789fd123017256fd1230172584017fab258c54fd161017ac601725bbb50172890fa3172584c6b5017254c6b5017284b5f1317259b3b5017fd1e9,0xb1b3b50172f256b5017f5a29b2bf132be9b0b2b6b2132be58c54b5b2132be584b50fd1ea13290132be58f9e4f9f0132be584b50cd132bebbb0032be5f04bb013,0x2be5fa0bbfa10132be5bbb00bfb10bf32be58c240bf132be5c54b50bf132be54f3d012be5840132beb75c24c60132be9]
def rd7_7:=mD WD WP 460 49 [0xc70132be584c70132bebbb0013f0abe59b0013f0c6b00132fd32c9b00132fd32d9b0ce032be9b00132be5c54b0b50132be540132be5fa284ce0132beb754c6ce,0x132bebbfd1eb0132584fd1eb0b1fd32e013260fd32f13256b40132be6b40b1012be5d790132beb78c54b50132be90fa3132be584c6b50132bebbb5013f25be5,0xbbb5013f5a6b50132fd3309b50132fd3319f8e03258c24b0f8e032584b5f8e01b1fd1ecb6fd1ec0b10fd3321b6fd333013290fd33413256fd3350b6b2013258f,0x9e4f9fb20132584b5b20cd132bbb2f561325bbb0b20325f049b201325fa0bbfa1b201325bbb0b20bfab20bf3258c24b20bf1325c54b5b20bf13254b2f8b13258,0x4f3db201ab20132b75c24c6b201329c7b20132584c7b20132bbb0fd14b013259b0fd14cb6b0b2013f0a9b0b2013f0c9b0ceb20329b0b201325c54b0b5b201325,0x4b2fd124132584b201325fa29ceb20132b754c6ceb20132bb]
def rd7_8:=mD WD WP 454 45 [0xb4b20132584b4b20ab20125d79b20132b78c54b5b201329b20fa3132584c6b5b20132bbb5fd1b501325bbb5fd1b6b6b5b2013f259b5b2013f5a9fa90132f07bb,0xfd33601325901325f078f8740132fd33758401325f078f2b4b0bd0325f0784bd0132b79bd01325fd158bbb00132f34f07bbb3b001325fd1ed9b3b0bc0132f079,0xb0013f4925bbb0f6b0136012c15f07bb012fd338a013f492b79b5013f49290f3e1325f0790132d4901325fd33990f471325f0790132f5c901325fd33a9fd33b0,0x1359fa9013258f124faa01325bbfd33c0132584f1c0c8136c413258f124df01b1013b9b8a0132fd1d45840132fa458f1240132fd33d584bd013f35601fd16032,0x5f12401fd1d532584bccc01358f124de0cd1325bbf1c0cd132584013f3525f04bb01325fd33ebb0bf13f35259f1c0bf136ce013f356de0f4f1325f1240f4f13f,0x352584f1c0f4f136f4eb30f4f1325d3bbcb0f4f1325bb]
def rd7_9:=mD WD WP 430 25 [0xf4f13d82584de0f4f136b5b3fd125013f356fd1250132fac9012c158f124f0f013259fd33f0132584f1c013b96013b92b78f124b5013b929f4e013b92840132,0x5fd1ee8f12401325fd1ee8401325f75f12401325fd340840132fd1ef58f1240132fd1ef584bc013f3558f124bc013f35584032f5e58f124f02032ade0132fac5,0x9032fd1d658bbfa6032afd1d701b6f4e013f352584fa60136fa60b1b5013f35b1f1c0132fac9f4ef1c01329f1c0132b79b5f1c01329b403258f1240125d76012,0xfac5fd1596012af2e01fd12632584bdd20b1fd341d2016f260132fd0d76f26f2e01329d2f26032b89bdd2f260329d2f2601325da4f260132fd342584fd343f26,0x1329f26032b89bdf260326cc013fd0d760cd132ab00b6fd15ad201329d2f2e013b89fd15a01329f2e013b86f2e013258c24b0f2e013258401fd344ad201325f,0x874d2fd1f00132584b3c4d2b6]
def rd7_10:=mD WD WP 398 90 [0xb0d2032b8584dfd20129d2013b9b86d2fd1f101329b3bdd203258c24b0bdd2032584fd34501ad201325fa74bcccd2013584d20cd1325da4f3dd20125840132fd,0x1d86f0ed201326d2012c19d201325f764fd1d90132584d20f77b6d20f3eb1d20132d4bbd20f47132590bf1f6fab00b601f6f3258c54b501f6f32584b50fd1f21,0x32bb0c8fd34613259f020b1f020b10c8132fd1516fd1b80c81329fd347013259032b858f8740bf132590132b760132fd151840f47132560fd348b6b0faa01325,0x4fd34901325840c8132f3c6fd34a013290c8132d49f1d0c8132901fd34b325901325fd34c9b40c832590c8125d79fd34d0132590fd34eb6b0c40b1c40132b76c,0x6c401329f08c416fd1dac413b1fd34fb3b0c4b1c413b9b1c413d8af00c413ac4132b76c6c41326b00d132b86b3]
def rd7_11:=mD WD WP 421 98 [0xb003f0c2b8584b0032fd1b99b0032b8f346b0df029b003b92b8ab003b96b0bc03ab003d82ab0032b8b79df01b929df01d8af00df01adf012b76c6df0126012b8,0xc16f8901326f0f0132b86f8a013b929013b92b8b7bb01b9b8c15bbf89013b96013b9b858f764f0f013b9b8584013b9b8b7bbf02032b859fd35001326f880132b,0x860132fd35190132b8f5c60fd17a13290132fd35260fd3531326b4032b8b76b4032b89012b8b75d79012b86f4b0132b759f4b013290f01cdb60f01bfb10f0132,0x58c24b00f01132584b00f01a0f01132b760f0113258c54c60f01132584b5b3b50132fa4bbfd3540132590bf1325f2b4013b92589cb013a0132b75bb0132fd355,0x584b00132fd11f54bd01f7832584bdf8b0abd03b9258c24bd03d8abd032b76bd032b75bbc6bd0326bd0d1132584b0f020a]
def rd7_12:=mD WD WP 421 128 [0xb0bd0d132584b3b0bd03f0cab0bd03f0c9b0cbbd0326b0bd03d86b0bd0325c54b0b5bd032584b0b5bd03254bd012c1584bdf0f01326b5bd013b92bbbd01325f7,0x5bbcbbd0132b7bb01325fd11cbbb4bd03259bd0125d790132fd1bb59bdfad01326fd14db6bd0f13b6fd1bc0b1fd1bdb3bc013258fa7401fd35632584cc013b9b,0x79cc0132f3c59cc0132d4bb01325fd3579b4cc03259cc0125d79fd13d0132b790cd1f7832590cd132f8d90d1cd13290cd132f0a9f020cd329f2d0cd1b10f58b6,0xb0f560ab00d1325f049b0032f0a6b003f0c26b00325fd1bebbb0f7b03259012c15f0490132d4601325fd35890fae1325f04901325fd1c0bb01325fd3599b00f7,0x832590bf1fd35ab1fd35b0bf1a0f783258c2401fd35cf7832584bc01b10d1bf1a0bf132f0a90bf13f0c29b0032f8d9fd1c10bf1326032f8d58c24013b9f8d584]
def rd7_13:=mD WD WP 441 2 [0xfd35dbf132584bcfd12a0139f9a03260132fd1c3a0bf12c160bf1325f764b50bf13b92401fd1c4325840bf1325fd1214f2d0bf132584fd1c50b10bf132d490f,0xaebf13259f9b013254f71f8b012584f8b0132b76f3d01b929bcf3d01af3d01d8adef3d01af3d012b76f0e03b9258c24f0e03a01b92c1a01b1f44013b92584f44,0x136013b92b78c24013b92b7bbc7013b92840f773258c240132fd35e584c7bc013290132fd16258c24f020326fd14e0132584fd1270132b76b403258c240125d,0x76f1f013256c301325840132b75f5dc24b4032b75bbb40326012b75d760132b75f469f1f0132b75bbc30132b754c301329c70132b74c6c7013240fd122132584,0xc70fd1221329c70132fd35f9c7013f7f290d1132f0a590d11325f85bb0d1132f345bbb0fa50d1329b0f4301ab0fd360b6b0b50d113254fd1c60d1132584fd1c7,179]
def rd7_14:=mD WD WP 439 26 [0xd11325d384bc0d11325bbdeb30d1132b79b50d11329013f0c2f0a90132f0a5f85bb0132f0af345bbb0fd11d01329b0b50132f0a54013b9f0a5840132f0ab76b,0x50132f0a9013f0c25f85bbb00132fd3615bbb0f0203f0c29b0b5013f0c254bc013f0c584b5013f0c26b00125fcfbbb001325fd3629b0fd1dc01325bbb0cb0132,0xf34bbb3b00fd1243259b0032fd1f36013fd14926b0f0e03ab0012c16b0f0f013254b0013b92d384b0b5013b92bbb0b5013b924b001325fd1f484b3b0f1b01325,0x9b0fd11eb6b3b00f95b6fd1550b1b00f77b1b00132f3c54b00132fd162584b00f581329b00125d7bbb001325f469b0f1f01325bbb00f13b1b00132f259b0013f,0x5a29b0c3013254fd36301325840132fd1c96ce012c16ce013b92b74fd3640132584ce0132d49ce0fae13259b4ce03254012f53c1584f0f0132f536013b9258fd,0x15c4f0e012c1584f0ef0f01326]
def rd7_15:=mD WD WP 415 7 [0xb5f0e013b9284f0e0f331325bbf0ede0b1f0e0132b7bbb5f0e01329012c158f764f0f012c1584b501b92c19012c1f1559012c1fd3656fd15b012c16012c15d39,0x12c158da4de012c1584012c158fd15d4fd366012c1584012c1b79012c158c54b5012c1584b5012c19fd1f5013256fd1f50b1b5013b9260fd1cb132590fd367b,0x60f81b6013b92fd1299013b92b78da4b5013b929f1d013b928401325fd3689fd1cc0132590132f806b50f1313b929b50132f80bb013b9ab5013b92f2590f4713,0x25d3bb01325fd369bb01325fd36a9f1d013290f95132b76b50f95132901325fd36b9cb0f3e132590f7713d860fd1cd136fd14a0b6bc032f5e6f02bc0326bc0f1,0x31b1f02032f5e9fd15e01d826fd15e0d82f5e6032f5e58da4f020f57132584b3f020f57b1fd1dff020b1fd36cb3f02032fd36d6f0203258da4fd36e01325840f,65093002]
def rd7_16:=mD WD WP 422 125 [0xf860132584013d82d49f86013254f86013584f2d0132b7ab5f2d013290f3e132d4bbf1d0f3e13259f1d0f3e132bb01fd36f3259b50f3e1b1fa80132d49fa8013,0x2d4bbb403258da40125d76fd1ce01325840f1313258da4b50132d484012d45f838da4012af1d0132d484f82013259012d4f838da40132d4fd370840132d4fd37,0x19f820132d49012d4f8390fd1f613256f1d0fd1f61329b50fae1325901fd1f732f5c90f471325fd12bbb01fd372325bbde0f471b1b5b3fd1cf0b1fd157b3f00b,0x40b1f000125d7901fd3733259fd37401b101325f5df2190b6b401325f5d9b40b10125f5dd790125f216f1f01325f219025f21d7bb0325f21f466f1f0325f2190,0xd5132b7590132f096b40125d7bbb401325f469b4f1f01325bbb40d5b1b40132f099b4013f7329b40d532b79b4032f096b4025d7bbb40325f466b4f1f03259]
def rd7_17:=mD WD WP 228 104 [0xb4b503254b40d532584fceb40b1fd375b3b4032f096fccb40326b403f73ab40325c540125d7f4684f1f0125d790125d7f2c90125d7fd3769fd1a80125d790125,0xd7fd3779fd3780125d790fd37913259f70013254fad0132b784013fabaf70013290132fd37a58c54fd37b01326fadfd37c01325840132fd37d58c54b5013fab2,0x840fd1d013258c54fd37e01325840f13132f256b5fcd01329b5fd148b6fd1d10f13b1013f5a2f259b5fd1d201329b50132fd37f9]
def rd7:=((((rd7_0++rd7_1)++(rd7_2++rd7_3))++((rd7_4++rd7_5)++(rd7_6++(rd7_7++rd7_8))))++(((rd7_9++rd7_10)++(rd7_11++rd7_12))++((rd7_13++rd7_14)++(rd7_15++(rd7_16++rd7_17)))))
def rx7:=t16 rd7
def rd8_0:=mD WD WP 334 114 [0xbd0c032584b0b301fafb1f2701b1f96b301fd380b1f7401b101c03b9abc01c03601c03d8601c03258da4f0001c032584deb301c032b79c601c0329fd128ba01a,0xfd128b6ba0132f106b3fd381ba01326ba0f2ab1b3ba01325fd1899ba0fd3821325bbfa5ba0b1fa5b6ba013258f4c4b3f8cba0132584f8cb6ba0fd0f4b6b3bab2,0xb6ba0c8b6ba032b89bdba01326bdba0aba0cd1b1ba0bfb1ba03258c24b0ba0132584b0ba0aba013b9aba01325d3bbcbba01325bbbcb3ba013d86ba013258da4f,0xba0132584deb3ba0132b79ba013258c54c6ba0132584b5b3b2176017f59b1d6017a0c8b60172b86bd01726ccb30cdb601725f0490bf17259]
def rd8_1:=mD WD WP 408 50 [0x17258c24b00172584ceb30172f1e6f280172601725f1a9017258f454f5b0172584017b9a01725d39cb017259bcb3017d8a017258da4f000172584deb30172b7,0x6017258c54c60172584b5b3b2132be60fd1ea13260cd132be60132be5f04bb0bf132be5bb0132be58c24b00132be584ceb301325fd17fbbf550132590132fd38,0x36013258fd3844fd3850132584fd386b30132beb760132be58c54c60132be584b5b3f8e0132901325f929fd387013259013258fd3884fd38901325840fd38ab6,0xb20cdb6b201325f04bbb20bf1325bbb2013258c24b0b20132584ceb3b20132b79b2013258c54c6b20132584b5b30c81325f07bbbd0b6b0b3013b9a0132f07d3b,0xbbc01325f079bc01329013f49256013f4925bbf6b01325f079]
def rd8_2:=mD WD WP 402 50 [0xf6b013258401325f078da4f0001325f07840132b79b50132601325fd1589013258fd38b4fd38c0132584fd38db3d213258f1240c8b30132b86bd01326ccb30cd,0xb601325f0490bf13259ce0b60f4fb60f4f132584fd125013258f124013b9a01325d39cb013259bcb3013d8a01325f12da4de013258f124de01325bb013f35258,0x9013f352584f1c013258f124f1c01325840132b758f124b5013260132fac6f4e01326f4e0132584d201fd126b1d2f2601ab3d20132fd0d76b3d2f2e01326b301,0x325fd38e9d20c813259d20132b89bdd201329ccb3d20cdb1d2013258c24b0d20132584d2013b96bcd20136d2013258da4d201325bbf00d20132584ded2013254,0x1f6f325840fd1f21b10c81325fd18b9fa90c81325bbfa90b1]
def rd8_3:=mD WD WP 403 44 [0xfd38f1325840c813258f8740b6fd3900132584faa0c8b6faa0b10c832b860c8cd13260c8bfb1b00c8b10c81325d3bbbc0c81325bb0c813258da4de0c8132584,0xc8132b790c813258c54c60c8132584b5b3c40b1c4b6b0032b8adf0126013b92b8a013b96bc013a013d82af00013af94013290132fd1e06f8a013260132b8b76,0xc60132b890f0113290132fa46013258f2b40132fd11f584bd0cd1326bd0bfb1bd03258c24b0bd0132584b0bd0abd013b9acbbd0136bd013d86f00bd0136bd013,0x2b79bd013258c54c6bd0132584b5b30fb8b101325fd1e19013258fa7401fd16032584cc013b96bccc01326bccc0139cc013258da4decc0132584cc0132b79c6c,0xc013290132fd3919fd13d013260fd1e2b6013258f9e4]
def rd8_4:=mD WD WP 384 26 [0xfd1e30132584f9fb30cdbfb6b00cdb10cd13d860cd13258da4f000cd132584deb30cd132b7bbb50cd1329f56013259b00325f049013b9b1bc013a013f9725bbf,0x7b013a01325f048da4f0001325f048401325fa0bbfa10132590bf1f78b10b6b00bf1b1b00bfa0bf132f8d60b6fd12a0bf1326fd12a0b1fd1e4b30bf3258c240b,0xf13b92584bc0bf1360bf13258da4f000bf1325840bf1325c54b50bf13254f8b0132584f3d01a013b9258c24bc013a013d8ade013a013fd3922584fd127013a01,0x32b758c240132b75bbc601326c70132584c701329b00d113256b3b00132f0a6b3b0013f0c26b3b001325f859b00132f345bbb3b0ce0326b0013b9ab001325d3b,0xbb0cb01325bbb0bcb6b0013d86]
def rd8_5:=mD WD WP 442 93 [0xb0de0132584b00132b79b001325c54b0b50132584b0b50132540fd1241325840132fd1f360fd393132601325fa29ce013b9259bcce0136ce013258da4f00ce01,0x32584ce0132b754c6ce01329013b92f53584f0e013b929f0e013601b92c1601b1013fd3942a013b9258f764013afd3950132584f0f013b9af0f0136013b925d3,0x9013b929013b956013b9258da4de013b92584013b92b7bb013b9258c54b5013b92584b5013b92bbf1b013259f0001325d3901325fd129bb013258fd3964fd1e5,0x132584fd397b30f95b6013258fd1e6401325f7584cb013258da4cb0132b784cbb5013290f7713259013258fd12140132f3c584bc013d826f00bc0136bc01325,0x8c54b5bc01325840132fd1629013d82f5e60b603b1f02013d82af020136f0203d8af0203af00013d8a01325fd1e79]
def rd8_6:=mD WD WP 429 72 [0xf880132584de013d8254013d8258da4013d825bb013d8589f2d01325840f3e13258da40f3e132584fa8013258da4f0001325bbde0135890132b7ab5013260132,0xd460132d45840132d48da40132d484f1d013258da4f1d0132584f1d01328da4f1d0132840fae13256f0001fd1f7b1f000f471ab3f0001325fd12b9b3f000132f,0x5c59b3f00de01326f00de013254f00de013584f000132b76f00b5013290f58b1de01fd398b1de0fd0f31ab301325fd1e89013fd15f2590132b75f5d90132b75f,0x21bb0b6b40132b759b401329b4032b76b40326012b75d76012a0132b75f46601326f1f0132b759f1f01329c60132b79b50132b7540132b75c540132b789fad01,0x3256fad0132584013fab258c54013fab2584fd161013258c54fd1610132584c601325c54]
def rd8_7:=mD WD WP 69 97 [0xb501328c540fa31325840132fd3996013fd39a26c6b5013254c6b5013284b50f1313259b3b50132f256b3b5013f5a26b3]
def rd8:=(((rd8_0++rd8_1)++(rd8_2++rd8_3))++((rd8_4++rd8_5)++(rd8_6++rd8_7)))
def rx8:=t16 rd8
def rd9:=mD WD WP 171 84 [0x1c032584ba01b1017a0132beab20132601325f079013258f124d201325840c8b60132b86bd01326ccb30cdb601325f0490bf13259013258c24b00132584ceb3,0x13b9a01325d39cb013259bcb3013d8a013258da4f000132584deb30132b76013258c54c60132584b5b3]
def rx9:=t16 rd9
def rd10:=mD WD WP 7 7 [1254788]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem rL:Lw true R6 rT 11:=by
 have z:∀ s∈rZ,SP true R6 rT s:=zS 0 rB s0B s0L (zS 2 rB s2B s2L (zE 1 4 rB s10B s10L (zS 0 rB s11B s11L (zS 18 rB s1B s1L (zE 0 4 rB s23B s23L (zS 16 rB s7B s7L (zS 0 rB s0B s0L (zS 32 rB s25B s25L (zS 12 rB s6B s6L (zS 10 rB s6B s6L (zS 8 rB s26B s26L (zS 5 rB s6B s6L (zS 0 rB s31B s31L (zS 0 rB s28B s28L (zS 0 rB s0B s0L (zS 0 rB s33B s33L (zE 2 3 rB s35B s35L (zS 32 rB s6B s6L (zS 0 rB s28B s28L (zS 34 rB s24B s24L (zE 1 3 rB s36B s36L (zS 0 rB s18B s18L (zE 2 5 rB s38B s38L (zE 3 4 rB s39B s39L (zS 0 rB s40B s40L (zE 2 4 rB s42B s42L (zE 3 5 rB s43B s43L (zN))))))))))))))))))))))))))))
 have tp:TP true R6 rT rt:=mTP2 z
 have c:=mDC2 rB tp 438 1073741823 34 30 1073741824 (oL [1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) [8,64,128,512,2048,8192,16384,32768,524288,4194304,8388608,33554432,67108864,134217728,536870912,1073741824,2147483648,4294967296,8589934592,34359738368,68719476736,137438953472,274877906944,549755813888,2199023255552,8796093022208,17592186044416,35184372088832,70368744177664,0x800000000000,0x200000000000000,0x800000000000000,0x2000000000000000,0x8000000000000000] [1,2,4,16,32,256,1024,4096,65536,131072,262144,1048576,2097152,16777216,268435456,17179869184,1099511627776,4398046511104,281474976710656,562949953421312,0x4000000000000,0x8000000000000,4503599627370496,9007199254740992,0x40000000000000,0x80000000000000,72057594037927936,0x400000000000000,0x1000000000000000,0x4000000000000000] rC1
 have l4:=lSF2 rd4 0 [] (dH rP 0 0 []) c (LN0 true rT 3)
 have n4:17=rd4.length:=by decide +kernel
 have l5_0:=lSF2 rd5_0 17 rx4 (dH rP 24 55 [0xf1d04f1d0f2bf1df2b04f8bf8b4b3f2cf8bf8bfd00541f0df0d1f2d]) c l4 n4
 have l5_1:=lSF2 rd5_1 17 rx4 (dH rP 39 101 [0xf2df2d1bffd008f1ef132f1e2f134fd00afd00af421100f42f8b0f2e0ccfd00df14f14fd0084fd00ef14caf5a3f1ef1ef13b3]) c l4 n4
 have l5_2:=lSF2 rd5_2 17 rx4 (dH rP 40 90 [0xf8bf0d1f0d11f0d11f2d1e1010b110fd008010e0b1f13f15f16f15f1604fd00af5b2f5cfd012fd0120fd012f2e]) c l4 n4
 have l5_3:=lSF2 rd5_3 17 rx4 (dH rP 6 14 [0x44f14f15f16f1f]) c l4 n4
 have l5:=(LNa (LNa l5_0 l5_1) (LNa l5_2 l5_3))
 have n5:222=rd5.length:=by decide +kernel
 have l6_0:=lSF2 rd6_0 222 rx5 (dH rP 94 44 [0xf1df1db91514101c8105c804556b6446e1f2bf5d66b66f0d04f2b0f2d1f5d60664b6fcef1eb6b6f13f5e1f13f2d1f5e01fcef2ef146b4f1ef5a56f15f2bf13f5,0xd6fd01957f5e5e00f0d0050f160f1640f15f5bb3f5b0]) c l5 n5
 have l6_1:=lSF2 rd6_1 222 rx5 (dH rP 163 23 [0x3030e26010e310f2c0060606600f5c0500105f2c0110e1f8c00d40e0d414f1f1451f1f154f5cf0d001200fd1c70fcf040400f2d0e2f170f17f1f10e11b5b5544,0xfd1c92fd1ca24f16ba04415e01fd1c9445e16fd1ca44b6b6653f05b4f5f46cbb4b4b6b6f5fc23e0f60f2f3445e1f30f8df43f05fd1d25353f05f43fd1d26f316,0xfd1d4f05f4344cccc66cccc]) c l5 n5
 have l6_2:=lSF2 rd6_2 222 rx5 (dH rP 156 63 [0x3535f603f8df8bf05f05f8ef2f10b43b41babaf8f6fd0233b4f8f5353f05f30f8ef903f913f30fd0230b3e233f613f05f613535fd1dd0fd1dd0e1b3040e0b3b3,0x4fd0242fd1defd025f2cfd1de1bffd1dff9251003e1bf31e1f2cf2cccf05114033fd0267f93fd027fd1e2200fd027f5f114f94cbc241fd1e411c2c24f93b6f44,0xc21cb11f95fd1e411f8b14f44f961fd1df44f96b3bfb34f922f954b341003e3]) c l5 n5
 have l6_3:=lSF2 rd6_3 222 rx5 (dH rP 184 97 [0x1e36611b6fd1e84e0b6114fd1e945b41fd1eafd1e8f9773b63b6e37b6fd1e8424f97b64e1fd1ecfd1edb6b6117fd1ecfd1ee14b4fd1edfd1ef54f624117b3fd1,0xe9b3f62b3b354b666f45f6366b6675576f20b6b6fd1f466f64f656fd1f7f455def64f63756fd029f65040e044f0e0f0e0caf98fd02bf451f66f6373b673f207b,0x6f20b63b6b633fd1f4f64f66f651427fd1f7b32f9827b37fd1fb8043e01210433b6b67e0b34e0c0b34200b331e0427b31]) c l5 n5
 have l6_4:=lSF2 rd6_4 222 rx5 (dH rP 231 77 [0x2b644fd02ef60fd02f50fd0301fd03100fd032f2f53fd005f944f0ecccb54f67fd1ff37b3b354f991bff99f21fd033ccf9afd0347327b32f464b3f67f4227b3,0xe05424b8f68f22f47f322f33f8c2400f8cf304e114f42f22f692f47f9b244f32f69f9bb8fd20ef17f324fd20ff6ab844f1700f17f8d1fd0084fd1e44f664e011,0xfd008f211e1200fd036f434e02f422e041e100fd037fd1d24033cc1cc116211cc1cc61e1244f9cf311e0ccf31fd1d4f34cc114211fd038f0511f9db53b6b6f08,0x7c2b8b8b5f9eb5b3f9d3fd1eaf35fd00a3e07f6bb67b58f08f087c27b50403530b342b3725757]) c l5 n5
 have l6_5:=lSF2 rd6_5 222 rx5 (dH rP 186 77 [0x7b373530727f44b30b3bf27f9ff6c7f21f6cfd03a537b322757bcf35f17b84fd03cfd03df6d4fd21cfd03e1400fd03ef8ebffd21ddffa0bff00cafd21d7b326f,0xd21fb66200b6b62257fd21db3c9b3fd00efa0fd042b3757570033bf31e3baba117b31fd0437b3173531030e3b3001e0b3b300baba0021e4fd044f8f7b311c0b3,0x1200b3fd023110433212b374033c1e1fd2212b8fa11f6c403e10033bffd03dbf33cae0b3cabf3]) c l5 n5
 have l6_6:=lSF2 rd6_6 222 rx5 (dH rP 299 112 [0xfa2bacafa2caca3bfbae0d6fd031fd03ad6d67b311c031200331e17b317b3cabc3b373403377b6b6f9af203377b6b6f9af202033226f485d7534054450b3f483,0x218bc3f361f363ca7b3134f49353b8fd048330035bfca3053e204337b314c0344f42442332303300324023e0233232e0f08f08f687f37732f222f37b32f472b3,0xf08f33fd21c7b34033b3b377c1f08c0c044c0b34c0f08f68f23f4af380f233f222330022f4ab3f472b30b3e03b3b322f324f383f42f8b1e10033131331b3e1f6,0xef6ff33f46f08f08b3033f70f380f71f922f6ef91b3fa3b3f4bf72b323f982f6fc0c04400c0fd02314f7034f4200331100331e0fd04af611]) c l5 n5
 have l6_7:=lSF2 rd6_7 222 rx5 (dH rP 94 77 [0xf4cbc311bcb3f4c3ba53fd04b4001fd04bf7340f390fd2404f60f2ff30fd04d4001f1ff8df43fd04dfd1d2fd04e4f311fd1d4f054f8ef390fd242f90f39fa4fa,0x4f91b3fd023330235f61bf03104bf0bf032e0155fd244f743fd244ba3baf7410ca7fd244b1f74]) c l5 n5
 have l6_8:=lSF2 rd6_8 222 rx5 (dH rP 203 37 [0x77b6b644b6b6447757f3af75f75f767757f3af766f756b6f76050e130e1d410fd1e8f97fd2480f62fd1e94fd249fd24a14f4dfd24cb6f4e4e1fd249fd24cb6b6,0x11fd24e54fa5416b6f75b6fd248f4e4f774411f784f06fa61b914fd253415e11f78fd25414fd2551fa61fd254544b6b644fd256414e2fa5114fd25644554fd25,0x3fd1eafd248fd257f97fd257b6442411f7724fd258f18fd2591b9144f7913f78fd2581fd2581fa6fd259fd253f794f794fd25b1fd259fa71544b6b644f4f4554,0xe0f794e0f4f14e2f62441101013fd25410fa7]) c l5 n5
 have l6_9:=lSF2 rd6_9 222 rx5 (dH rP 187 92 [0xfa71fd255fd25b0013fd2560f4f40f4f00440f4f4f451fd25ef63f20fd1f4f64fd25ef651fd1f70010e1f980e21200fd25f0fd26004fd25e0e1400100f66010,0xe1100fd1fb0fd261fd0311010fd0310e1f67055fa81fa8b1774e0f6740110e0fd1ff01104fa95bf3fd0330500f7a10010fa8f5010bf010e310e0101f511100fd,0x33f7a0e01fd267fa8b100fd2670010f990e6b1b211f500010fd2680a10f210fd0550e510e1f510e01f9a20f46b3]) c l5 n5
 have l6_10:=lSF2 rd6_10 222 rx5 (dH rP 315 59 [0x32df502424b1f2202040f69010f684faafabf7b04f7c04f220e14204024204faa0e0f7c0e3fac00404f32010e11f33fd056f8cfad0fd270fd012fd05704040fd,0x560fd0580e2fd0120fd0571e104401e104f42404fd058fd04bfd058fd04d04040404044010f69040e51004001400104e0facb1fd20e040fd273fd274fd27504,0x40f6a0100fd276f6afd2774b14fac4b144fcf1fd0594fd2604e01fd26814001f17fd278040fae04041040fd27a040cc4b2b12f9cf34441e02f34fd27b11f9df,0x9e0f3540fd05af6b0400150500faffaf40e073f9ffb00100fb00e2f6c07353fb13fd03af50fafba0101f510e2110fd03a010e073b14fd05cfd03d010e0fd03d0,0xe340b200404f6d0fd21cfd03ef7d0f7e0100110fd221fa1fb0310fd2800]) c l5 n5
 have l6_11:=lSF2 rd6_11 222 rx5 (dH rP 172 96 [0xf3b2fd2801001e00ba31055f3b00bf0e8baba0cabafd28100f3bcaf3bba00fa21fd2814e1773233263230e230e2f48f363510020552b1f49030e4fd2820f23f0,0x8406f39fab5f39446f24f7bfd00ef080f3cf3c00f3cfb2fadf7df7ffd270f7e0f23faaf38016fabf52f39f536f7b4f4ff803f520f4f3003f7c3f530f80001f6e,0xb3f6ff08f08f70f390fd288fa4b3f3cf3c0f3cf39b3fb30f4bfa3f39b3f39f81fad6b6fd289f39fd28dfb4f530fb3f81]) c l5 n5
 have l6_12:=lSF2 rd6_12 222 rx5 (dH rP 21 63 [0xfd2706b6fd28afd28ff4bfb5fd291fd292f803fb40fd292f72b3f390f241f4c]) c l5 n5
 have l6:=(LNa (LNa (LNa l6_0 (LNa l6_1 l6_2)) (LNa l6_3 (LNa l6_4 l6_5))) (LNa (LNa l6_6 (LNa l6_7 l6_8)) (LNa (LNa l6_9 l6_10) (LNa l6_11 l6_12))))
 have n6:775=rd6.length:=by decide +kernel
 have l7_0:=lSF2 rd7_0 775 rx6 (dH rP 1101 59 [0xb2b299b3b3dac8835544f1dc855b63b60334e1b6e311f2b5f1d4f5d54c8c5c84e120c5c5b0b0b6b6112411c85b64b6b94f0df2d4422fce4411f0db6b6f2d44b6,0xb0b6441122b6e2b011f1eb611f13c894f5ef2e4c8f14154f5ac8f15b94f16f1ed224b6144f5b2f5c41664466b9b91133b9b96b966b95b1b177b1b17e147474d,0x2f1e55115b90750104f1f45457102025710fd1c7b10104b21fcf4b1fd1c910fd1cab10b1fd1cb1b3b3311441c8c8007131001b2f5f1b370e0440011014410440,0x2b1b1271e1f5e11f6013010e0771e051f2e31510150011021fcf1f2f14f30244f8df142fd1c9f5f110f60f2f600b36006116040411511f5a0110411404402b1b,0x12114f43f1524fd1d242fd1cbb3b3334e1007707703b6b63022027b22b370b3702434005503443011024423377b6b6d2f16040266b36b306e1046405455c8c80,0x550422401104b134bb64f3104fd1d400220743030e06633556fd1d5c8c80550355306f8e02b1b12f8ff0fb3b300773344c8533b1b1b37b30770404c8c8055024,0x4201104b1b147bb04fd1d8002b3b3006b95b9b9544b9e052e1b9b9b36b306b9660404b950b9b904b9b140110244204204404d1002f9041b3b334554e100d1404,0x4034f1f4041024d441104044d14f9141b3700d1024e0004403553044014e0b34d141d14f5d4e0f5b4114f90404f9100243040e0774e054f5c34540410045024b,0x140e2340e030e03606044060e26fb60060606e00060610ca15e1665566556fd1db665050e06fd1dbb5b00f61565b4466b46655655676fd019676765656e0556f,0x6140e01010fd1dd4b65705070fd1de6e444646fd06966fd0696fd1df6e1f9266b266112266f93fd1e266b660e050740e0460f9400b6fd1e466b6e44b6b6b0b6f,0xd06ab6b6fd06ab6f440e1b6b21122f95f96554595565b45e2fd1e85fd1e95fd1ea5f975656595e09575757576556fd1dd6fd0196fd1de6fd1dff94f446757575,0x75fd1ecfd1edfd1eefd1ef7070770e1f920e0f620e070700b20e1f457700557700557e1b2b2772246f63f930fd1ec5b45700570011f951fd1ed7571150e02021,0xfd1e20fd1ee6fd06b5715171f961fd1eff45bd10e0540e250e150665060]) c l6 n6
 have l7_1:=lSF2 rd7_1 775 rx6 (dH rP 897 10 [0x6e133676e4f200602627640060e26b2006056e003fd1f400b6b54f200bb300630f6403004030030e3b20303030e26e3562266006706f650633b2b12311bd361f,0xd1f71363bc1bda2ba010e45030e26060030606650600101ca26240e4240e020e0770b2077060e45060e26020050606650600707030e8b2027700307070b20060,0xe46fd1f86006063e1073002820202202e10830022002202e10e62020e220202020e4c80060e166066060e06f98565746676655655676767b1b165656e0556b20,0x60e46030e2b1060030606e00e0601e40f2cf2ccc1f2c11f2c6e12b1b12ccf2c1f2c616616010b2f986e3446e3f6663636e13fd1fbbb66b66e646e03300660060,0x60e360e060e0615545b05565cb5e2b25b25b1b1cb56565e27575b1b176556b26b26b2b1b1675757b1b15ab1b1a6b2f66fd1fccb070b10fd1fd0016b2b1f671b1,0x1fd1ff17f9931fb7070fb70fd1fb0e2fd2010e6a0f990e0a0e0a10e0740e2b10e1707e00b200606fd1f80e160607b6337b666b6e30e380e0b60e03060b6b6001,0x30e2606060e160660060020e1606020e6411467b5464646fd06e6e5556655f21fd20366b56676744663f9a55f46f68595f2266b0b6b0b64fd06ffd06ffd1dbb,0x6b6f2066b5b5f47f324676f33f217fd06e1f471fd2036f19671f320101f66070110e01010e0163b3b3504e1669b299551167fd1fb35404fd20bbb3b2c8b2b266,0x9b299b3b355450e1f69060bc6b2f92f9b44fd20e06b2fd20f6b212f6a4f9c00400f930e54fb70fb7f2110e34010e04f34040e210100fd1e20e11fd0710fd071f,0xd20301010e0b5f9d00b20e3f9ef46005f9d0e0b60f68b5f3535b600b5f46f22210b5f6bf9f02f6c0126fd2190fd20f202fd21ab50e6100f950e31d30d3f4701f,670552883728]) c l6 n6
 have l7_2:=lSF2 rd7_2 775 rx6 (dH rP 1630 87 [0x1f340e510100100f960e21fd0730fd073f3210e11606604b30e260e3510e3b10200b40e2b30400b20010e0300b2070770b2010e15f6200380e6fd1fc0200307,0xe0050f9b00f6d062040e1cab2f45bab210f6db34b34311304400110330e01102b13213004141431e0551e044566151f6b060262401b344b30440104161fd21c0,0x350e01102b1b1261661f6c0e0602f6724010e0f9921040b30e61030e2b102606050600602400336e1b34b346604640346fd2190645056fd21d35306701102b10,0x2070e45030e2b102037077b60b20e120e3b34040070e2b6030e2b2027077060e5220030e2b102605060b34b346e1054460b40550322001102b130556b2454b14,0x5e16556b1b1544566556b2060e559003f650e2b1020030606650e060e01e551e265562b1b1251e06166151b2b344b304400550250201100b1b126e2b2070e550,0x220e2b1027077b200700b40e23b10e0b30707740b20b344b3044005500b15301102b1026e1556b2060e45030e2b1026050244245e32e1545466556fd21a0b90,0x20e150e1200b306066504003606e0004b3060e340e060e3530e0a0e2b1010e020e3b350040e040e2f63030e3d4fd2010022d10d1f330e040e05030e6b102003,0x7e0050f6a0b34b346104400110355301102b10e010b200b344b30440104161fa003553601e102b100611616110e144358535595565e0656fd21f5e2385e0933,0x5fd2203fd2215fa15355954345b455355955383f82535fa25fd224505e365fd225fd22655be5e0bebe53e1013e0f05353b43e4fd2273f4863e1fd0763f360466,0x35356363e06f49fd0776b45653535f056fd22b6fd22c6353502c5c5f37b5b455b435533f82f0536e0fd22ef376f01f01fd22ffb866446635356fd2256e0fd079,0x6fd22e6e1cb6b46be5656f233535f4af3836f8263f6e6f6fb563fd236595f7038f37c6b455b43fd238595fa3383f82f05366b6b60c2b5b5fd21ffd226b6b6f49,0xfd023f3766f4bc2c2f72f4c35536e055b435533fd23d636c6446e2f4bfb96f73fba155115535853559be5f825565e2353e05be35853559b45fd240fd241fd242,0x5fa4525e032253559fd2445565e0be5be5e135853559353f74b4535595538565f7555355955383f76535b42255be5e3be023e663f82fd2483fd24933fd07cf4a,0xf733df353fd07db43be3fd2403e7bc3fd24a3311d3d33535fd22ff72f826f056f3df3db45b4535353fd24a3f4dbcf4d3e463fd24c353b43e4d00233f38fba3fd,0x803e0f4e3fd24e595fa538f0566f82b455b43f77595f7838f4dd03311bcbcbabaf36f05fb8f4cf00f00fd241fd081baba3f4d3f4efa6c2b3b3fd253b04e1c2b,0xfd082c2fd21fc2b0b6b62e111b371b31441b351b3151344121244fd083fd2201711441215152144b37b32f01fd22172b0b0242b4b5244224b35b32522523211,0x2445211b377b3b5442b355b3355331134e1c2fa177445e11104fd25545b424fd2564323442011513141e0bf5515fd024552fd257cbb35b45fd258fd259cbe0fa,0x277b34b37f79b8b44b34fd25bcbcb55b8b3cb4b35b8b0773535fa7b83b8f1a131b8fd0385e1fbb5f01553553bf1135cb005e0c2c25fd026cb25cbb4fd260b445,0x22b37b34fb9fd22472b342b42b4422fd2612fa8b35b345225232112e17224bf11b3131142b45b3f792c25b4]) c l6 n6
 have l7_3:=lSF2 rd7_3 775 rx6 (dH rP 1500 35 [0x4e2661122fb9b044cbfd225cbfd26311cbf7ab3cbb4b3b0f50f51b0b0c2b05b4b32755b44b8fd261b0b0c2b4b4b32fd267c2b3fd268c2b3b0cbb0c2b0b0c2b6b,0x62e0fd257fd2602fa800c2fd226c2faafabc2c2f7bf7cfac559545e0b45e4445e0115fd26e55be55fd263faa11515511511451c0fd25b5e00014411fab51e0fa,0xd1fd270155b0545e0b45b85e2445e0115b455f7af7b4bffd27152bf2fa72b0fd272f505b4fad11fd086511fd273f7cb45bf2325b4123b82f511fd2741575b0fd,0x871e0ca1fac15e1fd088556564543e15fd08935b34311bf25b82b33bfb33446b35bfb3413e12b832003e11136336b26e1b36b36e3454b35b353e05423e06fd2,0x751316fd03833b362b32446b352b345232112e26e0226232e0632626373365263b6663116731613ba164454e1595b45b55e0b471157575b445464541414b04b0,0xb0fd27745e1b4115b45b4571157575fd2781fae1fd27ab6fd27bb6b633fafb64e1b6e3fd277b6b6fb0b6f7db6b6f7eb62e1114e0544b344355b3bf1132b8524e,0x55b4454b0fb05e1b4115b45b454e0544b45e211fd2805fd2815fd2825446595e095117575764541414b04b0b0f7d471157575fb21f7f117001e4f7e88118151,0xe0f521b371b31441b351b3115c0113441212449944121151214499b37b322428b5244224b35b3225325221124411b377b3b5442b355b33552311344994499445,0x5113fd2784f534dffb25b4f5224f8043234423fae1fd080f7f56565b45e045b45e0b557575757de5566556fd2886fd0296fd2896fd28afb3f8165e1de5de5de5,0xde575757575fd28dfb4fd28ffb55e1fd08a55de5de434fd292fd2935e1b3453311bf25b820033b33b3bf1134843fd08bb353c1b33b4bf3fd08c33143e12b8323,0xfd29499b2b299b37b37fd295b88434fd02bfd02bb35b35e02435fd296b83131552299b37b32242828422fd2972b35b322fd08d2534522112e2fd288331131311,0xfd289c52852fd2952b65866fd28a66fd292644112266446e333fd298fd29966b665832fd29a558fb3b5b8fd297b66f54b6832fd29cb6fd29db6b63b6fd29e366,0xb6b6f81b6b6fd293b6e02e0b6b6200b6b6fbcfd2a0fd28d32fd2a15223fd29626fd2a2fd2985defb4d3511fd2a3fbc3232fd28f3b82fd2991fd2a415fbd56fd0,0x8efb5bc1fd294fd2a04e25544b3454e03311fd08f535b33311bf25b82443313b31b41b331fd2a644141431b31b3331e0318113144212121448877b38b47b37b8,0xfd2a7b6b64424b54fd090b8b35b353e053211313144b37b3244887224b54e0b352b325232112442fd091231131331131e20013b33b3bf00332c0c0b325c1bf2b,0x3b423232211441e1fd092fd227b31b371e2414b31b3531151b81e1c0141131b333c1bf3b3b422b35bfb33e31100332211311b8b371b31441b351b3151341e121,0x1fd093f481e12131e131fd2aa331121321e0fd076c95b431bf125b431bf1fd2ab131b2bf1133fd2ac313131fd2ad321133bf003322f1abf3313c0341b8314334,0xe0331e344131ca11fd094f361e0caba1e1b811fd2aefd09522fd2af24400fd095f492fd0952fd2b02b622112442f0e344fd2b1fd077b454e0544b3443553bf11,0xb32b852005544b0fd2b055112e0fd2b2454]) c l6 n6
 have l7_4:=lSF2 rd7_4 775 rx6 (dH rP 1196 104 [0xc1fd077fd08e11344fd2b400fd096fd22bb37b32b02242c0b5244224b35b3225322121e044b327b3b5442b325b3325221124400fd097fd22c4411fd2b5c544b8,0x2b8b8b52b4b82c5200c5f37fbe2b62e40fbe22b32e255f015f01454fd2b7fbe2e33553311bf25b34fd098c5fd2b8b62235fd09922b32bfb33442b32bfb33232e,0x4112e0c0003e0211322112fd09a244fd09afd22efd2b726211442b8fd2b9b8e022b8f01fd09b252fd2bbfd2bcb0fd09c2fd2be32fd2bf2f012fb92fd2c02393,0xfd09df01fd2c12fd2c2fd09dc52fd2c332fd2c4253c5fd2c5fd2c6fd2c72600fd09efd22f21e021fd2c8441e22c0411441e000fd09ffb81fd03121e021e1fd03,0x1fd2c21f0e4fd2c9344fd2cacbfd263b453fd2cbb224c2f7ab45fd0a024e0544b3443553bf1132cb5b34455cb4545e1cb115cb5cb54e0544cb5e211fd2cc5b85,0xcb54465fd0a15e0f235117575764541414b04b8471157575fbf1b814fd2ce1fa9cbfd0a27344fd2cffd2d03fd2d14fd2d2fd0a37fd2d3324fd2d424fa9cbdffb,0xffd2d5b8324fb700fb7f4a1bf4f504fd2984e0fd2d6fd2d74e0144fd2d8fd2d91bf44fd2d01b81fd2da4fd2db4414fd2dc1121b841121c01fd07100fd071f381,0xf511fd2991e7fd2ddb317fd2de11b3b41441b351b3151344112c011244f55f6ecc11fd033141411cc11fd033fd2d111612fd2dc112fd2dd11f55fd2df1ccf551,0x4411fd2e01cc161fd2e112fd03812fd2dccc4464e0ccf556cc6f6f2b8cc2cc4b0464642b04b8b04cc6ccfd2cb2b8cc226b82b5b5b4b8fd2b5c277c27fd2e3b87,0xb8fd2e4b8fd2e5b8b8b5fd2e6c20fd2e7f70fa6fd267fd27afd29cfd2aef08b8b8ceb8b8fd2e8b57b577b47e04787e08fd2e97fd2ea7b57b57c277c27cefd27b,0xfd29afd29d7fd2aacef08f08fd2b5b8b5ce7e1c27c27c27c277fd2eb7fd2ec7b87fd2edfd2eeb8b8fd2ef75c25b30fd268c225e1fd0a655c25c24245e0c23553,0x311bfb34c22fd2e35b853fd238b5fd2f1b6b627353b8b5f70fa3b6f54fd29efd2e4fd0a7c0132e0141fd2e5313b842c0fd0a8fb1c2c01b80033b33b3bf33242c,0x3c0432fd07c244b353c1b33b4bffd2f23e623c0c041e0b831b82fd2b9b8b844fd0a92fd2f32b62e244fd0a9f4b2fd027117557b855fd2f4c2fd0aab6b63fd2f,0x6b837353fd0abb0fd2f8b8fd2f9c2faa75b451fd2f2c011fd2fa0fab221cb75b45b222f7b733fd2fbb8393fd08b3c0fd2fcf7efb1c2b8fd2fdfd2fefd2eb3311,0x3b5fd2ff221fd300c017313b0c013fd301b83fd2ec353fb1b5c0fd302b8fd303b6736b0f54fd2d3fd2ed5fd304b522fd2ee31324c0c02fb1c21b8b821e0b8114,0xc01c01d300d3f721f7c1fbc1e0441e0fd2d5fd2efbcb81fd305b52e111b8fd3061fd2dbfd2e8fd07321b81e34141e0fd07300fd073f4c1fd03a1fac1fd2a01e1,0xf421fd03afd2fe14e25544b3454b0fd2f3445511223553311bf25b3244fd0acfd23db31b374414141e02b31b35311544121e02c011214fd30734f0e5b4fb9f01,0x24fd30843fd0adfb9fd309fd2c64e02c04e014400fd0aef731fd03d4e02fc044221fd03dfd30912121fd2c811241e100fd0affba]) c l6 n6
 have l7_5:=lSF2 rd7_5 775 rx6 (dH rP 1783 19 [0xb3646e0006655b353435b34311326b825e16fd0b0fd2bc6e0fd30bfd08955be5e3fd30b5e03535535bf5583bf5fd30cb45fd30dfd30eb371b31441b351b315b3,0x31e02121199171e0515212299b37b3272242b0fd30f2fd310462b35b3252253b3522112e2b377b3b844fd311b353b335b32311355b2b2997766fd30cf565e1b8,0xfd312dfc96fd3135b4fd30d25fd314bf32f3dfd0b22b8fd3161155b432bf2fd080c97557151fd317f00fd0b3fd30ed612fd312b3747e000de833b3554b345331,0x132b8b82553e1fd2c9fd2f8113313b31b331e24143313b31b333131b331e0221218d78877b37b37fd2bfb8fd3194b8455b35b353e05b323e0b8f1a131b8fd31b,0x3322b37b328872f1bfd26e24fd31c42fd2f9b35b3252b35232112e1322fd0b51fd086311fd31ef3d1fd31f137353fd0b6ca1f0001015e01b40e01015e0010e02,0x2511511b42121215e02e0fd3215e02e25bf2e35c1bf22511dffd240df2fd322dffad22fd0b7211fd30ddfb32b32b4bfbf2232e0112211b311b3b31e0b41211f0,0xfd241f001fd3231e3fd30ef00ca122ba1e12fd32411dffd242b37b3272dffd270242b0c02c0411b352c1b32bf52e153252212b31e35e01fd0b811c04141b051,0x3181151921e021b327b3c0442b32bfb33252e01b4b3221e1fd080fa4721152522112fd3242e052525b4fd32855ce2e152e05e12e25b4fd328455fd0b9b374277,0xf01fd24455b3524355331132b4b345577fd2abfd0bab8b8fd321f01f01fd0b9f01ce452fd0bbfd3295b42f002bf7522df221ca252515bf2232215b371b3144,0x1b351b315131e02b3211f00f74171e057112b3747e000c2f7522b355435533113b34b525e12e111f3df7617b31b371e241415b31b35221531151121212b3b3fd,0x32a7c178b3b433b355b3114583834132b8b827700883113e0fd2cefd2fcfd32cfd32d228877b37b37fd2c1b8fd32e4b84b35b353e05123b83b83b89131b833b3,0x27fd08622b3b4244fd330b352b315232112e288722fd2fd2322001e13e013131f0911003bf3e0fd32cf523e0fd2d0fd309f1a3f1a3bf33223393e0b83e4bafd0,0x86f3dfd333ba73fc1d6f0013fd336bafc2ba553311bacabae0fd32d11fd2c2fd2fed6bad6baca11b8ba311514135b43b53e0b431132532fd0bd1513151e221fd,0x2ff13553311325fd0bd2311325322121e1344fd3391133bfb3bf11b32b8321133fd0bd5331e13323b33b32242b0c02c0411b35b32322332322121e2b323b3344,0x2b323b3323221121e13311321e455fd33c45411331135b3bfb311bf25b82fd33dfd33e118872b37b321124c042b8b35b322325322112e0121291e188b37b3272,0x24c0411b35b322fd0be2532232121e2322fd0b7fd33d2232e11133221122321e1911ba1e0fd33e11ba121e251e0211baba11b36b36006633b355b3365c011434,0x1326b82fd0bf61551336fd3022299b37b37fd2c4b8fd3404b84fd0c0b8b35b35e021353e0131332299b37b322924fd34142fd303b35b322fd0c12531ba252211,0x2e2fd086d3fc1fd333fd3423d6bcba4e0383e083446311327323663b0b0447b0311327fd0c22344631132632141424b042121b3fd3437fd34478b3b422b355b3,0x3453311324b5237370088fd03477fd0343b6b6332232fd2d2f54237fd345738fd03477fd0343b6b6332232fd2d2f542e1383e08322327323b6b63322327fd034,0x232232b632e4552e0fd346454332e3353b3311bf25b32113313b31b33141431b31b3331311311212121b32bfb33442b32bfb33132e11220033233232e28b82e2,0xb8fd347b82236565545e0b45b55e0b475757575d75566556fd2ac6fd0c36fd2c56b865e1d75d75d75b8575757575fd348b8b8fd349b36b36006655b355b33524,0x31132634fd0c46556b8]) c l6 n6
 have l7_6:=lSF2 rd7_6 775 rx6 (dH rP 1320 58 [0x55fd0c5544fd34b55352b3bf113283b35e1d75e1b83fd3486fd34c5d7fd34d32fd34e53bcfd349fd34f10033b33b3bf3e24fd350436fd0483b353c1b33b4bf35,0xfd0c63e0123e328313b83fd34f363659f0f393e093e2b839fd0c6556355336fd3513fd2c76b86355335fc3fd0c6fd3533fd0c65b853e25353b83fd34fb371b31,0x441b351b315131e0212119951191e1fd0c7115ba115212119151e251fd0c7151ba121251161e0595e092b852fd0c7151615121b815e125b8225ba2b37b37e000,0x8833b355b3245331132b85433b8b85e1fd0c855f565fd3544543e15f565b835b32311bfb35b82113313b31b41b331fd3551e041413b31b333131131e02212100,0x33b33b3bf3e04fd35643fd0c9b35b3bf73213e32b831b8382fd34752e5b8fd34dba17356565b452245b45e0b552272752f1b5566556fd2ad22626fd30425e1f1,0xb22525f1b272252572e2b36b36e0006622b355b33554311324b525e12e655f1b5fd35745422552e1b3553311bf25b321199b31b371414b31b351531151121212,0x100b32b3bf3e0424b32b3bf32312e012e032e0c043244f83fd35ac0324400332332232fd35b2fd35cfd0ca2fd35d223233232e1c0c01132122144fd35e343242,0x2c0232fd2d62fd35ffd3601b3fd3617c17d1b3b422b355b335533413144b5c02c0b3d1b3d100d1fd248b3fd255fd272b33f53fd2a23322f4224fd2d4fd2d7c04,0x2fc011fd3653c02c032fd2d620033b33b3223b3fd3662f84b32fd368223233232e2fd3692e1b3d1fd36ad1b3d1b3fd36bfd36cb33fd36dfd36e332232fd2d4fd,0x2d7c02c0b322b3d13b33fd249b32b33b3d1b32b3fd313b33b32b33b3fd329b3232232fd34c32e0fd37022fd3690fd35bfd3662dfbf2bfb32bf33233bf2bf002f,0x832fd35cfd35f2f84232fd2d82233232e1dfb42e0bf2e20df2c123e0b33b32232fd35a2fd35dfd3602fd368232fd2d92233232e7bf322bf32e0b422003322b82,0xe2114412b4110033131e02fd369112213312100331e02fd370442e0121fd3711e1fd0cbfd24a2fd0cb22fd0b72e1fd372321122fd373221b311fd3741e0544fd,0x375113553bf11b32b8bfb31155f3d5115b8fd372fd374fd0cc511bafd376d33fd0cd1e12121b400331e4211b411fd0cef4d1d61e2fd374ba121b37b3200fd0cf,0xfd24c23b352b325232412e1c0114221221211221fd3711121e40033113122fd3732cab822caba2112e111fd0d0f4e2b82b81bcb41e271f001fd377171e0211fd,0x378fa51ca1e2cafd3361e12fd3791177b47114787e08bc11ca27bc2f0017171fbd1e221fd30517e1f0011ca27f002711fd3422fd34e7221217511b31e0ca1e25,0x5fd37a4541e1223553b311bf25b3bffd3775113f77bcfd37b1ba173511bcfa5f78ba110530b615310610ba1311531513ba1403053002023b6062fd37cfd37d30,0x15e04545e3645455fd0d11152b1b1240fd37e01fd37ffd380cd10fd381]) c l6 n6
 have l7_7:=lSF2 rd7_7 775 rx6 (dH rP 718 101 [0x531513cdfd0d3116fd380fd3816fd382161fd383fd0d4fd38066cc6cc6e146466464f0ecccc2b1b1230e150e0340540fd37cb64310fd37f10fd04b013115cdcd,0xfd38501fd37d070b30e45030e2402083080e3b6030e220208030e2b6030e22020282023e102202e102020e220202202e102021ef8091e05e12e11ef202e107b3,0x80e55020e2b104b10530503cd0404fd37efd385fd38630fd38703fd37efd0d533b33b33e00fd0d603b3b301102d4323e7040433011005302b13231fd3893ba1,0x503cdfd389b1231e151e03ba15ba166b264411226e53300660e1200b60e1306b60e040e32b60e1fd38a10601bd007040e44030e2402073080e3b6030e220207,0x30e2b6030e22020282023e102202e102020e220202202e1020206b3060e52030e2b10450b101ef8091e05e12e11ef202e107407080e54030e2b10403b10060b,0x30e4b9030e24026060e050e123115fd22731513f48ca1f3654e05446611635565566fd38b40f49fd38b0530fd22b30202fd22c3b60f3762fd22efd38cfd22ffd,0x38d301fb854e056446e0b1b1636565f236556e054545e1f23556445e071152b1b12565e14001f21f4afd38efd38ffd390f1910fd203f38fd391151353f19fd03,0x3116f6efd390fd391161fd3926fd393fd0d7fd3906e044646fd04e4cccc2b1b126e0f85f6f66cc6cc6e0340f9afd236540f46f700030f68fd23800500f22fa3f,0xd38cb64fd395f4b310f47f72fd38f1001f32f4cfd04d4554e16622365565656fd3953115fd23df19f1901f73fd396fd38dfba]) c l6 n6
 have l7_8:=lSF2 rd7_8 775 rx6 (dH rP 963 4 [0x5033753f1904403f33fd248fd38efd3960fd397033fd398fd3993fd38efd0d9330c930b3b301102d4323c9fd24933b33b33e2044033011005302b132373e25f,0xd07d3e01fd24afd39c3ba1f4d0530fd24cf19fd39cca2f4e3ca1fd24e5ca1fa51131f7711511f78b3b31131223100110031b330e04400110411401b302b13231,0xe03313e01311331b3300110404013fd39d014114141301b302b13231fd39e31fd39fb13131210113fd39e210fd3a002fd39f24015010010131b3b30012001131,0xe03e0131e321140fd3a101331b330011041022411013fd3a201413e1010b31e0441fd3a3353210fd3a4039313401fd0da01b1210703534013e0010e110113311,0x30103112121213e01e031e3331133113112121213230330011221123fd0db2e3113292232e032e21e0ba1e051e02ba1bacababa1e4bafd0dc1e32e1010332b3b,0x30e0203320202e0322332112e13232b33b30320404023fd3a50242231212e003a10b32e01221010332b3b30e122113232112232b33b3004040202212122010b3,0x12215e11e92e11e391e42e11ef600b10fd3a636b3b3b122362e0003300b3220044005504b15401102b1b306e1446e15e176b1b17725527247424f06f06bb4744,0x545e07575fd0dd171557754545957e0f18f18bb474557575fd0de1715510fd3a71017799494242bb9bbb2b204bb4074bbbb05053530fd3a795501104b1b34723,0x9b120b10fd3a801779b2b32020470b284b2b2050534345501102b1b30773377b2833b1b1778848484b2b285b3b372e044b122344331142427704047b205500b1,0x5301104b1b347fd3a91fd3a9011075400440639fd09600240e420e3530e320409039340b20750574b243b234b2657090493bb0b2074070570bb40bb01bb01030,47888]) c l6 n6
 have l7_9:=lSF2 rd7_9 775 rx6 (dH rP 1042 11 [0x90493bb00840bb05850bb40bb01bb004b240b234b260240204b2fd3aa4773232e00101553785357fd3ab0505fd3acfd3ad07fd0df1017fd3ae33b3b3b122372,0xe0003300b3220044005501b15101102b1b3077117751517e2b257fd3ab75e0b1b1fd3affd3b0fd3acb1e003fd3afba3fd3adb1b1cabafd3b017151e00717ca1e,0x27fd3ae1e12213223b32b320404020232e03e0032010112b3172b3b3221e1b1233112372b32b3204040202e00b135010112b31b42099b3202770404050531317,0x75501102b1b307b13fd3b153e0b273e2b13e213131e03372872232e174242623636bb474212123070b272e032e00202b623b63b60202235277873837e0bb7474,0x77b27fd3b1663636bb474313133070b2773837e00707b6b63b63b6070fd3b2332b401090fd3b31910931fd3b21fd3b3bc7070b30e44030e2b102073080e3b603,0xe2b20b207030e2b6030e2b20b20783083e1033037370b6030e270703303b63b60b20fd3b41913931fd3b41bdbcba0210205f1b5771710571770750106fd3b55,0xf1b57fd3af1713571bdfd3b0d42040b2d12b32b32e00202d423d43fd3b5220101b3b372e032e00404b123b135010102022322b10723232e00b10fd3aab153b13,0x502020b102334fd3b604492f3a273922024547727244ce25272112e25252570407b607090493ce02fd3b74b6fd3b722770224003b5fd3b80b605b60e1b6b6030,0x37b644b6e3fd3b9b6b67b6fd3ba0e12e100200b60e1b60e02b60e1340b60665e1662e1660e1570101570507b60409042fd3b605f3afd3b72277070b30e540022,0xe2b1027080e13b2030308f3a0058778e077f3afd3bb33f3afd3bcf3a77f3afd3bd2e14b223449f3a273932090393402fd3bc0b1b36e004046e1055042240110,0x2b10b3b1b10033003366b3b36622664bbb4b19447bbb140440055025020110b34427799bb95574747b14775b1b15774e07cefd3b94554775577fd3bb711fd0dd,5896718761557]) c l6 n6
 have l7_10:=lSF2 rd7_10 775 rx6 (dH rP 1399 56 [0x6b6fd3bc24fd3befd3bf54547e34e07cefd3ba7759577fd3bd711fd0de5e0759cefd3bf5510fd3c00e0b17b304400550244201102b10b37799f3af3a5522b626,0x24b1740440055032200110244b377b6b6b1b14e133113377b3b3b6b622fd3c102454772b1244b225272112e25252720b1b37fd3c07040402021212e00110220,0xb3220fd3c2022102701102523052001102277223252e1b10023002372b3b322a20b17b30440022021120110220b39227229fd3c1225206201026206406062b10,0x620022025230bd202292e03262bd252a20940da0060306036304031161613ba11ba00bacaba1ba1ba1fd0dc1e1b1b1110e0101ba262070b30e44030e24020730,0x80e3b6030e220207030e2b6030e22020282023e102202e102020e220202202e10202033030e530e2b106030e31e206e2161e42b1b12116100b1b104400550322,0x301102b10b366b1b16eb33446e13366336060e130e060e26130303030e2fd3c30e63030e0a0e0a106300fd0e0fd27530fd0e03e103303b13a0e260300fd0e10b,0x700b106060300b70fd0e000b10b203303b1360b10a07b307080e54020e2b10403b102262e0044002203b153011022b300260e130e3b9060e0b333b3044001101,0x410e14402b13231331311313010010162b366b304400b9b904220011024406b966b9533033030e530e2b102030e31e156566151e42b1b121151b36b36e404045,0x50550022401104b1043e003003b3030e340e530240e0a0e2b1010e020e130e23b3030e340e3d4fd3c300220e033030e140e6b1020300b366b304400110411401,0x102b10061e00e1b36b366116044001104114601e102b1001161e0006100b6fd3c4b6fd3c5f06b64e1b6e0b0f7db6011224b6b0fd277b6b64b0b6e211fd0e3b6f,0x6b6fd3be110fb2057001fd278457571fd0e44fd3c6454020257750f7ffae114e0544b05e211fd3c75fd3c85fd3c96445595e097115757564541414b04b0b0fd,0x3ca471157575fd3cb1fd3cc17e14e07cefd3b945547759577fd3bb711fd0dd55775975cefd3cd557e044bb45547557711fd0dd557e0559f06f0655f06b6b6fd3,0xce4b0f064f06b6b6fd3cff0611fd3d04e1b0b6b0fd3ca4b6e1fd0e311b6fd3cdb6f06b64b64b041414f064b0fd3d111b6fd3d2b6f06b6fd3d311f061e0775757,0x714141e0fd3d1417fd3d44141e0517bb7fd3d51e0597fd3d617e05757474d27fd3d74d2fd3d245457e011fd3d85b959757557744da45547e011fd3d9557e1f06,0xf067975594fd3cb7575fd0e414e2fd3dafd3db4e3fd3d34e0fd3dcfd3dd4e37575fd3d61bb1e2bb17557144141147557bb41e0fd3cc1e0f061bb1e07fd27afd3,0xc5fd3deb64fd3c4fd3dfb67b67fd27bb6e17b673b63b6b644b6e17b6]) c l6 n6
 have l7_11:=lSF2 rd7_11 775 rx6 (dH rP 1257 21 [0x3b6fd3cffd3e000b6b64e1fafb0bbfd3c4b0b020e01124114fd3d0fd3e1fd3e240422411f1844b0b6fd3dff18b6f18b6b6fd3e0f1811fd3e14e0b64b0b0f7d4b,0x4b641414b044f1844b6e211fd0e5b6f18b6fd3bffd3e311b6fd3e4b6f18b6fd3e511f18113fd3d1fd3e64fd3e3fd3e7bbfd3e80170010e01f7e0110e01010e6,0x100b6001010e0120e1b601e00010010e0b9fd3d2fd3e4b214fd3d3fd3e5fd3e9404fd3ea2117141417fd0e64105757e014141e0fd3e311517bb7fd3eb1e0597f,0xd3ec177545457577474d27fd3ed4d2fd3e47e011fd3ee5b9597554455775744da7e011fd3ef557e1f18f187975594fb24e2fd3f0fd3f14e257571fd0e74e2fd3,0xf2fd3f34e3fd3e547575fd3ec1bb1e2bb11441577514417557bb41e0f7f1e2f181bb1e15e03181151fd3d4550301e0511fd3e60e38510fd0da115fd0e6001102,0x1fd3f41fd3f51b377b304401041fd3f61fd0e601140e14402b1b1217818831e1fd3e70150fd3f714fd3f81244fd3f98fd3d5fd3e82fd3eb2fd3fa0fd3f9b1001,0xfd3f44b1fd3fa13fd3d611fd3f50fd3ecfd3f75010051180e110010010e2fd3fb010e010e0fd3fc10e01080080010e310e0110010fd3fb010f520110e010e01,0x10e210e010e41b6b60303e044b6e13b68b63b6b6fd3d7b680b62b607b6fd3ed0e1b6802202b6b22b377b380243400550240201100442778833b2b255004023fd,0x3d80fd3ee002778e1b37b37330484034dabb050524205501104b1043fd3d94fd3fd0fd3ef0e0420021171e004400110355004402e112152172e2040422020235,0x3552011042b34b1b177b1b10440055025520110b344255443fd3da0fd3f2fd3fe4004fd3ff0021773e04e2f534b34d144fd3c64fd3db0424044fd3f30e241024,0xd44113fd3dc4fd3fe4004fd4000020fd3f044534fd0e84454fd3dd550304e1fd3e90e2410402445fd3f1024b1400fd3f04044fd3ff4fd400401b377b3fd3ff02,0x4e004044fd4014fd3f10250e044014e1fd20bf80434e1fd3ea40011fd2880110fd2890750b66e0f85fd28a6e3f8564411226e1fd402fd40366b660705570fb30,0x46fd404b6b6fd4056600b6fd0e9f81b6e1fd0e9b64b61122fd406fd407fd28d750750106fd408fd4025defb45117fd4060202fd28ffd40317156fd0eafb51caf,0xd40700511b200fd2941d6ca1e1001bdfd0eb1e1b1e104400550255201102b10b37e1b1b155fd2950e050e160e1fd409b2b1fd40a0101001b1fd40b1b11fd40cf,0xd40d31f1d0fd2960fd39e0e2fd40e0e5500fd40d0e0a0b10072772e10404220202353552011022b30e0500200fd2970b60020e47030406e14e16633606e17611,0xfd40f40dab6fd410612fd4114fd4120fd4020e140e110e04fd298010e34010e04fd413040e21fd4030e110e01fd2990010107030fd29a04b60e07030e2b6030e,0x22fd4040e040e32f540e0]) c l6 n6
 have l7_12:=lSF2 rd7_12 775 rx6 (dH rP 921 24 [0x70b6fd4040fd29cb63b6b600b67fd29db6b67b6334b630b6bb0e0b60b2fd4050e1bb00fd29e0e02fd3e7126bb0e5fd4060e110e21fbc001fd4122011021001fd,0x4130e51010fd4070e1100100fd2a0010e1105030e010e6fd409025050e1300fd40f00fd4140101fd40a2400110fd4140fd40c02fd40b2401fd3f7fd40d21f2b0,0xfd2a1007b30030e240e0fd4100e3420e3b1010e020e070e13040e0fd4080b30e240e020e2d4fd40e0022fd2a20e15030e040e6b1025050e13fd4110fd2a31b37,0xb37110404010b20101141401102b10e0b2010fd41507b377b304400110144101102b1001f69fd2a41e20e270fd416fbd40851104400110330304402e11131fd2,0xa61e121b1b10440055032230110244b387e0fd2a777b1b1b6b6b1fd4170b10fd41810872272e0040402203b153011042b34101020010e030ef0014fd41842fd4,0x1721ba3e250530e13202b1323e10303e200363413b33b33430440324e004043010320e0404114e01fd4194334e034b30440e11404d4423400114343440e01400,0x5404b142330403003100110031b113100131131e001010e0101fd2aa0110e11010e010e533030e33030e0202020110fd2ac75fd2ad0110e340400b60e32fd095,0xfd095fd38b0e1fd2ae04004040e44fd2af0bb0e0b60e540e24b60e140e22b60e2c100110e4100110e510101600220e220e5220e12026006b30e420e3240e0a0,0xe22040440fd2b4007b30e420e3420e320472002204042202023535010142b34c8c84c8c8200c52e2b6b61124220c50b3bb340b2207b30b65722fd09a2e0c8c82,0x2661144c8c82c8c822c8172207c5070fd41b7b5fd2b5044005bb040400404bb30b6bb4b062b62b6e1220e1221124220530075fd2b8b6626e12e062e36611446e,0x22690050e120e120e020e02]) c l6 n6
 have l7_13:=lSF2 rd7_13 775 rx6 (dH rP 1633 36 [0x730530e02030e220e13020fd02eb2bbfd02e4224bbb2bbb22112442242fd2b9242fd02efd37cfd02efd38c2112e24242414142422112e3121fd2c0007b30e220,0xe3210e3204020730fd09d0e15030e61020e22fd41d70fd2c10e130e0b20e22101010fd2c20fd0ec0eafd41d0e0107b30fd2c30e220e31020e2204fd2c40e050e,0x160e257075fd2c5b377b304400220244001104220fd2c62e20bb30fd2c70e55030e22020e37306302e1011001102e10110011001fd2c8101fd032fd37dfd032f,0xd38d0110e31010e21010e21104e56445655671167675446676e00fbf0670010764fd41e7417141417fd41f4575714141e1512b1b121e05fd420114415e11441e,0x512b1b1215151151e077245427522424b22fd42142b12112e052e144b92525244b92b12112e0b9552e0524fbf4e22fd0ed4e1027521fd0ee4e22fd4224e2257,0x2fd420121e22141fd42310e1fd424b21e04414422b21fd2ce11711310b20101fd08e01001fd42314010fd4250700fd4261f9bfa9fd42831171fd40f1fd429110,0x201e0311501c41051fd41f0fd42afd42b0101b71011fd42c0e07401fd425160b377b304401041fd42d1fd41f0144160414402b1001fd20efd2cf1e000160fd42,0xefd42f01b211fd42a0fd420b100fd42efd43010fd2d00fd0f00e5110e2100fd42b0e21010e21fd42f0e01fd4311651e000fd2d11ccfd0d3ccfd0331414110041,0xfd426fd42c4141e02e16e01e5442261e150e01fd08b010061b36b3616116104040e010141416160414402b10e116611310cc66cc14414114112e161e000374b2,0x27344732fd432b22244110202e0fd2d22373702e002b2fd421623b63b60e0b2fd0f1202e000b377b320242400220044301102402d2fd20ffd2d32e0b6b62e30f,0xd40c501004fd433545fd434fd435b24466440104e024fd2d442d4f8c2b344fd41e04040424044fd4222d4d42344fd433010104c040142004f6afa9234474fd41,0x141420204e034450e04b7401420e0424024fd0ed004b21344fd40c273fd43432b377b32024e004044fd4374fd0ed03553b104e1011440e14f9cfd2d541fd0552,0xaf1724e0fd4124e01202404e20404fd43012aa201102a10fd43840fd2d80fd439102fd43a0e0fd43b0e54fd2d600fd438f8c010e1fd43c0040e140fd43dfd43e,0x10e04fd43f0e0420fd4400f8c0e2fd4410fd4420e142404fd2d7404f8cfd37ef8cfd38e01104e104040e24404401104e104e00414fd0584010fd2d8040e2fd,0x43c0e44010e24fd4440e24204fd43d400fd4450124001fd43e0fd446200400fd44740e040440fd2da00fd439f17010e040e1400fd43f0e5fd4440040e1fd445f,0xd44600100af17fd448fd449f170fd43f4e0004e0fd44a0fd44bfd44cfd44dfd44e0a4e0004e00f3404fd2db404f17fd37ff17fd38f01e00fd0550040400440fd,0x41340404041004040040040fd4311e001e1044004401e32044004fd2dc404fd036fd380fd036fd3900220e34040404042fd0580040400204002201240202010e,0x10e22021e1011001101e1011001fd2dd101fd037fd381fd037fd3910e21010101e071fd2de11cc1e0044001103553cc0414402e001621e1cc1cc61e1211f551,0xfd2df1e04414114fd44f66fd3922e11161e1616116166cc6cc61e04141e14141e02e316161e22fd2e11ccfd450ccfd392fd382fd39314141e141fd451fd45241,0x41e22e3f9dfd2e3b57b9fd4535b55b33b6b6fd2e40e0101b30fd2e57b5011001fc47c2aab5c84fd454fd2e60b50b3fd453340b12f9efd2e7fd3de070b35740b6,0xfd4550fd2e81001fd0561fd2e9700fd2ea17]) c l6 n6
 have l7_14:=lSF2 rd7_14 775 rx6 (dH rP 1027 30 [0xfd2eb353113070fd456fd2ecb67b5b372b5fd2ed7852fd2ee7b5011001cefc47c27b5b371b5fd2efd611b6b630e410110f3c5b95fd4570011001b905037540f3,0x5fd2f1fd458010fd012001909090e4fd4590e0900b1050e1fd45ab9f3c5b95fd45b00110015fd45c151fd3f9fd45abd110100110e173050340b60040fd45d100,0xfd05710030e3300b103030030e11fd41813fd45e321bd1ba07030e05030e64fce0fb10fd3e20e520053010140e0101fd457340e0110131001100132131121131,0x331e1b2e14e1fd0a92fd0a9fd3952e1b6b6112011b6b2b6b244b62b6b6224422112011f130fd2fb007b30e7b9010e24020020070e130e21fd4600e140e42fd2f,0xc0e1b2fd46107030e15fd45900380e4fd0f30e0b701f2e0fb10fd3e60e520e0fd463fd4640270e130e120e0f140fd2fd0e0fd3e80e05313fd0f4fd430b1b1fd4,0x5abab2101fd463b1001fd4310e411010fd2fe0fd0f50e4fd461010e1fd4640e01e0403113b33b33131104102241101013010330e0101e1441050340f6bfd2ff1,0x140b377b3044001103b90e011014411f9ffd3001e20011070313401070b30e61030e2402fd3010fd3a30b600fd0f40020e050e21fd4650fd3020e1220e420e15,0x200f150fd303020e0b60e120e020073060340750705fd21afd3040407030e05030e64f5c0fb10fd3e90e520053010140e0101fd45b3407bc070bcfd3050405,0xfd45e050fd418104100fd3f903fd45c34010010fd4550f170e4fd4580fd45d00a0e3400fd4670040440fd306010e040e2fd0f60e01e004400110355304402202,0x71e1221fd3081b37b371104040102010114140440220e020117131e051305100110e0fd0adfd469010202fd46a011010e2fd3090fd0f70e6fd46a0e210e1b366,0xb30440011041140440220061e001020026232b1022025230b220e062620202bd226007347434fd46b40fd46c0fd03e0e2fd46d0fd46e0e14e104404e10414400,0x4fc0404fd03efd385fd03efd396011004040e211010011080010e3100110e710101400440e1fd46fb207b1fd470040100107030e1100380e6fd46f027080e130,0xe1fd42300fd47101042fd470210100]) c l6 n6
 have l7_15:=lSF2 rd7_15 775 rx6 (dH rP 1592 65 [0x11ba10fd471100b370fd32a1001042a210fd4720e5220e0b1a00f5f0fd32c0e130e0b20e21e200fd473b2ba1e5b1b11b2fd32d1ba1e0010b2fd461887737370e,0x1013e05120e05020bd0bd0bdb7101bdfd0dc00272301101523052020121fd0dc0e08872fd3fb80028230e02b702bdba5500bae41fd4711e0001e12bdba25530,0x350c400c455c40101353535153e05fd0a23c45c45011025fd4742fd475fd476500110e4100110e51010105030e11100380e4fd4770250e2fd4290010e050fd47,0x83e11331130101003010e0310103112121215e1353501013232e0550502fd479fd47a05b71015fd47b33252301102505200110225e2258223225225535350101,0x3512e00202e0fd47cfd47d05b71015fd0eb00252301101523250110e055c450202e00f2f303e10fd475f1a30fd47e03302fd3ac320fd3f5030e3b70b700fd42a,0xfd42b02fd46a0c92003302fd4793200b70b700fd47c022b7fd0dcfd086fd47f31170e0101311501050201e0fd0dc0017130110151305101100d6fd480ba11bd1,0xe100ba11bdf3b11bd02b71021fd4811ba1e2fd4821ba1fd4831f3b2b7fd0dbba11f6dbae2fd476d6baf3bfd4842fd3adba2ba1fd4141f3b1fd47812fd41d1fd4,0x63fd4641baf3b112fd47aba22fd47df3b2070b30e44030e2402073080e38030e220207030e28030e22020282023e102202e102020e220202202e102021ba5100,0xba1baca1e1001bafd0dc1e12207b30fd32e0e52010e2b104b100b207b307080e54020e2b1040300b100b207b30f300fd3300e5b9010e240200fd3f80e1232332,0x21132113232303211fd479b12ba3fd47a215151e00ba15ba5bae01e5bafd47b1e52e38288b37b3772040402022502122309a1012e01201b377b3044001101e10,0x1102200fd3331e0001100fc11b37b371bd1104040e0101e4ba1e0ba01e00220e0201fd485fd336fd0f8fd0f8cabafd487fd481fd4851e1ba1ba12fc21fd0f8d6,0x1e722bae111001ba1bafd0f91e122512011fd48211040303323323b33b3304040202322120320101120132332e1040402023e22010112b31ef9091e05e12e11e,0xf202e1113233220022302e31122321e251e0211ba1baba1e1baca221172e2040402023b135010112b3106406001042621007b30fd3400e51020e2b104b10070b,0x30e41030e2402f430fd3410e0b60e123e141141e0441312e13133131e131e022110e43030e220e02023020e0207bc070bcfd34213503773422434432e0112244,0x282373702e002d2fd4883b63062e002202202772e045427522424d22fd48842e072112e052e07724742e0762272d2fd4882112e062e2626e023636264242662e,0x132e1664642e06fd489121212300b300fd3430730e0303077fd3447e00243400550344301102442b6b6fd432fd4040303e0b6b6fd432fd4040077fd345770770,0x3b6b63022027b220e070e2b6030e2b2020e03b60b2070770e03030e23030e02020e130020e3300330e1fd48a00200330e22fd0f10022b68620b60b2b62b623b6,0x3b6220202e032e20b6fd48b202e13110440011033030110220231e02106042360]) c l6 n6
 have l7_16:=lSF2 rd7_16 775 rx6 (dH rP 1626 106 [0xb377b3044002202e50110225232e0828e1273289b2826a2ec5232e432233233062fd48902fd48b293620202322303202e132e0323773fd0fa66fd48c25523522,0x322336362583283e222325523553322325232e132238fd48dfd0fa8b2bbbbb22e98bb8b222fd3472ef11057001fd348756fd48e5d715b3375ca1fd349063060e,0x55030e2b10250e0b10e164060b2116161b26b25656e2b1b1155112211b1b1155b1b1660e166040455c8c80550455401104b134064060b210e024002204b2fd48,0xf43663b1b1055035200b2202b1306e1556b2b1b1fd490b26b266b2b2d42040b2fd34c2d42b3d4b3fd48e220202e032e20d4b71012e0352b123b13504042232e0,0xb1b71012e1020223b377b3044002202110b10121101220fd34d22fd0fbb22e0ba2e2fd34e2bc785b1bcb1b33fd49112fd491230620022025232b100fd34f2d6,0xcaa2b2b2002bdfd0eb2211230202e0b10fd49255b153b1350b10fd48f3232e0b15b1b10b1b7202b1fd4935b10b1023329230620022025202b12e00925959a2b2,0x1b2112fd492fd49312121212e0321221070b30e5500110e3a00b10044f310fd3500030e1d400b255b153b1350b10fd4903b13b15b1b25b1b1fd492b1fd4935b1,0xb1053e4030e1603e0053fc303f0f3e223e1d62b13260600630030e360e5520e1b1020fd494030e559003f090e1b1a002fd0e1fd1d50fd3510030e1d40e1b20f,0x8f303e1033005fc330fd4953b13bd05030e6b10bd033005303b1350f0ff0f0b7b10bdfd0eb0b105117151e0044001103550501e102e001521e151551121191e6,0xba55ba2e173b3713ba14b2042002130403030e1770404c8c80550344301104b1b140da40da0250da40da01bb0011044001103303011002e031fd3551e1070b30,0xe5110030e3b10044fd3560fd3fd0e0d400b240b333b3022022011032b23d4232232e13e104402201100220323223220e16604045505504554011024421104400,0x11005530110220271e15210020404f8303044032330e322023fd35c02423e10101320440122173040420404fd4382fd35f0fd49630403fd438232330e122023f,0x8402e03e1010b32e1b31330e23202e004043e10101032c122042e0104400440f83004040e220e54040440e0b70e6404044004402003e20110044002fd35c202e,0x20110044002202e10b70e020e21010e24040201323323e202023020e2223203fd0e11012040412213e10220e11100440122132330e12232fd35e7d10044004fc,0x4f71fd43a7f713fd49806f24fd43b0fd4995f245fd49a004400407030e05030e7400220f9030fd35f00fd3fe030e72fd43c00220053040420404fd43d200404f,0xd49a320440fd43e200b3fc400fd3610440fd440fd46c003f3cd1fd49d0e0404fd441fd46d0fd49e500fd0fc040400fd442fd46efc4fd43afd365fd496d104d10,0x2fd4a0f71fd4a16fd43b3fd4a20fd4a3fd4a4f24fd4a5fd4a6004fd3ff002fd4a70fd4a0030fd4a4030e62fd43c0223e1022002f84202e2022002202e10e222,0x220202fd4a530403fd43d2323323b33b3302023020e02203b71012e310fd3ff04fd4a63fd43e2b333b30220e111012e03233002e1]) c l6 n6
 have l7_17:=lSF2 rd7_17 775 rx6 (dH rP 790 67 [0x1fd43f0140fd4a1030e2fd4a7030fd05800101e101101e401fd3691013e101e00b701010010010b71e000b30b3e0fd4a8fd4a9fd440fd435fc4fc400d1f71fd,0x36af71f710f71f7103fd387fd4ac3041024d42fd4adfd4a10e0f710e2fd4ae030e3d4fd20100220e0b3fd4af00b200d10d1fd3980e230b30e230e3d4fd3c3002,0x2030e130e0fd4a8fd4af0303e0fd4416b6f3cfd36df24fd386fd399b3fd4b1d1fd387b3fd4b2fd4b3fd4b4f24f240f242f240f24fd4b5fd4b60e1b2b2041024d,0x42fd4b7fd4a70e0fd4b80b30e2f240e020e0b700d4fd40e0022fd4a90e130600fd36e0e0f2430303fd442fd0fc33b33b33e00c903c930e01402d44200b23e00f,0xd4ad030e2fd4b7030e21401c001fd3701013e101101e101010e210101101e43323323e104043020e22203b710120202e113e10440e1110022012e03e020e1225,0x52032020025520404253235352e10101232e41500440e4400440e0b70e120e040405030e05030e544002250e220050e015e02353504042030e02205b71012e03,0x2e013e10440e111032132f252e13e0225032007b307080e54020e2b10103b202e1011001102e10110011001fd3711013e10110e31010e21010e2110110022332,0xe00fd0cb2e611323e100112e3112e002e1112e211212212e11122fd04a11b212fd373212fd04afd389fd04afd39c2e11e1b21b21212112121212e275711b31bd,0xb12b311bd3bdba40137131b35ba1e22ba1bae11e72e1fd37657151b33070b30e44030e21027080e13002002fd377bc71fd4bb5bc5b3351e0bc1b3fd4bb31fd4b,0xc1bcbc2fd378ba171b3571bcfd4874fd379101151e15b3375ca1fd37b73b3513ba1]) c l6 n6
 have l7:=(LNa (LNa (LNa (LNa l7_0 l7_1) (LNa l7_2 l7_3)) (LNa (LNa l7_4 l7_5) (LNa l7_6 (LNa l7_7 l7_8)))) (LNa (LNa (LNa l7_9 l7_10) (LNa l7_11 l7_12)) (LNa (LNa l7_13 l7_14) (LNa l7_15 (LNa l7_16 l7_17)))))
 have n7:1122=rd7.length:=by decide +kernel
 have l8_0:=lSF2 rd8_0 1122 rx7 (dH rP 4977 79 [0x5b45e0b46884554e1511959f1d59969b04595495e211757574e16845481414b04b0b0f2b445454141454571157575f5d1f0d1c8b4b5c8b5b4b0f2db04b0c84c8,0xfce9c89f1ec811f134e0b5b5b04b5e04b5e311b5b5c8c8b544b04b04b04b0b0f5e4142124b024c8424b04b041414c84b0f2e11f14f5ac8c8f15f1611c8113844,0x6b03b4383b4384783483383383113373738448b56984e3344868441414b04b04e06b0384e2381e13b7326a386246b04384141474731e1338636f5b31315b4595,0x95b4594e168445b0594e2591e17b7527a5a725446459549559559511757574e16445441414b04b0b0f5e445945b04141454571e157f5c5759f1f1fd1c71e1cd1,0xe0b4114e111441e1441e091e084e01e021e02144141fd0fe141fd0fee11e2fd0fe2e14e11414144144141124414141414141e22e1121e1c544b02e0c62b42242,0xc6242c5c6c5c62112e0c62e2442b52b524e3b04b0414142442e04e12e1442e092e08221e1224e1242414142422112e311211b1b4b5b5b1b5b52b1b54e1b2244b,0x2b0b1a44b18a9b1aa8b1a1e1ab74e0b544b54b5e04b5e311b5b5b1b5b1b5b54e1b24b0b2f2b41414b244b14e0b04b041414b14b2fcf11fd1c9ab1b1aa11b1113,0x10e07167671e041417fd1ca41e0711f2e011010841417fd1cb4043171011021fcf1417f5f4141e0617bb7f601e06f2f16e1144101914404461f30411411616b,0xb6f8d3010e061161e2511f1401103151011021fd1c9161e03837e26767337474d27f43477d2f5a277272247477fd1d24247387e0f5c3322327a24747e111f316,0xb96bb765656e85e1c8c86454659425526556d82262b1b1266fd1d44b146b1a46446476bb66b96fd1d56f8e16161766776774e07daf8f37874434477fd1d84774,0x7e011f90663837e23377c8c82772377332232b1b12766bb6e1b9b94e06b9f912b92b9442446b9fd1db4b9b946e011f61675b9e06b96b966b9e05b9f152b9b92b,0x96f5bb9b959b9bd22b92b9a26e0bb3040e0d5467671d54e0f5d4e2fd1ddfd1de4e3f164044034f1f44024e1fd1dff9240440b74412024a4e0f93fd1e24e37676,0xf2f1bb1e2bb16776144101a14404421241147667bb4113010e0f0b1e1f0d1e0c81011031fd1c71011021b11bb1e000906f940090e260e2606060e46fd1e40038,0xe26060030606e0060388089040fd08808043880801010b7026a086206300783083e1033037370e2680830e260606030e2707033036360b20f446655b455606f,0xd1e40596e08767676765656e4f9566b546e0b005059045905b446f966706b06076fd1e80e167011076765656559559595955995b49545b4599b057575757b455,0x66c755966b5545b464fd1e96fd06b6fd1ea6f97fd1ecfd1ed655955fd103549b059545fd1039fd1eeb45b45b45b455997fd1ef57597597f6257b7517159725a7,0xa52f45f63f20fd1f400806f640080e260e2b20b2060e55906fb60e26060050606650606e19337676038606fb636737676e0b5664643636e4f650649460b50760,0xe11106b26fd1f70606fd1f86f986700673b4383b43436363783783383383e27373b46843468b5b5347c438743883831313b7328a3882c967638686fb68336fd1,0x43f666fd1fb636c463837c93c97c97383e0fd1fc36fd1fd3863f673fd1ff010e460600c10010e0b706020010606610041010e410e3110e1101010010e460300,0xc10e0f8606060610e030606e00e5f990e0b006060e0b20fd20160e060e0b507f2100b50e36fd203007f9a0e26070e47070e2b2f4600220070707e00b2022c602,0xb50402020402e09c702e08f6802010102e107c5002c62027e102202e10e2ce070e22202202020e220202202e102026e1cb6b26e2b26b260b2f460b1a6e026e84,0x6e1060b2f22046b006b4406b06076f476e10e06f321016f33006e2cbdc6cbdc6e2dc6dc6b1ab1adc62b14b1b46b0cb6fd0246e0fd20b6f696b26b26b2f9bb1b1,0xa66b5b14b1b464cb66fd107cbfd107cbfd107cbb1b1b2cb4ab0b1ab14b2fd107afd20efd20f6f6a6ab1b1668b1ab1869af9cb1b1ae0b7afd108b11b1aa1afd10,0x9b1b5a00207f3400c60e26070e26070e47070e3b1a0b2f9d0070707e00b207ab50ac6040fd0a60a0408790a780c101010b7b1aa07b5007b570b57e107b50b5b1,0xb170e2bbf9e0f3570e2b10b207070e2b1070f6b707b1b1a0b10a6e1a6626b226e1b222602260b2f9d6e046e7064b0460b507606e10110e066060b2f9f002e0b0,0x2b4246e122f102e06e12e3f102e442422b5b5242e242e092e082e01212e66e12e6f6c2efa066b09b069646b5b576fd10b7fd10b6e0f959696f6576767676e094,0x646976766b5b576767676fd06e676e09696fd2196f196fd21a6f6dfd21cfd21d67667fd06e7fd06e7fd06e7fd06e776767676fa0fd21ffd220fd2210400800b5,0x900b40e56c700380e2606060f9460b50e03060660090e240e26060600604e1554685568688711676fd20b7f9e6459549595e095b49b544b459511757574545,0x494e09414145455997fa11159757514149499fa24fd2241fd225100900b500b4008006f64006b50e440e2b20b2040e559006fb60e2606060b05060660e359060,0xe2606009b5b50b4080b459059b40e15990e2b2fd22609b26b090e285906fd1f880e26f690f356059509595e090750575705050e2505057075750b20fd2270400,0xc100100100b40e4fd1e9030e010e0b70b20201011010e010f110f11fd2190e41010e010110e210010400200b500b50020e4fd1ea0f660e3b2f9b0022070f2160,0xb50e0c50c60c6fd21a00b50e26070e24b000b20e14e16b0b2b0466f976fd10d6b21e16b226b2626f10b04cbdc64b06dc6e0f6d611dc6b26dc6b444b46464b041,0x414b24b24b04e0b0f48116f366b26649469f49fd22b1b2fd22c11b0441b0b2b5b000b500b500b4002007f34006b50e46070e24040e4fd1ec0fd1fb0e3b1a002f,0x6c0b50b0b50b50b5fd21c0e2b00b00e3b2b00b20e1b5e00b4020b4b5f370b5b5b40e2fd22e909fd22f0e1b2b0b0b5b0b500fd0820fd08200f96fd1ed0f07f980,0x202002b2f220b2f9f20b5e00b5e3fd21d0b5b50b5e10fd0820fd0820e2b20b20fb8f230f4ab2b2f380b2f6e0f6ffd236010e5800f7000f86008007fd1ef0038,0xe2fd20f020030700760770e0b000fd238007fa100f480e1fa300b00010e0b20f4b60e1f721131e235531e101f3e1e001161f4c26f6b231e061661661b51161f,0xd23d1504041fb801016010e011f731b2110116fba1e10f3e1716014b0410f3e0110e01e0b21fd2401131e237731e12f6a7231e07177171f230160fd241100c10,0xfd24200900f86006f86006b50e610e0b20fa4010e559003fd1fc0e26020030606e000590060e0607733277202267fd24407f74622377332232a723738776767,0xe0047b007f75477f36f4a0707e001106e0b276e05525526659566fd1fdb22262b1b1206f766b1a0b1a66fd2485656e6b56e1fd249556b20459059406076b26e1,0x6fd24a1016f4d7630876fd24c36870f4e6776074b0470fd24e07707701106677332772377f62773832232b1b1237387e3b2b2766b220266fa526260f776e0f7,0x86e0b5064b0460fa6076066011067b9b95525526556bd22626a25b95b96e3556f386e0b2040e4f450300200fd25300f8600200f1a0e020e0af9c00220030d50d,0x5fa00760d50fd2240e1b000fd2540e1f49fd22b0e2fd25500b00e16700fd2410e010b20011b21e2b2f63b2f671e12b1b1201f3e1e001161fd256b21e0d01d0fd,0x21f61171b2010b2f6e0404010171160b201e00e1c100200a00207060e66070e01010e4f20030e3b1a00220030f0b0f0bfd220fd22500b2fd22c0e2b210116fd2,0x571e10f3e1716014b0410f3e01101617110011bc1e2f44fd1f4fc5fd1ffb21d61e22aa2bc1e0bc1bcfd2211bc1fd22711010f6ffd23611f721010b289898b098,0x9beb5e089898989befd258fd259be8998f79fd25bf82f82fa7f4ffd25efd25f8be99be8befd260befd07dbefd261befa889898989fd263f7af50f5154464e05b,0xeb0d95be5e0fd25851175757b4b0b45b04b44b4b464541414b04b0b0fd26745beb05e1b4115b45b45584959481f024b01fd2684c0b0faa4b0b0fab4b07115757,0x5f7b1f7c15b0e0b4e05b0b0585959585c1facf025c0fd26ef0a5f26fadfd2705fd271fd272fd27357575b0b05be5e0fd25957575757b4b45b0b4b0b47557fd27,0x4b0fd087b0fd275b0fd276fd277fd278b05be5e0faeb45fd27ab4be5b4be5b45fd27b75757575faffb0f7df7e3b4383b438363678b0383e083e27376893b46fd,0x280386b4388383f02383fd281386fd282386fb2fd0896766b08683836fd08b3f7f6f526366337fd0893fd0897fd08973e26363f533f805494694e0595e095b49,0xb5494b4599fd28851195959b44546b0859484881414b04b0b0fd28945e2b49be494b45fd28a9fb3b4115b45b455998f81115985851f02491fd28d4c09fb4499f,0xd28f49fb51fd29115b4599fd2925959b4b56885b45fd293595b4599599f025c09fd294599fd295599fd29656956959b0595e0959595959de55668596b08fd297,0x6fd08e6fd2986fd299fd29af5465e1de5de5de5de585858585fd29cfd29dfd29efbc4b438483b44894b47fd2a0487b4388481fd2a1481f02488fd2a2488fd2a3,0x34464e0383e0831133737b047438486b081414b04b0436633113fd08f7fd08f738113fd2a4363631313b41f111b43c1311f111e03f113e0f7931133f113f111c,0xc03b41f0a3c11b4381939181c0c03fbd1fd2a63fd2a71fd2a8fd0761fd274131fd29711b0f021c01c0fd2a91fd2aa13fd2abfd07633113fd076fd2acfd076fd,0x2ad31133fd2ae3fd2af3fd2b0131fd2b164464e06f876e0fd25b611c16b44b04b46f872f8762b04b0464641b0f021c04c04c0c024b0b0fd2b24fd07766fd2b3f,0xd07711c1b0b44b04b4b0fd2b42fd2b5fd0772fbe1166849486926fd2b721c0c021212fd2b84b02fd2b94b02b4c6c6c5b42c6c5b0c5c62e0c5c6c6c5c6fa7c522,0xc62c6c52fd2bafd2bbb52b4fd2bcfd2bd2f26f01b428fd2be929fd2bf82fbd2f022c02fd2c02b0b0f01b0fd275b0f7fb0fd298b0fd2a922b0e0fd2c1fd2bafd2,0xbb2b0f01fd2c2f01fd2c3f0122fd09d2fd2c4f012fd2c522fd2c62fd2c7fd2c82e0fd2c922fd2ca]) c l7 n7
 have l8_1:=lSF2 rd8_1 1122 rx7 (dH rP 4957 50 [0x64b046dc4e06dc6e0f4f611fa96b86dc6b44b04b46dccb4b0b0fd276464b06fd299414b01fd1164b0b0fd2c1b8b04b04b0b0cb66fd2cbcb11fa9cbb8cbfd2ccc,0xbb4b0be4b04b4b0fbfb0fd2cefd2cf116fd2d06b8668494869fd2d1fd2d21b8fd2d311f02b0f024b04c01fd2d4b0fd2d5b8b5b0b5b4b5fd2d6b5fd2d7b5e1b4b,0x5fd2bafd2bbc6c2b4fd2d8fd2d9b8fd271c2b4b88fd2da9b89fd2db8b8fd2a7fd2dcf02c0c0fd2ddfd2deb8b0b0b5e5b0b5e2fd25eb5e5c2b0fd267fd277fd27,0x8c2f52b0fd289fd29af54b0fd2aab0fd2b2c0e0fd2bafd2bbb8b0e0fd2dfc2fd2e0c2fd2e1c2fd2e2c2fb1c2b8c2fd2e3fd2e4fd2e5fd2e6fd2e7fd2e8b8b8fd,0x2e9fd2eab8fd2ebb8fd2ecfd2ed4b46f104b06b44b0b04b4b0fd2ee4b0b0b4486949684c01fd2ef4b01f022b0c664464e06f106e0fd25f611fd0ad2f1062b04b,0x4646414142b04b0e0fd2dffb966fd2f0fb911fd0ad2fd2f1fb92fd2f211626fd2f322fd2f412fd2f51565659be5b49be55b459599f2757575757b455665566f,0xd2f659596b0fd2ab6fd1186fd2c26fd2e065b485b458588b45fd2f7b4be5b45b455b4b4757575759f0a599fd2f85c19fd2f9599fd2fa59fd2fbfd2fcfd2fdfd2,0xfe388f57388b0388fd2ff5893b4b4383fd300383f0a388fd301388fd302373758be3b48be33b4383e2737b4be55faeb435533fd2b3fd11a3fd2c3fd2cbfd2e1f,0xd2f03b4585b4835b43b45b453e25353fd3033fd30451171e05be5e0fd26051175befd305fd11b2752b4be15fd27a17151e3f021b01c01b021fd2e2155fd2f75b,0xe5b4b4be1b45c15c1c125fd306b4be271155819185925721b4b42fd307121fd3082fd3091fc02fd30b1f2657575bebe5be5e0fd261575757575befd30cfc6b45,0x5b47557fd2acfd2b5fd0bbfd0bbfd2c4b8b8fd2f1fd30dfd30e5b05fd271fd30fb05e1b45fd306b4be5b4b4beb4b45f265bef267575757558595859fd310b8b8,0xfd311fd312f0a5fc05c1fd313fd314b4e05f26bef282f26f26b02b0f26fd3155f26be285929582c12fd3162f262f0a2b4b457572e05be5e0fa852272752b4be5,0x5fd27bb47557fd2ad22fd0a02fd2ccfd2e325e1b42252b45f26b4b4be72252572e2373778c43b4383b438383e083e2737fd0a277fd0a2388b08fd3173838f818,0x383fbefd08b3fd2c5fd2cffd2e4fd2f23b47f0a8f0a7b48be38377337fd0a23fd0a27fd0a27388389388fd318388fd31938fd31a383838383fd31bfd31c3fd31,0xdfd31e31161e0393e093191393b49b5191b4399fd31f2932fd0bd1513151e3f02191c01b021fd2e51355331133b4191b43fd32025fd0bd238fd31a1839399253,0x218821212fd321192fd322191b438183b4181b0181f021b47fd323187b4388189182fd324182fd32531171e0383e0831132732fd11e1713181e221fd2e613773,0x311327fd11e2381838f0928322fd326121fd3273b4399f0a3c139b4b5396b03c06fd3283b45f0a3c15b4399388399fd329399fd32a363659dd393e0933933939,0x39fd12055635953fd2a436fd08e3fd2c66fd2e76355335fd1203fd1205fd1205383938f0935353fd32b3fd32c37372e1b4383b428383e0832232732fd0a377fd,0xa3288b08fd32d8fd32e8fd32f28388332232fd2d0fd2e822b47fd3307b4283773322327fd0a32388282fd331282fd332289322388fd33338282e1565659f255,0x95e0959595b895995b49b5595b4599fc1d75566556fd2ae6fd1216fd2c76b866fd33559596b05e1d75d75d75b855b4595b45fd336858588fd3338859599fc2b8,0xb8fd3389fd3399fd33a59599fd33b9fd33c8e03b438383b4388b0388fd33d3b47fd33e387b4388383fd33f383fd340889373778c4383e083e2737f5677f56388,0x33fd2b7fd1223fd2c8b8b8fd2f3377337f563f567b873e28e2fd3413b83fd3422b4599fd3432959b4b5296b0296fd3442b45fd345295b4599292fd346292fd34,0x728856562e0595e095229299529f1b5566556fd2af22626fd2e925e1f1b22525f1b28225285988fd3412e13d53d52e03d53e0fd2632b43d53b42c132d523f1a2,0xd532dff7bfafdf3fb5fd29c32fbdfd348b0fd349f02fd34afd34bfd34cfd34d2c03fd2b022fd0b732fd2d1fd2d2fd2ea2fd2f43fd2fbdf32b4fd34ef0afd34ff,0xadfb4fd350be2c132fd30723f1a2fd310df2283938293fd31b22fd32632fc2322fd351f0b2fc3bc2fd353fd3542fd3512fc3d311d01e0d3d0d0d3d0f7ad311d,0x2b8b82d3b41d01b4d0d0f3d1fb01f531fd29d1e22fd2c91b8fd2eb11f021b01c01b0f3dfd2fcf3dfd303f3d11fd0862b8b82f3db41fc01b4fd355fd356fd31c,0x11fd32b2b8b82fd35781918fd35892fd353fd3542f831fd35a1bcfd35a2f0bf833b42f0b3c12b43fd2a72b03c02fd35b3b42f0a3c12b4382939282fd351d52f8,0x3d03f0b3f0b2e03f0b3e0f5032232b832fd080f7cf7dfd0803fd291fd29e332232b8fd2d3b82fd2f53fd2fdfd080332232b8b8232232b8322fd3512f832fd35c,0xfd35d1b4bcfd35ebcfd35f1bce0b4b51c01b01b01f021b4fd360fd3611f26f00b418fd362919fd36381fd35ad02fc3d5bc11bc1e0bce2f51bc1bc1bcbc2bcbc2,0xf001f7e1f801fbc11fd2b111fd03812fd2ca1fd2ecfd2ed1f00fd2fef00fd304f001fd3081d6d62fd311f002fd31dfd31e11fd327fd32c2fd338fd34222fc31f,0xd35a2fd35cfd35d353535353b5b53b5e03e2535c9556355338559336fd1233fd3646fd3656355335953835c93c95c953b5b53e25353e25353fd3663f840b4383,0x408068308088308383e0803303838089040fd1240804083b50b4340801010b7026a08620e2680830e260606030e2b20b2033036360b20fd3683eacd353b43e10,0x3813103c11313e0fd3693fd36a040463e00fd12503e001102b2323fd36b6e5363604046363e06fd36c060f0eb4565663535011030854434450926bb2cd6fd36d,0x6fd36e63737c6c6c5c6c5fd364c6fd364fd36fb5b455b43553032bb59052bb383cdcd36604046fd370fd36f60fd09c0fd09cc5c501102b2b22fd371fd3726e73,0x6366f0e6e046466fd10d46fd1266fd3706e1464f0eb46be5656fd373663535fd1271162b1b12368544344569fd374fd37536cd63fd3766fd377b563773fd36fc,0x6b455b43fd378595fd37938038fd37a5905afd37b383cdcd366b5e4fd365b5fd365fd0abfd0abb6b604b6b00b6f074fd36cfd0d5fd36f66fd37c0fd0ab0fd0ab,0xb5b501102b1b12fd37dfd37e36636e055b435534346594546383fd37f636c66e64646e0fd37c464f0e66bd11626b22fd380fd3811e391e03e11e2912e11ec41e,0x41ea41e041e8912e11e521e021e281e0b41e04141e041e241e0b51e081e321e021e381e03e11e282e11eff082e1121e138382282e03e12e082b42e582e43883,0x2e042b02fd3822fd383242ea42e042eab5282e582e31212e656565595595e27575b1b1759ad75566556b26b26b2b1b166c7b14b1a645e1d75d75d7b1b1554b1a,0xb145fd0c575757b1b1559aab1b1aab7ad8b11b1c1a1afd384b1883b43838323884348fd385348fd1283884383b53b4323831313b7b18a38383883883e6b18388,0xb2e138833bbb23b2b1b1b238833fd128b23b2b1b1b23e2b183883b13a2292e04242c7242e242292e01212e256562292e05e12e965562efe03eb0404363cdfd38,0x63fd38733fd129fd374fd3800fd12a03353fd388b43be3fd12a3e70233933830230b7131202a323e0bc3fd38933d0d0d3d0d3fd366d0fd3663737b21b21fd371,0xfd37dcd6cd61fd0b51fd0b5b45b45d3d33535bd11bd2b1b123bd85113115bd93fd3893fd38abcfd38a3e463fd38b353b43e103823203c12323e0d03e50101fd3,0x75fd3810fd12b03e001102b1323e0fd38c3773cd66cdb455b43fd38d595fd38e38131fd38f59151fd39038fd38ad033bce2f84bcf84bcbcfd3681fc51fd36bfd,0xd4fd372fd37e1fd0b61fd0b6e0bcbcbae0bdf291ba11d62aa23fd38a3fd38c0b4590954088040fd12d09040b454095b50901010b702b2a0ab22069509059509,0x5e109505b2590e2850680e26fd3910fd392605050e2505058085850b20fd3931e391e03e11e291b41e292e11ec41e041ea41e041e481e2b51e292e11e521e021,0x12282e14b02422fd394fd395242e242282e01212e237372282e03e12e938832ef8082e456565595595e29595b1ab1a952b1ab1b459d75566556b26b26b2b1b16,0x6fd396b14b1a645e1d75d75d7b1b1554b1ab145fd12e858588b1b1855b5b1ab1b452ab1b1aab7afd108b11b1aa1afd397b1883883884348fd398347fd0c83874,0x3883831313b7b18a37373783783e6b137c977c938833bbb23b2b1b1b2377337c93c9b1b173e2b183883b13a2e092b42256562292e05e12e392e34242fd399242,0xe242e0a2e0b52e01212e665562efa082e23e00831131130904400c9303301102b2323e2fd2193c9f793e4f19353b43e4fd39a3fd39b63e1fd39c66044006f850,0x66011030854434450926bb26e0f85fd25b6e336b56366fd39d6363e06fd39eb45653535f196fd39f6fd3a06fd364c63025bb93bb850204400fd09bfd09b0c5c5,0x1102b2b223737c6fd21ac6fd09bfa7c6c6c5fd364c5c6fd3a1b5b455b435533fd12ff1936e0fd3a2fd3a16fd3a3fd3a46e14e066fd39146f85466fa91162b1b,0x123685443445696e1f6d6f85f4f6e336b56366fd3a56f856e0fd1306fd3a26e1b46be5656fd3a63535fd3a7fd3a836fd12f63fd3a96fd3aab56038fd3ab5905a,0xfd3ac383773fd3a1c6b455b43fd3ad595fd3ae383fd12ff19366fd365b50b64b04b60fd3920fd0aafd0aa0b5b501102b1b12b5e0fd21cfd21db5fd0aafd25eb5,0xe0fd365b5b5fd0aafd0aab6b6fd39efd0d9fd3a166fd3affd3b0fd3b1434659454638366fd3b2663b56e055b435533fd3b3636c66e044646f85466bd11626b22,0x6e0f85fd25f6e6fd3affd3b4fd3b53304400c9303e00233933830230f1a131202a323fa03c9fd2633e6fd13133b53e163fd12ffd3b63fd3b733fd132fd3a7fd3,0xb4353fd3b8b43be3c93e7bc3fd3b933fd366d0b211b21fd0b2fd0b21d3d3bd11bd2b1b123bd85113115bd9d0fd21fd0fd0b2f7ad0d0d3fd366d3d03737fd3a3f,0xd3b0fd12f6f196b45b4535353fd3b93fd3babcfd3ba3303823203a2323e263fd3bb353b43e4d03301100c9303301102b1323fd2203c9f503e3fd3a8fd3b53e0f,0xd3bc131fd3bd59151fd3be383773f1966fd12fb455b43fd3bf595fd3c038fd3bad033f84bcf4411fd3931fd0b3fd0b31bcbcbad6d61ba11bd2aa2bcfd221bcfd,0xb3f51bce0f84bce1fd39cfd0d7fd3a4fd3b1fd0b3fd0b3baba3fd3ba3fd3bc3e213010e031e931fd3c10181e001131fd3c22fd3c33211310404010113311311,0x313131377331e80191e001191fd3c42fd3c59217915010e031e004041fd3c6010115811511fd3c71fd3c81b21377321e239931e2fd3c91fd3ca01a1e0011fd3c,0xb1fd3cc1e0b5b51b5010e01e0fd3c6110412012421e001011fd3cdfd3ce11fd3cf1121e12121313e2010e01e30101e03fd3d01e10101e03193192e11e0331131,0x1212121e491e03e11911b41e32e11ef3181e4912e11e0b51e721e13e11e7313182e13130130b7001e30101e2010131e2311311212121213b43e0b431161531e1,0x38822932231161593193e29b727321e131151e321fd3cd115131e221238118325322121313e41e031ea3fd3d11ee3193192e11e131e332211212121311717831,0x83b4383b438338338311327321e138148f581431181e321fd3ce1147c48fc7148b03817c41381e22121e038181b511389228a38223181e03822832e0fd3d2121,0xfd3d33e11e73191e23182e1313e01e031ee331e32211212121]) c l7 n7
 have l8_2:=lSF2 rd8_2 1122 rx7 (dH rP 4234 100 [0x3b4393c13b43914146c7145fd13539141e0391e138227a3a223116159319339339311327321e131151e321fd3cf115913fd1351e221231e1322532e01219252e,0x92723737b2226fd3d41912e112122582252232e59fd3d5121212e29fd3d61212b1a12123e311fd3d712212e11e032fd3d832821121132fd3d9323232e032322,0x32e233223232e7311d512d52123e12e1b422f1a2e21e131fd3c71212e011fd136112121121e02121221221121121212e092e1fd3d2112e61e0212e01e5b41e79,0x1e8b51121e3bc1e0bce11bc12e11ef11fd3d31e12e11e321311d512d52123e12112e1d82b42e1d52e01e131fd3c81e222142b02db2db1421121e02121e242e0f,0xd138142b02212122112e19282e511221121121e8d01e07e11e12e11d01ef2041e041ea41e041e32e1181cf1e291fd3da121e5212b42e0c12e0a141422142e114,0x282e0a2e1121b5112e01e0311b212f0b2123e12112e0a2e01e131b21e221121e02121e22122112e411211211bc1e04141e041e241e091e081e221e3bc1e07e11,0xe12e11efe02e11e12ef30b5b52e17bbb272e5b2b1b1b22ef40a2e07b1b172e7b5b47b47e03837e1b227727e022fd3db26b1ab162fd3dc0786b1a0b1867fd3ddb,0x27e004040707663786367fd3de0101337799b49b57b479fd3df595bb9bbb27b27e0bbe0474bb7f9e429be7279fd3e04545b2b2fd3e19558585fd13a2292b1b12,0x9bbfd3e24b149b1a494fd13b1bb155b477b4772772b29b222fd3e32b1b120b29b2b1a0b1ab2b2fd3e4779b25b25b29b27b2b27b2b2047b007f3540505e08b2fd,0x3e5585b29010155b477b47927727e022fd13a27b1ab172fd3e64747b1a4b1477fd3e7773837e2b27bb47447477fd3e8663636313133b47b47f11b23232e37727,0x9b27b2bb2b1b120b2b71b110b1c11b21b222b204040b20b2b2fd3e93b23fd3eab2b20b2b7101b2133f872b42272262e0b22e0bb2e004042e10202722962fd3eb,0x6bb62201012e10bbfd3ec4240b1a4242627b42c62e0b22e1b12e29272e4b2f10b22e004040202b22fd3edb2b2fd3ee2201012b2272b42b12e2b2272e4b2c6f10,0x2e062e2b22b24b24424262fd3ef6b262e012126b47b4277c6b2c5b2e0c6b2b1b1277279b27b222bb2b1b12b2b24b1b1b2b1a0b1ab20b20b2b2fd3f0fd3f1b2b2,0xfd3f20b20fd3f3b2b20b4bbc6c54020bbc6c50c60f01c6c50c6c5c6c5c60c6c50c5b2b2c60ab5040fd13c0fd13c0408bb909bb80b701010b702b2b50b4b240e2,0xbb0bb0e2b2a0ab20fd13c0fd13c0e2b20b20fd3f4fd3f50fd3f6b2b2fd3f70b20fd3f8b472b4b1b127727b297bb22b22b1b12b2b2c677f10b26b26b2ceb2b1b1,0xb24b14b2b1a4b24b266fd3f96b26fd3fa1b216677b47b473232e07bbb27fd3e170101277fd3fb27be70707227927b1ab172fd3fc0787b1a0b1877fd3fd7227e0,0x3787377fd3fefd3fffd40007b71017fd401339227b42272232e0b222bbfd3f41f6b12e1121272e0925235352e01212e2fd402fd4031212b1a12123272b42bb2b,0x22e272e2a2e0fd4041212b1a12127fd40572e032e0fd3f51711212e0727237372e07fd1311212123b497fd13d79b4b5b2bb9b22772e0772b1b1209e0b1a0b1c1,0x9fd406fd40799773232e09fd3e8010105057272553fd408fd409535990101337227b42e032e1bb2fd40ab22fd40b2fd3f677d22e6b12e3927972e037372e2356,0x565595595e275779a5b4ab1b1b45ad75566556b26b26b2b1b166b1b165e1d75d757b1b155b1b15757578ab1b185a59aab1b1ae0b1b1aab1b5ab5b1b1b4b18272,0xb42bb2b22e2b12e48892e052e36a2fd3f7b9ab92e652a7285852e652b4525b426262e15aa2e18e056562595295e22272e15526556fd3e9226fd3f067625252e2,0x5257225785785fd40c27277b47b42773837e1bb7fd40db27fd40e77b2fd3f177fd3f92727e4b1b1722fd40f27b1b5b17297797fd4087b1ab177b1a3b187373fd,0x4103e07373783783b4383b4323383383e2737c977c938848b08fd4118fd4123438e0fd3e533fd3ebfd13e3fd3edaafd3ef347c4743837c473837c93c97c97388,0x3831313b73288b5b53b4882383e0fd409388a38e03a3fd413b472b4b27972772b1b19227529b15b1b427787e15a57e1b2fd3f26767e0575795b1ab1575b1a7b1,0xafd41477fd4155e0b459525b45964546c7545fd13f59545aa5971517b7527b55b472565655955955955957575757f1b5566fd3de5596fd3ea6fd1406fd3ee6a6,0x55955fd13ff1b5f1b5f1b5a57fd3fe575975a7a5fd416aafd417d5227b422d52232e1bb2fd13ab22fd4182b22a204042e0fd41922be2e002022972fd3ff2a23a,0x3fd4162e2bcbc2e101220b1a123272b42bb2b22e29272e2ad8bc22bc22bc2e0b222afd3f81a1221212fd4002a2fd413aafd4172e21212b1d612bcd5d5b472277,0x3232e0b2bbb2bbb2b20a0fd3fa27fd41afd41b2fd141be7e00a0fd141797977afd40c3a3fd414b1b12b1b12e01b1b12b1a0b1c1233272b42bb2b22e29272e4ab,0x7bc22722bc2e0b22fd3f31a122121272a2fd410aafd4152e01212b1d62bc1e0bc1e0b41e04141e041e241e091e081e321e021e3bc1e0bce11e2bc2e11eff0fd4,0x11e12e11e1212bb2e144ce2ceb54224262fd41c2112e077b47b47dc2e062e2cefd41d2e5ce2fd41e279972e5622ce42b5202ce2e002202fd41f2fd420022022,0xb477b42e379972e577b52e0b52e0fd421fd4222e1fd42320b4b5b50b5b54022040fd1420fd1420408fd424909fd42580b701010b702b240b5220b5e00b50b5e0,0xb5e202202b5b5200fd1420fd14200cefd4260fd427ce00202002b20220fd1420fd1420e220202202b2b22020227262fd41f2e772782e37277b47b4722529779,0x972e852e55292e156562595295595595b45a5b45952272752255265956fd4286c7545964fd42922626fd42a225925fd1432459245fd1432e872e152257227b72,0x12159225a782e479272fd41c2fd4202e472e6b477b47ce7fd42b2e87292e172772232fd42c72e272e03b438383b43884348fd42d247c438242e03821213b7228,0x8a38282b5373727832833833832232732277238fd42e83832232fd42ffd430227c42382e532e1322883282e21e3d01e0d3d0d3d01e2d01b41e2d02e11ec41e04,0x1ea41e041e881e292e11e121e221e02117720276fd431262708044007703663011033b47b47e037387927727e022bd26afd4327622ce7e066bb9cece4e0fd421,0xcefd426455489595fd42c8fd42e292944244fd4339fd434fd0dd11fd13b557799b49b57b479fd4355bb59ce797e0cefd4362927279fd43799fd438955bd2292a,0xa20229fd439fd43a09e022b477b47727729e022bd2aa2b2b20fd41d4b04fd4220fd4270550855801105577995b25b279ce7fd43bfd43c5542477fd43d474722b,0x477b47927727e022bd27afd43e77227e044ce4774376fd42867383113e077373877ce77fd43f662b220221121120b7044002202fd42923011022b47b47f112e0,0x32e47997bd2e5bdfd4402e1b12e04244b24224262fd42f2112e1ab5cedcdc2e062b47b4722cefd43b2e1a2e6afd441627a792e0afd1442e3aa2dcb477b42e379,0xa72e1a22b12024242002202fd42a2fd430011022b5e02e0b52e0fd436fd43c2e0a22a2e170110022020227fd4422e108272301102272b47b4722327cefd4437f,0xd4387227fd4442e372272fd4452e4772e002292fd4460292e0b477b49ce9fd4472e372e39011002202523011022922722329fd43f72e0522b1262b22e25282e4,0x8892272a52b47b4726a2fd448aace2e772e7afd4492e377aa262fd4232e2852782e18e056562595295e22275b455b4525526556fd440226655625252e2525722,0x52e0992529729b477b47ce7fd44a2e77292b12da2b22e27232e372e032272e3b52e8b42e792e392ec82e156562292e05e12e565562ed38636f94388378378383,0xe083e273738646934f0e67636868336fd1453fd44b6fd44c6346fd1463864383b53b4343831313c1326a3862366337f0e3f0e7f0e73e26363fd44d3fd44e0b43,0x83b40801100783083e10110373708f580408c4fc708084b01e008b7028a08820e2110110e210107030e2707011038380b7101fd44f033030100110e510080010,0xe0b70602010ea10140e110103030010e61030e0b20fd45003303030e5110080e080606030e230b43d80c13b40904040c7040fd1470b7040411093808802bda0a,0xbd201100fd147fd28130fd1473e101fd3c110b73fd3db3bd0e2110110b700fd08e0010106030e2fd1470bd08118036360101]) c l7 n7
 have l8_3:=lSF2 rd8_3 1122 rx7 (dH rP 4541 84 [0x2282b40207300282023e102202e102f03f030402020422802010102e10e28030e220202020e220202202e102026e53636e0fd10d8686e086860880b186e026e,0x10e040406073e06460e06fd4531016fd454006e2fd149fd2826b2fd1496e2fd3c36fd14a6b1ab1afd4326b4b1ab1b46fd455b26b26e0fd4566fd10d6b26b26b2,0xfd457b1b1a66c7b14b1a648668b2fd149b2fd149b2b1b1b2b24b1ab14b2fd149868688b1b18668b1ab1462afd458b1b1ae0b7afd459b11b1aa1afd109b1880b4,0x38083b408fc8040c408043880801010b7b18a07300783083e103303b1370e2880830e2b10b207030e2b10703303b1380b10a366366a0440076046630110e06e7,0x2682b9b982260226088b966b90033002e0fd45b2e0b42e04242c7242e24242a2e082e01212e26b9b9622fb22e06e12e3fd3dc2e46b96b92e5fd45c2ef3082e43,0x383384583483e284459311337374534e1689fb6311336fd4563864543494e0941414545589311335351414949431310330011030e080010010090e440e010e0b,0x70b2020e51100110e0101010e410fd44bc500730f7f0e0200c70080020e440e3b2fd45700220e56c700380e240b00e0b20e270300800c700a0020e56c700380e,0x240fd44cb50b00f520e0f070e240e3b1a002fd45c0e0b00e4b2003e213313311331e831fd45d26321131040401013010e011313103030010e610e0b20fd45e03,0x303030e5110e2602030e1305656e236365525526682262b1b1266fd45f6556040406073836e006fd4601016fd4613e066366fd46204400760660110335656e45,0x52552b9b982262682b955b93638033030033030e5400200fd46300800200b70e020e0afd4580022030e2b000fd4640e5fd46500b00e1330030e010b200b2fd44,0xdd3b2f5313117b21e82b1b120181e001161fd46611b210e0404010131160b201e00e030300800200a0020e63030e01033030e510e3b1a0022030e4b217131011,0x6fd4671e1080440011016131100bcfd44ebcf44f8011fd14cfc51e4ba1fd44f1e22aa211fc51e00011ba1010b24e06b54e15b4494b05959b0fb3445b559595b4,0x7c11e159725a7a52594e16b04459b0fd28859494b059595959591e17fd0dd597fd3df597fd4354e164541414b04b0b0fd468445454141454571157575fd4691f,0xd46a1b04494b09b0fd46b49e1fd0dd119fd46c9fd46d94e1b04941414b04b0b0fd46e4494b041414b04b0fd46f119fd4709fd4719fd4721fd4731b6fd474fd47,0x5bbf9eb64b0b04bb8b6b6fd4768b0fd477b0bb11fd4784e1b0fd289b64b0b6e2b04b04b6fd468b0fd46eb611fd14db6bbb6fd4364b64b04b04b044b0b0fd4794,0x1414b04b0b6f07b0fd47afd47b11b6fd47cfd47db6bbb6142124b024b042fd47e11bb1194b0b0fb34e2b04941414b04b04944b09e211fd0de9fd3e09fd437b04,0x941414b04b0b0fd4794fd47f119fd4809fd4819fd4821fd483117815858e23181171fd46f14140301e3fd47a418fd4844141010101c41011fd47f1181fd48551,0x8bb8fd486001e05098989011021fd4871fd488101e00fa101f8110108801e301108fd3e18fd4380e2100101e00e2110fd47b100fd4890100110110e21011fd48,0xa10910fd48b0fd48c01e101e10fd48d10110505010100910e21e00191cd091090901e009019101e401e00959590e11e00e2110fd47c10110110e210101e301e1,0x10177885858e03887379fd4708484d28fd48e48393e0d2fd47d4545982927279fd4808e09fd48f811fd4905b98989598532232aa258853884344da45548e09f,0xd491811fd49255778e13887379fd47183b23e0dabb29c47279fd4818b289855932232b1b121e0fd4931e0b4114e111441e1441e19cd1e184e01e021e02144141,0xfd28d1419e11e12e14e11414144144141124414141414141e4912e1121e1944b042fb42429e12e0fd4942b42e0112e24e1b049422442b02b524414142442e04e,0x2424422442241414242e19282e0112e092e21e1224e0211211b1b4afd495b1aab4b1b54e1b2244b2b0b1a44b18a9b1aa2b1a1e1ab74e0b24b04b2fa24b0fd28,0xf94b09e211fd14eab1b1a4e1b24b241414b244b14e094b041414b14b2fd487119ab1ab1a9a11b1114fd224fb5434d544fd4694fd4725fd13b5fd0dd1fd14f030,0x4e5fd496fd4974e3fd47e40424044fd48244fd498fd4994e3008585fd4880fd48d104024e1fd49afd49b40440b74412024a4bb1e2bb15fd13bbb514414114855,0x801a144044212bb41e0fd225fd291131f0b11fd46a1fd4730301e3bb10121011fd4830e211021b11bb1e059959656f64559fd150fd2925959559595575757575,0x9645468545fd15059545b454595b55971517c1527a5a72de5566556fd49c6fd0ea6fd49d6fd49efd49ffd4a065e1de5de5de5de575757575fd4a1fd4a2fd4a3f,0xd4a401100fd151fd29430fd1513e10b43d83b40c101103fd3e33bd0e21101108040f58040b700fd08b001010c903040fd151b7f8804b7b00b70e2fd1510bd083,0x91104019109393909902bda0abd20b7101fd4a5b2daf1d9b2fd226b2fd153fd2959b2fd1539e2fd3c59fd154ab1b1aab4b1ab1b4afd4a6b2e29b2dab2dab2dab,0x2fd4a7b1b1ab2b2fc8b14b18b24b29b2fd153b2fd153b2fd153b2b1b1b2b24b1ab14b2fd153fd4a89fd4a99ab1ab1a9a2b14b18a9afd4aab1b1ae0b7b11b1aa1,0xb1aab2d29b222fd2962e09e12e0fd4ab2b42ebb29b2d22e0422f032f03242e6fd4ac2e442e042ea928242e392e31212e80fd49c030090010010080e440e010e0,0xb70b202011010fd2970e61100110e01010e210e110010fd49d0c500200fc800a0020e440e3b2fd4a700220fd4ad50b00fd2980e0f070e359008f070e240e0b00,0xb20e166fd49e6fd10d64b2b06b04e161e1fd10d62b26b226fd10db04b0fd29964b06e211fd1556b26fd43b64b046fd4ae464b041414b24b24b04e0b0fd4af116,0xfd4b06b26684486fd4b1fd4b21b2fd4b311b0441b0b2f07b000a00f030080020fd4b4050e559008fd1560e240fd49f0b50e440e3b1a002fd4ac0b0b60fd29a0e,0x4b6b00b00e3b2b00b20e1fd4b5f07f0308020fd4b6fd4b70f35b60e28b6f070fd4b8fd4b980e1b2b0b00b6fd4a00f07b600fd1570f070b6b0b000202002b2f07,0xb2f0720fd157f54b60fd157b6e10fd3c6b60b6b2b6fd43c0b60fd1570e2b20b20b6fd4ba0fd4bbb6b2b60b2fd4bc0fd4bdfd4be07030e510110e2fd4a802708,0x850e53fd4af0e1fd4bf00b00010e0b20fd4c050e1fd4c119fd485181504400110e01e0b21fd4c2377331e82fd4a99217818831e1fd4ba0150fd4c313773e02,0x77298fd4919832232aa277885858e0048b008f0743983fd4b0fd4bb05058801105e0b2858b2fd48f5885308434800550880110553773e02772b2832232b1b127,0x7883b283b2b2855b20fd4a1030e4400200fd4c40090020e020e0b700afd4aa0022f5d0fd29c00fd15850fd3c70e130e0b000fd4c50e1fd4b1fd4b20e2fd4c600,0xb00e15800fd4c30e010b200b2fd4a2b2d3b21e82b1b120191e0011b21fd4c71b2fd29d1511fd4c8b21e0010b2fd4bc0404010181150b201e00e1a00200a0020f,0xd158050e65080e010fd4a3030e410e3b1a0022f0d0fd29e0e130b2fd4b30e2b21011fc5fd4c91e1091fd4ca15014b0410f58011015181100bcfd4a4fc5bcfc51,0xe9fc51fd4a52aa21fd227fbc11fd159fc51e2010fd4bdfd4be11fd4c11010b24e034e16478348383e08311337373b44e16b5447b03844383b53b438381e13c13,0x27a38724e13486841414b04b04464341414747311336363131144141fd2a11413e11e2fd15a1b41e2fd4cb2e14e1141414414411441144141441414414414411,0x44114141181e481cd1e2912e14e0121e221e0211844b24b0fd2a284b08e211fd15b8b1ab1afd43e8b4b1ab1b4afd4cc4e184b0b2fb641414b244b144b2244b1b,0x54e0b048414144b144b244b1a44b2b0811fd4cd88b1b18a88b1ab18a2a11b111ab711b1a114e0844b02e0fd4ce2b42242fd2a32428e12112e0fd3e62e2442b54,0xe384b04141424424e12e1442e0a2e08221e1224e124241414424422112e28221121e601100118cd110101e201e201100181010330011037370e21010180e3101,0x8010e310108108080fd4cf101131fd45d3e11441411411313bb3fd4d01313110110e11101fd4cd12313e11301e00301013081e036361fd15c10303010e010e,0x2810fd15c0fd15c1e4011001e101e1011001fd2a410101e00fd15d3fd3e83fd43f0e61010e210101015665e025526e022fd15e2b1b1266fd4626e33636656564,0x644647863836b9636fd4d113161336b9fd45f3663b944b94b9b94663113e0b96b95b9b92b9b92b96b922bd2ab926b96e1b9e05b9b98636384343440440e04044,0x3fd4d24e1020412440b74a42343e11304034e23fd4d34e43fd4d44e33e20fd4cf1031e23104421201a1443e1144141143e241e0313110110e11101b112310103,0x110031e691e03e11b41e291e139391ea41e041ea41e041e891e435351e44121e0a1e681e0b41e04141e041e24118141e6a1e021e381e03e11e137371ef213838,0x1fd4d51e1022d82b402044002fbd2023e101102e102dbdb04022fd13802024b0022902280221e00e24040e24404402020e220201102e101101e5fd2a61e0fd09,0x2fd369fd092fd39a1e12b1b121b41e2f291ef5041e041ea41e041e32b1b12181e2911a1e5b01e041e1a1]) c l7 n7
 have l8_4:=lSF2 rd8_4 1122 rx7 (dH rP 4852 43 [0xb43d80c13b4022040f880a0408390a380ab71e001100fd15ffd2a730fd15f3e101102b1320e21010020200110110c9030e220201102b1320a11011a1e0fd13d,0x1e0b41e04141e041e241e091e08141e521e3fd2a81e0fd093fd36afd093fd39b1e12e11ef012e11e301100fd4d630fd2a90e0200100a0010e41010e11100110e,0x4fd4d7030e010e0b7040e210e2110fd4d80300a0010010020e4fd4d9030e010e0b704011010fd2aa0e020e21010e11100110010e510e0113e222332e40221210,0x2b71213e22e2042102fd4da42e0302022301102232e25d85b2fd2aeb2b2fd4403b23fd4db2e05528558662b1b120b2b71b110b1a1b21622604040b20b23232e0,0xb2b20b2b7101b213e40831131130b704400c93022031e030b73b23e32e07323e32b132b222323323b22fd4dc2320221121120b7044002202b20110225fd1605b,0xdfd2af2fd3e92e48558b92e5b92232e001fd10810f1a04400fd161fd2b030fd1613e103302b23202200fd1610b700b7101fd4d5001b7b00a04011a0a110e2404,0x4b70b7040440440c90300b70b70020203302b2321e94141e8b71e2d61e3fd2b11e0fd094fd36bfd094fd39c2b2b221e7fd44f1e7a1ef502b2b224e00b50404,0xb4040b00b004086909680b501010b4026a0a2204e1007f8760b06f876e0fd39d01e1027620e24040e24b00fd4dd406070e22020110267201010fd4de0fd0950,0xe2fd4df0fd4e0020e020fd4e124e002fd2b2202fd095fd36cfd095fd39e011004240fd4dd2e102020e320020202011004240fd4e22e102201101102440442fbe,0xfd162600110ea10e1fd4e30040e310e1f58020210e11011010e11010106060e610e1c7020260100110e610e41001011010e110104400783080b4383b4083e1,0x11027320e280409040440440e2404040b0040806030e22024e008010109026a082201e10263201010b459095b409040408040b00904e109010108029a0a2204,0x400595095e1011029520e2440440e24b00fd4e2405050e220201e1025920101625226626e22e062e004042e1020262252262e206fd4e4101212e106fd4e54240,0xb1a424266fd4e6bb604400220220110308244244bb0fd4e762fd2b723227b22e032e43229262e5044002fd2b8202fd096fd36dfd096fd39f0110022fd4e82b40,0x2e20e24040b0002002042b00b52040442024402020e240204020202011002292802e2020102010110114e00b4220a220b50404020402020408220a2202010102,0x4e0044002fd2b9202fd097fd36efd097fd3a001102e10e24040e24404402020e220201102e1011011202c52020e1c62e1bbfd4e92c5b42e2bb272e30404bb2e0,0x220fd4eabbfd4ebbb01102e0422c5c67c57f212e17c672c67e1c5227227c522bbc6747b5c5427727bbfd4ad7fd4d622bb2bbfd4ecbbfd4e92247fd1637fd163,0x2478797978fd4edb721217c1227b5c5b42427272e5722fd4ee2bb72e20fd4ef0c50e2fd4f00fd4f10e2440bbb500b0c50fd2ba0e3bb0bb0e2440e2b00b00e22a,0x220e0a0a0b52b50e2a0a0e12a202fd4e920202fd2bb202c5fd36fc5fd3a102202e100202002fd4f20220020202e002020e220202202e102202e0bb52fd2be2f,0xd098fd098c5bbc5fd4f32bbfd4f22e1022022bb2bb82e30e040462e002020e12201102e042256562595295955955b4595b4595229295225526c755966c7545a6,0x4fd4d722626fd4f4bbfd4f2225252459245fd1642e89fd4f522592259229b7212159225a98242e1c5fd4f6bbc5bb2904400220e111042e1732fd2bf2fd099fd0,0x992bb2e1022bb02e500da2e0002e13b438383b43884348fc8247c438242e03821213b7248a3822373727832838338332232732277238e0f07332232dabb22723,0x2e538223fd4f722832e30b4220c1220a0404020402020408220922022041e002e1b0011002fd2c02023e101102e10e21010b7002001101102020e220201102e1,0x2110112e0fd4ec2e042fd2c1242fd09afd370fd09afd3a22112e2a44a42e1422fd4f42e11e124e022afd4f8424241414242424e0a2112e2a44a21211a4412e0,0xa0730fd2c500fd165c50e6200fd4f9002008009fd4f500380e210e420e2fd4fa0020010e12fd4fb002e00e32fd4fc0fd1650c500200fd4fd0090020e610e12fd,0x4fe00220fd4ee30fd2c6020e659003fd4f70e210e020e120e02bb52fd2c72b22c5b2b2fd4ff2b12e25282e4b2fd50062e00404220202e0b22e20b2fd5011012e,0xb2b2fd502b2c5b22c704400220220110b222732fd2c822b12e29232e3b22e1b22e10220011001fd2c9101fd09efd371fd09efd3a301101e10210e2202010e01,0x121fd5030e21010e21401401010e210101101e80112b014010114140101101e40220011001fd2ca101fd09ffd372fd09ffd3a401e00fd0ec0210e22020101002,0x10e210101001001010010010fd4fc1e004e06b54e16b44b04b06b07fd504b0fd2ce44686969687c11e16b7726a7b56264e1647dc64b06dc6e0fd3a5611767a6a,0x74e164b06fd4ae41414b04a446474141474771167676fd5051a1b04b0b0fd2ce4e2b04b041414b04a4b044b0fd0a1fd373fd0a1fd3a6fd0a111fd0d1fd0a1aaf,0xd441b04b041414b04a4fd50611fd507fd508aafd509fd50a1a11f48fd2cf16fd1276fa931171e04141fd50bfd50c41e0fd4af1e00201e041fd50dfd50e414101,0xc41011fd50611612b1b12018144044fd50f1fd5101e0631190fd511fd5120101b71011fd513006e1114e061fd514411411612b1b1201914404461fd515166116,0x31161e261e00201e001dd1011fd50761e031150e01b71011fd51600d2f36fd2d022fd5176237372e0424b22fd5184d2fd4b02e1a2e04242e4afd5082b12112e1,0xafd51962e03a392e0afd1662e3a26262e04244b942242b12112e1b9c7b9662625b9b9622b962e1b92e6b9fd50922626b9b952e0b9fd1672e3b934464783483b4,0x383b438383383311337374e138448b069844344868441414b04a4e06b044384643414147474e0381e13b7326a3862311336a38631315b459595b4594e168445b,0x594e2591e19b752aa5a9254946945954959559551195a594e16445441414b04a4454541414545911595ae05fd51a1a14f49fd2d142fd127621fd0f02aa2344f,0xd5054e0fd4b14e22fd51b4e1120204e42fd51c4e304040424044fd50a26fd51d2fd51112aa2344fd51a21e024fd51e1102a104b7401420e04e00fd22b04fd2d2,0x404fb7fd374fb7fd3a70fd51ffb7001e00fd0f04e10040400440fd4b24040404fd520fd5210040404104e0040400fd522040e040040440440fd523fd52400fd5,0x121e004e10a14fd5254fd52604e00414fd5270202010100210e22020a401e00121cd01e00fd22c01fd2d3101fd071fd375fd071fd3a801101e10010100110fd4,0xb310010101e001010e21101101101e101e001e0fd5281e0fd5291e0b4114e111441e1441e091e084e01e12cd1e12144141fd2d4141f55fd376f55fd3a91f551e,0x2fd0d32e14e114141144114411411441414411441141411fd5131e2fd5162e1112fd5271e12fd5281e0fd52a1f55144141141fd52b1fd52c12fd10912fd527b0,0x44b04b0fd2d5b04b0f55fd377f55fd3aa2aa24e1b04b042b04ab044b04b042422aa20b5b507ab5e0b4afd4efc277c27fd52da7afd52eafd52faa0e0b5b50f37b,0x5fbbfd2d6b5b5b1b10b54b54fd530020fbbfbb0fd531fd37afd532fd3ac011024b12fbbfbbfd474fd4b6fd4defc4aaceaafd5337b5ab5b57b57f3477b5fbbfd2,0xd77b57b57e1b57b57b57ab5b57b5b574b5472747fbb7fbb7478797978fd534b771fd53517c1b5274b5b572c277c27cefd475fd4b4fd4b77fd4d8cefc4cefd4ef,0xab5ce7e1c27c27c27c277fd5367fd5377a7fd538fd539aafd53a5fd52da5afd4f0b955b90aa05afd53bafd53b8afd53cafd53db9b9fcefd22efd2dafc9fd378f,0xd3adb5fd37ab5fd53efc9fc90b60b6f0704b6b00b624fd4dff3cab9b9afc9fc90fc90fc90e1b1b1011024b12afd53f5b99b969b9595b995595595b4595b45959,0x595a59b9e16c7b959b96c7b9452b94fd4d9b9f3cb9fd4f0b9ab9b959b95fc9b9459b945fc9b95b95b95b955aa9fd540595995ae059b751915992b94aa52fd541,0xaafd5423773afd4f1c977c9afd53b9038fd53b0aa3fd543a3aaf1efd22ffd2dbfd169b5fd544b5fd3acfd379fd3aefd169fd16904fd476b00fd545fd4b540fd4,0x760fd4b8fd4b9fd4e0fd0fcaad2a0fd1690fd0dafd169fd1690e01102b14200b1b1afd54637373783783b4383b4383383383e2737c977c9328488f038f033438,0xe1fd156833d2fd0fc3fd4f1aad2347c4743837c473837c93c97c973883831313b7328a3482383e0fd54738a3883a3fd5480fd52e0fd0a70e4fd53c0fd54300a0,0x10e0b70110fd2dc0100110e010e220e020020e110e410110e1110e14400110fd52f030e4fd53d0300100a0e0a044f130fd2dd00fd16ab50fd3c90e0fd4780e1,0x200db0e2fd16b0e020e0fd54900b00e1fd54afd54b00fd54c0e1b1a00110b1a0e04400fd16cfd2de30fd16c3e10b43d83b40c101fd3ca10b72a320e240402042,0xdbb7db040b7020fd0b7200440440c903040f88b7f8804b7b00b700fd16c00b70202083938090b711fd54d02a320aa02ab7ab0041e0011a0a112a2fd4f8b1ab1,0xa4224b1ab1a21124e12fd54e42244242442fd54f4224124212e042fd2df242fd0a9fd37cfd0a9fd3af2112e24242414142422112e31121107030e5800fd55000,0xa008009fd54000380e0fd16d0e0b701f2e0fd2e400fd16ab50e3b000fd55100fd47afd47b0e420e0fd55200b00010e1b1a002fd553fd5540e3fd555fd5563fd5,0x36f6b321e235531e101a1e0011fd5571fd5581e0fb8fd2e511fd16eb511fd5591e0b6110412012421e00101fd554010e01e12121011fd55a1fd55b01a1e03773,0x21e239931e2fd54c1fd54d1e0fd55c1b5014b0410db0110e01e02121f23fd2e61e1fd4ba1121e001fd0f4021e100a00fd55d00a0090fd537030e559003fd5470,0xe210fd16a0b50e0b00e0fd55e0e210e1b1a002fd55ff140fd2e70fd3cd0e1b6fd47c0e4200fd0f40e037732e3a2c739a32e1a2f5af4afd2e822fd560b52e0042,0xb002fd4b54fd47dfd4bb2e0a2202022b1011022a2e2]) c l7 n7
 have l8_5:=lSF2 rd8_5 1122 rx7 (dH rP 4527 43 [0xa2fd5195fd538a52e385582e1b922fd5612b52024242002202b1011022f15f38fd2e92a2e0b6b62e0b92e3a2e00fd539030e4fd5410300100a0e020044f160fd,0x2ea00fd16ab5020e0fd47e0e1b000db0e220e020e0fd56200b00e1fd563fd5640020e011020e0a0a0210e2a0a010100a1011401a1b001e00f6e01fd2eb101d3f,0xd37dd3fd3b001101e10010100110fd4bc10010100114014101010e210101101e4a1fd51ebcfd53aabc21e2afd542afd548b11a1e5fd5651b51024142001101fd,0x5661fd56711001f6ffd2ec11fd0f52aa21e0fd4bd1e120221e30101fd55512aa201e002a1fd5681fd5260fd5330fd0730210e2fd53f0fd5460a100101e201141,0x14001101e401e00fd23601fd2ed101fd073fd37efd073fd3b101e00fd0f50010100110fd4be10101011fd058001010010010fd5561e004e064e1647f1064b06f,0x106e0fd3b261172276226b44e16b5447b06b044686969686b71e17c1227b56b4224e16464141424b0b2fd54e446474141424271162672212154464595495e2b4,0x595b45951192b2524e164454468445944141424b0b2fd54f445454459445b0414142424e09115225b2229b71e159225ab282e01213b4383b43834464783483e2,0x1132732384e169446b0384e2381e13b7226a38224e1344644141424b24464341414242311322632e0121144141fd2ef141fd0acfd37ffd0acfd3b31e2b41e2fd,0x5692e14e11414144144114411441141e02441414141441144114141e381e292e14e01121e42cd1e121e07131101104041bdfd56a41410819130110e0fd2f216f,0xd16f6bd141411010241bdfd56b4141e0612e11e0602fd56c0104461fd56d0191446e11441411411612e1161311011015130110e0611611010261e00026252b12,0xe25262e46c762626e1226264644242e062e36fd56e1212126b22fd5006fd56fb26b244b242242e01126227232b12e2b2232e3fd2f32e0b22262e14e404404e10,0x442cd440404414404044004fd2f4404fd0aefd380fd0aefd3b4022001e00fd0f70e24040404042fd57000400400404002040e0400402200fd56c1e00021121fd,0x5030202010e010e22020241e401101e101e10011001fd2f5101fd0affd381fd0affd3b50110e31010e21010e2110108008600110e080e040e0110e110e1fd571,0x40e3100f580e0bb0fd5720101101010e51010107030e54001100380e2fd5730270800880e080e080e03800fd50b0e1fd57400fd1700010e0b20fd57580e1fd,0x5760b4fd577fd1620f868b4088040fd1700fd1700401e04098f588cd0904010b702b2a0ab2201fd1ca10fd2380fd170fd31780fd1708e101108b28fd4430e281,0x101180b70e0fd08e01fd50c0fd55110c4080e2b20b201108b28fd5780fd579101fd57a0730083838083e107830803303737080fd5710fd5740808fd4890380e6,0xfd50d0bd38808c4b008b7088fd57b088fd57c073038b7380838380e27070b7bd0bdfd57d8f5f8fa38e2fd57ef0a8c4fd1718fd3d08fd0df8fd3fb8fd4448fd48,0x4fd4bf8c4fd57ffd580c4b7fd4e3fd0f3b7fd4fafd50efd552fd56b8c48fd0da8fd5818b78fd5828fd583b7f88fd0ebb7c4fd584c4fd585b7fd586fd587b7fd5,0x88fd589073002820202282b4023e102202e10e22042b00fd58a2fd58b0408030e220204022fc7042b00202020e2202e0802e202202e102028e37737378bbb28f,0xd48b80e01012c48fd57b28fd17280707228bd0280b182e182283e08120bdb70bd0bdb7101bdf3f008bb8b22fd172fd31882fd1728e222bd2b1ab12fd4458b4b1,0xab1b4af292b2b228bbb28b222bb2fd4fbb1b1a2b2fd58db14b1ab242c4282e64b1a24b2fd172822bd28b1b18288b1a212e0b7a22a2aab7acf21b1a21ab1880b4,0x38083b40804040fd58e0408c4fc708084b02e008b7b18a07300783083e102202b1320e28030e2b10207030e220202202b1320a202a27230110022028a1823209,0x121f3f0e0828e1728fd572fd5758fd48c800228fd57c2e38202e00282e082302b702e1fd13d2e0b42e04242fd58f242e24212a2e082e01212e28f608f4b22fd3,0x192e08e12e3fd3fc2e48fd486fd4c082e5fd5532ef3082e4313e611331131e10101e20101e03fd5811e10101e20101e03131f092e11e0309002e111212121213,0x1161583183383383e211327321e131813151e221fd554115818315131e22121e0389f09283238925322fd5901219011001fd31a101033001101e12e10ea11011,0x10100b7010e310101010911f091f0902021e00101e2885858e077373786b26980101258fd58228f25598070722552b1b12e152253232e0fd591fd59209b7101,0x9fd5933327230110022028fd594282091219022825858e0728b9fd578b998228fd5832e352e552232e00f2f300fd174fd31b30fd17403fd10830f1a3e103302f,0xd3ff320e2b700fd57900fd488fd48d03fd4cf00b70b700fd511fd51202fd56c00fd174b7fd5860b70fd0db0c90300b70b700202e100b7b7cf0a090bdb7a0a2b7,0x39b73b7092fd591322b7f3ffd31c1bdfd13dd3bd31171e30e0101e0bdfd5871e10101e0bd12e1bd1fd5951e0bd31190201e0f3f001713011001101bdfd59619,0x131100fd31d1bcf29bcd6ba11bd1e70011bdfd5881e7bd12e11e2bd02b71021fd5971ba1e5bdfd598fd5991fd59a919ba2b7b7ba11f721f3ffd31eba1f3fbaba,0xf29babad6bae12fd400ba21e1bafd44f1fd576fd57a1ba11fd4c1112fd4fc1fd555fd55611f3bf3ffd57dfd5891f3fbafd0dc1f3b1ba12121e02bdabaa22fd59,0x2ba21e03f3e14145914593fd175143b5393c13b43b51e13b4225a3a2239116fd23d159fd175fd31f391933939331e1327321e13151e221fd559115131e221231,0x13253221213e211fd59b12212e011232fd59c32323323322332232e132e032232e5311f7312fd3212123e121212fd1762e0fd59d2b42e31e13191e222142b02d,0xb2db1421121e02121e2422142212122fd590112e29282e192e211221121121e891e05e11e12e11b41e291ef1041e041ea41e041e32e1191e5fca1212b42e0a2e,0xa141422142e114282e0a2e11e1221e0311b212fd3222123e12112e21e131b21e221121e02121e22122112e0a2e11121e291e0b41e04141e041e241191e221e3,0x91e05e11e292e11efb091e12e11e43117178318383e0831e1327323814147f3e147fd1783814383b53b4383b41e13b5227a38221e13181e221fd55c117131e22,0x1231813828322fd59f121fd5a0811b212fd3242128e12112e0a2e3a2b4221e181b21e221121122142a1412121e321121422142e0112e282e1a282e1112112e11,0x122112fca1e0811fd24012fd3252128e12112e1fd5a12b42e1fd4042e01e181fd4c21e222142db1421121e02121e242214221121122112e1a282e382e0112211,0x21121e22825262b22e282e49fd5948288723737fd5a21911212e052e032e39f09121212312fd59f122121e0fd13611212122b72e0122122311fd24112fd32621,0x23e12e51e131fd4c31212e0121121e02121221221212e092e41e4fca1e3fd5a01eef3f1e021ef1091e321e3fd3271e0bae12e11ef402e10b46fd1626b40f8601,0x100fd179fd32860fd1796e101106b26fd447099040fd1790fd17904086c79cd01e040804010b7026a0a620e211909110b70e0fd08b01fd5140fd55e1060fd179,0xe2b20b20110fd5a36b260101b2bb9b22fd17afd32992fd17a9e222bd2b1b12ab4b1ab1b4af292b2b22b29b2bbb222bb2fd4feb1b1a2b2fd5a4b14b1ab24292f,0xd17a2e64b1a24b2fd17abd2292b1ab1292e01b18a92b722a2ab721b1821b1aa9f8d9fa422fd32a2e09e12e0fd13d2b42e4fd17b2e5fd45e99fd4d02e042fd5a5,0x242e5fd55f2e342e042ea928212cf2e392e31212e83e2d23fd5a32e132fd59c2232e23223323323012fd5a602fd5a719302022301102232e032e33e101100530,0x220110353e2da3b22732e0332b1323e393c9332322332bdfd13dbdd31e7bd12e1bd1fd596fd32b11bd311bd110e0101e00101bd1e031150201e0001bdfd5951f,0xd5a8130110011015131100bcf29d6bc1e7bd1f3f2e1fd32c11bd1e10011bd1e001023737278328383e082e0322322732e0772388338747f743432232fd517fd5,0x6022723247fd17c24382e5383b5383b432232883283821213c1227b53b42e3373782286237372e4d22fd5a942438832e74242e4d2fd5aa282d2f032112e03838,0x62ea82e3828223e27372e642e042e8fd5ab2e7822fd5a9f032e01212e238382e282ee4b0fd32d84b08e244b0811fd17d2fd40a824b0484b04e0b041414242844,0xb0811fd5a62fd5ac82141424b04212137732e3d22438832e53737822882e2022d22fd5a92e038832e502022802202282e00b4fd5adfd5ae0f748b4022040f030,0xf030408d2409880b701010b702b240b52208d2f43880f750f03fd32e80f038e102202b282020f030f030208d2fd48e0f07880fd4da02020fd0f102b2fd5180fd,0x4b5220c4080e220202202b282020237732e2fd5a92b038832e782e3828223e12efc082ed82e68fd5affd5b082f03f0328fd48ef078fd5b122fd5b22fd518fd4b,0x522f03fd32f82f038e222fd17e2fd40b822c4282e5822fd5a72fd5b382e23e28382e282b52e28237372282ef621e3fd3311e03e11e2fd17f1b41e2fd5b42e11e,0xc41e041ec41e041e481e281e292e11e121e221e0211]) c l7 n7
 have l8_6:=lSF2 rd8_6 1122 rx7 (dH rP 4641 14 [0xb4220c1220b70404020402020408210922022022102e00f313002fd3322023e102e00b72e10e2fd490030e220202020200200202082e002e102202eeb52282e,0x136362282e282e03e12eb35532ef0082e58228528e127323737262fd5acb22fd5b3289b2826a2fd5b5aad22eeb12e4afd5b62e13282e7afd5b72e33363625832,0x82383283e222335352552268e023553322365562e25232e25253882e1889fd5b832232e03923298bb8b222fd3332ec8b1b1a2ef00b2b1b1b22ef70afd5b92e2a,0x2e385aa6f7654645954595fd180545b559525b47c1517159725a785259656fd249559fd180fc15959559595575757a5a7d75566556fd4db6fd1816fd4ff6a65e,0x1d75d75d75d7575757575fd5baaafd5bb5656e6b1b125526526b22262b1b1266455b1b16b1a0b1a6060b26b26e106fd5bc60fd5bd6fd5beb260b46fd5bf6b40f,0x7606600fd182fd33560fd1826e10fd3d4606b26fd4480aa040fd1820fd18204086902640b701010b7026a08640e2690960e26a0a6060fd1820e2b20b206fd5a2,0xfd5b56b260b20fd5c05665b1b125526526622b22b1b1266c76e555b1b164b146b1a464b26b266b96fd5c16fd5c216161b26338383363835373883e1b18ab536,0x363583583e6b135c9556355336b236b1b16355335c935b1b153e158a3ab13aa2ef30ab556562292e6a2e05b1b152e96b1b162eea2e3afc222d8522fd183a23a3,0xfd5ba262fd15eb22fd5c32b22a204042e0fd5c422f252e202022582fd5912e032e5afd5c52e10ab71012e032fd5c625262b22e25282e2acffd33822fd184a2bc,0xabcfd5bbb222afd5c01a1221212fd5922e0a2e5afd5c7121212a9959595959a93a39b26b26b26b260a0fd5c125fd5c8fd5c92f12f255b25b250a0f1285229595,0x3232e0b1b12b1b12e01ab1b1a2b1a0b1a2afd5ca330fd1d5300f12fd33930f123e10b43d83b40c1092fd3d5290b72a320e29030b7040fd5cb040b70fd4e40fd0,0xe10fd0e10a020c903040f88b7f8804b7b00b70f0f0f120f0f0b70202083921020b7292f09092a320aa02aa08210b72a0a2fd5c756565595595e29595b1ab1a95,0x9b1ab1a59b25566556b26b26b2b1b166fd5bcb1ab1a6fd5c25e1b25fd5ccb2f125b2b1b155f0fb1ab1a5f129595a9ab1a5a59aab1b1aafd5caafcab1aa9f8e9f,0xd24a9f12fd33a9f0ff129e2fd5cd9b79aafd449f0ff12f12f0ffd46099fd4d1b7fd5cefd5cffd0e1fd501aafd56ef0f99f12f0ff12fd5d0f0ff12b7f0faaf12b,0x79f099fd5b7aa9b7aafd5c72925262b22e25282e4ab7925229a29aa9b2226fd5bd1a12e11212922522a2e5afd5ca1212b1a2a1e0fd5d11e0b41e04141e041e24,0x1e091e081e321e021e3fd33b1e09e1191e2fd1862e11ef31fd5931e292e1121e02112925262b22e25292e1afd5caacf56562595295e12b1ab12959b1ab1a5925,0x5265562b1b126fd5beb11b1a6125252e21b1a215fca292b1a2e2b1aa1fd5d2191e691fd5931212911f4d1fcafd33c91fca9e12aa21e1fd46119121a1191fca12,0x122aa23883737378378383e083e27a3873874347f4e347fd1873874383b53b4323831313c1327a3872f5677f5638833fd4e6fd1883fd502aafd56f377337f563,0xf567a73e2883883a3fd5d36886388344b28b2fc84b2848e011fd5d466773737883e1b1b12772388232232b1b12866b28e2b24308b23880b280880fd5d5808b23,0x737e088332772288332232b1b1233b1b18e0b20b4bbfd5d68b40f4e0daf8f80fd24e0fc8fd33d80fc88e10fd3d7808b28fd44a088040fc80fc80402da409880b,0x701010b702b2a0ab240e28da0880e2b2a0ab20c4080e2b20b20fd59b808b28fd5d70b20fd5d83e211fd5d5122122328211232b732322332233232232e3323223,0x232e71e3fd33f1e03e11e2fd1891b41e2fd5d92e11ee41e041ec41e041e481e281e292e11e421121e02113e10fd5d4300c9302e1130823283a3e6dab233b2272,0x373223e12332332b132b130f90300fd18afd34030fd18a3e10b43d83b40c102fd3d820b72a320e2fd492030b7040fd5da040b700fd18b00a020c903040f88040,0xb700fd18a00b70202022138090822802a3208802aa0a2102a0a282fd5b658858b9b9fd5d72e75227232da2b22e2b12e3828e1273289b2826a2ed52a2e1889fd5,0xb833838336382532e13223252326262e15a82e136362583283e222325523553322325232e132232a2fd5b9b18b18b1b2b1b22e6a2ef208bb8b222fd3412ef113,0xe1044002202232cf30a1212032322332232da2fd18cb22fd5db232a2e1fd5dc22c42e133232232e7a2fd5c5bcfd5d3abca11fd5d8122122b12a12112a227232d,0xa2b22e29232e1fd34222fd18db222a22ba22a2e659656f78259fd18efd343592955959552e172275225964546f77245fd18e59245b45a595b55921217c1227b5,0x5b42e05526556fd4dc22626fd561225252e572252572e36262e144b92b9c74224262112e0b965b9b966262e2b952e56b95b92e76226262b94202b92e00220260,0x220225656e1262e4655b92e7552e3620b46fd5dd6b40f770b9f91b90fa60fd18ffd34460fd18f6e102202b262022040fd18f0fd18f0408690ab940b701010b70,0x2b940b52200fd18f0fd18f00b9909b900202002b9022060fd18f0e2202022026b2202021e3fd3461e09e11e2b41e2fd5de2e11ec41e041ea41e041e89181e292,0xe11e121e221e02110f613002fd3472020b42e10c13e102202e10e2b704020409030e22020402040202020e220208220a21022022102e002e0092e10220223233,0x20232020230f1a002e0fd5df2fd5e0fd5e12fd5e22320404fd51f2e1fd5e322fd1902e0023fd34f02e1332323e12e03b422012203a12e410440fd34800fd5df6,0x100440e340400200db00400b70e020e24400440e0fd5e40040e56fd5e50010440e2db0100b70e12010e144004402fd3492023e1022fd5e02fd1910201210b70,0x4402e1020204022fd5e6042b0020020020e2202022fd5e72fd5e8020b7112004402e102202dbdb1e00b70e0211202110440440fd5e9030e4fd5ea0300400a0e0,0x20e04400220fd1dd30fd34a00fd5e1d1020e3fd4960300200db00200b70e020e02fd52000220e0fd5eb00f0c0e1fd5ecfd5ed0020e011020e0b4fd5eefd1620f,0x86d1b4022040f0c0f0c0408fd5ef909fd5f080a04010b7014e00b52db2cd0d14fd1de4d10fd2540f0cfd34bd10f0cd1fd386d1fd3b601102b2b22020f0c0f0c0,0x20fd4644fd4970fd4c54fd4d30b702020c00244fd51bfd5210db442fd5700f0c0f0c0e220201102b2b220110110fd5f1030e2fd5f2030db2b00b7002002fd520,0x2202fd34c2023e1022fd5e22d10202e00b72e1020202022fd5f3022f0c020020020202022fd5f42fd5f5020b72e002e102e2fd5f62e002e0d1fd5f7fd5f8d12,0xf0cf0c2fd5f9fd5fafd5fbfd5fcb722b72fd51bfd521db2db2f0cfd34dd12f0cd1fd387d1fd3b7d122b72fd418d122f0c2f0c2e5b722b72fd5c3fd5db2e0fd5f,0xd22fd5f60f93303e1022fd5e32fd0e80202e00b702fd34f202e20fd49803020fd5e42fd5e60fd5eb2fd5f3020b70020e32fd522022022fd5fe2fd5ff020b72e0,0x2202e1022022b02e00020202e002e00202fd0e8fd1e2fd0e8fd255fd0e8fd388fd0e8fd3b8b722b72fd600f0afd0e82fd1712fd419fd0e82fd465fd499fd4c,0x6fd4d4b722b72fd601fd60222fd51cfd5622b722b72fd603fd60422fd5c4fd5dc2ea3233233223e2262fd5e7fd5ec2fd5f42320404fd5232e1fd5fe22fd1932e,0x202202320230b720e02e2382203b71012e6136362593293933933292393b4393b43929322552355332233c754593426fd563225232e2459243fd1932e139b7,0x229392e253223b79cf213a2192e35a38213e104400220e032930a1212012e032332332232fd5e52fd5e8fd5ed2fd5f5232fd5242e1fd5ff22c42e102320230b7,0x202e73b438383b43884348fd605247c438242e03821213b7218a38223737278328383383322327322772388332232fd51dfd564227232e538223b722832e3022,0xa20a0e020020200a2022022b52e00bb3002fd3512023e102202e10e2bb0300202002a0220202002020020202202e41e101414001101e32b51e0011001fc3101,0x3e1022001e00b70e21010101012fd5f600100100101002010e0100102200b71e00021011001fd3531013e1022001101e10e21010101012fd5fd0e31401401010,0x2010e3101022001101e1021121fd6061e0b211b212fd354212fd0cbfd389fd0cbfd3b92e61212fd6071e1b21b21212e0121211fd13611211212122122121211,0x2112e7fd60811221e02e0fd6092e01e7bdfd60abdfd60b1e12e1bd1b4d01e022bd1ed711bd121e1f2921e17f3e1414fd60cfd194147fd0b87fd0b81478797978,0x7b51e1bdb422aa7c122d311717d071d07e1bd1e1727ae021e171fd4c81e221a117171e2212711bd2a722fd607121f29fd3571bdfd60dd3bdfd0ccfd0cc31171e,0xf802e1bd1911221e3bd121e1fd60e2131171783183b4383b438383383311327321e138148f581431181e321a1147c4143817131e22121e0381e139228a382231,0xe1328a3822fd608121fd60ebdfd60fbdd31eb2e1bd18fd3581fd0cdfd0cd511bd1eb22bd1e421e1215b459595b45914146c7145fd19559141e0591e19822aa5a,0x22511615951959559551192a521e161151e321a115151e221291e1525ae0221210202010e010e2202021121b5011001f831013e101101e10e21010e211011010,4752158244274660]) c l7 n7
 have l8_7:=lSF2 rd8_7 1122 rx7 (dH rP 796 52 [0x1ef0021e0b51e3fd35a1e0fd0cefd38afd0cefd3ba2e11e2f291ef012e11fd60e1e221022fd1622b402011002fd35b202fd0cffd38bfd0cffd3bb01102e102a0,0x4020204022902280204010202e1cd01e040e2101020e020112021102020e220201102e10211011236362292e03e12b42e292e935532c7242e042ea42e042e8a2,0xed1212e212e537372282e382b4223e12ec42fd6102438832e642e042ed82e01212e412ef20121fd6060202010e010e2202021e201e1001101e4011001fd35c10,0x13e10110e310101001001010e21102e0fd6092e1d622a112212e112a2e11e12121e6212e1b211b212fd35d212fd0d0fd38cfd0d0fd3bc2e11e1b21b212212a11,0x2121212e21e3bc1bcb41e6fd611171e0211bc1fd35e1e3bc221e5fd612fd38ffd613fd3be1e2bc1bc2e11e3fd5971e121e0bc11717bcfd196fd35f7bc1bc7e1b,0xc1e17227bc22fd614fd19414147f3e147fd1967fd1961478797978bcb41e17b5227b5bcb4221e171fd4ca1e221fd565117171e2212711fd5a82fd5c67221211f,0xd611151ebfd6151fd61581e02fd3621fd38dfd3bfbcfd38fbcfd6161fd1971ef20fd59a1e122fd59a1f3f1e22e11e0251161595195595595b4595b4595191992,0x9521e16115116c71459141e121fd566115915fd1981459145fd1981e22121e0991e09152259229981e091fca59225a982e012117131e6fd61591e0fd6151e32f,0xd3631bcfd617bcfd3befd38efd3c01fd1991ef20ba1f3f1e22e1ba1e1221e0231171783183b4383b438338338311327321e138148f581431181e321fd5671147,0xc4143817c41381e22121e0381e139228a382231e1322832e0121]) c l7 n7
 have l8:=(LNa (LNa (LNa l8_0 l8_1) (LNa l8_2 l8_3)) (LNa (LNa l8_4 l8_5) (LNa l8_6 l8_7)))
 have l9:=lSF2 rd9 460 rx8 (dH rP 3028 91 [0xb5b5b04b5b0e0d9b04b0c3b54b0b5c3b5c3b511fd162b5c3b5c34b5b54e1b04b0b0f1d41414b04b0b0f2b44b04b04b04b0b0f5d4b0b0f0d4b01f404b01f2d4b0,0xb0fce4b0b0f1e4b04b04b041414b04b0f1311f5ef2ef14f5af15f161f5b1b0e0b5e0b0b0d9e1b0b0f5cf1ffd1c7fcffd1c9c7fd1cafd1cbf86d8f5ff04f3ecdf,0x60f40f2ff30f8df43fd1d2f31fd1d4fd1d5b5b5b0b0b5b5b0b5bec3b5b0d9b5c3c3b5c3f8eb5c3b5f86b5c3b5c3b0e1f8fb0fd1d8f90f91b0fd1dbb0f3eb0f61,0xb0fd1ddfd1defd1dfb0b0d9b0d9b0d9b0d9b0d9b0d9f92f93fd1e2f94fd1e4f44f95f96fd1e8fd1e9fd1eaf97b5c3b5c3bed9d9b5c3c3b5c3fd1ecb5c3b5f0ab,0x5c3b5c3befd1edfd1eebefd1eff62f45f63f20fd1f4f02f02f64f65fd1f7fd1f8bef98bef66befd1fbbef0abefd1fcbefd1fdf67fd1fff99fd201f21fd203f9a,0xf46f68f22f47f32b5c3b5c3b5bec3b5bef57b5b5c3b5b58f338f27f33b5c3b5c3b5c3b5c3bef57f57be89988fd20b9b09c78b0f69f9bcdcdfd20efd20ff6af9c,0x89988b09f579b08f57bef57bef57bef57bef57b5e0898989898f409f348f9d9d88f9e9f358f6b9f9ff6cfd219fd21af6d8f33f578f1f9b08b09fd21c8b09f278,0xf279b0b5e08d89fd21d8cf9f408fa09fd21f8fd2209fd221b5c3c3b5c3f8eb5bec3f27fd1ecb5f27bef27b5b58f33b5b5c3b5c3b5fd131b5c3b5c3bef27f27be,0x8998fa1fa2fd12ffd12ffd224fd225fd226fd2278998bef27bef27bef27bef2789898989f48f36f49fd22bb511c31bec3b51c3b5c3b5c3b5b5c31b5d8e22c3b5,0x21e1fd22c1f371e3f041b01cd1b021fd22e11fd19d1fd19d1e2b01fd19d1b01fd19d1212fd22f1fb81f23f4af38f6e1f341cff6ffd2362f70fd23821b5b52fa3,0x121f4b2f721f4c2fd23d1f73b5c3b5c3b5bec3b5bef28b5c3b5c3b5c3b5fd13db5b5c3b5b5c3fbac3fc6fbabef28f28befd240fd241fd242fa4fd244f74fd13a,0xfd13af75aaf76fd248fd249ab0af31fd24ab0bef28bef28bef28bef28beaaf28beb0af28ab0f28f28f4dfd24cf4efd24efa5af77af78fa6fd253fd254af35afd,0x220fd255fd256fd257aafd258fd259f40af4cad8f79fd25bb5e0c3fbaf282f30fa7b02b0f4ffd25e2b02fc62fc62b02fa0fd25ffd2602f9ffd261fa82d82fd26,0x32f732f402b5e0c3b5c32bec3b52fc6b5c3b5c3b522f292b5c3fbab5b5c32fc6fc62f7af50f51fd267fd26822fd1442faafab22fc62fc62e5f7b22f7c2facfd2,0x6efad2fd2702e18b58fd2718b58f1f8b08f8f8fcbfd1ef8b0fcb8e2fd22c8fd19f8fd2408f7ac7e08b0c4fcb8fc7b0b08b0b08fd272fd273f048cdfd274fd275,0x8fd276fd277fd2788faefd27afd27bb0e3fafc7c78b0fb0b0fd16db0f7db0f7eb08c4b08b0fcbb0fcbb0fcbb0fcb8fd2808fd2818fd2828fb2f7ff52f53f8094,0xb04b0fd1d84b0f6294b09e2b5b0c34b04b59fd288b0fd289911fd13b9fd2419f504e1b0b0faf9b04b04b0b01414b04b0b0fd28a4494b04b0b0d94b04b04b0b0f,0xb341414b04b09c7b0f81fd28d119fb4fd28f9fb591f044b01fd2914b0b0fd2924b0b0fd2934b0fd2941fd29519b59fd2969c79b5c7c7fcb9b0c7fd1a09c7b0b0,0x9b0b09c7c7f049cdc7fd2979c7c7fd2989c7c7fd2999b0f1d9f90f919fd1a0f459b0fd1a09e2f379fd1589fd2429f51b0e1c7c79b0e0fb6fd29ab0f58b0f54b0,0xfd29cfd29dfd29eb0b099fd1a0b0fd1a0b0fd1a0b0fd1a0b0fd1a0fbc9fd2a09fd2a19fd2a29fd2a3fd2a4fbdfd2a64b58fd2a74b08b54b0b04b04b04b04b08b,0xfcb4b01fd2a84b01f044b0b0fd2a94b0b0fd2aa844b04b0f6384b08e211fd1a18fa48fd2674e18b04b0e0fb61414b04b044b04841414b04b08fd2ab11fd2acf,0xd2ad8fd2ae8fd2affd2b01fd2b11b7b51f401b5b7d8f1111fd1db1fd1a2f20f111fd1a2f11f69f11fa1b711b7f11fd244f11fd2681cdcd1b01fd1a21f881b0b7,0xfd2721fd2b2b7c71fd2b31b0b0b7fd2b41fd2b5b7fbe1fd2b71e1fb01fd29a11b0f041cd1b0fd2b81fd2b911fd1a21fd1a21e2fd1a21fd1a2b711b7fd2bafd2b,0xbfd2bcfd2bdb7fd2be1b71fd2bfb044b04b0fd1f4b04b0f87f9bf87fa2f8711fd162b0b54b04b5b0fd2c02f74f8724e1b04b041b0f041b04b04b0b024b0b0fd2,0xc144b04b041414b04b04b04b04242fd2c211fd2c3b0fd2c44b04b0b0fd2c52fd2c6fd2c721cdb021212fd2c84b02fd2c94b02b5fd2cafd2cbc6b52f30c6b0b0f,0x612fd1a3f64c62fd1a3c6fd20ec6fd224c622fd1652f75c62fd2ccfbff1c2b02fd1a32fd1382b02fd276fd2cefd2cf2c7fd2d0fd2d12fd2b42f042cd2fd2d22b,0xb02b0b02f7db0f54b0fd2b822b0e0fd2d3fd2ccfbf2b02fd1a32fd1a32e5fd2d422fd2d52fd2d6fd2d72e0fd2d822fd2d9b04b04b0fd1dd4b0f65b04b0dcfd2,0xfdcfd225dc11fd127dcaafaab0b54b04b5b0fd2da44b04b04b04b0b0fd29c414b01fd1a54b0b0fd2d3ab04b04b0b04b04b041414a4b04b0b0d94b04b04b0b0f,0xd2dbfd2dc11fd2ddfd2deaafd2dfb0fd2e04b04b0b0fd2e1fd2e2fd2e31afd2e411f04b0f044b04b01fd2e5b0fd2e6af1cb0b5b5fd2e7fd2e8af31b5b5fd2ccf,0xbffd1a3ab0f1cf1caf1cb0b0afaefd2e9fd2eaac7fd2ebfd2ecafbefd2edf04acdfd2eefd2efab0b0b5b0f2bb5fd1defd1dfb5f1cfd1f7b5b0f1cb5f6ab5fd22,0x6b5fd22eb5fd16ab5ab5fabb0b0f1cb0f1cb0f7eb0fd28afd29dfd29eb0fd2b9b0fd2c1dbdbb0fd2ccfbfab0e0fd2f0b0f1cb0f1cb0f1cb0f1cb0aaf1cfd2f1f,0xd2f2fd2f3fd2f4fd2f5aafd2f6fd2f7afd2f8afd2f9fd2fa4b5b0fd2fb4b0b0b54b0b04b04b04b04b04b0b0fd2fc4b0b0fd2fd4b01fd2fe4b01f042b0fd1a3b0,0x44b04b0fd1f8b04b0f10f9cf10fd227f1011fd16f2f76f1024e1b04b0414142b04b0e0fd2f04b04b041414242fd2ff11fd3002fd301fd30222fd30312fd30418,0xf138f928f59f678c4f598b58f408b58d88e2fd22f8b78f4d8f7bc4f59f59c48fd272fd305b0fd306fd3078b08f81fd28dfbc8fd2abb7fd2c2fd16db7fd2d4fd2,0xdcfd2f1fd2ff8b0c4f59fd308fd309c4b0f59d98fc78c4c48b7f59c4b7c4f59c4f598cfcfb7cfdd8fc0fd30bfd30c8fd30dfd30efd30ffd310fd311fd3128cfb,0x7cf8fd3138fd314b7fd315fd316b7fd317fd318911f931fd1a7fd1ff91fd1a79e21fb81fd1a8fd1a89b51f341b59fd3192fd24c921e1fd280191e3f041b01cd1,0xb021fd2f21191fd1a71e2b01fd1a71b01fd1a71212fd310fd311fd3121cf9cf9ddcf29fd31a21cfcf21212fd31b1fd31c2fd31d1fd31e1b58fd31f1cf8b51cd1,0xb01b01f041b01fd1a91fc71b08cff591cffd1a71cf2fd3201cf2fd321811fd1e21fd1a9f9981fd1a98e211fd1312f4e821e181fd2a01e221fd2f311c4181e221,0x28cf1cff09e02fd322822fd323121fd3249b59f409d89b59c7cfb09b0cffd3259b0dddd9ddddb09cffd1a7b7cff599cfcffd3269cfcffd3279f5e9f949ddfd20,0x19dddd9e2f23f4a9b7fd1aa9fd24e9f7cdde1fd2819fb49fd2acfd2adb7fd2c3f58b7fd2d5fd2ddfd2f4fd300dd99ddb7ddddb7dde1b7cf9cff09e0fd3289fd3,0x299b7fd32ab7fd32b8f2e8fd1e42fd1abf2182fd1ab2b58fd32c8b52fa08e222fd1ac2fa5822fd1abfd1ab22fd276fd32db0fd32efd32ffd330fd331fd332fd3,0x332b08fd28ffd2a18fd2ba22fd1662fd2defd2f522b02fd1ab2b02fc72c4282e58fc1f892fc02fd3352cf2fd3362fc2fd1ae822fd328fd338fd339fd33a8fc12,0xfc22e19f149f449f2afd2039f25f2a9e2f709d89af77afacfd26e9b5af35ab59fd33bf25f2af2af25fd28299fd2aefd2bbfd2c6fd15efd15efd2d6aafd301fd3,0x3cfd33dab0ac7fd33eb0f2599f2af25f2af25f2af25aaf2af25b0af2aab0f2af2afd3139fd3229fd338fd339fd33aafd33f9fd3409fd1aefd340fd341aafd342,0xfd343fd344fd345fd346afd31cacffd347fd348fd349fd34aaf89fd33f8b58fd34b8fd2208b58faefd34cb08b0fd34dfd34e8b0c4f898fc7c4b08fc1fd1ab8fd,0x30dfd34ffd3508cffd351fc3afd33ff2a8f5a8f958f89f9a8c4f898e2fd2388fd1b08a8fadc4f89f89c48fb5fd2a28fd2bcfd2c7fd18cfd18cfd2d7aafd3028c,0x4c48c4f89c4f89c4aaf898fd31a8fd3298fc1afd33ffd353fd354fd355fd356aafd3572b59fd3582f9f9b52c7f83b02b0fd35afd35b2b02fd1ae2fd1382b09fd,0x340f2a2cf2fd35c2fd31e2fd35d2fc2fd1ab9f159f962fd1aef4692fd1ae9e222fd1602f78fa692fd2702fd1aefd1ae2fb299fd2affd2bd22fd1672fd2dffd2f,0x62292fd1ae2e5fd3142292fc29fd340fd353fd354fd3552e1d5f16d5fd1e82f41f68d52f41d5f6cd5f482b5fd35ef40d5b52d8b72fa32b7fd1082fd257d522f4,0x1f412f7ffd294fd2a3fd2b02fd2b4fd35fb0fd360f04fd361fd362fd363fd3642b0b7fd2be22fd136b72fd2e2fd2e3fd2f72fd3032f412f412b02f41fd365fd3,0x662b0f41d92fd13822f4122f412e2fc0f84fd368fd369fd36a2cfb7fd31522fd323b72fd341fd35622fd36bfcc2fd36cfcd2fd36dfd36e2fd36b2fd36cd011fd,0x1e91fd1b4f22d01fd1b4d0fd219d0f36d011fd13d2aa2d0b51f4c1b5fd36ffd3701e1f521fd2a41e22fd2d81afd2f811f041b01cd1b01fd1b41fd1b41e22121b,0x1fd1b41b01fd1b4fd31611fd32a2aa2fd371fd3721fd31c1cffd373fd3742fd36dfd36e2fd3751fd3761fcdfd3762fccfd375ab52f40ad82b5afbe2b0ab02fd,0x3772b02fcc2f882b0afd30d2fd378acf2fd3792fd36bf412fd375fd1b4f0bf5bf0bfd1ea2fccf47f0b2fccf0bfd21af0bf49b722b72aa22fccfcc2f53fd295fb,0xdfd2b1b722b72afd2e4a2fd3042fcc2fcc2e5b722b72aa22fd36b2fd3752fd37afd37b1b5fd37cfd37d1f73bcb51cd1b01b01f041b01fcd1fd1381b01cffd37e,0xfd37f1fd31efd380fd3811fd376fd1b42fd36cf41bc11f971fcdf32bc1fcdbcf6dbcfd22bbc1f4b1f29f292fd258bc21e1f801fd2a611fd2bf11fd10912fd2d9,0x1fd2f9fd2fa11fcd1fcd11fcd11fcd1212fd317fd31811fd324fd32b2fd342fd35722fd36c1fd3762fd37afd37b]) c l8
 have l10:=lSF2 rd10 30 rx9 (dH rP 62 49 [0xc3f1dc3f2bd9f8af5dc3d9f8ac3f0dc3f2dc3fcec3f40c3f1ec3f13d9f8af8ad9f5ef2ef14f5af15f16f04f04f5bf5cf1ffd1c7d9f8ad9f8ad9f8ad9f8ad9f8a,0xd9f8afcffd1c9fd1cafd1cbf5ff60f2ff30f8df43fd1d2f31]) c l9
 exact lSr2 rB l10
def T_raw:=12250066946397629128
def wit:Circuit:=⟨[⟨.and,[4,5]⟩,⟨.not,[6]⟩,⟨.and,[1,7]⟩,⟨.or,[8,3]⟩,⟨.not,[9]⟩,⟨.and,[0,9]⟩,⟨.or,[2,10]⟩,⟨.and,[7,5]⟩,⟨.or,[8,13]⟩,⟨.and,[3,4]⟩,⟨.or,[12,15]⟩,⟨.and,[16,14]⟩,⟨.or,[17,11]⟩],18⟩
theorem wit_legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxHeartbeats 0 in
theorem wit_ok:∀ x:Fin 6 → Bool,wit.eval (List.ofFn x)=fO T_raw x:=wOK wit_legal (by decide +kernel)
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) 13:=⟨wit,wit_legal,by decide,wit_ok⟩
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) t):13 ≤ t:=by
  by_contra! hlt;exact tS2 (T:=T_raw) (Tp:=rT) (V:=13) (p0:=32) (p1:=40) (p2:=44) (p3:=60) (by decide +kernel) (by decide +kernel) rB (by change Lw true R6 rT 11;exact rL) h hlt
end PEqualNP.Outside.V_meta_133831__k13
theorem PEqualNP.Outside.V_meta_133831__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12250066946397629128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12250066946397629128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_133831__k13.upper, PEqualNP.Outside.V_meta_133831__k13.lower⟩
