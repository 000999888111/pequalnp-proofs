import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_130945__k13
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


def WD:=[[0xcccccccccccccccc,0xaaaaaaaaaaaaaaaa,0xffffffff00000000,0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xffffffffaaaaaaaa,0xfff0fff0fff0fff0,0xaaaaaaaa00000000,0xffffccccffffcccc,0xffffffffffaaffaa,0xffff0000aaaa,0xffaaffaaffaaffaa,0xffffffffff00ff00,0xaaa0aaa0aaa0aaa0,0x5550555055505550],[4293984240,0xffffcccceeeecccc,0x3333000033330000,0xfff0fff000000000,2863311530,0x5555555500000000,4289396650,0x5555555555005500,0xffffccccaaaa8888,1431328080,0xffff0000aaaa0000,0xffccffccffccffcc,0xff00ff00aa00aa,0x55555555ffaaffaa,0xeeeeeeeeeeeeeeee,0xfff0fff0aaa0aaa0],[0x5544554455445544,0xfff0fff055505550,0xff00ff00000000,0xaa00aa00aa00aa,0xaaa0aaa0fff0fff0,4291624908,0xffffffffcccccccc,0xf000f000f000f0,0xffaaffaaff00ff00,0xffffffff55445544,0xaaaaaaaaffeeffee,0xff55ff55ff00ff00,0xff00ff00ffaaffaa,0xfff0fff000500050,0xaaa0aaa0aaf0aaf0,0xfafafafafafafafa],[1430541636,0xccccffff8888aaaa,0x55505550fff0fff0,4008636142,0xffffffffeeeeeeee,0x5555555544444444,0xffa0ffa0ffa0ffa0,0xfff0fff0ff00ff00,0x2222222222222222,0xffffccccffeecccc,0xffff0000ffaa0000,0xffff0000ffaa,0x555f555f00000000,0xffffffffaaa0aaa0,0xfffafffaaaaaaaaa,0xa000aaaaaaaaa],[0xc0c0c0c0c0c0c0c0,0xa0a0a0a0a0a0a0a,0x55554444eeeecccc,0xaaa0aaa000000000,0xc0c0c0c0c0c0c0c,0xf0f0c0c0e0e0c0c,0x5555444444444444,4008627404,0xfffffffff0f0f0f0,0xcc00cc00cc00cc,0xff55ff5500000000,0xaa00aa00aaaaaaaa,0xa0a0a0a0a0a0a0a0,0xcc00cc00cc00cc00,0xf000f000f000f000,0xff000000ff0000],[0xe0e0e0e0e0e0e0e,0xf0f0f0f0c0c0c0c,0xf000f000f000f00,0xff000000ff000000,0x55555555eeeeeeee,0xa000affaaffaa,0xeeeeeeeecccccccc,0x555f555f55005500,0xffaaffaa00000000,0xffffffff00aa00aa,0xaaaaaaaaaa00aa00,0xaaffaaffaaaaaaaa,0x8888888888888888,0xfa00fa00fa00fa,0xffffff00ffffff00,0xf0f00000f0f00000],[0xf0f00000f0f0000,0xaaaaaaaa55445544,0xfff0fff055405540,0xaaa0aaa0ffe0ffe0,0x55445544ffccffcc,4210752250,0xaaaaaaaafffafffa,0xccccffffcccceeee,0xfffffffffafafafa,0xf0f0f0f0a0a0a0a,0x5555555550505050,0xffffffff55505550,0x3333333322222222,0xf0f0f0f00000000,0x3333333300000000,0x4444444444444444],[0x5050505050505050,0xaaa0aaa000500050,0x555f555f550a550a,0xf000fffaaffaa,0xaaaa8888aaaa8888,0xffffcccc00000000,0x5550555000000000,0xfafafafaf0f0f0f0,2862656160,0xff0aff0aff0aff0a,0xff00ff00f000f0,0xff0fff0fff00ff00,0xf2f2f2f2f2f2f2f2,0xb0b0b0b0b0b0b0b0,0xcececececececece,0xdcdcdcdcdcdcdcdc],[0xfcfcfcfcfcfcfcfc,0x3030303030303030,0xccc0ccc0ccc0ccc,0xcc0ccc0ccc0ccc0c,0xc0ccc0ccc0ccc0cc,0x3322332233223322,0x5500550055005500,0x3300330033003300,0xaaa0aaa055405540,0x555f555fffaaffaa,0x555f555faaaaaaaa,56076523566916,0x5555554455005500,4289396616,0xfff5fff5ffa0ffa0,0xffffccccffaacc88],[0xaaaaaaaa55505550,0xffffffccffaaff88,0xfff0fff0ffa0ffa0,0xfff0fff0ffaaffaa,0xff00ff00440044,0xaa00aa00ee00ee,0xfff0fff0fffafffa,0xff55ff55aa00aa00,0xe0e0e0e0c0c0c0c,0xffccffccaa88aa88,0xf0f0f0f0e0e0e0e,0x3333333332323232,0xff00ff00fa00fa,0xff0fff0fff0aff0a,0xffff0000ffff5550,0xff00ff00aaaaaaaa],[0xfff5fff5fff0fff0,0xd0d0d0d0d0d0d0d0,0xf4f4f4f4f4f4f4f4,0xc4c4c4c4c4c4c4c4,0x8c8c8c8c8c8c8c8c,0xaeaeaeaeaeaeaeae,0xa2a2a2a2a2a2a2a2,0xbabababababababa,0x8a8a8a8a8a8a8a8a,0xe0e0e0e0e0e0e0e0,0xffc0ffc0ffc0ffc0,0xff0cff0cff0cff0c,0xfcf0fcf0fcf0fcf0,0xf0fcf0fcf0fcf0fc,0xccc0ccc0ccc0ccc0,0xeaeaeaeaeaeaeaea],[0xfcccfcccfcccfccc,0xaaa0aaa0aaa0aaa,0xaa00aa00aa00aa00,0x5555550055555500,0xfff00000fff0000,0xfff00000fff00000,0xff0fff00ff0fff00,0xf0fff0f0f0fff0f0,0x555f444ceeeecccc,0x55557777aaaaaaaa,0x55555555fafafafa,0xaaaa888800000000,0xffffcccceeefcccc,0x5555777700002222,0xffffffff44444444,0xaaaabbbb00000000],[56296999660202,0xaaaaaaaaeeeeeeee,0xaaaaaaaa00002222,0xff00ffffaaffaa,0xfff0fff0ff50ff50,0x55ff55ff55aa55aa,0xff00cc00aa0088,0xffff0000aaaf0000,0xffffffffffa0ffa0,0xfffafffaffaaffaa,0xffa0ffa0fff0fff0,0xdddddddd88888888,0xfff5fff5ff00ff00,0xf5f5f5f5a0a0a0a0,0xf0f0f0f0fffafffa,0xf0f0f0f000500050],[0xccccccccaaaaaaaa,0xf0f0f0f0aaaaaaaa,0xf000f000fa00fa,0xf000f000500050,0xf000f0aafaaafa,0xf500f500f000f0,0xa000a000f000f0,0x55f555f500f000f0,0xaaafaaaf00000000,0xaaaaaaaa000a000a,0xffa0ffa0ffaaffaa,0xf5f5f5f5f5f0f5f0,0xa0a0a0a0a0f0a0f0,0xeeeeeeee00000000,0xffffffff22222222,0xdddddddd00000000],[0xfafafafa00000000,0xffffffff0a0a0a0a,0xf5f5f5f500000000,0xaa00aa00000000,0xf0f0f0f0fafafafa,0xf5f5f5f5f0f0f0f0,0xaa88aa88aa88aa88,0xffccffcc00000000,0xaaaaaaaa88888888,0xbbbbbbbbaaaaaaaa,0x88888888aaaaaaaa,0xaaaaaaaaa0a0a0a0,0xafafafafaaaaaaaa,0xa0a0a0a0aaaaaaaa]]
def WP:=[[16,17,19,20,0,21,18,23,22,24,6,7,5,25,27,28],[29,30,31,32,2,34,3,36,37,26,38,39,35,4,40,33],[41,42,43,44,45,8,47,46,48,50,51,53,49,55,54,56],[52,58,60,62,59,64,61,65,66,63,67,69,72,73,74,75],[57,76,68,70,79,80,81,82,83,77,71,78,84,85,86,87],[88,89,92,93,94,95,96,90,97,91,98,99,100,101,102,103],[104,106,108,109,111,112,113,114,115,116,117,118,119,120,121,122],[123,124,125,126,107,127,128,110,129,130,131,132,133,134,135,136],[137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152],[153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168],[169,170,171,172,173,174,175,176,105,177,178,179,180,181,182,183],[184,185,186,187,188,189,190,191,192,193,194,195,196,197,198,199],[200,201,202,203,204,205,206,207,208,209,210,211,212,213,214,215],[216,217,218,219,220,221,222,223,224,225,226,227,228,229,230,231],[232,233,234,235,236,237,238,239,240,241,242,243,244,245,246,247],[248,249,250,251,252,253]]
def s0T:=0x7e7e7e7e7e7e7e7e
def s0E:=[(0,0,1),(1,0,2),(2,0,4)]
theorem s0B:bOK s0T R3 s0E=true:=by decide +kernel
def s0t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[1,2,3,4,5,6],[0,7])
def s0C1:=t16 s0t.cuts
def s0P:=[[0,5,10,1,2,3,4,6,7,8,9,11,12,13,14]]
def s0d2:=mD WD WP 51 91 [0xf27cc3410f48410f6e410f6f41f4904f170de41f4a341f70bb1f4bbbf711bb1f0af4c4f72034f73b9f74b9f75b9]
def s0x2:=t16 s0d2
def s0d3:=mD WD WP 44 73 [0xf27103410ccc2f0110c2f3ab9f17b9103de4f0b1034f3bb91f0abb103f4c4f111034f4db9]
def s0x3:=t16 s0d3
def s0d4:=mD WD WP 4 4 [4148]
set_option maxHeartbeats 0 in
theorem s0L:Lw true R3 s0T 5:=by
 have tp:TP true R3 s0T s0t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s0T s)
 have c:=mDC2 s0B tp 0 3 6 2 4 1365 4095 [2,4,8,16,32,64] [1,128] s0C1
 have l2:=lSF2 s0d2 0 [] (dH s0P 0 0 []) c (LN0 true s0T 1)
 have l3:=lSF2 s0d3 15 s0x2 (dH s0P 18 22 [0x345611789a22b0b1b2b3]) c l2
 have l4:=lSF2 s0d4 12 s0x3 (dH s0P 12 13 [57544366727856]) c l3
 exact lSr2 s0B l4
def s1T:=0xacacacacacacacac
def s1E:=[(0,4,5),(1,0,2),(2,1,5)]
theorem s1B:bOK s1T R3 s1E=true:=by decide +kernel
def s1t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[2,3,5,7],[0,1,4,6])
def s1C1:=t16 s1t.cuts
def s1P:F (F Nat):=[]
def s1d2:=mD WD WP 4 4 [4148]
set_option maxHeartbeats 0 in
theorem s1L:Lw true R3 s1T 3:=by
 have tp:TP true R3 s1T s1t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s1T s)
 have c:=mDC2 s1B tp 0 15 4 4 16 4369 65535 [4,8,32,128] [1,2,16,64] s1C1
 have l2:=lSF2 s1d2 0 [] (dH s1P 0 0 []) c (LN0 true s1T 1)
 exact lSr2 s1B l2
def s2T:=0x8e8e8e8e8e8e8e8e
def s2E:=[(0,0,1),(1,0,2),(2,1,5)]
theorem s2B:bOK s2T R3 s2E=true:=by decide +kernel
def s2t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[1,2,3,7],[0,4,5,6])
def s2C1:=t16 s2t.cuts
def s2P:F (F Nat):=[]
def s2d3:=mD WD WP 4 4 [4148]
set_option maxHeartbeats 0 in
theorem s2L:Lw true R3 s2T 4:=by
 have tp:TP true R3 s2T s2t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s2T s)
 have c:=mDC2 s2B tp 0 15 4 4 16 4369 65535 [2,4,8,128] [1,16,32,64] s2C1
 have l3:=lSF2 s2d3 0 [] (dH s2P 0 0 []) c (LN0 true s2T 2)
 exact lSr2 s2B l3
def s3T:=0x2c2c2c2c2c2c2c2c
def s3E:=[(0,4,5),(1,0,2),(2,1,5)]
theorem s3B:bOK s3T R3 s3E=true:=by decide +kernel
def s3t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[2,3,5],[0,1,4,6,7])
def s3C1:=t16 s3t.cuts
def s3P:=[[0,1,2,3]]
def s3d1:=mD WD WP 6 10 [66409417524]
def s3x1:=t16 s3d1
def s3d2:=mD WD WP 11 21 [0xcc34f010bbf17b9f3bb9]
def s3x2:=t16 s3d2
def s3d3:=mD WD WP 4 4 [4148]
set_option maxHeartbeats 0 in
theorem s3L:Lw true R3 s3T 4:=by
 have tp:TP true R3 s3T s3t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s3T s)
 have c:=mDC2 s3B tp 0 31 3 5 32 1057 32767 [4,8,32] [1,2,16,64,128] s3C1
 have l1:=lSF2 s3d1 0 [] (dH s3P 0 0 []) c (LN0 true s3T 0)
 have l2:=lSF2 s3d2 2 s3x1 (dH s3P 2 2 [1]) c l1
 have l3:=lSF2 s3d3 4 s3x2 (dH s3P 4 4 [291]) c l2
 exact lSr2 s3B l3
def s4T:=0x2828282828282828
def s4E:=[(0,2,3),(1,1,3),(2,1,5)]
theorem s4B:bOK s4T R3 s4E=true:=by decide +kernel
def s4t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[3,5],[0,1,2,4,6,7])
def s4C1:=t16 s4t.cuts
def s4P:=[[0,1,2,3]]
def s4d1:=mD WD WP 6 14 [0xf27f174f0bf014]
def s4x1:=t16 s4d1
def s4d2:=mD WD WP 12 22 [0xf27134f01b9f17104f0bb9]
def s4x2:=t16 s4d2
def s4d3:=mD WD WP 4 4 [4148]
set_option maxHeartbeats 0 in
theorem s4L:Lw true R3 s4T 4:=by
 have tp:TP true R3 s4T s4t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s4T s)
 have c:=mDC2 s4B tp 0 63 2 6 64 65 4095 [8,32] [1,2,4,16,64,128] s4C1
 have l1:=lSF2 s4d1 0 [] (dH s4P 0 0 []) c (LN0 true s4T 0)
 have l2:=lSF2 s4d2 2 s4x1 (dH s4P 4 4 [257]) c l1
 have l3:=lSF2 s4d3 4 s4x2 (dH s4P 4 4 [291]) c l2
 exact lSr2 s4B l3
def s5T:=0x2aac2aac2aac2aac
def s5E:=[(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s5B:bOK s5T R4 s5E=true:=by decide +kernel
def s5Z:=[(255,3,[0,1,2],false),(3855,3,[0,1,3],false),(52428,4,[2,3,0],true),(43690,5,[1,2,3],false),(61455,4,[0,1,2],false),(50115,4,[0,1,3],false)]
def s5C:=uC [0,1,2,69798019,4,7933059,7933571,32835,33859,5,65603,66627,67651,68163,68675,69187,3]
def s5t:Tb:=(s5C.map (mC true s5Z),[],[[]],[2,3,5,7,9,11,13],[0,1,4,6,8,10,12,14,15])
def s5C1:=t16 s5t.cuts
def s5P:=[[0,1,2,3,13,17,18,7,19,21,22,23,8,11,16,20],[24,9,10,25,27,28,30,14,15,4,5,6,26,12,29,31],[32,33,34,35,36,37]]
def s5d2:=mD WD WP 8 18 [0xf16b6f0a4f11b6f184]
def s5x2:=t16 s5d2
def s5d3:=mD WD WP 37 64 [0xf161f0a74b6f0a024f111f1874f11b6024b6f18034f16b6bbf4e1074b60f19c2]
def s5x3:=t16 s5d3
def s5d4:=mD WD WP 108 34 [0x1032f774f161f0a3241f0a02741032f784f111f18324f1110274d2f111024103f79b11f180374103f7a24f1610374f16f1f1034f4e1032410f1974b6032c2b60,0x3241f7bb91f4fbb1f4fc21f500bb1f50c2]
def s5x4:=t16 s5d4
def s5d5:=mD WD WP 33 51 [0x1f0a0324f111bb1f18bbf161bb10f19c2103274d210324f1fb9]
def s5x5:=t16 s5d5
def s5d6:=mD WD WP 5 5 [66340]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5L:Lw true R4 s5T 7:=by
 have z:∀ s∈s5Z,SP true R4 s5T s:=zS 0 s5B s1B s1L (zS 0 s5B s1B s1L (zS 2 s5B s2B s2L (zS 1 s5B s0B s0L (zE 2 3 s5B s3B s3L (zE 1 2 s5B s4B s4L (zN))))))
 have tp:TP true R4 s5T s5t:=mTP2 z
 have c:=mDC2 s5B tp 17 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) [4,8,32,128,512,2048,8192] [1,2,16,64,256,1024,4096,16384,32768] s5C1
 have l2:=lSF2 s5d2 0 [] (dH s5P 0 0 []) c (LN0 true s5T 1)
 have l3:=lSF2 s5d3 2 s5x2 (dH s5P 5 6 [5598725]) c l2
 have l4:=lSF2 s5d4 8 s5x3 (dH s5P 45 54 [0x560511800b482908011a52b003b530b00be3b56b49a1bf110c000]) c l3
 have l5:=lSF2 s5d5 21 s5x4 (dH s5P 178 97 [0x1371171211051021e02681b133b111220b4b60b12b1b1122192ab003b700b7020b501002920e0b80b233b2001c1b6122b22b2b2620220b9ba03c2002c3001001,0xbb004e2c4c5343478ab8b9c62b6210bb10e01e031bc112211c7c800141bc1b00110030bd002200c9ca040e0bd0ba0010]) c l4
 have l6:=lSF2 s5d6 8 s5x5 (dH s5P 24 32 [0xb3227b37b37b37b37526282b429ab0b5]) c l5
 exact lSr2 s5B l6
def s6T:=0x1e1e1e1e1e1e1e1e
def s6E:=[(0,0,1),(1,0,2),(2,0,4)]
theorem s6B:bOK s6T R3 s6E=true:=by decide +kernel
def s6t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[1,2,3,4],[0,5,6,7])
def s6C1:=t16 s6t.cuts
def s6P:=[[0,1,2,3,4]]
def s6d1:=mD WD WP 3 4 [52276]
def s6x1:=t16 s6d1
def s6d2:=mD WD WP 13 22 [0x1cc340b9b9f010b9f3a1bb]
def s6x2:=t16 s6d2
def s6d3:=mD WD WP 4 4 [4148]
set_option maxHeartbeats 0 in
theorem s6L:Lw true R3 s6T 4:=by
 have tp:TP true R3 s6T s6t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s6T s)
 have c:=mDC2 s6B tp 0 15 4 4 16 4369 65535 [2,4,8,16] [1,32,64,128] s6C1
 have l1:=lSF2 s6d1 0 [] (dH s6P 0 0 []) c (LN0 true s6T 0)
 have l2:=lSF2 s6d2 1 s6x1 (dH s6P 2 2 [0]) c l1
 have l3:=lSF2 s6d3 5 s6x2 (dH s6P 5 5 [4660]) c l2
 exact lSr2 s6B l3
def s7T:=0x1a1a1a1a1a1a1a1a
def s7E:=[(0,0,1),(1,4,6),(2,0,4)]
theorem s7B:bOK s7T R3 s7E=true:=by decide +kernel
def s7t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[1,3,4],[0,2,5,6,7])
def s7C1:=t16 s7t.cuts
def s7P:=[[0,1,2,3]]
def s7d1:=mD WD WP 6 10 [134373932084]
def s7x1:=t16 s7d1
def s7d2:=mD WD WP 13 23 [0x1cc34f3a1bb1f0abbf4d1bb]
def s7x2:=t16 s7d2
def s7d3:=mD WD WP 4 4 [4148]
set_option maxHeartbeats 0 in
theorem s7L:Lw true R3 s7T 4:=by
 have tp:TP true R3 s7T s7t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s7T s)
 have c:=mDC2 s7B tp 0 31 3 5 32 1057 32767 [2,8,16] [1,4,32,64,128] s7C1
 have l1:=lSF2 s7d1 0 [] (dH s7P 0 0 []) c (LN0 true s7T 0)
 have l2:=lSF2 s7d2 2 s7x1 (dH s7P 2 2 [1]) c l1
 have l3:=lSF2 s7d3 4 s7x2 (dH s7P 4 4 [291]) c l2
 exact lSr2 s7B l3
def s8T:=0x3ec03ec03ec03ec
def s8E:=[(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
theorem s8B:bOK s8T R4 s8E=true:=by decide +kernel
def s8Z:=[(21845,4,[1,2,3],false),(43690,4,[1,2,3],false),(13107,4,[0,3,2],false)]
def s8C:=uC [101255296,1,0,67648,2,69184]
def s8t:Tb:=(s8C.map (mC true s8Z),[],[[]],[2,3,5,6,7,8,9],[0,1,4,10,11,12,13,14,15])
def s8C1:=t16 s8t.cuts
def s8P:=[[1,4,2,6,0,3,5,7,8,9]]
def s8d3:=mD WD WP 5 7 [20938020]
def s8x3:=t16 s8d3
def s8d4:=mD WD WP 20 26 [0x10f19324103274d210324f1fb9]
def s8x4:=t16 s8d4
def s8d5:=mD WD WP 5 5 [66340]
set_option maxHeartbeats 0 in
theorem s8L:Lw true R4 s8T 6:=by
 have z:∀ s∈s8Z,SP true R4 s8T s:=zS 0 s8B s7B s7L (zS 1 s8B s6B s6L (zS 0 s8B s3B s3L (zN)))
 have tp:TP true R4 s8T s8t:=mTP2 z
 have c:=mDC2 s8B tp 6 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) [4,8,32,64,128,256,512] [1,2,16,1024,2048,4096,8192,16384,32768] s8C1
 have l3:=lSF2 s8d3 0 [] (dH s8P 1 1 [4]) c (LN0 true s8T 2)
 have l4:=lSF2 s8d4 1 s8x3 (dH s8P 12 12 [2555807662118]) c l3
 have l5:=lSF2 s8d5 4 s8x4 (dH s8P 16 19 [0xe120020e5201e73789]) c l4
 exact lSr2 s8B l5
def s9T:=0xae00ae00ae00ae0
def s9E:=[(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
theorem s9B:bOK s9T R4 s9E=true:=by decide +kernel
def s9Z:=[(52428,4,[0,2,3],false),(13107,4,[0,2,3],false),(43605,4,[1,0,2],false)]
def s9C:=uC [0,1,32833,33344,2,33856,33857,65600,65601]
def s9t:Tb:=(s9C.map (mC true s9Z),[],[[]],[5,6,7,9,11],[0,1,2,3,4,8,10,12,13,14,15])
def s9C1:=t16 s9t.cuts
def s9P:=[[0,1,4,12,9,10,11,2,3,5,6,7,8,13,14,15],[16,17,18]]
def s9d3:=mD WD WP 17 26 [0xf281034f7e0324b7b9d2f1f104]
def s9x3:=t16 s9d3
def s9d4:=mD WD WP 46 66 [0xf1710324103deb1f0b103b1f3bb9f7fb91032b4410f19324103274d210324f1fb9]
def s9x4:=t16 s9d4
def s9d5:=mD WD WP 5 5 [66340]
set_option maxHeartbeats 0 in
theorem s9L:Lw true R4 s9T 6:=by
 have z:∀ s∈s9Z,SP true R4 s9T s:=zS 2 s9B s3B s3L (zS 0 s9B s4B s4L (zE 0 3 s9B s3B s3L (zN)))
 have tp:TP true R4 s9T s9t:=mTP2 z
 have c:=mDC2 s9B tp 9 2047 5 11 2048 17600780175361 0x7fffffffffffff [32,64,128,512,2048] [1,2,4,8,16,256,1024,4096,8192,16384,32768] s9C1
 have l3:=lSF2 s9d3 0 [] (dH s9P 0 0 []) c (LN0 true s9T 2)
 have l4:=lSF2 s9d4 4 s9x3 (dH s9P 34 36 [0x1781024019a1001b0b10125012610103013]) c l3
 have l5:=lSF2 s9d5 10 s9x4 (dH s9P 21 29 [0xe214563b2b322010e510b4b5b6b7]) c l4
 exact lSr2 s9B l5
def s10T:=0x2ec02ec02ec02ec
def s10E:=[(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s10B:bOK s10T R4 s10E=true:=by decide +kernel
def s10Z:=[(13107,4,[0,2,3],false),(3855,4,[0,1,3],false),(43690,4,[1,2,3],false)]
def s10C:=uC [0,1,2]
def s10t:Tb:=(s10C.map (mC true s10Z),[],[[]],[2,3,5,6,7,9],[0,1,4,8,10,11,12,13,14,15])
def s10C1:=t16 s10t.cuts
def s10P:=[[0,1,2]]
def s10d5:=mD WD WP 5 5 [66340]
set_option maxHeartbeats 0 in
theorem s10L:Lw true R4 s10T 6:=by
 have z:∀ s∈s10Z,SP true R4 s10T s:=zS 0 s10B s4B s4L (zS 0 s10B s3B s3L (zS 1 s10B s6B s6L (zN)))
 have tp:TP true R4 s10T s10t:=mTP2 z
 have c:=mDC2 s10B tp 3 1023 6 10 1024 0x4010040100401 0xfffffffffffffff [4,8,32,64,128,512] [1,2,16,256,1024,2048,4096,8192,16384,32768] s10C1
 have l5:=lSF2 s10d5 0 [] (dH s10P 12 17 [0xe31e1212e10e71e1]) c (LN0 true s10T 4)
 exact lSr2 s10B l5
def s11T:=0xefaf0000efaf0
def s11E:=[(0,8,9),(1,16,18),(2,0,4),(3,1,9),(4,1,17)]
theorem s11B:bOK s11T R5 s11E=true:=by decide +kernel
def s11Z:=[(5570645,4,[1,2,4],false),(572662306,4,[2,3,4],false),(3435973836,6,[0,2,3,4],false),(252645135,6,[0,1,4,3],false),(858993459,6,[0,2,3,4],false)]
def s11C:=uC [0,1,135893634,72259,102980,102978,104004,104002,73283,2,4,3]
def s11t:Tb:=(s11C.map (mC true s11Z),[],[[]],[4,5,6,7,9,11,12,13,14,15,17,18,19],[0,1,2,3,8,10,16,20,21,22,23,24,25,26,27,28,29,30,31])
def s11C1:=t16 s11t.cuts
def s11P:=[[0,1,3,5,11,2,13,8,9,10,6,7,12,4]]
def s11d5:=mD WD WP 12 19 [0xf800325f3c4f1a103b1]
def s11x5:=t16 s11d5
def s11d6:=mD WD WP 14 18 [0x10325f3c4f1a103254]
def s11x6:=t16 s11d6
def s11d7:=mD WD WP 6 6 [1061460]
set_option maxHeartbeats 0 in
theorem s11L:Lw true R5 s11T 8:=by
 have z:∀ s∈s11Z,SP true R5 s11T s:=zS 0 s11B s3B s3L (zS 1 s11B s6B s6L (zS 2 s11B s8B s8L (zS 0 s11B s9B s9L (zS 0 s11B s10B s10L (zN)))))
 have tp:TP true R5 s11T s11t:=mTP2 z
 have c:=mDC2 s11B tp 12 524287 13 19 524288 (oL [0x200004000080001,0x40000800010000,0x8000100002000,281475513582592]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,127]) [16,32,64,128,512,2048,4096,8192,16384,32768,131072,262144,524288] [1,2,4,8,256,1024,65536,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648] s11C1
 have l5:=lSF2 s11d5 0 [] (dH s11P 5 5 [5376]) c (LN0 true s11T 4)
 have l6:=lSF2 s11d6 2 s11x5 (dH s11P 62 74 [0x20e4b112200b231b2151533202e10e06060e3a115b0531277260e270e0b0a00ab0700600]) c l5
 have l7:=lSF2 s11d7 2 s11x6 (dH s11P 49 51 [0x180190140410e210113819203819019313804420424240b106]) c l6
 exact lSr2 s11B l7
def s12T:=0xeeeeef00eeeeef0
def s12E:=[(0,8,9),(1,8,10),(2,0,4),(3,1,9),(4,1,17)]
theorem s12B:bOK s12T R5 s12E=true:=by decide +kernel
def s12Z:=[(1431655765,7,[1,2,3,4],false)]
def s12C:=uC [0]
def s12t:Tb:=(s12C.map (mC true s12Z),[],[[]],[4,5,6,7,9,10,11,13,14,15,17,18,19,21,22,23,25,26,27],[0,1,2,3,8,12,16,20,24,28,29,30,31])
def s12C1:=t16 s12t.cuts
def s12P:=[[0]]
def s12d7:=mD WD WP 6 6 [1061460]
set_option maxHeartbeats 0 in
theorem s12L:Lw true R5 s12T 8:=by
 have z:∀ s∈s12Z,SP true R5 s12T s:=zS 0 s12B s5B s5L (zN)
 have tp:TP true R5 s12T s12t:=mTP2 z
 have c:=mDC2 s12B tp 1 8191 19 13 8192 (oL [4504149450301441,0x200100080040020,563018681287680,0x40020010008004]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,127]) [16,32,64,128,512,1024,2048,8192,16384,32768,131072,262144,524288,2097152,4194304,8388608,33554432,67108864,134217728] [1,2,4,8,256,4096,65536,1048576,16777216,268435456,536870912,1073741824,2147483648] s12C1
 have l7:=lSF2 s12d7 0 [] (dH s12P 2 5 [61361]) c (LN0 true s12T 6)
 exact lSr2 s12B l7
def s13T:=0xeac8eac8eac8eac8
def s13E:=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s13B:bOK s13T R4 s13E=true:=by decide +kernel
def s13t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
def s13C1:=t16 s13t.cuts
def s13P:F (F Nat):=[]
def s13d3:=mD WD WP 5 5 [66340]
set_option maxHeartbeats 0 in
theorem s13L:Lw true R4 s13T 4:=by
 have tp:TP true R4 s13T s13t:=mTP2 (zN:∀ s∈([]:F SD),SP true R4 s13T s)
 have c:=mDC2 s13B tp 0 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [8,64,128,512,2048,8192,16384,32768] [1,2,4,16,32,256,1024,4096] s13C1
 have l3:=lSF2 s13d3 0 [] (dH s13P 0 0 []) c (LN0 true s13T 2)
 exact lSr2 s13B l3
def s14T:=0xe8e8e8e8e8e8e8e8
def s14E:=[(0,2,3),(1,1,3),(2,1,5)]
theorem s14B:bOK s14T R3 s14E=true:=by decide +kernel
def s14t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[3,5,6,7],[0,1,2,4])
def s14C1:=t16 s14t.cuts
def s14P:F (F Nat):=[]
def s14d3:=mD WD WP 4 4 [4148]
set_option maxHeartbeats 0 in
theorem s14L:Lw true R3 s14T 4:=by
 have tp:TP true R3 s14T s14t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s14T s)
 have c:=mDC2 s14B tp 0 15 4 4 16 4369 65535 [8,32,64,128] [1,2,4,16] s14C1
 have l3:=lSF2 s14d3 0 [] (dH s14P 0 0 []) c (LN0 true s14T 2)
 exact lSr2 s14B l3
def s15T:=0xeef8eef8eef8eef8
def s15E:=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s15B:bOK s15T R4 s15E=true:=by decide +kernel
def s15Z:=[(21845,3,[1,2,3],false),(13107,3,[0,2,3],false),(61455,4,[0,1,2],false),(3855,4,[0,1,3],false)]
def s15C:=uC [0,1,2,3]
def s15t:Tb:=(s15C.map (mC true s15Z),[],[[]],[3,4,5,6,7,9,10,11,13,14,15],[0,1,2,8,12])
def s15C1:=t16 s15t.cuts
def s15P:=[[0,3,2,1,5,4,6,8,9,7]]
def s15d2:=mD WD WP 7 11 [0xf51174cd0bb]
def s15x2:=t16 s15d2
def s15d3:=mD WD WP 28 39 [0xf51132410b474f5210c2cd032410c774f5310c2]
def s15x3:=t16 s15d3
def s15d4:=mD WD WP 35 42 [0x10cc3241032b44f52103241032c74f531032410274]
def s15x4:=t16 s15d4
def s15d5:=mD WD WP 5 5 [66340]
set_option maxHeartbeats 0 in
theorem s15L:Lw true R4 s15T 6:=by
 have z:∀ s∈s15Z,SP true R4 s15T s:=zS 0 s15B s1B s1L (zS 0 s15B s1B s1L (zE 2 3 s15B s14B s14L (zS 0 s15B s14B s14L (zN))))
 have tp:TP true R4 s15T s15t:=mTP2 z
 have c:=mDC2 s15B tp 4 31 11 5 32 0x4210842108421 0x7fffffffffffff [8,16,32,64,128,512,1024,2048,8192,16384,32768] [1,2,4,256,4096] s15C1
 have l2:=lSF2 s15d2 0 [] (dH s15P 0 0 []) c (LN0 true s15T 1)
 have l3:=lSF2 s15d3 2 s15x2 (dH s15P 4 4 [21828]) c l2
 have l4:=lSF2 s15d4 6 s15x3 (dH s15P 19 19 [0x354216097218467822]) c l3
 have l5:=lSF2 s15d5 6 s15x4 (dH s15P 25 26 [0x50301010406313139371182e0]) c l4
 exact lSr2 s15B l5
def s16T:=0xeeeefaf0eeeefaf0
def s16E:=[(0,8,9),(1,16,18),(2,0,4),(3,1,9),(4,1,17)]
theorem s16B:bOK s16T R5 s16E=true:=by decide +kernel
def s16Z:=[(5570645,3,[1,2,4],false),(3342387,3,[0,2,4],false),(3425946675,6,[0,1,2,4],false)]
def s16C:=uC [0,1,2]
def s16t:Tb:=(s16C.map (mC true s16Z),[],[[]],[4,5,6,7,9,11,12,13,14,15,17,18,19,21,22,23,25,26,27,29,30,31],[0,1,2,3,8,10,16,20,24,28])
def s16C1:=t16 s16t.cuts
def s16P:=[[0,2,1]]
def s16d5:=mD WD WP 6 6 [1061460]
set_option maxHeartbeats 0 in
theorem s16L:Lw true R5 s16T 6:=by
 have z:∀ s∈s16Z,SP true R5 s16T s:=zS 0 s16B s1B s1L (zS 0 s16B s1B s1L (zE 1 3 s16B s15B s15L (zN)))
 have tp:TP true R5 s16T s16t:=mTP2 z
 have c:=mDC2 s16B tp 3 1023 22 10 1024 (oL [0x4010040100401,0x4010040100401,0x4010040100401,1074791425]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) [16,32,64,128,512,2048,4096,8192,16384,32768,131072,262144,524288,2097152,4194304,8388608,33554432,67108864,134217728,536870912,1073741824,2147483648] [1,2,4,8,256,1024,65536,1048576,16777216,268435456] s16C1
 have l5:=lSF2 s16d5 0 [] (dH s16P 9 11 [966922345984]) c (LN0 true s16T 4)
 exact lSr2 s16B l5
def s17T:=0x3e3e3e3e3e3e3e3e
def s17E:=[(0,0,1),(1,0,2),(2,0,4)]
theorem s17B:bOK s17T R3 s17E=true:=by decide +kernel
def s17t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[1,2,3,4,5],[0,6,7])
def s17C1:=t16 s17t.cuts
def s17P:=[[0,1,2,3]]
def s17d1:=mD WD WP 6 10 [65637665332]
def s17x1:=t16 s17d1
def s17d2:=mD WD WP 15 22 [0xcc34f010bb03de4f0b034]
def s17x2:=t16 s17d2
def s17d3:=mD WD WP 4 4 [4148]
set_option maxHeartbeats 0 in
theorem s17L:Lw true R3 s17T 4:=by
 have tp:TP true R3 s17T s17t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s17T s)
 have c:=mDC2 s17B tp 0 7 5 3 8 4681 32767 [2,4,8,16,32] [1,64,128] s17C1
 have l1:=lSF2 s17d1 0 [] (dH s17P 0 0 []) c (LN0 true s17T 0)
 have l2:=lSF2 s17d2 2 s17x1 (dH s17P 2 2 [1]) c l1
 have l3:=lSF2 s17d3 4 s17x2 (dH s17P 4 4 [291]) c l2
 exact lSr2 s17B l3
def s18T:=0xaac0aac0aac0aac
def s18E:=[(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s18B:bOK s18T R4 s18E=true:=by decide +kernel
def s18Z:=[(43690,4,[1,2,3],false),(52428,4,[2,3,0],true),(13107,4,[0,2,3],false),(3855,3,[0,1,3],false),(255,3,[0,1,2],false)]
def s18C:=uC [0,1,2,3,4]
def s18t:Tb:=(s18C.map (mC true s18Z),[],[[]],[2,3,5,7,9,11],[0,1,4,6,8,10,12,13,14,15])
def s18C1:=t16 s18t.cuts
def s18P:=[[0,1,2,3,5,4]]
def s18d3:=mD WD WP 5 6 [11928356]
def s18x3:=t16 s18d3
def s18d4:=mD WD WP 6 6 [1061492]
def s18x4:=t16 s18d4
def s18d5:=mD WD WP 5 5 [66340]
set_option maxHeartbeats 0 in
theorem s18L:Lw true R4 s18T 6:=by
 have z:∀ s∈s18Z,SP true R4 s18T s:=zS 1 s18B s17B s17L (zS 2 s18B s2B s2L (zS 0 s18B s4B s4L (zS 0 s18B s1B s1L (zS 0 s18B s1B s1L (zN)))))
 have tp:TP true R4 s18T s18t:=mTP2 z
 have c:=mDC2 s18B tp 5 1023 6 10 1024 0x4010040100401 0xfffffffffffffff [4,8,32,128,512,2048] [1,2,16,64,256,1024,4096,8192,16384,32768] s18C1
 have l3:=lSF2 s18d3 0 [] (dH s18P 0 0 []) c (LN0 true s18T 2)
 have l4:=lSF2 s18d4 1 s18x3 (dH s18P 5 5 [262435]) c l3
 have l5:=lSF2 s18d5 1 s18x4 (dH s18P 13 16 [0xe91e121e2213435]) c l4
 exact lSr2 s18B l5
def s19T:=0xee00ee00ee00ee0
def s19E:=[(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
theorem s19B:bOK s19T R4 s19E=true:=by decide +kernel
def s19Z:=[(21845,4,[1,2,3],false)]
def s19C:=uC [0]
def s19t:Tb:=(s19C.map (mC true s19Z),[],[[]],[5,6,7,9,10,11],[0,1,2,3,4,8,12,13,14,15])
def s19C1:=t16 s19t.cuts
def s19P:=[[0]]
def s19d4:=mD WD WP 5 5 [66340]
set_option maxHeartbeats 0 in
theorem s19L:Lw true R4 s19T 5:=by
 have z:∀ s∈s19Z,SP true R4 s19T s:=zS 0 s19B s4B s4L (zN)
 have tp:TP true R4 s19T s19t:=mTP2 z
 have c:=mDC2 s19B tp 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff [32,64,128,512,1024,2048] [1,2,4,8,16,256,4096,8192,16384,32768] s19C1
 have l4:=lSF2 s19d4 0 [] (dH s19P 2 3 [226]) c (LN0 true s19T 3)
 exact lSr2 s19B l4
def s20T:=0xeeaeee00eeaeee0
def s20E:=[(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,1,17)]
theorem s20B:bOK s20T R5 s20E=true:=by decide +kernel
def s20Z:=[(4027576335,6,[0,1,2,4],false),(572662306,5,[2,3,4],false),(252645135,4,[0,3,1,4],false),(1431633920,4,[1,2,3],false),(2290649224,5,[2,3,4],false),(4042264335,5,[0,1,2,3],false),(16711935,4,[0,2,1,4],false)]
def s20C:=uC [104000,102464,32833,2,3,0,33345,33348,5,6,1]
def s20t:Tb:=(s20C.map (mC true s20Z),[],[[]],[5,6,7,9,10,11,13,14,15,17,19,21,22,23,25,26,27],[0,1,2,3,4,8,12,16,18,20,24,28,29,30,31])
def s20C1:=t16 s20t.cuts
def s20P:=[[4,2,0,3,7,5,12,11,6,9,1,13,14,15,8,16],[17,19,10,18,20]]
def s20d4:=mD WD WP 11 20 [0xf1a10f2974f2a10f20b1]
def s20x4:=t16 s20d4
def s20d5:=mD WD WP 61 88 [0xf8110325410f2927af2a10c2103f20b1f1a103b11032f82af1a10f293241032f8354f2a103f2024103f84254]
def s20x5:=t16 s20d5
def s20d6:=mD WD WP 33 46 [0x10f19325410327a10f2932af2a10c2103f20b1f1a103b1]
def s20x6:=t16 s20d6
def s20d7:=mD WD WP 6 6 [1061460]
set_option maxHeartbeats 0 in
theorem s20L:Lw true R5 s20T 8:=by
 have z:∀ s∈s20Z,SP true R5 s20T s:=zE 2 3 s20B s9B s9L (zS 1 s20B s0B s0L (zS 0 s20B s13B s13L (zS 16 s20B s4B s4L (zS 3 s20B s0B s0L (zE 2 4 s20B s19B s19L (zS 0 s20B s13B s13L (zN)))))))
 have tp:TP true R5 s20T s20t:=mTP2 z
 have c:=mDC2 s20B tp 11 32767 17 15 32768 (oL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) [32,64,128,512,1024,2048,8192,16384,32768,131072,524288,2097152,4194304,8388608,33554432,67108864,134217728] [1,2,4,8,16,256,4096,65536,262144,1048576,16777216,268435456,536870912,1073741824,2147483648] s20C1
 have l4:=lSF2 s20d4 0 [] (dH s20P 0 0 []) c (LN0 true s20T 3)
 have l5:=lSF2 s20d5 2 s20x4 (dH s20P 17 17 [0x2a7226a6227272262]) c l4
 have l6:=lSF2 s20d6 10 s20x5 (dH s20P 142 38 [0x1e72e1303735522880101181818443552e16b022b1b2b400b3003101001413e1529306a30330b501101441002b8b353300b023030b60e11010014143532b1a0b,0x60090e19011014412b9b330090e0b22b5090e0]) c l5
 have l7:=lSF2 s20d7 6 s20x6 (dH s20P 42 48 [0x11b711b70101010101011414141410147655b000b1b200b4]) c l6
 exact lSr2 s20B l7
def s21T:=0x3ffffec03ffffec
def s21E:=[(0,4,5),(1,0,2),(2,1,5),(3,0,8),(4,0,16)]
theorem s21B:bOK s21T R5 s21E=true:=by decide +kernel
def s21Z:=[(572662306,5,[2,3,4],false),(84215045,5,[1,3,4],false),(4278190335,6,[0,1,2,3],false)]
def s21C:=uC [67648,67649,2,68160,68161,0,1]
def s21t:Tb:=(s21C.map (mC true s21Z),[],[[]],[2,3,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],[0,1,4,26,27,28,29,30,31])
def s21C1:=t16 s21t.cuts
def s21P:=[[0,1,2,5,3,6,4,7,8]]
def s21d6:=mD WD WP 14 18 [0x103f2025410325f3c4]
def s21x6:=t16 s21d6
def s21d7:=mD WD WP 6 6 [1061460]
set_option maxHeartbeats 0 in
theorem s21L:Lw true R5 s21T 8:=by
 have z:∀ s∈s21Z,SP true R5 s21T s:=zS 1 s21B s0B s0L (zS 0 s21B s0B s0L (zE 3 4 s21B s8B s8L (zN)))
 have tp:TP true R5 s21T s21t:=mTP2 z
 have c:=mDC2 s21B tp 7 511 23 9 512 (oL [0x40201008040201,0x201008040201008,0x8040201008040,262657]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,134217727]) [4,8,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432] [1,2,16,67108864,134217728,268435456,536870912,1073741824,2147483648] s21C1
 have l6:=lSF2 s21d6 0 [] (dH s21P 46 51 [0x10e311001010e71e12e6446446461040161044040416162e6]) c (LN0 true s21T 5)
 have l7:=lSF2 s21d7 2 s21x6 (dH s21P 50 50 [0x303015010310315010315003301303030303151515157822]) c l6
 exact lSr2 s21B l7
def rT:=0x555f444cffeaddc8
def rE:=[(0,2,3),(1,1,3),(2,2,6),(3,0,8),(4,1,17),(5,2,34)]
theorem rB:bOK rT R6 rE=true:=by decide +kernel
def rZ:=[(0xcc000000cc0000,5,[0,2,5],false),(72340172838076673,3,[4,3,5],false),(3855,3,[1,3,0],false),(0xf0000000f00,4,[0,5,1],true),(0x303030303030303,7,[4,3,0,5],false),(0xaaaaaaaa55555555,8,[1,4,3,2,0],false),(0xf0f0f0f0f0f0f0f,8,[1,4,3,0,5],false),(0x55005500550055,4,[1,5,4,2],false),(0x1010101010101010,3,[4,3,5],false),(5519032976645,3,[1,3,5],false),(808464432,3,[4,3,0],false),(0xc0c00000c0c,5,[0,3,5],false),(0x5555555555555555,6,[1,4,3,2,5],false),(876173328588,5,[0,2,5],false),(0x3030303030303030,6,[4,3,0,5],false),(16711935,4,[0,1,2,4],false),(0x30003000300030,4,[4,0,5],false),(0x303000003030000,5,[0,3,5],false),(0x3000300030003000,4,[0,5,4],true),(4294967295,6,[1,4,3,2,0],false),(0xf0f00000f0f,7,[1,3,0,5],false),(0xff00ff00ff00ff,8,[1,4,0,5,2],false),(0x3030000030300000,4,[3,0,5],false),(0xffff0000ffff0000,8,[1,3,2,0,5],false)]
def rC:=uC [67698816,1,2,3,41485440,41485952,171904176324,149324112581,66112,141809031878,7,8,74000005,206831688389,9,214379923653,10,75732943557,67698827,173514789060,138023564,44665770180,67698829,134320782,141336058565,73538182,142881200838,15,66624,43619460,109614734,16,43619972,67136,34087557,105484420,112206469,149284201157,184717810374,66129,18,65600,73998981,144736901,33361,32832,75111046,34368,138549894,139598470,173152902,168429701,139599494,138485382,76123268,13,146310789,137960581,11144837,138023571,73959045,67698833,44665770196,74323,134732,149892468949,169482885,105484436,102990,66123,68177,112881406677,111809237717,136387205,137960069,67648,68672,169972373,22,134320772,216527407301,41485453,39425156,41485965,109614724,139532422,103492,102468,102980,132165,14,104004,134725,19,67153,74309,103509,136261,33349,34373,12,102997,0,133189,102485,110137988,38468,104021,101444,135238,67149,33873,135756,65617,65613,74821,66117,141170839,9285,105484437,134739,138309,138821,34144901,43618436,102996,137815,69201,138515093,37851796,39424660,109154965,102863508,103912084,172104326,176263829,136417940,137466516,140087957,72261,110203541,177312405,66641,66637,138023557,138024581,72773,44702871,146379925,140088469,44703383,146380437,110204565,140085892,111808661,110235797,111810197,109188757,71750,172597397,78226581,8773,5,4,102484,137303,17,103508,138327,104020,138839,135253,106581,136789,107605,21,20,23]
def rt:Tb:=(rC.map (mC true rZ),[],[[]],[3,6,7,8,10,11,12,14,15,17,19,21,22,23,24,25,26,27,28,29,30,31,34,35,38,42,46,48,49,50,51,52,54,56,58,60,62],[0,1,2,4,5,9,13,16,18,20,32,33,36,37,39,40,41,43,44,45,47,53,55,57,59,61,63])
def rC1:=t16 rt.cuts
def rP:=[[3,8,1,0,2,16,11,31,55,10,40,68,27,28,33,90],[86,35,29,93,89,41,88,12,14,100,67,101,25,4,5,39],[78,6,125,91,87,69,162,42,163,7,102,18,34,96,139,57],[107,19,95,175,98,117,13,32,99,146,126,79,23,50,22,51],[115,116,119,56,63,104,178,77,118,123,179,43,47,76,185,92],[193,181,200,202,214,206,46,49,112,184,188,196,201,245,246,161],[182,189,195,210,97,183,190,191,194,198,217,221,223,226,228,24],[240,45,300,365,75,106,108,180,192,204,205,207,216,220,222,224],[225,231,232,235,37,211,289,186,199,208,212,213,215,227,234,237],[238,243,241,244,38,267,64,319,103,165,167,168,169,170,177,17],[203,209,219,247,30,254,277,287,290,291,292,306,307,312,314,315],[330,362,395,399,413,176,15,197,48,252,253,259,268,275,278,280],[281,286,288,302,305,313,316,323,326,332,334,353,364,412,414,421],[451,164,187,229,233,239,248,250,251,255,260,272,273,276,282,294],[296,297,301,309,311,317,318,320,321,324,329,333,338,340,344,345],[363,376,381,419,429,444,445,449,218,230,58,261,264,265,266,274],[279,284,293,298,299,303,308,325,327,331,335]]
def rd2:=mD WD WP 4 7 [257208964]
def rx2:=t16 rd2
def rd3:=mD WD WP 39 61 [0xf2b7b284da97c34f540584c5f55054f852784b3f3d0be4c97f0284c97c4c2]
def rx3:=t16 rd3
def rd4_0:=mD WD WP 335 12 [0x9b47c484bf107c34b70db584bf17c4b19d4bbb3c91074f12f0c128497c48b54b3c90764f12f0c2684da97b2b19c77c3b1f2b32b2b1da932c34f2b07584f2132c,0x3b1c907b2b1f0c32c3b190dc7be4bac90784c5f560254f5507584c5f0d05be4b3f0d07b1f0d27c484dd0cb5be4b3dd07b1dd27c484b3c99074f3d058be4b3c90,0x7b1c907f0384f04c907b1c9f3d05b1c907c6b1b3c907b197c48be497f02c2c932f0284c932c4b1f86b9f12f0c92b1f12f0cc217b2f05c2cd17c364d67b2684d0,0x17c364dab9f57b9c00bbf58b9f59107c34b8f3e0584b8b3b60be4b8b62c484f3fb705b1b3b70c1be4b72c1c484b8d805b1c07c46b1b3d806be4bfd80584c07f0,42544873190833]
def rd4_1:=mD WD WP 52 86 [0xb310dbbe4bf17f0284d01d1b264bcd67c2bd17b2f054cdd51b2641f2cb26f0541f2cb264f2d1d6bbf2d1c2]
def rd4:=(rd4_0++rd4_1)
def rx4:=t16 rd4
def rd5_0:=mD WD WP 391 46 [0x9cc32c384df132c364df132c384df13d9b264b3103f5aa90b47c684b390b47ab3c8903b44932b4c484c9107564bf107b28410b47c364bf1032c34bfba10784b8,0xb60b45ac5b60b4564bfb707584b70b4c1b1b70b4cb56410db7584bf107c6abfb3107a1b47c46abf132c4ad510b4b264bfbd107b24bad510b464bfbabd1074b6d,0x50b4564b7b9c5b9bfd510b1b8bdb60b454b7bd0b4c1abf10dbb264bfba10dbab7f060b45ab8b60b45f0e4b8f06b60b454bfb8b60564b710dbb1bfb7bbbfb70c1,0xb1f22b9b8f2210b19f2332c38490d47c6ab390d47ab3c8903d44932d4c484cd932b2af211bbc91075ab39107be49127c484b3c910324f0c132c484f139bbf129,0x1c2d0932b2a932c38d34f2132b2684907c68b54b3907b1]
def rd5_1:=mD WD WP 393 21 [0xc9075684b39076be4927c4684b3c8903b54932c48ab3c903264f0c32c4684f129bbf14932c4af2e932b2a9c77b1da932c2932c7c3ada9075af2b032b1f21932b,0x2af21bb932c38f074907b28be49027c384c9032b2a9032f5ba932c3c4a90dc27a90dc32be4c890dc324ba9078be4bac903284b3ddbbc90375ab39037be4f5c03,0x2584f56027b1f0d0758be4c5f0d02584f0d027c6ab3f0d027add0758be4dd02cb584dd027c6ab3dd027ac99075ac90758be4c90758490cb75be4c590c2907c68,0xab3907b1b3907a907f038b1f04907b1f5c027584927c4ab3f87032b1c8c9035ab3c9032be4c9032f0384f04c9032ab3c8903be4c9032c684932c48be4b3c9032,0x84b3c990324932f028be4]
def rd5_2:=mD WD WP 371 23 [0xc8932c484f88bbf0c9b9f0cbbf129bb132b2f05b11075b1cd17b26acd132c364d017b2684dab91c77c3b11c77c364d632b2684d0132c364dab9f57b9d6075684,0xf00132c364f0032c3684c007b2b1107c36b54107c36be4107c3f5d64c0032c3af1332c3684f14132c3af13132c364f14b9f580bbf591032c3410dc76be4bac00,0x7684f3e035b1b3b6036be4f3f103584b3103c1be4b70f085684b8b60f085ab8b6058b54f3e075684b8b6058be4c5b6056ab3b607b1b8b602c684b8b3b602ab62,0x7c46ab70c158b54b70c158be4b70cb56ab3b707b1b70c1f0f584b702c1c6ab3b702c1ab727c46ad8075b1b8c0075ac007c66ab3c007b1c510c15b54b810cbb11,0x7c468ad80568be4b3c0076a]
def rd5_3:=mD WD WP 369 47 [0xc007f03684f04c007b1bfc0075af3f1bbc510c15be4b310c17ab810cb5ab8b3107a17c468abfb3107a17f0268abf107f0384bff04107a10db58be4b810f0f584,0x12c17c4ab812c212cb7c464c510f5e5ac5127c4ac5127f89ab3103f5fac032c4684c032f02b1bf132f02af13f40326af8a32c4b1f1332c4f8baf13f8c32c4af1,0x4132f41af8d132c4af14f8ebbf14f8fbbf0013d7b2641c7d1b1bcd017c2bcd632b1d010d15abcd607b110d1b26b54bcc007b264ba10d16b54bcbac0076410c1d,0x15b54b810c2c010d1564c510d15b54bcb8b60b1bcb70c1b1bd132b2f054bd1075acdbd17b264cdd5105ad51c7b2a17b26f054f6013bb10f2c5b110f2c5641d67,0xb2b1f611d63c2f2d1d605af2d1c2c0d810b2b1bac0d810a]
def rd5_4:=mD WD WP 107 43 [0xb810f085f0e4c510f08564d5b9b8f0610f0854b7f2410564b8f24b61054b8c0bb10d156b54b7c010c154b70c1f105b54f09b70c1b1b70f0ff10564f09b70f0fb,0x110d1c2c510c2b8c0d81054b8d810564b8f09105b54]
def rd5:=((rd5_0++rd5_1)++(rd5_2++(rd5_3++rd5_4)))
def rx5:=t16 rd5
def rd6_0:=mD WD WP 424 73 [0x9cc32b26849cc32b2b0f1b9025adf132b26adf132b2b01cc32c36a1cc32c3641cc3d7b2a1cc3d9b1dfbd132b1dfbd132b24b3903de284f2fb3103a103f5a56b0,0xbf103f1c5490b4756849032b4b2b0ba9032b4b090b475b0c8903b4b19032b4c6b0b39032b4b0910756be410b47b2684bf1032b2b01032b4c364ba10b47684bfb,0xa1032b0bf10375b0103b4c1a103b4cb564b60b475684b7b9bf10c2bf1075b010b4c1c2b810b4b110b4cb7564c510b4b110b47c6684b310b47abfce1035b0bfc8,0xbbb3c8103b464bf1032c684bfb31032b0132b4c46b010b4d1564bd10b47b2abfbd1032b24babd10b4764bfbabd10324d5103b4564bfbd103754d510b47564d51,0xb4abdb60b47b1b7bdbbbfbd10b1bfbd10754bd10b4c1b1b8bd10b4abf107b264bfba107a]
def rd6_1:=mD WD WP 418 72 [0xbf103db564f22103a10b4756f0e4f0610b47564b7b60b4ab8b61bbb60b4756f0e4f06b60b47564bfb60b1b8b60b4b1bfb7107b1b710b4c1af42b70b47ac5b9bf,0xb70b1b70b4c1b110b4dbb1bf10f62b1bf10db7b1bf10dbabf10c17b1bfb810b110b47f10af2210c17af2210b1b810b4c1b11f300b47abff90103abf10f91a103,0xf6356be4cf1032c364cfc0035684b3cf1036be4cf132c4684c0f921035649f2332b284f649025ab3903f432a9032d4b2b0ba9032d4b090d475b0c8903d4b1903,0x2d4c6b0b39032d4b010d4756b09132b28d3491032c364910758b549132c4684cd90325b09132c7b2b09132b28f07491032c384910dc32b0910758be491027c68,0x4b391027b0b3d29102b0b391032be4b3c891032491032c48491c2910f3132a932c7b26b0]
def rd6_2:=mD WD WP 427 33 [0xd09032584932b28d34932b268f0749032b28b549032c368490dc32aba90328b54f1d90258490758b54907568be49027c6684b39027ab3d2902ab390328f154c8,0x90358b549032c6ab39032ab390326be4b3c89032649032c46849bb90f3132b1f2e90325b0932c7b2b090c775a9032f65b1da9032a932b28f0749027b2849032b,0x28be4c89032b2849032c3b090dc32aba9027aba90328be4c8ba903284f669025b0dd03c2903758be49032cb584c59032ab390327b0f0d0275b0ddb990758be49,0x2cb7584c5902b19027c6b0b39027ab3d2902af679325af6890bbb390328f3249032f69584b3f339032b0c903258be4c8903b19032c6ab39032ab39032b09032,0xf038af049032ac89032c684b3c89032b0]
def rd6_3:=mD WD WP 434 56 [0xb3c8903249032c4849bb90f3132b1f2e9132b264cdb991c77ad09132b110325f0584cd132b26b0cd1075a1c77b2ad0132c2dab9132c7c3a132c7c364d0107568,0x4dab9d6032b1f00132b2af00bb132c368d34132c36b0132c368f074132c36b0107b268b54107b268be41027c36841027c364c0032b26841032c36b54ce1032c3,0x641032c36be41032f5b684c81032c364132c3c4684132c3c4641032c3f5daf931032c3b010dc2768410dc326be4c810dc3264ba10768b54ba10768be4bac0032,0x684b603568b54b603568be4b3b6032684b3b7bbc00375a103cb56b54103c158be4103cb56b0b31037ab31032c184b8b31032b0b31032cb64c5b31032b0c51032,0xf6ab0b7b6025684b8b61025b0c5b6102564b60f0875684b607568b54]
def rd6_4:=mD WD WP 425 62 [0xb607568be4b8b6025684b8b6025b0c5b60256ab6027c6ab3b6027ab7102c15b0b7102cb564b707568b54b707568be4b702c15684b702c15b0b702cb56ab7027c,0x6ab3b7027ac01075ac0bb10c1758b54b810c210cb756b0c510c2107c668b0b3107b1c007568be410c175ab810c210cb756b0c510c2107c668b0b3107b1b31076,0xb0107f0368af04107b1bf1075ab8102c1584c5102c156410c1f0f7584c5102c1a102c17c6b0b3102c17b0b8102cb564b8102cb584b81027c6b0b8b31027b0c51,0x2cb564102cb7c6b0b3102cb7b010cbf5e75b0c51027c6b0c5b31027b0c51027f6ab0c51027f94b0127c4684b3f34032b1103f5f5ac8c003b1c0032c6ab3c003,0x2ab3c81036b54132c468b0103f6b56be4b3ce103ace132c4684b3c00326be4]
def rd6_5:=mD WD WP 404 74 [0xc0032f03684f04c0032ab3c81036be4132c468b0bfb31032b0132f0268b0bf1032f0384bff041032b0c8132c46b0f40b9f40bbf131b9f13bbf121bb132f41c21,0x32f41c4b0f14132c46af14132c4b013d7b26d34bccd132b264bc1c77abcd0132b110c7d15b0bcd0107b1bcd6032abcf00132b2b0bcf00c2102d1b1bc107b26b5,0x4bcc0032b264ba102d1b0bcba1076b54bcbac003264103d156b54bcc003756410d1756b54102c1d1564b8102b110d156b54c5102d1564bcb60756b54bcb8b602,0x564bcb70756b54bcb702c1564bcc0107abcc0c2bc10c175b54bcb810b1c010f6c56413d9b26d34bd10325f054cdbd132b264cdbd1075b0bd1c77b2b0d0bd132b,0x1d510c75b0d5102b2abad5102ab6d51025ab7b9c5b9d51056b54b8bdb610254b7bd102c1b0]
def rd6_6:=mD WD WP 340 117 [0x132b26f0541075b1f60103c2cd17b264d0b91d632c21d6075af611d603b1c0107b2b0bac0107af241035ac0d8b910f08756f0e4f0610f087564b8b610f08ab7f,0x6102ab7b61056b54b8b61025f0e410756f0eb5410756f0ef954b8f06b610254f24b6107564f24bbc0b6b9b8b61056b54b8b6105b0b61f300256410756f35b54,0x102c156f354b7c0107564b710c156b54b710c15b0b702c1f10564f09b702c1ab710c1f0fad81056b54c0d8107564c0d810ac010c1754b8c0107564b8c0107541,0x7f1056b54f09107b1b810c15b010c17f10b1f0910c17af44b810b1c5b910f0f7f10564107f10f96af0910f0f7ab8f09102ac0f1e03ac010f97b1]
def rd6:=((rd6_0++(rd6_1++rd6_2))++((rd6_3++rd6_4)++(rd6_5++rd6_6)))
def rx6:=t16 rd6
def rd7_0:=mD WD WP 446 96 [0x90cc32568490cc325ca91cc32b264f1b91025b01cc32b2684f1b1025adf103c2df10325ca10cc3d7564bc1cc32b2b0bcf1b1025b010cc3d9abd1cc32b2b0f1bb,0xd1025b0df132b2b010f98325684f01103d9564903de2584f28103256b0f2fb9f2f10325cab3103de26b0f28bd10325641032f455684bd1032f45564103f99b01,0x3f9a25684b3f0b1032b0103f1cb4564bfcf103a9032b456849032b45ca91032b4b264ba91032b4ca910b475ca9103256be41032b4b2684ba1032b4b0103b475,0xb010c2ce103b4b1c8b9bf1032abf10325ca1032b4c66b0b31032b4b0bc1032b4b264bcba1032b4cabc10b475cabcce103b4abd1032b4b2cababd1032b4cabd10,0x3b475cabd10b110b47b2b01032f25b1bf1032aba10b47b0ba1032f25abfba1032b0bf10375b0103b4c1ab610b47ab6bb]
def rd7_1:=mD WD WP 474 92 [0xb710b47564b7bb10f25bb10756be4bf10b47564bf10b110b4c1c2b810b4b1bfce103abf10f9b2abf10f9cb1bf103d7a1032f1c56f6d41032b2b0ba1032a1032f,0x1cb264ba1032f1cb01032f635684cf1032b2b0cfba1032b0cf103568b54cf103568be4cf1032c6684b3cf1032b0cfbd1032b264cfbabd1032cacfbd10356b54c,0xfc010356490f233258491f2332b264f6491025b0903f4325849032d4a91032d4b264ba91032d4ca910d475ca1032d4568410d4756491032b2684ba91032b0910,0x3258d34910275684d29102a9103258b54c89103256491032c6684b391032b091032c75ca91032b2caba91032b09103258f074f369103258491027b0d29102a91,0x3258be4c89103258491032c6cab391032b09032c756b09032b2b0ba9032a903258d349032568f074f3690325684]
def rd7_2:=mD WD WP 443 43 [0x90275684d2902b1903258f154903258b549032568be4c8903256849032c6b0b39032a9032c75b09032b2b0ba9032a903258f074f36903258490327a90c2d2902,0xb1903258f324f339032584903258be4c890325849032c6b0b39032af2e91032564cdb99132c7b2ca910c775b0d091032a9132b26d3491027b26491032b26b54b,0xa9102764ba910326b54f1d9102564dd103b1f0d1027addb9910756b54cd10325684132c7b2b010c775ad01032b11032f65ada1032a132b268d34132b268f0741,0x27b26841032b268b54ce1032b26841032b268be4c81032b26841032c3b01032c36410dc32684ba1027aba103268b54ceba1032684ba103268be4c8ba1032684,0xf0010325b0f00bbf1d10c21f9d03c2f6610b1b603c2]
def rd7_3:=mD WD WP 444 52 [0xb710325684b7bb1037568b541037568be41032c1584b8103256b0b810325ca1032cb56b01032cb564c510325684c51032564b310327684b610275b0b6bbb71b9,0xb7bb107568b54107568be4102c175684102c175cab8102756b0b810275ca102cb756b0102cb7564c510275684c510275641027c6684b31027ab3d2102af34103,0x25af34bbf461b9b3103268f1541032f47568410f9e32ab3f371032b0f671325b0f6810bbb3103268f3241032f695684b3f331032b0c010325b0c0bbc8103568b,0x541032c6ab31032a103f6b25684ce103568be4ce1032c6684b3ce1032b0c0032568be4c8103b11032c6ab31032ab310326ca1032f0368b0f041032abf10325b0,0xc81032c6684b3c81032b0b3c81032641032c46841bb10f3132b1]
def rd7_4:=mD WD WP 431 84 [0xf9f10256410d77b1d210d7b1103d7b2aba103d7a103d756d34f38103d756410d7f62afa010d7b1bccd1032b1bc132c7b2cabc10c775b0bcd01032abc132b26d3,0x4bc1027b264bc1032b26b54bcce1032b264bcba1027cabcba10326b54bcceba103264bcf1d1025ca1032d1abcb7032abc103756b54bcb81032564102d17b0102,0xd1abcb6027b1bcb7bbbc10756b54bc102c17564bcb8102afa1102b0bcf46103c2bc1032f47b0fa2102b010d97b1d210d9b1c0103c2103d9b2b0ba103d9a103d9,0x56d3410d9f6c564fa310d9b1cdbd1032b1bd132c7b2cabd10c775b0d0bd1032abd132b26d34bd1027b264bd1032b26b54babd102764babd10326b54f1dbd1025,0x64d5103b1b7bdb9b8bd103254d51027564d5102abdb61027b1b7bdbbbd10756b54bd102c1754b8bd102a]
def rd7_5:=mD WD WP 386 34 [0xfa4102564103256f054cd132b264cd1075a1c77b2ad0132c2d01075a1d6032b1f00132b2b0107b26b54f261032b264c0b91f39bbf1e1bbba1076b54baf261032,0x64bac0bbba1f39c2baf1e1c2b610356b54f42b71032564103256f354c5b71032564c01037b0f44b81032a1f30c2c5b81bbb610f087b0b7b6102ab6102756f0e4,0xb9f06b61027564f06bbb610756b54b8b6102564f42b71027a102756f354c5b710275641fa5c2b710756b54b7102c1564f2610756b54c0b9c010756410c1756b5,0x410c175b0b810756ab81075b0102c17f10564102b1f09102c17af09102a10c1f0fb1b8102c1af44b81027a1f30c2c5b81bbfa6bb103fa7acec0103b1c010fa82,0xac0fa910b1f1e10356b54f1e1f39032564]
def rd7:=((rd7_0++(rd7_1++rd7_2))++(rd7_3++(rd7_4++rd7_5)))
def rx7:=t16 rd7
def rd8_0:=mD WD WP 427 37 [0x910cc3256410cc325684bc10cc32564bdb91cc32b2caf1b1025a10faa3c2df10c2103256fab410fac32564f0110325684f01bd10325649103dea103de25684bc,0x103de2564bdb9f28103a103fadb1f2f103b11032f45a103256fae4103faf2564f0b10325684f0bbd1032564cf103b4b091032b11032b45684bc1032b4564bdb9,0x1032b4b2caba1032b4b0103b475b010c2ce103b4b11032f25b11032f25b0103256be4bf1032b4564bf1032b0fb0b9cf103256f6d4b9cf1032f1c564b9cf10325,0x684cfbd1032564cf1032b2cacfba1032b0cf10356b54910f23325649103f43a91032d4b0b9910325684910325ca903256b090325b091032c756491032b2caba9,0x1032b09103256d34910327564910b1d29102a]
def rd8_1:=mD WD WP 466 70 [0x9103256f1549103256b541032c756841032b2b0ba1032a1032568d34f38103256841032568f074f361032568410327a10c2d2102b11032568f154f3710325684,0x1032568f324f33103256841032568b54ce103256841032568be4c810325684c810325641032c6684b31032a9103256410fb1b11032d7b1103b110325684bc103,0x2c7564bc1032b2cabcba1032b0bc103256d34bcf381032564bc10327b0bc10b1bcd2102abc103256f154bcf371032564bc103256b54bcce103256410fb2a1032,0xd9b1103b1bd1032c7b1bd1032b2cababd1032b0bd103256d34bd10327564bd10b1d2bd102abd103256f154bd103256b54fb31032564cdb9132c7b2b010c775a1,0x32fb4b1d01032a132b26d341027b2641032b26b54ce1032b264ba1027b0ba10326b54]
def rd8_2:=mD WD WP 162 100 [0xceba103264fb510325b0f00b9f1d10b11fb603c2fb71bbb6b9b7b9103756b541032c1564b81032ab61027ab7b910756b54102c17564b8102b1fb81032af34b9f,0x46b91fb9bbfba1bb1032f47af26103256b54f261032564c0103256b54c01032564ce10356b54ce1f39032564b9cef1e1bbb9]
def rd8:=(rd8_0++(rd8_1++rd8_2))
def rx8:=t16 rd8
def rd9:=mD WD WP 134 37 [0x10cc32564f0110c2103deb1f0b103b11032b4acf1032a9b910325684bc1032564bdb91032c7a1032b2b0ba1032a103256d34f38103256410327a10c2d2102b11,0x3256f154f371032564103256b54ce1032564]
def rx9:=t16 rd9
def rd10:=mD WD WP 7 7 [16983396]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem rL:Lw true R6 rT 11:=by
 have z:∀ s∈rZ,SP true R6 rT s:=zS 18 rB s0B s0L (zS 0 rB s1B s1L (zS 0 rB s1B s1L (zS 8 rB s2B s2L (zS 0 rB s5B s5L (zE 0 5 rB s11B s11L (zS 0 rB s12B s12L (zS 0 rB s13B s13L (zS 4 rB s1B s1L (zS 0 rB s1B s1L (zS 4 rB s1B s1L (zS 2 rB s0B s0L (zS 0 rB s16B s16L (zS 2 rB s0B s0L (zS 4 rB s18B s18L (zS 0 rB s13B s13L (zS 4 rB s4B s4L (zS 16 rB s0B s0L (zS 12 rB s2B s2L (zS 0 rB s16B s16L (zS 0 rB s5B s5L (zS 0 rB s20B s20L (zS 20 rB s17B s17L (zS 16 rB s21B s21L (zN))))))))))))))))))))))))
 have tp:TP true R6 rT rt:=mTP2 z
 have c:=mDC2 rB tp 178 134217727 37 27 134217728 (oL [0x40000008000001,281474978807808,4398046543872,68719477248,0x200000040000008,0x8000001000000,35184372350976,549755817984,8589934656,0x40000008000001,281474978807808,4398046543872,68719477248,0x200000040000008,0x8000001000000,35184372350976,4096]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,549755813887]) [8,64,128,256,1024,2048,4096,16384,32768,131072,524288,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648,17179869184,34359738368,274877906944,4398046511104,70368744177664,281474976710656,562949953421312,0x4000000000000,0x8000000000000,4503599627370496,0x40000000000000,72057594037927936,0x400000000000000,0x1000000000000000,0x4000000000000000] [1,2,4,16,32,512,8192,65536,262144,1048576,4294967296,8589934592,68719476736,137438953472,549755813888,1099511627776,2199023255552,8796093022208,17592186044416,35184372088832,0x800000000000,9007199254740992,0x80000000000000,0x200000000000000,0x800000000000000,0x2000000000000000,0x8000000000000000] rC1
 have l2:=lSF2 rd2 0 [] (dH rP 0 0 []) c (LN0 true rT 1)
 have l3:=lSF2 rd3 1 rx2 (dH rP 2 6 [15777547]) c l2
 have n3:8=rd3.length:=by decide +kernel
 have l4_0:=lSF2 rd4_0 8 rx3 (dH rP 26 65 [0xf0bf0ff0ff0bf0ff3cf0bf16f16f25f2af2af1ef13f13f1ef1ef1333243f0f0e1]) c l3 n3
 have l4_1:=lSF2 rd4_1 8 rx3 (dH rP 9 12 [72757318836419]) c l3 n3
 have l4:=(LNa l4_0 l4_1)
 have n4:74=rd4.length:=by decide +kernel
 have l5_0:=lSF2 rd5_0 74 rx4 (dH rP 55 117 [0xc6f0b3f0bcef0f10f0ff0f0fd0090fd009f16f0bf1603e0f16c3e0ce0e090990e0fd0090e1c6f253f256bcf2adbf0b3f2a3bdf1ef1ef7b5c6f133]) c l4 n4
 have l5_1:=lSF2 rd5_1 74 rx4 (dH rP 142 77 [0xbcf4cdbf133f13f4c3f974f97f7b636e0336f64633f1f33f263f2bf1ff2cf26f2cf3d3f1fd0f2bf3d3e3f153f15c6d6f2d3e0f2633f2d33dbf27c6f20e0f7cf7,0xcfd014cef2ef4df17f21cef2ef17f18f21cef65fd015f3efd015f65f3ff3ebcf40f4ef66f28cecebc2bce1f653f17f4ff1933f03f503e0f03f21f3ef1af4ef66,0xf5133f28cef253f18f3f33dbdb3433f193e0f4ef41f66f28f2ff4ff2ff19f50fd014f1af41f51]) c l4 n4
 have l5_2:=lSF2 rd5_2 74 rx4 (dH rP 139 37 [0x434fbd3e14f6743db3e2d03f4233f273e043e0f673f42f7bf7bf30f302f30316f431f43f31315f441f31f303f1ff451f261f4531f43f01e0c61f321f44f01f01,0xf31f443f2cf45f324f31f52f5201f52013f0ff3301f98f5233f33f98f203fd014fd01400fbe0fbe0f46f17f21f46f470f46f180f4700f990f530f34f530f480f,0x53db00f48c1fd01af54f13f5403f55f9af553]) c l4 n4
 have l5_3:=lSF2 rd5_3 74 rx4 (dH rP 145 20 [0xf35cebcbcf990f17f21f530f34f46f19f54f1633fd0f2f51f35f563f56f57fd0f2f18f4800db0f47003343433f5433f3533f563e1c26c2c26e02c2f58c2c2010,0xf58f22f22f584f22c2c2cec200b10f23f23201f230f68f6854c3e0f6855c35c3c3b2b2f30f2330b2b2b7f9bb72f6917f69f9b2e0c2b72217f31f22f9c7dc7430,0xb37b3b37f9c44c34dc44]) c l4 n4
 have l5_4:=lSF2 rd5_4 74 rx4 (dH rP 6 13 [0xe4fd01a0b1b1]) c l4 n4
 have l5:=(LNa (LNa l5_0 l5_1) (LNa l5_2 (LNa l5_3 l5_4)))
 have n5:274=rd5.length:=by decide +kernel
 have l6_0:=lSF2 rd6_0 274 rx5 (dH rP 422 65 [0xd143223e02d132b63e423e1f0b3e02fd02433d03d1322f49f0f12e0132212f491221f3c1f0bf59f3c1c63c6c61c6f591c61e0c41f0f112e0b22d1220220220b2,0x2622655b3e040b340e04b3f16aab3b3ba62f161f492f4924f49262f49b36226334a44f2590e0a0a0cecc9ba32669e06cece336692cc3f2af1e3f13f4cf2af1ef,0x133bccc6116f1f03f26133f1ff2b1c60f26f10f2b0fd02c6f2c03e0f2c92919e00f3df150f3660f1bf2d0f27f2000f111039ce0b29e2f7d009f2dcecef1ff2cf,0x2ef4d9f2790990f3df1c00f20093210f15f02f2af17f2e0110f1ef34f4d133f1344f21f2e33f4df4cf1710f04f211034c2c29699cecec2c26692cc916010f18b,0x3b3f650f65010f3ef3f0f3f144092f1af40dc4f1af4edc4c3e3cccec3c3f18f3eccbc090f1af280070f40f4abc0bcce9cee094ce9cecebcbc00f4a9ce00f28fd,0x3413b2313ae0f4fa00b2ae0f1ff65ab200b2ab2e113e000f5040e0b200f2cf3f]) c l5 n5
 have l6_1:=lSF2 rd6_1 274 rx5 (dH rP 370 89 [0xa990e090990aa0a090909009ccf199006f15909f196009ccf157f3df2809909f510f15090f1af199f4199009099a00f2ff1af150070f51f41a0e1f2f0347fd03,0x59f2d9e0f27f4a9007f40f20f110f1560f670090a0f4206966a0e1f300e0f420e0c2099a009009099a990e29cea0400f679c20e199f4ff5000f420240f2f0300,0xf30f4313e000940e39099a0a00f430f43012ccfd036a09c2e000940e19cea0a191c608b3fd014b3bd01a023e02d132b63e423e1f313e02fd02433d0332663396,0xcece336692cc3f44f453f32f52f44f45f323f349030bad13521c6c64ceccbcbadbdb4f336f643f336d1f9852bdf10f0bc6bdf08cebcbcf46dbf2af03f47f34f1,0xe3f46d4f993fd014f463f13dbc633c6dbdbbdf53dbe04bdbd43f4cbd3bd33f4844f47bdbdfd0ecfbff6453f54]) c l5 n5
 have l6_2:=lSF2 rd6_2 274 rx5 (dH rP 476 41 [0xf545335d153e223b63e1f553e12d1f9a442325f104f55c6f085336fd02433d0355cecebcb1553352f35f57cc3cebcf569dbf58f35f03f34f573f56d43f22f23f,0x35f57f223f68f563fd03b3f22db43c634f9b4e0dbdbf5844fd0f94e13f233443f9c34dbfbff9d63f9d33f64f6463f7e3323e7f7ff6a33636e1f643363e0f7e33,0x63633f9ed03d0fd100334f7ff9ed033d1d1fd1013fd1023e16623b63e4f803e1f043323366366336f6433f7e3363e1632f9f3e0fc03fd106332f9f3fd1073323,0x3f31c6f10e1c6c6f6ac63fc1f04c633f80c63fc0c63e1f08f083e3fc2d6fc3f5a3e0fc2636e0fd03c3e02f813fc33fd03dfd10df81f5a336fd02433d0369ce6e,0x1fd015fd0156fd03efd10ef09bc22fa02ce32fa1334f5bfd10ed6fa09e269e0fc469226622f8296fa2f6bf836699ce6e2fd0156fc5fd041f846f85fa3f82fc5c,0xecebcfc6bcf9ff813e1f86f6cb62f8733f4bf6df6ef6f339cef84b63f86fc7323f03fa2f6cf44f03f6bf85dbdbd0d03f03fa4f03344f03f03f87f033e4f03f45,0x3f83fa3f34f343e0d63f4bf6d3e24d63d4d43e16fd04233d03364fd127d63633fc6fa5fa6fc8fc93fa5f37fa7f88f8733f03fcaf4b3f373e0f033fd014fd130f,0xa6fa03f6d3e0f37fc8f89f6e3e04fc9f6ff703f37]) c l5 n5
 have l6_3:=lSF2 rd6_3 274 rx5 (dH rP 500 29 [0x3e4f34f373f323e0433c633dbdb43c63e4c63c63e2c634e13f52434f7133fcbfa8dbe03bffa44bf34bf33d0fd1364bf4bf3e2f883f70fc13c63fbffbf33d63d6,0x3e3f9d6b2f336e23036776006633ba656e05f7e6e0255ba6b3f5453fa9f723fa931f33f8af731f72316f8a61011f8ab0b01165f7e65e0b011f7413101f8b7311,0xb0e00b001e0faafab3131166f5c31f54f74fac1f5cfa93f7ff8bfad1f6afaa1fad31f73f011fab11c6e11fd1421facf8c315f745101f8c1f723f9ef8b71ca133,0xf5cf8cd1325f49fae1e05531e4fcc15f49f55fccf5931c61fae11c61f59c61e1c4c6c6f80fccf593c4f3cc6fae1e0c61f59c61e0c41c4f0f15f8d151fcd103f9,0xff8d1a1fd1481f1f3fc0faa11f01fd148131f01f261f01f0111fab11f011310f0131f01c6c6faf1fcd1f01f0133f8df75f10f7501c6fcd1c64f7501c6fd1483f,0x2bfd10711ac631c6014fcefc1f591db3f8e1c611341fb0114f014f01c61f59c61303011c6c641db31f8f1fcf01c6faf1fd1501c60fc23fd1511fc33fd151f5a0,0xfd0465fb1030fd151f81fb1f2c3e0fb14b1f09fd153fb29f5bfb2d4d4b11b1f09b1fd155fd156178fb2fa0d6fd156d6f5bfd156d4d43d603346f1b90f1c5f3df,0xd0470c3f02f15f1b990fb35b1fb40]) c l5 n5
 have l6_4:=lSF2 rd6_4 274 rx5 (dH rP 401 117 [0xf82fd15afd15bfd15c0fd15d9bc5fb4fd047055fd047fd01a00fb3fd04755b0e10fd15b0fd0470fd15efd15fbc6fa2fd15cf6bfd1600fd15e0f83fd15dfd15f9,0xf27fd048903f20050bcf90f1b0cc0bcfd162fd1630f1b0fd164f2df1bf90fd04806fd048fd0096900b0e1fd165fd0480fd1620fd048066fd166fd167f1bfd163,0xb0fd0490fd1680fd166fd04afd04afd164fd167103bcce0b3bcbcb1c1b1bc00f8dfb1b1f76fb5f91cece5f90b1f380f39050fb4f76fd16e0f1c0f120e0b1fd16,0xe1032f38f02f35fb5fd16f1010f57f91f3413fd170cc00fd171fd172fd173bcf82fd162b1fd175fd1760fd177cc09fd15bf76fb60f1c0fd1790fd163f8607fb6,0x1032fd15cf6cfd176f02f87fb5fd17a11f2e10f0cf4bf34f91f34f4d31e0f0c8fd15dfd164f46f56f6df34f34b3fd17133fd177fd179c4d6b2fd17bf6efd172f,0xd17c01fb7110f6ffd173fd17e3ccfd17f0bc0fd17bfb7fd17e55f1c0c2f02f385b1fd165f1c059fa2fd176f6bfd166fd18100f83fd167fd17730fd16eb0f1cfb,0x6fd0490fd15efd1820fd04afd04afd15ffd1793f02fd18301c433f0214c5fd18503d63c40f0343fd186f171fd160fd16811f47f58fa4dbe11bf11fd16f130fd1,0x7a0311011fd181fd182fd1830fd18501e0313dbdb332a20fd18744fd188fb533f913f22f23f04fd188fd16f101003b1a18b2fd03bb240133fd171]) c l5 n5
 have l6_5:=lSF2 rd6_5 274 rx5 (dH rP 594 2 [0x44fd189fd17233fd173f0c3f37f88fd188fd17a10f213e0fd17bf89fd189fd17c10fd18a344fd18afb733fd17e3f7001bddbb3f77bdbdf771bd4f71bd4b3fd18,0xc1e1331133bdbdf00f0443c61f77f48fd050fb01f7714fd18dfd18e4f04431e43311fce331b2fd05011bf1f01d0f01d011fd0ecfd0f9fd136f7be130301e0313,0xf7bf7b4e1b2f78bd4f71bd411441e133f781b2fd19033f00f04db3c61f9cfd050f78f8f1dbfd191fd192bdf04f781db31e2b3fd0501e133f8e331b2fd193aab2,0xb22b202b200b2b20022ba70016e23036b27660e066fd194633b2616e2b26e0562b2fd195b26017001fd196fd195c26e0c2e1fd194c2c262c2fd197010fd197fd,0x198fd195fd196fd198ba5dcfd1931f49f4955f49f49b2f4915bd5b2b25c266c2e066c2c2fd194c2c26c2e16c2022fd199c2e0150fd19901fd19ab2b20fd19ac2,0xc26c266c2e0022fd19bc20fd19b01f920f921220b12f79f93b72b7c2f795c223f93ccceccbcfd199fd19bc2e1f79fd1a0b72c2e15c22c2fd051fd1a000b1fd1a,0x100b0ce5fd1a100cefd1a2fd0520b0b0fd052fd1a2bc0bccecebccee0bccecebc2bcbc0f790b1fd1a200f930f69fd1a100ab1b10b1bcbccea0e05d1b355ab354,0x5045005b30455fb8fd1a401fb87001f9401fd1a40fd1a6f945155303577550e055fd1a7533b366b3f9465655455b35e1b3ba7001554c3fd1a655c3e1fd1a7c3e,0x55c3c3052c3e05f18c355c3c3fd1a7c3e255c3e3042f3ec355c3c35c3dcc3f1a3c346f40c34c3fd0536f4e5e0455cececcbc55c3e1b0b00fd034f28ceb000f4,169]) c l5 n5
 have l6_6:=lSF2 rd6_6 274 rx5 (dH rP 500 20 [0xb2b2fa9fb830f69b2fd1a8b2e12fd054027b2e000fd1a9b2bd17f72fd1a430b2b2fd1a8b2b233b7fd1aab72f6917f693fd1a90e077007e0117e0fd1a87e06006,0x6811886f8a6f947801077070818177fd1ac7e2007e01170e0700781185f74fd1955780107505058188117f5cfd196fd036207270fb92b343077fd1ac77b377b3,0xe017f8cfd19833fd1ae7dc74307b3fd1ac7737fb900b3313ae0fd1b0213b3ab3b3f8dfd19aab300b3ab3b3aa0b3003300fd1b1213fb1f920e1b10a0b1b10aa0b,0x10ab1903fd1b20f020090dc9fd1b5dcf02fd1b2fd1b50fb30060f1990fd1b60fd1b2f51b000393b00fd1b5f4100fd1b6fd1b70e13300b12130fd1b6b1b1a0a0e,0x1b100fd1b85e0b1fb4fd1a105e10e1fd1b70e2fd1b8a0b0fd036ccfd05412fd054b00202fd1baccf38f90fd1a20700f79f38fd1bbfba0e1fd1baa070fbb0fd1b,0xbb00b0fd1befbab7f02fbbfd1be0fd16500b1e00e0b1a0c30020fbc0e1b1c3b1b1fd1b0fd1b100b1e10fd1baa0b1032fd055f69f76b1b10e1fbcfd1b80a05bc0,0xbccc00b1b1f955f38005f950b150505fd1bbb10f380b10f790b1fbab1f95f930f69fd16ef1205f38bcfbb030f02bc30b10b70b1fd1be0505f9500b10a0a0e0c,0x3c300b12b1c3bccea0e0]) c l5 n5
 have l6:=(LNa (LNa l6_0 (LNa l6_1 l6_2)) (LNa (LNa l6_3 l6_4) (LNa l6_5 l6_6)))
 have n6:438=rd6.length:=by decide +kernel
 have l7_0:=lSF2 rd7_0 438 rx6 (dH rP 1602 86 [0xd1f0b4523232232d13e1f0f332332b6332f3c3e62323e0d032e1b52e13a23233ba2b32e1ba22ba2f0bf0f2e1c922ba224ba262262e1ba2e13323a23233d02525,0xf3c2e1b61e02f0bf0f2d1b3d11b6bb1e3212f16f2523112b6b731e126263131e1f2af1e3131122112d02d025f3c25e011232331311ca83131122b642322b9f16,0x21812e1b6232102b921f252e033112ca12e4d12e0b2f132e102e0a220292b2202b22bc62e2c92e0b42e0ca32b2f132231233b2212e0b22e0d122b522b222bdb2,0x262262e0ca2e072e033232b2a2231233d021b22e1522a5b35e0b3e1f4cb3e0405b35a4b100b14b3b344b3b94aad112b3313d12b52d16b46d12ca3d1b3f4cb3b3,0x31b333b3225e1b3e12d12d1b34c8b34b3e042b32f97f1fb3e3255ca2575b3551233235b3a5531533d02e0525e022b52b72202e002802012812881e02e2821281,0x2882f16f252f97f1f26828128126826261e28188181453ca1255b3b34554b100b14b3b344b9bc45b3a5b3b3aa2e2fd04223232e16226362323342624bdf2612c,0x12b12b027070c554b0262252b025bdc52e1b62e2102e0522b02e1b0bdf2b0f26c4c5f14f2bc4c4d6d427244720759b01709090340fd02c70093049545aa540a0,0x40e240044b8b8440e0a40e140a04045544004004e3a404400440e14e4b0b04f2c124fd05e20fd05ef5bc5c422b1022a00aa002200f0908220e0f09f3d9080091,0x90e190e2f09f3d99a0ccf159f094d7944ba229e0cc2323f2df2769f20992629229f7c43349d734f2ef4d1722b2baf2dba2622b2f2769e011699d2900601109cc,0x69e16ba99f15f2099696692f17910f29d7f174baf2d1b617f2110d9f181030f6510fd02cf27f3e10ddf3f1034be6c10606c1f1a01f40f4e00fd02c11f66f289f,0x15f209cce011f21f3e6161bbc19c09f4af4f90c001e00f50f19f510f4100f2f0101fbdcf99b99f09f67010cf11f7cf42010f3014b0c1b92039bcf4a9f67900b2,0x2992b69e1200109e0bcf18f3ff1a9f4f9e000f42f43f31f2ef44f2f80f5df43801410f4db3fbd1f30f14f31113b3177001bab2267001ba69e011699f0a990e09,0x6f4501109c09e0699cece696692cc9c0a0b121770013001b3b35f325f5270013041f334f980660070fbe44bcf09ccc061161cc0e0cc98cccc0e0ccf47f990110,0x99b3b3bcb1f53f48b3b39ccceceb3b3f32f33c849cc9bcbcf55f9a61816a1e06a006a61186f216f326010800116a001a0e06186a10a0e0b7a010a0aaf350a801,0xaa0a08181ba52123d954400235125b73445e0a2626ba5303200533ba005ba21322b2313a2b72a676fd0692b73a0a2b23b233b200b2ab2af18f520e3b2aab2f3,0x5b2e400ab2b20e3a0e96116010e46f3e6f330e210e161610e7f570e24534342123dd42323042424303204e03003213223322a07002030e02b230e0b2b20f3ff9,0x800f5700b20e071e002a9020e0fd0f240e0a9090e0f1abc0b2a0a0e5a0af090a0b1022f40f090aa0e1aa0e0a0e2f09f5600f090e2911690790e29f589f229696,0x90e190f230e19f669f53092260e022090f6896960700f230e29f9b9fd0f90e7a0e06a6a0e9f9c0e6f9d0e2]) c l6 n6
 have l7_1:=lSF2 rd7_1 438 rx6 (dH rP 1337 92 [0x61166010e190e2cc6f416e3090f230e56f286f480660e0f3a0e0f7ef7f06e10e4f230e2f6a6f9e60e7a0e06a6a0ebfd1000e3fd1010e59e0190e09e016109a,0x90d20e840090a11a0e7f17c0cccc0d50e4a0e0a1a10e210ef90d209919911690e390fd1020e390e09e0009a0e690e29989199b2191a9f3b0f800f9ffc0fd06d,0xb290e19b29a9f9c00f7efd1000b2909f4af4f9bcbca00b20b2f35b20f57ab2ab20e1fd1060fd10700b20b2b109fc19cc00f7f0fd101f50f550a6161a0a0e3fc,0x2fc30e140e0fd1060f5a0e6f5a09f81f4196116f3b0f3b0e2f5a0e470f680f9d00f19f9a0aa0e0f3b0e2fd1070f5a0e0fd10d0c081a0e190e09f67f09a09e2a9,0x60e0990a0990c590e09e1ae00f8009900a29c222c2c229070e12944004009099fd0690e0fd10e0090e029922b292290a002090e49099a0e0f800090e0a0e142e,0x1a2e01350e31a23112ab731e12e06260030301e0313220130302e01342323002e0020e0303022b35ab33125224400235125b73445e0b3265725b76b3522305a,0x3500550533b3225b34534340b331242e0323042447240422304034404e0224b1b0c1b9fd10fb12fd06eb321b6b321201fa01b30fd06f201b1b9f1dfa10cf01fd,0x10fb9f1dfa10fc491fd06ebdf820810b3f5bb3fc411b35126201b316201c04a090fa2c00b10e0b100a081fa1f1da023e0232d13e023e1f6b332332b6332f833e,0x62323e0d032e1b72e13ba23233ba252e05f6b2e1c922ba2245262262e1ba2e13323a23233d02525f832e8fd04223232e162263623233426264fc52323e09cc23,0x23f84f8569fa3992629229fd11b43349d73bcfc6fd11dbaa223f84ba26223f8569e069699190060ba90959e05fa39969669259b19f8690990300ba96960e210e,0x59f86950e210e3a0e065650eb10ea1b6d1f0b525f6c2ba2f87ba4fd071f0824d12335f6c262f861bcf15b19bcf4b9f179fd072bad4244baccb1f1d2d72b1f4bb,0xa221034201f05f04bd4f6dba4d4e0f06233f6ef6f62e2da2d1d1223f0f322b62e13f2d23233da2522f6f22bdfc726226fa4da3bd32bd2bdfd1272e0f08f08233,0x2e23f27232462d1b95fc726bdda3b632bddaf0d3b69e269bcbc9336399f20993f079696933f039bc696622fa59fa6fc82e292e0d4d42332392323342422bdfc9,0xccf29f1df1db1fa5f37bdda2b943f05f7cf07fa7bde0f04f04c6d0bdc64bdbd4bdf2ebdf034bdbd4e0f88bdfcabdbdfa6bdbdf5b3f143f5bfd130dabdbdd4e2d,0x633d6d6f26f5bd63f4df5b3d4d4fc8fc9f37fa7f06f89543f7035e0da5e0d1d144f89544235f7125b63fcb55b6b6526263fa83553da3fd136da224534344fa94,0xe0f08f0823235424243f7234225d153e0f713353e223b63363f8a3e1d03e25332d1b9fcb454da24da3b632f0d3b6]) c l6 n6
 have l7_2:=lSF2 rd7_2 438 rx6 (dH rP 1970 95 [0x5e1bce25e16363443b15f7335f075f74b1565653f033f8bfaa99452424e1d4d4b6423233b13443434fab224e0fd0424464232364464436344f5c4343462244b1,0xccb1b1fa8f7223235b1f73b152626b1fac44fadfd1424343b1d723ccf29f74f09f09f8c4da94b923f05facf07fae4e0f04f04fcc4f8d4e0d0c64f8b4e3fadf03,0x4e3f144bdfcdda3f143bf44d4e2d63d63faafabd6f5cd6fd0783fd1423fd078f8cfaed4d43b6233fd148f06f063e5faf33b6363f753323363e3fce3f8e3d0323,0xf6b32b62e13f84232da33dadad1e02b6323b633faf3b633b6bf23fb02b6336f8f2b632b6336da26263e2fcf3fd150dafd1513da3da34323bfb634323e2bffd03,0xd3fd03dfb12332e23f8523f08e02323e2232336fd1532b6326263fb23fd155d1d1b93b933fb03e0b63e36623b63363fd1563e3d03e0bf3e1da233b6323e06323,0xe3bf3e0da3323b6f0df0dd03e5b6336633d039696e026b86266fd1576bc636366232366232b6b63e0f03336b66b6622fb3f074334fb46fd15a6bffd15b933639,0xfa393f079fd15c696fd15d933f03bce033f7533f076363e0f8f33fd1536363b6e03e2f07fd15e3f07f07f03336fd15f6fd1606f03f903f033fd1622e2332b6b6,0xf0723342b62b6233239232334d4e03e3b633b62323e3f073f074bf343fd1636e0fd04266fd0796e126b63236fd1646b62b626e0363fd165bffd16646bf3436da,0x2e06622332663fd167634334226e0fd07a6e4b6262b6bffd168f09f09ccccf29fd169f29fcffb2332323fb3f07fd15ef07f0726263f073f76f05f76fb533f91f,0x384fd16ebf343fd16fda332b9bc323322662f76d7433433fd11bf07f05f05fd150fd15533f07f073f763f07fd17033fd171fd1724d04c64e2fc64f034e1f04e0,0x4c6c64c6d0c6d04d0fd173bffd174c6bf4bfc6d0c6d04bff904bff034e2bf4bf4f03f034f03fb5f03fd170bfbff143f143f5b33fd1753da33fd03d3d63e1bfe0,0xd633d6d6fc5f5bd63fd11df5b3d4e0d63d63e2d63d633fd15bfd162d6fd1633d6fd166d6fd1683f91f383fd171fd1723fd148fd1766b2f6efd1776f0eb207703,0x37ba303fd17677ba33baf0eb3bafd177f6ff89faff0ef0e6bafb6ba622baba22bae04bafd1796e13136676630367760060330656e05f7566996e0bafb66e02,0x55b3f70fd17955b25e13a53533ba5e1c8f6c5f7155ba55baba56625c925ba5ba55ba54226e1313667360a06316006633ba656e25f8f6e0bafb66e2ba562255ba,0x61710b3fa8baba253c436ba6e1336360e06316006656e05fd1536e1225544b3f7256e1ba6e13363a63633d06565f8a6e12002233226113923023433440049965,0xfd1576e2fd07c569e1313967390e09319609313900959e25fd15c996922662259659009633663106003990330bc006e09965fd15d6e3fd07c65e065cc5115500,0x501105e0b1d5f4b5f7355f17b15e62ba599fd17ab94310f6efd17b71fd17c011fd17b11f6ff89faff0ef0eb3f0eb01fb711b61e007071e130301e0fd17e13101,0xfd17f731e0fd180fd18131311b2f0e1fd17cb0b065f7565e011b01e0fb71e0b0731311b011fd18213101fd18373b0e00b000ca03031166fd184b92310f70fd17,0xe71fd18201fce3ca1fd18411bffd17a3f8efd17f71fd183ca1e0f6c5f71d15e011fd1851fd1861e1d05d05b61bb113131e3fd187fd1883131e1b2d1b61e0313b,0x61b711fc7fcbfb0d1d1b3d1fd1851fd1861e1d0b0d0b0b61bb113131e3fd189fd18a3131e1c711b2d1f161f25b61b71b0f211b0b01165f8f65e011fb711b01e1,0xb0131e0b0731b6f77130fd18ca311011b0e00b001e0fd18dfd18e3131166fa8d9f78171b6f7710fd190110231b6b251501fd1911fcff781a1b6fd18c10fd1921,0xfd1931f1831b63fd1501a01fd1941f2af00dff10fa4fd136fd151f10e1f59f59fd180f001fd195c7f001fd187f00c61fd189fd18ac6f00f001fd18df00c6f01c,0x6f011fd1921fd194dff101e0f10f10c61f1e1c6f00c6f01f01c61f65fa01dfdf1f10f87f00f10f10c6f59c6e0f59c61fd181c6f001c611fd1968c6f0010c61fd,0x188c6f001c6f01fd18ec6f001c6f01c6f01c6f01c6f011fd1971fd1981fd1901fd191dfdff101fd127fa9fb1f08e111d61d61e00fd199c4d6c4d6c41fd19a1fd,0x19bf08f0811310131fd199c5f3e1b0b065fd15365e01e03131b6f92130f7903110b0e00b00660fd046f72ddf93f92101023b24fd07f4010fd19a1c4fb2f93f79,0x10f3f330fd19bfd15501b624325b9fd18551814554b64311011fd186115331e0ca15b9116d06d065f8a65e01e031331311ca831311662423ca1e06d06d065fd1,0x5665e01e031331311ca83131166b0c1c1be24b82455c1b0e1c1b0c16b0c16fd19ffd0800fd1a0fd0800fd081fd1a122]) c l6 n6
 have l7_3:=lSF2 rd7_3 438 rx6 (dH rP 1362 55 [0x16640f020f1b66060f11b0f1b4664b9400b00b0e0f1bf1bb0f1b66b000fd082fd1a266fd19f5fb80505c1b8fd1a40c10fd04601fd1a0fb3fb80a0ac1f94fd1a6,0xc10fd1a7f1a1b0f7df40fd08324b824e0f7db0e1f7db0f7d6b0f7d6f7db80f94fd083066fd084fd1a855120f02055f1c050f122552b9b0f1c200b00f1cb055b,0xe0f1cf1c66b000fd085fd1a9c14fb41b0fd086c1fd1a6fd087f7d20fd088fd1aab0fd086f4efd0872b024b0b02323b0e0fd08621b012fd0863b0fd08630fd08,0x603fd0872fd1a4fd08743344b024511bf60fd15af02b0fd089fd1ab5523322b0113f02230234fd1ac313fd0894066f02b0e1f02f02b00fd1a1fd1a2fd15bc4c4,0xc5c4c5fd1a71fd1a8fd1a9fd1aac5fd1abc5bb1995f66fd080b0fb99909fd1ae0fd1af0f36fd1b0fd080fb9b095fd15c95e0b0e3c1c1fd1b1fd0800fd1b20fd0,0x800b0e0fd1b3fd1b40b0fd1b50fd1b6fd1b7991c166bc0b00f28fd08afb96607fd1b8fd1b900f11fd08af1bfb9b0bc665d3bc00b00b0e1f1bf1bfd1bafd08a0f,0xd1bb0fd08a0b0fbafbbb0b0fd1be00b0fd1bffd1c066fd1b1fd1baf4b5f73cc5e0b1c0fbcb1fd1c2f77f925151e0f95fd1c4fd1c50fd1c60bbc10fd1c70101fd,0x1c8cfcccc11b1c00e01e0fd1b2fd1bbfa5f74fd15ecce1fbcfd1c9fd1c2fd18cf79a1a1e0fd1cafd1cbfd1cc0fd1cd0bbc10fd1ce0101fd1cffd1d0fd1d1fd1d,0x2ccccf4afd1d3f4f1e05bcfba55bb1f95fd0830b16b0fd1d40fd1d50f39f50fd08395fd15c95b0b0fd1b8b0fbb55b0e3fd1d6fd083f7df7d0fd1ca0fd0830fd1,0xd4b0660b0fd1d70fd1d8fd1d9551c190b00fd1b355fd1c4fd08c07fd1d4fd1da00f129559d3fd08cf1cfd1d4b0900b00f19fd08cfd1aeb0fd1b4b0b055b0e1f1,0xcf1c0fd1cb0fd08c0fd1db00b0fd1dcfd1ddb0bcfd1befd15fbb1fd1ccfd087b090fd1dbb0fd1defd1dffd1e0f51fd0870b00bcb0fd1b9b0b06363b0e130fd1e,0x103fd08710fd086b0fd1c5fd087fd1deb003300b090b0fd1da51c11c760fd1b5fd160fd1cdfd08dfd1d7fd1deb0fd1e2fd1e3556336fd08d310f02003fd1deb0,0xfd1e4313fd1e50066f41fd08dfd1afb0e2f02f02fd1c6fd08dfd1d5b0f2ff0cfd1b6fd1bffa6f8bf90fd049e1caca1c7fd1e6c71f011f011bfbfc7f0cfd1c7f,0xc10fd1ce01f0c80fd1d8fd1dcfd1df0fd1e201e0fd049fd0491e2f0c0fbd1fd1b7fd1c0fc8faafd162fd04afd04ab3fd04a1e03131c4fd1c8131fd1cffd1d03,0x1e0fd1d9fd1ddfd1e0c5fd1e3c5b2fd04a1e0bf0c41d6c4d6c4fc9fabfd163d4d4b3d413133131b2d4b0624624b046464c54e3b64e010b04b04e3b04fd1e7461,0x4c1294b047074c54f5cf14fd1e7c4c5c4c4d4d6b1b0170b10b10320fd04624b0fd1e8124b02bdfd08e4fd08efd078c5c411313165fd16465e011d06d0631311c,0xa8313116610c123fd165b007070c5f01bffd166fd1e7c41c4c5f2bd6fd167b017070c10320c5f01d6fd168c5c4b0c1b912403b1fa1b1bcfbcb100b3b1e14b1b1,0x4b640010f78f93fb8b1fd1c2b1e200fd1e9fd1eafd1ebbcbc11facfd1e90fd1ec01fadf5dfd1eafd1edfd1c780180010fd142f14fd1ebfd1c81fd1ecb211b239,0x4b0c1b924fd1ee9fd08fb2fd1eeb9f09b10fd1eff671fd08f4fd1f00814b2fd078fd1ef1b2d701fd1c9b10fd1e90fd1f1fd1f2fd1f3f2911f76fd1e90fd1f4f4,0x21fb5fd1eafd1f5fd1cef0c011f4310f0cf91fd090fd1ebfd1cf1fd1f4fd090f3131e0f0c81fc4f37f8cf38fd090fd090b3fd1f11313fd1a71fd1d011d6c5d6c,0x51fd1ef1fd1f4b2fd1f6fd16efd1f2fd1f7fd1d1f0c0011fd1f8110bffd16ffd1f3fd1d210fd1f93d701f29fd1d390f420fd1f6fd1f8fd1f91fd170fd1fa0f0c,0x103fd171fd091fd1f41fd0913131e4b331331d6c5c5d6fd1f41e0b23f301fa7faefd172fd091fd09111fd1ec1f0011f0011f88fccfd173f04f04b3f04bf1ca1e,0x4f001f001c6f00f00311c6f00f0031e30f010f0130301e0f00f003c6311b2f04bfc7c7bf1f44f821fd1fbfd1fc11fd1fdfd1fef6dfcaf8dfd174f04e41c7fd1e,0x6bfc71bfc711cafd1ffbfc7bfc7bf0c7c7bf0c7c71e2fd1ed1fd1f011fd1f5011fd1fa0fd200fd2011fd202fd2031fd195fd19611f00f0011f04e0fd130fcdfd,0x175fbffbfb3fbf1e0c4c43131e0c4c43131011d0c4d0c43131b2fbf]) c l6 n6
 have l7_4:=lSF2 rd7_4 438 rx6 (dH rP 2115 69 [0x2e50e0202020202e202020202de2d4202020720027270e996960e210e79d39bc0e210e3a0e06b26b20edd20ea2e60e020e0202020202e202020202de2d420202,0xa2002b22b20e922f1322a2e202b22b22fd0932d92d1202e0020020b20e02b2fd2042ab220a2a02fd093626a2626a0b20b20a0fd093b2fd093b2200200a20020,0xe52e60202dd2f082e20202b22b22002002020e22b22b9b2b2fd204b2b22a2b2e0aa2b20626b2a90900b20b22e0b9bc2b2b2266290090b2b2022b2b22b22ae096,0x960e270e79d39bc0e2a0e3a0e06a6a0e8f800ea2e50e0202020202e202020202de2d4202020a2002a2a0e9ba7001fd2056f0eba0f0e7e0b5003f0e0e0b231b2b,0x2303f0eb27b233b2f0e1b2fd205b2b2f0ef0ef64f646b2fd206b2622b2b222b2e0bdb2fd2076e0336e03036b27660e066fd2080330616e45996e0b2fd2066e02,0xb2fd20920317001fd20a2fd207fd20955d0d15b45d1d0ca3d1b2fd204b2b231b233b2d115b2313d15b5b2b25d1d155b2fd20b5fd20cb2e1662b2b52b2e5bd226,0xe1313667360a06316607066fd20d633b2616e4b26e056b2fd2066e2b2b2622fd20eb2b2617700130212fd20fb2b22fd20e1155001b22b23b2636e0336360e063,0x1660e066fd21061b26e556622fd211b2700130212fd212fd211154016e0ca6e076e033636b2a6631633d061b26e15669696e020206e0c26c2662323662c262b7,0xb7c2260161293c2b7c2c26b76b763610322fd213fd094433446f0246e176e00e066f1b69446e0fd052fd052605500fd2130f69f1dbc2e002f025007f1c529669,0x909696e33636c26c26636103060b76b7fd215fd09499033006b00fd051c2c26fd2166fd21769c2c26c29f459c2fd09496969c2c2fd0519d3d39bcbcc2c2fd20,0x8c2c2fd0946c26c2e0fd20dc2c2fd2106c26c2c2d360c2b70b7c2e2fd094fd218c2fd094fd094fd051c2c26fd2166fd2196fd051c2fd051c290e0990e0990099,0xb09e069e0569226622fd21a96fd21b6e00e0660e066b06699ce6e2fd0526fd21cfd095fd21d65e0115cccc0e0ccfd215fd2180110ccc01cc0e0ccb18fd21afd2,0x1c5ccceceb1ccbcb1bcfd20efd211b2e1fd220fd221b52b2b2990b1b00fd216b09cefd21db59fd220900b0070fd217b05992fd21bfd2212e677020972bd2bd27,0x272e29292bd2bd2de2d427292772bd72727979bd9797bdfd08ebdfd08e2724740726700b1302b16240404040e14e57e10e140044ded440e14070404774400440,0x4e25b3b350e2d50e55d3bcbc0e210e3a0e05e10ed10ec4040404040e040e04e5ab3b3a0e140044ded440e140a0404b3a440044004e2005b3b154b10a0040b10,0x40044b1b14b10e0b1bca0e0fd22200b105b3f4cb35a0550b300afd096b3b3fd0965d9d1500550050e1b30e055fd2235a500a0a00fd096505a0505a0b3050b305,0xb3fd09654040e0a4e20404e15b3b3540040e14ddf08440040e145544004004e20045d15b3bc55b3fd2235e0454e05a4505455a50b104b345e1aa50e2fd2220e5,0x5d3bcbc0e2a0e3a0e05e10e870ec40404040e14e5ae10e140044ded440e140a0404aa440044004e3013fd22447001fd225fd226f0e10f0e7e0c8003f0e0e0b33,0x17b3303f0e77b333b3f0ebab3fd225f0ef0ef64f645b3fd227b3544b3b355b3e04b3fd228b3b351633655303577550e055fd229033066b3fd22665655b15e0b3,0xfd2275e045e1ba7001fd2285515e0b45e0ca35b3fd2235531533b35e1c955d15b355b3b3545c845b355b3545e0165313567350a05315507055fd22a533b366b3,0x5f32b365655b3fd2275e2b355dc5e0b35e1b3177001bab3553b335b35516336350e0531550e055fd22b66f33b36565e0445e17001ba5655ca6575b3551633635,0xb3a5531533d06e0565e025f0222332520511c33bc2531042343342004dc55dcfbefd0975bc5c35c35e14c354dcdcc3dcc3c35e440f024564f1b600766225e0f1,0xc5676550e05fd0345e1fd03405b00633653105003bcbc03309005f47fd097fd22c55fd22d5bc5e0c35c355dc5dc55fd053c3c35e2fd22c5fd22e55c3c35c3d35,0xdcdc0c3fd053c3c35e3c3c35c3fd097f99fd097c3fd097fd053c3c3fd0535d3d3bce0c3c3fd229c3c3fd097c3c3fd22ac3c3fd22b5c35c3e3b1fd22fc3fd097,0x55c3fd053c3b0b0090fd22cc8bc9cef53fd230bc0b00bc466b0070fd22df48fd2315c05115e00e055fd22f01105e0b1f0a55cececcbc5e44bcb15b050e0550e0,0x95005f55b195955fd2315e5445566ce95e2b050e0550e05f9afd098fd2305e2fd0345]) c l6 n6
 have l7_5:=lSF2 rd7_5 438 rx6 (dH rP 2302 64 [0x47474747477040b174e57e1b177b14fd05efd05e44ded44b177b147e047477447b144b1b14e2fd17afd2242320b2b2fd232b2b22323f69b2fd233b2b22fd0540,0x626773b21030fd2344343170e2770010e1177117877fd2327e0077010e11881188fd177fd17bfd205fd2250077fd23507070810770707170108101081810e061,0xe16770077011077fd2337e061e1660060011006fd17c6fd22660010178fd235170761610e17070010170807fd235b400b48118fb6fb7fd206fd2270b40e08101,0x7087fd2360880108b40b40818177fd2377e000770010e117711780e177010018118fd179fd17efd207fd2280077fd2360707081077070717010810010088188,0x177fd2387e051e157700770110e15115700701105fd182fd209550010178fd23617075115110e15050e0100117fd184fd20a2332fd03620676727310fd239234,0x33423047b3fd2377e1fd238771e0505e0018050158118855b55b75dc55dc188181185fd185fd186fd20bfd20c5158dc81dc811585e11e281558188151815aa00,0xa81185f77fd20e5a0a0afd23a5a001a0e05185a1501080011a8010a5a05a00a00b705181a001e12e131322b72e13023233ba213522022bad92e00220ba262260,0x2b3313a2b72a676fd0992b73a0a0b33b333b35132b3ab30a0b3b3f78fd20f0e3b3aab3fd23ab3e4a001a0e1115521313a2b7266230031331e0230e31a1e12e1,0x31322b72e072e0b7320a223233b231212e202e0b225220220b226226ab20e3a0e951150e15f92fd21150e2fd23b0e151510e210ea10303202e1332e230232134,0x2dd20230300b30023322a07002030e04b334132b30e0f93fd21200fd23b00b303030014e10044233220023003412300303202e1332e172e00320022331242e0,0x2e04020b200a0a004400f1d0fd23ca0e0fd19ff1d0e0f1d0aa0a0e090f02b060075646e120206e123236fd054fd0546260626636103464343f0264560f110b0,0xf0266001102ab1020e0fd23d2f6910aa0f1d0fb8bc0b3a0a0e5a0b10b100f025007b0529f025e0fd0365e0233252065925310523433420045e0fd03655250f12,0x655b0f0200969690190f3a0e19fd23e9fd23f0e190e09fd1b0909226022090fd2400e22290226fd1af0090f3a099fd24190f2309fb996966fd2429fd23efd09,0xa995f9b9b0009fd2430fd1aff58fd09a99010bcb0e16363deb0fd244fd09a30fd24503fd09a10b0e00b00030399b0b00090fd22cfd23fb1fd24199fd0f99fd24,0x6051bc5006336350e0531bc50055d3033099f22b15fd2419595e4445e3005115fd2420e25fd244cc50e2fd2470fd2480e0fd242fd1b1fd21a0e1fd249a0a00a0,0xe0fd24afd24b0020905fd22cd3fd1af55fd24cfd1af522fd09b0fd05520e1fd2400f3b0fd09b5fd243fd2465f680f9d0fd09bfd1aefd1b3fd1b4fd21bfd230b4,0xe10fd24afd24bfd09b0b0b007fd22dbc466f6a6e390906e4363fd0546fd24dfd09c361030606fd24e6e1d309060303b06bc570fd1b9f110fd08df02fd1af66f9,0xe90609606e05d36e0336360e0631900603306bc6e3445566005115fd2420e25fd24dfd1c65f3a0f3a0e2fd2420e0fd1bafd21c0e1fd24fa00a0fd250fd2510e1,0xf3a0070e055fd09d0fd03546fd216d3fd1d596fd24efd1d56f7f0fd1010fd09d9fd2529fd253fd1b8fbafbbfd21dfd231b4e10fd254f3afd09d00fd250fd251f,0xd09d0e251150e55b115b10d5b1b10e0b1a00b10e0290e051150e2b10fd2550e15b115b10b1e00e2a0b100b10e7b10e1b1b31b11ab1f3a0fd2220fd256fd257fd,0x9e0b3b10bcb18b11b1ab3b3afd24900fd24f0b3b30b1fbcfd1c2bce0a00b30b3fd23ab30fd23bb1b3ab10e1b1fd2580fd259fd25a00b30b15fd25bfd25c50fd,0x2505f95fd22050b1515150505e10550e45070e05fd25d0e0440e1505aa55fd25efd25f50e2fd2510e6fd2585e10e3a0e5fd25d0e370eacc5fd1c65511550e450,0x10e1fd24a05fd1c4fd22150fd259505e10505fd25d0e3f3b0e350fd2605fd2615e20fd25d0e85aa50fd24b0eafd25a0e3a0ef305bcfd2525fd262fd09f0b1fd2,0x5e90fd1d5b00fc1fd09fb0b0bcbc5bcb0b06363b0b0deb030fd26303fd09f10fd25bfd09fb00b00033001900b1b00fd216b0095fd2535fd2649fd25ffd2659e0,0x336390e0931990096d3033009199009e269e0569226622fd25c96fd2655fd262fd26450b10fd254fd1d65e205505050150f3b0e3440e050e0505fd1d55e00440,0xe2f5ab15fd265fd1d45e205f3b5005fd25d50e0b007fd217b05992fd260b05e0f81fd0a0fd24c5e263365310500355d3050bc0330900bc5e1fd0365e2970fd1d,0xaf120655fd08df02fd1d5fd2619e0336390e093190060330990e09bc69e1695d399696622592e3a22020020020202be2f092022a2202020a2002a2a200200202,0x20a20ecb180e2f1dfd2660e0b100b10b11b1b1a0e06ab160e0b1b10a0b160c5b105b1b16b10a0b1b1ae00fd2220b1e107002c3c320e14b1240044b1c3200fd2,0x6700b10e0b1b1fd0990b1044a0a004400d2084e100f1d0fd266a09044a004002]) c l6 n6
 have l7:=(LNa (LNa l7_0 (LNa l7_1 l7_2)) (LNa l7_3 (LNa l7_4 l7_5)))
 have n7:384=rd7.length:=by decide +kernel
 have l8_0:=lSF2 rd8_0 384 rx7 (dH rP 4806 49 [0x2e0332e0b52e13a23233d02b32e5ba22f0bf0f2e2baf3c2e1c92e0f1622ba292ba242ba2462bb1e0b612f0bf0f2f24b3f241e1f25112bbb53231e0c1bb11b0f2,0xa1e62b8cb12f1ef1312bbb53112b6b731e1262631311ca8313112e2332e0c92e0b42e0ca32b2f4c2231233d0212e6d12e0b2f972e1b52e0f1f22b2292b22bd2b,0x22bc62f2412b3313c82b542b7b331431c82b52f246b46c82ca3f24b3f26b3b331d033d022c85b35e2b3b32f242d1b3e1f2bb3e04c85b35f2c4b1b3b3b14b3b34,0x24b9b32b9b94b3b38b58cab4b4ca1881881188f3cf25f97f2b88b5cd18818118181181e088188f3d118e11881188cab4cab41e281881817ca7ca711717878171,0x187ca7ca71171aa18118f16f2af1ff2c1e381187171e3a1a81812e2c92b52b52b72e282121242b8cb24b92b7212b7212e21212182482112412027272021b1020,0x11204121404112682812424242441144b114e22b52b52b72c92b721212b72027272021802011201121801e02e682121282f1ef132b9b92e21212188f3d281821,0x1211268281212626261e28188181b611b6b6b0b0b618818118bebebbb9e0bbb5bbbbb6b7b9b9b61b61e48118b611b611b6b711b6b71e088b681b611c4b6b0b6b,0xb60b07b60b071e2818118011808818818088118011cfcf1e051154b7b8bbc8b54b94554188141144b8e0be44b7115b74141541e14181484115414047474041b,0x104011404141404114584814e61144b1144844841b61e0b01c11e6bb1b81f15c811bb12bebe2f0db3f0d11232311262631311ca83131122b3f0dbb55b3b34554,0xb1b3b3b14b3b344b9bc4f0d123322f0d6b46c82ca3f0db3f2db3b331bd33bd225b3c85e0b3b32f0d2beb3e12e5b52e072e0b520272bd20252e65f272e7622626,0x2926242624bbc1b0c1e025f2725e0b61b61b0b02b02b0e1bbbbb02bbb5626b071b0f201bf11bf2b8cbb02f7cf2eb02bbb56b072c106b0770700c7c7c40c4f4dc,0x52e872e0b522c9220a22772bd202b02e652e562262629262626265b025522567652b542056746752b5550a05770c4502255c8454e02525e7c855b15f17545b34,0x24b9525fd0794202720212021202b720082020020e120e020e0200720072e20227220020720202f202f172e2020207200272720e0b420e020202002070e570e2,0x2e6c92b52b5202a2b12bd242b8cb24b92e2b7212b721272b12c5c924c925242027202725b42c95242424724721b1020b11204121404774ab144b1b14e22b52b5,0x202c92b721212b7202b47b4272b502150205120bd121bd05772e2b522b422a272bd2bd2f7cf2e25fd0792e27272c5b52bdb5252525b42b552bd2bd2b557257b4,0xbda7bd5a75bdc5bd597970070e170e270e210e19f219f180e170e3b70e210070e07e10e1b40e980e570e870ea70e070e35caca5c155c17aa7bfc4c4bf5bebbb9,0xb955b5bbbbc105b95e27575c4bb5c4bb5e2b7515b751c15b4c1bb5c15c15e07557505750577c47a57a77551a071505c4bf550c41bf0515775b4b4545b454c840,0xb8bbc8b54b9b1aab14c5c544b8e0be44b455b444b7515b741575b14c5b454b445544047b4b440c84745b44c854e37b44c84741b1b80f6540b1b8184041414047,0x74ab1447b1b174e2c1c1b611b6b0b01f21b01bf11bfb0bbb0b8b0f3ec8c1b0bbc125be25e0b0e12b02b0b0bbb0bb26b072bbb5690900c7c7c40c4f3fc52255bb,0x445e4f185b14b35445bc45b025522567652b5950a05970c450225545c842525e3c8552082e302020e08202020020f1a2e508020202be2be2e202020a2002a2a2,0x2020202020e6f400e29e011707902180200199d201109d7ba92929e0ba99f4ef66992ba29f28f4a69f4f992629229f094ba944f5094be1be1e09f4ef669d7e0,0xb61b61f19f517171f41c0f2fc0c0c1b0c1b00707bebec0fbd1c08010f670bf11bf9b8cbc09f42f30b99c080c001e00b900f430101f31cf9e2117097a9900190e,0x91899f0a01109c02929e3cc2b229f44f4569f32992629229f529b29bd9d79bcd7c071170d77a7d7001d70e0d718411d700400d798011099b3b3beb1beb1e0b3,0xb39d79cc5b35b3f33f98fbed5f46d5d54545bebef09f094b3b3494b9d79f29f29471817a07701810a1e28118f28f19f44f3300170010e117b701080b70b5110e,0x7187a100aaf470a0a0b7070b70708107a07070aa18010a18010aa801e00aaf990aaf530a81810e3a0ef2071170e280e310f4af51f45f980e6b70e2171710e1f,0x480ef2080e2fd0ec0e0f54006e10e0a0a0e0700be0e76f416fbe0e0a0a0e4a0e3a0e06a6a0e5b50eda0e0a0e0b50eaf550e3f9a0e5a88a8e0f35f5700fd0f2f5,0x60cfcf0f4ff2ff32f46a080a8a00a08f47a0f48a8a80cd0e0b50e1f580f22f23f680e2f9b0fd0f900cf0cf0e4be0ef00cb0e38ae10e280e2f09fbdf52f090e7a,0xe0ae10ef40f9c0e290e09e01909e01719009a0e0f580e340400980e490e190d20e340040e090409ba95459490094c9989b5414ba944b8cb94b9455490094b75,0x15b7414baf9954fd0ec455440f0a4f0a0404740474e610091404004400940404141404004e1a11a0e2c00e5f50c0d7d70d50e8a0e0a1a10b70e210e1f220ef70,0xc00eb80e4cf0d2099199117090a0e690890b80e390e0909e0009a0e0f230e5f4090e590e39b598919c99b7b2191ab700af9d7b4970f7e0b5910f7f0cb009d210,0xb21910e29b29a0a909d200f4090b2909f42f309f29f290b2a090090b2f53b20f54ab2ab200f55d2f680d20d20e2a0a0e19d200900f9c0b20b220d22021202b7,0x20202020e12040204040b82e60020be20242b8242e202020a240252420020024242424400440e0b84e201010a0e7200200f6a0f6ab800be02e0be2bea0212100,0x2e0020e1c00e3c080e222a11a0aa010010110bebec0b9e0be8c0bb11b9b901a0100101f9e10fd100a1a1ab711ab71100c00c00e4a00a00a700a70e1100100110,0x110e0101001100110e1b10b305400400f1a0f6ac04004240f6a20e1be02be2be2e0121a0e020aa20e0220e2d580e1d50e2225b3b354554b10f1a0b1d541b8bb,0xb884b94b3b344b8e0be44554500b14b7515b7414b3fd10154fd102455440d54d504047b8b440b8b5474e2044044100b8cbb11b8404004400b8b1b84040414140,0x4004e111b611b6c1b0b0c1bec0bf11bfb8c0b9b8bef80d51bebe12bebe2f05bef05f9ffc02121c0c02626fd106c010fd10701c0800fc10101fc2cf22bef05c0b,0x1b15b3b354554bed74b3b344b9bc4f05be21122f056a6f05201f050e0d518011022b3b3b1bebeb1b3b32f052befc3f5ad5d5f81d52112b72a18212ab7b52b727,0x272b70aa2a1121a82aaf9e2aafd10122822a2e210a18121282f9f2fc3202e002002010e02182a120a2a028126a2626101010a180818120e020e02012021202b7,0x20202020e1200fd100200fd102200200a20020e52e60e1802fc02f5a2e202021212002002020e280e080ef30b80e5cbae10e5f1dfd106f1df810e3fd10d0e4a0,0xe0ae10ef70802e1c92312e0b72e13ba23233d0252e45fd10e2e3ba22bafd10f2e0422c92e0fa022ba292ba24252462e6c92272e002a272424242e44fa12e7622,0x42629242424249e0ba9a0a9029b82009e010ba909b12e09299b1fc4992ba29f82fa269f6b992629224e0ba944b1949a9a0e2be0e2be0e210e19f839b10e6b70e,0x2100a0e0b1aab10e1fc50efa0b80eab80e010e3b9b9b611b6c1b0b0c11f83b81bf11bfb9e25f0bbe54554b1f4ebeb14dabe42b9e04b944f84f852fa32b82ba2b,0xafd11bfc6262626269fd11d9b89f509f86bddabdb84f6cf96ba4baf87f5e2e0b9b92e69292bd2bdb9e12b62f0f2be2b62b62f272be2b62be9f662be9f072bfbd,0xda2bebdbfb9e02e2f4b292daf6d2bdf6e2f6f2fc726fa42fd1279262626269da9bd9fa59fa6bdfc8dabddafc945454e2b14b14e2b9e345545f375b14dafa754f,0x884b65fca5b64b85fd1305f8945f704f7154e2b64fcb4b64b845454dab144b8b1fa8b1f074b8b1fd136b1fa94bf4da4bf4b84f72da4daf8ab9e0b6fd10eb8b6b,0x6fa1b8b6b8fc4b8f07bfdab8bfb9e0b6e2f73b6f07b6daf74b6bff8bb6faab6fabb6f5cfacb6fadf07b6bfb6bfb6fd142b6f8cbfdadabff07faef07fccbff8dd,0xabfdafcdf06b2b7ba313c9b7707703003277ba30230fd148770330f06b32ba2faff4bf37f73f06f062929e0babaf75baba6bafceba62626224baba44baf8e42d,0x9b52b72fd10f18212c9b7b52b727272b721f82a2aba12f5eba121f5ef5e5d9c822f3c22c92e2f282ba2ba2f5ef84f6dfa7f742d95d92c92e0c92baf752c9baba,0xc9f9625fb02c9526f8f2c962c9626f5e2626bae15fcfba55baf5e5204c4402c42bd42baf96c924424ba4ba4e12ddb52b721212b72027272021fa2020ba14ddc8,0x2e6f4a2baf85f6ef88f8b2dd4dd2e2ba2ba252426fd1502c9624244fd151ba45b25335e23a53533d05e1c8fa35fca552ba255bafb0552424e05ba6625c96265f,0xb1ba59ba954ba45226e0116900667967600160e061726b860020066fd1530110659696e0262665f5c6e52626e0292c9c99e0c96ba65656225546ba446549d3d2,0x97619167919f6b0fc5909f0a189fb260906fd15590ba191fd07205d3d5969699f4f99f0a96969ba9fd072fd11bfa4f70fac9d35d39bafce69f0a6e2baf8f6baf,0xd1506565c9e09ba9ba9b1fd1569f0a5fd0726ba656565bafd0725202720272e5c9c9f0a242424242deb52b721212b721902091204121404dec82e29292bd24fc,0x6fd127f71fad2de4de2ba292bac924c92ba244ba944b194e2]) c l7 n7
 have l8_1:=lSF2 rd8_1 384 rx7 (dH rP 5094 4 [0x46464644b54e07440474e5c84664fcb44262464642624642424e1694e222b1d7b111707b10418040010110b1e1d5b1f1dfd11db1fa8b1b12f502b1fcffd151ba,0xb12ba2b15b1fd156b1526269494e0bab14ba4b199be11fd157f4bf37f73f06f06b3f061e5fb31e0bb731311b01fb411c111b007071130301e1b81fd15a11fd15,0xb73101fd15c73100ca030311b2f06b61f251b6bbb6b0b0b61f19f9f1dfdf11dfdff84f6dfa7f74d9e2c8d9b6bb1b61bb11fb31bb11bbc7b61fd15db6bb1b6b71,0x1fd15e8b6b7bbb51e0b0fd15fb6bb1b6bb11c4dfb6b0b6b0b6b7b07b6b7b071e2fd1601f9011fd162a11fd163adfdf1dfdf1dfdffd164fd16511dfdf11df8d9b,0x5d91c41c41c7bb1c41b61e2c41c410c78c4c410c4c4fd166fd0a6b611b6b6b0b0b61f51fc01f85f6ef88f8bdde2c8ddb61b61e2b61b61b6b711b6b71e0b0fd16,0x7b6bb1b6b0b6b0b60b07b60b071fd1681fd16911f76011fb50ddb5ddfa35fcaf245e0be1cb11f911f3811fd15d1e0bb1e0bbb53131e3d05d05c11bb11b01fd16,0xe3131e3ca83131e3b2f24b61bb1b5131131b61b71bb1be1e0b01c11e6b61fd16fb5b84b8f0d4e01e2bb131311454531314ca834311b2f0df6ffd130faaf24f24,0xb3f24f911f3811fd15e1e0bbbb131e3d0b0d0b0c11bb11b01fd1703131e3ca83131e1c71e1dfb2f24f1e1f13b61b71bb1b61e0b01c11e3c71e0df11bb1b61b6b,0x71bbfc7f89fabf0df0db3f0dca1e3bb131e0bbbb11d0b0d0b031311ca831311b2f0dbbb0b0bbf41c0beb0fd171b0b0fd172b0fd17365f5c65e0b01b01b0b0b61,0xb61b0b06161c11c1bbbb1e0bb11b0bbb0bbb00bb06b070bb06b07c1c1fd174c010fd17501c070bf11bfb0b8fd176b0b0fd177fb6b0b0fd179fd17a0b00b0fd17,0xbfd17c0b000c70101fb7c566b011b01c0f2fc01c0fd17efd17fb0b0fd180fd181c711c7fd11bfa4f70facd3e2d5d311fb411c0b01b01e0fd15f11fd167b01b01,0xb0711b0711bbe01e2c0fd1821c0c011c00fd183f2211c08c00c711b0fd184fd185b0fd186fd187b0fd188fd189b00fd18af77b00c71c71c70fd18c811c7011fd,0x18dcfd3d2d3c1bbc1bbc111b6bbbbc0c111c4c1bbc1bbc10bb7c10bb7b611b61c0c01bf11bffc6fd127f71faddee2c8de1e3bb11bbb61b61b6b711b6b71e4c01,0xc011c0011c00bf1bf1bf0c7811bf011fd18ecfdeb5debbb064fcb64e0be4cbb0b0f784fd190b0b06b06b0b61b61b0bbc1bbc1b04bbb5646b07b0b070701b01fd,0x1914c7c7c44c4fd192c5bf1bf166c1c1bb4b5b067b067c140b0bbb0beb611b6b0b01fd193b01bf11bfc1c1b0fd194b5b0bb64b864e0b0e16b06b0b0bbc1b0c1b,0xb46b074bbb56b10b104c7c7c44c4fd195c566bbb065fd14265e0f78b0fd190b0b06b06b0b6b0bb1b61b0fd196b0bbbbb0c1bbbbc16b07b0b07a7a1b01fd197bf,0xc7c7c4bfc4fd198c5bfb0c71bf1b0df66f7cb0f2ec1c10b0bbb0c1b611b6b0b01fd199b01bf11bfb0bbb0c1e00b0bb65f8c65e0b0e16b06b0b0bbb0bbc16b07c,0x1bbbb7a7abfc7c7c4bfc4fd19ac566c0fd106fd11db1fa8d7b1e0beb1cbc0b9fd19bb1f92fd160fd1687171b61b61fd174c0fd182c0c00707c1b0c1b01b81b81,0xc08010f790b8b80f930101fd19fcfbf1bf1d7d711c0b18c000b9001e0b8c0b9beb611b6c1b0b0c1b8c0bf11bf11b8fd1a0d2fbdc0b84b8f054e0f90fd1695151,0xc0c045451b81b810fd1a101c0804fd1a20141fb8cfb8f05c0fd107fa5fd136faed7e1fd19bfd1a4f92fd162f76a1a1b61b61fd175c0fd183c0c00a0ac1b0c1b0,0xc0fd1a11c0c010f940c0f940fd1a60101fd1a7fd1a8bffd1a9c71bf1fd1aadfd7d7f42fd1abf301e0bec0b91b611b6c1b0b0c1f94c0bf11bfb8c0b91e1f67c0f,0xa6fa9fccf05e1fd163fb5a1a1c0c00a0af79c010f9401c0c00fd1ac0101fb9fd1aef05f050e0c00e010e010e0b70ef40c00e01a11a0e6c00e1f86c0f05f050e7,0xa0e0a1a10ef40c00e2f00cacaf00bfc7c7bff0cf43fc1f0cbfc7c7bff6cfc8f72f8df5de4bfcacabff0ccaf00cabfcafd1afc7fd1b0cac7bfc7f00caf00caf00,0xf00ca8f00f00ca8bfc7fd18cbfc7f0cbfe2c7bfc7bf0c7c7bf0c7c7bfc7f0cbff0cf93f0cfd1a2f0c8fd1a60f0c8fd1ac0bfc7bfc7e0dfcff5de01df1c711fd1,0xb11df11c41c41e2df1c7e18c411c4c4f4df3fc41f31fc21f87fc9f8afcdf14e4c41c41e2c41c41c4c411c4c41e0fb7fd18dc4fd18e1c4fd192c4fd195c4c4fd1,0x98c5c4c4fd19ac51fd19f1fb811fd1a7fd1a811fb9fd1aef14e02b9b52b721212b72027272021902091204121404b9b92e69292bd24b8beb8cb2b94b92e2ba29,0x2bac924c9252426f0a2c99242424244ba944b194e27b4b47b477b57aa7bec5c5f5fbecbb9b97e6c5b47c5b47b47b477b47fd1b27c57c57b57b477a7a7a7af5fc,0x5f5fc59b29a0e2d20e2d20d20e210e19cb9b90e2a0e2a0b70e2100a0e0ab2ab20e2fd1b30e0fd1b40e4b40e0b50ef40d20e0d20e810e0d20e3af4cbea0aa0be0,0xd20fd093be0becbb9b90aa0a00a0fd093fd1b5a0fd1b6afd1b7afd1b800fd1b90fd1ba0e3a0a0e1d20f7f00fd0930fd093b611b6c1b0b0c11c0be1bf11bfb8b,0xeb8cbb9e4c11b61e4bb11bbb61b61b6b711b6b71e0b0c0c1bb1c111c4c1b0c1b0c10b07c10b071e2c01b811c0011c00bf1bf1bf0c7811bf011dfcfb9b5b9f06b,0xab233b20f067e0b5003f060e0b2312b27b230230f06b270330f0612b22fd1bbf06e12929e0b2b2fbab2b26b2fbbb26262622bdb2b2bdb8b2fd1beb22d9c92b72,0xd918212b5b7b52b72d97b4272b5b7b521d9d9afd1b52ab2d9182d9b2121d9f60d9d9bb22f9722b52e2f442b22f60b22f60f602d9e0d1e02b52e0b52b2fba2b5b,0x2b2b5f5f2b2fd1bf2b5b226fd1c02b562b5626f602626b2e2fbcb2fd1c2f60b2f60b220bdc42c4bd02ddc92b721212b7202dd7b4272b50b521dddd0fd1b620b2,0xdd18ddddbb2bdbd2b2f5fb52662bdb2bdb2bdfd08ebdfd08e2e6f452b22dde0f08e02e2b22b22b22b226f952b562626b2fd1c4b2fd1c55e0b2313b55b5d0f245,0xb45b5d0ca3f24b2fd1b7b2b231d033d0f24125b7b231231b55b55f24d1525b9b22b95b9b2b2fd1bfb2b22b52b2e2662b2b5626b2fd1c6b2b29b29b2bdb2bdb22,0x2f0db2bb4453354f0d5b45b54ca3f0db2fd1b8b2b2314334f0d12b9bc2b2b226629b2b29bdb2b2bd224f0db84b2b22b22b5b2b266b2b26e01169006679676001,0x60e061726b960020066fd1c701106b09696e026be6266fd1c86e0bc6e32626e0292b5b59e0b56b26b56b5622fd1c9d2bd6b26b86fd1ca69d3f0a97619167919d,0x30fd1b3909d2189d36d30b4906d3fd1cbfd1cc90b2191d30d3d3c0969699f3299d29fd1cd696fd1ce9b29fd08f9d3e0bce09b2fbb69d26e2b2fd1c06b2f956b2,0x6b2b5e09b29b29d2fd1cf9d2d2fd08f6b26fd1d06fd1d16fd08fb2fd08fb2202de7fd1d2272b50b52dec92b721212b7219de0fd1b4209d21820bd121bd0dedeb,0xb2e5b5b5d22bd2bd2b52b52e29292bd2bd2dee0d4e02b2292b2b52bdb52b22b29b29bd9d29d2bdb2bdb2446e14667664b5660a06774c4646b024066726764b56,0x6466424b96264fd0796e126266b52b526e0969fd1d3bd66b22266bb446e14667664b5660a06b174c4646b026622662669fd1d4696b26bd226646646e4b5262b5,0xb1b171170d77a7d7001d70e0d7180110d7c0211d700200d7b18d2f1db1d7ccb12b1b9d72f29b1f29fbcfd1c4b2b22b22b2fd1c9d2fd1cfd2d226269b89b8e0b2,0xb2bdb2bdb299f05b8c04451154f055a5f05401f050e0d2184114f05b82b9bc22b2b222662b8d7bdb2b2bd99f52d24f05b84fd1c2fd1c5b2b2d2d29b89b8b2b27,0xb4b47b477b47aa7f61c5c5f61b8cbb9b97e6c5b47c5b47b47b477b47fd1d57c57c57b47b477a7a7a7ab8c5f61c5ab3b3a0e2d50e2d5010e2d50e1b1cbb9b10e2,0xa0e2a0b70e2100a0e0b1b3ab10e2fd1d60e0fd1d70e4b40e0b50ef40b80e0d50e8b80e010e3af26f2da0aa0d500fd1d80fd096fd0960b8cbb9b90aa0a00a0fd0,0x96fd1d9a0fd1daafd1dbab800fd1dc0fd1dd0e3a0a0e1b80d500fd0960b8f061b733b70f067e0c8003f060e0b331477b330430f06770330f06babeb3b3fd1def,0x6e15b15b1e0b3b3fd1dfb3b35b3fd1e0b354545e04b3b344b3fd1e14d9d9bb5b75d918515c8b7b55b75d97b4575c8b7b551d9d9afd1d95ab3d9185d9b3151d9,0xf625d9c95b3f2bb35c8dc55dcb3f33fc3b3f62b3b3f625d9e0d1e05c85e0c85b3fd1df5c8b3b3c8f6155fd1e25c85dc5fd1e3dcc85dcc85dc5f625e1b3e15fd1,0xe4b355f62b3f62f625404c4404c44fd05e4fd05eb3f61c84e2b34b34e1ddddbb4b751415b7404dd7b4474c80b541dddd0fd1da40b3dd184ddc95b3b354554b3f,0x98f5ab34dde0f08e045545b35b3455445fd1e54c854e2fd1e6b34515335e1b45e0ca35b3fd1db5531533d05e1c955d155b3bc55b3fd1e25e0454e05b345c8545,0x5fd1e75b3b154b345e1b06116bc00567bc67500150e051745b950040055fd1e8011066c855c8fbed5be55fd1e9656bc5e94b14c8c85e0c85b35e2445545b3454,0xb85e0fd1ea4d3d3c0bc751bc157bc1b1d30fd1d6bc0b1d518bcd35d30b4bc05d3fd1ebfd1ecbc0b31bc1fd06e05d3f0a5b3b35b1d5f46d5b1d5fd1ed55fd1eef,0xd06eb3b3fd06e5d3e0bce05b3fd1e05b1d55e2b3fd1e35b3fd1e55e1c8e0b1b3b1b35b1fd1efb1d55fd06e5b355fd1f055fd1f155b3fd06e54047defd1f240c8,0xb5474c84c84dc4dcc8c8d54e5dedebb4b7b3141dcb741b1de0fd1d740b1d518404141404dec9dcb3b3dcb1d5d5b14b3b344dee0d4e0b1b3dcb14b3c8dc4c84b3,0xdc44b3b144b1b14e3b045464e074e0b5440a44774e5c945446445bc454455454e5554e4b1c0b11170b17ab1b1001b10e0b1180110b1e1f0ab1f81b1b1ccb1b1d,0x7bcb1fd1e4fd1e65b35b15b1fd1efb154545b14b14e1b34b1e02002b721212b7202727202100201120112100277cb277b8221212e3002012012002be2be2e202,0x12172072121207270202026260e1101001010e07b71e17b7007e100110e111001e1007e0fd1f37e0b871e17077010e11001100faffd157fd1bbfd1de01701001,0x178fd1f4170771710077fd1f507070e27070e1101001010770100170807fd1f48118f75fb3fbafd1df00b48fd1f608080b50080081078070708818010810101,0x801087087fd1f708181711770807fd1f5b400b40110fcefb4fbbfd1e01887b400180188fd1f6180871710b40e080e17087fd1f80e2b40b400101511545541001,0x477cb7be4741144b8b84415410014b7115b741417147411541407470404740474e610011404004400140404141404004044047e0fd1f97e0be7b71e17b7007e1,0x110e111001e10e27117077010010110f8efd15afd1befd1e1017010010178fd1f717077117110077fd1f807070e27070e110010e11001cab4b4ca18818118f,0xb0fd15dfd1bffd1e281818fd1fa18e11881188cab4cab48b58cd118e01e2818118118e018811811818b5871817b41af47a18b477b48118f8ffd15ffd1c0fd1e3,0x1188fd1f618187b417181887187b4178b51e2afd1fb18a881178b47b47818171817a07701800a18118fcffd160fbcfd1e4afd1fc0a0aafd1fd00170010e110e0,0x7187a17b701080b70b51100aafd1fb0a0a08107a07070b7070b70718010a118110a0aa8181a8010a1e20aafd1fe0aafd1ff0b71a18015ab7b50b707070b70aa0,0xa1101a81e051815a055010a01881185f90fd1c2500150010e110e05185a100a0a008105a05051010110a118518108081880e6808711710f48018b400b4fd150f,0xd167f95fd1e51080187001717108b510fd200180b40b40e4a0ef2071170e280e1fd151fd168fd1c4fd1e60fd2010e2fd2020e571710b70e210e1fd2000ef0080,58640]) c l7 n7
 have l8_2:=lSF2 rd8_2 384 rx7 (dH rP 2852 68 [0x40404040400fd203400fd2044001400b740404040e14014040e0a4e20404e1511540040e284fd169fd1c5440040e141544004004e20e282112b721212b720272,0x72021902011201121bd02c95b52b75b9221212e3921212bd2becb2b952e21212182182121268281212626261e2815bd1bd1e15b71e15b7505757501180501150,0x1e1805b95b55b75c951e15dc55dc188181185f91f38b9b955151e488fd1fa18185151158dc81dc115e21e281551817ca7ca711717878171187ca7ca71171aa18,0x118fb1fd16efd1c6fd1e71e381187171e3a1a8181e1b61e1b6b6b0b0b61881881188b8b8bbb9e0b6b71e1b6b7b60b07b07b601180801188081e0cf1cf80bbb5b,0xbbbb9b5b6b7b61b61e48118b61b61188b681b611c4b6b0b6b01e281881812112b721212b72027272021902011201121bd02b7bebb2b5e0221212e39212812bd8,0x2b8be2b8b82e21212182182121268281212626261e2818bd1bd12002b721212b7202b478212be0210be0b5209be120bd121002b8becb2b9beb82e3b47272be20,0xbe0209be2bd202befd1712bebe2b422b4220292f36b420b42f362f3620b42fd09e0202026b42fd09e60e190fd2059fd0ab00f360f360e06b761616b7006b4786,0x10f3a0710e1610061f11100fd206b96fd207fd208fd17c6b86e10f3a676b47060e170f11606fd172fd1736fd1c8fd1e9066060070f11b460b46f116f1100b40f,0x3a0e3f3a606b40e170700f110f115aa50e0a0a0e0fd2050e55fd174fd1c950e2fd2090e0a0a0e5a0e05e10e2a0eba0e0a0e5b50e5b80e5b50eb705f39f39545b,0x454fd06db10f9a0b1fd0ac4b8b8cbb8be4b94f39f3944b8fd176b84b84b455b44500b14b7515b7414f39b454b4455440b44fd06d04047b4840b8414e37b44b84,0x74100b8b5b11b8404004400b8b1b840404141404004e1fd20ab95fd20bfd20cfd17c5be5b751515b7005b478510f3b0710e1510051f1210e25f12f1250f3b55b,0x4070070f12f1205fd177fb6fd1ca5fd1ea055050070f12b450b45e100b40f3b0e3f3b57057b40e150070e0f12050e097619167910fd20d0cd009fd0ab186fd20,0xeb400f36191009fb2fd20ffd2109d3fd211fd212969690f350f57009fd0ab0b40e06fd20e0f36909fd17efd17f9fd1cdfd1ed90b409b46b400b460f36b460b46,0xf366f360fd09eb40e190fd2139fd0ab0e2b40b4b4fd21400f360f360e0676161677fd0ad180e0f3a0b5616fd20eb40061f11100fd215d36fd216fd217f776fd2,0x186e20fd0f20f56007fd0ad6fd20e0e0b400f11606fd180fd1816fd1cefd1ee60b407b460060f11b460b46f116f110f3ab40e170fd2197fd0ad0e2b4fd21a0b4,0xb40f110f11a88afd21300fd2190cfcf0fd156fd182fd1cffd1effd21b0f220fd21cfd21da00a08fd1fba0fd200a8a8a080a80e1fd21efd21f0fd220fd22100c,0xd00b500cf0cf0e18e05f39f395b10f9b0b1fd0ac5fb2fd222fd223fd224fd2255d3b40b40b4fd21a0f39f3905fd184fd185fd1d05fd1f050b40b1b4575157515,0xb400b450f39b450b45e2100fd226cdb11fd0ac80e0fd06db40e1500fd21efd21fb1fd0ac005fd227b400f391510e8b45fd2270e0f3905fd228d35fd229fd22af,0x775fd22b575151577fd0ae180e0f3b0b5515fd227b40051f1210e25f12f12570fd0f907fd0aeb4fd21400b4b40f12f1205fd186fd187fd1d15fd1f150b407b45,0x50f12b450b45e10f3bb40e1500fd220fd2217fd0ae0e35fd2270e1b40f12052772b721212b72027272021902091204121402c94b5204b92e3727229292bd24,0x2becb2b942e27292c5c924c92c92426b42c99242424244a944a94e26774b761416b7404b47b4474c8041604061404141404b94b5404c96e14c8676b4746a674c,0x5644f78fd1906fd0794466467674c5b464b44b46446b44c864e2c84e0b44a744a74e300740074001400b740084040040e140404040404740417e140e0740e274,0x44fd191fd1d3440040e1407040477440e0b440e04e204e07400440e074e26776e3767667a6776c46bf6b8bb6b9b96b761616b76067676061a0607160c4161b,0xf06b5bbbb6b5c106e27676c4bb6c4bb6ca6cac16b4c1bb6c16c16c16c167c47a7a7abfc4bfc42772b721212b7202b47b4272b50219be0fd22c209be1820bd121,0xbd020bebb2b5e02e3b47272b52792972bd2bd2b8be2b8b82b522b5227292c5b52bdb52b52b526b42b59262626b42b569a9bd9a9abdc5bdc57e10070e170e270e,0x270e1b1fd193fd1d4b10e170e3b70e210070e0b177b10e1b40e980e570e870ea70e010e5b11170e1b1080e6b1b11b1b10d5b10e1b1b10e0200b1a0202b100fd2,0x1b0020200b10e5902002b721212b7202727202100209120bd121002c9b1821b1b92e6002092bd202becb2b9b12e20292bafd1fc20fd2012ba2b120f0a2f0a020,0x2026260e190900ba0b100b11170b10a0e6b1080e1b1b11b1b10beb10e1b1e00e3a0b100b100fd21c0e4b10e1fd22d0e1b10e1b1b7b31b11ab700afd22e7b4b17,0xfd22f0b5b110fd1d80cb00b1d5100b31b1100b1b9b18b11b1c9ab3b3a0aa0b1d50e0fd10d0b10b3b30b1fd19bf92f29f29b10b3a0b100b10b3fd1fdb30fd202,0xb1b3ab100fd209d5fd21d0d50d50e2a0b10e1b1d50b10fd22d0b30b140040fd2304040440404e3080e085aa5400440044b8b840e2fd22d400440a04045540e14,0xe60404e2040080400400fd2310fd231d2010a0e814e10e1c044511540040e2c00840044b8b84a0e3b80e0a11a00aa0010e110110b8b8c0b9e0ab71e1ab700a7a,0x700110e111001e100b88c0bbb9b51101a0100101fd1fe10fd203a1a100c00c00e3a0a0e1101001010fd231c0420fd2314002b202200200fd2300e294451154a0,0xa0040e3d20840044b8b84e00e1d244a0e3b82002b721212b7202be7b4272be0b5210be0cb209d2120bd1210021bebb2b5b882e202e0020be0209d22bd202b8be,0x2b8b82e20292b2fd1ff20fd2042b22b220d22d20202026260e190fd2309d200b20b2]) c l7 n7
 have l8:=(LNa l8_0 (LNa l8_1 l8_2))
 have l9:=lSF2 rd9 159 rx8 (dH rP 2083 74 [0x8cd818e1b58cab4b4ca18818118f0bf0ff3cf1618e0181e488f251818818188b5cd18e0b4f2a1818181818181818188f1e188f131818e118118cab4cab41e281,0x8818188b5188188b4188b51818181818181818188f4c188f9788188cd8cab4b4ca18818118bef1fbef268181e48118818118e118118cab4cab41e281881817b4,0xb47b5cdb57b4b5e27aa7c7c5c5c7f2bf2cf3df157e2b5787b5787e2c5b47c5b47b47b47b4b477b47cd7c57c57b5cd7b57b4787b47f2d78c587b4c5cf78b4f277,0xb4b4f207b47a7a7a7ac7c5c7c5b5e07b578787b57b4b4787f7c7b47878c5cf7b4c587b4b4f2e7b4b4f4d7b4b47b5b57b4b5cdb57aa7bec5c5c7bef17bef217b4,0x77b47e3c5b47c5b47b47b477b47cd7c57c57b57b4b5cd77a7a7a7ac7c5c7c5a88a0aa08d880f188e20cfcf0f65f3ef3ff1a0aa0a00aab5080b5a808f40a0f4ea,0x8a800f66d8f280d80d80b50b40b50b40e2a0a0d8f180e18d8080f4a080cf0cf08f4ff500f19f51f410cb0cf0cf8e00b5a808ab50b50b40b40b50f18d8080cf0c,0xf080f2ffbdf670cbf42f30a88a0aa0880f188d880cfbe0bef43bef310aa0a00a08f44a0f45a8a800d80d80e3a0a0e180f328d800cf0cfbecbcbc9b5f528b88c9,0xb5c9b5f33b4b8b4c9b5b88f98fbeb8f2ff0a8b88f5ecfb8cff968b8cbcbc9f0bbec9c9f2bbec9bef65bef0abef5ebef96f46f47f99f53becbb8cbc9e2f48c9f0,0xac9f5efd0ecc9f96f54c9f55c9b8c9f9af35c9f57f0ac9f96c9f96c9fd0f2c9b8f0af5ef0af96b8f56f0ab8b8f5ef96b8bbf0ff1fbbbbf2cf17bbc0f3ef43c0c,0x7dfdfc7f46f47f99f53cbe4bbe2f58bbc0bbdff22bbc7f23bbf68bbf9bbbb5fd0f98bbb5f9c8bbf9df7ebbf7fc0bbc7bbc7bbf6abbf9ebbb5fd100b4bbb5fd10,0x1b4c0dfc0c7c0fd102c0f80c08f9ff19c08fc0fd106c7dfc7dfc78fd107f7adfcfc78dfcffc1f63cbe0becbfc2b5b5cb8b98b5e1cbcbb4fc3b9b4b5cbb5cdb98,0xcbcbf5af81b9cbd2cb8d8b98cbcfb9cfcb8cbcbfd10db5f3cbeb5b5f3dbeb5d2f3fbed2bef60bef5fbecbe0b9e0b5e2fd10eb5d2b5f60fd10fb5f5ffa0b5fa1b,0x5fc4b5f82fa2b5f6bd2b5f5fb5f5fb5f83b5fc5d2f60d2f5fd2f84d2f85f5ff60f5ff60cbcbfd10db9b5cb8b98c8b5b9b5cbcbb4fa3b9b4c8cbb5cdb98cbcbfd,0x11bfc6b9cbd5cb8d8b98cbcfb9cfcb8b8cbfc2c8f16f26c8c8f15f21c8d5f1af31d5f61f62f62f61b8cbe0b9e0c8e2fd11dc8d5c8f62f86c8f61f6cc8f87c8b8,0xc8f4bf6dc8f6ed5c8f61c8f61c8f6fc8b8d5f62d5f61b8fc7d5b8b8f62f61b87117077010017fa408087fd1270110f48f58fd10efd11d017018808181880188f,0xa51808717100b48fa608080b508080b40e27070880e11010080808087fc8087fc9080101b58f258b5cdb5b4b4b58f40f448f6388f63fd0ecf22fd10ff86b5cd8,0xb58cd88fa58cd88cdf7ab58f37b5cd88b4fa7b5cd8b5cd88b4f63b5b4b5b48e2f888fcaf638f6388fd0a68fd0a68f7acd8b48b58e2fd0a68fd0a6b588b5b5b4b,0x4b58f4ef458f54f23fa0f6cb58b58e2b58b588b4fd130b5cd8b5b4b5b48f898f708118cab4b4ca18818118f55f68fa1f878f7118188fcb8181e488f371818e0c,0xd881818818e118118cab4cab48b58cd18188b48fa81e2818181818188181181818188b58188fd136188fa9188188b4188b51818181818181818e0b58118cab4b,0x4ca18818118b8f9bfc4b88181e48118e018e0cd18e118118cab4cab41e2818818178870cd7b47b40cd70f6607d8b4f720b40b4b4f8a0c5c50f9af9df82f4b0b4,0x787b40870b407b47b5080b57808b470b478780b580b5cdcd08088080b40cf080cd7b40cd7b40b5b50e170f737d80080b40cf08b4f740b4b4f8b0b40c50c5b488,0xb48d8f28d88d8faab4b4fab8cfcf8f35f7efa2f6d88fa688d8b48b48e0fa788fd130b48b48cde08e2d8f5c8d8d88b4cf8facb4fadb48cf8cfb5cdb5cdb588b5c,0xdcdd88cfb58b5cdb5cdb588b58d8d888cfcf8f57f7ff6bf6e8e3cd88cdb58b58e3d88d88cf8cf7b4b47b5cd77b4b57aa7c7c5c5c7fd0f2f6af83f6fb4fd1427b,0x47b4b4f8c7e6c5b47c5b47b47b47b5787b57877b47cd7c57c57b5b5cdb5b57b47b4b47a7a7a7a787b4787faec7c5c7c5c587b478c5cfb5e07b4b4fcc7b4b4f8d,0x7b578787b57b4b4787fcd7b47878c5cf7b4c58b5e07b4b47b57b47b5cd7aa7c7c5c5c7b8f9efc5b87b477b47e3c5b47c5b47b47b477b47cd7c57c57b5b57b4b5,0xb5cd7a7a7a7ab8c5c7c5a88a0aa08d800f3280cfcf0f56fd102f84fc7fd148faf0f190cbf75fce0aa0a00a08f88a0f89a8a8ab5080b5a800f73d8f5c0d80d80e,0x2a0a0b50b40b50b40e188d8880f8e0d8f8e0cf0cf080cf080cf8e00f2ffb0f8f0cbfcffd1500b5a808ab50b50b40b40b50f8ed8080cf0cf08e1a88a0aa080f4a,0x8d80cfcf0b8f80f85b80aa0a00a08fcaa0f70a8a800d80d80e3a0a0e1880f8e88d80cf0b8]) c l8
 have l10:=lSF2 rd10 22 rx9 (dH rP 61 30 [0xcdf0bf0fcdcdf3cf16cdd8f25f2ad8f7af63f63f7af1ef13f4cf97cde2f1fcdd8cdf63f26cdf7af2bcdf2ccdf3dcdf15f2dcdf27d8cdf7acdf7acdf20cdf7cd8,0xf63d8f7ad8f2ed8f4df7af63f7af63]) c l9
 exact lSr2 rB l10
def T_raw:=12295033360196379191
def wit:Circuit:=⟨[⟨.and,[0,5]⟩,⟨.or,[0,5]⟩,⟨.not,[7]⟩,⟨.or,[3,7]⟩,⟨.or,[1,4]⟩,⟨.or,[10,8]⟩,⟨.and,[11,9]⟩,⟨.and,[1,2]⟩,⟨.or,[13,12]⟩,⟨.not,[14]⟩,⟨.or,[2,3]⟩,⟨.and,[6,16]⟩,⟨.or,[17,15]⟩],18⟩
theorem wit_legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxHeartbeats 0 in
theorem wit_ok:∀ x:Fin 6 → Bool,wit.eval (List.ofFn x)=fO T_raw x:=wOK wit_legal (by decide +kernel)
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) 13:=⟨wit,wit_legal,by decide,wit_ok⟩
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) t):13 ≤ t:=by
  by_contra! hlt;exact tS2 (T:=T_raw) (Tp:=rT) (V:=13) (p0:=0) (p1:=8) (p2:=40) (p3:=56) (by decide +kernel) (by decide +kernel) rB (by change Lw true R6 rT 11;exact rL) h hlt
end PEqualNP.Outside.V_meta_130945__k13
theorem PEqualNP.Outside.V_meta_130945__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12295033360196379191 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12295033360196379191 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_130945__k13.upper, PEqualNP.Outside.V_meta_130945__k13.lower⟩
