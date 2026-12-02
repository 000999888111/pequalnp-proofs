import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_130481__k13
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


def WD:=[[0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xaaaaaaaaaaaaaaaa,0xffffffff00000000,0xaa00aa00aa00aa00,0xcc00cc00cc00cc00,0xcccccccc00000000,0xcccc0000cccc0000,0x3300330033003300,0xffff000000000000,0x5500550055005500,0xff00ff0000000000,0xf0f00000f0f00000,0xff000000ff0000],[0xeeeeeeeeeeeeeeee,0x8888888888888888,0x44cc44cc44cc44cc,0xfaf0faf0faf0faf0,0xc0c0c0c0c0c0c0c,0xc0c0c0c0c0c0c0c0,0xffffffffaaaaaaaa,0xf000f000f000f000,0x33ff000033ff0000,0xeecceecceecceecc,0xcccccccccccc,0xfcf0fcf0fcf0fcf0,0x7700770077007700,0x55ff000055ff0000,0x33330000ffff0000,0xfff0fff0f0f0f0f0],[0x30f030f030f030f0,0xaaff0000aaff0000,0xaaaa0000aaaa0000,0xddccddccddccddcc,0x3333000033330000,0xccff0000ccff0000,0xcccc000000000000,0xff000000ff000000,0x3333ffff00000000,0xcc00cccccccccc,0x55ff55ff00000000,0xf0f0f0f00000000,0xfffffffff0f0f0f0,0xfafafafafafafafa,0x88ff000088ff0000,0xfcfcfcfcfcfcfcfc],[0xff00330033003300,0xcc00cc00cc00cc,0xff0000ffff0000,0xeeaaeeaaeeaaeeaa,0xcc00cc0000000000,0xffccffccffccffcc,0xff00ff00aa00aa00,0x22aa22aa22aa22aa,0xffffffffaa00aa00,0x33003300ff00ff00,0xffffffffcccccccc,0xbb330000bb330000,0x7777000077770000,4278255360,0xa0a0a0a0a0a0a0a0,0xfff0fff0fff0fff0],[0x3f3f00003f3f0000,0xf000f000f000f00,0xccc0ccc0ccc0ccc,0x3333333322222222,0x3333333330303030,0x33ff33ff00000000,0xff0fff0f00000000,0xff00ff00f000f000,0x55ff000000000000,0xcc00ff00cc00ff00,0xeeeeaaaaeeeeaaaa,0xddccddcc00000000,0xf000f000f000f0,0x8800880088008800,0xbb33bb3300000000,0xccff000000ff0000],[0x5555000055550000,0x8800cccccccccccc,0xccccccccffccffcc,0xeaeaeaeaeaeaeaea,0x2a2a2a2a2a2a2a2a,0xcc000000cc000000,0x3030f0f03030f0f0,0x88cc000088cc0000,0x8888000088880000,0xf000f0f0f0f0f0,0xaaaaaaaa00000000,0x3030303030303030,0xdd00dd00dd00dd00,0x3232323232323232,0xaa00ff00aa00ff00,0xaaaa222222222222],[0xc0c00000c0c00000,0xc0ccccc0c0ccccc,0xffaaffaaffaaffaa,0xfffff0f0fffff0f0,0xd050d050d050d050,0xbb003300bb003300,0xffffaa00aa00aa00,0x2222222222222222,0xffffff00ffffff00,0xb030b030b030b030,0xdd005500dd005500,0x2222aaaa2222aaaa,0x4444cccc4444cccc,0xddcc5500ddcc5500,0xf0f0fcfcfcfcfcfc,0xffccffcccccccccc],[0x88cc88cc88cc88cc,0x33ff0000ffff0000,0xa0a0a0a0a0a0a0a,0xf3330000f3330000,0x3f003f003f003f00,0x3300ff003300ff00,0xb0b03030b0b03030,0xdd550000dd550000,0xd0d05050d0d05050,0xff00000000000000,0x5050505050505050,0xcf0f0000cf0f0000,0xf0f0f000f0f0f0,0x50f050f050f050f0,0xee00ee00ee00ee00,0x44cc000044cc0000],[0x44cc44cc00000000,0xaa22aa2222222222,0xff33000033330000,0xc000f0f0c000f0f0,0xf3f30000f3f30000,0xf300f300f300f300,0xf0fcf0fcf0fcf0fc,0xfcccfcccfcccfccc,0xa0f0a0f0a0f0a0f0,0x88ff888888ff8888,0xbb33ffffaa00aa00,0xffccffcceecceecc,0xff0000ccff0000,0xeecceeccaa00aa00,0x88880000aaaaaaaa,0xff00ff00000000],[0xff00ff00cc00cc00,0xffff3300ffff3300,0xaa00aaaaaaaaaa,0xc0c0f0f0c0c0f0f0,0xf3f0f3f0f3f0f3f0,0xfff00000fff0000,0xc000c000c000c000,0xfaf00000faf00000,0x3333333322002200,0xffccffccfcccfccc,0xddcc550000000000,0x7777777700000000,0x8800cccc8800cccc,0xccffccff00000000,0xcc00cccccc00cccc,0xc0c0c0c0cccccccc],[0xff00ff00ff00,0x30f0000030f00000,0xfc00fc00fc00fc00,0xc0ccc0ccc0ccc0cc,0xf0000000f0000000,0xfcfcf0f0fcfcf0f0,0xffffcc00ffffcc00,0xbbaabbaabbaabbaa,0x55f055f050f050f0,0xaf0faf0faa00aa00,0xf000f050f050f0,0xf0f0303030303030,0xfa00fa00fa00fa00,0xaa00ffff00000000,0x3230323032303230,0x7733000077330000],[0x88008800aaaaaaaa,0xcc000000ff00ff00,0xaaaaeeeeeeeeeeee,0x88aa88aa88aa88aa,0xff00ffff00000000,0xf2f2f2f2f2f2f2f2,0xfcf0cc00fcf0cc00,0xf00ff000f00ff00,0xc000ff00c000ff00,0x7070707070707070,0x3322332233223322,0x5544554455445544,0x5f005f005f005f00,0xcccc0000cccc,0xcf000f00cf000f00,0xcccccc00cccccc00],[0xbb00bb00bb00bb00,0x8800ff008800ff00,0x1100110011001100,0xff00ffffaa00aaaa,0x3333ffff2222aaaa,0x77ff000033330000,0x55ff55ff50f050f0,0x44cc0000ffff0000,0xbb33bb33ba30ba30,0xcc00cc0ccc0ccc,0x44cc44cc55cc55cc,0x55cc55ccddccddcc,0x33ff330033ff3300,0xbbbbffffaaaaaaaa,0xf0f0ccccfcfccccc,0x88008800cccccccc],[0xaa000000ffff0000,0xdddd555500000000,0x5555ffff00000000,0xcc00cc00dd00dd00,0xfcf0fcf0f0f0f0f0,0x3f0f3f0f33003300,0xff00ffccffccffcc,0xccfcccfcccfcccfc,0xffffcccccccccccc,0xffffffff33003300,0xffccffccff00ff00,0xf000f000ff00ff00,0xc4c4c4c4c4c4c4c4,0xa2a2a2a2a2a2a2a2,0xffff0c0cffff0c0c,0xcccccc00cccccc],[0xccc0ccc0ccc0ccc0,0xd000d000d000d000,0xaf00af00af00af00,0xfaaafaaafaaafaaa,0xccccc0c0ccccc0c0,0xd500d500d500d500,0x4c4c4c4c4c4c4c4c,0x7777777722222222,0x77ff333300000000,0xbb33ffff00000000,0xbb33000000000000,0xbb330000ffff0000,0xbb33bb33aa00aa00,0xbb33aa00ffffaa00,0x888888888a8a8a8a,0xaa00220022002200],[0xffccccccffcccc,0x88008800ff00ff00,0xfeccfeccfeccfecc,0xcd00cd00cd00cd00,0x55ff55ff44cc44cc,0xc8c0c8c0c8c0c8c0,0xeeccaa00eeccaa00,0x3f003f0033003300,0xddcc0000ddcc0000,0x7733ffff55005500,0xff000055ff0000,0xcc00cc44cc44cc,0xfcf00000fcf00000,0x33cc33cc33cc33cc,0xcc00cc00cf00cf00,0xffffffffcccc0000],[0xffffffffcc00cc00,0xaa22aa22aa22aa22,0xff33ff3300000000,855651072,0xcc00cc00cccccccc,0x8888888800000000,0xcc00ff000000ff00,0xaa00aaaaaa00aaaa,0xaaaaaaaaaaaa,0xaa00aa0000000000,0xd0d0d0d0d0d0d0d0,0xcececececececece,0xdcdcdcdcdcdcdcdc,0x3f000f003f000f00,0xf333f000f333f000,0x3f330f003f330f00],[0xcf00cf00cf00cf00,0xc0f0c0f0c0f0c0f0,0xf0fc0000f0fc0000,0xff0cff0cff0cff0c,0x3f3f0c0c3f3f0c0c,0xf8f8f8f8f8f8f8f8,0xc444c444c444c444,0xa000a000a000a000,0xaaa0aaa0aaa0aaa,0xff3fff00ff3fff00,0xf0f0fcfcf0f0fcfc,0xf0f0f000f0f0f00,0xf0a0f0a0f0a0f0a,0xffffaaaaffffaaaa,0xb3b30000b3b30000,0x8080808080808080],[0x5550555055505550,0x3330333033303330,0xb000b000b000b000,0xb0300000b0300000,0xb0003000b0003000,0xb0b00000b0b00000,0xd0500000d0500000,0xd0005000d0005000,0xd0d00000d0d00000,0x2233000022330000,0x8800cc008800cc00,0x2200330022003300,0x88aa000088aa0000,0x4455000044550000,0x8800aa008800aa00,0x4400550044005500],[0xbbbb0000bbbb0000,0xdddd0000dddd0000,0x22ff000022ff0000,0x4400cccc4400cccc,0xeeee0000eeee0000,0x4400cccccccccccc,0x7700ffff2200aaaa,0x88ff000000000000,0x7700770022002200,0x44ccffff00000000,0x500ff000500ff00,0xf000f0faf0faf0,0xddffcccccccccccc,0x3333ffff2200aa00,0x54f054f054f054f0,0x44cccccc44cccccc],[0xffff333322222222,0x30f0300030f0300,0xbb00ff00aa00aa00,0x88ff0000ffff0000,0x88ff88ff00000000,0xf8f88888f8f88888,0xcdcdcdcd00000000,0xbb33bb33aa22aa22,0x54fc54fc54fc54fc,0x3700370037003700,0x33333333f0f0f0f0,0xccccccccff00ff00,0xaa00eecceecceecc,0xaa000000aa000000,0xbbbb333300000000,0xaa000000ff00ff00],[0x33ff33ff22aa22aa,0x77ff000077ff0000,0x33cc33ccffccffcc,0x33ff33ff30f030f0,0x5555555511001100,0xffff330033003300,0x7700ff007700ff00,0x7700ff0055005500,0x3333ffff3030f0f0,0x88a888a888a888a8,0xccfc0000ccfc0000,0xff3f000033330000,0xfcf0fcfcfcf0fcfc,0xaaeeaaeeeeeeeeee,0xff00ff0033003300,0x7700000077000000],[0x7777000000000000,0xff55ff5500000000,0x5500ff005500ff00,0xcc0ccc0ccc0ccc0c,0x33ff000000000000,0xcc00ffff00000000,0x30f030f0f0f0f0f0,0x300030003000300,0xcc0000cccc0000,0x22222222aaaaaaaa,0x30303030f0f0f0f0,0xcc00cc00000000,0xfff0fff00000000,0xaa0aaa0aaa0aaa0a,0xcc0ccc0c00000000,0xf0fffff00000000],[0xaa00aa00aaaaaaaa,0xc000c0cccccccc,0xccc0ccc00cc00cc,0xaaaa000000000000,0xcc00cccc0000cccc,0xaa00aa00aa00aa,0xf4f4f4f4f4f4f4f4,0xb0b0b0b0b0b0b0b0,0x8c8c8c8c8c8c8c8c,0xaeaeaeaeaeaeaeae,0xbabababababababa,0x8a8a8a8a8a8a8a8a,0x4444444444444444,0xe0e0e0e0e0e0e0e0,0xf3f3f0f0f3f3f0f0,0xc0f0f000c0f0f0],[0xeaeafafaeaeafafa,0xf0fc0000f0fc,0xf0fc00ccf0fc00cc,0xf3003300f3003300,0xf2f20000f2f20000,0xd000d000d000d00,0x2e2e2e2e2e2e2e2e,0x8c8c0c0c8c8c0c0c,0x3fff00003fff0000,0x3f0000003f000000,0xcc0c0c0ccc0c0c0c,0xf500f500f500f500,0x5050f0f05050f0f0,0xffffccccffffcccc,0xc0c00000c0c,0xcf0fcf00cf0fcf00],[0xccc0c0c0ccc0c0c,0xcccc0c0ccccc0c0c,0xccc0c000ccc0c00,0xeaeaaaaaeaeaaaaa,0x3f3f3f003f3f3f00,0xf0f0c000f0f0c00,0x33ff30f033ff30f0,0xff30fff0ff30fff0,0xfcccf000fcccf000,0xccc00000ccc0000,0xc000ccccc000cccc,0xc0c0c0ccc0c0c0cc,0xf0f0a0a0f0f0a0a,0xffc0ffc0ffc0ffc0,0xffffc0c0ffffc0c0,0xf030f030f030f030],[0xb0f0b0f0b0f0b0f0,0x4400440044004400,0x8f008f008f008f00,0x80f080f080f080f0,0xff0eff0eff0eff0e,0xf0fef0fef0fef0fe,0xb300b300b300b300,0x80cc80cc80cc80cc,0xff32ff32ff32ff32,0xccfeccfeccfeccfe,0x8c0c8c0c8c0c8c0c,0xf3f2f3f2f3f2f3f2,0xcfcecfcecfcecfce,0x80aa80aa80aa80aa,0xff54ff54ff54ff54,0xaafeaafeaafeaafe],[0x8a0a8a0a8a0a8a0a,0xf5f4f5f4f5f4f5f4,0xafaeafaeafaeafae,0xa222a222a222a222,0xdddcdddcdddcdddc,0xbbbabbbabbbabbba,0xfefefefefefefefe,0xe0e0e0e0e0e0e0e,0xffeeffeeffeeffee,0xee00ee00ee00ee,0xfffafffafffafffa,0xfa00fa00fa00fa,0x5454545454545454,0xfffcfffcfffcfffc,0xfc00fc00fc00fc,0xf0c0f0c0f0c0f0c],[0x77ee77ee77ee77ee,0xb010b010b010b010,0xbb110000bb110000,0xd010d010d010d010,0xdd110000dd110000,0x7777eeee7777eeee,0xb0b01010b0b01010,0xbb001100bb001100,0xd0d01010d0d01010,0xdd001100dd001100,0x44ee44ee44ee44ee,0x22ee22ee22ee22ee,0x4444eeee4444eeee,0x2222eeee2222eeee,0x4400ff004400ff00,0xb0f03030b0f03030],[0x44ff000044ff0000,0xb030f030b030f030,0x2200ff002200ff00,0xd0f05050d0f05050,0xd050f050d050f050,0xeeff0000eeff0000,0xee00ff00ee00ff00,0xeeffcccceeffcccc,0xeeccffcceeccffcc,0x44cc00cc44cc00cc,0xeeffaaaaeeffaaaa,0x2200aaaa2200aaaa,0xeeaaffaaeeaaffaa,0x22aa00aa22aa00aa,0x1111000011110000,0xeeeecccceeeecccc],[0xddddccccddddcccc,0xbbbbaaaabbbbaaaa,0x77cc77cc77cc77cc,0x2233222222332222,0xbbff333300000000,0x7200fafa7200fafa,0x7700777722002222,0x88008800dd00dd00,0x44cc44ccff00ff00,0x77ff333322002200,0xab0fab0f00000000,0xbb33bb33faf0faf0,0x44cc44cc55005500,0xaa0faa0f00000000,0x22330000ffff0000,0x55cc55cc00000000],[0xaaffaaaaaaffaaaa,0xccffccccccffcccc,0x7700ffff00000000,0x77000077770000,0x77ff000000ff0000,0x88ff8888ffff8888,0xcdcd050500000000,0x1133113310301030,0xeecceeccffccffcc,0xba30ba30ba30ba30,0xbb33bb33b030b030,0x4fcf4fcf44cc44cc,0x44cc44ccffccffcc,0xffff44cc44cc44cc,0x32f032f032f032f0,0x7700330077003300],[0x1133000055ff0000,0x7700770033003300,0x113355ff00000000,0x88000000aa00aa00,0x55ff000044cc0000,0x880088008a008a00,0xefcfefcfeecceecc,0x2303230322002200,0x88008800aa00aa00,0xffffeecceecceecc,0x3333220022002200,0x88cc88cc00000000,0x77ff77ff55005500,0x5500ddccddccddcc,0x33ff000022aa0000,0xcc00ffff8800aaaa],[0xcccc000088880000,0x33ff333322ff2222,0x33ff333322aa2222,0xf000f0fcfcfcfc,0x74f074f074f074f0,0x30f030f0fcf0fcf0,0x8800aaaaaaaaaaaa,0xfcf0fffff0f0f0f0,0x33f033f030f030f0,0x33003300ffccffcc,0xddff1100ddff1100,0xccff0000ffff3300,0xccff0000c0f00000,0x33ff000000ff0000,0x88ff000000ff0000,0xff22ff22aaaaaaaa],[0x33cc33ccff00ff00,0x33ff33fff0f0f0f0,0x7777555500000000,0xccfc000000f00000,0xaa2aaa2a22222222,0x7700770075007500,0x33f033f0f0f0f0f0,0xaa22aaaa2222aaaa,0x7700770055005500,0x5500110011001100,0xffff7700ffff7700,0x7700770000000000,0x8888ffff00000000,0x88880000ffff0000,0xf888f888f888f888,0x88f888f888f888f8],[0xff88ff8888888888,0x88ff88ff88888888,0xffff888888888888,0x10f010f010f010f0,0x11ff000011ff0000,0xee00eeeeee00eeee,0x3200320032003200,0x32fa32fa32fa32fa,0xc8fac8fac8fac8fa,0x3232fafa3232fafa,0x4cc04cc04cc04cc,0xfefcfefcfefcfefc,0xffffffffeecceecc,0xf4fcf4fcf4fcf4fc,0xffffffff44cc44cc,0xae0cae0cae0cae0c],[0xcc44cc4400000000,0x33bb33bb00000000,0x880088cccccccc,0xcceeccee00aa00aa,0x88cc00cc88cc00cc,0xaaff00ff00000000,0x88880000cccccccc,0xffccffccaa88aa88,0xff33ff33aa22aa22,0x3300330022002200,0xccffccff88aa88aa,0xff33ff33ff22ff22,0xfcf0f0f0fcf0f0f0,0xcc00000000000000,0x33ffffff00000000,0x22aa000022aa0000],[0xbbffaaaabbffaaaa,0x8800aaaa8800aaaa,0xffffffff33ff0000,0xbbffbbffaaaaaaaa,0xcc000000ffff0000,0xcf0fcf0fcc00cc00,0xc000c000cc00cc00,0xffffcc00cc00cc00,0xcc00cc00cc00,0xcc00ccffccffcc,0x880088aaaaaaaa,0x3300330030003000,0xccffccffc0f0c0f0,0x33ff33ff33003300,0x3300ff0000000000,0xccff00ff00000000],[0x3300ff00ff00ff00,0xcfcf0f0fcccc0000,0xffccff00cccc0000,0xcccc0000ffccff00,0x77007700ff00ff00,0x77770000ffff0000,0xdd00dd0055005500,0x8a8a8a8a0a0a0a0a,0xaa88aa88aa00aa00,0xaa22aa22aaaaaaaa,0x33000000ff000000,0xffff3300ffffff00,0x8888aaaa0000aaaa,0xfcccfcccf000f000,0xccc0ccc00000000,0xccfcccfc00f000f0],[0xfcfcccccf0f00000,0xc0ccccc00000000,0xccffcccc00ff0000,0xcc00cccc00000000,0xff00ffffcc00cccc,0xf000f030f030f0,0xff000033ff0000,0xa888a888a888a888,0xf333f33300000000,0xc000c000cccccccc,0x33f333f300000000,0xaa0aaa0a00000000,0xa000a0aaaaaaaa,0xffcfffcfcccccccc,0xf3f3333300000000,0xc0c00000cccccccc],[0x3f3f000033330000,0xfcccfcccffccffcc,0xcccccccccccccc,0xfff0f0f0f0f0f0f0,0x33ff333300000000,0xaa0000aaaaaaaa,0xcc0000cccccccc,0xfff0fffff0f0f0f0,0x55ff0000ffff0000,0xaa0000aaaa0000,0xaa00aaaa0000aaaa,0xccffccccffffcccc,0x88888888aa88aa88,0xfcf0fcf0fcfcfcfc,0xff00550055005500,0xcccc00cc00cc00cc],[0xcc44cc44cc44cc44,0xffff5500ffff5500,0x3f3f3f3f00000000,0xffffffff30303030,0xc000c000c000c00,4291624908,0xc0c0c0c000000000,0xffffffff00f000f0,0xccccccccfcfcfcfc,0x5555555555005500,0x3333333333003300,0xf0f0f0f000000000,4042322160,0xffffffffff00ff00]]
def WP:=[[16,20,17,18,0,19,6,5,21,4,22,3,7,23,2,24],[26,25,28,27,29,30,31,33,34,36,37,32,39,40,42,38],[35,45,44,46,8,48,50,41,52,54,55,56,57,49,58,53],[47,59,43,60,65,66,64,63,68,71,62,73,61,67,69,51],[70,74,76,77,78,72,80,81,82,83,84,85,79,75,87,88],[92,93,86,95,89,90,96,94,100,101,102,103,104,105,98,107],[109,91,111,106,112,113,114,110,97,119,108,115,120,123,124,118],[129,130,99,131,132,133,116,121,117,127,128,137,138,139,140,141],[122,136,142,143,144,126,145,147,148,149,152,134,153,125,156,157],[158,159,162,163,165,166,150,151,135,167,168,170,171,172,173,174],[146,160,175,176,177,178,164,179,180,181,183,184,154,185,186,155],[187,188,189,190,191,192,194,161,195,196,197,198,199,200,201,202],[203,204,205,182,206,207,208,210,211,212,213,214,215,169,217,218],[220,221,223,224,225,226,228,193,230,231,232,233,234,235,236,237],[238,239,240,241,242,243,244,246,209,247,248,249,250,251,252,253],[219,254,222,255,256,257,260,261,262,263,264,266,267,227,268,269],[229,271,272,273,275,276,277,279,280,281,282]]
def s0T:=0xacacacacacacacac
def s0E:=[(0,4,5),(1,0,2),(2,1,5)]
theorem s0B:bOK s0T R3 s0E=true:=by decide +kernel
def s0t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[2,3,5,7],[0,1,4,6])
def s0C1:=t16 s0t.cuts
def s0P:F (F Nat):=[]
def s0d2:=mD WD WP 4 4 [4132]
set_option maxHeartbeats 0 in
theorem s0L:Lw true R3 s0T 3:=by
 have tp:TP true R3 s0T s0t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s0T s)
 have c:=mDC2 s0B tp 0 15 4 4 16 4369 65535 [4,8,32,128] [1,2,16,64] s0C1
 have l2:=lSF2 s0d2 0 [] (dH s0P 0 0 []) c (LN0 true s0T 1)
 exact lSr2 s0B l2
def s1T:=0x7e7e7e7e7e7e7e7e
def s1E:=[(0,0,1),(1,0,2),(2,0,4)]
theorem s1B:bOK s1T R3 s1E=true:=by decide +kernel
def s1t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[1,2,3,4,5,6],[0,7])
def s1C1:=t16 s1t.cuts
def s1P:=[[0,5,10,1,2,3,4,6,7,8,9,11,12,13,14]]
def s1d2:=mD WD WP 51 105 [0xbcc02410f7f410fcf410fd18641fd18704f090f0141fd11b241fa3b01fd11cb0fd1881b01bfdc4fd189024fa4b3fd18ab3fd18bb3]
def s1x2:=t16 s1d2
def s1d3:=mD WD WP 44 70 [0xbc102410c09f2e109fd18cb3f09b3102f014f361024f41b31bfb0102dc4be1024f24b3]
def s1x3:=t16 s1d3
def s1d4:=mD WD WP 4 4 [4132]
set_option maxHeartbeats 0 in
theorem s1L:Lw true R3 s1T 5:=by
 have tp:TP true R3 s1T s1t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s1T s)
 have c:=mDC2 s1B tp 0 3 6 2 4 1365 4095 [2,4,8,16,32,64] [1,128] s1C1
 have l2:=lSF2 s1d2 0 [] (dH s1P 0 0 []) c (LN0 true s1T 1)
 have l3:=lSF2 s1d3 15 s1x2 (dH s1P 18 22 [0x345611789a22b0b1b2b3]) c l2
 have l4:=lSF2 s1d4 12 s1x3 (dH s1P 12 13 [57544366727856]) c l3
 exact lSr2 s1B l4
def s2T:=0x2e2e2e2e2e2e2e2e
def s2E:=[(0,0,1),(1,0,2),(2,2,6)]
theorem s2B:bOK s2T R3 s2E=true:=by decide +kernel
def s2t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[1,2,3,5],[0,4,6,7])
def s2C1:=t16 s2t.cuts
def s2P:F (F Nat):=[]
def s2d2:=mD WD WP 4 4 [4132]
set_option maxHeartbeats 0 in
theorem s2L:Lw true R3 s2T 3:=by
 have tp:TP true R3 s2T s2t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s2T s)
 have c:=mDC2 s2B tp 0 15 4 4 16 4369 65535 [2,4,8,32] [1,16,64,128] s2C1
 have l2:=lSF2 s2d2 0 [] (dH s2P 0 0 []) c (LN0 true s2T 1)
 exact lSr2 s2B l2
def s3T:=0xeac8eac8eac8eac8
def s3E:=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s3B:bOK s3T R4 s3E=true:=by decide +kernel
def s3t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
def s3C1:=t16 s3t.cuts
def s3P:F (F Nat):=[]
def s3d3:=mD WD WP 5 5 [66100]
set_option maxHeartbeats 0 in
theorem s3L:Lw true R4 s3T 4:=by
 have tp:TP true R4 s3T s3t:=mTP2 (zN:∀ s∈([]:F SD),SP true R4 s3T s)
 have c:=mDC2 s3B tp 0 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [8,64,128,512,2048,8192,16384,32768] [1,2,4,16,32,256,1024,4096] s3C1
 have l3:=lSF2 s3d3 0 [] (dH s3P 0 0 []) c (LN0 true s3T 2)
 exact lSr2 s3B l3
def s4T:=0x2828282828282828
def s4E:=[(0,2,3),(1,1,3),(2,1,5)]
theorem s4B:bOK s4T R3 s4E=true:=by decide +kernel
def s4t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[3,5],[0,1,2,4,6,7])
def s4C1:=t16 s4t.cuts
def s4P:=[[0,1,2,3]]
def s4d1:=mD WD WP 6 13 [0xbcf094f36f2e4]
def s4x1:=t16 s4d1
def s4d2:=mD WD WP 12 21 [0xbc124f2eb3f09104f36b3]
def s4x2:=t16 s4d2
def s4d3:=mD WD WP 4 4 [4132]
set_option maxHeartbeats 0 in
theorem s4L:Lw true R3 s4T 4:=by
 have tp:TP true R3 s4T s4t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s4T s)
 have c:=mDC2 s4B tp 0 63 2 6 64 65 4095 [8,32] [1,2,4,16,64,128] s4C1
 have l1:=lSF2 s4d1 0 [] (dH s4P 0 0 []) c (LN0 true s4T 0)
 have l2:=lSF2 s4d2 2 s4x1 (dH s4P 4 4 [257]) c l1
 have l3:=lSF2 s4d3 4 s4x2 (dH s4P 4 4 [291]) c l2
 exact lSr2 s4B l3
def s5T:=0x6e6e6e6e6e6e6e6e
def s5E:=[(0,0,1),(1,0,2),(2,3,7)]
theorem s5B:bOK s5T R3 s5E=true:=by decide +kernel
def s5t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[1,2,3,5,6],[0,4,7])
def s5C1:=t16 s5t.cuts
def s5P:=[[0,1,2,3]]
def s5d1:=mD WD WP 6 10 [135883891716]
def s5x1:=t16 s5d1
def s5d2:=mD WD WP 12 21 [0xf09104f36b31bfb0be1b0]
def s5x2:=t16 s5d2
def s5d3:=mD WD WP 4 4 [4132]
set_option maxHeartbeats 0 in
theorem s5L:Lw true R3 s5T 4:=by
 have tp:TP true R3 s5T s5t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s5T s)
 have c:=mDC2 s5B tp 0 7 5 3 8 4681 32767 [2,4,8,32,64] [1,16,128] s5C1
 have l1:=lSF2 s5d1 0 [] (dH s5P 0 0 []) c (LN0 true s5T 0)
 have l2:=lSF2 s5d2 2 s5x1 (dH s5P 2 2 [1]) c l1
 have l3:=lSF2 s5d3 4 s5x2 (dH s5P 4 4 [291]) c l2
 exact lSr2 s5B l3
def s6T:=0x3e3e3e3e3e3e3e3e
def s6E:=[(0,0,1),(1,0,2),(2,0,4)]
theorem s6B:bOK s6T R3 s6E=true:=by decide +kernel
def s6t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[1,2,3,4,5],[0,6,7])
def s6C1:=t16 s6t.cuts
def s6P:=[[0,1,2,3]]
def s6d1:=mD WD WP 6 12 [0xf7f4fd11b24]
def s6x1:=t16 s6d1
def s6d2:=mD WD WP 15 23 [0xc024f2e0b002f014f36024]
def s6x2:=t16 s6d2
def s6d3:=mD WD WP 4 4 [4132]
set_option maxHeartbeats 0 in
theorem s6L:Lw true R3 s6T 4:=by
 have tp:TP true R3 s6T s6t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s6T s)
 have c:=mDC2 s6B tp 0 7 5 3 8 4681 32767 [2,4,8,16,32] [1,64,128] s6C1
 have l1:=lSF2 s6d1 0 [] (dH s6P 0 0 []) c (LN0 true s6T 0)
 have l2:=lSF2 s6d2 2 s6x1 (dH s6P 2 2 [1]) c l1
 have l3:=lSF2 s6d3 4 s6x2 (dH s6P 4 4 [291]) c l2
 exact lSr2 s6B l3
def s7T:=0xe8e8e8e8e8e8e8e8
def s7E:=[(0,2,3),(1,1,3),(2,1,5)]
theorem s7B:bOK s7T R3 s7E=true:=by decide +kernel
def s7t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[3,5,6,7],[0,1,2,4])
def s7C1:=t16 s7t.cuts
def s7P:F (F Nat):=[]
def s7d3:=mD WD WP 4 4 [4132]
set_option maxHeartbeats 0 in
theorem s7L:Lw true R3 s7T 4:=by
 have tp:TP true R3 s7T s7t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s7T s)
 have c:=mDC2 s7B tp 0 15 4 4 16 4369 65535 [8,32,64,128] [1,2,4,16] s7C1
 have l3:=lSF2 s7d3 0 [] (dH s7P 0 0 []) c (LN0 true s7T 2)
 exact lSr2 s7B l3
def s8T:=0x2c2c2c2c2c2c2c2c
def s8E:=[(0,4,5),(1,0,2),(2,1,5)]
theorem s8B:bOK s8T R3 s8E=true:=by decide +kernel
def s8t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[2,3,5],[0,1,4,6,7])
def s8C1:=t16 s8t.cuts
def s8P:=[[0,1,2,3]]
def s8d1:=mD WD WP 6 14 [0xfd18d4fd11c24]
def s8x1:=t16 s8d1
def s8d2:=mD WD WP 11 21 [0xc024f2e0b0f09b3f41b3]
def s8x2:=t16 s8d2
def s8d3:=mD WD WP 4 4 [4132]
set_option maxHeartbeats 0 in
theorem s8L:Lw true R3 s8T 4:=by
 have tp:TP true R3 s8T s8t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s8T s)
 have c:=mDC2 s8B tp 0 31 3 5 32 1057 32767 [4,8,32] [1,2,16,64,128] s8C1
 have l1:=lSF2 s8d1 0 [] (dH s8P 0 0 []) c (LN0 true s8T 0)
 have l2:=lSF2 s8d2 2 s8x1 (dH s8P 2 2 [1]) c l1
 have l3:=lSF2 s8d3 4 s8x2 (dH s8P 4 4 [291]) c l2
 exact lSr2 s8B l3
def s9T:=0x2ce82ce82ce82ce8
def s9E:=[(0,2,3),(1,1,3),(2,1,5),(3,2,10)]
theorem s9B:bOK s9T R4 s9E=true:=by decide +kernel
def s9Z:=[(21845,4,[1,2,3],false),(43690,4,[1,2,3],false),(61680,3,[0,1,3],false),(52428,4,[0,2,3],false),(255,4,[0,1,2],false),(65280,4,[0,1,2],false)]
def s9C:=uC [0,1,32832,2,3,4,5,33856,65600,65601,66624,66625]
def s9t:Tb:=(s9C.map (mC true s9Z),[],[[]],[3,5,6,7,10,11,13],[0,1,2,4,8,9,12,14,15])
def s9C1:=t16 s9t.cuts
def s9P:=[[4,5,6,3,0,1,12,13,2,8,9,10,11,7,14,15]]
def s9d4:=mD WD WP 10 16 [0xbf0f37234f1dbf09]
def s9x4:=t16 s9d4
def s9d5:=mD WD WP 17 23 [0x1bf0234be1b01b2024d91b0]
def s9x5:=t16 s9d5
def s9d6:=mD WD WP 5 5 [66100]
set_option maxHeartbeats 0 in
theorem s9L:Lw true R4 s9T 7:=by
 have z:∀ s∈s9Z,SP true R4 s9T s:=zS 0 s9B s4B s4L (zS 1 s9B s5B s5L (zS 4 s9B s2B s2L (zS 2 s9B s6B s6L (zS 0 s9B s7B s7L (zS 8 s9B s8B s8L (zN))))))
 have tp:TP true R4 s9T s9t:=mTP2 z
 have c:=mDC2 s9B tp 12 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) [8,32,64,128,1024,2048,8192] [1,2,4,16,256,512,4096,16384,32768] s9C1
 have l4:=lSF2 s9d4 0 [] (dH s9P 2 2 [69]) c (LN0 true s9T 3)
 have l5:=lSF2 s9d5 2 s9x4 (dH s9P 71 87 [0x4565474588330012210330e04554303e0231b23e003001e30e19a9a0101e10e12e10102e10e1b0b1b0b10e1]) c l4
 have l6:=lSF2 s9d6 4 s9x5 (dH s9P 26 28 [0x45454545454560701b302b401221]) c l5
 exact lSr2 s9B l6
def s10T:=0x2eea2eea2eea2eea
def s10E:=[(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
theorem s10B:bOK s10T R4 s10E=true:=by decide +kernel
def s10Z:=[(61680,3,[0,1,3],false),(21845,4,[1,2,3],false),(52428,4,[0,2,3],false),(65280,3,[0,1,2],false)]
def s10C:=uC [0,1,2,3]
def s10t:Tb:=(s10C.map (mC true s10Z),[],[[]],[1,3,5,6,7,9,10,11,13],[0,2,4,8,12,14,15])
def s10C1:=t16 s10t.cuts
def s10P:=[[1,2,0,4,3]]
def s10d4:=mD WD WP 6 7 [17568308]
def s10x4:=t16 s10d4
def s10d5:=mD WD WP 5 5 [66100]
set_option maxHeartbeats 0 in
theorem s10L:Lw true R4 s10T 6:=by
 have z:∀ s∈s10Z,SP true R4 s10T s:=zS 4 s10B s2B s2L (zS 0 s10B s4B s4L (zS 2 s10B s6B s6L (zS 8 s10B s2B s2L (zN))))
 have tp:TP true R4 s10T s10t:=mTP2 z
 have c:=mDC2 s10B tp 4 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) [2,8,32,64,128,512,1024,2048,8192] [1,4,16,256,4096,16384,32768] s10C1
 have l4:=lSF2 s10d4 0 [] (dH s10P 1 1 [2]) c (LN0 true s10T 3)
 have l5:=lSF2 s10d5 1 s10x4 (dH s10P 16 19 [0xe2220e211221e53242]) c l4
 exact lSr2 s10B l5
def s11T:=0x2cec2cec2cec2cec
def s11E:=[(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
theorem s11B:bOK s11T R4 s11E=true:=by decide +kernel
def s11Z:=[(43690,4,[1,2,3],false)]
def s11C:=uC [0]
def s11t:Tb:=(s11C.map (mC true s11Z),[],[[]],[2,3,5,6,7,10,11,13],[0,1,4,8,9,12,14,15])
def s11C1:=t16 s11t.cuts
def s11P:=[[0]]
def s11d4:=mD WD WP 5 5 [66100]
set_option maxHeartbeats 0 in
theorem s11L:Lw true R4 s11T 5:=by
 have z:∀ s∈s11Z,SP true R4 s11T s:=zS 1 s11B s5B s5L (zN)
 have tp:TP true R4 s11T s11t:=mTP2 z
 have c:=mDC2 s11B tp 1 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [4,8,32,64,128,1024,2048,8192] [1,2,16,256,512,4096,16384,32768] s11C1
 have l4:=lSF2 s11d4 0 [] (dH s11P 2 3 [229]) c (LN0 true s11T 3)
 exact lSr2 s11B l4
def s12T:=0xeaeceaeceaeceaec
def s12E:=[(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s12B:bOK s12T R4 s12E=true:=by decide +kernel
def s12Z:=[(3855,3,[0,1,3],false)]
def s12C:=uC [0]
def s12t:Tb:=(s12C.map (mC true s12Z),[],[[]],[2,3,5,6,7,9,11,13,14,15],[0,1,4,8,10,12])
def s12C1:=t16 s12t.cuts
def s12P:=[[0]]
def s12d4:=mD WD WP 5 5 [66100]
set_option maxHeartbeats 0 in
theorem s12L:Lw true R4 s12T 5:=by
 have z:∀ s∈s12Z,SP true R4 s12T s:=zS 0 s12B s0B s0L (zN)
 have tp:TP true R4 s12T s12t:=mTP2 z
 have c:=mDC2 s12B tp 1 63 10 6 64 0x41041041041041 0xfffffffffffffff [4,8,32,64,128,512,2048,8192,16384,32768] [1,2,16,256,1024,4096] s12C1
 have l4:=lSF2 s12d4 0 [] (dH s12P 2 2 [0]) c (LN0 true s12T 3)
 exact lSr2 s12B l4
def s13T:=0x28ec28ec28ec28ec
def s13E:=[(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem s13B:bOK s13T R4 s13E=true:=by decide +kernel
def s13Z:=[(43690,4,[1,2,3],false),(65280,4,[0,1,2],false),(52275,4,[0,1,2],false),(61680,3,[0,1,3],false)]
def s13C:=uC [0,1,2,65600,3]
def s13t:Tb:=(s13C.map (mC true s13Z),[],[[]],[2,3,5,6,7,11,13],[0,1,4,8,9,10,12,14,15])
def s13C1:=t16 s13t.cuts
def s13P:=[[0,1,5,3,4,2,6,7]]
def s13d3:=mD WD WP 5 7 [253559348]
def s13x3:=t16 s13d3
def s13d4:=mD WD WP 14 19 [0x1bf0234f241b01b2024]
def s13x4:=t16 s13d4
def s13d5:=mD WD WP 5 5 [66100]
set_option maxHeartbeats 0 in
theorem s13L:Lw true R4 s13T 6:=by
 have z:∀ s∈s13Z,SP true R4 s13T s:=zS 1 s13B s5B s5L (zS 8 s13B s4B s4L (zE 1 3 s13B s4B s4L (zS 4 s13B s2B s2L (zN))))
 have tp:TP true R4 s13T s13t:=mTP2 z
 have c:=mDC2 s13B tp 5 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) [4,8,32,64,128,2048,8192] [1,2,16,256,512,1024,4096,16384,32768] s13C1
 have l3:=lSF2 s13d3 0 [] (dH s13P 0 0 []) c (LN0 true s13T 2)
 have l4:=lSF2 s13d4 1 s13x3 (dH s13P 8 8 [34943761]) c l3
 have l5:=lSF2 s13d5 3 s13x4 (dH s13P 10 12 [0xeb2446171e5]) c l4
 exact lSr2 s13B l5
def s14T:=0x2eeafcf82eeafcf8
def s14E:=[(0,2,3),(1,1,3),(2,0,4),(3,2,10),(4,1,17)]
theorem s14B:bOK s14T R5 s14E=true:=by decide +kernel
def s14Z:=[(252645135,4,[0,1,3,4],false),(4042264335,7,[0,1,2,3],false),(3342387,3,[0,2,4],false),(1145324612,4,[2,3,4],false),(2852170240,5,[1,2,4],false),(4294901760,6,[0,1,2,3],false),(4042260480,3,[0,1,3],false),(3435921408,4,[0,2,3],false),(3284386755,5,[0,1,4,3],false),(16711935,5,[0,2,1,4],false),(1431633920,4,[1,2,3],false),(1431655765,6,[1,2,3,4],false)]
def s14C:=uC [0,1,2,3,34372,79054866625,67140,100417,41485956,5,75007108,134809733,135334021,6,67653,7,8,4,33860,33348,73958532,66627,65603,101441,32836,9,77170817,67652,10,134842501,134842497,135366789,135366785,76122241,102465,69185,69188,66628,68676,103493,11,67649,65604,102469,100427]
def s14t:Tb:=(s14C.map (mC true s14Z),[],[[]],[3,4,5,6,7,10,11,12,13,14,15,17,19,21,22,23,25,26,27,29],[0,1,2,8,9,16,18,20,24,28,30,31])
def s14C1:=t16 s14t.cuts
def s14P:=[[2,3,0,4,15,13,9,25,17,1,7,6,14,27,11,18],[47,49,24,45,53,48,51,40,46,50,8,52,16,19,54,55],[56,42,10,22,23,57,58,60,62,61,63,65,66,68,69,5],[12,26,28,29,31,59,64,34,67,35,70,36,37,38,39,75],[76,77,83,84,85,86,43,20,21,30,32,33,41,71,72,73],[74,78,79,80,81,82,87,88,89,44,90,91,92]]
def s14d4:=mD WD WP 48 85 [0xf690f022540f42b0ca0f02ba7f4c0f0227c20f02ba241f4c0d754c210bad7410f38fd18e34fd18f10f387]
def s14x4:=t16 s14d4
def s14d5:=mD WD WP 138 91 [0xf0b0f372354f1df0b0910f429c210ba234ca0f02254c2b3b20f02ba9deb209ca102d76c2b31b20ba7f691b20261b20f427ca1b20ba61f4cb2026c21b20ba241b,0x202f8054f0c1f58036f580fd1907fd11d1f5809102fd11e7f0dcd127fd11f109f43cd10234102f38354102f3834]
def s14x5:=t16 s14d5
def s14d6:=mD WD WP 230 88 [0xbf0f372354f1dbf09be1bf9be1091f29b0f0b1bfb0f0b191bf2dc71bfb2026d91bf910c12dc36102f6ab11bf0237be1023fa54be102f4d34be1b20254d9be19b,0xe1b6236becd1910fd12026f0cf2410237102d76ca1027c2b31b20ba9b20f022b1deb2091b202d77ca1b2026c2b31b20ba71b207d910ba9102f6b361fd1210271,0xf58b01f58071f19027cd10c1237f0ccd107cd10ba234cd102cf6f0d102354f59b31f6cb0f2a1b0fa6b3f43b3]
def s14x6:=t16 s14d6
def s14d7:=mD WD WP 59 80 [0x1bf02354102dc7be1027f24b31b2b01b2026d91b0b5102371b6b0cd1b010c19f0c10910ba9102cf7]
def s14x7:=t16 s14d7
def s14d8:=mD WD WP 6 6 [1057620]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14L:Lw true R5 s14T 9:=by
 have z:∀ s∈s14Z,SP true R5 s14T s:=zS 0 s14B s3B s3L (zE 2 4 s14B s9B s9L (zS 0 s14B s0B s0L (zS 2 s14B s5B s5L (zS 9 s14B s1B s1L (zS 16 s14B s10B s10L (zS 20 s14B s2B s2L (zS 18 s14B s6B s6L (zE 1 2 s14B s11B s11L (zS 0 s14B s12B s12L (zS 16 s14B s4B s4L (zS 0 s14B s13B s13L (zN))))))))))))
 have tp:TP true R5 s14T s14t:=mTP2 z
 have c:=mDC2 s14B tp 45 4095 20 12 4096 (oL [281543712968705,281543712968705,281543712968705,281543712968705]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) [8,16,32,64,128,1024,2048,4096,8192,16384,32768,131072,524288,2097152,4194304,8388608,33554432,67108864,134217728,536870912] [1,2,4,256,512,65536,262144,1048576,16777216,268435456,1073741824,2147483648] s14C1
 have l4:=lSF2 s14d4 0 [] (dH s14P 0 0 []) c (LN0 true s14T 3)
 have l5:=lSF2 s14d5 9 s14x4 (dH s14P 83 118 [0x229001100b8bd0033b5d40011b8ba0e1b0b0b6d40b8b5b600beabb0bbb8bd100b531baa10be0b6bb2e01e0bfbf910620210e091c70e0c0b9c70c70]) c l4
 have l6:=lSF2 s14d6 26 s14x5 (dH s14P 1197 27 [0x202112e00202b32b802e000b3212310202e00202d52bd02e000d5202902002e2552010122010e19066009920020e015523231212202e00202b1220e1b329b32b,0x8bd52e0133191192b399b1210330225544002b32b3002212e11c125201101081010e110e410a040e210010440e81031010e110404010044b450301101e101101,0xe10101010010010105c205e1050421231212202e0020292b102e000b320f0c0f0d0e050e259550e050e05e0050c70c80e050560e4505005501010e41004400aa,0x10e5101440e81010e010044004c9010e010144009020106002002015e01e056e052112c111005e10e0110011021121e101001021020101230204042424b730,0x13130e01027c200507505e0013520966955232121202e132201292b53320732e002d61331011029920b03340100b0b04b000b07ba40b004b2d72502526bab203,0x300331e007707b607707be01010101010183838383bbd8d8f0e11801101e50810707070701010101c0d9d9f0f771313c2c20770b97b97c30e010100c4f10a44a,0x1331b970110e0c5aaca37b673e00b90700cbd61331440110c5aada00b07be7b0e0c37040400cc4bbc01313c84b240ce0c5c4cb4cc010144ae501811001101e50,0x310707040401010101ae1b2a0b20b24b21313c8401014e1c94e1c91e32101e00e15503209669211221202e0320292412112042212312122112e0992202e03202,0x92b121212c12112bf2cd2b32b121cf1121e921121c12bf2db2b32b11e7b1bfb3bf01711001101e5010e0107070b004010101014e12d012dc2301d1009dd016de,0x5cd3004c86649e004994e00505e04466006044b00300b00e0b0040e5d2b00e13012e01020e210e06600d3df0b4b40220070e0d1b40133101102992933922f007,0x7f0055220e0310e02302020e010060de50e070e0b70b703012e01020e19010099220e25e003010025020e210e010033f010e070e24f01040232121202e132299,0x2923f027207f02f03d22e002f03]) c l5
 have l7:=lSF2 s14d7 48 s14x6 (dH s14P 887 59 [0x21b73b8811bdbc2301102b7120b7101b11b70b5ba211270323072b6b1929bebb11c00b5210b900c3001012b7202b1b12b1f110b10b71ef80c01eb41e2ba1c45c,0x25e2117c51e1381e091e0619455401b4303110b5ca1e007030307095cb66065da990110151b40b410151b40b51e1c10cc00ce00cd101cf05b40554545050b421,0xe021e321ca21e03821e07db211929141e121121e521e2c11e7232d024244343013388117bc0301101313013811081313033077d1077dd0110746067d20101013,0x83801010107383807d34aa0734043818df1f1281e28181418e17f137f14744f15b91cc14141f044aa133188f0538383483881e23131313c31ce14141f0644c9,0x1e001e0011011f16011f17018f050116011401101e101101e101010101013010103304e103030143110301101c61c60c61016160660b6490944070303041e00,0x140cd104004011606110c6c606e106061ec991911f18f191e1381e17f1a1161ef20cf1ea6f07b0b0f086f096e2f0ab066b003802133812323820383088383270,0x10f1b212c4020700800f0b0f072330782779297f1c38323072f0b2dc0303013303810701010f1d3e0078095606590380835303308353050d0070080050f08073,0xe0835e1073038d744b2215351232552b2e16f1e6e12b6515f1f212552d3f044b2f0646e2f09299275323579e025259e029e06e10340838301338103038308636,0x3040407010f200107008006606f0a07797f21090383076e10663e260633]) c l6
 have l8:=lSF2 s14d8 14 s14x7 (dH s14P 39 59 [0xbc8bc8bc8bc8e2bc668b8bdb5bab6be88bbc0b966c3c488c5ca699cb668]) c l7
 exact lSr2 s14B l8
def s15T:=0x2efe2efe2efe2efe
def s15E:=[(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem s15B:bOK s15T R4 s15E=true:=by decide +kernel
def s15Z:=[(43605,5,[0,1,2],false)]
def s15C:=uC [0]
def s15t:Tb:=(s15C.map (mC true s15Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,13],[0,8,12,14,15])
def s15C1:=t16 s15t.cuts
def s15P:=[[0]]
def s15d4:=mD WD WP 5 5 [66100]
set_option maxHeartbeats 0 in
theorem s15L:Lw true R4 s15T 5:=by
 have z:∀ s∈s15Z,SP true R4 s15T s:=zE 0 3 s15B s1B s1L (zN)
 have tp:TP true R4 s15T s15t:=mTP2 z
 have c:=mDC2 s15B tp 1 31 11 5 32 0x4210842108421 0x7fffffffffffff [2,4,8,16,32,64,128,512,1024,2048,8192] [1,256,4096,16384,32768] s15C1
 have l4:=lSF2 s15d4 0 [] (dH s15P 2 3 [225]) c (LN0 true s15T 3)
 exact lSr2 s15B l4
def s16T:=0x2cf82cf82cf82cf8
def s16E:=[(0,2,3),(1,1,3),(2,0,4),(3,2,10)]
theorem s16B:bOK s16T R4 s16E=true:=by decide +kernel
def s16Z:=[(21845,4,[1,2,3],false),(43690,4,[1,2,3],false),(65280,4,[0,1,2],false),(61455,4,[0,1,2],false),(52428,4,[0,2,3],false)]
def s16C:=uC [0,1,33856,2,3,67649,4,65600,65601]
def s16t:Tb:=(s16C.map (mC true s16Z),[],[[]],[3,4,5,6,7,10,11,13],[0,1,2,8,9,12,14,15])
def s16C1:=t16 s16t.cuts
def s16P:=[[3,0,6,1,4,2,11,9,12,5,10,13,15,20,14,16],[17,7,8,18,19,21,22]]
def s16d3:=mD WD WP 5 7 [200057140]
def s16x3:=t16 s16d3
def s16d4:=mD WD WP 64 95 [0xbf0f37234f1dbf09be1bf91f5a09f391b0102f4e7be1b227b20f029deb209102d77ca10271b20c124f0d102341f6cb0]
def s16x4:=t16 s16d4
def s16d5:=mD WD WP 20 28 [0x1bf0234be1b01b2b010c19f0c109]
def s16x5:=t16 s16d5
def s16d6:=mD WD WP 5 5 [66100]
set_option maxHeartbeats 0 in
theorem s16L:Lw true R4 s16T 7:=by
 have z:∀ s∈s16Z,SP true R4 s16T s:=zS 0 s16B s8B s8L (zS 1 s16B s5B s5L (zS 8 s16B s8B s8L (zE 2 3 s16B s4B s4L (zS 2 s16B s6B s6L (zN)))))
 have tp:TP true R4 s16T s16t:=mTP2 z
 have c:=mDC2 s16B tp 9 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [8,16,32,64,128,1024,2048,8192] [1,2,4,256,512,4096,16384,32768] s16C1
 have l3:=lSF2 s16d3 0 [] (dH s16P 0 0 []) c (LN0 true s16T 2)
 have l4:=lSF2 s16d4 1 s16x3 (dH s16P 19 19 [0x1351531057134407944]) c l3
 have l5:=lSF2 s16d5 14 s16x4 (dH s16P 99 121 [0x13731a1362e0800b02262133162e0400b35562e0b1213b431b513b620b7008b84b9202b10e02b2013130982ba2b20e040e14143e0411424bb004040e0]) c l4
 have l6:=lSF2 s16d6 5 s16x5 (dH s16P 24 25 [0x13131313131372a26002800b0]) c l5
 exact lSr2 s16B l6
def s17T:=0x2ef82ef82ef82ef8
def s17E:=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s17B:bOK s17T R4 s17E=true:=by decide +kernel
def s17Z:=[(52428,4,[0,2,3],false),(61455,4,[0,1,2],false),(43690,5,[1,2,3],false),(3855,4,[0,1,3],false),(65280,3,[0,1,2],false),(13107,3,[0,2,3],false),(21845,4,[1,2,3],false)]
def s17C:=uC [0,1,33858,3,4,5,65602,6]
def s17t:Tb:=(s17C.map (mC true s17Z),[],[[]],[3,4,5,6,7,9,10,11,13],[0,1,2,8,12,14,15])
def s17C1:=t16 s17t.cuts
def s17P:=[[0,1,2,3,4,5,7,9,8,10,11,6,12]]
def s17d4:=mD WD WP 23 31 [0x102f4e34be103f114102d734102f5b7]
def s17x4:=t16 s17d4
def s17d5:=mD WD WP 24 33 [0xbe102341b2b0d91b01023f114f0c10234]
def s17x5:=t16 s17d5
def s17d6:=mD WD WP 5 5 [66100]
set_option maxHeartbeats 0 in
theorem s17L:Lw true R4 s17T 7:=by
 have z:∀ s∈s17Z,SP true R4 s17T s:=zS 2 s17B s6B s6L (zE 2 3 s17B s4B s4L (zS 1 s17B s1B s1L (zS 0 s17B s7B s7L (zS 8 s17B s2B s2L (zS 0 s17B s0B s0L (zS 0 s17B s8B s8L (zN)))))))
 have tp:TP true R4 s17T s17t:=mTP2 z
 have c:=mDC2 s17B tp 8 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) [8,16,32,64,128,512,1024,2048,8192] [1,2,4,256,4096,16384,32768] s17C1
 have l4:=lSF2 s17d4 0 [] (dH s17P 4 4 [272]) c (LN0 true s17T 3)
 have l5:=lSF2 s17d5 4 s17x4 (dH s17P 83 91 [0x2e130e014482030e050735252b0562504039130e0500404226401a430040e06242375040331e4216100513131e1]) c l4
 have l6:=lSF2 s17d6 5 s17x5 (dH s17P 24 25 [0x600232626262308070903a3b1]) c l5
 exact lSr2 s17B l6
def s18T:=0x2efcfef82efcfef8
def s18E:=[(0,2,3),(1,1,3),(2,0,4),(3,1,9),(4,2,18)]
theorem s18B:bOK s18T R5 s18E=true:=by decide +kernel
def s18Z:=[(858980352,3,[0,2,3],false),(3855,4,[0,1,3],false),(1145324612,5,[2,3,4],false),(2863267840,5,[1,2,3],false),(4278255360,5,[0,1,2,4],false),(4027576335,7,[0,1,2,4],false),(4042264335,7,[0,1,2,3],false),(4278190335,7,[0,1,2,3],false)]
def s18C:=uC [0,1,2,34370,32834,33859,3650,4,5,2626,67651,65602,102469,67650,38466,69187,3,68677,67653,100422,101446,68163,6,7]
def s18t:Tb:=(s18C.map (mC true s18Z),[],[[]],[3,4,5,6,7,9,10,11,12,13,14,15,18,19,20,21,22,23,25,26,27,29],[0,1,2,8,16,17,24,28,30,31])
def s18C1:=t16 s18t.cuts
def s18P:=[[1,0,2,7,5,16,4,8,9,11,3,13,24,25,27,28],[15,26,29,30,32,21,6,10,31,33,34,36,12,14,17,18],[19,35,20,37,38,39,40,41,42,22,23]]
def s18d5:=mD WD WP 41 67 [0xf022d7354ca0f0227102f807102fd122f5b34fd1911027102fd192354102fd1937]
def s18x5:=t16 s18d5
def s18d6:=mD WD WP 94 17 [0xf39102354be1023fd1236be102f4e3b1be1b226be1023f116b20f0223b11b202d77ca1b20261b20c171b20ba71b202cf6102f5b6d910ba27f3a107f0db31fa7b,0xf2a1b0f81b3fa6b3]
def s18x6:=t16 s18d6
def s18d7:=mD WD WP 40 54 [0x1bf02354be1b01b2b0d91b01b6b010c191023f11610ba236102cf7]
def s18x7:=t16 s18d7
def s18d8:=mD WD WP 6 6 [1057620]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18L:Lw true R5 s18T 9:=by
 have z:∀ s∈s18Z,SP true R5 s18T s:=zS 16 s18B s0B s0L (zS 0 s18B s7B s7L (zS 2 s18B s1B s1L (zS 17 s18B s1B s1L (zS 8 s18B s15B s15L (zE 2 3 s18B s16B s16L (zE 2 4 s18B s17B s17L (zE 3 4 s18B s17B s17L (zN))))))))
 have tp:TP true R5 s18T s18t:=mTP2 z
 have c:=mDC2 s18B tp 24 1023 22 10 1024 (oL [0x4010040100401,0x4010040100401,0x4010040100401,1074791425]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) [8,16,32,64,128,512,1024,2048,4096,8192,16384,32768,262144,524288,1048576,2097152,4194304,8388608,33554432,67108864,134217728,536870912] [1,2,4,256,65536,131072,16777216,268435456,1073741824,2147483648] s18C1
 have l5:=lSF2 s18d5 0 [] (dH s18P 4 4 [4352]) c (LN0 true s18T 4)
 have l6:=lSF2 s18d6 7 s18x5 (dH s18P 301 92 [0x2aa212210e1110110e0110e11162411201bb1e021e001e02131e12121e001211371212121e0221b11b2121e1211211b18110121721b2bb1e0bc612107021491b,0x610c1040214b0121040213aa2a2a1e00103a1133110220b3001b41401b71004244212210e1110110c20e0110e116121e001012161e2610161e04142121e17101,0x121e1813114121e0010131b81e24101019112442122110e3b5110e0b500b50e2b50014121e001012141e201b011]) c l5
 have l7:=lSF2 s18d7 19 s18x6 (dH s18P 499 88 [0x10020502021012210e12e101101020e01003100b11010101002010e012121e10e2110011012e012e01002e017b2313b671014141012e1102202e101101022020,0x1b32122101e000b40c30110011012e0b752e11212212e611213210b8717bd02e0101414101221b32e113221e1b933c4be11c5bf11312e012e0132103c613302e,0x1014141012212e61121212132e21e13e1c011c7311310020502021012210e12e101210010210e010e01003100c810010010012121201010e4110e111506e10e,0x4020e3636bc0e420c90e3b96360e670e730e98e10ba803e223432340ba8008b403e2ca323e0208ba0e03003e0730e6330e134340094940e04020e394940050e,0x320cb0e3be9c090e150e430e0cc0ed50e0b04b040e440200b04340050e720cd00bf33b00e150ef5040e130e2]) c l6
 have l8:=lSF2 s18d8 9 s18x7 (dH s18P 37 49 [0x2e252525252525b12b22b62b32b4252b7b877bd55ceb955cf]) c l7
 exact lSr2 s18B l8
def s19T:=0x2efa2efa2efa2efa
def s19E:=[(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s19B:bOK s19T R4 s19E=true:=by decide +kernel
def s19Z:=[(21845,4,[1,2,3],false),(52428,4,[0,2,3],false),(65280,3,[0,1,2],false)]
def s19C:=uC [65600,1,2,0]
def s19t:Tb:=(s19C.map (mC true s19Z),[],[[]],[1,3,4,5,6,7,9,10,11,13],[0,2,8,12,14,15])
def s19C1:=t16 s19t.cuts
def s19P:=[[1,0,2,5,3,4,6]]
def s19d3:=mD WD WP 10 15 [0xb2f022341b2c124]
def s19x3:=t16 s19d3
def s19d4:=mD WD WP 13 18 [0x1b223410c1b0f0c109]
def s19x4:=t16 s19d4
def s19d5:=mD WD WP 5 5 [66100]
set_option maxHeartbeats 0 in
theorem s19L:Lw true R4 s19T 6:=by
 have z:∀ s∈s19Z,SP true R4 s19T s:=zS 0 s19B s8B s8L (zS 2 s19B s6B s6L (zS 8 s19B s2B s2L (zN)))
 have tp:TP true R4 s19T s19t:=mTP2 z
 have c:=mDC2 s19B tp 4 63 10 6 64 0x41041041041041 0xfffffffffffffff [2,8,16,32,64,128,512,1024,2048,8192] [1,4,256,4096,16384,32768] s19C1
 have l3:=lSF2 s19d3 0 [] (dH s19P 0 0 []) c (LN0 true s19T 2)
 have l4:=lSF2 s19d4 2 s19x3 (dH s19P 8 9 [21978153763]) c l3
 have l5:=lSF2 s19d5 3 s19x4 (dH s19P 21 23 [0x1010141412140e250e13226]) c l4
 exact lSr2 s19B l5
def s20T:=0x2aec2aec2aec2aec
def s20E:=[(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s20B:bOK s20T R4 s20E=true:=by decide +kernel
def s20Z:=[(43690,5,[1,2,3],false)]
def s20C:=uC [0]
def s20t:Tb:=(s20C.map (mC true s20Z),[],[[]],[2,3,5,6,7,9,11,13],[0,1,4,8,10,12,14,15])
def s20C1:=t16 s20t.cuts
def s20P:=[[0]]
def s20d5:=mD WD WP 5 5 [66100]
set_option maxHeartbeats 0 in
theorem s20L:Lw true R4 s20T 6:=by
 have z:∀ s∈s20Z,SP true R4 s20T s:=zS 1 s20B s1B s1L (zN)
 have tp:TP true R4 s20T s20t:=mTP2 z
 have c:=mDC2 s20B tp 1 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [4,8,32,64,128,512,2048,8192] [1,2,16,256,1024,4096,16384,32768] s20C1
 have l5:=lSF2 s20d5 0 [] (dH s20P 2 5 [61312]) c (LN0 true s20T 4)
 exact lSr2 s20B l5
def s21T:=0x2efafcf82efafcf8
def s21E:=[(0,2,3),(1,1,3),(2,0,4),(3,2,10),(4,1,17)]
theorem s21B:bOK s21T R5 s21E=true:=by decide +kernel
def s21Z:=[(4294901760,6,[0,1,2,3],false),(1145324612,4,[2,3,4],false),(3435921408,4,[0,2,3],false),(855651072,3,[0,2,4],false),(2852170240,5,[1,2,4],false),(4042264335,7,[0,1,2,3],false),(4027576335,6,[0,2,1,4],false),(4278190080,3,[0,1,2],false),(1431633920,4,[1,2,3],false),(252645135,4,[0,1,3,4],false),(1426085120,3,[1,2,4],false),(3284386755,5,[0,1,4,3],false)]
def s21C:=uC [0,1,2,3,33860,110658693,6,33348,104958080,7,139532421,135366784,100422,75238049989,34372,67140,67652,69188,101958,38468,75007108,7933060,8,9,33864,5,32836,4,10,134809728,11,67653,102469,73958532,65601,100416,102464,104000,104005,68677,76122245,77170821,65604,73500805,41485956,69189,73504389,68165,66628,100421]
def s21t:Tb:=(s21C.map (mC true s21Z),[],[[]],[3,4,5,6,7,10,11,12,13,14,15,17,19,20,21,22,23,25,26,27,29],[0,1,2,8,9,16,18,24,28,30,31])
def s21C1:=t16 s21t.cuts
def s21P:=[[1,3,2,0,4,27,23,6,22,16,9,25,14,7,15,12],[37,5,17,19,63,32,52,36,51,53,10,54,26,65,102,50],[8,11,58,59,61,64,67,30,70,35,73,74,78,94,99,104],[55,56,57,60,68,71,72,77,38,83,84,85,86,87,88,42],[90,92,107,111,18,62,66,69,75,76,79,80,81,82,89,91],[93,95,97,101,103,105,106,108,112,118,20,28,31,39,96,98],[100,45,109,110,113,114,122,123,13,21,24,29,33,34,40,41],[43,44,46,47,48,49,115,116,117,119,120,121,124,125,126,127],[128,129,130,131]]
def s21d4:=mD WD WP 30 52 [0xbe1f2f2f4d4fd12412f4d34f43be1b254f43becd134de0c1d754]
def s21x4:=t16 s21d4
def s21d5:=mD WD WP 353 48 [0x102fd194f7f34be1f2f25410fa8b0fd195109befd1961236bef2e12f4d34fd19712354f0b0f37b0bef1d9f1df0b0b0f0cf1db0bef0b19fd198109fd199b3f391,0x2dc7f39102cf61f820236f0b102cf341b2c12dc541f6c2dc36becd12f4d34bede2354bec21b0be1b2c126be1b22cf6befd1241236be1f199becd1ba234becd12,0xcf6f43be10354de02d77deca027dec2b0deb20c126deb202cf61b20c1d7610bad736102d7cf6ca1b20c1610f42236c21b202cf4c210ba2341b2c12f5c54f0d1b,0x2c1261b20f6d7f591b207102f8036f431b2026fd11d102361f190c126102fd11e36f0dcd127cd10f6d234fd11f102354f0ccd102cf4f2acd1ba234f81cd107f4,0x3b310c12f386102f38354102f38341f6c02cf541fd19a236]
def s21x5:=t16 s21d5
def s21d6_0:=mD WD WP 310 82 [0x102fd125354f831027bebc19102f7f710fcf2710f2f26bef2e1237102fd19b6fd19c10237cb10ba234bf0f372354f1dbf09f1db0be1bfb0be1091f5ab0f391b0,0x1f29b0f0b1bfb0f0b191bf2dc7f0c1bf0271bf02cf61b22dc610c1b0f0c109102f6a6102f6a61bf0237102f4e7be1023fa54be102f4d354be102f4d34be1b223,0x54beb519be1b69becd19be10c19bef0c107be10ba7be102cf610fd12026f0cf24109deb29deb01b202d791b0ca1b2027ca191f1eb0c21b2b0c2191b20c1261b2,0xba2361b202cfb1102f6b361fd1210271b60c19f0c1b6071f5891f19b0cd10c19f0ccd107cd10ba234]
def s21d6_1:=mD WD WP 94 13 [0xcd102cf3410c12f5c354f0d10c126f0d10710f6d9f5910c19f591071f6cb0f0c10ba9f0c102cfb1f2a10ba236f2a107f8110ba9f811071f1e02cf7fa6102610f,0x6d2cf7f431026]
def s21d6:=(s21d6_0++s21d6_1)
def s21x6:=t16 s21d6
def s21d7:=mD WD WP 59 91 [0xbc102354f2eb3f09b3f36b3cbb31bfb0102dc7be1027f24b31b2b0b51b01b6b0cd1b010c19f0c10910ba9102cf7]
def s21x7:=t16 s21d7
def s21d8:=mD WD WP 6 6 [1057620]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21L:Lw true R5 s21T 9:=by
 have z:∀ s∈s21Z,SP true R5 s21T s:=zS 16 s21B s19B s19L (zS 2 s21B s5B s5L (zS 18 s21B s6B s6L (zS 8 s21B s0B s0L (zS 9 s21B s1B s1L (zE 2 4 s21B s16B s16L (zE 2 3 s21B s20B s20L (zS 24 s21B s2B s2L (zS 16 s21B s8B s8L (zS 0 s21B s3B s3L (zS 8 s21B s2B s2L (zE 1 2 s21B s11B s11L (zN))))))))))))
 have tp:TP true R5 s21T s21t:=mTP2 z
 have c:=mDC2 s21B tp 50 2047 21 11 2048 (oL [0x80100200400801,0x4008010020040,72092795598278658,1100048760960]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffffff]) [8,16,32,64,128,1024,2048,4096,8192,16384,32768,131072,524288,1048576,2097152,4194304,8388608,33554432,67108864,134217728,536870912] [1,2,4,256,512,65536,262144,16777216,268435456,1073741824,2147483648] s21C1
 have l4:=lSF2 s21d4 0 [] (dH s21P 0 0 []) c (LN0 true s21T 3)
 have l5:=lSF2 s21d5 5 s21x4 (dH s21P 116 26 [0x3002c410404004402b6020c41100110e0340117bd30011002b2c5a2bbbd0202abe0bfbbbe10c0001140c040c6b2c0b4b4f2d7b12b31c590b4c50b7f090401b8b,0xba040131313bfbe1f1f31f2e11]) c l4
 have n5:63=s21d5.length:=by decide +kernel
 have l6_0:=lSF2 s21d6_0 63 s21x5 (dH s21P 1126 79 [0xe6b20e3b20e0b2b2887117833b60e5b10400b111b183380e26b1b1881040010e21e10e26010f2f040e940e0224114c42b0323320060e260e460e160e0611c12,0x332e00e350e250ecbd0e2bbf20bef202e5c00e010e0442d50e060e04bd024010efb077448e53b80e0330e260d600b811b843340b80e1b8b8883322494b648b0b,0xb6889498498993399110e21e2f301d706100140010c7001e281c80010ef50c70e6611d88e218100300110101c7001e0c90e110e01e1223e012b00010e010200,0x41401011c11e0b11e033f0a6101401001014011b9331ca1e061c210414010112e01e2221223d7c8c912044023320330b911f0b122c92262cb2060e460cc6ca22,0x10e0b14d8481a1b94c23cbf2160b20e466b10e02210d9b20e01402e060d91b2740f0c1004740ef0047117e1002332e20efc07e12e500140e110e01e123320010,0x1401041410101140101711ba3311f311812e01e22b012e012e012e23122101cd1f1f1f32112e131e2d5122cc1cd110011411001e22ce210101da141e06001dbc,0xf1d0110e2112e110e01010223e010023310012e01200f0d0e023e0cd0e060f0e02dc2d12b274bcba10cf101047b5dd0123b010dc1a1bab443ba10d0d1f22f0f0,0xe8cc00114b10023326b12210140e1101f101f11001c61f1201001001de1df10ef40da0e651158c6c6881c61b2f1011b1101f0001b2b204041e0010117e2f01f3,0x37001710b033b6f02b270101b1f111e0f0304401600b114110110633f13b1b11616b1b16f34041401011f041217162212212e130102b3f12121f0504402233b3,0x246b0b66033012b3b32db2e1f142b32455de4554e107070f007e0f030f06f150d9cfc5c511d2f16981f2316f0163f1401ced21455df452445242f02b403e0023,0x3f052d002a022ce22d2f172f35120eb11221e1233200140e610e01e123320010e01122121201122100640e53e060e0611f2423320060f3662200b340e4330677,0x60023320f0e0e02d3b3220f25064d30f18c330f19703f26d428332b0b02e0b02e2f1a2dc33c3f1b]) c l5 n5
 have l6_1:=lSF2 s21d6_1 63 s21x5 (dH s21P 329 57 [0x2b333ba22442e0122b3b32d12e0a22c3f07b3d43360f06174074bcf1c16f1504101e00041001e03e01f27f281414161e0f1804049e11010d29bcc3aa696b79b4,0x6bf3f096bf044010011334b633769b7b7f16b7b7f096bfb7b70401e004101001133f26f0c1e071f081ab44e0b4f0844b43e0b4b433b455b5d4b4a6ab5f374403,0xb012f1a04101230031e1223312b0121212e2169dd04401001314369b633799b5f1b69b5ddb594802b321a0410121f3816300322331241f3912e2b6b5b7aa0a4e,0xa001a0e0a1f1da93a11a331a33a44ab8b8a6f0ff17aaf07aa6ae0bfa]) c l5 n5
 have l6:=(LNa l6_0 l6_1)
 have l7:=lSF2 s21d7 82 s21x6 (dH s21P 896 114 [0xe6c40e0bd0e040e050e0303080ef2080e1bb0050e55115822882210e6be0e0c00e1450e15d50e0303020e650e250e8d60050e554452e50ea40e040e050e0303,0x80e350ef6064458e24840ea40e1450e15d70e0303080e950e250e280e954458e24843e00e8b00e0c70e040e053030e550e250e03e30e63e154453c83e253e10,0xc14d8500c9f0a140e2c106010c1020c11b9ca0e01c214141f0b1cb2323d9f0c00cd1b90010102020611da622f21db2210efa0cd0e5cf0e220e2ca0d0b2b2f0d,0x2e100f0edc0e1450e020303002e1004414001b9d10e01714141f0f1b02f103323f11f12b0b00bb00d600404010402041b90e1cc1de010df2f00020f01f0211f0,0x3f1322f22f052210ead10e040e0f140e0303020ef40cc0e56b1b1f062e500445500f15d214050050040401504502041441c2f16f2317f17f240e01d32323f25f,0x1810cf1de0e04140020ce2ce05c31155f1922f3a5d422150ebf1a0e0f1b0050e0303020ef40df0e440e12051152e5002200240e2f040f04010f043e42cb2e0b0,0x2e0d32e04223032022f00020203e30f0711f1c3e50e53e00e0b00e0f270e040e0f283030e93e10e1f010e2303e2f08b3b3f1d3f293e2f2a3e154546044504464,0x54e0544554546c2f3b0f3cf3d606d0f0265c34455f07bcbcf084e07e06f1ebc363f3ef3f454e0776bc6ba5454704e1707e00707f404e07757e03737b05454545,0x4e25454daf0df03f065445f1cb5b5f1d774e074f2bb5b5dd5f2c45458229809480948989e23c83e16cb20f41f422062f132f192923e2f293e06f1e9494f43f44,0x3b03699f2b3e3b03e1822484848044a04e15445353e1db2f052f45d320af46205d424523e2f2af47f1eab0af48ba754545f2c3e2ba3e143e44]) c l6
 have l8:=lSF2 s21d8 17 s21x7 (dH s21P 37 58 [0xc45bd5bb5be5e2c0335d5d6d7c7c855d8c933f0ab955cac233b0f0b335]) c l7
 exact lSr2 s21B l8
def s22T:=0xeef8eef8eef8eef8
def s22E:=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s22B:bOK s22T R4 s22E=true:=by decide +kernel
def s22Z:=[(21845,3,[1,2,3],false),(13107,3,[0,2,3],false),(61455,4,[0,1,2],false),(3855,4,[0,1,3],false)]
def s22C:=uC [0,1,2,3]
def s22t:Tb:=(s22C.map (mC true s22Z),[],[[]],[3,4,5,6,7,9,10,11,13,14,15],[0,1,2,8,12])
def s22C1:=t16 s22t.cuts
def s22P:=[[0,3,2,1,5,4,6,8,9,7]]
def s22d2:=mD WD WP 7 14 [0xf841f114f850b0]
def s22x2:=t16 s22d2
def s22d3:=mD WD WP 28 42 [0xf84123410f2bf114b7109f85023410f03f114b5109]
def s22x3:=t16 s22d3
def s22d4:=mD WD WP 35 44 [0x10c02341023f2b4b7102341023f034b510234103f114]
def s22x4:=t16 s22d4
def s22d5:=mD WD WP 5 5 [66100]
set_option maxHeartbeats 0 in
theorem s22L:Lw true R4 s22T 6:=by
 have z:∀ s∈s22Z,SP true R4 s22T s:=zS 0 s22B s0B s0L (zS 0 s22B s0B s0L (zE 2 3 s22B s7B s7L (zS 0 s22B s7B s7L (zN))))
 have tp:TP true R4 s22T s22t:=mTP2 z
 have c:=mDC2 s22B tp 4 31 11 5 32 0x4210842108421 0x7fffffffffffff [8,16,32,64,128,512,1024,2048,8192,16384,32768] [1,2,4,256,4096] s22C1
 have l2:=lSF2 s22d2 0 [] (dH s22P 0 0 []) c (LN0 true s22T 1)
 have l3:=lSF2 s22d3 2 s22x2 (dH s22P 4 4 [21828]) c l2
 have l4:=lSF2 s22d4 6 s22x3 (dH s22P 19 19 [0x354216097218467822]) c l3
 have l5:=lSF2 s22d5 6 s22x4 (dH s22P 25 26 [0x50301010406313139371182e0]) c l4
 exact lSr2 s22B l5
def s23T:=0xeefafcf8eefafcf8
def s23E:=[(0,2,3),(1,1,3),(2,0,4),(3,2,10),(4,1,17)]
theorem s23B:bOK s23T R5 s23E=true:=by decide +kernel
def s23Z:=[(855651072,3,[0,2,4],false),(1431633920,3,[1,2,3],false),(4042264335,5,[1,2,0,3],false),(4027576335,5,[0,2,1,4],false),(252645135,4,[0,1,3,4],false),(4278190335,6,[0,1,2,3],false)]
def s23C:=uC [0,1,2,3,4,5]
def s23t:Tb:=(s23C.map (mC true s23Z),[],[[]],[3,4,5,6,7,10,11,12,13,14,15,17,19,20,21,22,23,25,26,27,29,30,31],[0,1,2,8,9,16,18,24,28])
def s23C1:=t16 s23t.cuts
def s23P:=[[0,1,4,6,7,8,2,3,9,10,11,12,13,14,5]]
def s23d4:=mD WD WP 18 25 [0xb702f0154cdb71024cd12dc34]
def s23x4:=t16 s23d4
def s23d5:=mD WD WP 53 67 [0x10c02354102f017102f2b6b710237b71026102dc371023fd19d4cd102354cd10234]
def s23x5:=t16 s23d5
def s23d6:=mD WD WP 6 6 [1057620]
set_option maxHeartbeats 0 in
theorem s23L:Lw true R5 s23T 7:=by
 have z:∀ s∈s23Z,SP true R5 s23T s:=zS 8 s23B s0B s0L (zS 16 s23B s0B s0L (zE 2 4 s23B s12B s12L (zE 2 3 s23B s12B s12L (zS 0 s23B s3B s3L (zE 3 4 s23B s22B s22L (zN))))))
 have tp:TP true R5 s23T s23t:=mTP2 z
 have c:=mDC2 s23B tp 6 511 23 9 512 (oL [0x40201008040201,0x201008040201008,0x8040201008040,262657]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,134217727]) [8,16,32,64,128,1024,2048,4096,8192,16384,32768,131072,524288,1048576,2097152,4194304,8388608,33554432,67108864,134217728,536870912,1073741824,2147483648] [1,2,4,256,512,65536,262144,16777216,268435456] s23C1
 have l4:=lSF2 s23d4 0 [] (dH s23P 0 0 []) c (LN0 true s23T 3)
 have l5:=lSF2 s23d5 3 s23x4 (dH s23P 37 40 [0x13610010110e631145701001e00e01101100450]) c l4
 have l6:=lSF2 s23d6 9 s23x5 (dH s23P 39 45 [0x31014121050891e10a020e21b00b1b220072116b3010]) c l5
 exact lSr2 s23B l6
def s24T:=0x6a6a6a6a6a6a6a6a
def s24E:=[(0,0,1),(1,4,6),(2,2,6)]
theorem s24B:bOK s24T R3 s24E=true:=by decide +kernel
def s24t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[1,3,5,6],[0,2,4,7])
def s24C1:=t16 s24t.cuts
def s24P:=[[0,1,2,3,4]]
def s24d1:=mD WD WP 3 4 [7156]
def s24x1:=t16 s24d1
def s24d2:=mD WD WP 19 25 [0x1bf041bf241bf4be104f24124]
def s24x2:=t16 s24d2
def s24d3:=mD WD WP 4 4 [4132]
set_option maxHeartbeats 0 in
theorem s24L:Lw true R3 s24T 4:=by
 have tp:TP true R3 s24T s24t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s24T s)
 have c:=mDC2 s24B tp 0 15 4 4 16 4369 65535 [2,8,32,64] [1,4,16,128] s24C1
 have l1:=lSF2 s24d1 0 [] (dH s24P 0 0 []) c (LN0 true s24T 0)
 have l2:=lSF2 s24d2 1 s24x1 (dH s24P 2 2 [0]) c l1
 have l3:=lSF2 s24d3 5 s24x2 (dH s24P 5 5 [4660]) c l2
 exact lSr2 s24B l3
def s25T:=0x6eea6eea6eea6eea
def s25E:=[(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
theorem s25B:bOK s25T R4 s25E=true:=by decide +kernel
def s25Z:=[(61680,4,[0,1,3],false),(65280,4,[0,1,2],false),(52428,5,[0,2,3],false),(42405,4,[0,1,3],false),(43605,4,[0,1,2],false)]
def s25C:=uC [41485440,65600,65601,75007618,41485954,66624,32834,3,0,34370,1,65602,4,67138,67650,2]
def s25t:Tb:=(s25C.map (mC true s25Z),[],[[]],[1,3,5,6,7,9,10,11,13,14],[0,2,4,8,12,15])
def s25C1:=t16 s25t.cuts
def s25P:=[[1,2,3,10,6,7,8,15,12,16,11,9,13,14,4,20],[17,18,19,24,0,5,21,22,23,25,26]]
def s25d3:=mD WD WP 5 9 [8540807732]
def s25x3:=t16 s25d3
def s25d4:=mD WD WP 50 80 [0xfd12710234f86b31fa9b01fa9024f4110c134f441027f4fb3f4f107b710c124102faa34fd1281027]
def s25x4:=t16 s25d4
def s25d5:=mD WD WP 16 25 [0xf0910234f41b3ab3b7b310c19]
def s25x5:=t16 s25d5
def s25d6:=mD WD WP 5 5 [66100]
set_option maxHeartbeats 0 in
theorem s25L:Lw true R4 s25T 7:=by
 have z:∀ s∈s25Z,SP true R4 s25T s:=zS 4 s25B s5B s5L (zS 8 s25B s5B s5L (zS 2 s25B s1B s1L (zE 0 2 s25B s24B s24L (zE 0 3 s25B s24B s24L (zN)))))
 have tp:TP true R4 s25T s25t:=mTP2 z
 have c:=mDC2 s25B tp 16 63 10 6 64 0x41041041041041 0xfffffffffffffff [2,8,32,64,128,512,1024,2048,8192,16384] [1,4,16,256,4096,32768] s25C1
 have l3:=lSF2 s25d3 0 [] (dH s25P 1 2 [185]) c (LN0 true s25T 2)
 have l4:=lSF2 s25d4 1 s25x3 (dH s25P 18 22 [0x12e00110b3e01002910ba]) c l3
 have l5:=lSF2 s25d5 11 s25x4 (dH s25P 116 14 [0x422455911b560054e11100522b054551315b6b75050b06b0b0b4611a22a900bb833118ae030011822b1580608bcbd838131b1e03b839bebf56b43b8b22b22b,0x26b23110e01610]) c l4
 have l6:=lSF2 s25d6 5 s25x5 (dH s25P 28 32 [0x7447966b5b633b7774674774374b4636]) c l5
 exact lSr2 s25B l6
def s26T:=0x2eeefcf82eeefcf8
def s26E:=[(0,2,3),(1,1,3),(2,0,4),(3,2,10),(4,1,17)]
theorem s26B:bOK s26T R5 s26E=true:=by decide +kernel
def s26Z:=[(983055,4,[0,1,4],false),(3342387,3,[0,2,4],false),(4027576335,7,[0,1,2,4],false),(1431655765,6,[1,2,3,4],false),(2779096485,7,[0,1,3,4],false),(4042264335,7,[0,1,2,3],false),(1145324612,5,[2,3,4],false),(4042260480,3,[0,1,3],false),(2852170240,5,[1,2,4],false),(16711935,6,[0,1,2,4],false)]
def s26C:=uC [0,1,134842498,3,98884,99908,100930,101954,69189,102978,67142,68677,4678,5702,7,8,73958536,100421,67656,101445,68168,6,100418,100419,76123266,5,33864,9,65608,67653,101442,66632,65606,102985]
def s26t:Tb:=(s26C.map (mC true s26Z),[],[[]],[3,4,5,6,7,10,11,12,13,14,15,17,18,19,21,22,23,25,26,27,29],[0,1,2,8,9,16,20,24,28,30,31])
def s26C1:=t16 s26t.cuts
def s26P:=[[0,1,10,15,14,21,12,3,8,20,13,27,11,25,19,18],[35,36,23,37,44,4,6,7,34,17,38,39,40,41,28,9],[22,42,47,48,29,2,5,16,24,26,43,45,46,49,30,31],[50,32,51,52,33]]
def s26d5:=mD WD WP 18 32 [0xf0b102fd129540f1a2f6e36f1f0f1a27]
def s26x5:=t16 s26d5
def s26d6:=mD WD WP 121 44 [0xf0b1023541bf035f30410235fa54fd19e102354be1b69be1035f3041b2027d910ba254d91025f304b60f1a2354f871b691b602f6e7f1f1b60261b60ba71b6023,0x5f304102fd12a354f2a10271fab0235f3041fab02354]
def s26x6:=t16 s26d6
def s26d7:=mD WD WP 38 51 [0x1bf02354be1b01b2026d91b01b60237f871b010ba910235f304]
def s26x7:=t16 s26d7
def s26d8:=mD WD WP 6 6 [1057620]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26L:Lw true R5 s26T 9:=by
 have z:∀ s∈s26Z,SP true R5 s26T s:=zS 0 s26B s7B s7L (zS 0 s26B s0B s0L (zE 2 3 s26B s17B s17L (zS 0 s26B s20B s20L (zE 0 2 s26B s25B s25L (zE 2 4 s26B s9B s9L (zS 2 s26B s1B s1L (zS 20 s26B s2B s2L (zS 9 s26B s1B s1L (zS 0 s26B s22B s22L (zN))))))))))
 have tp:TP true R5 s26T s26t:=mTP2 z
 have c:=mDC2 s26B tp 34 2047 21 11 2048 (oL [0x80100200400801,0x4008010020040,72092795598278658,1100048760960]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffffff]) [8,16,32,64,128,1024,2048,4096,8192,16384,32768,131072,262144,524288,2097152,4194304,8388608,33554432,67108864,134217728,536870912] [1,2,4,256,512,65536,1048576,16777216,268435456,1073741824,2147483648] s26C1
 have l5:=lSF2 s26d5 0 [] (dH s26P 5 6 [7329]) c (LN0 true s26T 4)
 have l6:=lSF2 s26d6 3 s26x5 (dH s26P 336 10 [0x7bacb71bbbc1080e3bd0c40e6211080e4b10e0808062200aa7a7a7a43aa141a040bb0bca4402024cc040403431e06171e0201101a1e060101012141e10110124,0x40e184b18e02288664642260e12626060e4612120e0be0be0e2b41003200210e120b30e19e119192626e012120b30b32b3001e0271b51b61e2251e151e104112,0x1e02b56110121821c51b6a011b4b708108021960884212272721e00102242114cd4e00044330022013170e71bb180e0114b109608846116137171e0081001101,3160531041]) c l5
 have l7:=lSF2 s26d7 19 s26x6 (dH s26P 443 27 [0xe030307070012210e525250050ebb20e0bd020e65012120e3b50e4175313270e02e000131300184b61b84b2122104200520242500220200511501bf21250e24,0xc00b1b1040ce03b02502e103202323e10e2b00b0025052520c10be23323353e52e2323232352525252c2c6b3b31753cf327571312212525152125251b9510d0b,0x218d10101313102e01251bf21511512251b9221c3c51c7c8c9c91c31c3175313271b95104d21b840101313102e0122124251521242512121511511b92e1514d3,0x144b1b1141d4b7b4b7b40e03070e7b744b40e020d50e7c20c744d60ea80e3b20e56e104ba0096064696743ba7930b564c000c169c60c8646d7d8624b8620d90e,0xc400b2008e20409004300930e0]) c l6
 have l8:=lSF2 s26d8 8 s26x7 (dH s26P 42 57 [0x7373737373737373bd5b55b0b633b85bf5c05b033b0c1c2b2b2b03b03]) c l7
 exact lSr2 s26B l8
def s27T:=0x8282828282828282
def s27E:=[(0,0,1),(1,1,3),(2,1,5)]
theorem s27B:bOK s27T R3 s27E=true:=by decide +kernel
def s27t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[1,7],[0,2,3,4,5,6])
def s27C1:=t16 s27t.cuts
def s27P:=[[0,1,2,3]]
def s27d1:=mD WD WP 6 13 [0xf36bc4f2ef094]
def s27x1:=t16 s27d1
def s27d2:=mD WD WP 12 21 [0xbc124f2eb3f09104f36b3]
def s27x2:=t16 s27d2
def s27d3:=mD WD WP 4 4 [4132]
set_option maxHeartbeats 0 in
theorem s27L:Lw true R3 s27T 4:=by
 have tp:TP true R3 s27T s27t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s27T s)
 have c:=mDC2 s27B tp 0 63 2 6 64 65 4095 [2,128] [1,4,8,16,32,64] s27C1
 have l1:=lSF2 s27d1 0 [] (dH s27P 0 0 []) c (LN0 true s27T 0)
 have l2:=lSF2 s27d2 2 s27x1 (dH s27P 4 4 [272]) c l1
 have l3:=lSF2 s27d3 4 s27x2 (dH s27P 4 4 [291]) c l2
 exact lSr2 s27B l3
def s28T:=0x6aec6aec6aec6aec
def s28E:=[(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s28B:bOK s28T R4 s28E=true:=by decide +kernel
def s28Z:=[(61680,4,[0,1,3],false),(52428,4,[3,0,2],true),(43690,5,[1,2,3],false),(3855,3,[0,1,3],false),(65280,4,[0,1,2],false)]
def s28C:=uC [0,1,4161,32834,3,4,67652,65602,67648,67650,2]
def s28t:Tb:=(s28C.map (mC true s28Z),[],[[]],[2,3,5,6,7,9,11,13,14],[0,1,4,8,10,12,15])
def s28C1:=t16 s28t.cuts
def s28P:=[[0,1,3,4,5,7,10,2,11,12,6,8,9,13]]
def s28d4:=mD WD WP 8 13 [0xf3910234f0db3]
def s28x4:=t16 s28d4
def s28d5:=mD WD WP 13 17 [0x1bf02341b2b010c19]
def s28x5:=t16 s28d5
def s28d6:=mD WD WP 5 5 [66100]
set_option maxHeartbeats 0 in
theorem s28L:Lw true R4 s28T 7:=by
 have z:∀ s∈s28Z,SP true R4 s28T s:=zS 4 s28B s5B s5L (zS 2 s28B s27B s27L (zS 1 s28B s1B s1L (zS 0 s28B s0B s0L (zS 8 s28B s24B s24L (zN)))))
 have tp:TP true R4 s28T s28t:=mTP2 z
 have c:=mDC2 s28B tp 11 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) [4,8,32,64,128,512,2048,8192,16384] [1,2,16,256,1024,4096,32768] s28C1
 have l4:=lSF2 s28d4 0 [] (dH s28P 3 3 [23]) c (LN0 true s28T 3)
 have l5:=lSF2 s28d5 2 s28x4 (dH s28P 52 59 [0x2e20e01034380e011a035252544130031e1414b032b123031910730e230]) c l4
 have l6:=lSF2 s28d6 3 s28x5 (dH s28P 24 25 [0x61126002624280019141b2040]) c l5
 exact lSr2 s28B l6
def s29T:=0x2cecfcf82cecfcf8
def s29E:=[(0,2,3),(1,1,3),(2,0,4),(3,2,10),(4,2,18)]
theorem s29B:bOK s29T R5 s29E=true:=by decide +kernel
def s29Z:=[(1145324612,5,[2,3,4],false),(2852170240,4,[1,2,4],false),(2863267840,4,[1,2,3],false),(16711935,5,[1,2,0,4],false),(5570645,3,[1,2,4],false),(4042264335,7,[0,1,2,3],false),(4278190080,4,[0,1,2],false),(4042260480,3,[0,1,3],false),(2779096485,7,[0,1,3,4],false),(4027576335,7,[0,1,2,4],false),(4278190335,7,[0,1,2,3],false),(2863289685,7,[2,1,0,3],false),(2857740885,7,[1,2,0,4],false)]
def s29C:=uC [0,3648,5696,1,32832,41485952,2,74976384,65602,3,4,79054866629,69184,100421,67649,68673,67136,134809733,6,7,34368,65600,2120,67657,33344,77138057,67653,66112,67658,77138053,69189,110692490,68160,69193,77170821,104958090,134842501,76122245,68169,101445,77170825,102469,65611,68681,103493,104009,8,5,68682,12,9,100426,11,100425,102474,67648,10]
def s29t:Tb:=(s29C.map (mC true s29Z),[],[[]],[3,4,5,6,7,10,11,12,13,14,15,18,19,21,22,23,26,27,29],[0,1,2,8,9,16,17,20,24,25,28,30,31])
def s29C1:=t16 s29t.cuts
def s29P:=[[0,3,6,9,18,19,8,13,4,21,1,2,10,16,14,23],[26,62,12,20,57,60,63,65,71,73,27,30,32,47,58,59],[67,33,61,64,66,68,72,75,76,24,84,50,69,70,74,79],[86,109,5,29,80,81,85,93,38,39,99,107,114,115,46,7],[17,28,34,78,82,83,87,88,89,90,94,96,97,98,100,101],[102,104,108,110,111,43,112,44,22,77,91,92,95,103,105,106],[41,42,113,116,49,52,120,55,56,11,15,25,31,35,36,37],[40,45,48,51,53,117,118,119,54,121,122,123]]
def s29d4:=mD WD WP 107 58 [0xf820f37254ca10baf31410fd19f254f690f0290f42b0ca0f02ba7f4c0f0227c20f02ba241f4c0d754c210bad7410f422f884ca10ba7fd1a01b22540f89f1a9f1,0xf0f1aba341fd1a1f89254f0df1f137102f38f314fd1a210254f0d1f8a9]
def s29x4:=t16 s29d4
def s29d5:=mD WD WP 334 33 [0xbebff372354f5a0b0f39b3f29b3f0bb3f0d1bf9f0b1f290234f290fd1a32354f1f1f29071f82bf026f0b102fd1296f0b1f82026f0b102cf34fd1a4102354beb6,0xf1a9bef1f1b67f69102710f429ca10ba7ca1025f3141f4c02354c210ba2341b20ba2f314fd12b1b20254ca0f027c2b3b20f02ba9c2102d761b20ba7f691b2026,0x1b20f427ca1025f884ca1b20ba541b20ba2f884fd1a51b202541f4cb0c21b20ba241b202f8054fd1a61b2026d9102fd122f5b4f290f1a23540f1a2f6e7f1f0f1,0xa27f1eb3f3ab3b60f1aba2341b60f89254f1f1b60ba34f1f102fd1a754f1f10f8926f1f10c136102fd1a87fd1a91027f0d1b69102f387f0d1025f3141fd1aa02,0x3541f8a0c1261f8a0ba2341fd1ab02354]
def s29x5:=t16 s29d5
def s29d6_0:=mD WD WP 372 42 [0x10c12f2b54fd12c1023610ba23fd12d4fd1ac102354bf0f379be1bf91f5abf091bf023fd1adb1f391bf023b11f29b01f2991bf0235fd1ae4f0b1bf02354f0b19,0x1bf0c191bf023f11b11bf0ba23b11bf0235f3041bf02cf3541bf0235f314be1023fd12354be102f4e3b1be1b626be10c19be102cf6ca1026c2b3d91b2261b202,0xf1171b20ba2361b2025f314b20f022541b202d77ca1b20261b2025f884c21b202541b20ba71b2025f304102f5b354d910c126d9102f5b6d910fd1af26d910ba7,0xb60f1a2361f29b6091b602f6e6f1f1b6026f1f191f1eb6b0f3a1b01b60c171b60ba71b60ba234102fd12a354f8710ba234f0d102354f59b310c1ba910c125f31,0x41fa7023541f290ba9f2a10710f6dba910ba23f314]
def s29d6_1:=mD WD WP 13 23 [0x1fab023541f8ab0fd12b1b0]
def s29d6:=(s29d6_0++s29d6_1)
def s29x6:=t16 s29d6
def s29d7:=mD WD WP 95 124 [0x102f013541023f2b610235fd12d41bf02354be1b01b2b01b2026d910237d910261b60237f871b010c191023f11610ba23610235f304102cf35410235f314]
def s29x7:=t16 s29d7
def s29d8:=mD WD WP 6 6 [1057620]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29L:Lw true R5 s29T 9:=by
 have z:∀ s∈s29Z,SP true R5 s29T s:=zS 2 s29B s1B s1L (zS 9 s29B s5B s5L (zS 17 s29B s5B s5L (zS 0 s29B s12B s12L (zS 0 s29B s0B s0L (zE 2 4 s29B s9B s9L (zS 24 s29B s8B s8L (zS 20 s29B s2B s2L (zE 0 2 s29B s25B s25L (zE 2 3 s29B s16B s16L (zE 3 4 s29B s16B s16L (zE 0 4 s29B s25B s25L (zE 0 3 s29B s28B s28L (zN)))))))))))))
 have tp:TP true R5 s29T s29t:=mTP2 z
 have c:=mDC2 s29B tp 57 8191 19 13 8192 (oL [4504149450301441,0x200100080040020,563018681287680,0x40020010008004]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,127]) [8,16,32,64,128,1024,2048,4096,8192,16384,32768,262144,524288,2097152,4194304,8388608,67108864,134217728,536870912] [1,2,4,256,512,65536,131072,1048576,16777216,33554432,268435456,1073741824,2147483648] s29C1
 have l4:=lSF2 s29d4 0 [] (dH s29P 0 0 []) c (LN0 true s29T 3)
 have l5:=lSF2 s29d5 20 s29x4 (dH s29P 145 95 [0xab01b9080e0b9d7d71e0201012c3c4c31001f04c310c46aa0038bac7aab1b1b6f2e1100babb36b76e0c863bab6c8bc6c93c9bac7107c5c57ca6b6ca3ca10761,0xbb60d1bcf04c8c96f04b3f2fb2f050b021d2b0bdb70f05bdd2b17bd43cb11be101d728be0d3d3cccdd71cc5cd25b31]) c l4
 have n5:60=s29d5.length:=by decide +kernel
 have l6_0:=lSF2 s29d6_0 60 s29x5 (dH s29P 1199 67 [0x18080181e0818e011a31341b11b101e1b10b100b81e10e0b112e2b1271b1b11e021b11b11e02e0129050252e0959b3922b0b1b152252b301e1b20b200b21e451,0x3220e0521b2b21e021b2152e0b90e3c311c4ba22c700b90e5b90e055f1d0c38ab6ab431ceb4131c4b13f30f1d0ba9b05b05b5bb01c8109019955bcb03113bbb2,0x55992bfb52b22f06c9c7b25bbd80110700702203c51e0ca33bb9b25b2e1c0d8d1f311880a0130b61ce31b82990b002c0052bfb21b13443132d11c131b411d251,0x8a3552e05005225bd0e055cb50055a313443310aa0a00a380c61aa00be22d3ae33c633ccf07cd301101001be77f1e061130033663b7e043f08436360e41e5001,0xe83e54e1130101e03c6a134b401031716129353be5cc2f0843113d4f32130101e03cd6631c1010d46711d961010e13e2da33663f090e9b11b116161f0a66f33,0x3301013ce3e1c6ac63cfb4ceb401033dbf3476670aa0c63a00a38d566f0ba3daaa3a3c633f0c3aaf0df07630101343f0c3636636c16c1010f0e6766f1f660110,0x66100b7d577f203363f09363b7cf33636b7b7dcf07f0a9010199443f0f3d5dbf0df0edc9090996b07e06676bf010144366f21bf06076e076b0611050101e0b85,0x3030b81e051e04451010015772422741e18135141010180801a34341b81e0dd1dd14110b80101e0b8e00301144f104de4e21e081dd1dd1e0410101e08080881a,0x4e471414b3b30101b3b39090944b0deb24e0de20e1f11f12f05dff1311f140e0bd0e120e0f15220f11975b2b5bcf12bfb57b0502b50b07024f220b0dfb0bcd8c,0xbf160b0b00b0b000c0b02bc93f231e0f243302b00b0e25b0b0f00f35c0d820f13b114b7431f14b134183f17d63f25f00130f182990707c0052e0f15f2692e207,0x70b57e0f16b3b3055055992b0220b2010121b2b27070b2b22e14452e0533141135202002e192552b32e000942b0011038a0013308008d622f198e1b6883388f,0x188f1a3f1b30110d600f27122134113e2433443f1c4343e01212f1c135113f1bf011e03e0431f3654153101e00ce01e00330b40011a0422455b41e1b4141290c,0xc055011059b0002311370075955995514f1c43522d4b3f022e053b33525b325b32]) c l5 n5
 have l6_1:=lSF2 s29d6_1 60 s29x5 (dH s29P 92 117 [0x1210bf01220770311302b0055bf422b5201e00c101e2b455c0c1001e00022055c11e122f011f0222101e1500500f281e4512e252d9151e052e11]) c l5 n5
 have l6:=(LNa l6_0 l6_1)
 have l7:=lSF2 s29d7 67 s29x6 (dH s29P 710 30 [0xe910010e610ef701e12e11e621e021e30e810e310010e210ef401b91e2f031e2c32e10e0121e221e02110e810e710010ef601e12c42e11f031e2ba1eb0e4c7f,0x30ef50b60e1bb3c81b41bc3c9c5ca2b52d1d20e1b60e9bdcbb4b4bed3b5b5cccdf06f060e6b60e153f1e151f0835752525c20eeb60e9d40e1d95f1a5e2da55f,0x370e13f290ef90103e0d03e0f090e03e02323f0a0e61cf0e3331db1b433d5477331f0b331f3800f0c0edcf03f0d3f0e3f1f3f200e5dcf0f770e6101e0f211e0d,0xe01e021e040ef801cf0e61f101e2f1a4e1141e04110e2cf01f111f1214140ef20df44de0e1f13f2a0ef7020f14c5f15c2b57f22f16f2334141f2430e4d40e8,0x200f0044f39f17d622b5b542240e6202e0f182e0c22e0121230efe020e24e12f192e58181801180118181e0b9113818133803f1b80bd8d983311f108f008481e,0x3e32323f271d01e033f0144f2531f02331eb01e001e3cb55ce1db1e2f28101e004e11d01e3314e11e141e241e021192929021502192529242e0c422f26f3ac5,0x505f3b90be559d5dc44df9f17d622f1992e0f3c34141537e0f014452c22e07742f2b24f3d2ee0212021d355bf4f0f4e12e2f3e202e004e12c22e372e33212e01,0x2e0b11b11b11b113011301e12112211211ccf2cdaf2c3e00343033114342243e04343e01413342242e01e22e01ef1001e0011cd55c11f0b1e12e11f3f101e001,0xf021e12f2b2e11c21e2f401121e521]) c l6
 have l8:=lSF2 s29d8 17 s29x7 (dH s29P 39 71 [0xe2b90f030c30f290c40f2aba0c70b6bb0c8bc0c90c50cad1d0d0d2bdc2c2cbbef2df2d]) c l7
 exact lSr2 s29B l8
def s30T:=0x3ffefffe3ffefffe
def s30E:=[(0,0,1),(1,0,2),(2,0,4),(3,0,8),(4,14,30)]
theorem s30B:bOK s30T R5 s30E=true:=by decide +kernel
def s30Z:=[(1431633920,5,[1,2,3],false)]
def s30C:=uC [0]
def s30t:Tb:=(s30C.map (mC true s30Z),[],[[]],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29],[0,16,30,31])
def s30C1:=t16 s30t.cuts
def s30P:=[[0]]
def s30d6:=mD WD WP 6 6 [1057620]
set_option maxHeartbeats 0 in
theorem s30L:Lw true R5 s30T 7:=by
 have z:∀ s∈s30Z,SP true R5 s30T s:=zS 16 s30B s1B s1L (zN)
 have tp:TP true R5 s30T s30t:=mTP2 z
 have c:=mDC2 s30B tp 1 15 28 4 16 (oL [76861433640456465,300239975158033]) (oL [0xfffffffffffffff,0xfffffffffffff]) [2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,131072,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912] [1,65536,1073741824,2147483648] s30C1
 have l6:=lSF2 s30d6 0 [] (dH s30P 2 5 [61218]) c (LN0 true s30T 5)
 exact lSr2 s30B l6
def s31T:=0x6eeaeeea6eeaeeea
def s31E:=[(0,0,1),(1,4,6),(2,2,6),(3,2,10),(4,15,31)]
theorem s31B:bOK s31T R5 s31E=true:=by decide +kernel
def s31Z:=[(3435921408,5,[0,2,3],false),(4294901760,7,[0,1,2,3],false)]
def s31C:=uC [0,1]
def s31t:Tb:=(s31C.map (mC true s31Z),[],[[]],[1,3,5,6,7,9,10,11,13,14,15,17,19,21,22,23,25,26,27,29,30],[0,2,4,8,12,16,18,20,24,28,31])
def s31C1:=t16 s31t.cuts
def s31P:=[[0,1]]
def s31d7:=mD WD WP 6 6 [1057620]
set_option maxHeartbeats 0 in
theorem s31L:Lw true R5 s31T 8:=by
 have z:∀ s∈s31Z,SP true R5 s31T s:=zS 18 s31B s1B s1L (zS 16 s31B s25B s25L (zN))
 have tp:TP true R5 s31T s31t:=mTP2 z
 have c:=mDC2 s31B tp 2 2047 21 11 2048 (oL [0x80100200400801,0x4008010020040,72092795598278658,1100048760960]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffffff]) [2,8,32,64,128,512,1024,2048,8192,16384,32768,131072,524288,2097152,4194304,8388608,33554432,67108864,134217728,536870912,1073741824] [1,4,16,256,4096,65536,262144,1048576,16777216,268435456,2147483648] s31C1
 have l7:=lSF2 s31d7 0 [] (dH s31P 17 25 [0xe11e5010ef401e1010e210e1]) c (LN0 true s31T 6)
 exact lSr2 s31B l7
def s32T:=0x2eeefefa2eeefefa
def s32E:=[(0,0,1),(1,8,10),(2,0,4),(3,2,10),(4,2,18)]
theorem s32B:bOK s32T R5 s32E=true:=by decide +kernel
def s32Z:=[(4278190080,3,[0,1,2],false),(5570645,3,[1,2,4],false),(1145324612,5,[2,3,4],false),(4042260480,3,[0,1,3],false),(4278255360,5,[0,1,2,4],false),(4027576335,6,[0,1,2,4],false),(4042264335,6,[0,1,2,3],false),(4278190335,6,[0,1,2,3],false)]
def s32C:=uC [0,1,2,32834,3,65602,102468,66114,4,5,6,7]
def s32t:Tb:=(s32C.map (mC true s32Z),[],[[]],[1,3,4,5,6,7,9,10,11,12,13,14,15,17,18,19,21,22,23,25,26,27,29],[0,2,8,16,20,24,28,30,31])
def s32C1:=t16 s32t.cuts
def s32P:=[[0,2,1,4,5,7,8,3,12,10,6,9,13,14,15,11]]
def s32d5:=mD WD WP 7 9 [65918739284]
def s32x5:=t16 s32d5
def s32d6:=mD WD WP 25 30 [0x10c1235410ba910235f304102cf354]
def s32x6:=t16 s32d6
def s32d7:=mD WD WP 6 6 [1057620]
set_option maxHeartbeats 0 in
theorem s32L:Lw true R5 s32T 8:=by
 have z:∀ s∈s32Z,SP true R5 s32T s:=zS 24 s32B s2B s2L (zS 0 s32B s0B s0L (zS 2 s32B s1B s1L (zS 20 s32B s2B s2L (zS 8 s32B s15B s15L (zE 2 3 s32B s19B s19L (zE 2 4 s32B s10B s10L (zE 3 4 s32B s19B s19L (zN))))))))
 have tp:TP true R5 s32T s32t:=mTP2 z
 have c:=mDC2 s32B tp 12 511 23 9 512 (oL [0x40201008040201,0x201008040201008,0x8040201008040,262657]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,134217727]) [2,8,16,32,64,128,512,1024,2048,4096,8192,16384,32768,131072,262144,524288,2097152,4194304,8388608,33554432,67108864,134217728,536870912] [1,4,256,65536,1048576,16777216,268435456,1073741824,2147483648] s32C1
 have l5:=lSF2 s32d5 0 [] (dH s32P 2 2 [2]) c (LN0 true s32T 4)
 have l6:=lSF2 s32d6 1 s32x5 (dH s32P 92 99 [0x2e617227002e0008300200322324343441314e030020023e00033a2005535050010030e030e4200202022002202002020e5]) c l5
 have l7:=lSF2 s32d7 4 s32x6 (dH s32P 14 22 [0x1efc0866b0b1b299b36b46]) c l6
 exact lSr2 s32B l7
def s33T:=0x8008800880088008
def s33E:=[(0,2,3),(1,1,3),(2,3,7),(3,3,11)]
theorem s33B:bOK s33T R4 s33E=true:=by decide +kernel
def s33Z:=[(43690,4,[1,2,3],false)]
def s33C:=uC [0]
def s33t:Tb:=(s33C.map (mC true s33Z),[],[[]],[3,15],[0,1,2,4,5,6,7,8,9,10,11,12,13,14])
def s33C1:=t16 s33t.cuts
def s33P:=[[0]]
def s33d4:=mD WD WP 5 5 [66100]
set_option maxHeartbeats 0 in
theorem s33L:Lw true R4 s33T 5:=by
 have z:∀ s∈s33Z,SP true R4 s33T s:=zS 1 s33B s27B s27L (zN)
 have tp:TP true R4 s33T s33t:=mTP2 z
 have c:=mDC2 s33B tp 1 16383 2 14 16384 16385 268435455 [8,32768] [1,2,4,16,32,64,128,256,512,1024,2048,4096,8192,16384] s33C1
 have l4:=lSF2 s33d4 0 [] (dH s33P 2 3 [234]) c (LN0 true s33T 3)
 exact lSr2 s33B l4
def s34T:=0x6efa6efa6efa6efa
def s34E:=[(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s34B:bOK s34T R4 s34E=true:=by decide +kernel
def s34Z:=[(42405,4,[0,1,3],false),(43605,4,[0,2,1],false),(61680,4,[3,0,1],true),(65280,4,[0,1,2],false),(52428,5,[0,2,3],false),(21845,3,[1,2,3],false)]
def s34C:=uC [67648,4161,4198018,0,3,65603,75007620,41485956,4,3650,67140,4162,65604,69188,67651,32836,5,34372,2,2114,1,67652]
def s34t:Tb:=(s34C.map (mC true s34Z),[],[[]],[1,3,4,5,6,7,9,10,11,13,14],[0,2,8,12,15])
def s34C1:=t16 s34t.cuts
def s34P:=[[4,3,8,0,6,1,9,16,11,22,5,23,18,25,26,24],[10,27,30,31,15,17,2,12,21,28,29,20,38,7,13,14],[19,32,33,34,35,36,37,39]]
def s34d2:=mD WD WP 4 8 [3740597028]
def s34x2:=t16 s34d2
def s34d3:=mD WD WP 47 81 [0xf861b224f411b2c14f4f1b224f4f1b24deb7b224f16f022341b2f3b91fd1b0b29ca1b2c141b22faa4]
def s34x3:=t16 s34d3
def s34d4:=mD WD WP 77 123 [0xf8610234f091b291fa909f411b29f4110c17f441027f4fb3f4f107b71b224b710c19f161b22341b2f029de1b29fd1b1b31f5ab0ca1b01b2c124102faa34]
def s34x4:=t16 s34d4
def s34d5:=mD WD WP 19 30 [0xf0910234f41b3ab3b7b31b2910c1b0]
def s34x5:=t16 s34d5
def s34d6:=mD WD WP 5 5 [66100]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34L:Lw true R4 s34T 7:=by
 have z:∀ s∈s34Z,SP true R4 s34T s:=zE 0 2 s34B s24B s24L (zE 0 3 s34B s5B s5L (zS 4 s34B s27B s27L (zS 8 s34B s5B s5L (zS 2 s34B s1B s1L (zS 0 s34B s0B s0L (zN))))))
 have tp:TP true R4 s34T s34t:=mTP2 z
 have c:=mDC2 s34B tp 22 31 11 5 32 0x4210842108421 0x7fffffffffffff [2,8,16,32,64,128,512,1024,2048,8192,16384] [1,4,256,4096,32768] s34C1
 have l2:=lSF2 s34d2 0 [] (dH s34P 1 1 [3]) c (LN0 true s34T 1)
 have l3:=lSF2 s34d3 1 s34x2 (dH s34P 6 8 [1042652089]) c l2
 have l4:=lSF2 s34d4 10 s34x3 (dH s34P 67 91 [0x1909a433b00b0013b413c2ab2aa5025355b4b25b3bbbb16b5b6b65058be02b38bfbcc3c440b7b838b0248b700b8]) c l3
 have l5:=lSF2 s34d5 18 s34x4 (dH s34P 131 54 [0x11b944b91170097611b0b9aa16141ba1b9101b41133babab2bab3b100bc44bc761b670c570e070e1b544b51c06b16c0bebf70667055b50b700b80c6c7c8c9b08,0x8b20e2b7ca88cb0200c10e17cc71b1b30b8bd4bd4bd0c10e160e16]) c l4
 have l6:=lSF2 s34d6 6 s34x5 (dH s34P 21 31 [0x2e19b1b1b0b400b22e2b30022b600b1]) c l5
 exact lSr2 s34B l6
def s35T:=0x6efafcf86efafcf8
def s35E:=[(0,2,3),(1,1,3),(2,0,4),(3,2,10),(4,1,17)]
theorem s35B:bOK s35T R5 s35E=true:=by decide +kernel
def s35Z:=[(252645135,4,[0,1,3,4],false),(2852170240,5,[1,2,4],false),(3435921408,5,[0,2,3],false),(855651072,3,[0,2,4],false),(1431633920,3,[1,2,3],false),(4042322160,5,[3,4,0,1],true),(4294901760,7,[0,1,2,3],false),(4027576335,7,[0,2,1,4],false),(4278255360,7,[1,0,2,4],false),(4042264335,7,[1,2,0,3],false)]
def s35C:=uC [0,32833,33857,2,32834,3,33345,34369,34370,33858,4,5,1,65606,7,66630,65608,9,66632,6,8]
def s35t:Tb:=(s35C.map (mC true s35Z),[],[[]],[3,4,5,6,7,10,11,12,13,14,15,17,19,20,21,22,23,25,26,27,29,30],[0,1,2,8,9,16,18,24,28,31])
def s35C1:=t16 s35t.cuts
def s35P:=[[3,1,0,2,11,12,9,4,5,10,21,7,22,23,24,14],[19,8,25,13,15,16,17,20,6,26,27,28,29,30,18]]
def s35d5:=mD WD WP 17 30 [0xf091fd12e0234b31bf0fd0f52541b0]
def s35x5:=t16 s35d5
def s35d6:=mD WD WP 38 73 [0xfd12f102354bc102fd1257f83bc1026f83b0facf09b3facb01fa3b0f1d1bfb0f1d19fa4b3]
def s35x6:=t16 s35d6
def s35d7:=mD WD WP 17 28 [0xbc102354f09b3f36b31bfb0be1b0]
def s35x7:=t16 s35d7
def s35d8:=mD WD WP 6 6 [1057620]
set_option maxHeartbeats 0 in
theorem s35L:Lw true R5 s35T 9:=by
 have z:∀ s∈s35Z,SP true R5 s35T s:=zS 0 s35B s3B s3L (zS 9 s35B s1B s1L (zS 18 s35B s1B s1L (zS 8 s35B s0B s0L (zS 16 s35B s0B s0L (zS 4 s35B s33B s33L (zS 16 s35B s34B s34L (zE 2 3 s35B s28B s28L (zS 8 s35B s34B s34L (zE 2 4 s35B s28B s28L (zN))))))))))
 have tp:TP true R5 s35T s35t:=mTP2 z
 have c:=mDC2 s35B tp 21 1023 22 10 1024 (oL [0x4010040100401,0x4010040100401,0x4010040100401,1074791425]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) [8,16,32,64,128,1024,2048,4096,8192,16384,32768,131072,524288,1048576,2097152,4194304,8388608,33554432,67108864,134217728,536870912,1073741824] [1,2,4,256,512,65536,262144,16777216,268435456,2147483648] s35C1
 have l5:=lSF2 s35d5 0 [] (dH s35P 0 0 []) c (LN0 true s35T 4)
 have l6:=lSF2 s35d6 4 s35x5 (dH s35P 151 42 [0x21232e01212027882bd28212020212e012b0202b62b0282b02b607a2231132e00323113770e087b13322337721e2618321121e18006686811b22e131e021121e,0x291b360068122116183211323023113700773393e1]) c l5
 have l7:=lSF2 s35d7 10 s35x6 (dH s35P 310 99 [0xe01e08ab1484b2b3851e1850e5110e0119191e2001010e35110e351150e21019442a7020b7be211251121552b870209b89171e049421e2917127425117e2212,0x4272451719459460604bf1e094141511445b49460609b99161941e14151e059b9161546465116e24114466451612a11c0c121010121421e101010402002ba112,0x18ba20e020e44200110e22124202001018431314c2040e18431318b40e640bb03034343e20303040e3c3330e543340e2303]) c l6
 have l8:=lSF2 s35d8 5 s35x7 (dH s35P 34 47 [0xa005b15b25e2b5005b30b70bc050e2bc55b4b500bbb5005]) c l7
 exact lSr2 s35B l8
def s36T:=0x2cececec2cececec
def s36E:=[(0,4,5),(1,0,2),(2,1,5),(3,22,30),(4,14,30)]
theorem s36B:bOK s36T R5 s36E=true:=by decide +kernel
def s36Z:=[(4278255360,5,[0,1,2,4],false)]
def s36C:=uC [0]
def s36t:Tb:=(s36C.map (mC true s36Z),[],[[]],[2,3,5,6,7,10,11,13,14,15,18,19,21,22,23,26,27,29],[0,1,4,8,9,12,16,17,20,24,25,28,30,31])
def s36C1:=t16 s36t.cuts
def s36P:=[[0]]
def s36d5:=mD WD WP 6 6 [1057620]
set_option maxHeartbeats 0 in
theorem s36L:Lw true R5 s36T 6:=by
 have z:∀ s∈s36Z,SP true R5 s36T s:=zS 8 s36B s11B s11L (zN)
 have tp:TP true R5 s36T s36t:=mTP2 z
 have c:=mDC2 s36B tp 1 16383 18 14 16384 (oL [72061992352890881,4503874522055680,281492157628480,0x400100040010004]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) [4,8,32,64,128,1024,2048,8192,16384,32768,262144,524288,2097152,4194304,8388608,67108864,134217728,536870912] [1,2,16,256,512,4096,65536,131072,1048576,16777216,33554432,268435456,1073741824,2147483648] s36C1
 have l5:=lSF2 s36d5 0 [] (dH s36P 2 3 [238]) c (LN0 true s36T 4)
 exact lSr2 s36B l5
def s37T:=0x7eee7eee7eee7eee
def s37E:=[(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
theorem s37B:bOK s37T R4 s37E=true:=by decide +kernel
def s37Z:=[(61680,5,[0,1,3],false)]
def s37C:=uC [0]
def s37t:Tb:=(s37C.map (mC true s37Z),[],[[]],[1,2,3,5,6,7,9,10,11,12,13,14],[0,4,8,15])
def s37C1:=t16 s37t.cuts
def s37P:=[[0]]
def s37d5:=mD WD WP 5 5 [66100]
set_option maxHeartbeats 0 in
theorem s37L:Lw true R4 s37T 6:=by
 have z:∀ s∈s37Z,SP true R4 s37T s:=zS 4 s37B s1B s1L (zN)
 have tp:TP true R4 s37T s37t:=mTP2 z
 have c:=mDC2 s37B tp 1 15 12 4 16 18764998447377 0xffffffffffff [2,4,8,32,64,128,512,1024,2048,4096,8192,16384] [1,16,256,32768] s37C1
 have l5:=lSF2 s37d5 0 [] (dH s37P 2 5 [61360]) c (LN0 true s37T 4)
 exact lSr2 s37B l5
def s38T:=0x7ffe7ffe7ffe7ffe
def s38E:=[(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem s38B:bOK s38T R4 s38E=true:=by decide +kernel
def s38Z:=[(39321,5,[0,2,3],false),(42405,5,[0,1,3],false),(43605,5,[0,1,2],false),(50115,5,[0,1,3],false),(52275,5,[0,1,2],false),(61455,5,[0,1,2],false)]
def s38C:=uC [75007616,41485952,73958528,40436864,75007617,41485953,73928321,40436865,75007618,41485954,73928322,40375938,75007107,7933571,73959043,6884483,75007108,7933572,73959044,6854276,41485445,7933061,40437381,6884997,32832,32833,32835,5,34368,65600,32834,32836,67136,34111619,33344,34111620,66112,2654337,2654338,33856,33345,66624,33346,33347,33348,34369,65601,65602,65605,67137,67698821,66113,34111616,4784258,66625,66114,33857,66117,34370,67138,67698816,67698817,33858,66626,33859,67651,67652,67653,69187,69798021,68163,38340740,34371,68675,68164,68165,33860,69188,69798019,34372,68676,66629,68677,67141,69189,1,2,0,3,4]
def s38t:Tb:=(s38C.map (mC true s38Z),[],[[]],[1,2,3,4,5,6,7,8,9,10,11,12,13,14],[0,15])
def s38C1:=t16 s38t.cuts
def s38P:=[[24,27,25,26,30,31,85,86,87,88,29,89,90,34,36,40],[42,43,44,92,46,47,48,51,55,57,65,66,67,70,74,75],[94,95,96,97,98,99,100,101,102,104,107,28,91,32,39,41],[93,49,54,68,73,109,110,111,112,113,116,127,134,33,35,37],[38,45,50,52,53,56,58,59,60,61,62,63,103,69,71,105],[106,77,78,108,80,115,120,121,122,124,129,130,132,133,138,140],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],[16,17,18,19,20,21,22,23,64,72,76,79,81,82,83,84],[114,117,118,119,123,125,126,128,131,135,136,137,139,141,142,143],[144,145]]
def s38d3:=mD WD WP 104 72 [0xfd1b21024fd1b31034102fd1b4410fd1b5341fd1b6024fd1b71234102fd1b841fd1b92341f3c09fd1ba12910fd1bb91fd1bc2910fd0f524fd1bd0234102fd1be,0x4fd1bf023410f3b9fd1c002910fd1c19fd1c20291fd126b0fd1c30b01fd1c4b0fd1c50b0]
def s38x3:=t16 s38d3
def s38d4:=mD WD WP 250 36 [0xfd12f10234f83b3f16b3c7b3bc02f017bc023f2b4bc12dc34bc123f034f090c0234ab31bfb01b2b0102fd1c67fd1c710271023fd1c84fd1c910234facb3fd127,0xb3f86b3f09023f2b4f0910dc34f09103f114a02f01341bf09f25102710c1f0171023fd1ca4fd1cb10234bdb3f44b3a102f034a102f1141b202f2b4f841023410,0xc12f2b4fd12c10234f1db31f5ab0f391b01bf23f0341bf03f114fd1cc102341b22dc710c191023fd1cd4fd1ce10234deb3cab31b202f114f851023410c12f034,0xfd1cf10234fd128b3f0db3fd130b3fd131b3]
def s38x4:=t16 s38d4
def s38d5:=mD WD WP 64 80 [0xbc1023410c09f09109102f017a10271023f2b41bf0234102dc71b20271023f03410c12341023f114]
def s38x5:=t16 s38d5
def s38d6:=mD WD WP 5 5 [66100]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38L:Lw true R4 s38T 7:=by
 have z:∀ s∈s38Z,SP true R4 s38T s:=zE 0 1 s38B s1B s1L (zE 0 2 s38B s1B s1L (zE 0 3 s38B s1B s1L (zE 1 2 s38B s1B s1L (zE 1 3 s38B s1B s1L (zE 2 3 s38B s1B s1L (zN))))))
 have tp:TP true R4 s38T s38t:=mTP2 z
 have c:=mDC2 s38B tp 90 3 14 2 4 89478485 268435455 [2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384] [1,32768] s38C1
 have l3:=lSF2 s38d3 0 [] (dH s38P 24 72 [0xf25f26f27f28f29f2af2bf2cf2df2ef2ff30f31f32f33f34f35f36f37f38f39f3af3bf3c]) c (LN0 true s38T 2)
 have l4:=lSF2 s38d4 24 s38x3 (dH s38P 240 58 [0x23001b1d0a45001d1d22d0f02b24d2f03b33d0f04b25d2f05b30d3f02b4ad4f03b50f04d3b6af05d4b7b2b4b600b81d3b3b5b700d51d4005c5f06b9babb25c6,0x2d6bad6f07bc3f06f08b4bbd6f09bcb9d7f07bd2f08f0ab620c74f0ab9f09d7bebcbdbe2c8a2d7a3c90f0b13ca2f0c5f0bf0db5bbf0cf0ebd4f0df0fb74cb20f,0xfbaf0ef10be1cc02f10004cdf3dbfc0c14f1133d8c0d8f12c2c1d8f13c220ce4f3ebfd9f12c3bff13d9c4c2c3c4f14a33d9a2f150f3f2cf13f16c1f16f17c34,0xf1820f40c0f17f19c4da013f190db12f410dc13f42dd012f43de013f44]) c l3
 have l5:=lSF2 s38d5 56 s38x4 (dH s38P 262 81 [0xe1b162d1b874d58e000c52c64c73c858e00e1c9b4cab500cbb6ccb76cdf1127cef14422b180f1522cf11f18c906e022dabadb3dcbbc5b26e02e1ddbddeb68cd,0xf4522f1abe1dff46144b880f47cf12f4844caaddb97e044f1b5f1cbbc6b3dabc7e04e1f1db78ce0f49f1ebe1df2f4a44b16f4b0cb0de23e1f0011f4c9e033f1,0xfc0f20c1c7b2dbb46cd0f4d9e03e1f21c333f22c41f01f4e1b87f4f0ccaf1d455f0013f5055f21bfb0e055f23c1c8b3f1bb57ce0f51f1fc2b0e05e1f24c41f01,0x3f5255cf6f532f1ab9f1ebaf009f543f22bff24c01e6dcbcf1cbd6df2f55f20c2f23c39f013f561e6]) c l4
 have l6:=lSF2 s38d6 12 s38x5 (dH s38P 24 38 [0xb1d188b8d566c5c677c7c899c9cab0b0cbcc11]) c l5
 exact lSr2 s38B l6
def s39T:=0x7efefeee7efefeee
def s39E:=[(0,0,1),(1,0,2),(2,8,12),(3,4,12),(4,4,20)]
theorem s39B:bOK s39T R5 s39E=true:=by decide +kernel
def s39Z:=[(2857740885,6,[0,1,2,4],false),(2863289685,6,[0,1,2,3],false),(3425946675,6,[0,1,2,4],false),(3435934515,6,[0,1,2,3],false),(2576980377,7,[0,2,3,4],false),(4278190080,5,[0,1,2],false),(4042322160,7,[0,1,3,4],false)]
def s39C:=uC [113893738176,113893738177,113893737666,113893737667,110691972,77170308,77104768,75007621,34373,77104769,75007109,77104258,33861,77104259,32837,68747396,115504349382,102334596,81178165446,33349,72544715462,33587842,115495961286,70935675590,2130560,106938008262,33587843,81169777350,105328968390,2130561,115498058438,81171874502,110659200,46717796548,115470827718,115437273284,110659201,46717829316,81111122118,81077567684,110658690,115562580166,110658691,81202874566,66628,65604,75530374,32832,32834,67140,77103238,99396,98372,109084806,32833,32835,99908,110657670,33344,67142278,66116,68715142,33345,100696710,98884,102269574,33346,69239430,70812294,33347,102793862,104366726,75530886,109085318,34368,10027140,43581574,34370,0,70844550,5,42534534,2,110691974,69273222,33856,34369,10059908,43614342,34371,1,104431750,42567302,3,77170310,102860422,33857,33858,135334022,8982150,110694022,33859,135366790,9014918,77172358,32838,4,33350,65606,67142,98374,99910,67654,69190,100422,101958,6]
def s39t:Tb:=(s39C.map (mC true s39Z),[],[[]],[1,2,3,5,6,7,9,10,11,12,13,14,15,17,18,19,20,21,22,23,25,26,27,28,29,30],[0,4,8,16,24,31])
def s39C1:=t16 s39t.cuts
def s39P:=[[8,19,80,7,4,12,14,44,5,46,16,45,47,52,54,15],[17,78,59,48,51,55,10,105,106,107,49,56,63,67,70,90],[22,27,30,31,61,65,68,71,82,93,118,58,62,66,69,125],[126,127,60,64,108,110,112,114,116,117,119,122,83,94,100,104],[123,124,128,129,131,141,147,76,88,98,102,109,111,113,115,130],[132,135,137,138,139,142,143,144,145,146,81,92,99,103,120,121],[20,23,25,28,133,134,136,140,148,149,151,152,153,155,159,170],[79,6,34,38,150,154,156,41,161,162,165,166,167,171,43,173],[50,53,57,72,73,84,91,95,9,11,13,18,157,158,160,163],[164,168,169,172,174,175,176,182,32,33,35,36,37,39,40,42],[74,75,77,85,86,87,177,89,178,179,180,181,96,97,101,0],[1,2,3,21,24,26,29,183,184,185,186,187,188,189,190,191],[192,193,194,195,196,197,198,199,200,201,202]]
def s39d3:=mD WD WP 67 29 [0xfd1d0c0254b5fd1d1c09b5fd1d2c024b7fd1d3c054b7fd1d4c024fd1d5c0234cdfd1d6c09cdfd1d7c024f1bfd1d8c034f1bfd1d9c0241fd132fd133041fd134f,0xd135910fa8fd136410fd137fd1384]
def s39x3:=t16 s39d3
def s39d4:=mD WD WP 305 64 [0xb5fd1dac0254f20d2c0234fd139b3fd1dbb7c0254cdfd1dcc0234fd13af2cc0254fd13bb3fd1ddf1bc0234fd13cd4b0fd13db3fd13ef19c0254fd13fb3f3c0c0,0x371f3cf8b071f3cf120341fd132f3c0541fd133f3c034b51f3c054f120c02341f8bf12024fd1de1b0b5b31d2fd1df0341d2f3d024f500c03541f50f3d071f50f,0xd1400341fd134f500541fd135f50034cd1b0f3d0c02541f3dfd140024fd1e01f3d9cdb3f2c1fd1e1054f2c1f120241f3bc035410f3bf2f710f3bf5d34b710f3b,0x5410fa8910fd136f3b341f5dc02710f2ff5d24b7109fd1e2b310d4fd1e33410d4f45241f46c035410f46f45710f46fd14134f1b10f46710fd137f465410fd138,0xf46341f45c025410f45fd14124f1b10f457fd142b31f190fd1e4541f190f5d24]
def s39x4:=t16 s39d4
def s39d5_0:=mD WD WP 324 127 [0xc7f1610254def160236bdf1619bcdf10234c7b3b3c7a10254c71b29f07f2110234f32f2102354f33f2119fadbc1026f07fadb0b3f07cb10234f071b69bc1d29b,0xcf2c10254bc10d4234bc1f190254b5a1c07b5a09b5a91d20c0234b71b2c0254d20c0234b7b20c0254b7b29cdcb1c0234cdcb09cdcb9f2c10c0254f1b1b6c0234,0xf2c0c0254f1bb60c0234f1bb6910d4b01b01f190c02541f19910c0fd1e523410fd1e6c0254a1f3c036a1f120234b5bda1254bd1f3c036b3bd1f120234b3f201d,0x2b01d20fd1e77fd1391d207fd143b3deb7b20254cb1f50036cb1f3d026cdf33cb1234f331f500354b3f331f3d027b3fd13af2c1b0f2c10fd1e87fd13bf2c107]
def s39d5_1:=mD WD WP 105 61 [0xfd1e9f2c10254f32f1bb602341b20f3b3541b20f5d234de10f3b354b3de10f5d234b3fd13c10d4910d4fd1ea7fd1eb10d47fd13db31b60f463541b60f4526f32,0x10f4636b3f3210f4527b3fd13e1f19091f190fd1ec7fd1ed1f1907fd13fb3]
def s39d5:=(s39d5_0++s39d5_1)
def s39x5:=t16 s39d5
def s39d6_0:=mD WD WP 266 37 [0xf16bc102354f16b0c7bcb3c7b0f21bcb3f21b0f07bcb3f07b0bcab3b7bcb0bccbb0f1bbcb0bc1b29b5bc19bc1b69cdbc19a10c07ab0b71b3b7b0cb1b3cbb0f1b,0x1b3f1bb01b2b31b29b510b0b5191b60b01b69cd10b0cd1910f47b010f477f8c10c0910fd144910fd1447fd1ee10c09f16a107a10cc7bda107bdb0b5a102610f0,0x42361d20234b71b20254f21cb10236cb10fd1ef7f33cb107f33b0cdcb1023410fd1f02354f2c1026f1b1b60234f161b2023541b20f027de1b207de191f6fb010,0xd4234f211b6023541b60f1a7f321b607f3219]
def s39d6_1:=mD WD WP 12 18 [0x1fd1f1023541f19026]
def s39d6:=(s39d6_0++s39d6_1)
def s39x6:=t16 s39d6
def s39d7:=mD WD WP 33 50 [0xbc10235410c09a109b7b3cbb3f1bb31b2b0b51b01b6b0cd1b0]
def s39x7:=t16 s39d7
def s39d8:=mD WD WP 6 6 [1057620]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39L:Lw true R5 s39T 9:=by
 have z:∀ s∈s39Z,SP true R5 s39T s:=zE 0 3 s39B s37B s37L (zE 0 4 s39B s37B s37L (zE 1 3 s39B s37B s37L (zE 1 4 s39B s37B s37L (zE 0 1 s39B s25B s25L (zS 24 s39B s1B s1L (zS 4 s39B s38B s38L (zN)))))))
 have tp:TP true R5 s39T s39t:=mTP2 z
 have c:=mDC2 s39B tp 117 63 26 6 64 (oL [0x41041041041041,0x41041041041041,1090785345]) (oL [0xfffffffffffffff,0xfffffffffffffff,68719476735]) [2,4,8,32,64,128,512,1024,2048,4096,8192,16384,32768,131072,262144,524288,1048576,2097152,4194304,8388608,33554432,67108864,134217728,268435456,536870912,1073741824] [1,16,256,65536,16777216,2147483648] s39C1
 have l3:=lSF2 s39d3 0 [] (dH s39P 4 12 [0xf74f75f76f77]) c (LN0 true s39T 2)
 have l4:=lSF2 s39d4 14 s39x3 (dH s39P 36 78 [0xdecfdf4def23f24f00f05f068f00d4d548f36d6d630f07f4df0730bbf4ef08f085bbf14f4ff145]) c l3
 have n4:60=s39d4.length:=by decide +kernel
 have l5_0:=lSF2 s39d5_0 60 s39x4 (dH s39P 290 125 [0x46b44b44b44e034aa4e2a640b440b446b54b54b58e038f50f508e2f50640b540b544884488041b44b430f25f251f780def25f2511f2514e01b4cfdfc5c544c5c,0x514c5154b430f26f261f795f23f26f2611f261041b58b530f27f271f7a0f24f27f2711f2718841b5f00f05c6c688c6c618c6158b530f28f281f7b5f06f28f281,0x1f28144d4d544c7c714c7e0188d6f0788c8c818c8e0148f36f5db4f083a3f143f09f08f5e3f36f153f2933f2a33f1603f37f090f2bf16f5f0f5df37f370f170f,0x18f37045cf04df40c5f190f2cb4f4df60b5f0a3a3f1a3f1bf0af613f4df1c3f1d33f1e33f0b03f38f1a0f2df0bf620f60f38f380f2e0f39f38085f0008f05]) c l4 n4
 have l5_1:=lSF2 s39d5_1 60 s39x4 (dH s39P 109 110 [0x80c6f2f0f30b5f4ef63f31bbabbf3abbf32f31f5ebbf3bbbf4ef51bbf52bbe0f3353f3cf325f53f33f5f5f3d5f63f3cf3c5f3ef3c540d440c7f540f5504d5f4f,0xf64f3fbbabbf40bbf41f3ff61bbf56bbf4ff57bbf34bbe0f4253f43f405f58f42f625f445f64f43f435f59f43580d680c8f5a0f5b08f07]) c l4 n4
 have l5:=(LNa l5_0 l5_1)
 have n5:86=s39d5.length:=by decide +kernel
 have l6_0:=lSF2 s39d6_0 86 s39x5 (dH s39P 1362 103 [0x377b4b46deb0cf5df09aa9de66336b0e0b4b46b16b89696e036f2344de6bf43064306f45aaf45de6e0303f246f00bfe044f056f066f456f456e03b9b9b5b56d4,0xb2d55d60f46aaf466336d46b2e0b5b56b36baf466f466e036f0788d46c043064306f47aaf4766303f086f14d46c0e088f096f156f476f476e103450f0577b056,0xf294b1f36bf603450f097b9b256f2a8b30c0603400f0677b006f164b80bf603400f157b9b206f2b8ba0c0b040b0b41d0f170b1b0e0b4707b7b7d01e05b4b7b71,0x1f181f191e033d0b71b71e0d7743101f2cbf4d0f0ab104d0bf7743010d0c9d01e0d01f1a44c9c9f1b1f1c1e1d0313c91c91e0b240b2b51d1f1d0b3b2e0b5b90b,0x9c1c111d115b5c1c11e1f1e1f0b133d1c11c11e0d8743101f2dc08d1f2eb304d1c07743010d1ca11d11f39d1188caca11f2f1f3011d1313ca1ca1e0b04b0b4f1,0xb51d20b1b0e07b40b4c2c211f0a1f1c1157c2c2d21e133d2c21c21e0d7743101f31bf4f18d2b804d2bf7743010d2cbd21e0d21f3a44cbcbf171f191e1d2313cb,0x1cb1e0b24b2b5f2f51d30b3b2e0b9b50b5c3c31e1f2e1f305b9c3c311d31133d3c31c31e0d8743101f32c08f1ed3ba04d3c07743010d3cc11d31f3bd3188cccc,0x11f1d1f0b11d3313cc1cc1e0b014d014d231b101341b101341b8f48aaf48b111331f481f481e0d7d731f51bfd0d2b11b214d114d331b301341b301341baf49aa,0xf491331b31f491f491e0d8d831f52c0d1d3b3145f05b0dfb1b0b040b413b80b1110b7f330b00f53df7f65f66f3d37140e0df6f0cf0ca9af3ef0cf54403370700,0x303f550f3f7e10f65f0cf0c00f670e0f0c0f0c0e0b8b07b1b8b8b6b1b800b8f35b8020b800b8b8f3df67f35f3522f17f18f19b4b4f35f35d7d76340b651b1f1f,0xf1fcd5e0f1faaf1fd75735345335f1f5f1f5e02200f29f2cf1a4e0f01c5c5f01b600b1f40f41f56f57f01f01c5c5f01f012002f01c5c5f0120022f01002c500b,0x1b07b1e0cdb1e0f4ab1020b1e0f68f34f0af1bf1cb4b400f4af4a22f4a245f09b2d6b3b2b240b513ba0b3110c1f420f580b2d6b9f69f6af443b9140e0d66f0df,0xda9af59f0df5a00303f5b0f6b4033b907b9e10f69f0df0d0e1f6c0f0d0f0d0e0bab27b3babac4b3ba00baf4bba020ba00babaf44f6cf4bf4b22f1df1ef0bb5b,0x5f4b2d8d86340c451b3f20f20ce5e0f20aaf205335d8573534f205f205e0b6b600f6df6ef6ff70f02f02c6c6f02f022002f2af2df398e0f02c6c6f02200b3f02,0xc6c6f0220022f02002c600b3b27b3e0ceb3e0f4cb3020b3e0f71f5cf2ef2ff30b5b500f4cf4c22f4c240f06b0cfb0b8b04b4b15130b1110c2f7c0b00f7dcf7f6,0x6f34f72cf63714500f0ef0ea9af7ef0ef7f453375755303f805f817e1f0ef0e55f685e1f72f0e5f0e5e01b1d7d7f21f21b60e06304f21aaf21d70730340330cd,0xf210f210e0f16f31f3a4e0f82f83f84f85f03c7c7f032002e000f03c7c7f03200b8f03f03c7c7f03f0320022f03002c740f15b2d5b2bab24b5b35130b3110c3,0xf860f870b2d5b9f6af5cf73d563b914500f0ff0fa9af88f0ff8955303f8a5f8b4533b957b9e1f0ff0f5e1f7155f73f0f5f0f5e0]) c l5 n5
 have l6_1:=lSF2 s39d6_1 86 s39x5 (dH s39P 79 13 [0x1b3d8d8f22f22c40e06304f22aaf220330d8073034ce0f220f220e0f8cf8df8ef8ff2bf32f3b8e0f04c8c8f042002e000f04f04c8c8f04f042002f04c8c8f042,0xba2f04002c8]) c l5 n5
 have l6:=(LNa l6_0 l6_1)
 have l7:=lSF2 s39d7 66 s39x6 (dH s39P 784 26 [0x7e3bcbc9e1bcbcdecf6060dff23f24f006060f05f06bde17e1bc99bcd466d5d666f07bc99bcf0866f14f0966f15bcbc66bc9bcbc66bc96e1bde17e4bebeb7b7b,0xebef29f2a11f16f2bf17f1811f19f2c7e0bebeb7b7bebef0af1a11f1bf1cf1df1e11f0bf2dbebeb79b79bebef2ef391010f2fb6f30f311010f3ac4bebe11beb7,0xbebe11beb71e10e0f32cff3bbdb07f51f52d9d9b79b79d9d9b6e0220e122d4f29f2ab0e0d9b7b7d9020e0b6b62002d9b7b7d920202f3320022d9002b72d9002b,0x7002020e1b17b6f53b1b6b6bdb1b6c99b19b6f10b6b62b1b60b60200b6b62f3dd5f16f2bbfe0f10c9c9f10b6b60e0b102002f10c9c9f102f3e002e00022f1000,0x2c92f10002c9020e020e0f54f00f55bdb27f3ff40dadac19c19dada220e12e0c42d6f17f18b2e0dac1c1da2002020e02c4dac1c1da200220202f412da002c12d,0xa002c10020020e0b37c4f56b3c4c4bdb3c4ca9b39c4f11b3b60202002c42f572c42f07f19f2cc0e0f11cacaf1120022c40e0b30f11cacaf1120022f34002e0f1,0x1002ca2f11002ca020020f42cff58bdf44f59b07f08f0af1ab0e0dbc2c2db20202f3e20020e0dbdbc29c29dbdb2cd2e00e122dbc2c2db020e02cd20022db002c,0x22db002c2002020b87cdf5ab8b6cdbd0e0b8cdcb9b89cdf122cd2b820202002cd2f5bf14f1bf1cbfe0f12cbcbf122f33002e0002f12cbcbf122cd0e0b8020022,0xf12002cb2f12002cb020e02f6bf00f6dbdf6ef6fb27f09f1df1eb2e0dcc3c3dc200220202f340e0dcdcc39c39dcdc220e12e0ce2dcc3c3dc2002020e02ce2dc0,0x2c32dc002c3002002ba7cef70bac4cebd0e0bacecc9ba9cef13ba20202002ce2f5c2ce2f15f0bf2dc0e0f13ccccf1320022f410022f13ccccf1320022ce0e0b,0xa02f13002cc2f13002cc020020]) c l6
 have l8:=lSF2 s39d8 10 s39x7 (dH s39P 42 76 [0xdecfbdbdddbcbcdddf22f23f2422f00ddbcbcddf0522f06d422d5dddd22ddbcdddd22ddbc2e1]) c l7
 exact lSr2 s39B l8
def rT:=0x77f0ffccfefcfecc
def rE:=[(0,8,9),(1,0,2),(2,8,12),(3,1,9),(4,4,20),(5,8,40)]
theorem rB:bOK rT R6 rE=true:=by decide +kernel
def rZ:=[(0xaa00aa00000000,3,[2,1,4],false),(0x55005500000000,3,[2,1,4],false),(0xa0a0a0a000000000,5,[1,3,4],false),(0xcccc000000000000,3,[2,3,0],false),(0x1111111111111111,4,[2,3,5,4],false),(0xf0000000f000000,5,[0,1,5],false),(858993459,4,[2,3,0,4],false),(0xcccccccc33333333,9,[2,3,1,0,4],false),(0xaaaa5555aaaa5555,9,[2,3,1,0,5],false),(0xaaaaaaaa55555555,9,[2,3,1,0,4],false),(0x505000005050000,3,[3,1,5],false),(0x5555555555555555,7,[2,3,1,5,4],false),(0x9999999999999999,9,[2,3,0,5,4],false),(0xffff00000000ffff,9,[2,3,1,0,4],false),(0xcccc3333cccc3333,9,[2,3,1,0,5],false),(0xff00ff00ff00ff00,7,[2,0,1,5,4],false),(0xaaaa0000aaaa0000,5,[2,3,1,5],false),(0xaaaa000000000000,3,[2,3,1],false),(0xa0a0a0a00000000,3,[3,1,4],false),(0xc3c3c3c3c3c3c3c3,8,[1,3,0,5,4],false),(0xffff0000ffff0000,8,[2,3,1,0,5],false),(0xa5a5a5a5a5a5a5a5,9,[0,3,1,5,4],false),(0xcc33cc33cc33cc33,6,[2,1,4,0,5],false),(0xf0f00f0ff0f00f0f,9,[1,2,3,0,5],false)]
def rC:=uC [0,1,75007618,3,67138,66626,4,33858,34373,7933570,41485957,33346,67653,6,151980153031,112760456,32837,151980153033,112760457,10,116009801929,3138,111187593,105272383689,2,106567817,65602,174198921,211629971657,69186,111815465161,74976901,111217291,79302284,79314702342407,79269516,211093100745,149865142477,0x8422e4a8990e,37451,39359628,208373586119,206764546247,6884997,74976898,112791183,2797145807,112759945,152013674701,4683,11353495751,11353495758,0x8402a4b8990e,79176190695687,0x8422a4b8990e,136779,67141,5,79314635233543,104011,0x8422e0a8990e,168921225,117654032073,141872896206,12095628,103503,78157966,0xae9368409907,0xaeb14840990e,6884485,38469,81145667278,3653,16,102480,0x6c22e4a8970c,104896648,150402014926,17,185360490190,48968110287,7933061,0xaeb148409f0e,0xaeb144809f07,18,206831751374,141308334281,111280275,7933573,69189,206764644039,211091558607,172523655,41485442,40436866,48994848461,133707,134731,79208078,146314892,45715593,33355,137926284,106571,45684878,103502,146348167,146348180,6887566,172523660,172591244,104896649,66114,78253708,146313356,33349,144497481934,173115529,79206542,146376841,77455726791,41457806,39360648,141874993358,109152911,109090953,152039364809,102862988,38983,4677,149865142471,172591241,149865142478,81145665735,98891,67672199,78157965,78157959,99915,68720775,37787783,102797961,39360647,141812078798,77387569351,112759948,79206535,79200405,148792449230,79206541,141813127374,77388617927,39358604,149798033607,149798033614,11049095,11049102,141744969934,77320460487,68165,112856713,138975374,138451086,141879187662,32834,146315405,75536519,141880236238,140023950,140023943,83252779207,83353442503,83353442510,112793736,149865141964,38310028,37789319,78157452,78159502,39362183,138452615,116042274508,138452622,140025479,83353444046,83353444039,175149192,137287,138023052,104435848,138025097,138324,141903928014,66629,146313365,11047054,12095623,12095625,146313353,111186056,146313357,144740493,146313351,173148302,22,38310023,45749396,45650055,145266313,146314889,146314887,145266311,135925902,136450190,146314893,136353421,79300238,141236508873,168429710,11047047,136270,211636229833,138023049,138023053,134353031,138023047,70915726,141276352711,48968046793,69342855,175149191,138547854,112755852,137518256327,172624013,173148301,141309909193,211636326092,141276354761,172508186830,172508711118,116674136270,112759943,117747878094,144740494,211636291788,48968112329,112858253,11146388,12194957,44700813,139595405,45749389,38476,11,45684871,136780,71764,146348174,103495,5708,37452,41490574,104009,102473,104012,71751,37964,71758,133196,134732,39918222,36940,38984,72263,72270,136268,44112526,101960,6734,102472,12097671,146315399,146315406,141072526,38985,36949,38990,38485,135244,135253,138451081,102476,100428,32853,145266830,38989,36936,40526,38472,138450572,40519,45750407,135252,138025095,65605,137300,137294,137806,104007,170007182,106569,138549902,67143,19,36942,4686,38478,5198,65614,65623,69198,36935,37959,38471,36937,175149193,146313358,36941,38344841,37447,102988,145266316,45680279,38473,135246,39393417,135764,135758,131662,4679,38477,132686,137926281,133198,134222,39458953,135241,32855,135245,136782,135239,136781,136788,136263,134353036,175214729,44667017,146378889,136775,33863,5703,136386697,133191,137959561,134727,170005134,136269,173047948,173047943,112755847,79201415,173146252,173146247,133197,134877326,34391,112856711,79302279,112856716,109186700,172624014,173115532,168921228,146376844,134733,109152396,137498766,175218825,173150350,79302791,173121676,173121673,136276,134221,12,8,21,40007,20,4172,4167,14,23,7,37449,37961,32844,32839,33868,131148,131143,9,133193,134729,13,101964,106572]
def rt:Tb:=(rC.map (mC true rZ),[],[[]],[2,3,6,7,9,10,11,12,13,14,15,18,19,20,21,22,23,25,26,27,28,29,30,31,34,35,38,39,40,41,42,43,44,45,46,47,52,53,54,55,56,57,58,60,61,62],[0,1,4,5,8,16,17,24,32,33,36,37,48,49,50,51,59,63])
def rC1:=t16 rt.cuts
def rP:=[[0,3,8,4,24,6,57,1,13,12,7,2,16,19,29,39],[26,5,70,254,73,89,11,21,128,159,56,72,129,115,103,97],[66,78,105,322,253,59,9,92,33,164,272,399,41,98,303,71],[323,84,43,40,51,15,220,118,203,225,324,404,257,267,31,50],[55,65,176,261,395,27,81,111,162,166,305,354,442,463,464,114],[200,202,330,335,418,422,436,445,451,454,460,466,470,47,49,527],[196,317,420,421,433,437,441,444,447,449,459,461,493,503,508,509],[516,138,549,550,186,206,285,348,351,419,428,430,431,435,440,446],[452,453,455,457,44,467,475,478,481,483,492,498,512,517,74,520],[521,523,526,528,529,532,140,551,146,567,842,856,273,280,402,10],[426,429,432,434,438,439,36,471,477,479,482,485,488,490,494,495],[448,499,500,501,450,510,511,515,518,531,535,124,525,540,545,548],[566,574,582,645,646,655,663,710,714,726,777,210,844,224,853,864],[242,268,287,396,423,424,427,18,458,465,469,474,476,484,489,491],[496,64,504,505,69,514,519,533,534,536,537,538,443,456,468,117],[137,539,547,568,570,579,599,609,610,612,627,635,637,639,649,652],[657,658,664,665,666,667,670,695,718,719,727]]
def rd4:=mD WD WP 31 54 [0xc3df23c44fd145b3c3bbc727c3c72f0554c3f5123c44f70b4cc354]
def rx4:=t16 rd4
def rd5_0:=mD WD WP 399 5 [0xfd1f2df10284c7df102f174fd146023584df023b8c44c3df12384fd1f3df09df1fd1f40234fd145df12384fd147df023c44fd1f5df02384f25b3fd146b3f0eb3,0xfd148023b854c702f8d584bbc702b8c44c702f05b854c3c7235c44c3bbc71284f0702f053b84fd1f6023584f51023b8c44bbfae023b84c3bbbc23c44c3bc2f05,0x354fd1f7023b86c3f5112384c8bd235c44f8ec602384f0ec6023b84fafcc23584d0c6cc236f8fcc2356c8d3cc2354f90b4b0ab4cc2f136ab4cc3d56f700cc358,0x4f71029fb00c59fb00235f0a4f480f5ec5384fb10c5356fd149b3f120c53b86fb10235f0a4f12023b86f12023f3484fb20c5356f490c5b9354fd1f8a027f910c,0x53584f1c0c53b854f910235f0a4f72f1c02354fb3023b86f1c0235f344d0bdc53584bdb6f5ec536c8bdc5356bdb4c5b9354fd14abd0c5584fd14bbd037c8bd23,389284]
def rd5_1:=mD WD WP 308 40 [0xbdab42f1354bdf72b4236bdab43d56faf0c53584c6f2db0f14fd14cb0f14f2db0b3d0c60c537f8f0c5356d3f2db0c8d30c5354f710c53584fb4b3f2dc53b87fd,0x1f90237f2d235f346fd14dc60236f5fc6023b84f2d23b85f0a4fd14eafd1fa0354b5ab40d56f00b3fd1fbb40236fd0d8b3ab42f13f926f93ab42f136d1ab43d5,0x6f70ab4036fd1fcb4027f94b3f70afd1fd07fd14fd2f042384d2b2f26f04234b5d2b0d20f2ff267d20f60f527fd1feb70f607fd1fffb502354f731b43f746bb1,0x23fd1504fd151f9510d484fd152ce02354bbf96ce02341b40f183d54d1c813d554f0ffb603f176f270fb723841ceb010fb72db6d6fb802db54f53d6102db4fb,0x910f4a384bbf27b0bb10f4adb6f53b3f5310f757]
def rd5:=(rd5_0++rd5_1)
def rx5:=t16 rd5
def rd6_0:=mD WD WP 413 13 [0xd9c7df10284f15b3df02358c44df1b602384df1023b8b1dffd200023b1f20df1b0df10fd2017fd143df107fd147b3fd202b3df02f016df0238c44df1b402384f,0xd15310235b1fd1531023b1fd1540235c44f25c7023584f15c70f016c702f767fd1480237f0ec7b3bbc70258c44c702f05584c7023b85c44cac710584c2c71027,0xbbc71b602b1c7102f1754bbc7102b884f22c7105b1dac71027c3c71236f07b602f013b1b7f07b6026f0702f0535b1f07023b8c44fd2031023584d1f0719fd204,0x109fba1b402354fba1023b8b1bbf611023b84bcb60baf01384bc2fd10235b1f5102358c44bc023f8d584bbfae0236bbbc023b8c44bc23f74584bc02f053b854f,0xae027c3bc235c441b602fd155384f511b6026c8f61102354f511023b884c3bbbc123b1fd20510235b1f25bdb010fd103fd1562354f21b60baf0138410fd20623,0x54f120c023584]
def rd6_1:=mD WD WP 371 54 [0xf1202358c441fb2023584f911b0bd0f049b5bdb7026fd1570236bdb4235c44c8bd123584c6f2db0b3c6b60238c44c6b40235b1f0ec6023584c6023b8c44d0c61,0x2384f8f10235b1c8d3102354a0f26f047f8ea023584c8a0235c44f0efd157023584f0ea023b8541f7102358410f542b93541fb4023584f62cc9f140b3f77b3c,0x6b6cc23b1c6b4cc2356c60cc23b8b1f97cc235b1f980b3d3b6b0d3b4b0d3b4cc2354d30cc2b97f08d30cc26d30cc23b8b1fd1580cc23584b5bdb0d0ab0c8b3ab,0x4cc235d84d6ab4cc2354ab4cc2b96f08ab4cc26fbb0cc23584f90b3f0fab0fd207a09a0cc2f136a0cc3d56af23cc236a0fd2089bdf8b0c57afb0027f480c57f4,0x802358f0a4f120cc23584bdf120c57b3f1202358f0a4afb1023584]
def rd6_2:=mD WD WP 353 60 [0xfd149a023584af12023b8b1afb20235b1f490c57f49a02b9354f08f49a026f1c0cc23584bdf1c0c57bdf1c0235f0a4f1cfb3023584f1c0c57f1c0235f0a4f91a,0x23584af1c0235d84d6af1c02354af1c023b8b1f78bd023584bdfd2090c57bdfbc9f78bd0b0f78bd9bdb2b0b5bd0b0b5bd9bdb6b0bdb4b0bd0f5eb0bd0c5b97b,0xd0c53b86bdb62358f0a4bdb4235b1f5fbd023584bd023b85f0a4d0bda23584c8b3bdab4235d84d6bdab42354bdab42b96f08bdab426afd20a023584f0fbda9bd,0xa02f136fd20ba0236bdf72b0bda03d56fd20ca0236bdaf239a0235fd20db1bd0235f34b1fd159a025b1f48c60c537f62b0f14c6b3f14b0f77b3c6b60c536c6b4,0xc5356c60f5ec53b1c60c53b86f49d30c5356f97b0f14d3b3f98b0d3b6b3]
def rd6_3:=mD WD WP 401 109 [0xd3b40c5354d30c5b97d30c53b86fd159a0c5584fd20ea037d0a0c59ab60f5ec53b1c8a0c535b1ab40c5b9354fd14aa0c5584fd14ba037f140c53b87fd20fa026,0xfafa0237f6202358f0a4f62a2358f064c6f2da23584f140235f34b1f14afd14c235b1f14f2da9b3f770235f0a4c6b602386c6b40235b1f5fc6023584c6023b8f,0xa4d0c6a02384fd210a0235b1c60f549c6a023b8f064c6023b8f3484fd14da0235b1c8a0235f0a4f5ffb3023584f5fa023b854f14023b85f0a4d30f5423584fd,0x211a026f8fa0237d30235f34b1d3f2da235b1fd212a09d30fbd9c8d3a02354d3023b85f344b5a0d7584fd14ea037b5ab402b954b5a0d5584f71b60237d0f71b0,0xab3b3d0fd213b3a0f542b9354f08a0f5426ab40f182384f00ab402b954a0f182384afb402356c8a023b8b1f90ab402354fd15ab3f0fb3]
def rd6_4:=mD WD WP 335 61 [0xab402f1354af72b40236d1ab42b96ab40b93d5b1ab407ab40fd15b236ab40f237fd214a023584fbba023b854f0ffd0d8023584ab3b3f0ffd215b3a02f13f926f,0x93a02f136a0fd216236fd217a09fbea026a03f3ed57d1a037f70a036fd2180f2329f94a09f940f239f9409a0235fd2196fd21aa0235b1f2da23b86fd15c0b0a0,0x2db7fd15c0236a02db71b2f26f04235410f2ff26710f607b7b60f999f200f0423584d2b60f0423b1d20fbf9d20f26f042354f20d20f042384fd15db3d2b2b0d2,0xb29b5d20b0b5d29d20f2fb0d20f26f04234f3fb2f0423584b7b2f26f042354b5b7b0b70f2ff267b70fbf9f3f0f26f047fd21bb3f3f0f5223584b7f79f20023b1,0xf200f52235b1f790f049b7f79b6023b1d2b60f527d2b0f20fd001f20ad207]
def rd6_5:=mD WD WP 418 27 [0xfd14fb7d202384fd142b3b5ad202b1fd21c02356f10b7b402354b5b7b402b9b1d1b5b702584b7b60f602354b70f60f527b70f607c8b7b602384d0b7ce02354c8,0xb7ce02384fd109b60235b1d0fd109b0b3d0b7b402354b7b40f182384f00b7b402b954b70f182384d1b7b42b9354fb502b93584d1fb5027b3fd21db3b702db7bb,0x1f3d026bb1fd15e0236bbb5f33102b1fd15f1b402354bbf9a1b40234bbcbb4023c44cbb402f05354bbf0ecb02384caf0e1035b1fd21e10271fd21fb0c21023b8,0xc44fd1601023b854bb1ce023c441ce02f05354bbf8e102384bb1fd2209fc01b69c8102f053541b4023f8db11b42f053f74b11b427fc11b42f0536f731b4071fc,0x2b40261fc2023b8b1fd2211023584bbf0e1023b8410235fd1504fd2221023584c3bb1023c44f73103f74584fc1f731036fc0102f053b84c3102f05354fd22310,0x3f17b1fd16110d73584fd224107]
def rd6_6:=mD WD WP 412 24 [0xb5c210d7584c210fc3d73b1fd2251035b1f3510d79f7ab0fc410d77caf7a037c210f9b9c2f7a027c2fd226b0c210fd2277f35f10102354d1f35123584f3510f9,0xb7fd1621026c8f10102354fd1631b491b2b4f237fd228103584102db7fd229102b95410fd22a2384f9510d426fd1640d423610fd22b9d610d4f63234fc510d42,0x384d6b510d42b94b51b403d55410fd22c2384b5fc5102b954fd151b5f9510584bb102fd165b1d1fd16212356dab510d56c3b512b954bbfd1661b602841b60f99,0xba234bb1b60f9961f9cce02354d01ce0ba234bbd01ce06c31ceba2384c3bb1ce710f1871ce0ba3d841ce03d554fd167b6023584f55b60ba23b1bbf55b607f96c,0xe02354d0fd152023584bbd0f96023b1d0fd1670235b1d0f550ba23b1bbd0f5507d0fd22d191f9cb402354d01b40ba234bbd01b406fd16810ba384fd22e1b4027,0x1b4023fd22f54fd230102584]
def rd6_7:=mD WD WP 406 24 [0xd1c8123584fd2311b4023541dd0fd15b7d61b40f182341b40f182b9b1f001b403d554d6f0010f1823410f1823d84d610f18234c3bb1b42384c81b403d554c8fd,0x2321023b1d1c812b96c810b93d5b1c810710fd2332384f15fd15a1b40354f15f0fb01b42f133f92b11b427f931b42f1336d11b43d5b1da1b409c3bb1023f064f,0xd16910fd16a23841023fd16bb1f0f103f1754fd2340291023f17fd16b4f15f0ffb603584f0f10ba3b84c310ba3d84f270ba23b88410ba2db6c3f270ba23b1c31,0xfb77c310ba2dbb1f0ffd2350235b11fd10eb402354d1f4b0235d84102db6d6102db541f640fc3fd16c384fb91023b8b1bbf27b0bb102db6c3fb91023b1c3bbf,0x7b9c3bbf279c3bb10f4a6c3bb102dbb1b3f35103d556fd2361036f4b03d57f22f4b037daf4b029103f65d56da1023f65b1fd16d023f655b1f4b02fd16e6f4b02,0x3f657102fd16e7da103d5b84]
def rd6_8:=mD WD WP 115 68 [0xc3103d554dafd237023584fd2380f239fb802dbb86f53102dbb8b1f7b0f7535b1f7b02f9d7f7b02db7f270f4a37f270f759f2702f9d7f2702db710f4af9d710f,0x4adb3710f4adb610f759c3f5310236c3f53102dbb1fb802db5b1fd239b3f53102db6]
def rd6:=(((rd6_0++rd6_1)++(rd6_2++rd6_3))++((rd6_4++rd6_5)++(rd6_6++(rd6_7++rd6_8))))
def rx6:=t16 rd6
def rd7_0:=mD WD WP 376 71 [0xfd16f1023584c71023fd23ab1c7df10235b1c7df1023c9df10235b1df1023b1fd23b102356fd154b3c702f017c702358c44c71b202584d9c719c71b60236c71b,0x49c710c12b1f15c7107c7102cf6bbc71026c7102b96f56c71026c71023b86fd16ff071023b1fadb0fd170f07b3fd170b0fd23cb3f0702f017b7f07027f070235,0x8c44f071b2023584b5f0719f071b49f07102b96f071023b8c9fba10235b1fd23db3f611023f036bbf611023b1f611023b854bcb202f013584b5bcb0bcb6b0f15,0xbc07bc0ba9bc02f767b7bcb6027bbbc02358c44bc02f053584bc023b85c44cabc103584c2bc1027bbb5bc102b1bc1b60ba23c9bbbc1b606c8bc10235c9102fd2,0x3e6bc102f5c7bc19f0dbc127fd23f109bc10f9e9bc1023f1754102fd1553584f2abc127]
def rd7_1:=mD WD WP 340 42 [0xf511023584bbbc1023b8b11023fd2405c9d1bc1236f22bc107dabc1027fd241b010235fd242b1c3bc1235b1c60c09cb0f479bbcb0c023b1ca10c035b1c210c02,0x710f472f03b1b510f4726bb1b60c023b1fd24310f4735c9fd24410f472710fd2457bd02f017f25a027f25cbb0fd2461b0f2510fd1039b3f2510fd1562354f251,0xb2023584f15f25106f2510ba7fd24710271fd248b0f21b602f017fd24910261b60baf013b1102f76fd10235b11027fd24a102f767f481026bd1f12b0b3f491b0,0x1f1cb0bdb7b0bd02358c44bd1b223584b5bd109b5bd17bd1b69bd1b49f441b407f48c61027f62b0f14c6b3f14b0f77b3c602358c44c61b602384c61b40235b1c,0x61023b8c9f9710235b1f98b3d31b402354d3102b96]
def rd7_2:=mD WD WP 367 8 [0xd31023b854a0f0423584b7ab2026b5b7a9b7ab69ab602358c44ab40235c9f0ea023584a023b85c4410fbd23584d0a10910f547c8a109a1b402b935410235f348,0x4c60cc235b1d3b3a0cc2dc7b5a0cc26b5a9ab6b0ab4b0a0cc2358f064a0cc2fd24b3584f8ca0cc26a0cc2358fd24c4a0cc2358d84d6a0cc23584a0cc2b96f08a,0xcc26a0cc23b8b1bda02fd24d3b1bdaf8b026f48a9bdaf12b0b3f49ab0bda02358fd24e4bdaf1c023584b3bd02c57bd09bd02358f0a4bda02dc3584bdab226b5,0xbda09b5bda7bdab69bdab49bda02358f064bda02358d84d6bda023584bda02b96f08bda026bda023b8b1afbc023b1f78ab0c60c57d3b3afbcb3f78ab0ab2b0b5,2869606064]
def rd7_3:=mD WD WP 389 38 [0xab40c53584a0f5e9a0c5b97a0c53b86f44ab4036f44a0358f064f48c6a023584f62b0f14c6b3f14b0af77b0c602358f0a4c6ab602384c6ab40235b1c6a02358f,0x64c6a023b884ab602358f0a4ab40235c9f5fa023584a023b85f0a4f49d3a023584f97b0f14d3b3f98b0d3ab6b0d3ab49d3ab402354d3a02b96f08d3a026d3a0,0x23b8584d3a023b854fd158a023584afd24fb0ab20d77ab0b5ab2027add0236f10ab0b5a0d423b1b5ab40235b1b5a02b9b1a0fbd236ace09ab602358fc64d0ab6,0x23584d0a9ab602358f064a0f5423584f00ab409f00a9c8ab4b0c8a9ab40235d84d6ab402354ab402b93584ab402b9354f08ab4026ab4023b8584fbba023b1a0,0x2f667a023b85f064f90a023584f0fb3a02f136]
def rd7_4:=mD WD WP 324 23 [0xaf72023584af67b0a02b93f3e6d1a02b93b1d1a026a0b93d56a09a0f23237a023b85f34b1a0236f14a023b85b1aceb0a023b85f9fc9c3a023b85c9c3a023b11f,0xd250b0fd2511b0fd252b31b4023fd1715410fd25323584cb0f0491b2b31b29b51b010f26f04235410f5223584b7f21b609f32b7b0d20f047d20f0423b1b7b20f,0x42356b7b29b5b70b0b5b79b7b60b0b70f2f9b70fbf9b70f26f042354b7f16f3f023584b7f20b0b7f209b7f79f3fb0b7f799b7f3fb2b0b7f3fb27b7f3fb609b7,0xd2b6023c9b7f20d29b7fd15db0b7d2b29b5b7d29b7b20d735b1b5b7b2026b7dd0236f10b7b0b7b2b4b0b5b70d423c9b5b7b40235b1b5b702b9b1b7b60f52236b,0x7b0b7f20b609b7ceb0b7ce9]
def rd7_5:=mD WD WP 396 101 [0xd0b7b6023584d0b79b7b6b4b0b7ddb0f00b7b0f00b79b7ceb4b0c8b7b0c8b79b7b402b9354b702b93f3e584d1b702b93b1d1b7026b7ce023b86c3b7023b11f3d,0xb01fd15eb0b5f331b0bbf331023c9fd25410235b11fd255b0fd1721b4b0fd25619fd15fb3f9a1b402354bbf9a102384cbb40235c44f0ecb023584bbcb0238c44,0xcb02f053584c2cb1023b1bbb5cb102b1bbcb1b4023b1cb1b402b9354dacb102384caf281035b1c2f281027f10f28102354bbb5f28102584bbf281b6023c9ca10,0x358c44c21029fd1601023584f0e1b2b01b2023b85c44102f05f035841023fd25761023fd2586d9f0e10236fd259b010fd25a9b5102f0561ce0235c44f8e10235,0x84bb1b60238c441b602f053584c810235c441b402cf7bb1b40261b402f05354f0e1023fd25b584f0e1fc2023b1b3f0e102cf7]
def rd7_6:=mD WD WP 391 74 [0xbbf0e1023584f0e1023b8541f6402358c441023f8d584bb1023b8c44102f053f745841027fc1102f0536f73107fc01029102f053b854c310235c44102f403b86,0xb5102f6a5841b60badc3b11fd1730dc35b110dc3f1754f2a10dc35841b202f4e6beb510d423b1d6f241b40354fd1611b2023584f1610d76caf16107c2f161027,0xca10f026c210f0227de10d76deca107dec21027b51b202d7b1b51b206b510d7361f1eb0c21b2b0c2191ddb0f101b01b20d7f0361b20fc3d7361b2071b6b0cab5,0x1b206ca1dd036ca10358fc74caf10103584ca1b49ca10358f064b51b202f6b584b51b202f7cc9b51b20d42b1b51f1e025b1b5c21b29b5c217b51dd9b5f1019b5,0x1b29b5102b96f3a1b2026c21f1e023b11f1e0fd25c35b1f3a1f1e0261fd25d0236fd25e1b0]
def rd7_7:=mD WD WP 393 105 [0xc21dd023584c2102358fc74c2f101023584fd25fc2b0c21fd2609c2fd26119fd174c2b0fd174b0c2102358fd2624c21fd175023584b3c21b4b0c2102358f064c,0x21023b884d11b2235b11b20f9b7f001b2026f351b20236f101dd02354d11dd235841dd0f9b7fd1761dd07f001dd026f351dd0236f35191dd02f0361dd0235d84,0xd61dd02354f7ab2023584f10fd263b0f10f7ab01fd264b0f10102f036f10102b9354f08f101026f101023b8b1fc41b202584fc419c81b202371b2b40235d84f0,0x81b2b402354fd1631023584f0f1b2b010fd26571fd266091b203d561b20f232361b2910235fd267b1fd26810235b1c31b291b402b9f0354102f66f03584f5710,0x2b97d1102610b9f03d56fd269102b96fc8b40236fc802358f064fd26a1023fd112584b51026d9f0010261f6f0d42361f6f0d423c9]
def rd7_8:=mD WD WP 425 14 [0xbbb51f6f02584f8c10d423c9f7d1023f7cb1f7d10d4235b1f7d10d423c9bbb5f7d1025b1b510d42f6b3c9b3fd17710d4261023f7c8fa04fc91023f7c8410f639,0xb5102b96b510d42cfb1bbb510d42b110d4238fa04fc910d4238410d4f637b51f1e0d42b1d6b510d423b1b510d42b9c9f56b510d42b1b5fd1640235b1b5102b95,0xfa04b51f2323584b5102f666d6b510f632354b510f632b9c9bbb51b60284d6b51b402354b51b402b9b1b51b402b9c9fd26b102358410fd26c9b5102b95d84b51,0x2f13584b5fc510236b3b51f67b0d6b5102b954b5102f40584b5f951026b51f649b5102f7e6bbb5102b8b1d1b510235b1d1b517b5103d56b512b9f3e6d1b5102,0x6d1b512b96b510b9d56f22b510b96dab51027dab5102b1b5102b9b854b5fd26d102584b51fca910235fd165b1c3b51235b1fd1661b609f211b60ba23c9bbf211,0xb606bb1b60f1a6]
def rd7_9:=mD WD WP 423 15 [0x1b60f45235841b60f992354f321b60ba2384bbf321b606bbf3a1b602c9fd26e10235b110fd26f9f3a102b96d01ce023541ceb60ba2384bb1ceb606c31ce235c9,0xfd270109c81ce023b11ce0ba71ce0235d84d61ce02354bb1ce023841ce02b9354f081ce026bb1b60238fc64f55b60235841f9cb3d01b60ba23c9bbd01b606d0f,0x960235c9d0f551b0d0f559d01f9cb0b3d010ba23b1bbd01071b6b40ba7bb1b6b406bb1b60238f0641b60ba38d84fd168102358410fd27191023fd2726fd17810,0x236d11b691b603d56da1b6023b11fd2730235b1fd2741b4b0fd275b3fcb1023fa1b1c8fcb1023b11b40fd2767fd1791b402b9354fd277b4023584d6fd17a1b40,0x354fd1761b403584f351b40271dd02fa1b1c81dd02361ddb40235d84f081ddb402354fd278b40235841b402b9fa154fd279b4023584fd17bf0010261b40f1823,0xb1d6f001b402354]
def rd7_10:=mD WD WP 433 22 [0xf001b402b9354f001b402b9c9fd27a1023584f001023fd27bb1f0010f1823b110f18235b110f1823b1f0010235d84d6f00102354f00102cf584bbf001026f001,0x2b96f56f0010261ceb40ba23b1bb1ceb4061fd116b40235c9d6c81b402354c81b402b9b1c8fd27c1023584c81fd1169b3c810235d84d6c8102354c8102b9358,0x4c8102b9354f08c81026102fd27d3584fd27e10271b42f5c7f0d1b427fd17c1b402354fd17db402358410fd27f91fd17e091b4023f1754f151b4035d84102fd2,0x803584fd2811027f2a1b49fd17f1b4023541b40ba35d841b402f133541b40fa226fccb402358410fd28291fd283091b4023f7e54bb1b4023b884f221b4035c9d,0xa1b4027f571b402b9354d11b471b40b93d5b11b407f221b40b936da1b4027fd180b4023584fcc02358f0641f64b01023fd284584bb1023b8f064fd28510f6635,0x84fd2861029102f663b854]
def rd7_11:=mD WD WP 399 34 [0xfd287102f5c3584102fd28861fd289027fd16910f9e910fd16af9e23c9fd28a10235b1fd181b3103f175d84fd28b1023f1754fd28cb31fd17eb01023f17fd28d,0xb1fd1811023f17b1f15f0f103584102fd28e71fd28f027f0f10ba710ba3b8d841ce0ba23b88410ba23b8f9fc9c310ba23b8c9c310ba23c9f0ffb60235b1f0f1f,0xd10eb0b3f0f1023b854102b93f3e5d84d1102b93b1d11026102f133f925841027f93102f1336c310235d84fbe1f67023584fbe19fd2901f67b01f6702b935410,0xfa22fd2913584fd18210fa226fd182107d1d6102354c3b3fd292102358410f403fd2936f68102f406da102f403b11f640fd16c35b1fd2941027fd2951023f7e6,0xfd2961023b1103f7efd2976bbfd1831023b8b1fcdbbb0bb1ce9bb1023b8f9fc9c3bb1023b8c9c3bb1023c9f68bb102b8b1fd298102b935b1f22fce106dafce10,0x27f571023f3eb1f57f22103b1f57da1027]
def rd7_12:=mD WD WP 296 74 [0xf57102b93b854f35102b935841dd03d5b1f221dd036da1dd027103f3ed5b1f22103f3e6da1029f4b02b93b1102b93f656d1103d5b1d1f221036d1da1027d1fd1,0x6d9d1f4bb0d11023f656b310f403d56da10b99da10710b93d5b854109f68102b9584da102b93b84fd299da1023584dafd29ab0fd178dab0da10fd29b7da1fd18,0x407b3fcd102b93b854c3102b93c9f68102b9b8b1fd29c0f232358410f2323b854f08c31023b11fca0fd29d3584102fd29e3b86f27027102db9102db6c3f7b023,0x6c3f27b0c310f4a7c310f757c3102f9d6c3102db36c3102dbb1102db36102db61fd29f0237]
def rd7:=(((rd7_0++(rd7_1++rd7_2))++(rd7_3++(rd7_4++rd7_5)))++((rd7_6++(rd7_7++rd7_8))++((rd7_9++rd7_10)++(rd7_11++rd7_12))))
def rx7:=t16 rd7
def rd8_0:=mD WD WP 316 56 [0xc71023584f07b3f61b3bc02f017b7bc027bc02358c44bc1bf023584f24bc19bc1b29bc1023f03b1d9bc1023b1b5b3bc1b69bc1b49bc10c17f15bc107bc10ba7b,0xc102cf6bbbc1026bc102b96f56bc1026bc1023b8b1a0c023b1cbb31b2b310c023f03b1d910c023b1b5b31b6b010f47710c02cf7bb10c026a02f016cbb3f25102,0x71b202f017b51b01b6b0f1510710ba9102f767bd1027f44107c61029d3b3b7ab0b7a026a02358c44a1b2023584b5a19a1b69a1b49a102b96a1023b8b1a0cc23b,0x1bda09a02c57a09f44a09b7029c6ab3a02358f0a4d3a023584a02dc7]
def rd8_1:=mD WD WP 345 117 [0xbea023584ab2b0b5ab0ab6b0ab4b0a02358f064a02358d84d6a023584a02b97f08a027a023b86f8410236ab01fd2a0b31023fd1716fd1851b4023610f047b7cb,0x9b71b2b0b5b719b71b69b70f047b7f3f09b7023fd2a1b1b7d202356b7d2023b1b7b202356b5b7b0b7b6b0b7b4b0b702b97b7023b86f3310236fd172b3f9ab3c,0xb02358c44cb1b2023584b5cb19cb1b49bbcb1023c9cb102b935b1f281b2026f281023f03b1d9f281023b1b5b3f281b69f28102cf6bbf2810261b202358c44102,0x3f036d910236b5b31b6b01b40235c9f0e1023584102cf358c44bb1027102f0535841023b85c44fd2a210235841bf0dc71bfb40271b202dc6b51b0]
def rd8_2:=mD WD WP 379 33 [0x1b602dc3584f1510710ba9102f6a7102f4e7be1b2027beb519be1b6910235fd2a34f241b4023584d6f24106f161b20271b20f027de1b2071b202d761b2071b0f,0xd2a41b2029ca1b206ca19b51b2029b51b202b1b5102361f1eb2b01f1e9c21b2b0c2191ddb2b01dd91b202358fc74f101b2023584f10191b202f0361b2b602361,0xb2b491b202358f0641b202358d84d61b20235841b202b96f081b20261b2023b8b1f85023b11b4023f0371023f0358f064102b9f03584fd2a5102354fc8023584,0x1b2b31023fd1126d9b51026d91b40236d9102358f064b51f6f023584f8cb519b5f7db0b5102f6b6fd177b51026b51023f7cc9b510d4235b1b510d423c9b51023,0x58fa04fc9b51023584b510f637b51b607]
def rd8_3:=mD WD WP 380 43 [0xb51b4023584b5102358f064b5102358d84d6b51023584b5102cfb1bbb51026b5102b936b5102b9b1f08b510236f56b5102b1b51023b86f211b6023b11b60f1a7,0xf321b6071b602f6e61f1eb6026f3a1b0f3a191ceb6b01ce91b602358fc64d01b6023584d0191b6b4b01b602358f0641b60ba23841b602358d84d61b6023584bb,0x1b6023c91b602b935b1f081b6026fcb1b49fd179b31fd2a6b0fd17a1b01ddb01b4023fa1b1fd17b1b4023b1f00b3f00191ceb4b0c81b0c8191b40c19f151b407,0x1b40ba71b40235d84d61b4023541b402cf3584bb1b40261b402b961b402b9354f081b4026f561b40235841b4023b8b1102cf358f064bb1027102f6635841023b,0x85f064102f5c3584f0d1027fd17cb3fd130b01fa7b3]
def rd8_4:=mD WD WP 335 105 [0xfd1311023584fd17db010f9eb01fd1730910235fd2a741023f175841023f1754f1510358d84f2a1023584fd17fb310ba358d8410ba23b884f0f10235b1102b93,0x5d84102f1335841023b85d8410fd2a8235841f670910fa29d6102b9354d61023b8b1102f403584fcc0271f64b31023f7e6bb1023b8b1fce102b935b1f57b31dd,0xb0102b93f3eb1d1102b93b1d1102610b93d56109f2210b937f22107102f40b99da1027da1026102b93b86102b93b854fd2a9023584fd2aa1b310f239102b97f0,0x81023b854fd1800235841fcab3fd1831023b86fcdb31ceb01023b85f9fc9c31023b85c9c31023b1102f403b86f681027f681023b1]
def rd8:=((rd8_0++rd8_1)++(rd8_2++(rd8_3++rd8_4)))
def rx8:=t16 rd8
def rd9:=mD WD WP 195 14 [0xbc102358410c09f09109102f017a1027ab01023f2b7fd18510236b7b3b7b0cb1b3f28b3102358c441bf023584102dc7be1027f24b31b2b01023f036d910236b5,0xb31b6b01b4b0102358f06410c1235841023f116f1510236f0cb310ba910fd2ab9102358d84fd2ac1023584d6b3102cf7bb1027102b97102358fd2ad4f0810235,0x84f56b31023b86]
def rx9:=t16 rd9
def rd10:=mD WD WP 7 7 [16921988]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem rL:Lw true R6 rT 11:=by
 have z:∀ s∈rZ,SP true R6 rT s:=zS 33 rB s0B s0L (zS 32 rB s0B s0L (zS 37 rB s1B s1L (zS 50 rB s2B s2L (zS 0 rB s3B s3L (zS 24 rB s1B s1L (zS 0 rB s3B s3L (zE 1 5 rB s14B s14L (zE 0 4 rB s18B s18L (zE 0 5 rB s21B s21L (zS 16 rB s0B s0L (zS 0 rB s23B s23L (zE 0 1 rB s21B s21L (zE 4 5 rB s26B s26L (zE 1 4 rB s29B s29L (zS 8 rB s30B s30L (zS 17 rB s15B s15L (zS 49 rB s2B s2L (zS 33 rB s2B s2L (zE 1 2 rB s31B s31L (zS 16 rB s32B s32L (zE 0 2 rB s35B s35L (zE 1 3 rB s36B s36L (zE 2 4 rB s39B s39L (zN))))))))))))))))))))))))
 have tp:TP true R6 rT rt:=mTP2 z
 have c:=mDC2 rB tp 418 262143 46 18 262144 (oL [0x40001000040001,281476050456576,4398063288384,0x40001000040001,281476050456576,4398063288384,0x40001000040001,281476050456576,4398063288384,0x40001000040001,281476050456576,4398063288384,0x40001000040001,1073745920]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffffff]) [4,8,64,128,512,1024,2048,4096,8192,16384,32768,262144,524288,1048576,2097152,4194304,8388608,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648,17179869184,34359738368,274877906944,549755813888,1099511627776,2199023255552,4398046511104,8796093022208,17592186044416,35184372088832,70368744177664,0x800000000000,4503599627370496,9007199254740992,0x40000000000000,0x80000000000000,72057594037927936,0x200000000000000,0x400000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000] [1,2,16,32,256,65536,131072,16777216,4294967296,8589934592,68719476736,137438953472,281474976710656,562949953421312,0x4000000000000,0x8000000000000,0x800000000000000,0x8000000000000000] rC1
 have l4:=lSF2 rd4 0 [] (dH rP 0 0 []) c (LN0 true rT 3)
 have n4:6=rd4.length:=by decide +kernel
 have l5_0:=lSF2 rd5_0 6 rx4 (dH rP 34 70 [0xf19f190f3ef3e700b000f27f28f19f27f28f2713f1af1af27f28b61f1a55f990f99a2a]) c l4 n4
 have l5_1:=lSF2 rd5_1 6 rx4 (dH rP 25 38 [0xaa5e3cbcbf64cb553bb99bbe0f9930a30bb1e3]) c l4 n4
 have l5:=(LNa l5_0 l5_1)
 have n5:121=rd5.length:=by decide +kernel
 have l6_0:=lSF2 rd6_0 121 rx5 (dH rP 271 92 [0xf1977f3e08f27f280e07007f28fd00ef1a700da0b00e270707b0b1b100f9a07fd00efd1a9f6507b0b1b1b00f9b0f3f70e4f6500f66fd01100f400b00e27fd011,0x7070e13080e180f9c0e2f3fb2b1070b1b10b10e2b20e9b1b10e7fd01400bcfd0160e1f408f67f290e3fd0170e0f6808f28f41f42f29f6807080e27001b2b1b1,0xf3e88b1b18e1081f29f1b07080e2700f1a5f42f1b80013f2a171e43f2a1e07170e1717e1117708f69f6af67f6937f69f43f6af29f43f2b0e171771717f41f68f,0x2a1f1141fd019fd019771e3411fd019771e75f42115151b611b61f2bf111177f6af2cf2cf1bf2b00a382b2b51f0a]) c l5 n5
 have l6_1:=lSF2 rd6_1 121 rx5 (dH rP 209 105 [0x80ab100558a5e0f1c5ae0fd01caf1c5e4cb55cbcb5f64cb5f4452b2f2d2255b3f2db3b3fd01eb3b2b275f030fd02080f44f1ca585f2d7075e105500b25cdcb5c,0xb5e2b2025e0005f2e5e0fd0225b3050e4fd0230e350e4bbf6b0e15f1d0e15fd025005fd02600b4d800f2e0f1d0f45f46b2bbbbf6bf1ef6b00500f4500a00f46d,0x100f470f1e20fd02a0e0a0050e0d7f48f9d5e0200525f48f2f2f9dd705e002505220055f1ff30552f4922fd1ce2f12f13d1f1ff12]) c l5 n5
 have l6_2:=lSF2 rd6_2 121 rx5 (dH rP 388 28 [0xf30fd1cef9ef130f20005a005f205af4aa2f4afd02da05e20a50a05aa00f1ff9f5e1ae0fd02ef21a0500f22f2255aaf9ff6caafd02dfd030fd1d85ad7f21fa0,0x5f235a550a5505e0a05505b25af23af045b2f235500b2b2aab2af045050e1b20e0200b12d900b40b20e22d900505e0b200525f4bfa12e0505e0a005f6d5ae0f4,0xca522f2f5b2fa12f6e0e0f4a00f4cafd1e05f1ffd1cef215f04fd034fd03555055005f4d5ae0fd01ca05f12f13d75fd0360f4bf6df4d0aaf6ff4e3af6bf4cfd0,0x1cfa2ae10aaf6f3fd1d8f4e20a0fa2a0aa0a0f9ed1fa00e5f055e3b205500b15f70cb55b1cb5b2b1d9fd1e60b25fd1e7f715fa3220e1b2b2b3b3bfb355b2e10e,0xb2b2b3b2e40b25265e0b2005f725e1f2fb2202b2b3b255b3b2220b2b20b2b3b2b3b3b22b3b20b2b255b3fd03ab2b2b3b3006b322ca0050e0b20e2fa40e1f645,0xe1f04f4fb2005020e2b30e55050]) c l5 n5
 have l6_3:=lSF2 rd6_3 121 rx5 (dH rP 279 98 [0xe134005b2005f31f4a0e2bf005bf0e0b20040e0bfbf0340e155bffd03cb2b24400bfbf0e130e450b10b200b2030e0b20e050e0b200f730f4bf72f2ffa123d96,0xf740f6df31f4af4c32f0440030e2f6e020e0b2003030e0b20fd03d0e0b20e1fa500b20e65f75f705fd03e5cbe0fd1e6f5000b25fd1e7d1f50f715e4cbfa35e0c,0xbcb5f64f6455b2b20e0b2b2b3b2b25f76552b2f77b202255b3f77b3b300fd01eb3b2b20f2ef725fd03fb3e0d70f760f4da5d75f77f780020e95f79fa400cbf4f,0xd70f1df310e050e3300fa650e250f069f320e020bc0260e5f320605505f73d70055d7e09fa70e69f74003f454fa8fd1fa0]) c l5 n5
 have l6_4:=lSF2 rd6_4 121 rx5 (dH rP 288 12 [0xf46f6f49430099fd1fbf3349e0b2f4e4f6bf6bf342fd02af34f1efa2334f7a009fa79e0f3249e0f7bf510d1b340afd1faad700fd1faaad7d7ae0d7aa0fd1fbbb,0x20bb0f332302d90e3fd02a220bb0200f3430040fd03dfd03d0e2bf0fd03d0bf0bf0a0ad70f51a0e1f51ad7ac5d100fa5f505f785fd043fd044fd0435e105505f,0xa95fd0445fd043fa9fa90e8b700a33fd020f0ab51e3b511f0ab6b5b6b5b5f033f03b6b6d4b5d4faa223c000a3c000d400a0b030e3f7c0b9d40e0c00e0b90e03b,0xe3c00c0f3500bc0e2c00f520f53f53f03f5343e2f7cf353e2f52fd04b0a30f7ca3f033f35fd020f523e14300300b5300b5d4b93030b0b000f7d0b503b90b52,2246801640629]) c l5 n5
 have l6_5:=lSF2 rd6_5 121 rx5 (dH rP 205 103 [0x200faab10e0b90e020e530bb9fd04df7d0b5fd04db5f03b5e0c6f03fd04db5fabb5b5f03f030b500fd04f0e0fd04ffd04fb5b5fd050fd05030e3b0bba0af0b0a,0xf54a00aa0c650c6b6c6b6f0bf0bc6fd052b6fd053b6e1c6f0bf0bb60e6b70e0720e170700b173f531413d770e0b023b51b51003133f6bbbe0f5511f6bbb1e1,0x1e0aa34f553310b3fd20a115b61e3b611fd20a0fd20a1f2b7bb7f5520701b3b30f11b61b614d62200b7400880e0708070e150]) c l5 n5
 have l6_6:=lSF2 rd6_6 121 rx5 (dH rP 189 17 [0x7080e150e0b20080088119330a30708008080e180e77070e21b0106f560e170e0101b0100b0bb9fd055f32001100f56b7b7101b71e0c61e0b7110081e481e3,0x88b711811717b5e01fd056fd057110e0b0991b51e29119e0191998b6839899b5911717f0ab51e3b511f0ad70d70fd20c7fd056b50fd0580b517331e0b01e0bab,0x51ba11baba07fd011]) c l5 n5
 have l6_7:=lSF2 rd6_7 121 rx5 (dH rP 290 76 [0x3a1b01e1f579f57fa7001b00e1b00e09b0b01181f242fd05af24038993899b0e011b01b01b0b09b0440fd1fbbbfd05bccbb0011bbfd05b1e0f33aa8308af34a8,0xe0f2428215f495e3f4988f494f580022ba48e0bab23b2a88778ab7b7f498e2f498e1f49f58071341e1ba11ba11211ba41ba1e1baba1e92b61b7b61b6b71e2b7e,0x1b717101f59b6f0bb21f59fd057b7f7eb71f7efd05db7130fd05800370e11180e4f5afd05d11b7fac67101fadb7b7170fa917f7ff0bf0b7f0b1fadf7ffaeb71,0x7faeb7b710710e1b7080708008080e0778787e1a8737780077080e07e0a882e0b3306b38e3]) c l5 n5
 have l6_8:=lSF2 rd6_8 121 rx5 (dH rP 161 113 [0xb688988b6808b633b6b6b7b68b7b6b68e0b7e0b6b6030e11b615b618515fa951e2810e28005c6151e1b611b61f7f815c615181f0b5c61551e2f0b1181f0b8100,0x7e0877515b751e2fd05e1815b05c6181fae815c6151e1fd05d1181faf815c6181fb070b71007faffb0fd05f10e6f5a0e6fd05d0e0710e1fac]) c l5 n5
 have l6:=(LNa (LNa (LNa l6_0 l6_1) (LNa l6_2 l6_3)) (LNa (LNa l6_4 l6_5) (LNa l6_6 (LNa l6_7 l6_8))))
 have n6:533=rd6.length:=by decide +kernel
 have l7_0:=lSF2 rd7_0 533 rx6 (dH rP 1443 18 [0xe21030b0020e0dada0e27070e620010b10b1020e0b1da0e270700fd0600070e1b10b1e00b100b101c4b10b10070b1c40c40b1200c40e0d200b10d20b00b10e4,0x70c4070700c40e2f190f3e007da030c47511b62b0b020120e08008fd063c4b1e17070f27fd011d2b1b1d4b1b0b1b00b10b1f1a00b170da07c4d2d2b1f65b1b0b,0xb10b1b10f9b00f3f70fd0637c4070f667c400c40e0d200f400fd0110b1b0b0b10b1b10f4100fd00e0b0b10b000b00e7f9c001003300b0300220e11200f67f29,0xe07070e18080e130e0301020b00e28010e17070e1f9c0e08080e030e020e6b1f660e0f420b170e0b10f1bb1b100f2a0e2b10e030e2f27f400e1f9c00fd0160e,0x8fd06400f6a0bc0bc0f430e1f2b00f110e430e010e67070e050e0b1fb10f2c005b47557b4005b15b1585b111b1f1955b1585201051d207505f1c301031f4181,0x75fd0640580e130e0b00e270e270e1500b10b100b1e0fd0657b1b17b45500b1b18b1b18f44b2b10b00b0b1f3ebcb20b1f1bb10bcb2bcb10e110e020e010e070,0x70e250b10b100b1b27b1b17b455b1b10088c4b111b1121c4fd066c4b1b177f43c4f1cb1f2db10010e030e67070e55080e0b10f75080f2e0080e4b4508080e210,0xe370700301081f1a81c307f11fd068f7908f2d82c4b10e31050b0020e010b10e27070e1b100b101b2c63738710087cd08113e1b0b03022077831133c33117303,0x1731103b0b0302207013831133b233113e08303e200b2b13311f1db13e0b1b13b13e011330303113e0b13311023e0b0b030220773003f45b13301007711b21e,0x73f461e0f1e1e302303b23b10b10211b1c701131e0550b2f4703b2fd06afb23b181133223130730081133c33717131f1e1358583833838300b40e21050b0020e,0x10f480e27070e1f9d0e0f2f07007710b67b072077073700717b57e617001717387277837cd77f1f113811338f2f7121771171144c3471715858e044fd06bf1f,0x770e03b13b223b177b1fd06cb10f1d11f30b1b17733b1e100b2b20b1b20f1bb1b1b244b27e13322b2b2b1e1b24b1b111f30b1b1b2b1b133b1b1114b100720770,0x770f2a7b17717fd06d773747737e0b1b17e31773702f45f1277f13f437f9ef200e0770fd0160770f2b7f467717fd06e7717f0c73747e047e117e0fb37318f11,0x7171e081f1e81fd0191e1f211e141141f20fb3177117b127b1778770e0772770fb1727b1700705707e22372f2c772b177f6c2b52f303fd068d227e02f1c70da1,0x71fd1d9170707e01007b027e0b1bb0770717b1700701717e120e17b177bb701707e3b1bb573005007e1a07707b177a7e3b1030b2731102b0700b030b111b1800,0x8bcb2b1e1bcb2217fd068b18b23328343822882e08b1f448e222b13883b1e18e1787070b1b13101f6cb12b0170220317b08008fd070b1b63305b6005b655b6e0,0x5b65b15b1b6e15b6e0]) c l6 n6
 have l7_1:=lSF2 rd7_1 533 rx6 (dH rP 1605 82 [0x7da030c4731102b0b020120dae017708008fd071c4b1e177f12c4d2b1fa0b1fa0272f2d77b3f1f7f20f4b7e00707100877b0270707717f477007875730050075,0x7e007707fb277a7e3a7b127b1778770e0772770f75727b1700708707e2fa1f4772f2e770e030e0301020b00e28010e37070e1c3c6707011012b01b0010211071,0x1b63305b6005b65e1b6b65115f795e0c6b6b65b6e05b6b61f211b6e2c6f4b8b65e022520e188b2b255b3b3f14b35252b3b300b3b37507700770b9007717177,0x347e217e3b33300b3c211c4b92b30b9b90b3b37711b3b37e10550050d6050e350e070e25050e355005e11155100131e3005e01e40e210030e170e070e210e110,0xe0c4c01073030c270e020e5470e155050e120c20e271f14b37b3c2005575207055b35b35b351571155b03b05220210e01b3500800ae12a20022ae1f6da0022aa,0x55a22a2ae00b22e0b20e023750220b222b2e0040b24f0cb2e0f6db2b233b2e04334b2e01221e137e01e07471e0b21b2c031e134b21e0c00e030e1100b030020e,0x112001da0e030e0f9c70e070e2110e07a010f4cb233b270e430070e115010e0b000220e010c00e3c0c011341181e1313181f031f4c1e331e0b241e034b2110a0,0x8b233b2b27b2e133b2e2020b20e1b2040b2b2004b24b2e041321e1b211c01e341e131b241e2b211c0b231e00e030e050100220070e2b2010e2b20e2b20e2b2b2,0xe330102070e2da010e52f1d11f6e7103017101e0b0750210101e103011f0a11b2b51e1b5b21e0c0f6eb5f30b52e16b5e02b63b011b5b566116b56e0b5117c27,0xbb00bbc2571fd06d717120701c2bb1e10e11e12b01b0bbc21101501e2001e007175a00575005725e0b0b02015052500855255285f4d21550257070f4df052e1,0xf6ff0501152b0b020210558008552e1827500572005b0b0a0150511f4e5a55a55aa58a70a3780a8aacaae00015ab0b0a0a10811fa25e1ae088a02a2aa0e0ab0b,0xa022aa032e1a00aaf70ae155ae102d8022aa0e18f6fae18af22008fd0745af715ae08ae0fb4a8a55075030050e570e6200b15a2dc7107d800b40e62dc0e070e,0x70e15e01210511575752552850052582e15e0130050057575a55a5af7155005fa35ae08a95592599707059550e02505259545005991b32f055b2575030575e1,0xb03b05220522150011b1500855b155b185cb55b1cb50b32dcf720bfb287800872581c5185fa42b0b020120e08e1b3b3bfb38e0b37803087511528b03b0822021,0xe01b28e1b2e0b388b288b2880e188b322b32f4fb9f31b3b3f73b3b300fd077b3b9b3f74b3e022b3b2b225b21da10b211522127575e06556f4f5e0005fa55511,0x5b3b2f315526112212b21300b200b2b3c3b3b36b37b37c3b3b3f74b3b355b3fd078b3b3006b3220e030e1500b0300220e030e110fd1f10e27070e3f6450e6105,0xb0020e280e27070e7813501f9c1001103e047575e045540e15f500080030030e38007070e4580e3bf]) c l6 n6
 have l7_2:=lSF2 rd7_2 533 rx6 (dH rP 1713 10 [0x8138113e040121001108844bf4787855884400bfbf00b4e0f700b4202c024b433b4c04400335050e02332b40b42550c522d9f764f0c0404433c0c0440e2b40e1,0x50e430e150e2500b03002602060e4b40e330e120b0020026006fd0790e65bc0e16fd07a0e2d80e0260600250b505b5b50505e5b65b0b0253500b55255b5b5088,0xf4f50500f775e3f7155335f3154005f78545544f0c40fd1f6caf22ca80e023320220d922c544040558caca84ca33caf73885050f324884c33388b9b9c3b9f74b,0xf455b9fd07b4f324e1b9f80fd07d400b2b2221171207015c21e405b0b010150110110010fa710700718b5ba1fa5b51171207015bb1e3005b0b0101501e2001fa,0x810fd1fa1070071fa3391f503f78fd07efa88fd07f849434fd01742bd411c3c6117120701e42b01b00102c11e00010015b2b25cd52252bbc255f33f34b2b2f14,0xc25c2f7a5c2f7bfd082b3b3f14b35252b3b3c2c2f51fd0255005fd02350054bbfd083f33faa550e1f7cfd0845f35f525fd08533005050f7dfabf54fd025f235f,0x55535302c5c2cd5020c2c50d805050e1b40e0520e2c5c50e0d80e2c20e150c200c20e05b405e3c25e0c2f7a5f7c55005f055f565255c2e105b405e3bb5f7b5e0,0xf35f520e15fd20c5ca5005f81f57f24f5805f595ca50500d1f23af55b2532c5c2cdb42c2c50a0050af595ca50d10fd0865fd212f815f7efd0870500f5afacc2f,0xd088c23fb535f36f36f5732fd08b305bbbbf7d0e0f240fd0835020f5b0fadc2fd0835f7f50fd08d05c2fd0880fabf58fd08e0c35f33f51f545c5fd08ffd0905c,0x55d12fd03f4fd078532aa5cd205afafa0e05e2332025052500fb05e02fb65e02f825fd21d255fd21e025020d9fd21df05f052fd21f22f0522f05fd220f050225,0x2332022055f8300fd222552e1fb72550053320250525f845ca5e0af375e0aa5f38f5c50caae05e0f04fd091055f5d5fd229fd22a0f0450caf22f220ad1fd091c,0xacaafd22cacaaacaaf22aca004523320220f8322fd22e5e1fd22ffd230fd02dfd02dfd231fd030b2b15a2a52ae02a2b0322aa5a52aafd232a2e1aa552a2a2a2a,0xe22ae05b4b452a5fd23365325faf45fb625fd21efd21f5f37a5fd229fd22c5fd234a5fd235f855f5e25fb8fd2395fb925d9d95fd23ba5f04f04fd093a2afd23c,0xa2ae22e1fd23daa2f86aa20e1f82fd220aafd22aaf22aaf5daf2200fd23ffd0945afd2405ae0fd241ae0fb4afb4afd242a5e03b1aa5dc2505020050e52f5e0e8,0x200b15a2dc05d80fb8d8050b40e62dc00d80e05002fd2390e32002005e12505255050552fb95e0255fd23f500525fba2e15e1400500505055afd23b5e0a5afd2,0x4055005fd2445f04fd245f87fd247fd248caaa55f040fd22f500fd249ae05fd2455fd24afd24b2fd09523fd24c35fd24d5323fd230aaf870bd5020f380fd23df,0xb45fb40e0fd247fd24e20fd24f055afd25052fd095f5c0aafd2485fd2515f832fb74fd231f86fd2525fd2425f04fd096fd0970505e23e155340520522550fd09,0x8525b1500453350b22e0b20332b2340550220b222b2e0040b24bdb2e0fd232b2b233b2e0453534b2e14fd254fb6b2d9b2fd2552e0b2b26b3322b24b2b4b4fd25,0x6fbbb2b3b2fd258b2b3b3b262266fd25922d9d9fd25ab3b3fd099b222b3b2fd25b226b2b2b3b2b326226262b326fd25c2b326fd25df370f040fd25e420304030,0xe04fd25ffbb0bf0fd2600b4443340bfbf0fbcbfbffd09a4fbd0044034043433400430bf0bf0fd26300404fbe004405b4505525e1fd2345b1335b254335b20526,0x550fd265525b2500453350b2b262b20b433550220b222b2e0040b24fd09bb2e0fd235f85b2b233b2e0453534b2e1400b40e130e05f5e020e060e05003400b2fa,0x60e02060e150e340e0b402030b20e126006fd09c0e4fb8fd239020e060e150bc0060e05b45055fb65e1fb9525b55e06fd2595fbc5e033b202505d9500fd26752,369319380704]) c l6 n6
 have l7_3:=lSF2 rd7_3 533 rx6 (dH rP 1758 37 [0x5b45055f375e1fd23b59335fd25a5e04fbd00533b20250525fd26954500544fd26a4b2fd23c0b2b4b202e233b2e1fd25bb245fd09c5b24b2fd268b2220b2262,0xb20fd26b33b2004b2432234b2b264b20fd23d020040e130e060e1fd2630fd09b5060fd26a00304b20fd03d004040e02060060e260c3f8622330c3b4c30c3fd26,0xdfbb66c36fd25c44c34fbe5fd09b5f046fd09d4fd09eb23b234e102026e04002e0002955925990505e19550e025052595ca500599300be200be0e350e0ca0e2b,0xe0be00200d9c2f05b25fd25405525505e13435220522550fd07a025b1500fd26f55cd5e0b1fd2555e0b1fd2705b155b1fd27150c1dcfd2720b2b2fd256fbfc35,0xfd274c5c5d1fd2755fd27623320220e0b2b2f33c3c3b3fbbb3bfb3e1bfbf02b220b22f34b2e0fd258b2e0b3b2b3fd0a0b2b25bdb252b2343b2220220e02b2b2b,0xfb2e1f82fd2700e1b3b2b2b3fd0a0b322b32fd278c1fd279b3b3fd27ab3b300fd077b3fd077b3c1b3fc0b3e022b3b2b225b25b450b25e02e10505e0f7a5e06fd,0x2595e06fd2785e0005fd27c5b2fc15fd27eb2f7bfd25afd27955fd0a1fd271dc00b2b3b3b2fc2dc2e0f0dfd03f2e1b24400b200b2f51c3c3b3fd25cb36b3b30f,0xd2800c3c3b3fc0b3c355fc2fd078660066220f82fd23ffd278550500fd28105b405e2fd24055335fd279540e15fd28254500544f0c40fd283caf22d1ca0e0233,0x20220d922c54404055cae0fd2414ca33cafd27a445050fd2844c3fd2424c3330c3b40f88c3e0c1fc0bf455c1fd0a34fd2844e100f80f80fd07d400b2b22002d1,0xf89caa00fd25d0e040e15003400220e020e0fd098020fd2880e25fd0230e0cefd25e0e5f6450e12fc3f5dfd28ab2b300fd25f0e2c50503020e020e0b90bf0e1f,0xaa00bffd2600eb50fd28b0fc40f7cfbc5050d10e0f890f3544004505b450055044fd017f0c0505e0f525e04fbd5e040e15fd28d00f380040020e3bf0f7d004fd,0x2630e65bf0e1bf0e0bfbf0e550e2bffd0a500f5c0030e1bf0fab00340e1bf020e04fc3040044f0efd0784e0bf02e000220f54c3c34fbe4bf440fd28e0c3bfc35,0x5bffd0a7bfbf00bfbf003352202e0353003202e14004f55f23434323e1552e24335e034353e05c254550505335220230525c25004550e8502200f8a02060e150,0xe150503404fa603302060e1533202650f8a5256500403204323300302020e140020e12050e650bcf8a0e060ec5003400220e02090050090e030e0b450402030e,0x2ba020e8ba050e0ba0e3202206020eb600660e0f069f0dd1405fc50e02020040e0260ed50fc50bc0fc60e060600605e4c25c25fc45e0053320250520d9500fd2,0x8b0505e395e43320250595ba5e19e550bafd29350fd0a8550fd294fd295fd296fd28bf8b0b4504523320220d102c555f56fbafd267bab5b5bafd27cbafd0a855,0xbae350ba5e4bb5fd27e5f89550053320250525fc1500d1fc7fc829fc9d1905fca0e220503020e122009fd29c0ea590090900255fd0a90fd29dfc100225233202,0x2055d1009fd20cfd244fd269933fd282fd28d55fd0a9fd0a99e1fcb900f81fd24549334fd29f00220099fd2a044fd2a19e2494fd2a29949fd2a34292424bd4e0,0x9e0b2b2f57f87493e124929e149025020bd50494fc7f38f24fd247fd26a9f0cfd01749009e02e0d1922fca99bdf5bbdfd2a4d19fc59fd2a5fd2a69e149e0f0c4,0x4fd2a7fd2a84994994fc8f5cf58fd248493300332299525d12fcbbabd50050d102030e2dc020e2f5900340e350e0fd2aa0e7bd50be0f5b003042020040e020be,0xe1be0e0be04be33befc24fd2aa55befd03fba4e2bee0400b7420020050f5a00220030e030e020bf020e120e0fd21200340e5fd29f0e0bf40e1bf00fd2abfd2a,0xcfd2adf5afd2ae0b40023350220d922c544020fd2a15f7efd24a4ba3e1fd2a10404baba4e0ba40fac0fd24b03402600400302060e123320fd2affd2b0062264f,0xd2a20044034260263234300302060e1460042]) c l6 n6
 have l7_4:=lSF2 rd7_4 533 rx6 (dH rP 1484 41 [0x33f36fd24d4343c133c1c1b24f36b245fb5fd2b250e03c1220230c122c1c1220b2024c1fd2a3400c14c140505e03e155340520522550fd2b3525b75002533554,0xb740e0f5bfd2b4be52020fd06e0bd2020e1fd2a4fd2b5b7055cd55040053320525504525b75002005e0a5505505b75fd0aab7b70e8fd2b4fd2b5060fd2a50e12,0x202060e0460e32600fad0fd24e03303404fd03d02060e22620fc6433462264fd2a600440430240260620e143233003460042f7ffd2500fccb4fd08d0fd2b8fd2,0xb9fd2ba4ba33003300fd2a804023320250c522d9fd2a8504024e0ba4c3fbffd280fd28e02042c3fd252c3c3c6c6c3c1bffbfc3fc35c55fd2bc23230202c1c142,0x2002f0dfd2bd00b2fd26dfbfc3f88d1fcbbaf0d5f0dd1fd03ffd07852042fd2bec3422fd2bfc524425fd0abfd0acfd0ab055fd2c0550b45e13435220522550,0xfd2c1052554455005225e1b6b65e2b75e0b75e0fd0abb7e50e470b0020e21090e090e030e0fd023701020b00e28010e250807703077b4007b07a07e103717b77,0x7e3a7759130033251727159177133910e3100750b00e21010e3911b41e0212b4c031e077137e113771e071741c0b437005a3c00180e270e070e1a0b030e5fd,0x2c20e513b00e470e070e2101001001131e081e0314f7641e43fd2c21e034131fd2c3181e47107013c0b51e40112b0b0101501e0301e1f0a01031b511c01702f4,0x50b5fd2c575fd0adf8cb9e0f8c22c02b4c033443e1c0c0fd2c7c0d4d43e1c0c0fd2c8c022c02d4fd2c934344343c0e14334f8db9b9d4b9b9f8dc02d4b964334f,0xd2cbc0c0b943343e043e14fd2ccfd2cdc0c0fcdfce43e1443e14fd2d0fd063c0c0fd0aec44fd2d13e0434e0343e243343b40fd0af5fd2cca3c0c0020f070e3fd,0xaf0e2c0fd2cd0e0a0b030e3c00e0fd2d30fd0b13020c0fd0b20fd0b1fcd0c002fd0b30e533b00e5fd0b10e2c0fce0e1c00fd2d400bc0c0003f8cfd2c7b62d4f,0xd0b4b5b4cdb4fd2d00e0ac00fd2d503f8cfd2c8b6c0d4f8eb5343fcf4fd2d84fcf4f764e0fd2c9fd2d143e2fd2d3fd2d43e04334fd2d5f03f03fd0b5f8ef03f0,0x3fd04dcdb40aa3b1b100fd2d9f8cb5b6b6b1fd2dab5fd2dbf8cb5b1b155b1b5e0b9b62b0b020220fd2da3b500b5b1d4b1e1fd2dc32fd2dab10303fd2dc3e1b13,0xe1023e0b0b030220fd2dab13003fd2ddb133cd3fd0af00a0203b1b100fd0af0e13b10e430300b10e1b030e3fd2d93b5b13b602fd2dd220b5fd2defd2df0b53b5,0xfd2c7b5e16b5e03b533d40b9b9d4b92e2b62b0b020220b500b5b5fd2e0fd2dfb1b1f8db5e1fd04cb5b5d43b9b62b0b020220b500b5b9b9d4b9b1e1002022fd2c,0xb060e320d20fd2e200b0300260e360e060020e0fd06300300fd2ccfd2cd0060e3b9fd2e300a00b0300260e360e230e0c40e0b9b900d2d2020b0020e420fcdfce,0xbc0e0fd07a0e0600600bc0eaa0220e02060e160e43020e620e026060e8a00b0300220e02090090090e0fd2e50e03a03020b00e2ba020e6ba0fd2e60e0ba003,0xa393fd2e62090e220220b0020eb60060600bb9fd0b6f07302fd2e70e020030ef00fd2e80fd2e70e02060bc060060b5fd2dbfd2de0d42d4fd2e9b5b5fd2d9b1f,0xd2dbb5c0b5e0c0fd2dfb5b523b60c0d42b0b020220b5b5330d43fd2eab5fd2eb0b503b5e0c0c0fd2dbb502fd2ddd40b7fd2ecfd0b6b5fd2ed0b50b5559b5e0c6,0xb62b0b020220fd2ee3fd2edb59fd0b6b5fd0b49e5]) c l6 n6
 have l7_5:=lSF2 rd7_5 533 rx6 (dH rP 1339 109 [0xfd2efb50fd04ffd2edb50fd2f0b5fd2f1b5b503b60322b0b020220303b5fd2ed9b5bab5e1bafd04ffd2f2b5e0bae0b5930b63fd2f22fd2ecaa39fd2e69029fd2,0xf3f07309fd2f40e22030b0020e122009fd2f50e6909090900b6b6fd2f29fd2eefd0b42fd2ee9fd0b70330023e0b0b030220fd2ee93003393e1fd2ec93fd0b733,0x93e044334994003392e0f07922fd2f499f07e0fd2f6f079fd2e734493e00e0f07bbbea2020fd2f70bb2020e1fd2f6ab70fd2f8afd2f9aa0300ab0b0a0f062aa0,0x3b722b7a00ae055aa0f06fd2e80b7b7ae133bac6c60c6b6fd2fab6b603c69b6b6b03b0b7b620b72e0c60fd2fb0b72b6b633b6b600b7b62b6e05b6e1b7e1fd0b8,0xb7b6b6fd0b9b6e2b7e0b60020e27070e1b90e01050b0020e1120020e2520e12fd2fc0070b6371011b6b6cab6b611b6701b6b6b0b0b6022031105b65b6e0b9fd2,0xfdb688b6b1112c77fd2fe2e37b92727702b90fd2fcb9fd2fd7b97c42e1b9c42fd2fe7503057005b0b0201505113500805b950b155b185b150e1b1b10e030e170,0x70e1b900501020b00e23010e18080e130105381075f53770307e0b67b07207707713073700717b57e4f6457e10020e21050b0020e11300b30e27070e1fd2ff0e,0x2bf0113571cd177117338fd2ff7171e04554775f53f53fd3000b3b37bf7e22b970077b37b37e4bf7fd30077171e05f533151771e441fd301fd30211cab911773,0x1771e07471e0ca1cab931e17171fd30311b37300177c17b907707e317fd30177fd3037b37e2b907700770b900771717fd30273747e047e017e21b97e1b97f147,0x300f39007e3500775767e257676067e0b97e227e0fd2fe771767e037b9fd300b37fd30127f53842fd0bb4b37300b3007e380077b37b37e2677b3700707080070,0x70e27070e170e37007e00030e4b00070e07007070050b27707e0070d6200d670e070e450500fd3040e1c10c10020e07f3900fd3067fd307f3920e030e0501020,0xb00e2f39010e270e070e21050fd30800a0833fd304833c11fd3071fd308511c1bb100131e30011bbc1bb1a1e501031e1c1bb7120701e0bb1e200112b01b00105,0x1e320101e08ac1a7f222070ac1ae011005155ab0ab00a01c111c1a005c1a03caa50e030e1100b0300220e112001da0e030e070e070e01010e4100120b00e2101,0xe710bc0030e01b90e370e070e21010e1100107171e05b51151e8b511b51f8ffd30a17103017101e0b0b020210101e10301e1f77b51e5b511fd30b1107f8ffd0,0xbcfd30b705b5015010fd30a015b521fd0bd1711701e4f7831131e33fd30e1e053351fd30ffd301f8ff0cfd017f0c4f0c33fd017f0c3344fd3024001e1fd30afd,0x30e1fd310fb5fd3121e0344fd3133441e1a110aca307a010fd314830e3370e070e11050b0020e010f390e110fd3140fd3150e02100ca3]) c l6 n6
 have l7_6:=lSF2 rd7_6 533 rx6 (dH rP 1227 58 [0x1fd316213cab32fd0bdb3fd303fd3171341e1311fd31511fd3181e331f3241e7411fd3171170b0d61500fd3195f13b3c1b37c12070b3b9b3e0115151fd30fb32,0xb0b332c12b00201e0001b32002b9b3b3f8011b3b31e00b3f80f20b3f80b37fd0be7b3e011f8ffd31ab3fd317b3b311f80b3fd0bfb37fd083bbbb70e1fd310bbf,0xd31b510c1071fd06e71fd083bb7120701e20e11e1fb5112b01b001051e320101e00711075a0e0fd312afd31c07303040c170e020e5470e1fd31bfd31c0c10fd3,0x130e120c10e1c10e0c1007110fd077b37b3c10e0fd31dfb34fd07d334fd07d3344fd07d4b941e1fd30afd31eb9fd0c0344c134e11e1b911fd31d11b91b91f800,0x71171e301e031e1fd318b61f21115b611b6151e6b611b61fd31afd31e1833c1b3fd0c1010b00e130e310e01101001b56b51e0b01121e061e02616e01e0565e0,0x223b05658522525ce68343e2463234834343232e082268e222643238344fd31f344324382332e182265151225b01e0b615b61151e40e050b00e130e060010e02,0xe08112181e131181991191e00120f14b2fd320b10e250cefa60e020fd3200e27070e150e0b10307080e0500fb1020b10e270e122fd0c22f2c0e0770070d670e2,0x70e0700750e27070e377007e10070707070e27070e27070e070e050e07070e07070e27070e370b270e070e07070e177b06003050e25060fd3220e420b00bc0e1,0x26006fd0c30e3f8a0e1500bc060e650220e060e150e22e0fd32200700752352b0b060220e080086677622fd32255fd323600880e450cef250e020fd3250050e1,0x80e030e0fd326503020b00e28020e480e05080e0805e065e0256fd3275658650086060226fd3236560e550220e02060e150e070705b55b65b0b0202505350082,0x55255b5b566076008002050e25060e07903090e450e02090050070820080e55050080e380800200200807080e0fd0c50e0fd3285080e28020e48050e08095592,0x599707059550e0250525958500599070820080e350e080e280800200b02600201600170010e01001e00e0da010101010e32010e010e01002fd322601e5001177,0x1e1003010e010e010e080e010e31010e21010e03010e010e010e010030e71010e18010010e030e010e210e21002030e450e350e550220e060e150e2310e110e0,0x10e6500b0300220e090010090e230e0b4501020b00e28010e41050e280]) c l6 n6
 have l7_7:=lSF2 rd7_7 533 rx6 (dH rP 1135 77 [0x1b7fd329210e088002882800108fd0c6fd32a00800f397f3907f39f14707fd0c7fd0c220770f39fd32bbe20f1587803087b458118522b0b020120e089baba118,0xbaf1509f15f15208fd0c9fd32c2028707099511528b03b09220210e01988119e151151155cb8002882112212f151300f150086677fd3078115858e0680086220,0x75030050e9b70e280e4500b0300920e090fd3290e150e230e010e210e010e280120fd3259100f16f150e13080e250e2f15500750350e7dd0e080e450920e090f,0xd32f00500807903090e450e02090050e0310e110e010e081ddfd32f9100f15700751152b0b020120e08009e077115599008911515e01fd3301151150019110e2,0xa0e0220e090010e09e00e029282008b2998a289289e089980e4500cefd32600b2fd3280e0b20fd32a0e150e2fd023a03080b00e28080e48080e080e035080808,0xe28080e48050e080e51050b0020e280e110e4881e351e05118001e30020030030e380e45080e3ba0e250e2baf1500a00b000ba0e08343811331ba012100110b,0xaba77115858e0baba00baba001151005e56fd327552651165118655fd0ccfd0cc5511526626116811851155652511651185151e6211221181e10210391fd3310,0x391fd3320cc1fd0cd1a39110e030e0b4501002200b00e2ba010e130e410fd3320e0baba0e1ba007a03ba7070bed68d6515b08e10e0b082203b00811d6822080,0x2008d68d60e4500b0300220e010b70e8a0e1b0300cef2502060e180e0808070a3ba0fd0cd010e070e1a0b030e5fd0cd0ba0bec670701e12b01b0010281e00010,0x10e030e0b40100b03002200f3a00100130e320e08005e125e225e6b75e1115e0b75e08b7e08b7b78b71bb1e2bb1211fd0cf1e0bb18118981e20011bb8a1e301,0x31100bb05e015131e151e7811bbbb6bb88008bba622862280bb03bb28bb101120a03118aa8aa2a8a7575e1355775a52725752595857759e1007e157e087a77a,0x7e18787727707a1e501e181151e051fd33055001e690770707070e1707070e1707070707070e8]) c l6 n6
 have l7_8:=lSF2 rd7_8 533 rx6 (dH rP 1097 120 [0x2770e0101fd0b20b00b00e37070e670707070e27070e37070070e0b1b10b100b10707070700700707070707070e7707070e1b177220020070706b0b012b0b012,0x2b012b0b010e4b020b000b00e210120b00e71b00e170e2fd0d00e1b9011001e00b7200b7010e3f3a0e11010010e410be020e01fd0880e1701011010010e470e0,0x1001012090e21010e01109010010e1160e0f3a0e010e170e01010e0110601001001010060e110e010e061fd3386611001e32771e10e3fd0d10e1fd3390e01100,0x10110010b0b000b00e3f900e8101fd0d30b00b00e51010e810010110010120b00e5fd33b0e16010101010e2fd33cb002b0fd33bfd33d010100f900e510100110,0xe1fd33d0e31010e11010e410b00bc0e11b9001fd3390e510010e010e710e1bc0010e313b00e670e21010010010010030e71010e110010e1b09fd33b8010e310e,0x180010e06166101611211771e4bb9fd0d48f06119fd0d5fc5fd2e71211fd33e11fd0cd1181e00018121e08e00e030e0f9c0100b030020e112001c50e030e210e,0x1e00e4100120b00e31fd0d600120e510e130e51010e01180010010fd0d70e210b00e130e71010e011010010b0b7fd33cfd3407007b011300b0203b00b711b72,0x2b7bc1100b78bc8bbb7fd0d8088fd3408e100828622bc33b086fd33d118e460100f3a0e310e180100121161e2fd338116fd341110011771e2521e1515501e1,0x51ed88180121e0616610161e1fd3421e1771fd0d91e461190710b7dd5fd2e801fd34300710e7b7dd0e2b70e420e0b00bc0026006fd0da0e030e0fd0db00fc60e,0x180fd33e00bc060060e98010100101051fd33055001e8880071080e7800800bb0030e980800bc0fd3440e088007bc008020040e9808006008020b31fd3446081,0xe1001e3771e061e181e581e1fd3451188186112180e210e11010e23010e010e01001100b7b771b4070131c61e5b712b01b01b711b71fd34201f3a1021b71e320,0xe21120101e5221e45151e1db1e1b7b71fd0ddb711b711b71b71fd34511201051d207505fd3462b52b52f6eb5fd068d22722fd346fd0bc7b170fd0bc7]) c l6 n6
 have l7_9:=lSF2 rd7_9 533 rx6 (dH rP 1244 123 [0x70250150101fd0bc71755fd2c51e0771515171571e3fd34711fd348b52b5fd347117fd0defd348717616610161e1771e10e030e0b4001001200b0300220e1100,0x1c50e110e010e610010120b00e21010e190e110e030e71010e180e01001015f0a1e1311b511fd3495fd2ed1e3f5f11fd34bb71e5b5f5f1e3b71e1fd0dffd34b1,0xe131e5515c61551e2f911181fd34d810e21010b0020e11001f900e41090e01001131e09915fd2ee151e4881b59e0b5b5f91b6133b011b0b01f5fb519f0d91e0b,0x5f92119e41fd34f19e077991b51121001e59e01fd34f11911991e0b58212121e19e088b2998b62112998311989e41f9010119911997799f8ffd056fd34db7011,0xfd34bba11dede9e1b5899883312e0112218918f0e81e09898fd3509e1119899b51e29119119911b0b0121e191190fd0dfba71755fd35111515171571e0771e2,0xfd35211fd3535b501051de10fd3490b5fd352b521e1f5f1e0fd0defd35311fd34b1b5f0a101e0b0b0b50d710101e1f0af93b51e1b511fd3561107b511b53171e,0xb51b27fd05817171e1f8bfd3571e1f6011fd3591107201fd349f8bb51fd0e200b40e130e01050b0020e11300ba0e110fd35b0e2ba0b5f60b62b03b5b03b0baf,0x5f9b5b5bab51bafd0a8ba1e0fd35cb511bae0b5110bae011baba117fd356fd3597c42200fd34b9baba11fd35dfd0e39b61fd35c1e692fd35d110deba16b5b511,0xb51e0b011fd34f1e3fd35e161e16621616161e07103017f0a101e0b0b0502101101131e003011bab51e1b5bab51fd35e1e2ba117070beb51e0b01150b0101201,0x1b01e020101e0bebe70701e00112b01b001051101e020101e07503057b45e0b0b0201155035b750025b711b785e01210155115775b701105b758b7e08b7b7707,0x6b52b602208b0b0b58388fd350080388228e066b5b58b5f161c510dd1182212776622011088116871f0a07013bab511012b0b0101501e0301e101031e2b511b,0xa1e1301031fd35f81075fd06405801131e05507318dafd1d917035fd0e401501081f94881147173591577513171571e477119918112181e381991191e0955925,0x99707059550e02505259585005995115115511515e01fd36111511019112fd36239fd331a39fd36310ccfd0cdaa391717515531577515171571e47711991e3bb,0x121e2811898175755355775a52725752595857759e151fd36155001151e27070fc9fd2f31fd011001e19b0b0101901e0001e1fd365fd3661e19fd365118]) c l6 n6
 have l7_10:=lSF2 rd7_10 533 rx6 (dH rP 1468 3 [0x2119fd366fcafd2f41191fd3671e191e00018191e08e00e21010b0020e01f900e490e210109020e01f900e37001e009010010e31010120b0090e61010fd36800,0x70709970701e52b0b010120e010019b01b019010910017070707070700fd29c0e0fd2f50e11e19b0b01019010019b0b01019010010b090b00fd3690b0fd36a0e,0x410e020e21fd3690e21001190010e12200b2b2b032289e0fd3689fd36a991189e010e020e010e01090100919911001e3211771e091e00e030e71010e18010010,0xe21010e010e2b6b61fd35c1e1f921e22fd36bfd35d11de0105101e181e181fd36c0711fd36d12010e41050b0020e01090e110900909770113001e193131e1391,0x13191e03e11e13933b03e099899311890210091fd362391809332e18933991fd0e5fd0a9fd36e1e0893fd36ffd370931e131e031191101b0b021e0931170709b,0xb11002b01b0bb91101501e2001917007005b0b0a015051195a5a9a779bb1bb210e11e1bb91e0bb100191513005005775a5e0a00595ae09a33012100110133977,0x99002200997575e1355775332725752595457759e17070991bc1101e02b0b000b03011fd3711e021e00301e09917070595e105b0b052203b005119585e19e183,0xb23993e1283439229229912e01892298918811893919e1339e047799440e199fd37244fd37399497070991101e02b01b001201131e0b0100191e070075511b0b,0x5b620250b01135b65b6119b6b6130515b6005b6b65b6e111b659595b6e09b6332121281181139e08b2993321129e111b219914112191e0fd34f1e291e199319,0x191e03349fd2a299001e1991fd374ccfd3761e03449339939911339900119911313e17575e1355775952725752595ca57759e17070991101e22b0b01012011f9,0x1e00100119117070595e1b03b0522052211001195811cb59e1338899122112e01991e08813849391e392bafd36b992929e0707099480e022092298e00089951,0x15911823fd020fd0e64889088cc88aafd2a4fd2f68e2fd36ea8fd3778ae08343fd2a54008e069288228338fd36f8e0fd0db88fd3778e03399899fd3788343834,0x34fd2a639343e14393e1899fd36783348fd35099fd36cfd370899fd33e8334899fd0554339e243939e28448990092e0892289988f258898892e08f16fd378050,0x55355005332025052595850059e177007e157e0ca7277b37e1be7be77277becbcb881cbcb8cbe0228cb8cb55beb37070115151882b083282b00201001b320028,0xb3b3bebe1fd0e71beb3b31e00b300bebeb3e011defd379bab3e011beb3b7b307303080e48208080e120be0e3801b3be00833be41e18e138483441e1811811beb,3584]) c l6 n6
 have l7_11:=lSF2 rd7_11 533 rx6 (dH rP 1528 36 [0x7007177070baa005155ab0ab0aa0a10811ba558a0e4500b0300220e030e110b70e617fd37ab1fd37ab01b0661e121121122b0b016b0211b0b017803087b45015,0x2b0b000b030811ba55baba88558ba7503057b45e1b0305a0525503551215b7fd37b55005a25a5e4ae08a7070060e0470707070e32208e222680404fd37c02030,0x2020e18622662e04400248b28e128343822823e1822b288b2e0438838877838e0fd0e8b282332332433b222b288b248338b2b24b277b2383b2399ce8e0283439,0x229239889229898e1989e1bed683b238e72384282382328e0d6822d6883438b2fd37d8928343822382e08448e12e08b7fd37ef06f06aa8e3a88a8ababa4bae03,0x3baba84ba8fd37c4040fd37f0e14020fd373ba4fd373040ba47070bab61150b615b6b6b01b0b6b60220311b05b68b670705b55b655b030110250551305350021,0x1588b51341e1ba11ba1e3211ba41ba1e3baba31e2fd38011411323434632344113314134216161211fd34f11fd3811e0411fd380226262211346461124611421,0x221e1ba1f911e1f921101e0b6323fd382fd0703322fd38332f91fd0e91e1b6fd384f919fd385b7b6e0b03b0b7b7fd386b6b6b7b62b6e1b7b6e01e1b7b7b6b6fd,0xe9b611b7b7b6b7b7b6b61fd3811b6b7b61337713157fd058171e374711fd2aefd3871317174fd37f1e307a010fd388fd2ae33ba00b40e130e010500b000220e,0x10ba0e110fd3880e0bae001341e1311ba1121e32ba4131e34ba1141fd3801e0ba11008bea1020fd0ea071020e08ab7fd0eb7afd3897fd08600aa01a03b7b7aa,0x77b7a0110b7b7ae0b7b7ae2fd2af0e0fd374bbbe5102077bebb7070e21e1cc11bbbe2b01b01101051e320101e007110fd2b00e0fd376a7117fd0861e2b60110f,0xd38a01e031e12b61b7b61b6b71e6b6b7b61fd38111b611b7b71e02500580e21030b0020e010b70e3fd2b30e050bc0b70013155b743383408e12e088b78338e23,0x370e05901007007005b0b0a01505119500a5a00ae18af3689aa8a2b08a338b7ae1b7aa8e1b78b78b6e28b6f3689b6b68b628e0b7fd38bb08b633b6b61e1b6b7b,0x6e1b7b6118b78e0b7b6b6b7b77503057b4005b0b02011550f3a511b75002775b701105b758b78b7b70e488080e1220b30e2210e030e2801002030e4880e180e1,0x5b05b0565e022552655bc52b665b0b08cb5525e06cb5fd38c67803087b45cb018522b0b020120811055baba55115cb5cb8ba8ba078b3b27503057b45e0b0b020,0x115503551305b750025f061158b786b38b0b3b08e532b02e38b03b322b3e028b33072c6bfb37fd0bec6b3277fd0ec1e3badefd34d1e101dede11b7b32fd38d2b,0x3fd38eb322fd38fb321e0fd34dfd0e31fd390b7e07fd391fd3927c4fd34d9fd393b70b7fd3940fd3952fd379b722b7e01db1b7e011b7b7f4bfd0edb7b7fd31af,0xd0eeb711b7fd36bfd379fd0e3fd0e3b7e1161e36610161c61e0611012080b3b2b3b200830307080e08080e020b20e070e1dab3200bf007070770fd0e6fd02070,0x70e07070e27070e370b270e070e07070e177]) c l6 n6
 have l7_12:=lSF2 rd7_12 533 rx6 (dH rP 1453 109 [0x34b2012080f16ddfd39690080e4a0e0cef25020fd396008080e19800790fd0db090e480e020900901b32100ba77fd2b4bb7070e2bbbb8fd0ef8bbfd0dbbbbb02,0xabbb0b02822fd0558bb60bb0328bbbee082328be877bebe7070e28be88f25880202822be82208028be185112118f16182287e1007e085787877a7fd398b27fd,0x3997787e0b27fd39a7e387fd39bb70b701b7fd39c0287a03087fd3980e082aa03ab0b0a822fd39b8a0a03a77fd2b5a0880aa8fd0f08afd377ae08aa8a2432780,0x4087fd3990e0822804822b72002b7e08b7877b7b708808b7885211b3fd39a1b32fd39cdd5855b4005b0b0a05bb55035fa95fd39d500a5e0a05505fd0f15ae055,0x3775a5b275b4557f955b25fd39f5778775a5575575fd0f358fd3898fd39dfd39f1fd3a01550b75b7b77070110151552b02b0f49f49b7b70201b7b7552002880e,0x48808080e1220b30e42802202002870078fd0dafd055802202b0b0b300220b30386b3776fd34488fd378b30022b3e0268fd3a1b388343648e733228e062e0882,0x6286fd3a128826633440083434632343e183434323822683348fd35088fd3a2882626fd05543328262e062268323443243e110e030e510e180e010010882e40b,0x38668e3b38fd3a18e0b3828800b3707b3b32072bf71b3fd3a31b3fd39cdd5dd15ddf16215fd0f4b3221022ba87070595e1b03b0522052211001195503058cb51,0x159cb599c128418e0983438e32e08088448fd0f5b6b6b7b78118811b7fd3458e0b7b68fd3a28b6b7b71188b7b71121e688186112180013313fccfd3a47713771,0x717b213171571e371741e3311314ba41e03ba1e53ba1e2211211411ba1e1211b61e2b61181e4b03b01121101e03b61b7b6b71e2b611b70e450220e030e12060e,0x150e0250e13c370fd0f601021b32110c3c6717b6181e5811b6fd38211871781fd38e81771e0771c33fd2bfc601021b32101081fd38f81fd3a5c67070181e5811,0x8fd38311801081fd3a681001e00011b6b41e1b03b01b6fd3a701fa9fd3a8110fd3a901e23110011b9b615b61b651e6b611b61fd391811b631e1b6fd3aa11b2fd,0x3ab71f0bfd3ac117fd3ad71e2fd0f7117711fd0f7515c61551e6fd3841181fd39281e0b03b01b6fd3aa1e0b6211b7fd3ae11fd3affd3b0b01e2311b0b011fd0f,0x8b615b61b651e6b611b61fd39381e0b6fd3a7115fd3ab1e0b63112211b7fd3b11e3fd0f91e32515b71551e6b71181b781e05fd3a8115fd3ac1e1b7fd3ae11221,0xb7f3a1e3fd0fa1e32515b71551e6b71181b78107fd3afb720b710b75b65c651511fd0fb811fd39481710fd3a9017fd3ad1e1fd05dfd3b011b7fd3b11b7201e2f,0xd0fc110011f3a515c61551e6fd3861181fd3b38100b40e1300fd2c10e1fd2fb015001500b0200b7b700b70e11200b30e3100b7fd3950e1707070700fd3b40e0f,0xd3b57070e2515101501e20010fd05db70b711b780fd38a08fd38b01f3a0f3afd3b60e110017070e059005b0b0101501e2001150e11919]) c l6 n6
 have l7:=(LNa (LNa (LNa l7_0 (LNa l7_1 l7_2)) (LNa l7_3 (LNa l7_4 l7_5))) (LNa (LNa l7_6 (LNa l7_7 l7_8)) (LNa (LNa l7_9 l7_10) (LNa l7_11 l7_12))))
 have n7:819=rd7.length:=by decide +kernel
 have l8_0:=lSF2 rd8_0 819 rx7 (dH rP 5537 123 [0xd8cd030c9340b403b1206c9402bc303b120b4b40f19b1f3e2602f27f28f1af990f9a03030fd1a970c97d8070f657b800b4b8b800b40c97070e0f9b0fd0640b1,0xbcbcb10f3fb1b1f660f40b1b1fd068f4100fd0ff0f67b1b1f290b1e200bc0f68b10b1f420f1b0e0f2af6900b1b2cd3e1b2b433b12c76b24b123e1b12f6af19b1,0x2b12b2f43b2b4b4f2bf113e1b2fb1b23fd100b2b83e0f2c3b83b2b83b13f1cb2b43b1b43e0f443b83b133b1f2db1b1f75c7c7b1b1c7c7f2e33fd06ab13b13b13,0xb13e2b1e1f7933b1f01f1d33b1f0174743737b84bd337384748273e0727f9a72727f458f1172827f467b447347b837347437b87e0473737474744783347f1e87,0x8fd06b8fd1028fd10377487347434337737fd06b7f477e18fb277483e0b1233b12b2b84b2b8b1b1b8f65b2b8b1b1b2f2cb243344b133b1b2343b2fd104f48b1b,0x1f9df2fb1b1fd06c4334344b134b1f1f3b1f303b1343e1b2fd1ce3b134b23b13e04343b1e1433b1433b174b874f0874473474374b47b147447747473e0723373,0xb127b872727c97b8b1272b8f1c74737374b133b17b1b17f12b1b1fd106477473b17b13b1337737b17b17e1477b13e073747b87e0f9b7b817b8f447b44774747b,0x84fd107813171871e2fd108774117471fd109734741133773374734717f137e2f9e77471f20774117717445575255473e455343522525b1525b15338735475b4,0x33553b155b185335b17b1575b15b1577853353e07b1343b17b433557b1b17b1e18b1747b18fd10a11332332b122b1b111b1b21143113b1e1115353b1e1887e00,0xb4774772703007ce720776770f3f727f2d7007e1477b470570f487e35773477b1f4a7e0b17fb37e157e011bb22bbbb2b122b1b4b1c9b111b1b411f1ebb1f081b,0xbb1e17b1b4373b1411bbbb5757e2b13b1355b1b188b1e28fd10a7b174857255453357b47534357b477533b15b15b15b157785e2a52552255b1f66525b15a5855,0xf0255b155b185a57557e2f0877cd7e0477b1737b17e1b1f0177f96f967e3007bc720770717f7570070170f9d7e4577f9f771175b45147123535e0b552525f405,0x51615c7c75118731471b435115f2f55f12115e033b17b1575f0557785b155f21f01f01f6c11754514713e35339595f41511f2e5514158fd103731471b4331134,0x55451fd1081577533b17b1575b15fd1d85857754884770070277fd1d977b470273720772770f67727b1700704707e0477b47b17e3fa07f4b57fa177b17e0b17b,0x17e137e0b1b1272b1b2f6d2b12b17b47b1343b17b45f4cb157733b1e18b1747b18f6eb2b2332b2343b122b1b12e0b2b1f29b122b1b233434b23b2b1f1fb1e14b,0x24b17337e0b2b233722b2b1fd1e07b1b4b12e0b2343b122b122b1b122b1b233434b2373b147b1b43b2b1f30b1e14b25f96b1f965b1f4db14b1f21b1e07b1b173,0x38778b1b13b1b134b14b177007b17270b477277270f190772770f68727b170070fd10d70b17e7b157b1773b17e1b17e2b177272b1c4f6f2b12b17b47b1343b17,0xb45f96b15b133b1e0778778cdcdb322b1b12b1b12e0c4b1f427b1c42722b1c4b3b3f47b3fd10ecdb3b1e177f13c4b1f9ff6cb17b17b1f4eb17700737270b477f,0xa277b470f9a0776770f1b727f797007087047e1477b47e387fd10a57f70787877374b17fd1e67787e0b17fd1e77e387e0207f7177207b47e047e0b457878737e,0x8787e20073720772770f2a727b170070870b17e287e211332332822f6978b481fa371b488f11881618f01f1d8814188fb2311344c34731471b4341f2018588f,0xd10a58f728e33b134e087b178f01f4e847788b17780b8505f020b8403404b80330b8b90b8fa4040e045b4453340c2505b95fd10f5004320434020cf0202045f6,0x1025204040404040340434330030b90c20e140045b8115b95b9453345b8b95b9b93e05411441b4451315151e63143415f4f1514112121e04141434341133113b,0x91b91b9f3141141e100b80e13050e350e1500f0200b0300d6f730e010f740e17010e05050e25050e2bb1f081121c2bb51c9010131e4010e01e121bb11c2fa511,0x221e0c90131120131e5bbb01b051e8fd112010315503055b80055cf5b0b0a11511c2500a55f025e2a5a5a5501105c25a5a5a5a5a5a5a5a5a0e030e0c90100cd0,0x30030060b00bc0e11b9001fd1130e210e310e070e01020bc0e0fd1f10e0601010e310051b80101351e0515b51e5fd1145b0b0101501e0001e151e151515151e,0x6b511f507cf070404cf6030203470700cf03003447f4f0704040e04065c9520cd53340c2fa550fd1f15b95fd1155004023434034f76260330f61b9202f77fd11,0x6040303040340434330030b90c20e140040fd10d0e3b80e1300b90e07001501020c20e0f610030020030e1b9020e3b0d60e1b30e21005b3030c25b85115252b3,0x3203c25f78b3b0b0b31100b300b3b3fd10eb3b32b3c2b3b3b9f31b3e1cdb311f50b92b3b32c222b3b3b9fd1162b322b3e20101b3b30b8b80b8fd1f602340262,0x60220330620b26040e042332b2cf0404b2f32022062264004344034260263234300306020204b2602e0040404040402020e14002b2b8b9b2b9b92b423342e2b2,0x622663e0b2433442332b2343b2fa76226622643343442342632632343e1b263234b232e03e043432262264332433214343413b2fd1044133123313b221fa8c02,0x12fd1fafd1fb1c512121c7141434131f334bdb2fd1041313343e1b2f323b234b2fa71134341134b213e01f341c01e6b234b2f7a3b2f7b11343113c011c041141,0xe100b80e13f480020e360e1a00b03002600cf00300300f510e02060e1500f3460e070e0660e16020e530e0b80200b03002600fa800300300fd2010e126006fd1,0x170e1f9d0020e360e0c9001006070e06bc0e16010e3600b2faab80b20b53f2fb55252e06b56b5e02b62b0b025b2f621035031b2f7c0220fd06c3b500b5515162,0x2fd06c55b56b56f35b5b5622b5b56f621b516b581186624040b264b82626b2643e0262e06204046b2f1f0b204022060e04b260204040e04b2040b2f7a0220622,0x64004060e04b2020e0404002020e14002b2f303b2342423b2432322b263234b263234343e042662b2343b2f7b62266f3522664334b2642262623e02334b26323,0x4b232e03e043432e143324433247fd1ce070472070204660302032060300344760704040e0423320cff52f7dfabf020fa8022062264004023344226030334260,0x32632343003033062202b26040303040202040e044002525f023535b8b465b4b452a35322532252f0245f542252f55fd20a5f56a3538fd20c5b45f025b4d855a,0xfd1f65fd093a5b8a5af815a5a5af575fb4a5a525f2425f58f595fd21225dcdc5f7ea58f5d2a2a2a2ae22e18aa28aa22462b4626262e646266b44b44b462246b4,0x224e262266226f5a44fd1192e162426242e23b23b26b46facf54b2c7dcc5b2fad22b23b2322b332e1b24b2b4b4f7ffaeb23b33b2fafb2b3fa4b2f14b32b26b26,0x2b2622b36b2b42e0b42b2b2b3fb0b2fd077b32b3b3262266fb62266f82b3b3fd11a2e6b32b326226262b326fd21d2b32602043030b8468f560bd8cc0fd21e820,0x3e002030302048fae02820fd21f0b447047b807047400b80e0470700404044083340bf808bf8fd11b8fd22000480340434330030bf0bf0f8300408fd22200480,0x44fb7044cf0234043204242602446f61040404040b8b8c90d8b8f81023434032626062202660403030423320f8426260f3762264004043324032323300306260,0x62604030304400244634343e2443443e1b4b8b4b843434b8b46b4b843344334f3866fd07943344343e243340b8b80b8f5703404b80330b8b90b8fb0040e040b8,0x443340c1c10f5cb9b9fd11c4fd228004e0bd04044fd229034043433003320402340b90c10e2f3b0204024fd22a004e0f610204420440e1b400400cd003005cf0,0x5f24006fd11e00260e02060e3b400400b400470707070e3f847070e35003400260e02060e150e2cd00400300b400b400400400b40203020e126006f970e51c9,0xf58f5900bcfd12000260e01060e170707070e3f377070e450bc006005505b451fd22b01b455f54551fd121155fd21255b5fd12255265b55516156fb6511875,0xb405475b40545e265252556f3852565f5c5fd1235e033202505f05500fd22c52556e15505b451fd22d01b455f56551fd124155f7e5534359f5a33511f8255141,0x58fd22075b405475b40545e24593953445954554fd228554f0c0053320250525fd22e54500544fd22f40e0fd12508003400260040040030030e02060e040e0f8,0x370707070e0b400400b40040e247070e3bd5060fd22f00304206004040e02060060e260228118243436263308b4c31fd23001b4c38fae66161c36fd21d84141c,0x38fd222c34c3424423223447c3b40447c3b40446224e1fd22a4e0fd07d5bd5c56f0d4f0e23234e102026e04002e00025b4b8b85b45f025b8f025b8b85c2b8e0c,0x95b8c25b8fd2315b8b85b8fd2325b4b45fd2335c25cfc25fd234fd2355f85c25c5c55f5efb85fb5fb552fd239454c225cfc2252fb945f97c2252c5c55bdfd23b,0x454fb5bdc2e6fd23cc2fd23dc2e1f86c2fd23fc2fd240c2fd088c25f02b85b4b452fd24145422542252fd242cf5fba2252fd244fd2455f87fd247454fd248fd2,0x495b45f025b4d85b8b8fd24afd24b5fd0932b8e0f81525b85b8fd24c5fb4b85fd24d525fd24e25fd24ffd2505fd25125dcdc5fd252fd2535f5df5d2e6fd2542f,0xd2552e1fd2562fbb2fd2582fd0952b2b8b8b2b8fd24a2b423426262e03e0b2622b26b24334426343426b2fd2593434b2fd25a622662264334344263426342634,0x263434343434b2632e034b2632e034343434342e143324332b4b8b8b4b8fd24b6e04e0b4b86b4b8fd25bb4b844b8fd25cfd25d44fd25efd25f66fd260fbc66fd,0x9cfbd44fd09bfd126464fd263464e26e1fbe446fd265446e0b826262e666266b4b8b4b86b86b4226b4b8b4b862266226fd266fd267fd119fd1192e162626262,0x34343e14463243443e1233262266226433423232323e22e143324332e1fd268fbab2f97dcc5b2fd26922b24b2422642e1b26b2b4b4fd26afd26bb24fd0a54b2f,0xd26cb2b8fd231b2f14b82b2b86fd25bb26266b86b2b42e0b42b2b8fd26db2fd077b8266262266fd26e2266fd26ffd270fd11afd11a2e662626226262626fd271,0x26260b8b80b8fd24c03404b80330b8c10b8fd26d0b44b804040b8443340c1c10fd272c1c1fd1274fbf004e0bd04044fd274034043433003320402340c10c10f3,0xb00400f3b0204024fd275004e0fd128020442044044fd276f870bdf5dbd0fd277bf204e0020402020f3bfd278fd26b02bf20fd2790b4b40b8fd2320b8b804b84,0xfd25c04bfb80440bf0b80b4040b44bf44bf0bfbf0fd27abfbffd11bfc0fd27c00f5df5d04bf0bf4bf440040bf0bf0fc100fd27e0fc2fd28000fd0a5bff23fd23,0x3f23fd24d2343264b434344fd2813e0f232264334262342e2622662264334344234263263234343e044632e034e06f9732242634343434342e143324332]) c l7 n7
 have l8_1:=lSF2 rd8_1 819 rx7 (dH rP 5733 15 [0x345fd282345b45223443422324634223246343434345e2343263e052565334523426252565256533423232323e22e1433243320b40cf0b40405cf05fd24e06fd,0x25f0260f84602060e1522026fd2834fd2840426260f886062202660f8904040fd2875652262520f885256500f5b02202e200602020e160020b40cf040b42e002,0x6404220f886062626026fd2886f970bd04040bd0fd234fd2350fd24ffd25006fd2600260f37602060e126620f882e0626226fc300fd08e0262062e2006062026,0xfd28a0e0660025b45fd28b5b45fba55f8555fd25156fbc5266f38652656fd26e5fd2725fd27a522526454225622526e0c565fc4fd28d454fd28ef8a56525256,0x262526c55fd2905f0e2e2622622626226226626262625b45fc55b45f8755f5e55fd25254fbd59fd2664e0595fd26f54fbf5fc0fd27c544524454925f899252fc,0x6fd2935fc49252fd294fd295bde05459595fc3595f0d4bd454bdbd9e64fd29694f8b9e1fc7fc894fc99fca9490fb80fd25303404fd2670330be0fd2700e2b404,0x40fd29c43340bebe0fd290bebefd0a14bd404e1bd4034043433003320402340be0be0e2fd29d0204024fcb004e0f970204420440fd23c0fd254034026033020,0x60fd08600400b404040fd29f2332022062264fd296004e0bd04044fd2a003426026323432402343440202060040064fd2a102040246460042464fd1280204224,0x6022344fd2a2344b4344bd344fd2a33443422324634223246322f36fd23df36fd2552343263e062264f363344234326622662264f8b33442323232332343242e,0x14633424633420f860fd25604fbe0260b40f3b0404044020600f3b00fc124420f89fd2a4bdfd2a5fd2a60bd02620fd28a6226fc7fc800f5bf5b0244fd2a7fd2a,0x82266040622602e206046044062202660220260620240402660062040f3b040b4044fd2a9044bd0234043204604242602446fd1280220fd23f0fbb0340260330,0x20600400fd27e2332022062264fc900440320232330403402020402024460042c3fd240c3fd25824fd2654264e0c3b4fd2aafd2abc3b4fd2acfd26b62626fd27,0x1c34fd2754fc2fd28024426226fd2adfc4fd2aebdfd2affd2b0f0dc562626f0dfca4fcb4f0ef0e2e3442244262262246246e022662e16226e024624e02e24e02,0x274737374133723373227672727676127216747373747137337373767e0471737e12131712e071e277173272113377371727e11771b4b8b4b824b84264e0b422,0x6b444b8244262266226bd44bd2e64242e1624262420b4030b4035b405b405050060e065050e25220263032206020306062202660fd2b103030fd2b2565202252,0x5256500802202e200802020e1800270707070060e04040304037070040040233202200fd2b17bd7fd2b30cc82268fd2b4004803200273720323233040340402,0x30302020020020672027602286004255bd75201fd2b571205fd2b1511553393351195514158fd2b47070533955005332025052595450059e14f08131334e0f0,0x8131433443e14fb734344fd2b61134341134133413e01fccfd2b81c01fd2b91e331314213e012f08c912c021cd1c712121c51fd2ba4bd1314341443434113311,0x3c011c041141e172274fd2b674473474374b47242672447747477b8b9b97d8b9b972337322767272763e07473737423327227622647747327232337737267267,0xe147720e1300c900300b400fccfd2b8005cf06020e126006fd1290e3b800300b800370707070e0f840e07070e3a00b0300260e02060e160e2300c900cd00300d,0x800300300c9020b0020e126006fd12a0e51fd2b900c9c90bc020e116006fd12b0e170707070e0f370e07070e4600bc060022053b51fd2bb013b55f6251152b5b,0x5255b5b5161b56f6281187fd2bcb80b537fd2bdb80b53f12b5fd12cb52b5b5256f38252622b5e22b62b0b020220d23b500b5622d2b5b566334334f0844f083e1,0x44fb734e0344fd2befd2bf343e043e043e14fd2c0fd2c1c0c0fd2c2fd2c3fd2c4c0c0fd0b243e14423e142fd2c5c9c02c02fd0b1d8f8cfd12ac02c02fd0b2d24,0xfd2c74fd12d3e0434e13434343e2c0e143344334e0f08334f08334433434344cf3b14344334343e1b123e1b12fd2c8b8b12b12c9c9fd2c9f8db12b12fd2cbfd2,0xcc443e144b13e1b1fd2cdfcdb1b1c9c9fceb1b1d243e14b13b13b13b13e2b1e1433b1433b134343e14464463e1233262266226433423232632343e12e1433246,0x3342e134fd2be344334343446332426332334343b9f8db9e0d2b9b9223e122662e1663e0443e144233262266fd2d026266d2433423232433243e326262626433,0x2443e124e0634fd2bf34433434344f61334343fd2d1b9d2b94334fd2d266b943344334fd2d366fd2d443344343e24334030c9030b80fd2c0fd2c10fd2cdfcd06,0x20f84602606fd2d30e12e0026fd2d5340326260f8e6062202660fcf03030fd2d82662262e00f8e6226fd2d900f0702202e200602020e16002030c90d8032e00,0x2bc303220f8e6062626026fd2da6fd12a0f0703030fd12d0fd2c2fd2c30c9c90bc020f37602606fd2d40e12bcbc20f8e2e0626226fd2db00fd0b30622602e200,0xbc0620260fd2dc0e066002b53fd2ddfd2deb53fd2dff8db5fd2c4b5fce2b5b526f386b52626fd2d0b5e12e2b53b5322662e16e0d26fd2e0fd2e1b53b53fd2e2f,0xd2e32b5b526226262e06d2fd2e4b5b5fd0b42e2622622b52b522622662b5262b523344334434343e144bd394344343343e1923e192fd2e5fcf9292fd2e6fd2e7,0xfd2e8fd2e19292fd2e9fd2ea4f0749339fd2d999fd2dbfd2e499fd0b6343e04f0793939393e043349e14fd2eb334943390404030303040304046024044004004,0x23320fcffd2ecfd12dfd2edfd2ee0f0702620fd2dc62264fd2eb004402334422660303202323304034033062202660220202023030246004234343e144633443,0x34432434434334323326226fd2effd2e1c6fd12ac6fd2f0fd0b4d262626fd0b643434fd0b4232322332233243243e043346622662e162264633423e02e0323e0,0x2252b6b93b635b9b465b4b452b63b63225b92252b9fd2f1b632252b945b9b63b638fd2f25b4b6b95b4b8b6e0b9b6b8b65b8b65b6b95b65b6e0b9b6b8b65b6b62,0x525fd2f35b925b9b95b6b682b62b62b62b6e222b922fd2f48b6b628b6b620220306340b40b9b9f080b9b9fd2f5026303220b4b403262026b9440b903030fd2f6,0x70b97b807067600b46b800b406702720e0b90b80266202206226fd2f700fd12e02202e2006062602660e1600272743737b9468b97bd8b97fd2f88273e0727b97,0x2727fd2f9337382747b447347b837347437b87e0473737474744783347bf878bf8b98fd2fa77487347434337737bfb97bffd2fb7e18b977487b817b9b973747b,0x87e0b93e07b44774747b94413171c171e2fd2fc774117471fd2fd73474113377337473471b97b9fd2fe7e2fd2ff77471b977411727127447e00b477b977b470b,0x9757576720770e07007e1477b475767e002707e05773477267e126776fd3007e157e207cd77b907b977b477b47e0477273727e126776f967e417fd2f37bc7207,0x70e070071767e001707e157e16fd301771175b451b971b455b951155339595fd2f7335514158fd2fa731471b43114554311351fd2fc157753327257525d35457,0x7544d3fd302fd30347664423767b363237626262e26627767227c4b97b9fd2f47b372767677b967c47e0fd2fb7b3f317c4b37b36762767e0677fd2fe7c472b3b,0x3272627fd301fd30277fd1307227277b37e4fd12578737270b477b977b470b90770e070074747e1477b47e002707e0fd0bb5767fd303773742767747e126776f,0xd3047e5670e1b400300b400370707070e27070e3300b4007070e4500b0300b2fd3050e0b20fd3060e030e0fd30750e1811b411bb2bbbb2b422bb7b4b40137120,0xbb3b411bbe011bbbbb4bb7b4b4070bb3bb11bb5050e0bbb0bbb0bbbb55f0ff0fbbbbf0fb2b2f0ff0fbbfd10a0bb03bb57250350357b47503057b4005b0b0a5bb,0x5b25f0f500a5e4a5a5a5a5a5a5a55a55a5a550550aa00cd00300300b400b40e0300bb0b00b20e1b2fd13200fd133fd1330e370707070e27070e17070e5500bc0,0xfd308001175b401371b405351155b552525b5511b558701371b4011b555b551155b65b0b0b20f0f505350085b255b5e08fd132f8f0070707070e0b4003002003,0xe17070e17070e8f0f50f0f00b0b200f0f0e0b30e2b200272b303203c47b47b3030c47b45fd133f0f5b2b0b0b2e0008008b3b3c4b3cdb32b3b32c422b37c4c42,0x722b3e1c4b3b3c4b377b3e1f0ffd308f8ff0fb3b30b20b2b3b300b80e1370e070e5a00b0300d6fd30a0e010fd30b0e3cf00300300fd30c10e050500fd30d200c,0xe0e1fd30e0fd1290020011c1bb71b80701311bb1e0bb11010e01e3bbb01b0211bba1e2c11fd30f112121e3fd11201031e0fd3101031031121e57a030c17b800a,0xb0b0a11c111c1a00a5a2a03503c1afd3118ac1ac1a5a5ae001105e0a5fd312ae1c1aa2c1ac1aa2550e030e0b8010b00bc0e11b9001fd1340e030e0fd11200fd3,0x1300300300fd31470e070e610101001200bc010e1fd3150e161010010071b80701311f5cb51151e081e0b5b0b0101c101e1fd31601031e0f6210310311fd3171,0xe7b51211b51fd318fd3191121e554fd108114345fd10811343e15fd22835345fd2fc1134344133513151511fd3161e0fd31a1fd135451315151e4411fd135434,0x34113314134fd31b11fd31c4fd31d11441e243434134fd1094133123313421fd313fd31e212fd31ffd3201c512121c7141434131fd13544fd1091313343e14fd,0x22934344fd2fd11343411344131fd30d1fd3121e3fd135131431434341133113fd32111fd32241141fd323114170e0b80e130070e51c1010fd31b0fd10d00fd3,0x210b0d60200c10e0b30e3f61003003002010e3b90b9002007b3030c17b8c111fd324b3b0b0b31100b300b32b32b303203c1b3fd325f13b3c1b37b9fd2fe7b3e4,0x11fd318b9fd31cb3fd10eb3b3fd3222b32b30101c12b32b9b3fd326b3b3b9b3fd1162b32b32b3b37f9e0704707004f3b603020340f3b03003447fd2ff0704040,0xe0443340cffd327fd328fd329f020fd3130c1fd30fc10fd315fd319b9b9fd1364fd31d004402334e02fd32a603043440434330030330f61b9202fd32bfd11604,0x303020b9b90b9c10030304fd32c004e0f2011343e14fd22a3434e0fd137114344b9113434e0131fd30e1c111fd31611fd32d1e0b911fd13811411fd32343434,0x113441143314134fd32e11c1b91b91b9fd3264fd32c11441331fd0bf4112112843e1443e18484223e122862e166862e1662e08343e2463234432334334323432,0x6822682268fd1393348232323233233232e186334286334253535113311356353451133113e1464fd13a5265625611265411841225151e64121141141e221128,0x1121e153535353595e12514313e311595951195514158fd13933513431225259525958133153359e1f23b0f23b07070662a2ceb03b06262e0116116ceb0b0ce5,0x252e01262122556e1880220ce6fd13b2626680081b0b0bc1e1b03b01260121b030b03116161e061e0fd13c1b0b0170706bc121e4211bc1bc61e20fd32f112601,0x1f261e0611001e2]) c l7 n7
 have l8_2:=lSF2 rd8_2 819 rx7 (dH rP 4501 105 [0xb5b01b0511b56b51e026b01b031e026121e1b0b01121e221161151b56b51fd3301e16121e0c71e061e3623434626626fd3314643e0262e0624343464fd332434,0x3e043344632344323e22e0622662264334463234e03243e043432e14332433241132343314134463234411331132616fd333112261211fd3301161e246422626,0x23e024114e061214141214261e0414121124112141e047070707004030403060e047070e2233206e0220202620fd32f622640040233442260303342603263234,0x3003033062202660403030402020e1400270707070040304030603003447070e2233202e066060fd334226062264004023322030332032323300303306220266,0x4030304062026040e0440027007b003556b0535025e060526550fd334525650085b05b0565e1b03b05265bc52565b0b085e0252655252e0700722110220bc11,0x6bc00bc5b0b052e0b0b025566262fd3356fd13e8b0b086bc21125252e066885e1b053516b013552551152565516156fd13f51185b05b05b55b651b03b0126525,0x6535b0b0851122552655b5b5664343e24632344323e22332622662264334234263263234343e042e143324433241134115fd1241131e0519191e441e0bdb2113,0x99141e022113419121e731e1991e191fd336914463e24118fd13a32232434114632213414613312121e34341316811346323441133411438121e3fd336114121,0x128611421611410e1305f2400cefd11e002600f3f020fd3370e3cf00b4007070e2500cefd33800b1fd3390e0b10fd33a0e150e2cf0e0370e270e1500b400b030,0xd6fd33b0e0b90fd33c0e1700750e07070e27070e6370707070e27070e4b40e0d870e070e1500cefd33d00b2fd33e0e0b20fd33f0e150e0ceb0ceb0707070706,0x62a0260b036262e0fd340bc6226ceb0b0ce5ce565652622fd3400e06606e180080220622680080fd338030fd33d03707070700fd2830e0fd2d57070e256e30fd,0x341fd3420fd3436606fd344fd3450fd34603030fd3475ce566fd3486560fd341565fd0c350080660fd34966ce800806060e180084343e24fd28434344343e243,0x34f5f66fd342fd34b66fd0c3433443434343e26e1433443340e3205206f5f00fd33402060e8500b030260e02060e150e0706076e0f5f4562502202e2060860fd,0x3390fd33b0fd33e0fa67070060e067070e25220f916062202660fd34d0fd34e0f250fd34f262520f915256500802020e1800226626626262e666266f4af73fa6,0xfa666226e0226fd305fd30afd0c5fd0c562266226fd350fd351f25f252e1626262620e22206020026006fd13b0e7f880e1f8e02200bcfd342002601060e11065,0x6066001060e66641660fd3520601fd35301fd3540e5707070707070e25660fd340fd34106f910f9310fd356fd3570f600e0fd3595151e30016116800810010c,0xd03030b412202bc303220fd35a6061626021f266c70cc03030bd70707070060e067070e221bc10fd35a122621e200102202112200bc0610260fd35b0e0610010,0xe92052006fd140002600fd35c060e25006fd343002600f93026006fd35d0e150e3b4030b40370707070060e067070e2522026fd35e340326260fd35f66fd35d6,0xf9403030fd361565202650f935256500802202e20080260260e1800270072e0526526620220e08008fd33afd33cfd33ff1466772e0fd3446fd3456626fd3566,0xfd35706fd35d2026fd362fd363f16fd364622fd356550088fd365b4fd3663f393fd367b42e16e122636322662e16e0fd35d6fd368fd369fd36a3f153fd36bfd3,0x6cfb3f74f14f14266266226e0fd3002266fd306fd30bfd0c6fd0c6266262626fd3576fd1412266fd36dfd36ef16f162e662626226262626fd36f26260e9305fd,0x37000cefd371002600fd372020fd3730e0500cefd346009fd34d00f60090fd36200c80e0fd37450e180b4030b403707070700f890e0fcf7070e25fd375d502ce,0xfd37634039fd377260fd378df0f949202fd379fd37a0fd374d55ce5909fd37b50f60595fd0f4500809909e20fd37c08fd37d09090e180090eaa00b0300d6fd34,0xe0e010fd36300c80030e0d510e050500820080e38080020e2fd1450e0fd37e00350802080e28020e9800cefd34700bafd34f00fd3590ba0fd36400fd3740e0f9,0x580e050e0800b40fd37f34030fd380b4b882038406820383020cc03020bd8fd36902820fd3810fd374c8707070700fd2870e0fd2d870700fd30700fd14608ce8,0xba0bafd38280fd3598ba8fd1478d500f9580baba0bae180080ba0ba0fd38300fd38408fd38500f1585e211556525611665116511852256fd3485266fd3866fd3,0x875611665fd37b118fd3825165611fd35a61e52112211221181e261161e25e17070560565160125525e1b5fd34b5526115516156fd14151185e06520126510fd,0x35c565008125152556e1535370705fd2d95505c85140135525e134359fd35011511fd36d5514158d5005ce520126510fd372525fd3885819515005fd38988fd3,0x8a0e8a00b0300d6fd3510e010fd36e0e3d510e0be850e08020080e18080020eca00b0300260e010600fd37c0e030e0c800300300fd38b10e0fd3890500fd38c0,0x6620e080e46060fd14000206007007b00388fd38db08380fd38e58850e02208226228b0f36b0668ce2a28b03b08268bc822688fd37db08b038e1228e0202086,0x860e820034002600c800400300cc00fd35b02060e040e0fd383080c850fd370080e080060fd38f2060080e02060e380e4300bd00300c800fd390fd391005c806,0x20e126006fd1480e6a00b0300260e01060e030e0fd38410e0fd38a0060e16083c33667070fd30e82e083438261108f9481fd39201fd39388fd3698816186fd3,0x6f8814188fd3851221588fd13b58fd3948e226286e0802026686002e000234343e24234632343e1233262266226433423232323e22e143324332b411bb1bb995,0x1fd124113141fd1491121bb119fd37b11221e0df1e4bb191e3f171191131951e091fd3951e5bd1e04177bebb71fd14b07013bb11bb1010e01e1f171e1bbb01b0,0x211bba1e2be1fd396112121e3bd01031e0bd1031031121e5811bb2bbbb28bbfd397bb6611bb6611bbbb11bb21bb18fd37b18fd39811fd35b61e2fd39511fd0cd,0x12bbfd39926bb211221122161bb66fd39a68611662e01e2613163411611613e24343e22434432434e0343e24632344323233262266226232323232e1b4b8b4b8,0x26b42b462264b4226b4b8b4b8266262266226fd39bfd39cf95f952e66262e1626262620b4030b40370707070060e067070e2522026f5f340326260fd35a60622,0x2660c803030d55652262520fd35a5256500802202e200802020e180028afd091ae266a2a68b4a3fd39db4a36a2ae22aa282626fd39e8c8a38d58482268c8aaf,0x5b82a2a22a322a32a2ae06aa68422a32e38a2a22862e1662e086aa6266fd0ccfd38755655656fd35a525256112656118fd39e1fd0cc15122161211611fd0cc1e,0x151155652511651185151e6211221181e15534355fd39b55251451355c85e03391151195514158c85e495e2a525122519fd39f525958a551195ad5559e17a030,0x87fd39c00ab0b0a11811bea00a8ac877bea5a5a01108be5ad55a8ae28aa28a8aa25500fd0af0030e0b4020b0020e12b900fd3a0fd3a10e47070e170707070e27,0x70e4fd0cc00fd3a20e1cd0e01fd2b90bc0200fd1f10016001fd12b0e4300c9010b00bc0e11b9001fd3a30e170e070e210010e1300cd0e0c90b10bc0b10e1b1f,0xd3a400fd3a5fd3a60e370707070e27070e37070e3500fd3a700bcb0b0bc220260b032e1fd3526e0262fd3a86fd3a9bcb0b0bc0070706bc1121bc1fd3522620e4,0x220611bcbc00bc66bcbc0020e2120bc00fd32f0016001f260e6100b030260e116001fd3aa0e510e011010e0fd14c0b90b90fd3a4122026606220fd35361f266c,0x70fd0d30fd3ab0fd3ac0fd3ad70707070060e067607060e121610fd353122621e2001022026112620060610260fd3ae0e061600611fd3a01fd3a51e121612160,0x1c51160161e170706670701e421e121bc110f9311260e01001611601fd3af1061fd3b01e00010fd0630fd3a10fd3a30fd3a616616e006fd3a8fd3a90fd3aa660,0xfd354fd13b0f900fd3b10fd3b20fd3b37070707070700fd2880e0fd2da0e11e161fd33510fd354166fd0cc6100161fd14d10fd3b416fd3b0010010660600fd3b,0x50fd3b60e0fd3b70e210b00bc0e11fd3ab001fd3b100fd0cd0030e0bd0e3fd14e0e1fd3b800100110010bc200bc0100fd3b90e1df0e1610010e1cc0e21fd3ba0,0xbc0200fd3bb0016001f260e410b00bc0e11fd3ac001fd3b20e0300df0e11010010010e310030bc090e11fd3ad001fd3b300cc0e0df0e5100100100120bc0e0f6,0xe0601010e1fd3bc0100fd3bd001b5151121e0b512151e061e0c71e17070661121bc110f93112601e0001e121e161e061fd3be11]) c l7 n7
 have l8_3:=lSF2 rd8_3 819 rx7 (dH rP 4934 66 [0x131511f171e0319151e0d31e0f1811cc1e0417070fc3fd2db1fd1500021bc110f60112601e6910011fd3bf11fd3c01fd3c1110e210b00bc0e11fd151001fd152,0xe030e0bd00cc0030030060e5101e00e010200bc010e1fd3bb0e161010010e4100b0300260e116001fd1530e030e0fd15400fd3c200300300fd3c30e71010100,0x1001120e0bc00100fd3c40e1fd3c50e161010fd1550010600b003bcfd3c6fd3c7b0bc3bc0df7007bc11fd3c80e0220bc11622bcb0b0bc2e0b0b028866262fd3b,0x56fd1568bcb03b0fd3bc8fd1396bce0118282fd3bfbc20206e08fd3c9bc86bc0e1122060200626020f930162021fd3af0e170707070e27070e221610f9312262,0x1e20010220211220062660fd3ca0e06100166fd3cb26626626116fd3cc2e26626116fd3cd1fd3a21fd3a7122161211626121fd3b01e1f9f11fd06626626fd30,0x11166fd30811fd15721611fd3be1161e2211221161fd3ce1e060e22030200cc00400300c80e126006fd1580e040e0c80e3fd28a0e1fd2dc010dffd3cf0fd3d00,0x10680fd3c000bc0fd3d120600bc60060e01060e01060e2660e21660bc0600df44030f6001fd3ae01fd3b600fd3b93030fd3bd70707070e27070e281810f601f,0xd3d28fd3d3fd3d401e2fd3c100fd0cf10bcfd3d56fd3d60611bc80fd3c408fd3c90fd3ca10fd3d7fd3d80661fd3d900fd0d7100300df00300cc0e31fd3ba001d,0xf0bc0200fd35b0016001fd1550e410b0020e116001fd1590e030e0df0e110100bc010e11006fd3da00600626010fd3db202026010606fd35b0e11220bc020160,0x1fd3b7003030707070707070e22181e3001211220081001131c31e03121801c511fd3dc01f2611f181e061e0f1811f0e1e0416670701fd15a1e021e0f2611fd3,0xdd1e2211bc611601fd3ca102161161fd3ce61fd3d911001e0001e055355b95b552525fd3de5c7c7511851f6271b4511faa55fd2bc115e0b55b17b1575f055778,0x5b155fd3dff01f01fd3e051f62101311515b51e5b45b0b0101501e0001e651515151e6b511fd3e1151131e2b512121fd3e21e4fd15b1e0fd3e371b4151fd0ad1,0x15fd2bd1e3515171571e0771e2fd3e411fd3e5b5b01b0511b56b51e0261b031e026121e1b0b01e851b56b51f3c1e16121e0c71e061e365e170705655255255b5,0xf3c55261156fd14151185e0652126510fd35f5650081152556e11b5151121e2b512151e061e0c71e170706611216110fd35f11261e0001e461e061fd3e6110b4,0x3030b402120616026303220fd35f606162021f266c70fd3e703030fd3e870707070060e067070e221610fd35c12601e2001022021122006061602660fd3e90e,0x61001511551155fd2e01511311db51515151e0db1e151515151e0f0d11fd15d1e0fd3ea1e3fd3eb1181fd3ec815b4131b45351155b5595fc495b5fd2e1511b5,0x51fd31618f0a1fd3eddb521353125f9412521fd3ee1fd3efdb1fd3eafd15e51515151e0d311f0d11f3d11f0e9e2fd3f011d3991fd3f118fd3f291d319fd3f38f,0xd3f411fd3f591e17070fd28db55118118b0b0101801e1fd15d1031e0fd15e1e7b5121181fd3f681121e7b5fd15b115fd3f71131e2b512121fd3f81e38118fd28,0xefd2e21181818181e0fd0a811fd3ea1e0fd1601e3fd3f911fd3fa1e0b4b5fd3fb3413fd3fcfd3fdb4b81213141612b5313ba21fd3e7ba212fd3fefd3ff1c5131,0x21c71fd3ead38118b5e1fd22cf8ab5bab5fd2e3fd16111b5811881818181e0fd15e11fd0a81f1011f101bab5bab5bafd40011fd161b58118ba1fd1611bafd401,0x81181fd16011fd1601511351155fd2e41511d31141131121151315151e341e0f101151515151e161e0db1e7fd4021181fd403817070fd290b55118118b0b0101,0x801e1f3d01031e0fd15e181e7b5121181fd40481121e5fd3dfb5fd3e4b5f21b5fd163b52b5622b5f35b526e022b56b5e12e16c744b53262b5f3c3b53266226fd,0x3ebfd3f0b5b5fd3f9fd40026c76c766262b5fd330b5266226fd402b5b5f922662262622b526262e062b5fd40526b562b5270706b5b51511b5112b0b0101201e1,0xfd3f101031e0f3c10310311fd4061e7b56b51fd4051121e081166161121e1f3c1e16115b585b05381fd407b01385f3c51151182268816186f3c228b0b5b06b58,0xb52b621b03b012682268388fd3f2b08b038118228e0b5b52121668b58b5266266266c7c726e0266c726e0262e062662626fd3e0c4fd3e1fd3e5c4fd0bcf6cf50,0xfd0bcfd0bc2662662266f8ffd318fd0defd0de2e1662662626fd3e66fd3ecfd3f3fd3f6fd0dffd3fafd401266262626fd3befd403fd404dede2e262662627070,0x5b558662e033250f9418fd40858fd40910fd3e70126210fd3e98688fd3f408048518f3d58fd40a1e08228e02b58fd40b28686e08118816186fd40c2266211286,0x1b51501311fd40d01311fd15d1e2b512181e061e0fd15d1170706b5112b0b0101201e1fd3f501031e4b511b5161121e23e35339595fd40e511fd40f58fd10331,0x471b4311455451fd1081577533b27fd410575b25fd4115857754884151131e2319191fd4121e441e0bd71b4131411541e151fd16477513171571e477114fd413,0x15353535359553e3115959511958fd13933134312252595259581153359e11134115fd4141131e2519191e441e0bdb211399141e02211349121ea991e191fd41,0x591535370705fd2e55e1255d55534359fd41611511fd41758d5005ce5919fd418510fd378595fd41958115005fd41a88fd41bfd41011bb9951fd41c113141fd1,0x651121bb119fd4181221e0df1ed91131951e091fd41d1e5bd1e0415534355fd41e55c855c8533911511958c85e295e2a52512219fd41f525958115a559e11315,0x1121e2319151e0d31e0fd42011cc1e0417070fc6fd2e61fd0640091bc110fd378119fd41f1e60011fd42111fd4221fd423110b403030b40312061402bc303920,0xfd378c80fd4241fd42526021fd426fd427fd4280cc03030bd707070700fd2930e0fd2e77070e291bc10fd37219fd39f01e20010990911990fd4290bcfd42a0fd,0x42b109fd42c0fd42d0e0fd42e1001511351155fd2e81511211f1051315151e2f101151515151e0d31e0fd3ef11f0e1e3fd42f1181fd4308113151121e2319191,0xfd4311e3fd411113fd294fd2e91fd166119131fd419191e0fd3ef1e0db11fd0a91e4fd432fd4331e1b43313fd434b413121614123313921fd4249212fd435fd4,0x361fd3efd31c513131c7fd1d8113e2fd22efd295393fd2ead311331fd31a13fd1669131fd3881911db11db1e0fd16711fd0a99393911331fd43713fd4389119f,0xd439fd43a11fd43b91fd1601e0d37070535399440050219fd43c59fd43d102233202209229cc4519fd43e59fd43f1400cc99339119e014198fd44039939e3593,0x4395fd44125291fd44221295fd443511599339119e014198fd444b23b2349e044332434392292299229fd168449433fd168933994fd4459e1b23b23535349e04,0x43352219fd44659fd44712e013431229229fd42f9fd3f029229f924519f1859fd4481e0fd4029433f92119e1339914198fd44999311391fd44a19e0494411434,0x113e24fd29639344113314134133921312fd41afd37c191fd4291fd3f11e0fd4371fd16949131fd389191e4411fd1699349fd44539fd44a113434491194fd44b,0x1149141e04334343384bd63492384bd348434434934fd44c39348434438343e24f8b39344393e1923439fd41528fd37d99fd421fd42a8fd3f299fd432fd43893,0x439fd336899fd3bf899fd0d4939393939e17070535399fd31bfd16a00299250f9412252210fd424012e010fd42b9229fd16bba5151e0fd16b00fd16b93939911,0x9981199119e05934395fd44d25291fd44e21295fd44f51159339119e114198fd450c4b3c4b399fd3029fd31cfd16cb3b32992912e019fd42cfd4309fd3f32922,0x9deba11fd4039fd16db3b3de9e019199fd451970705353fc74844800233250c818652210cc0126210fd42d822fd43988518bd58d51e0808048938498fd452394,0x9811811fd4539e014149894984fd413884fd07f89449844fd45484fd22ffc8994fd2ebfd30399484494484988bd66928cc89fd41d292fd422fd4238fd3f499fd,0x433fd43a948988bdc8bd8fd4558cc89fd3959fd3c0fd3c1899fd0d5944fd456fd4579fd458849e54e0899fd4599e113414314f1711f1714113414344c8114114,0x41134113e24fc939344113133913e01fd41b129211fd3f51e0fd43b9131fd38a191e29393911391195934395fd45a25201bd21205c8501bd105c893391191199,0x8c870709948002332012e010fd42e92298811804089e01918113fca45113181121318121e0d311611211c51e061e0fd16011f0e1e0bd11f101e4911341188119,0x1fd45181e60e818010fd16b0e0ba00b0d60200be0e0b30e3fd13b003003002010e3be0be002007b3030be7fd45b8be1fd1521be8fd45cb3b0b0b311008008282,0xb303203be8fd45dbeb377b3e111fd404befd16db3e0bab32b32b30101be2b32beb3fd45eb3b3beb3fd1412b32b32b3b370707070040304030fd29d0e047070e2,0x8334068bd820cc0befd39680fd3bb8be8fd16e8c8004802334e02fd45f6030340434330030330fd13bbe202fd460fd141040303020be0be0030308fd46100488,0x113e24fcb343481134113314134813181811f3d11f101e0fd15111fd0e71f0e4434381134411433141348118be1fd1511befd45e8fd46111481331fd16f41123,0x1312fa0f4b11fd06dbb2bbbb2fd462b4131cdbb36622bb6611bbbb11bb221bb12122661216161e061fd43e1e0cc221312bb3226262261126211bb6412e013161,0x212161bd13131cc211261121e15b453535b452252a3532253225264562252665fd43da3538fd4635fa155fd17055a5a56a5a65a5a5a5a52a5225625665625665,0xfd43fa58fd1712a2a2a2ae22e18aa28aa2040303048fd43d0bd8cc0fd4642203e002030302048602e00602270707070060e0470700400402332022082268fd44,0x4803202323320023020206004086004234343e24234632343e1233262266226433423232323e22e143324332543354335353e25635345353e552343433262,0x5622526656225266543e1845343e0265225265256533823232323e22e183328332]) c l7 n7
 have l8_4:=lSF2 rd8_4 819 rx7 (dH rP 5140 98 [0x14331344133123313221622126616121216141313144113e246323441133113213e01612e01e6232321133113211241121e1b4b8b4b824b8426b462244b4226b,0x444b8244262266226fd44144fd1722e64242e162426242f4c11bcfd465b4131cdbc32bcbc26622bc6611bcbc11bc12e11bc12612e01e02121e22213bc3126613,0x22161fd4666c7121626161bd13131cc2e2112211bc211261121e15b4535b4535e265256256652565ce58522526fd331353262656225366562252665fd4438353,0x8fd467526fd331526252252652252658582e66282e1826282624343e24632344323e2233262266226433423232323e22e143324433248343e246323484334433,0x43233434343423432682268fd4438bd8fd4688cc82268fd44434348fd173232322334226633232332344fd4693243484223e12e186323422862e1662e0863234,0x22f6e4fd0e842442662246fd46a4fd46b4622424fd3324266226fd46cfd46dfd46efd17362262e24fd4692642e16242e2622670407626263e0262e0624040464,0xfd4694647070060e047070040040e04004022062264fd445004e00404fd46f02020600400600404600424400240225b4b63b635b452252b6fd3333b632626562,0x25266b632252645fd447b63b638fd4705f4db65fd174b6e256b65b665b65b6e252b6fd333b62625625665625665fd448b6b68fd1752b62b62b62b6e22e18b6b6,0x28b6b62843e1448fd4478bd8cc8fd47122343e02626862e1663e122442e08343e24632344323343343234326822682268fd449334823232323323432432e1863,0x342863342411323434632344113341143314134216161211fd40511611fd44a1141e0411fd4722262623e02241124e0642112461142461142164fd4731141414,0x121124612243432343e043344632344343e0433426f186262343266226fd474fd3f0fd475fd476fd477f9243434f9226422626224e13e12343e0462632342334,0x263e144fd47334346262463342e1143434134fd4784c9133123313421fd3c2ba212fd479fd47a1c512121c7141434131fd16944113e24fd2a034344113311341,0x3e01fd38c1ba1e3fd1691314314344fd46f34fd4721134341134ba11ba41141fd47b114170707070040040060e047070e223320fd37cfd47cfd47dfd47e00262,0xfd3c462264c800440234226600342602632343440330620660220202002002464fd176004247070707004030403046fd2a1004047070e223320c8fd47ffd480,0xfd481d50fd3c202620fd3c562264fd44b004402334422603033426032632343003033062202660403030202020030304600424113e2463234e01143411331413,0x4213161211fd3f111fd4821e0611fd17711411fd47b23426322611234246fd4731143434466116221612646114213312214121124641134413143e3463234411,0x33113133221312612e01e02121e031312213e0126612e0161612121614131314234263261134341134211241121e1543354335353e25fd2a335345353e552343,0x4334fd13a25fd38eb7252fd483fd4845f3cb7252fd485fd178523e1845343e04fd13a5b75fd3c85b75fd0d854338443434343e2b7e18fd486334883387070040,0x304037070060e047070e3fd38efd487f17fd488fd4890df2332022062264fd44c0044023303220330622026602030304033203232330030202040e044600423e,0x24838fd4863443846632e0324232443423468343e284344346323443232343268fd37d88fd48a882626fd3c982262234226323232323e18622662e133434338f,0x3d3483443423463846632e0324232448343e2463234843443432323432682268fd3f288fd48b882626fd0d4232322342263243243862662e062263e070707070,0xb4030b403060e067070e226820f948c78fd48c0c502620fd3ca822680080263fd48d422660302202e2060860fd48e66fd48f60220260260e18002b4b8cdb826,0xb8b426b462264b4226b4b8b4b8266262266226fd44dfd45bfd179fd1792e66262e1626262625b4535b4535e265256256652565fd32458522526fd49034532626,0x562626526fd3cc6562252665fd44f83538fd4915665625262526fd3cc56256658fd45c5fd17a82e66282e1826282628b3fd17b82b3b326622b368b4b33fd492b,0x483622b38b3b382b38282626fd3cd8fd44f8bd8fd4938cc82268fd45088fd17a82e3b33fd49442266832e2b362868422b332e3822b322862322662e0862b3622,0xb3626626f18266262e062662664423662b3632366f4eb3fd17cb32b3b326622b36fd495c4b3fd496c4b3e0fd326b3b3fd0be2b3b3262626fd3cefd497fd3f3fd,0x498fd499fd49adefd451b3fd45eb3dede2e2b32b32b362b36e026e0fd49b2662b362e10e080800340026003003020fd49c00f83070700400b40e385080800304,0xb20fd49d0080e0b20fd49e0e380e070707070e030e17070e270e0b40e040070e1fd49f50fd3970fd45400304b20fd4a00040e0b20fd4a10e3fd4a20e98003400,0x2600cc00fd42d020fd4a300fd38380c850fd375080800ce0fd4a490fd4a50080e090fd4a60e380778bbfd49fbbfd2a4fd2ec707080c8810cc0110fd3d2008fd1,0x7d88c88e0bb8fd4a7be8fd4a8bb2323fd47c81188d5811fd4a98802160132be118822dd886080428fd0ea7804087fd4aa00233288bd08262804822fd4ab82208,0x48775a5afd2a5fd2ed50fd375880f950880fd3d48dd88fd4558e0a8fd4acb78fd4adafd47d8aa8b78fd4ae88f06aa88fd0eb5b45fd4af34535fd4b0b4b85fd3,0x75c852a353b7253f06fd398252d5d5445fd409b7252fd4b1fd4b252a353865f7055fd17e55a5a5fd2a6a5afd2ee5a5a5a5a5a5b75fd370f06fd3985fd3cffd3d,0x3fd3d05fd40ab75dddd5d5a58f95b7af06ab7ab7ae0fd47eaafd48ab7f06b7f068aa88aa87070040304030fd2a70e0470707070e3fd4a48fd4a78fd4ac0fd0db,0x6fd39980fd3d58334868fd0da8fd456004803346460fd4b36606fd4b4fd4b506403040606043030643433040348fd4b6004843434fd2a834343e14343e2fd38,0xf66fd3d14334fd40b66fd0da4fd457334e03346e143344343e24fd4b7334470607626284e102202e20608670700fd49d040fd4a004060e067070e3fd4a58fd4a,0x88fd4ad0f2502620fd3d682268fd45800f258044062202660220202024040286006224626626262e646266fd1e64fd17f46622466224e262266226fd45244f25,0x2e1624262420e88800880808003042060060fd4b320600800200fd4b8060020e026006fd48f0e58070078fd158dd82332e10220e02e006048fd49eb3fd4a1b36,0x677fd4a6fd4a9fd4aef166fd3d788fd459f162b3fd4b4fd4b5266b366b3b306fd48f202622002b3b3268fd4b968fd4bab4b33b33fd4bbb4fd4bcfd409fd4bdc7,0xddc5fd4befd4bf22b33b3322b332e1646fd48f62e03b3366fd1e7b3fd180b32b3b326622b366fd304226b3e22b3b3262626fd3d86fd40c2266fd453b3b3f162e,0x6b362b3626226262b326fd1812b326834364707084488181e08e723842863232344242811086816012e18816186fd18122021601fd4b8266214142002e004042,0x84fd18282442844fd4a28466224684fd4c086224248288f3d88f0e82626fd3d98fd3f488fd4c1882626fd0d5244fd4b6fd4b726842e2442842622624e0886e02,0xe18262e06fd4b982266fd4c22e162264e034343e24234632343e1233262266226433423232323e22e14332433214331344133123313221622126616121216141,0x313144113e2463234411331132131612e01e4313123232113311321124411241e141313344fd4c3c9131433443e14fd2a9343441133113133413e01fd390fd39,0x11ba1fd3ba1e2f171314314213e012f17bd12ba21cc1c712121c51f17413143414434341133113ba11ba4411441fd4c411417070707004030403060e047070e2,0x23320c88bd8d50cc02620fd35b82268c8004802334422660303202323304034033062202660220202023030286004213414311fd4c4141134143446122114261,0x2144113e246323441134113213161211fd3f511fd4c51e0611fd183232321313324114361212e016126133b4b8fd023b82442b462244b4226b444b8244262266,0x226fd45a44f952e64242e1624262420b4030b40370707070060e067070e2522026fd4c634032626060624030fd3db6062202660c803030d556520262520fd3db,0x5225265c8008f5b02202e2008020206006080021181182332822c63e388b91144c3431471b4341fd137185858e33b234e087c678c6fd495847788b2778181e23,0x12121fd4c71131e441e0611c3471b413141e141fd1841e5b21134114717fd0c11fd496fd4c01771e07718113fd2adfd2ef5118181121318121e0c511fd16011f,0xd16011f1811fd3ed1e29118fd47411881191fd49781e681fd2aec6811881131881e0f181e0c51e1f0d1e3f0e8118fd475121131881181fd498811281e2db1e26,0x1131e541e02113411c6fd4c81e1341126112611fd4c9fd4ca11c71e061e041e041e0681fd2afc6511b61881e0fd3ed1e0db1e1fd1851e1fd186811b6fd476118,0x81181fd49981e7b4b6fd4cb34135fd4ccb4b81fd3edd312b6fd4cd3413b7fd4ce261fd393b7fd4cf2612fd4d0fd4d1fd4d2fd4d3131db2121f1044121f103131,0xdb665f7211fd187b6e25fd2b0b65b6fd2f0511b6b61fd32d1b6fd18851b615fd394151fd3dd1db1db11dbdb1f101f1011f10f10b7b6b7b6b7fd47711fd189b6b,0x61fd4821b6fd48bb71fd1891b7fd49a8fd4c111fd4c581e183c33667070fd32e88181e08e52384286326286e08112e086fd1812e11601fd48e26686002e00021,0x31c61e2312181121e061e041121e0416670701c61e52116611601fd48e12161161fd49b61fd4c211001e00010b403030b40fd3931f170f261fd4d4026303220f,0xd48e603162021fd18a440203030670707070060e067070e2216101201e200102202112206066061602660fd4b80e061001]) c l7 n7
 have l8:=(LNa (LNa l8_0 l8_1) (LNa l8_2 (LNa l8_3 l8_4)))
 have l9:=lSF2 rd9 313 rx8 (dH rP 3908 111 [0xb4c9c94e0b464e1b86b4b8b86b46b8f19b4b8b86b46b8f3eb4b84e1b8f2744f09b4c94e1f284b84b4b84b44f1ab44b44e0f994b84f9a44fd1a9f65f9bf3ff66f,0x40f01f01f96f4144fd10af674f294f684f014e2f42f01f01f1bf2a44f69f6a44f0144f0944343443e14f4334344f2b3434343e044c944334f11fb1f2cf1cf44b,0x9b9fd1134334343434344f2d3446344f983446343434343443434343e2f75b9b9f2e433443343442634263434426342634263426343434343443433443434463,0x2344323e2233262266226433423232323e22e1433243324f283434344343434e0f7934344f1d3434343e0443344f0934344f45f4666f1ef4766fd117433434e0,0x344fb234f4834343e14f9d3446344f98344634343434346e143344334b466b4b8b8f09b4c9b8f2fb464b84fd18d446b86f1f4e0b4b866b46b8f30b4b84e1b8fd,0x1ceb4b84f43b4b84cf464f794b846446b4644f12f13b4b846b464f614b84f9e4b84f3b6446f2066f4afb366f97f9f44bd64646464e26e1f21446f6c446b8fd1d,0x8b8fd1d96fa0f4bb86fa1f12f13f6db866f4cb8f6eb8fd1e06f4df6f6f4e66fa2f7066f97fd1e6fd1e7bdbd6e6f716fa36e1f726fa46f4f6fd12864343e24462,0x434344f6d4323e2233262264f0934344f31622643342323343434342323e22642e1433226342634343434344332b46b8f73266f09266f7426242426244262626,0x262644246fa5b44b442442b4624e06b4224e2244262266226fd1f144fd18e2e64242e162426242344344f50344f0934343434e0b834e06d034e0f98f98343434,0x344f1a344c93434343434e0f12f1334e064f76344634343434344334f7766f78fd1f666fd12a433443434343e26e1433443344f324fa74e1f12f13f7346fa84f,0xd1fafd1fb4e16446f3366f34f7a66fd12af7b44fd12d64646464e26e1f51446fd201446b466b4b8b9f09b4c7b9faab464e166b4b866b46b9f7c4e0b4b84e1b9f,0x35b44f2bb4b84e0f1d4b84b4b84b44f76446b464e1f524b846446f7d66fabd066f96f5444fd0bb64646464e266d066f55fd20a446d044634e0b8344bd3434343,0x4344b83446344b834463434e0344b83e043434b83434434334434344334f56fd20cf81f57f24fd132fd132fd133433443434343e04334f58fd132fd132f59433,0x443344f9934343e14f9e34344f523434344343434e0334fd212f7ef5afacfadb9b9fd1344f7f334e0f0934344fae43434343e34343434fafb9b9fb043344fb63,0x434464f82334e0f9834344634426446b824f9a4fd190424426622466224e526626262626262626262644246fd21d4fd21e4e02662266226fd21f44fd1912e642,0x42e1624262424343e343434344f4d34344343e24fd21e434e164fd22066f83fd22266fd13c433434e0344fb734f843434343e044f37344634e0f63f6334e06d0,0x34343434346e14334433434343434e063443446344f383446344fd193343434344343e24f6f34344343e244344fd13a4f5c66fd228fd22966fd13e4334434343,0x43e26e14334433426464fd18d2466b8f094e0266262626262626262626464fd22a2466f00f00fd1a94fd104424426622466224e2264e0fd13a462266226fd22b,0x44fd169226262262e0626424fd22c2e162426242fd22db8fd22e4fd22fb8cf4f65f11cfcf6f46fd11e6f20f4e66f77f33f7d66fd129f56fd212fd145fd1456e2,0xfd230fd2314fd232fd23346fd2346fd235f85f5efb8fd239fb96e1fd23bfd23cfd23df86fd23f4c84fd240fd2416fd220f5c66fd2426e0f85f5efba66fd13bfd,0x244fd245c8c86e6f876fd2476e1fd2486fd2496fd24a6fd1486f9bfb1f08f08266266226e0b86f092426646fd24b6226fd20cf7efd195fd19526626fd242626e,0x1fb866226fd24cfd24df17f172e262426242e2626266262e066fd24e262626262626e0f00f0024664fd24f26626226e04f092466b8fd25066fd2512624242626,0x6262626262664246fd252f3ff2cf02f02266266226e0226f81f5afd196fd196266266266fd25366226fd254fd255d5d52e66262e162626262c9c9fd2564fbb4f,0xd258b86e2fd2594fd25a466f85f5efd251f26c76fd25b6d066fd25cfd25df63f63dfbdfd25e4fd25f4fd260f00f66f1cc9c96f1efd1206f4afa266f78f34fab6,0x6fd12bf57facfd14efd14e6f83fd2286f85f5e6e0fd2536fbc66f26fbdfd263dfdf6e6fbe6fd2656fd2666e0fd267fd268fd2696fd26a6fd26bfd26c6fd1556f,0xd26db8fd26e4fd26fb8f624f40f44fd121fd1216f47fd1226fb3f7066fd1f6f7ad066f62f24fadfd15bfd15b6e2fd2704f3c466fd271fb96e1fd272fbfc7e0fd,0x274fd275fd2764fd15d4fd277fd2786fd222fd2296fba66fbc6d06e0c7c7fd279fd27af3df3d6e2fc066f3c66fd27c6fc166d066fd27efc26fd2806d06fd15d6,0xfd281b844fd282b844f414fd1244e2f9ffd1e64fd1f14f7bf544d34e0f7f44fd1084e0fd28364e1fd2846f88f86f896fd2876fd288fc3fd28afd275d36d36fd2,0x8bfc4bde0fd21f44fd22bfd244fd24cfd254fbdfd279d3d3f184f004e0bdbdfd28d4fd28e4f8a4d34e0fd29044fc5fc6d3d3fd293fd294fd29544fd296f8bfc7,0x44d34343e24fd1e734344343e343434344334fd245fd24dfd255fd263fd27afd151fd151fd1524f00434e1bd443434343e34343434fc8fd151fd151fc943344f,0xca3434464fd29c334e0f63343446344f674fd197426446b82424426622466224e2266fd29d6fcb26244262266226fd28d44fd198266244262626262644246fd2,0x9f2462624262e0624242e1624262424343e04334463234344fd18d3434344fd2a04323e223432662264fd2a134344fd2a26226433424624343442323e0434326,0x42e143322634263434343434433226464fd18d2466b8fd2a3266fd2a4266fd2a52662442626262626464fd2a62466fd2a7fd2a8f294fd199424fb2426e022466,0x224e224fb742662266226fd28e44fd16826242462e24fd2a92642e162426242343434343426342634424634263426343434344343e24632344323e2233262266,0x226433424342462632343e12e143324332f684fd19a426446b82424f48426e022466224e2266f636fd2aa2624f8442662266fc02266f8a44fd19b26626262626,0x2442644246fd2ab262e06246262424fd2ac2642e162426fd2ad24264343343434343e14632344323e22634342623432662266226433434426342634263426343,0x442323232334434342e1433243324343e24f7134344343343343343434344334f8766fbefd27c66fd1534fd290334e0f0034344fd2ae4344fd2a934fd2ac3434,0x34434343446e14fd2af334e0fd2b03434464fd2b1334e0fd1934fd1933434464d034434344fd18d34344fd19c344fd2b2344f00344342634263426342634e034,0x3e24632344323e2233262266226433423426326323434343442e14332433234343434344f00344fd2b33443446344fd2b43446344fd19334e0343e24fa334344,0x34334334343434fd22cfd24766fd265fc166fd1564fc5334e0343434334343446e14fd2b5334e0fd2b63344f42f75fd10dfd10d26626b824266466226e0226f5,0x8faffd19dfd19d26626fb926266c762626fd2666226fc6fc8fd16bfd16b262426242e662626626e0fcc24642626626266262626226e04f982466b8fd2b8266f6,0x3266fd2b9262424262662662664246fd2baf1bf2efd10efd10e266266226e0f552266f59fb0fd19efd19e266262626fd2676fd27e2266fd293fc9fd16dfd16d2,0xe6626262626e02626fd2bb2626f2a4fd1254e2fd2bcb844fd2bdb844f21f72464f51fd20a464e26446fd2bef86fd2bff00fd2c0fd2c1c8bdfd2486fd24e6fd26,0x8fd269fc266fd158fd294fd29544c8c86644fd2c2fd2c366fd2c4fd2c54464646464e0fd2af44fd2b54e0f8cfcc6e1fd2c7fd2c86e4464e066fd2c9f8d44fd17,0x664343e24632344323e344fd19c3434344fd2cb23326226622643344f0034344fd2cc23232323e343434342e1464342426443322634342634434343434344fd2,0xcd344f0034343434e0fcd34e06d034e0fd19ffd19f34e0343e24fa434344343e24334fd24966fd26afd28066fd1594fd296334e03434343e043346e144344644,0xfce334426464fd19c2466b8fd2d0266f00266fd2d12624242624426262626e0fcdf694fd1a0424426622466224e2244262626fd26b6226f8b44d52e64242e166,0x244646242f6a4fd1a14e2f6cf4f464fd201fd2d2b844fd2d3b844d0464e0f8244fd1376446fd24a66fd26cfd2d4fd275fd2d5f63f8efcff18c7d06d06f18f18f,0xc74fd29c4f3df3d6464664466446fd2ad46d04e0fd2b144fd2b6fd2d8fcc66fd2d9fd2da6e1d066fd2bbfd2c9f8d44fce64e06e0464e066]) c l8
 have l10:=lSF2 rd10 40 rx9 (dH rP 62 63 [0xf19f3ef09f09f27f28fd18dfd18df1af99f9afd1a9f65f9bf3fd0f98f98f66f40fd19cfd19cf41f67f29f68f42f1bf2af69f6ad0d0f63f43f2bf00f00f11fb1f,0x2cf1cf44d0d0fd193f2df75f2ef79f1dd0d0f45f46f1ef47fb2f48d0fd19fd0]) c l9
 exact lSr2 rB l10
def T_raw:=8642688940840386252
def wit:Circuit:=⟨[⟨.or,[0,5]⟩,⟨.and,[2,4]⟩,⟨.or,[7,3]⟩,⟨.or,[2,6]⟩,⟨.and,[8,9]⟩,⟨.and,[0,1]⟩,⟨.and,[11,3]⟩,⟨.not,[12]⟩,⟨.and,[13,10]⟩,⟨.and,[4,5]⟩,⟨.not,[15]⟩,⟨.and,[1,16]⟩,⟨.or,[17,14]⟩],18⟩
theorem wit_legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxHeartbeats 0 in
theorem wit_ok:∀ x:Fin 6 → Bool,wit.eval (List.ofFn x)=fO T_raw x:=wOK wit_legal (by decide +kernel)
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) 13:=⟨wit,wit_legal,by decide,wit_ok⟩
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) t):13 ≤ t:=by
  by_contra! hlt;exact tS2 (T:=T_raw) (Tp:=rT) (V:=13) (p0:=2) (p1:=50) (p2:=58) (p3:=59) (by decide +kernel) (by decide +kernel) rB (by change Lw true R6 rT 11;exact rL) h hlt
end PEqualNP.Outside.V_meta_130481__k13
theorem PEqualNP.Outside.V_meta_130481__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8642688940840386252 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8642688940840386252 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_130481__k13.upper, PEqualNP.Outside.V_meta_130481__k13.lower⟩
