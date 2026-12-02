import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128714__k13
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


def WD:=[[0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0xcccccccccccccccc,0xffff0000ffff0000,0xffffffff00000000,0xaaaaaaaaaaaaaaaa,0xaa00aa00aa00aa,0xffaaffaaffaaffaa,0x5555000055550000,4278255360,0xffffff00ffffff00,0xff550000ff550000,0xffffffffff00ff00,0x8888888888888888,0xff000000ff0000,0xaaaa0000aaaa0000],[0xaaaaaaaa00000000,0xffffaaaaffffaaaa,0xff55ff00ff55ff00,0xf0f00000f0f00000,0xff00ff0000000000,0xffaaffaaff00ff00,0xf0f0f000f0f0f000,0xcccc0000cccc,0xf000f000f000f000,0xffff00aaffff00aa,0xcc00cc00cc00cc00,0xcc00cc00cc00cc,0xc0c0c0c0c0c0c0c0,0xffaa0000ffaa0000,0xffffcc00ffffcc00,0xffaaffaa00000000],[0xffff00000000,0xcccccccc00000000,0xff55ff5500000000,0xcc88cc88cc88cc88,0xff88ff88ff88ff88,3435973836,0xcccccccccc00cc00,0xf000f000f000f0,0x5500550055005500,0xf0f00000f0f0f0f0,0xaaaa0000aaaa,0xc0ccccc0c0ccccc,0xf0fffff00000000,0xf0f0f0f0f000f000,0xff000000ff00,0xffaaff00ffaaff00],[0xffffff00ffff0000,0xaa00aaaaaaaaaa,0xf0f00000f0f0,0xeeeeeeeeeeeeeeee,0xffffff00ff00ff00,0xcc00cccccccccc,0xf000f0f0f0f0f0,0xff00ff00000000,0xffff000000000000,0x5050505050505050,0x22aa22aa22aa22aa,0xa0a0a0a0a0a0a0a0,0xff000000ff000000,0x2222222222222222,0xaa00aaffaaffaa,0xff00ffffff00ff00],[0xcc88cc88cc00cc00,0x880088cccccccc,0x88cccc0088cccc,0xff88ff8800000000,4042322160,0xcccc0000cccc0000,0xff0000ffff0000,0xfff0ff00fff0ff00,0xffffffffffff0000,0xf0a0f0a0f0a0f0a0,0xaa00aa00aa00aa00,0x88008800880088,0xf050f050f050f050,0x33ff000033ff0000,0xf0f0c000f0f0c000,0xff00aa00ff00aa],[0xaa00aa00000000,0xfffffffff0f00000,0xcc44cc44cc44cc44,0xaaaaaaaa00aa00aa,0xa000a0f0f0f0f0,0xaaa0aaa0aaa0aaa,0xf0a0f0a0f000f000,0xffffff0000000000,0xfff0fff0fff0fff0,0xc0c0c0c0c0c0c0c,0x4444444444444444,0x3030303030303030,0xffaa0000ffaa,4289396650,0xffff0000ff00,0xffff0000ff000000],[0xf0f0f0f000000000,0xf080f080f080f080,0x7777777700000000,0xff00ffccff00ffcc,0x3333333333003300,4294901760,0xe0e0e0e0e0e0e0e0,0x7777000077770000,0x44444444cccccccc,0xaaaaaaaaaa00aa00,0xff00ffaaff00ffaa,0xaaaaaaaaffaaffaa,0xfafafafafafafafa,0xf0f0f000f000f000,0xffffaaaaffff0000,0xffff0000ffffff00],[0xaaaa00aaaaaa00aa,0xfcfcfcfcfcfcfcfc,0xffccffccffccffcc,0xeeaaeeaaeeaaeeaa,0x880088cc88cc88,0xcccccc00cccccc,0xaa00aaff00ff00,0xcc88cc8800000000,0xaa000000aa0000,0xf0f0f0f0f000f00,0xf0f0a0a0f0f0a0a0,0xffaa3322ffaa3322,0xf0a0f0a0f000f00,0xaaaaaa00aaaaaa00,0xffccffcccccccccc,0x7070707070707070],[0xffaaaaaaffaaaaaa,0xffff8888ffff8888,0xff55ff0055550000,0x55550000ffff0000,0xff00ffff00000000,0xff55000055550000,0xee00ee00ee00ee,0x3300330033003300,0xdd55cc00dd55cc00,0xccc0ccc0ccc0ccc,0xa0a0f0f0a0a0f0f0,0xfffff000fffff000,0xff55ff55ff550000,0xffffff55ffff0000,730144440490,0xaaaaffaaaaaaffaa],[0xfcccfcccfcccfccc,0xaaaaaa00aaaaaa,0xffff0000ffffcccc,0xa000a0f0a0f0a0,0xffff000000ff0000,0xffaaffaaaaaaaaaa,0x3322332233223322,0xcccc8888cccc8888,0xaa00ff00aa00ff00,0xf00ff000f00ff00,0xaaccee00aaccee,0xf0f00000f0f0c0c0,0xffffffff00aa00aa,0xa0a0a0a0a0a0a0a,0xf0a0f0a0f0a0f0a,0xddccddccddccddcc],[0x8888888800000000,0xff00aa00ff0000,0x3322332233003300,0xf0f00000f0f0f000,0xaaaaffffaa00ff00,0xcccccccc0000cccc,0xfcfcccccfcfccccc,0xfffffffff000f000,0xaafaaafaaafaaafa,0xffffaa00ffffaa00,0xffff5500ffff5500,0x55ff000055ff0000,0x5555550055555500,0xfaaafaaafaaafaaa,0xaaaafafaaaaafafa,0xffaa0000ff000000],[0xf0f03030f0f03030,0xff77ff77ff00ff00,0xff55cc00ff55cc00,0x5555440055554400,0xffffcc88ffffcc88,0xaa0000ffff0000,0xaaaaaaaaff00ff00,0xffffaaaaff00aa00,0xf0f0f000f0f0f00,0xffff0000ffff00,0xfff0fff0f0f0f0f0,0xaaaa0000aaaaaaaa,0xeaeaeaeaeaeaeaea,0xee00ee00ee00ee00,0x7700770077007700,0x440044cccccccc],[0xff88ff88ff00ff00,0xff008800ff0088,0x55550000ff55ff00,0xa0a0aaa0a0a0aaa,0xffff333300000000,0xffaa00aaffaa00aa,0xf0a0f000f0a0f000,0x8888cccc0000cccc,0x5555ffff00000000,0xffccffccff00ff00,0x55005500ff00ff00,0xff000000ff00ff00,0xffffffffaaaaaaaa,4294967040,0x3232323232323232,0xaaff0000aaff0000],[0xeeeeaaaaeeeeaaaa,0x5555aaaa5555aaaa,0x4444cccc4444cccc,0x88888888cc00cc00,4287168392,0xffaa0000ff00,0xff77ff7700000000,0xffffff0000ff0000,0x3f003f003f003f00,0xffffffaaffff0000,0xaaaa0000ffaaff00,0xff00ffff00ff00,0x5555555555005500,0x33003300ff00ff00,0xdd550000dd550000,0xa0aaaaa0a0aaaaa],[0xff00ff000f000f00,0xcc00cccccc00cccc,0xc8c8c8c8c8c8c8c8,0xaaeeaaeeaaeeaaee,0x88cc88cc88cc88cc,0x55550000ddddcccc,0xffffffaaff00ff00,0xfff5fff5f0f0f0f0,0xffaaffaa33223322,0x33aa33aa33aa33aa,0xffaaffaaffaa0000,0xf00000f0f0f0f0,0x5555ffff5500ff00,0x5555550055550000,0xfff00000fff0000,0xff00ff00ff00],[0xffff0000fffff0f0,0xffffffff00f000f0,0xffffffffc0c0c0c0,0xe0e0e0e0e0e0e0e,0x4c4c4c4c4c4c4c4c,0xff0cff0cff0cff0c,0xf000f000f000f00,0x8888cccc8888cccc,0xa0f0a0f0a0f0a0f0,0xff00aa00ff00aa00,0x5050000050500000,0x5f5f00005f5f0000,0xaa0aaa0aaa0aaa0a,0xff55ff00ff550000,0xffffffaaffffff00,0x8800880088cccc],[0xff55ff0000000000,4283825920,0x80808080f0f0f0f0,0xffaa0000ffaaffaa,0xffffaaaa00ff00aa,0x55000000ff0000,0xf0fa00aaf0fa00aa,0xffff00000f0f0000,0xffddccccffddcccc,0xaaffff00000000,0xffccff00ffccff00,0xaaaa0000ffaa0000,0xf5550000f5550000,0x88888888cc88cc88,0x55550000ff550000,0xffffaaaaffff00aa],[0xcccccccccccc,0xf0f0fffff0f0f0f0,0x50505050f0f0f0f0,0xdcdcdcdcdcdcdcdc,0xecececececececec,0xfa00fa00fa00fa,0xf030f030f030f030,0xd0d0d0d0d0d0d0d0,0xb0b0b0b0b0b0b0b0,0x2a2a2a2a2a2a2a2a,0xf300f300f300f300,0x5544554455445544,0x5500ff005500ff00,0x5050f0f05050f0f0,0x50f050f050f050f0,0xffc0ffc0ffc0ffc0],[0xaaf0fa00aaf0fa,0x2222aaaa2222aaaa,0xff000f00ff000f00,0xffccccccffcccccc,0xfaa0faa0faa0faa,0xf0affaa0f0a0f0a,0xf0f0c080f0f0c080,0xaaffff00aa00aa,0xff55aa00ff55aa00,0xffffffaaff55ff00,0xff00ff0033003300,0xa0a00000f0f0f0f0,0xff55ffffff00ff00,0x55555500ffffff00,0xaaff0000aaff00,0xf0a0f000f0a0f00],[4289396480,0xfaf00000faf0000,0xfffff050fffff050,0xffff00aa00000000,0xff00fff0ff00fff0,0xffffff5500000000,0xffddffddcccccccc,0xffff5555ff005500,0xff00ff00ff000000,0xff00ff00ff0000,0xfafaaaaaf0f00000,0xffffff33ff00ff00,0xa0aa00aaa0aa00aa,0xfffffffff0f0f000,0x55000055550000,0x5555000055ff0000],[0xffffffffcc00cc00,0xaaaa2222aaaa2222,0xc0c0c0c000000000,0x3333ffff00000000,0xcccc4444cccc4444,0xa000a000a000a0,0xffffffff00cc00cc,0x5555555555550000,0xaaaaffffaaaaaaaa,0xffa0ffa0ffa0ffa0,0xf4f4f4f4f4f4f4f4,0x5454545454545454,0x5504550455045504,0x4400440044004400,0xbbaabbaabbaabbaa,0xaaffaaaaaaffaaaa],[0x5555ff005555ff00,0xaaaaff00aaaaff00,0x33ff22aa33ff22aa,0x3333222233332222,0xffffccccffffcccc,93458488382720,0x44cc44cc44cc44cc,0xfafaaaaafafaaaaa,0x4444000044440000,0x3f3f00003f3f0000,0x3030f0f03030f0f0,0xf0f0f000f0f0f0,0xeee0eee0eee0eee,0xff88ffccff88ffcc,0xaa22aa22aa22aa22,0x30f030f030f030f0],[0xcc44cc00cc44cc00,0xff88ff8833003300,0x550000ffffff00,0xf0f0f000f000f00,0xfff5ff55f0f00000,0x7777333377553300,0xa0a0a0a0f000f000,0xc0c0ccc0c0c0ccc,0xf080f080f080f08,0xff00ffaaff00ff00,0xf0f00000f0f0f0a0,0xa0aaaaa0a0a0a0a,0x3377337700000000,0xc0c00000f0f0f0f0,0xcc44cc44cccccccc,0xffffff55ff00ff00],[0xaaffaaaa00ff0000,0xffffcc44ffffcc44,0xff5f0000ff5f0000,0xff0000aaff0000aa,0xf0f0f050f0f0f050,0xffffffffff550000,0xff003300ff003300,0xaa00aacceeccee,0xaa00aaf0faf0fa,0xff55ff55ff00ff00,0xffccff00ff00ff00,0xcccccc00cc00cc00,0xffaaff0000000000,0xffffffffff55ff00,0xaa00ff00000000,733007751850],[0xffffaaaaffffaa00,0xaaaa0000aaff0000,0xaaaa0000ffaa,0xaaaaaaaaaaaa0000,0xaaaaaa00aa00aa,0x8888000088880000,0xffff0000ffffffaa,0xf0f000000000,0xcccccc00cccccc00,0xff00000000,0xcccc0000cccccccc,0xaa00aaffff00aa,0xffff000033330000,0xfff0fff0ff00ff00,0xf000f00ff00ff00,0xff00ff00fff0fff0],[0xffffffff0000ff00,0xff33ff3300000000,0xffffffff00ff0000,0xaaaa0a0aaaaa0a0a,0xaa00aaaaaa00aaaa,0xaaaaaaaaaaaa,0xf8f8f8f8f8f8f8f8,0xff30ff30ff30ff30,0xcc0ccc0ccc0ccc0c,0xf2f2f2f2f2f2f2f2,0xa8a8a8a8a8a8a8a8,0xf3a2f3a2f3a2f3a2,0xf5f0f5f0f5f0f5f0,0xbb00bb00bb00bb00,0xaeaeaeaeaeaeaeae,0xafaaafaaafaaafaa],[0xf010f010f010f010,0x7030703070307030,0x8888ff888888ff88,0x55dd00cc55dd00cc,0xffff2222ffff2222,0xff330000ff330000,0x5f005f005f005f00,0x7070303070703030,0x4c4c0c0c4c4c0c0c,0xfc00fc00fc00fc,0x3300ff003300ff00,0x3333000033330000,0xa000f0f0a000f0f0,0xf333a222f333a222,88304527626320,0x55ff00aa55ff00aa],[0xf0500000f0500000,0xf0500000f050,0xaa88aa88aa88aa88,0xf0c0f0c0f0c0f0c0,0x2232223222322232,0xddddccccddddcccc,0xccfcccfcccfcccfc,0xff0f0000ff0f0000,0xff005500ff005500,0xffff0faaffff0faa,0xcccccc88cc44cc00,0xddddcc88dd55cc00,0x3388338833883388,0xf08ff880f08ff88,0xc080c080c080c080,0xff55ff0077553300],[0x800080f0f0f0f0,0xaa0000ffaa0000,0xff55000000550000,0x880088cc00cc00,0xa000a0f000f000,0x880088c0c8c0c8,0xf0f0fff0f000f00,0xff55ff00ff00ff00,0xf0f0f030f030f030,0xff55ff0000550000,0xcccccccccc44cc00,0xfffffffff0f0c000,0xff77ff00ff77ff00,0x7777770077777700,0x88ff888888ff8888,0xeeaacc00eeaacc00],[0xf0f0c000f0f0c00,0xffff3333ff003300,0xff88ff8888888888,0xff44ffccff44ffcc,0xf0f05050f0f0f0f0,0xaaaaeeee0000cccc,0xcc88ffaaffaa,734433836970,0x44004400cc00cc,0xc080c080f0f0f0f0,3431517320,0xffaaffee0000cccc,0xf0a0faa0f0a0faa,0xf0f00050f0f0f0f0,0xff44ff44ffccffcc,0xaa0000ffaaff00],[734422695850,0xff550000ff55ff00,0x5555ffff55550000,0xff00aaffffaaaa,0xff55ff00ffffff00,0xffffff00ffaaff00,0xff550000ff55f050,0xffff0088ffff0088,0xff770000ff770000,0xcc44cc4400000000,0x33bb33bb00000000,0x33bb000033bb0000,0xffff00a0ffff00a0,0xff55ffff00000000,0xff55ffffff550000,0x33ff00aa33ff00aa],[0xf0f00aa0f0f00aa,0xff00aaffff00aa,734439342250,0xffff00aaffff0000,0xff550000ffff0000,0x3f3fffff00000000,0xc0ccccccccccccc,876186697932,0xf000f000f0,0xffaaff00ff00ff00,0xffffaaaa33332222,0xff00aa00000000,0xffffffff00ff00aa,16711850,0xff00ff5500000000,0xaaaa0000aa00],[0xaaaaff00ffaa,0xffffaaaa55550000,0x8800cc008800cc,0x30f030f0f0f0f0f0,0xc000c0f0f0f0f0,0x8888cccc8800cc00,0xcc00cc00cccccc,0xfff0ff00f0f00000,0xf0f00000fff0ff00,0x1155000011550000,0xf0f3fff00000000,0xcc00cccccc00cc00,0xff33ffffff00ff00,0xffff0aaaffff0aaa,0xf555f55500000000,0xfffff000f000f000],[0xf00ff000f000f00,0xcc00ccc0ccc0cc,0xffffff000f0f0f00,0x8888cc888888cc88,0x88cccc8888cccc,0xaaaa0000aaaa00aa,0xffff0000ff00ff00,0xa0a0a0a0f0a0f0a0,0x8888cccc0088cccc,0x888888888888cccc,0xffaaaaaaffaaffaa,0xaa00aaaaaa00aa00,0xffaaffffffaaffaa,0xaa000000aa00aa,0x5500555555005500,0xffffc0c0ffffc0c0],[0xffffffff0000cccc,0xf0f0f0f030303030,0xaaaa00000000,0xaaffaa00aaffaa,0xffaa00000000,0xf0f05050f0f05050,0xffff555500000000,0xffff0000aaaa0000,0xffff0000aaaa,0xffff00aa00aa00aa,0xf0f000a0f0f000a0,0xc0c00000c0c00000,0xcc000000cc0000,0xcccc000000000000,0xf0f0000000000000,0xcccc0c0ccccc0c0c],[0xffff0f0f00000000,0xf000f0f0f000f0f0,0xff000000000000,0xf0f0f0f0f0f0,0xaaaa000000aa0000,0xaaaa000000aa,0xcc00cc0000000000,0x33ff33ff00000000,0xcc00cc00000000,0xff00ff00ffccffcc,0xffff00ff00000000,0xcccccccc00cc00cc,0xcc00cc00cccccccc,0xffaaaaaaff000000,0x22222222aaaaaaaa,0xff0000ccffcccc],[0xff0cffccff0cffcc,0xff0fffffff00ff00,0xcccccccc0c0c0c0c,0xff00ffffff000000,0xff0000ffffff00,0xffffff000000ff00,0xaaaa00aa00aa00aa,0xc4c4c4c4c4c4c4c4,0xa2a2a2a2a2a2a2a2,0xa0e0a0e0a0e0a0e0,0x88c888c888c888c8,0x55000000550000,0xfbf0fbf0fbf0fbf0,0xfca8fca8fca8fca8,0xfcf8fcf8fcf8fcf8,0xff44ff44ff44ff44],[0xfa00fa00fa00fa00,0xfffafffafffafffa,0x500050005000500,0xfcf0fcf0fcf0fcf0,0xf0fcf0fcf0fcf0fc,0x5550555055505550,0x8800ff008800ff00,0xeeeeee00eeeeee00,0xeeee00eeeeee00ee,0xee00eeeeee00eeee,0xdddddd00dddddd00,0x2222ff222222ff22,0x22ff222222ff2222,0xf0f0a000f0f0a000,0xddcc5500ddcc5500,0xe0a0e0a0e0a0e0a0],[0xbbffaaaabbffaaaa,0xe0e0a0a0e0e0a0a0,0xeeee0000eeee,0xffcc0000ffcc,0xffff3300ffff3300,0xe0f0e0f0e0f0e0f0,0x1100110011001100,0x5000500050005000,0xbabababababababa,0x4444888844448888,0x5050a0a05050a0a0,0xf0f0a0f0f0f0a0f0,0x44cc00cc44cc00cc,0xf0a0a0a0f0a0a0a0,0xff22ff22ff22ff22,0xff0aff0aff0aff0a],[0x7733222277332222,0x6666666666666666,0x7777222277772222,0x10f010f010f010f0,0xee0eee0eee0eee0e,0x2222f2f22222f2f2,0xaaccaaccaaccaacc,0xaa00faf0aa00faf0,0xccaaccaaccaaccaa,0xff33aa22ff33aa22,0x7050705070507050,0x55f5000055f50000,0x1010101010101010,0x2020202020202020,0xdddd0000dddd0000,0xffffa0a0ffffa0a0],[0xeecceecceecceecc,0xcceecceecceeccee,0x88aa88aa88aa88aa,0xc0f0c0f0c0f0c0f0,0xeeeee000eeeee000,0xeee0ee00eee0ee,0xeeeeee00eeeeee,0xff222222ff222222,0xdd00dd00dd00dd00,0xff00cc00ff00cc00,0xfff8ff88f0f00000,0x88008800000000,0xcccc0088cccccc88,0x88cccccc88cccc,0xcccccc88cc00cc00,0xf0f0f0a0f000f000],[0x880088ffddcccc,0xff88ffcc00000000,4287168460,0xff88ffcc0088cccc,0xff773333ff003300,0xff5fff000f0f0f00,0xfff5ff55f0f0f000,0x8800cc0088cccc,0xff00ff5500ff00aa,0xaa00ffff00ff00,0xaa00ffff55ff00,0xff00aa00550000,0x7777332277553300,0x55ffaa00ffff00,0x55aa555555aa55aa,0xff88ff88ff88],[0xaa008800aa0088,0xffff8888ff008800,0xffff888800ff0088,0xf080f080f000f000,0xf080f080f000f00,0x88ff888800ff0000,0xcc44cc44cc00cc00,0xff77ff77cc00cc00,0xf7f77777f0f00000,0x77ff777700ff0000,0xffaaffaacc00cc00,0xffffcc8800000000,0xff00ff88ff00ff88,0xffff337700000000,0xffff0000ffffcc88,0x3377337733003300],[0xf0a00000f0a0f0a0,0xf0f5f000f0f5f000,0xf0affff0f0a0f0a,0xffaaffaa0000ff00,0xffff00aaffffffaa,730144505770,0xf0a00000f0f0f0f0,0x3fbf3fbf00000000,0xf0f0c040f0f0c040,0xffbbff00ffbbff00,0x30b030b0f0f0f0f0,0xc8ccccc0c8ccccc,0xfafffff00000000,0xffafff00ffafff00,0xc8c0c8ccccccccc,0xf0fff050f0fff050],[0xfffff050f050f050,0xf050fffff050f050,0xa00000f0f0f0f0,0xff5500aaff5500aa,0xffff00aa0f0f000a,0xffff00aaff000000,0xffff00aa00ff00aa,0xcccccccc0000cc44,0xf0f000a0f0f0f0f0,0xffff00aaff550000,0xcc440000cc44,0xffffffff0088cccc,0xff77333300000000,0xff550000fff5f0f0,0xaaffff0000ff00,0x88cccccccccccc],[0xa0f0f0f0f0f0f0,0xffaaffffff00ff00,0x88cccc0000cccc,0xf0f00000f0f0f050,0xff55ffdd0000cccc,0xffff00a0fffff0f0,0xff5f00000f0f0000,0xaa0000ffffff00,0xffffff5500ff0000,0xffaaff00ffffff00,0x88c0c80088c0c8,0xffff00aa0faf00aa,0x88cc880088cc88,0xffff00aaffaa00aa,0xf0a0f000f000f000,0xf555fffff000f000],[0x55555555ff00ff00,0xff55ffffff55ff00,0xffccaa88ff00aa00,0xccff88aa00ff00aa,0xcccccccccc00cc44,0xf0f0f0f0f000f050,0xcc0088cccccccc,0xf000a0f0f0f0f0,0xf0f0f050f000f000,0x55555500ff55ff00,0x8800cccccccccc,0xa000f0f0f0f0f0,0xf0f0f0f0f050f000,0xdd55cc0055550000,0xff77ff3355550000,0xaa88ffccaa00ff00],[0x77553300ff55ff00,0x55000000dd00cc,0xffddffccddddcccc,0x8800cc8888cccc,0x2222333322003300,0xf0b0f0b0f030f030,0xcc8ccc8ccc0ccc0c,0xfffaffaafff0ff00,0xf0affaa0f00ff00,0xcccccc88cccccc00,0xf0f0f0a0f0f0f000,0xcc88cccccc00cccc,0xf0a0f0f0f000f0f0,0xaa00aa00aa0000,0x55005544ff00ffcc,0x20a020a0f0f0f0f0],[0xdd55dd00dd55dd00,0x22ff22aa22ff22aa,0x30f00000f0f0f0f0,0xf0c0f000f000f000,0xf00030f0f0f0f0,0xf0f0f030f000f000,0xf0f0f030f000f00,0x30f03030f0f0f0f0,0x888cccc0888cccc,0x8880888cccccccc,0xff0ffffff000f000,0xff0cffcc00000000,4279041996,0x8aa88aa08aa88aa,0xff0cffcc0c0ccccc,0xf3f33333f3003300],[0xcc0ccccccc00cc00,0xaaaaaaa00aa00aa,0xaa0000aaaa0000aa,0xccccccccc0c0c000,0xff55ff0055555500,0x88880088cccccccc,0xa0a000a0f0f0f0f0,0xff00aaaaffaaaa,0xf00000f0f0f000,0xfaf0000afaf0000,0xffddccccddddcccc,0xc0c0ccc0c0ccccc,0x8888cccc8800cccc,0xf0f00000f000f000,0x8888888800880088,0xf0f0f050f050f050],[0xff0affaaff0aff0a,0xafaaffaaafaaafaa,0xa0aa00aaa0aaa0aa,0xc0cc00ccc0ccc0cc,0xcc0ccccccc0ccc0c,0x77ff000077ff0000,0xff88ff00ff88ff00,0xf888f888f888f888,0xf8f88888f8f88888,0x88888888f8f8f8f8,0xff888888ff888888,0x7777777777007700,0x88888888ff88ff88,0xffff888888888888,0x7777777777770000,0x88888888ffff8888],[0x8888ffff88888888,0x4c4ccccc4c4ccccc,0x5f5fffff00000000,0x44cccccc44cccccc,0x44cc44cccccccccc,0x50f050f0f0f0f0f0,0xffffaa00ffff0000,0x55ff0000ffff0000,0x55aa55aa55aa55aa,0xaa00eeccaa00eecc,0xfaf0aa00faf0aa00,0xaaffaa00aaffaa00,0xffffaa00aa00aa00,0xaa00ffffaa00aa00,0xcc880000cc88,0xffffffffcc88cc88],[0x44cccc0044cccc,0x55ffff00000000,0xff55ff55aa00aa00,0xf070f070f070f070,0xc040c040c040c040,0x30b030b030b030b0,0xcc440000cc440000,0xcc4ccc4ccc4ccc4c,0xff5fff5f00000000,0xc8c0c8c0c8c0c8c,0xf050f05000000000,0xfaf0faf00000000,0xcc44cccccc44cccc,0xf050f0f0f050f0f0,0xcccc0088cccc0088,4294901930],[0xff5500000000,0xcccccc44cccccc44,0xa0f0f000a0f0f0,0xff55000000000000,0xf050f050f0f0f0f0,0xffff000000aa0000,0xffff000000aa,0xccee00aaccee00aa,0x5500ddcc5500ddcc,0x5500ffff55005500,0xffffffff5500ff00,0xaa000000ff00ff00,0xaaaa0000eeeecccc,0xfaaaf000faaaf000,0xaaaa0000fafaf0f0,0xffaaff00aaaa0000],[0xaaaa0000aa000000,0xcc008800cc0088,0xcc00cc44cc00cc44,0x50005000f000f0,0xeeaaeeaacc00cc00,0xfaaafaaaf000f000,0xaaaaffaa0000ff00,0xffff3333aaaa2222,0xffffff00aaaaaa00,0x2aaa2aaa2aaa2aaa,0x3fff00003fff0000,0x3fff3fff00000000,0x80aa80aa80aa80aa,0xd050d050d050d050,0xffff22aaffff22aa,0xdd55dd5500000000],[0x22aaaaaa22aaaaaa,0xaaaa8800aaaa8800,0xffffcc0000000000,0xcc00ffff00000000,0x22aa22aaaaaaaaaa,0x33ff0000ffff0000,0xfcf0cc00fcf0cc00,0xffffcc00cc00cc00,0xcc00ffffcc00cc00,0xaaaa0088aaaa0088,0x88aa00aa88aa00aa,0xffaaff22ffaaff22,0xaa00aa88aa00aa88,0x5500554455005544,0xf000f0c0f000f0c0,0xff00ffcc00000000],[0xaa88aa00aa88aa,0xf000fcccf000fccc,0xccccf0f0fcfc,0xff00ffcc0000cccc,0xccccff00ffcc,0x88aa88aa00aa00aa,0xaaaa8888aaaa0000,0xcc00cccc00000000,0xff000000ff00cc,0xffffff00ff33ff00,0xf0f00000fcfccccc,0xffffff0033333300,0xc444c444c444c444,0xaaaaaaa0aaaaaaa,0xccccccc0ccccccc,0xfffffffff0000000],[0xfffffff00000000,0xaaaa0aaaaaaa0aaa,0xaaa0aaaaaaaaaaa,0xccc0ccccccccccc,0xfffff000ffff0000,0xfff0000ffff0000,0xf000fffff000f000,0xa2a22222a2a22222,0xf3003300f3003300,0xffffffff0c0ccccc,0xf3f3333300000000,0xa00aa000a00aa,0xaaaaaaaaa0a00000,0xa0a00000aaaaaaaa,0xc0c00000cccccccc,0xf0000000ff00ff00],[0xf0fffff0f00ff00,0xffaaff0affaaff0a,0xaaa0aa00aaa0aa,0xccc0cc00ccc0cc,0xffffff0fff00ff00,0xa0aaa0aa00aa00aa,0xffffff00ffff0f00,0xff0000f0ff0000,0xff000000ff00f0,0xffffff00ff0fff00,0xff0000f0fff0f0,0xaaaaaaaaaaaaaa,0xcccccccccccccc,0xf0f0f0f0f0f0f0,0xfafafaaafafafaaa,0xf0f0fff00000000],[0x4444cc444444cc44,0x5050f0505050f050,0x5555ff5500000000,0xaaaa00aaaaaaaaaa,0xf0f000f0f0f0f0f0,0xcc0000cccccccc,0xcc44cc4444444444,0xf050f05050505050,0xffff00aaffffaaaa,0xaaaaaa00aaaa0000,0xf0f0f000f0f00000,0xcc00cccc0000cccc,0xffff5555ffff5500,0xffffff00ff00,0xaaaa00aaaaaa,0xaaaa0000aaaaaa00],[0xaaaaaa00aaaa,0xaaaa00aaaaaa0000,0xcccccc0000cccc,0xff00ffccffccffcc,0xaaaaaa00aa00aa00,730155581610,0xff55ff55ff55ff00,0xffaaff00ffaaffaa,0xfafaaaaafafafafa,0xc0ccccc0c0c0c0c,0xfff0ff00fff0fff0,0xcc000000cc00cc,0xf000f0f0f000f000,0xf0000000f000f0,0x8080808080808080,0x8800880088008800],[0xffffffff88888888,0xa000a000a000a000,0xa0a00000a0a00000,0xa0a00000a0a0,0xa0a0a0a000000000,0xaa000000aa000000,0xaa000000aa00,0xaa00aa0000000000,0x55ff55ff00000000,0xffffffff55005500,0xaaaa000000000000,0xffffffffaaaa0000,4294945450,0xffffffff55550000,0xff00ff00aa00aa00,0xff00ff00aa00aa],[0xc000c000c000c000,0x3f3f3f3f00000000,0xcc000000cc000000,0xffff00ccffff00cc,0xffffffffcccc0000,0x30303030f0f0f0f0,0xffffccccffff0000,0x33330000ffff0000,0xf0000000f0000000,0xf0000000f000,0xf000f00000000000,4026593280,0xfff0fff00000000,0xffff00f0ffff00f0,0xff0fff0f00000000,4042260480],[0xffffffff0000f0f0,61680,0xa0a0a0aaaaaaaaa,0xc0c0c0ccccccccc,0xfffff0f0ffff0000,0xf0f0000ffff0000,0xaaaaaaaa0a0a0a0a,0xff00000000000000,0xffffffffff000000,4278190080,0xffffff00000000,0xffffffffffffff00,0xcccc00cccccc00cc,0xf0f000f0f0f000f0,0xff0000000000,65280],[16711680,0xf0f0f0f000f000f0,0xaa00aa00aaaaaaaa,0xf000f000f0f0f0f0,0xffff00ffffff0000,0xff000000ffff0000,0xcccccccccccc0000,0xf0f0f0f0f0f00000,0xccccccccffffcccc,0xf0f0f0f00000f0f0,0xff00ff00ffffff00,0xff00ff000000ff00]]
def WP:=[[18,17,16,21,19,0,22,6,7,20,5,4,3,24,2,23],[25,26,8,27,30,29,31,32,28,35,39,36,40,38,42,33],[44,34,43,48,49,45,53,51,55,56,54,58,50,47,57,59],[60,62,61,65,66,37,69,70,71,67,41,72,46,73,74,76],[78,77,75,64,80,52,81,82,84,86,85,89,90,68,83,91],[79,93,63,92,95,94,96,88,100,87,101,99,102,103,105,106],[107,108,98,109,110,104,112,114,111,116,117,119,120,121,97,118],[113,125,124,132,129,130,131,133,134,135,115,127,136,137,140,141],[142,123,143,126,147,128,150,151,153,139,149,138,144,154,161,162],[163,157,158,166,167,169,155,170,171,156,146,164,173,174,159,152],[160,176,177,178,172,122,181,182,148,184,175,186,187,168,188,189],[190,191,192,194,195,196,197,145,179,199,180,200,201,202,165,204],[205,206,207,209,198,211,213,214,215,216,217,218,203,221,222,223],[224,225,226,227,228,229,231,210,232,212,183,235,236,237,219,238],[239,240,220,242,243,244,185,245,247,248,249,250,251,233,252,253],[254,255,257,259,260,261,262,263,264,265,266,267,268,208,193,269],[270,230,271,272,273,274,275,234,277,278,280]]
def s0T:=0xacacacacacacacac
def s0E:=[(0,4,5),(1,0,2),(2,1,5)]
theorem s0B:bOK s0T R3 s0E=true:=by decide +kernel
def s0t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[2,3,5,7],[0,1,4,6])
def s0C1:=t16 s0t.cuts
def s0P:F (F Nat):=[]
def s0d2:=mD WD WP 4 4 [12309]
set_option maxHeartbeats 0 in
theorem s0L:Lw true R3 s0T 3:=by
 have tp:TP true R3 s0T s0t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s0T s)
 have c:=mDC2 s0B tp 0 15 4 4 16 4369 65535 [4,8,32,128] [1,2,16,64] s0C1
 have l2:=lSF2 s0d2 0 [] (dH s0P 0 0 []) c (LN0 true s0T 1)
 exact lSr2 s0B l2
def s1T:=0x2c2c2c2c2c2c2c2c
def s1E:=[(0,4,5),(1,0,2),(2,1,5)]
theorem s1B:bOK s1T R3 s1E=true:=by decide +kernel
def s1t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[2,3,5],[0,1,4,6,7])
def s1C1:=t16 s1t.cuts
def s1P:=[[0,1,2,3]]
def s1d1:=mD WD WP 6 12 [0xf345fd12315]
def s1x1:=t16 s1d1
def s1d2:=mD WD WP 11 21 [0xde15f060b1f07b3f02b3]
def s1x2:=t16 s1d2
def s1d3:=mD WD WP 4 4 [12309]
set_option maxHeartbeats 0 in
theorem s1L:Lw true R3 s1T 4:=by
 have tp:TP true R3 s1T s1t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s1T s)
 have c:=mDC2 s1B tp 0 31 3 5 32 1057 32767 [4,8,32] [1,2,16,64,128] s1C1
 have l1:=lSF2 s1d1 0 [] (dH s1P 0 0 []) c (LN0 true s1T 0)
 have l2:=lSF2 s1d2 2 s1x1 (dH s1P 2 2 [1]) c l1
 have l3:=lSF2 s1d3 4 s1x2 (dH s1P 4 4 [291]) c l2
 exact lSr2 s1B l3
def s2T:=0x2e2e2e2e2e2e2e2e
def s2E:=[(0,0,1),(1,0,2),(2,2,6)]
theorem s2B:bOK s2T R3 s2E=true:=by decide +kernel
def s2t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[1,2,3,5],[0,4,6,7])
def s2C1:=t16 s2t.cuts
def s2P:F (F Nat):=[]
def s2d2:=mD WD WP 4 4 [12309]
set_option maxHeartbeats 0 in
theorem s2L:Lw true R3 s2T 3:=by
 have tp:TP true R3 s2T s2t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s2T s)
 have c:=mDC2 s2B tp 0 15 4 4 16 4369 65535 [2,4,8,32] [1,16,64,128] s2C1
 have l2:=lSF2 s2d2 0 [] (dH s2P 0 0 []) c (LN0 true s2T 1)
 exact lSr2 s2B l2
def s3T:=0x6e6e6e6e6e6e6e6e
def s3E:=[(0,0,1),(1,0,2),(2,3,7)]
theorem s3B:bOK s3T R3 s3E=true:=by decide +kernel
def s3t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[1,2,3,5,6],[0,4,7])
def s3C1:=t16 s3t.cuts
def s3P:=[[0,1,2,3]]
def s3d1:=mD WD WP 6 14 [0x3fd2575fd25805]
def s3x1:=t16 s3d1
def s3d2:=mD WD WP 12 22 [0xf07305f61b33c5b1f233b1]
def s3x2:=t16 s3d2
def s3d3:=mD WD WP 4 4 [12309]
set_option maxHeartbeats 0 in
theorem s3L:Lw true R3 s3T 4:=by
 have tp:TP true R3 s3T s3t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s3T s)
 have c:=mDC2 s3B tp 0 7 5 3 8 4681 32767 [2,4,8,32,64] [1,16,128] s3C1
 have l1:=lSF2 s3d1 0 [] (dH s3P 0 0 []) c (LN0 true s3T 0)
 have l2:=lSF2 s3d2 2 s3x1 (dH s3P 2 2 [1]) c l1
 have l3:=lSF2 s3d3 4 s3x2 (dH s3P 4 4 [291]) c l2
 exact lSr2 s3B l3
def s4T:=0xe8e8e8e8e8e8e8e8
def s4E:=[(0,2,3),(1,1,3),(2,1,5)]
theorem s4B:bOK s4T R3 s4E=true:=by decide +kernel
def s4t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[3,5,6,7],[0,1,2,4])
def s4C1:=t16 s4t.cuts
def s4P:F (F Nat):=[]
def s4d3:=mD WD WP 4 4 [12309]
set_option maxHeartbeats 0 in
theorem s4L:Lw true R3 s4T 4:=by
 have tp:TP true R3 s4T s4t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s4T s)
 have c:=mDC2 s4B tp 0 15 4 4 16 4369 65535 [8,32,64,128] [1,2,4,16] s4C1
 have l3:=lSF2 s4d3 0 [] (dH s4P 0 0 []) c (LN0 true s4T 2)
 exact lSr2 s4B l3
def s5T:=0xaae8aae8aae8aae8
def s5E:=[(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s5B:bOK s5T R4 s5E=true:=by decide +kernel
def s5Z:=[(255,4,[0,1,2],false)]
def s5C:=uC [0]
def s5t:Tb:=(s5C.map (mC true s5Z),[],[[]],[3,5,6,7,9,11,13,15],[0,1,2,4,8,10,12,14])
def s5C1:=t16 s5t.cuts
def s5P:=[[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]]
def s5d3:=mD WD WP 69 114 [0x30fd1a625f4730b0301f0a530f3425fb830b0f4b30153fd124125fb93b1301fd15953fa8125f933b1fd12530153c5f3925301fba5301fd1a75]
def s5x3:=t16 s5d3
def s5d4:=mD WD WP 45 73 [0xba3012530deb0f0630b0f24b3f07b3301f37af61301af02b33c5b1301f39af23301af25b3]
def s5x4:=t16 s5d4
def s5d5:=mD WD WP 5 5 [196901]
set_option maxHeartbeats 0 in
theorem s5L:Lw true R4 s5T 6:=by
 have z:∀ s∈s5Z,SP true R4 s5T s:=zS 0 s5B s4B s4L (zN)
 have tp:TP true R4 s5T s5t:=mTP2 z
 have c:=mDC2 s5B tp 1 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [8,32,64,128,512,2048,8192,32768] [1,2,4,16,256,1024,4096,16384] s5C1
 have l3:=lSF2 s5d3 0 [] (dH s5P 0 0 []) c (LN0 true s5T 2)
 have l4:=lSF2 s5d4 15 s5x3 (dH s5P 22 28 [0x123045067890ab00b1b2b2b30b40]) c l3
 have l5:=lSF2 s5d5 12 s5x4 (dH s5P 16 20 [0x123456780e19ab0b10e9]) c l4
 exact lSr2 s5B l5
def s6T:=0xbebebebebebebebe
def s6E:=[(0,0,1),(1,0,2),(2,0,4)]
theorem s6B:bOK s6T R3 s6E=true:=by decide +kernel
def s6t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[1,2,3,4,5,7],[0,6])
def s6C1:=t16 s6t.cuts
def s6P:=[[0,1,2,3]]
def s6d1:=mD WD WP 6 13 [0xf02de5f24f375]
def s6x1:=t16 s6d1
def s6d2:=mD WD WP 15 23 [0x3de15f243b130f375f02305]
def s6x2:=t16 s6d2
def s6d3:=mD WD WP 4 4 [12309]
set_option maxHeartbeats 0 in
theorem s6L:Lw true R3 s6T 4:=by
 have tp:TP true R3 s6T s6t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s6T s)
 have c:=mDC2 s6B tp 0 3 6 2 4 1365 4095 [2,4,8,16,32,128] [1,64] s6C1
 have l1:=lSF2 s6d1 0 [] (dH s6P 0 0 []) c (LN0 true s6T 0)
 have l2:=lSF2 s6d2 2 s6x1 (dH s6P 4 4 [272]) c l1
 have l3:=lSF2 s6d3 4 s6x2 (dH s6P 4 4 [291]) c l2
 exact lSr2 s6B l3
def s7T:=0xa8eca8eca8eca8ec
def s7E:=[(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem s7B:bOK s7T R4 s7E=true:=by decide +kernel
def s7t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
def s7C1:=t16 s7t.cuts
def s7P:F (F Nat):=[]
def s7d3:=mD WD WP 5 5 [196901]
set_option maxHeartbeats 0 in
theorem s7L:Lw true R4 s7T 4:=by
 have tp:TP true R4 s7T s7t:=mTP2 (zN:∀ s∈([]:F SD),SP true R4 s7T s)
 have c:=mDC2 s7B tp 0 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [4,8,32,64,128,2048,8192,32768] [1,2,16,256,512,1024,4096,16384] s7C1
 have l3:=lSF2 s7d3 0 [] (dH s7P 0 0 []) c (LN0 true s7T 2)
 exact lSr2 s7B l3
def s8T:=0xaae8ffa8aae8ffa8
def s8E:=[(0,2,3),(1,1,3),(2,1,5),(3,0,8),(4,6,22)]
theorem s8B:bOK s8T R5 s8E=true:=by decide +kernel
def s8Z:=[(3233857728,4,[0,3,4],false),(16711680,4,[0,1,2],false),(1145324612,4,[2,3,4],false),(1347440720,4,[1,3,4],false),(858993459,4,[0,3,2,4],false),(252645135,4,[0,3,1,4],false),(4294901760,6,[0,1,2,3],false)]
def s8C:=uC [0,1,68715136,2,3,4,33859,5,33858,6]
def s8t:Tb:=(s8C.map (mC true s8Z),[],[[]],[3,5,7,8,9,10,11,12,13,14,15,19,21,22,23,25,27,29,31],[0,1,2,4,6,16,17,18,20,24,26,28,30])
def s8C1:=t16 s8t.cuts
def s8P:=[[1,0,3,4,10,11,12,13,14,9,2,15,5,16,17,7],[6,18,8]]
def s8d4:=mD WD WP 26 45 [0xb201c6b45c7b231c65cdb230ac7fd2593245cdfd25ab1]
def s8x4:=t16 s8d4
def s8d5:=mD WD WP 49 80 [0xb2012b45b23012c65fd25bb230125c7b23acdb230ac73fa91245c73fd126b0cd3f6e0acd3fd1a8b0]
def s8x5:=t16 s8d5
def s8d6:=mD WD WP 43 54 [0x3012b445b230125312f3a45c73012ac73b0302f2aacd3012acd30a]
def s8x6:=t16 s8d6
def s8d7:=mD WD WP 6 6 [3150405]
set_option maxHeartbeats 0 in
theorem s8L:Lw true R5 s8T 8:=by
 have z:∀ s∈s8Z,SP true R5 s8T s:=zS 6 s8B s6B s6L (zS 16 s8B s4B s4L (zS 2 s8B s1B s1L (zS 4 s8B s1B s1L (zS 0 s8B s7B s7L (zS 0 s8B s7B s7L (zS 16 s8B s5B s5L (zN)))))))
 have tp:TP true R5 s8T s8t:=mTP2 z
 have c:=mDC2 s8B tp 10 8191 19 13 8192 (oL [4504149450301441,0x200100080040020,563018681287680,0x40020010008004]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,127]) [8,32,128,256,512,1024,2048,4096,8192,16384,32768,524288,2097152,4194304,8388608,33554432,134217728,536870912,2147483648] [1,2,4,16,64,65536,131072,262144,1048576,16777216,67108864,268435456,1073741824] s8C1
 have l4:=lSF2 s8d4 0 [] (dH s8P 2 2 [17]) c (LN0 true s8T 3)
 have l5:=lSF2 s8d5 5 s8x4 (dH s8P 39 45 [0x40e0a0200a030e02400560020e050e230e060e2271381]) c l4
 have l6:=lSF2 s8d6 9 s8x5 (dH s8P 215 13 [0x20e2204202002121303003131020e42e13e105602e50242202e102e07003e0801e10020e01e10e221e101e7010e11e32e101e40e12112021e101e20101102b,0xb12b111b21e00e1211b50e67010e0101010e11e10030e01e10e231e101e7010e11e323321e101e00e13113031e2001e201013b3b43b411b61e00e1311b70e68,18554528207073]) c l5
 have l7:=lSF2 s8d7 8 s8x6 (dH s8P 42 47 [0x2112211304202090951e1016781910101b0b2b3191010e1]) c l6
 exact lSr2 s8B l7
def s9T:=0x1818181818181818
def s9E:=[(0,2,3),(1,1,3),(2,0,4)]
theorem s9B:bOK s9T R3 s9E=true:=by decide +kernel
def s9t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[3,4],[0,1,2,5,6,7])
def s9C1:=t16 s9t.cuts
def s9P:=[[0,9,1,2,3,4,5,6,7,8,10,11,14,12,13]]
def s9d2:=mD WD WP 52 108 [0xbade1530fd1a9530fd127530fd15a53fd128053fd12415fb93b13fa8b1f933b1f61f02050f8415fd1290b1fd1aab3fd15bb3f23f2535]
def s9x2:=t16 s9d2
def s9d3:=mD WD WP 44 72 [0xba301530deb0f0630b0f24b3f07b3301f375f613015f02b33c5b1301f395f233015f25b3]
def s9x3:=t16 s9d3
def s9d4:=mD WD WP 4 4 [12309]
set_option maxHeartbeats 0 in
theorem s9L:Lw true R3 s9T 5:=by
 have tp:TP true R3 s9T s9t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s9T s)
 have c:=mDC2 s9B tp 0 63 2 6 64 65 4095 [8,16] [1,2,4,32,64,128] s9C1
 have l2:=lSF2 s9d2 0 [] (dH s9P 0 0 []) c (LN0 true s9T 1)
 have l3:=lSF2 s9d3 15 s9x2 (dH s9P 18 23 [0x2345678911ab0b2b3b1b1]) c l2
 have l4:=lSF2 s9d4 12 s9x3 (dH s9P 12 13 [38780996754096]) c l3
 exact lSr2 s9B l4
def s10T:=0x38a038a038a038a
def s10E:=[(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
theorem s10B:bOK s10T R4 s10E=true:=by decide +kernel
def s10Z:=[(43690,3,[3,2,1],true),(42405,5,[0,1,3],false)]
def s10C:=uC [0,1]
def s10t:Tb:=(s10C.map (mC true s10Z),[],[[]],[1,3,7,8,9],[0,2,4,5,6,10,11,12,13,14,15])
def s10C1:=t16 s10t.cuts
def s10P:=[[1,0]]
def s10d4:=mD WD WP 5 5 [196901]
set_option maxHeartbeats 0 in
theorem s10L:Lw true R4 s10T 5:=by
 have z:∀ s∈s10Z,SP true R4 s10T s:=zS 1 s10B s0B s0L (zE 0 2 s10B s9B s9L (zN))
 have tp:TP true R4 s10T s10t:=mTP2 z
 have c:=mDC2 s10B tp 2 2047 5 11 2048 17600780175361 0x7fffffffffffff [2,8,128,256,512] [1,4,16,32,64,1024,2048,4096,8192,16384,32768] s10C1
 have l4:=lSF2 s10d4 0 [] (dH s10P 3 4 [4320]) c (LN0 true s10T 3)
 exact lSr2 s10B l4
def s11T:=0xaef8aef8aef8aef8
def s11E:=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s11B:bOK s11T R4 s11E=true:=by decide +kernel
def s11Z:=[(13107,3,[0,2,3],false),(52428,4,[0,2,3],false),(3855,4,[0,1,3],false),(21845,4,[1,2,3],false)]
def s11C:=uC [0,1,2,67137,33345,33347,65603,3137,33859,3,66113]
def s11t:Tb:=(s11C.map (mC true s11Z),[],[[]],[3,4,5,6,7,9,10,11,13,15],[0,1,2,8,12,14])
def s11C1:=t16 s11t.cuts
def s11P:=[[0,2,1,5,9,12,14,17,19,22,11,13,20,21,4,15],[16,8,24,49,3,18,23,25,7,10,28,29,32,33,34,35],[39,43,6,26,27,30,31,36,37,38,40,41,42,44,45,46],[47,48,50]]
def s11d2:=mD WD WP 7 20 [0x3fd1abf2a5f23fd15cb1]
def s11x2:=t16 s11d2
def s11d3:=mD WD WP 70 19 [0x30fd25c25cef37f39b0ce0f37f2a5cecc12531fd25db031fd1abb0f233b4f2a531fd25e25f233fd1acb0f23ce3f2a5fd15c012530fd12af2a5f23fd15c125f23,0x3fbaf2a5f233fd12ab0]
def s11x3:=t16 s11d3
def s11d4:=mD WD WP 214 98 [0x301fd15a253012fd25f53fd1ad0125f24ceb1ce01f37a3f37f39a30f372f2a5301fd260253012fd2615fd12530125fd262b3ce012b4531f39b0f2331b03ccb13,0xcc125f58312b45301b4f2a5fbb301b45f6230125301fd1acace31f39af23ce31ace301f2a5fbbce30153fd1ae01253012fba5301fd12a25f23302f2a5f233fd1,0xae125f23312fba5f2331fd12a25f2332f2a530f3b125301fd263a3fa901a301fd264afd265301afbb302f2a53fd1af0125]
def s11x4:=t16 s11d4
def s11d5:=mD WD WP 54 76 [0xf2430125301f37a3012b45ce3012531f39af23301b0f233b03c30b1c73b13012f2a5fbb30125]
def s11x5:=t16 s11d5
def s11d6:=mD WD WP 5 5 [196901]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11L:Lw true R4 s11T 7:=by
 have z:∀ s∈s11Z,SP true R4 s11T s:=zS 0 s11B s0B s0L (zS 2 s11B s6B s6L (zS 0 s11B s4B s4L (zS 0 s11B s1B s1L (zN))))
 have tp:TP true R4 s11T s11t:=mTP2 z
 have c:=mDC2 s11B tp 11 63 10 6 64 0x41041041041041 0xfffffffffffffff [8,16,32,64,128,512,1024,2048,8192,32768] [1,2,4,256,4096,16384] s11C1
 have l2:=lSF2 s11d2 0 [] (dH s11P 0 0 []) c (LN0 true s11T 1)
 have l3:=lSF2 s11d3 2 s11x2 (dH s11P 4 4 [43605]) c l2
 have l4:=lSF2 s11d4 15 s11x3 (dH s11P 94 119 [0x220a12b915b011b3b335b30b0320302106b420b5762c76ba0e1371028581b1b0b11100bd3b20e0299220bd0b6bbb72121bcb7bc227b11100202002]) c l3
 have l5:=lSF2 s11d5 40 s11x4 (dH s11P 239 60 [0x20e0a01050b000204620201131e04b4b31b51102021371ba8b1b2343949bbb7bebe0bcc8202c92bfc0181ca339402201cbb213346b443934c1c2b9b9c3c411b,0x51e02e13bb3c12121e12e10cc030e020cd0ce0220e022020202c510cf0b62e00d00d11e1b6b7b6c211c61e00d230020e0d3010220020e0d4030e0d501022020e,0x1271bfc3383d611c51c602021e0b81b8113d7b230220b81e0c0c41e0b811]) c l4
 have l6:=lSF2 s11d6 11 s11x5 (dH s11P 26 32 [0x422a15414b04612b4b572ba2821b11b2]) c l5
 exact lSr2 s11B l6
def s12T:=0x9898989898989898
def s12E:=[(0,2,3),(1,1,3),(2,0,4)]
theorem s12B:bOK s12T R3 s12E=true:=by decide +kernel
def s12t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[3,4,7],[0,1,2,5,6])
def s12C1:=t16 s12t.cuts
def s12P:=[[0,1,2,3]]
def s12d1:=mD WD WP 6 12 [0xf9335fd15b05]
def s12x1:=t16 s12d1
def s12d2:=mD WD WP 16 24 [0x30f375f0230530f395f25305]
def s12x2:=t16 s12d2
def s12d3:=mD WD WP 4 4 [12309]
set_option maxHeartbeats 0 in
theorem s12L:Lw true R3 s12T 4:=by
 have tp:TP true R3 s12T s12t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s12T s)
 have c:=mDC2 s12B tp 0 31 3 5 32 1057 32767 [8,16,128] [1,2,4,32,64] s12C1
 have l1:=lSF2 s12d1 0 [] (dH s12P 0 0 []) c (LN0 true s12T 0)
 have l2:=lSF2 s12d2 2 s12x1 (dH s12P 2 2 [1]) c l1
 have l3:=lSF2 s12d3 4 s12x2 (dH s12P 4 4 [291]) c l2
 exact lSr2 s12B l3
def s13T:=0x1a1a1a1a1a1a1a1a
def s13E:=[(0,0,1),(1,4,6),(2,0,4)]
theorem s13B:bOK s13T R3 s13E=true:=by decide +kernel
def s13t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[1,3,4],[0,2,5,6,7])
def s13C1:=t16 s13t.cuts
def s13P:=[[0,1,2,3]]
def s13d1:=mD WD WP 6 12 [70167558063125]
def s13x1:=t16 s13d1
def s13d2:=mD WD WP 13 22 [0x3de15f243b13c5b1f253b1]
def s13x2:=t16 s13d2
def s13d3:=mD WD WP 4 4 [12309]
set_option maxHeartbeats 0 in
theorem s13L:Lw true R3 s13T 4:=by
 have tp:TP true R3 s13T s13t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s13T s)
 have c:=mDC2 s13B tp 0 31 3 5 32 1057 32767 [2,8,16] [1,4,32,64,128] s13C1
 have l1:=lSF2 s13d1 0 [] (dH s13P 0 0 []) c (LN0 true s13T 0)
 have l2:=lSF2 s13d2 2 s13x1 (dH s13P 2 2 [1]) c l1
 have l3:=lSF2 s13d3 4 s13x2 (dH s13P 4 4 [291]) c l2
 exact lSr2 s13B l3
def s14T:=0xade8ade8ade8ade8
def s14E:=[(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
theorem s14B:bOK s14T R4 s14E=true:=by decide +kernel
def s14Z:=[(52428,4,[0,2,3],false),(21845,4,[1,3,2],false),(3855,3,[1,3,0],false),(13107,4,[0,2,3],false),(255,4,[0,1,2],false),(65280,4,[2,1,0],true)]
def s14C:=uC [0,65601,1,2,33344,3,4,5,34368,66115,66112,67139,67136]
def s14t:Tb:=(s14C.map (mC true s14Z),[],[[]],[3,5,6,7,8,10,11,13,15],[0,1,2,4,9,12,14])
def s14C1:=t16 s14t.cuts
def s14P:=[[2,6,1,7,0,5,3,4,13,14,9,10,11,12,8,15],[16]]
def s14d4:=mD WD WP 9 16 [0x3fa81f3725f933b1]
def s14x4:=t16 s14d4
def s14d5:=mD WD WP 21 27 [0x301f3725f02301a301b45ce3015]
def s14x5:=t16 s14d5
def s14d6:=mD WD WP 5 5 [196901]
set_option maxHeartbeats 0 in
theorem s14L:Lw true R4 s14T 7:=by
 have z:∀ s∈s14Z,SP true R4 s14T s:=zS 2 s14B s6B s6L (zS 0 s14B s1B s1L (zS 0 s14B s0B s0L (zS 0 s14B s12B s12L (zS 0 s14B s4B s4L (zS 8 s14B s13B s13L (zN))))))
 have tp:TP true R4 s14T s14t:=mTP2 z
 have c:=mDC2 s14B tp 13 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) [8,32,64,128,256,1024,2048,8192,32768] [1,2,4,16,512,4096,16384] s14C1
 have l4:=lSF2 s14d4 0 [] (dH s14P 2 2 [66]) c (LN0 true s14T 3)
 have l5:=lSF2 s14d5 2 s14x4 (dH s14P 76 87 [0x2026060077585454942213316064452263612620e0b3620202020e01ab0ab03e50101e720202020b1b2b1b2]) c l4
 have l6:=lSF2 s14d6 4 s14x5 (dH s14P 26 28 [0x445080903b401b5545454541331]) c l5
 exact lSr2 s14B l6
def s15T:=0xbcbcbcbcbcbcbcbc
def s15E:=[(0,6,7),(1,0,2),(2,0,4)]
theorem s15B:bOK s15T R3 s15E=true:=by decide +kernel
def s15t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[2,3,4,5,7],[0,1,6])
def s15C1:=t16 s15t.cuts
def s15P:=[[0,1,2,3]]
def s15d1:=mD WD WP 6 10 [0xf4705fb915]
def s15x1:=t16 s15d1
def s15d2:=mD WD WP 10 20 [0xba015f24b3f07b3f02b3]
def s15x2:=t16 s15d2
def s15d3:=mD WD WP 4 4 [12309]
set_option maxHeartbeats 0 in
theorem s15L:Lw true R3 s15T 4:=by
 have tp:TP true R3 s15T s15t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s15T s)
 have c:=mDC2 s15B tp 0 7 5 3 8 4681 32767 [4,8,16,32,128] [1,2,64] s15C1
 have l1:=lSF2 s15d1 0 [] (dH s15P 0 0 []) c (LN0 true s15T 0)
 have l2:=lSF2 s15d2 2 s15x1 (dH s15P 2 2 [1]) c l1
 have l3:=lSF2 s15d3 4 s15x2 (dH s15P 4 4 [291]) c l2
 exact lSr2 s15B l3
def s16T:=0x9a9a9a9a9a9a9a9a
def s16E:=[(0,0,1),(1,4,6),(2,0,4)]
theorem s16B:bOK s16T R3 s16E=true:=by decide +kernel
def s16t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[1,3,4,7],[0,2,5,6])
def s16C1:=t16 s16t.cuts
def s16P:=[[0,1,2,3,4]]
def s16d1:=mD WD WP 3 5 [992565]
def s16x1:=t16 s16d1
def s16d2:=mD WD WP 19 28 [0x3c51530f395f25305f25315f2535]
def s16x2:=t16 s16d2
def s16d3:=mD WD WP 4 4 [12309]
set_option maxHeartbeats 0 in
theorem s16L:Lw true R3 s16T 4:=by
 have tp:TP true R3 s16T s16t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s16T s)
 have c:=mDC2 s16B tp 0 15 4 4 16 4369 65535 [2,8,16,128] [1,4,32,64] s16C1
 have l1:=lSF2 s16d1 0 [] (dH s16P 0 0 []) c (LN0 true s16T 0)
 have l2:=lSF2 s16d2 1 s16x1 (dH s16P 2 2 [0]) c l1
 have l3:=lSF2 s16d3 5 s16x2 (dH s16P 5 5 [4660]) c l2
 exact lSr2 s16B l3
def s17T:=0xbcdcbcdcbcdcbcdc
def s17E:=[(0,4,5),(1,0,2),(2,0,4),(3,5,13)]
theorem s17B:bOK s17T R4 s17E=true:=by decide +kernel
def s17Z:=[(65280,4,[0,1,2],false),(21845,4,[1,2,3],false),(61680,5,[1,3,0],true),(52275,4,[1,0,2],false)]
def s17C:=uC [34368,75006080,65601,39850626,5697,73959042,1,4674,0,3,5698,38466,32834,34370,2]
def s17t:Tb:=(s17C.map (mC true s17Z),[],[[]],[2,3,4,6,7,10,11,12,13,15],[0,1,5,8,9,14])
def s17C1:=t16 s17t.cuts
def s17P:=[[0,2,6,3,8,7,9,14,15,10,12,16,11,13,5,21],[17,18,19,25,1,4,20,22,23,24,26,27,28]]
def s17d3:=mD WD WP 10 19 [0x30defd1b05fd1b13025]
def s17x3:=t16 s17d3
def s17d4:=mD WD WP 64 106 [0xf240de125ceb330f85de1530f8512530f8515f4b30deb0fd15d301253fd1adb130f6fb0faa30b0f4cce301530f3b1253fd15e0b0b3]
def s17x4:=t16 s17d4
def s17d5:=mD WD WP 18 29 [0x30de125f2430b0ceb33c3b1f4c3b1]
def s17x5:=t16 s17d5
def s17d6:=mD WD WP 5 5 [196901]
set_option maxHeartbeats 0 in
theorem s17L:Lw true R4 s17T 7:=by
 have z:∀ s∈s17Z,SP true R4 s17T s:=zS 8 s17B s15B s15L (zS 0 s17B s3B s3L (zS 4 s17B s9B s9L (zE 1 3 s17B s16B s16L (zN))))
 have tp:TP true R4 s17T s17t:=mTP2 z
 have c:=mDC2 s17B tp 15 63 10 6 64 0x41041041041041 0xfffffffffffffff [4,8,16,64,128,1024,2048,4096,8192,32768] [1,2,32,256,512,16384] s17C1
 have l3:=lSF2 s17d3 0 [] (dH s17P 2 3 [185]) c (LN0 true s17T 2)
 have l4:=lSF2 s17d4 2 s17x3 (dH s17P 18 26 [0xe213e0180e13b01ba1e0b3e00]) c l3
 have l5:=lSF2 s17d5 14 s17x4 (dH s17P 121 18 [0x121828252b0115335b5b6b70bb0465582119339b400bc181229009900b4bd6beb133b111b022b1101024b8b141bf1b4aa1100a33a644006a416c0c1661200633,0xb264b2b24b86040b24]) c l4
 have l6:=lSF2 s17d6 5 s17x5 (dH s17P 28 32 [0x282b0275277242b57557b644b7775475]) c l5
 exact lSr2 s17B l6
def s18T:=0x88b088b088b088b0
def s18E:=[(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
theorem s18B:bOK s18T R4 s18E=true:=by decide +kernel
def s18Z:=[(43690,3,[1,2,3],false),(61680,3,[3,1,0],true)]
def s18C:=uC [0,1]
def s18t:Tb:=(s18C.map (mC true s18Z),[],[[]],[4,5,7,11,15],[0,1,2,3,6,8,9,10,12,13,14])
def s18C1:=t16 s18t.cuts
def s18P:=[[2,0,1,3]]
def s18d3:=mD WD WP 9 12 [0xba0125cd30b0]
def s18x3:=t16 s18d3
def s18d4:=mD WD WP 5 5 [196901]
set_option maxHeartbeats 0 in
theorem s18L:Lw true R4 s18T 5:=by
 have z:∀ s∈s18Z,SP true R4 s18T s:=zS 1 s18B s0B s0L (zS 4 s18B s2B s2L (zN))
 have tp:TP true R4 s18T s18t:=mTP2 z
 have c:=mDC2 s18B tp 2 2047 5 11 2048 17600780175361 0x7fffffffffffff [16,32,128,2048,32768] [1,2,4,8,64,256,512,1024,4096,8192,16384] s18C1
 have l3:=lSF2 s18d3 0 [] (dH s18P 0 0 []) c (LN0 true s18T 2)
 have l4:=lSF2 s18d4 2 s18x3 (dH s18P 4 4 [291]) c l3
 exact lSr2 s18B l4
def s19T:=0xeef8eef8eef8eef8
def s19E:=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s19B:bOK s19T R4 s19E=true:=by decide +kernel
def s19Z:=[(21845,3,[1,2,3],false),(13107,3,[0,2,3],false),(61455,4,[0,1,2],false),(3855,4,[0,1,3],false)]
def s19C:=uC [0,1,2,3]
def s19t:Tb:=(s19C.map (mC true s19Z),[],[[]],[3,4,5,6,7,9,10,11,13,14,15],[0,1,2,8,12])
def s19C1:=t16 s19t.cuts
def s19P:=[[0,3,2,1,5,4,6,8,9,7]]
def s19d2:=mD WD WP 7 16 [0xf583f2a5fd12b0b1]
def s19x2:=t16 s19d2
def s19d3:=mD WD WP 28 46 [0xf58312530b4f2a5ce30b0fd12b012530f3af2a5f4c30b0]
def s19x3:=t16 s19d3
def s19d4:=mD WD WP 35 44 [0x30de1253012b45ce301253012f3a5f4c30125302f2a5]
def s19x4:=t16 s19d4
def s19d5:=mD WD WP 5 5 [196901]
set_option maxHeartbeats 0 in
theorem s19L:Lw true R4 s19T 6:=by
 have z:∀ s∈s19Z,SP true R4 s19T s:=zS 0 s19B s0B s0L (zS 0 s19B s0B s0L (zE 2 3 s19B s4B s4L (zS 0 s19B s4B s4L (zN))))
 have tp:TP true R4 s19T s19t:=mTP2 z
 have c:=mDC2 s19B tp 4 31 11 5 32 0x4210842108421 0x7fffffffffffff [8,16,32,64,128,512,1024,2048,8192,16384,32768] [1,2,4,256,4096] s19C1
 have l2:=lSF2 s19d2 0 [] (dH s19P 0 0 []) c (LN0 true s19T 1)
 have l3:=lSF2 s19d3 2 s19x2 (dH s19P 4 4 [21828]) c l2
 have l4:=lSF2 s19d4 6 s19x3 (dH s19P 19 19 [0x354216097218467822]) c l3
 have l5:=lSF2 s19d5 6 s19x4 (dH s19P 25 26 [0x50301010406313139371182e0]) c l4
 exact lSr2 s19B l5
def s20T:=0xa8c8a8c8a8c8a8c8
def s20E:=[(0,2,3),(1,1,3),(2,2,6),(3,5,13)]
theorem s20B:bOK s20T R4 s20E=true:=by decide +kernel
def s20Z:=[(61680,3,[0,1,3],false)]
def s20C:=uC [0]
def s20t:Tb:=(s20C.map (mC true s20Z),[],[[]],[3,6,7,11,13,15],[0,1,2,4,5,8,9,10,12,14])
def s20C1:=t16 s20t.cuts
def s20P:=[[0]]
def s20d4:=mD WD WP 5 5 [196901]
set_option maxHeartbeats 0 in
theorem s20L:Lw true R4 s20T 5:=by
 have z:∀ s∈s20Z,SP true R4 s20T s:=zS 4 s20B s0B s0L (zN)
 have tp:TP true R4 s20T s20t:=mTP2 z
 have c:=mDC2 s20B tp 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff [8,64,128,2048,8192,32768] [1,2,4,16,32,256,512,1024,4096,16384] s20C1
 have l4:=lSF2 s20d4 0 [] (dH s20P 2 2 [0]) c (LN0 true s20T 3)
 exact lSr2 s20B l4
def s21T:=0xacecfd88acecfd88
def s21E:=[(0,2,3),(1,1,3),(2,9,13),(3,0,8),(4,2,18)]
theorem s21B:bOK s21T R5 s21E=true:=by decide +kernel
def s21Z:=[(4278255360,5,[4,2,1,0],true),(855651072,3,[4,0,2],true),(3855,3,[1,3,0],false),(3233857728,4,[0,3,4],false),(4042322160,7,[0,1,3,4],false),(4278190080,3,[0,1,2],false),(1347440720,4,[1,3,4],false),(4042264335,7,[0,1,2,3],false),(1145324612,4,[3,4,2],false),(3435934515,7,[0,1,3,2],false),(15728880,4,[0,1,4],false),(858993459,5,[2,0,3,4],false),(2779096485,6,[0,1,3,4],false),(808464432,3,[0,3,4],false),(4278190335,5,[0,1,3,2],false)]
def s21C:=uC [0,1,2,3,9016452,5,6,67733127,68781703,36936,140542601,10,8,33351,37961,33353,37449,33865,33863,7744,4168,66116,103499,110166660,67145,99911,34377,100423,136413828,137986692,98884,105480836,66119,106529412,67143,12,13,11,134842500,14,135893636,9,34372,99908,7,68676,100420,102980,104004,4]
def s21t:Tb:=(s21C.map (mC true s21Z),[],[[]],[3,7,8,10,11,12,13,14,15,18,19,21,22,23,26,27,29,31],[0,1,2,4,5,6,9,16,17,20,24,25,28,30])
def s21C1:=t16 s21t.cuts
def s21P:=[[0,3,2,6,5,1,11,12,9,4,21,37,19,30,41,14],[50,28,49,93,55,13,59,65,67,68,69,70,71,26,86,35],[94,47,51,54,56,57,60,61,62,63,64,66,72,75,77,80],[31,85,90,92,39,43,44,10,52,53,58,16,20,74,76,78],[81,82,29,83,84,87,91,42,45,15,17,24,25,73,79,88],[34,89,95,96,102,103,104,108,109,110,111,112,113,116,121,124],[126,7,8,18,22,23,27,32,33,36,38,40,97,98,99,100],[101,105,106,107,114,115,117,118,119,120,122,123,46,125,127,128],[129,48]]
def s21d4:=mD WD WP 6 10 [764759710565]
def s21x4:=t16 s21d4
def s21d5:=mD WD WP 244 46 [0xd6f4730245d6f3030125f30fd266b1fd1b230124530f3424b65d630f3424530fd2671af630deb030fd268b0fd15f0deb030fd269b030fd26ab0fd26b30b0f06f,0x63b1fd26c3b1f06fd15fb130fd26d2fab5f26b230125d630f1045b23012f7053f94012c45ce301c4b65ceb2301730fd26e1245ce0f95b0f960b0fd1603b33fd1,0x61b1f163012c45fd1623012453c301c4b653f590f502453f59b0fd1633b130f641b0b20f3bb0b23c301b65fd1b3301245b23fd161012530fd26ff3b24530f3b1,0x4b653fd27001245d63fa9017d630fd126730fd271f952a]
def s21x5:=t16 s21d5
def s21d6_0:=mD WD WP 384 28 [0xf4730245301f0aaf86301af303012af3030125ba301f04245d6ba301730f347fd272301b030de1f04a30de124b65d630de1245b9b330124fd1b45f063f0f1245,0xf06301f04af0630124b65d6f06301245b9b3f24301f047d6f24301730124fab530127f71301245f7130125b23012b44530f1028d6301b4a3012ca7f263012730,0x124df53012b84530124f7053f9401245ce30124c45ceb2301245ce3f0fb0ce3014b65301f1745fd12c301abb0124c45bb30124b65d6bb301245b230124c45b2b,0x13c3b33f0fb13f59b13f59b0fd1633b1fd1633124530f5024c453012c4b65b93012c45d0b201245b2fbc3b1b23012c68b2f7230128b23c3b0c7b23b0b230124b,0x65b230128d6b2301245b9b230125]
def s21d6_1:=mD WD WP 89 10 [0x30f3b1245f1630b03c3014b65fd2733012453fa9b130fd126a3012fd1b5ad6c7301730124fd274530f951245d63f0f0b03012f518301f044b65f733012453f63,761279897521]
def s21d6:=(s21d6_0++s21d6_1)
def s21x6:=t16 s21d6
def s21d7:=mD WD WP 101 15 [0xba30124530deb0f0630b0f24b3f11b33012b47630127ceb3bbb330124c45d0301245b2b33c3b13012f3a7c730127f4cb33f0fb130124fd1645301f0424530124,0xb65d6301245b9b3]
def s21x7:=t16 s21d7
def s21d8:=mD WD WP 6 6 [3150405]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21L:Lw true R5 s21T 9:=by
 have z:∀ s∈s21Z,SP true R5 s21T s:=zS 8 s21B s10B s10L (zS 8 s21B s2B s2L (zS 0 s21B s0B s0L (zS 6 s21B s6B s6L (zS 4 s21B s11B s11L (zS 24 s21B s0B s0L (zS 4 s21B s1B s1L (zE 2 4 s21B s14B s14L (zS 2 s21B s3B s3L (zE 1 4 s21B s17B s17L (zS 4 s21B s4B s4L (zS 0 s21B s18B s18L (zE 0 2 s21B s19B s19L (zS 4 s21B s0B s0L (zE 3 4 s21B s20B s20L (zN)))))))))))))))
 have tp:TP true R5 s21T s21t:=mTP2 z
 have c:=mDC2 s21B tp 50 16383 18 14 16384 (oL [72061992352890881,4503874522055680,281492157628480,0x400100040010004]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) [8,128,256,1024,2048,4096,8192,16384,32768,262144,524288,2097152,4194304,8388608,67108864,134217728,536870912,2147483648] [1,2,4,16,32,64,512,65536,131072,1048576,16777216,33554432,268435456,1073741824] s21C1
 have l4:=lSF2 s21d4 0 [] (dH s21P 0 0 []) c (LN0 true s21T 3)
 have l5:=lSF2 s21d5 1 s21x4 (dH s21P 50 58 [0x521215902434234003f263f2702405214848445b5b5421b5210022dc1]) c l4
 have n5:45=s21d5.length:=by decide +kernel
 have l6_0:=lSF2 s21d6_0 45 s21x5 (dH s21P 1087 39 [0x2123512525532e15115355323325e215225b5553353e10e1344353530e154580e134430e13535e23535656553353e5535358583e1242151252e2006552332585,0x2e35c75232358252e255dd53352332355353525e1255362545206425de45159b5064c71e121123737273221121e1211221212e2c8b9247525115211240041147,0x114426214224c8660c9001ba1ca3411dfb9960b44bb3010cb2634345241e054151e224ba121e04e004011551f0e4177112412064f00100ccf0f1f2811cd41ce3,0x1f0f060cf01bc3425452584560433443040274485151344324ba121414e2040443e64343e0443e26448744834433d044334e1042051252e20062e03322872e36,0x62232328272e26263e123323e123326868232306200923b12bd5f01352a320e124425f01520e154520e12e10e1be043844640e060f29020be002024424251525,0x52e10e220e020e04942511521120e34bd55f2a0e133434424851513421210e5244224515242e40e54bf204051516421214e0040442040c0251252e3002332e16,0x24c020403f107f113c1602040bf206d15f126515f02306005522626260c1d1300860f110060533523320e124342353520e154520e32e10e13e16886233226623,0xe12332233223322872e94d2442e04242406b1f0323d3064324c272332e24042442e0442244f04545f1351f2b1d48851214814dc457f05b6e074e0c244dc741b6,0x4b64f0644b64b64e0545448474b47f0784e074f074f074f08141414e51ef20844784471e54e1223242e048f054f064484f08b243414e5d5d54c1b1434344d44e,0x18d54e0d54f2c4e734e03844f2d4e12e14e42d242e21523282e0062b12022b1225f092506d63c22c30f0a0232c2206b120d342322442626f14b1b1d133c3b188,0x2e0b1f152b122f03b1202232e2382e1b1242e06]) c l5 n5
 have l6_1:=lSF2 s21d6_1 45 s21x5 (dH s21P 384 70 [0x5e16e17d6010188f162c41611210012442d762f0b2301202e30021155f042552e162d75d4c3005252500500604743511521120e4784101e10e15500445115211,0x20e12442080d851152f2ef0120e124425165b020e151520e12e10e1b802442425152552e10e220e120e0401100d80060e02b80266564735575e205025ba55151,0x5e0050157575e0227f02225f0eb4151788c52c41f2f11260062442f002022442e1515124c41214140404e1044042425542e00e120d920e0511521120e1244255,0x44f30044cace9966445115211260022002996600bbbc220022511521120e124420d9]) c l5 n5
 have l6:=(LNa l6_0 l6_1)
 have l7:=lSF2 s21d7 80 s21x6 (dH s21P 1344 91 [0x1e053753131a513e0b553530c750536dd53e0b3b353e0dec8131e05331133553e251515e2b0151735513131b95c95131e371e2373737371ef00ca1e2a1e06101,0x1e0b31e0df1e7bbcbcccd1131eb010161e0ce1e0b31e231e23e51e6cf1e9bcd0bdbe1e05335c4115187565050565b0875b487531e03131133557373751515e2,0x151f0c551f0c1f0c1bf5c050e03e0131373e01313e163e1c1d13e1f12f023e5030e03e7600878783003e2606057353e1030e360344d253570e270b00e2154570,0xa0e2a0f030e210aa4430e4d300f040e0f130e130e010e070e010e030e3d40e0f0553353e10e230344353530e154580e134430e46e01616b0663131663e06e0f0,0x66e0f0837373e30e0303f093d66336607066c37f107660063636360f0a6603e0233121372321212323e00f1420336f1623da3e123323e3d73323233278782872,0x23232e2f0bd8237373b23e0b2344f0933d743b8c5b8dac5b2337f17447f1847477f31b0f32b3414b471f33f34b2443b2b244b23b2b2f35db414ba31b2a44f194,0x4f1a4640464043e243314137433141334340404643b23e8443e043e0f1b3e174487448344334434e1b8c5b22b07121f36b02c421212da26f37020f38623e0737,0x23323d23d623b8c533f1b2332f1c7f1d7277c22723232da22f1522f1ef1ff202f21536f3963565115611660067f177f1c0e056115166511566b3566f3a515101,0xe05151516001616160f2266051151e10e27030e278447511511010e31051510e210e21e20e5b30e0f3b0e2f3c0e030060e11a0e1f0df3d0e3b30e0f3e511571,0x1f0d0e1744f1d5165610e21051510e1f0d1410e1f230115711530e01151e051516115f3f115b351151e180706687875151510e01051511001e2606053b0f4073,0x5b05b011cf52112755c32f18725b4b45b021512f415650505621151525e111b35b42125512e25f2451e58447847477131e271e7b31ef504e116101e001b41b9b,0xbbcbf2662234f42432660062442266226414b021600624422621262120062e14660e2f2546005cbd05c666c60e2f0af0b4f194f1ef1f030e2f43565c60f220e1,0x545f000b00e210c60e1c64460db0db0e210a00f250e560436f4446634661416b0469191664660e0c9ccbdc0699660d3066d844f206996e000f236f2444b46600,0x696949460e1d90e0f450e030e010e0b00e010e0f460e265cdbe526620e124f1a42f2156520e154520e12e10e3d9]) c l6
 have l8:=lSF2 s21d8 22 s21x7 (dH s21P 40 72 [0xb5c7dddeb7aab7c8b9c9cadfbbcbccb7aab7cdcecfbcd0bdb3b3b7ab7ab7adbabebfc0c1]) c l7
 exact lSr2 s21B l8
def s22T:=0xeee2eae2eee2eae2
def s22E:=[(0,0,1),(1,1,3),(2,2,6),(3,3,11),(4,10,26)]
theorem s22B:bOK s22T R5 s22E=true:=by decide +kernel
def s22Z:=[(252641280,3,[3,0,1],false),(255,3,[2,0,1],false)]
def s22C:=uC [0,1]
def s22t:Tb:=(s22C.map (mC true s22Z),[],[[]],[1,5,6,7,9,11,13,14,15,17,21,22,23,25,26,27,29,30,31],[0,2,3,4,8,10,12,16,18,19,20,24,28])
def s22C1:=t16 s22t.cuts
def s22P:=[[0,1,2,3]]
def s22d4:=mD WD WP 11 14 [0xf2330245c7301a]
def s22x4:=t16 s22d4
def s22d5:=mD WD WP 6 6 [3150405]
set_option maxHeartbeats 0 in
theorem s22L:Lw true R5 s22T 6:=by
 have z:∀ s∈s22Z,SP true R5 s22T s:=zS 16 s22B s0B s0L (zS 0 s22B s0B s0L (zN))
 have tp:TP true R5 s22T s22t:=mTP2 z
 have c:=mDC2 s22B tp 2 8191 19 13 8192 (oL [4504149450301441,0x200100080040020,563018681287680,0x40020010008004]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,127]) [2,32,64,128,512,2048,8192,16384,32768,131072,2097152,4194304,8388608,33554432,67108864,134217728,536870912,1073741824,2147483648] [1,4,8,16,256,1024,4096,65536,262144,524288,1048576,16777216,268435456] s22C1
 have l4:=lSF2 s22d4 0 [] (dH s22P 0 0 []) c (LN0 true s22T 3)
 have l5:=lSF2 s22d5 2 s22x4 (dH s22P 11 12 [1108421435920]) c l4
 exact lSr2 s22B l5
def s23T:=0xeac8eac8eac8eac8
def s23E:=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s23B:bOK s23T R4 s23E=true:=by decide +kernel
def s23t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
def s23C1:=t16 s23t.cuts
def s23P:F (F Nat):=[]
def s23d3:=mD WD WP 5 5 [196901]
set_option maxHeartbeats 0 in
theorem s23L:Lw true R4 s23T 4:=by
 have tp:TP true R4 s23T s23t:=mTP2 (zN:∀ s∈([]:F SD),SP true R4 s23T s)
 have c:=mDC2 s23B tp 0 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [8,64,128,512,2048,8192,16384,32768] [1,2,4,16,32,256,1024,4096] s23C1
 have l3:=lSF2 s23d3 0 [] (dH s23P 0 0 []) c (LN0 true s23T 2)
 exact lSr2 s23B l3
def s24T:=0xbdecbdecbdecbdec
def s24E:=[(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
theorem s24B:bOK s24T R4 s24E=true:=by decide +kernel
def s24Z:=[(61680,4,[0,1,3],false),(21845,4,[1,3,2],false),(65280,5,[1,2,0],true),(50115,4,[1,0,3],false),(13107,3,[2,3,0],false)]
def s24C:=uC [68715136,65601,0,33344,2,69187,39850626,67136,4674,5698,68162,67649,73959042,1,4,3,34368,38466,32834,34370]
def s24t:Tb:=(s24C.map (mC true s24Z),[],[[]],[2,3,5,6,7,8,10,11,12,13,15],[0,1,4,9,14])
def s24C1:=t16 s24t.cuts
def s24P:=[[1,2,4,13,14,7,0,20,21,8,3,28,9,22,23,24],[25,29,15,5,26,27,32,17,19,30,31,36,37,18,6,10],[11,12,16,33,34,35,38,39]]
def s24d2:=mD WD WP 7 16 [0xcef6ff345cefaab1]
def s24x2:=t16 s24d2
def s24d3:=mD WD WP 61 118 [0xcef6fde15cefaab1ce0f34de5ce0f3415ce0f345fb8ce0de5ce0fd12315f02cefbd05f25f02ceb0fd15d3f6f15ce30fd2755cefd1b1305ce0f8415]
def s24x3:=t16 s24d3
def s24d4:=mD WD WP 94 39 [0xf020de125ce0de1530f34de2530f341a30f34afb830deb03fd12801a30fd123b0f02ce015f25f023025fd15dce3015ce30f6fafd276ce30acefaab1fd277ceb1,0xcefbdb1ce3c5b0f25ce3b030f841253fd2780b0]
def s24x4:=t16 s24d4
def s24d5:=mD WD WP 26 38 [0x30de125f2430b0f02b3ce30153c50125f253b1]
def s24x5:=t16 s24d5
def s24d6:=mD WD WP 5 5 [196901]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24L:Lw true R4 s24T 7:=by
 have z:∀ s∈s24Z,SP true R4 s24T s:=zS 4 s24B s6B s6L (zS 0 s24B s3B s3L (zS 8 s24B s9B s9L (zE 1 2 s24B s16B s16L (zS 0 s24B s0B s0L (zN)))))
 have tp:TP true R4 s24T s24t:=mTP2 z
 have c:=mDC2 s24B tp 20 31 11 5 32 0x4210842108421 0x7fffffffffffff [4,8,32,64,128,256,1024,2048,4096,8192,32768] [1,2,16,512,16384] s24C1
 have l2:=lSF2 s24d2 0 [] (dH s24P 1 1 [6]) c (LN0 true s24T 1)
 have l3:=lSF2 s24d3 2 s24x2 (dH s24P 11 11 [8144977135104]) c l2
 have l4:=lSF2 s24d4 13 s24x3 (dH s24P 69 100 [0x1a78220066b2b3b4b5b8b21b30a0e0c3b40a0b50b922b9b8005ba5b00b09b6b6720b15be205bf8c4c502babb0e0b8b0bb0c6]) c l3
 have l5:=lSF2 s24d5 20 s24x4 (dH s24P 139 54 [0x304b14379939800aab2b3b41b511b792294900411b9b122b10403b13c74114bab7400bc22bc7301013e0bcb01b62e0bebfbbc8c955ca03803303503b0c055c1,0xcb0400c2c01141422c21e040ccb701141b722bd1b6bdc141e0bd1]) c l4
 have l6:=lSF2 s24d6 6 s24x5 (dH s24P 20 26 [0x3738311b22e2b3b411b52e2121]) c l5
 exact lSr2 s24B l6
def s25T:=0xacecfda8acecfda8
def s25E:=[(0,2,3),(1,1,3),(2,1,5),(3,0,8),(4,2,18)]
theorem s25B:bOK s25T R5 s25E=true:=by decide +kernel
def s25Z:=[(1347440720,4,[1,3,4],false),(4278190080,3,[0,1,2],false),(84215045,3,[1,3,4],false),(13107,3,[2,3,0],false),(16711935,4,[0,1,4,2],false),(4278255360,5,[4,2,1,0],true),(1145324612,4,[3,4,2],false),(3435934515,7,[0,1,2,3],false),(4042264335,7,[0,1,2,3],false),(3233857728,4,[0,3,4],false)]
def s25C:=uC [0,1,33856,2,3,4,5,6,7,8,33351,66120,7749,40007,9]
def s25t:Tb:=(s25C.map (mC true s25Z),[],[[]],[3,5,7,8,10,11,12,13,14,15,18,19,21,22,23,26,27,29,31],[0,1,2,4,6,9,16,17,20,24,25,28,30])
def s25C1:=t16 s25t.cuts
def s25P:=[[0,1,4,7,6,5,3,2,17,8,9,18,15,16,12,19],[20,21,10,11,13,14,22,23,24,25]]
def s25d5:=mD WD WP 40 59 [0xce3014f705ce3f940145b2012c45d6b230125b2f72b1f4d312453f630b1]
def s25x5:=t16 s25d5
def s25d6:=mD WD WP 63 75 [0x301b445ce3012ace301730124c4530127b2301245b2301253c30124530c1b0301f04ad6301a]
def s25x6:=t16 s25d6
def s25d7:=mD WD WP 6 6 [3150405]
set_option maxHeartbeats 0 in
theorem s25L:Lw true R5 s25T 8:=by
 have z:∀ s∈s25Z,SP true R5 s25T s:=zS 4 s25B s1B s1L (zS 24 s25B s0B s0L (zS 0 s25B s0B s0L (zS 0 s25B s0B s0L (zS 0 s25B s23B s23L (zS 8 s25B s10B s10L (zS 2 s25B s3B s3L (zE 1 4 s25B s24B s24L (zE 2 4 s25B s14B s14L (zS 6 s25B s6B s6L (zN))))))))))
 have tp:TP true R5 s25T s25t:=mTP2 z
 have c:=mDC2 s25B tp 15 8191 19 13 8192 (oL [4504149450301441,0x200100080040020,563018681287680,0x40020010008004]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,127]) [8,32,128,256,1024,2048,4096,8192,16384,32768,262144,524288,2097152,4194304,8388608,67108864,134217728,536870912,2147483648] [1,2,4,16,64,512,65536,131072,1048576,16777216,33554432,268435456,1073741824] s25C1
 have l5:=lSF2 s25d5 0 [] (dH s25P 15 18 [0xe11e00767e3225100]) c (LN0 true s25T 4)
 have l6:=lSF2 s25d6 7 s25x5 (dH s25P 246 42 [0xe740e741143113040e51e2023520e3211200140e154450e1545404053530e15b15b20ef003e10e918013113219113130e21a0e21e50ef2080e131133b711330,0xe2b80e11e202e10e121150e318002e10e12b3b020802e10e12b32b40ef0023230e230245321160062521122112e00e7636326b560610e0611200104501021512,0x21122160101e50b610131210061e251b021b9151e2]) c l5
 have l7:=lSF2 s25d7 11 s25x6 (dH s25P 41 53 [0x3030e24b10b280b0b40b5b6ba003bb4439393bc040a0a0bd4be4]) c l6
 exact lSr2 s25B l7
def s26T:=0x8282828282828282
def s26E:=[(0,0,1),(1,1,3),(2,1,5)]
theorem s26B:bOK s26T R3 s26E=true:=by decide +kernel
def s26t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[1,7],[0,2,3,4,5,6])
def s26C1:=t16 s26t.cuts
def s26P:=[[0,1,2,3]]
def s26d1:=mD WD WP 6 13 [0xf61ba5f06f075]
def s26x1:=t16 s26d1
def s26d2:=mD WD WP 12 21 [0xba315f06b3f07305f61b3]
def s26x2:=t16 s26d2
def s26d3:=mD WD WP 4 4 [12309]
set_option maxHeartbeats 0 in
theorem s26L:Lw true R3 s26T 4:=by
 have tp:TP true R3 s26T s26t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s26T s)
 have c:=mDC2 s26B tp 0 63 2 6 64 65 4095 [2,128] [1,4,8,16,32,64] s26C1
 have l1:=lSF2 s26d1 0 [] (dH s26P 0 0 []) c (LN0 true s26T 0)
 have l2:=lSF2 s26d2 2 s26x1 (dH s26P 4 4 [272]) c l1
 have l3:=lSF2 s26d3 4 s26x2 (dH s26P 4 4 [291]) c l2
 exact lSr2 s26B l3
def s27T:=0x9890989098909890
def s27E:=[(0,4,5),(1,4,6),(2,0,4),(3,3,11)]
theorem s27B:bOK s27T R4 s27E=true:=by decide +kernel
def s27Z:=[(65280,4,[0,1,2],false),(255,4,[2,0,1],false)]
def s27C:=uC [104399488,102304384,1,0,2113,66112,3649,67136,4161,68160,5697,69184]
def s27t:Tb:=(s27C.map (mC true s27Z),[],[[]],[4,7,11,12,15],[0,1,2,3,5,6,8,9,10,13,14])
def s27C1:=t16 s27t.cuts
def s27P:=[[2,3,12,13,14,15,16,17,18,19,20,0,1,4,5,6],[7,8,9,10,11,21,22,23]]
def s27d3:=mD WD WP 33 71 [0xbade12530fd1a9b030fd127b030fd15ab03fd1280b03fa81b0f933b1fd1aa0b1fd15bb3]
def s27x3:=t16 s27d3
def s27d4:=mD WD WP 45 73 [0xba3012530deb0f0630b0f24b3f07b3301f37af61301af02b33c5b1301f39af23301af25b3]
def s27x4:=t16 s27d4
def s27d5:=mD WD WP 5 5 [196901]
set_option maxHeartbeats 0 in
theorem s27L:Lw true R4 s27T 6:=by
 have z:∀ s∈s27Z,SP true R4 s27T s:=zS 8 s27B s12B s12L (zS 0 s27B s26B s26L (zN))
 have tp:TP true R4 s27T s27t:=mTP2 z
 have c:=mDC2 s27B tp 12 2047 5 11 2048 17600780175361 0x7fffffffffffff [16,128,2048,4096,32768] [1,2,4,8,32,64,256,512,1024,8192,16384] s27C1
 have l3:=lSF2 s27d3 0 [] (dH s27P 2 4 [45233]) c (LN0 true s27T 2)
 have l4:=lSF2 s27d4 9 s27x3 (dH s27P 42 50 [0x122013410561010b278b3010110b4b510b69ab7010110b8b9]) c l3
 have l5:=lSF2 s27d5 12 s27x4 (dH s27P 24 31 [0x234567890e110ababbbc0e110e010e0]) c l4
 exact lSr2 s27B l5
def s28T:=0x8880b8b08880b8b0
def s28E:=[(0,6,7),(1,4,6),(2,0,4),(3,3,11),(4,4,20)]
theorem s28B:bOK s28T R5 s28E=true:=by decide +kernel
def s28Z:=[(2863289685,6,[0,1,2,3],false)]
def s28C:=uC [0]
def s28t:Tb:=(s28C.map (mC true s28Z),[],[[]],[4,5,7,11,12,13,15,23,27,31],[0,1,2,3,6,8,9,10,14,16,17,18,19,20,21,22,24,25,26,28,29,30])
def s28C1:=t16 s28t.cuts
def s28P:=[[0]]
def s28d5:=mD WD WP 6 6 [3150405]
set_option maxHeartbeats 0 in
theorem s28L:Lw true R5 s28T 6:=by
 have z:∀ s∈s28Z,SP true R5 s28T s:=zE 0 4 s28B s27B s27L (zN)
 have tp:TP true R5 s28T s28t:=mTP2 z
 have c:=mDC2 s28B tp 1 4194303 10 22 4194304 (oL [17592190238721,0x4000010000040,72057611217801216,262144]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) [16,32,128,2048,4096,8192,32768,8388608,134217728,2147483648] [1,2,4,8,64,256,512,1024,16384,65536,131072,262144,524288,1048576,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824] s28C1
 have l5:=lSF2 s28d5 0 [] (dH s28P 2 3 [233]) c (LN0 true s28T 4)
 exact lSr2 s28B l5
def s29T:=0xa8d8a8d8a8d8a8d8
def s29E:=[(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem s29B:bOK s29T R4 s29E=true:=by decide +kernel
def s29Z:=[(13107,4,[2,0,3],false),(61680,4,[3,1,0],true),(255,3,[1,2,0],false)]
def s29C:=uC [0,37953,1,2]
def s29t:Tb:=(s29C.map (mC true s29Z),[],[[]],[3,4,6,7,11,13,15],[0,1,2,5,8,9,10,12,14])
def s29C1:=t16 s29t.cuts
def s29P:=[[0,1,2,4,5,3,6]]
def s29d3:=mD WD WP 9 14 [0xf58312530f18b0]
def s29x3:=t16 s29d3
def s29d4:=mD WD WP 17 20 [0xf0631253012b45630125]
def s29x4:=t16 s29d4
def s29d5:=mD WD WP 5 5 [196901]
set_option maxHeartbeats 0 in
theorem s29L:Lw true R4 s29T 6:=by
 have z:∀ s∈s29Z,SP true R4 s29T s:=zS 0 s29B s26B s26L (zS 4 s29B s13B s13L (zS 0 s29B s0B s0L (zN)))
 have tp:TP true R4 s29T s29t:=mTP2 z
 have c:=mDC2 s29B tp 4 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) [8,16,64,128,2048,8192,32768] [1,2,4,32,256,512,1024,4096,16384] s29C1
 have l3:=lSF2 s29d3 0 [] (dH s29P 0 0 []) c (LN0 true s29T 2)
 have l4:=lSF2 s29d4 2 s29x3 (dH s29P 8 8 [1114900]) c l3
 have l5:=lSF2 s29d5 3 s29x4 (dH s29P 20 22 [0xe130211254650e5221221]) c l4
 exact lSr2 s29B l5
def s30T:=0xa888f8d8a888f8d8
def s30E:=[(0,2,3),(1,1,3),(2,0,4),(3,5,13),(4,4,20)]
theorem s30B:bOK s30T R5 s30E=true:=by decide +kernel
def s30Z:=[(4278190335,6,[0,1,2,3],false)]
def s30C:=uC [0]
def s30t:Tb:=(s30C.map (mC true s30Z),[],[[]],[3,4,6,7,11,12,13,14,15,19,23,27,29,31],[0,1,2,5,8,9,10,16,17,18,20,21,22,24,25,26,28,30])
def s30C1:=t16 s30t.cuts
def s30P:=[[0]]
def s30d5:=mD WD WP 6 6 [3150405]
set_option maxHeartbeats 0 in
theorem s30L:Lw true R5 s30T 6:=by
 have z:∀ s∈s30Z,SP true R5 s30T s:=zE 3 4 s30B s29B s29L (zN)
 have tp:TP true R5 s30T s30t:=mTP2 z
 have c:=mDC2 s30B tp 1 262143 14 18 262144 (oL [0x40001000040001,281476050456576,4398063288384,0x40001000040001]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) [8,16,64,128,2048,4096,8192,16384,32768,524288,8388608,134217728,536870912,2147483648] [1,2,4,32,256,512,1024,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,268435456,1073741824] s30C1
 have l5:=lSF2 s30d5 0 [] (dH s30P 2 3 [233]) c (LN0 true s30T 4)
 exact lSr2 s30B l5
def s31T:=0xace4ace4ace4ace4
def s31E:=[(0,2,3),(1,0,2),(2,1,5),(3,3,11)]
theorem s31B:bOK s31T R4 s31E=true:=by decide +kernel
def s31Z:=[(52428,5,[2,3,0],true)]
def s31C:=uC [0]
def s31t:Tb:=(s31C.map (mC true s31Z),[],[[]],[2,5,6,7,10,11,13,15],[0,1,3,4,8,9,12,14])
def s31C1:=t16 s31t.cuts
def s31P:=[[0]]
def s31d5:=mD WD WP 5 5 [196901]
set_option maxHeartbeats 0 in
theorem s31L:Lw true R4 s31T 6:=by
 have z:∀ s∈s31Z,SP true R4 s31T s:=zS 2 s31B s9B s9L (zN)
 have tp:TP true R4 s31T s31t:=mTP2 z
 have c:=mDC2 s31B tp 1 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [4,32,64,128,1024,2048,8192,32768] [1,2,8,16,256,512,4096,16384] s31C1
 have l5:=lSF2 s31d5 0 [] (dH s31P 2 5 [61312]) c (LN0 true s31T 4)
 exact lSr2 s31B l5
def s32T:=0xaef0aef0aef0aef0
def s32E:=[(0,8,9),(1,8,10),(2,0,4),(3,1,9)]
theorem s32B:bOK s32T R4 s32E=true:=by decide +kernel
def s32Z:=[(21845,4,[1,2,3],false)]
def s32C:=uC [0]
def s32t:Tb:=(s32C.map (mC true s32Z),[],[[]],[4,5,6,7,9,10,11,13,15],[0,1,2,3,8,12,14])
def s32C1:=t16 s32t.cuts
def s32P:=[[0]]
def s32d4:=mD WD WP 5 5 [196901]
set_option maxHeartbeats 0 in
theorem s32L:Lw true R4 s32T 5:=by
 have z:∀ s∈s32Z,SP true R4 s32T s:=zS 0 s32B s1B s1L (zN)
 have tp:TP true R4 s32T s32t:=mTP2 z
 have c:=mDC2 s32B tp 1 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) [16,32,64,128,512,1024,2048,8192,32768] [1,2,4,8,256,4096,16384] s32C1
 have l4:=lSF2 s32d4 0 [] (dH s32P 2 3 [229]) c (LN0 true s32T 3)
 exact lSr2 s32B l4
def s33T:=0xaeeef580aeeef580
def s33E:=[(0,6,7),(1,5,7),(2,3,7),(3,0,8),(4,1,17)]
theorem s33B:bOK s33T R5 s33E=true:=by decide +kernel
def s33Z:=[(3435973836,7,[0,4,2,3],false),(4042322160,7,[0,1,3,4],false),(3425946675,6,[0,1,4,2],false),(50529027,4,[0,4,3],false),(4027576335,5,[0,1,2,4],false),(855651072,4,[4,2,0],true),(1347440720,4,[1,3,4],false),(3422604288,5,[2,4,0],true),(4278190335,5,[0,3,1,2],false),(52428,3,[2,3,0],false),(251662080,4,[0,1,4],true),(15728880,4,[0,1,4],false),(3435934515,7,[0,1,3,2],false)]
def s33C:=uC [0,182033350848,182100525249,174047461569,139688772289,98881,138445440,2,3,4,9016449,81209098944,98368,5,6,37447,38471,109643393,37959,8,9,36935,10,11,32844,34380,102335105,65606,136413825,33356,39359623,33868,99904,7,34368,33344,12,33856,99905,1]
def s33t:Tb:=(s33C.map (mC true s33Z),[],[[]],[7,8,10,12,13,14,15,17,18,19,21,22,23,25,26,27,29,31],[0,1,2,3,4,5,6,9,11,16,20,24,28,30])
def s33C1:=t16 s33t.cuts
def s33P:=[[14,8,13,5,23,20,0,15,6,16,22,12,10,2,18,19],[33,40,41,3,21,52,53,42,45,46,47,39,43,44,48,49],[27,50,51,55,29,57,34,35,25,54,58,38,1,17,28,56],[31,59,36,61,62,63,65,4,7,9,11,24,26,30,32,60],[37,64,66,67]]
def s33d4:=mD WD WP 18 41 [0xf96f591245f960f50b0fd279f961b0fd27af960b0]
def s33x4:=t16 s33d4
def s33d5:=mD WD WP 115 65 [0x3012f70c45b23012f7053f94012c45f9601247f9601245bbf59124c45bb0f50b0b230f50245b2f59124c45b20f50b03f59b13f591fbe245fd1653f591a30f50f,0xbeafd16530f50af630124c4530fd27bb0d0f6301245fd27cb23b030fd27d2f517]
def s33x5:=t16 s33d5
def s33d6:=mD WD WP 160 103 [0xfd1663124530124fab5f7130124530124f7053f9401245ce30124c45ceb2301245f973afd12d30b0fd12c301abb0124c45d6bb301245b230124c45b2b13f59b1,0x30f50b030f50245301f0424c45d6301a301fbeafd165301ad0b201245d0301f04ad0d63017b2f72b1d6b2b13012f5183f630127]
def s33x6:=t16 s33d6
def s33d7:=mD WD WP 37 50 [0xf11301245ceb3bbb330124c45d0301245b2b3301f04ad6301a]
def s33x7:=t16 s33d7
def s33d8:=mD WD WP 6 6 [3150405]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33L:Lw true R5 s33T 9:=by
 have z:∀ s∈s33Z,SP true R5 s33T s:=zS 2 s33B s24B s24L (zS 4 s33B s11B s11L (zE 1 3 s33B s31B s31L (zS 0 s33B s12B s12L (zE 2 3 s33B s32B s32L (zS 8 s33B s13B s13L (zS 4 s33B s1B s1L (zS 10 s33B s9B s9L (zE 3 4 s33B s20B s20L (zS 2 s33B s0B s0L (zS 8 s33B s13B s13L (zS 4 s33B s4B s4L (zE 1 4 s33B s17B s17L (zN)))))))))))))
 have tp:TP true R5 s33T s33t:=mTP2 z
 have c:=mDC2 s33B tp 40 16383 18 14 16384 (oL [72061992352890881,4503874522055680,281492157628480,0x400100040010004]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) [128,256,1024,4096,8192,16384,32768,131072,262144,524288,2097152,4194304,8388608,33554432,67108864,134217728,536870912,2147483648] [1,2,4,8,16,32,64,512,2048,65536,1048576,16777216,268435456,1073741824] s33C1
 have l4:=lSF2 s33d4 0 [] (dH s33P 0 0 []) c (LN0 true s33T 3)
 have l5:=lSF2 s33d5 4 s33x4 (dH s33P 30 51 [0x6b6d1b7b2bcd1c1b2b6b8b7b8dc38b8ddb8181de6b11df3b2b2]) c l4
 have l6:=lSF2 s33d6 20 s33x5 (dH s33P 387 8 [0x1ef20b02e00e11e52e10e123201616001b21b27e027200230216611b2b2192290e399b6b702021616d2d21b21b2b3b302027b40202bc5166115b23b251105225,0x5955b95b6bc927227a0429272b75241ef202e10e11e52e11ef200e51e55aa50e145540e15b9450ed5e10e850c1c2bd5be0e095f0072b1a240e0cd9bf0e236c,0x35c4f0100c5bdc5c3cdc38861c61b81b8d3d3c72ba2c5c50be0c4bfc48c618e23e0bbacea008e13e010a0a030bf8e91e13313ae127a4b3c808c9027227ab1b42,0xc77bb427b4c88c93d4b62ba7ce4b4705c20500f025702272b4ca0b3d52599cfb99cd527795e016161d61b21b24372727423027b4b1b199c8ca16611b2b219229,35697073]) c l5
 have l7:=lSF2 s33d7 28 s33x6 (dH s33P 488 120 [0x2e0b01b0b066b06b001b6010303010040e0b70e0bcb0e10e1202e00e3b0e90220e24242e21767621a10303a100b04e0c14e0c227020e32e0020bd0be202722f0,0x32242727a42240a0a042b54420e11006606001bf01003303001c30e12b502004c400cb0ebc60e5b95b95e20e55b9c75088cc3e1070bd00c600babbbacbbb3e17,0x878cc8c98cc1ced786c9186cc63e7c8d43e5ca7cf7d6472f044720e41060601010303010e0202040030ef00d80e1b3e1f05b3d5b30e5d9b3dab3babb35196965,0x1510303d01549292f0640e190cb0e290be00babb00d8cb009e25959d009050d0059db92772a44a504f07405442245cad952727217621762e27275143a153a22a,0x54a54e02e2b54422b404f08b444021746676241d7b41b13b13a14e02e1772ab1b1a42b5244c7cfdadb2b1b172422b522727a4b124b1ab1ab1442e1b4]) c l6
 have l8:=lSF2 s33d8 8 s33x7 (dH s33P 28 48 [0x6e1c033c0b6b5b5b7bcc1c2bd6e9c03b53c03c03beb5bfb5]) c l7
 exact lSr2 s33B l8
def s34T:=0xeaa8eaa8eaa8eaa8
def s34E:=[(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s34B:bOK s34T R4 s34E=true:=by decide +kernel
def s34Z:=[(50115,4,[0,1,3],false),(52275,4,[0,1,2],false),(61455,4,[0,1,2],false)]
def s34C:=uC [0,1,2]
def s34t:Tb:=(s34C.map (mC true s34Z),[],[[]],[3,5,7,9,11,13,14,15],[0,1,2,4,6,8,10,12])
def s34C1:=t16 s34t.cuts
def s34P:=[[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],[16,17,18,19,20]]
def s34d3:=mD WD WP 57 92 [0xf473025f863015fb83025f4b3015fb93125fd1b63015f933125fd1253015fd1663125fd12e30b0f5831b0f6230b0]
def s34x3:=t16 s34d3
def s34d4:=mD WD WP 77 112 [0xba3012530deb0f0630b0f24b3f07b3301f37af61301af02b3f11b33012b45630125ceb33c5b1301f39a3c301a3012f3a530c11253012f2a5]
def s34x4:=t16 s34d4
def s34d5:=mD WD WP 5 5 [196901]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34L:Lw true R4 s34T 6:=by
 have z:∀ s∈s34Z,SP true R4 s34T s:=zE 1 2 s34B s4B s4L (zE 1 3 s34B s4B s4L (zE 2 3 s34B s4B s4L (zN)))
 have tp:TP true R4 s34T s34t:=mTP2 z
 have c:=mDC2 s34B tp 3 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [8,32,128,512,2048,8192,16384,32768] [1,2,4,16,64,256,1024,4096] s34C1
 have l3:=lSF2 s34d3 0 [] (dH s34P 0 0 []) c (LN0 true s34T 2)
 have l4:=lSF2 s34d4 12 s34x3 (dH s34P 30 34 [0x31405160728092a1b02b11b22b3001122]) c l3
 have l5:=lSF2 s34d5 18 s34x4 (dH s34P 24 34 [0x3456789ab0b1b2b3b4b500b6b711b8b922]) c l4
 exact lSr2 s34B l5
def s35T:=0xeae8ffa8eae8ffa8
def s35E:=[(0,2,3),(1,1,3),(2,1,5),(3,0,8),(4,6,22)]
theorem s35B:bOK s35T R5 s35E=true:=by decide +kernel
def s35Z:=[(4278190335,6,[0,1,2,3],false),(16711680,4,[0,1,2],false),(1145324612,3,[2,3,4],false),(858993459,4,[0,3,2,4],false),(252645135,4,[0,3,1,4],false),(1347440720,3,[1,3,4],false),(3435934515,6,[0,2,3,1],false),(4042264335,6,[0,1,3,2],false)]
def s35C:=uC [0,1,2,3,4,5,99904,6,7,40006,101959]
def s35t:Tb:=(s35C.map (mC true s35Z),[],[[]],[3,5,7,8,9,10,11,12,13,14,15,19,21,22,23,25,27,29,30,31],[0,1,2,4,6,16,17,18,20,24,26,28])
def s35C1:=t16 s35t.cuts
def s35P:=[[2,1,5,3,4,0,6,11,12,17,7,14,16,22,8,13],[15,18,19,21,24,25,20,23,31,34,26,27,28,29,30,32],[33,35,36,37,38,39,41,42,50,51,52,56,57,58,59,60],[63,65,40,43,44,45,46,47,48,49,53,54,55,61,62,9],[64,10,66,67,68,69]]
def s35d3:=mD WD WP 10 22 [0xfd1b7f72305fd1b8f72315]
def s35x3:=t16 s35d3
def s35d4:=mD WD WP 77 10 [0xc73f34245cd3fa8b0b201c6b456b201c650f8412c45b20f95125b201fd167afd168f723015fbcb3b2fd1b73025fbff723015f52b3fd1b8b23125fd1693f39245,0xfd1b93c5b0]
def s35x4:=t16 s35d4
def s35d5:=mD WD WP 303 86 [0x30fd1a6245f4730b03012f0aa301af303012af3030125c73de124530f34afb830b0f4b301b03012fd27e7f063f0f1273fd124b0fb93b13012fd159a301afc030,0x12afc0301253fa81245f933b1cd30f37b0fd125301a3012fd27f7f6130be27b23012b45b2b16b20125b23b13c5012c45b2301c645b23f0f0125b230beafd168b,0x230ab2fbcb1fbfb2b1b2f52b1b23012c65b23017b2f723015b23c50125c7b23b0cdb330f8412453012fd12f7fd169301273c5f39a3c512f3aa3c502f2a73f0f1,0xf392730beb0fd1b9301a3012fba7cdf2330273012fd1a77c7f2531273fa90b030f95b03f6e0b0301fd167a]
def s35x5:=t16 s35d5
def s35d6:=mD WD WP 114 30 [0xba30124530deb0f0630b0f24b3f07b3301f37af61301af02b33012b47630127bbb33012c45b2301245b2301253c501245301f39af23301af25b33012f3a7c730,0x1273f0fb13012f2a7cd3012730beb0]
def s35x6:=t16 s35d6
def s35d7:=mD WD WP 6 6 [3150405]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35L:Lw true R5 s35T 8:=by
 have z:∀ s∈s35Z,SP true R5 s35T s:=zE 3 4 s35B s34B s34L (zS 16 s35B s4B s4L (zS 2 s35B s0B s0L (zS 0 s35B s7B s7L (zS 0 s35B s7B s7L (zS 4 s35B s0B s0L (zE 1 4 s35B s19B s19L (zE 2 4 s35B s19B s19L (zN))))))))
 have tp:TP true R5 s35T s35t:=mTP2 z
 have c:=mDC2 s35B tp 11 4095 20 12 4096 (oL [281543712968705,281543712968705,281543712968705,281543712968705]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) [8,32,128,256,512,1024,2048,4096,8192,16384,32768,524288,2097152,4194304,8388608,33554432,134217728,536870912,1073741824,2147483648] [1,2,4,16,64,65536,131072,262144,1048576,16777216,67108864,268435456] s35C1
 have l3:=lSF2 s35d3 0 [] (dH s35P 0 0 []) c (LN0 true s35T 2)
 have l4:=lSF2 s35d4 2 s35x3 (dH s35P 7 7 [84965256]) c l3
 have l5:=lSF2 s35d5 15 s35x4 (dH s35P 139 47 [0xe13030e430301170e24070010e3420e542110022302800810b41e00121101101b01e061e0b5001101b16101961b161b6b72bb961b8b20bc1b4b01e4b061e0b6,0xb7b8b21e30b530051b90e3303b90ba0033bab1142193011]) c l4
 have l6:=lSF2 s35d6 59 s35x5 (dH s35P 602 111 [0xe327004810b4b00011001e00b5b10e33030e920904b6002b7010bb1a110e32041b801001e00aa0e320b20e2303010313110e53030e2bc0e0b90410babf00110,0x1e00c0c1040e3420404e0220032c20302c3002bd12c41b31120e421c501001e00b3b30e040e1be2423003001241411204042200241101e2c61c701303021424,0x2105115110e22040151e1055101e101c81e10e2204155101c91e20e32021e2c91ca0201ef80300342241d75e01e001e001e2cb110cc1121e4d800d9da22db1dc,0xdd61de0e22021c6c70c81cd02010ce112cf10df033200cacd33001f0031311f0104d030d13d240e84d00e1d3030d4210f021a110023033001f0331311b323002,0x230043f042d50e431f0501011a0e640d64f060e010e110d101101e2400210110551e150f0730113234015115931ce3d6101e10f08033b21cb113234135e01e00,0x1d331e20112e01020212d2230301141e34112551e150f0940300311415115bd41cf4d5141e10f0a044be1cc3030d441e045e01e041e3411]) c l5
 have l7:=lSF2 s35d7 24 s35x6 (dH s35P 42 64 [0x78b4b0b5b19b61b7bb1b81b21bcb9babfc0c11c2c31bd11a1c4c51be11b31155]) c l6
 exact lSr2 s35B l7
def s36T:=0xacf8acf8acf8acf8
def s36E:=[(0,2,3),(1,1,3),(2,0,4),(3,2,10)]
theorem s36B:bOK s36T R4 s36E=true:=by decide +kernel
def s36Z:=[(52428,4,[0,2,3],false),(21845,4,[1,2,3],false),(65280,3,[0,1,2],false)]
def s36C:=uC [0,33857,1,2]
def s36t:Tb:=(s36C.map (mC true s36Z),[],[[]],[3,4,5,6,7,10,11,13,15],[0,1,2,8,9,12,14])
def s36C1:=t16 s36t.cuts
def s36P:=[[0,1,2,4,5,3,6]]
def s36d3:=mD WD WP 8 15 [0xf4d3125fd1af0b1]
def s36x3:=t16 s36d3
def s36d4:=mD WD WP 13 20 [0xf23312530c1b1fbb30b0]
def s36x4:=t16 s36d4
def s36d5:=mD WD WP 5 5 [196901]
set_option maxHeartbeats 0 in
theorem s36L:Lw true R4 s36T 6:=by
 have z:∀ s∈s36Z,SP true R4 s36T s:=zS 2 s36B s6B s6L (zS 0 s36B s1B s1L (zS 8 s36B s0B s0L (zN)))
 have tp:TP true R4 s36T s36t:=mTP2 z
 have c:=mDC2 s36B tp 4 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) [8,16,32,64,128,1024,2048,8192,32768] [1,2,4,256,512,4096,16384] s36C1
 have l3:=lSF2 s36d3 0 [] (dH s36P 0 0 []) c (LN0 true s36T 2)
 have l4:=lSF2 s36d4 2 s36x3 (dH s36P 8 8 [1114945]) c l3
 have l5:=lSF2 s36d5 3 s36x4 (dH s36P 21 24 [0xe112121221220e130e24556]) c l4
 exact lSr2 s36B l5
def s37T:=0xacd8acd8acd8acd8
def s37E:=[(0,2,3),(1,1,3),(2,0,4),(3,2,10)]
theorem s37B:bOK s37T R4 s37E=true:=by decide +kernel
def s37Z:=[(52428,4,[0,2,3],false),(13107,4,[2,0,3],false),(61680,4,[3,1,0],true),(21845,4,[1,2,3],false),(42405,4,[0,1,3],false),(65280,3,[0,1,2],false),(255,3,[1,2,0],false)]
def s37C:=uC [67667584,67112577,2,3649,3,34368,66112,65601,4,0,1,5,6,67136,66625]
def s37t:Tb:=(s37C.map (mC true s37Z),[],[[]],[3,4,6,7,10,11,13,15],[0,1,2,5,8,9,12,14])
def s37C1:=t16 s37t.cuts
def s37P:=[[2,4,11,3,5,8,9,10,15,12,6,7,16,17,18,19],[20,0,1,13,21,22,14]]
def s37d3:=mD WD WP 5 9 [64458857285]
def s37x3:=t16 s37d3
def s37d4:=mD WD WP 45 64 [0xf02012b45f0230c12530c11b4530f10125fbd30b0cdce3015301f74253f6e01a]
def s37x4:=t16 s37d4
def s37d5:=mD WD WP 26 34 [0xf02301253012b45ce3012530c1b0cd30b0]
def s37x5:=t16 s37d5
def s37d6:=mD WD WP 5 5 [196901]
set_option maxHeartbeats 0 in
theorem s37L:Lw true R4 s37T 7:=by
 have z:∀ s∈s37Z,SP true R4 s37T s:=zS 2 s37B s6B s6L (zS 0 s37B s26B s26L (zS 4 s37B s13B s13L (zS 0 s37B s1B s1L (zE 0 2 s37B s4B s4L (zS 8 s37B s0B s0L (zS 0 s37B s0B s0L (zN)))))))
 have tp:TP true R4 s37T s37t:=mTP2 z
 have c:=mDC2 s37B tp 15 255 8 8 256 72340172838076673 (oL [0xfffffffffffffff,15]) [8,16,64,128,1024,2048,8192,32768] [1,2,4,32,256,512,4096,16384] s37C1
 have l3:=lSF2 s37d3 0 [] (dH s37P 2 4 [46775]) c (LN0 true s37T 2)
 have l4:=lSF2 s37d4 1 s37x3 (dH s37P 9 10 [15057849008]) c l3
 have l5:=lSF2 s37d5 8 s37x4 (dH s37P 112 4 [0x354645371052593310e08104b10181e0212aa32743426b22b305011213443500b41e0211b899b51b9150b1b2934963974b0b020e2201ba51344320e02b5bb2,8416]) c l4
 have l6:=lSF2 s37d6 5 s37x5 (dH s37P 24 28 [0x161710081b11b270067676b30b40]) c l5
 exact lSr2 s37B l6
def s38T:=0xacccf8d8acccf8d8
def s38E:=[(0,2,3),(1,1,3),(2,0,4),(3,5,13),(4,2,18)]
theorem s38B:bOK s38T R5 s38E=true:=by decide +kernel
def s38Z:=[(1145324612,4,[2,4,3],false),(5570645,3,[1,2,4],false),(4042260480,3,[0,1,3],false),(255,3,[1,2,0],false),(808464432,3,[4,0,3],true),(4278255360,6,[0,1,2,4],false),(4042322160,5,[4,3,1,0],true),(3435934515,7,[0,1,2,3],false),(4278190335,7,[0,1,2,3],false)]
def s38C:=uC [65600,1,2,3,66624,4,5,0,6,7,98885,8,33351,98888,99909,7750]
def s38t:Tb:=(s38C.map (mC true s38Z),[],[[]],[3,4,6,7,11,12,13,14,15,18,19,22,23,26,27,29,31],[0,1,2,5,8,9,10,16,17,20,21,24,25,28,30])
def s38C1:=t16 s38t.cuts
def s38P:=[[2,0,1,3,7,6,5,8,16,10,17,18,14,9,19,21],[23,4,20,15,22,24,26,11,12,13,25,27]]
def s38d4:=mD WD WP 11 18 [0xf020c1c453f750c145]
def s38x4:=t16 s38d4
def s38d5:=mD WD WP 68 97 [0xf02012c45f0230c145b2012c4530c11af52301245d9b230125b2f52b1b230c1153c11f6545f4d3c11ad930c1a3f75012a]
def s38x5:=t16 s38d5
def s38d6:=mD WD WP 54 64 [0xf0230124530124c4530127b2301245b2301253c50124530c11730be12ad930b0]
def s38x6:=t16 s38d6
def s38d7:=mD WD WP 6 6 [3150405]
set_option maxHeartbeats 0 in
theorem s38L:Lw true R5 s38T 8:=by
 have z:∀ s∈s38Z,SP true R5 s38T s:=zS 2 s38B s3B s3L (zS 0 s38B s0B s0L (zS 20 s38B s0B s0L (zS 0 s38B s0B s0L (zS 4 s38B s2B s2L (zS 8 s38B s36B s36L (zS 4 s38B s10B s10L (zE 1 4 s38B s17B s17L (zE 3 4 s38B s37B s37L (zN)))))))))
 have tp:TP true R5 s38T s38t:=mTP2 z
 have c:=mDC2 s38B tp 16 32767 17 15 32768 (oL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) [8,16,64,128,2048,4096,8192,16384,32768,262144,524288,4194304,8388608,67108864,134217728,536870912,2147483648] [1,2,4,32,256,512,1024,65536,131072,1048576,2097152,16777216,33554432,268435456,1073741824] s38C1
 have l4:=lSF2 s38d4 0 [] (dH s38P 7 7 [18878976]) c (LN0 true s38T 3)
 have l5:=lSF2 s38d5 2 s38x4 (dH s38P 101 116 [0x112200110e028020e21120011211081e020022110e3121e0081012012020e0103303013321e122b61e32b62123e01e12e2633a030e13e100301a]) c l4
 have l6:=lSF2 s38d6 12 s38x5 (dH s38P 298 79 [0x61161125523003661010408041172a72003310140b030410160b2101040e7202920bc025051e44014814212944b0410121414bd10142b309920e12be029900,0x3116300b723321e040b01031413b13b8b4323234b0431143b83b923321e24141212414121412b5b1e021416440011256230031001661e221210717a10b313b52,0x1ba6bf1610131015e020230070bb0101303310130e020320e51c00101160025020e0b46003bb0e3]) c l5
 have l7:=lSF2 s38d7 9 s38x6 (dH s38P 33 47 [0x4e27485e14ab04b3b7b44745e1b24b245b95e1b57ba75e1]) c l6
 exact lSr2 s38B l7
def s39T:=0xaac8ff88aac8ff88
def s39E:=[(0,2,3),(1,1,3),(2,18,22),(3,0,8),(4,6,22)]
theorem s39B:bOK s39T R5 s39E=true:=by decide +kernel
def s39Z:=[(1145324612,4,[2,3,4],false),(4042322160,6,[0,1,3,4],false)]
def s39C:=uC [0,1]
def s39t:Tb:=(s39C.map (mC true s39Z),[],[[]],[3,7,8,9,10,11,12,13,14,15,19,22,23,25,27,29,31],[0,1,2,4,5,6,16,17,18,20,21,24,26,28,30])
def s39C1:=t16 s39t.cuts
def s39P:=[[0,1]]
def s39d6:=mD WD WP 6 6 [3150405]
set_option maxHeartbeats 0 in
theorem s39L:Lw true R5 s39T 7:=by
 have z:∀ s∈s39Z,SP true R5 s39T s:=zS 2 s39B s1B s1L (zS 4 s39B s36B s36L (zN))
 have tp:TP true R5 s39T s39t:=mTP2 z
 have c:=mDC2 s39B tp 2 32767 17 15 32768 (oL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) [8,128,256,512,1024,2048,4096,8192,16384,32768,524288,4194304,8388608,33554432,134217728,536870912,2147483648] [1,2,4,16,32,64,65536,131072,262144,1048576,2097152,16777216,67108864,268435456,1073741824] s39C1
 have l6:=lSF2 s39d6 0 [] (dH s39P 7 12 [0xefc010e21ed]) c (LN0 true s39T 5)
 exact lSr2 s39B l6
def s40T:=0xaaa8c888aaa8c888
def s40E:=[(0,2,3),(1,1,3),(2,10,14),(3,6,14),(4,5,21)]
theorem s40B:bOK s40T R5 s40E=true:=by decide +kernel
def s40Z:=[(3284386755,5,[0,1,3,4],false),(3425946675,5,[0,1,2,4],false),(2863289685,6,[0,1,2,3],false),(4026593280,3,[0,1,4],false)]
def s40C:=uC [0,1,2,33858,3,34370]
def s40t:Tb:=(s40C.map (mC true s40Z),[],[[]],[3,7,11,14,15,19,21,23,25,27,29,31],[0,1,2,4,5,6,8,9,10,12,13,16,17,18,20,22,24,26,28,30])
def s40C1:=t16 s40t.cuts
def s40P:=[[4,0,1,2,6,7,5,8,9,10,11,12,13,14,15,3],[16,17,18,19,20,21,22,23]]
def s40d4:=mD WD WP 44 76 [0xf4730245f86301afd1b6b3fd12e302afd16ab3fd1ba301ad4312af5a301af3c312afd16b30b0]
def s40x4:=t16 s40d4
def s40d5:=mD WD WP 68 112 [0xba30124530deb0f0630b0f24b3f07b3f02b3f11b3ceb33c5b13c3b13f0fb130124fd1645bf301245fd1bbb330beb0d930b0301f04ad6301a]
def s40x5:=t16 s40d5
def s40d6:=mD WD WP 6 6 [3150405]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40L:Lw true R5 s40T 7:=by
 have z:∀ s∈s40Z,SP true R5 s40T s:=zE 1 2 s40B s20B s20L (zE 1 3 s40B s20B s20L (zE 0 4 s40B s34B s34L (zS 12 s40B s0B s0L (zN))))
 have tp:TP true R5 s40T s40t:=mTP2 z
 have c:=mDC2 s40B tp 6 1048575 12 20 1048576 (oL [1099512676353,1099512676353,1099512676353,1099512676353]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) [8,128,2048,16384,32768,524288,2097152,8388608,33554432,134217728,536870912,2147483648] [1,2,4,16,32,64,256,512,1024,4096,8192,65536,131072,262144,1048576,4194304,16777216,67108864,268435456,1073741824] s40C1
 have l4:=lSF2 s40d4 0 [] (dH s40P 0 0 []) c (LN0 true s40T 3)
 have l5:=lSF2 s40d5 10 s40x4 (dH s40P 34 39 [0x14253b41020360708192a3610201b00b12b20b3]) c l4
 have l6:=lSF2 s40d6 18 s40x5 (dH s40P 36 50 [0x4578900ab000b13e1b2011b3022b5b6b7b80e1b90ba0bb0bc0]) c l5
 exact lSr2 s40B l6
def s41T:=0xe8eae8eae8eae8ea
def s41E:=[(0,0,1),(1,4,6),(2,2,6),(3,1,9)]
theorem s41B:bOK s41T R4 s41E=true:=by decide +kernel
def s41Z:=[(65280,4,[0,1,2],false)]
def s41C:=uC [0]
def s41t:Tb:=(s41C.map (mC true s41Z),[],[[]],[1,3,5,6,7,11,13,14,15],[0,2,4,8,9,10,12])
def s41C1:=t16 s41t.cuts
def s41P:=[[0]]
def s41d4:=mD WD WP 5 5 [196901]
set_option maxHeartbeats 0 in
theorem s41L:Lw true R4 s41T 5:=by
 have z:∀ s∈s41Z,SP true R4 s41T s:=zS 8 s41B s4B s4L (zN)
 have tp:TP true R4 s41T s41t:=mTP2 z
 have c:=mDC2 s41B tp 1 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) [2,8,32,64,128,2048,8192,16384,32768] [1,4,16,256,512,1024,4096] s41C1
 have l4:=lSF2 s41d4 0 [] (dH s41P 2 3 [227]) c (LN0 true s41T 3)
 exact lSr2 s41B l4
def s42T:=0xa8c8f8d8a8c8f8d8
def s42E:=[(0,2,3),(1,1,3),(2,0,4),(3,5,13),(4,4,20)]
theorem s42B:bOK s42T R5 s42E=true:=by decide +kernel
def s42Z:=[(4278190335,6,[0,1,2,3],false),(4042322160,5,[4,3,1,0],true),(255,3,[1,2,0],false),(4294901760,5,[0,1,2,3],false),(808464432,3,[4,0,3],true),(3435934515,6,[0,2,1,3],false),(4278255360,4,[0,2,1,4],false),(4042260480,3,[0,1,3],false),(2857740885,5,[2,0,1,4],false)]
def s42C:=uC [0,6721,7745,2,3,4,5,37441,6,33856,102467,103491,101445,7,8,1,65605,66629]
def s42t:Tb:=(s42C.map (mC true s42Z),[],[[]],[3,4,6,7,11,12,13,14,15,19,22,23,27,29,31],[0,1,2,5,8,9,10,16,17,18,20,21,24,25,26,28,30])
def s42C1:=t16 s42t.cuts
def s42P:=[[3,5,1,4,8,2,15,0,11,13,10,25,7,19,6,18],[20,21,22,26,27,49,83,23,24,41,46,60,28,29,31,38],[39,42,44,45,47,14,30,32,34,35,36,37,40,43,48,50],[51,52,53,55,56,57,64,65,68,70,72,73,74,78,79,81],[82,84,85,87,89,90,94,95,96,97,99,101,161,33,54,58],[59,61,62,63,66,69,71,75,76,77,80,86,88,92,93,98],[100,102,103,105,106,12,67,91,104,107,108,110,111,112,113,114],[115,116,117,118,119,120,121,124,129,130,131,132,133,134,135,142],[144,145,146,152,153,170,9,16,17,109,122,123,125,126,127,128],[136,137,138,139,140,141,143,147,148,149,150,151,154,155,156,157],[158,159,160,162,163,164,165,166,167,168,169,171,172,173,174,175],[176,177,178,179]]
def s42d3:=mD WD WP 42 85 [0xf4bf75015f4d3f1845f02f74f65b0cdfd1bc305f750f1825fd28031b031fd1bdb0f6e0c1c453c11fd1bd5]
def s42x3:=t16 s42d3
def s42d4_0:=mD WD WP 357 85 [0xf47302c45b2f473025301f0ac45b2301f0a5f86301c45fd28131245f4bba31afd28230125f4bf06314530f851c45f4b30b0f4bb23015d930f3425fd28330145d,0x930f851530fd1b0145f4b30be15d9f4b30afd16c3014530fd284b0f750de12530fd127c145fd28530125f06f75b1f02f5230afbff0230c15f0230f5025fd1bef,0x230c15f0230c1c45f02b230c15f023f6524530c1f18af020c1f74af1ff020c1af023c1f65af4df023c1afd1bc30125cdf713015fd1bf301253fd2860145fd28,0x7301253fd288014531f65b4af75012b4530f18be25d930f18a30f182c45b230f18253c30f184530fd1c0f1825fd1c130b030f18f04456f4d31afd130301256f7,0x5b13f6f12c45cd3f6f145d93f6f125faa312c45d9fbd3025fd1c2012c45fd12bb33012fd289531f652c45]
def s42d4_1:=mD WD WP 124 89 [0xf4d312c45cd30c1a3c11f65af4d3c11af6e012afc1b3cdf6e01acdfc1b1cdf523045b2301fd16d5cdb2f52305f523c5025cdf523b0cdf52305b20f84125fd129,0xb20b0fd1b33b1d930fd1c3afd28a302453f6e0c1a31f74f65af1ff4d31afd1c4312acdfd1c431acdfd28b3015]
def s42d4:=(s42d4_0++s42d4_1)
def s42x4:=t16 s42d4
def s42d5_0:=mD WD WP 372 67 [0xf06301245f4730a301f0aaf86301af3030125ba3de1245ba3012c45b2ba30125ba312f3a45f063de12730de12c45b230de12530f341245fd28c30b030f85de17,0x30f85af4b30deb0f4b30a30dec1b0cd30dea30debe125d930dea30de1245fd28d30b030fd127b0f063012fd1b45f0630fd28e125f06f2431245f063012c45f06,0xb230125f063c51245f06f253b0f06312f3a7c7f063127f063f0fb0f0630c117cdf0630af0630be125d9f0630af243012c45f24b23012530fd1241245f02f0730,0xaf073012fd28f5fc0f0730125fc0b1f073012c45b2f073012530fd1231245fbff0230125fbfb1fd1bef02b3f023012c45f02b230125f25f0230245f0230c1af0,0x230c1730fd29012afd12e30b0f7130125f11301b445f113012c45c7f1130145cdb3]
def s42d5_1:=mD WD WP 348 116 [0xd9f11301253012b4c45b23012b45f4c301b445f583012730c11b4730f1012730be12b45d930b030fd291124530f18b030f18a63012c456b23012563c30145630,0xc1a630be125d9630a6301f044530f6f1273b1faa3b1fbd30b1ce3012c45ce301f3a45cdce3017d9ce30125fd12d301245b230125cdbb301453c5012c45f253b1,0x3c3b13012f3a7c730127f4cb330c1b030c117cd3012acd301730f50125f52301245cdb23017b230fd1c5125b2fbc30ab2f52b1b3b23c5b1f25b23b0b23012f3a,0x5c7b230125b230c115cdb230125cdb2301530f841245fd12930b030f3bb0f0330b0fd1c2b3fd12bb330c11f3a730fd1c312730be12f3a5d930b0]
def s42d5_2:=mD WD WP 166 19 [0x301f04f3a453fa90127fd16e3b13fd15eb1fd2923b13fd293b1cdf4c3017d9f4c3012530f951245fd13130b0301f74af1f301a301f65a3b1f4d31b0cd30c1a30,0xc11f74af1f30c11730c11f6573b1f4d3c11a3f6e012afc13b130fd1c6b0cd301f047cd3f6e017cdfc13b0cd30fd1c6acd301fd1c77301fd167253f7501a3012f,0x5145f5330127fd16bb3]
def s42d5:=(s42d5_0++(s42d5_1++s42d5_2))
def s42x5:=t16 s42d5
def s42d6:=mD WD WP 131 55 [0xba30124530deb0f0630b0f24b3f07b3f02b3f11b33012b47630127ceb3bbb33012c45b2301245b2301253c501245f253b13c3b13012f3a7c730127f4cb33f0fb,0x130c1b030c117cd3012acd301730be12a30be125d930b0301f04245]
def s42x6:=t16 s42d6
def s42d7:=mD WD WP 6 6 [3150405]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s42L:Lw true R5 s42T 8:=by
 have z:∀ s∈s42Z,SP true R5 s42T s:=zE 3 4 s42B s29B s29L (zS 4 s42B s10B s10L (zS 0 s42B s0B s0L (zS 16 s42B s20B s20L (zS 4 s42B s2B s2L (zE 1 4 s42B s31B s31L (zS 8 s42B s7B s7L (zS 20 s42B s0B s0L (zE 0 3 s42B s41B s41L (zN)))))))))
 have tp:TP true R5 s42T s42t:=mTP2 z
 have c:=mDC2 s42B tp 18 131071 15 17 131072 (oL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) [8,16,64,128,2048,4096,8192,16384,32768,524288,4194304,8388608,134217728,536870912,2147483648] [1,2,4,32,256,512,1024,65536,131072,262144,1048576,2097152,16777216,33554432,67108864,268435456,1073741824] s42C1
 have l3:=lSF2 s42d3 0 [] (dH s42P 0 0 []) c (LN0 true s42T 2)
 have n3:9=s42d3.length:=by decide +kernel
 have l4_0:=lSF2 s42d4_0 9 s42x3 (dH s42P 16 29 [0x7b4b425b2b5b5b2b6b6b7b7b2b7bc]) c l3 n3
 have l4_1:=lSF2 s42d4_1 9 s42x3 (dH s42P 10 18 [0xbdb0b8b0e0b50b20b6]) c l3 n3
 have l4:=(LNa l4_0 l4_1)
 have n4:89=s42d4.length:=by decide +kernel
 have l5_0:=lSF2 s42d5_0 89 s42x4 (dH s42P 173 125 [0x301e1b4b2b5b61e10e01b7001250101bcbd2b4b5b7b0b35b2b60b107b8b9c10c204cb404b900c30cc0b84f1244bdb8c1c2cdce0cf4d00cdc4cb2ccce043003c5,0x3bcb3b020f4b32c5a08f2a90d13be20475225e3220322c6d20205e2c7c852bfc752c6c91144d322ba4d2c811d4d5bfc9d6d702030250f130d8cad9da08d8]) c l4 n4
 have l5_1:=lSF2 s42d5_1 89 s42x4 (dH s42P 205 89 [0xf143f15c0424f164203ba4f17f184cadbdcf194ba4f2bddf1a42db7d95dcf15f192baa0de902f17f1b3df2f18f1a3f0000f010f1c10100caf1d0010120f1ef00,0xf1d1daf011f1c12f1e520e025e2f02f033f1ff04f05bb2bf50f06f07aabb2aa22f20f08bbf21f09bb28858e02e052c732992e05f0a02f0a8f2c00f2252055c6f,0x235e1f0bf0cf23f0df0ef2400255005c90e05f0b0058255f225f0cf0d20430f0e030130f020f031024f0ff0f2]) c l4 n4
 have l5_2:=lSF2 s42d5_2 89 s42x4 (dH s42P 151 86 [0x4303002f250300200304220024230012b1d3c00f0400b10b1010010100def0500101f10422bb0e0d40f26242baa0d50f271f260b1d6f0600b1010e0b110100f,0x271d7f0700101f201f2d2f10230f082f10f211f288f29f092250e0992e19923c4be55f16df5e1072272200]) c l4 n4
 have l5:=(LNa l5_0 (LNa l5_1 l5_2))
 have l6:=lSF2 s42d6 162 s42x5 (dH s42P 943 29 [0x1b41e126211b2014b5110b6013e010b7bc1e2bdb011b811f4c1e1bc1b91e0c1c2b4b9cb22c3cc0f124cd4ce00330cfd0c4c511b9d1be22c604400d23e0c70b31,0xb9c81bfc9d3bad4d5d6f4dd7f13d8d91d11e02210410033011c81e0daf141e1221f15be1c0604400f163e0f170f1811622c0dbdc6e1221f19c31c060440f2b0d,0xd3f1a33011c0262def1b6df6f00f016e1040f1c01022f1d0e17e000f1ef020e0f0300f1f0f040f0500f02040e0bbf064f07141f20f084f21242f09f0a4473370,0x1f2c41442624f22f2344743e047704ca0f0bf0cf0d4f0e4f24f0ff2540400f10f26001f27022f2d0e0770e0ca0f280f2900f2e0f2f030b301022f4e0770e0f3,0x30e1f3103bdc1bfdadb22def03bbf0bf283f303f3222f33f34f35f36f373e3f38f392f3af3b23f4f23323e3030b301022f500770e13033003300f3c05350e13,0xe00f510f520dd55f53f540e1b0c2c9f14dc55f1b0f06f0c0f3d55f3e0f3ff4000f415f42f4351f55f5611d3f32f3d2211041003301221e2be1c3122110140033,0x1ba1dff33f3e12121e10f57f5800f0df3400102210e077010e1101b8d44f29f5944f5af35f3fb1b11010e0f444f5b242f45f4611f47473371f5c1f5d0012211,0x4713e01771d5f1f4f36f401101101e10f5e0f5f04022f600e0770f070f370e0100f480f490e0f61f6201d6300302210770e030e11030f63f6406f000f08f0e0f,0x3800f650f6610f6700f4410042207702060f112060e11cfd710f68f69062626f010af39a0f410f6af6b1f6c012210a106f1160e262a624f6d4f6e1f6f4100227,0x337f0444f2ef3af42141f4860f1122066f4a4844f704f711f72416f116484f731d0f1316226f318f3b8f3cf431221181f2a962862099003300b3100330030770,0x22092030320e11c4d8109f7490dd62260f09f240091012210f45103e00e26266233f753e663e11c5d916226f05f0af0ff2f12211f461f496626620f76f7700f2,0x5300b310f4703002f7820f4a037e5]) c l5
 have l7:=lSF2 s42d7 29 s42x6 (dH s42P 46 77 [0xb4b2b5b6b766bcbdb0b8b9c13c23cbc3cc66f12cdcecfd0c433b3c5d16bec66d2c733c86bf377]) c l6
 exact lSr2 s42B l7
def s43T:=0xa8a8afa0a8a8afa0
def s43E:=[(0,4,5),(1,17,19),(2,1,5),(3,0,8),(4,3,19)]
theorem s43B:bOK s43T R5 s43E=true:=by decide +kernel
def s43Z:=[(13107,3,[0,3,2],false),(168430090,3,[1,3,4],false)]
def s43C:=uC [0,1]
def s43t:Tb:=(s43C.map (mC true s43Z),[],[[]],[5,7,8,9,10,11,13,15,19,21,23,27,29,31],[0,1,2,3,4,6,12,14,16,17,18,20,22,24,25,26,28,30])
def s43C1:=t16 s43t.cuts
def s43P:=[[0,1]]
def s43d5:=mD WD WP 6 6 [3150405]
set_option maxHeartbeats 0 in
theorem s43L:Lw true R5 s43T 6:=by
 have z:∀ s∈s43Z,SP true R5 s43T s:=zS 0 s43B s0B s0L (zS 1 s43B s0B s0L (zN))
 have tp:TP true R5 s43T s43t:=mTP2 z
 have c:=mDC2 s43B tp 2 262143 14 18 262144 (oL [0x40001000040001,281476050456576,4398063288384,0x40001000040001]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) [32,128,256,512,1024,2048,8192,32768,524288,2097152,8388608,134217728,536870912,2147483648] [1,2,4,8,16,64,4096,16384,65536,131072,262144,1048576,4194304,16777216,33554432,67108864,268435456,1073741824] s43C1
 have l5:=lSF2 s43d5 0 [] (dH s43P 9 12 [1171991167200]) c (LN0 true s43T 4)
 exact lSr2 s43B l5
def s44T:=0xaadde888aadde888
def s44E:=[(0,2,3),(1,1,3),(2,9,13),(3,5,13),(4,0,16)]
theorem s44B:bOK s44T R5 s44E=true:=by decide +kernel
def s44Z:=[(4042322160,7,[0,1,3,4],false),(252641280,4,[3,1,0],true),(4278255360,6,[0,1,2,4],false),(65280,4,[0,1,2],false),(15728880,3,[1,4,0],false),(1145324612,4,[2,4,3],false),(983055,3,[1,4,0],false),(858993459,6,[0,3,4,2],false),(252645135,6,[0,1,4,3],false),(61680,4,[0,1,3],false)]
def s44C:=uC [0,1,76579458,3,33344,4,37953,33856,5,6,33346,65605,38983,33352,33861,9,33864,33858,72775,101254784,76060807,69245063,43588743,8,7,2,65600,34375,67136,66119,98880,99392,99904,69184,100928,67655,68679]
def s44t:Tb:=(s44C.map (mC true s44Z),[],[[]],[3,7,11,13,14,15,16,18,19,20,22,23,25,27,29,31],[0,1,2,4,5,6,8,9,10,12,17,21,24,26,28,30])
def s44C1:=t16 s44t.cuts
def s44P:=[[1,3,8,5,0,7,4,9,14,11,12,2,6,25,15,23],[24,13,39,38,43,37,40,16,44,18,10,41,42,45,17,46],[47,49,50,51,19,20,21,22,27,48,30,55,58,35,36,26],[28,29,52,53,31,54,32,33,34,56,57,59,60,61]]
def s44d4:=mD WD WP 15 30 [0xfd16c30f044530fd2942afd29530b0]
def s44x4:=t16 s44d4
def s44d5:=mD WD WP 57 96 [0xfd16c3024530de24f5b530dec1f044530defd13227fd296301af063024f5b5f0630c1f0445f0630fd132273012fd2977]
def s44x5:=t16 s44d5
def s44d6:=mD WD WP 144 90 [0x30f85124530dec1ad930dea30de1f04ad630de1730fd298af0630c1ad9f0630af06301f04ad6f063017d9f11307ce30124f705ce30124c45d9ce30245301f042,0xc45301fbe245301fd1c8a3fd1c51ad9f4c30b0301fd299a3024f5b530c1f044530fd1322a3012f51a312fd1337]
def s44x6:=t16 s44d6
def s44d7:=mD WD WP 67 100 [0x30de1245f0630b0f11b3ceb3bbb330124c45d0301245b2b3f4cb330124fd1645fd1bb30124530c1ad930b0301f04b0d6301a]
def s44x7:=t16 s44d7
def s44d8:=mD WD WP 6 6 [3150405]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s44L:Lw true R5 s44T 9:=by
 have z:∀ s∈s44Z,SP true R5 s44T s:=zS 4 s44B s14B s14L (zS 16 s44B s13B s13L (zS 8 s44B s5B s5L (zS 8 s44B s4B s4L (zS 4 s44B s0B s0L (zS 2 s44B s1B s1L (zS 0 s44B s0B s0L (zS 0 s44B s27B s27L (zS 0 s44B s29B s29L (zS 4 s44B s4B s4L (zN))))))))))
 have tp:TP true R5 s44T s44t:=mTP2 z
 have c:=mDC2 s44B tp 37 65535 16 16 65536 (oL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,65535]) [8,128,2048,8192,16384,32768,65536,262144,524288,1048576,4194304,8388608,33554432,134217728,536870912,2147483648] [1,2,4,16,32,64,256,512,1024,4096,131072,2097152,16777216,67108864,268435456,1073741824] s44C1
 have l4:=lSF2 s44d4 0 [] (dH s44P 0 0 []) c (LN0 true s44T 3)
 have l5:=lSF2 s44d5 3 s44x4 (dH s44P 29 35 [0x4400bab010b8060ba63b73110401b150151]) c l4
 have l6:=lSF2 s44d6 9 s44x5 (dH s44P 529 22 [0x2212b032312b0323300434403310013e073bf9e3599a90099b6ba03b0b03100166b8b6b7bf0b60b60b68b3b6bb668e358711710012a0312c01316b6b70101b66,0x33b0213212b032304403310013e079e060bc903b0b0310019e1b1b1a9b1b155c1bcb9c30b308b1b1bcbd558e06711710018e1be8b1b11c221012a5bcb90101b,0x1b1bc50107071131e07878711001e1710170110011c93107071131e0787be71170e01e071e1712102121101c90e3100100b011b011332a33104040e110e71b01,0x1310132231304040e110e72b122b122b11e5b122b11ef6007071131787811711001881771e02232233101e2b01e2304040e110e7cab8c1ca1e10e210e11e1010,0xe610e44040040e2cbb7b9cb0e11e10e210e11e30e34140e040e610ccbbbdcc3b3b331e20013b3b331e20010e010404110e11e4a2a2110404110b00b0100b0233,0x21e12e11121e623231ef00]) c l5
 have l7:=lSF2 s44d7 25 s44x6 (dH s44P 828 17 [0x2e76e12e6526e12e5620b4646644602ba21212e012020216b86e5b76bbbfc0bf2e26505454502e01212c1212020212e45e12e55e32b52e5b525b95e5bd5c2c3c,0x4c31e032e032e03034343032b2112030112e2332121e03212212332311312213b2113b213d47c51e53a2232cda3034343032211ce030112e2337321e0211c621,0x733231213212cd13b2113b213d57c71e20e01e021e0200114414010b41e82e102201e1020e01102201e200101101100101010012e10e1211c6020e310e2d6112,0xe220a0e220e2cf0e1cf0e440e040c80e2d70e210e210e020e020e04040e210e0d80e02e10e121120e220e221120e6d90ea1e12da1e1ab500114414010b41e82,0xe10b3201e30e02002b301e20201101101100b31db0101e0001132e032e01e03034343032a112030112e433231213212212332321e02112213b2113b213dc7d01,0xe22e30e121120e22020e220e121e12020e310e3dd0e640e040e2de0e210e01e021e020e2114414010b41e82e102201e20201102201e30e020011011001010100,0x1ab8b9a0b4b40b211b210010b4a0a11b210014e000df0b401d1001b20b30b30b30b30b410b3f004e0beb7bdbec511c71001be11d010011001d2bbc2d203301e0,0xf01121e40c801103301e021f021a1b51e4001001414001b414001d110011001010e11e0010e0110e010e010e010e010e0b40400440e110e0d3c0c4d30e11e10e,0x210e11e10e610e810]) c l6
 have l8:=lSF2 s44d8 15 s44x7 (dH s44P 34 63 [0xb5bab8b54e1b7b2b2bbc0c1b9bd4e1b5b2b5c2b5c4b5c54ce4e5c64c7b2c8b2]) c l7
 exact lSr2 s44B l8
def s45T:=0xa8c8eccca8c8eccc
def s45E:=[(0,12,13),(1,0,2),(2,9,13),(3,5,13),(4,2,18)]
theorem s45B:bOK s45T R5 s45E=true:=by decide +kernel
def s45Z:=[(4294901760,5,[0,1,2,3],false),(2857740885,5,[1,0,2,4],false),(4042260480,3,[0,1,3],false),(4278255360,4,[0,1,2,4],false),(3435934515,5,[0,1,2,3],false)]
def s45C:=uC [0,101953,2,1,3,4]
def s45t:Tb:=(s45C.map (mC true s45Z),[],[[]],[2,3,6,7,10,11,13,14,15,19,22,23,27,29,31],[0,1,4,5,8,9,12,16,17,18,20,21,24,25,26,28,30])
def s45C1:=t16 s45t.cuts
def s45P:=[[0,2,4,7,8,6,3,5,12,9,11,14,15,16,17,19],[21,1,10,13,18,20,22,23,24,27,28,25,26]]
def s45d3:=mD WD WP 15 26 [0xb20f3425cdb2f0705f02b20c15]
def s45x3:=t16 s45d3
def s45d4:=mD WD WP 115 52 [0xf4730245f86301af3030125b20deb030f34245f06b20125fd1683b1fc0b3b2f07b1cdf073045f02b20125f0230c145f7130125b2f11b1fbc3b1b230c115cdb23,0xa3c50c145cdf2530afd16f302a30f951253f0f0c115cd3f0f0a]
def s45x4:=t16 s45d4
def s45d5:=mD WD WP 67 101 [0xba30124530deb0f0630b0f24b3f07b3f02b3f11b3b2301253c501245f253b13c3b1f4c3b13f0f012530c1124530c117cd30b0]
def s45x5:=t16 s45d5
def s45d6:=mD WD WP 6 6 [3150405]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s45L:Lw true R5 s45T 7:=by
 have z:∀ s∈s45Z,SP true R5 s45T s:=zS 16 s45B s20B s20L (zE 0 3 s45B s41B s41L (zS 20 s45B s0B s0L (zS 8 s45B s7B s7L (zE 1 4 s45B s20B s20L (zN)))))
 have tp:TP true R5 s45T s45t:=mTP2 z
 have c:=mDC2 s45B tp 6 131071 15 17 131072 (oL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) [4,8,64,128,1024,2048,8192,16384,32768,524288,4194304,8388608,134217728,536870912,2147483648] [1,2,16,32,256,512,4096,65536,131072,262144,1048576,2097152,16777216,33554432,67108864,268435456,1073741824] s45C1
 have l3:=lSF2 s45d3 0 [] (dH s45P 0 0 []) c (LN0 true s45T 2)
 have l4:=lSF2 s45d4 3 s45x3 (dH s45P 11 12 [6280638120003]) c l3
 have l5:=lSF2 s45d5 23 s45x4 (dH s45P 78 109 [0x1563049b71627007a800b8b0b1b2b30b9b4008ba9ab0b2b4b6b5bbbc07bd1c007c1800bebf21b31b5bc1be121e02e0112b111bb1bdbf1]) c l4
 have l6:=lSF2 s45d6 16 s45x5 (dH s45P 35 48 [0x5349b711a82660e2b8b011b1b222b30b90e1b4ba12b510e5]) c l5
 exact lSr2 s45B l6
def s46T:=0xeaaac888eaaac888
def s46E:=[(0,2,3),(1,1,3),(2,10,14),(3,6,14),(4,1,17)]
theorem s46B:bOK s46T R5 s46E=true:=by decide +kernel
def s46Z:=[(4042322160,4,[0,1,3,4],false)]
def s46C:=uC [0]
def s46t:Tb:=(s46C.map (mC true s46Z),[],[[]],[3,7,11,14,15,17,19,21,23,25,27,29,30,31],[0,1,2,4,5,6,8,9,10,12,13,16,18,20,22,24,26,28])
def s46C1:=t16 s46t.cuts
def s46P:=[[0]]
def s46d4:=mD WD WP 6 6 [3150405]
set_option maxHeartbeats 0 in
theorem s46L:Lw true R5 s46T 5:=by
 have z:∀ s∈s46Z,SP true R5 s46T s:=zS 4 s46B s23B s23L (zN)
 have tp:TP true R5 s46T s46t:=mTP2 z
 have c:=mDC2 s46B tp 1 262143 14 18 262144 (oL [0x40001000040001,281476050456576,4398063288384,0x40001000040001]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) [8,128,2048,16384,32768,131072,524288,2097152,8388608,33554432,134217728,536870912,1073741824,2147483648] [1,2,4,16,32,64,256,512,1024,4096,8192,65536,262144,1048576,4194304,16777216,67108864,268435456] s46C1
 have l4:=lSF2 s46d4 0 [] (dH s46P 1 1 [0]) c (LN0 true s46T 3)
 exact lSr2 s46B l4
def rT:=0xff5dff88f055c000
def rE:=[(0,16,17),(1,12,14),(2,10,14),(3,6,14),(4,0,16),(5,3,35)]
theorem rB:bOK rT R6 rE=true:=by decide +kernel
def rZ:=[(0x8888000088880000,3,[3,5,2],false),(0xf000f000000000,4,[1,4,0],false),(858980352,3,[0,3,2],true),(0xcc00cc00000000,4,[0,4,2],false),(0x404040404040404,3,[5,4,3],false),(0xa0a0a0a0a0a0a0a0,6,[3,1,5,4],false),(72340172838076673,3,[5,4,3],false),(0xa0a00000a0a0,4,[1,3,5],false),(0xf0f0f0f0f0f0f0f0,8,[3,1,5,4,0],false),(0x303000003030000,3,[0,3,5],true),(0x9999999999999999,9,[3,5,2,4,0],false),(0xc000c000c000c0,4,[5,4,0],false),(1145324612,3,[2,4,3],false),(0x5555555555555555,6,[4,3,5,2,1],false),(0xcccccccccccccccc,8,[3,5,2,4,0],false),(3435921408,3,[0,3,2],true),(0x3030303030303030,4,[3,4,5,0],false),(4042322160,4,[3,4,1,0],false),(0xf000f00000000,3,[1,4,0],false),(4294967295,6,[2,3,4,1,0],false),(0xcccc0000cccc,4,[3,5,0,2],false),(0x3333333333333333,6,[3,5,4,2,0],false),(0xaaaaaaaa55555555,9,[3,1,2,4,0],false),(0xf00ff00ff00ff00f,8,[2,1,5,4,0],false),(0xcccccccc33333333,8,[3,1,4,2,0],false),(0xcccc0000cccc0000,5,[0,2,5,3],true),(0xf0f00f0ff0f00f0f,7,[3,5,1,2,0],false),(0xc000c000c000c,3,[5,4,0],false),(0xaaaa5555aaaa5555,7,[3,5,0,1,2],false),(0xcccc3333cccc3333,8,[3,5,1,2,0],false),(0xc0c0c0c000000000,4,[3,0,4],false),(0xf0f0f0f0f0f0f0f,6,[5,1,3,4,0],false),(0xaa55aa55aa55aa55,6,[4,0,5,2,1],false),(0xa5a5a5a5a5a5a5a5,9,[3,5,1,0,4],false),(0xffff00000000ffff,7,[3,4,1,2,0],false),(0xff0000ffff0000ff,5,[3,5,0,1,2],false)]
def rC:=uC [0,4161,2,3,4,142084741,6,7,106412123336,74982536,136381061,142148229,9,36931,65603,45106602698,4171,12,11,40525,68685,2629,110634126,15,75500165,16,5195,5699,17,18,44049038,32851,20,109645445,8789,11118222,2117,3653,137429125,65605,185324283094,210554594518,66117,185261892810,210588246230,170926742,217441216202,169878167,150493733590,113986511574,41555,103818376,169878168,113988608726,77603479,217567045334,66629,109641861,116534551754,218546840778,173955621590,176103105238,99417,112731278,111682711,103727768776,76884223176,9446038,209492387030,1,67141,138523813590,137953925,111682198,218540572874,33877,176263537366,176265110230,9306,27,13,9446030,9446026,9303,9294,8791,171975306,21,99927,25,44049034,19,45097610,71767,3141,67164,67653,69189,68677,176259722,73821,5,106574,30,31,32,111682698,145235105,111682696,111682710,45622410,45620385,103818390,101196938,134749345,101196950,101196936,135275670,41428106,43523233,11116682,11116694,34185354,134848662,34709642,135372950,135373462,111157910,175116449,177211542,145232033,111675542,146377878,11146401,11111574,45749409,176259734,172065418,172065430,44171937,146375818,112854177,146375830,177242250,175145121,173047969,173047946,111706250,145260705,171999905,170001046,171999882,172098198,175768214,146316938,79208074,11050634,11052705,8782,171451030,8797,9288,171975310,34,44573834,101721226,33563786,34088074,34612362,35136650,40379530,112206984,9309,112731274,112731286,9314,33372,33884,169452182,145327766,145851030,11118230,28,108119,135374486,98888,75352,136904837,34111626,134325910,34636426,146310282,35161226,167811722,169384586,12099210,77072517,68165,71768,66135,11111560,171020438,65623,45715598,146378902,35,176269918934,67159,102335126,73288,79306390,45721238,11083400,23,29,8778,132182,41038,42574,108110,98894,99918,33373,33885,73806,9302,9290,7265,106570,106582,8790,4193,2134,5217,3158,136289,101448,101462,36961,37985,134230,98890,131681,98902,99402,132193,99414,32842,32865,33354,33377,33866,33889,34378,34401,39498,41569,137814,40522,42593,108118,24,102478,5213,100438,38990,99926,131158,72264,102486,103510,146376342,138838,22,14,10,33,8]
def rt:Tb:=(rC.map (mC true rZ),[],[[]],[14,15,16,18,20,22,28,29,30,31,35,39,40,41,42,43,44,45,46,47,48,50,51,52,54,56,57,58,59,60,61,62,63],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,17,19,21,23,24,25,26,27,32,33,34,36,37,38,49,53,55])
def rC1:=t16 rt.cuts
def rP:=[[3,0,1,2,7,4,6,18,17,80,29,101,89,12,13,69],[87,91,62,104,14,84,42,56,9,5,39,16,83,20,28,36],[32,50,34,103,70,96,10,98,23,216,94,38,185,158,213,63],[161,274,30,209,261,67,214,277,35,230,85,82,25,221,225,262],[102,273,31,236,79,284,22,160,172,219,464,150,19,428,442,75],[217,278,324,420,427,435,81,116,163,285,287,370,108,281,304,325],[335,424,436,438,152,279,280,286,21,437,465,470,474,624,186,226],[309,314,334,355,357,364,377,423,430,454,468,471,127,265,11,288],[292,306,308,327,51,376,398,422,425,426,433,434,451,452,453,456],[459,463,469,472,473,475,476,477,537,735,282,283,296,298,299,303],[305,307,310,312,321,322,329,330,338,339,346,350,356,363,371,57],[378,379,381,382,383,384,385,386,388,403,406,407,409,418,444,446],[447,448,450,455,458,460,467,105,487,488,489,490,673,720,772,1219],[291,297,301,302,313,315,316,317,318,323,328,45,337,340,342,345],[353,354,360,361,365,367,369,380,387,389,392,393,396,399,400,401],[402,404,405,410,429,432,439,440,441,449,461,462,466,347,100,481],[486,492,678,701,779,801,816,821,839,967,982]]
def rd4:=mD WD WP 53 110 [0xbf12b8f135f5c12f1345baf1a2c695baf5db1d4fd1342fd1c9ad5fd13402fd1c95f3d01c645b5f09b1b5fd1cab1b5f98b1fd1cb12f7695]
def rx4:=t16 rd4
def rd5_0:=mD WD WP 371 127 [0xc31b8f0a495bf12b8f0a7012b8f134561f0af01956c31f13f0a45f5c12f0a495bf612f134560f35b06c51f13f0a7f996c51ac31c6f0a495012c6f1345fd1701c,0x6f0a495cbb3f6412b0fd1ccb212afac12f0aa3c5c1f13f0a453c5f352f137fd1cd3c52495312f13f0153c3f352f13453f771b03f352fd171495cb3f352f13453,0xfd1ceb1f873b13012fd29a701c6fc2495b5f6601c64501c6fc3495bff2c12b87f5cf2c1247ba12f78aba12b8f017ba12f78aba12c6aba12c6f547cbb5ba1c645,0xb2baf1a295b5facba1245ba12fd1cf495b2baf5d27b9ba3f1ab0f79bab0b9ba3f5db0f0b12b84760f364f127f0b12ca476fd13502af38f05bc1245f55f05bc0a,0xf3e12d2b4f015c712f4ed245fd1d0cc2b4495f14fd136b1f1412caf7a7f3efd1362b447cc12f78af88cc12ca7f05f3ecc1245f3812ca495dcccb1f55f05cc2a]
def rd5_1:=mD WD WP 367 20 [0xf1bf05cc1245ccd72ca495fd137cc12ac912f4ed245f3eb3f5c012ad4fd1342495d5fd1340245f38f05f102495f1bf050f1024560c22d27fd172012cad25db12,0xcad245dc0b1f38f552b4495f38f0512d245f55f050b0fd29bf38f05127f38f55f052495f38fd1d11b0f3812fd1d2af38f1bf051245f55f1bf050af05fd29c124,0x95fd29df05b1f67012cad25012fc4d245f0912b8495b5f1b01c645f3db20127fd1d3f3d3b0fd1d4f3d30af0b12fd138495f0b12f17af0b12c6a01c6d14bd56f0,0x91c0da45b56f091a60f21c0ab560f21a6f43f09da4956f43f68b06f4304fc57f9a6f43047bf12b8fc67f5c12fc647f1412f78af1412b8f017f1412f78ab56014,0xfd0f6560f36dff12956fd1730b06fd29e14fd0f6760fd29fb0f3d012b845fd2a012b8495fc7b3f0c12f5eaf0b2b8fadaf0bf1d2b8af0b12b8f567f0bf7b12b87,0xf0b12b8b67f0bb912b87]
def rd5_2:=mD WD WP 367 3 [0x2b8fadf5695d412b8d17012b8fd17470c22b8d17cf12b8d145f0c612fd2a17fd2a2f0c6127612fd2a3495f0c612f087612fd2a447f0cf0512afd1d512b8af38,0xb360f36b8f1276f3d014b65fd1d36f3d1245fd1d46f3d0af0b6f3d1af1d6f3d0a602fd2a5495602fd2a6a6fd1d604b6760c24f22bd560c24f129560c24f9b7fd,0x2a7612f08760f36fd1d74760fd1d84f127f0912f1747f43bbf092ab5bbf091245b5f98bbb03012fd2a87b5f3101c67f0912c649501c0c6da45b501b0f091c6da,0x495f68b30f21b101fc8c6da45fc901b001c6f76da95f9a01c6afd1ca12c647b501c64fd1395b5f8901c645b5bc01fd1d9730f1a2c69530f5db0b53cf1c645b5f,0x320b0fd2a93b1b53fd1dab0fd2aa30127fd2ab01da495fd1cb12b0b2f0912f767b5b2f091245fd2ac12da495f9cf8901245b5b2f98b0fd175f3212495fd1753d,1968]
def rd5_3:=mD WD WP 49 92 [0xb53f09f212453f09f21c0af3d3f091af3d30f21afd2ad301295b5f98fd1763245fd17732f01fd1db5fd2ae012495]
def rd5:=((rd5_0++rd5_1)++(rd5_2++rd5_3))
def rx5:=t16 rd5
def rd6_0:=mD WD WP 389 98 [0x12b8f0a4956c31abf612b060f35b06b901a6012f13f0a456012f1386c51f0a495bf6b1cbb360f35b06fd1780b0601f13f0a45f99601abbc512f0a495bbc3b1c,0xbbbb1bb012f1345012c6f0a49501b0b2c312b0cbb2b1b2012f13453c5c1f0a4953c5f352b03c5beb03c512f13f0a453c512f138f993c512f0a7fd1cc312f0a49,0x5312f0af0183c3f352f0a47b93c31a3c312f13f0a453c312f1383f7712f0a495bf312f1345312fd171f0a495312fd1717cb3f352f0aacb312f13f0a4530c11ac,0xd30b0f99cd301730f3512f1383fd1cef352f0a49530f352f13730f352f1345f9930f3527fd178302f137fd1cd3012495d53012f0a4530be12f138b930b0f8731,0x2f13f0a8fd2af3012495f14012ca7f14012c67f88012b476b9012f7c86f88012483012f1ef7c8d53012f7c5f8830be1295]
def rd6_1:=mD WD WP 353 66 [0xfd2b0f8801249530124fd2b1830124fd2b283012f7cf1286012fd1dc486f30012b68f3030c228f3030d3af303012f157b2012fc24830fd2b3b0fd2b430b0b930,0x1af66012ca7f66012c67b5b2f6601245fd2b53012495fca02b476fca02ab9fca3b1bb012fc37b2b33c5b13fd2b6b1bf3b1f2c012b876f2cc5127bf6f2cb0f2c0,0x12c67312fd2b77f2c312f017f2c3f771247301fd2b8afd2b9301aba12b4f018bac312ca47ba12f4e7ba12faeacbba12caabac312b87bfba12b88cbba12b847ba,0x12b8b686ba124f0186ba127f5cba12476fd1dd0b16fd1deb1bac512f177bac3b1cbbab1f9dbabb127bafd1dfb0cbb5babb1245bac312c6495bafd170b1bfbab,0x1cbb3ba01c649bd5b5ba01c6495baf64127b2ba12f017facba1247b2ba1fd13ab0]
def rd6_2:=mD WD WP 380 57 [0xb2ba12f5495cbb5b2ba1245f9cba012495f9dba3beaba3c524f335ba3f1a2495b9ba312f017f79bab0ba3f1ab0fd1e0ba3b0ba3124fd1e17ba3f5d248b9ba312,0xf547cb312fd1e2456b9012df95f27012b848012b8d17f0c61276012b8b67f0b61248f1d60b06014f12760d32476d41b06d501245f1130f364f1295f27012ca48,0x6012cadf8f2860124df5f1b012ca495f0b612b47f1d60b0601d1b44bd5f0b12b4495f1d0b1012d1caa601b4f018f5c012b447601f3fa6012f4e760c22b476012,0xcab6860c2b448f286014b656db1b44956dc0b0601b4f0876cf1b44760d7b0f2660149bd5b5f26601495fd137012b4760d3b0601f15a6012fcb7f0b61b47f1d60,0xb0601f5eb060d3a012fd1e3b0fd13b02a012fd13cb0dbbb12adcbb0b0]
def rd6_3:=mD WD WP 375 91 [0xf05bb012495bbcf12b47bb0d7b00fd1e4b0012fd179b0d0db12ad0dc0b0d0f050127d0cf12b47d00d7b0f31012ca7bc012caf488f28bc0124f485f67012b4495,0xfd1e5b3bc012f4e7fd13d012b47bc0c2b0bc012cab68f05bc01245bc01c02ca7b5bc01af03012ca495c7312f4e73c9b1fd1e630127f8a0c22b47f2830c2245fd,0x1e73012495d8012ca7db3b1dc30b0f38f053127f55f0530a3cf12ca730d7b0f2830d3245f2830fd17aafd17b0d32b4495fd1353027f14faf12b4afafcc127faf,0xf10b0faf012caafaf012d2450f1a2b4495cc12b4f0170f10b10f1ab1012d2b4f015c3cc12ca495c3012cad245012d2fd2bab48c3f3e12d27c712b44f7a95c7c,0xc12ca48c712f4eb47bfc7f102abfc712d2b445c7012cad28fd1e8012d2b48f87c7b1c912b44f7a950fd1362b448]
def rd6_4:=mD WD WP 380 121 [0xf3e012ca495fd1e902b47cc12f3fb0cc12f4e7cc12b44f9e7ccc912ca48cc12fae7cbcc12caacc12fc6b47f1412b44f7a8f14cc12ca48f3e12b44f7a8ccfd136,0x2b4486cc124f7a7f88cc12b448cc12caf7a8cc12b44fd2bb7cc12fd2bcb448cc12b44fd2bd8cc12fc2b448f3ecc1c02b445b5f3ecc1af3ecc12ca495cc12b4fd,0x2be8fd1eacc12ca47fd1e9cc2b47cc12fc3b06fd17ccc127ccc22b476cc124b67cc12ca7cc12f1747cc12b44f227cc12f8b48f3812b4adcccb1f05cc12acc12b,0x4f087cc1c02ca47fd2bf12b47ccd7b1cc12ca49bd5b5cc12ca495ddb3cc12fb07ccd32b4acc12f15b0cc12fcb7c86cc12af58c22b47f58d3b1fd17d0b10f102f,0x3fb0012f3fd2b445c912f4eb4495012f4ed27012f4ed2450f102b44f9e95f620b1fd1e6012b448bfc9f10b0bff62c9b0bfc912d2b445012b4fd1eb495]
def rd6_5:=mD WD WP 402 15 [0x12d2b4fd1eb45bff3e12d2b48bf6012d28c9012ca7f3e12faeb4495012cafae70f5d2b47cb012cad245d4c12b4495d50c12b44560f1024b6950f102b44f2280,0xf102f8b48dbf102b4af550b1f050f102a0f102b4f087cff102b4470f102fb0a0fd2c02b4a0f102f15b0c860f10270fd2c12b476f6204b67fd2c202b447f0dd4b,0x10d3b1d50d32b4450c22b44f2295fd1ec0c22b448fd1ec0b00c22d2b00c22d2b445f280c22a012cad2b695012cad2b65fd172012b4495012f17d276012d24b65,0xfd172012d2b445012f17d28fd1e7012b4495012f8bd245012d2fd2c3b47fb102b4495db12cab0f26db12adb12d2b445dc02cab4495f26dc02adc02d2b445f38f,0x512b4495f55f050b0f1bf05012b445f05012ca495f26f050127f05012d245f38f0512495f55f050b0fd1d1f0501b0f050124fd2c48fd2c5f0501248f05012fd,0x1d27f1bf0501245]
def rd6_6:=mD WD WP 400 108 [0x12d2b4f08501c02cad245cf12cab4495f26cf12a0d72caaf260d72a0f7db0b5012cad245b56017dd012caa0fd2c62b4495f87012caa012cad2fb28f3e012cad,0x245f87b3f1bb3012d2fb08012cad2fb250fd1ed2b4495f28012d24fb250d32d2b445012f15b0012fcbd28012fc2d2b47012fd1eeafd17e012a6012d24fb25f67,0x12d2b4450fd1edb0012fd179b00fd17a2b4495f280d32b445f280fd17ab00f362b44f12950d32f15b448fd1350d32afd1350b0f27012fd138af27012f177f27,0x12c67fd1ef30127d4312df83012f1ead53012df53012dff1295fd1f0301248f0c31249f695f0b312b8495f1d30b03012b8f568f31012b848012b8da7bc012b8,0xb68bc01c02b845b5bc01a3012f784953012b8f018f0c31249bd5b5f0c31249530c22b8b6830c22b88fd13e3012b67db312b848dc30b0]
def rd6_7:=mD WD WP 398 78 [0x3012fc44953012b8f0883cf12b84830d7b0f293012b883012fd1f1483012b8f40830d32b883012f15af1b012c648b5f1bb201245f3d3b0012fd138d1495f0b61,0x24c48f1d60b0f0b6b21248f1d6b20a6b2012f568012d1f1748f0bbb127bb012d14bd5012c6d1495f0bb2127b2012d14bd5f0bb9312495f1db930a3012fd17473,0xcf12d14560f8c2f174956fd13f0b0601f1749bd5b5601f1749560f8ca6fd13f0b0fd140601b06fd13b0276012fd13ca6fd16001276fb3b16fccb1bb012f5e76f,0xd1f201276fd162b16db124c486dc0b06fd1f3012486cf124c4860d7b060124f7e860124fd1148601f6a49bd5b5601f6a49560124fd17f8601c649bd5b5601c64,0x9560f641276b2012f0186b20c22486012f5f76dbb21276dcb20a6b2012f0886f7f012486b2cfb0]
def rd6_8:=mD WD WP 370 67 [0x6b20d72495f296b201286f9c01248b2012f5e76b20d3276f0912da76f0912760f212daa601da4b686b901da48601c0da45b5601a6f091da4956f68b160f21b06,0xf430b0601f76b0601da4fc58f9a601da48fcdb36b9012f4886f67012486f8db06012fd1f4a6f49012b686fd13d01248b56bc014b656fd1800124956014fd1f58,0x3012f78f0176f790127301fce2b683012fd1f64830c22c676f80f440276f730c2a3012fc4f0886fb40127630f364f128fc7312f5e486b9012fd1f786012fd1f8,0xb68012b8fc6486c512abf6b1fd1d06027f14c512b8af14c3b1f14f0cb1bff14b1bff1412b88cbf1412b847f14012b8b68f14b9012b88f146124f018f146127f1,0x4f5c1247fd1f9012b8afd1fab3c7f27b1f0cb3f27c9b1f27012b8b68b9f27012b88]
def rd6_9:=mD WD WP 411 5 [0x6fd2c7012456c7124fd1819560fd2c82486b9012fd18176012fd2c9486fd1fb012b686fd2ca02486b9012fd1fc7f0d602fd182486012fd182b686fd141012df8,0x6012b8fd14286fd141c502486fd2cb1a6fd2cc012456012fd2cd4956fd2ce1276d4f18b06d50f18245601fd2cf249560124fd2d0860f1814f12860fd2d11248f,0xd2d260a6012fd1fd4bd5012fd2d3495f0bf4112af41012d14bd56fd13e012495fd1ef6b1f41f05b16012fd1fe7f41012f5e7f0c6124df8012b84fd1438f0b612,0x4df8f1d60b0f7b601276f16b16fd1ff012486012f3fdf86fb501276d41247601f1ea6f5a01a6fd2000124860124dff3356d50124df56d412df956012f1ea601a,0x6fd200012a6d5012df56012fd144df956012fd117760124fd2d486f3c124df860c227601dfb69bd5b5601dfb695601fd1832486b901fd18328601fd1832df86d,725575]
def rd6_10:=mD WD WP 410 118 [0x6dc024df956f0e01276fd201012486cf124df860d7b06012f2d760124fd2d58f050124df86012f60760124fd2d68b560124fd14356014dff1295fb66014df8fd,0x2026012486012dff128601afd2026012df76f6b124760d3276012f15a6014dffd0f68601247601a6fd2d7124df760fd2d82486b90fd184b0012b84fd14586012,0x4fd145bd5fd1f06012495f57f05b1fd17e012b87012b84fd2d98f1b12b8fcf48f0cf1b12b87f1b012b8b68f1bb9012b88f1b01c02b845b5f1b01af0c61249f69,0x5f0c612d1495f0b612b87f1d60b06012b8f56812b8d1fcf48f0c12b8d1712b8d1fd1467f0b012b87f0b12b8d17f0b12b87f0f012b8d17bfb3c9012b8d145cbb3,0x2b8d1fad495f1d02b8d170be12b8d18d90b1012b8d1b68b9012b8d18012b8d14bd5dd012b8d145012b8f5e495012b8d14fd1855fd119012b8d145]
def rd6_11:=mD WD WP 430 15 [0x12b8d1f5695f7b012b8d186012f78486012b8f018612c6fcf48612b8fcfb686012fd16d48fd2daf0c12b87f0c612c67d6f0c6127f0c612b8b68f0c61249fd18,0x55f0c6fd11912495c8f0c612b88f0c612fd16d48f0c61fd18627f0c61249fd2db5f0c612fd2dc495f0c6124b68f0c61c0248f0c61249bd5b5f0c612495f0c6dd,0xb0f0c61249f1c5c8f0c6124956012b8fd11a86012f3fb88fd187012b8486012b8f5b86d412b886012b8f1e7601a6d5012b85fd188012b84956012fd2dd76012b,0x8fd100860c22b84860c22b8b6860c22b886f8002b8b67601b8b69bd5b5601b8b6956fd13e012b886fd13e012b686db12b8486dc0b06012fc476012b8f0886cf1,0x2b84860d7b06fd2de0127f296012b88f05012b8486012fd1f176012b8f408b56fd11901245fd2df612495fd2e060b06012fd2e1a6012b8f128601a60d32b8476,0xd32b886012f15a]
def rd6_12:=mD WD WP 423 12 [0x6012b8fd1fe956b9012fd2038fd2e2612486012fd204b67b5f1b6014b656f3d0124560fd2e32495f1d62fd146af7b61b1f0b62fad7f0bf1d62af0b612fd189af,0xb612d14bd5f0b6124f5695f0bf7b61248f0b6124b68f0b6b91248f5c012d176012fd2e47602fad4f568f1d602fd18948f1d602d14bd5f1d6024f5695f1df7b6,0x248f1d6024fd2e58f1d602fd2e648f1d6024b68f1d6b902486d412d17601d1f1e76012fd1747fd130012d1760c2b0601d14b6bd5f7b6012b695fd2e76012486,0x124fd2e886b9012f5686cf12d1456f3d0b16012fd2e94956fd205012456c5014f129560f1a2486012f78f01760f1a276f16fd1ff0127601fd18a486fd17d02a,0xbf6014f12760f5d2486d4c1b06d50c1245601fce2b6956b901fce2861f6cf1e486d51f6c2456d41f1e4956d4f5a1a6d4124f3356d4d51245f0d6d424956d4124,0xb67c86d41248]
def rd6_13:=mD WD WP 383 104 [0x601f1e4f3356d501f1e45f0d60f1e495c8601b06f5ad501456fd206124956d50d32456d50124b65fd2ea6124956fd130012b67fd1d5612486012fd1f6a60124f,0xd2eb86f81014860c22c6a60c2f1e4b686b90c224860c24b69bd5b560c24b69560c224f22860c22f00486014f22b6bd56014f12b6956f0501476014f9b7fd2ec6,0x12486fb1b90b06fb1b06b90d3b06012fc4f0886f0efd201012860124fd2ed8f386f051248f386b0f556f050b0f556b060f7db060f362f00a60f3624f12860f36,0xf00a601fd1d7a6fd18b01afd2076b160f36b060f36afd208601b06fd1730afc7612f5e47fc76127fc712f5ea60d32f15a012f174fd1458f19012f1748f1901af,0x31012b0012f17da7bc0f8c2f177fd13fbc0b0bc01c02f1745b5bc01abc012fd18c7fd140bc0127f8a0f8c2f1749530f8c2fd18c7]
def rd6_14:=mD WD WP 396 11 [0xdb312f17495dc30b03cf1b030d7b030fd2ee2fd2097301fd2ef27f8e30124f9f5f8e30124fb75bb0124f7e95bb0124fd1148b5f31bb01245bbf0912da495bbf0,0x9127f68bb12daabb0f21b0f43bb0b0bb01c02da45b5bb01afd2f0bb012495fccbcb1bbf89b1b5fccbc01245b3b5bbf89b1bb3cf1c07fa0bb3017fb33cf12495f,0xb330d7af42fb330af42bbf32b0fa1bbcf1afa1bb0d7af42bb3cfab5bb3cf1245f42f2ebb32495fccf2001a3012fd2f17f19f0301273012fd2f2730fd2f3127b5,0x30124fd20a5fd20b30124fd20c5f193fd2f412495f1930fd2f5afd20d3012fd20e45d8f19012495fd2f6f193b0fd2f7f1930adbf1931adcf1930af193cf1af19,0x30d7afa030124c45301c024f7e53cf12f2dc4953cf124f7e8b53cf124c45f2e3d724c495f2e312f2d7f2e3124f7e830d72f2dc4830d724f7e8b530124f7e5f20,78648513685]
def rd6_15:=mD WD WP 405 109 [0x301f6af8f495fa2301f6a7db312adc30b03cf1b030d7b030fd2f824fd17f8d0fa0301245fd20ff423024953cf124fd1478f2e3b130d7b0d0f423cf248b5d03cf,0x1245d0f42f2e32495fd210f2001af31012c67bc01c6da7012b001b0f90bc01c6abc0124fd1398012c6afd2f9bc01248bc01c02c645bc01c649bd5b5bc012c645,0xb5bc01c6495b5bc01c645bc012fc8afc9bc0127f03012c64953012c6f018301c6f8f48fa2301c67b53c901c6453012c6f5495cbb5301c645d8012c6495db3b1d,0xc30b03012c6f0883cf12c64830d7b0b5301c64bd5f293012c695f3201c649bd53cfb1f2e3b130d7b0301fc8c648fc9301a301c6f2d98f29301c67b5dd301c645,0xb5f2001c6495b5301fd1d97b5301c64fd18d5b5fd18e301c645fd2fa312c6495fd2fb30b03012fc84fd18d53fd1da12c649530fd2fcb0]
def rd6_16:=mD WD WP 395 125 [0xfc9fd18e301245301fd148c6495fd149301a30d32a301f15a301fa3ab5f31b201245012da4fd21195b2bc0f21248012da4fd1398b2f0912da48b2f09127f68b2,0x12daab20f21b0b201c02da45b5b201ab2012f76da95f9ab20127b2bc0d7248f9cbc01ab5f9cbc01245b5b2f89b0b5bc0124fd2115f030f6412495c73b130f641,0x2f018f1630f64128fd2123f6412483c9b1f03b2012f018f03f16b20128c7b2312f018b23c9b0b230f1a2830fd2fd1247dbb23b0fd213b230a3012fd2fe7fd214,0xb23027c7fac31ac7b2312f548fd2ff301248fd300b3fd301b3b5fac3012453012fd1cf495b230f5d28f8ab20c2247d8012f5f7312f5ff457db312f5f7dc30b0b,0x5301a3012f5ff088f0e3012f5f8312f5ffd30248fd303312f5f7301f5f49bd5d8b212f45495d8dbb2127d8dcb20ad8b2012f088d8f0eb20128dcb232f4548]
def rd6_17:=mD WD WP 403 20 [0xdbdcb232495dbb2312f088dbf0eb23128dcb2302f088dcf0eb230283f7f01c0245b23cfb0fa0b23017fa0b2301495fd21531249bd53f7fcf12495f2e3f7fb03f,0x7f0d7ab53f7f01245fd2153f7f12495fd304b3b2f32cfb0f2eb2f32b0b2f320d7ab2f32012f2d8f29b2f320128b5b2f3201245b23cfd72495b23cf12f2d8f29b,0x23cf128b5b23cf1245fd17531249bd5f2eb23d72495b230d72f2d8f29b230d728f9cf2001248fd216b23b0fd17bb20d3af67301da7f8d312af4930f2127f43bc,0x3f09ab5bc3f091245b5bc30f217f09f3b12da4953f09f21b03f09f2127f433f092daaf433f09273f091c02da45b53f091a3f0912f76495fcd3f09127b53f0912,0x45b93f09124953f091c02453f0912da49530fd305b0f683f21b0f683f2127f43f6832daa301f3fa0f21f742a30f21c02da45b530f21a30f212f76495fcd30f21,0x273fd30612da730f21b0]
def rd6_18:=mD WD WP 403 38 [0xf433024fc595f9af4330248d4312da73012fd3077fd3083012730c22da7f3d3012da453012f76fc5953fd30912da4830fd30ab0f9afcd301283fd30b12da4830,0xfd30cb0f67f903017f90f8d3127d4312f4883012f1eaf6730be128fd30df6701248b5f8dbc31245f8d31249bd5b5f8d312495f4930c228f4930d7247fd30e301,0xa301fd14a2b68301fd14ac0245b5301fd14a7b5d4bc317fd13d30be1295bc3012fd21745bc30fd218128b5bc30c27bc30124f9b5b5f98bc31245b5fd176bc307,0xb5f983f8917b5f983ab5fd1763f890ab5fd11bbc017b5bc30f7d70f3bf1a24950f3bf1a2f01730fa41b0f03f790b0fd219f03f160128f030fa412f018f03f160,0xfa4128f030f1a248f030f6412f017f030f1aaf0cf03fa41247fd30ff030ad5f0301245f030fd31012495f030c2af03fd31101b0f030d3ac73f1ab0c7f79312f0,0x17c73f1aaf1630f1a273c9f1a247d53012f015]
def rd6_19:=mD WD WP 377 37 [0xb930f1a295f793c912f017f7930f1a283c9f1a2f017fd21a3012f015fd1773f1a2f019530f1a2f01fd1db5fd21a30f1a2f015f1630c2295f1630d3afd312f163,0xac73f5d24730fd3132fd18aa3fd21b12fd21c7fd314302f3f73fd18b124fd14b830fd315b0fd31630b0b9fd31730248b930f5d28f1f01fd11c2f5b7b9f1f012,0xfd21d801fd11cfd21e248fd318f1f1af1f01fd11c2b67fd319f1f1248fa530249f9f5d43b0d530247d5302fd31a4530f3624fd21f95fa530fa6248d531f6c2b6,0x5d4fd14c12495d4312b6f335d4312fd31b45fd31cd43127fd31dd412495d43fa6b0d4f4a1b0312fd31ead8d412ad4312f08731fd31f247d4312f15a301f15f1e,0x7d5fd14c01245f443012b6f33530c2ad53cf1245fd220d530ad53fd3201afd321d50b0d5f4ab1fd2213be249530be2fd22270c22f51470d3b1f530c22af530d3,0xb0f3c3c2b0f3c3d3b0f81f4430127f8130c27]
def rd6_20:=mD WD WP 383 51 [0xf81fd322301295f8af730c2248fd18ff7301a30c224f22fd14d5fd1d63024b69530c22f2d730c224f22bd530c224f129530c224f9b8f8a30249fd14d53fd323c,0x22495d80b1db3b1f0e30c2273cfc2247f460b13f6bb1fd18ff8030b0d8012fd32473cf124f22530f3624f1295fd223f4a1248fd325b3fd326f4a0b0b93cf12f6,0xd45b3d8fd327012495fd328b930adb312f4f7dc30b03012f4ff088d8fb40127fd14ed8f0e0128d812f4ff4548d8db12f4f7d802f4ff827d8dc02f4f7d8012f4f,0xf088d8f0e012f4f8d8012f5ff088d8fd32901248d812f4ffd32a7fd224d812f4f7fd224d8127dbfb4312f087fd14edbf0e3128dcfb4302f088fd14edcf0e3028,0xfd32b312f088f423024fd19073012f2d7fd32c31249bd5fd14f3cf12495fd14f30d7af29fd14f30128fd1913cf1248fd19130d7a3cfd3af42fd22530b030fd32,0xd2fd2267fd11bf200127fd192b3f460f7dafd32efd11df461b0]
def rd6_21:=mD WD WP 166 83 [0xfd11df2012495b5f66fd11df461245b5fd11dfd11b12495fd227f200af460d3b0fd11e3012f4073012f60fd11f8b5fd22831248f20012f40fd11f8fd11ef2001,0x2f408f200f7d247f200f7d248f20012f60fd11f7fd11ef20012f608b5fd228f20124830f7d2f60730fd32f24f12830fd1d8b0fd229fd19312480d32fd22aafd1,0x940d32a30d32fd330afd3310d327fd332b33fd333b1fd22b012fd22cafd22dfd22e01273fd33412f157]
def rd6:=((((rd6_0++rd6_1)++(rd6_2++(rd6_3++rd6_4)))++((rd6_5++(rd6_6++rd6_7))++(rd6_8++(rd6_9++rd6_10))))++(((rd6_11++rd6_12)++(rd6_13++(rd6_14++rd6_15)))++((rd6_16++(rd6_17++rd6_18))++(rd6_19++(rd6_20++rd6_21)))))
def rx6:=t16 rd6
def rd7_0:=mD WD WP 379 50 [0x6f47012495fd33530128ba30f35247ba3012f1345f99ba301286012f0a495601abb012b0b2b33c5b13c3b1bf3b1cbb330c11acd30b030f3512a30f35afd17830,0xb030be1b030f2bb0b930b03012f1373012f13f0a453012f138f993012f0a73012f0af00495f14012b48f14b20127f14b93b13012fd3368fd195301249bd5b5fd,0x1953012495b9ba3012f7cb7f88ba30124b7012b44f7cb76012a30be127b930b0f8830124830124f7c9bd5b530124f7c953012f0083012fd1dc486f300127f303,0x12b68f30301249bd5b5f303012495c8f303012b73012fc248f66012b47b2f660127b9f663b1b5f66301245fcaba302495ba3012fc37fca30283012fc3af2c01,0x2b476f2c0127f2cbbb1b2f2cb1f2c3c5b0f2c3c3b0bff2c3b0]
def rd7_1:=mD WD WP 393 90 [0xcdf2c3012495f2c30beab9f2c30abac312b48bfbab1cbb3ba012ca7ba012b876bac51276bac3b0bf6bab0cbb36ba0124b686b9ba0124b7ba012f178babbc5127,0xbabbc3b0cbbabbb0babb01249bd5b5babb012495ba012c68b2bac3127bfb2bab0cbb3b2ba01249bd5b5b2ba012495f9dba3aba3124fd22f8ba31249fd1025ba3,0xc5c12495ba3c5beaf0dba3c5afd16fba31aba3124f018ba3127ba31249fd1505b9ba3c312495ba3f77aba31fd186aba31249fd2305bfba31249bd5b5bfba3124,0x95ba3fd231aba31fd13aaba3124f548cbb9ba31248cbba31c0245cbb5ba317301fd3372495301fd338aba3012f1e7ba30124f335d5ba301245fd339301249530,0x12fd33a7fd1dd30127ba30c2afd1b2301afd1deb33012fd1e27dcba3027ba3012f088f0eba30128fd33b301248]
def rd7_2:=mD WD WP 373 58 [0xba30d72495fd33c301a30124fd33d8ba30124f128fd33e30124b7fd33fb3fd340b3ba30d3aba3012f157fd3413128fd3423012456f070c12495f0d6f070a6f07,0x124b68f073012f01b7f073012f3f48f0730249f9f5f0730fa62495dbf0731af073012f088f073cf1248f073012f15760124fabb76f7101248630124b6860124,0xdfb76012b8486012d1760124b686b9012486012f007c860127f53b1fd3433b1012b44fab730be127f4a01248fd3443b1fd34530b03012fd3467fd34730127fd3,0x4801247fd3493b3301fd34aad4f1131af11301f1e7d5f11301245f1130c224b695f1130c224b73fd34b01a30124fd34c8f113014f128fd34d301248f1130d3a6,0xf27012b47b36012b44df8b3f57012b448f1bb36012d1ab36c301a6c7b1]
def rd7_3:=mD WD WP 377 25 [0xbf6012b44956012b44b6b7601ad6601b448601c0a601b449bd5b5601b44956ddb16012ca7f2660127f28601245c86012b44956f27017601b44df8601b449f695,0x601d1b4495bf601a6c9b1cb6b1601b449f1c5c8601b4495f97012a012f17af8e012abbc3b3c7bbb1bbc9b1cbbbb1bb01c0abb012b449bd5b5bb012b4495ddb3f,0xd232b1d0c3b3d0c7b1d0c9b1cbd0b1d001c0ad0012b449bd5b5d0012b4495d0ddb1f31bcb1f31b1bc012b44f488b3bfbc012b448bc012b44b6b7bc01c02b445b,0x5bc01abc012ca495f03012b473012b4f0183c3012ca48bfc7312b48c73012ca8fd151012b483012f3fa3012f4e83012b44f9e8bf3c912b44b7f28bf3012453c9,0x12ca4953012fae8cb3012ca7]
def rd7_4:=mD WD WP 378 57 [0xf44012b449530c2b03012cab683012f1748f2830124b653012b44f2295f4a012b44b73012f8b7d8012b47db3b1dc30b0f05301273012b4f088301c02ca483cf1,0x2b4830d7b03012ca49bd5f2630127b53012ca495b5f2630128dd3012ca8f28c8301245f2830124fd19653012fb0495f91012b4730d3b03012f15a3012fcb8fd1,0x52012b47c5c9b1c50beb0c8c501b0fafb1012b44f018012b47f16012b47c3cc12b447c30f10b0c3012caaf26c30127c3012d2b445c7cc12b4495bfc7b1c70f10,0xb0c7012caaf26c70127c7012d2b445012b44f7a95f3e012b448fd17cb3bfccb1ccc9b1cbccb1cc012ca7f14cc12b47cc12b44f7a8fd34ecc12b448f3eb3cc12b,0x449fd34f5fd1eacc12b4495fd17cb3cc12b44b68d6cc12b448cc1c0b0]
def rd7_5:=mD WD WP 404 102 [0xcc12b449bd5b5cc12b4495ddb3cc12ca7cc12b449f1c5c8cc12b4495f5812b44b68c8f5812b448012b4fd11a7fd153012b470f77b1012f3fa012f4ea012b44f9,0xe8bfc912b448bf0f10b0bff620b0bf0f2b1b0bf012d27bf012d2b445f28bf0127c90f102b4495f62c90b0c90be1b0d9c90b0c9012ca7f26c90127c9012d2b445,0x12faeb4495012b44f548cb0f102b448cb012caacbf260127cb012d2b445012b44f5b950c1be2b4480f102b44b68d60f102b4480f10c0b00f102b449bd5b50f1,0x2b4495ddb30f102b449f1c5c80f102b4495f6202b44b68c8f6202b448d401b0d4b1012b4f1ea012b44f335d5012b4495d5012b445f0d0be2b44950be12b4b68,0xfd197012b448d9012b4b68012b44fd1008f3c12b448fd233012afd198012b4a0c212b44b680c212b44b70c22b44b680c22b448]
def rd7_6:=mD WD WP 400 87 [0xf8002b44b695012cab47f26012a012d2b447012d2b44b65f28012a012b44f22b695012b44f22b7fd199012b448012f8ba012f8b7012b44b67d6012d2b445fd0f,0x1012b4495012f6dadb12adc0b1f0501b1f050127012b44f087012b47f0e012b4701c02cab447f2601c02701c02d2b445cf12b44950d7b1012cab449bd5f26012,0xaf29012b4495012b44f408b5012cab448b5f260127b5012d2b445dd012cab4495f26dd0127dd012d2b445fd350012b4495fd351b3012cad27012cad245fd2340,0x12b4495f87012d2af870127012d2b44fb28012a012d2b44f1c5c8012d2b445f3eb3f87b3f1bb3012d2b44fb25fd234012d2b445012b44fd19695f28c8012b445,0xf28012b44fd1965fd120012b4495012b44f128c8012b448012fb0a012fb07f6b12b4afd19a0b3c80fd121b0]
def rd7_7:=mD WD WP 420 63 [0xc80d312b4495c80d3a0d31b00d3b0c8012f15b0b3012fcba3f27012b876f270124c4b76b2f270124b7bbb1b2b3b93b330f1812d18630124fd142b7f41301249b,0xd5b5f41301249530124df9f6956b20124df9560124df9fa7563012dfb6956b93012dfb730beab930b030124df9bd5b530124df953012f008f57301249bd5b5f5,0x730124953012b849f6953012b8d1495f0c6312863012b8b68bc012b84b73c3b3c73b1f0c3128bf3012b873c9012b848cb3b13012b8b6b7301c02b8483012b849,0xbd5b53012b8495ddb3c83012b8b7f1bb201248f1bb93b1b5f1b30124560124c49f6956b2012486012d14c4956b2012d14b7f0b63128f1d630a63012d14bd5630,0x124f5695bb012d14b7b2b3f0b3127cb3012d145f1d30249530be12d1ab930b0]
def rd7_8:=mD WD WP 409 54 [0x3012d14bd560124f70956f94012486f97b16fd12db16012f177601a6f8e012a6bb0124b68d66bb0124b76bb01249bd5b56bb0124956bb01249f1c56012fd1384,0x956c30124c486c7b16c9b1cb6b16f190124b7601c024c4860124c49bd5b560124c4956ddb16fd1540124b760fd235b06012f6a7601a60124fd2367d0601249bd,0x5b5d060124956fd1bfb06012c676b2c301276c7b2b0bf6b16b2c9b0cb6b2b06b20124b6b7d66b20124b76b201c076b201249bd5b56b20124956ddb16b201249f,0x1c5c86b20124956f31b06fd122b16012da7601a60124f4876f49012486bc0124b686b9bc0124b76bc01c0245b56bc0176012fd3524956012fd2377fd23860127,0x630124f0186301286f163012863012fd11a48f5c3012863012f3f7]
def rd7_9:=mD WD WP 388 40 [0xfd1873012495630124f5b8301fce24b76d431a63012f1e7630176f5a3017630124f3356d5301245630be12b695d9630afd18830124b7630124fd100863012f8b,0x4b76f3c31283012c64b686f4401276f73b1630c2a630c224b76f803024b6863014b69bd5b563014b6956db3124b76dc30a630124f0886301286f0e3012863cf1,0x248630d7af296301a6f05b1630124f40b730124fd239b7630124f12863017fb663014863012f5e7b36fd19b30127b363f6bb0fd13730b0630d3a63012f15760f,0xd35312860124fd1f786012fd1f8486012fc67f14012b87f146c5127f146c3b0bff146b0cbb3f1460124b68f146b90124b7f41f27b06f270124df86f27012b84b,0x7b36fd35401276fd355b16fd356b160124fd1818]
def rd7_10:=mD WD WP 383 94 [0x6fd1fb0124956fd1f9b16fd1fab16c7f27b06f27c9b06f270124b686b9f270124b76fd357b060124fd1fc86012fd182486012fd3587f0dfd1556027fd1556012,0x4b68fd1556b90124b760f18124dfb760f1812b84b760f1812d186fd35901286c50f18a60fd1c01a60f18124fd142860b0fd1c16012486fd1410f18b06fd1410a,0x60fd35ab06fd35b0b060f18bea60f18f2ba60f18124b686b90f18124b760f1812f008c860f181286fd35c0a60fd35db06012fd1fd7f410124df8f41012d148f4,0x160124b68d6f4160124b7f41601249bd5b5f416012495f41601249f1c56012b84df95b360124df9f6956012d14df956c501276c3b16c7b16f0f0128bf6b16fd3,0x5e012486c90124df8cb6b160c1b06cd0b060beb060be128d960b060fd23a124760fd23a124b760f2b124df8f0d60b0]
def rd7_11:=mD WD WP 407 70 [0x601f0424df956012dfb6b76b90124df86b901286f1901247601c0a60124df9bd5b560124df956ddb16012f0076012f008f2f601247c86012860124fd14376012,0x4fd143b7fd35f60124df8fd36060124b76fd361b160fd184b060fd184a60124fd1457f57012b848f57601f0427f576b9017f57601249bd5b5f576012495f2fb3,0xf1b012b886012b849f6956012b8d1495b36c5012b876c3b16c7b1612b8fcf8f0c6012b87f0c60128f0c612b87f0c61276f0f012b87bf6012b848bf6012b8b76c,0x9012b848cb6b160c1b06cd0b0fd3626012860be12b88d960b060f2b12b848f0d60b06012b8c68d66012b886012b84b6b76012b886b9012b88601c02b8486012b,0x849bd5b56012b84956ddb16012fd36386012b849fd18556fd119012b84956fd1190128]
def rd7_12:=mD WD WP 396 75 [0x6012b8f00956012b849f1c5c86012b8495c86012b8b76fd17e0124860fd364b060124fd20386012fd20448f1b60124b68f1b6b90124b7f1b601c0245b5f1b601,0x76012fd365495fd366601276c5012d17612d1fd1468f0b60127f0b612d17f0b61276f0f012d1abf6b16c9012d145cb6b1602d1fad495f1d6012d17f1d60128f1,0xd602d17f1d602760be12d1ad960b06012d1fd18986012d14b6b76b9012d14b76012d14bd56dd012d1456012d14f569560127f7b6012d148f7b601286fd23bb16,0xfd152b16c5c9b06c50bea6c5012f007c86c5012860124f01b7601276f16012476f1601286fd23c01247bf6c7b060fd367b06fd16a0b06012fd11a76fd23d0127,0x6fd153b16f5cb160f77b06012f3f760124f9e8bf6c91248bf6b90b0bf6012f0086fd1870128]
def rd7_13:=mD WD WP 382 35 [0x60124f54956012fd19c4860124f5b86fb50124860c1bea601fcea6be1f6ca6d401a6d4beb06d4b0d960beb060be1f1e76012a601a6f5a0be1a6f5a0a60fd23e1,0x2a60be124f33560b06d50be12456d50124956d501245f0d60be249560be124b6860be1286b90be128c860be12486fd1300a6fd23fb16012fd1447fd197601276,0x124fd2408d96012b68d96b901286fd1880124860124fd10086012fd117486012f8b76f3c127601f044b676012c6a6fd1980124b760c2124b6860c2124b760c2,0x24b6860c22486f80024b676b901b06b90176014b69bd5b56014b6956012f00a60124f22860124f22b7fd1996012486fd233b1d66b90176b9f1901276b9fd0f1b,0x6b160fd241b06fd2420b06b9012f6d76b1]
def rd7_14:=mD WD WP 353 5 [0xc86b90124956dba6dc0b060124f087601276f0e012476f0e01286cf124760d7b06012f2daf29601276f05b160124f4086012f604860124fd2398fd120601248f,0xd243b36012f004f12860127601f00a601afb6601f0047fb66017c86012f00456012f004f1c56012f5e495b36fd19b012a6f6bb06fd1370b16fd19ab1c860fd12,0x1ac860d31ac860d3760d31a60d3ac86012f15ab3fd36830127ce30c2afd369301ace30d3ad0012f177d0bb01249bd5b5d0bb012495d0301249bd5b5d03012495,0x3012fd1e38f97301249bd5b5f973012495bb30f8c7fd140bb301af57012f178012f174c48bc012f17483c5b33c3b1c73b13c9b1cb3b130c1b0cd30b030f8cb03,63690]
def rd7_15:=mD WD WP 442 33 [0xfd13f302f1749530f2b1b0f0d30b0301c0a3012f1749bd5b53012f17495ddb33012fd18c7fd14030127bb301249fd36a53012fd209495fd13bbb3027bb3012fd,0x13c7fd36bbb30128fd13b3073012fd13caf8e30c1127cdf8e30af19bbb0bb0124c49bd5b5bb0124c495f31bb0124b7bb012da7bbbc01c0245bbbc01249bd5b5b,0xbbc012495b5bbbc01245bb3012fd12f495f9dbb30128bb301249fd102530fd1df12495bb3012f018bb301249fd1505bb301249fd1565bb3012f8f495fa2bb301,0x28b5bb3c901245fd36c3012495cbb5bb301245301fd36d2495bb301249f9f5bb301249fb75bb3012fd19d495fd19ebb30128fd36eb1bb3012fd19f7bb301fa62,0x8fd1603017bb30c2af92bb301a3fd161b0bb301249fd1a053012fd36f495dbbb3127dcbb30ab5bb301abb3012f08b7bb301c024bd5fd370301249b7fb3b3fb33,0x12495bbf3201249bd5fa1bbb1bb3cfb0]
def rd7_16:=mD WD WP 435 20 [0xbb3cf12495f2ebb31249bd5bb30d7abb30d72495f42bb30249bd5b5bb30124b7b5fcc3012495b3b5fd244b3b5bbf46b0b5bbf20b0bb301249bd5b5ddbb301245,0xfd1f23012495bb301fd148afd149bb3017bb30d37bb3012f157bb301fa328f030124c4b7fd162301248f193c3b1c7f193b03012f8f4c4b7fa230127f193c9012,0x4b7b53c90124c4530124fd20a95cbf19301248cbb530124c45fd371f193012495f193fd372b0fd20bf193b0f19301249fd20c5fd20df193012495f193012fd20,0xe8f19301c028f19301249bd5b5f193012495f19ddb1d80124c4b7db3b1dc30b0fd1f3301248301c024c4bd53cf124c49b73cf124c495f2e3124c49bd530d7b03,0xd724c495b530124c4bd53012f2dc49b7f293012730124f7e830124f7e95b5f200124c48b530124fd114b7b3b5dd30124c453fd15401249bd5b53fd154012495,0x3c3012f6a8c73b13c9b1]
def rd7_17:=mD WD WP 411 95 [0xcb3012f6a495301c0a3012f6a49bd5b53012f6a495ddb330fd1e4283012fd179a30124fd17f8d03012fd12f48d0f9d30128d03012f8f8d0fa230128b5d03c901,0x245cbb5d03ad0301249f9f5d0301249fb75d03012fd19d495d0fd19e30128d03012fd19f8d0301fa628d0db317d0dc30ad0301c024bd5fd20f301249b730124f,0xd1478d03cf1248d03cf12495d0f2e31249bd5d030d7ad030d72495d0f4230249bd5b5d030124b7b5fd2103012495b5fd245b1b5d0f46b0b5d0f20b0b5d0dd301,0x245bc012c64953c3b3c73b13fd170b1fd2123b1bfb33c9b1cb3b1d6b3301c0a3012c649bd5301ab53012c6495b53017dd3012a3012fc873012c649fd18d5fc93,0x12c6495fd18eb33012c649f1c5c83012c6495f31b20128b2bc012da7b2b1f90b2bc0127b2bc01c0245b2bc01249bd5]
def rd7_18:=mD WD WP 454 22 [0xb5b2bc012495b5b2bc012453c30f64124953b1f03b2c30b0f03b2b0c7b23c3b0b23c3012f01b7b23b0f16b23c30128b23fd2460124b7b2301249fd1505fd247b,0x23012495b23c3c9afd248b230ab2301249fd1565b23012fd1a1495bfc7b23128cbb3bfb23c9ab23012f8f8fa2b230128b23c901c0245b5b23c9018fac3012495,0xb23012fd2497b2301fd13a28b23012f54b7cbb2301c0245cbb5b23018b230c22495b230124f228f92b230124b7b2301249fd1a05b230124fd24a95301c02f5f4,0xb7301ad8b201c027d8b2017b231c02f457dbb230128dbb231c07dbb2317dcb230c0adcb2307b5b2301c07b2301c02f08b7b23017f0eb2301c028ddb2301c0245,0xb2301c024bd5b2301c049b73f7f01273f7f012495b2f3201249bd5b23cf012495b23cf1249bd5b23cf12495f2eb231249bd5b230d7ab230d72495b5b230124bd,0x5ddb230149b7b23012f2d8]
def rd7_19:=mD WD WP 418 121 [0xf29b230129bd5f29b2301295b5f9c301248b3b5b2f20b1b23fd24bb0b5ddb2301245b5ddb2301495b23fd24c0128b2301fd1487fd149b23017b230d37b23012f,0x157b2301fa328f313012da8b5f31bc3012453012fd1ee495b9f3130127f31301c0245b5f313017fd1223012da495b5fd122bc3012453012da4f4895f493012da,0x4b7bc3f09b0bc3f09128f68bc312da7bc30f21abc30f2128f43bc302da7b5bc3012da453c5012da4953f09b13f09b03f09127fd1e83012daaf683b03f0f0b1bf,0x3b130f21b030f21afd373301b0f4330a30be1b0d930b03012da4b6b7b93012da4b7301c02da45b5301a3012f76da4953012da4fc5b7f9a3012da4b7fcdb3f903,0x124f48b7f90f4930124b7b9bc3012f48b7f67bc30124b7b5bc30124f48530be12f4895b930b0f6730124830124f489bd5b530124f4895f8dbc3124b7]
def rd7_20:=mD WD WP 452 31 [0xb5f49bc301245f8d3124953012fd1f4abff4930128f493012b68f49301249bd5b5f493012495bc30124fd102530fd37412495bc3012f018f16bc30128bc30124,0xfd1565b5bc3f0f012453fd1e5012495bc3012f3f7b5bfbc301245301fd3752495bc30124fb75301fd14a2495d4bc31abc3012f1e7bc30124f335bc30be12b695,0xbc30be1c0245b5bc30be18b5d9bc307bc3012fd24d495b3f3cbc3127fd13d30b0bc30c2ab5bc30124b65f92bc3012453fd376012495bc3fd180b1b3bc30124fd,0x1a25b9bc301c0245b5b9bc3018bc3cf12495bc30d7ab5bc3f8901245b5b1b5bcf46b0b5bc30124f405b5bc3012f6045bc3f6b1249530124fd377830c2249fa75,0x30124fd3789530d3249fa7530124fd1f595fd37901248fd37a30127fd37b301245fd37c012495f9d30beb0fd205301245b93fd15201249530be249fd1025c830,0x1248c73c5be24953c5c9b0b93c5c91a]
def rd7_21:=mD WD WP 395 112 [0xfb53c5024953c5024f3353c50be2b695b93c50be283c502fd117483c50124f1283c5012f154b730f3b12f01b70f3b12470f3b127f160f3b1273c30fa41247f03,0x30124f01b7f0330128f03f16301248f03f163012b7f0330124b68b9f0330124b7f03c30fa4af030124f01b7f030127f03f1601247f03f160128f030fd37d1247,0xf030124fd37e8f030fa41248f030fd37fb0f030beb0d9f030b0f030124b68b9f0301248f03012f007c8f030127c73124f018c73127fd38001247f3c3b1f16301,0x2f0173c30f1a248f793c3012f0183c30f1a73c9124730be12730f1a248b93012f0173012f007fd38130127f79b33c9b030f1ab130f1aafd1e030b03012fd382a,0xfd219f163c30128f163012b6b7c8f1630128f163fd383b0fd38401248db3b1fd21330b0fd38530127301fd386247d53c3012453c30c22495]
def rd7_22:=mD WD WP 390 121 [0x30124fd387953fd388012483c30d3abffd16e31afd3890b0bf312fd1a1afd2143027c73f771b0c73124f548c7d5301245c730c22495c7b93fd0f11ac730d37fd,0x131301249bd5b5fd1313012495fd38ab03012fd18aa3fd17d0273012fd21cacdfd15330127f1ff0fb0d8b3dc3f0f0a3f0f0d7a3012fd38b7fd151301249bd5b5,0xfd15130124953c9f77afd38c3012f3f7fd38db330fd38eb030f2bb03012fd38f7fd3900128cd30124f9e730124fd14bb7bffd24e31248bf312f8f7bfb93c9127,0xbf3c91c0245b5bf3c91730fd39112495bff1f0b0bf3012f1e7bf30124f335bfd5301245fd3923012495bf012f517bff5301273012fd3937bfd80127bfdc30abf,0xf0e3012830124fd1e18bf30d7248fd394301abff46b1bf30124f128fd3950124b7fd396b33c9012f1eab93c90be12b73c9012fd1444b7d9b93c9012b7]
def rd7_23:=mD WD WP 412 6 [0x3c90c22495b93fd39701ab93fd0f1c9ab93c9012f6d4530f5d2495b93012f547fd39830124830124fd39983012fd19cb6830fd39a1248cbd530124530124fd39,0xb95cb30c2248cb30124f225b9fd24f3012495b3cbb93012f6d45cbb1cb30d3249501f7424f5b8f1f301b0f1f30124b6b7f1f0c11fd11c24b7f1f0124f5bb7f1f,0xfb501248f1ffd39cb1f1f0124fd21d8f1f01fd11c248f1f01fd21eaf1f0124b68b9f1f01248f1f012f007c8f1f0127f4d30beafd39d01afd39e3b130124fd39f,0x5fd3a0301245fd3a1012495fd3a2b3fd3a33b1dc30b03012fd3a47fd3a53012730be249f9f5c8301248fa530c12495d4b3d43b0d530b1d530c124530c1be2b69,0x5b930c1be2830124fd21f830fd3a61248c830124fb75f0dfa5302495fa5301249bd5b5fa5301249531f6c2f1e831f6c24f335d531f6c2495d531f6c2453be1f6,12760725]
def rd7_24:=mD WD WP 428 114 [0xd430124f335d4d53012453012fd250495f0dd43027d4312f1e7d4f5a3127d431249f335d431248d4d5312495d4d531245d43be12b695d4fd3a731248d4312fd2,0x507d431fd3a827d431249fd3a95d431fd3aa2495f0dd43ad43124b67d6d431248d431c0ad431249bd5b5d4312495ddb3d431249f1c5c8d43124953012f1e4f33,0x5d53012f1e45fd3ab3012f1e495f0d30ac8301b0fd14c0be128f5ad5301245fd14c012495fd2063b1d530124f33530be12b68fd3ac30124830124b6830127b93,0x127d530be12b6530d324953012fd251ad530124bd5b5d5301245d530124f1c5d5fd3ad301245d53fd3aeb0d530d37d53012fd2517d530fd3af128d530124b65,0xd6d53012453fd2520be249530befa6af0d30be2b68f0db930be2830be124f228f4430be12b6b730bec2730be12f227f4a0be124b7d8b3db3b1]
def rd7_25:=mD WD WP 404 3 [0x3012fd21749530be12f0883cfbe1248fd3b030b030fd218b030be12f40830be12f15483012fd3b18fd1a3301249bd5b5fd1a33012495fd3b2b0fd3b33b130124,0xfd3b47d9d801248d9db3b0d93cfb0fd3b50b0fd2213b13012fd3b67fd3b730127fd3b830124730124fd3b9830124fd2228fd3ba30124812f51fd1337f3c12f51,0xa012f514b67c8012f5148f5312fd1337f53f3c12af530124b67c8f5301248f3c3124b68c8f3c31248fd3bb0b0fd3bc3b1fd3bd30b0f0e3012730c2f04247f813,0x1af44301f042b6830c2af81301af8130128f813014730d3f042a3012fd2537f4430c227f80f4430af2ff443012b68f92f4430124b7f44301249bd5b5f443012,0x495f7330c27f7330124f228f92f7330124b7f8a30124b6b730c2124f22b7f8a30c224b6b730c22f1e730c224b69fd14d5b930c2249530c224b69bd5b530c224b,1685]
def rd7_26:=mD WD WP 399 110 [0xf2f30c22b69530c224f228f9230c224830c2fd3beaf8a30c2afd177b330c2249fd14d5fd3bf30c2249530c2c0a30c2249bd5b530c22495ddb330c22f007f2f30,0xc227f803024f228b93014b69bd5b5b93014b695b930124f22b7d830124b6b7d8b1db3b1dc30b0f0e30127fd2543012483cf124b6830d7b03012f2d730124f22b,0x6bd530124f22b730124f12b69530124f12b7f460124b6830124f9b730124f9bb73012f0883f6b124b6730124fd25583012fd255b68fd18f3012473012f154b7f,0x4af630127d6fd223f63b0fd3c0f4a0b0fd3c1b3fd3c2b3b9b3f4a012f007fd3c3012730fd3c4b0b9f8130127fd1a4301249bd5b5fd1a43012495fd3c5b9b1fb1,0xb9302f6d8fb1b93028b93012f157b93012f6d4bd5b9dd3012f6d45fb13024953012f6d4bd5b930124f9b95d8b930124b7d8b9b0dbb93b0]
def rd7_27:=mD WD WP 390 82 [0xdcb9302495b93012f088b93cf1248b930d7af29b930128b9fd254301248b93012fd253b7b930d3248312f83f457db312f837dc30b03012f83f08812f83f4548d,0xb12f83adc0b1012f834f087012f837f0e012f837301c02f4f47d8312f458d8db3127d8302f827d8dc3027d830124f088d830128d8f0e301248d8f0e3012b7d80,0x1c02f4f48d812f458d8db12ad802f82ad8dc02ad80124f087d80127d8f0e01247d8f0e0128d8fd3c601247d80fd3c7b0d80124fd3c88d8012f4f4832f45f827d,0xc32f45a312f45f087f0e312f4547f0e312f458db32f8247dbdc32adb3124f087db3127dbf0e31247dbf0e3128302f824f087302f827f0e302f827dc3024f087d,0xc3027dcf0e30247dcf0e3028f0e3012f087fb4301c0afd3c93017fb4b330fd3cab0fd14ef0e301c028]
def rd7_28:=mD WD WP 410 42 [0xf0e3fd3cb012953cf1c0245fa0301afa030149530124fd1909bd5fd14f301248f323cf12495f2ef323b0f3230d7af42f3230af323012f2d7f29f323012830124,0xfd3cc9bd5fd191301248fa13cf12495f2efa13b0fa130d7a3cfb0f423cfb03cf12f2daf293cf127b53cf12453cf12f00495c83cf127f2e3d7af42f2e3b0f2e31,0x2f2da30d7b0f2930d72730d72f007c830d727f29f4230afd1a5301249bd5fd3cd3012495f91301249bd530d3a3012fd226495fd3ce301249bd5f293012f2d495,0xfd225301249bd5b5fd11b3012495b5fd192b1f460124f40b7b5fd11df461248b5fd227f460ab5fd11bf4601ab5fd192b1c8b1f2030124f408f203012f604b7b5,0x30124fd11fb7b5fd11e30124b7f200124f40b7f20012f6048b5fd244f200127b5f200124fd11fb7b5fd245f200124b7b5fd11eb13012f604f40b7b5fd3cf3012,0x4b7b530f7d24f40b7b530f7d24b7b3b5fd3d0301b0]
def rd7_29:=mD WD WP 263 114 [0xb5fd1a53012495b5f91b1b530d37fd3d101afd3d23b1fd12030124f1273012fd3d34b730f362f004f12830f362f004b7fd3d430124f128fd3d5b33fd18bb1fd2,0x73b130f36b030f36afd208301b0fd17330afd256012f0048fd2560127fd157fd2291249f1c5012fd3d6495fd216312a3fd1580d3b03fd158012f1573fd15801,0xfa328f9130fd1217f9130d3af913012f157f91301fa3283012fd3d7830fd1212f15730d31b030d3a30d3fa32730d3fd3d8afd17b30d3afd3d9b330d32fd3da7f,0xd22030d327fd22b3012f1573012f15fd22c8fd22d3012f158fd22eb33fd21bb1fd3db3b130fd3dcb0fd3dd30b0c8012fd22a8c8fd1940127b3]
def rd7:=((((rd7_0++(rd7_1++rd7_2))++((rd7_3++rd7_4)++(rd7_5++rd7_6)))++(((rd7_7++rd7_8)++(rd7_9++rd7_10))++((rd7_11++rd7_12)++(rd7_13++rd7_14))))++(((rd7_15++(rd7_16++rd7_17))++((rd7_18++rd7_19)++(rd7_20++rd7_21)))++(((rd7_22++rd7_23)++(rd7_24++rd7_25))++((rd7_26++rd7_27)++(rd7_28++rd7_29)))))
def rx7:=t16 rd7
def rd8_0:=mD WD WP 315 127 [0xfd3de3012495f47bab3f47b1fd3dfb3ba3012f0a7b3f1430127f86bab3f86b1fd195b3ba30124f7c8b3f30ba301248f30b1f66b3ba301249fd3e05f2cba30124,0x95f2cb1ba012b476ba0127babbb1b2bab1ba3c5b0ba3c3b0bfba3b0cbb3ba30c1b0cdba30aba30bead9ba30aba30f2baf0dba30aba301f047ba30124b6b7d6ba,0x30124b7b9b3ba301c07ba301249bd5b5ba3012495ddb3ba3012f008ba301249f1c5f2fba3012495c8b3fd3e1b1fd3e2b3fd3e3b3fd3e4b36f07b1f073c3b1c7f,0x73b0bfb3f073c9b0cbf073b0f0730c17f0df0730af0730124b68d6f0730124b7f07301c07f07301249bd5b5f073012495ddb3f07301249f1c5c8f073012495]
def rd8_1:=mD WD WP 272 56 [0x6f1101249563b16b1fd1663b3fd12eb3fd3e5b3f1130124fab8b3fd3e6301248f71f11b3f71b1fd3e7b3fd3e8b3f11012b47f113f0f0127bff113b0f1130bead,0x9f1130af1130124b6b7b9f1130124b7f113012f008c8f11301286012b48601abb012b0d0b3bcb33c3b3c73b1bfb33c9b1cb3b13012b44b6b7d63012b44b7301c,0xa3012b449bd5b53012b4495ddb33012ca8f2630127f28b3f283012453012b449f1c5c83012b4495c5b1c3b3c7b3ccb3ccb1f58b3f0f0b3bfb3c9b3cbb30c1b1,0xcd0b10f10b0f620b10be1b1d90b10f2bb1f0d0b101f04b0012b44b68]
def rd8_2:=mD WD WP 347 80 [0xd6012b4495b9b301c0b0012b449bd5b5012b4495ddb3012caaf26012a012d2a012d2b445f28012b4495f28012b445012b4f00495012b449f1c5f2f012b4495c8,0xb3f113012763f27b1b3630f18b0b3f4130b0630124df8b3f5730124863012b87b3f1b301276301249f69563012d1495b36ce01276bbb160124c48d06012486b2,0xb16bcb1601249fa7563c501249563c3b06c73b063f0fb0bf63b063c9b0cb63b0630c1a6cd30a630bead9630a630f2baf0d630a6301f047630124b6b7d6630124,0xb76b9b16301c076301249bd5b5630124956ddb163012f0086301249f1c5f2f63012495c8b3f146b0]
def rd8_3:=mD WD WP 326 97 [0x6f27012495fd1556b160f18b0012b47f416012a60124df8f576012486012b87f1b60127601249f6956012d14956c501276c3b16c7b16f0fb1bf6b16c9b1cb6b1,0x60c1b06cd0b060beb0d960b060f2bb0f0d60b0601f04a60124b68d66012486b9b1601c0a601249bd5b560124956ddb16012f007601249f1c5f2f6012495c8b33,0x124f7083f9401248301249fd3e95bfce3012495ce30124b6b7c8ce30124b7d0bbb0d03b1f97bbb3f97b1fd12db3bb3012f177b3fd12cbb30127fd12cb1fd3ea,0xb3bb301249fd3eb5f8ebb3012495f8eb1bb0124c48bbbc01248bb3c5b1bb3c3b0c7bb3b0bfb3bb3c9b0cbbb3b0bb30c1a]
def rd8_4:=mD WD WP 370 33 [0xcdbb3012495bb30f2baf0dbb30abb30124b6b7d6bb30124b7bb301c07bb301249bd5b5bb3012495ddb3bb301249f1c5c8bb30124953c30124c4b7c73b13c9b1c,0xb3b1301fbe24b7f19301a301c024c4830124c49bd5b530124c495ddb3fd3ec30124b7bbb33fd154b130fd235b03012f6a7301fd1c827fd232301a30124fd2368,0xd03c501248d03c3b0d0c73b0d03c9b0cbd03b0d030c1ad0cd30ad030f2baf0dd030ad0301c07d0301249bd5b5d03012495d0ddb13012c68f7230127301249fd3,0xed5b2bc012495b23c3b1c7b23b0bfb3b23c9b0cbb23b0b230124b6b7d6b230124b7b2301c07b2301249bd5b5b23012495ddb3b2301249f1c5c8b23012495f31b,0xcb1f31b1fd122bcb3fd122b1bc3012da7]
def rd8_5:=mD WD WP 346 26 [0x3012da495f90bc30127f90b1bc30124f488b3f49bc301248f49b1bc3c5b1bc3c3b0c7bc3b0bc3f0fb0bfbc3b0cbb3bc30c1acdbc30abc30bead9bc30af0db3bc,0x301f047bc30124b6b7d6bc30124b7b9b3bc301c0245bc301249bd5b5bc3012495b5bc301245bc301249f1c5f2fbc3012495bf301249fa7530124b68301fd3ee2,0x495fd3ef301ac8301249fa753012fd237495fd23830127fd129b33fd3f0b13012fd12f7f9d301273fd23bb130124fd22f8fd1693012483fd152b1301249fd102,0x5fd3f13012495c73c5b03c5c9b03c50c1a3c50beaf0d3c50a3c50124b68b93c50124b7ddb33c5012f008c83c501283c30f3bab3f033c30b0f033b0f03c3b1f03,0xb1c73c3b1fd16f30b03fd3f2b1]
def rd8_6:=mD WD WP 381 70 [0x3c30124f01953c3012830124730127f163c301247f163c3012b7f16301248f16301283fd24601247301249fd1505fd24730124953c3c9b03c30beb0d93c30a3c,0x30124b6b7b93c30124b73c3012f008c83c30128fd16e3b030fd126b0fd23c30b030124fd3f383012fd1b548fd24830127301249fd15653012fd1a1495bfc7312,0x7cbb3c730beb0d9c730ac730f2bac730124b6b7c7b930124b7c73012f008c8c730128fd131b1fd16ab33012fd11a7fd1ba301273fd23db1301249fd3f45fd153,0x30124953f0f0c1b0cd3f0f0a3f0f0f2baf0d3f0f0a3f0f01c073f0f01249bd5b53f0f012495ddb3fd1513b030f77b03012f3f7301fd18627301249fd23053012,0x4f9e95bf3c91248bf30c1b0bfcd30abf30beabf30f2baf0dbf30abf301f047bfb93017]
def rd8_7:=mD WD WP 394 73 [0xbf301c02495bf301249bd5b5bf3012495bfddb1bf3012f008f2fbf30128fd24eb1fd3f5b33012f8f7fa23012730124fd3f68fd3f7301248cd3c9b13c90bead93,0xc90a3c90124b6b7b93c90124b73c901c0245b53c901730fd231124953012fd2497301fd13a2730124f5483012fd19c48cb30be127cbd930acb30124b6b7cbb93,0x124b7cb301c0245cbb53017cb3012f00495cbc8301280c11f747f1f30c11af1f30af1f0c1b0f1f0b0f4d3b330fd3f8b030c1124f5b830b0fd3f9301248fb530,0xc1b0fb530a30fd3fab0301249f9f5fd3fb3012495fd3fcb330c1bea30c1f2ba30c1124b68b930c1124b730c112f008c830c1128fc130a3fd1a8b130124fd3fd8,0x3012fd1c748301249fb753012fd3fe495f0dcd3027cd30124b68cdb930124b7cd3012f008]
def rd8_8:=mD WD WP 390 65 [0xc8cd3012495fa5b13be1f6cad430be1ad430ad43beb0d43b0d930beb030be12f1e730b0f5a30be127f5a30a30fd23eb030be1249f33530be124b730124983012,0x48fd3ff3012495d530beb0d530be1245d53012495d5301245f0d30be249530be124b6830be128d630be1248b930be12b730be1c024830be1249bd5b530be1249,0x5ddb330be1249f1c5c830be12495fd1a330a3fd23fb13012fd1447301fd13227fd197301a301249fd4005fd401301249530124fd2408d93012b68d9b930128d9,0x301c0248d9301249bd5b5d93012495d9ddb1fd402b1fd403b3f0d30f2ba3012fd19d7fd19e3012730124fd4048fd40530124830f2b124b68b930f2b124b7f0df,0xd40630a3fd252b03012fd19f7301fa627f0d30124fd1008b3f0d3012fd11748b3]
def rd8_9:=mD WD WP 380 52 [0xf0d30124b695f0db930124b7f0d3012f008f0dc83012801f042f51801b0f533012af5301f04af5301a31f042fd133af3c30127f3c31f04af3c31afd16b30b1d6,0x301f047d630127b9301f0428b9301248301fd407a301249fd4085fd4093012495fd40ab3301f0424b68301f0428301f0447c8301f04248f4430124b6b7f44301,0x24b7f7330124b683fd1980124b730c2124b6830c2124b730c224b6830c2248f803024b67d630127b9301247b93017301c02a30124b69bd5b530124b695ddb330,0x12f0073012b69f1c5f2f30124b695f2f3012830124f22730124f22b7301249fd40b5f9230124b695f9230124b7fd199b3d63f63b1d6b1b3d6f4a3b3d6f4ab0f4,0xa3b1f4ab13fd40cb330fd40db0301f04a30124b68fd40e301248]
def rd8_10:=mD WD WP 400 31 [0x301249fd1a05fd40f301249530124fd24a8d6b9301248d6b93012b7d6b930148d63012f007fd1a430128b93fd0f1b1b330fd241b0fd24230b0b9301249fd1a25,0xb3fd4103012495b93012f6d7b3b9301c027b9301249bd5b5b93012495b9ddb1b9301249f1c5b930128f2fb9301295c8b9301248301c02f838b3d8301c027d830,0x17d801c0ad801a31c02f45adb30127db31c0adb31a30c02f82adc30127dc30c0adc30ab5301c0ab530127301c024f088301c02830124730127f0e301c0247f0e,0x301c02b7f0e301248f0e30128dd301c0245dd3012495301c024bd5301c0498f323012afa1b33cf0124953cf1249bd53cf12495f2e31249bd530d71249530d724,0x9bd530d72495f4230249bd5b5301248]
def rd8_11:=mD WD WP 358 55 [0xdd30149bd53012f00ac8301273012f2d73012f2d495f29301249bd5f293012495b53f46b1b5b1b3b5f203b3b5f20b03fd24bb130fd411b0301c0ab530124f408,0xb3b53012f6048b3301249bd5b5dd301245b5dd301495b53012f007b5c830128fd412b13fd24cb130fd413b030124fd4148301fd415248fd1a5301afd1203012f,0x7fd12030128fd243b33012f004f12830127fb63012f0048fb630128f2f3012f008f2f301248c83012f0045c830124953012f0049f1c53012f004b73012f009,0x8fd193301247fd193b1fd1573b3fd157b1fd1570124953fd416b330fd417b0301fd148afd149301af2f30124f1c5c8301298f2f3fd41812495f2f3f6bb03f6b0,0xb03f6bb030fd419b13012fd41a7301fd41b273012f007301249f1c5]
def rd8_12:=mD WD WP 58 92 [0xc83fd158012495c8f913b0b33fd19ab1c830fd121ac830d31ac830d3730d31a30d3ac83012f15ab3c8301fa327b3]
def rd8:=(((rd8_0++(rd8_1++rd8_2))++(rd8_3++(rd8_4++rd8_5)))++((rd8_6++(rd8_7++rd8_8))++((rd8_9++rd8_10)++(rd8_11++rd8_12))))
def rx8:=t16 rd8
def rd9:=mD WD WP 176 117 [0xba3012495f07b3f11b33012b47b363012a6b1ce3b3bbb330124c48d0301248b2b3bcb3301249fa753c50124953c3b1c73b13f0fb1bf3b13c9b1cb3b130c1b0cd,0x30b030beb0d930b030f2bb0f0d30b0301f04a30124b68d6301248b9b3301c0a301249bd5b53012495ddb33012f007301249f1c5f2f3012495c8b3]
def rx9:=t16 rd9
def rd10:=mD WD WP 7 7 [50406549]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem rL:Lw true R6 rT 11:=by
 have z:∀ s∈rZ,SP true R6 rT s:=zS 19 rB s0B s0L (zS 36 rB s1B s1L (zS 16 rB s2B s2L (zS 34 rB s3B s3L (zS 2 rB s0B s0L (zS 5 rB s5B s5L (zS 0 rB s0B s0L (zS 5 rB s4B s4L (zS 4 rB s8B s8L (zS 16 rB s2B s2L (zE 0 1 rB s21B s21L (zS 6 rB s1B s1L (zS 2 rB s0B s0L (zS 0 rB s22B s22L (zS 2 rB s25B s25L (zS 18 rB s2B s2L (zS 4 rB s7B s7L (zS 4 rB s7B s7L (zS 32 rB s0B s0L (zS 0 rB s28B s28L (zS 2 rB s23B s23L (zS 0 rB s30B s30L (zE 0 5 rB s33B s33L (zE 2 3 rB s35B s35L (zE 1 5 rB s38B s38L (zS 18 rB s10B s10L (zE 2 4 rB s39B s39L (zS 2 rB s0B s0L (zE 0 4 rB s40B s40L (zE 1 4 rB s42B s42L (zS 38 rB s6B s6L (zS 0 rB s43B s43L (zE 0 3 rB s22B s22L (zE 0 2 rB s44B s44L (zE 4 5 rB s45B s45L (zE 3 4 rB s46B s46L (zN))))))))))))))))))))))))))))))))))))
 have tp:TP true R6 rT rt:=mTP2 z
 have c:=mDC2 rB tp 278 2147483647 33 31 2147483648 (oL [2147483649,8589934596,34359738384,137438953536,549755814144,2199023256576,8796093026304,35184372105216,0x800000010000,562949953683456,0x8000000100000,9007199258935296,0x80000001000000,0x200000004000000,0x800000010000000,1073741824,4294967298]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,7]) [16384,32768,65536,262144,1048576,4194304,268435456,536870912,1073741824,2147483648,34359738368,549755813888,1099511627776,2199023255552,4398046511104,8796093022208,17592186044416,35184372088832,70368744177664,0x800000000000,281474976710656,0x4000000000000,0x8000000000000,4503599627370496,0x40000000000000,72057594037927936,0x200000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000] [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,131072,524288,2097152,8388608,16777216,33554432,67108864,134217728,4294967296,8589934592,17179869184,68719476736,137438953472,274877906944,562949953421312,9007199254740992,0x80000000000000] rC1
 have l4:=lSF2 rd4 0 [] (dH rP 2 2 [17]) c (LN0 true rT 3)
 have n4:11=rd4.length:=by decide +kernel
 have l5_0:=lSF2 rd5_0 11 rx4 (dH rP 70 95 [0x1f16f161e62f2af2af161e03025be12131e55161f2b1f2211f2b11313315311f221131331531e1f2b11313316314011]) c l4 n4
 have l5_1:=lSF2 rd5_1 11 rx4 (dH rP 18 29 [0xfd0084bd440f0ae02cb1516f0a6]) c l4 n4
 have l5_2:=lSF2 rd5_2 11 rx4 (dH rP 29 64 [0x6e045f0a24f1ef0af1ecbf1ef0af43f2c1f2cf1ff2b1f221b2f443f44f1e1f1f]) c l4 n4
 have l5_3:=lSF2 rd5_3 11 rx4 (dH rP 12 16 [0x36b333b3b36363b3]) c l4 n4
 have l5:=(LNa (LNa l5_0 l5_1) (LNa l5_2 l5_3))
 have n5:200=rd5.length:=by decide +kernel
 have l6_0:=lSF2 rd6_0 200 rx5 (dH rP 481 66 [0xf1614f2a1f2b116f162e0521f2212e062f5f2f6012f2a4f0a16162f1eb916501f5f1fd00f2f1ec020811008f2bc0022080f0a805e111521122575700f2cf1f61,0x151e121161e162e181e1266282151551e3651e0771f11121751171e221e2810f2c1181e30121011c212f1f1e65316513831e0813113131131e03f4414fd121f2,0xd1fd1221e3f9511f2d1e2f45f44f0b13fd126cd1f95311fd121131e031311311fd0181550e15b255220f01fd12705202f615f2d1f9603f2cc032fd127f61c0e0,0x3e111223311003e2f1f0252052821e02f221e3221e121e12f6211651f63613f5f281f632e33e022113221f621223545fd12c1e0fd12c1231e1f0a131e0382f97,0x282e108cd2281f976f982882f98280fd127c03c02131f6115252f641e0f981c01f1e1b911f641f6311f231e0b91fd01a1b91c01c0e01c01c01fd01b11211c31e,0x312325bef9653a543554fd018133f653811330288d7f23c311811005133453354]) c l5 n5
 have l6_1:=lSF2 rd6_1 200 rx5 (dH rP 213 65 [0x108551e051e0553f46315b962f075f1122c051011f46f66f6601e151e2f4721c54f352f67f3544f4722331e12112121e34fd02133121121121e221e6c71e1c71,0x221e1228114f16ddf685e1f2a614616f354881656f68dd152101e06f9912f222122626161f6066f670c0151181e131131e04f441f364fd122f36c5c5164f9af9,0x5f9b41f66f9b1c4311f45313e066311f361e133151f9c1e1fd1263113f9dfd13f]) c l5 n5
 have l6_2:=lSF2 rd6_2 200 rx5 (dH rP 349 81 [0x11f9a1e133151fd14011f9df9b1fd0253032033033003e001e03131131151e1f9c12531f69611f6911f361e133161f6a1e23131131161e1f6a21631f6921e122,0x1121e33131131151e1fd140531f9e1f9e1212121e10f1726405626f175b98414f24422115e445e0445e14554554f241e220628252658b96c2520d0226fd146d0,0xd02b92bfb955bfb9fd1466121e001e44126fd02815c710114655f11fd029b3151151e151e0211014141141e2226067802257608021e5202206606cbcb0220060,0x5f11bb04412fd02b814655f488b3151521260226d08d0575b9658bf21651151e1551e1441151e03e1]) c l5 n5
 have l6_3:=lSF2 rd6_3 200 rx5 (dH rP 245 73 [0x13e06fd02c1e151e05224c71e04b310122f9f0f6bc000c20e011c70c701e0451b31b311c2122122622f9f225b965b9f6bb9221b3441b31b3441b31451c314e01,0xf481e0052822101e052441221225e02155b9b9518010024400801a1b311b31e12b3a511b31e221121e221e3b911b9121e061e1a1b311b31e021b3a611b31e20f,0x6c1e40121e14141414cb22cb8f6c0a0e1c7fd14b40fd14bcbbefa00a0141a11a1e0511411]) c l5 n5
 have l6_4:=lSF2 rd6_4 200 rx5 (dH rP 290 37 [0x1e351e161c71e1c71161100221e12e144d711422fd14cfd14df37010140f37f250141fd14d11f251e061141e160fd02e16201fa11f371e261fa111662fd02f26,0x110f6dfd030010140121121e221e34141e161e4261e361e2464621e341e661e62121100d0226f6ed0d02bf20026fa2bfbf22101fd15521244fa32f6d2e01e12,0x1e3f6e4fa214141e121e200bb22622fd157bbbb2fd0311fd15741414112212121e94461e361e344161e3fd02b62641e151e44451e2441151e180c7fa4c7fa411,0x21141fd14b11f6f1e18121e041c6420fa4041]) c l5 n5
 have l6_5:=lSF2 rd6_5 200 rx5 (dH rP 384 80 [0x4124f6f0fd0288401021e0a1b311b31e0b3a511b31e1554e1b34f49b3b355b3b344ab3b3a44554e1bd4bd5e041121514d0b92266d0b922bfb955bfb9f70b9b9b,0xe2215fd15fb9e21121b91e0cbcb2266b9b9cbcb124415141e3a14451e0451e3417121e321414141141e321e04e011bd1e12b3b34e355441e14451e04e3b3b344,0x55114a5a11411f111e34b31e1fd0291b311411b31e2b31121141121e0fa51124e0fd029421fa51141e121e041c610101211fd0341224e35544f6efa6d00d0c00,0x822fa6d0fa2f38bfc0bf00822f38bf10f71262f702f392e0f71b95b9fd155b9fd166b912fa30fd15fc0f6e12f390fd166c001800122440e0c00c60e1fd1672fa,0x72e0fa8fd16af722e2fa7b9b95f3ab9e2fa8fa90a2c62fd16a0fd16e2abf22c62200c20f720f3ac0]) c l5 n5
 have l6_6:=lSF2 rd6_6 200 rx5 (dH rP 241 58 [0x1e10121e1fa64f381414fd031fd031fd157fd0351e1b3a51e1414080821e14451e2014121422101021e341faa1141e24451e042411441181b31141e081e08121,0xe04cbfd036be810140fd03701faa11441181a11411881e14451e044b31e2b3144b31e2b312f2414e0a44a114e011f481e2010152c24533543351334533548516,0x122366553fabbb4584bcdd211f6821353c56446415e145455456132203]) c l5 n5
 have l6_7:=lSF2 rd6_7 200 rx5 (dH rP 161 99 [0x2131213203206215e24545545655bbf20f73f2002fd1740fd175c000c2f73fd1762fd1768256fd1771fd1776633c2f4a4f3b2cd3f4ad06363f3b3f736d0f7413,0x22330023e4221215161545151551121451141e15e11521e0312286554552f3b4e0bff20302306515606206060fd03a60306]) c l5 n5
 have l6_8:=lSF2 rd6_8 200 rx5 (dH rP 226 106 [0x60fd03b31562062f75f76fd03c220626fab2662e0b9652facf77fd03dbb45bb58050880e0f750e0facc00c20e0c208f760f77c06266006f78fd03cf76100506,0x5f79805e1655f11fd03df77be2f11f1155bbbbf78f79f7af7bbbc00bb60f7a5bb80f7b06bb50826405bc214141e02f992136306621551e02130fd03a441225f1,0x7f7c2fadf7c45b9c0554f16f7dfaeb7065e26f2a6b76f7cf17880656016faef7d50062f2222626fd186626e0f606fadf1700d40050]) c l5 n5
 have l6_9:=lSF2 rd6_9 200 rx5 (dH rP 129 55 [0x5c00655115e2665e0aa0a525b945e045452525e045e04b35e1455855452525e04556441b746fd1776f176c22112521c262168f1724e0545e04545fd008fd0085,0xfd0405e145fd040fd041545e1454855fd042115b755fd0418211525]) c l5 n5
 have l6_10:=lSF2 rd6_10 200 rx5 (dH rP 112 69 [0x2882c622c6fd1874544faffb022115b7556052da41488fd03c8fd03dbb8da1186252a5884fb1f2002468266560fd18df4bfb20f1766fb3fb42fb5f7eb7f4b6e1,0xf4ad0fb6fb766886e1fb32f7ffb4b9f806fd19886fb6f8142fb72fb8f3bfb10fb2f4b]) c l5 n5
 have l6_11:=lSF2 rd6_11 200 rx5 (dH rP 185 18 [0xfb5f7ff7ef7d02fae06514051652fd00f2d44406fb26e04fd19bfd19cc74664fd19d6fd04446fd19e46fd19f64fd1a06fb24650f17205e34545f80565445545e,0x14565445585e2454455654fd1a1255b7564b35e245b75f81565545c04044025206060620fd19efb8060660f8220fd1a0bf2c605c66454605245848844fd1a342,0x2b7565e245b7585655]) c l5 n5
 have l6_12:=lSF2 rd6_12 200 rx5 (dH rP 271 120 [0x6405f18f2002c20c2fb1fd1a50f4cc0c20f180115e2b955828fb36c66fb4d06f3cfb5626f7efb66f4a626d0fb72660f7f2bf6f26b95f4df8056455645fd19806,0x2e06f8156f4e5f3bf1852e00060226fb806b4622650f3cc0f260525e0455455455115e2665e1255b3b3fd18606e1116e1b366b3662266b3b316e00664115e311,0x5e2665e0b3b3554545e04b35e045455a55425515e345545745e045545e14a45e4445545e44744545e145e244545a45e045545545e0b3545455454454]) c l5 n5
 have l6_13:=lSF2 rd6_13 200 rx5 (dH rP 208 44 [0x5e64245245a25e345545e0a5455454545e24a445e045e145e0445e1455455b345454540525fd1a15241b741b754f19f12fb9f3dfb9f12b3fb9b3f124fb94bf41,0xf3d20626264545e10fd1af10f72262622062626f822f3ab9655b9525e0b9115e3f24b32b3b314fba4004f4f4faffd1a34fba44b3b3f24fb04be4e1f2442e0020,0x626f4b002e1f4b6221e0f501211a121c281121a21e04]) c l5 n5
 have l6_14:=lSF2 rd6_14 200 rx5 (dH rP 96 4 [0x626252526262325252542155126f1a3f2733f50663e1f27311b96fd02c2f1a43c21f271213121e0c2f2e215211212f28223cb2bb3f28216d0d05bf2d02bf223c,45755]) c l5 n5
 have l6_15:=lSF2 rd6_15 200 rx5 (dH rP 133 20 [0x15625262325221fbb4bcfbcfbdf134fd1bbf83fd1bdbbe0f84f85f86fbebbf13bbbc2f87c9f5144fbdbce04bcbff13f20bbf52bbf53bff66fbbf51f20bcbcf84,0x4bcbcf8512f361213f3ebe11f66f9a13f88fd047f9b12d02bf212cb2f5432bb2fd047f541bbfd047cb3f54fd0481bef07f89f43f201bcf531fd047f55f89f20d,0x6bf53f8acb2f5532bb2]) c l5 n5
 have l6_16:=lSF2 rd6_16 200 rx5 (dH rP 209 44 [0xf8a1e15511fbbfbf3fd049bb2fc0fd1bbcbb2cbf5633f0fcb3e0fbccb63633f0ff2f3f831fd1bdb2bbfbd3f731f13f0ff862f564fbe3f431fc1bcfc1f52f8b30,0x2312321361320313302303520033603361e151f3e1e0f9c1e051531151661552131030330303e063213251f9dfd13f231e1f881e0fd1401e0515311516615510,0x322131132e0032321312303203113303030303203203]) c l5 n5
 have l6_17:=lSF2 rd6_17 200 rx5 (dH rP 207 71 [0x30303220320323030fd04a0316cbf14311360f14130f3f2fd047060200f14f54213f3f1f57fd048c51f570203101206464356cbbb16262326fd04c52fd04cf3,0x6e02fd04c66b2f40f306f782c0cb2e3f0122f1acb22f752f402f583f762f3022f56cb126232e2022f27f0f6cb23232e1332e562162325b93552365b9c0fd04d,0x5e1b9552f79c0c0516525b9bbfacf40f59f07f77f30b956fd04ef0752215235b9652f07]) c l5 n5
 have l6_18:=lSF2 rd6_18 200 rx5 (dH rP 313 9 [0xfd04ef7a2f01c0be2f7bf4335545435311211312235f4351315f111c202f580f59c0f3161216f0115131521f3164216435465524464533543351143c56446334,0x506224e024f7411cbbbfd0302f5a2e3022f2ef8bfd02cf5a1e231331151e02631b31e031331161121631b3321353036033035203515355353e12533b33036361,0x63663b33e022633b30b9533455b315155335631133b363632633b3033636631133b363622633b311321b336b3663b33e06335b363663b331132633b33b33e26a,29212717875]) c l5 n5
 have l6_19:=lSF2 rd6_19 200 rx5 (dH rP 423 34 [0x11b3211f69b3e1ab3e1ab3b3a3303361e161f3e1e0f6a1e0616311616616636b363663b331122633b33b33e26a6cd36b33e0611a3e0a6366b36363f5b3e0a6e1,0xb36e03636f5bb366b3b362233b2b33e0636a63663cd36b3633a464663634635631133b3636633b3621152521e1f9eb3e1ab3e2a05b224605226b2255b3e344b2,0xb25e1b3e14455b3b355b2b2ae14424b24a44b23b24b24e05545e1445334a44b24b24434435353e1f0955f09335b3a55b345e1b3b35b3e355b3b344b3b3453554,0x33755b33e1455b33377b2b333a55b3b3554145e045e14b3b3443322443322a66b344b3e155b3b3c3b3e03e0aa66a5545e0b355b33345355463b363622633b3e0,0xb2b212b2b215441515e215e2464663b3b3]) c l5 n5
 have l6_20:=lSF2 rd6_20 200 rx5 (dH rP 152 57 [0x13b224f19c3b3f123c3fb952f3d121b363e023b315b364b3b363b31e25114600332232f2421e021e021e052003e12e0313220321303032303030323030320320,0x3304603032303032377b2b333231641306b36633b322121e2511b3a00]) c l5 n5
 have l6_21:=lSF2 rd6_21 200 rx5 (dH rP 81 100 [0x1e02640161452151e25114415465205215e2024852f4f521e021e344151e05e313113b31e05114415e0b363263f5cf5c5f01]) c l5 n5
 have l6:=(LNa (LNa (LNa (LNa l6_0 l6_1) (LNa l6_2 (LNa l6_3 l6_4))) (LNa (LNa l6_5 (LNa l6_6 l6_7)) (LNa l6_8 (LNa l6_9 l6_10)))) (LNa (LNa (LNa l6_11 l6_12) (LNa l6_13 (LNa l6_14 l6_15))) (LNa (LNa l6_16 (LNa l6_17 l6_18)) (LNa l6_19 (LNa l6_20 l6_21)))))
 have n6:1372=rd6.length:=by decide +kernel
 have l7_0:=lSF2 rd7_0 1372 rx6 (dH rP 1794 93 [0x205115205e027525b75452285e0343e25223230232233003522520e1232233220203232232e91e151515151e25151e3515115161e161e1313131313131e7813,0x113131131121101021e2c21212101e7011f14121e00119110010019f167002f2a1012f1b0f00f0000220f2b2207505f22c12527bd05011f5f0e14b7b74f600f0,0xa202005191595e214100511950085f1e151f1b1f001e0f1b11f1b1f2c101f1b0f1f15f44117fd121511750081e18fd12210f9518101e391101e1f4511fd1251e,0x141e2fd126551131e13fd1271e101e0f61f961e5f2d11f621e141e2f63b2b211f2d131e33fd12c11c0c05757f1e5700f45f2d113232f2dc022112250f9750f98,0x2274f6470033f233f65f4632e162f2a2200fd125f6222112f66ba21f4712e2f352232f67fd1372f68221e0f99121e321e1f2bf2c1e3661141431e13f36112e6f,0x9af9b1e12262f1f2200fd126f6322f9c22322f9d2fd034220e150955005b2323205f9700620622050f01522745b200fd13f0553223003227400705b255625622,0x522700fd140f691c057f2d1f981603255117f6aa1e071e0f22f441e0df1e2f9e11f351e1fd0561e4f9c5571451e3f17f2411b9fd14611717e11c1171e27fd121,0x1e041e321e141e4271e3c3f48112b4154f2d1b5f646511f9f0f6b554b24f6ca52122311205232911b53119f5f0f6740fd05844b1fd14b081001b5321f9df17c3,0x2101e3f60fd122101e0d71e2f2311fd1371e0fd14c11fd05a1e1d711fd13ffd140f6a1f2411c01f48310101e581c0101d78f0a131b60011fd1271e0fd12c3f65,0x131d73f68131d731d73b61e0d71f3610c0c003c0c33f6c11c03b603011fd14b3113102101d71e20f951e001e2f461121e1fd05c1e30f69a1fd1461121b401e28,0x31b5fd05d431fd14d130c707227110041140220702112c70e2c722cf705f37cfcf03cf331e133f0b3033f25cf533b23f0b3e1533b111b145cf0301e0991e001,0xe85e01c11121431e4312131213154211315335340311201131e9414112b7114211fd1501e301e541c6121e054540b70b709b76e00605e0252b7fa12b72f6d558,0xe02285545e143535b53311f6e55b23553fa2542245b2fd15545453355114b1334fa1b1400442e1fa3001fd05f10311352251101123223fd150f6db1b1fd155b1,0x11031b2441fd1571211914211fd1580b6248353e25fa43e011224f6f0131313133523243113e0113322309041155640046f0052252f6f42554228646455fc244,0x81e231211211fc21e151fd15c114131bb121331b244113211914bc2b61e65fd15df701131121184300509010e119fd15fb5032323b5b513120b522055fd160c1,0x252fa54330fa603034114b63d72021c70a22a200200411411c7022c700c722caca0500f38cac60ca3cd3f71ca53e0fd15f31e13b23cd3e1533f393fd166435ca,0x303fa60b1400c200223300c20e2c2f39c00220f14311331e23131e23131e351131e1311213131511531135c35b9511b23b9531e151fd1675fa71e231513131e,0x23131b911fa83b9b9331310e0101fd16af72f3a0223fa91310e0fd16e2252521133411432231e34112411afd16710121e60fd061121e521101e2020e08118faa,0x22080da582bd285fa720024b78450fd1700220fab02021e3411fd16a1e131e08113131e331e1f201e6411f721e333131e33fd061135223e02423f3a3e0fd061,0xfd1703e0511221122003e2232f732e032232e23e02e01121fd17412e01e4fd175121121e14411fd16e1e131fab1e1]) c l6 n6
 have l7_1:=lSF2 rd7_1 1372 rx6 (dH rP 1585 90 [0x125112e0561fd1761545fd061133031fd17741811344fa8b140124211221002e1112c4ba21f4a12e0c4226f3bc4c421141e04121e1f751121141c71e3c71e061,0xe221412e5ccf761e122002112cc22622faccccc21e0f371101e3f38141f3b1e5fac15141144f16d4144154549faa44f77c5140416464f78c5f7955dd1f7a4554,0x855005e445455bd25522557f1e5e0fd17000227522005700220062f00626f7762f002262f2a2e6f7bf7c2e166fad6e1f0066552200226101e06e04f78661f2bf,0x2c616e046fab262e06da2e382e200626f792662f1f2e162e01f7a5dd1b7fc25b75f7d0605751045fae4506f5ffa1401e091101e391fd1861fd1871e201e0faf1,0x151e2331e1f453e21331fd186553113fb01133543e3134311fd125313e113fd06331fd187663351131fc313e11413311335381e133fd1263e1113faf6633fd18,0xb03131541315310c2fd18b441f61f96f2511b7f251b7b7f71f20b0ddfb1ddfd18d11ddddf4bddfb244b0b01144fb3fb445c43c43fb533fb1c463134311f62313,0xe0b21131f7e13e06311f051e041c51131e0f4b1e1311316141133ccfb63e014133b23fb731f7f1311cd3fb2cc63f6333113633f800fb33131b2441fd19811331,0xfb4f39f8021122141212e01122002e3fb0fd02522f8121e03131131171e3451e051ba1e0421e12302232b52e0112e03e021132e112e2311220052100150f970,0xe1550e15b25150e140035331531f643e4453353b035ba113f813113e0005353fb83e04011331003303303203e2003e11e1221211220052e45b22e11e031e3311,0xf7b11fc31e1f7e1e14611251fd19b11211fd19c21e0312112100312121f473b51e23b5121fd174612121f4a6f7c11fc31e0fd19d31212e16fd19e112fd19f2e2,0x11fd19c2e13121302e2112e033112e41e0226c414f67fd19c55155155f995e1fd175114554112211225411450012212e11242122c5c5221e12211302e2112e03,0x3112e11e3bb1fd1a03164121316bcf1400112e111225b22e111212e10012212e112421228fb72e11121221e031e131181e1f7f1e1451fd1a11e0f8221e121282,0x4f826cc232e33012fd034212e3332e412e4112e2002e1fd18bf801e401e101e051e141e121e1251c111212131e23121e551e051e201e061e1651122151e23121,0x143131f6e4531100505225200254540220e15005435fb830220622003e653e05353f6b3a3e0fa23e0453e0453e053533541e341e25b611212101e23121e101e0,0x51121e121e201e001e24121e101e3251122113101e13121e721313121e22131f7d11b21e231313131e1b11e0fd15c3131e35113131e131e001e241e131212131,0xe23121e10113121e12101101e5512121b11e231211fae1141e301e001e43121e101e52fd034311221131e23d71121325230303320323e222303e000332233221,0xe131212131e23121e30113121e123e603e02242032322303e000302e11e601121510121e22131e0011c8121e12]) c l6 n6
 have l7_2:=lSF2 rd7_2 1372 rx6 (dH rP 1888 99 [0x50522520025b25b20220e15005b2502206221e001e241e25b8112412131e3311201e101e17121e32181e7311221131e13121fa443131831541e201e4412131,0x3121e22131e00113121e121031e501e051212101e23121e10113121e121031e631212131e23121181e331313131e1b11e0fd15d3131e35113131e1353113131b,0x1f7015313535353535353e55e244594533434535b8454453343445b8343343aa3e34353e24435b63a3a3e25535e2445945334353535353e15b84544533443345,0x522554545e1c15e0b9c15e0b05b954b95e4da5e0b9545522545e0b9b05e0b05e0b90405454454223113112762611b232236612217676676b96b2b965be5be5be,0x22b9e1abbb9e0bebeb9e01155b9e14beb2b25522b9b9beb9b9beb9b9abfb9b91b94b91b9e155b9b94beb9b9303022662762633b232236226766b9b9622311311,0x27b22b211b23223122178b2b9b9b2223003662cb62633cb32236226cb66cbcb6775be5be5be11b7954590e35e0252e10202e10220595440940e152252002e002,0x20e0552e11451141545454115454e06e00605e0252b7f18242b0558e0228d4d444b7454549f4c604064f3c0665252552b024f2645542284880228f4c52020e28,0xf4d0e0528bd58f4e22020e04b7845011b7f26545b00e340775b7c12527bd202404002e102205b05440f1840e1522540220220e044242022405854840e1525220,0x4f1920e02240022458850e15bd2bd285f122002e04011880442020e1522520e1254540220022020020e22202e15252e30202e102203030322020323e22235225,0x20e12533432232e15232e33202e132231e7414112012121101e8201215545e01505133112e152025542245441e15121210e01e2312131212131e231212e15112,0xe31102e131213030322020323e2223522520e12533d032232e15232e33202e1322352523202e25232e2300320e12533bf322320323e222323202e132231e1512,0x1210e01e2312131212131e231212e15112e31102e131215343e25223230232233003522520e1232233220203232232e90e1722720e124f8cf8c4022002202002,0xe22202e14242e30202e1022051153113522520112110322360e25151453131521254452451511232233535e0f495e2453343a53545e0445e0c15e0454115445,0x383545e0bd35535e245334545e04b74255c131135e11151143b3531b351551e201e151212101e23121e0412112005151313152522013012122322104f1904043,0x311fd1af422511531135225201121103223002255f1231135e11151143b3531b351551c70051120e056605780c70722725041e020110e0411402201001c70e2c,0x4705fbac4c40414fd06ab7fd06bf21140114f4fb70424fd06df501e7414112b71e04121e04141e301e541c6121e424114df141e221c61e151e40110a22ac6022,0x4114c60c9005c9b4050e1f1ac9c620202c600f27fd06e04f2efd06fb40401f288220080010e0c6fbb1bf0e1bfa2bf4ac6fbc2bfbf20bf4201080e122110e0411,0x4c60fbdbfbf202116101220e0be0505001f1310440e160e367c4050e01e001160e150be050110e06110e26060e160067cf0]) c l6 n6
 have l7_3:=lSF2 rd7_3 1372 rx6 (dH rP 1428 21 [0x1fd1bb191f8310646fd1bdc7114166067fd0700144114fd0710fd0727f844014f85b79454fd073001e04151e04141e741f1c4151f8611be141e391e40fbe1e00,0x8101141e2be151e201021e42171e2208780228202010f1b00f871bf0e1be0450f510bf70bf001f52104400820202200f2805010404bb0e0f531010f1bbbbb50f,0x3e00be04bbf88bb0e0bb0da101041010e0bf01100be050801140022c20e0bc0e0bc7bcf54bc0fd0750050200218a220228011050be052112004110e0c90c9b48,0x202f37fba115010512f4f114f1afbd606052522919215f85114e122854002456006522524e0542448224114b74e2b744f88f5420020020202e302202020e2c22,0x2a0404f50c24022020020e12e1424220fbe2001fd1c9194f891f5510844f8a14fd0760fd077bd80115151005e301156115600565655c48c4b7151e041e851511,0xbe1e74181012250e080bc0e1101bcbc500be8081014101008bf0e15050618f1b68fbf1bf8665be8458fc0bebfbf011bf4114558bf16151e0be151e4018610116,0x161e361e25006060e060050be0611061101160600610016ca8006050e0be0501180114116022066001106b48021511f561e504511be1e401e10118151e3be411,0x5f0f1e4401141e1441e201e02141f2f121e621c6141c71e1c71e051e6fd0781141df1121411419191e5c6121e1fd079fd0791e524114fc11f8b121e641e14481,0xe22141514334110310c73341010c731332114183321411f3f34f57f301434121fd07af401f584fd07b9121148fd07cfd07d411231331e324114f591f31121e24,0x1e151e341251410141014142114121f5a4f5bf5c141214fd1de1fd1df41421812141c700c70a22a2002211041141120e0c70e0cccc0500fd1e0cccc0414fc404,0xfd07e1e7414112b7114211fd1e31e301e54141211fd1e41c64fd1e5c7114014c611fc5f8d4f8e940c60e040401c60e02200bf0e1c0bfc00e0bff8f0e08f90bf0,0xbb0e0fa0fa00e122bc0bcc00c2fd1ebbcf38fd1e0f41f1a01012fc41141195f8e4f90fd1eb442201107227115042e041140220113c4f00030e05c4fd08025277,0x5fc633c4c43fd0812020311f4a1e00171211210f131e401211011b51e100161fd082112171101e33fd083112011fc6f3b221151403fd1edc703066730f37131,0x10e031e141212191e4c6121e0b51e151e13fd08411f839191b50fd08579115fd086011f751e0fd1bd1e001e2fd1e51141fd1ed1e3011fd1ee1511221151e1312,0x18c619130fd087c331fd1ef13003fd1eec706306f0130102110101e421410121e2014101e1f381031100380f760e21002218cd2200381310e011052522020e04,0x11483421e1f412114fac2]) c l6 n6
 have l7_4:=lSF2 rd7_4 1372 rx6 (dH rP 2048 128 [0x1e141212141e4c6121e0fd0631e151e13fd0881e3a1fd1f011b31f84f861e4f8d1b31e0fd0891e1b151c111c11c151e33fd08a11b3fd1f11e1f851e3f8e1e041,0xe02141e121e2991e001e291e251c11121451e43121102121101e00fbe1e74141fd1f11121421e001e08c6191c6030fd08bc331fd1f21301e24121121041e4012,0x1e0fd08c1e1051fd08d1121701e53fd08e11201e241212101e001101e50121e251122110101e1312101107227025042e0411401203bffd08f030e155bffd0902,0x52770500fd1f333bfbf3da202030e13d0b5030e072270260f872e0f3fd0f5ad002206d0fd0912627706fd1f433d0d03b62020372725bfb8252770e2250f512e0,0xf57bff5bbf02203bffd092030e15fd1f533bfbf3b6202030e1102122fd1f63b510103fd1f75b82724521024114c23102030e172272002f30bff5cbfc20f8f202,0xe31e171211210f521e40121e0fd0931e10b21fd0941121701e33b6112011fd1f32f901fd1f44fd1f52114140e1cb22cb0260f532e0f40cbfd1decb02203cbb5,0x30e06cbfd095262cbb40600fd1f833cbcb3f10202030e1a22a0250f3e2e0f58bbfd1dfbb02200bbfd0970e25bbc1252bbb40500fd1f9b2b2bbbb0f29202002f,0x411fd1f81fd1f94412121214f8831b241f412114142fd1eb14211fd099142f54f1a1311220110401e924114fd1fa10121e00104021e001101e74141fd1fb1121,0x42121101e341212101e001101e50121e25112042110101e2341121e441212191e44121e0fd09a1e151e13b61e3a1fd1fc11b31f89f0f1e4c61b31e0fd09b1e1b,0x151b811c31fd1fd4451e33b611b3fd1fa1f559191fd09c0fd09db49115b601e0f8a1e001e2c61e251b811214e021151e2311201e022002002a11ca4114c00c70,0xe0a70e05c60e1220022a77a0202c00220e0c70e2a7a70e0600ca04404011b3b344c0114b3b314417744a7004e20e045574e21c01a4a0c60fd1fe010100722711,0x5042e04114022010010c4fd1ff0e45c4fd2002527705fd201c4b7c4c40fd20220200101e701e0711271fd2031121401211021101e9012101210121210e011fd2,0x41e001e10012102e17fd20511277fd20611272e100f1321102e11e10fd207120101210e1422420024e1022002202002040e22202e14424242e10042e1042200,0x2c72e1112c4fd1ff221fd20412442e112210022c4226fd208c4c42b9e0bebea11b9c4fd2004b91fd2051b944b9e11b9b91c4b9e02266c4b92114fd20114fd208,0xfd2091412b7140e0be0c0110fd20a0c60c4fd202001fd20710441001fd20b0c40c4c00c422fd209c4c7010122722011c70110e04110022077211200fd20cc722,0xcf706fd20dcfcf0e124772c702c7fd20e00220411c7040e2fd20f706fd2100b9b9abebeb911cf11b94114b9e1ab9b911b9cfb9b9fd20fb9b9c0c066cfb94110f,0x3710c7fd20dfd2111014c70e0c00be011c60fa00cf1104110c0001100fd213cf00fd210cfc00cf00fd211cf141fd20c1e541e1fd2141e04141fd21511214b711,0x4211fd1501e301e541c6121c70a22a200200411411c7022c700c71221caca0600fd216cad701e34112411afd21710121e60fd061121e521101e541e12141fd21,0x8121e041e0f5d1e021fd21a141c71e3c71e061e2c7100221aa2200fd214c71221c72202002c70110e0411011caca0600fd21bcaca0221412c72e7112ccfd21c2,0x1141122002112cc22622fd21dccfd03421e0f371101e3fd21614141fd2081fd20d1e401e1fd21b1fd21d116141122c722cf110e04114c722fd21ec7cf21120e0,0xfd21fc722cfcf66fd220cfe0141fd21f1e5fd2211e04141fd22211214fd223114211fd22411fd2251e1d21e141e141fd226121e12141fd2271211f5d1e021fd2,0x28141c71e3c71e061e222c722ca2fd229c720e0411411c7ca2200fd221c71221caca66fd22afd22bfd22ccae0121e021e321122121121e9212c72e6ccfd21c22,0x1fd22d12441122002112cc22622fd22eccfd03421e12411fd061fd22f1fd230121e6c7fd061121e5211fd2311ec4141fd23211214fd071121e041e0fd2341e1f,0xd0781e141e22fd236121e32121211fd2371e02121e121e021e2212d2c72fd238100fd22a2e1422fd2392e0bf2e1bffd23a221fd23b12442e0bf2e1fd23cbfbf2]) c l6 n6
 have l7_5:=lSF2 rd7_5 1372 rx6 (dH rP 1880 115 [0xc72f101212fd09fbb2e0fd23e2e142bb2e3fd23fbbbb2bb12141212e011c72e4bcf1021142200fd22b2bc22bc2e1fd240bcbc2c7112e4c91124112e00022c9,0x22c92e1fd241c9c924141fd2081fd2201e0d211011fd225114fd22c1fd22e14e21144114e31fd07814e01fd234144fd23cfd23ffd240fd24114e01414141e62e,0x112211221121e3fd2421e14121e121e424114fd2431fd244121e041e0fd2451e041e344fd0761e521e74141fd24711be140101e001e900101e4be4114fd2481,0x101e401e10401e301e9041141df112140101ea0121e424114fd24910121e601e50401e2414e1174e07744a711277241144112a22ab34e0114b355440e0101fd,0x2180e177272fd24a7110f831100f0c11921100220fd24b0141fd20e1e3011f5d1e1fd24c14112112119fd1bd1e4c6121e1fd24dfd24e11fd21a0010100fd24ff,0xd250a2a2082020c61fd2511c600121e20e024aa22c7fd24c0e022c70400c7040e011fd252fd2530600fd25401e0be141fd24a1b91e4b91fd24f141fd20f1e3fd,0x25214161e14121e07121e421fd250414114171e3fd253171e121a1c71fd2551c64fd24d101c6c71fd25411401e0be141fd24b101fd2561c61e041e0fd24e1e04,0x1fd210fd2571e6fd070101141e00211001e121410121e44101e501b9b9abebeb9e2ca11b9411411ab9e0cab9b9fd2521b9b917766b9b9cab92727e1b9772e077,0x2ca11fd01b41141122ca77fd25312217cac0c0cafd01b40c704b30c7a0c61014a04110fd21610c7fd21bfd2591014c70e0c60be0e2d70e01e0d70110e04110ca,0xe010c61ca00fd254caca0e0800fd259ca0e0fd25a1010e0ccfd21c0e0110a2a2ccb420200800224114d70421e0fd25bccd72020101e501e0a1fd25c11214011,0x21101e820121b9e0bebeab9e211cc411411b9b9ccb9b911b92266b9b9ccb921141fd25bfd21dfd25d14210e0be0b40e111011d7011400c6110fd0340ccb4220,0x822fd25dcc1e741e041df1121012121101e820121b3b344b34fd25e5544b34df14e0b34d5b3114b3b34b34e1224e0b3fd25f55b34b3b34e11e5414141df11be1,0x4fd072141e041e94fd2611b91e3be141411fd2621e0b91b91121b91e041e0b91b9fd0a2b9b9fd2631bfb9e1beb94ab9fd264beb9a22b9e0bffd2654b91fd2661,0xb944b9e0bfb9e1bfb9bbb9e0fd2671b91b9fd0a222ab9dfbeb9beb94b9bbb9e3bbb9bb1b914141b9e011b9b9bebeab9e0bcf294114b9b9bcb9e022b9bcb9e1bc,0xb9b911b9abebeb9e0c911b94114b9b9c9b9b9a22b9c9b9e1c9b91e3214e011beb9114b911b91e1fd2681e14141e141e4be4114fd2691fd26a1b91e44114144fd,0x771e3441142141141fd26c1e571f1c21e041e92b4121e04fd26e11241e2b4121e444114e011bd1e32441124277241142114c722c64e17e14e5c77a7b34e1b35,0x54e37f09c774e7c7aaf094fd25e4ef00fd26f44f494e27a7a4ed71714b34e2adf21244b374c14e21414e0112a22a0022002002040e62202e14424244242e2004,0x2002002e14e104220e0220c711a1422a4f322aa241142114e2c6aac6b34e5b34bd4ae14e5c6ac6a4e2fd271ae14ebaf09f09a4e8fd25f4ecbd4e6b3e04f3214b,0x3b344b3114e2b34fd26f44b34e0224e0b355b34e21404174e01122442242024b34e0a224e0b374e0bebe441e24f321a121e441e14451e341e021e3021e421714,0x1ea41e041f321121040121101e62012102202002040e62202e14424244242e200420202e14e104220e0220040e1422420e124e10220022020020e22202e14242,0xe3002002e102201171212101e501e00121101e301e001e0412a1e04717171414411244241144112a22ab347441144114a4b3455441e7a1414b71b31e041e9b3f,0xd2721b31a1f091b31b311fd2321e0fd2471e1b31b31b3a44adf11fd273fd2744114ab3b3af84c1f864114b3e11e1fd275fd2761b3fd27714141]) c l6 n6
 have l7_6:=lSF2 rd7_6 1372 rx6 (dH rP 1993 109 [0x1e0441df1e57121e041e92b4121e2fd2341141e221e0f85141e321e2fd278fd2791e241e021e3021e4b7141e4fd275414c611fd27afd278fd0794010c6101e84,0x141fd27611be14fd073101e0410114c611fd27d11fd2791e1fd0791e1411012121101e74141fd2771121401fbe21e001e6fd272b4121211fd2360010100fd261,0xb4a2a2082020e0c61fd27f1c6001002211221e62411adf101e401e101e121e3fd2371e10411241fd2621121721101401e001e40121e30fd2801120101212101e,0x601212e171124112e3101002101002e11e101210121e84141df112140121e001e920121e3be14101fd2811c611fd2801e301e00121e04042242011411420110e,0x122004004040e2440640010140e0424e0c6fd2822440420210400411422110e040404202022020020fd2380e62202e17fd26327277272e200f8720202e1fd283,0xd0fd284d00fd285220e02200202e27fd26427277272e30020fd2390e6220e0f5120202e1fd286bffd287bf0fd288220e0220fd2890fd23810100fd28a7fd2642,0x724702bf042e04114fd28b01020e0bffd23a0e577bffd265272770bf0e1fd28cbffd28dbfbf0fd28e2020e0fd28f0e17fd290227720e12fd291fd292fd293fd2,0x940fd295220e022020020e322002e17272e302022022002201e97112711201211021101e901210121012121011fd23b1e001e101212e17fd26611277112e200f,0x5221102e11e10fd296120101210e1422420024e1022002202002040e22202e14424242e10042e10422001fd283fd23c4fd2862114fd28c14fd29714121fd2844,0xfd287fd28d14010d700fd285100bf00be04c00fd28800c0bfc00e0c60bffd28e001fd29610440c60e0822fd297bf022020020f100e62202e1cbfd2672cb2b4a2,0xa2e200f532020202202fd298cbfd299cb0f10220e0220022020020fd23e0e62202e1adf2a2b4a2a2e200f3e2020202e00fd29abbfd29bbb0f29220e0220fd23f,0xfd2981fd29a44121f41f4111214fd2991fd29b4f881e221a10121e42101e101101e221e77171fd29c11214012121101e8201212114f4114fd240fd29d1421fd0,0x9914f5401100be0c00e0bb0fa0fa0011400bc0bcc00e0c60bcfd07522fd29dbc4112f1a1fd241fd29f12140110c60be0e0c6200120c62112004110c900b4c9b4,0x2c6200822fd29fc91e02141f2f121e621c6141c71e1c71e061e624114fd2a01f8b121e641e14481e2fd216f91fd2591fd25d14e1fd0794f41f1afd2784fd297f,0x41fd29dfd29f100214e0124201fd2a21141141414141fd2091fd2111e2fd2a31fd2a41e24e2114e311441fd079144fd297f41fd29dfd2a541fd27914e01fc740,0x114e01fd2a71441e324114fd2a81f31121e241e14481e704c70c6d70c70a22a2002211041141e02d70400c700110cccc0600f91ccd70414fd2a204fd07e41410,0x1e841411244b7114211fd1e31e301e641e0441121e42211411be0110011021e041e2fc71e141e5be4114fd2aa1fd2ab1011441141e041e0fd2ac1e144118101e,0x41e0c6d7c6bebeca0fd2adc60110e04114cad7fd20bd71d7c61cad7d7fd257caca008800fd2a3cac6d7ccbebecc0fd2aefa0011011d74114d7fd213c611d7cc,0xd7cccc008800fd2a4ccc611fd2afc6bebec9c6bb0e24114c9e30c60c6880e0fd2a5c91e5441141411befd2b0114011fd2b1fd07e141e041e0fd2a71e1fc71e14,0x1e5be4114fd2b21fd2b3101411fd2ac1e1441181c61e041ea4141fd2b41121404012121101ea21011201014001e624114fd2b510121e701400121e001e84141f,0xd2b611214012121101e5404224200241142110112004004040e04406404001014e0fd2b7df2424404f190404004141400121220221e424114f3210121e401e10,0x401e321e3fd2421e10411241fd2681121b404211001101e4041121e30fc711201e001212101e601212e1a1124112e002242101002101002e11e10fc712010412,0x102202002040e62202e14424244242e200420202e14e104220e022011a1212101e60121101e101e001e54f321b4121e441e144bd1e32]) c l6 n6
 have l7_7:=lSF2 rd7_7 1372 rx6 (dH rP 1230 2 [0x214104e01e2441fd2b81b31e441e14c681e3b3a1c71a14144112aa24114411244224e0b34a441144114a4e0b3445544a1f091b31b311fd2431e0fd2481e1b31b,0x31b3aab3afd26911fd2b9fd2ba4114e1b3afd271f89f12f0f4114b3e11e1c6fd2aa1b3fd2b514141b4fd2b81122110101fd2440a2a2fd26ab4110f551100f311,0x1921100220fd2ab0221e3fd2451141fd2691121411442119f8a1e5411201e1c6fd2ac1e1d449035530115503fd2bb55606060360060655133133fd2bc553e051,0xe03353e0f0b3033f0b3e0fc8c453e0413113e0f0b3e0535c411530b140bf556302203451451141525452b6312b6546554fd2be45c2294182412141b7fd06a508,0xe022845115e005145545545e143535fd2bf3311fd2c055b23553fd2c154211245be445453355114b1334f18b1400442e231b2441f1d121191421142b6248353e,0x25fd2c23e0112e0a2b612143154fd2c3152a29940fd2c428312848039488903c5fd2c54fd2c6302103fd2c743636e9463343fd2c4636e3446464646464155455,0x59fd2c8fd2c9994e05454e26655b04fd2ca4fd2cbfd2cc5522484d4f7722dd11fd2ce403d441130660036363636363c53c53e56e2446f3c4633434636464633,0x4346343343fd2cff923e265656655c56556866f786646466466c56140616c594030306603649282484f79203f7a44f2644545b7fd2ca41404166445fd2d1fd2d,0x254214e0fd2d32288492fd2cbc5fd2d4034fd2d52fd2d614fd2d74232940fd2cffd2d8c5fd2d94bb42134fd2da492fd2db14fd2dc42fd2cc0f92bc2b69412324,0x82038545665485fd2ddfd2de884e084484484e2223c93e0bb1133cd3f5ec95322533fd2e03b114b145c9030c2fd2e100332200c20e0c2fd2e0828224930fd0a4,0x284228fd2e2b7fd2e34fd2e4b7482408030fd06e402808f0bfd2e54fd2e6fd2e74362066202262266d0633fd2c53223622626f27fbf626fd2e36fd2e562285e7,0x35535bf533fd2c63b9535e3f2efc05b95fd2e45fd2e65b958230f28506c21fd2c751101b7fd2e75250fd2e88133183223e1fd2e93e141fd2ea31133cd3fd2ebb,0xfbf302383bf223e2fd2ec3e1bf341fd2ed33113e1620322628323e222362262d0fbb6f4d26fd2e933d0fd2ec32232e16232e332fd2ee2e13223353303e10e023,0xe0031303133225e135535c35b9533b23b95335535bffbc5f4eb9533bf3b95335353e5b933fd2ef3b9b93e25bf03563fd2f05303458bf1f1d4300fd2ee4fd2efb,20]) c l6 n6
 have l7_8:=lSF2 rd7_8 1372 rx6 (dH rP 1386 81 [0x20fd2eafd2ed52020b630fd2f130b4b6002233b60fd2e111b745b7540e3445252e10202e102205f8c5411f8c40e152252002e00220e0442e1505055115e222,0x5256260056225e1665655255115e0005e0245252545224549fd2bc1150105191199fd2e86161606054545fd2f2c1252fd2f3bd5541148fd2f4fd2f5840248228,0x5115e31419051914958585151e661615fd2f6114fd2f7511454541e181fd2f814141525011886006582bd285fd2f92fd2fa824204554e11e2fd2fb544f8c112f,0xd2ea34fd2f42522fd2fc6554f302fd2fd252c2fd2f5215fd2fe1fd2ff9fd2bb4e1b7b79fd2e260605252552b024402582281b74242fd30060606060608424286,0x4e460065225440b7528228b0b0b7b7bcb7fd3014fd302b74242fd30382f93b7fd3054bb4b7fd306224bf242fd307bcfd075282425050115e045e02252562056,0x622556525e245e00505e12a52545252285445454450405449446565606054545252554e18fd308fd3098244082245e64454054954458585e165656565656554,0x5454545454ed8445250606052522fd30a240424e0552fd308522465542425f5c2fd3094e36006522524b020b752822855f25fc84e2b7b7f5efd2eb6060445252,0xb0b04e1fc9fd30c40258228132fd30d4206fd30e431360600611531063e1600606cdcd28248433061e00fd0711f8cfd30f4e0fd2fb0fd0a51bc30fd0a62fd310,0x4228f0bfd3114fd312fd3134fd2ed340fd0a7fc92422fd314fd315f0bfd31644fd317bf2fd31824fd2e00fd0a8fd30c22fd07531342820fd0a99fd3190fd0aa8,0x11fd2ff4fd31a10fd07620e050505fd2c805505225200265650220e42205e145005e02a525b754522855a55b458bb0e2229fd2c902290e2fd31bfd31c0e3bb50,0x5fd31dc1252b4bd050fd31e0fd31f00fd3200e0fca04b7b74da0da20205005e3bb40e0595950da08950506fd322060fd3236060e25fd324bb5bbfd3255bb5bb5,0x8fd326fd327fd328fd3298da00fca880081154540b70b729b76e00605e0252b7fd32a2b72fd32b558e02242904e055640e046fd32c52252fd32d4255422866,0x55fd32e4480fd2ca5b0fd31e0b7fd32e5b75fd32f5b4fcb8054045fd3314508fd31ffd32a4002280fa0808fd2cb0080da0080fd3200e8c2f8f0c20e122c20c2f,0xd2cc00c20fca00fcb0402244220e1525220204b784022011585484330e15252201fd3322102202202254850e152252002e0022011842231611fd2ce511ddf7b0,0x16b76fd30e5454542263b510103622611611fd333322360f7c0e26226210f13126b76fd3340220e2676334223003622660322364460e16226260402022031141,0x4154545460016126341613522511625114322366fad66fd1bb6c566fd028c566c51154b1c5f835454]) c l6 n6
 have l7_9:=lSF2 rd7_9 1372 rx6 (dH rP 1666 67 [0xe0121263b51013522521026114312360e26cd220e1145114154545e0050121545545531315212215251123223fcc435535e245e0b854553fd2bf35443a535e7,0x44545454545454454a5154fd2c04544545445e515445e045e614451454545454544550225e042014210e4522554540220e0220e152255054540220e252252504,0x254540220e238535535535e045e0b854553fd2c13544544545e84454545454fcc44b2be4e10e04410141440e0121253b51010355b625232102511432235e100,0x5bf220e15c30014511fd33615454522100221300322622660633432230e1622626040264640220104b7fd3374e0151e245fd3381e15fd33941fd2d1511fd3371,0x5b75fd33945531135e111551b1154fd2d23b3535e61f84f861b35b75fd30f5b35fd0295514411451fd3384b74bb1bb1441bcbcfcb0300322622660633fd2d432,0x230e16226260f87026fd3016fd3110220522522300350533fd2d5322352520e1250f51025fd3025fd3120220811fd2d7511fd2d618b78fd3135454223113b222,0xb211811fd33a32230e18227210f52128b78fd33b0220e0433422300342244032234e10e142242404020220223003622660633fd2d83020263fd2f10e16226260,0xf53026f936fd3150220e0220e15225505b25fd2d90220e25225250f3e025fd3055fd3160220141554451fd2da1b7fd31722c20e022605410bfc201fd2dc511fd,0x2db1545454484408012148431315252212401213221fd2c243154040545454004844314e0338004e681448148004fd33c40e0420142102244330e14224e20220,0x21f56220e060e1a22a2002e0120e0100fd2feb7b7fd319022031003fd33db5152522011004115322300200224300121231135223210231133123003322303322,0x3003622660633432230e162262604026464022080018123113522511425114322388fd1c98b78e05531135e111551b1154fd2dd3b3535e61f89f0f1b35b75fd3,0x1a5b358551154b1fd2def5554540205e1752505e127525b7545228755758115b75b70b70b704b76e00605e0252b7fd33e2b72f6d558e0228440b7045560464f3,0xc064645252552f6f24fd33f455422848088002008fd34050fd34102202208f4d00fd3420202528bd58fd34322020e04b784509d49f16b7b75b75b79fd340fd34,0x4d4fd345d40d40fd34606d46fcdfd348d4fd34955f25cffd34afd34b55880055bd25522557f1e5fd3415e475fd3440022752200570e162f0062f2a2262f00626,0xfd3452e2fd34cfd34d2e166f3c6e1fd34e6655220022006e0f2bf2c6e046fd3426c76e0fcdfd34826f4d2e062e382e00062f1f2262626fd34926221b7fd33f5b,0x75f6ffd34a5f25060575f6d54f5ffd33e45cffd34b06055005fd2bc5d45e0656655665d455606060955606055069d4440d40b705b7b75fd34ffd350d4fd3510d,0x4fd352066fd353d455fc8c4fd354fd35555885e275e127525b7545520258fd35656655750205e275205e024525b75452285e06655b9b956e0466f3c52252f006,0x255622855115e0b755050505fd3575e005085e0fd3582525bdb7fd3592524658225]) c l6 n6
 have l7_10:=lSF2 rd7_10 1372 rx6 (dH rP 1191 40 [0x5050545e000552252fd0715256522855fd35b400606fd34f60f4d562bd265fd35c20026b76450e020505fd350050200522520025b75450e150050e2606fd3510,0xe0520e1662502fd3576220050e0606fd353060e02566228602250e3fd3545fc8b7fd35b6565575c4fd3556556fd359420505e275e0225256265656225e165665,0x5b9b95115e0b7246e00605e0252b7fd35d242b0558e022849442b75455606066c145252554fd35e2b024fd35f455422848e1a225055606066b9b952b958f4e25,0xb95b92a24a84a8455a855f4e5e4b95bd225e0b9b05fd35e5e0b95b94b7fd35f545b0f1c5bd5b0544fd35d4bd5b7fd360525bd55bd565bd52fd3614bd55bf5650,0x2208bd505025e075e0225256265656225e0225622575e67550505075575805505665005fd362005e04505055fd36305e125ac15520545520258fd364a455455b,0xd11b7fd361525bd60605b75b75b79252b72b7245582285e0005e02a525b75228115b7aab75bd5e1bd5244fd3604600652252fd07242554228fd362455225a505,0x55fd366055f4e2a525b754580bd228a88600652252a824a845e3c0c0a85e445e5fd3675595e045b755b355ac15e0bd5e08fd368aa2252525a5e02025225225a,0x55b45bdfd0720aa5b754f1ca5bd5fd0ab455bd4aa5fd36a545bdfd36b75fd36c85bd508bd50505e045e2225256260056225e166565525e245e00505e12452525,0x45224455454e052508855606066528bd58fd36d2442fd2fa28fd36e842045544114e0b7fd36f66b74e0558e0fd2e88e0f4c226868fd370668844fd3718b78551,0xf26b01b74554fd372411fd2f42fd36e522fd2fafd371546554fd373fd374fd2f5c21fd3755fd37614b7b7fd377554e0b7e044b71b74e3b704b74b7fd378b78e0,0x28228f4cb7fd379f21fd37ab7fd37b4280805e0c05c06055bd1b7fd37c2b72fd37d606e00606065511646655b7655680056656655fd37e6500b706866116b766,0xb76600b76b70606e0116b76652252b7620b75062286e0b7b76b76e1060606882828604b7fd37f242b05525e02524b7fd380fd381fd382fd0abfd384fd385b754,0x5e34545e1fd3865e2fd387fd3885e0fd3895e08fd38a5f212b752f2154b05e5fd38b5525b7bd581154522b74b04fd3825525b75e025e1450505e1254455205b7,0x5252285ab75a5aa5e0252b7fd38c2b72fd38d552]) c l6 n6
 have l7_11:=lSF2 rd7_11 1372 rx6 (dH rP 1287 22 [0x11b7fd38ef18b0b74211f26b75b75b70066fd041fd041aa5b7fd38f5b72b72b7f18b7fd390fd391b70052e08841144fd392b7b7405454e26655b7b7fd393fd39,0x48800aa242b722114f1852b74b7fd06db7fd395f21fd396b7fd3972b72fd39882fd399b7fd39af21fd390bb2fd39bb7fd39c22b7fd39db7fd39e2b72fd39ffd3,0x91bc2fd3a028e02424fd3a1fd3a2fd3a384455446655fd3a48fd3a58e0fd3a68822b7fd3a7885885665885fd3a8fd3a98520b7088118b7fd042882b72fd378fd,0x3aafd3a28582b788c68fd378082488606052522da8da28088fd3a00b725b78e0b7fd3adb788b72b788680e086f0d582bd285fd3ae2da428b788118b750505511,0x5e0b75e0225256205606225565665525e445e00505e32a525b75252285a5a5b75fd04e5a585e599df5b7959958585e16565656565655a5a5b75fd04e5a58ab7a,0xfd3af8aa88aa88c68e0fd3b052505560606652522fd30a24fd3b180b728b7855b7b74b744b74fd36fb74b7fd3b0446644b71b7455482afd39241156b04fd3af4,0xf1851142afd3082fd3b1522fd30a655fd0abfd3b2fd3b32afd309fd3a3562a49fd3b49fd2c99fd3b55b75b79f4cfd3b6fd3b76655f5ec9fd3b8fd3b9fd3bafd3,0xbb5522889f4c0fd3bc28422848e090fd3bdd4fd3be4fd3bf402808fd3c04fd3c1fd3c2fd34ffd3c3fd3c4fd3c5fd3c6fcefd3c8fd3c9fd3cafd3cbfd3ccfd3cd,0xfd3cefd2ebbf44fd3cffd3d0fd3d1fd3d2fd3d3002b788fd3d422fd3d5fcfb7b7fd3d79988fd3445c05455065bd5fd0adfd3452fd3d824fd3d9406d44fd35160,0x606606644b74d4d45454fd3b6fd3c15454d44550fd3da04fd3db44d4f3c5540084d448d4b7056fd346fd3526d446606606652252f0062500462286e246e2d46d,0x46d4646d46d4fd346fd3ddd4406644fd37746464fd3b7fd3c26464664fd3defd3df4fd3e04664fd3e14fd3e24fd3e36e6fd3e46fd3e56d4646fd3e66fd3e76e1,0x4e06fd377646fd3bc6fd3bd6464646464644fd3e8fd3df4fd3e9fd3eafd3ebfd3ec4fd3ed4fd3ee5656e14646fce6655fd3ef604050680460b7b75fcdb7606e0,0x5656655fd3f06556866fd3486e046b76fd3c866d460d40606d49fd34ffd353fd3c9606066066fd3f19282484fd349fd3ca064062b024fd3f2425e025255065e0,0x25005e02452525452245e04545445a45e395e04545fd3cd5e1fd3f35e065e0fd3f4fd3f55e04bd525e08fd3f654245245b045e34554545e04545fd3ce5622b04,0x6525255fd3f792fd3f824fd3f94062554b74fd3dafd3de4e02f2654b0f2610fd3df2141b7b7440fd3e8fd3fa40144fd372fd34afd35444b7b7545b7fd3b8fd3,0xcf0fd3db0fd3e006644aa5fd3fbfd3fc5fd3fd2424e0fd3fefd3fffd400fd40122885454fd34bfd35544f184fd3b9fd3d066554f2604052480404044242422fd,0xaefd3bad4fd4020fd3e94fd4032fd40424fd405428fd3d1940fd3eafd406d4fd4074fc92fd3fe422fd4084fd409fd40a2fd40b24fd40c4fd3bb0fd3ebfd30c2,0xfd3ff2fd40d94fd3d24282480fd3ec4484604064fd40e0524bd54fd40f22da4da2404e18fd3d49fd3d30fd3e14284489b7fd3d52588fd3e24e00828448860065,0x2252da825204e28fd40d44]) c l6 n6
 have l7_12:=lSF2 rd7_12 1372 rx6 (dH rP 1641 6 [0x884484545488446655fd4114fd4124e000254224489fd3d30fd3ed88b7b74fd413fd375b780fd3ee48585665885fd414fd41588fd4164488448b78e0fd3e3442,0xe00e050505fd3b405505225200265650220e42205e1a50505e12a525b7545228a55b458115b75b70b70b724b76e00605e0252b7fd4172b72fd32b558e0228442,0xb70455604064fd4180665252552fd32d24fd419455422848fd31eb7fd4195b75fd32dfd3b85f5e5b4fd41a805fd32b54fd31ffd41745c9fd3b908220080da80f,0xd32080da808fd3ba0e6c2fd41b0c2fd295002200c20fcac20c2fd3bbfd41a0405854840e35252204fd33220e02202202258850e1582bd285fd41c2002e002201,0x188225c05c0066bd580e08fd3c350e05c08758fd41dc00e380f4d8b78fd41e50e2206052252002686402206006606fd3c46220200260600220e1668c6228fd3c,0x56262628fd41f68fd42022fd42128fd42288fd4238fd4246e12062262862686862286226f27fbffbb6fd370fd3796fd3befd3c662282e16262e3fd4252fd4262,0xe18228fce6b7680646fd42786fd42868fd3c80667650e1660e06fd3c90e45060e26006860e050e256060226fd3ca0e26086228bf228fd3cb82828c08788fd41f,0xc0882b424b488b4f4e4fd42984882565b4850225005e024525b75452285e2a5e2a5b95b45b45b958b48bd8c6b9b98fd3cc5b95b9658fd41d68fd420566b9fd42,0xab98fd42b88fd42c8fd42d5e8a5b95fd42e5fd42f5b9585e1f2efc0fbc5fd37a5fd3bf5b958656565656565b9fd430b9fd431b9e18b9b98fd3cd0fd43256fd43,0x305fd434580845fd43585454fd3ce5645bf220fd421b4fd42a048205fd3cf8fd2eb0fd4257fd430fd436b4fd0730fd437b7fd4388b74fd4398bffd3d04fd43a4,0x80fd4264fd431fd43b4f28022fd371fd3d152020fd42200fd43c00b4fd42b002028fd4370e0fd43d0fd41b520280228fd3d20e12005208e02820fcf80b7fd423,0xfd429fd42c88411b7b7fd3c0b75b7250b7060605252b7fd43b2b7248e222582b7fd3d7fd41efd4244fd42d485025600652252fd0734244522844fd37b4fd4384,0x485e445e1f4955257c15520545520258fd43f5445e50220020025b75450e266506e00060e022002276020260220e4670e15e445e1050505b35755b3505505665,0x55005bd50e05775c054bd5fd44005c0c05bd5080fd34c0116b76fd3d95b75fd3d80e962625b7fd4412527bd2020202022022002200fd34d0e162260f1306b76,0xfd4420220022020e120e322002e16fd44326272e20202e102205fd37d54406fd37c640e152252002e00220e26262202002206fd444640e162260400220e26226,0x200202200220200202202e95656606e00522560e1220e060660e026e026020022606066060060e26e111646060522524620b75062285e1115e0205e024520250,0x52245e0411545f00b7fd3ef0e2200b70405b7c12527bd06040e12002205656606e005225260fd4450020e06006585811880200582bd285fd44620020200600b7,0xe04406e1fd34e6e0fd1bbb766fd42766f3c06065225246250046228d466d45e645e025e0f4905e2665e02752500252285b375b35f830545f00fd37efd3f00e2,0x200525206b7020e122080885858020e152522020e0200860660e026e0220e022660606606060060e660060fd44702260e0606fd3f12260f4d0e1522520026864,139490]) c l6 n6
 have l7_13:=lSF2 rd7_13 1372 rx6 (dH rP 1938 49 [0x80118858580e758fd4482528bd0020202e10220405854840e352522020e02202202211b7fd3f2545b00e3405b7575b7c125272e00202e102205b05440fd37f40,0xe152252002e00220e2552e15545e045e5fd44955c15e045b755b355b355225e0b3fd44ab3b35e24545e00505252254455205b7525228fd44bfd44c5e445e3f49,0x57fd44d550054550e058fd44e5e04545545745e845e2225256220056225e26565656565655b3b35e545e105e3afd44f557fd4505455afd45155afd452545455,0x45a45e3f4955fd3674e05fd380fd38654fd3f35a5fd4325e16565656565655fd449454f49545454f495fd45344fd454747a7a4a4fd4555e30545445115e4455a,0x45eafd44d55fd44f5e3705455afd45655afd45754545545a47a44545afd387fd3f4656560605b3454b3fd0405ac1252b3e0554f1c747a7a402282285e3f1c55c,0x15445ac15fd381fd38854fd3f55a5fd4335e16565656565655c1454fd040545454f1c5fd45844f1c74ae14a4fd459545e575c15474505055fd45005e12255202,0x5afd45a245245040e252255fd38254022020202e2002002e100220e42205252e202205e445e005055fd45b05525ac15520225bdbd5445e545e005055fd45105e,0x125afd4565520225abd54245245a40e152250405fd384540220e0220020020e22202e15252e3002002e102205e4455a5045e1fd44e55fd4525e4afd45755afd4,0x5a54545455a45858bd84488585860065bd2285f122a82e004556565b3bd54bdbd5b348aa84a4bd58585e3bd55fd3684e05fd385fd38a54fd3f6655654bd45fd4,0x5c8a8a4abd45e1656565655fd44a454bd54544fd45da45e3f125e0b35b75e045e045e3fd4535b3fd45855225e0b3e00fd454f1c020fd45d4a544fd44ba7a4e0b,0x70a077a72a72022a202ab344b3a227bdb3b344a7b04fd44c44a44040224224470404074e0244242024b344b32450fd455fd45900bd45e44455fd43555fd45e,0x5005522524525254522454fd45f45e1115e2225256205206225e1654e0545afd38b460605e02525544224082245e2005e0f122a52e054115e14484585460605,0x252552a2404224455fd45fa00a72442e040022114b044a22744a74a2200442e1b04e02247225e205fd3f72250fd4600e255f4e252520025b7540220e25b40011,0xb7fd3f95b75fd4610e15b75bd5b7f12252bd0420202e10220405fd46254fd38c40e352525520202202202201107227112241140220e2525220142101104b7540,0x220e262260406fd38e640220022020020e22202e16262e30202e1022011b74e00040b74040b7fd463002e11b74b7fd464b014f2625565660116e00522520020e,0x120e0220e260e0f1c0722f1cf1caa7575e645e00505e3257c15525022522855755b3fd04057575b35711b7fd3fb5b75fd464b3b36565fd465f1cab377bdb3b7b,0x3b7fd466b7fd467fd468b3e1fd469b3b3b75e5f84f86df5b7fd38f5fd3fafd3fc5b35fd4365e16565656565655ac15b3fd0405b7575b35ab3b7b3fd466b3e1fd,0x46ab3b3b711b7fd3fd44b7b0447e0b7c1c0c07c07c02424e0b472e1b422b712fd4664002b71b74e20e644b740e1fd390fd3febbfc90fd4371fd0730e1aafd467,0xb40040f1c2e140e0fd46b0e0fd46c0f190e2fd46d4020240fd46e00fd391fd3ffbcfd30cfd41a0e277fd46872e100fd46a4fd46c022fd469b4fd46c0fd46b020,0x2088088585880e45252208f1920e72e002288058450e1582bd285c18022801188002e10e14224404e1022040fd46f0e2522524040254e0022040e140e0404fd4,0x6304b71b742e34e15b74f182060e1565660606e005225200220e4220060060e25e445e00505e12452e0505224455454585440840e1522540f1922402e0404fd4,0x70200405858e10e4528bd58fd4712042020e02e00e1404202]) c l6 n6
 have l7_14:=lSF2 rd7_14 1372 rx6 (dH rP 1600 52 [0x24fd47220e162260f8706fd3956fd4020220022020020e22202e16262e30202e1022052250e2f5105fd3965fd40302200202e25252e30020e222020202e10220,0x118b78fd4055b75fd4040e57272525220202020e02202200220e282270f5208b78fd4730220022020020e22202e17272e302022020202205fd39854404fd3978,0x40e152252002e00220e24242202002204fd474840e182270400220e24224200202200220200202202e90e162260f5306fd3996fd40602020fd43c022020020e2,0x2202e16262e30202022020220e252250f3e05fd39a5fd4070220022020020e22202e15252e30202e10220405fd47554fd39b40e15252204f1920e04002202202,0x254b750e152252002e0022011b7fd409002e10e17227bf0fd374fd39dfd3b3fd40ac20fd29520200fd4760fd4770e2fd4785fd479272bd52bf04024b7b74c202,0x20e1fd46d0e211b7fd40c5b75fd40b0e3775b7fd47a2527bd2e00202e10220405fd39f54fd39e40e352524420420e02420220220224e3886060525224e02808,0xb72582285665605225200220e1220606066060060e05e2005e02452e05052245e045e1455454fd47b40042240fd3a4fd411545da0e64b405fd47cc1252b4bd0,0xfd46c04040e32e10220488484e10804e1fd47d40e34840048008844fd36b4fd3a1fd3a584fd4124e08fd47eda8008fd44004040fd4470fd47f0fd4800e24e1fd,0x481fd4824fd4834fd48480044fd46c0040e1880080404f194884840e14242e040022400420202e20202e10e182274fd3a28402200220e32204242e20220480e2,0x1184e200110022402240fd0af40e2a22af56022fd376b7b7fd3d30220e3fd485fd486052522020e04b7850220e122020020e1fd4870e32202e1a2a2a2a2e3002,0x2002002e1fd3d3b7b7fd3760220e02200224044220e1522520024b7540220e662260406fd3a7640220022020020e22202e16262e30202e102208e2fd1c9b78,0xe060065225248252048224565660116e005225200200200220e16008e2c0c088bdf122b482e04411884e024225bdbd0bde058856556bde0b3fd4888b3e088118,0x8bd88b3b7b35e645e00505e32a52502255225bdbd5bd5bd5bd5bd55bdbd55bd5e5f89f0ff325b7fd3a85fd413fd4145b3585e16565656565655a5b35b75bd5bd,0xbd58fd45cb3b7b3fd472b3e18b3b38b4fd4880822f550545dafd3a9fd4150e1525208b70e0220e0220221e621510121e2213101e1df1e2a15151e2b3131e0b31,0xe621510121e2213101211f321e2c315151e2b3131e0b3441e0441e101e241151e221431544115212143154142115f2f551513e01315252114115322312153154,0x15211513f141e351515151e05151e15151e15121131311c21e2441101e0fd4891151e641e2fd48a1fd48b1e3fd05f11fd07919fd48cfd48d901012911911fd48,0xefd48f5544fd490fd49144fd4922fd49320fd18650311c05419fd187625146291311060306c091603110306730192118faf62623219524525112525219542114,0x1e0fd4941e0fd2f2fd2f61e0df1e2fd48e1e241451e4fd4951a1]) c l6 n6
 have l7_15:=lSF2 rd7_15 1372 rx6 (dH rP 945 89 [0x1441c1141e2fd2f3fd2f71e041e2fd48f1e241e4c31215231125219211c352521982fd4901fd4964fd497a2fd2be14fd2f4291fd4981a2fd4994b624121198fd,0x2f52fd491a291311282a232819c6fd492fd495c32141e093fd2f82fd493a21e13121316154599514059131315fd49ac12524433443341143221511515e01e351,0x51e03151e151e131e021515121151511c2511531135c35c3511434453b61e151fc15fd2f91e231513131e2313141143aa33131f8bfd2fa5151313152521e1334,0x11432231fd49b122518fd49c341251fd49d325441fd05f1fd05f331e1331fd48afd48b414411fd0b031b24fd49e1141fd49ffd0b1fd07d1133531e03fd48c553,0x53e1fd4a0fd48d910021bbbb223fd4a1fd4a23fd4a3fd4a4fd4a533fd4a63fd4a7311fd07b34fd4a71321331fd490883e24313fd4a63e6c2332e0fd07d3554c2,0xfd4a95fd07b223fd4ab1fd4ac1c2fd4adc23302fd491c2c2bcc2fd4a0fd4a7c2e0515112115156fb02331213e016611fd0631e201e161e131e366151212151e1,0x1e03121e461212161e03121e0fc31e061e1311661e03121331631213310b551015165412115150f14c21e551212161e23121e361e06611c2fd18b1e401e1511,0x51e251c11121e02151e23121a22fd49c5121516152fd49d5121551512152115151e65b611212151e23121e151155215115a2215115165141e301e221514121e2,0x2131e0fd2fb113141e651515151e03151e15151e1312113131131e001e3f8c1131e251212151e23121e231213161e181e001e531e3511221151e001e03121303,0x3e162262fd496626d03223f3f663363352523e00032fd497525bf3223e0f575533533211515c21e3b21212181e03121e181e1318fd4aefd4af165545fd4b01f,0xd4b1fd4b21e62151b6121e22131fd2fc112e01655fd4b3c2512fd4b41fd4b54622fd4b06fd4b416fd4b6fd4b7]) c l6 n6
 have l7_16:=lSF2 rd7_16 1372 rx6 (dH rP 820 38 [0x3e000362262fd498626cb3223e0f406633633fd4aefd4b765121515fd4b8522fd4b15fd4b56545e000552252fd499525bb522f0755f5855b25e0fd02c5422fd4,0xb2fd4b34fd4b6fd4b81c2fd4b751fd4b92a2fd4ab1e001e55b8112412151e23121e1fd2fd1e0fd4a9fd4ac1e045c221145fd07cc22fd4b92512c25121516154f,0xd4afc21e201e32151fd4ba121e22131e0fd2ff113144112151e15161511251e651515151e03151e15151e13155112151512151e151453e093e2535232232fd4b,0xb3e0223300131231135223114233013123223c4fd30063e06321304fd4bbc4b143011003cf3b2be41fd4bc110119211fd4bd030030303caf140cc83301213131,0x523223283fd4be312132112828b1423023cc12fd4bef140116cfb13cf6c413b14fd4bbc4b142bb8c9fd4bf3c92fd4bf23bcfd0b243b1fd4c04fd4c13b1422fd4,0xc2bb8bf23fd4c2bf4f94b1fd4c44fd4c5b142bc324f94bfb1fd4c64fd4c7b1422b63124bbfd4c8b1fd4c944b134fd0b22b62bc3221223c91453e093e25352322,0x32f943e0223e2d0fd30163e0d03636232232fd4c63e0223535232bffd30253e0bf3e2232fd4c73e0223300131231135223214233013123123bffd30383e0bf33,0xfd4cafd4cb21b2cbfd4cc3fd4cd223fd4cecbf9363e0cb3e2636232232fd4c83fd4ce3e02233fd4cffd048fd4d01fd4d1121b2fd4cfbefd4d2b2fd4d322b2bbf,0xd3055b25b2bbb260605e02522b22fd4c955f0722b21fd4cefd4d42fd4ccfd4d0fd4d2412e0431b2f4312fd4cdfd4d1fd4d3bb1fd4d4bbfd306fd49ebb0121313,0x152522bb13fd4cbfd4d40121322112bc2fd0b3fd0752bcfd0b312bc2bcfd307fd49fbc0fd0b30121bc3131bcbc5252212401213221fd4cab6231213154152113,0x49621b14b11130603060fd4d6fd4d730303030]) c l6 n6
 have l7_17:=lSF2 rd7_17 1372 rx6 (dH rP 832 70 [0x242862324982b1fd4d84fd4d9fd2c3b14fd3082fd4dab1fd4db4b629213493fd3092123282321e1515151f59591e2315131313131e231315c35c351143453411,0x43aa331315f3159951f3105919b111313152521e133211032234fd30a44515131315fd4dcc1252443e1012132211414114122a153fd4d60101435411412fd4d7,0x21512a12143155212141214514121514122a141215133143e2632262fd4d8323e0223f5a633633225353e12fd4d9323e0223f5b533533fd4dd4315fd4defd4df,0xfd4e0fd4e141322fd4df16fd4e2fd4e3363e22262fd4da323e0223fd1de633633fd4e3121fd4e035fd4e4522fd4e16545e000552252fd4db525b2522f07fd1df,0x5e1b2fd4de2245fd4e2fd4e41fd4e314fd4e524152a142152fd4e52512fd4ddf71fd4e6fd4e7fd4e8fd4e9f5efd4eafd049fd4ecf5efd0b4b7b74e1b0b04e1fd,0x4eefd4effd4f0fd4f1fd4f245fd4f32fd4f424fd4f5fb1c421fd4f6403f2541130cf0304fd4f5fd18dc461fd4f64dd3f25411cf63ddb74c5c5151c5f4b10136f,0x714ca0fd4f7fd4f8303030fd4f9304fd0b52828fd4fa4fb2cc203fd4fb324fd0b64412414fd4fcbf2fd4eeddfd4fd4fd4febcbcfd4ff423bbfc92fd0b54fd500,0xddfd5014fd502b6242134fd503fb3bbbbfc9bbfd0b0fd4efbbfd50411bbfd505fd506bbbbfd507bebebb4fd5083fd50934bb4134fd50a4fd50bbcfd5024fd0b5,0xbfbcfd30c2fd4f0fd502fd50c2b6bc141fd50dbebefd50ebf44fd502bbfb4bcbcfd30cbcfd0b1bcfd4f1fd4f2bcbcfd4f9fd4fbbcbc3fd50ffd5103f5e4bb123,0x2c92fd50c32bf4fd4fc8fd4f3ddfd5114fd5124bcfd5082fd4ff4fd5133bb2fd0b54fd514ddfd5154fd50fc9fd513234fd5034fd0b5bc13bc2fd4f4fd5092fd5,0x16f5e4bb2c98fd5103fd51612fd0b544fd517fd5181fd2d6118b744fd519fd51afd51b1fd4ba1fd2db104cd3e0cd3311313cd3fd4e6cc53cd3e0533fd51cfd51,0xdfd4e7fd049433cdfd51e43433bcbbe0fd4e8fd4e9bbe0fd049bbe09223fd520fd5213fd522fd523bbe033fd5243fd5253fd5261fd5271bb34fd5251fd0b44bb,0x1bcfd4ea3bf3cd3e0fd4eebf83e24313fd5243e3bf33bc33fd4ef22bc3cdfd528443bc]) c l6 n6
 have l7_18:=lSF2 rd7_18 1372 rx6 (dH rP 1031 23 [0xfd0b44bbfd4f123fd52abcfd52bbb33bcfd07ebce0fd4f0fd4f2bcbcc2c2f39fd51cfd525fd2e0bcbcc4fd52d32fd52e1fd52ffd530032c43fb5dd32130fd52d,0x1c4fd30d6363e11dd03fd5311ddfd52efd532dd522524114fd52f10165322366132fd52dc4203fd533fd5343e11451513e0f0b0e0c43f0052252fd4f5c42553,0x223550331fd52e2fd5351fd52f12031fd5333fd535461e201e0b512161fd4f6121e021311f7e1e0fd30e1e1311fd535fd536151fd53711212fd53042034fd534,0x31fd538120319d0befd53a14031213e01cb12313103fd5322033cbfd5361031310303231213e01031fd53b1303193d0befd53c144f05033d0fd53d2fd53e0338,0x40330b5fd4f70101fd53f91cbfd0b7be41e0fd54021190b5fd4f820303310f140f14fd4f90f3921103810183522528fd54124115112383fb683cc88fd53d8e0f,0xd5420b518121cd10b51fd54312fb719d01e3b5fd4fa1e021e0f7f1e081e1311fd53e8151fd5441182cd03311fd5422fd0b80f14fd4fb2f801e2b11e0fd0891d1,0x151fd3371b31e0b3131e0fd5451fd30f1e131e0514114031013031931132113032330323121331f33110312132331bffd54623fd547fd54803bffd549fd54a1f,0xd54bfd54c223e0bffd3102130fd546018383e11fd54d03fd54eb515252bfbf2421fd54ffd54a4fd54b10185321313032fd546bf223fd550fd551bffd552fd553,0xfd5543e11451513e0bf0e0bf3fd08f52252fd4fcbf2553223551fd5471203231fd5503fd0bbfd555d01c51031313003e00312fd548d0223d0fd5513d0fd556fd,0x557fd55830d003d0b503e162262fd4fdd02663223d0fd3116363e066be032fd549bf223bffd5523fd555fd556fd559fd55a5252553e0bf0e0bf3fd0922fd4feb,0xf2553223e0bffd3125353e0103fd54a2233031fd54b12231fd55331fd557f74fd55941e201e0fd093121b21fd4ff121e02131e0fd3131e1315121032fd54c422,0x34fd5543c5fd5584fd55a2331030fd0bc2fd55bfd0bdfd55cfd55d03fd54f2fd55efd55f0231fd560fd561fd562bbfd5630121bbfd314fd5643b51fd56510352,0x252bb3151143221fd55bfd563fd504221fd566fd567fd568bbfd569fd56afd0b81013300331330fd55ffd5052cb22fd560fd566cb1fd56ccbfd56dfd56efd56f,0x3e0cb0e0cb3b562262fd500cb2663223e0cbfd3156363e066fd55cfd56ffd5700cbfd5062121fd561fd5671fd571fd048c510fd097fd5072bb22fd562fd568bb,0xfd56cfd571befd572fd573b2b26bb0e0bb6fd09752252fd501bb255f0722f07b2b2bbfd3165b25b2fd528bb5510fd0befd50222fd563fd0b8fd56f23103fd50a,0x2e0fd5694fd56dc5fd57241]) c l6 n6
 have l7_19:=lSF2 rd7_19 1372 rx6 (dH rP 1139 6 [0x4fd50b21fd56a1fd56e1fd573f431e451e1fd503121e1fd317311bcfd0b42bc22bcfd52a2bc11fd0b40031135225241241151223fd198bcbcfd318bcfd0b1fd0,0xb4bce02fd0b42bc10fd0bffd50d22fd075bc10130331fd55d2b6fd2e00fd0c0fd50c2fd55e2303231812031cd3140fd0c11fd2d612fd5172191fd57511281910,0xfd0c2fd51821e2b11e0fd09b1c3151fd5191b31e0b3131e0fd5761fd31a1e131e0514e01140fd09cfd51a01fd4ba109110fd0c31fd2db12fd51b219502130503,0x5f0130ccc20021015cd3e0131525233004115531020335535cc03b14203e1033033003e103e10330e33320c20e0c20e0fd4a0fd51c00c302250546554e09190,0xbb31b240fd57741011412bb0fd5783321439493cdfd579443323326f10206fd57a33fd57b223e0232262f10323e5f1063362233fd57b300505005c8880b955b9,0x5f295654f07f07fd57c5e8f295b95b25fd5795f0755f2955fd51e5b955f07fd57c52f11f112f1142fd57ac8c34c0bb3320c2c202fd57b0fd57cc0503c03c00c0,0x30543006010306f0130fd57d06f106fd31bfd3226cbf10f102e0fd4a1fd520220e06fd57efd57f262fd580fd58133fd5823fd5833fd58433fd585f103f102fd5,0x832fd586336b500262262cbf106fd31c26fd4a233cbfd521322332262b5323e22232e16232e332fd5872fd58822fd58623223f10bbfd58a510bb60306f0130e1,0xf10b50050fd323010e11fd4a3fd522005fd58bfd58cc05c0fd58d7050e1c511c5fd09f0d70e0161313131641bb9fd58e01c51c56131641025a652bb5bbbbfd58,0xfb45f295fd31dfd3245bbf29df5b9b9fd4a4fd523b9b96fd57efd57f565fd58bfd58cbbbb455fd590f07fd591f07fd592b2b2fd593f29f07f29b9fd591b9f070,0xfd594f29c320bb5a655bbe2f29c1bbbbf11bbf11b4fd325f11bebb42e0fd4a5bb22f01fd580fd581c0f01c0fd58d7f11f11c0c3c0c34fd596fd5974bb442c02b,0xe54bb0fd598655fd5995fd59a0b654b244bb9141451bb3154141fd31e19bb31b24fd59bbb4141141b609bb31490b6fd31f0fd5870fd05844b140e180fd320002,0x2fd4a6fd524003fd582fd58830e0fd590c00e0fd59cfd2e100330e2bb400c20fca0022fd4a7fd5250fd583fd58600fd591c00c2fd326094fd526fd584c5fd592,0x41fd59d44fd32710bb31fd59e0b2fd596fd59fbbfd577fd59d141bb0094fd3281fd52731b2fd5971fd5a012bb0fd5a1bbfd5a2310bbfd3294fd585c5fd59344f,0xd5a0419142114922fd5a3231449340fd5a4323353434420403fd577fd5a31c20bc5545e143535fd5a53311fd5a655b23553b654211245b2fd5a745453355114b,0x1334fd32ab1400442e1fd5a8001fd05f12311352251101123223fd1e3fd32bb1b1fd5a7b111231b24414121191421142bc3e4636363fd5783fd5a43e3463363e,2086313]) c l6 n6
 have l7_20:=lSF2 rd7_20 1372 rx6 (dH rP 1494 26 [0x42bc0fd5a933c2363636363c53c53e56e2446fd32c46334346364646334346343343fd5aafd5ab3e24fd32d2131313152324343e31133123e153e05c53e11013,0x364663cd3e11013432233124fd32e53e053fd5ac3343e00fd5aa3241233cdfd5ad443231449340fd5ab32bc2233b53e0503e30e0331103e30303130221003322,0x33b5131303e1225203131133221302233b5131033226203231131130e033122103e303e3223e22262032330e022330223303e0003311301312136fd1e4633413,0x1332252c53231133211cd3e0fd58e03c53fd5aeb1c545301bcc2f14550100221005bb220035b51310055c12525005bb002032511432210022005500b2550e05b,0xc113001214554553e013152122fd5995251123520251fd5af4fd5b0fd5b13e253354335b83fd598373e0fd5a53e0433453353e0543e0fd5b24a3fd5993afd5a6,0x45330220e152252002545450e05411330e1fd5af44b2b2fd5b34004fd5b034bf03fd5b434fd5b50fd5b1c2bc0fd5b21bcc2bc22020e010022144223131525220,0x130e1411432213e122322620323e30033022330211331135223234231131123fc5fd32ffd5b3335311335353fd59b3b3331b1133fd5ac11f8d53313313fd5b61,0xfd5b7fcbc2bcfd5b6c01121210322330311003e013022100332233b51310332252032311332113030404010fd0b3012144fd331443113522521b120112322144,0x220022004e00e04401104308bffd5b7434c2bc223e222620323e50033022330220e1522520025b25fd5ad5022005fd528022500bbc23202fd5b80fd5b9c00e0c,0x2fa00c20e12200fd4adfd52bfd5ba0fd5bb00fd5bcc00e0bb0c201100be0c00e0114220e1bc0bcc000fd5bdbc1c2bcfd5bec04c2bc223e222620323e50033022,0x330101e131e2511221101e131211b3131e5511ab311b31e151101e231e3511221101e2231211b3131e5445118b311b31e151e10fd3321e101e251c1112141101,0xe3231213003522520e1253393223322020323e22232e15232e33202e132235343e25223230232233003522520e1232233220203232232e932323232e63232300,0x3522520e12533fd0c4322020323e12e152322320e2522520e1259590220022020020e22202e15252e30202e10220b3b33b3b334ab333b31b11b3e0f81b3e0fd0,0x25fd025b3a3b33b3e022b3ab3b334353e24435b63a3a3e25535e2445fd43f45334353535353e15b84544533443343c84375b143b3e03fd0c535b33b33e0fd0c6,0x3e143322b33b333b3b333b333113e053e25b803223e00e13e203e153343e063e053376363603e2b33e300636303e0735a6363343e0603e0b33e3fd0c63e0633a,0x3e000636303e0a37737603070a]) c l6 n6
 have l7_21:=lSF2 rd7_21 1372 rx6 (dH rP 2312 6 [0x14110e340e040b240e735533fb80e030e353340e134030303e20303003003e20030e03030e430337e0343e0b20113b33e17331b23173e000b23b23033434e0c0,0x4404040334e074404040b3e1044077a7044040e0430e033130311330e03e2fd4403c03c0543c03c00b65411b51e001e061212101e23121e0b51e101001612121,0x1e23121e331e531101e5611261fd5bf112142110211011312131211b51e003121210301e23012106121210e01e231212e16fd5c011272e21102e131213e1634,0x3622323023223340300322020323223622620e1232232e94d4322dd11fd5c140331611fd5c1511dd30633fd533533c4572263b51010362261102611fd52f3223,0x63b50e1362262002633fd5c232230e1675311633453c43633fd534633422300362262002322363fd5c333003622620023223511dd533c4575c4115c4c45432fd,0x52d2c4fd5c4fd5c5033010633fd5c4533fd52d03e8623253fd5c6232372320232022322332233b50e03622620e12633fd5c7322332202003023e2022302e16fd,0x5c823272e23202e13223533c400633fd5c53e152232302e03223e2623223203223633fd5c33003622620e123223e26223230232233220203232232eb52527530,0x30552752533b232235b21b753e0d43e2535232232fd4bb3e0223e2445353e10d403fd5c9b5052252fd4f5c425532235522003e02023e0033b53e027235fd5ca2,0x323e35e345e0305035b503e12752e03520253fd5cb5b32332b35b2735353e252732e03223153532233710533fd5cc3e3b2353fd5cd232372323032e132235fd,0x5cec4530035225332232230e177232322003853e32522023223e022338353e327235fd5cf2032e0331003323230113e500633fd535623263fd5d03323202e132,0x23223b503003220e13e202230622620e12633fd5d132232e16fd5d223272e23202e132233003522520e1253343223322020323e22232e15232e33202e1322330,0x30322020323e2223622620e12633432232e16232e33202e132236113311362231102e0322330e0633410313e363fd5d32323423203223313fd5bf53fd5c6136b,0x363633fd5d0363511331b1133fd5d33e1631b3313e02633b31fd52f12031fd5c23fd5d146313fd5c063fd5c8136b363633fd5d236361133fd5d33e1631b33133,0x22633b330e0633fd53603e411623263fd5d43323202230223223226e016176bebe316036b51337667112762e03620263fd5d56b3622b24b36441fd19b11b1151,0x5151fd2035fd4411e0b111fd537315131b13b8131b13fd5d01e23fd5d4131b15a5b351b11b273b3b853b8b31b11b1fd5d63b3b33313161163113622611223223,0xfd19c0e010010e17b1fd5d6772121332230e031610331313e02623320232211221e361212161e03121e0fc31e061e1311661e501e0b512161fd4f6121e021311,0xfd19d1e0fd3341e1311fd5d1fd5d7161fd5d8113b50e03622620e12633fd5d7322332202003023e2002e16fd5d9232b42e232020220232236e0161616176e031,0x6036b5131317667112762e03620263fd5da676b32112b273b363b271fd19e11b11616161fd2066fd4431e0b111fd5d8316131b13fd5db131b13fd5d21e23fd5d,0x9131b16a6b3b2773b3fd5dc63fd5ddb31b11b1fd5d63b3b333131211b221132e1b27b12e11fd19f1171217e01e23121217371e23b4121721172e1312130e0316,0x10331313e0262332023221e0221fd5300314fd5c3311431132e2006334113e163fd5de232340332232234363e324236fd5df203233220e032232323463003e32,0x4236fd5e0203233033003522520e1253393223322020323e22232e15232e33202e132233030322020323e2223622620e12633d032232e16232e33202e1322352,0x523202e25232e2300320e12533fd53a322320323e222323202e132236343e26223230232233003622620e1232233220203232232e966515176e03e0160361766,0x756b121236b322b36245166101223223b273e663453fd5cb336a63e0635353e0fd5d53e043a336b3313fd08953fd5cd136b363e063511331b1133fd5de3e1631,11743539]) c l6 n6
 have l7_22:=lSF2 rd7_22 1372 rx6 (dH rP 1542 124 [0x30e031510331313e025220133130221223221315130e03113322520112211330322303e00322313fd09b53fd5cf136b363e063511331b1133fd5df3e1631b331,0x336360550e33360010433001e15151010e01e2310131313131e231310e1511b2300301103003313137223e322003630434330103e25e130030e1533b23003300,0x30e3533fd53c300330303e503303003e255266066466556776332233226b333b3630113e3003fd53e63fd5e13e002e53e26353e164335b8353e5f096363e0a33,0x6b331153e0635113113e2b3636311b33e20e231153e0635113113e2b3636311b33e163121461541421151e15121210e01e2012101212101e201212e15112e311,0x2e101210060fd44551513e013104065fd5e2c125244330433011032215151e251fd2495fd4461e2315131135c35b3511434453b63131e2313141143b3b33313,0x10051513fd5e31310e0b152521133011032231251032505656106e00522520020e0220e0603653103e022520323e0223e32523653003320323e0223e25656006,0x522520020e0220e0601e2991e001e291e4051c11121451e231215121516154211515c255a6266066466a655332233226b333b36771c5551c52750b53232520b,0x57fd5e420e030e1522520e125b75c50220022020020e22202e15252e30202e10220033252250051513fd5e5131005fd5e6c1252fd5e743e10121322160550e33,0x360e1413003300aa2200c50e0220060e04043303034003ba010e03003032373e1223e00330033ba31303e40332c520e23302772200f140e451510031310e1521,0x5201221103223566560522520020e0220601066060060e2c571c0176131566560522520020e022060e066303640060e43e26353e06353c53a3e464663cd3e264,0x51153113521320022110122300331e021410121e421014101e30110566560522520020e0220601066060060e230e03151030331303313e625220212311330321,0x336353e022520323e022330100303e522536353320323e02230330e13e74343e022420323223313130e1303e0fd1a00e051510c800c503c51310e15252201301,0x213221566560522520020e022060e160060e25115311352252012211012230e31e421410121e02101e201e04101e101c501010fd44731640e1522520e1259590,0x220022020020e22202e15252e30202e102201e15151010e01e2310131313131e231310e1511b2300301103003313164b3303030330e14b30a030303030e1]) c l6 n6
 have l7_23:=lSF2 rd7_23 1372 rx6 (dH rP 2015 73 [0x3151b363e06353b33b3311311363b33313313b304fd5e80e030030e030030e11fd1a111b11515151fd25c5fd4481e0b111fd544315131b13b8131b13fd5e11e2,0x3fd0c6131b15a5b3511b23b3b853b8b31b11b1fd5e93b3b333131e033112e1f820e6ab1fd5e9ab42e1511531135225110112322300113322005131313153c123,0x234330331212232210034113343e022032e0122665151a6e031603613386655865b123212862611235126346b3b36b2a8a3e06353e063538383e2131332236a6,0x836b330e051310331313352322320312122321131153e06353b33b331131136b3663b3331133b33833031e130e1311223220251153113522521020112312380e,0x422344238334303e30e1311332e0331153e06353b33b331131136b3663b333113633b31e751e051df1121101e32121101e020121145114545451451145454544,0x62b024fd5ea425510b2fd5ea545b00e3405b25b25b2c1252b22e00202e102205b25400b240e152252002e00220e2552e10050e25b2505225200265650220e21,0xb75454e06e00605e0252b2fd5eb242b0558b2822b2e14e054549fd5ec604064fd5ed0665252552b042554228fd5ee44822008fd5ec52020e28fd5ef0528bd58b,0x8220024b2b245010b2fd5ee545b00e340b2b25b2c1252b2bd2024042e102205b0450e1522540220220e0fd5eb40044242022005854840e152522020224002245,0x8b250e15bd2bd2b25b82002e04010b280442023313351133b353553353e153533b30e1522520e1254540220022020020e22202e15252e30202e1022030303220,0x20323e2223522520e12533432232e15232e33202e132230e1522520e1254540220e0220020020e22202e15252e3002002e1022032323232e632323003522520e,0x125334322020323e12e1523223201e15121210e01e2312131212131e231212e15112e31102e131213003522520e1253393223322020323e22232e15232e33202,0xe132233030322020323e2223522520e12533d032232e15232e33202e1322352523202e25232e2300320e12533bf322320323e222323202e132231e15121210e0,0x1e2312131212131e231212e15112e31102e131215343e25223230232233003522520e1232233220203232232e9afd5f0b3b3bbbbb3e0afd5f1553b3fd0c63b3e,0x22b3b3ab3fd5f2b3b33b3e244b2b21155005b2b25b82e1b20b2b40e5b2b20030405e34525547545545e1454fd5f05e562565e4b35e265656565656554b35e66,0x56565656565e0b85b8554fd25e5fd449454545454e15b2545b3fd5f15b8b34b2b24b3e14b24b25566ab3fd0c7b3e12455b3e154546565445b3b3fd5f25b3e34b,0x24b2544565565afd5f3a5b8b3aab34b2b245e3b85b8554fd25f5fd44a454545e1656565654e05b2544b2b24b2b2b3b34433b2e014e2b3b2e022b2b24e2b3d142,0x4b24b34b3e04e3b3b34e1b3b34400515100313100445fd5f4c125240020230121022432215151b2b4003131005b2241b2520122110322300b2b2002255005b2b,0x25b80022b20e13405e0fd5f5545533452554b43345e14252246554242545542c225457fd44d515144745b3545ab10104e1b36e016155474e171014480085e10e,0x754540eb54540efc05115140085b161160a804114554844545483b3454e05b346565cd48aa84e1544554e05b865568a8a4e15e6445fd44e45445445b85e045b8,0x454454546565656544fd5f64e11414744114b207404b2440e04cdfd5f6b24b24b24e2b244]) c l6 n6
 have l7_24:=lSF2 rd7_24 1372 rx6 (dH rP 2232 48 [0x5e33523205256220056225e245e035b853545656565656565543343b243e25353e053535353e855345353535353e15475515155373535413155c55a5b3551525,0xb3533211553b6252035335535b35335335323e1553b3535353e5553535545afd44f54545a545ab8434e1a554e03343aa33535a45e04e175fd5f7b334e15e047,0x334e03a735457fd450445b3b854e1b3474433656535354a4454545454b343354e05b3b8454e03e0a4ae17a7a4e23435e4b85545656565656565e3445fd451454,0x454454545b845445445445445b84e0fd5f84e0ae14e13e64353344335b83a373e34a3453a4343453e0aa3e7535353535353e243534435b83a3a3e15e2445fd45,0x2453345b8454453344334b240334a4433474b24afd5f844b24b24e2b244553535e0655656335e2f095753343a53455445e03735e1c55af095e3f0955b85e14fd,0xc8533433553fd5f955afd5fa35e13537a5e1455fd5fb575e3b3b353353343a533553e4a535535b33e05533553e553e053e4553f095353453b835f093e0f0937,0x3e45535e2b8b35b3fd5fc5334e1353535353e554fd26f5fd45345334345343343b3b33e84fd4545334b244353b8334343343e043ec44335fd5fd3435343e3473,0x4b243e143e1fd5fe33b53e143453fd5ff3773a343453b83b3b33e073e0fd6003e043373e1ab5535afd601aa5454b3e15ab8454a47373e04343773553574e075f,0xd0c9b35b84b34453343347af14a77fd5b2ab3e13773e34353344335b83a3e3aab3b33e173e24a3453fd0c933434b2443433533434733a3ea4353344335b83fd6,0x2373e14fd455b244343e3545afd4565454e0a460605b3545ab8252424424b3554a4e0aa4a002e0a22a4ae03a3a545afd457545435355a545ab8434e0554e033,0x44a41fd2c0455454b3e2afd0ca445b35b3fd4585533554e02334afd60371217fd459145e345e105055fd5f705e12752e05520258fd60454245245743aa354e1a,0x5fd6043553b334e15e04a334e1ae0545afd45a44a45b3b854e1a440e1522520e1259540220022020020e22202e15252e30202e102203535353535353e55e2445,0xfd45b4533434535b8454453343445b6343343aa3e2544560065422a5b82aa2e004554a4454543e0535b34233254e03e0a4ae143434e2a4e0040b24fd5f80b24e,0x2a42e04ab24b2224e0b244220e15225200254545022005402250e54e15454330e542425b2b825244202044042202200220e2422420e12fd6054b240220e0220,0x20020e22202e1b2fd6062b22b42e10042e102204e10e142240400220e2422420e120220e02200200202202e9a404b24a44b24fd5f6443e14a4b2b24b24e31e1,0x515151f325f121e2315131313131e231315c35b3511434453b641143b3b333131aa51513ab5131a0b3b35a252a0b3b333a3a32114a342a23b3a22ae154543afd,0x607535afd0cbb3b35ab8454a4334343aa5a4e0a5fd0cc3553b354b3445334334c2c2f14ab3ae2b3b33223223e14a3453fd0cc334343e1b2422533434a33a3345,0x3535458a3e05535e2a5a533445543e6a365336a63e063538383e1836a34353e14e03a3a3e25535e24fd2715fd45c45334353535353e15b8c35c3fd6085334433,0x4aa3a3ae254543afd609535afd0cbaa5ab8454a4334334b6af09ae0b3a3a3a54a45afd60a4aa3535b35b84b3445334334b3b33e54fd45d53343e3b244353b833,0x43443e043e644335fd60b3e2435343e14a34b243343b3535331335113353353e153533b3afd5f5b3e1bfbfb3e0afd5fc3b33b3fd60cab3e222b3b3ab355b31b1,0x1b344b3e133b21b2b3b2e1fd60d44b3b344b2b222b2b244b34e0b3b344b3b34e224b24b34e30330220345b2be1fd6054aa441b2b1b213311b2b3b2b27b2b3fd6,0x6b2e04e1b3b24400204b2c35151e045e0315035fd5fd133112752e03520253fd60b54211245b245e145e0305035fd5ff03e12752e03520253b65b32332b3577,0x306036b50336e176e0332762e03620263b66b32332b36b27]) c l6 n6
 have l7_25:=lSF2 rd7_25 1372 rx6 (dH rP 1991 125 [0x775151f74f74fd5b4a3e01703ab5177b3b352701322332b3b324257e147101223a202a3b218177bebe31b203b2fd6001331127b22e03b2202b23b6b2b32112b3,0xb2446e1a6e0306036b503e12a62e03620263fd6076b32332b36b2a775115a3b51a103a12a2052a322114a342a23aaf43f43ab4b3b3b4ab3b3ae1515177fd5b5a,0x313177a5b12b321245241123a22a34b3e17e1bebe1b20b2133112e1b2202b2b2b3b222b24b3b2440fd602fd603022500b654b241141e1991e001e291e251c111,0x21451e23121251215161542115152c20e1522520e1254540220022020020e22202e15252e30202e102203030322020323e2223622620e12633432232e1642324,0x2e23202e132234a515131315ac1252403e10121322135353e252732e0322315353223373e2636362732e03223763632233736363e262a32e03223a63632233a3,0x70e1522520e1259590220022020020e22202e15252e30202e102203030322020323e2223622620e12633d032232e16fd60c23272e23202e132231e1b2121210e,0x1e2312131212131e231212e1b2b111272e21102e131214e10e1422420020220e2422420e120220e02200200202202e9511531135225110112322300aa113322,0x51513131445b2c11524404040121223221b2c30051513e013100b2b2fd60db2b233152b24332020010022122322151153113c35b6242321020e01212322344,0xe34e100402e341120011204112e31010021102101002e11e50121e201210121022020020e62202e142424242e30020020202e14e1022002201e34141fd60e11,0x214110121e001e720121e424114fd60f10121e4004101e22522520e120e1545402202e10020205252e30202002002e10e22200220e2622620e12646402200220,0x20020e22202e16262e30202e1022011004454540e340445b7fd61025244202404002e1022054450e15424285fd6112002e040104404420213e40063344363fd6,0x12232342323032e13223e34363324236fd6132032e0330e0332323003522520e1253343223322020323e22232e15232e33202e132233030322020323e2223622,0x620e12633432232e16232e33202e1322352523202e25232e2300320e125334322320323e222323202e132234343e24223230232233003422420e123223322020,0x3232232e9514fd60e54fd61014b344314b134fd61215a54e0b3211443b343b3114335115311352251e140020e0121223223010440fd46314e131310e24404242,0x20012104300302201fd614b3e1441b3b1b31b2b22211b3b1fd615b3b34411b2b21142e200fd6144b140e17b1fd61527277040220fd0cd44fd6160e1722720020,0x220e2422420e1202200220200202202e9411431134e211030031e14141e231013131e23131411430033131514fd60f54fd61114b344314b134fd61315c354e01,0x1443b343b311400515144313152520420110110221100322342021e351515151e23151e15151131211414141e32141e23121e1fd338113112113131135121516,0x154211515c21e4d1151fd337151e2b3131e0fd6171fd3391131e04141141013031fd61831132113233114211454543022033453b21d1511d15fd6174fd46544a,0x1431b32b2d11fd619b3d1141511531135d14511443b3434fd466b34e1b341b3133b34fd467312b2fd61afd61b1fd61cb3fd61d1411fd08ab31fd61efd4682]) c l6 n6
 have l7_26:=lSF2 rd7_26 1372 rx6 (dH rP 1606 31 [0x31b113b23b33e011b3b3342243e0fd272fd46931513fd0ce31313e0d153fd6193e1fd61db33fd61c3313b13311331e0511331135343b3343311311b3b33b333b,0x33b331e051e251e1fd0891e1b1515151e2315155311311545b3551b1154d13b3535115fd1f055fd54554fd61f53115331135353113e2f0953115353e15b33e1a,0xfd61fb3b3515133553b3fd620131b3b1b3e025353e0b3e14b3b2b2414155311531133b33a3b33113e0aa33b3b333533a3e013fd08a53fd6211b3b33b3313b133,0xfd62213e0a3c153b83b333b3331b1133fd6233e1b33e0b3b351513b3fd624131b3b15b3c1b35ab3fd0cfb33b33e04141b3b35b31fd6251b35fd08a31135a4533,0x4114b3e1fd5b6b3e1a3b3b33311531133b3353b33113e0b3b33e1b334fd46a315131313d1533fd61db33e01e03315113e01b1133fd62653434343e0114b33432,0x3431133c32b223b23b4b431fd62713b43131332423b4331372211221e02131b244141fd0d00123022034020511bf533bf5710533fd6283e37353fd6212323723,0x2303e02e13223e400633d0b2363fd622232372323032e13223b2353b82323700533bf3e32323032e1322311433232e0120043343e143fd6232323403e1223511,0x3311335b82324321023301212312300303e17322032200633cb3e3b2363fd6242323b4232303302e133fd62923203005b25bb0e3b2b25b2c125244202b20b22e,0x10220e0441144fd61b421042e3fd46b3fd61cb41211008030fd62930e022330211b60fd46cb24fd61d440120040f19515131315fd62ac125244043e101212232,0x21e501eb4141fd6251121421e001e120121fd46efd61e7112e0005151fd5b70e0313100775252e1120e1100221223221e2b2121210e01e2312131212131e2312,0x12e1b2112e31102e131210063343e34363fd626232342323032e13223003431513131325233032023313221122132110034113b23322032e012e01105fd6185f,0xd627005151313152521e13321103223221e341212101e23121e0fd08c1e00151212101e23121e001e4fd08c1212121e02121e021e121e321510121e22131e201,0xe0331e5517121e22131e02151e401e0fd62c1127115fd62d10121e23101e22511531135225112232231001b14004421212200315134313132522023221e0221e,0x25121210e01e2312131212131e231212e15112e31102e13121e25121210e01e2312131212131e231212e15112e31102e13121224e10e14224400220e0442402e,0x5214655424134530210e0304b334b3445c3544b34454453553e0443b3434fd470b3443b33b341120230fd62e44302005e135535c35b3533434453b6355354,0xfd2825fd47145334345335353e543343b3b33e2008030fd62f30b4b600404223320b6040221025bf515bfbf55fd6305bf0030035225332232230077232322303,0xe06d0d066226332232230077232322]) c l6 n6
 have l7_27:=lSF2 rd7_27 1372 rx6 (dH rP 2435 123 [0x5252775bfbf53003e02232230e123232281183113b222b21122322300330e0b277212100226cbcb630036226332230202fd62e3fd62f0e1aa23230303225bbbb,0x50e15225b20220220e2aa2b220e02e100aa2e11e1220022fd63141024e002e10e144042e1511531135c34511443b3434fd472b344b34e01b31b3481212101e93,0x11201511221101e63d71121e03030303082272002e0833d0832020362622020833d083b620238272525230032002e0833bf832020330302020833bf83b620231,0xe181212101e5311201e2b211221101e23b611212e1811231127112e310100211321102e11e53b61201e230120131213220203230303e22232e182727232e3002,0x23202e1833d03b6220332233202e282727232e303230303e222320020023202e1833bf3b6220332231e57112711210211021101e93121312131212131e6312,0x12e181127112e31010021102e11e13b6120131213e1422323024343322332202032303032232e14242e3002002e13422034923c5fd632034fd6332bf11fd6344,0x2322522521023113511c53123522520023003533fd55032230030032262262002633fd6323223303062262002633fd5513223223003200282274334322330032,0x28227833bf322352252230032002533fd6333223525230032002533fd5523223811fd634511bf833fd553533bf223113b222b22102811fd54b312330038227,0x2002833fd6353223005311433453bf3833fd554433422300382272002322383fd6363300382272002322343fd637fd63803fd639fd63a2fd5462bffd63bfd63c,0x23522520e123003533fd63732232e132025232e302323202e13e20220332233003622620e12633fd6383223322020323e22232e16232e33202e13223300320e1,0x28227833fd6393223203232203e22232e23202e17232e232235225300320e12533fd63a32233202e25232e30323e222323202e1322310833fd63b533fd5463e5,0x72325232232023203322322332233003822720e12833fd63d3223322020323e22232e17232e33202202023223533bf00833fd63c3e152232302e03223e272322,0x3203223833fd6363003822720e123223e27223230232233220203232232e903e003003e222520323e2223225252753030552752533fd63e32231b753e093e253,0x5232232f943e0223e044335353e10fd63f03fd640fd64105252552fd4fc2bf55322320e1230038227833fd0bb3b6220320232e232022022032203e2022037232,0xe232235252e232025232e30e123003533fd5553223202323202e13e20220332238121210e01e631212e131127112e311321102e11e1301201312151135223210,0x2311322312300833c5723223203e422383c53722323023e2223822720e12300332232e13202e30232e13022033030203232203e222320e128227833d032232e2,0x3202e17232e232233220303020323e22236262e26232e30e12633fd556322323202e13223e600833fd557633d0b2232623223202320223223322330303220203,0x23e2223b222b220e12833fd64232232e1b2232e33202e13223e663d0362232302e0322300833fd558723223203223e303032202032322383fd64337223230232,0x23822720e1232232e900833f74833be303e7232023200372327232e032233223300320e128227833f743b62203203232203e2022032e23202202207232e23223,0x4343e2230242233223300320e12422432232032322032232e9b2232523200833fd559533bf3e5232023202232233223b22b223202e2b2232e2300320e12833fd,0x644322320323e222323202e132235232723253bf3e22302e0322300833fd55a3e123203223723282723202e683fd6453e223023223300320e123223203232232,0xe181133113b22232102e03123008334303e37232232003e1223031fd54b12231fd63531fd642f74fd64441e3b21212181e03121e181e131e301e0fd093121b21,0xfd4ff121e02131e0fd33b1e131f741b218177b2f7431b203b2fd6461331127b22e03b2202b23b6b2b32112b3b2b2703fd54c2314fd6363c5fd6434fd645]) c l6 n6
 have l7_28:=lSF2 rd7_28 1372 rx6 (dH rP 1506 113 [0x3e444330e03e0224203232230303e1003722720e1220e12fd4ae33fd55c322023030220323e1220202e2723220023023023200202002002202202e202020e172,0x2720e12fd4affd4cafd4ddfd55d022020020e12e17272202002023020022022020232e23003822a833fd55e322332203e2223a232e23223231b2fd647fd6481b,0xb1210fd64932112bbfd64ac5fd64b44fd64c22300362262032633fd64a32230e16fd56622001010e02252252001511c50221005fd5672200220e1522520025b2,0x5fd64b022022005fd56822002a2ae0220e120024fd647fd4de40220e0fd4b3bb22005bb11fd6484bb5fd5691bb15bb51fd64cfd56a231b244141215121fd64d1,0xfd64e44122300362262032cb33fd64d32230e1fd4b4cb22001e621510121e2210101e02e00e152252002bbb2b2fd64e02202200fd4b5bb220e3622620e126b26,0xfd56c0220022020020e22202e16262e302020220202202cb2cb20202e2a2a2e10e120e12fd4b6cbfd4e2cb022020020e222020202022020220e06cb6cbfd4ccf,0xd56d3030e0626220230e0303223223223cb363e22262032e03223003fd56e3e00302e00020020202e2002020e2722720e12fd4b7fd4cefd4e3fd56f022020020,0xe12e172722020e03cb63e5262202330223e02233cb363e32b4236fd64f2032e0330033033032320e222020020e2220522520e125fd4cf5fd57102202e15252e3,0x202e10220202027272e27272e10e120020e222020e12fd4b8fd048fd4e4fd048022020202e102201010e25151fd4d0c552522010e022022122005bb5bbfd4d2,0xfd5720e15252e1020e2220220225bbb250e152252002e00220e0b2fd573220022005bb5f070e15252202022b20022b25bbb250e15b22b42b25b82002e0b20e1b,0x2b22022aa2fd4debebefd6500e12002e00220aa00f43f430e12251245465545115311352252012211012230033225121516154b3b351513b3fd64f131b3b1b3a,0x5b3b845c3b3d8b33b33e04141b3b300515131315fd651b8252b442013e0011232212e011245465542e1512151615fd65021151f41142fd5bd14211fd0991421e,0x201eb7171fd654112142121101e020121211fd6552bcf102e41142200fd6572bc2e0fd658bcbc2e2b9bebeab9bcf29b911b9e04114b9b922bcb9e0bcb9e42114,0xf4114fd658fd5bd1421fd099141e724114fd65a10121e001e2011041e021fd65b511bc5bc5bc575bc11fd65c45bc5bc191fd65c211bc2bc22bc1149fd65b420f,0xd65dbc22bcfd0b810fd65efd65f5bc5fd0b40e3775fd660fd661252772e00202e10220e05fd0b35bcfd662fd6630e352527720202e1022022fd4b94c21fd65ef,0xd6622bc2fd0b3fd0752fd4e512a2fd0b42bc4fd65ffd6630fd664fd50d22fd075fd0b8fd66542e111515c21fd660b31fd66525b31fd6541b35fd66131135ab35,0x33b311fd665b3e1fd5beb3e1a3b3b331e1515151fd29c5fd47a1e2315131313131e231315a5b3511b23b3b853b8b311b13b3b333131241145]) c l6 n6
 have l7_29:=lSF2 rd7_29 1372 rx6 (dH rP 1060 42 [0x2415452c22115152c25b31fd65a1b35fd0d231135c345334114b3e1b6b3e1a3b3b331e15121210e01e2312131212131e231212e15112e31102e1312130303220,0x20323e2223622620e12633432232e16232e33202e13223802130830640051513e013152523321108310203fd47d4e0b3b34fd47b545465655fd5f4544fd62ab3,0x4e1b24b344031845544fd6664fd2c20185454fd47f001036f014fd66781fd480306f01fd4812454fd1affd2b7fd33cfd47cfd482545465654e4f07f074b24b2b,0x3b3f07b3b3b2fd62a42fd48354e1fd62ac14e0b4fd4844be4bef01c0f01c04e1c3c3442e1c322c3005854840e152522020224002240e1522520e125954022002,0x2020020e22202e15252e30202e102201121e2fd0d31e12e0112122112121e121022020020e62202e1a2a24242e200420202e14b7b74022002203030322020323,0xe2223622620e12633fd57532232e16232e33202e132231e28181131e25181b3181e23151441481080151182181281e341212181e23121e041181131e45151515,0x1e23151e1515113155112151512151e151e2991e001e2c61e251c11121451e3311201b4b481813131b2e02b221e1332114322322c302250b65454fd0d4fd2b8f,0xd48851513131c3c3545c3fd0d4b61e13341143b3b33b3b351b3fd6695b3fd66a1b3b331315c354c3b3b3a1141143b3b331133151e251e1fd09b1e1b1515e0151,0xe23151553113115fd66b5b3551b1154d83b3535115fd1fc55fd5765c354553115331135353113e2f0953115353e15b33353e0aa515131315b35b3e0c3b3b3c35,0x5411434b335b31fd66c1b35fd66d3b31b11b33fd66eb3c3554b31b11b34d83b343ac3b3e15b35b3b32b3b3c3b3fd6081fd66f5fd66f1fd09c0fd09db485b6011,0xfd2de5fd67051fd67010e0311302b450fd671c320b65b41e324114fd66910121e401e104101e2258850e15827285fd66a2002e08010880882020e1522520e12,0x5b7590220022020020e22202e15252e30202e10220]) c l6 n6
 have l7:=(LNa (LNa (LNa (LNa l7_0 (LNa l7_1 l7_2)) (LNa (LNa l7_3 l7_4) (LNa l7_5 l7_6))) (LNa (LNa (LNa l7_7 l7_8) (LNa l7_9 l7_10)) (LNa (LNa l7_11 l7_12) (LNa l7_13 l7_14)))) (LNa (LNa (LNa l7_15 (LNa l7_16 l7_17)) (LNa (LNa l7_18 l7_19) (LNa l7_20 l7_21))) (LNa (LNa (LNa l7_22 l7_23) (LNa l7_24 l7_25)) (LNa (LNa l7_26 l7_27) (LNa l7_28 l7_29)))))
 have n7:1906=rd7.length:=by decide +kernel
 have l8_0:=lSF2 rd8_0 1906 rx7 (dH rP 5373 35 [0x57734459b030ad33970343b139343930303b635535e24b059453343453353535353e55b8454b0533434b05b8343343a73e21141e341e0ba1131f01101e20131e,0x25911595151e25151e551e05b51161e16101414191410101b559910f01d31c170141b11b1141b6f01010f01b61e159159151b05f161e251515b515b516161e26,0x16154545114545441147a7a4141009ba300202420272002030b1db20304f2a202020203003522520e12533c43223322020323e22232e15232e33202e13223110,0x1191711091991e001e19101e5991e0b01101e0b511b5b51e1b51e1ba1e0b55e01f2b1141b031e33f22110f5f1e00101f2d171091d299f60f0a11914d2b010010,0x1f1e1e0f2c91017f1f171d20b5f4410b51d21b5fd0d7b0101410d211d21fd121101d20fd12210f9577f450fd125b8fd126d3141c174fd127b0f61117f960079e,0x11f620e1141b11b114f63fd12cb6f97100f980ce1b6f641010e039ba3954345b899d2343b139343930303b630e135e109f2359059339f6530033b5030ba3b5,0x30ba33ba3b53e0ba3b530750533b23003033f463003e211d21e0b01e091141e0ba11415131e20131e1712112011091e10121e509117112b51e220510104b010,0x109ba1010101010241027200101b11014102010201e1712120100901e201210121201001e201212022727112e31102e1012114414b534143414301f663410144,0x3410301b61e15151514591e2315131313131e04141313154545114345341143f47f3533131e231313131e091191e043131e391191e191e1b03131e2b51e0ba11,0x41135151141f67011fd13711313131e2414191f689f99119b11191b119b1ba141014b13191313131311b511b511b51014103131b24b244f3611b14b2b8141b14,0x434b2341b114f9ab101b110b1f9b3f9cf9d31993fd13f131b13b610301b111b11101e0b01e1ba1e0b5131313131e03131e131313131e041e093131e391191131,0x31e2b51351143110141414141401014b5b014341434103fd14014301441430103b61e141414144f69114114131413131313114141b54131314e31144344341f6,0xa1443f9ef17334131f240e039b53954345b8309fd1463900343b1393439b630035e109f4859059339f9f30033b5030f153b5030f1533f153b53e0b63b530f015,0x533b23003033f6b3b600f6c3e21e131212131e3391201e0b61e201e53121e32b51e0ba1141311331131e131e001e4ba1e0b5114b0115fd14b1fd14c101e231e,0x131313131e33911391e281e13131e33b510101419141b60101b6b5b01b6c3b64b014c3b6b8fd14d10b6f371b600141b11b1143991e1818101f258fd15011fa11,0xe0f6d3910913f6e131fd0da3fa2131fd0da11fd0da1fd15513b51b63b5b610c3fa30fd15711c33003011fd15830033131144c7b014e01b0001d2c7f231010014,0x1f681f0c14c7f4810e01f257b0141b00fa4101d21b010110b0ba11d21f6f101d20fc2104704b0114b04114b00049e001140e11fd15c1e0b0e010b01410159599,0xba0e25090e0595e199b059959fd15d500859f00595bd5bd5f160099f60f0a59090599f99599f69590e18fd1505f70050ba0fd15f0e0ba60ba6fd1600e0ba0fa5,0x750575750080fa60f380e180081199ba1910144313131f1e391e09b1191939131fa111901019515151f7159119b031513f39131f053fd166131f0511f051fc,0x3131f053fd167154545114345341143fa7fa8331311b1b111b00ba101b014141b0fd16a1b0b01991b013144313131f2c3f651e0b11b113f9f131f6d3b0131b03,0xf72131f0e11f0e1f3a131f0e3fa91b24b244b011b0434b2341143fd16efaa3313157733b57b0343435b54345b53b5f1f3b573e2b53e0f6e354757345e24b05f7,0x45f39334b034535baba3b5737fd17033fab3b53e0f203b535f73454b05fd174334b034b05fd175343343c873e20e023b5b5b03b52432262b5b5f443b52b53e2,0xb5223fa2264b56b52462262c4fa46fd15f26fd16633c4f7232232b52e0fd1762baba23b5fd177f4a2b53b522f3b2b52e26232e332f752e1322311b5b5b014141,0x1b54141b51b5616f761b5b51b5fac1baba13f771b531baba31434131fd1213b51141b511b543b5131fd155616161f6f6fd16011fc31e0f3a3161646461143463,0x41143f78f793313123b5b5b0243b526b54246b52b52e0f7a2b52e0f7b23f7c2b532baba0e032262b5fd1223b523e2b52b523b5b662262ccfc26fa526fd16733c,0xcfa932232e16232e332fad2f7d22fae23223005032010fd18630912055b825275250f9500205b2540220e15010b0509155005b232b51312ba05f730022062205,0xe0114300350e05b20053921751c12375115321ba123b5005451143003005e0225257f4555275b254522fa35005755b2552256220550e05e135415fd18735915,0x45e2f6157554f3655445a5fd1575e215145e14b0315ba35b5135fd17435655656110faf5054350fb0053fd18a54511545b2411911411b11141e0b01e0911b51e,0xba11514101e03131e131313131e1b11e043131e351e1b03131e13115114303e1912b432b413b632252f96323e222353e1151b053e012ba32b5135223322303c,0x8303113e00053e023001fd18b210039011523b5121ba3e00e21140e15035b8232b4520025b2540220e15e0005b235fd17530220622005b230530040422432010,0xfb130912020024e10220e14010b05091004e00310ba30b5122042204501104300301101e131313131e1b11e0f6a11911b111911fd18d3131e3fa61e191e1b031,0x31e0fd0dc1e1b51e1ba13b2151f4b1141b001e041e133131e0011fb21101191e0b01e0911b51e0ba11415101e03131e131212131e23121e30113121e12110143,0x441fb3414439459141b05341ba143b5544511003003004e30f62f4604f674f9a4e1f6b00fd15840044f384e1f75f0204f0240f02fad44010100303e022732013,0xfb433912020323e3b62320303e113b05391003e0030313ba33b51223e0232f7d343b053fb5330331f7e133fb63303e000bb0a22a2002f47f9cfd0def9e022030,0x912032010fb70e0bb00fa7fd16e5101c80220f782230b51310ba50f7f0040b00303e041010023001f80210039001b0105923b5121ba304053301140e1bc07227,0x2002f35f9dfd0dff17c20f6c2020e2bc00fa8faac2070220f790202fae3003e0921031b62303110321ba123b53030303113e103e022a20323e222303e0003e00,0x2233223303303e04343f643033413fd1983391343e0fd13f3e043e143e04831513e0438313ba33b513e24533f8103e01e0331e231212131e23121e0911011011,0xfb81e201e191e1b03121e121e0ba11b51035114100110131e13123031fd19b2103390113e01ba133b503030303e011303e022420323e222303e0003e00223322,0x30311311911fd19c11b11191e0b01e091e0ba1e0b5114b0115fd19d1fd19e101e031e131313131e1b11e0f243131e38113131e13431e03009d520e020e020720,0x200b1200420202020e2522520e1254540220022020020e22202e15252e30202e1022054454540ba5054b5fd19f544504d354404e054e00ce5044b6fd1a05e64,0x459454454454545e16565656565655b8454454545445b84e28aa84e11441910101454410441940144193010341e15151514591e04114315131313131e2313154,0x545114345341143aa331315b4b43930303b559b030ad339a0343b1393434435535e24b059453343453353535353e55b8454b0533434b65b6343343aa3e259594,0xb05bd4505e39454594e0595458585950505b059b05044b0b059440594b0594b05940504b05e16565656565655fd1a1454b0545454b05f8244fd1a3748a784a48,0x22520be64569be203003662762633b232235be64569be6e022676e05bebe5e066b2f1866446a685765676b9b963590be03be40505bebe56656be4be65b8556b2,0x646768663003660760633b230036e176e1557b26766b9b961596be41be46595bebe5665bebe56fd1a567556a6866361416341104606114300366166146e0fd0e,0x665546fd0e06446e0539be00500be343003660ca60633b230035be5be6e1ca6e056be4be65b86c8676b264556e08b2658656b9b96872506be42be06595bebe5,0x665bebe568686b26455223003662a62633b232236e0226a68665586b9b96875775b85e0b0554b0b05c154544b05c1445b8454b05b8454b05e34b05b85454b05f,0xd1a14545454545e16565656565654e05b2545b9f4c5b8b94b2b24b9e14b24b255b04b0545b655b04545b85e2b8b95b9f3c5b254e15b4b45b85e0b054b05b845b,0x8454b05b644544b65e24b05f824545454546565656565654b2b24b9e14b24b24431131104b2041145b29be14519be44300314414fd1a35be5beb246565b24e05,0xb2b8be5be4e0b244b24e1b2b248b2ab21504be41be0b25954be4beb25965565bebe544b24b2ab282231131124b2241143223122147b244b24b24422300387520,0xbe84589be202782833bf322382285be84589be78e0658fd0e068f265885be8458b8beb9e18748b2f4db28448878e022a00bbaa2aa2abbabba22a5a9be20520be,0xa4bb22ae05be5be6af4e565afd0e0b9e15ab8be5bea47878e04b24b2772507be42be075957be4be7596556b95b8beb9be45884b2b247a227007a72772abcabca,0x22a722a77c2c277b9e187783592be03be42505bebe565565b9be4beb95b88a4b2b24882230038a2a82833c932238228a8b9e188782231131124b224114342024,0x345b29be10510be4412214a5b29be5be446565b24e1b245be5beb247b2b2a4e0b24b2441594be41be4b2595bebe5655654be4beb25b8b2f19b27b24e23113110,0x4b20411434040434144148b24e1b244b244]) c l7 n7
 have l8_1:=lSF2 rd8_1 1906 rx7 (dH rP 5246 94 [0x90ba0e152250905959022020e020e0202bd2027200200f12200fb920202020022020020e22202e15252e30202e10220e1590e15ba5954545b04e0549b159445,0x90e18b6590e15f00595bd5bd5b00044b0b0040594b0594b0590e14da5050e26060e3450545450040f3d040e14008900ba9bdbdd5b0e09fd1af9fba900f4f70bd,0xe2ba0ba0e3bd70d5bdd5bdb400bd0f500f1a0e1f2700f2e390034003003700340030e030e034303b53030303030390e035e10e3533cf3003370300300300330,0x3b53e003030e1533b2300303303003e2592454275720e0272002024272054275b1242b42020275005592275247572545452245220200260600220202e005252e,0x2022b2242e1422b2004f2820e1ba20e1fbb2024202420e1420202020e2522520e1254540220022020020e22202e15252e30202e1022009f123113040b21120,0x2104044300310015e04540e35e0252e10202e102201e1414101fbc9f12119119119141914310131313131e001101b5101b510313104b204fbd11b14b2b8141b,0x1443003001104001b1104430031003103013b610301b1109f13101010101024102720010b1102010201e15121210e01e2312131212131e231212e15112e31102,0xe1312140b154450e152252002e0022004fb90e240400200420e340e05500552e14e70e14b54e5004b1440e2440e14b64004e204e0fb904e40044040e240040e4,0x4404e40040040040e140e14009f0320300ba20300fd1bb20204b020207f832002030b1fd1bd20304f842003003522520e12533bf3223322020323e22232e1523,0x2e33202e1322339203420302030202b42024202020202034203b1202003003822a20e12833c9392203322020323e22232e1a232e3320202202322320e020e020,0x24202720e1b0f85200fbc200420202020022020020b00e62202e14b024274242e200920202e14e10b0220e022006ba23001b1210034311306061101143003565,0x6100160522520020e0220e06012060f8610b5020566560522520020e022006ba301ba103b506061101143003601001060060e255d55e125055fbe2505545e245,0x54fbd55445a5a5e245e205055f8705e1257f515520225520258f52542452457412055415b15205e2005e02452e0522455d531135e111551b115443a5314515e0,0x224740f3df503113040b21101140443003100154540e340775f53f3e25277202404002e1022040f8854450e152254022022004f1a0e24040e04040e140e24424,0x202204f27300304040023004f5420e0340334300340e054540e15252204fd1c920e02240022412080f8910b102054450e15827285f552002e04008f2e3113040,0xb2110114300310010442029f230e1f8afbf9df4e1b0b044fc0f569f0f449f2f0e1fc1f8b70400f3f0f1b0f570f1bb0f34b0f34004f0000b0ba40f300e3b0447b,0x44b0b0fd0e34bd4c14bdb0d54e1b400404f40f580f59440f310f5a0f5b0f5c4fd1de4b04fd1df4b0e0f03f030e0b00fd1e04da400fc49f1b9fd1e2944b0b0b,0xab04fd1e3949fd1e4dafd1e5b044f1bb0b044f1bb04f1bfc54f8df1bf8ef1b4b04e0b04e1b04b04e2b0b04b0b044f8f4f901410101fd1eb4414e014401fc6441,0x14414e110401fd1ed4141fd1ee1fd1ef11fd0e44fd0e4114141e1fd1f01fd1f114e3114e0114e3944114fd1f2fd1f3fd1f4fd1f511414144fd0e5fd0e514414,0x41411f0c10101414e014e010441f0f401441441fd1f640104e0141fd1f71fd1f81141e041e1fd1f91fd1fa14e3114e0114e3944114fd1fbfd1fcfd1fdfd1fe14,0x1e04e014414141c6f480e1fd1fffd200c6b04e1b0b000dedec6f2f0e244fd201fd202c6fd1f64e2b0040e2b0b0040b040fd2030e34b404b04e0b04e1c60049e0,0xfd204040fd20500fd20604fd2074e0b0c6b00e0b00ce4400c6020104c40fd208120c40fa40e272270260f3f2e0fd1eec4fd1f7c40220e1be07110c4ba001fd2,0x910440e110013c4b5030e26c4fd0e72627706fd20a33c4c43fd0e82020309f230100140e270be0113990103140e04110e67c0c070060f570e0fd1efcffd1f8c,0xf0e17001103cfb5030e1fd20b006cffd0e9c06c07706fd20c33cfcf3fd0ea0e1311f0c11411411fd20d1e0be141fd20e1011b511411411fd20f1e001fd21011f,0x6f1e0d214141101f30fc51e4fd203101141fd20b11b51e1ba1e1fd211161fd0eb1141f0861e33fd0ed110fd212190f4810e21040e1ca77ca0060f8d0e0fd1f0c,0xafd1f9ca0e3ca0be0e23cab50103140e0411011ca0e03cab5030e1fd21110016cafd0ee767cac80600fd21333caca3b60e1320e01421009de0e0be0b40e120e0,0x142100ccfd214011411cc0fc20e2a22a0260f8e2e0fd1f1ccfd1facc0220e03ccb5030e11106ccfd0ef262b4b40600fd21533cccc3fd0f0202031e14141101f4,0xf581e6fd21611411f0f114fd204101e0fd0f11e1b11e341fd0f21141d14141fd21711be14f3d101e041e0fd2181e0b11e0f5d11411911413fd0f3110fd21a1e,0x10fd21b101e0011411011fd21c1e2be141011fd21d1e00101e141211210f591e40121e0fd0f41e1041fd0f51121701e001e33fd0f6112010e17227020104bf0f,0xd21e1200280f312e0fd1f2bffd1fbbfbf0fd2052020e010d200fd21f13bffd0f7030e3be0470fd2200077bffd0f8272770e0bffd221001fd22210440e080e1fd,0x22333bfbf3b6202030e1a22a02bb0f5a2e0fd1f3bbfd1fcbb0220bb0de1200201040bbfd0f90e4fd2241010d2abbfd0fa2a2bbb4bb0fd22500be040bb0e3fd22,0x6bbfd227bbbb0de20200bb0de12002010441010020e0142100bcde01100be070e0bcce01140e3722702bc0f5b2e0fd1f4bcfd1fdbcbc0fd2062020e0bcfd0fb0,0xe47bcfd0fc272770bc0e1fd228bcfd229bcbc0ce2020e0c9f2f21001420e0110b40be0e03c992103142004110e4a22a0280f5c2e0fd1f5c9fd1fec902203c9fd,0xfd030e1b4ac9fd0fe2a2b4b4080e1fd22a33c9c93b6202031fd15c1e0441414144fd1de114144b014410114414144fd20714144141fd20a1fd20c114101b510,0x1e1fd2131fd21514e31414e1114e301f5d104e01fd218144fd223fd226fd228fd22a14e110401b6414114144b0101441b510101414e014e0104419401441b130,0x10341e141414144fd1df114141144314131313131e231314e2114344341b11443fd227fd2293313120e04b020e0920e020e02024202b420202020200b1200420,0xe3422420e124e10b00ce2020040022020020e32020e02e142422b42020242020202020200420200fd22b04b00b0ce0e240b40e2fd22c04b0004e204b0b0fd1e0,0x4e1b0040e240fd212004b404e10fd21a041e141211210f8f1e40121e0de11011011411fd0ff1e101e141fd1001121b404411be011001101e23fd10111201e0f,0xd22d110110114101e101e0fd1f611411411fd22e1e3be4114fd22f1fd2301011b111411411fd2311e041e14141101fc4f901e4c6101e0fd1021e1b141fd10311,0x41d84481e33b6110fd22b1e104e00e2c07c07007b04e1c0744c077f0c447fd2320e1c07004e00e170707b0040740700fd2330e07004c0004b04e074fd2344e07,0x70e1477b007040e14e1b0b000b04400fd2350e02024202720e1fd236ba20e0fd237fd23820e04fd239202020200220e3200fd23a0e722002e17fd23b27277272,0xe200f3f20202e1fd23cc4fd23dc40fd23e220e0220e270e040e3f230e040e040e0f0c0e870e9fd23f0e5fd2400e87fd241c07c077c07c00e3f570e5fd242cffd,0x243cf0fd2440e5144c7b014e01b0001d2c7f2310100141fd2451f0c14c7fd24610e01fd2477b014e01b00fd23a1d20fd23f1d21041410b0d2141d21fd248140f,0xd2491d20fd24a1d204704b0114b04114b0004b0f34b001140e11fd24b1e0b0e010b014101b044b0fd23afd0d7fd24cd2b0d2b04fd24dfd24e4fd24ffd250fd25,0x1fd252b04b044b04e0b04e1b04b04b0f34b04fd253fd2544fd255fd256fd257fd2584fd2594e0b0e04b0b044fd25a4fd25b04070e1b0d2b00d2040e24704b04e,0xb04e1b0004b0bab00fd25c040e14e1b0b000b04400fd25d14d24414e014001fd25e4410141414141004410e01fd25f41410101141e041041410010104404411,0x4e011440044ba401140e11e144104141011441f0c4414f0cfd26010f0cfd2611f0c001f0c14141fd2621001f0c0010f0cfd263714e0101d20fd24011fd2481e0,0xd214101040fd264101d204704fd265114fd2664114fd267004f30bafc501140e11e1fd268fd26910fd26a141010e1fd2320e040e8fd2460e040e040e0f0c0e3f,0xd2330e8fd2490e5fd2640e9cafd26b7ca7fd26cfd26d7fd26e70e3f8d0e7fd26fcaf32ca0fd2710e82024202b4202020202004200fd272200fd273200420e022,0x20e120fd24a0e720e12e1afd2742a2b4a2a2e200f8e2020202202fd275ccfd276cc0fd277220e022020e220e0220020e0200b00e622020720e1b0d5200fd278,0x20042020202024020204b024274fd2792427202e00e0b02020202e004e10b0220e0220c0720e0272002447df24e02744277df242b4202027c02202070277b004,0x74070022020242404df24274242e0020277b02724272e0b44e1b4b022b44422b4b044b0fd23bfd0a2fd241fd0a2b0b044b0b04fd0a2fd2654fd26bfd0a2fd27,0x4fd0a2b04df44b0b04e1b04b04b0fd0e3b04fd27afd27b4fd27cfd27dfd27efd27f4e1b0b04b0b044fd2804fd281474747474b0b044b044b04b44b47e1b0b044,0x7b047fd2664fd26c7b47b0d5b04fd282747b47b44e1b0b04b4b044b44fd2834e004d24fd2844fd285404fd2344e17e14e7fd26d7a74e104fd2864e004ec0fd28,0x74044fd288fd2894fd2794ef30fd28a44d54e0fd28b4e07a7a4ed1f0c101014e110441df40141414141441fd28c40104e01417171141e041e1fd26e1a14e3114,0xe114e6d5441fd28d1447a7a114114e014414141afd232202b40072202002b0b0040b040fd26700220200202b42b420ab024e02b4442b4afd28c24244202e004b,0x242b442422402024b4b4b02b4242e14e1c6b022b44422c620e020e020b4202020202004200b0200fd28e200420e1220020020b00e62202202024b0242b44fd2,0x8a242b42020240e0b020202e14e10b0220e0220022020e1d20e0fd28f202002040e6220202424202e14424244242e30e14fd29000420202020e0400420e02e14,0xe104220e0220714101011fd2531e0fd25c1101101fd291101f0c10010104704fd27a114fd2824fd28b11fd28d4fd292fd293fd294fd295141df44fd296b0b400,0x4f40f50f58004104e20e11fd29711fd29811fc6141f0f14fd299fd29a10fd29b1100410e01fd29cfd29d10e01fd29e]) c l7 n7
 have l8_2:=lSF2 rd8_2 1906 rx7 (dH rP 5577 65 [0x101010101024102720010fd29ffd2a010f9110201020012121011fd2541e001e101212e14fd27b11274112e200f592010e042e11e10fd2a212010121440e14fd,0x2a34e7f914e50e0440e14fd2a44040e244040440040e44404ea0044f1a400440040e14e5004e00e14022020e1d20e0fd2a52020020fd2550e7220020240b0270,0xfc7202022727fd27c27277272e30e1fd2a7fd2a820e0fd2a9fd2aa20e04fd2ab20e1f3120202002020fd2acbffd2adbf0fd2ae220e0220022020020fd2560e62,0x20e1fd2af2020e1d22e1afd27d2a2b4a2a2e3b40fd2b02020240b000f5a20202002020200fd2b1bbfd2b2bb0de220e0de20200402200420200fd2b320020e020,0xe02024202720e1dece200fd2b4200420e022020020fd2570e722002e17fd27e27277272e200f5b20202020200fd2b5bcfd2b6bc0fd2b7220e0220e020e0202b4,0x20242020e0f2f20042004200fd29e2020e022020020fd2580e62202022b42afd27f2a2b4a2a2e200f5c20202020200fd2b8c9fd2b9c90fd2ba220e02204141fd,0x23c1fd242114101fd2bb101fd24b4fd259114141e1fd26f1fd27514e31414e2114e0114e301fc6104e0fd1de441fd297144fd2acfd2b1fd2b5fd2b814414e110,0x401fd2bc1441414e0fc8fd2be1441441411f0c10101414e014e010441f0f401441441fd2bf40104e0141fd23d1fd2431141e041e1f321fd27614e3114e0114e3,0xfd1df441fd298144fd2adfd2b2fd2b6fd2b9141414e114414141b0040e2c6fd24600fd2c0fd2c100b0b0040b040fd26800fd2710d70fd2770d704b40c6b044b0,0xb04e0b04e0b04e1c6b0040b04400dede00c6f2fb0f03b00fd299040fd2ae0de0fd2b70fd2ba0e044fd2c2fd2c3c6fd2bf4e3fc84e0b00400b00ce4e10fd2c404,0xc6fd2c5b044d7fd23ed7fd244d7fd2c6d7fd2c7d7b0b044d7b04d7fd2694b04b04b04b044b04e0b04e1fd2aedefd2b7fd2c8b0f03b04fd29afd2a24b0ceb04fd,0x2c9fd2ca44fd2be4e0b020e020e02024202b420202020e0b0200fd2cb200420e022020020b00e72020e02e14b0242b442422b420202400b02020202020204e10,0xb00ce200400420200fd2cc0e240b40e1b0ceb00fd2cd04b0040e2b0b0040b040fd26a004b404b04e0b04e1b0fd1e0b00fd29b04e3040e2440404e0004fd2ce00,0x4040e34404ef100044f274004fd2cf004404040e14eb00440e044f92040e044012121011fd25a1e001e10121101010102e14fd280112b44112e002242b410102,0x400f8f2101002e201010201e10fd2c412011fd2d10fd2d21010140b004020101f92020020e1d220e1fd2d320242024202020202004200400420e02202002040e,0x62202e14424244242e20042002002e14e104220e1200401f0c10101fd2d41fd28c4fd2d54b014fd2d6fd2d7fd2d8fd2d910fd2dafd2db1fd29e001fd2bf14141,0xfd2dc1004e0fd23514101011fd25b1e0fd25d1e1010104b404fd281114fd2834114c604044fc4f2ef9001140e11e1c6fd2c510fd2cc14410040e09ba20e020e0,0x20242027200200b1200420202020e25225040e02054540220022020020e22202e15252e30202e10220e353905095e2c4533fd2dd30030e355955f0055905095e,0x205f8afd1e2505fd2de5f5e50085e3056065656005566530e159baba34390e09035e10c4fbf5ba05fd2e033c4fd2e130033993b554345b8305ba3400343b13b5,0x343b530303b6303030ba3b503e2b53e0ba0750533b23003033fd2e23003e25e545595e09545b2545a5fd2e35e105055bd55955b05595e095e0b0b0575b05b05a,0x5b050505e10b0505fd2e4545008b055b0585e2054bd59b8d554595bd59bd554b05d54545454545b5505b5505b855b0565656565656559950ab0544054b2b15b1,0x445b6a050ab654b05c145b8454b05b8454b04b2b247a7a4b24b25445450505b554545454e0f5d4e05440504b6595e045e2445945445445945445e16565656565,0x65545454545454e28fd2e5fd2e684e1993113b244b2115495194e13fd2e7939b7b7fd06a9f219fd06b91fc0fd1e31f8c599b75b79fd2e85994b7b00b704fd2e8,0xb09fd2e99fd06d6e00605e0454fd2eafd2eb040b0558e00081e1414191f569fd1af119b11191b119b1f13141014b13191313131311b111b111b5101b5103131b,0x24b244fd2ec11b14b2b8141b14434b2341b114fd2ed401410b1b03fd2eefd2ef31993fd2f0131b13b610301b11991910101b519594b01459b8d34e019b119301,0x3b61e1515151f0f591191e0b1315131313131e2313154545114345341143fd2f1fd2f233131949c5c5fd2dd4e394b154e05499fd2f39fd2f494d44e294e2040,0x44b054944b0549454949494604ba64fd2f50665454550b004fd2f64554008484fd15d4e9fba4404e3f284e8fd2f74e5fd2f8c5fd2f9c54e004ba4b54fd2fa404,0xe1fd2fb4fd2fcc5fd2fdc54ef5004b0404e1fd2fe4e0fd2fffd300fd301fd3024e30404b64e2fd3030e03930303b53954345b899de343b1393439b630035e10c,0x9f2f5905933c9f9330e13303030303e50c350533c33003033fd3053b600fd3063e2220e1822a808fd2e78fd2f3509020080b60e1822a280fd1e4028fd3078fd3,0x85092020050902002040da0e350040e340080e130038c38fd2e38bf0e0833fd2f4539050980088b48fd06f08fc1fd1e580e458948da8fd3098fd30a58905098,0x608ba68fc9066548b058fd30c40b004fd30d84fd30e845530038c38bf0bff8b8f4f030e189b6f03348fd30f33bffd310390e0903303030303b530b6ba3b5b6fd,0x311303e2b633fd31230c3b403b6c34b6b0c3b8b6fd31334fd31433c3300330b6b00034033fd31530fd31603b6343b13b1343993e10f8c0f850e172270404f8c9,0x4022020e020e0202bd2027200200fd317200fd31820202020022020020e22202e14242e30202e1022059599f1359950595e0fd2e05e14e0599b1594959858fd3,0xf5950505fd319595bd5bd5fd31a5099fd31bfd31c59e0049b05980508fd31d5e16565656565655454545454544fd31efd31f48fd320fca84fd322489b7b7fd2,0xde944b04e2b7b744b0fd323b09fd3079fd309b044b7fd324b7fd325b74b7b74b7f34404f00b70fd326b7fd327b7b04b044b044b044b04bd4b04bdb04b044b7b7,0x4b004b040b0fd328fd329fd32afd32bfd32c4994b74b7b0f0340b004da59549f28505495950505fd32d595bd5bd5fd32e5044fd32ffcb5944049b05940504fd3,0x315e54e054b79549458585e16565656565655454545454544b7b748fd332fd33384b748b0fd334b09f65f0bf0bf5efd2e1944b04e1fd2e8b19b149f93fd3089f,0xd30afd3104f00f0bb00ba40b0b0f34f344b04bd4bd4b040b0fcc4b0b004994dab0040b0f03b044f0bfd336f0bfd337f0b4f0bfd3384fd339f0bfd33af0bb04b0,0x44b044b04b04b044fd33bfd33c4fd33dfd33efd33ffd3404fd3414fd34259599ce0e25005e299b059959fd2f75090e089590e15fd343595bd5bd5fd3440099fd,0x345fd34659090599fcd599fd3488dada5050e26060e3b4505b45b450080fd3490fd34a0fd34b00fd34c080080e1822a0404fd2e98400220e0fd34d0022020020,0xe2220e02020e02e14242e3b420202bd20202e2020202002200fd34e20200fd34f20e153955755753b553b5050735e075e0b8545334300355955755755f0055f7,0x5075e2057b0505b05b0500b0550e075057545008055056650057002260d263b50e13622660633fd2f8322302060b050902060fd15f0e26226260f3f026fd32,0x46fd3360220e16050e1fd350fd351004fd3520e75390e36340030e163b56e20633fd2f930030590e16f000e25060e06060e66e1060f57006fd3256fd3370e160,0xe360e153461b151963431136e111661b11644300356966b056966f006006e2014410646460046656650fd35360e06008046015966fd35416b565965966b066f0,0x6596656650fd35560e060080063b5161ba36e111661b1164fd2fb300366fd160060ba6e201f30fc5106b76fd338600fd07066ba660046ba005390e363b530e1,0x63b56e20633fd2fc30e163b65090e360da0e16e1060f8d006fd3266fd3390e35060e26060e060e160e320e06fd35620e05920e06b020e0590e06050e28040022,0x63b50e13622660633fd2fd3020263fd31260fa50e26226260f8e026fd3276fd33a0220e6220e150455c125275505b2540220e32050b050902055fd1a12527525,0xb0025b05b00220e550e0fd357040e150e05700559527524554225005e027255c1545b254522b455925755c1257500500545754500850055225257b0525b05b0,0x522b40550e05e5455fd3585595545e045e0b854554fd2ec55445a5fd3145e3955b055955b05e34454554b0554b05454505ba55fd35905e105fd35afd35b550fd,0x35c54550fd35d058fd35e54545545fd35f415955415b155455955b055b05595005e004505450045531135e111551b115443a535e614414554b0554b054545e04,0xfd360422300353952b452b453b6552b4255b854533432235005e0952b452b455da522525b4b0525b05b052285050e1b4505b4545400500520e05fd36120e0592,0xe05b020e0590e250e2fd3620400220e155b8252b45505b2540220e255f82252b45250b0025b05b00220e25b40050220e14224fd3630fd21d404e10220e24224,0x2040b05090202404024e10220e1ba00fd36400450e140e240e13113b244b2114fd2ea1b11fd2f64fd2fe54e014519b0fd365b03003fa600fd071fd1a377fd07,0x201f40f5810fd31eb7b7fd33b5fd36694b7b05b794fd367b0fd34900fd07300606044fd35ffd3605fd368fd369454fd36ab00404e0fd36bfd36c0e1800804420,0xe04b020e0590e24050e0f3d0e1223113b222b211411432230e17227210f5912fd31fb7b7fd33c022040e1400544b04b05494e000f4600fd2e24e4fd2eb4fd2ed,0x4e1fd30500fd31545944b044b0459600654454f3d004008f38004e204e104e1fd34a0040044040400223003822780ce80833fd2ff83b6202030e1822702040b0,0x509020280f31028fd3298fd33d80fd34b2020e2ba00fd36d0e140b050fd36e0e2fd36ffd370004fd3710e3220e1a22abb0fd2e5fd2eefd2f1fd30000202fd30d,0xfd316509020020b00b00e1a22a2bb0f5a02fd320fd32afd332fd33e022050902002040b000fd3720e1ba50fd3730040b0fd36b0e4400fd3740e0fd375fd2212,0xe04b020e0590e24050e0fd3760400220e17227bc0fd2e6fd2effd2f2fd301c20fd3062020e372272bc0f5b02fcafd32bfd333fd33fc20fd34c2020e1fd36c0e,0x2539020020434223003822a80833fd3023020283b605920e04da20e35040e04080e4822a280f5c028fd32c8fd3400220e430034e353484fd377549434483fd2f,0x34e030038004e204e1054944b054944da4e18004606054540fd3784fd37904fd37a400484004223113b222b21141143223509010010fd37b0fd37c0e1a22a21,0xf8f12fd322b7b7fd341022050902002040b00e2450040e340e080e02003fd37dfd37e20035920e04b020e0590e0ba0e0fd37f04050e24002230034224404334,0x32230e142242404024e10220e24015988fd38018b185985984b084da8596006584b0485fd3810fd38280e044003113b244b211481b1184fd303300380088bdbd,0xfd07701fc4f90108b78fd34280084e0040e159ba595bd5bd5fd38399f60f0a599fd384599fd385590e18fd386090e0595e199f2359959fd38750085fd388050b,0xa0fd3890e0ba60ba6fd38a0e0ba0fd38b00750575750080fd38c0fd38d0e18008]) c l7 n7
 have l8_3:=lSF2 rd8_3 1906 rx7 (dH rP 5442 120 [0xe0590e0905e1f8afd1e2fbf5fd38efd38f5fd390fd39150085995fd3925bd5bd5fd393005ba6f00006fd3945fd3956f0d5fd3966fd3970e15fd3985050e0ba0,0xfd399060600fd39a0e0ba0750575750080fd39b0fd39c0e180085bdbd5950505fd39d59d5a9b0b0599fd39e599fd39f5980508fd3a05e29bd5bd59e0df595958,0x585e16565656565655c1bd5bdfd0405bd5bd5bdd55fd3a1bd7fd3a27fd3a38a788aa85e2bdbd595bd59bdb0e05fd3a45fd3a55a5fd3a65fd392505fd3a7505fd,0x3a855d5565656565656559950ad55c1bd05fd3a9fd3aafd3ab5fd3acfd3adfd3ae5fd3afa050afd3b05bdd55c1bd5fd3b1bd5bdd55fd3b2bd5bdd57fd3b37fd3,0xb47a7afd3b5aafd3b67040e2b0b0040b040d20e34704b04e0b04e1b4004b0bab00f91040e14e1b0b000b04400f925995950505fd3b7595bd5bd5fd3b899fd31b,0xfd31c49fba5980508fd3b9595e0fd38e5e14e099fd3ba594959858fd3bb5e16565656565655454545454544fd3bcfd3bd48fd3befd3bf84fd3c0489b7b7fd38f,0x9f219fd3a4fc0fd1e3f5699fd3bab79fd3c1fd3c2fd3c1fbafd3c29fd3c39fd3c4fd3c5b7f21b7fd3c6b7fceb7b7fd3c8b7b7fd3c9b7b7fd3cab70b7f0db70fd,0x3cbb7fd3ccb7fd3cdf21fd3cef21fd3cffd3d0b7b7fd3d1f21fd3d2fd3d3b7bdb7fd3acf21bdfd3d4f21fd3d5f21fcfb7fd3d7b7fd3d8fd3d9fcf0b7b0b70fd3,0xdafd328fd3dbfd3dcfd3ddfd3deb799fd3dffd3e0b7fd3e1b7fd3e2fd3e3fd3e4b70fd3e50b7fd3e65995950505fd3e75959bdd55bd59fd3e8fd3e999fd32ffc,0xbb79fd1af5980508fd3ea5e599f0f59b79e0fd3eb58585e16565656565655fd0ab5fd0ab5b75fd0ab5fd0ab58fd3ecb7b7fd3ed8fd3eefd3ef88b7fd3f089fd3,0x87d4d4fd390fd391944fd3a54e0fd3c1fd1affd3c249fd3c1fd3c299fd3eb9fd3f1fd3f29fd3f3fd3f4fd3f544d4fd3f6d4fd3f7d44fd394d40fd3f8bafd3f9f,0xd3fafd3fbfd3fc404fd3fdd4fd3fefd3ff4fd400d4fd401d4fd4024fd40344fd3a94bd4fd4044bd4fd40544fd4064fd4074fd408440fd409fccfd40a04b04fd4,0xbfd40cfd40a4fd40dfd40efd40ffd410fd4114994fd412fd413040fd414fd4154fd416fd4174fd418fd4190e0590e15fd41a595bd5bd5fd41b99fd345fd3465,0x99fd41c599fd41d89f4f5005e299f2f59959fd3f1090e0895050e26060e3b4505b45b450080fd41e0fd41f0fd42000fd421080080e1822a0fd1e408fd3c38fd3,0xf209020e1f4f0022020020e3220e12020e02e1a2a2e3b420202bd20202202202020202002200fd42220200fd42320080088b48fd3a6fc1fd1e5f8b0e08fd3bbf,0xd3c48fd3f3fd3f4890e090fd4240b40e28fd39700fd425ba8fd426fd427fd42800fd4290fd42a00fd42b00fd42c00b4b408fd3afb4bdfd42dd5fd42efd42ffd4,0x30fd4318bdfd432b4fd433b4800800fd434f03008da0fd4350fd43600fd43700fd4388fd412fd439fd43a8fd3e6fd43bfd43c89980085957575fd3925fd38800,0x75e0755fd3a87b075fd3c55fd3f5500fd4245bdbd0e2c0757005fd43dc075f0dc075fd43e0e1c0700bd5bd0e1707060600fd43f0e0700bd5005fd440bd5bd750,0xe1bd07070e1fd44100fd4420f340d20fd3890e162260f3f06fd3c66fd3f60220e1202bd202720020e0fd443fd44420e0fd445fd446202020200220e320e42200,0x2e16262e30202e10220090e2f000e2fd3996e10f5706fce6fd3f70e570e0bd0e3fd4470e0f0d0e870ecfd4480e86c06c00ed696fd449696fd3946006e24e06b7,0xfd3c864fd3fd600fd4296f0dba6fd43d6bd6bd6fd44a00b7fd44b6fd4470e26fd44c0e1b7fd44d6060e4ba6f0d0e4460646460040b7040e1400b7696fd44e6f0,0xd696f0dba6f0d6bd6bd6fd44f00f0dfd4506f0d0e26f0d0e1f0dfd4516fd38a00ba6e2f30fc5d26b7fd3c96fd3fefd3ff600fd42a60f496f490e0ba0fd44806f,0xd0e1ba0fd4520e0ba0760676760070b70fd4530e1fd45400b7090e2fd3970e2fd39a6e10f8d06fd3cb6fd4000e2fd42b0e1fd43e0e0bd0e8fd44c0e0f0d0e3f,0xd43f0ebfd4520e967670ef00200fd45520090e0202bd202b420202020200fd456200fd45720e0fd38b0e162260f8e06fd3cc6fd40102020fd42c022020e120e3,0x20e12e16262e30202022020220e3b00b05c122750b005fd3cd5fd402022020e220e0220020020e2220207200200fd458200fd459202020202bd020205fd45a25,0x27202e0020202e1022059272bd5c1500552725c17b075fd3ce5fd403522b45720e0272002bdbd5c1275c1272b42020275220200260600220202bd2bd05252e00,0x20227272e1b422b45e295fd45b595fd3a955d555fd3b14e05fd3cffd3d054fd4055a5fd4325fd43d50fd45cba5fd45dfd45efd45f505fd44055d556565656565,0x655fd460d550afd461fd462fd4635c17fd4640fd4654bdbd5fd466afd4670fd46850afd469fd46afd46b5fd45a454d54bdd55fd4604bd54d55fd46c44fd46dfd,0x46e74fd46f7a7a4a4fd470595fd4715fd3ac595f0d50505fd4725fd460d5504fd4735c1404bdbd5fd47440504fd4755e54e05b7fd3d154fd4065a5fd4335e165,0x656565656554545fd4604bd4bdfd04e54544b7fd47674fd4777a7a4a4b75005592b42b45fd3af52b425fd3b2b4b0b45fd3d45fd40752285fd43e202b40052202,0x260600220200202b42b4205fd4662b45fd4742b42bdbd202e0052522bd0202bd2b42b42e18228200fd478200920e020e020b420202020200fd479200fd47a2,0xe35fd3a122b450b005fd3d55fd4080220e0220020020e22202202025fd46c252b420202bd020202e10220e272270fd47b0fd2a00404fcffd3ec40220022020e,0x1ba0e0fd47c2020020e2220202bd27202e14242e30e1f1a20202020e0fd47d20e02e10220fd38c00fd39bfd3a277fd3b3f40f58f91fd3bcb7fd3d7b7fd40bfd4,0xcfd3bc9b7b0b79fd47efccfd41e00fd4357070e2b700b700b7fd47f00b7f0d0e47f1c70f1cfd46dfd46e7b7fd4767fd480fd481fd482fd4837bdb7c17bdfd48,0x4d5b400700fd47d00fd485fd486fd485f1afd48600fd4870fd4880e1fd4890e1b7fd48afd48b0e1b7fd48c00fd48dfd29020e020e0202bd202720e1f50202020,0x20e272270f590fd3bdb7b7fd40a0220022020020e22202272207272e30e2fd48e220202022049fd48ffd328fd3ed94b0fd38d00fd39cfd3a344fd3b44e1fd3d8,0xfd3d9fd3ed4fd40dfd41f00fd4364fd4470e1fd490fd4914c14bd4bd4fd492fd485fd486f500e04fd4930e1fd494fd4957040e2400fd4530e44704fd46f44fd4,0x774b400400fd485fd48600fd48e0e140e1fd4960e182270f030ce0f3108fd3db8fd40e0fd420220e022020e1ba0e0fd4972020020e32200202bd0d5270fd4982,0x2e17272e30020e0fd499fd49a20e0fd49bfd49c200202020020200220e2a22a0f5a0fd3befd3dcfd3eefd40f02020fd4370920200f03022020020e2220e1fd4,0x9d2020e1ba2e1a2a2e3b40fd49e20202bd0d520fd487200200202020e02200fd49f20200fd4a020e1fd4a1fd2a820e020e0202bd2027200200fd4a2200fd4a32,0xe372270f5b0fd3bffd3ddfd3effd4100fd421220e022020020e322002e17272e30fd488200202020e02200920200da0e1822a0f5c08fd3de8fd41102020fd43,0x80020e0202b4202bd2020e0fd493200fd48c2020e022020020e22202e1a2a2e3020202020e02208008844fd3b54e198fd4a4894fd4124fd3dffd3e084fd41680,0x8fd441040e24fd44c008fd4a50040fd4540e34b404fd4664bd4fd4a64bd4e1800400fd4a7fd4a8fd4a9fd4aa00fd4abfd4ac4fd4930fd489040e48fd4adf2e0,0xfd4ae0e08fd4ad0e1a22a0f8f0fd3c0b7b7fd4170220090f0320200fd4af0fd4b0022020020e2220e02020e02e1a2a2e0022b42b420202bd2002002e20202020,0xfd4ae020e1f2e0200200fd4b1200920e1ba20e1fd4b2202bd202b420202020e0f2720e3a22a0404fd3e1fd3f040220022020020e22202e14242e3002002e100,0x200fd0af0898fd4b38fd3e6898f0d0e18fd4b48fd474bdfd4b5bdd5bdbdfd4b6fd4b7fd4b8fd4b900fd4bafd4bb8fd48c0e28fd4adf2780088bdbdfd3b6fc4f9,0xf928b7fd3e28fd418fd4198008fd4420bd0e2b70b70e3bdb40fd470bdb7bd80bd0bdbd0b70fd4960e18fd4ad0e0fd0af01e141410144fd3171e041141414141,0x4310131313131e0011014101b5103131044044114e11414e03003001104001b1104430031003103013410301b1141414141e141410144fd3181e041144101141,0x101b54414e014001b144101004410e01b641410101e001100101044044114e00040011040e1410e010e1422420e124e102020409202004022020020e2220e02,0x20e02e14242e3b420202420202022022020202002200420200b120011011fd4bc11b51101e421410121e021011d21e0ba1e0b51416101e20131e2014101e101,0xe0f911e2414101e3f8810131e001e74141fd4bd1121421e001e120121e0011fd4be11b11101e724114fd4bf10121e0011f921e2414101e20131e00041e02144b,0xa191e0415151441941441931341e1515151fd4c0541144315131313131e2313154545114345341143fd4c1fd4c23313114419101014145414541044194014419,0x3010341e151515145911414144315131313131e2313154545114345341143f94fd4c433131e001191e041e151515151e25151e141e0451515151e03151e091e0,0x51e13115161161191014191441b554145b8105fd4c51b55014101ba141b530103b6191191515151fd1eb5fd3191e2315131434131f053b51141e043b5131f055,0x4545114345341143fd4c6fd4c733131141414141b510101454410441c140141414141b64010441e15415415145fd31a1e04114515151516161e2616154545411,0x4454544114ae14141e0fd4c01e141411441441e00114141e3991e041191e291e251fd4c81141451e481fd4c911f711e0fd0784141991fc699fd31bfd31c11914,0xfc6b019fd4ca1011fd4cb1fd4c019fd4cc191fd079fd4cd141fd4ce1fd4cf11b5101b5101e1fd4d01fd4d11fd4d24fd4d34fd4d4b8fd4d5d3141c144fd4d6b04,0x114fd4d74fd4d84e31144fd4d9fd4dafd4dbfd4dc141b11014fd4ddb610fd4de01b64141e0f5d1e041e091e2415151e2fd4df181e341211201144114121e3991,0xe191e10104b010109f131010101010241027200101b11014102010201e1412120100901e2012101212101e201212e14112e3011042e101215443430303b53454,0x3454304fd4e0344034434b635535e24459453343453353535353e554545334345343343b6b63e21e341212141e1441201e0b61e081e2891e191e141e14451148,0x1181e351e001191e041e444115fd4e11fd4e21fd4e31e251e341414141e13411441e081e23911441e091014191b510101b51b64b64b014c3b6b8fd4e410b6fd4,0xe51b6b6014101b1143441e1414181fd1ed8fd31d1e239189131313131e23131fd4e64fd4e744114344c33441143b6b63341341e2414141fd4cb441144144fd0b,0x6314131313131e3b1114131314e211441143443411441414fd4e83fd4e9fd4ea314431313fd0e513143599ce503935535e29fd4cc59949b038905039393e0fd4,0xeb353539fd4ec399339b13939344353535353e554545334345343343fd4edfd4eefd4effd4f03e453415755413b530035e10fd4cd50543003515153f39534553,0x353355115fd4f15fd4f251145fd4f358155156655454453352016fd4f4564120300362262fd4ce626c432235164569163fd16663fd1ee663363366566511661f,0xd4f516446fd4f6681f05616f0535401031b5050359131456656651161146fd4f7683e060e063b56e10fd4cf606cf3003e0fd1ef66336336e011f05f056f05611,0xfd0d71191e041e16151c51c51e0c5181e141e04161610161e03101e0fc31e061e13116161e1613353410050013b5360e063b56e10fd4d0606ca3003539151343,0x3fd1f066336336656656fd4f86fd4f96114116e088618618fd4fa25061fd4fb2106545614165966566568686114113e000362262fd4d1626cc322363fd16763f,0xd1f166336338661188fd4fc5e000552015fd4fd55412055b8252752fd4d25254522fd4e65e015455915545545e0451515e2451145fd4fe58545e0454]) c l7 n7
 have l8_4:=lSF2 rd8_4 1906 rx7 (dH rP 4757 40 [0x55421751c125451155115e1451145fd4ff585e000552252fd4d35254522fd4e75545545e045e04453e000353412b452413b652252fd4d752543223e051514553,0x353351515e0fd5005fd50151145454545525051fd502210554551415595115e1fd5035fd5045114545e0005e0b8252b452fd4d85254522c35e145545e0455455,0x45e041e341410141e2fd5053101e1fd31e1e44119131e44151fd5061141441e041e1481fd5071e0fd5081e041e091e2415141e0fd509181e341212141e03121e,0x1fd31f1e131e0413e0003822a52018fd50a5841202fd4d9828bf3223e051845891fd1f28833883fd4ed83618f0568fd50b188548458fd50c48fd50d481fd50e1,0x84488fd50f8e0fd4c1f94f4700fd4c6a22a2fd4dafd2e52bbbbb622b65fd51041205201fd511fd512fa7fd07afd1f3fd320bbfd4e9fd4c1bbfd4eefd07b5fd51,0x39151fd51446fd515fd516161fd517f055fd518fd519454fd51a4fd50f8fd51b8e04141fd50dfd51b250fd51c1fd51d210fd51e545fd51f141fd520596116544,0x5884114fd51bfd521fd4c2fd4c4f3500fd4c7a22a2fd4dbfd2e62bcbcb622b6fa8fd07cfd1f4fcabcfd4eafd4c2bcc2fd4effd4f0c2fd07dfd4fafd4fc8fd51b,0xfd522835421031b625035913145611654458fd5214114883e0003822a2fd4dc828c93223e0fd1f5883383388fd52281e341212141e03121e0fd5231e0fd3221e,0x131e091e141e144511414fd52411fd525141e141e0ce1191e041e444115fd5261fd5271fd5281e041e341410141e03101e181e131441e043134c43fd52913c4c,0x4fd32463e0c43e1be3b211331b1133423031421033fd52a3e11b13133b53e1033636232232fd52b3e022331193e0be3b2113113e0b53103143303e1cffd32563,0xe0cf33b2311b13e563633b2033fd52c3e4191cafd32663e0ca3e1be3b23fd52d3fd52e3113e0b5310314330113b23cd3e3133163633b2033fd52f3fd5303e411,0xcd3e0be3b23cd3cd331b1133423031421033fd531113cdccfd32763e0cc3cd3e0b53e103113636232232fd5323fd5333e02230e1422420040b0090ba202040e0,0x204e10220022020e22020020e2220202427202e14242e300200b120042020202020b12002e10220b0fd3289ba4e0b04b00fd534b5b10b10fd535b5b0c14e1b0b,0x4e2b1e0940fd536b6fd5370fd5380fd539b6b04b14e2b044b0e0fd3284e0fd4e84e0b0b04b04b044b1fd52bb1fd52cb14b1b14fd52fb1fd532b1b04b044b044,0xb04b04b044b1e14fd53afd53bfd53cfd53d4b14b13134bf3fd53e1bffd32983e0bf33bf313b133fd53f13e4be34b23fd5403bf3a2323bc331b11334230314210,0x33fd54133232fd53afd5423e4b623203bbfd32abbfd4e9bbe21bb1fd0f90bb03fd543fd544131fd545b1bbbba2a2b2fd546fd547beb2bebb42bb2fd53bfd5423,0xfd5483e0f94bb4fd5494141fd54ab1b622bbbbfd54bfd54c120bb201bb4bcfd548bcbc141fd54dbcfd1013113b2bebeb23341142bc0bc14210fd54ebcfd54ffd,0x548bbbcfd32bbcfd4eabce3fd0fb0bc0fd530fd533bcbca2a22bc2fd53c3fd548fd5503fd4c4bcbcb6ce2bc20bc311c931133be3b23bb3113e0b621031423033,0xc9fd32c83e0c93e2c93a232232fd53d33fd5503e122320342039203020302024202b420202020203b120342003003422420e124334320234322020323e22232e,0x14232e332020220232023b11441410101b554145414501f5d54101445410501b6191e045151514591144141459151451516161e2616154545114545441148fd5,0x21fd50d841411410141414114151515145fd32d1141e04315114934143414301b13410141414103410301b131313131e04141313154545114345341143fd551f,0xd552331315e245454545455455445fd32e4544544545454505b5505b85545656565656565544504d3544054e054e05440504b65b845445445445445b84e2ae14,0xef00fd32ffcb4e3b04e104ebfd553b1fd554b14b5404e004e1fd555b1fd556b14ef3094e4fd557fd558fd559fd55a404e4b640404e30e1422420040b0040f282,0x20e14024e10220022020e22020020e2220202424202e14242e30020042004202020202042002e102201991910101b519594b01459b8fd55b109fd55c199019b,0x13441e1515151fd1f6591191e0b1315131313131e2313154545114345341143b6b63313134434e5fd3314e033443440443434e13343438383e24303b5303e14e,0x233434e23434434334304fd55d40343b6b6334343034334334349351393341373343e357335b834303e415135453353e0113fd55e3fd55f3113e2153153e0543,0xe261203341393203e22262fd553323e02233134539136fd1f763363e163511331b113343e11b13133139330130334363e26363fd554303e41153e0635113113e,0x2fd1f86336336311b13e261393301303343e26363fd555303e4151fd1f963363e16353fd5603fd56131131136383313313fd56221033423031931153e0635383,0x8311311363e22262fd556323e022336fd1fa633638331133fd5635e00051205541595205527255b82452545224515455915545e1431315e2451143fd56453545,0xe04541595241275545e000552252452545224511531135e0451143fd5655345e145e0445353e113932412b4334322524323e022331514533533131353fd5663f,0xd5673113e05453e021055425051951153113e05fd5685fd5695114545e0005e02b4255b824525452245545e143345543553383e222a1203341393202fd557323,0xe022331345391fd1fb8338338313b133fd56a13e043453fd56b33fd4c4331b1133433fd56c3e0fd4c1fd521fd0de00fd551a22a2fd558fd2f12bbbbb622b61fd,0x56d94201204fd56e4fd1fcfd332fd4c1bbbbfd0b051513fd56ffd570131fd571b15fd572fd573454fd5744fd56c3fd5753e04141fd4c4fd575210fd57644240f,0xd577195fd578141fd5795931135445334114fd575f94fd4c2fd50dfd0df00fd552a22a2fd559fd2f22bcbcb622b6fd1fdfd333fd4c2bcbcfd0b1c2c2fd562fd5,0x633fd575fd57a3139320120334383e222a2fd55a323e02233115311334353f943113e0fd1fe83383e0fd57a3b0fd16a4dd4b04e1b044b0e0fcc44b0044b0b09f,0xccba4e1b04fd0b64b0fd57b4b04b0b044ddfd57cddfd57dddfd57eb5dd0fd57fb5dd04ddfd5804fd581ddfd582ddb044b044b0b044b0c14e0b044b04b04b04e3,0xfd365fd58344fd584fd585fd586fd587fd588fd58944fd365b1fd583044fd58ab6fd58b0fd58c0fd58db64fd58e4fd58f20e04b020e09ba20e020e0202420272,0x200b1200420202020e242242040e0204e10220022020020e22202242204242e3002042202020220e2422420e124e1002020400902020040b0022020020e222,0xe02020e02e14242e002242b420202420202022022020202004220e0420200b1200b0b0fd1013cdb043b04e2b0fd57b4b0b04993b004033f9f3e0fd590343b03,0xfd591fd5923f93fd59333b13b13344343cd3cd3cd3e5b04b044b033b0434b0343343fd594fd595fd596fd5973e4120c4fd598fd5991c44c4203c40e0c43b5622,0x62fd57cc42663223c41c44c4fd59afd59b1c43f72c43c4fd3366363e0fd59ccfc4bebec4114fd59d1fd59e1fd59f44fd5a0fd5a1f33fd5a21f0efd59c1fd5a3f,0xe663140cf03cfb501039f6513149fd59cc4cfbebecf114114fd5a4fd5a5f33fd5a63e0cf0e0cf3b56c0c060fd57dcf0663003e0cffd3376363e0cfcffd59c11,0xf0ef0efd5a7f0efd5a86611f0511b11e041e1be141c51c51e0c51c51e2ba1e0b514161fd580101e001311f3a1e0fd3381e131141fd5a71e1fd5a916141143313,0x4ca00100ca3b53ca0e0ca3b567760fd581ca066300393f9f1913433cafd3396363e0f33cccabebecafd5a0fd5aafd5a4fd5ab411411cacafd5a3f0ef0efd5a91,0xf0ef33166fd5acfd5ad2108ccfd5ae2cc08149cd141cd9fd104f33caccbebeccf33fd5aff33fd5b0481fd5b11844113e0cc0e0cc3b562262fd582cc2663223cc,0x3fa9cc3ccfd33a6363e0f0efd5a8f3311f3366fd5b2fd5b31e2b11e0fd0f114141fd365101e1fd50810131e0fd33b1e4411b1131e44141fd5b411be1441e041e,0x14fd5b51fd5b61e0fd5051e041e0fd0b61e2be14141e0fd5b71fd5b81e201e0fd0f412141fd583121e02131e0fd33c1e131e041e041413e0bf0e0bf3fd0f7a22,0xa120bffd5b9fd5ba1bf4bf202fd584bf2883bf202bf3b633bf1bf4bffd5bbfd5bc1bffd33d8383bf3fd594bf3fd5a01fd5bdf0efd5befd5bffd5c01fd5acfd5b,0x2bfbebf4bffd5c1fd5c2bebfbffd5c3bc4fd5c41fd5c51fd5c644fd5c7c9fd5c8fd5c9fd5c3fd5c7bbe10e0bbfd0f9fd0f9a22a2bbfd585fd586bbbb20bbfd52,0x1bb22b61bb4bb20120bbfd5cafd5cbfd16ebbbbfd33ebbe0fd0b0fd595bbbbfd5ccfd1041bb1bb4fd5cdfd5cefd5cf1f331fd5d0f0ebbe0fd5d1fd5d2bebbbeb,0xb4fd5c8fd5c9fd5d3fd5d4c9fd5d44fd5d54141fd5d6fd5d7bcfd5d3210fd5d8bcfd5d92bc0bc14bcbc141fd5dabcfd104f3311fd5dbbcbebebcfd5c3bf4114f,0xd5d3bbbce10e0bcfd0fbfd0fba22a2bcfd587fd588bcbc20bcfd50dbcbc202bcb6cefaabcbcfd33fbce0fd0b1bcfd596fd597bcbcfd5adfd5b3bcbcfd5c3fd5d,0x3fd5dcfd5dd3142c903c9b62103c9f931314c9fd5a411fd5dec9bebec9fd5d4bb4114fd5c7bf3e0c90e0c93fd0fda22a2fd589c92883223e0c9fd3408383e0c9,0xc9fd5c7fd5d4fd5dcfd5dd1e201e0fd0ff12141fd58e121e021311ce1e0fd3411e131e0fd0b61e141e3414e011be14fd5df11fd5e0141e141e0fd52311b11e04,0x1e4be4114fd5e11fd5e21fd5e31e041e2b11e0fd10214141fd58f101e00131e0fd3421e131e0414e01e1433030353e053535303e603393e0935353fd5e4303e4,0x5fd1ff53353e053e1fd5e530e034593993b554345b8305fd5e63b500343b13b5343430303b63900935e10ccfd2005fd34305fd4eb33ccfd5903003303030f153,0xb503e2b53e0b60f0150533b23003033fd5e73fd5e800fd5e93e255405e03003e00c350533430035e335953595fd5ea5a5b2545455b055b05c35533c355c333c3,0xfd5eb505454595b550505b559950c3d35c1c3054b2b15b144544050c3b65e29559554b05fd3444545454545b855b0565656565656554b05b845b8454b05b6454,0xb64b2b24c3aac34b24b20e0900fd5e49bbbbfd5ea3093990e19fd5ec9fd5edbbbb5de59954deb00e19fd591bb00bb3fd5eefd5ef030fd5f0f155fd5f1fd5f245,0x4fd5f3b033b63b6fd5f434334b63b60fd5f40ce3]) c l7 n7
 have l8_5:=lSF2 rd8_5 1906 rx7 (dH rP 5186 98 [0x900bbe209bbde99fd345fd346099bb4deb00e29fd4ecbb9bbfd59290e1bbfd5f50bb0e2fd5f6b5fd5f7fd5f800fd5f9b500fd5fabafd5fb0fd5fc0e3bbb40fd5,0xfdb8fd5fed3bb4fd5ffc1bb4fd600b0fd601bbfd602bbb400bb9e00fd6030fd6040fd605b600fd6060b6fd6074fd608b1fd609b1fd60a4b6deb6b00e0fd6060b,0xb4b600b609de004b00059300304053303340340e0ce3220e1a22a32003099fd60b9fd60cbc0e05099fd593022bc03b60320e04b020e09ce20e020e0202420272,0x200b1200420202020e2722720e19029bc9bc0220022020020e22202e17272e3020202e000220393113343b23fd5ec3fd60b3393193e0411fd2019539335393,0x343b013313e35353343fd60d033fd60e3fd60f3e51e1414191fd2029fcd119b11191b119b1ce141014b13191313131311b111b111b5101b5103131b24b244fd6,0x1011b14b2b8141b14434b2341b114fd611b101b110b1fd6123fd613fd61431993b6131b13b610301433b1300334b03e1f153e0fd61553430343e543e24343fd5,0xed3fd60c3343e0933495393343e253343fd616334034e03434340ba3034b5fd6174434e034403fd61844303443430303b634434e5fd3484e03344344334343cd,0x3cd3433fd6193e24e33344344343fd61a3443fd61bfd61c3343e0b63033933733733b533b53e073e057335b83fd5f5303e455335b053353e303c8303e4fd61d3,0xe0b6353353e0003e2c02232033fd61e33932033b53e003322620323e463b0539330e0330223e1635303e0fd61f3e0fd6203e203e2033933033b533030303e003,0x303e4fd6213e0b6303e003e0b5363630303e3003303e103e003e203033431b1319334311336363fd5fb30331b11334113653463313313e06353cd303e8fd622,0x13933fd62313b5339336b033593e06353fd624303e4033b5131ba336363fd5fc30331b1133fd6191136fd203633133163cd3e5fd62533fd0d736353e06353030,0x3e32233b53e003322620323e40e033022303e30220e132050fd62630902055b82527520025b25450050b0509055005b002253030e150e0334300350e05b40e15,0x3925755c12375e1300300545334350fd627053b6225005e027255b82b4525b25454b455b052250550e0c0c05e335455fd6283595545e045e0b85fd60157554fd,0x6105544545e145e14b05455305f1535fd62903e10fd62a5054350fd62b053b654533545fd62c4fd62dfd62e13933413b1334335b033593e2534303e453113353,0x53fd60237331b1133411453353b013313353343fd62f05405053003e00e233400220e135b6232b4520025b2545055005b0022533005c3305300220e14224320f,0xd6300fd63130902020024e20040b05090e0440224300f1530fd63200450330430030330e0303113343b23fd60330331b1133fd61a33931b131933fd63311fd20,0x4fd349335393343b013313e3fd62c353fd6343343b003e0433fd6353e3b63e0fd636313033fd637130339334b033593e2435303e3223113322b2203231131100,0x3312213303304344fd638fd6394e1394594e0b05300354453300340fd63a043b600f6b00fd5e74e10fd604fd30504fd60d4fd6114e4fd34a4e000400440303fd,0x63bfd63c0e23b63e0fd5e83c03c333b6b6b03b6343b6b6fd6053b60b63e20038c0c0bf384b68b6340bffd2058fd34b08fd4ed33bffd594303033b63b6330303e,0x2c0b6c0b630c0c00fd62d33c00b6ce33b633b6033fd63b220e1a22a2002b6fd613b6fd61bbb0b60ce00fd4eefd595022bb5020020430fd63d0300f1550fd63e0,0x40b00303e0430300ce0b6de004b000593003040533033400220e1a22a2002b6fd614b6fd61cbc0e0fd4effd59602020bc0e1b400c003b6003b600b6fd63ffd6,0x40de0bcfd6414b004c2ce0e2c00c00b6b60fd6420fd6430e0c2f6c00fd5e5fd5e9c2c0c0fd5eb0fd5f4fd606c2fd3060c2fd60fc2fd616c200bcc2c0c0bc0bcf,0xd206c2fd34c0c2fd4f0bcc2bcfd597c00c00e2fd6220fd62500c0c00fd62ec0fd62fc00fd6350fd63c223113322b22032311311334003312215393343b03e103,0x5334303003303e7fd10120032003e1f153e0fd64403030303e2223e222420323e30033022330303e11e421410121e021011b511011011fd6451e00131e24101e,0x101e0b51e1ba611401101e101101e231eb4141fd64611214411421e00101101e021e10121e0fd64711011011b1010e1422420040b0090ba202040e0204e10b02,0x20e022020e22020020e2220202427202e14242e300200b120042020202020202202020220e09ba20e0420e020e0202b420242020e04200b12020202020e24224,0x2040b000204e100220e022020020e22202e14242e302022020202201e724114fd64810121e0011fd0e510131e504411401101e021e101e241410144fd34e1141,0x414141141144fd0e510144141010114101b5101e101010440441414e11144004001fd649104401140e11004410e01b1410e01141414141b510101414e014e010,0x441b1001001b13010341e141410144fd34f1e04114310131313131e2313104404114300301143003310301579545050575054545750c0757c00547b157445780,0x508b6575e07575e07547574545454545e165656565656557454754545475c8447c04c07c084c84820040b0090fd64a203b50e03522520e12533c432233002072,0x2030b1db20304fd64b20200d920200fd64c32202003023e2022302e15b823272e23202e1322370077c0c0707e1079c04c0774fd4f1f2dfd55ef2dc800f2dc0,0xc00070070c0700c04007070e370c0c0700c077bac040e27c07c070e1c0c07707070e174c077b1c047b60e1c07c800c820e04b020e09fd64d20e120e1b020242,0x27200200b12004202020200fd1700e1722720e12fd4f2fd025fd55ffd0250220022020e320e322002022727fd64e27272e20202e102203454543435535e2445,0xfd43d45334345334b5f08544304d3344034434340d93034b6fd64f353535353e55b8454453343445b8343343a73e21fab11714141c017e01e3914171431c8131,0x4341317371171171171014103c81317b24b2447b111747b277ba141044734b23417147c001710c0737c031b5731313b61030174434e034343030374034e03440,0x3744303443430303b634434e5744334344334343c03c0343373e2474e3334434e0c8343734437c03e3954593430035e10cafd2325fd43e0533ca30033b4b40e0,0x30ac83c100343b13b534377303030303e5007500533b230e13033fd6503003e3f200e03722720e12fd4f333fd0c53fd61d22033920203432202003023e200d92,0x2030300b020203002e17fd65123272722022720202423202202202020202032023fd6523420203b1200378434893430303730e134c077ba30c073700343b1373,0x437b530038c0c07077870833fd0613b600c83303030303e27337300c0c000733c0370e0703033730703733c833b63b503073307b034303004340e0773e2b53e0,0x736636e1077670633cf30030e030c0730703373b53e0030300c06006fd65333b2730e1303373003e36633b500c836e10cafd2336fd43f0633ca3003e070b0303,0x40e030730033c83b53e070d930373004340030c83b503e2770076006fd65433b2c830e13033fd655370073e25b855750f730ed5b25b00e270e070ba0e370e25b,0x8b25b270ef41fd6560ef0035533fd17455f0435e24fd2345fd440453b034b03453344357b8ba3b1503b8737fd64e337b13b13733fd6513b83350b83b85035f04,0x3fd65353e2fd6543e0f0450a5704773ab80fd657503b843fd65834fd6593a73e20e13007ba003030e230e6330fd65a0e03b855c833fd1750e030e3533b030033,0xb403003003b83e0c8303033703003003e203e0003303003e317137e05334331137303317133733b531731c13373e1143173e600b23fd6583353b8334373303e0,0x43e654454344c074e13b530035447445b8330030034e47440e07704c0474e1fd65000704407700fd65570044fd659440e030300303033c123033723033b53e07,0x3e0003300303e478330e0223020323e3202337322303e0003e3033443344fd4413453e103c83033433733b53343e6433c83e400343753b83e3fd65b03e743513,0xb533713733b53e347335b83fd65c303e21813b1fd235fd44233113c8303113e1fd6523e0b61431b13e0003343d83e302060f3412063b50e132262262002633c4,0x32230e0690be0611001fd65d10440e136b5030e010010062262002633c4322330e1f34ba202420272002030fd65efd65f20304fd660202020203b503003220e1,0x30203e202230622620e12633c432232e16232e33202e132232260463b50e1362262002633fd661322302060f3402063b50e1362262002633fd59a32230e06050,0xe1fd662fd66300fd664fd6650ea590e15ba5954545b800c445900549b15994590e18b6590e15f005957575fd08000c4fd208590059c4fd52959c4fd59b590e18,0xfd0815050e26060e3750575750080fd6660fd6670e180080f340b03b50e03622620e12633fd6683223300202720272002030fd669fd66a2030fd66bfd66c2020,0x20203220e130203e2022302e16232e33202e13223900ba977fd66d0fd208b09ba09fd66e9fd66f900fd6707070e2ba0ba0e3770fd6717fd6727b40070fd6730f,0xd6740e1fd67500fd6763b50300300ba3220e13e20223020e12622620e12633fd59c3223202e07200230fd677fd6782030220202e26232e33202e132235924542,0x75720e0272002024272054275b1242b42020275fd176007552252775725b25c4522c457227020707260600b42207202e005252e002022b2272e1b422b220040b,0x40fd679203003622620e1263343223300fd67a20242024200304f0220202020322020323e22232e16232e33202e13223]) c l7 n7
 have l8_6:=lSF2 rd8_6 1906 rx7 (dH rP 5280 67 [0x313fd65efd6623fd669130e0633fd59d633c433fd6773b23b21123021033fd67b3343e110313e7623263fd67c23237232023202232233223200fd65d0fd65f0f,0xd6630fd66a203b50e03622620e12633fd67d3223300fd6782027202720030fd67bf02202020203220e130203e2022302e16fd67e23272e23202e132231fd1771,0x1b11b217101fd237fd350fd44311fd4f51b11b11fd59e191419143101313131b13fd67711b5101b5101b5101b5103fd67f131b107b20b2fd680171b1b27b2b8b,0x1fd681141b1b24b1b03003001b110b1fd682001b110b1430031003fd68310301b13b610301b1b5f4a00fd0dcb5f1877fd0820fd209fd238fd351fd4440fd684b,0x1b1fd685fd61f00fd0837070e0fd0dc0fd6780b50b500fd6860e0fd0dc0770fd687fd6887b17fd689b40070b10fd6820e1fd68a00b163c43e0b13e162232302e,0x32233434fd6643fd66b330e0633fd59f3e043b23023033fd67b2303e203e562322320322363fd68b33fd67b0db3e162232302322320040fd6600fd6650fd66c,0x203b50e03622620e12322330020242027200202020203220e130203022302e94434e0343430303b54434e034003b144303003430303b630034e104e0fd445044,0x3434e030033030303034303b5303e10440443434e03003003fd68c304430033430303fd68d4e200b54e10fd68c40400fd68eb5004e204fd239fd352fd4460fd6,0x200047040e7470b40040e120040b0090fd68f203003622620e12633fd5a03223300fd69020204b020207fd6912002030b1db20304fd692200322020323e22232,0xe16232e33202e132233f3b0e03a22a20e12fd4f633fd5a132233920203432202003023e20022030300d920203002e1a232e002272b4202024232020220220202,0x2032233420203b120039203420302030202b42024202020202034203b1202003003822a20e12833fd5a23223322020323e2022032e1a232e002272320202202,0x322320e123b50e03622620e12633fd5a332232300d92030202e0b4200230fd67ffd686203022002020322020e030203e2002e16232e33202022023223566456f,0xd6716e476e225066fd69326065435b863645e066b2fd68066446a6a306036b5033576567332762e03620263fd6946b32332b36b27363612033413b13203e2627,0x32e03223313453fd67213676363e063511331b113343e117313e022337313fd0f1fd6663fd673130e0633c43e043b211331b1133fd68c33f023e110313e5b236,0x3fd695232372323032e132236c4c46b10b130036226332232230404fd6670fd6740f750e34070e1b1fd68200440e9772323e022343483fd675330e03c463e143,0xb43023033fd6962303343e0fd6833e043e203e62622023223e02233c43612033fd69713b13203e327236fd6982032e03e013fd10283fd676130e03e043b21133,0x1b1133fd68d3e11031330332320090e840e070e8b10e040eb5e10e359590e270ebfd6990e85c05c00ef50409005b855750e35b25cf0efe070e8b10e040eb5b8b,0x25b270ef003464346434b534643464e0b13003430303b630036e10446fd44706334300330303030330434303e104606334300303343003e21e1b21c01010e01e,0x390fd69a1010140b03101313131311011011010101031310e1b211b207101004300301010e11010e030031b5031313010301030034e10e534340043343003303,0x303030300300fd67a3030303043e20e334340043343003003030e1303003003304303030303e290034003003c100340e234303b53030030036e10e3633fd5a4,0x30033b503003003003303b53e003030e1633b23003033030e13e3003722720e12fd4f733fd5a53fd621220339202034322020323e202203302020302e17232e3,0x720202423202202202020202032233420203b120030038c0c070e330040930833fd5a63b60e0337030030030030300300fd690303303fd69b3303030030e1300,0x40b0070fd69c30733c0300330e230033030e030303b130343003e3b50fd67a303436363b5636fd69d30b5b530b503003303033b5030fd6993043400baba34303,0x3043b53e0fd69b6e10fd20bfd2406fd4480633fd5a730030760633b23003033fd1073003e22300fd69020302020202e0b42020220023fd69e2032003b5030032,0x20e13e20202300622620e12633fd5a832232e16232e3320202202322356656635406036b50505664665b8556b26467676e176e0306036b5036fd653366557b26,0x763307606b2360e063fd69f6b36336b36b2713c1330130334363633b53e0033637303e41153e0635113113e276363631173e3633730302233c132032b4330332,0x2300303e2223366300332032b4330233233223030303e30e03e11103e0030113310133033431031b53303e100633cf3031103303e1b53e1033b2363fd6a033b,0x23703e003e7440e03b1b50e0f46040e07040e040e0b10e46cfcf630e1fd6a13b56c0c06330030030070e5fd1070e0770303e00030303e00303033433033b5330,0x3e5003cf63303e003e0033b53e3c0633003e613b533013033b53cf363e003e0b533b27336fd6a230303e21103e0030113113e2003031103e103e214419101014,0x14541454104419401014141419401044191e045151514591141e04515151516161e04141616154545114545441148fd6a3fd6a484141141414141b5101014544,0x10441c140101414141b14010441e151515145fd44a1e251515b515416161e261615454541144545441147a7cd4141e2414101fd25efd353fd44b1191419141e1,0xcd10171410b510b511b5101b510110b11b11001010470b1b8b1d3141c144b1b04114cd004e10411440e1141b11010cdb610e01b1410110104b010109fd6a5101,0x101010241027200101b11014102010201e14121210e01e201210121201001e201212e14112e3011042e101213464643430036e10446fd44c06334300334b534,0x643464304fd6a6340030034b130303030334343e204606334300303343003e21e14121210e01e231211910101431212131e2301201101010102e14112e002242,0xb410102421102e201010203412011410101b1200191414191b510101b51b14b14b014c3b1b8fd6a710b1fd6a81b10010101b1143441e1414101fd25f8fd44d1e,0x2310131313131e0b11b113b513b5104fd6a904114304034011430033413415656010460fd6aa166006032010b130412065b82627520020e022031310e160060e,0x114300360e06400611653421751c12343113006461143003565646e05225276200622fd6a904600660e036533161463e1412b432413b132252cd323e0223313,0x13e203c8303113e00063e0011623001b12100343113e00e2114005656e0006035b8232b4520020e0220330060e06430633cd83313463fd6ab100303e02273201,0x3b133412020323e0223313ba33b513e443463fd6ac330331b113343303e0f47bbfd6a3bb006101fd0de0a22a20020e022030412032010b100fd0de030b51310b,0xa60fd6ad004040303e041010e114106fd10823001b12100343113040633011400f35bcfd6a4bc00fd6220fd0df0722720020e0220e0fd0df0e03003311033421,0x31b123031133030303113e1cd83003e022cd20323e0223e4031991410101b55914541b8501fd6ae5910141ba10145910501b6191e0b5515151fd20d591e0b11,0x9159151fd08451516161e2616154545114545441148fd6affd6b0841415f7655f045595459545e24fd2605fd44f454545454545045b5b8f08505b5545b54565f,0x46fd69d565656fd6b1565f045b5b550f01d35c17054b2ba50445b6f01050f01b65b8454f0854b15b1454f085b844b2b247a7a4b24b2b500b5fd1a577fd0850f,0xd20efd261fd355fd4500fd6b29c54c59fd6b34c5b1b1c5fd62400fd08670700b500b50c5b500c5400c500c50e4770fd6b4b874c5c174c57b17fd6b5007b5e00b,0x1b10b1c50e5c5bac54fd6b6b60e1c5b6c500b10fac0e1722720040b0090fd6b72020e12c5b1b1c50220022020e4fd67a2020e320e32200202427202e17272e30,0x200ba20042020202020b12002e102203f770e03a22a20e12c533c532233920203432202003023e20022030300d920203002e1a232e3b420202423202e202020,0x2032023b13420203ba20030038c38fd0870fd210fd2638fd4510833c5398489343003303030303e24303b5303b533b530c3fd6b80c533c33b6c34c3b83430030,0x33c530b6fd6b9003b63003343ba303033b133b13b5b5363633b50d930343b5636fd6b130b530030033b50303b53b500fd6ba36e10fd211fd2646fd4520633fd5,0xa9300330434030fd6bb3b50343033043baba0f0160633b23003033fd6bc3fd6bd00fd6be3e256656012060fd6bf10b50205627265b820020e022060010fd0eb6,0xfd6c016600310ba30b510e06f080060e360e0114300360e06b20015c162712765c15665665225276200622fd6b86116361ba163b50064611430036676e07660,0x4670660e056656e1715b1616456c567556a6c56e016146e0316ba36b5136364c5665546c5110fd6c16064360fd6c2063fd6c364611646b2436353313b532b41,0x2b433b632252fd6b5323e0223363161fd2676313ba33b5163cd3e503c8303113e00063e021006fd6c420e01b50116301ba103b5330e211400566560562b4265b,0x820020e02206066003036f080060e46b230634e204224c50f0220020e022040010fd6c560fd6c61004404310ba30b510040e3460110430030110e14e70c5b10e,0x1b100c56116434141436446110030034e0fd45344c5fd1074004fd6bcc544010100]) c l7 n7
 have l8_7:=lSF2 rd8_7 1906 rx7 (dH rP 5244 59 [0x3bf383e022712033fd6c713b532020323e022330313fd0ed63fd6c81003003313ba33b5103e4fd6bd3e043f0863fd6c9330331b1133fd6ca3303e0fd0debbbbf,0xd6affd0de0a22a20020e022010b5020120c50fd6cbf780e061010c800fd0de0e230b51310ba60fd6cc0040f080303e04101002100c5fd6cd20e01b5001fd6ce1,0x6fd0ed301ba103b5040633011400fd0dfbcbcfd6b0fd0df0722720020e0220f790e0fd62500700fd0df0e2fd6be00300313b532012033b63c9383e022a20323,0xe0223311033b5131ba33030303113e10e1303e60334343e04343c5303303e444fd454316143cd3e04131343e44633fd6cf03e01e033133f420113e01ba133b50,0x3030303e01134343e022420323e022330e0340303e5031130090e840e0c80e8b10e040eb5e10e359590e4c80ebfd6ba0e85ca5ca0ef3040e090e7b50e8b10e04,0xe95b855c850e35b25ca0efa05b8b25b2c80ef40c877c80e490e24fd4f8fd52dfd560fd5aa0e2c80ecd90e8fd6bb0e9c80d30e240b0c87c870ef2040e0b10e2b,0xa0e820e04b020e09fd6d020e020e020242027200200b1200420202020e2722720e12fd4f9fd52efd561fd5ab0220022020e120e22202e17272e3020202e00022,0x1e1b21c81010e01e390fd6d11010140b03101313131311011011010101031310e1b211b20c8101004300301010e11010e030031b5030131030103010e034003,0x43030030300d9003400340030e0303043030303030034e10e3433430033030303030303043e20e1433430030303003003303e006e153c120e2237320e023b400,0x60633b230e163750060022502020e020026060e06022060220060e35656e2fd26d6e235406036b50505664665b86c8676b26455306036b5036fd654366ab265a,0x65330fd6d2606b2360e063b66b36336b36b2fd6d377363613b533013033433b53e003363fd6d4303e4151fd26e6363e06353c837311311363cd33133133633fd,0x6d537310100633ca3e003030303310133033b531031b53301130303303e1b53e101331b2363fd6d633b23c803e003303e3b63e0036caca64340e3fd6d73b530e,0x1fd6d83b56776330030e1fd6d93b6f6b0040e1fd650040e240e0b10e2fd6550e3fd6bc0e2fd6d3fd6d503030e13b60e0330038c0c0730e130e3833fd5ac30030,0x303300ba303030e030e03e270300330030303003003303fd6bd330e130e1733c00e03303300330efc0f6c0e57c0c070e3fd4fafd530fd562fd5ad0ef0070ebfd,0x6be0e27c07c00e15f7a00c8559242b45452252b4b45b425b25cc52285b5202b4005b522b4020b40b4260600b4220b4200202b42b420542b45b1242b420202420,0x2e005252e002022b22b42e1822b20e1822a20e12200409208cd8fd5af0220022020e1220e220e32202e20242b420a2cd2e300202020202002200b12004200202,0xba2002200f7b0e1822720040b0090f032020e128cd8fd5b00220022020e4fd6902020e320e32200202427202e17272e300200b120042020202020202202020,0x2201f7c11b11b218101fd2738fd4561e0b111fd5b1191419143101313131b13fd69e11b511b511b5101b5103d9131b10b4b20b211b2b2b8b1fd6da141b1b24b1,0xb0300301b11b1fd6db001b110b1fd6dc30031003103013410301b130034e104e0fd4570443434e13434430033030303034303b5303433b53e20440443434e133,0x43003003fd6dd304403fd6de34430033003430303b133030356656625066fd6df26065435b8636456a676b264556e3a6e0306036b5033a6655a332a62e036202,0x63fd6e06b32332b36b2a7721033423031b131153e06353cd3731131136363e262a32e0322336a636cd3311332233a37311cd3e043b23030331b1133fd6de2303,0x1b121033fd6e11130e0633cc03e5113b2363fd6e22323b4232303302e133fd6e32320320e0fd6e4fd6e520e044040fd10a0e040b40e3b1fd6db0044006cccc63,0x36226332230202fd6e63fd6e7fad0e8aa2323002e00020fd10b3002e20022020223233f7d0e03822720e1220e12833fd5b232202300ba30202003023e12202,0x2e2723220023023023202200ba202020020ce0e02e3002020202020020020e020e02e20020200fae0e1722720e12fd4fcfd533fd563fd5b3022020e120e12e1,0x7272202034383e0438303033b13e40e0386303e7262202330223e0223e0f4231183e043b2303031131138363e32b4236fd6e82032e03e00e1331130330323220,0xe220e0220e0b00e120020e222020700b0d5200200fd6e92004202020205b0252724020205b82527202e0020e125454022020202e10220220e150455c12527520,0x25b2540220e32050b002055b82527520025b25b00220e550e0fd6ea040e150e0570e2590e15b55954545b000445900549b15944590e18b6590e15b0595bd5bd,0x5b0004b05900594b0594b0590e14b05050e26060e3450545450040fd6eb040e140080e2b00b05c1227520e125b25fd6ec022020e220e0220020020e222020720,0x200fd6ed200fd6ee202020202bd020205b82527202e0020202e10220900fd6ef9bdbdb80b0b09ba09fd6f09fd6f1900fd6f270bd0e2fd6aa0fd6c00e3bd70b8,0xbdb8bdb400bd0fd6f30fd6f40e1fd6f500fd6f6390034003003700340030e030e034303b5303030303030035e10e3533cf30033703003003003303b53e003030,0xe15fd6f733b27300303303003e20e120040b0040fd6f820522520e125454022020e1ba0e0fd6f920e0220020020e222020420e1420200fd6fa20200fd6fb2e15,0x252e3002002e10220010fd6e9fd6ea0fd6ed1b2700545431310e6b2002002104044300340e05b2b85b25b2b8252b27002e00202e102201e1414101fd278fd357,0xfd4581e39141914310131313131e001101b5101b510313104b204b8b111b14b1b2b8b1d3141c144b13003001104001b1104430031003103013b610301b110104,0xb010109fd6fc1010101020720010b1102010201e15121210e01e2312131212131e231212e15b111272e2101002e1312154450e140b145c1242752002e0022004,0x440fd6ee0440e8400200420e340e054b854002e14e70e14b54e5004b1440e2440e14b64004e204e0fd45904e20044fd6560440e240040e44404e40040040040,0xe140e14300320040b0090fd6fd20522520e12533bf322320300ba300fd6fe20322020323e2223207fd6ff2002030b1fd70020304fd7012002e15232e33202e13,0x2230e1af4c22b4a20e12fd4febbfd564bb02200920200400220020020e22020e2d92020e1ba220202afd7022a2b42b40220202b40d3202024020202022022020,0x202002020fd7030420200b120020e04b020e09ce20e020e0207200200b1200420e35b8227520e125b25bc0220e0220020020e22202202025b82527202e002020,0x2e1022039203420302030202b42024202020202034203b1202003003822a20e12833c93223322020323e2202302e1a2322b42202232020220232023b65e3b85b,0x855b855fd704554fd2795fd45a454b054b054545b855fd6f755b85b85fd705b8fd7065656565656565e0b8b8d35b15c14e05b2b8b15b14b85b3fd7025b8b35ab,0x8d35c1b3b84775b8b3b85ab8fd707fd7084b2fd709b24fd70ab3e14b24b20e120e125b822b4520e125b25b00220200200220020020e2220220b4d32020200202,0x2200202022b4020205b8252b427020202e10220010fd0f2fd6eb0fd6f31b2700545431310e6b20020012104044300340e0b2b2fd709b2b25b2b8252b2700202,0x4042e1022054450e140d145c12427540220220040440fd6f40440e8400200420040e140e044fd70a44002420e022040440fd6f50440054543030e540023004fd,0x70b20e0340334300340e054b825247440020202240022454450e1120b20fd70c10b10205b2272b25b82002e040010fd10380fd6f61b2b40031310e0b20e01143,0xfd703003b640e0b2b20040d84202579275020572024242720272420247b127442720202b45e272257247572545452245225256265656225272e075252e072b,0x4227242e14228275459243b500735225277572533c432233772020242720272420243b127342720202b43722072073723373b533b42237202e005232e0020223,0x272e132231e14121217e01e39141714312131212131e3710171031212e1471172271410242e217147201410272e11c1731212b41020174e222424e07224e224e,0x322442242c0b22244047204e1b222c0272e0420242424e02442e042b42202720242472442e14e02420202b442240e1722720e12fd4ffbcfd565bc0fd627220e0,0x9202004022020020e3220e12020e02e172722722022720202420202202202020202002020fd70d0420200b12003003822727787227848924833bf3b622b43322,0x2032273037203e272273202e0020200277fd6ff24723227202702202720242327227227243b1273427b432b423b62207fd6ff20202020202020202200202020,0x5b8252b40020202b405b8252b420202270e220e125b25b0022020020e222020202e10220b21173113004e0217124754421451c12b2730037754540060600440,0xb2b25b2c1252b27002424e02e1b422b254424754c124e37007004e02474244b4007544560065427245c14b222422b4470e0440440024247b4224e13003004453,0x424754c1234433430034b4545460600440524754b82002b424224b24224]) c l7 n7
 have l8_8:=lSF2 rd8_8 1906 rx7 (dH rP 5532 108 [0x15c1b227127b25c1544560065b2272b25b82b4b22e044b21183113004e01143b20fd70d0b23b6b4b4044040d804424254459505054545454545044594054e154,0xe1b0594050445e245e0454459454e054e054545e16565656565655fd704454454545445fd70e4e28fd70ffd71084e1545454545e6445fd45c454454454545445,0x4f04f08504fd71154404e054e00fd7125044fd713fd7145b85e045b8454e254e05445b8465656565656544fd7154e07a7a4e15e5035b153545656565656565e6,0x45e035455f0455435b853545656565656565335f09575435c8fd716553fd71754533545b24395434593443b550345b8305fd7183b55034303ba343b530303b63,0xb5545f04345e24fd2845fd45d4533434533b554345b83b55f043b55f04343f043b5343b53f043b53f045fd705454f08533434f085fd719343343c873e25e2f04,0x4ba5b85545656565656565545454545e2445fd45e45445445454544544fd71a544fd71b4e054e0fd71cfd71d54e0fd71efd71f5b8454e254e05445b84e0fd720,0x4e0ae14e1b544fd721b544b8b5fd722b5fd7234f04b54b5fd724b5fd7254e1f874fd285fd359fd45f4e2fd6294fd0c94b8fd7064b84f084e1b84f08b8fd72644,0xfd727fd7284fd729fd72afd72bfd72c4fd72d4fd72e1e2b11e04544ba1b141441441341b131e151515145fd4601e0411431513143413131e231315454e134453,0x441b11443aa331314e1545afd4615454e174fd711f094fd71a4a465654454454474704e1afd72f44afd7305ab8545ab8454e5a554a4e1a4d14e1ae1faf474e27,0xf514fd286fd35afd35bfd462fd4634a944fd73194e3fd62a4a47447e2ab570f09b57047fd6c14fd6d27a77b8d347c14c1ab8d3d344ac140c14e1a4d1afd7324e,0x3d17447a7a44d1b17044ab6a0a0ab64a4fd73354e175fd734655674d1b35b14e15e0474d14e17a7a4e15457fd4644e004074fd71b074e0520754422442024afd,0x7355b3b85424424b3474e020e04b020e09fd73620e020e02024202720020e0b120e04b020202020e2422420e1fd35c0fd46524e10220e0220020020e22202022,0x724242e30e020042e102203553345454345e2445fd46645334345334304ba3b54fd73730353535353e5544304d3344034434b6d85b8454453343445b6343343a,0xa3e24e2a44545454544040c84fd71c0a465656565442a42e05445204afd7384ab6b34244254e05b3b8454e05b3b14a4ae17a7a4e55e445454545e2445fd46745,0x44544545454504fd7125fd7164fd71d505b85545656565656565544504fd72f54404e2fd738d85b8454e254e05445b84e0fd7394e0ae14e10e1422420e124e10,0xfd62b2020040920200400220020020e32020e22020e02e142422b42020242b420202420020020202020202020200420200f1d0420200b1200fb0004e204fd287,0xfd35dfd46804e1fd73a004c8fd65704fd10c0e240fd6c20e34b404e1b40040fd73bfd73c04fd73d0e1400f1d2004200420e1ba20e1d920420202020e04200fd1,0xc0e1522520e1254540220e0220020020e22202e15252e3002002e1022054456556a4054e1a5b87aa74e1554e2a445454384fd71334fd71e4336565334a4a445,0x344afd738544a4433454e05ab84a4ae14e1544565564fd7384fd10c54e05b8ae14e15e245454545e2445fd4694544544545fd0cb4fd7145fd7174fd71f545b85,0x54565656565544544fd730544fd7354e05b8454e254e2fd73e4e0394434893b530303b53b14b6034c3b6b8fd73f30afd7403b6a034303b13434434834e184fd2,0x888fd46a443343b6448fd0cc34343838383e2b63fd0cb3fd6e03b6afd7074a4d843343b644b6d8c3b8b63443343b6afd741afd7423b6343fd743343b6b644fd7,0x44b6fd0cbb6fd745b64d84b8fd746b6fd747b6fd7484fd743b64fd18a4fd0cb4e2f524fd289fd35efd46b4e2b844b8fd694fd0cbfd69ffd0cb4fd0cbfd6c34b8,0xfd7084b84d84e2fd749fd74a45e2b85e0fd74b55b8b8fd73f5b15b65b8b35b3fd74c5b2b8b15b14b84e05e2b855fd70e554fd28a5fd46c454b054b054545b85b,0x85fd719b8fd72656565656565655afd7325b8b34b4b45b6b3b85ab8b64b2fd74db24fd74eb3e14b24b241414fd46d4e15454314b134fd7271334b2b246565110,0xd1404e0b27340fd73b043fd749b244141b145b2b8454e1b244b24e3b24b24b2fd74fb2ab2b2474e674fd28bfd35ffd46e4fd75044b244fd62c4a44b20fd715fd,0xdcb2fd72040b2fd65844d1b2b27b27b2e27b274b1b140a470b2774afd7390fd73c40afd73eb2fd7094b24d1b2fd75144b244d1b0b24d1b2fd74d4e17a7afd75,0x2b2ab254e1b25fd7536556b24d115b14144544b24d1b2ab2a41414744314034fd728133112742e03420243fd74ab2421124b24b24edb04e004e7d14ef20fd46f,0x4e404f024e004fd6594e17e1fd6d37a74e104e204e00fd73d404e0fd70a4e5fd74e47a7a8bf8a547457fd754477bfbffd62da30703afd729033657f0467fd755,0x57733520a7fd7565747202772e03a202a3b6547457b84b3b32332b3b37747b2fd757b27447a7e0a77abbfd70fae0bbbb5454a0a0c8afd72a0ab46afd758565af,0x4aa2aa2e0aa202aafd7415a4a20520aafd759b3b32b4a2b3b35ab8454a4aa7a7ae04b24b277574e075fd10d65562507afd75a270754b35b84b34457747b2fd7,0x5bb27447aabcfd710a77bcbcfd62ea70707afd72b07e1a72772e0aa202aafd742b3b327a2b3b37e2a544565563542a03ab62505b34e0b35b8aa4b2b24778c98a,0xe0c9c930a03afd72c03e12aa2e03a202a3b6b3b32332b3b3aa7a7a41414a445b2fd10d454e0314034fd72d1336565112a42e03420243fd7434b2d8b2421124e0,0xb24541451b14b247b2b2a4e0b24b24454456556b24b454e1b25b8b2fd75cb27b24e11414fd47044314b134fd72e133110fd7334044340f1d043b6b244114e1b2,0x4b244b2441441410101b554145414501fd75d541014144b0141445410501b6191e04541514514591e044141459151451516161e2616154545114545441148fd7,0x5efd75f84141141414141e151515145fd4721e2315114b534103414301b13410141414103410301b13413143131e0414131315454541144345341143c8733131,0x4e9fd4734ef307e14b5404e004e1fd6d47a74ea04e6c14e47a7a404e4b640404e30e1422420040b0040fd7602020e124e10220022020e1ba0e0fd7612020020e,0x2220202424202022424424242e20020e04b020e0420202020200420e02e10220191414191b510101b55b1b8fd73f10ad31c1a01b4b43441e1515151fd28c5fd4,0x741e2315131313131e231315454511434453441143aa331313003422420e124334322334202034322020323e2223300d92020300ba2e14423242422022420202,0x42302002e202020203202343420203420010104b010109ce1010101020b41020102010b12001e15121210e01e2312131212131e231212e15b1112b4220224210,0x1002e1312134434e5fd4754433434e2343443343438383e24303b5303e14e23343440443434e134334304fd76240343aa33434303433433434b11e301014b1d1,0x104414401014114b1b01301031e1414171fd28dfd360fd4761e0411431a131313131e23131b24b24b2b114144b134b234e03a7331314e60404e204e00440404e,0xf10b14edfd4774e67e1fd6d57a74e57a7a3bf383e2712033413b13202732e03223313453fd7631773bf3a313b133fd76413e043453b83322337331b113343e07,0x73e0abbafd75ea00c8aa2aa2e0a22a1ab14201204a4aabbbb51513afd765131ab1a22b45ab8454a4aa7373e041417721074424071b15714175fd10e311354453,0x3471b117447aabcafd75f7007a72772e0a22a77bcbcfd62fa77a227e0377313c13201203343c9383e2a2a32e032233115311334353a3113e0aa3c932233a3373,0x5b492b450205b52024242b4202b42b42024b4b12b4442420202b45e2b4225b424b45b4254545b4224b452252562656562252b42e0b45252e0b42b422b4242e14,0x2282b45424593b4b52020242b4202b42b420243b12b4342420202b43b500c8352252b4b45b42533cc32233b4220b420b43b4233c83b533b4223b4202e005232e,0x202232b42e132232020202320b4ba202e00232020030033b622b4320e12533b0322330220320323e22232202023b6232b42b4023202e13223c800bba22a2bb,0xb4e02a9242b4a4fd500bbfd566bbb422bb72202002ab5202b400c80c8002202b4022b4202b4b4d32420200a2a2e002022b4b42b42b42b42e0b4a42b4ab1242b4,0x202024b422b420e04b020e09fd76620e020e020242027200200b1200420202020e2722720e12fd501bcfd567bc0220022020020e22202022727272e3020202e0,0x2201e1412121b4e01e39141b414312131212131e3b5101b41031212e14b411b422b414102422422421b414b4201b4102b42e11b1b43b4121b42b4102014243,0x424342430203b520242424202b424203442420202b43443422424e0b424334322332242cd323e22232b42e04e02342e042b4223b42442e134223b431b41b4b45,0x33431313e403b430321b4123b433b621b431c123b43300b2353b82323b443e02323432e132235445300343442b442443b6542b4245b8332232234e2b4fd6500b,0x40e3b4b40424b4424e1004e0004232322054200520e450e2c30400220e155b6252b4520025b254022055b855005b0220e15c30050390e13430035e10e3533ca3,0x33003b500340030e030e034303b530303030303b503003003003303b53e003030e15fd74b33b2c8300303303003e20e1a22a20e1220040920fd503c9fd568c,0x902200220200220e220e32202022b4220242b420a2a2e3002020220202200b12004202020200220e27f3c227720040b0090f032020e12fd504bffd569bf0220e,0x220020e1ba0e0fd7672020020e222020240270fd6ff20202027027fd74c2727202e0020020e0b1fd76820e04fd7692020202020202202020220011c33113e00,0xe12002104044004b2c3005454330e35b2b85b25b2b8252b2b4304320202e102201e1414101fd28efd362fd4791e39141914310131313131e3b5101b510313104,0xb204b8b111b14b1b2b8b1fd73f141b144b13040340114001b110b1fd76a30031003103013410301b104040e240e24b1200420e1440054540e554b62524b454b8,0x5400402020220220224004e204e0fd47a04ea0044fd65a0440e244004b5004040e34404ec004004fd76b004404040e4440e14b140e14]) c l7 n7
 have l8_9:=lSF2 rd8_9 1906 rx7 (dH rP 5093 66 [0x11fd0f33113e00e12001210420e01b12100b2fd76c00b2b4005454330e5b2b2fd74db2b25b2b8252b2b430432024042e1022020e04fd76d20e04404040e240e,0x1200420040054450e145b8242b4540220220440e544fd74e44004024202204043003e00e24d803340044005454330e353b62523b444304320202240022404401,0x183113e00e211400454450e15b22b42b25b82002e040b28003300b2b230434202022020e1fd76e0e0fd76f2020020e6220202424202e142424242e30e14f2800,0x42020202020020e1420e02e14e1022002207040e2b004040fd6c50e34704e5b400404b00b0ba0fd770040e14e1b0004400fd7710e0590e154545454540044590,0x54e054e0590e144590e154545454540044590054e054e0590e1445050e26060e34505454500404040e140040e14224040b020e124e10220022020e1fd7720e0,0xfd7732020020e2220202424202e14242e30e1420202020e0420e02e102209004e204b09ba04e190047040e240fd6c60e34704e1b40040fd774040e1400fd7754,0x22420040fd76e040fd7722020e120e14e10220202424202e10020204242e30e2fd67a004f02202020202020e0420e02e10e22200220390034003003700340030,0xe030e034303ba30303030303b50e1346e10e3633430033700340030e030e034303b53030303030e26334300303303003e20e2220e1ba20020e2220422420040f,0xd76f040fd7732020e124e10220202424202e14242e30e1420202020e0420e02e10220b50407040e240b50e24e104fd28ffd364fd47c04e1fd63200404704e1b4,0x40fd776040e1400fd777542454245720e02420020242720542454242b420202450055225244572545452245220200260600220202e00542524220202247244,0x2e142241101101e2212200ba10412121e14121210e01e231213121210301e231212e14112e20042e1312110104b010109f13101010101024102720010b110201,0x201e14121210e01e2312131212131e231212e14112e3010e042e131214e10e14224040ba0400220e2422420e1220e120220022020e0f0200202002022020224,0x2e700220202e24e70e14b54e7b10e0440e14b64004e204e0f1a04e20044040e240040e44404e400400440040e140e143003422420040b0040fd7782020e12433,0x43223322020300ba300fd7792020323e222320240b0240fd77a202e14232e300304fd77b20023202e132230e1422420e124e1022009202004022020020e2220e,0x2020e02e14242e002242b42020242002002022022020202004220e0420200b120020e04b020e04ce20e1ba20e1d92024202420e1420e3422420e124e1022002,0x2020020e22202e14242e3002002e1022039203420302030202b42024202020202034203b1202003003422420e1243343223322020323e22232e14232e0022423,0x20202202342203010fd77040fd7741010440fd47d14e5310b130fd776131310e6440044042424b1fd77c2424411040b1fd77d30032100440430032202200220e,0x2422420e1220e12fd77e4b140220022020e0fd0dc002020020e2220202272e27fd77f27272e20e1fd780fd7812202020042e102201e14141014e01e631013131,0x314341e63131044041144b1114430034e2b1fd7823003100313131314e10e144242b14fd783b10fd7842002e040010fd77140fd77510044310b130fd77710440,0x411043003011042021e3b21410141e443101e1fd3661e1b1119131e4fd750151fd7851141fd786fd77e1e041e1fd78781fd78811991910101b55914541b8501,0xf5d5410141b110145910501b6191e0fd063515151fd216591e0b119159151fd08851516161e2616154545114545441148fd789fd78a84141e54141fd365101e3,0x910131e0fd3671e2411b131e44141fd78b11be1441e041e14fd78c1fd78d1191419141b511b11616101fd2916fd47f1e231011b5b53b514341b1301b13410141,0xb5b1db101003b510301b1313131b13b51e00b11b5103b5131b10760611b23003011b130033131b21fd78e1b21d11fd292fd480545431313131b2b26565110d14,0xb24d11b2104e13003b2d1b2d1b2b2fd7511b21b1b241b151c14b2d13d1b2374b24e0b2e0afd78fb2ab25e295459545b85d15d15b854fd2935fd481454545454,0x5b5505b5505b85b15d15b16565656565655c1c150ad1544054b2b150445b6a050ab65b84d15c14c15b84b15b14d15b84d15b84d14b2b247a7a4b24b21e1b21fd,0x7901f531fd294fd368fd4821e3fd7851b11b11fd78b31fd08a131313131e0b111b11b11b11b11b13131b2fd791b2d1b2fd75111b1b2b2d1b1b03fd792b23b1fd,0x77fb11b1e1fd793b13fd794fd79531b1b131b13fd79613fd7971b13fd7981b1f4bb1b1fd089b8fd799fd79ab8f3efd217fd295fd369fd483fd4bdfd506b1b1fd,0x5b4fd634fd646fd08afd08ab8b1fd79bb1fd695b1fd6a0b1e2fd6d6b1fd6e2b1b8d3c1c1b8b1b1d1b8fd79cb8fd79dfd77cb1b1fd793fd79efd79ffd7a0fd7a1,0xfd7a2b1fd7a3b1411431134b24b241b114d1b2d1b1d33b2431e171fd296fd36afd4841e3fd786141b11431b413131e071171b1171b1173131474174e23b47317,0x731b43b413fd7a41b43b41b111011011010110212720010b1ba1201021e1b2121210e01e2312131212131e231212e1b2b111272e100b12e13121411431134e10,0xe03003414e0fd485fd48614e1313100b10b104e4b1fd7934e204401b13fd7a5fd7a630e2fd7a700b1411431134e6b1ba34431e14141e631413131e0b11141e13,0x13144114e0b11144344314b131b13413131313fd0f3fd7a83fd7a9100833bf30313b133fd7aa13e643d1b23fd7ab37373fd79e2323730331b1133fd7ac33fd7a,0xd3323230303e02e1322300fd36b0fd487fd789bbfd2f1bbfd0f31010e330fd7ae1310b1ae0fd794fd79f2a2b4b4b20fd7af0040d1202fd7a50fd7a50303e02e1,0x40fd7b01010b1fd7b10fd7b220200fd7b30fd7b412002010b10e11fd7b510fd0f3fd0f33113040b233200121040fd7b6fd7b70e1fd36c0fd488fd78abcfd2f2b,0xcfd6350e67e0fd795fd7a027277202fd7a60fd7a630032e10220311031133030303210123033421031b12303300833c93e3a3a3fd7a12323b4232303e0032e13,0x3b6232034fd4893141433431313e44434343fd7a2334343fd7b30303e043e00330113313313e11e1b2121210e01e23121101e0031212131e23121e001102e1b2,0xb1112b422022b42b4110200b12e200110203b10120101b10fd7b81101020e0113e01b1133fd7b903030303e2fd7ba1100433443343e5423243fd7a3232342320,0x340322312013322323232300fd0dc2030202e0b4202e0030fd7bb2003003422420e12fd7873343223322020323e22232e1afd796232b42e10042e1302230fd29,0xcfd48a31fd7bc1833fd78c3fd0883e01313e3fd752334b23fd78f3fd79733c33fd7a403e1fd7b303fd7a73fd7b13313b133013313b1313301e03b1313b130038,0xc38fd08b0fd21bfd29d8fd48b0833fd5b5398489343b600fd0883303030303e2b5303b5303b633fd6e330c3b40fd74f33c33b6c34c3b8343003033fd7a730b6f,0xd7b4003430fd7b203b6343b1b6fd7b83003033b10303b13b1b11e1b2121210e01e23121190ce1010140b031212131e23121100db1010100ba2e1b2112e3b40d3,0x1010240b021102e20031211b1020e011331130303030323012103e0b61100fd78833fd78d303e5a3a3fd7982323b4232303032212021312013b1203420392030,0x20302024202b420202020203b120342003003a22a20e12fd50733fd5b63fd6362203322020323e2022032e1a232e332022022032023b1191414191b510101b51,0xc1b2b14b014b2b1b8d3b1b1fd7bd1003b1b61e1b218101fd29e8fd48c1e2310131313131e231310c3b20b211b23003011b13003310301e0011011fd7be1191e2,0xbe14101e00101e341212101e23121e0fd0f41e00141212101e23121e00110fd7bef13101010101024102720010b1102010201fd7bf11014121210e01e2312131,0x212131e231212e14112e3010e042e13121b0b000b04e204b0b0ba04e1b00047040e240b10e34704e1b40040b1040e1400b111411011fd7be1101e2415101e001,0x1e3b21212101e23121e2b21212101e23121e00110fd7beb0101010101027102720010b1102010201e1b2121210e01e2312131212131e231212e1b2112e3010e,0xb12e131211001910101b55914541b800145910141b119145910e01b61910101fd08c5917571fd08d001fd21c5910191b1191fd0b65910e01fd08e51510101e2,0x10104505114500401140e14101900fd7c0977fd7c10fd21cb09ba09b19fd0b6900fd7c27070e2b10b10e3770fd7537b17b40070b10fd7c30e1fd7c400b11910,0x10141e16161010e01e23101100371034103010301014101b510301030103713103013101101b513103010e1611b2300301103003313150055924275452252475,0x7254545224572027005722702002606002202002024272054275c1242b4202027202e005275b12e002022b272472e1422b20e1422420040b0040f282020e124e,0x10220022020e1ba0e0fd67a2020020e2220202424202e14242e30e1420202020e0420e02e102201e1414101f91f3df501e39141914310131313131e001101b51,0x1b510313104b204d111b14b2b8b1d3141c144b1b03003004104e230031003103013b610301b110104b010109fd7c510100ba10100db10204b010207fd7c6200,0x10b1fd7b82001e1b2121210e01e2312131212131e231212e1b2112e31102e13121]) c l7 n7
 have l8_10:=lSF2 rd8_10 1906 rx7 (dH rP 5346 77 [0x3003a22a20e12fd50933fd5b7322339202034322020323e2223300d92020300ba2e1a232e3b42020242302002022022020202032023b13420203b120010104b0,0x10109ce101010101024102720010b12001e1b2121210e01e2312131212131e231212e1b2112e3101002e131213003822a20e12833fd5b8392020343223322020,0x323e2020203032232e1a2322b42020242e2320202020202022023420203b132023b120e04fd77d0044004fd7c30e24040e040e14114311342241122322301044,0xfd48e14e131310e2440424220e01b130030220e0fd7c7fd781200200200200202e072002202024e10e142240b100220e2422420e1202200220200202202e94b,0x14fd78211411b11e24141b141313411431134e10e030031e14141e231013131e231314114300331313344334fd7c43e24343033fd7ba3e300314134313132422,0x23e003221e0221544595050545454545450445940504454e0594050445e64459454454454545e1656565656565545454545454e28fd7c8fd7c984e164460e04,0x3404046446330030034e4fd4904e30c5b10e24e1fd6d700c544c5fd6a140044fd6d8c544030300396469343b500f0236e104fd2a36fd4910633430033443b564,0x346b830c5db3b500303003ba3b54f023b530303b630434030f023b50343033043b53e0f0204606334300303343003e25e245454545455455445fd49245454545,0x45b55054505b8554565656565656554450445c140504454e05b64050445445c145445445b8454e37a7a4e134e034e03430303b534e034e2fd7b430034b630034,0xe104e0fd493043343003303030303e504404334300303343003e003034e10e142244022404020040b6004040fd10a004040e5440440042420e44202040200204,0xe3422420e124e10fd63a220e090ce2020040b0022020020e3220e12020e02e14242e002242b420202420202202202020202004220e0420200b1200200420042,0xe1ba20e1d920204b020204d320e1420e3422420e124e10220022020020e22202e14242e30202e102204e130034e1330e243404044fd4944e3fd6d70fd7ca0e0,0xfd6d9fd6e64e2fd7cbfd7cc4e20fd7cd0b10303fd7cefd7cf0e14e4040430034e104fd2a48fd49503944893443343b600fd10f3303030303b5303b5303e2b633,0xfd6e7304b403b644b6b0c3b8b6fd7d034433430403430b6fd7bd003b1033430fd7d103b6303003b13b64fd77b344343034038bfbf830037227fd7d20fd7b7332,0x232230404fd7d30fd7d40e0fd63b0e1f0200fd7d50330e240470fd7d6007e00e1b1fd7d700440023230e122fd2e5bbbbfd7c80e1a22afd7a502200202fd7ce0f,0xd7d1404020020fd7cd0fd7bd00fd10a0040e1fd7d80e1f02aab40fd7d9004042fd7a520e42240400b10fd7da0e0fd7dbfd7ad004400fd10afd10a0e240700200,0xb1200400fd2e6bcbcfd7c90e17227fd7a60220220e0fd63c0e2772fd7a620e222434020020b13b18c9c983003a22a332230202fd7cf3b6fd305040e2b4040e04,0x200b120e3330e0b4aa23230e1224114311342241122322340fd784004e20fd10a004040e54242044004201b1210e140020040e04e10e142240b10e0220e0fd7d,0xc0e2422420e120220e0220e0220200202200202002e302242b42202e3022022002004fd77b20e0202020e0f0220e0202e04202022002004e10e14224040e0202,0x40e2422420e1202200220200202202e90e04e1b100b14e2b14fd7dd0fd7cdb10e14e011431134e1110030034fd496004e1010140403003822702080f0312020,0x2e0833bf83b620203010fd7de00fd7df13030e1be0470fd7e0082720e089001fd7e11044002020e2833bf83b620203322020300fd7e2300fd7e320203230303,0xe20220320240b0270fd7e4202e182727232e30e1f03f032030fd7e5fd7e620304fd7e720020020023202002020833bf3b62203322322300382278042002833fd,0x7e883b6202033003822702080f030202002833fd5bb83b6202030e0fd7e900fd7ea0e170fd7eb50fd7ec0e2fd7edfd7ee00fd7effd7f00e6590e15b55954545b,0x800bf45900549b15994590e18b6590e15fd08f5957575fd09000bffd21e590059bffd53e59bffd5bc590e18da5050e26060e3750575750080fd7a80fd7d30e18,0x8300382270f030b020e12833fd7f13b62203322020300fd7f2300fd7f32020323e20220320270fd7f4270fd7f5202e17232e3002030fd7f6fd7f72030fd7f8,0xfd7f9200232020020203223900fd7fa977fd7fb0fd21eb09ba09fd7fc9fd7fd900b67070e2fd6ab0fd6c80e3770fd7547fd7637b40070fd7a90fd7d40e1b600b,0x68227200fd7de0fd7e20fd7e90fd7f22020e123003833fd5bd3b6220320270fd7fe270fd7ff202e132027232e300300fd6902030b1fd8002030fd801fd802200,0x2023232020020203e2022033223390034003003700340030e030e034303b530303030303b50e13b56e10e3633fd5be30033700370030e030e03b5303b5303030,0x3030e2633b2300303303003e30303220300ba20323e2022038227200fd7df0fd7e30fd7ea0fd7f32020e12833fd5bf3b6220320270fd803270fd804202e17232,0xe3002030fd805fd8062030fd807fd808200232020020203223b50b507070e2b50b50e2f2677fd0910fd21ffd2a5fd36dfd4970fd50bfd53ffd56afd5c0b600b6,0x770fd7557fd7647b40070fd7aa0fd7d50e1b600b6300320040b00fd7eb0fd7f42020e128227833bf3b6220320300fd7fe300fd80320203232203e2022032002,0x7fd6ff2030fd809fd80a20304fd80b2002e232020020207232e23223592454275720e0272002024272054275b1242b420202750055b827275b82775725b25bf,0x522c357202700200260600220202727205b8275b8272b42020272b2272e1c322b282723202270b02e17232e23003200fd7e00fd7e40fd7ec0fd7f52020e12833,0xfd5c13b6220320300fd7ff300fd8042020323e2022032002030fd80cfd80d2030fd80efd80f200232020020203223b87b8770070770b87b87b4007fb500fd092,0xfd220fc7fd36efd4980fd50cfd540fd56bfd5c2b600b60e1fd6ac0fd6c90e3fd7ab0fd7d60e1b600b620020020232e200ba23202003003822720e12833fd5c3,0x3b6220332202303023e2022032202027232e330230200322320e04b020e09ce20e020e020242027200200b1200420e3722720e12fd50dbcfd4c4bc0ce220e022,0x20020e322002e17272e3020202020e0220313fd7e5fd7ed3fd7f6100833fd5c4833bf30313b133fd80513e873fd809b23fd80c3723272323023021033fd8103,0x34332320232003e0223223322330038227200fd7e10fd7e60fd7ee0fd7f72020e12833fd8113b62203322020300fd800300fd8062020323e20220320270fd80a,0x270fd80d202e17232e30030fd810fd77b2002320200202032231e1b217101fd2a9fd36ffd49911fd50e1b11b11fd5c5191419143101313131311b1101b1101b5,0x101b510313107b20b2fd757171b1b27b2b8141b1b243003001b110b1fd7d7001b110b1430031003b610301b13b610301b1f7e00fd093f4d77fd0940fd222fd2a,0xafd370fd49a0fd812b1b1fd813b600b67070e2b10b10e3770fd8147b17b40070b10fd7d70e1b600b183bf3e27223e0b12302e032233434fd7ef3fd7f8300833f,0xd5c6303e0fd80133fd8073e543473fd80e372323023033fd81023033232003e122383fd8153e272233fd8100fd7b8230232233003822720040fd7e70fd7f00fd,0x7f92020e123b62203322020300fd802300fd80820203230220320240fd80b270fd80f202e60020020020204434e0343430303b54434e034003b1443030034303,0x3b630034e104e0fd49b0443434e030033030303034303fd6ca303e10440443434e03003003fd7ac304430033430303b64e200fd8164e10fd7ac40400b6fb600,0x4e204fd2abfd371fd49c0b60047040e7470b40040e13b623203023202e200ba20032323003822720e1220e12833fd5c7322023030220323e1220202e27232200,0x230230232039203420302030202b420242020034203b1202003003822a20e12833c93223322020323e22232e1a232e3320202020032230e1722720e1220e12fd,0x50ffd542fd56cfd5c80fd10b220e022020e1220020e4fd817220e0220202e27272202e00200200200200fd818202020e02203003822a20e12833fd5c93223022,0x32202303023e2223302200220202a232e302e00230230200200fd81932230223200220e1a22a2002fd510fd81afd56dfd81b0220bb0400fd513fd5cc2202002,0xbb00fd81c0e1fd81d50fd81e00bb0fd81f0e3fd82000fd82100ce220e1a22a2002bbfd822bbfd8230220bb0900fd514bb22bb120020e0fd8241010fd825bb0f,0xd82600be040e3410100390e1343b50e13b56e10e3633fd5cd30033003b500340030e030e034303b530303030303b5003b40030e030e03b5303b53030303030e2,0x633b23003033030e13e20e1a22a20e12fd515fd543fd56ffd5ce02200fd81c20200fd824022020020e2220e1ba2e1a2a2e3b40fd82720202b40fd82820202002,0x2020e02200fd82920200fd82a200fd82bb500b5f4eb4b4fd0950fd224fd2affd372fd49d0fd516fd544fd570fd5cffd63d00f10b50b40e2b50b50e3b4b40fd7,0x58b4fd765b4b400b40fd7ae0fd7d80fd81700fd82b0fd82c00fd82d0e222020020e2220e1d9a22a20e12fd517fd545fd571fd5d002200fd81d20200fd8252e1a,0x2a2e3b40fd82e2020270fd82f2020200202020e02200fd83020200b1200500559242b4545b82b42b45b82bbb45b425b25bb522bb5b5202b4005c8202b4002002,0x60600220200202b42b420542b45b1242b4202024202b42b4205b82b45b82b42b420202b42b22b42e1b422b20e1a22a20e12fd518fd546fd572fd5d102200fd81,0xe20200fd826022020020e2220e1fd8272020e1fd82e2e1a2a2e3b40b02020200202020e02200fd83120200fd832200f7f00fd097b8b4b4b80fd225fd2b0fd373,0xfd49e0fd519fd547fd573fd5d2fd63e00f29c80b40e2fd6ad0fd6cc0e3b4b40b8b4b8b4b400b40fd7af0fd7d90e1fd83300fd8342a2a20202e2a2a2e2b40d30e,0x120e12fd51abbfd574bb02200fd81f20200420020e2220e1fd8282020e1fd82f2020200202020e02200420200fd83520020020020202e2002020200ba0e17227,0x20e12fd51bfd548fd575fd5d30ce220e022020020e4fd82b220e02e17272202e00202020e0220]) c l7 n7
 have l8_11:=lSF2 rd8_11 1906 rx7 (dH rP 5234 46 [0x32323232e23232200200ba3003822a833fd5d43223022032203e2223302200a232e302e003223022320e1b6bbfd836bb80040e130fd82c0300f42a2a2b40fd83,0x30040420200303e022b60b60fd837022b6430300b6bbbbfd8380e1ab42b42b6afd8392002e0b60b60fd83a00810130fd82d1310b10b4b20fd8340040d80303e0,0xb620241010e1fd510bbfd83bbbfd549fd5d5fd8200040e3fd8290e1fd830a2a2b40fd831004042020e6220220fd83c0b122020020fd83c004004e204e0fd49f0,0x4ec0044040e244004b5004040e34404ea004004fd7b4004404fd7b00440e4440e14b140e14fd56dbbbbfd83d0e1a22a2002e00220fd83c0400fd54afd5d6fd82,0x110130fd82a1310b1b20fd83200b40fd8350e0303e022fd83c120020e0191414191b510101b51b1b2414b2b810b1fd7bd1b1001001b13010341e1b21b4101fd2,0xb3fd374fd4a01e0b111fd5d7310131313131e231310b4b20b211b2300301b11b1fd7da30033103012002100bcde0bc901100be070e011400220e172272002fd5,0x1fbcfd578bcbc0fd64120200bc0fd0fb0e2bc7fd0fc272772002fd83ebcfd83fbcbc0ce2020e7dece20e020e020242027200200fd840200420e0fd8410e17fd8,0x42227720e12fd843bcfd844bc0fd641220e022020020e322002e17272e3020202020e0220b0b000b044b044b0404b0b0ba04e1b0b000b047040e240fd6ce0e34,0x704e1b40040fd7b5040e1400fd8450bc420e0bcde20e47050e0fd8460fd84700220e172272002fd51efd848fd577fd849c20ce2020e372272002fd520fd54dfd,0x579fd5dac20ce2020e7deb020e020e020272027200200fd84a200fd84b20e3722720e12fd84cfd84dfd84efd84f0ce220e022020020e322002e17272e3020202,0x20e0220390e13430036e10e3633fd5db30033003700340030e030e034303b530303030303703003003003303b53e003030e1633b2300303303003e250055924,0x275452252775725b25bc522bc5720270052202002606002202002024272054275b1242b4202024202e005252e002022b2272e1b422b23003822720040b0090f0,0x32020e12833bf3b62203322020300ba300fd6902020323e20220320240b0270fd6ff202e17232e3002030b1fd7b820304fd77b200232020020203223001fd840,0x10fd846fd84a3113070b233200210fd8500fd85040e1fd851bcfd577bcfd6420e67e0fd852fd853272772e002030032e102201e1b217101fd2b4fd376fd4a21e,0x39141914310131313131e001101b5101b510313107b20b2fd75b11b1b2b2b8b1fd854141b1b24b1b0300300110b1001b110b1430031003103013410301b10044,0xfd847fd84b0e24070e0fd850b1200fd85020e3fd51ebcfd855bcfd6430e67272772020220e1220220224004e204e0fd4a304ea0044040e244004b50040040e,0x44404ec004004b100440040040e4440e14b140e140e1a22a20e12fd521bbf94bb022009202004022020020e2220e1d92020e1ba2e1a2a2e3b40d32020240b020,0x20200202020e02200420200b1200200fd81820020020202e20020200fd3062020e020202e20e02020e1722720e12fd522fd550fd57afd5dc022020020e12e172,0x722020200fd81920020020232e232020032323232e232322003003822a833fd5dd322332203e2223a232e232230044008fd0e53003040b4330b6fd83a03340e1,0xb6bcfd856bcb60e4a2a22020300322b60022b60b6fd837001fd845108fd1103113040b233011400b6bcbcfd8570e1ab4272b6afd8582002e0b60e0b60e1b4300,0x3b620200920e020e02024202b420202020200b1200420202020e2522520e125c95c900220e022020020e22202e15252e30202022020220200409203b50e03622,0x620e12633fd5de32233002024202b420202020203b120342020202032202003023e2022302e16232e332020220232230e1200409205b822b4520e125b25c9022,0x20e220e0220020020e222020b420202020200b12004202020202202025b8252b4202e0020202e102201e1b2121210e01e390fd8591010140b0312131212131e,0x3010101031212e1b21122b41010242e210100201010202e11b1030121020102010300342242034342020e1243343223322020300ba300fd85a2020323e222320,0x2424202e14232e30202020304202020202302002e1302230544595050545454545450445940504454e0594050445e6445945445445945445e165656565656554,0x5454545454e28fd836fd85684e134343e043438303303e644834634383e043e043e24633fd85b03e796434693443b564346b8308fd85c3b50030303ba343b530,0x303b63b500f4236e104fd2ce6fd4a506334300330434030f423b50343e043b53e0b604606334300303343003e2545454545b550505454450445c140504454e05,0xb14050445e2455455445fd4a64545454545b855456565656565655445b845445445b6454e3c3aac34e4fd4a7fd4a94e60fd85b030304e2fd85dfd85e4e203404,0x34e03e10e34b6430340043003f81004e20fd1c94fd2cffd378fd379fd4a8fd4aa04e1fd85f944fd860944b6004fd65b040e240fd6cf0fd861b500fd862b50e44,0xb404e1fd863b8fd864d344fd865c144fd866b0b400404fd7b304e20b60e0b644fd7b3b10e140e1b6e00e1b6b10044004fd867300304043304fd7b40334300300,0x40fd4ab4e10e14242230e03404332240022420e04b020e09fd86820e020e020242027200200b1200420202020e2422420e1fd37a0fd4ac24e10220022020020e,0x22202e14242e300204202e00022023232302302e5304ba2003003422420e1234433223322020323e22232e13242e3002302e13402034203420300ba20300d920,0x242024202020203042003003422420e1243343223322020323e22232e14232e3302002e130203401e64414b11b11b13b14ba1b141e141414144fd4ad13141e23,0x13131313131e24e134e034411434434114344191414191b510101b51b14b14b014b2b1b8fd73f10b1fd7bd1b1001003441e1414101f928f2e1e2310131313131,0xe2313104b204114304034011430033410340e031414334310143fd0e53343431313e21313e22424232300343342023232030030330221133f1d32013b13e11e1,0x41410144fd4ae13141e3b11e04313131313131e6044034e0344114411434030114011030034b1f1d14b13003422420e1234433223002200322020323e2223322,0x32e13242e7002302e53b103b60f1d2001e3b21212101e23121e041e1b21212101e23121e0011011fd1041e1045114100110101e101e2b2121210e01e231211fd,0x1040b031212131e23121101010102e1b2112e0022b42b410102b42101002e201010203b1020101b102001e201e0fd0ff121410121e22131191e141212101e231,0x21e0fd1041101101e104411be100110101e101e0011fd86912141001021e22131fd1040ce31212131e23121101010102e14112e002242b41010242101002e201,0x102034020101b1020040b00b0b04e10b0fd86a4b004e200b0b0040e240b10e34b404e1b40040b1040e1400b1191010141e16161010e01e231011003b5103410,0x3010301014101b510301030103b513103013101101b513103010e1611b23003011030033131500559242b454522524b45b42545452245b5202b4005c822b4020,0x260600220200202b42b420542b45b1242b42b40fd10c20244202e0052b45b12e04020242b2b424b42e1422b20e1722720040b0090f032020e12fd524b1b1fd5,0xdf0220022020e1ba0e0fd86b2020e120e2220202427202022727272e30020e0b1fd7b820e0420202020200b120e02202020220e09f0320e04b020e020e0202b4,0x20242020e04200b12020202020e2a22a20e12fd525b1b1fd5e00220022020e120e22202022b42a2a2e30b120022020202202113210130224202e2304200ba1e1,0x4121210e01e301e0031212131e62e14112211221010021121401e62b41b2b11001023b101b10ba1e1b2121210e013121101e00312121313121e22e3022b42112,0xe311220020342034300d9202420242020202030420e0330422420e124334322300220323023e22232e14232e3302002e1302034020342034300ba20242024202,0x20203042003003422420e1243343223322020323e22232e14232e3302002e13020340390e1343b50e1346e10e3633430033003b500340030e030e034303ba30,0x303030303b500340030e030e034303b53030303030e26334300303303003e2b5004e204fd2d3fd37ffd4b204e1fd644004b5040e240b50e34b404e1b40040fd7,0xb9040e1400f1d30033424243452252445b42533432233b5202430322020323e222320020242b420342434242b4202024202e0054232422020223b42442e13223,0x3003422420e12203439204334322332202032203030203e22232e20242b4204232e300203204220202203b120342020202032233003422420040b0090f032020,0xe124334322332202030302020323e2223202427202e14232e3002030b120304fd77b2020202020302004220202322330034e104e0f27034e2344334300330303,0x3034303b5303e5044034e23443343003304fd7b400340334300330034b134030341e14121210e01e23121190ce1010140b031212131e23121101010102e1411,0x2e002242b41010242101002e2010102034020101b10200]) c l7 n7
 have l8_12:=lSF2 rd8_12 1906 rx7 (dH rP 1086 97 [0x11b11141e091e3be4114fd86c1fd86d1fd86e1e041e281131e241410181e23101441e041141191e0b11e34fd86f115fd8701fd8711fd8721e041e3b21410181e,0x23101e181131441e081991910101b55914541b8501fd8735910141b110145410501b6191e0fd09a515151fd22e591e0b119159151b651516161e261615454511,0x4545441148fd838fd85784141191419141b511b11616101fd2d46fd4b41e231011b5b53b514341b1301b13b510141b110103410301b1313131b13b51e0b11b51,0x3b5131b10f0160611b23003011b1300331311b114141fd86f1b117171b1b2b1d8fd73f17b1fd8741b1b471b4b43441e1414181fd2d58fd4b51e2318131313131,0xe23131b24b244114344b23441143b4b43341b434b4544565564e015b1b24d814b1b2fd875b2ab2b244b2181b2181fd2d6fd4b631313131e00c3b20411434040b,0x23b6b2c3b2c3b211b234c3d8b243b64b24c31b11fd86c1b11fd8701b11b11b11b1b2b1d8b01b1b1fd8761b1b1fd8771b1b13b1b61e1b218181fd2d78fd4b71e2,0x318131313131e23131b2c3b2c3b211b23c3d8b23b6b111b13b6b633b11b13b1b65e295459545b85d85d85b854fd2d85fd4b84545454545b5505b5505b85b15d8,0x5b16565656565655b1b150c3d35c1c3054b2b1504454e0050c3b8b6d85b84d85b84d85b84b15b14d85b644d8d85b844b64b2b24c3aac34b24b2fd19db1b1fd09,0xbb8fd878fd879b8f55fd22ffd2d9fd381fd4b9fd4bffd526b1b1fd5e1b6fd648fd0d2b6b8b1fd87ab1fd698b1fd6a2b1e2b6b1fd6e8b1b8fd87bb8fd87cb8b1b,0x1d8b6d8d8b8b6fd746fd783b1b1fd7ddb6fd839fd858b6b6b1f1db1b1fd86db1fd871b100b1e0b4fd874b4b1fd875fd87610b11b1b10e4b1b6fd2dafd4ba8181,0x3131b24b24fd0d4b61e13301143003b10b10fd19e00fd09cf19b4b4fd09d0fd230fd2dbfd382fd4bb0fd87d9fd87e4fd87f9fd8804fd527b1b1fd5e2b600b6fd,0x65c0b40e2fd881b500fd882b500b10b10e3b4b40fd883b8b44fd884c1b44fd75cb4b1b4b400b4b1e00b1b10b1fd7cd0b60e0b60e1b1b1fd7cd4b6b60e1b64b60,0xe1b1b1fd86eb1fd8720e1ab4272b1afd877b10fd7bd120010b122b10010fd88580fd886100313104b200b411011430031133b12020e1722720040b0090fd8872,0x20e12fd528b1b1fd5e30220022020e22020020e2220202427202e17272e300200b120042020202020b1200202e000220]) c l7 n7
 have l8:=(LNa (LNa (LNa l8_0 (LNa l8_1 l8_2)) (LNa l8_3 (LNa l8_4 l8_5))) (LNa (LNa l8_6 (LNa l8_7 l8_8)) (LNa (LNa l8_9 l8_10) (LNa l8_11 l8_12))))
 have l9:=lSF2 rd9 781 rx8 (dH rP 3975 93 [0x9babab5b0b09f16b0b09b0f2af2b9f22f5ff609f0af1ef2c9f1ff44fd1219dbfd122f959f45fd125f069cefd126fd127bab0ba9bab5b09b09b09b0f619f96b09,0xf62b09b0f639b09b0b5fd12cbab5bad6b5f97bab5bad6b5bad6b5f98bab5bad6b5f64baf23b0f65b0f46b0f66b0f47b0f35b0f67fd137f68f99f36f9af9bf9cf,0x9dfd13ffd140f694b0b09f164ba9ba4b04b0b09f6a4b09d34b04f9e4b04f174b09f244b09ce4b094944b0b04b04b094b09fd1464e29494b044b0f48fd0e0f9ff,0xd0e04fd0e0f6b4f6cfd0e0fd14bfd0e0b0fd14c4b04b04e1b04b0b0fd14d44f37f254fd150fa1f6df6e4fa24fd1559fa3fd157fd1580f220ba0ba0fa40f6a7b0,0xb07f6f0b0b00fc2fd15cfd15d0f70fd15ffd1600fa50f060ce0fa6900b0977b0e0f389fa30b09b09b0900b07070e2f710f390e3770fd1667fd1677b40070fa7,0xfa80e1fd16a00f72b0f614b0b0d24b04b04b04b04b0e0f38b0b0f3afa94b04b0b04fd16e4b04faa4b0b0fd1704b0b0de4b0b044b0fabd2f20d2b0fd113b0fd1,0x134ba4b0b0bab0d64d2f734fd174d2fd175d2b04b044b0b0fd1144b04b04b0b0dc4e1b04b04b0fd157b04fd176fd1774f4af3bf75f764fac4b04f774b0e0f06f,0x64b0e0f78f794b04f7a4f7bf7cb0b0d2fadd2f7dd2faefd186b0b0d2fd187fafd2fb0d2fd18ad2fd18bd2fb1b0fd18db0b0f4bb0e0fb2fb3b0fb4b0fb5b0f7e,0xb0f3afd158fa9fb6fb7f7ff80fd198f81fb8fd19bfd19cb0fd19db0fd19efd19fb0fd1a0fd1a1b0f82fd1a3f18fd1a59fa3f4c9f0ababa9baf3cf269d3b0b09b,0xf4df4eb0e09f19f12fb99f3dfd1affba9f4ff50f069cef1af279f96baba9bab0f349fd146b0d59d5b0fd0e39fa3b0b0f3afa9b0b0f2e9f28b0fbb9fbcb0fbd9,0xf13b0fd1bb9f03b0f03f83bab0bafd1bdbaf84baf85baf86bafbebaf87baf51b0f52b0f53b0f3eb0f88b0f54b0fd1c9f89f55f8afbffc0f56f0ff2ffc1f8bf3f,0xf57babaf30f40d5d5f58f3afa9f59f31f5af5bf5cfd1defd1dff03fd1e0fc4bad5bafd1e2bafd1e3bafd1e4bafd1e5bafc5baf8dbaf8ed5f8fd5f90d5fd1ebd5,0xfc6d5fd1edd5fd1eefd1effd1f0fd1f1fd1f2fd1f3fd1f4fd1f5fd1f6fd1f7fd1f8fd1f94b0b0f590b00ba0ba0fd1130b04b00b04b00b0f4c0b04fd1fa0b04fd,0x1fb0b00fd1fc0b00f06b0004e20b04b0e0f2e4e1b00047040e240fd1fd0e34704e1b40040fd1fe040e1400fd1ff4fd200fd2014f1ff05ba4bafd202fd2034f9e,0x4b04b04fd2044fc2fd205fd2064f19fd207fd2084b0b04fd209fd20af064cefd20bfd20c9f62494fd0e44e194fd16e9f2844b0fd20d4fd2004b09fd20e494fd0,0xe5fd20f44f05fd210f05fd211f054f05fd2124fd213f05fd214f05fd2154fd2164e2fd2174fd21844f5dfd21a4fd21bfd21cfd21dfd21e4fd21f4fd220b04b14,0xe2b04b0b0fbb44b0fd20d4b04b04b0e04b04b044b1fd221b1fd222b14b1b14b1fd1134ba4b0b1bafd223b1fd224b1b04b044b044b044b04b04b04b0b04b044b1,0xb14b0fd2254b04b0b0fd226fd227fd228fd229fd22a4fd201b04b14b1b0f064b0b0fd22b4b04fd200fd22c9db4ba9ba4fd22d4f174b04b04fd22e9f704fd22f9,0xf3d4fd2304b0b09fd2314f069ce4fd2329494e294faa9fbc44fd2004b04b0fd0b69494fd23344b1fd234b1fd235b14b1b14fd236b1fd237b1fd2384fd2394e2f,0xd23a4fd23b44b1b14fd23cfd23dfd23efd23f4b14b14b0b04b0e0bad64bab0b0fd113fd1134b04b04b04b04b0b0fd2404b0b0fd2414b0fd22c4b0b0fd2424b0b,0xf06b0f634b04b04e1b04b0b0fbd44b04b04b0fd0b6b0fd2434b04b0b044b0fd244f0efd245f0e4f0efd2464fd247f0efd248f0eb04b044b044b04b04b044fd2,0x49fd24a4fd24bfd24cfd24dfd24e4fd24f4fd2509cece9f45f15ba9bafd251fd2529f24b0b09b0fd253fd2549fa5fd255fd2569f4ffd257fd2589fd209fd259f,0xd25a9fd231fd25bfd25cb6b0b09b09b09b09b09b0fd1709f13b09fd20eb09b0fd243b0b0f069ceb6b0fd25db0b0f15fd25ef15fd25ff15fd260f15fd261f15b6,0xf15fd262b6fd263b0fd264b0fd265b0fd266b0b6b0fd267b6fd268fd269fd26afd26bb6fd26cfd26dfd26efd26fb6b6f32fd271b6b0004e204b0b0fd1bb04e1b,0xb0f060b04b04b0e0040e240fd2720e3fd1130ba0b00ba04b404e1b40044b00b00b04b00fd273040e2fd2740b00b00fd275400fd2764fd2770b00b04fd2780ce,0xb0b5f167b07fd279b5b0b5fd12c77d6b5b077b07b0f7cf83fc47fd20fb0fd233b0fd25db0c8b07b0b07baba7fd27a7fd27b7d37fd27cb5fd27d7fd27eb5db7fd,0x27fb5fd2807fd281b5d97fd2827bab07b07ba77d67fd2837b57b57b5fd2847b57d67fd2857e0dcb8fd2867b87dcc87dcc8fd28777fd2887fd2897c87fd28afd2,0x8bc8c8fd28c0f22fd28db0fd28efd113fd28ffd290fd291fd2920b0b5f9700d6b5f4877fd0e70fabfadfd1bdfd1e20fd210fd221fd234fd244fd25e00fd0e80f,0xd293d60fd27a7b00b07fd2940baba0fd295fd296fd297fd298fd2990dbfd29afd29bfd29cfd29d0fd29e0fd29f0d90fd2a070700bad60fd2930bab50b500f910,0xe0d60770fd2a27fd2a37b40070fd2a40fd2a50e1fc700fd2a7b5f0a0b0b5b00fd2a80fd293d67d30b07b00fd2a90babab5fd2aa0fd2abb5db0fd2ac0fd2ad0fd,0x2ae0d90fd2afb500b5f9f77fd0e90f20f7df84fd1e30fd211fd222fd235fd245fd25f00fd0ea7fd283070d60fd2930ba0bad6b50d6b5fd2b00e0d60fd2b10077,0xfd2b27fd2b37fd2b40070fd2b50fd2b60e1fd2b700fd2b84f1f4b04fd2b94b0b54ba4e2f714faff85fd1e44e2fd2604fd1084b5dbdb4fd27d4b04b04fd2ba4f,0xd295b1fd2bb4fd2aab1fd2bc4baba4fc8b1fd2be4d9b1fd2bfb544bab5bab5bae0d6b5db4bab5bab5bafd2c04fd2c14e2fd2c24fd2c344b1b14fd2c4fd2c5fd2,0xc6fd2c74b14b1b5dbdbb0b5b0dbfd2c8b5dbd6b5dbdbb0b5b0dbfd2c9b5dbdbfd2cab5dbdbfd2cbbae0b5dbdbfd2ccb5dbdbfd2cdb5f98babad6b5f6bf08fd0e,0xbfd0ebf39f73fb0f86fd1e5fd1fdfd212b1b1fd246fd261fd272fd0edfd0edb5baf08b5f08bab5bad6b5fd2b0bab5dbbae1fc3b5fd2cebab5bad6fd2cff08f92,0xf08fd2d1b1b1f08fd2d2f08fd2d3f08fd2d4b1b1fd2d5fd2d6fd2d7fd2d8fd2d9fd2dab1fd2dbb1b5f450b00fd2dcb5b0b500b5f6cc8c8fd0ee0fd174fd18afb,0xefc50fd213fd223fd236fd247b600b60d9d9b5fd2800b0b5b00fd2dd0fd29e0fd2de0fd2ad0f5eb5fc80fd2e0b5db0fd2e10babab5fd2840b50d60f910e0d6b5,0xd6b5fd2ce00bad60d90ba0c8fd2e20fd2e3c8fd2e4c8b600b60fd2e50fd2e60fd2e700fd2e80b600b60ced9b00b0d9f060d9d60d9b4b00b0b4fd2e90d90fd2e,0xa0d90fd2eb0d9d9fd2ec0dbd9fd2ed0babab5f6400d6b5fd14bb4b4fd0ef0fd175fd18bf87f8d0fd214fd224fd237fd248fd26200fd0f0b50b40e0d60fd2b10b,0x50b500d90ba0baf330b4b40fd2eeb4fd2efb4b400b40fd2f00fd2f10fd2f200fd2f30fd2f400fd2f5f2300b00f6ab0b0fd2f6fd114fd2f7fd2f8fd2f9fd2fa0b,0xb0fd14c77dcb00b0fb1f51f8e0fd215b0fd238b0fd26300b00fd27a0ba0fd2fb0ba7fd28507dc0e2fd2c00fd2cf0e27d3d30b0b00fd2fcfd2fdfd2fe0fd2fff,0xd300fd3010fd3020fd3030f930fd3057b0dc7d30b0b8fd3067b87dcb4fd307007dc0fd3080fd3090e1fd30a00fc9c1d37b0c1b07fd30c7d37ba7ba7fd30d7d3d,0xc7b0b0c1d37fd30ec1d37fd30fb4d37fd310b4d37fd311f6577b0b077b07b0fd18df52f8f7fd216b0fd239b0fd264b4b4b07e5fd2c17f927fd2e27b477d37b07,0xc1c1b87b87b47dcb4fd31277fd3137fd3147b47b4fd315b4b4fd316f464f0444f9e4b04fd3174b04e1fd1664fb3f53f904e0b044b0fd2654fd10d44fd27df04b,0xafd318d6fd319fd31afd31bfd31c4bab8fd28644dcb8fd2a2f04fd2b2f044f04fd2d14fd2e3f04fd2eef044fd31ddc4fd2fcfd31efd31f4d3fd320fca4b0b04f,0xd322fd323fd324fd325fd3264fd327fd328fd329fd32afd32bb8fd3064b84dc4b0dc4fd31d4b0b84dcb8fd32c44fd32dfd32efd32f4fcbfd331fd332fd333fd3,0x344fcc4fd3364f174b04b04fd337b1db4bab1ba4fd3384fd31ddcb1fd2ff4fd339b1d34fd33a4b0b0b1fd33b4fd33cb1fd33d4fd33ef664b14e2fd1674fb4f3e,0xfd1eb4e0b044b0fd2664fd10e4b844b1fd2a3b1fd2b3b14b1b14fd2e4b1fd2efb1b84b844fd31d4b04b0dcb84b844b1fd33fb14fd340fd341fd342fd343fd344,0x4b14b1f47b0c8b0b6f24b4b0b4fd345b6b0b0b4b4b0b4b0fb5f88fc6b4fd217b0fd23ab0b6b4b4b6b6fd280b4bab4fd346b6bac8b4b4c8b4c8fd2b4b4fd2c2c8,0xfd2d2c8b6b4b4b6b4fcddcb4fd302b4fd348b4d3b4fd349b6fd322b4fd34ab6fd33bb4fd34bb4b0b0b4fd307b4e0dcb8b4b8b4b4b0dcb4fcdb4b0b4fd34cb4fd,0x34db4e1b6b4b4b60ceb0b00b0fd34ef060d90ba0ba0fd34fb4fcddc0f930fd3500d30fd3510fd327fd352fd3530fd33dfd354fd3550b0b0f3500b0b0fd14db4b,0x4dcb00b0f7ef54fd1ed0fd218b0fd23bb0fd26700b0c8fd2870b4dc0e2fd2c30fd2d30e3b4dcb4fd3120b8fd32cb4b8b4dcb4fcd0b0b4b0dc0fd3560fd3570e1,0xfd35800fd359f67004e20fc24b0fd35afd35b4fd35cfd35dfd35e0b004fb6fd1c9fd1ee04e1fd26800470400fd2950bafd35fd60fd360fd361fd3620ba0e140f,0xd2d40e3fd2fc4b04fd3630b004704e1b40040fd364fd3654fd366fd3670fd3680fd3690fd36a0fd36bfd36cfd36dfd36e0fd3644fd3660e1400fd36ffd137b1b,0x1fd0f1f37d1d1fd0f2fa7fd176fb7f89fd1effd1fef5db1b1fd249fd370fd371b1b0b1f3dfd372b0fd269fd273fd0f3fd0f3fd288b1d1b1fd2a4b1fd2b5b1e0f,0xd0dcb1b1fd0dcb1fd373b1bab1dbb1bafd2e5b1fd2f0b1fd308d1fd313d1fd32dfd32eb1b1fd33fd1fd374fd375fd376fd377b1b0b1d3d1b0fd378dcfd34cd1f,0xd356d1fd36cfd36dfd36eb1fd379fd37afd37bfd37afd367fd37bfd37cfd37dfd37efd37fb1fd365fd379fd380b1fd381fd382fd383b1fd384fd385b1fd386fd,0x387fd388b1fd3890f70fd38afd38bb0fd38c0b0fd38dfd38efd38ffd3900db0ba0ba0fd3910fd2ff7b00b07fd3920fd364fd393b1fd379fd3940fd3950fd3960,0xfd3970fd398f6800fd0f4f2577fd0f50fd177f7ff55fd1f00fd21ab1b1fd24afd26a00fd0f67070e2b10b10e3770fd32f7b17b40070fd364b1fd379fd399fd39,0xafd39b0e1fd39c00b14f194b04b04fd39d4fd2aaf02ba4bafd39efd39f4d34b04b04fd3a0fd37afd37bfd3944fd366fd3934fd3a1fd3a2fd3a34fd3a4fd3a5fd,0x3a6f994f024e2fa84f80f8afd1f14e2fd26b4fd10a4fd28944f02fd2a5f02fd2b6f024f02f02fd2d54f02fd2e6f02fd2f1f02fd3094fd31444fcb44fd3404fd3,0x4d4fd35744fd366fd37afd37bfd399fd39afd39bfd3a7fd3a8fd3a9fd3aa4fd3abfd3ac4fd3adfd3aef3600fd0f7fd15077fd0f80fa5fd3afb0fd3b0f06fd3b1,0xfd3b2fd3b3fd3b40b00f4afd198fbffd1f20fd21bfd227fd23cfd24bb6fd26c00fd10bb670700fd29e0bafd3b5d60fd3b6fd3b7fd3b80ba0e1fd2c40fd2d600f,0xd2e700fd2f200fd3027b0fd3b9dc7fd3bafd3bbfd3bc0b00770fd3317fd3417b40070fd3bdfd3be0fd368fd3bffd3c0fd3c1fd3c20fd395fd3c3fd3c4fd3c5fd,0x3c60fcefd3c80fd37c0fd3a70fd3c9fd3ca0fd3bd0fceb600b6f9a00fd0f9fa1b4b4fd0fa0f3bf81fc0fd1f30fd21cfd228fd23dfd24cfd26d00defd3cbf060b,0xcefd3ccb0c80b40e2fd2c50fd2d70e3fd3cdfd3cefd3cf0ba0d90bafd3d0d60b4b40fd332b4fd342b4b400b4b4fd3d1fd3d2fd3d30b00d3b4b0fd3d4dc0fd3,0x7d0fd3a80fd3c9fd3ca0fd3d50fcf0fd3c8fcffd3d700fd3d8fd3d9fd3da0fd3860fd3a4fd3dbfd3dc0fd3befd3d50cefd3ddfd3deb0fd3df0b0fd3e0fd3e1f0,0x6f060d90ba0ba0fd3e20f937b00b07fd3e30fd3bdfd3e40fd36afd3e5fd3e60fd397fd3e7fd3e80fd3d5fd3e9f9b00fd0fbf6d77fd0fc0f75fb8f56fd1f40fd2,0x1dfd229fd23efd24dfd26efd26f00cece7070e2fd2c60fd2d800fd2e800fd2f300770fd3337fd3437b40070fd37e0fd3a90fd3bd0fd3d50fd3eafd3ebfd3ec00,0xfd3edb6f4f0b0b6b00fd3ee0fd2ad0ba0ba0fd3efb4d30b0b4b00fd3f00fcffd3e9b6fd3a10fd3f1b6fd3890fd3f20fcefd3e4f9c00fd0fdf6eb4b4fd0fe0f76,0xfd19bf0ffd1f50fd21efd22afd23ffd24eb600b6fd28a0b40e2fd2c70fd2d90e3b4b40fd334b4fd344b4b400b40fd37f0fd3aa0fce0fcf0fd3eafd3ebb600b6f,0x9d4f424e2fd16a4f82f2ffd1f644fd2094b04fd3f34b04e1b64fd0e54fd28b44f42fc7f42fd2b7f424fc8f42bafd3f4fd3f54ba4f42fd2da4b6f42fd2f4b6fd3,0xa4fd31544fd3224b04fd3f64b04e1b64fd35844fd368fd3f7fd3f8fd3f9fd3fa4fd3a14fd380fd39c4b6fd3d7fd3ecb64fd3fbfd3fcb6fd3fdfd3fefd3fffd4,0xfd4014fd3fbb6fd3fdfd13f00fd0fffa2b4b4fd1000f7afd1a3fc1fd1f70fd21fb1b1fd24ff3200fd101fd402f06fd403f060b00cefd404b0fd405fd406c80,0xb40e2b10b10e3fd4070ba0db0ba0b4b40fccb4b1b4b40fd10c0b4fd10cb4fd4080b00fd33db4b00b1fd3810fd3abfd3ac0e2fd4090fd3860fd3970fd40afd3ff,0xfd400fd4010fd40bb1fd40cb1fd3fefd40c0fd3fcfd40b0ce4b00b04f060d90fd40dbad60ba0fd40efd40ffd4100fd3274b00b04fd4110fd36a0fd4120fd3a40,0xfd4134fd3fbfd4140fd40bfd415fd140004e204f18f8bfd1f804e1fd271004c8040e240fd2db0e34b404e1b40040fd382fd38304fd3ad0e14fd3fb0fd40bf1de,0xb1fd231fd416b0b1b0fd417fd418b1dbb1bab1bab1fd419b1fd33bd8fd41ab0dcb1b0fd41bfd41cfd41dfd41eb1fd395fd41ffd420b1fd389fd421fd422b1fd,0x40cfd415b6fd3fdfd414f69b1b1fd102fd155d8d8fd103f72f7bfd1a5f3ffd1f9fd1fffd220b1b1fd250b6fd276fd110b6fd28cb1d8b1fd2a7b1fd2b8b1e2b6b,0x1fd2f5b1fc9d8fd316d8fd336b1b1d8b6d8d8fd359b6d8fd36fb1b1fd3aeb6fd3d8fd3edb6b6fd3fdb1fd40cf1de0]) c l8
 have l10:=lSF2 rd10 39 rx9 (dH rP 62 60 [0xf16d6d6fd113f2adcfd114fd114f2bf22f5ff60f0af1ef2cf1ff44fd121fd122f95f06f06f45d6dcd6fd125d6fd126d6fd127d6f61d6f96d6f62d6f63dcfd12c,0xdcf97dcf98dcf64dcf23dcf65f46f66f47f35f67fd137f68f99f36f9af9b]) c l9
 exact lSr2 rB l10
def T_raw:=18401144616118501376
def wit:Circuit:=⟨[⟨.and,[1,3]⟩,⟨.or,[6,4]⟩,⟨.and,[2,7]⟩,⟨.not,[8]⟩,⟨.or,[8,5]⟩,⟨.and,[1,9]⟩,⟨.or,[11,3]⟩,⟨.or,[0,3]⟩,⟨.not,[13]⟩,⟨.and,[12,13]⟩,⟨.and,[15,10]⟩,⟨.and,[14,4]⟩,⟨.or,[17,16]⟩],18⟩
theorem wit_legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxHeartbeats 0 in
theorem wit_ok:∀ x:Fin 6 → Bool,wit.eval (List.ofFn x)=fO T_raw x:=wOK wit_legal (by decide +kernel)
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) 13:=⟨wit,wit_legal,by decide,wit_ok⟩
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) t):13 ≤ t:=by
  by_contra! hlt;exact tS2 (T:=T_raw) (Tp:=rT) (V:=13) (p0:=16) (p1:=17) (p2:=51) (p3:=55) (by decide +kernel) (by decide +kernel) rB (by change Lw true R6 rT 11;exact rL) h hlt
end PEqualNP.Outside.V_meta_128714__k13
theorem PEqualNP.Outside.V_meta_128714__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18401144616118501376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18401144616118501376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_128714__k13.upper, PEqualNP.Outside.V_meta_128714__k13.lower⟩
