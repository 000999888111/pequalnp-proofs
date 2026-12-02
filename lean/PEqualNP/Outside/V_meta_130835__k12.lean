import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_130835__k12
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


def WD:=[[0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xcccccccccccccccc,0xffffffff00000000,0xffaaffaaffaaffaa,0xffffccccffffcccc,0xffff0000ffff0000,0xf0f0f0f000000000,0xf0a0f0a0f0a0f0a0,4042322160,0x5500550055005500,0xeeeeeeeeeeeeeeee,0xfafafafafafafafa,0xf0a0f0affaaffaa,0xfafafafaaaaaaaaa],[0xfffffcfcffffcccc,0xf000f000f000f000,0x5050505050505050,0xfaaafaaafaaafaaa,0xffaaffaa0f0a0f0a,0xf000f000f000f0,0xaaaaaaaafafafafa,0xfff0fff0fff0fff0,0xfcfcfcfcfcfcfcfc,0x4444444444444444,0xe0e0e0e0e0e0e0e0,0xfcfcfcfccccccccc,0xfffff0f0ffff0000,0xffaaffaa00000000,4289396650,0xffffffffffffcccc],[0xff000000ff000000,0xfffffcecfffffcec,0xfff0fff0ff00ff00,0x5555555555005500,0xfcecfcecfcecfcec,0xfffff0a0fffff0a0,0xffffffffff00ff00,0xff00ff00000000,0xf0f0f0f0f000f000,0x3300330033003300,0xf0f0c0cffffcccc,0xf0f0f0f0f0a0f0a0,0xa0a0a0a0a0a0a0a,0x2222222222222222,0xffccffccffccffcc,0xc0c0c0c0c0c0c0c0],[0xfc00fc00fc00fc00,0x5550555055005500,0xfffafffaffaaffaa,0xff00ff00fff0fff0,0x8888888888888888,0xa0a0a0a0a0a0a0a0,0x3030303030303030,0xff000000ff00,0x5555444455554444,52982716575792,0x5555555500000000,0xc0c0c0c0c0c0c0c,0xaafaaafaaafaaafa,0xa0f0a0f0a0f0a0f0,0xf5f0c4c0f5f0c4c,0x5555555555554444],[0x5555545455554444,0xffaaffaafffafffa,0xaaffaaffaaaaaaaa,0xf000f000f0f0f0f0,56221121917730,0xffffffffffaaffaa,0x55005500000000,0xf0f0f0f0f0f0c0c0,0xff55ff55ff00ff00,0x50005000500050,0xffffffffaaaaaaaa,0xffffeeeeffffeeee,0xee00ee00ee00ee00,0x5544554455445544,0xffffffeeffffffee,0xffffccccfffffcfc],[0xa0a0a0a0f0f0f0f0,0xf2f2f2f2f2f2f2f2,0xf000f000f000f00,0xeaeaeaeaeaeaeaea,0xaf00af00af00af00,0xf0c0f0c0f0c0f0c0,0x3322332233223322,0xfffffcfc0f5f0c4c,0xa5a0a5a0a5a0a5a,0xf0f0f0e0f0f0f0e0,0x5555444455555454,0xf0f0c0d0f0f0c0d0,0x500050f0f0f0f0,0xf0f0f0f000500050,0xf0a0f0a0f0f0f0f0,0xff00ff00ff00cc],[0xff00fc00ff00cc,0xaa00aa00fa00fa,0xa0a0a0a0a0f0a0f0,0xfafafafa00000000,4210752250,0xf0f0f0f0a0a0a0a0,0xff00ff00aa00aa,0x5550555055505550,0xfff0fff000000000,4293984240,0xf0f0c0c0f0f0c0c,0xfffffffff0f0f0f0,0xf0f0f0f00000000,0xcececececececece,0xaaa0aaa0aaa0aaa0,0xd0d0d0d0d0d0d0d0],[0xf4f4f4f4f4f4f4f4,0xb0b0b0b0b0b0b0b0,0xecececececececec,0x4c4c4c4c4c4c4c4c,0xc8c8c8c8c8c8c8c8,0x3232323232323232,0x2a2a2a2a2a2a2a2a,0xa8a8a8a8a8a8a8a8,0x5454545454545454,0xdcdcdcdcdcdcdcdc,0xc4c4c4c4c4c4c4c4,0xa2a2a2a2a2a2a2a2,0xe0e0e0e0e0e0e0e,0xee00ee00ee00ee,0xbabababababababa,0xcf00cf00cf00cf00],[0xbbaabbaabbaabbaa,0xc0f0c0f0c0f0c0f0,0x300030003000300,0x3330333033303330,0xf0f0c0c0f5f0c4c,0xf000f000f000f030,0xff00cc00ff00fc,0xfffffcfcfffffccc,0xf0f0c0c0fff0ccc,0xa0a0a0a0a0a0b0b0,0x5555545455555454,0xff00fc00ff00fc,4294966524,0xffffffff0f0f0c0c,0xf0f0f3f300000000,0xfcfcfcfcfcccfccc],[0xfffff0f0fffff000,0xf0f0c0c0f0f0c0c0,0xfffffcfcfffffcfc,0xff00cc00ff00cc,0xffffcccc00000000,4294954188]]
def WP:=[[16,17,0,19,18,24,21,22,23,20,4,25,26,6,5,3],[2,27,28,29,30,31,7,33,34,35,36,37,32,38,40,41],[42,43,44,45,46,47,39,50,51,54,55,56,57,48,49,58],[59,52,53,60,61,62,63,64,65,66,67,68,69,70,71,72],[73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88],[89,92,93,94,95,96,90,91,97,98,99,100,101,102,103,104],[105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120],[121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136],[137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152],[153,154,155,156,157,158,159,160,8,161,162,163,164,165]]
def s0T:=0x2e2e2e2e2e2e2e2e
def s0E:=[(0,0,1),(1,0,2),(2,2,6)]
theorem s0B:bOK s0T R3 s0E=true:=by decide +kernel
def s0t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[1,2,3,5],[0,4,6,7])
def s0C1:=t16 s0t.cuts
def s0P:F (F Nat):=[]
def s0d2:=mD WD WP 4 4 [786]
set_option maxHeartbeats 0 in
theorem s0L:Lw true R3 s0T 3:=by
 have tp:TP true R3 s0T s0t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s0T s)
 have c:=mDC2 s0B tp 0 15 4 4 16 4369 65535 [2,4,8,32] [1,16,64,128] s0C1
 have l2:=lSF2 s0d2 0 [] (dH s0P 0 0 []) c (LN0 true s0T 1)
 exact lSr2 s0B l2
def s1T:=0x2828282828282828
def s1E:=[(0,2,3),(1,1,3),(2,1,5)]
theorem s1B:bOK s1T R3 s1E=true:=by decide +kernel
def s1t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[3,5],[0,1,2,4,6,7])
def s1C1:=t16 s1t.cuts
def s1P:=[[0,1,2,3]]
def s1d1:=mD WD WP 6 12 [0xf00f012d8d92]
def s1x1:=t16 s1d1
def s1d2:=mD WD WP 12 20 [0xf00012d9b5f01032d8b5]
def s1x2:=t16 s1d2
def s1d3:=mD WD WP 4 4 [786]
set_option maxHeartbeats 0 in
theorem s1L:Lw true R3 s1T 4:=by
 have tp:TP true R3 s1T s1t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s1T s)
 have c:=mDC2 s1B tp 0 63 2 6 64 65 4095 [8,32] [1,2,4,16,64,128] s1C1
 have l1:=lSF2 s1d1 0 [] (dH s1P 0 0 []) c (LN0 true s1T 0)
 have l2:=lSF2 s1d2 2 s1x1 (dH s1P 4 4 [257]) c l1
 have l3:=lSF2 s1d3 4 s1x2 (dH s1P 4 4 [291]) c l2
 exact lSr2 s1B l3
def s2T:=0x3e3e3e3e3e3e3e3e
def s2E:=[(0,0,1),(1,0,2),(2,0,4)]
theorem s2B:bOK s2T R3 s2E=true:=by decide +kernel
def s2t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[1,2,3,4,5],[0,6,7])
def s2C1:=t16 s2t.cuts
def s2P:=[[0,1,2,3]]
def s2d1:=mD WD WP 6 10 [271072573714]
def s2x1:=t16 s2d1
def s2d2:=mD WD WP 15 20 [0x3b712d93b431b82d8312]
def s2x2:=t16 s2d2
def s2d3:=mD WD WP 4 4 [786]
set_option maxHeartbeats 0 in
theorem s2L:Lw true R3 s2T 4:=by
 have tp:TP true R3 s2T s2t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s2T s)
 have c:=mDC2 s2B tp 0 7 5 3 8 4681 32767 [2,4,8,16,32] [1,64,128] s2C1
 have l1:=lSF2 s2d1 0 [] (dH s2P 0 0 []) c (LN0 true s2T 0)
 have l2:=lSF2 s2d2 2 s2x1 (dH s2P 2 2 [1]) c l1
 have l3:=lSF2 s2d3 4 s2x2 (dH s2P 4 4 [291]) c l2
 exact lSr2 s2B l3
def s3T:=0x2eea2eea2eea2eea
def s3E:=[(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
theorem s3B:bOK s3T R4 s3E=true:=by decide +kernel
def s3Z:=[(61680,3,[0,1,3],false),(21845,4,[1,2,3],false),(52428,4,[0,2,3],false),(65280,3,[0,1,2],false)]
def s3C:=uC [0,1,2,3]
def s3t:Tb:=(s3C.map (mC true s3Z),[],[[]],[1,3,5,6,7,9,10,11,13],[0,2,4,8,12,14,15])
def s3C1:=t16 s3t.cuts
def s3P:=[[1,2,0,4,3]]
def s3d4:=mD WD WP 6 7 [3916098]
def s3x4:=t16 s3d4
def s3d5:=mD WD WP 5 5 [12610]
set_option maxHeartbeats 0 in
theorem s3L:Lw true R4 s3T 6:=by
 have z:∀ s∈s3Z,SP true R4 s3T s:=zS 4 s3B s0B s0L (zS 0 s3B s1B s1L (zS 2 s3B s2B s2L (zS 8 s3B s0B s0L (zN))))
 have tp:TP true R4 s3T s3t:=mTP2 z
 have c:=mDC2 s3B tp 4 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) [2,8,32,64,128,512,1024,2048,8192] [1,4,16,256,4096,16384,32768] s3C1
 have l4:=lSF2 s3d4 0 [] (dH s3P 1 1 [2]) c (LN0 true s3T 3)
 have l5:=lSF2 s3d5 1 s3x4 (dH s3P 16 19 [0xe2220e211221e53242]) c l4
 exact lSr2 s3B l5
def s4T:=0x1e1e1e1e1e1e1e1e
def s4E:=[(0,0,1),(1,0,2),(2,0,4)]
theorem s4B:bOK s4T R3 s4E=true:=by decide +kernel
def s4t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[1,2,3,4],[0,5,6,7])
def s4C1:=t16 s4t.cuts
def s4P:=[[0,1,2,3,4]]
def s4d1:=mD WD WP 3 4 [46866]
def s4x1:=t16 s4d1
def s4d2:=mD WD WP 13 20 [0xb7123b5b5d93b5c40b4]
def s4x2:=t16 s4d2
def s4d3:=mD WD WP 4 4 [786]
set_option maxHeartbeats 0 in
theorem s4L:Lw true R3 s4T 4:=by
 have tp:TP true R3 s4T s4t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s4T s)
 have c:=mDC2 s4B tp 0 15 4 4 16 4369 65535 [2,4,8,16] [1,32,64,128] s4C1
 have l1:=lSF2 s4d1 0 [] (dH s4P 0 0 []) c (LN0 true s4T 0)
 have l2:=lSF2 s4d2 1 s4x1 (dH s4P 2 2 [0]) c l1
 have l3:=lSF2 s4d3 5 s4x2 (dH s4P 5 5 [4660]) c l2
 exact lSr2 s4B l3
def s5T:=0xacacacacacacacac
def s5E:=[(0,4,5),(1,0,2),(2,1,5)]
theorem s5B:bOK s5T R3 s5E=true:=by decide +kernel
def s5t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[2,3,5,7],[0,1,4,6])
def s5C1:=t16 s5t.cuts
def s5P:F (F Nat):=[]
def s5d2:=mD WD WP 4 4 [786]
set_option maxHeartbeats 0 in
theorem s5L:Lw true R3 s5T 3:=by
 have tp:TP true R3 s5T s5t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s5T s)
 have c:=mDC2 s5B tp 0 15 4 4 16 4369 65535 [4,8,32,128] [1,2,16,64] s5C1
 have l2:=lSF2 s5d2 0 [] (dH s5P 0 0 []) c (LN0 true s5T 1)
 exact lSr2 s5B l2
def s6T:=0xaec0aec0aec0aec
def s6E:=[(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s6B:bOK s6T R4 s6E=true:=by decide +kernel
def s6Z:=[(43690,4,[1,2,3],false),(13107,4,[0,2,3],false),(52275,4,[0,1,2],false),(3855,3,[0,1,3],false)]
def s6C:=uC [66112,66624,1,2,0,3]
def s6t:Tb:=(s6C.map (mC true s6Z),[],[[]],[2,3,5,6,7,9,11],[0,1,4,8,10,12,13,14,15])
def s6C1:=t16 s6t.cuts
def s6P:=[[2,0,4,6,5,1,3,7,8]]
def s6d3:=mD WD WP 5 7 [255471938]
def s6x3:=t16 s6d3
def s6d4:=mD WD WP 17 21 [0x14da20314cb2f1e03142]
def s6x4:=t16 s6d4
def s6d5:=mD WD WP 5 5 [12610]
set_option maxHeartbeats 0 in
theorem s6L:Lw true R4 s6T 6:=by
 have z:∀ s∈s6Z,SP true R4 s6T s:=zS 1 s6B s2B s2L (zS 0 s6B s1B s1L (zE 1 3 s6B s1B s1L (zS 0 s6B s5B s5L (zN))))
 have tp:TP true R4 s6T s6t:=mTP2 z
 have c:=mDC2 s6B tp 6 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) [4,8,32,64,128,512,2048] [1,2,16,256,1024,4096,8192,16384,32768] s6C1
 have l3:=lSF2 s6d3 0 [] (dH s6P 0 0 []) c (LN0 true s6T 2)
 have l4:=lSF2 s6d4 1 s6x3 (dH s6P 8 8 [290468192]) c l3
 have l5:=lSF2 s6d5 3 s6x4 (dH s6P 23 25 [0x10122122121210e330e04748]) c l4
 exact lSr2 s6B l5
def s7T:=0x1818181818181818
def s7E:=[(0,2,3),(1,1,3),(2,0,4)]
theorem s7B:bOK s7T R3 s7E=true:=by decide +kernel
def s7t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[3,4],[0,1,2,5,6,7])
def s7C1:=t16 s7t.cuts
def s7P:=[[0,9,1,2,3,4,5,6,7,8,10,11,14,12,13]]
def s7d2:=mD WD WP 52 91 [0xf00b71203f1d203f3b203f3c20f3d320f3e12f3f0b40f40b4f410b4d8bd323f1f12f423b4f43b5f44b5f07f0202]
def s7x2:=t16 s7d2
def s7d3:=mD WD WP 44 65 [0xf00031203b7ad903ac4b5f01b5031b82d80312bdb50dbb4031c32f070312f02b5]
def s7x3:=t16 s7d3
def s7d4:=mD WD WP 4 4 [786]
set_option maxHeartbeats 0 in
theorem s7L:Lw true R3 s7T 5:=by
 have tp:TP true R3 s7T s7t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s7T s)
 have c:=mDC2 s7B tp 0 63 2 6 64 65 4095 [8,16] [1,2,4,32,64,128] s7C1
 have l2:=lSF2 s7d2 0 [] (dH s7P 0 0 []) c (LN0 true s7T 1)
 have l3:=lSF2 s7d3 15 s7x2 (dH s7P 18 23 [0x2345678911ab0b2b3b1b1]) c l2
 have l4:=lSF2 s7d4 12 s7x3 (dH s7P 12 13 [38780996754096]) c l3
 exact lSr2 s7B l4
def s8T:=0x38a038a038a038a
def s8E:=[(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
theorem s8B:bOK s8T R4 s8E=true:=by decide +kernel
def s8Z:=[(43690,3,[3,2,1],true),(42405,5,[0,1,3],false)]
def s8C:=uC [0,1]
def s8t:Tb:=(s8C.map (mC true s8Z),[],[[]],[1,3,7,8,9],[0,2,4,5,6,10,11,12,13,14,15])
def s8C1:=t16 s8t.cuts
def s8P:=[[1,0]]
def s8d4:=mD WD WP 5 5 [12610]
set_option maxHeartbeats 0 in
theorem s8L:Lw true R4 s8T 5:=by
 have z:∀ s∈s8Z,SP true R4 s8T s:=zS 1 s8B s5B s5L (zE 0 2 s8B s7B s7L (zN))
 have tp:TP true R4 s8T s8t:=mTP2 z
 have c:=mDC2 s8B tp 2 2047 5 11 2048 17600780175361 0x7fffffffffffff [2,8,128,256,512] [1,4,16,32,64,1024,2048,4096,8192,16384,32768] s8C1
 have l4:=lSF2 s8d4 0 [] (dH s8P 3 4 [4320]) c (LN0 true s8T 3)
 exact lSr2 s8B l4
def s9T:=0xeaeceaeceaeceaec
def s9E:=[(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s9B:bOK s9T R4 s9E=true:=by decide +kernel
def s9Z:=[(3855,3,[0,1,3],false)]
def s9C:=uC [0]
def s9t:Tb:=(s9C.map (mC true s9Z),[],[[]],[2,3,5,6,7,9,11,13,14,15],[0,1,4,8,10,12])
def s9C1:=t16 s9t.cuts
def s9P:=[[0]]
def s9d4:=mD WD WP 5 5 [12610]
set_option maxHeartbeats 0 in
theorem s9L:Lw true R4 s9T 5:=by
 have z:∀ s∈s9Z,SP true R4 s9T s:=zS 0 s9B s5B s5L (zN)
 have tp:TP true R4 s9T s9t:=mTP2 z
 have c:=mDC2 s9B tp 1 63 10 6 64 0x41041041041041 0xfffffffffffffff [4,8,32,64,128,512,2048,8192,16384,32768] [1,2,16,256,1024,4096] s9C1
 have l4:=lSF2 s9d4 0 [] (dH s9P 2 2 [0]) c (LN0 true s9T 3)
 exact lSr2 s9B l4
def s10T:=0x88b088b088b088b0
def s10E:=[(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
theorem s10B:bOK s10T R4 s10E=true:=by decide +kernel
def s10Z:=[(43690,3,[1,2,3],false),(61680,3,[3,1,0],true)]
def s10C:=uC [0,1]
def s10t:Tb:=(s10C.map (mC true s10Z),[],[[]],[4,5,7,11,15],[0,1,2,3,6,8,9,10,12,13,14])
def s10C1:=t16 s10t.cuts
def s10P:=[[2,0,1,3]]
def s10d3:=mD WD WP 9 12 [0xf003142c003a]
def s10x3:=t16 s10d3
def s10d4:=mD WD WP 5 5 [12610]
set_option maxHeartbeats 0 in
theorem s10L:Lw true R4 s10T 5:=by
 have z:∀ s∈s10Z,SP true R4 s10T s:=zS 1 s10B s5B s5L (zS 4 s10B s0B s0L (zN))
 have tp:TP true R4 s10T s10t:=mTP2 z
 have c:=mDC2 s10B tp 2 2047 5 11 2048 17600780175361 0x7fffffffffffff [16,32,128,2048,32768] [1,2,4,8,64,256,512,1024,4096,8192,16384] s10C1
 have l3:=lSF2 s10d3 0 [] (dH s10P 0 0 []) c (LN0 true s10T 2)
 have l4:=lSF2 s10d4 2 s10x3 (dH s10P 4 4 [291]) c l3
 exact lSr2 s10B l4
def s11T:=0x2c2c2c2c2c2c2c2c
def s11E:=[(0,4,5),(1,0,2),(2,1,5)]
theorem s11B:bOK s11T R3 s11E=true:=by decide +kernel
def s11t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[2,3,5],[0,1,4,6,7])
def s11C1:=t16 s11t.cuts
def s11P:=[[0,1,2,3]]
def s11d1:=mD WD WP 6 9 [16193111314]
def s11x1:=t16 s11d1
def s11d2:=mD WD WP 11 19 [0x3b712d93b4f01b5bdb5]
def s11x2:=t16 s11d2
def s11d3:=mD WD WP 4 4 [786]
set_option maxHeartbeats 0 in
theorem s11L:Lw true R3 s11T 4:=by
 have tp:TP true R3 s11T s11t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s11T s)
 have c:=mDC2 s11B tp 0 31 3 5 32 1057 32767 [4,8,32] [1,2,16,64,128] s11C1
 have l1:=lSF2 s11d1 0 [] (dH s11P 0 0 []) c (LN0 true s11T 0)
 have l2:=lSF2 s11d2 2 s11x1 (dH s11P 2 2 [1]) c l1
 have l3:=lSF2 s11d3 4 s11x2 (dH s11P 4 4 [291]) c l2
 exact lSr2 s11B l3
def s12T:=0x6e6e6e6e6e6e6e6e
def s12E:=[(0,0,1),(1,0,2),(2,3,7)]
theorem s12B:bOK s12T R3 s12E=true:=by decide +kernel
def s12t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[1,2,3,5,6],[0,4,7])
def s12C1:=t16 s12t.cuts
def s12P:=[[0,1,2,3]]
def s12d1:=mD WD WP 6 10 [65602012978]
def s12x1:=t16 s12d1
def s12d2:=mD WD WP 12 21 [0xf01032d8b50dbb4f070b4]
def s12x2:=t16 s12d2
def s12d3:=mD WD WP 4 4 [786]
set_option maxHeartbeats 0 in
theorem s12L:Lw true R3 s12T 4:=by
 have tp:TP true R3 s12T s12t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s12T s)
 have c:=mDC2 s12B tp 0 7 5 3 8 4681 32767 [2,4,8,32,64] [1,16,128] s12C1
 have l1:=lSF2 s12d1 0 [] (dH s12P 0 0 []) c (LN0 true s12T 0)
 have l2:=lSF2 s12d2 2 s12x1 (dH s12P 2 2 [1]) c l1
 have l3:=lSF2 s12d3 4 s12x2 (dH s12P 4 4 [291]) c l2
 exact lSr2 s12B l3
def s13T:=0x1bea1bea1bea1bea
def s13E:=[(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
theorem s13B:bOK s13T R4 s13E=true:=by decide +kernel
def s13Z:=[(61680,4,[0,1,3],false),(52428,3,[0,2,3],false),(21845,4,[2,3,1],false),(13107,4,[0,3,2],false),(65280,3,[2,1,0],true),(43605,4,[1,0,2],false)]
def s13C:=uC [33344,1,4162,65603,34368,33858,36931,2,3,0,4,5]
def s13t:Tb:=(s13C.map (mC true s13Z),[],[[]],[1,3,5,6,7,8,9,11,12],[0,2,4,10,13,14,15])
def s13C1:=t16 s13t.cuts
def s13P:=[[1,0,2,7,8,3,10,9,4,5,6,11,13,14,15,12],[20,21,22,16,17,18,19,23,25,26,30,31,35,40,41,24],[27,28,29,32,33,34,36,37,38,39,42,43]]
def s13d3:=mD WD WP 17 29 [0xc5f1fb7420c5f16ab71beaf08b71a]
def s13x3:=t16 s13d3
def s13d4:=mD WD WP 150 93 [0x3c514203c5b303f161a0c5b7a0c5b7b3f480b40f16b71af490b40b7bcac00b7ac40bcac0c40a0f203abd03bcb303bc16203b0142f0903af0903b3b603bc12c0,0xb603b30f4a314203f4baf1703a03bc1da203f2114203f21b30f4c31a0f4db4d103bc12c0d103b3031be420f0831b3]
def s13x4:=t16 s13d4
def s13d5:=mD WD WP 49 63 [0x3b71420b4c40b4bd03b4031462b603142f02b50314da2d10314203bcac003a]
def s13x5:=t16 s13d5
def s13d6:=mD WD WP 5 5 [12610]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13L:Lw true R4 s13T 7:=by
 have z:∀ s∈s13Z,SP true R4 s13T s:=zS 4 s13B s4B s4L (zS 2 s13B s0B s0L (zS 0 s13B s11B s11L (zS 0 s13B s12B s12L (zS 8 s13B s5B s5L (zE 0 3 s13B s11B s11L (zN))))))
 have tp:TP true R4 s13T s13t:=mTP2 z
 have c:=mDC2 s13B tp 12 127 9 7 128 72624976668147841 (oL [0xfffffffffffffff,7]) [2,8,32,64,128,256,512,2048,4096] [1,4,16,1024,8192,16384,32768] s13C1
 have l3:=lSF2 s13d3 0 [] (dH s13P 1 1 [1]) c (LN0 true s13T 2)
 have l4:=lSF2 s13d4 4 s13x3 (dH s13P 57 67 [0x1e10251015001e2b412011b101e001180b10b221b32129911022010aa0021ab2b39]) c l3
 have l5:=lSF2 s13d5 32 s13x4 (dH s13P 254 51 [0x200304501100411040400b4b110170b206033421e132323b3b811b90ba0bb0b51b613435854545428232323b78bc811500522b066c4332121bd7332326365050,0xbe6c516122635005b0b0171b0c6c722332623bfc00c8021105060c90401014004200ca040e1c16cb0cc10107500cd020e011ce050440e14c2c3b5b72cf2b07bd,0xbebf5050aac1c2671e07612d06250056711b6bc996c06c36117]) c l4
 have l6:=lSF2 s13d6 11 s13x5 (dH s13P 26 37 [0x3b4b134b2373b33b83b9474ba4bb4b5b67b77]) c l5
 exact lSr2 s13B l6
def s14T:=0x6a6a6a6a6a6a6a6a
def s14E:=[(0,0,1),(1,4,6),(2,2,6)]
theorem s14B:bOK s14T R3 s14E=true:=by decide +kernel
def s14t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[1,3,5,6],[0,2,4,7])
def s14C1:=t16 s14t.cuts
def s14P:=[[0,1,2,3,4]]
def s14d1:=mD WD WP 3 4 [3506]
def s14x1:=t16 s14d1
def s14d2:=mD WD WP 19 26 [0xdb320db120db2f07032f02012]
def s14x2:=t16 s14d2
def s14d3:=mD WD WP 4 4 [786]
set_option maxHeartbeats 0 in
theorem s14L:Lw true R3 s14T 4:=by
 have tp:TP true R3 s14T s14t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s14T s)
 have c:=mDC2 s14B tp 0 15 4 4 16 4369 65535 [2,8,32,64] [1,4,16,128] s14C1
 have l1:=lSF2 s14d1 0 [] (dH s14P 0 0 []) c (LN0 true s14T 0)
 have l2:=lSF2 s14d2 1 s14x1 (dH s14P 2 2 [0]) c l1
 have l3:=lSF2 s14d3 5 s14x2 (dH s14P 5 5 [4660]) c l2
 exact lSr2 s14B l3
def s15T:=0x1be01be01be01be0
def s15E:=[(0,4,5),(1,4,6),(2,1,5),(3,0,8)]
theorem s15B:bOK s15T R4 s15E=true:=by decide +kernel
def s15Z:=[(13107,4,[3,0,2],false),(43605,4,[1,0,2],false),(61680,4,[0,1,3],false),(21845,4,[2,3,1],false),(52428,4,[0,2,3],false),(65280,3,[2,1,0],true)]
def s15C:=uC [0,2625,33346,3,67140,4,34370,69184,33859,1,5,2]
def s15t:Tb:=(s15C.map (mC true s15Z),[],[[]],[5,6,7,8,9,11,12],[0,1,2,3,4,10,13,14,15])
def s15C1:=t16 s15t.cuts
def s15P:=[[3,0,2,4,5,10,9,1,8,12,13,11,6,14,15,16],[17,7,18,19,20,21,22,23,24]]
def s15d3:=mD WD WP 9 14 [0xb71be42f08b71a]
def s15x3:=t16 s15d3
def s15d4:=mD WD WP 53 82 [0xb6b71420b7bcb4c00b7ac4bdac40bcb4c0c40a0f203abdb6b403b0af0903af0903b3031bea0f0831b3]
def s15x4:=t16 s15d4
def s15d5:=mD WD WP 32 40 [0xb7142c40b4bd03b4031462b60314203bcac003a]
def s15x5:=t16 s15d5
def s15d6:=mD WD WP 5 5 [12610]
set_option maxHeartbeats 0 in
theorem s15L:Lw true R4 s15T 7:=by
 have z:∀ s∈s15Z,SP true R4 s15T s:=zS 0 s15B s14B s14L (zE 0 3 s15B s11B s11L (zS 4 s15B s4B s4L (zS 0 s15B s11B s11L (zS 2 s15B s11B s11L (zS 8 s15B s5B s5L (zN))))))
 have tp:TP true R4 s15T s15t:=mTP2 z
 have c:=mDC2 s15B tp 12 511 7 9 512 0x40201008040201 (oL [0xfffffffffffffff,7]) [32,64,128,256,512,2048,4096] [1,2,4,8,16,1024,8192,16384,32768] s15C1
 have l3:=lSF2 s15d3 0 [] (dH s15P 0 0 []) c (LN0 true s15T 2)
 have l4:=lSF2 s15d4 2 s15x3 (dH s15P 30 33 [0x117227e00337390a0243b1b60082889a8]) c l3
 have l5:=lSF2 s15d5 13 s15x4 (dH s15P 135 39 [0x1e002e10e394422434343a2b221101e50e2b30e1b4b1b5b122133100655b70e0b6b302020b80e26061313b925200601331662b026babb0e0390e0b80677ab40b,0xc061313552e05520bd5013315b022b2b5885225]) c l4
 have l6:=lSF2 s15d6 7 s15x5 (dH s15P 26 34 [0x14901a0b00b20b30b414141414b5b0b7b0]) c l5
 exact lSr2 s15B l6
def s16T:=0x3cffe8a03cffe8a
def s16E:=[(0,0,1),(1,5,7),(2,1,5),(3,2,10),(4,0,16)]
theorem s16B:bOK s16T R5 s16E=true:=by decide +kernel
def s16Z:=[(2576980377,7,[0,2,3,4],false),(84215045,4,[4,1,3],false),(2863311530,5,[4,3,2,1],true),(1431655765,7,[1,2,3,4],false)]
def s16C:=uC [0,1,2,3]
def s16t:Tb:=(s16C.map (mC true s16Z),[],[[]],[1,3,7,9,10,11,12,13,14,15,16,17,18,19,22,23,24,25],[0,2,4,5,6,8,20,21,26,27,28,29,30,31])
def s16C1:=t16 s16t.cuts
def s16P:=[[3,1,0,2]]
def s16d7:=mD WD WP 6 6 [201858]
set_option maxHeartbeats 0 in
theorem s16L:Lw true R5 s16T 8:=by
 have z:∀ s∈s16Z,SP true R5 s16T s:=zE 0 1 s16B s13B s13L (zS 0 s16B s14B s14L (zS 1 s16B s10B s10L (zS 0 s16B s15B s15L (zN))))
 have tp:TP true R5 s16T s16t:=mTP2 z
 have c:=mDC2 s16B tp 4 16383 18 14 16384 (oL [72061992352890881,4503874522055680,281492157628480,0x400100040010004]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) [2,8,128,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,4194304,8388608,16777216,33554432] [1,4,16,32,64,256,1048576,2097152,67108864,134217728,268435456,536870912,1073741824,2147483648] s16C1
 have l7:=lSF2 s16d7 0 [] (dH s16P 28 33 [0x2e11e231313010310e010e610101010e2]) c (LN0 true s16T 6)
 exact lSr2 s16B l7
def s17T:=0xe8e8e8e8e8e8e8e8
def s17E:=[(0,2,3),(1,1,3),(2,1,5)]
theorem s17B:bOK s17T R3 s17E=true:=by decide +kernel
def s17t:Tb:=(([]:F (Nat×F (Nat×Nat×Nat))).map (mC true ([]:F SD)),[],[[]],[3,5,6,7],[0,1,2,4])
def s17C1:=t16 s17t.cuts
def s17P:F (F Nat):=[]
def s17d3:=mD WD WP 4 4 [786]
set_option maxHeartbeats 0 in
theorem s17L:Lw true R3 s17T 4:=by
 have tp:TP true R3 s17T s17t:=mTP2 (zN:∀ s∈([]:F SD),SP true R3 s17T s)
 have c:=mDC2 s17B tp 0 15 4 4 16 4369 65535 [8,32,64,128] [1,2,4,16] s17C1
 have l3:=lSF2 s17d3 0 [] (dH s17P 0 0 []) c (LN0 true s17T 2)
 exact lSr2 s17B l3
def s18T:=0xeef8eef8eef8eef8
def s18E:=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s18B:bOK s18T R4 s18E=true:=by decide +kernel
def s18Z:=[(21845,3,[1,2,3],false),(13107,3,[0,2,3],false),(61455,4,[0,1,2],false),(3855,4,[0,1,3],false)]
def s18C:=uC [0,1,2,3]
def s18t:Tb:=(s18C.map (mC true s18Z),[],[[]],[3,4,5,6,7,9,10,11,13,14,15],[0,1,2,8,12])
def s18C1:=t16 s18t.cuts
def s18P:=[[0,3,2,1,5,4,6,8,9,7]]
def s18d2:=mD WD WP 7 13 [0xf220cb2f173b4]
def s18x2:=t16 s18d2
def s18d3:=mD WD WP 28 37 [0xf220142036cb2b603af17314203dacb2d103a]
def s18x3:=t16 s18d3
def s18d4:=mD WD WP 35 40 [0x3b7142031462b6031420314da2d103142034cb2]
def s18x4:=t16 s18d4
def s18d5:=mD WD WP 5 5 [12610]
set_option maxHeartbeats 0 in
theorem s18L:Lw true R4 s18T 6:=by
 have z:∀ s∈s18Z,SP true R4 s18T s:=zS 0 s18B s5B s5L (zS 0 s18B s5B s5L (zE 2 3 s18B s17B s17L (zS 0 s18B s17B s17L (zN))))
 have tp:TP true R4 s18T s18t:=mTP2 z
 have c:=mDC2 s18B tp 4 31 11 5 32 0x4210842108421 0x7fffffffffffff [8,16,32,64,128,512,1024,2048,8192,16384,32768] [1,2,4,256,4096] s18C1
 have l2:=lSF2 s18d2 0 [] (dH s18P 0 0 []) c (LN0 true s18T 1)
 have l3:=lSF2 s18d3 2 s18x2 (dH s18P 4 4 [21828]) c l2
 have l4:=lSF2 s18d4 6 s18x3 (dH s18P 19 19 [0x354216097218467822]) c l3
 have l5:=lSF2 s18d5 6 s18x4 (dH s18P 25 26 [0x50301010406313139371182e0]) c l4
 exact lSr2 s18B l5
def s19T:=0x18e818e818e818e8
def s19E:=[(0,2,3),(1,1,3),(2,1,5),(3,4,12)]
theorem s19B:bOK s19T R4 s19E=true:=by decide +kernel
def s19Z:=[(21845,4,[2,1,3],false),(13107,4,[2,0,3],false),(61680,4,[0,1,3],false),(43690,3,[1,2,3],false),(65280,5,[0,1,2],false),(52428,3,[0,2,3],false),(255,4,[0,1,2],false)]
def s19C:=uC [67111040,2112,1,65600,2,33346,3,33348,5,67140,0,69188,65601,6,4]
def s19t:Tb:=(s19C.map (mC true s19Z),[],[[]],[3,5,6,7,11,12],[0,1,2,4,8,9,10,13,14,15])
def s19C1:=t16 s19t.cuts
def s19P:=[[4,2,1,7,6,3,13,15,10,5,16,8,12,0,9,11],[17,18,14]]
def s19d3:=mD WD WP 5 7 [3955650]
def s19x3:=t16 s19d3
def s19d4:=mD WD WP 12 15 [0x3c514203b7bc12]
def s19x4:=t16 s19d4
def s19d5:=mD WD WP 17 23 [0x3b7142bd03af02b503bc12]
def s19x5:=t16 s19d5
def s19d6:=mD WD WP 5 5 [12610]
set_option maxHeartbeats 0 in
theorem s19L:Lw true R4 s19T 7:=by
 have z:∀ s∈s19Z,SP true R4 s19T s:=zS 0 s19B s1B s1L (zS 0 s19B s1B s1L (zS 4 s19B s4B s4L (zS 1 s19B s0B s0L (zS 8 s19B s7B s7L (zS 2 s19B s0B s0L (zS 0 s19B s17B s17L (zN)))))))
 have tp:TP true R4 s19T s19t:=mTP2 z
 have c:=mDC2 s19B tp 15 1023 6 10 1024 0x4010040100401 0xfffffffffffffff [8,32,64,128,2048,4096] [1,2,4,16,256,512,1024,8192,16384,32768] s19C1
 have l3:=lSF2 s19d3 0 [] (dH s19P 1 2 [178]) c (LN0 true s19T 2)
 have l4:=lSF2 s19d4 1 s19x3 (dH s19P 7 7 [34764144]) c l3
 have l5:=lSF2 s19d5 2 s19x4 (dH s19P 80 92 [0x21121e099229170043434a3001b04122434b3842020e0244201e0b033b41b01011005a5b156565050b16b160e230]) c l4
 have l6:=lSF2 s19d6 4 s19x5 (dH s19P 26 29 [0x1781800a8336101b513166b603b70]) c l5
 exact lSr2 s19B l6
def s20T:=0x3cafeca03cafeca
def s20E:=[(0,0,1),(1,4,6),(2,1,5),(3,2,10),(4,8,24)]
theorem s20B:bOK s20T R5 s20E=true:=by decide +kernel
def s20Z:=[(251662080,4,[0,1,4],false),(858993459,6,[3,0,4,2],false),(84215045,4,[3,1,4],false),(65535,6,[1,3,0,2],false),(1431633920,5,[1,2,3],false),(255,3,[1,0,2],false),(2863311530,5,[4,3,2,1],true),(2694881440,3,[1,3,4],false),(1431655765,7,[1,2,3,4],false),(252645135,6,[0,3,1,4],false),(855651072,4,[0,2,4],false)]
def s20C:=uC [0,100929,2,67209857,65602,101290627,33348,68258433,66626,5,72262,7,3650,67140,2118,102979,4,3142,6,104891016,98883,135830147,102304388,9,33352,1,10,66120,3,67144,69188,102472,8]
def s20t:Tb:=(s20C.map (mC true s20Z),[],[[]],[1,3,6,7,9,10,11,12,13,14,15,17,19,22,23,24,25],[0,2,4,5,8,16,18,20,21,26,27,28,29,30,31])
def s20C1:=t16 s20t.cuts
def s20P:=[[0,6,1,16,2,9,11,15,26,5,25,23,28,18,3,20],[33,13,4,7,34,35,10,12,36,32,14,37,39,27,31,8],[40,19,21,22,38,41,29,17,24,42,30]]
def s20d4:=mD WD WP 6 10 [255782042914]
def s20x4:=t16 s20d4
def s20d5:=mD WD WP 30 46 [0x3b8dcc34823b8c3d242f033b8c3b3031dcc3d22031dcb2]
def s20x5:=t16 s20d5
def s20d6:=mD WD WP 59 84 [0x3b8c3482d131b8a31b8d242f0331b8b3031dcc3482031dcb2f4e031b3031c3d242f03031c3b2f4f01482]
def s20x6:=t16 s20d6
def s20d7:=mD WD WP 46 61 [0x31b8482031c3a0314dab2d10314b20314cbb2f1e0314b2031d242f03031b3]
def s20x7:=t16 s20d7
def s20d8:=mD WD WP 6 6 [201858]
set_option maxHeartbeats 0 in
theorem s20L:Lw true R5 s20T 9:=by
 have z:∀ s∈s20Z,SP true R5 s20T s:=zS 8 s20B s2B s2L (zS 0 s20B s6B s6L (zS 0 s20B s1B s1L (zS 0 s20B s18B s18L (zS 16 s20B s7B s7L (zS 0 s20B s5B s5L (zS 1 s20B s10B s10L (zS 5 s20B s0B s0L (zS 0 s20B s19B s19L (zS 0 s20B s3B s3L (zS 8 s20B s2B s2L (zN)))))))))))
 have tp:TP true R5 s20T s20t:=mTP2 z
 have c:=mDC2 s20B tp 33 32767 17 15 32768 (oL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) [2,8,64,128,512,1024,2048,4096,8192,16384,32768,131072,524288,4194304,8388608,16777216,33554432] [1,4,16,32,256,65536,262144,1048576,2097152,67108864,134217728,268435456,536870912,1073741824,2147483648] s20C1
 have l4:=lSF2 s20d4 0 [] (dH s20P 1 1 [0]) c (LN0 true s20T 3)
 have l5:=lSF2 s20d5 1 s20x4 (dH s20P 45 62 [0xe124b5b3b7009b300b3b799b50901e190b8c40e111b50e15e10e15e005011]) c l4
 have l6:=lSF2 s20d6 5 s20x5 (dH s20P 247 83 [0x2e240e020e12e5442400bb4149b500691199b901ba0e44bbbb4209119020e02bc20e1b60e1b90e0b3bfb3b7b37b390e330e5b7bf7b7790e270131b80030e0131,0xc4070e0ba0e0b8ccb8c40e310e5b5640e1206005bd004bb5b24545050e9500520e450911905c0004bb5400505091190e7c60b900b7bfb7bfb4c600b30e0b4b40,0xe0b3b40e09b4b49bd0c00e2101e001e2010ba001e100b80e3b80e3bc66bc0e5c7c8c8c70e7bc6bc60eb]) c l5
 have l7:=lSF2 s20d7 10 s20x6 (dH s20P 369 86 [0xb0b520b02b224200b923274330e2307400b243477ba03bd0264204cdb0b54b00b0446b2446b240064141020220e220e1a212b42e00080b000106c0c90e16c1b,0x471e167b4c501ca02aa20e840e2b2c2e10e420e3a02a2a0ef907b10e11300548b25b2b640e2885c1002e0575151572ab620cbb9b6cb050055b6b6500a200220e,0x202b6250e2b60558058046460e840e2b246460080e520a0e280ce8e10ef707b10e1130e040e0b20e020e0c10e670e010046460e746450e55cf850ee3c3380c3,0xba3c307b1b13b17300c30c5807b18780080b1070e13e01e2313031033b1131303bd13010030ca8080080e1]) c l6
 have l8:=lSF2 s20d8 8 s20x7 (dH s20P 42 66 [0x3be3a3beb53beb03be3be3e1b0b9ab0abaabda33b1b0c0b0c9b033b1b1c133c5b1]) c l7
 exact lSr2 s20B l8
def s21T:=0x38afe8a038afe8a
def s21E:=[(0,0,1),(1,5,7),(2,1,5),(3,2,10),(4,8,24)]
theorem s21B:bOK s21T R5 s21E=true:=by decide +kernel
def s21Z:=[(858993459,6,[3,0,4,2],false),(1426085120,4,[1,2,4],false),(65535,5,[3,0,1,2],false),(251662080,4,[0,1,4],false),(84215045,4,[3,1,4],false),(4294901760,5,[0,1,2,3],false)]
def s21C:=uC [65600,1,2,66624,3,0,4,5]
def s21t:Tb:=(s21C.map (mC true s21Z),[],[[]],[1,3,7,9,10,11,12,13,14,15,17,19,23,24,25],[0,2,4,5,6,8,16,18,20,21,22,26,27,28,29,30,31])
def s21C1:=t16 s21t.cuts
def s21P:=[[1,0,2,3,4,5,7,6,8,9]]
def s21d6:=mD WD WP 11 15 [0x31d242f03031b3]
def s21x6:=t16 s21d6
def s21d7:=mD WD WP 6 6 [201858]
set_option maxHeartbeats 0 in
theorem s21L:Lw true R5 s21T 8:=by
 have z:∀ s∈s21Z,SP true R5 s21T s:=zS 0 s21B s6B s6L (zS 8 s21B s4B s4L (zS 0 s21B s9B s9L (zS 8 s21B s2B s2L (zS 0 s21B s1B s1L (zS 16 s21B s8B s8L (zN))))))
 have tp:TP true R5 s21T s21t:=mTP2 z
 have c:=mDC2 s21B tp 8 131071 15 17 131072 (oL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) [2,8,128,512,1024,2048,4096,8192,16384,32768,131072,524288,8388608,16777216,33554432] [1,4,16,32,64,256,65536,262144,1048576,2097152,4194304,67108864,134217728,268435456,536870912,1073741824,2147483648] s21C1
 have l6:=lSF2 s21d6 0 [] (dH s21P 29 41 [0x1e10e320e41eb2e10e220e23e14e10210e93e30e5]) c (LN0 true s21T 5)
 have l7:=lSF2 s21d7 2 s21x6 (dH s21P 41 42 [0x150107040e26021551451015151240042642280690]) c l6
 exact lSr2 s21B l7
def rT:=0xa5f085cfafff8ec
def rE:=[(0,4,5),(1,0,2),(2,1,5),(3,2,10),(4,0,16),(5,4,36)]
theorem rB:bOK rT R6 rE=true:=by decide +kernel
def rZ:=[(0x33003300330033,6,[4,2,0,5],false),(52982716575792,4,[0,3,5],false),(0xcc000000cc000000,3,[0,2,5],false),(0xcccc00000000,3,[2,3,0],true),(93823560602965,6,[2,1,5,3],false),(0x3333333300000000,5,[4,0,3,2],false),(858993459,5,[2,4,0,3],false),(0x33003300000000,3,[4,2,0],false),(0xaa000000aa00,3,[1,2,5],false),(88304527626320,4,[1,3,5],false),(219043332147,4,[2,0,5],false),(0xcccc0000cccc,5,[5,2,3,0],true),(21845,3,[2,1,3],false),(0xffff00000000ffff,8,[1,0,3,2,4],false),(0x30003000300030,4,[4,0,5],false),(0xff0000ffff0000ff,9,[1,0,3,2,5],false),(18764712120593,4,[2,3,5],false),(0x1111111111111111,6,[2,4,5,3],false),(730144440490,3,[1,2,5],false),(0x3333000033330000,5,[5,2,3,0],true),(0xcccccccc33333333,8,[4,0,3,2,1],false),(65535,5,[2,1,0,3],false),(0xff000000ff,6,[1,2,0,5],false),(0x3333333333333333,8,[4,0,3,2,5],false),(0xffff0000ffff,8,[1,0,3,2,5],false)]
def rC:=uC [0xca9880990900,33345,105235679424,105236728000,11377117376,12450859200,102828160,8980608,2,10029184,3,67207300,5,103909504,6,9013376,1,10061952,68165,7,8,102982,100932,2633,9,42532996,4681,65610,66634,135338116,134290052,104006,34369,2123,12,7749,0,38464,138046705357,14,10,11,143949105871,145022847695,102464,16,134810253,145089956557,72260,72772,42565777,67207313,134811277,73291,145089957581,18,65616,66640,141689485,4686,2131,6725,134844045,67701391,19,4,98385,68180,68173,65617,66641,69204,69197,131661,140575375,141623951,138324,138317,21,101462,100438,17,66127,22,20,13,137303,137304,138319,138328,138327,23,24]
def rt:Tb:=(rC.map (mC true rZ),[],[[]],[2,3,5,6,7,11,12,13,14,15,16,17,18,19,20,21,22,23,25,27,28,29,30,31,34,35,36,38,43,48,49,50,51,52,54,57,59],[0,1,4,8,9,10,24,26,32,33,37,39,40,41,42,44,45,46,47,53,55,56,58,60,61,62,63])
def rC1:=t16 rt.cuts
def rP:=[[1,8,16,14,12,24,10,20,6,19,11,39,36,18,22,23],[21,13,65,31,40,45,15,34,37,27,41,26,33,25,2,94],[95,106,98,97,99,78,107,108,93,7,101,104,110,119,161,64],[100,102,103,17,105,109,111,112,116,131,117,118,120,123,128,32],[96,115,122,124,129,130,146,162,81,113,114,121,30,127,144,184],[193,125,126,133,135,139,142,143,147,148,149,187,91,28,134,138],[140,150,151,154,158,163,48,196,213,214,60,86,132,136,137,141],[145,152,157,159,160,164,165,170,171,172,173,182,183,185,188,190],[194,197,55,201,203,215,216,69,79,89,4,44,153,155,156,166],[167,168,169,49,174,175,176,181,186,189,191,192,195,198,199,200],[70,74,92,35,177,178,179,180,51,52,58,204,205,206,209,210],[211,212,217,218,73,75,220,224,77,80,83,0,3,5,9,29],[46,56,207,208,59,63,66,67,202,222,223,225,226,228,229,230],[231,76,235,84,85,87,88,38,42,43,47,50,53,54,57,61],[62,68,71,72,219,221,227,232,233,234,236,237,238,239,240,82],[90]]
def rd3:=mD WD WP 30 46 [0xb04f232ddb05725be6d320b06f232b9b0ba72b90b0c12]
def rx3:=t16 rd3
def rd4:=mD WD WP 218 56 [0xf24b06792b0b86d3b30b054d32f0a0b0542b05ba4720b05ccb30b054c12d40b0542054bf72cd516b3ddb5b9014c12dd3b05821be6d392b05be6720b056d32f0a,0xb0562b05ba67205d5a0b05deb3b90b05b30b056c12d40b056205bf672f0b51ab91baab9016c12f0c51672f0c516c120f255672c21bfab1f261ab10f27af500d,0x56925bed668235be6d72b93b0ba82b90b0c6b3b903b0c720f5154c12]
def rx4:=t16 rd4
def rd5_0:=mD WD WP 376 126 [0xb0b867921b8c8b4c91b8ab0b8d668b2f243b0a3b0b86d7b2bdb6179ca20b0546720b014d392f0a0b014b20b0547b20b05472b9014792b105467205167ce251ba,0x46720516ccb20514deb2b90514b205146c12d4051462014bf792b1cf01672b1c214b3b101dfb3b1014f0db2b1014bfb2cd167920d0b5f0eb40f0fb50b05d6482,0x3b054d723b05ba4820b05c6b303b05ccb203b054c720354bf82cd3516b2b901c64b2dd3516b2b90314c72f10f041692f041c867b3c9f041ab01bea0b016d3b2,0xb4f0a0b016b30b0567b20b056721ba6792b901b4b10567205167f112c905167205167ca251ba6720516deb3b90516b205167c120516b2d40516205167f182]
def rd5_1:=mD WD WP 327 107 [0xf10051672c21679201bfb4b101c8672b1f1201b3b1c2ab1016f0db3b101bf6b2b10167f192b10167f182b1f10016720f25167920f27b4f280b40d5b40d5a0f29,0x1b40f2ab4f0bb40f13b51bed668b231be6d7b23b05be6820b05d6b303b056d723b05ba6820b05c6b3035d5b303b05deb2b903b05b203b056c72035bf682b931b,0xab3b901c6b3b90316c72c231bf682b1b60572b60517ca2b60517c12b6051b2d4b60512b1b6017f192b60f131792f05f1a04b3b1014f1472b1014c12cd051472f,0xbb5f2bb5ddb5f0cb5f2cb5f0c0514c1205f13af2c05ab1f2d01472b1f26b4b1f52b4f2e0147920d014f53b2f540d014b2f550147b2]
def rd5:=(rd5_0++rd5_1)
def rx5:=t16 rd5
def rd6_0:=mD WD WP 383 113 [0x1b867923b0b868b331b8c8ac931b8b301f2f472f3001af15014792bdb61b3bd01479ca2c00167920b014a0b014b205146b30514672b10146792b101467201679,0xce2cf016792014c8ac9014b303b0546820b01d6489203b014d7bb03b0548bb03b05482b90314892b10354682035168ce2351ba4682051c6b303516ccbb03514d,0xebbb903514bb035146c720314bf892b1cf031682b1c2314b2b1031dfb2b10314f0dbbb10314bfbbcd31689203d0b4f0e3a03f0fb4f04167bb0b0b5f150b4f05b,0x505b4051672b1016792b1016720167f1892f100167b201c8a01679f112c9016792f12b501679ca23b01be68920b01d6b30b403b016d7b203a]
def rd6_1:=mD WD WP 389 3 [0x3b05689203b0568231ba6892b9031ab1035682035168f112c90351682351bab2051c6b303516deb2b903516bb03516c72c2316892031bfab1031c8682b1f120,0x31b2b1c2ab10316f0db2b1031bf6bbf28031689203d5a03d5b303f291a03f2aaf05b6017bbb605ab605172b1b601792b1b60172b60179ca2b1b603582b6051c6,0xb2b60351c7205147f1b20f3114792f320b4f1ab5014f14b3b10314f1482f05f06014792b1f060147205147f1c9205147f1c2b10b4f3314792014f3472f35014b,0x3f5614792f5701af58014720147f59201f5a472f360149ca201ba4792014ccb3d4014b2b1051472b105b305147ce205147ca2051ba4720514ccb205147c12051,1202]
def rd6_2:=mD WD WP 102 23 [0xd4051420c214792014dfb3b1cf01472b10c2ab1014dfb2b10147f192cd0147920d0b40f0eb40f0fb4f0b0b40f13b4f2b0b4cd0351482ddb5b1f2d03b3f2e0314,0x8920d01f5bb303d014f5cbb]
def rd6:=(rd6_0++(rd6_1++rd6_2))
def rx6:=t16 rd6
def rd7_0:=mD WD WP 395 127 [0x31b8689201b847b2031f2f482f30031b3f150314892bdb631b2bd0147b20146b3c003168b203b014b303b014bb035146b203514682b103146892b10314682031,0x689ce2cf03168920314c8b3c90314b20167f5d03b0168b3f1503a035a0351682b10316892b1031682031c86892031689f112c90316892f12b5b6017bbb603518,0xb3b6035182b1b6031892b1b60318201479f1b2035148b203f3114892f3203af1ab50314f14b2f060147bbb1f060314820147f1c92f040147b2014cbb3c0014b3,0xf5eb40147f5fb2f050147b2f36b505b405147201479f372b1014792b101472f38014792f60b501479ce2cf014792014f61b301479ca2f62014792f333148b2]
def rd7_1:=mD WD WP 128 34 [0x314f3482f350314b2031ba48920314ccb2b10351482b1035b2035148ce20351ba482051c6b203514ccb203514c720c23148920314dfb2b1cf031482b10c2ab1,0x314dfbbcd031489203d0a0f0e3a03f0fa]
def rd7:=(rd7_0++rd7_1)
def rx7:=t16 rd7
def rd8:=mD WD WP 120 16 [0x31b84892bd031b303146b2031b3b6031b3031489f1b2f0603148920147bb0314cb8b3c00314b2035a0351482031489f372b10314892b1031482f38031489203,0x1489ce2cf0314892]
def rx8:=t16 rd8
def rd9:=mD WD WP 7 7 [3229842]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem rL:Lw true R6 rT 10:=by
 have z:∀ s∈rZ,SP true R6 rT s:=zS 0 rB s3B s3L (zS 4 rB s4B s4L (zS 26 rB s0B s0L (zS 34 rB s5B s5L (zS 0 rB s6B s6L (zS 32 rB s8B s8L (zS 0 rB s9B s9L (zS 32 rB s0B s0L (zS 9 rB s0B s0L (zS 4 rB s2B s2L (zS 0 rB s1B s1L (zS 2 rB s10B s10L (zS 0 rB s5B s5L (zE 4 5 rB s16B s16L (zS 4 rB s2B s2L (zE 3 4 rB s20B s20L (zS 0 rB s1B s1L (zS 0 rB s6B s6L (zS 1 rB s0B s0L (zS 16 rB s10B s10L (zE 1 5 rB s16B s16L (zS 0 rB s9B s9L (zS 0 rB s3B s3L (zS 0 rB s21B s21L (zS 0 rB s21B s21L (zN)))))))))))))))))))))))))
 have tp:TP true R6 rT rt:=mTP2 z
 have c:=mDC2 rB tp 93 134217727 37 27 134217728 (oL [0x40000008000001,281474978807808,4398046543872,68719477248,0x200000040000008,0x8000001000000,35184372350976,549755817984,8589934656,0x40000008000001,281474978807808,4398046543872,68719477248,0x200000040000008,0x8000001000000,35184372350976,4096]) (oL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,549755813887]) [4,8,32,64,128,2048,4096,8192,16384,32768,65536,131072,262144,524288,1048576,2097152,4194304,8388608,33554432,134217728,268435456,536870912,1073741824,2147483648,17179869184,34359738368,68719476736,274877906944,8796093022208,281474976710656,562949953421312,0x4000000000000,0x8000000000000,4503599627370496,0x40000000000000,0x200000000000000,0x800000000000000] [1,2,16,256,512,1024,16777216,67108864,4294967296,8589934592,137438953472,549755813888,1099511627776,2199023255552,4398046511104,17592186044416,35184372088832,70368744177664,0x800000000000,9007199254740992,0x80000000000000,72057594037927936,0x400000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000] rC1
 have l3:=lSF2 rd3 0 [] (dH rP 3 7 [260050816]) c (LN0 true rT 2)
 have l4:=lSF2 rd4 6 rx3 (dH rP 36 75 [0xc3c3cdf81c3c4f4ff820c4c4c50c50c5c3f05f81c8c3c4c3c8c7f4fc7f82c8c70c5c5c8c7c7]) c l3
 have n4:40=rd4.length:=by decide +kernel
 have l5_0:=lSF2 rd5_0 40 rx4 (dH rP 298 74 [0xcd0e0c40e0c4cdc48c30cece10c5ce0f830f05816180c8ac3a8c380046a0c5f05c78c9d500106cfb6d6a3c888d73c7a4060ad0bb3d0c92d8d50cf1b2096b6696,0xcfb2b20080e0d6b2117a100b20e0800b59117a0b588c5c3c3c5c8c38c9d9c7f4fc9cfd6d0d7d9d010b30e5c600cb0c60c4ce0cc00cece11b4b41010e0f83da78,0x1b21cb0d1a8e000dbb200ccdadcf0ef0ff060e177b5578007a77a80b2b200b2ddb5b5b6b600b5b5d6db0b271adf0b55aab5f00b5b500d15b5800d7b5dcdb0a8b,0x20f00d2f0e00af010b5b500bbbbc2f10b5c0b5d200f0fc00e0b5e000d8d8b50f0600bef070]) c l4 n4
 have l5_1:=lSF2 rd5_1 40 rx4 (dH rP 217 121 [0xe2b28007b25b27b2a8dd0b279b2b4b25b2f0200b2b6009f02ddb2b2b60b4f080f220e0f160e11f0770f167a0f84b5707f11100dbb27f1191e1f17dbb2117a0b,0x27070b50081001c0dfb2117a10b2f12c6c6f03f12cb0f030f128ccf03c3ccd1f09c38f0af0fdbd9dcc3f09f0af0edef4ff0fdeddf00f09f0ad2d2def02b68b6b,0x2b6e1b8b8bebebbb5bbbbc2c0b8c0d8bed8d8bee0bbd80f04f04b8f22bb8906306c02c0c0668d6df98c10d73f01093f100602f310bcf0880bb610f680]) c l4 n4
 have l5:=(LNa l5_0 l5_1)
 have n5:126=rd5.length:=by decide +kernel
 have l6_0:=lSF2 rd6_0 126 rx5 (dH rP 1195 95 [0xe1cd0ecb10ef20c47c570e1f050e0cd00c80e0c70e0c4c5a002a3a3a75a7502a03303402020e23e103300220646464004364640660200297579506602020e36,0x6017151101101613001171bd0e155007757bd7b3e07b47b47b47b47b4575bd7bdbd7f04bd7bd7bd5b45b455b455b4f04c9f04f9c12711b4c9b37117b011ab315,0x1001e0201101b21b500710010015500707b08511001b91e1d5a7b0b100870078558b00011851b310e0cf1bf1d60236630110115d7d055007b3b0b511b1311d91,0xb9d72c6b5cbb0b53443cc500a8a58b08800c65b5dab5b03d13dbdcf0e50505d5d005052aa0f9db000c1c107b3b211b1611f0f9c6b0b2b2f063663dd5c65b2dfb,0x2b06f006d200b4b6b45b6b0b6b60050505050b4b40f9eb0006607b091e0a1e071f01cbb2f10010131e131e10101b21e07f0711a100f021e3401101b57bc91e0b,0x5f061e06f50b51b21e0611b211b5391e18c3d50b0b00116f08cfcece1cecf10f1681d716180f17ac3a8c38f088f1288ad08846a0f16af038f09a10d96f0ab6c6,0xdecbacc3f1788b03f31f122dcf18da3f03ad14060af31dbf23bbdc3f23f092f0ff0a1b2096f06b66dd9df6f00f0ab2d2b2008011f0111deb2117a10f10100b20,0xe0811f0711b59117af020b50e8b10ef90f190f321f3310e1a7f24b10e0770cd075b0b000110e0f1a1f251f340bab5b2b2b50110115f1bf1c550017b0150e0110,0x1b21b50071bd001001550010e010e21010e01010e0510010e4a7b5f13ab5b37005b000a5ab5b2b2b511f350b51f851b50ba00f1b50b25b2f0b0b5f1df1eb50f1,0xf0b5a5f26a5b5a0e1b455b0005a005f0b5b5f27b5f360f51f28b50f525f1c05050e2f53f370ab27f29b2b2ab3b2b5b211f380110e29900b4b2b255b2f0b00b2f,0x39b2b2d30b20f9fb25f0cb2b455f0b5b2f2ab2f3a0f3bb20b40e1b455b0005b4005050e3f54f550e07170b31071b91b4f56010f53f541010e011b51b21e07b11,0xe0100f57001e0b21b500b910170f19f37f550110c4bca7a7b8f50bcf3277b50f3c0b5f39b2b201101e0b2b21e07f2b91e071f01f1db2f3d1f3e010151b21e10,0x101b21a7b2ab200f3fb2b5011011c5f5899f58f33b27f1eb2b211b21e07f07100f591101101b57bc71e0b5d31e0b2009100a1b31171f5a1c0f1fb2f5b0101e30,0xb201e000f690f2400f6a00f6b0f690f05b001b4f6cf1a00b41b4b411f2511f6a0c7ce1fa0f1a0f5c00cece11f251155]) c l5 n5
 have l6_1:=lSF2 rd6_1 126 rx5 (dH rP 1451 93 [0x781f1b1b21f6b0f40a8e0f6cf6df41f6df6daf1caaf14b200f5caf42f5df20ab57f13770077b55787a77a80f35b2b200b2f43b5b5b6b6b5b2b25f0bb2b2b5b5d,0xef1df140b271f1e1b5e05f26b5e05aab5f5eb5b500f405b58b5b500c2b0b5c000b5f44b5b5f41c0b5c2f28b5b5f18f27b5f42f140a8b20f5ef44f36f5ff5db5b,0x500bbbbb5e0bcf28b5e05b5f5f00f20500b287b2b27f29b2b25b27b2a8f38f430b27f399d3b2b4b25b2f6000b2b6b25f0cb2b29f2af60f43b2b2b6f3a7a0f84f,0x3cb5707f1110f3d100f14b27f11911b211f3e1e07f14b2117af3f0b2707f590b58f04b08a77abe5b4b4b899b810b0f0455beb4b45e0b0b58b08b8b0b08b08b8a,0x7a755a5a599beb8f6ef6eb8b8beb9b4e0959f15b4bef45beb85b058b08b88b4858beb08beb0a5a5a5b4ab45a5a55f155bef61f2cb8bef465b45b48998a79a959,0xfa19be9e0b29e1b69b6955b499559f159b49f2299fa2b699b6959b45f1559f629f225b05b6b45b65b0b6f22b0b6f22b0b45b4e05b45b455b45b411998989bac9,0xa9a7c0c0f459f6399b4be9e0b89e0b68b6b2b6e3b8b6b65f15b6b6b85b0b5b0b8b0c2c2c0b8c088b8c2b8c2f2cc2c2bbb5bbe155b8bbbbbcf2cbbbbb85ae1553,0x4663e045040848bc040c1a3037755aa6681180bc1bf1bc025436a60995646413181009110110161819bc416a46033811801103a0564377553b4775f643e05317,0x8114f470103f48113101103181f4810100f6443aa43663005b6f483b606605512311ba6344355a0a0e066c123c13f862e00208c18f86aa6e026e3552060e0622,0x60b666fa366200275115701107b47b4220120e22202200110bd1bd1010120028151853e101108010330340e28181018001106464640043611401102002b6151,0xb650110b6010e311020027511570110766b42010e22206200110b0161010117515710020110161b020020110b46670e122062001016464640043611401102002,0x91519501102010e31102002955b495066046642020e243064006604664060620023e1b455b45502203303402020e23e103e003022011322332f68c0e12e1f68b,0x900573377f1377a3a3406035811801103e06a6017a117b0140103b01183810110133188002020e22020320332002d8b9babcd8b93e120203303203e1a54a8b04,0x8024035b435225e0b6b03b6036f6f6302b62b0b626626464e0364646e13e1b6c6f0b5b6f152662b633b6363633b6662cbb0a4af4966883e04b004034040c1f1f,0xf45a4af706603302002e0040848f7134a3a355335ccf265535aa3350408d1bc80c1c10dab0ad1af723b03838e033b0e0040330c1c10f51f612c1c22ac1af8766,0x303302002e2040bbc1bb28c18f883e3c222c0bbdcf28c2bbf2cc2c1c2f7333f6f3e32bb2f89bbf742c12bbc1bbf75]) c l5 n5
 have l6_2:=lSF2 rd6_2 126 rx5 (dH rP 464 81 [0x2023230e22023e12002d8f0ef52bcd8f463323e120206657e0f29776676463003811801107a046445419a119913010b041e4601101801641434388393930096,0x60660f069646b44b445665e0ddf0c55665003b6f00f76b606604b0646b64b6df99f00b499b090306e10660626060e0f3bf6262b466f2d26206062b666f2e6611,0x700f4a78b317180110468af2b771f01171166f494e0a7a7f11f11f10b01181100f4b1bf1f7702b04368801e1b064648811bc771f071933bc009891198b301103,0x6683933a7a9f0291181100110b6809643113e093b6b611700f7881180110460aba771f5a171166c0c0f704a7a7f5bf631181180bf1312024360e021122646400,0x191a1009110110160819911b9f7141e068def49c108f2f0f18f72f768f4a016c16f4b1bbf4b0bbfa4]) c l5 n5
 have l6:=(LNa l6_0 (LNa l6_1 l6_2))
 have n6:148=rd6.length:=by decide +kernel
 have l7_0:=lSF2 rd7_0 148 rx6 (dH rP 3579 59 [0xedcd0e9c40ecb10ef00c57f0570e12b3202e152775b0cd75750220b37b3702e0020e22202202b1022b00202020202e03c804224c7030220b07b07020203a0a0,0x2a3a3a75a750aa0e330303030032c80303e003402020e23e1033002206464066064004364640660066020029757950220e36060042c704042020e3220170110,0x151101101613001171bd11c91100557757bd77b47b4b3e07e2b47b47bdbd7f04bd7b4575bd77bd7757bd7bd5b4b4575bd5d55575f04bdf04bd7b4b4755b455b4,0x75752e0b3e07b1757c97522b457bf2273b4474b43b3b32e0b327575775bdd5227b322b37b375272e255255227bd2bd7bd72cf2fa5b37b0b3b077b3b11b37b1e0,0x7b1b1b3b9117b9b37b37b1b1151d655d7d0121c952b9115d9c65cbcc51b3b31b11f8a1b11bab1b11dab1b11d1121bf1bf12db314dc413b91b91e07b011ab3011,0x151001e0201101b21b50071e0d61e000155707b081b1d751100171e1f0ea7b0b100870078558b001f0fbf0b041e0b05d05511851b310e0f061d415023663011,0x115dddf557b3b01b1d9b511b1311f0017dd2d2b5f01b0b53443f10500a8a58b088f07b00b00b00c10c1b05c655d25b5f02b5b03f083f16f17550505f0edf050,0x52aa055005507b3b211b1611f129cbd2b0b2b2f033663f095d25b2f0ab2b06de6f3100b4b6b45b6b0b6b60b00b00606b05cc5e00505050b4b4055005507b091a,0x1e071f1811da110101f01b2f23010131e131e10101b21e07f1911a0110100f321e3401101b57bc91e0d111b5f031e06f50dbb51b21e0611b211b539dc1e1b35c,0xdb3b75b1e0b3b7bab3baf33b3b7b3b7f245f1a5ba5f255f34f1b5f1cf135baf35f0bbaf1df1ef1ff26baf27baf85a7f36b10e0770c4075b0b001f51f280f8bb1,0x1e0f8b5f2455110e0f521f53150b3b5b2b2b50110115f37f295517b00110150e01101b21b50071bd11f1a1e000155a7b5f38ab5b37005b0a5ab501b5f8c0b5b1,0x1b55f34b5b50b50b5b2b2b511f390b51fa61b50b300f3750b25b2d30b5f0cf2ab5050b505a0a5f3aa5b5a0e1b455b00aa00b5f3b0f4cb50e2f4c0f4c00f4c5f1,0xb05055d35b5f54b5f5505f56b5055f2905050e2550ab27f57b2b2ab30110b2b5b211f3c0110e299b4b2b25b25f1cb2b20b20b25b2d300b2f3db2b2f3e0b205b2,0x5f3fb2b450b2b205d35b2f59b2f5a05b2005b40b40e1b455b00b4b40e3f650f6500f655f1305055050e3550c5bca7a7b8f50770101b5bcf1db5b511b50f5b0b5,0xf3db2b201101e0b2b21e07f2b9171f1811f1e110101f0cb2f691f6a010151b21e10101b21a7b2a0110b200f6bb2b5011011f05f5899b27b2f58f1fb2b211f2ab,0x2b211b21e07f190110100f6c1101101b57bc71e0f2611b5f3e1e0b2b1b1f8ab155b1e8b3b75b35d5b3bab3b9b3b7b3b7b95f5c5f40f415f14f425b9f5db9f6eb,0xb5b0b88b08b8b058b08b8a7a755a5a58b8b8fa78b8b1b8b85f40558b88b899ab85fa855ab3b4e0959f20b4a5a55b0588b088b08b08b88b48585b08a585a8a5a,0x5a5b4ab45ae18b8f438b0b88b48585b05f4185a55f205a5f5e5a5ab4b4a8998a79a899895a59a9e0b29e3b69b6955b499595f1499b69b6959f209b49b4995b69,0x9b6959b4b699b65f205959b45b05b6b6b0b6b6b0b6b45b65b0b65b0b6b45b65b4b6b45b4e05b4e1b6b4b65b65b05f42b65b45b4e1b37b3797b779b7b36674b34,0x64e1349779ba6654f44664e0f5f646442966746644b164644f606e2264646bf644aa55343445f44440404663e045040848bc0405a3037755aa01bcbf044145f5,0xf446681180bc1d415025436a60995646413180110100911011016181911f6011bc416a460011033811801103a0564377553b43e05f153377553e053178114010,0x1e0f4511f470103f611131011031814e03e023e0f153e0f453e0b13e0bf3e023e0b37b37e0b777b7b37b37334e0b34f47775ba5f2c53344f463ba7f477344334,0x4343aa436606603005b6f613b605305545f4644b322771ba17ba2b321b32e2b3667b9112215125bfba121bf22f62f6366f6421e2b11bf1b11bab91611b3b3616,0x16314641322bf02020202022b9022b10220324042322002277bab9f337b97b902e1b32b37b372020e02002e002200220be7be7020220027151752b32b7020225,0x2f480110b47b4722b112020220e12202201b120110b11b1102020202e03f8d04224f490301011b37b01c97b3b1e0122121b01bf1213b0414b03522771d617b12,0x1125757b1b112e0b12112b0b02b0b02121e02b11b112121022ba2b30220025b9ba5beb902205ba5ba022022b9022b10220324042320200220202e002200220be,0xb9beb902022002b4151550151022b32b70202252f70b46652010022020202e1062001b01021b12b102021b02f71b016102201bf021623f7904624f72031b3021,0xbf020221b1021bf0202213041403200251f251b0f5c0110566f2c2010020202e106200110b016101010225022b3022022b0022b102203224f8704223f882002b,0x455b455025202b45b452020020202e1022002b0202beb0beb002f730223e0f743b33352255d9f345b0f402f6252334f4445334e03e0f753e0b13e1bff793e12f,0x763e0b02b02e24244f2d4f2e332f66b02334f4a4b03e14f4b423e0f775352255c6f1b5b0f412f6352f2df2ef7a3f783b03fa9f7b32faab02b02e3f66b0220029,0x55b495066046644b30404452020e24246404034066046644b104044b0060602040402644f7a644f8e644b3443644f8f644b1646bf646264452259cbf1c59f142,0x6624564644f4692b0226624f2d4f2e6442426624b064644f7c6264646f6f4f9045f2df2ef664f914b04fab4252255ccf135b0f422f6452b02b02e3f7ab020335,0x33b3044033b0033b1030203023e0f662002b455b455022034432020e23304424022034430403022ba022b30202020212b102203240423200271ba17b10211ba,0xba7ba7220120e02002e0022002121b12be1be10101f2b7b0791da19b1b911746644b314144f929119b911b04f4a664e0f931414421e14b14641413461611214,0x141bf644133f94133b31332133f95144131bf13123e0bc7bc791d119b1bc11734439119b911b03344f7c31e133144b1431412002beb9babcbeb9036ba6b30306,0x6036632020030202030e1330620036b96b103066036630446336240463ba22cf91f2719f5d211246644b314144fac911221bf12f734f4b664e0fad1414421e14,0x1611b114141fae6246414134644044ba044b304020402044b9044b104364420029b9bab99b9066046642020e0200242064006604664046462401102002751157,0x1107b47b40e21010022f4802020101220120e22202200110bd1bd10101]) c l6 n6
 have l7_1:=lSF2 rd7_1 148 rx6 (dH rP 877 111 [0x11020028151853e10110e380801010032f8d03038010330340e2818101800110646401106400436114011001102002b6151b650110e31010042f490404b6010,0xe3110573377f3877a3a3010137f7433406035811801103e06a6017a1170101e0f7511b0140103b011838101101331880a54a04408b048024035b435225e0063f,0x960446464642f2d44b6b03b6032f7d3302b62b0b6622664646e144364646e146643e1b6d2d35b6f2065564634464646e04caf2e6464b633b663e0636cab66f01,0xb0a4af97344caf4a44040466883e04b004034040f2fa3a355335f10f3a5533030335f773e05aa3350408f08bc805503e1c222c03e1c2f07f3bc2b0f432c2c223,0x3f963eeb02b02e23e4caf7b3e12cab02f02b0af08afaf3303033caf783e0b03838e033b0e0040330f2ff2f03e55225bbf17f565bbf5e5bc5bc3eecaf7b3e3f7d,0x3e32bb2f89bbbc2f2f2bbf2fbbbc6e157e0f577e264601103003811801107a0464e07f8e445419a119110101e0f8f11913010b041e4601101801641434388393,0x906603009660930f0394caf7c44646b44b4456e15e0f09f3f5e106605003b6defb0b6055045f904e0b0646b64b6f0a99deb496606064f4df91449b0903066f4d,0x90f4d90110110700fb178b317180110468a11f2b771f1817116647f9244f974e0a7a7f11f11f23b001fb2bf0441e04f7ef93441181100fb31d41f7e02b043688,0x1e1b064648811bc771f1919330110bc009891198b30110366837f943e0933a7a9f32901013caf95331181100110b6809643113e093b6b6]) c l6 n6
 have l7:=(LNa l7_0 l7_1)
 have l8:=lSF2 rd8 84 rx7 (dH rP 1676 118 [0x2202b3202e152775b0cd75750220b37b370e2402040202020022c40202020202e0020e22202202b1022b00202020202e03c504224f05030220b07b070202e24,0xb457bf24b3e07b1757c8752275752273b4474b4327b32b3b32e0b327575775bdc72772b37b372e272bd22f0d5c925252f0d2f0d5272e25525522772bd7bd7252,0x5b3117b37b0b3b077b3b11b37b1e07b1b17117b37b37b11511b11b11b11b1141b1141b111b1b7d51b11b1b11b11b1b1151cf55d6d7121c8527117d0d95c6cb51,0xb3b31b31b71b11b3b1b11ccb1b11da121d41d412d1314db4137171b3bab3b1b35cdb3b75b1e0b3e2b7b3b7b155f0db1f0db1f0db3baf0db7dcb1b7b3b7b1f0db,0x1f8cf0e5f0f5b355b3f06dd5dff005b3b7b7b3d2f01f10f07b3b7b3b7b1b1b7b1e455b1b3b1e0b3b1e2b3b1b3b1b3b75b35c7b3e2b7b3b7b155b1b3b1b1b7f02,0xb1b1b3b1e2b355b3f08f165f17f125b3b7b3b74664b37b3797b779b767764b3464e13446464646e04b7f0364646e24646464977965564f09664e0f0a64644267,0x9646644b164644de6e2264646d464e43e1443e023e0f313e0f183e0b13e0d43e023e04334b37b37e0b777b77e1334e0b3443434343433b7f2343e04e1f477757,0x5573344f1937e134433443b7c4b7c9b1d5dcb7b1f02b7f32b7f33b7f03b7f23b1f24f1ab1f25f34f1bf1cf13f35f0bf1df1ef1fb1fb4b1f26b1f27b1f36f51f2,0x8f52f79011020027151752b32b70202252f530110b47b470e2101040204020022f240202010122b112020220e12202201b120110b11b1102020202e03f370422,0x4f290301011b37b01c87b3141b11b114b1e0122121b01d41213b0414b032112522771cf17b1211257572121e4b1f7ff1a1b11b12121b1b112e0b12112b0b02b0,0xb021e1b11b11212143343e0f383b33352255d0f065b0f082552334f094533443e0f98443b13343434343433caf1343e0434343434e03e0f393e0b13e1d4f993e,0x12b73e0b02b02e24244d34f0c332cab02334f2a4b03e14ca423e0f4c533f3a5352255d9dd5b0f16255233f3b3f30332323b03b032f30f9af353f302f30d3f0cf,0x9b3f543b03caf5532f9ab02b02e3f7eb0206602002955b495022046644b30404450e26060042f0b04040606040404042020e24246404034022046644b104044b,0x60602040402644f9b644f56644b364646464e03644f57644b1646d4646264e066452259c6df59f1765564564644f1946464646e04f4ef1d64646464646492b,0x262264d34f0c644246f4d964b064644f3c6264646f7d4f3d454e1d3f0cf304f3e4b04f4e424f655452255cbf005b0f12255242424b04b042fb5f4ef1e4f4e2f,0x4eb02b02e3f4db020335033b304030304044033b0033b1030203023e0f3003302002b455b455022034430e23030032f1f030304042020e233044240220344304,0x34114f2b7b0791cc19b1611646644b314144f3f4141e44f7ff271414616114141414911961164f2a664e0f591414421e14b14641413461611214141d4644133,0xf5a133b3141313141332133f5b144131d413123e04114bc7bc791da19b1711734434141e43caf3613134141911971173344f3c31e133144b143141]) c l7
 have l9:=lSF2 rd9 18 rx8 (dH rP 63 14 [0xb1f0db7b1b7cdb7c4b1c5f05b7b1c8b7e2c7b7c9b1f21b1f21b1e2f21f21f67d5b1f21b7f21b1f21b1f98b1cfd6b1b7f67f67b7d7d0d9c6cbccb1f7fb1b7b1da,0xb1d1b7f67b7f99]) c l8
 exact lSr2 rB l9
def T_raw:=747325258607884524
def wit:Circuit:=⟨[⟨.not,[3]⟩,⟨.or,[0,3]⟩,⟨.or,[1,4]⟩,⟨.and,[2,5]⟩,⟨.and,[9,7]⟩,⟨.not,[10]⟩,⟨.or,[9,8]⟩,⟨.or,[0,6]⟩,⟨.and,[13,12]⟩,⟨.and,[2,7]⟩,⟨.or,[14,15]⟩,⟨.and,[16,11]⟩],17⟩
theorem wit_legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxHeartbeats 0 in
theorem wit_ok:∀ x:Fin 6 → Bool,wit.eval (List.ofFn x)=fO T_raw x:=wOK wit_legal (by decide +kernel)
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) 12:=⟨wit,wit_legal,by decide,wit_ok⟩
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fO T_raw) t):12 ≤ t:=by
  by_contra! hlt;exact tS2 (T:=T_raw) (Tp:=rT) (V:=12) (p0:=16) (p1:=24) (p2:=28) (p3:=60) (by decide +kernel) (by decide +kernel) rB (by change Lw true R6 rT 10;exact rL) h hlt
end PEqualNP.Outside.V_meta_130835__k12
theorem PEqualNP.Outside.V_meta_130835__k12 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (747325258607884524 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (747325258607884524 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_130835__k12.upper, PEqualNP.Outside.V_meta_130835__k12.lower⟩
