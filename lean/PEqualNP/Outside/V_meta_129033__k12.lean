import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_129033__k12
open PEqualNP.CircuitLowerBounds
abbrev aH:=BitVec 64
abbrev aR:=Fin 64
def zero:aH:=0
def dj:aH:=BitVec.allOnes 64
def fi (a:aH):aH := ~~~a
def bA (d:Nat) (a b:aH):aH :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def aG (a:aH):Prop:=a ≠ zero ∧ a ≠ dj
def aI (u:Bool) (d:Nat):Prop:=d < 2 ∨ (u = true ∧ d < 4)
def dn (d:Nat):Nat:=if d = 2 then 3 else if d = 3 then 2 else d
theorem aJ {u d} (h:aI u d):d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3):=by
  rcases h with h | ⟨h,j⟩
  · omega
  · have:d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3:=by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem eQ {u d} (h:aI u d) (a b:aH):bA d a b = bA (dn d) b a:=by
  rcases aJ h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp only [bA,dn,Nat.reduceEqDiff,ite_false,ite_true,BitVec.and_comm,BitVec.or_comm]
theorem gi {u d} (h:aI u d):aI u (dn d) ∧ dn (dn d) = d:=by
  rcases aJ h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨Or.inl (by decide),rfl⟩
  · exact ⟨Or.inl (by decide),rfl⟩
  · refine ⟨Or.inr ⟨hu,by decide⟩,rfl⟩
  · refine ⟨Or.inr ⟨hu,by decide⟩,rfl⟩
def Live (u:Bool) (az:aH):Nat → Finset aH → Prop
  | 0,S=>S = {az} ∧ aG az
  | k + 1,S => ∃ (U:Finset aH) (a b:aH) (d:Nat),aI u d ∧ S = insert a (insert b U) ∧
      aG a ∧ aG b ∧ a ≠ b ∧
      bA d a b ∉ insert a (insert b U) ∧ Live u az k (insert (bA d a b) U)
theorem Live.stop {u} {az:aH} (hp:aG az):Live u az 0 {az}:=⟨rfl,hp⟩
theorem Live.binary {u} {az:aH} {k:Nat} {U:Finset aH} {a b:aH} {d:Nat} (hd:aI u d)
    (ha:aG a) (hb:aG b) (hab:a ≠ b)
    (hfresh:bA d a b ∉ insert a (insert b U)) (tail:Live u az k (insert (bA d a b) U)) :
    Live u az (k + 1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {az:aH} {bg : ∀ (k:Nat) (S:Finset aH),Live u az k S → Prop}
    (stop : ∀ (hp:aG az),bg 0 {az} (Live.stop hp))
    (binary : ∀ {k:Nat} {U:Finset aH} {a b:aH} {d:Nat} (hd:aI u d)
      (ha:aG a) (hb:aG b) (hab:a ≠ b)
      (hfresh:bA d a b ∉ insert a (insert b U)) (tail:Live u az k (insert (bA d a b) U)),
      bg k (insert (bA d a b) U) tail →
      bg (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k:Nat} {S:Finset aH} (h:Live u az k S):bg k S h:=by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩:=h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩:=h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma dw {u az k S} (h:Live u az k S) : ∀ a ∈ S,aG a:=by
  induction h using Live.ind with
  | stop hp=>exact fun a ha=>(Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h=>ih a (Finset.mem_insert_of_mem h)⟩
private lemma gn {u az k S} (h:Live u az k S):S.card ≤ k + 1:=by
  induction h using Live.ind with
  | stop hp=>simp only [Finset.card_singleton,Nat.zero_add,Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu:bA d a b ∉ U:=fun hm=>hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1:=Finset.card_insert_le (a:=a) (s:=insert b U)
    have h2:=Finset.card_insert_le (a:=b) (s:=U)
    omega
def bit (i:aR) (a:aH):Bool:=a.getLsbD i.val
private lemma aY (i):bit i zero = false:=by simp only [bit,zero];exact Nat.zero_testBit _
private lemma bq (i):bit i dj = true:=by simp only [bit,dj,BitVec.getLsbD_allOnes,i.isLt,decide_true]
private lemma cp (i) (a:aH):bit i (fi a) = !(bit i a):=by simp only [bit,fi,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
private lemma bX (i d) (a b:aH):bit i (bA d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b):=by
  unfold bA
  split_ifs <;> simp only [bit,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
theorem aW {a b:aH} (h : ∀ i,bit i a = bit i b):a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj=>h ⟨j,hj⟩
def cw (u:Bool) (a:aH):aH:=if u && bit 0 a then fi a else a
theorem gu (a:aH):cw false a = a:=rfl
theorem ix (a:aH):bit 0 (cw true a) = false:=by
  cases h:bit 0 a <;> simp only [cw,h,Bool.and_false,Bool.and_true,Bool.false_eq_true,ite_false,ite_true,cp,Bool.not_true]
theorem fC {u} {a:aH} (h:bit 0 a = false):cw u a = a:=by simp only [cw,h,Bool.and_false,Bool.false_eq_true,ite_false]
theorem hF (a:aH):fi (fi a) = a:=by simp only [fi,BitVec.not_not]
theorem f0 (a:aH):cw true (fi a) = cw true a:=by
  cases h:bit 0 a <;> simp only [cw,cp,h,Bool.not_false,Bool.not_true,Bool.and_true,Bool.and_false,Bool.false_eq_true,ite_true,ite_false,hF]
theorem fE {a:aH} (h:aG (fi a)):aG a:=by
  refine ⟨?_,?_⟩
  · rintro rfl;exact h.2 (by decide)
  · rintro rfl;exact h.1 (by decide)
theorem fF {u} {a:aH} (h:aG (cw u a)):aG a:=by
  unfold cw at h
  split at h
  · exact fE h
  · exact h
def bT (d:Bool) (a b:aH):=if d then a ||| b else a &&& b
theorem bQ (i) (d:Bool) (a b:aH):bit i (bT d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b):=by cases d <;> [simp only [bT,bit,Bool.false_eq_true,ite_false,BitVec.getLsbD_and];simp only [bT,bit,ite_true,BitVec.getLsbD_or]]
theorem gw (d:Bool) (a b:aH) :
    ∃ e,e < 4 ∧ cw true (bT d a b) = bA e (cw true a) (cw true b):=by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply aW
    intro i
    cases d <;> cases ha:bit 0 a <;> cases hb:bit 0 b <;>
      simp only [cw,bQ,ha,hb,bX,cp,Bool.and_true,Bool.and_false,
        Bool.or_false,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w:List aH) (g:Gate):aH :=
  let xs:=g.inputs.map (fun i=>w.getD i zero)
  match g.op with
  | .and=>xs.foldr (bT false) dj
  | .or=>xs.foldr (bT true) zero
  | .not=>fi (xs.headD zero)
  | _=>zero
def bN:List Gate → List aH → List aH
  | [],w=>w
  | g :: gs,w=>bN gs (w ++ [gv w g])
def aQ (w:List aH) (v:aH):Prop:=v ∈ w ∨ ¬aG v
def cL (u:Bool) (w:List aH) (v:aH):Prop:=aQ w (cw u v)
private lemma eR (a:aH) :
    bA 0 a dj = a ∧ bA 1 a zero = a ∧
    bA 0 a zero = zero ∧ bA 1 a dj = dj ∧
    bA 0 a a = a ∧ bA 1 a a = a ∧ bA 2 a a = zero ∧ bA 3 a a = zero ∧ bA 2 a zero = a ∧
    bA 3 zero a = a ∧ bA 2 zero a = zero ∧ bA 3 a zero = zero ∧ bA 0 zero a = zero ∧ bA 1 zero a = a ∧
    bA 0 dj a = a ∧ bA 1 dj a = dj:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply aW <;> intro i <;>
    simp only [bX,aY,bq,Nat.reduceEqDiff,ite_false,ite_true,
      Bool.and_true,Bool.or_false,Bool.and_false,Bool.or_true,Bool.false_and,Bool.false_or,
      Bool.true_and,Bool.true_or,Bool.and_self,Bool.or_self,Bool.not_true,Bool.not_false,Bool.and_not_self,Bool.not_and_self]
private lemma hD:fi zero = dj ∧ fi dj = zero:=by decide
private lemma cQ {w:List aH} {a:aH} (h:aQ w a) :
    a = zero ∨ a = dj ∨ a ∈ w ∧ aG a:=by
  by_cases hz:a = zero
  · exact Or.inl hz
  by_cases ho:a = dj
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x=>x ⟨hz,ho⟩),hz,ho⟩)
def cK (u:Bool) (w:List aH) (z:aH):Prop :=
  ∃ d a b,aI u d ∧ a ∈ w ∧ b ∈ w ∧ aG a ∧ aG b ∧ a ≠ b ∧ z = bA d a b
private lemma fL {u w a b} (d:Nat) (hd:aI u d) (ha:aQ w a) (hb:aQ w b)
    (no:u = true → a ≠ dj ∧ b ≠ dj) :
    aQ w (bA d a b) ∨ cK u w (bA d a b):=by
  have rz:aQ w zero:=Or.inr (fun h=>h.1 rfl)
  have ro:aQ w dj:=Or.inr (fun h=>h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩:=eR a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩:=eR b
  by_cases he:a = b
  · subst b
    left
    rcases aJ hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases cQ ha with rfl | rfl | ⟨ham,hap⟩
  · left
    rcases aJ hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases aJ hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases cQ hb with rfl | rfl | ⟨hbm,hbp⟩
  · left
    rcases aJ hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases aJ hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d,a,b,hd,ham,hbm,hap,hbp,he,rfl⟩
theorem dB (a:aH):cw true a ≠ dj:=by
  intro h
  have:=ix a
  rw [h,bq] at this
  exact Bool.noConfusion this
theorem eh {u w a b} (d:Bool) (ha:cL u w a) (hb:cL u w b) :
    cL u w (bT d a b) ∨ cK u w (cw u (bT d a b)):=by
  cases u
  · have e:bT d a b = bA (if d then 1 else 0) a b:=by cases d <;> rfl
    have h:=fL (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h=>Bool.noConfusion h)
    unfold cL
    simp only [gu] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩:=gw d a b
    unfold cL
    rw [eq]
    exact fL e (Or.inr ⟨rfl,he⟩) ha hb (fun _=>⟨dB a,dB b⟩)
theorem bU {u w} {v:aH} (h:v = zero ∨ v = dj):cL u w v:=by
  refine Or.inr fun hp => ?_
  have:=fF hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma c7 {u} (w:List aH) (i:Nat):cL u (w.map (cw u)) (w.getD i zero):=by
  simp only [List.getD_eq_getElem?_getD]
  cases h:w[i]? with
  | none=>exact bU (Or.inl rfl)
  | some a=>exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem hJ {w a} (h:cL true w a):cL true w (fi a):=by
  unfold cL
  rwa [f0]
def aS (g:Gate):Bool:=match g.op with
  | .not=>true
  | _=>false
private lemma gH (u:Bool) (w:List aH) (g:Gate)
    (h:g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono:u = false → aS g = false) :
    cL u (w.map (cw u)) (gv w g) ∨ (aS g = false ∧ cK u (w.map (cw u)) (cw u (gv w g))):=by
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩:=h
  have prim (d:Bool):cL u (w.map (cw u)) ((l.map (fun i=>w.getD i zero)).foldr (bT d) (if d then zero else dj)) ∨
      cK u (w.map (cw u)) (cw u ((l.map (fun i=>w.getD i zero)).foldr (bT d) (if d then zero else dj))):=by
    have unit (v:aH):bT d v (if d then zero else dj) = v:=by
      apply aW
      intro i
      cases d <;> [simp only [ite_false,Bool.false_eq_true,bQ,bq,Bool.and_true];simp only [ite_true,bQ,aY,Bool.or_false]]
    cases l with
    | nil=>exact Or.inl (bU (by cases d <;> [exact Or.inr rfl;exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (c7 w i)
      | cons j l =>
        cases l with
        | cons a l=>simp only [List.length_cons] at hl;omega
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact eh d (c7 w i) (c7 w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h=>⟨rfl,h⟩)
  · exact (prim true).imp id (fun h=>⟨rfl,h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil=>exact bU (Or.inr (by simp only [gv,List.map_nil,List.headD_nil,hD]))
    | cons i l=>exact hJ (c7 w i)
private lemma ei {u az} {w:List aH} {z:aH} {k S c} (h:Live u az k S)
    (hz:aQ w z ∨ (c = 1 ∧ cK u w z)) (sub : ∀ a ∈ S,a ∈ w ++ [z]) :
    ∃ k' S',k' ≤ k + c ∧ Live u az k' S' ∧ ∀ a ∈ S',a ∈ w:=by
  by_cases hm:z ∈ S
  · by_cases hw:z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu:a ∈ w ∨ a = z:=List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp:=dw h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U:=S.erase (bA d a b)
        have ht:Live u az k (insert (bA d a b) U):=(Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U,v ∈ w:=by
          intro v hv
          obtain ⟨hne,hm⟩:=Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h=>hne (List.mem_singleton.mp h))
        have hf:bA d a b ∉ insert a (insert b U):=by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,Nat.le_refl _,Live.binary hd pa pb hab hf ht,fun v hv=>by rcases Finset.mem_insert.mp hv with rfl | hv;exact ha;rcases Finset.mem_insert.mp hv with rfl | hv;exact hb;exact hu v hv⟩
  · refine ⟨k,S,by omega,h,?_⟩
    intro a ha
    have hn:a ≠ z:=fun hh=>hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h=>hn (List.mem_singleton.mp h))
private lemma hR {u az} (gs:List Gate) (w:List aH)
    (legal : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono:u = false → ∀ g ∈ gs,aS g = false)
    (hp:aG az) (hout:az ∈ (bN gs w).map (cw u)) :
    ∃ k S,k ≤ gs.countP (fun g => !aS g) ∧ Live u az k S ∧ ∀ a ∈ S,a ∈ w.map (cw u):=by
  induction gs generalizing w with
  | nil=>exact ⟨0,{az},Nat.zero_le _,Live.stop hp,fun a ha=>by rw [Finset.mem_singleton.mp ha];exact hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩:=ih (w ++ [gv w g]) (fun a ha=>legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha=>mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep:=gH u w g (legal g (List.mem_cons_self ..)) (fun hu=>mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : aQ (w.map (cw u)) (cw u (gv w g)) ∨
        ((if aS g then 0 else 1) = 1 ∧ cK u (w.map (cw u)) (cw u (gv w g))) :=
      rep.imp id (fun h=>⟨by simp only [h.1,Bool.false_eq_true,ite_false],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩:=ei ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn:aS g <;> simp only [hn,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] at hl ⊢ <;> omega
private lemma gC (i) (w:List aH) (j:Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero):=by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none=>exact (aY _).symm
  | some a=>rfl
private lemma iB (i) (g:Gate) (w:List aH)
    (hg:g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j=>(w.map (bit i)).getD j false):=by
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [gv,gC]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil=>exact bq _
    | cons a l ih =>
      change bit i (bT false _ _) = (_ && _)
      rw [bQ];exact congrArg (fun x=>bit i (w.getD a zero) && x) ih
  · induction l with
    | nil=>exact aY _
    | cons a l ih =>
      change bit i (bT true _ _) = (_ || _)
      rw [bQ];exact congrArg (fun x=>bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (fi zero) = !false
      rw [cp,aY]
    | cons a l=>exact cp _ _
private lemma ex (gs:List Gate) (i) (w:List aH)
    (hg : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) :
    (bN gs w).map (bit i) =
    gs.foldl (fun (l:List Bool) g=>l ++ [g.op.eval (g.inputs.map fun j=>l.getD j false)]) (w.map (bit i)):=by
  induction gs generalizing w with
  | nil=>rfl
  | cons g gs ih =>
    change (bN gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha=>hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,iB i g w (hg g (List.mem_cons_self ..))]
abbrev au (R:Type):=R → Bool
def eP {R} (a:au R):au R:=fun r => !(a r)
def aD {R} (isOr:Bool) (a b:au R):au R :=
  if isOr then fun r=>a r || b r else fun r=>a r && b r
def dm {R} (d:Nat) (a b:au R):au R :=
  if d = 0 then aD false a b else if d = 1 then aD true a b else
    if d = 2 then aD false a (eP b) else aD false (eP a) b
def ah {R} (a:au R):Prop := ∃ b:Bool,a = fun _=>b
noncomputable def bM {R} (a:au R):Nat:=by
  classical exact if ah a then 1 else 0
noncomputable def dI {R} (xs:List (au R)):Nat:=(xs.map bM).sum
def D {R} (u:Bool) (iA:List (au R)) (v:au R):Prop :=
  v ∈ iA ∨ ah v ∨ (u = true ∧ eP v ∈ iA)
def dY {R} (u:Bool) (iA xs:List (au R)) := ∀ a ∈ xs,D u iA a
def Reach {R} (u:Bool) (ad:List (au R)):Nat → List (au R) → Prop
  | 0,b=>b = ad
  | p + 1,c => ∃ (op:Bool) (X:List (au R)) (a b:au R),Reach u ad p X ∧ D u X a ∧
      D u X b ∧ c = aD op a b :: X
theorem Reach.start {R u} {ad:List (au R)}:Reach u ad 0 ad:=rfl
theorem Reach.two {R u} {ad:List (au R)} {p X a b} (op:Bool) (h:Reach u ad p X)
    (ha:D u X a) (hb:D u X b):Reach u ad (p + 1) (aD op a b :: X) :=
  ⟨op,X,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {ad:List (au R)} {bg : ∀ p X,Reach u ad p X → Prop}
    (start:bg 0 ad Reach.start)
    (two : ∀ {p X a b} (op:Bool) (h:Reach u ad p X) (ha:D u X a)
      (hb:D u X b),bg p X h →
      bg (p + 1) (aD op a b :: X) (Reach.two op h ha hb))
    {p X} (h:Reach u ad p X):bg p X h:=by
  induction p generalizing X with
  | zero=>obtain rfl:=h;exact start
  | succ p ih=>obtain ⟨op,X,a,b,h,ha,hb,rfl⟩:=h;exact two op h ha hb (ih h)
def aF {α:Type} (l8:Bool) (x:α) (xs:List α):=if l8 then x :: xs else xs
def Run {R} (u:Bool) (bw:au R):Nat → List (au R) → Prop
  | 0,zs=>List.Perm [bw] zs
  | s + 1,zs => ∃ (op:Nat) (ka kb:Bool) (a b:au R) (ae:List (au R)),aI u op ∧ (a :: b :: ae).Perm zs ∧
      Run u bw s (dm op a b :: aF ka a (aF kb b ae))
theorem Run.stop {R u} {bw:au R}:Run u bw 0 [bw]:=List.Perm.refl _
theorem Run.perm {R u} {bw:au R} {s:Nat} {xs zs:List (au R)} (p:xs.Perm zs)
    (h:Run u bw s xs):Run u bw s zs:=by
  cases s with
  | zero=>exact List.Perm.trans h p
  | succ s=>obtain ⟨op,ka,kb,a,b,ae,hd,q,h⟩:=h;exact ⟨op,ka,kb,a,b,ae,hd,q.trans p,h⟩
theorem Run.two {R u} {bw:au R} {s:Nat} {a b:au R} {ae:List (au R)} (op:Nat) (hd:aI u op) (ka kb:Bool)
    (h:Run u bw s (dm op a b :: aF ka a (aF kb b ae))):Run u bw (s + 1) (a :: b :: ae) :=
  ⟨op,ka,kb,a,b,ae,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {bw:au R} {bg : ∀ s ws,Run u bw s ws → Prop}
    (stop:bg 0 [bw] Run.stop)
    (perm : ∀ {s xs zs} (p:List.Perm xs zs) (h:Run u bw s xs),bg s xs h → bg s zs (Run.perm p h))
    (two : ∀ {s a b ae} (op:Nat) (hd:aI u op) (ka kb:Bool) (h:Run u bw s (dm op a b :: aF ka a (aF kb b ae))),
      bg s _ h → bg (s + 1) (a :: b :: ae) (Run.two op hd ka kb h))
    {s ws} (h:Run u bw s ws):bg s ws h:=by
  induction s generalizing ws with
  | zero=>exact perm h Run.stop stop
  | succ s ih=>obtain ⟨op,ka,kb,a,b,ae,hd,p,h⟩:=h;exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem cj {R} (a:au R) (xs):dI (a :: xs) = bM a + dI xs:=by simp only [dI,List.map_cons,List.sum_cons]
theorem d9 {R} (a:au R) (xs) (k:Bool):dI xs ≤ dI (aF k a xs):=by
  cases k;exact Nat.le_refl _;exact Nat.le_add_left ..
theorem bO {R} {a:au R} (h:ah a):ah (eP a):=by obtain ⟨v,rfl⟩:=h;exact ⟨!v,rfl⟩
theorem ch {R} (a:au R):eP (eP a) = a:=by funext r;simp only [eP,Bool.not_not]
theorem eS {R} (a:au R):bM (eP a) = bM a:=by
  have:ah (eP a) ↔ ah a:=⟨fun h=>ch a ▸ bO h,bO⟩
  by_cases h:ah a
  · simp only [bM,h,this.mpr h,ite_true]
  · simp only [bM,h,show ¬ah (eP a) from fun x=>h (this.mp x),ite_false]
theorem bz {R u} {X:List (au R)} {a} (hu:u = true) (h:D u X a):D u X (eP a):=by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(ch a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (bO h))
  · exact Or.inl h
theorem d2 {R} {a b:au R} (op) (h:ah a) (g:ah b):ah (aD op a b):=by
  obtain ⟨v,rfl⟩:=h;obtain ⟨w,rfl⟩:=g;cases op <;> exact ⟨_,rfl⟩
theorem d3 {R u} (op) {a b:au R} {X}
    (h:ah a ∨ ah b) (ha:D u X a) (hb:D u X b):D u X (aD op a b):=by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false,by funext x;simp only [aD,Bool.false_eq_true,ite_false,Bool.false_and]⟩)
    · simpa only [aD,Bool.false_eq_true,ite_false,Bool.true_and] using hb
    · simpa only [aD,ite_true,Bool.false_or] using hb
    · exact Or.inr (Or.inl ⟨true,by funext x;simp only [aD,ite_true,Bool.true_or]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false,by funext x;simp only [aD,Bool.false_eq_true,ite_false,Bool.and_false]⟩)
    · simpa only [aD,Bool.false_eq_true,ite_false,Bool.and_true] using ha
    · simpa only [aD,ite_true,Bool.or_false] using ha
    · exact Or.inr (Or.inl ⟨true,by funext x;simp only [aD,ite_true,Bool.or_true]⟩)
theorem bn {R u} {X v} (w:au R) (h:D u X v):D u (w :: X) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem fk {R u} (ad:List (au R)) {p X a b} (op) (hp:Reach u ad p X)
    (ha:D u X a) (hb:D u X b) :
    ∃ q ap,Reach u ad q ap ∧ D u ap (aD op a b) ∧
      (∀ v,D u X v → D u ap v) ∧ q + bM a + bM b ≤ p + 1 + bM (aD op a b):=by
  classical
  by_cases c:ah a ∨ ah b
  · refine ⟨p,X,hp,d3 op c ha hb,fun _ h=>h,?_⟩
    by_cases ca:ah a <;> by_cases cb:ah b
    · simp only [bM,ca,cb,d2 op ca cb,ite_true];omega
    · simp only [bM,ca,cb,ite_true,ite_false];omega
    · simp only [bM,ca,cb,ite_true,ite_false];omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬ah a:=fun h=>c (Or.inl h)
    have cb : ¬ah b:=fun h=>c (Or.inr h)
    refine ⟨p + 1,_,Reach.two op hp ha hb,Or.inl (List.mem_cons_self ..),fun _ h=>bn _ h,?_⟩
    simp only [bM,ca,cb,ite_false];omega
theorem dO {R u} {X:List (au R)} {d a b} (hd:aI u d) (ha:D u X a) (hb:D u X b) :
    ∃ op x y,dm d a b = aD op x y ∧ D u X x ∧ D u X y ∧ bM x = bM a ∧ bM y = bM b:=by
  rcases aJ hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,eP b,rfl,ha,bz hu hb,rfl,eS b⟩
  · exact ⟨false,eP a,b,rfl,bz hu ha,hb,eS a,rfl⟩
theorem eT {R u} (ad:List (au R)) {p X a b} (d) (hd:aI u d) (hp:Reach u ad p X)
    (ha:D u X a) (hb:D u X b) :
    ∃ q ap,Reach u ad q ap ∧ D u ap (dm d a b) ∧
      (∀ v,D u X v → D u ap v) ∧ q + bM a + bM b ≤ p + 1 + bM (dm d a b):=by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩:=dO hd ha hb
  rw [e,← cx,← cy]
  exact fk ad op hp hx hy
theorem da {α:Type} {k:Bool} {x a:α} {xs} (h:x ∈ aF k a xs):x = a ∨ x ∈ xs:=by
  cases k;exact Or.inr h;exact List.mem_cons.mp h
theorem du {R u} {bw:au R} (nc : ¬ah bw) {s ws}
    (h:Run u bw s ws) (ad:List (au R)) {p X}
    (hp:Reach u ad p X) (hs:dY u X ws) :
    ∃ q ap,Reach u ad q ap ∧ D u ap bw ∧ q + dI ws ≤ p + s:=by
  classical
  induction h using Run.ind generalizing p X with
  | stop=>exact ⟨p,X,hp,hs _ (List.mem_cons_self ..),by simp only [dI,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,bM,nc,ite_false];omega⟩
  | perm eq _ ih =>
    have gI:dY u X _:=fun v hv=>hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩:=ih hp gI
    exact ⟨q,W,hW,hv,by simpa only [dI,← (eq.map bM).sum_eq] using hl⟩
  | @two s a b ae op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩:=eT ad op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht:dY u T (dm op a b :: aF ka a (aF kb b ae)):=by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v;apply hs
        rcases da hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (da hh))
    obtain ⟨q,W,hW,hv,hl⟩:=ih hT ht
    have dG:=d9 a (aF kb b ae) ka
    have hlen' := d9 b ae kb
    rw [cj] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [cj,cj]
    omega
def ac (a:aH):au aR:=fun r=>bit r a
def bL (f:au aR):aH:=(BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bj (f:au aR) (r:aR):bit r (bL f) = f r:=by
  simp only [bit,bL,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn,r.isLt,dite_true,Option.getD_some]
theorem cg (v:aH):bL (ac v) = v:=by
  apply BitVec.eq_of_getLsbD_eq;intro j hj;exact bj (ac v) ⟨j,hj⟩
theorem d5 (f:au aR):ac (bL f) = f:=by funext r;exact bj f r
theorem iy (a:aH):ac (fi a) = eP (ac a):=by funext r;exact cp _ _
theorem ga (d:Nat) (a b:aH):ac (bA d a b) = dm d (ac a) (ac b):=by
  funext r;simp only [ac,bX,dm];split_ifs <;> rfl
theorem eX {α β:Type} (f:α → β) (d:Bool) (a:α) (l:List α) :
    (aF d a l).map f = aF d (f a) (l.map f):=by cases d <;> rfl
theorem cH {α:Type} (k:Bool) (a:α) (l:List α)
    (hn:l.Nodup) (ha:a ∉ l):(aF k a l).Nodup:=by cases k;exact hn;exact List.nodup_cons.mpr ⟨ha,hn⟩
theorem c8 (k:Bool) (a:aH) (l:List aH) :
    (aF k a l).toFinset = if k then insert a l.toFinset else l.toFinset:=by cases k;rfl;exact List.toFinset_cons ..
private lemma bY (a b:aH) (U:Finset aH) :
    (if decide (a ∈ U) then insert a (if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b)
      else if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b) = U:=by
  ext j
  by_cases aa:a ∈ U <;> by_cases bb:b ∈ U
  · simp only [decide_eq_true aa,decide_eq_true bb,ite_true,Finset.mem_insert,Finset.mem_erase]
    exact ⟨fun h=>h.elim (fun ha=>ha ▸ aa) (fun h=>h.elim (fun hb=>hb ▸ bb) (fun h=>h.2.2)),
           fun hj=>if ha:j = a then Or.inl ha else if hb:j = b then Or.inr (Or.inl hb) else Or.inr (Or.inr ⟨hb,ha,hj⟩)⟩
  · simp only [decide_eq_true aa,decide_eq_false bb,ite_true,Bool.false_eq_true,ite_false,Finset.mem_insert,Finset.mem_erase]
    exact ⟨fun h=>h.elim (fun ha=>ha ▸ aa) (fun h=>h.2.2),
           fun hj=>if ha:j = a then Or.inl ha else Or.inr ⟨fun hb=>bb (hb ▸ hj),ha,hj⟩⟩
  · simp only [decide_eq_false aa,decide_eq_true bb,Bool.false_eq_true,ite_false,ite_true,Finset.mem_insert,Finset.mem_erase]
    exact ⟨fun h=>h.elim (fun hb=>hb ▸ bb) (fun h=>h.2.2),
           fun hj=>if hb:j = b then Or.inl hb else Or.inr ⟨hb,fun ha=>aa (ha ▸ hj),hj⟩⟩
  · simp only [decide_eq_false aa,decide_eq_false bb,Bool.false_eq_true,ite_false,Finset.mem_erase]
    exact ⟨fun ⟨_,_,hj⟩=>hj,fun hj=>⟨fun hb=>bb (hb ▸ hj),fun ha=>aa (ha ▸ hj),hj⟩⟩
theorem eV {u} {T:aH} {k S} (h:Live u T k S) (v:List aH)
    (hv:v.Nodup) (eqv:v.toFinset = S):Run u (ac T) k (v.map ac):=by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq:[T].Perm v:=by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv;rw [eqv];ext x;simp only [List.mem_toFinset,List.mem_singleton,Finset.mem_singleton]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let ae:=((U.erase a).erase b).toList
    let ka:=decide (a ∈ U)
    let kb:=decide (b ∈ U)
    let mid:=aF kb b ae
    let tail:=aF ka a mid
    have er:ae.toFinset = (U.erase a).erase b:=Finset.toList_toFinset _
    have ar:a ∉ ae:=fun h=>Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br:b ∉ ae:=fun h=>Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
    have hr:ae.Nodup:=Finset.nodup_toList _
    have bm:=cH kb b ae hr br
    have am:a ∉ mid:=by
      cases h:kb
      · dsimp only [mid,aF];rw [h];exact ar
      · dsimp only [mid,aF];rw [h];intro hm;exact (List.mem_cons.mp hm).elim hab ar
    have nd:=cH ka a mid bm am
    have ht:tail.toFinset = U:=by
      change (aF ka a (aF kb b ae)).toFinset = U
      rw [c8,c8,er]
      exact bY a b U
    have hf:bA d a b ∉ tail:=fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress:=ih (bA d a b :: tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by rw [List.toFinset_cons,ht])
    change Run _ _ _ ((bA d a b :: aF ka a (aF kb b ae)).map ac) at progress
    rw [List.map_cons,eX,eX,ga] at progress
    have perm:(a :: b :: ae).Perm v:=by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm=>(List.mem_cons.mp hm).elim hab ar,List.nodup_cons.mpr ⟨br,hr⟩⟩) hv
      rw [List.toFinset_cons,List.toFinset_cons,er,eqv]
      ext j
      simp only [Finset.mem_insert,Finset.mem_erase]
      exact ⟨fun h=>h.elim (fun ha' => Or.inl ha') (fun h=>h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h=>Or.inr (Or.inr h.2.2))),
             fun h=>h.elim (fun ha' => Or.inl ha') (fun h=>h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj=>if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb',ha',hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem gy (f:au aR):bL (eP f) = fi (bL f):=by
  rw [← cg (fi (bL f)),iy,d5]
theorem ff (d:Bool) (f g:au aR):bL (aD d f g) = bT d (bL f) (bL g):=by
  apply aW;intro r;rw [bj,bQ,bj,bj];cases d <;> rfl
theorem cd {u} {X:List (au aR)} {a} (h:D u X a) :
    cL u ((X.map bL).map (cw u)) (bL a):=by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply bU
    cases b
    · exact Or.inl (aW fun i=>(bj _ i).trans (aY i).symm)
    · exact Or.inr (aW fun i=>(bj _ i).trans (bq i).symm)
  · have:=gy a
    refine Or.inl ?_
    rw [← f0,← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem dW {u} {ad:List (au aR)} {p X}
    (h:Reach u ad p X) {T k S} (run:Live u T k S)
    (sub : ∀ a ∈ S,a ∈ (X.map bL).map (cw u)) :
    ∃ l V,l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V,a ∈ (ad.map bL).map (cw u):=by
  induction h using Reach.ind generalizing k S with
  | start=>exact ⟨k,S,by omega,run,sub⟩
  | @two p X a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,ff] at sub
    have rep:=eh d (cd ha) (cd hb)
    obtain ⟨k',S',hk,run',sub'⟩:=ei (c:=1) run (rep.imp id (fun h=>⟨rfl,h⟩))
      (fun a hm=>(List.mem_cons.mp (sub a hm)).elim (fun e=>List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l,V,hl,hr,hs⟩:=ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def aU (a:aH):Bool := !(bit 0 a)
theorem fZ {u} {w:List aH} (h:w.all aU = true):w.map (cw u) = w:=by
  have e:w.map (cw u) = w.map id:=by
    apply List.map_congr_left
    intro a ha
    exact fC (by have hw:=List.all_eq_true.mp h a ha;simp only [aU,Bool.not_eq_true'] at hw;exact hw)
  rw [e,List.map_id]
theorem fG {u} {ad:List aH} {p X T} (hp:aG T) (nT:aU T = true) (nR:ad.all aU = true)
    (h:Reach u (ad.map ac) p X) (hit:D u X (ac T)) :
    ∃ k S,k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S,a ∈ ad:=by
  have hm:=cd hit
  rw [cg] at hm
  unfold cL at hm
  rw [fC (by simp only [aU,Bool.not_eq_true'] at nT;exact nT)] at hm
  have mem:=hm.resolve_right (fun hn=>hn hp)
  obtain ⟨l,V,hl,hr,hs⟩:=dW h (Live.stop hp) (fun a ha=>by rw [Finset.mem_singleton.mp ha];exact mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e:(ad.map ac).map bL = ad:=by simp only [List.map_map,Function.comp_def,cg,List.map_id']
  rw [e,fZ nR] at hs
  exact hs
theorem bK {u T k S} (h:Live u T k S) {r s:aR}
    (diff:bit r T ≠ bit s T) : ∃ a ∈ S,bit r a ≠ bit s a:=by
  induction h using Live.ind with
  | stop hp=>exact ⟨_,Finset.mem_singleton_self _,diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩:=ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq:bit r a = bit s a
      · refine ⟨b,Finset.mem_insert_of_mem (Finset.mem_insert_self ..),?_⟩
        intro beq
        exact hd (by rw [bX,bX,aeq,beq])
      · exact ⟨a,Finset.mem_insert_self ..,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩
theorem dh {u T k S} (h:Live u T k S) (ad:List aH) (a:aH)
    (sub : ∀ v ∈ S,v ∈ ad) (r s:aR) (diff:bit r T ≠ bit s T)
    (isolated : ∀ v ∈ ad,v ≠ a → bit r v = bit s v):a ∈ S:=by
  obtain ⟨v,hv,hd⟩:=bK h diff
  by_cases veq:v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem cN {u T k S} (h:Live u T k S) (none:u = false) {r s:aR}
    (pos:bit r T = true) (negRow:bit s T = false) : ∃ a ∈ S,bit r a = true ∧ bit s a = false:=by
  induction h using Live.ind with
  | stop hp=>exact ⟨_,Finset.mem_singleton_self _,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩:=ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bX] at hp hn
      subst none
      rcases aJ hd with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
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
def iJ (u:Bool) (ad:List aH) (T:aH) (L:Nat):Prop :=
  ∀ p X,Reach u (ad.map ac) p X → D u X (ac T) → L ≤ p
def af (u:Bool) (T:aH) (cap:Nat) (S:Finset aH):Prop := ∀ k,k ≤ cap → ¬Live u T k S
def dk (T:aH) (ad:List aH) (a:aH):Prop :=
  ∃ r s:aR,bit r T ≠ bit s T ∧ ∀ v ∈ ad,v ≠ a → bit r v = bit s v
theorem dp {u ad T L} (hp:aG T) (nT:aU T = true) (nR:ad.all aU = true)
    (essential : ∀ a ∈ ad,dk T ad a)
    (noRun:af u T L ad.toFinset):iJ u ad T (L + 1):=by
  intro p X h ha
  obtain ⟨k,S,hk,run,hs⟩:=fG hp nT nR h ha
  have he:ad.toFinset = S:=by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩:=essential _ hm
    exact dh run ad a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem bS {v:aH} (hv:aG v) : ¬ah (ac v):=by
  rintro ⟨b,h⟩
  have hr:cL false [] v:=by
    apply bU
    cases b
    · exact Or.inl (aW fun i=>(congrFun h i).trans (aY i).symm)
    · exact Or.inr (aW fun i=>(congrFun h i).trans (bq i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a:Nat):aH:=BitVec.ofNat 64 a
def bB:Nat:=18446744073709551615
def eM (w p:Nat):Bool:=Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem fK (w p:Nat):eM w p = w.testBit p:=by
  unfold eM
  rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
def eN (w m:Nat):Bool := !(Nat.beq (Nat.land w m) 0)
def xN:Nat → Nat
  | 0=>12297829382473034410
  | 1=>14757395258967641292
  | 2=>17361641481138401520
  | 3=>18374966859414961920
  | 4=>18446462603027742720
  | _=>18446744069414584320
def nb (o a b:Nat):Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem aw (r:aR) (a:Nat):bit r (W a) = a.testBit r.val:=by
  unfold bit W;rw [BitVec.getLsbD_ofNat];simp only [r.isLt,decide_true,Bool.true_and]
theorem aA (a b i:Nat):(Nat.land a b).testBit i = (a.testBit i && b.testBit i):=Nat.testBit_and ..
theorem bC (a b i:Nat):(Nat.lor a b).testBit i = (a.testBit i || b.testBit i):=Nat.testBit_or ..
theorem cE (a b i:Nat):(Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i):=Nat.testBit_xor ..
theorem iw {a b:Nat} (h:a ≠ b):Nat.beq a b = false:=by
  cases e:Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem cc (w p:Nat):eN w (Nat.pow 2 p) = w.testBit p:=by
  unfold eN
  cases hw:w.testBit p
  · have hz:Nat.land w (Nat.pow 2 p) = 0:=Nat.eq_of_testBit_eq fun i=>by
      rw [aA,show Nat.pow 2 p = 2 ^ p from rfl,Nat.testBit_two_pow,Nat.zero_testBit]
      by_cases hi:p = i
      · subst hi;rw [hw];rfl
      · simp only [hi,decide_false,Bool.and_false]
    rw [hz];rfl
  · have hnz:Nat.land w (Nat.pow 2 p) ≠ 0:=by
      intro hz
      have htb:=congrArg (fun z=>z.testBit p) hz
      rw [aA,show Nat.pow 2 p = 2 ^ p from rfl,Nat.testBit_two_pow,decide_eq_true rfl,Bool.and_true,hw,Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [iw hnz];rfl
theorem gA (o a b:Nat):W (nb o a b) = bA o (W a) (W b):=by
  apply aW;intro r;rw [bX,aw,aw,aw]
  by_cases h0:o = 0
  · subst h0;exact aA a b _
  by_cases h1:o = 1
  · subst h1;exact bC a b _
  by_cases h2:o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [cE,aA];cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb;rw [iw h0,iw h1,iw h2];simp only [Bool.cond_false,h0,h1,h2,ite_false]
    rw [cE,aA];cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem gD (u:Bool) (o:Nat) (h:(u || Nat.blt o 2) = true) : ∃ e,aI u e ∧ ∀ a b,bA o a b = bA e a b:=by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _=>rfl⟩;simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h:o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _=>rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0:o ≠ 0:=by omega
      have h1:o ≠ 1:=by omega
      have h2:o ≠ 2:=by omega
      simp only [bA,h0,h1,h2,Nat.reduceEqDiff,ite_false]
theorem js:W bB = dj:=by
  apply aW;intro r;rw [aw,bq];revert r;decide +kernel
theorem iK {a b:Nat} (ha:a < 2 ^ 64) (hb:b < 2 ^ 64) (h:W a = W b):a = b:=by
  have:=congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def bh (R:List Nat):List aH:=R.map fun i=>W (xN i)
def ge (u:Bool) (R:List Nat) (T L:Nat):Prop:=iJ u (bh R) (W T) L
def bo (T:Nat) (R:List Nat) (E:List (Nat × Nat × Nat)):Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (bh R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e=>decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i=>i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev j2 (T:Nat) (R:List Nat):Prop :=
  T < 2 ^ 64 ∧ aU (W T) = true ∧ (bh R).Nodup ∧ (bh R).all aU = true ∧
  (∀ a ∈ bh R,dk (W T) (bh R) a) ∧ aG (W T)
theorem bP {T R E} (h:bo T R E = true):j2 T R:=by
  simp only [bo,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩:=h
  have ess : ∀ a ∈ bh R,dk (W T) (bh R) a:=by
    intro a ha
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e,hem,rfl⟩:=List.mem_map.mp hi
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩:=he e hem
    refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,?_,?_⟩
    · rw [aw,aw];intro eq;simp only [eq,bne_self_eq_false,Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hv
      rw [aw,aw]
      have:=h4 j hj
      simp only [Bool.or_eq_true,beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT,?_,nd,?_,ess,?_⟩
  · have:bit 0 (W T) = false:=(aw 0 T).trans h0;simp only [aU,this,Bool.not_false]
  · rw [List.all_eq_true];intro a ha;obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    have:bit 0 (W (xN i)) = false:=(aw 0 _).trans (by have hp:=pr i hi;cases he:(xN i).testBit 0;exact he;rw [he] at hp;exact Bool.noConfusion hp)
    simp only [aU,this,Bool.not_false]
  · cases R with
    | nil=>exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r,s,hd,_⟩:=ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh;rw [hh,aY,aY] at hd;exact hd rfl
      · intro hh;rw [hh,bq,bq] at hd;exact hd rfl
theorem j6 {u T R E K} (hB:bo T R E = true) (h:af u (W T) K (bh R).toFinset) :
    ge u R T (K + 1):=by
  have b:=bP hB
  exact dp b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem em : ∀ (i:Fin 6) (q:Fin 64),(xN i.val).testBit q.val = q.val.testBit i.val:=by
  intro i;fin_cases i <;> decide +kernel
def aZ (ws:List aH) (a b:aH) (d:Nat) (ka kb:Bool):List aH :=
  bA d a b :: aF ka a (aF kb b ((ws.erase a).erase b))
theorem d7 {l:List aH} (h:l.Nodup) (a:aH):(l.erase a).toFinset = l.toFinset.erase a:=by
  ext x;simp only [List.mem_toFinset,h.mem_erase_iff,Finset.mem_erase]
theorem gh {u} {T:aH} {cap:Nat} {ws:List aH} (hn:ws.Nodup) (out:T ∉ ws)
    (twoStep : ∀ a ∈ ws,∀ b ∈ ws,∀ d,aI u d → ∀ ka kb,a ≠ b → bA d a b ∉ ws →
      aG (bA d a b) → (aZ ws a b d ka kb).length ≤ cap →
      af u T (cap - 1) (aZ ws a b d ka kb).toFinset) :
    af u T cap ws.toFinset:=by
  classical
  intro k hk h
  generalize he:ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp=>exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am:a ∈ ws:=List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm:b ∈ ws:=List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh:bA d a b ∉ ws:=fun h=>hf (he ▸ List.mem_toFinset.mpr h)
    have hz:=dw tail _ (Finset.mem_insert_self _ _)
    let ka:=decide (a ∈ U)
    let kb:=decide (b ∈ U)
    let ae:=(ws.erase a).erase b
    have er:ae.toFinset = (ws.toFinset.erase a).erase b:=by
      rw [show ae = (ws.erase a).erase b by rfl,d7 (hn.erase _) b,d7 hn a]
    have her:((insert a (insert b U)).erase a).erase b = (U.erase a).erase b:=by
      ext j;simp only [Finset.mem_erase,Finset.mem_insert]
      exact ⟨fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,hj.elim (fun h=>absurd h haj) (fun h=>h.elim (fun h=>absurd h hbj) id)⟩,
             fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,Or.inr (Or.inr hj)⟩⟩
    have ke:(aF ka a (aF kb b ae)).toFinset = U:=by
      rw [c8,c8,er,he,her]
      exact bY a b U
    have rn:ae.Nodup:=(hn.erase _).erase _
    have ar:a ∉ ae:=fun h=>(hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br:b ∉ ae:=(hn.erase a).not_mem_erase
    have nk:=cH kb b ae rn br
    have ax:a ∉ aF kb b ae:=by cases hkb:kb;exact ar;simp only [aF,ite_true,List.mem_cons,not_or];exact ⟨hab,ar⟩
    have nd:(aZ ws a b d ka kb).Nodup:=by
      refine List.nodup_cons.mpr ⟨?_,cH ka a _ nk ax⟩
      intro h;exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq:(aZ ws a b d ka kb).toFinset = insert (bA d a b) U:=by
      change (bA d a b :: aF ka a (aF kb b ae)).toFinset = _;rw [List.toFinset_cons,ke]
    have sc:=gn tail
    have len:(aZ ws a b d ka kb).length ≤ cap:=by rw [← List.toFinset_card_of_nodup nd,eq];omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def eI (u:Bool) (o:Nat):Bool:=u || Nat.blt o 2
def bl (b:Bool):Nat:=bif b then 1 else 0
def bE (ae:List Nat) (a b z:Nat) (ka kb:Bool):List aH:=W z :: aF ka (W a) (aF kb (W b) (ae.map W))
def mem1 (z:Nat) (l:List Nat):Bool:=l.any fun x=>Nat.beq x z
def bf (ae:List Nat) (a b z:Nat) (ka kb:Bool):List Nat :=
  z :: (bif ka then a :: (bif kb then b :: ae else ae) else bif kb then b :: ae else ae)
theorem dQ (ae:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((bf ae a b z ka kb).map W).toFinset = (bE ae a b z ka kb).toFinset:=by
  ext v;cases ka <;> cases kb <;> simp only [bf,bE,aF,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,List.mem_map]
theorem fq (ae:List Nat) (a b z:Nat) (ka kb:Bool) :
    (bf ae a b z ka kb).length = (bE ae a b z ka kb).length:=by
  cases ka <;> cases kb <;> simp only [bf,bE,aF,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.length_cons,List.length_map]
theorem fr {ae:List Nat} {a b z x:Nat} {ka kb:Bool} (hx:x ∈ bf ae a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ ae:=by
  cases ka <;> cases kb <;> simp only [bf,Bool.cond_false,Bool.cond_true,List.mem_cons] at hx
  · exact hx.elim (fun h=>Or.inl h) (fun h=>Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h)))))
theorem gm {ae:List Nat} {a b z:Nat} {ka kb:Bool} (nk:(bE ae a b z ka kb).Nodup) :
    ((bf ae a b z ka kb).map W).Nodup:=by
  apply List.dedup_eq_self.mp;apply (List.dedup_sublist _).eq_of_length
  have c1:((bf ae a b z ka kb).map W).toFinset.card = (bE ae a b z ka kb).length:=by
    rw [dQ,List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1;rw [c1,List.length_map,fq]
def lD:List α → Nat → Option α
  | [],_=>none
  | x :: _,0=>some x
  | _ :: xs,n + 1=>lD xs n
theorem eH : ∀ {l:List α} {n:Nat} {x:α},lD l n = some x → x ∈ l
  | [],_,_,h=>by cases h
  | _ :: _,0,_,h=>by cases h;exact List.mem_cons_self ..
  | _ :: _,_ + 1,_,h=>List.mem_cons_of_mem _ (eH h)
def jt:List Nat → Bool
  | []=>true
  | [x]=>Nat.blt x (2 ^ 64)
  | x :: y :: l=>Nat.blt x y && jt (y :: l)
theorem gB {l:List Nat} (h:jt l = true):l.Pairwise (· < ·) ∧ ∀ x ∈ l,x < 2 ^ 64:=by
  induction l with
  | nil=>exact ⟨List.Pairwise.nil,fun _ h=>by cases h⟩
  | cons x l ih =>
    cases l with
    | nil=>simp only [jt,Nat.blt_eq] at h;exact ⟨List.pairwise_singleton _ _,fun v hv=>by rw [List.mem_singleton.mp hv];exact h⟩
    | cons y l =>
      simp only [jt,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩:=ih h.2
      have hy:=List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_,i1⟩,fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
theorem gf {l:List Nat} (h:jt l = true):l.Nodup ∧ (l.map W).Nodup:=by
  obtain ⟨h1,h2⟩:=gB h
  have nd:l.Nodup:=h1.imp (fun h=>Nat.ne_of_lt h)
  refine ⟨nd,nd.map_on fun x hx y hy e=>iK (h2 x hx) (h2 y hy) e⟩
def co (u:Bool) (T k:Nat) (Ws:List (List Nat)):Prop :=
  ∀ s ∈ Ws,af u (W T) k (s.map W).toFinset
theorem fj (u T k):co u T k []:=fun _ h=>by cases h
theorem d1 {u T k D1 D2} (h1:co u T k D1) (h2:co u T k D2):co u T k (D1 ++ D2):=by
  intro st hst;rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
private lemma bk {z:Nat} {s:List Nat} (hnot0:W z ≠ zero) (hnot1:W z ≠ dj) (hfresh:W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z bB || mem1 z s) = false:=by
  cases h:Nat.beq z 0 || Nat.beq z bB || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0];rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf];exact js))
    · obtain ⟨y,hy,e⟩:=List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e];exact List.mem_map_of_mem hy))
theorem aq {u R T E K W'} (hB:bo T R E = true) (hI:co u T K W')
    (h:W'.contains (R.map xN) = true):ge u R T (K + 1):=by
  apply j6 hB
  simp only [List.contains_eq_mem,decide_eq_true_eq] at h
  have:=hI (R.map xN) h
  simpa only [bh,List.map_map,Function.comp_def] using this
def ab {R S:Type} (rows:S → R) (a:au R):au S:=fun r=>a (rows r)
theorem d6 {R S:Type} (rows:S → R) (k:Bool) (a:au R) (ws) :
    (aF k a ws).map (ab rows) = aF k (ab rows a) (ws.map (ab rows)):=by cases k <;> rfl
theorem cR {R S:Type} (rows:S → R) (d) (a b:au R) :
    ab rows (dm d a b) = dm d (ab rows a) (ab rows b):=by unfold dm;split_ifs <;> rfl
theorem eJ {R S:Type} {u} (rows:S → R) {bw s ws} (h:Run u bw s ws) :
    Run u (ab rows bw) s (ws.map (ab rows)):=by
  induction h using Run.ind with
  | stop=>exact Run.stop
  | perm p _ ih=>exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih=>simp only [List.map_cons,d6,cR] at ih ⊢;exact Run.two op hd ka kb ih
theorem dJ {R S:Type} {u} (rows:S → R) {bw s ws} (h:Run u bw s ws)
    (nc : ¬ah (ab rows bw)) {ad:List (au S)} {p X L}
    (hp:Reach u ad p X) (hs:dY u X (ws.map (ab rows)))
    (hl : ∀ q bs,Reach u ad q bs → D u bs (ab rows bw) → L ≤ q) :
    L + dI (ws.map (ab rows)) ≤ p + s:=by
  obtain ⟨q,bs,hq,ht,hle⟩:=du nc (eJ rows h) ad hp hs
  have hqle:=hl q bs hq ht
  omega
abbrev an:=Nat × Nat × List Nat × Bool
def cF (u:Bool) (R:List Nat) (T:Nat) (s:an):Prop :=
  (∃ (f:aR → aR) (ad:List aH),(∀ r,bit (f r) (W s.1) = true) ∧
    (∀ a ∈ bh R,D u (ad.map ac) (ab f (ac a))) ∧
    ¬ah (ab f (ac (W T))) ∧
    ∀ p X,Reach u (ad.map ac) p X → D u X (ab f (ac (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1,v ∈ R
def av (u:Bool) (d:Nat) (P:List Nat) (v:Nat):Bool :=
  let m:=Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x=>Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v:Nat):Nat :=
  let m:=Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def fd (d:Nat):List Nat → Nat
  | []=>0
  | v :: l=>Nat.add (cn d v) (fd d l)
def fs (u:Bool) (P:List Nat):List (Nat × Nat × Nat) → List Nat
  | []=>P
  | c :: cs=>fs u (bif eI u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def eU (d:Nat) (vs:List Nat):List Nat:=vs.map fun v=>Nat.land (xN v) d
abbrev RF (f:aR → aR) (v:Nat):au aR:=ab f (ac (W v))
def PS (u:Bool) (f:aR → aR) (X:List (au aR)) (P:List Nat):Prop := ∀ v ∈ P,D u X (RF f v)
theorem cD (f:aR → aR) (v:Nat) (r:aR):RF f v r = v.testBit (f r).val:=aw _ _
theorem dL {f:aR → aR} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (v:Nat):RF f (Nat.land v d) = RF f v:=by
  funext r;have h:=dom r;rw [aw] at h;rw [cD,cD]
  have:(Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val):=Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem eK {f:aR → aR}:RF f 0 = fun _=>false:=by funext r;rw [cD];exact Nat.zero_testBit _
theorem hK {f:aR → aR} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true):RF f d = fun _=>true:=by funext r;exact dom r
theorem fJ {f:aR → aR} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (m:Nat):RF f (Nat.xor d m) = eP (RF f m):=by
  funext r;have h:=dom r;rw [aw] at h;change RF f (Nat.xor d m) r = !(RF f m r);rw [cD,cD]
  have:(Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)):=Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem gF {f:aR → aR} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (v:Nat):cn d v ≤ bM (RF f v):=by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c:ah (RF f v):=by
      rw [← dL dom v];rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,eK];exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,hK dom];exact ⟨true,rfl⟩
    simp only [bM,c,↓reduceIte];exact Nat.le_refl 1
theorem j3 {u} {f:aR → aR} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {X P v} (hP:PS u f X P)
    (h:av u d P v = true):D u X (RF f v):=by
  simp only [av,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true] at h
  rw [← dL dom v]
  rcases h with (h | h) | ⟨x,hx,h | ⟨hu,h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h,eK];exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,hK dom];exact Or.inr (Or.inl ⟨true,rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h];exact hP x hx
  · have e:=hP x hx;rw [Nat.eq_of_beq_eq_true h,fJ dom] at e
    have e' := bz hu e;rwa [ch] at e'
theorem hG {u} {f:aR → aR} {ad X p P} (o a b:Nat) (ho:eI u o = true) (hr:Reach u ad p X) (hP:PS u f X P)
    (ha:D u X (RF f a)) (hb:D u X (RF f b)) :
    ∃ ap,Reach u ad (p + 1) ap ∧ PS u f ap P ∧ D u ap (RF f (nb o a b)) ∧ ∀ v,D u X v → D u ap v:=by
  obtain ⟨e,he,heq⟩:=gD u o ho
  have hn:RF f (nb o a b) = dm e (RF f a) (RF f b):=by unfold RF;rw [gA,heq,ga,cR]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩:=dO (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv=>bn _ (hP v hv),?_,fun v hv=>bn _ hv⟩
  rw [hn,e1];exact Or.inl (List.mem_cons_self ..)
theorem fM {u} {f:aR → aR} {X P} (hP:PS u f X P) (i:Nat):D u X (RF f (P.getD i 0)):=by
  rw [List.getD_eq_getElem?_getD]
  cases h:P[i]? with
  | none=>exact Or.inr (Or.inl ⟨false,eK⟩)
  | some a=>exact hP a (List.mem_of_getElem? h)
theorem go {u} {f:aR → aR} {ad} (cs:List (Nat × Nat × Nat)) {X p P} (hr:Reach u ad p X)
    (hP:PS u f X P) : ∃ ap,Reach u ad (p + cs.length) ap ∧ PS u f ap (fs u P cs):=by
  induction cs generalizing X p P with
  | nil=>exact ⟨X,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ ap,Reach u ad (p + 1) ap ∧ PS u f ap (bif eI u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P):=by
      cases ho:eI u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv=>bn _ (hP v hv)⟩
      · obtain ⟨ap,h1,h2,h3,_⟩:=hG c.1 _ _ ho hr hP (fM hP c.2.1) (fM hP c.2.2)
        refine ⟨ap,h1,fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv];exact h3
    obtain ⟨ap,h1,this⟩:=big
    obtain ⟨out,o1,o2⟩:=ih h1 this
    exact ⟨out,by rw [List.length_cons,show p + (cs.length + 1) = p + 1 + cs.length by omega];exact o1,o2⟩
abbrev bR:=Nat × Nat × Nat × List Nat
def cG (u:Bool) (d v:Nat):Nat :=
  let nv:=Nat.xor d v
  if u && Nat.blt nv v then nv else v
def avD (u:Bool) (d:Nat) (P:List Nat) (m:Nat):Bool :=
  P.contains (cG u d m)
def cq (u:Bool) (d:Nat) (P:List Nat):List Nat → Nat → Option Nat
  | [],acc=>some acc
  | v :: vs,acc =>
    let m:=Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then cq u d P vs (Nat.add acc 1)
    else if avD u d P m then cq u d P vs acc
    else none
def dv (d:Nat) (ka:Bool) (a:Nat):Nat:=bif ka then cn d a else 0
def et (u:Bool) (k:Nat) (ae:List Nat) (a b z:Nat) (ka kb:Bool) (c:bR):Bool :=
  match cq u c.1 c.2.2.2 ae 0 with
  | none=>false
  | some s0 =>
    let ma:=Nat.land a c.1
    let ca:=Nat.beq ma 0 || Nat.beq ma c.1
    if ka && !(ca || avD u c.1 c.2.2.2 ma) then false else
    let mb:=Nat.land b c.1
    let cb:=Nat.beq mb 0 || Nat.beq mb c.1
    if kb && !(cb || avD u c.1 c.2.2.2 mb) then false else
    let mz:=Nat.land z c.1
    let cz:=Nat.beq mz 0 || Nat.beq mz c.1
    let sum:=Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif ka && ca then 1 else 0) (bif kb && cb then 1 else 0)))
    if cz || avD u c.1 c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 sum)
    else (ca || avD u c.1 c.2.2.2 ma) && (cb || avD u c.1 c.2.2.2 mb) &&
      Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 sum)
theorem cT {u} {f:aR → aR} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {X P} (hP:PS u f X P) {v}
    (h:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    D u X (RF f v):=by
  have hp:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) = true ∨
      avD u d P (Nat.land v d) = true:=by
    simpa only [Bool.or_eq_true] using h
  rcases hp with hc | ha
  · exact j3 dom hP (by unfold av;dsimp only;rw [hc,Bool.true_or])
  · have hm:cG u d (Nat.land v d) ∈ P:=by
      simpa only [avD,List.contains_eq_mem,decide_eq_true_eq] using ha
    have got:=hP _ hm
    rw [← dL dom v]
    unfold cG at got
    dsimp only at got
    split at got
    · rename_i hn
      rw [fJ dom] at got
      simp only [Bool.and_eq_true] at hn
      have out:=bz hn.1 got
      rwa [ch] at out
    · exact got
theorem cU {u} {f:aR → aR} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {X P} (hP:PS u f X P) :
    ∀ (l:List Nat) (acc s0:Nat),cq u d P l acc = some s0 →
      (∀ v ∈ l,D u X (RF f v)) ∧ acc + fd d l = s0
  | [],acc,s0,h=>by
    simp only [cq,Option.some.injEq] at h
    exact ⟨fun _ hv=>(by cases hv),by rw [fd,Nat.add_zero];exact h⟩
  | v :: vs,acc,s0,h=>by
    unfold cq at h;dsimp only at h
    cases hc:Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc,Bool.false_eq_true,↓reduceIte] at h
      cases ha:avD u d P (Nat.land v d)
      · simp only [ha,Bool.false_eq_true,↓reduceIte] at h;cases h
      · simp only [ha,↓reduceIte] at h
        obtain ⟨ih1,ih2⟩:=cU dom hP vs acc s0 h
        refine ⟨fun x hx => ?_,?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact cT dom hP (by rw [ha,Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (fd d vs)) = s0
          rw [hc];simp only [Bool.cond_false,Nat.add_eq,Nat.zero_add];exact ih2
    · simp only [hc,↓reduceIte] at h
      obtain ⟨ih1,ih2⟩:=cU dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_,?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact cT dom hP (by rw [hc,Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (fd d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true,Nat.add_eq] at ih2 ⊢
        omega
theorem iF {f:aR → aR} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (l:List Nat) :
    fd d l ≤ dI (l.map (RF f)):=by
  induction l with
  | nil=>exact Nat.le_refl 0
  | cons v l ih=>rw [List.map_cons,cj];exact Nat.add_le_add (gF dom v) ih
theorem d8 {f:aR → aR} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (ka:Bool) (a:Nat) (l:List (au aR)) :
    dv d ka a + dI l ≤ dI (aF ka (RF f a) l):=by
  cases ka
  · simp only [dv,aF,Bool.cond_false,Bool.false_eq_true,ite_false,Nat.zero_add,Nat.le_refl]
  · exact Nat.add_le_add_right (gF dom a) _
theorem fO (f:aR → aR) (ae:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((bE ae a b z ka kb).map ac).map (ab f) =
      RF f z :: aF ka (RF f a) (aF kb (RF f b) (ae.map (RF f))):=by
  cases ka <;> cases kb <;> simp only [bE,aF,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.map_map,Function.comp_def,RF]
def hO (u:Bool) (_R:List Nat) (T:Nat) (c:bR):Prop :=
  ∃ (f:aR → aR) (ad:List aH) (X:List (au aR)),(∀ r,bit (f r) (W c.1) = true) ∧
    ¬ah (ab f (ac (W T))) ∧ Reach u (ad.map ac) c.2.2.1 X ∧ PS u f X c.2.2.2 ∧
    ∀ p X,Reach u (ad.map ac) p X → D u X (ab f (ac (W T))) → c.2.1 ≤ p
theorem gg {u R T c k ae a b o ka kb} (hc:hO u R T c) (ho:eI u o = true)
    (nd:(bE ae a b (nb o a b) ka kb).Nodup)
    (h:et u k ae a b (nb o a b) ka kb c = true) :
    af u (W T) k (bE ae a b (nb o a b) ka kb).toFinset:=by
  obtain ⟨f,ad,X,dom,nc,hr,hP,lo⟩:=hc
  unfold et at h
  cases hr0:cq u c.1 c.2.2.2 ae 0 with
  | none=>rw [hr0] at h;exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h;dsimp only at h
    obtain ⟨h1,hs0⟩:=cU dom hP ae 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    set ma:=Nat.land a c.1
    set ca:=Nat.beq ma 0 || Nat.beq ma c.1
    set mb:=Nat.land b c.1
    set cb:=Nat.beq mb 0 || Nat.beq mb c.1
    set mz:=Nat.land (nb o a b) c.1
    set cz:=Nat.beq mz 0 || Nat.beq mz c.1
    have hka:ka = true → (ca || avD u c.1 c.2.2.2 ma) = true:=by
      intro hkt;subst hkt;simp only [Bool.true_and] at h
      cases hx:(ca || avD u c.1 c.2.2.2 ma)
      · rw [hx] at h;exact Bool.noConfusion h
      · rfl
    simp only [show (ka && !(ca || avD u c.1 c.2.2.2 ma)) = false by cases ka;rfl;simp only [Bool.true_and,hka rfl,Bool.not_true],Bool.false_eq_true,↓reduceIte] at h
    have hkb:kb = true → (cb || avD u c.1 c.2.2.2 mb) = true:=by
      intro hkt;subst hkt;simp only [Bool.true_and] at h
      cases hx:(cb || avD u c.1 c.2.2.2 mb)
      · rw [hx] at h;exact Bool.noConfusion h
      · rfl
    simp only [show (kb && !(cb || avD u c.1 c.2.2.2 mb)) = false by cases kb;rfl;simp only [Bool.true_and,hkb rfl,Bool.not_true],Bool.false_eq_true,↓reduceIte] at h
    have hsum:s0 + ((bif cz then 1 else 0) + ((bif ka && ca then 1 else 0) + (bif kb && cb then 1 else 0))) =
        (fd c.1 ae + cn c.1 (nb o a b)) + (dv c.1 ka a + dv c.1 kb b):=by
      have e1:(bif cz then 1 else 0) = cn c.1 (nb o a b):=rfl
      have e2:(bif ka && ca then 1 else 0) = dv c.1 ka a:=by cases ka <;> rfl
      have e3:(bif kb && cb then 1 else 0) = dv c.1 kb b:=by cases kb <;> rfl
      rw [← hs0,e1,e2,e3];omega
    have key : ∃ q bank',Reach u (ad.map ac) q bank' ∧ PS u f bank' c.2.2.2 ∧ D u bank' (RF f (nb o a b)) ∧
        (∀ v,D u X v → D u bank' v) ∧
        k + q < c.2.1 + ((fd c.1 ae + cn c.1 (nb o a b)) + (dv c.1 ka a + dv c.1 kb b)):=by
      cases hz:cz || avD u c.1 c.2.2.2 mz
      · simp only [hz,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,Nat.blt_eq] at h
        obtain ⟨⟨ha',hb'⟩,hlt⟩:=h
        obtain ⟨ap,n1,n2,n3,n4⟩:=hG o a b ho hr hP (cT dom hP ha') (cT dom hP hb')
        refine ⟨_,ap,n1,n2,n3,n4,?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz,↓reduceIte,Nat.blt_eq] at h
        refine ⟨_,X,hr,hP,cT dom hP hz,fun _ h=>h,?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q,bank',r1,r2,r3,hadv,r4⟩:=key
    intro k' hk run
    have supp:dY u bank' (((bE ae a b (nb o a b) ka kb).map ac).map (ab f)):=by
      rw [fO]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ aF kb (RF f b) (ae.map (RF f)),D u bank' v:=by
        intro v hv
        cases kb
        · obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv;exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact cT dom r2 (hkb rfl)
          · obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv;exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact cT dom r2 (hka rfl)
        · exact kb' v hv
    have cX:=dJ f (eV run _ nd rfl) nc r1 supp lo
    rw [fO,cj] at cX
    have m1:=d8 dom ka a (aF kb (RF f b) (ae.map (RF f)))
    have m2:=d8 dom kb b (ae.map (RF f))
    have m3:=iF dom ae
    have m4:=gF dom (nb o a b)
    omega
def ba (u:Bool) (Z:List an) (c:Nat × List (Nat × Nat × Nat)):bR :=
  let s:=Z.getD c.1 (0,0,[],false)
  (s.1,s.2.1,c.2.length,(fs u (eU s.1 s.2.2.1) c.2).map (cG u s.1))
theorem ew {u d} {f:aR → aR} {X P} (dom : ∀ r,bit (f r) (W d) = true)
    (hP:PS u f X P):PS u f X (P.map (cG u d)):=by
  intro v hv
  obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv
  unfold cG
  dsimp only
  split
  · rename_i hn
    rw [fJ dom]
    simp only [Bool.and_eq_true] at hn
    exact bz hn.1 (hP x hx)
  · exact hP x hx
theorem aE {u R T} {Z:List an} {C:List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z,cF u R T s)
    (hC:C.all (fun c=>Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (ba u Z),hO u R T c:=by
  intro c hc
  obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hc
  have hi:q.1 < Z.length:=by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm:Z.getD q.1 (0,0,[],false) ∈ Z:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi];exact List.getElem_mem hi
  obtain ⟨⟨f,ad,dom,base,nc,lo⟩,hv⟩:=hZ _ hm
  have ps:PS u f (ad.map ac) (eU (Z.getD q.1 (0,0,[],false)).1 (Z.getD q.1 (0,0,[],false)).2.2.1):=by
    intro v hv'
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hv'
    rw [dL dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨X,b1,b2⟩:=go q.2 (Reach.start (u:=u) (ad:=ad.map ac)) ps
  exact ⟨f,ad,X,dom,nc,by simpa only [ba,Nat.zero_add] using b1,
    by simpa only [ba] using ew dom b2,lo⟩
def bv (f:aR → aR) (a:aH):=bL fun r=>bit (f r) a
theorem aX (f:aR → aR) (a:aH) (r:aR):bit r (bv f a) = bit (f r) a:=bj _ _
theorem fH (f:aR → aR) (d:Nat) (a b:aH):bv f (bA d a b) = bA d (bv f a) (bv f b):=by
  apply aW;intro r;simp only [aX,bX]
theorem fI (f:aR → aR) (onto:Function.Surjective f):Function.Injective (bv f):=by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩:=onto ⟨j,hj⟩
  have he:=congrArg (bit r) h
  change bit ⟨j,hj⟩ a = bit ⟨j,hj⟩ b
  rw [aX,aX,hr] at he
  exact he
theorem ds (f:aR → aR):bv f zero = zero ∧ bv f dj = dj:=by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (aX f zero ⟨j,hj⟩).trans ((aY _).trans (aY ⟨j,hj⟩).symm)
  · exact (aX f dj ⟨j,hj⟩).trans ((bq _).trans (bq ⟨j,hj⟩).symm)
theorem eW {u T k S} (h:Live u T k S) (f:aR → aR) (onto:Function.Surjective f) :
    Live u (bv f T) k (S.image (bv f)):=by
  have inj:=fI f onto
  obtain ⟨fz,fo⟩:=ds f
  have pp (v) (p:aG v):aG (bv f v) :=
    ⟨fun e=>p.1 (inj (e.trans fz.symm)),fun e=>p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp=>simp only [Finset.image_singleton];exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh:bv f (bA d a b) ∉ (insert a (insert b U)).image (bv f):=by
      intro hm;obtain ⟨v,hv,eq⟩:=Finset.mem_image.mp hm;exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,fH] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh=>hab (inj hh)) fresh ih
def hU:Nat → Nat
  | 0=>2459565876494606882 | 1=>868082074056920076 | 2=>67555025218437360
  | 3=>280375465148160 | _=>4294901760
def hV:Nat → Nat
  | 0=>4919131752989213764 | 1=>3472328296227680304 | 2=>1080880403494997760
  | 3=>71776119077928960 | _=>281470681743360
def j4:Nat → Nat
  | 0=>11068046444225730969 | 1=>14106333703424951235 | 2=>17298308644996116495
  | 3=>18374687579166474495 | _=>18446462598732906495
def di:Nat → Nat | 0=>1 | 1=>2 | 2=>4 | 3=>8 | _=>16
def cm (i v:Nat):Nat :=
  Nat.lor (Nat.lor (Nat.land v (j4 i)) (Nat.land v (hU i) <<< di i)) (Nat.land v (hV i) >>> di i)
def gc (i:Nat) (r:aR):aR :=
  if (hU i).testBit r.val then Fin.ofNat 64 (r.val + di i) else
    if (hV i).testBit r.val then Fin.ofNat 64 (r.val - di i) else r
def el (i:Nat) (r:aR):Prop :=
  ((j4 i).testBit r.val = true ∧ (gc i r).val = r.val ∧ (decide (di i ≤ r.val) && (hU i).testBit (r.val - di i)) = false ∧ (hV i).testBit (di i + r.val) = false) ∨
  ((j4 i).testBit r.val = false ∧ di i ≤ r.val ∧ (gc i r).val = r.val - di i ∧ (hU i).testBit (r.val - di i) = true ∧ (hV i).testBit (di i + r.val) = false) ∨
  ((j4 i).testBit r.val = false ∧ (gc i r).val = di i + r.val ∧ (decide (di i ≤ r.val) && (hU i).testBit (r.val - di i)) = false ∧ (hV i).testBit (di i + r.val) = true)
theorem cV : ∀ (i:Fin 5) (r:aR),el i.val r ∧ gc i.val (gc i.val r) = r:=by
  unfold el;decide +kernel
theorem dM (i:Nat) (hi:i < 5) (v:Nat):W (cm i v) = bv (gc i) (W v):=by
  apply aW;intro r;rw [aw,aX,aw]
  have e:(cm i v).testBit r.val = (((v.testBit r.val && (j4 i).testBit r.val) ||
      (decide (di i ≤ r.val) && (v.testBit (r.val - di i) && (hU i).testBit (r.val - di i)))) ||
      (v.testBit (di i + r.val) && (hV i).testBit (di i + r.val))):=by
    have s1:((Nat.land v (hU i) <<< di i).testBit r.val) =
        (decide (di i ≤ r.val) && (Nat.land v (hU i)).testBit (r.val - di i)):=by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (hU i))
    have s2:((Nat.land v (hV i) >>> di i).testBit r.val) =
        (Nat.land v (hV i)).testBit (di i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (hV i))
    unfold cm;rw [bC,bC,s1,s2,aA,aA,aA]
  rw [e]
  rcases (cV ⟨i,hi⟩ r).1 with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩
  · change (gc i r).val = r.val at h2;rw [h2];simp only [] at h1 h3 h4;rw [h1,h4]
    cases hd:decide (di i ≤ r.val) <;> simp only [hd,Bool.false_and,Bool.true_and] at h3 ⊢
    · simp only [Bool.and_true,Bool.and_false,Bool.or_false]
    · rw [h3];simp only [Bool.and_false,Bool.or_false,Bool.and_true]
  · change (gc i r).val = r.val - di i at h3;rw [h3];simp only [] at h1 h2 h4 h5;rw [h1,h4,h5,decide_eq_true h2]
    simp only [Bool.and_false,Bool.and_true,Bool.true_and,Bool.false_or,Bool.or_false]
  · change (gc i r).val = di i + r.val at h2;rw [h2];simp only [] at h1 h3 h4;rw [h1,h4]
    cases hd:decide (di i ≤ r.val) <;> simp only [hd,Bool.false_and,Bool.true_and] at h3 ⊢
    · simp only [Bool.and_false,Bool.false_or,Bool.and_true]
    · rw [h3];simp only [Bool.and_false,Bool.false_or,Bool.and_true]
def bH (l:List Nat) (v:Nat):Nat:=l.foldl (fun v i=>cm i v) v
theorem eg : ∀ (l:List Nat) (_hl : ∀ i ∈ l,i < 5) {a b:Nat},W (bH l a) = W (bH l b) → W a = W b
  | [],_,_,_,h=>h
  | i :: l,hl,a,b,h=>by
    have hi:i < 5:=hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
    have e:W (cm i a) = W (cm i b):=eg l hl' h
    rw [dM i hi a,dM i hi b] at e
    apply aW;intro r
    have e' := congrArg (bit (gc i r)) e
    rw [aX,aX,(cV ⟨i,hi⟩ r).2] at e'
    exact e'
def fe (T:Nat) (l:List Nat):Bool:=l.all (fun i=>Nat.blt i 5) && Nat.beq (bH l T) T
theorem fD {u T k} (l:List Nat) (hT:fe T l = true) (s:List Nat)
    (h:af u (W T) k ((s.map (bH l)).map W).toFinset):af u (W T) k (s.map W).toFinset:=by
  simp only [fe,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hT
  have hp : ∀ (l:List Nat) (hl : ∀ i ∈ l,i < 5) (T:Nat) (s:List Nat)
      (h:af u (W (bH l T)) k ((s.map (bH l)).map W).toFinset),
      af u (W T) k (s.map W).toFinset:=by
    intro l
    induction l with
    | nil=>intro _ _ s hs;rw [show (s.map (bH [])) = s from List.map_id s] at hs;exact hs
    | cons i l ih =>
      intro hl T s h
      have hi:i < 5:=hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
      have hs' : af u (W (cm i T)) k ((s.map (cm i)).map W).toFinset:=by
        apply ih hl' (cm i T) (s.map (cm i))
        have e1:(s.map (cm i)).map (bH l) = s.map (bH (i :: l)):=by rw [List.map_map];rfl
        have e2:bH l (cm i T) = bH (i :: l) T:=rfl
        rw [e1,e2];exact h
      intro k' hk run
      have onto:Function.Surjective (gc i):=fun r=>⟨gc i r,(cV ⟨i,hi⟩ r).2⟩
      have r2:=eW run (gc i) onto
      rw [← dM i hi T] at r2
      apply hs' k' hk
      have e:((s.map (cm i)).map W).toFinset = (s.map W).toFinset.image (bv (gc i)):=by
        ext v;simp only [List.mem_toFinset,List.mem_map,Finset.mem_image,exists_exists_and_eq_and,dM i hi]
      rw [e];exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2];exact h
abbrev lG:=Nat × Nat × Nat × Nat × Nat × Nat
abbrev gz:=Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def bF (q:lG):gz :=
  let ep0:=Nat.pow 2 q.1
  let en0:=Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1),ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0,Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0,Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def j5 (T:Nat) (q:lG):Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  eM T q.1 && eM T q.2.2.2.1 && eM T q.2.2.2.2.2 &&
  !(eM T q.2.1) && !(eM T q.2.2.1) && !(eM T q.2.2.2.2.1)
theorem cM (x y:Nat) (h:x &&& y = 0):x + y = x ^^^ y:=by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    by_cases hx:x = 0
    · subst hx;simp only [Nat.zero_add,Nat.zero_xor]
    · have h0:x.testBit 0 = false ∨ y.testBit 0 = false:=by
        have hb:=congrArg (fun t=>t.testBit 0) h
        simp only [Nat.testBit_and,Nat.zero_testBit,Bool.and_eq_false_iff] at hb
        exact hb
      have hxdiv:(x &&& y) / 2 = (x / 2) &&& (y / 2):=by
        apply Nat.eq_of_testBit_eq;intro i
        simp only [Nat.testBit_div_two,Nat.testBit_and]
      have ih' := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)) (y / 2)
        (by rw [← hxdiv,h])
      have hdiv:(x ^^^ y) / 2 = x / 2 ^^^ y / 2:=by
        apply Nat.eq_of_testBit_eq;intro i
        simp only [Nat.testBit_div_two,Nat.testBit_xor]
      have hmod_x:x % 2 = 0 ∨ x % 2 = 1:=Nat.mod_two_eq_zero_or_one x
      have hmod_y:y % 2 = 0 ∨ y % 2 = 1:=Nat.mod_two_eq_zero_or_one y
      have hxm:(x ^^^ y) % 2 = (x + y) % 2:=by
        have hb:(x ^^^ y).testBit 0 = (x + y).testBit 0:=by
          rw [Nat.testBit_xor,Nat.testBit_zero,Nat.testBit_zero,Nat.testBit_zero,Nat.add_mod]
          rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [h1,h2]
          · rfl
          · rfl
          · rfl
          · exfalso;rw [Nat.testBit_zero,Nat.testBit_zero,h1,h2] at h0;exact absurd h0 (by decide)
        simp only [Nat.testBit_zero,decide_eq_decide] at hb
        have:(x ^^^ y) % 2 < 2:=Nat.mod_lt _ (by decide)
        have:(x + y) % 2 < 2:=Nat.mod_lt _ (by decide)
        omega
      have hc:(x + y) / 2 = x / 2 + y / 2:=by
        rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [Nat.testBit_zero,Nat.testBit_zero,h1,h2] at h0
        · omega
        · omega
        · omega
        · exact absurd h0 (by decide)
      have hd1:=Nat.div_add_mod (x ^^^ y) 2
      have hd2:=Nat.div_add_mod (x + y) 2
      omega
theorem dN (a b:Nat):b - (a &&& b) = (a &&& b) ^^^ b:=by
  have h0:(a &&& b) &&& ((a &&& b) ^^^ b) = 0:=by
    apply Nat.eq_of_testBit_eq;intro i
    simp only [Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1:(a &&& b) ^^^ ((a &&& b) ^^^ b) = b:=by
    apply Nat.eq_of_testBit_eq;intro i
    simp only [Nat.testBit_xor,Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd:=cM (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
theorem bZ {a b K:Nat} (ha:a < 2 ^ K):Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem bI (a b i:Nat):(Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)):=by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he:=dN b a
  rw [he,Nat.testBit_xor,Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem dD {K v:Nat}:Nat.sub (2 ^ K - 1) v < 2 ^ K:=by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos:0 < 2 ^ K:=Nat.two_pow_pos K
  omega
theorem eo {K v:Nat} (hv:v < 2 ^ K):Nat.land (2 ^ K - 1) v = v:=by
  apply Nat.eq_of_testBit_eq;intro i
  rw [aA,Nat.testBit_two_pow_sub_one]
  by_cases hi:i < K
  · simp only [hi,decide_true,Bool.true_and]
  · have hv0:v.testBit i = false:=Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi,hv0,decide_false,Bool.false_and]
theorem dE {K v:Nat} (hv:v < 2 ^ K) {i:Nat} (hi:i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i):=by
  conv_lhs=>rw [← eo hv]
  rw [bI,Nat.testBit_two_pow_sub_one]
  simp only [hi,decide_true,Bool.true_and]
theorem bJ {K m:Nat} (hm:m < 2 ^ K) (hne:Nat.beq m (2 ^ K - 1) = false) :
    ∃ idx < K,m.testBit idx = false:=by
  by_contra h
  have hm_eq:m = 2 ^ K - 1:=by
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
def aT (N:Nat):Nat → Nat
  | 0=>0
  | m + 1=>Nat.add 1 (Nat.mul (aT N m) (Nat.pow 2 N))
theorem db (N:Nat) : ∀ (m x:Nat),x < 2 ^ N → Nat.mul x (aT N m) < 2 ^ (m * N)
  | 0,x,_=>by simp only [aT,Nat.zero_mul,Nat.pow_zero];exact Nat.zero_lt_one
  | m + 1,x,hx=>by
    have ih:=db N m x hx
    change x * (1 + aT N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm x (aT N m),Nat.succ_mul,Nat.pow_add,Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1:x * aT N m + 1 ≤ 2 ^ (m * N):=ih
    calc x + aT N m * x * 2 ^ N < 2 ^ N + aT N m * x * 2 ^ N:=Nat.add_lt_add_right hx _
      _ = aT N m * x * 2 ^ N + 2 ^ N:=Nat.add_comm _ _
      _ = (x * aT N m + 1) * 2 ^ N:=by rw [Nat.mul_comm (aT N m) x,Nat.add_mul,Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N:=Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N):=Nat.mul_comm _ _
theorem dc (N:Nat) : ∀ (m x:Nat),x < 2 ^ N → ∀ i j,i < m → j < N →
    (Nat.mul x (aT N m)).testBit (i * N + j) = x.testBit j
  | 0,_,_,i,_,hi,_=>by omega
  | m + 1,x,hx,i,j,hi,hj=>by
    have e:Nat.mul x (aT N (m + 1)) = 2 ^ N * Nat.mul x (aT N m) + x:=by
      change x * (1 + aT N m * 2 ^ N) = _
      rw [Nat.mul_add,Nat.mul_one,Nat.add_comm x,← Nat.mul_assoc,Nat.mul_comm x (aT N m)]
      rw [Nat.mul_comm (aT N m) x,Nat.mul_comm (x * aT N m) (2 ^ N)]
      rfl
    rw [e,Nat.testBit_two_pow_mul_add _ hx]
    cases i with
    | zero=>simp only [Nat.zero_mul,Nat.zero_add,hj,ite_true]
    | succ i' =>
      have hge : ¬ (Nat.succ i' * N + j < N):=by
        have h1:N ≤ Nat.succ i' * N:=Nat.le_mul_of_pos_left N (Nat.succ_pos i')
        omega
      simp only [hge,↓reduceIte]
      rw [Nat.succ_mul,Nat.add_assoc,Nat.add_comm N j,← Nat.add_assoc,Nat.add_sub_cancel]
      exact dc N m x hx i' j (by omega) hj
def bu (bV bd:Nat) (w:Nat):List Nat → Nat
  | []=>0
  | m :: ms=>Nat.lor (bif eN w m then bV else 0) (Nat.mul (bu bV bd w ms) bd)
theorem e9 (N w:Nat) : ∀ P:List Nat,
    bu (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | []=>by simp only [List.map_nil,bu,List.length_nil,Nat.zero_mul,Nat.pow_zero,Nat.lt_one_iff]
  | p :: ps=>by
    have ih:=e9 N w ps
    simp only [List.map_cons,bu,List.length_cons,Nat.succ_mul,cc]
    apply Nat.or_lt_two_pow
    · have h1:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N:=by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N;exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change bu (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem fa (N w:Nat) : ∀ (P:List Nat) i j (hi:i < P.length) (_hj:j < N),
    (bu (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [],_,_,hi,_=>by simp only [List.length_nil,Nat.not_lt_zero] at hi
  | p :: ps,i,j,hi,hj=>by
    simp only [List.map_cons,bu,bC,cc]
    have hblk:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N:=by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N;exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul,Nat.zero_add,List.getElem_cons_zero]
      have h2:(Nat.mul (bu (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false:=by
        change (bu (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show bu (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          bu (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
        rw [Nat.testBit_shiftLeft];simp only [show ¬(j ≥ N) by omega,decide_false,Bool.false_and]
      rw [h2,Bool.or_false]
      cases w.testBit p
      · simp only [Bool.cond_false,Nat.zero_testBit]
      · simp only [Bool.cond_true]
        change (2 ^ N - 1).testBit j = true
        rw [Nat.testBit_two_pow_sub_one];simp only [hj,decide_true]
    | succ i' =>
      simp only [List.getElem_cons_succ]
      have h1:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i' * N + j) = false:=by
        apply Nat.testBit_eq_false_of_lt
        refine Nat.lt_of_lt_of_le hblk (Nat.pow_le_pow_right (by omega) ?_)
        have:=Nat.le_mul_of_pos_left N (Nat.succ_pos i');omega
      rw [h1,Bool.false_or]
      change (bu (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show bu (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        bu (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft,Nat.succ_mul]
      have hge:i' * N + N + j ≥ N:=by omega
      rw [decide_eq_true hge,Bool.true_and]
      have gI:i' * N + N + j - N = i' * N + j:=by omega
      rw [gI]
      exact fa N w ps i' j (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hi;exact hi) hj
def ay (w:Nat):List Nat → Nat
  | []=>0
  | m :: ms=>Nat.lor (bif eN w m then 1 else 0) (Nat.mul (ay w ms) 2)
theorem cC (w:Nat) : ∀ Q:List Nat,ay w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | []=>by simp only [List.map_nil,ay,List.length_nil,Nat.pow_zero,Nat.lt_one_iff]
  | q :: qs=>by
    have ih:=cC w qs
    simp only [List.map_cons,ay,List.length_cons,Nat.pow_succ,cc]
    change ((bif w.testBit q then 1 else 0) ||| (ay w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1:(bif w.testBit q then 1 else 0) < 2 ^ 1:=by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ];exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem dC (w:Nat) : ∀ (Q:List Nat) j (hj:j < Q.length),
    (ay w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [],_,hj=>by simp only [List.length_nil,Nat.not_lt_zero] at hj
  | q :: qs,j,hj=>by
    simp only [List.map_cons,ay,bC,cc]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2:(Nat.mul (ay w (qs.map (Nat.pow 2))) 2).testBit 0 = false:=by
        change (ay w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show ay w (qs.map (Nat.pow 2)) * 2 = ay w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm,Nat.testBit_shiftLeft]
        simp only [Nat.not_le_of_gt Nat.zero_lt_one,decide_false,Bool.false_and]
      rw [h2,Bool.or_false]
      cases w.testBit q <;> rfl
    | succ j' =>
      simp only [List.getElem_cons_succ]
      have h1:(bif w.testBit q then 1 else 0).testBit (j' + 1) = false:=by
        apply Nat.testBit_eq_false_of_lt
        have:(bif w.testBit q then 1 else 0) < 2 ^ 1:=by cases w.testBit q <;> decide
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
      rw [h1,Bool.false_or]
      change (ay w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show ay w (qs.map (Nat.pow 2)) * 2 = ay w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm,Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp,Bool.true_and,Nat.add_sub_cancel]
      exact dC w qs j' (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hj;exact hj)
theorem dR {T k:Nat} {uB:Bool} {P Q l:List Nat} {mask:Nat}
    (hP:P.all (fun p=>Nat.blt p 64 && T.testBit p) = true)
    (hQ:Q.all (fun q=>Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt:mask < 2 ^ (P.length * Q.length))
    (hne:Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi:i < P.length) (_hj:j < Q.length),∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    af uB (W T) k (l.map W).toFinset:=by
  obtain ⟨idx,hidx,htb⟩:=bJ hlt hne
  have hQpos:0 < Q.length:=by
    by_contra hq0
    have he0:Q.length = 0:=by omega
    rw [he0,Nat.mul_zero] at hidx;omega
  let i:=idx / Q.length
  let j:=idx % Q.length
  have hi:i < P.length:=Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm];exact hidx)
  have hj:j < Q.length:=Nat.mod_lt idx hQpos
  have eidx:i * Q.length + j = idx:=by rw [Nat.mul_comm];exact Nat.div_add_mod idx Q.length
  have hpi:=List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj:=List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hpi hqj
  have hw0 : ∀ w ∈ l,if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true :=
    fun w hw=>hcov i j hi hj w hw (eidx.symm ▸ htb)
  intro k' _ run
  cases uB
  · obtain ⟨v,hv,hvp,hvq⟩:=cN run rfl (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
      (by rw [aw];exact hpi.2) (by rw [aw];exact hqj.2)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [aw] at hvp hvq
    have hwx:=hw0 x hx
    simp only [hvp,hvq,Bool.not_true,Bool.false_or] at hwx;exact Bool.noConfusion hwx
  · obtain ⟨v,hv,hne'⟩:=bK run (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
      (by rw [aw,aw,hpi.2,hqj.2];decide)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne';rw [aw,aw];exact hw0 x hx
abbrev Index (α:Type):=BinaryTree (Sum (List α) Nat)
abbrev Index.leaf (xs:List α):Index α := .node (.inl xs) .nil .nil
abbrev Index.branch (mid:Nat) (left right:Index α):Index α := .node (.inr mid) left right
def dq:Nat → Nat → List α → Index α
  | 0,_,xs=>Index.leaf xs
  | fuel + 1,n,xs =>
    if Nat.ble n 8 then Index.leaf xs else
      let mid:=Nat.div n 2
      Index.branch mid (dq fuel mid (xs.take mid)) (dq fuel (Nat.sub n mid) (xs.drop mid))
def bx (l:List α):Index α:=dq 16 l.length l
def c6:Index α → Nat → Option α
  | .nil,_=>none
  | .node (.inl xs) _ _,i=>lD xs i
  | .node (.inr mid) l r,i=>if Nat.blt i mid then c6 l i else c6 r (Nat.sub i mid)
def Index.flatten:Index α → List α
  | .nil=>[]
  | .node (.inl xs) _ _=>xs
  | .node (.inr _) left right=>Index.flatten left ++ Index.flatten right
theorem cO {eO:Index α} {i:Nat} {x:α} (h:c6 eO i = some x) :
    x ∈ Index.flatten eO:=by
  induction eO generalizing i with
  | nil=>contradiction
  | node tag left right hl hr =>
    cases tag with
    | inl xs=>exact eH h
    | inr mid =>
      simp only [c6] at h
      split at h
      · exact List.mem_append_left _ (hl h)
      · exact List.mem_append_right _ (hr h)
abbrev Tabs:=List bR × List lG × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t:Tabs):List bR:=t.1
def Tabs.kws (t:Tabs):List lG:=t.2.1
def Tabs.perms (t:Tabs):List (List Nat):=t.2.2.1
def Tabs.mts (t:Tabs):List Nat:=t.2.2.2.1
def Tabs.xts (t:Tabs):List Nat:=t.2.2.2.2
def ey (u:Bool) (k n0 n1 nl:Nat) (cuts:Index bR) (_kwms:Index gz)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (ae:List Nat) (a b z:Nat) (ka kb:Bool) (i:Nat):Bool :=
  bif Nat.blt i n0 then (match c6 cuts i with
    | some c=>et u k ae a b z ka kb c
    | none=>false)
  else
    let d:=Nat.sub i n1
    match lD perms (Nat.div d nl),c6 nx (Nat.mod d nl) with
    | some l,some s =>
      let kd:=bf ae a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w=>mem1 w s) else kd.all (fun w=>mem1 (bH l w) s))
    | _,_=>false
def aM:List (Nat × Nat × Nat × Nat) → List Nat
  | []=>[0]
  | (_,_,_,kw) :: ws=>match aM ws with | []=>[kw] | sf :: sfs=>Nat.lor kw sf :: sf :: sfs
def cY (u:Bool) (aB k rlen n0 n1 nl:Nat) (cuts:Index bR) (aL:Index gz)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (H aC:List Nat) (a b z:Nat) (ka kb:Bool) (m:Nat) (hs:List Nat):Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m aB) then some hs
  else match hs with
    | h :: hs' => if ey u k n0 n1 nl cuts aL perms nx (H ++ aC) a b z ka kb h then some hs' else none
    | []=>none
def aN (u:Bool) (aB k rlen n0 n1 nl:Nat) (cuts:Index bR) (aL:Index gz)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (a b z cP dK ak kz:Nat) (H aC hs:List Nat):Option (List Nat) :=
  let m0:=Nat.lor ak kz
  match cY u aB k rlen n0 n1 nl cuts aL perms nx H aC a b z true true (Nat.lor m0 (Nat.lor cP dK)) hs with
  | none=>none
  | some hs1 =>
  match cY u aB k rlen n0 n1 nl cuts aL perms nx H aC a b z true false (Nat.lor m0 cP) hs1 with
  | none=>none
  | some hs2 =>
  match cY u aB k rlen n0 n1 nl cuts aL perms nx H aC a b z false true (Nat.lor m0 dK) hs2 with
  | none=>none
  | some hs3 =>
  cY u aB k rlen n0 n1 nl cuts aL perms nx H aC a b z false false m0 hs3
def bG (u:Bool) (aB k rlen n0 n1 nl:Nat) (cuts:Index bR) (aL:Index gz)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (a ua va cP b ub vb dK ak:Nat) (H aC hs:List Nat):Option (List Nat) :=
  bif u then
    let z0:=Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 bB || mem1 z0 s then some hs
      else aN true aB k rlen n0 n1 nl cuts aL perms nx a b z0 cP dK ak (Nat.xor (Nat.land ua ub) (Nat.land va vb)) H aC hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 bB || mem1 z1 s then some hs1
      else aN true aB k rlen n0 n1 nl cuts aL perms nx a b z1 cP dK ak (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) H aC hs1) with
    | none=>none
    | some hs2 =>
    let z2:=Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 bB || mem1 z2 s then some hs2
      else aN true aB k rlen n0 n1 nl cuts aL perms nx a b z2 cP dK ak (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) H aC hs2) with
    | none=>none
    | some hs3 =>
    let z3:=Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 bB || mem1 z3 s then some hs3
    else aN true aB k rlen n0 n1 nl cuts aL perms nx a b z3 cP dK ak (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) H aC hs3
  else
    let z0:=Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 bB || mem1 z0 s then some hs
      else aN false aB k rlen n0 n1 nl cuts aL perms nx a b z0 cP dK ak (Nat.land (Nat.land ua ub) (Nat.lor va vb)) H aC hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 bB || mem1 z1 s then some hs1
    else aN false aB k rlen n0 n1 nl cuts aL perms nx a b z1 cP dK ak (Nat.land (Nat.lor ua ub) (Nat.land va vb)) H aC hs1
def fn (u:Bool) (aB k rlen n0 n1 nl:Nat) (cuts:Index bR) (aL:Index gz)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (a ua va cP:Nat) (H:List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (b,ub,vb,dK) :: bs,_ :: aC,_ :: sfs,aP,hs =>
    let iD:=match sfs with | x :: _=>x | []=>0
    let ak:=Nat.lor aP iD
    match bG u aB k rlen n0 n1 nl cuts aL perms nx s a ua va cP b ub vb dK ak H aC hs with
    | none=>none
    | some hs' => fn u aB k rlen n0 n1 nl cuts aL perms nx s a ua va cP (b :: H) bs aC sfs (Nat.lor aP dK) hs'
  | _,_,_,_,hs=>some hs
def gk (u:Bool) (aB k rlen n0 n1 nl:Nat) (cuts:Index bR) (aL:Index gz)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (H:List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (a,ua,va,cP) :: as,_ :: asWs,_ :: sfs,aP,hs =>
    match fn u aB k rlen n0 n1 nl cuts aL perms nx s a ua va cP H as asWs sfs aP hs with
    | none=>none
    | some hs' => gk u aB k rlen n0 n1 nl cuts aL perms nx s (a :: H) as asWs sfs (Nat.lor aP cP) hs'
  | _,_,_,_,hs=>some hs
def j7 (u:Bool) (bV bd cr aB:Nat) (PM QM:List Nat) (w:Nat):Nat × Nat × Nat × Nat :=
  let uw:=bu bV bd w PM
  let vw:=Nat.mul (ay w QM) cr
  let vw' := bif u then vw else Nat.sub aB vw
  (w,uw,vw',bif u then Nat.xor uw vw' else Nat.land uw vw')
def iE (u:Bool) (T:Nat) (k n0 n1 nl bV bd cr aB:Nat) (PM QM:List Nat)
    (cuts:Index bR) (aL:Index gz)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s hs:List Nat):Option (List Nat) :=
  if !(jt s && !(mem1 T s)) then none
  else
    let cS:=s.map (j7 u bV bd cr aB PM QM)
    gk u aB k (s.length - 2) n0 n1 nl cuts aL perms nx s [] cS s (aM cS) 0 hs
def ci (u:Bool) (T k n0 n1 nl bV bd cr aB:Nat) (PM QM:List Nat)
    (cuts:Index bR) (aL:Index gz) (perms:List (List Nat)) (nx:Index (List Nat)) :
    List (List Nat) → List Nat → Bool
  | [],_=>true
  | s :: ss,hs =>
    match iE u T k n0 n1 nl bV bd cr aB PM QM cuts aL perms nx s hs with
    | none=>false
    | some hs' => ci u T k n0 n1 nl bV bd cr aB PM QM cuts aL perms nx ss hs'
abbrev aV (u:Bool) (R:List Nat) (T:Nat) (t:Tabs):Prop :=
  (∀ c ∈ t.cuts,hO u R T c) ∧ t.kws.all (j5 T) = true ∧ t.perms.all (fe T) = true ∧
  t.mts.all (fun p=>Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n=>Nat.blt n 64 && !(T.testBit n)) = true
def dZ (T:Nat) (t:Tabs):Bool :=
  t.kws.all (j5 T) && t.perms.all (fe T) &&
  t.mts.all (fun p=>Nat.blt p 64 && eM T p) &&
  t.xts.all (fun n=>Nat.blt n 64 && !(eM T n))
theorem aO {u R T t} (hc : ∀ c ∈ t.cuts,hO u R T c) (h:dZ T t = true):aV u R T t:=by
  simp only [dZ,fK,Bool.and_eq_true] at h
  exact ⟨hc,h.1.1.1,h.1.1.2,h.1.2,h.2⟩
theorem fp {u R T t k ap o ae a b ja jb i} {ct:Index bR} {nx:Index (List Nat)} (ht:aV u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = ap)
    (hn : ∀ s ∈ ap,af u (W T) k (s.map W).toFinset)
    (ho4:eI u o = true) (nk:(bE ae a b (nb o a b) ja jb).Nodup)
    (_sub : ∀ x ∈ bf ae a b (nb o a b) ja jb,x < 2 ^ 64)
    (hi:ey u k t.cuts.length (t.cuts.length + t.kws.length) ap.length ct (bx (t.kws.map bF)) t.perms nx ae a b (nb o a b) ja jb i = true) :
    af u (W T) k (bE ae a b (nb o a b) ja jb).toFinset:=by
  unfold ey at hi
  dsimp only at hi
  cases h1:Nat.blt i t.cuts.length
  · rw [h1,Bool.cond_false] at hi
    cases hp1:lD t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) ap.length) with
    | none=>rw [hp1] at hi;exact Bool.noConfusion hi
    | some l =>
      cases hn1:c6 nx (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) ap.length) with
      | none=>rw [hp1,hn1] at hi;exact Bool.noConfusion hi
      | some s =>
        rw [hp1,hn1] at hi
        dsimp only at hi
        simp only [Bool.and_eq_true] at hi
        obtain ⟨dG,hall0⟩:=hi
        have hall : ∀ x ∈ bf ae a b (nb o a b) ja jb,mem1 (bH l x) s = true:=by
          cases hel:l.isEmpty
          · rw [hel,Bool.cond_false,List.all_eq_true] at hall0;exact hall0
          · rw [hel,Bool.cond_true,List.all_eq_true] at hall0
            have hl0:l = []:=by cases l with | nil=>rfl | cons _ _=>exact False.elim (Bool.false_ne_true hel)
            subst hl0;exact hall0
        have hsym:=List.all_eq_true.mp ht.2.2.1 l (eH hp1)
        have hlt5 : ∀ j ∈ l,j < 5:=by
          simp only [fe,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hsym;exact hsym.1
        rw [← dQ]
        apply fD l hsym
        have gI:(((bf ae a b (nb o a b) ja jb).map (bH l)).map W).toFinset ⊆ (s.map W).toFinset:=by
          intro v hv
          rw [List.mem_toFinset,List.mem_map] at hv
          obtain ⟨y,hy,rfl⟩:=hv
          rw [List.mem_map] at hy
          obtain ⟨x,hx,rfl⟩:=hy
          have hm:=hall x hx
          obtain ⟨y,hy,he⟩:=List.any_eq_true.mp hm
          rw [List.mem_toFinset]
          exact List.mem_map.mpr ⟨y,hy,by rw [Nat.eq_of_beq_eq_true he]⟩
        have ndp:(((bf ae a b (nb o a b) ja jb).map (bH l)).map W).Nodup:=by
          have hgen : ∀ kr:List Nat,(kr.map W).Nodup → ((kr.map (bH l)).map W).Nodup:=by
            intro kr
            induction kr with
            | nil=>intro _;exact List.nodup_nil
            | cons x xs ih =>
              intro hd
              simp only [List.map_cons,List.nodup_cons,List.mem_map] at hd ⊢
              refine ⟨?_,ih hd.2⟩
              rintro ⟨_,⟨y,hy,rfl⟩,he⟩
              exact hd.1 ⟨y,hy,eg l hlt5 he⟩
          exact hgen _ (gm nk)
        have hcard:(s.map W).toFinset.card ≤ (((bf ae a b (nb o a b) ja jb).map (bH l)).map W).toFinset.card:=by
          rw [List.toFinset_card_of_nodup ndp,List.length_map,List.length_map,Nat.eq_of_beq_eq_true dG]
          have hle:=List.toFinset_card_le (s.map W)
          rw [List.length_map] at hle
          exact hle
        rw [Finset.eq_of_subset_of_card_le gI hcard]
        exact hn s (hnx ▸ cO hn1)
  · rw [h1,Bool.cond_true] at hi
    cases hg:c6 ct i with
    | none=>rw [hg] at hi;exact Bool.noConfusion hi
    | some q=>rw [hg] at hi;exact gg (ht.1 q (hct ▸ cO hg)) ho4 nk hi
def cW (u:Bool) (P Q:List Nat) (x:Nat × Nat × Nat × Nat):Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi:i < P.length) (_hj:j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def ai (u:Bool) (P Q:List Nat) (mask:Nat) (l:List Nat):Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi:i < P.length) (_hj:j < Q.length),∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true
theorem dS (u:Bool) (P Q:List Nat):ai u P Q 0 [] :=
  ⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw=>by cases hw⟩
theorem aK {u P Q m1 m2 l1 l2} (h1:ai u P Q m1 l1) (h2:ai u P Q m2 l2) :
    ai u P Q (Nat.lor m1 m2) (l1 ++ l2):=by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1,fun i j hi hj w hw hm => ?_⟩
  rw [bC,Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem bt {u P Q x} (hx:cW u P Q x):ai u P Q x.2.2.2 [x.1]:=by
  refine ⟨hx.2.2.1,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw;subst hw
  have htb:=(hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu:u <;> simp only [hu,Bool.false_eq_true,ite_false,ite_true] at htb ⊢
  · cases hx1:x.1.testBit P[i] <;> cases hx2:x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb;exact htb))
  · cases hx1:x.1.testBit P[i] <;> cases hx2:x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb;exact htb))
theorem iH (u:Bool) (P Q:List Nat) {w:Nat} (hw:w < 2 ^ 64) :
    let vw:=Nat.mul (ay w (Q.map (Nat.pow 2))) (aT Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    cW u P Q (w,bu (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (bu (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (bu (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'):=by
  set M:=P.length;set N:=Q.length
  set uw:=bu (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw:=Nat.mul (ay w (Q.map (Nat.pow 2))) (aT N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw:uw < 2 ^ (M * N):=e9 N w P
  have hvw:vw < 2 ^ (M * N):=db N M (ay w (Q.map (Nat.pow 2))) (cC w Q)
  have hall:Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1:=rfl
  have hvw' : vw' < 2 ^ (M * N):=by
    cases hu:u
    · simp only [vw',hu,Bool.cond_false,hall];exact dD
    · simp only [vw',hu,Bool.cond_true];exact hvw
  have hkw:(bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N):=by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw,hvw',hkw,hw,fun i j hi hj => ?_⟩
  have etu:=fa N w P i j hi hj
  have etv:vw.testBit (i * N + j) = w.testBit Q[j]:=by
    rw [dc N M (ay w (Q.map (Nat.pow 2))) (cC w Q) i j hi hj,dC w Q j hj]
  have hlt_idx:i * N + j < M * N:=by
    calc i * N + j < i * N + N:=Nat.add_lt_add_left hj _
      _ = (i + 1) * N:=by rw [Nat.succ_mul]
      _ ≤ M * N:=Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])):=by
    cases hu:u
    · simp only [vw',hu,Bool.cond_false,Bool.false_eq_true,↓reduceIte]
      rw [hall,dE hvw hlt_idx,etv]
    · simp only [vw',hu,Bool.cond_true,↓reduceIte];exact etv
  refine ⟨etu,etv',?_⟩
  cases u
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_false,aA,etu,etv']
    simp only [Bool.false_eq_true,↓reduceIte]
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_true,cE,etu,etv']
    simp only [↓reduceIte]
theorem ek (u:Bool) (P Q:List Nat) : ∀ (ws:List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws,cW u P Q x) →
    ai u P Q ((aM ws).headD 0) (ws.map Prod.fst)
  | [],_=>dS u P Q
  | x :: xs,hxs=>by
    have ih:=ek u P Q xs (fun y hy=>hxs y (List.mem_cons_of_mem _ hy))
    have hx:=bt (hxs x (List.mem_cons_self ..))
    unfold aM
    cases hs:aM xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz:Nat.lor x.2.2.2 0 = x.2.2.2:=Nat.eq_of_testBit_eq fun i=>by rw [bC,Nat.zero_testBit,Bool.or_false]
      rw [List.headD_cons,List.map_cons,← hlz,← List.singleton_append]
      exact aK hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons,List.singleton_append] using aK hx ih
theorem dT {u:Bool} {P Q:List Nat} {z kz:Nat}
    (hk_lt:kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi:i < P.length) (_hj:j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    ai u P Q kz [z]:=by
  refine ⟨hk_lt,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw;subst hw
  have eb:=hz_bit i j hi hj
  rw [hm] at eb
  cases hu:u <;> simp only [hu,ite_true,ite_false,Bool.false_eq_true] at eb ⊢
  · cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at eb;exact eb))
  · cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at eb;exact eb))
theorem ez {u:Bool} {P Q:List Nat} {z uz vz:Nat}
    (hu_lt:uz < 2 ^ (P.length * Q.length)) (hv_lt:vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi:i < P.length) (_hj:j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    ai u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z]:=by
  set K:=P.length * Q.length
  have hk_lt:(bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K:=by
    cases u
    · exact Nat.and_lt_two_pow _ dD
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw;subst hw
  obtain ⟨eu,ev⟩:=hz_bit i j hi hj
  have hlt_idx:i * Q.length + j < K:=by
    calc i * Q.length + j < i * Q.length + Q.length:=Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length:=by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length:=Nat.mul_le_mul_right Q.length hi
  cases hu:u <;> simp only [hu,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_false,ite_true] at hm ⊢
  · rw [aA,dE hv_lt hlt_idx,eu,ev] at hm
    cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm;exact hm))
  · rw [cE,eu,ev] at hm
    cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm;exact hm))
theorem bi (ae:List Nat) (a b z:Nat) (ja jb:Bool) :
    ((ae ++ z :: aF ja a (aF jb b [])).map W).toFinset = (bE ae a b z ja jb).toFinset:=by
  ext v;cases ja <;> cases jb <;> simp only [bE,aF,Bool.false_eq_true,ite_true,ite_false,List.map_append,List.map_cons,List.map_nil,List.toFinset_append,List.toFinset_cons,List.toFinset_nil,Finset.mem_union,Finset.mem_insert,Finset.notMem_empty,or_false] <;> simp only [or_comm,or_left_comm,or_assoc]
theorem cZ {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
    {ap:List (List Nat)} {ct:Index bR} {nx:Index (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {m:Nat} {H aC hs hs' : List Nat} {extra:List Nat}
    (ht:aV u R T0 t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = ap) (hn : ∀ sx ∈ ap,af u (W T0) k (sx.map W).toFinset)
    (ho4:eI u o = true) (nk:(bE (H ++ aC) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ bf (H ++ aC) a b (nb o a b) ja jb,x < 2 ^ 64)
    (rlen_eq:s.length - 2 = (H ++ aC).length) (hfit:(H ++ aC).length + (bl ja + bl jb) ≤ k)
    (hmc:ai u t.mts t.xts m ((H ++ aC) ++ extra))
    (hefin:(((H ++ aC) ++ extra).map W).toFinset = (bE (H ++ aC) a b (nb o a b) ja jb).toFinset)
    (hbr:cY u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) ap.length ct (bx (t.kws.map bF)) t.perms nx
      H aC a b (nb o a b) ja jb m hs = some hs') :
    af u (W T0) k (bE (H ++ aC) a b (nb o a b) ja jb).toFinset:=by
  unfold cY at hbr
  cases hc:Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc,Bool.false_eq_true,↓reduceIte] at hbr
    cases hs with
    | nil=>cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi:ey u k t.cuts.length (t.cuts.length + t.kws.length) ap.length ct (bx (t.kws.map bF)) t.perms nx (H ++ aC) a b (nb o a b) ja jb h
      · rw [hi] at hbr;cases hbr
      · exact fp ht hct hnx hn ho4 nk sub hi
  · simp only [Bool.or_eq_true,Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso;rw [Nat.blt_eq] at hsz;change k < s.length - 2 + (bl ja + bl jb) at hsz;rw [rlen_eq] at hsz;omega
    · rw [← hefin];exact dR ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem ep {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
    {ap:List (List Nat)} {ct:Index bR} {nx:Index (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {cP dK ak kz:Nat} {H aC hs hs' : List Nat}
    (ht:aV u R T0 t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = ap) (hn : ∀ sx ∈ ap,af u (W T0) k (sx.map W).toFinset)
    (ndW:(s.map W).Nodup) (hlt_s : ∀ x ∈ s,x < 2 ^ 64) (ho4:aI u o)
    (hperm:(a :: b :: (H ++ aC)).Perm s)
    (hfit:(H ++ aC).length + (bl ja + bl jb) ≤ k)
    (ha_lt:a < 2 ^ 64) (hb_lt:b < 2 ^ 64)
    (hfresh:W (nb o a b) ∉ s.map W)
    (hkR:ai u t.mts t.xts ak (H ++ aC))
    (hka:ai u t.mts t.xts cP [a]) (hkb:ai u t.mts t.xts dK [b])
    (hkz:ai u t.mts t.xts kz [nb o a b])
    (hchk:aN u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) ap.length ct (bx (t.kws.map bF)) t.perms nx
      a b (nb o a b) cP dK ak kz H aC hs = some hs') :
    af u (W T0) k (bE (H ++ aC) a b (nb o a b) ja jb).toFinset:=by
  have _:=R
  set z:=nb o a b
  have opk:eI u o = true:=by
    cases u
    · rcases ho4 with h | ⟨h,_⟩
      · simpa only [eI,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp:((a :: b :: (H ++ aC)).map W).Nodup:=(hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
  have nk:(bE (H ++ aC) a b z ja jb).Nodup:=by
    have n1:=cH jb (W b) _ ndp.2.2 ndp.2.1
    have n2:W a ∉ aF jb (W b) ((H ++ aC).map W):=by
      cases jb
      · exact ndp.1.2
      · simp only [aF,ite_true,List.mem_cons,not_or];exact ndp.1
    refine List.nodup_cons.mpr ⟨?_,cH ja _ _ n1 n2⟩
    intro hm;apply hfresh
    have sub:W z ∈ (a :: b :: (H ++ aC)).map W:=by
      rcases da hm with h | h
      · rw [h];exact List.mem_cons_self ..
      · rcases da h with h | h
        · rw [h];exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ bf (H ++ aC) a b z ja jb,x < 2 ^ 64:=by
    intro x hx'
    rcases fr hx' with rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ | hx'
    · have la:Nat.land a b < 2 ^ 64:=Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z,nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold aN at hchk
  dsimp only at hchk
  have rlen_eq:s.length - 2 = (H ++ aC).length:=by
    have hp:=hperm.length_eq;simp only [List.length_cons] at hp;omega
  set aB:=2 ^ (t.mts.length * t.xts.length) - 1
  set n0:=t.cuts.length
  set n1:=t.cuts.length + t.kws.length
  set nl:=ap.length
  set cuts:=ct
  set aL:=bx (t.kws.map bF)
  set m0:=Nat.lor ak kz
  cases h1:cY u aB k (s.length - 2) n0 n1 nl cuts aL t.perms nx H aC a b z true true (Nat.lor m0 (Nat.lor cP dK)) hs with
  | none=>rw [h1] at hchk;cases hchk
  | some hs1 =>
    rw [h1] at hchk;dsimp only at hchk
    cases h2:cY u aB k (s.length - 2) n0 n1 nl cuts aL t.perms nx H aC a b z true false (Nat.lor m0 cP) hs1 with
    | none=>rw [h2] at hchk;cases hchk
    | some hs2 =>
      rw [h2] at hchk;dsimp only at hchk
      cases h3:cY u aB k (s.length - 2) n0 n1 nl cuts aL t.perms nx H aC a b z false true (Nat.lor m0 dK) hs2 with
      | none=>rw [h3] at hchk;cases hchk
      | some hs3 =>
        rw [h3] at hchk;dsimp only at hchk
        cases ja <;> cases jb
        · exact cZ ht hct hnx hn opk nk sub rlen_eq hfit (aK hkR hkz) (bi (H ++ aC) a b z false false) hchk
        · exact cZ ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aK (aK hkR hkz) hkb;rwa [List.append_assoc] at h) (bi (H ++ aC) a b z false true) h3
        · exact cZ ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aK (aK hkR hkz) hka;rwa [List.append_assoc] at h) (bi (H ++ aC) a b z true false) h2
        · exact cZ ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aK (aK hkR hkz) (aK hka hkb);rwa [List.append_assoc] at h) (bi (H ++ aC) a b z true true) h1
theorem fb {u:Bool} {R:List Nat} {T:Nat} {t:Tabs} {k:Nat}
    {ap:List (List Nat)} {ct:Index bR} {nx:Index (List Nat)} {s:List Nat} {a ua va cP b ub vb dK ak o:Nat} {ja jb:Bool}
    {H aC hs hs_out:List Nat}
    (ht:aV u R T t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = ap) (hn : ∀ sx ∈ ap,af u (W T) k (sx.map W).toFinset)
    (ndW:(s.map W).Nodup) (hlt_s : ∀ x ∈ s,x < 2 ^ 64) (ho4:aI u o)
    (hperm:(a :: b :: (H ++ aC)).Perm s) (hfit:(H ++ aC).length + (bl ja + bl jb) ≤ k)
    (ha:cW u t.mts t.xts (a,ua,va,cP)) (hb:cW u t.mts t.xts (b,ub,vb,dK))
    (hkR:ai u t.mts t.xts ak (H ++ aC))
    (hfresh:W (nb o a b) ∉ s.map W) (hnot0:W (nb o a b) ≠ zero) (hnot1:W (nb o a b) ≠ dj)
    (hpk:bG u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) ap.length ct (bx (t.kws.map bF)) t.perms nx
      s a ua va cP b ub vb dK ak H aC hs = some hs_out) :
    af u (W T) k (bE (H ++ aC) a b (nb o a b) ja jb).toFinset:=by
  have chk1:=fun hs1 hs2 kz hkz hchk =>
    ep ht hct hnx hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (bt ha) (bt hb) (kz:=kz) hkz (hs:=hs1) (hs' := hs2) hchk
  have ha_u:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).1
  have ha_v:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).2.1
  have hb_u:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).1
  have hb_v:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold bG at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true,↓reduceIte] at ha_v hb_v
    cases hr0:(if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bB || mem1 (Nat.land a b) s then some hs
        else aN false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) ap.length ct (bx (t.kws.map bF)) t.perms nx
          a b (Nat.land a b) cP dK ak (Nat.land (Nat.land ua ub) (Nat.lor va vb)) H aC hs) with
    | none=>rw [hr0] at hpk;cases hpk
    | some hs1 =>
      rw [hr0] at hpk;dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf,_⟩
      · have ho01:o = 0 ∨ o = 1:=by omega
        rcases ho01 with rfl | rfl
        · have hns:=bk hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bB || mem1 (Nat.land a b) s) = false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
          have hkz:=dT (u:=false) (z:=nb 0 a b) (kz:=Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj=>by
            rw [aA,aA,bC,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [aA,aA];cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns:=bk hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bB || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
          have hkz:=dT (u:=false) (z:=nb 1 a b) (kz:=Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj=>by
            rw [aA,bC,aA,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [bC,bC];cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0:(if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bB || mem1 (Nat.land a b) s then some hs
        else aN true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) ap.length ct (bx (t.kws.map bF)) t.perms nx
          a b (Nat.land a b) cP dK ak (Nat.xor (Nat.land ua ub) (Nat.land va vb)) H aC hs) with
    | none=>rw [hr0] at hpk;cases hpk
    | some hs1 =>
      rw [hr0] at hpk;dsimp only at hpk
      cases hr1:(if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bB || mem1 (Nat.lor a b) s then some hs1
          else aN true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) ap.length ct (bx (t.kws.map bF)) t.perms nx
            a b (Nat.lor a b) cP dK ak (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) H aC hs1) with
      | none=>rw [hr1] at hpk;cases hpk
      | some hs2 =>
        rw [hr1] at hpk;dsimp only at hpk
        cases hr2:(if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) bB || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else aN true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) ap.length ct (bx (t.kws.map bF)) t.perms nx
              a b (Nat.xor a (Nat.land a b)) cP dK ak (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) H aC hs2) with
        | none=>rw [hr2] at hpk;cases hpk
        | some hs3 =>
          rw [hr2] at hpk;dsimp only at hpk
          have ho03:o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3:=by rcases ho4 with h | ⟨_,h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns:=bk hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bB || mem1 (Nat.land a b) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
            have hkz:=ez (u:=true) (z:=nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj=>by
              dsimp only;rw [Nat.testBit_and,Nat.testBit_and,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [aA,aA];exact ⟨rfl,rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns:=bk hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bB || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr1
            have hkz:=ez (u:=true) (z:=nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj=>by
              dsimp only;rw [Nat.testBit_or,Nat.testBit_or,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [bC,bC];exact ⟨rfl,rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns:=bk hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) bB || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr2
            have hkz:=ez (u:=true) (z:=nb 2 a b) (@bZ ua ub _ ha.1) (@bZ va vb _ ha.2.1) (fun i j hi hj=>by
              rw [bI,bI,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [cE,aA,cE,aA]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns:=bk hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) bB || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
            have hkz:=ez (u:=true) (z:=nb 3 a b) (@bZ ub ua _ hb.1) (@bZ vb va _ hb.2.1) (fun i j hi hj=>by
              rw [bI,bI,hb_u i j hi hj,ha_u i j hi hj,hb_v i j hi hj,ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [cE,aA,cE,aA]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem fN {u:Bool} {aB k rlen n0 n1 nl:Nat} {cuts:Index bR} {aL:Index gz}
    {perms:List (List Nat)} {nx:Index (List Nat)} {s:List Nat} {P Q:List Nat}
    {a ua va cP:Nat} :
    ∀ (ws:List (Nat × Nat × Nat × Nat)) (wsWs H:List Nat) (aP:Nat) (hs hs_out:List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws,cW u P Q x) → ai u P Q aP H →
    fn u aB k rlen n0 n1 nl cuts aL perms nx s a ua va cP H ws wsWs (aM ws) aP hs = some hs_out →
    ∀ w ∈ ws,∃ (pW bW:List Nat) (ak:Nat) (hs' hs_r:List Nat),
      (w.1 :: (pW ++ bW)).Perm (H ++ ws.map Prod.fst) ∧
      ai u P Q ak (pW ++ bW) ∧
      bG u aB k rlen n0 n1 nl cuts aL perms nx s a ua va cP w.1 w.2.1 w.2.2.1 w.2.2.2 ak pW bW hs' = some hs_r:=by
  intro ws
  induction ws with
  | nil=>intro _ _ _ _ _ _ _ _ _ w hw;cases hw
  | cons hd tl ih =>
    intro wsWs H aP hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil=>cases hwsWs
    | cons b0 tlWs =>
      have htlWs:tlWs = tl.map Prod.fst:=(List.cons.inj hwsWs).2
      have hhd:cW u P Q hd:=hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl,cW u P Q x:=fun x hx=>hws x (List.mem_cons_of_mem _ hx)
      have hsuf:=ek u P Q tl htl
      unfold fn at hgo
      cases hst:aM tl with
      | nil =>
        have : ∀ l:List (Nat × Nat × Nat × Nat),aM l ≠ []:=fun l=>by
          cases l with | nil=>decide | cons hd tl=>unfold aM;cases aM tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq:aM (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs:=by
          unfold aM;rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov:ai u P Q sf (tl.map Prod.fst):=by simp only [hst,List.headD_cons] at hsuf;exact hsuf
        have hkR:=aK hkP hsf_cov
        cases hpk_eq:bG u aB k rlen n0 n1 nl cuts aL perms nx s a ua va cP hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor aP sf) H tlWs hs with
        | none=>rw [hpk_eq] at hgo;cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo;dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨H,tlWs,Nat.lor aP sf,hs,hs1,?_,?_,hpk_eq⟩
            · rw [htlWs,List.map_cons];exact List.perm_middle.symm
            · rw [htlWs];exact hkR
          · have hkP' : ai u P Q (Nat.lor aP hd.2.2.2) (hd.1 :: H):=by
              have hc:=aK (bt hhd) hkP
              rwa [show Nat.lor hd.2.2.2 aP = Nat.lor aP hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : fn u aB k rlen n0 n1 nl cuts aL perms nx s a ua va cP (hd.1 :: H) tl tlWs (aM tl) (Nat.lor aP hd.2.2.2) hs1 = some hs_out:=by
              rw [hst];exact hgo
            obtain ⟨pW,bW,ak,hs',hs_r,hp',hk',hpk'⟩:=ih tlWs (hd.1 :: H) (Nat.lor aP hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW,bW,ak,hs',hs_r,hp'.trans ?_,hk',hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem hS {u:Bool} {aB k rlen n0 n1 nl:Nat} {cuts:Index bR} {aL:Index gz}
    {perms:List (List Nat)} {nx:Index (List Nat)} {s:List Nat} {P Q:List Nat} :
    ∀ (ws:List (Nat × Nat × Nat × Nat)) (wsWs H:List Nat) (aP:Nat) (hs hs_out:List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws,cW u P Q x) → ai u P Q aP H →
    gk u aB k rlen n0 n1 nl cuts aL perms nx s H ws wsWs (aM ws) aP hs = some hs_out →
    ∀ x ∈ ws,∀ y ∈ ws,x.1 ≠ y.1 →
      (∃ (pW bW:List Nat) (ak:Nat) (hs' hs_r:List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (H ++ ws.map Prod.fst) ∧
        ai u P Q ak (pW ++ bW) ∧
        bG u aB k rlen n0 n1 nl cuts aL perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 ak pW bW hs' = some hs_r) ∨
      (∃ (pW bW:List Nat) (ak:Nat) (hs' hs_r:List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (H ++ ws.map Prod.fst) ∧
        ai u P Q ak (pW ++ bW) ∧
        bG u aB k rlen n0 n1 nl cuts aL perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 ak pW bW hs' = some hs_r):=by
  intro ws
  induction ws with
  | nil=>intro _ _ _ _ _ _ _ _ _ x hx;cases hx
  | cons hd tl ih =>
    intro wsWs H aP hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil=>cases hwsWs
    | cons a0 tlWs =>
      have htlWs:tlWs = tl.map Prod.fst:=(List.cons.inj hwsWs).2
      have hhd:cW u P Q hd:=hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl,cW u P Q z:=fun z hz=>hws z (List.mem_cons_of_mem _ hz)
      unfold gk at hgo
      cases hst:aM tl with
      | nil =>
        have : ∀ l:List (Nat × Nat × Nat × Nat),aM l ≠ []:=fun l=>by
          cases l with | nil=>decide | cons hd tl=>unfold aM;cases aM tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq:aM (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs:=by
          unfold aM;rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0:fn u aB k rlen n0 n1 nl cuts aL perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 H tl tlWs (sf :: sfs) aP hs with
        | none=>rw [hbk0] at hgo;cases hgo
        | some hs1 =>
          rw [hbk0] at hgo;dsimp only at hgo
          have hbk:fn u aB k rlen n0 n1 nl cuts aL perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 H tl tlWs (aM tl) aP hs = some hs1:=by
            rw [hst];exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW,bW,ak,hs',hs_r,hp',hk',hpk'⟩:=fN tl tlWs H aP hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW,bW,ak,hs',hs_r,(List.Perm.cons x.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons];exact List.perm_middle.symm
          · obtain ⟨pW,bW,ak,hs',hs_r,hp',hk',hpk'⟩:=fN tl tlWs H aP hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW,bW,ak,hs',hs_r,(List.Perm.cons y.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons];exact List.perm_middle.symm
          · have hkP' : ai u P Q (Nat.lor aP hd.2.2.2) (hd.1 :: H):=by
              have hc:=aK (bt hhd) hkP
              rwa [show Nat.lor hd.2.2.2 aP = Nat.lor aP hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : gk u aB k rlen n0 n1 nl cuts aL perms nx s (hd.1 :: H) tl tlWs (aM tl) (Nat.lor aP hd.2.2.2) hs1 = some hs_out:=by rw [hst];exact hgo
            have res:=ih tlWs (hd.1 :: H) (Nat.lor aP hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm:((hd.1 :: H) ++ tl.map Prod.fst).Perm (H ++ (hd :: tl).map Prod.fst):=by
              rw [List.map_cons];exact List.perm_middle.symm
            rcases res with ⟨pW,bW,ak,hs',hs_r,hp',hk',hpk'⟩ | ⟨pW,bW,ak,hs',hs_r,hp',hk',hpk'⟩
            · exact Or.inl ⟨pW,bW,ak,hs',hs_r,hp'.trans hm,hk',hpk'⟩
            · exact Or.inr ⟨pW,bW,ak,hs',hs_r,hp'.trans hm,hk',hpk'⟩
theorem j1 {u R T E t k ap s hs hs_out} {ct:Index bR} {nx:Index (List Nat)} (hB:bo T R E = true) (ht:aV u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = ap)
    (hn : ∀ sx ∈ ap,af u (W T) k (sx.map W).toFinset)
    (h:iE u T k t.cuts.length (t.cuts.length + t.kws.length) ap.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aT t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (bx (t.kws.map bF)) t.perms nx s hs = some hs_out) :
    af u (W T) (k + 1) (s.map W).toFinset:=by
  have b:=bP hB
  unfold iE at h
  dsimp only at h
  cases hpre:jt s && !(mem1 T s)
  · simp only [hpre,Bool.not_false,↓reduceIte] at h;cases h
  · simp only [hpre,Bool.not_true,Bool.false_eq_true,↓reduceIte] at h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at hpre
    obtain ⟨ha,hT⟩:=hpre
    obtain ⟨nd,ndW⟩:=gf ha
    have lt:=(gB ha).2
    have hTm:W T ∉ s.map W:=by
      intro hm;obtain ⟨x,hx,e⟩:=List.mem_map.mp hm
      have:=iK (lt x hx) b.1 e;subst this
      have:mem1 x s = true:=List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
      rw [hT] at this;exact Bool.noConfusion this
    let cS:=s.map (j7 u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (aT t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst:cS.map Prod.fst = s:=by
      rw [List.map_map];exact (List.map_congr_left fun _ _=>rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ cS,cW u t.mts t.xts x:=by
      intro x hx
      obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hx
      exact iH u t.mts t.xts (lt w hw)
    apply gh ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop dG
    obtain ⟨a,ham,rfl⟩:=List.mem_map.mp ha'
    obtain ⟨c,hcm,rfl⟩:=List.mem_map.mp hb'
    have hac:a ≠ c:=fun h=>hab (by rw [h])
    have ha_ex : ∃ xa ∈ cS,xa.1 = a:=by
      rw [← hfst] at ham
      obtain ⟨xa,hxa,e⟩:=List.mem_map.mp ham
      exact ⟨xa,hxa,e⟩
    have hc_ex : ∃ xc ∈ cS,xc.1 = c:=by
      rw [← hfst] at hcm
      obtain ⟨xc,hxc,e⟩:=List.mem_map.mp hcm
      exact ⟨xc,hxc,e⟩
    obtain ⟨xa,hxa,exa⟩:=ha_ex
    obtain ⟨xc,hxc,exc⟩:=hc_ex
    have hne_xc:xa.1 ≠ xc.1:=by rw [exa,exc];exact hac
    have allM_eq:Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1:=rfl
    have hgo' : gk u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) ap.length ct (bx (t.kws.map bF)) t.perms nx
        s [] cS s (aM cS) 0 hs = some hs_out:=by rw [← allM_eq];exact h
    have hpairs:=hS cS s [] 0 hs hs_out hfst.symm hwinfo (dS u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW ak hs' hs_r o ja jb},
        cW u t.mts t.xts (p1,u1,v1,k1) → cW u t.mts t.xts (p2,u2,v2,k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        ai u t.mts t.xts ak (pW ++ bW) →
        bG u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) ap.length ct (bx (t.kws.map bF)) t.perms nx
          s p1 u1 v1 k1 p2 u2 v2 k2 ak pW bW hs' = some hs_r →
        aI u o → W (nb o p1 p2) = bA d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        af u (W T) k (bE (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset:=by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW ak hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact fb ht hct hnx hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW,bW,ak,hs',hs_r,hperm,hkR,hpk⟩ | ⟨pW,bW,ak,hs',hs_r,hperm,hkR,hpk⟩
    · rw [hfst,List.nil_append,exa,exc] at hperm
      rw [exa,exc] at hpk
      have rp:(((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W):=by
        have e1:=(hperm.map W).erase (W a);simp only [List.map_cons,List.erase_cons_head] at e1
        have e2:=e1.erase (W c);simp only [List.erase_cons_head] at e2;exact e2.symm
      have lenr:(((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length:=by rw [rp.length_eq,List.length_map]
      have fits:(pW ++ bW).length + (bl ka + bl kb) ≤ k:=by
        have h:=dG;unfold aZ at h
        cases ka <;> cases kb <;> simp only [aF,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have r:=runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (gA d a c) fits
      have e:(aZ (s.map W) (W a) (W c) d ka kb).toFinset = (bE (pW ++ bW) a c (nb d a c) ka kb).toFinset:=by
        unfold aZ bE;rw [gA];ext v;cases ka <;> cases kb <;> simp only [aF,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff]
      rw [e];exact r
    · rw [hfst,List.nil_append,exa,exc] at hperm
      rw [exa,exc] at hpk
      have rp:(((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W):=by
        have e:=((List.Perm.swap _ _ _).trans hperm).map W
        have e1:=e.erase (W a);simp only [List.map_cons,List.erase_cons_head] at e1
        have e2:=e1.erase (W c);simp only [List.erase_cons_head] at e2;exact e2.symm
      have lenr:(((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length:=by rw [rp.length_eq,List.length_map]
      have fits:(pW ++ bW).length + (bl kb + bl ka) ≤ k:=by
        have h:=dG;unfold aZ at h
        cases ka <;> cases kb <;> simp only [aF,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have hfl:=gi hd
      have r:=runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [gA];exact (eQ hd _ _).symm) fits
      have e:(aZ (s.map W) (W a) (W c) d ka kb).toFinset = (bE (pW ++ bW) c a (nb (dn d) c a) kb ka).toFinset:=by
        unfold aZ bE;rw [gA,eQ hd];ext v;cases ka <;> cases kb <;> simp only [aF,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff,or_left_comm]
      rw [e];exact r
theorem c9 {u R T E t k ap} {ct:Index bR} {nx:Index (List Nat)} (hB:bo T R E = true) (ht:aV u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = ap)
    (hn : ∀ sx ∈ ap,af u (W T) k (sx.map W).toFinset) :
    ∀ (Ws:List (List Nat)) (hs:List Nat),
    ci u T k t.cuts.length (t.cuts.length + t.kws.length) ap.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aT t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (bx (t.kws.map bF)) t.perms nx Ws hs = true →
    co u T (k + 1) Ws
  | [],_,_,_,h=>by cases h
  | s :: ss,hs,hl,st,hst=>by
    unfold ci at hl
    cases h1:iE u T k t.cuts.length (t.cuts.length + t.kws.length) ap.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aT t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        ct (bx (t.kws.map bF)) t.perms nx s hs with
    | none=>rw [h1] at hl;cases hl
    | some hs' =>
      rw [h1] at hl;dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact j1 hB ht hct hnx hn h1
      · exact c9 hB ht hct hnx hn ss hs' hl st hst
def gE (t:Tabs) (n0 n1 bV M N bd cr aB:Nat) (PM QM:List Nat):Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq bd (Nat.pow 2 t.xts.length) &&
  Nat.beq bV (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq cr (aT t.xts.length t.mts.length) &&
  Nat.beq aB (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def en (u:Bool) (R:List Nat) (T:Nat) (E:List (Nat × Nat × Nat)) (t:Tabs)
    (n0 n1 bV M N bd cr aB:Nat) (PM QM:List Nat) (cuts:Index bR) (aL:Index gz):Prop :=
  bo T R E = true ∧ aV u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  bd = Nat.pow 2 t.xts.length ∧
  bV = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  cr = aT t.xts.length t.mts.length ∧
  aB = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  Index.flatten cuts = t.cuts ∧ aL = bx (t.kws.map bF)
theorem aj {u R T E t n0 n1 bV M N bd cr aB PM QM cuts} (hB:bo T R E = true) (ht:aV u R T t)
    (hf:Index.flatten cuts = t.cuts)
    (hc:gE t n0 n1 bV M N bd cr aB PM QM = true) :
    en u R T E t n0 n1 bV M N bd cr aB PM QM cuts (bx (t.kws.map bF)):=by
  simp only [gE,Bool.and_eq_true,beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,hM⟩,hN⟩,hpow⟩,hblk⟩,hrep⟩,hall⟩,hPM⟩,hQM⟩:=hc
  exact ⟨hB,ht,Nat.eq_of_beq_eq_true h0,Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM,Nat.eq_of_beq_eq_true hN,Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk,Nat.eq_of_beq_eq_true hrep,Nat.eq_of_beq_eq_true hall,
    hPM,hQM,hf,rfl⟩
theorem dH {u R T E t k ap Wpart n0 n1 nl bV M N bd cr aB PM QM cuts aL} {nx:Index (List Nat)}
    (hs:List Nat) (hC:en u R T E t n0 n1 bV M N bd cr aB PM QM cuts aL)
    (hI:co u T k ap) (hnl:nl = ap.length) (hnx:(Index.flatten nx) = ap)
    (h:ci u T k n0 n1 nl bV bd cr aB PM QM cuts aL t.perms nx Wpart hs = true) :
    co u T (k + 1) Wpart:=by
  obtain ⟨hB,ht,e0,e1,_eM,_eN,epow,eblk,erep,eall,ePM,eQM,ecuts,ekwms⟩:=hC
  subst e0 e1 epow eblk erep eall ePM eQM ekwms hnl
  exact c9 hB ht ecuts hnx hI Wpart hs h
def iL (T:Nat) (x:Fin 6 → Bool):Bool:=T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def iz (T:Nat):Nat:=if T.testBit 0 then T ^^^ bB else T
def al:List aH:=bh [0,1,2,3,4,5]
def cf (r:aR) (i:Fin 6):Bool:=bit r (al.getD i.val zero)
theorem iG:List.ofFn (fun i:Fin 6=>al.getD i.val zero) = al:=rfl
theorem iC (r:aR):List.ofFn (cf r) = al.map (bit r):=by rw [← iG,List.map_ofFn];rfl
theorem hL : ∀ p:Fin 64,PEqualNP.MetaComplexity.tableIndex (fun i:Fin 6=>(p:Nat).testBit i) = p:=by
  intro p
  unfold PEqualNP.MetaComplexity.tableIndex
  rw [Fin.sum_univ_six]
  change (if p.val.testBit 0 = true then 2 ^ 0 else 0) + (if p.val.testBit 1 = true then 2 ^ 1 else 0) +
    (if p.val.testBit 2 = true then 2 ^ 2 else 0) + (if p.val.testBit 3 = true then 2 ^ 3 else 0) +
    (if p.val.testBit 4 = true then 2 ^ 4 else 0) + (if p.val.testBit 5 = true then 2 ^ 5 else 0) = p.val
  have hp:=p.isLt
  have hb : ∀ (k:Nat),(if p.val.testBit k = true then 2 ^ k else 0) = (p.val / 2 ^ k % 2) * 2 ^ k:=by
    intro k;rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (p.val / 2 ^ k) with h | h <;> rw [h] <;> simp
  simp only [hb]
  omega
theorem ej (r:aR) (i:Fin 6):cf r i = r.val.testBit i.val:=by
  match i with
  | ⟨0,_⟩=>exact (aw r (xN 0)).trans (em 0 r)
  | ⟨1,_⟩=>exact (aw r (xN 1)).trans (em 1 r)
  | ⟨2,_⟩=>exact (aw r (xN 2)).trans (em 2 r)
  | ⟨3,_⟩=>exact (aw r (xN 3)).trans (em 3 r)
  | ⟨4,_⟩=>exact (aw r (xN 4)).trans (em 4 r)
  | ⟨5,_⟩=>exact (aw r (xN 5)).trans (em 5 r)
theorem gx (r:aR):PEqualNP.MetaComplexity.tableIndex (cf r) = r.val:=by
  have he:cf r = fun i:Fin 6=>r.val.testBit i.val:=funext (ej r)
  rw [he];exact hL r
theorem fg (T:Nat) : ∀ r:aR,bit r (W T) = iL T (cf r):=by
  intro r;rw [aw];simp only [iL,gx]
theorem gd (C:Circuit) (h:PEqualNP.MetaComplexity.FanInTwo C) (i:Nat) (r:aR) :
    bit r ((bN C.gates al).getD i zero) = (C.wires (List.ofFn (cf r))).getD i false:=by
  rw [← gC,ex _ _ _ (fun g hg=>(h g hg).1),iC];rfl
def gb (b0 b1 b2 b3 b4 b5:Bool):aR :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64,Nat.mod_lt _ (by decide)⟩
theorem eL (b0 b1 b2 b3 b4 b5:Bool) (i:Fin 6) :
    cf (gb b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0,_⟩=>b0 | ⟨1,_⟩=>b1 | ⟨2,_⟩=>b2 | ⟨3,_⟩=>b3 | ⟨4,_⟩=>b4 | ⟨5,_⟩=>b5):=by
  rw [ej]
  change (((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64).testBit i.val = _
  set a0:=bif b0 then 1 else 0
  set a1:=bif b1 then 1 else 0
  set a2:=bif b2 then 1 else 0
  set a3:=bif b3 then 1 else 0
  set a4:=bif b4 then 1 else 0
  set a5:=bif b5 then 1 else 0
  have h1:(bif b1 then 2 else 0) = 2 * a1:=by cases b1 <;> rfl
  have h2:(bif b2 then 4 else 0) = 4 * a2:=by cases b2 <;> rfl
  have h3:(bif b3 then 8 else 0) = 8 * a3:=by cases b3 <;> rfl
  have h4:(bif b4 then 16 else 0) = 16 * a4:=by cases b4 <;> rfl
  have h5:(bif b5 then 32 else 0) = 32 * a5:=by cases b5 <;> rfl
  have c0:a0 ≤ 1:=by cases b0 <;> decide
  have c1:a1 ≤ 1:=by cases b1 <;> decide
  have c2:a2 ≤ 1:=by cases b2 <;> decide
  have c3:a3 ≤ 1:=by cases b3 <;> decide
  have c4:a4 ≤ 1:=by cases b4 <;> decide
  have c5:a5 ≤ 1:=by cases b5 <;> decide
  rw [h1,h2,h3,h4,h5,Nat.mod_eq_of_lt (by omega),Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
  match i with
  | ⟨0,_⟩=>change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 != 0) = b0;rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 = a0 by omega];cases b0 <;> rfl
  | ⟨1,_⟩=>change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 != 0) = b1;rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 = a1 by omega];cases b1 <;> rfl
  | ⟨2,_⟩=>change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 != 0) = b2;rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 = a2 by omega];cases b2 <;> rfl
  | ⟨3,_⟩=>change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 != 0) = b3;rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 = a3 by omega];cases b3 <;> rfl
  | ⟨4,_⟩=>change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 != 0) = b4;rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 = a4 by omega];cases b4 <;> rfl
  | ⟨5,_⟩=>change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 != 0) = b5;rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 = a5 by omega];cases b5 <;> rfl
theorem fc (x:Fin 6 → Bool) :
    cf (gb (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x:=by
  funext i;rw [eL]
  match i with
  | ⟨0,_⟩=>rfl | ⟨1,_⟩=>rfl | ⟨2,_⟩=>rfl | ⟨3,_⟩=>rfl | ⟨4,_⟩=>rfl | ⟨5,_⟩=>rfl
theorem fh {C:Circuit} {T:Nat} (h:PEqualNP.MetaComplexity.FanInTwo C)
    (heq:((bN C.gates al).getD C.output zero == W T) = true) :
    ∀ x:Fin 6 → Bool,C.eval (List.ofFn x) = iL T x:=by
  have heq' : (bN C.gates al).getD C.output zero = W T:=eq_of_beq heq
  intro x
  rw [← fc x]
  change (C.wires (List.ofFn (cf (gb (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← gd C h C.output (gb (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)),heq',fg]
theorem hH {T_raw:Nat} {E} (hB:bo (if T_raw.testBit 0 then T_raw ^^^ bB else T_raw) [0,1,2,3,4,5] E = true)
    (u:Bool) (C:Circuit) (legal:PEqualNP.MetaComplexity.FanInTwo C)
    (mono:u = false → ∀ g ∈ C.gates,aS g = false)
    (h0:T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x:Fin 6 → Bool,C.eval (List.ofFn x) = iL T_raw x) :
    ∃ k,k ≤ C.gates.countP (fun g => !aS g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ bB else T_raw)) k al.toFinset:=by
  let Tp:=if T_raw.testBit 0 then T_raw ^^^ bB else T_raw
  have b:=bP hB
  have goalEq:(bN C.gates al).getD C.output zero = W T_raw:=by
    apply BitVec.eq_of_getLsbD_eq;intro j hj;let r:aR:=⟨j,hj⟩
    exact (gd C legal C.output r).trans ((computes (cf r)).trans (fg T_raw r).symm)
  have hnorm:cw u (W T_raw) = W Tp:=by
    cases hb0:T_raw.testBit 0
    · have ht:Tp = T_raw:=by simp only [Tp,hb0,Bool.false_eq_true,ite_false]
      have hbw:bit 0 (W T_raw) = false:=(aw 0 T_raw).trans hb0
      rw [ht,fC hbw]
    · have hu:u = true:=h0.resolve_left (by rw [hb0];exact (fun hh=>Bool.noConfusion hh))
      subst hu
      have ht:Tp = T_raw ^^^ bB:=by simp only [Tp,hb0,ite_true]
      have hbw:bit 0 (W T_raw) = true:=(aw 0 T_raw).trans hb0
      rw [ht];unfold cw;simp only [hbw,Bool.true_and,ite_true]
      apply aW;intro r;rw [cp,aw,aw]
      have hfr:bB.testBit r.val = true:=by have:=r.isLt;revert r;decide +kernel
      rw [Nat.testBit_xor,hfr];cases T_raw.testBit r.val <;> rfl
  have out:=c7 (u:=u) (bN C.gates al) C.output
  unfold cL at out
  rw [goalEq,hnorm] at out
  obtain ⟨k,S,hk,run,sub⟩:=hR (u:=u) C.gates al legal mono b.2.2.2.2.2 (out.resolve_right (fun h=>h b.2.2.2.2.2))
  unfold al at sub
  rw [fZ b.2.2.2.1] at sub
  have eq:S = al.toFinset:=by
    ext a;constructor
    · exact fun h=>List.mem_toFinset.mpr (sub a h)
    · intro ha;obtain ⟨r,s,hd,iso⟩:=b.2.2.2.2.1 a (List.mem_toFinset.mp ha);exact dh run al a sub r s hd iso
  exact ⟨k,hk,eq ▸ run⟩
theorem gG {u:Bool} {T L:Nat} {E} (hB:bo T [0,1,2,3,4,5] E = true) (low:ge u [0,1,2,3,4,5] T L) :
    ∀ k,k < L → ¬Live u (W T) k al.toFinset:=by
  intro k small run
  have nd:al.Nodup:=(bP hB).2.2.1
  have steps:=eV run al nd rfl
  obtain ⟨q,X,built,hit,_⟩:=du (bS (bP hB).2.2.2.2.2) steps (al.map ac) Reach.start (fun _ h=>Or.inl h)
  have cX:=low q X built hit
  omega
theorem gj (g:Gate) (hg:g.op = GateOp.and ∨ g.op = GateOp.or) (a b:List Bool)
    (hle : ∀ i,a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i=>a.getD i false) = true →
    g.op.eval (g.inputs.map fun i=>b.getD i false) = true:=by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval,List.all_eq_true,List.mem_map,id_eq];rintro h1 _ ⟨i,hi,rfl⟩;exact hle i (h1 _ ⟨i,hi,rfl⟩)
  · simp only [GateOp.eval,List.any_eq_true,List.mem_map,id_eq];rintro ⟨_,⟨i,hi,rfl⟩,h1⟩;exact ⟨_,⟨i,hi,rfl⟩,hle i h1⟩
theorem bD (gs:List Gate) (hgs : ∀ g ∈ gs,g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b:List Bool) (dG:a.length = b.length) (hle : ∀ i,a.getD i false = true → b.getD i false = true) :
    ∀ i,(gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) a).getD i false = true →
    (gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) b).getD i false = true:=by
  induction gs generalizing a b with
  | nil=>exact fun i hi=>hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,dG]) ?_ i hi
    intro j hj
    by_cases hlt:j < a.length
    · have hltb:j < b.length:=dG ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hltb,← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq:j = a.length:=by by_contra hne;rw [List.getD_eq_default _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega)] at hj;exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)] at hj
      rw [dG,List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self,List.getElem_cons_zero] at hj ⊢
      exact gj g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma ck (gs:List Gate)
    (legal : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs,aS g = false) :
    ∀ g ∈ gs,g.op = GateOp.and ∨ g.op = GateOp.or:=by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have:=hno g hg
    simp only [aS,h,Bool.true_eq_false] at this
private lemma dF (gs:List Gate) (h:gs.countP aS = 1) :
    ∃ pre g post,gs = pre ++ g :: post ∧ aS g = true ∧
      (∀ x ∈ pre,aS x = false) ∧ (∀ x ∈ post,aS x = false):=by
  induction gs with
  | nil=>simp only [List.countP_nil] at h;exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg:aS g
    · simp only [hg,Bool.false_eq_true,↓reduceIte] at h
      obtain ⟨pre,g',post,eq,hg',hp,hq⟩:=ih h
      refine ⟨g :: pre,g',post,by rw [eq];rfl,hg',?_,hq⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hg
      · exact hp x hx
    · simp only [hg,↓reduceIte] at h
      refine ⟨[],g,gs,rfl,hg,fun _ h' => False.elim (List.not_mem_nil h'),?_⟩
      intro x hx
      have hz0:gs.countP aS = 0:=by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx:aS x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma cJ (gs:List Gate) (a:List Bool) :
    (gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) a).length = a.length + gs.length:=by
  induction gs generalizing a with
  | nil=>exact Nat.add_zero _
  | cons g gs ih=>simp only [List.foldl_cons,ih,List.length_append,List.length_cons,List.length_nil];omega
private lemma cI (p q:Nat) (hle:p &&& q = p) :
    ∀ i,(List.ofFn fun j:Fin 6=>p.testBit j).getD i false = true →
      (List.ofFn fun j:Fin 6=>q.testBit j).getD i false = true:=by
  intro i hi
  have hi6:i < 6:=by
    by_contra hge
    rw [List.getD_eq_default _ _ (by simp only [List.length_ofFn];omega)] at hi
    exact Bool.false_ne_true hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn,hi6]),List.getElem_ofFn] at hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn,hi6]),List.getElem_ofFn]
  have he:(p &&& q).testBit i = p.testBit i:=congrArg (fun z=>z.testBit i) hle
  rw [Nat.testBit_and,hi,Bool.true_and] at he
  exact he
private lemma dU {wa wb:List Bool} {va vb:Bool} (dG:wa.length = wb.length)
    (hle : ∀ i,wa.getD i false = true → wb.getD i false = true) (hveq:va = vb) :
    ∀ i,(wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true:=by
  intro i hi
  by_cases hlt:i < wa.length
  · have hltb:i < wb.length:=dG ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hltb,← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq:i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)] at hi
      rw [dG,List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self,List.getElem_cons_zero] at hi ⊢
      exact hveq ▸ hi
    · rw [List.getD_eq_default _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega)] at hi
      exact Bool.noConfusion hi
private lemma ce (g:Gate) (hg:g.op = GateOp.not) {wa wb:List Bool}
    (hle : ∀ i,wa.getD i false = true → wb.getD i false = true) :
    g.op.eval (g.inputs.map fun j=>wb.getD j false) = true →
      g.op.eval (g.inputs.map fun j=>wa.getD j false) = true:=by
  intro hv
  rw [hg] at hv ⊢
  cases hin:g.inputs with
  | nil=>simp only [List.map_nil,List.headD_nil,GateOp.eval];decide
  | cons idx _ =>
    simp only [hin,List.map_cons,List.headD_cons,GateOp.eval,Bool.not_eq_true'] at hv ⊢
    by_contra hwt
    have hwa:wa.getD idx false = true:=by cases hq:wa.getD idx false;exact absurd hq hwt;rfl
    rw [hle idx hwa] at hv
    exact Bool.noConfusion hv
private lemma es (gs:List Gate) :
    gs.countP aS + gs.countP (fun q => !aS q) = gs.length:=by
  induction gs with
  | nil=>exact rfl
  | cons g gs ih =>
    rw [List.countP_cons,List.countP_cons]
    cases aS g <;> simp only [Bool.false_eq_true,Bool.not_false,Bool.not_true,ite_true,ite_false,List.length_cons] <;> omega
def jr (T p0 p1 p2 p3:Nat):Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
theorem dt {T Tp V p0 p1 p2 p3:Nat} {E} (hTp:Nat.beq (iz T) Tp = true)
    (hnm:jr T p0 p1 p2 p3 = true)
    (hB:bo Tp [0,1,2,3,4,5] E = true)
    (hf:ge true [0,1,2,3,4,5] Tp (V - 2))
    {t:Nat} (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (iL T) t) (hlt:t < V):False:=by
  classical
  have hTpEq:(if T.testBit 0 then T ^^^ bB else T) = Tp:=Nat.eq_of_beq_eq_true hTp
  have hB' : bo (if T.testBit 0 then T ^^^ bB else T) [0,1,2,3,4,5] E = true:=hTpEq.symm ▸ hB
  simp only [jr,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0,hp1⟩,hp2⟩,hp3⟩,h01'⟩,h12'⟩,h23'⟩,ht0⟩,ht1⟩,ht2⟩,ht3⟩:=hnm
  have h01:p0 &&& p1 = p0:=Nat.eq_of_beq_eq_true h01'
  have h12:p1 &&& p2 = p1:=Nat.eq_of_beq_eq_true h12'
  have h23:p2 &&& p3 = p2:=Nat.eq_of_beq_eq_true h23'
  obtain ⟨C,legal,hs,correct⟩:=h
  change C.gates.length ≤ t at hs
  have twoNots:2 ≤ C.gates.countP aS:=by
    by_contra hlt2
    have hle1:C.gates.countP aS ≤ 1:=by omega
    let x:=fun p:Nat=>List.ofFn fun i:Fin 6=>p.testBit i
    have eval_bit : ∀ (p:Nat) (hp:p < 64),C.eval (x p) = T.testBit p:=by
      intro p hp
      rw [correct];unfold iL;have:=hL ⟨p,hp⟩;simp only at this;rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP aS) with h0 | hpos
    · have hno : ∀ g ∈ C.gates,aS g = false:=fun g hg=>Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw:(C.wires (x p1)).getD C.output false = true :=
        bD C.gates (ck C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (cI p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0:C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
    · have h1:C.gates.countP aS = 1:=by omega
      obtain ⟨pre,g,post,eqg,hgnot,hpre,hpost⟩:=dF C.gates h1
      have lgpre : ∀ q ∈ pre,q.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq=>legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost : ∀ q ∈ post,q.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq=>legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop:g.op = GateOp.not:=by cases hgo:g.op <;> simp only [aS,hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
      let stepW:=fun (w:List Bool) (q:Gate)=>w ++ [q.op.eval (q.inputs.map fun j=>w.getD j false)]
      let preW:=fun p:Nat=>pre.foldl stepW (x p)
      let gval:=fun p:Nat=>g.op.eval (g.inputs.map fun j=>(preW p).getD j false)
      have wsplit : ∀ p:Nat,C.wires (x p) = post.foldl stepW (preW p ++ [gval p]):=by
        intro p;unfold Circuit.wires;rw [eqg,List.foldl_append,List.foldl_cons]
      have hpre01 : ∀ i,(preW p0).getD i false = true → (preW p1).getD i false = true :=
        bD pre (ck pre lgpre hpre) (x p0) (x p1) rfl (cI p0 p1 h01)
      have hpre12 : ∀ i,(preW p1).getD i false = true → (preW p2).getD i false = true :=
        bD pre (ck pre lgpre hpre) (x p1) (x p2) rfl (cI p1 p2 h12)
      have hpre23 : ∀ i,(preW p2).getD i false = true → (preW p3).getD i false = true :=
        bD pre (ck pre lgpre hpre) (x p2) (x p3) rfl (cI p2 p3 h23)
      have l01:(preW p0).length = (preW p1).length:=by
        dsimp only [preW,stepW];rw [cJ,cJ];simp only [x,List.length_ofFn]
      have l23:(preW p2).length = (preW p3).length:=by
        dsimp only [preW,stepW];rw [cJ,cJ];simp only [x,List.length_ofFn]
      cases hv1:gval p1
      · have hv2:gval p2 = false:=by
          by_contra hv2t
          have h2t:gval p2 = true:=by cases hq:gval p2;exact absurd (by simp only [hq]) hv2t;rfl
          have:=ce g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this;exact Bool.noConfusion this
        have hv3:gval p3 = false:=by
          by_contra hv3t
          have h3t:gval p3 = true:=by cases hq:gval p3;exact absurd (by simp only [hq]) hv3t;rfl
          have:=ce g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this;exact Bool.noConfusion this
        have hstep23:=dU l23 hpre23 (hv2.trans hv3.symm)
        have hw:(C.wires (x p3)).getD C.output false = true:=by
          rw [wsplit p3]
          apply bD post (ck post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append,List.length_cons,List.length_nil,l23]) hstep23 C.output
          rw [← wsplit p2];exact (eval_bit p2 hp2).trans ht2
        have hq0:C.eval (x p3) = false:=(eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
      · have hv0:gval p0 = true:=ce g hgop hpre01 hv1
        have hstep01:=dU l01 hpre01 (hv0.trans hv1.symm)
        have hw:(C.wires (x p1)).getD C.output false = true:=by
          rw [wsplit p1]
          apply bD post (ck post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append,List.length_cons,List.length_nil,l01]) hstep01 C.output
          rw [← wsplit p0];exact (eval_bit p0 hp0).trans ht0
        have hq0:C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
  have hsum:=es C.gates
  have lt:C.gates.countP (fun q => !aS q) < V - 2:=by omega
  obtain ⟨k,hk,run⟩:=hH hB' true C legal (fun h=>Bool.noConfusion h) (Or.inr rfl) correct
  exact gG hB hf k (by omega) (hTpEq ▸ run)
def dP (base:Nat):Nat → Nat → List Nat
  | 0,_=>[]
  | n + 1,w=>Nat.mod w base :: dP base n (Nat.div w base)
def gl (base lE:Nat) (lF:List Nat):List Nat :=
  lF.flatMap (dP base lE)
def eA (m i:Nat):Nat:=Nat.mod (Nat.div m (Nat.pow 16 i)) 16
def cB (c r:Nat):Bool :=
  bif Nat.blt c 2 then Nat.beq c 1
  else eM (xN (Nat.sub (Nat.div c 2) 1)) r ^^ eM c 0
def eB (m r:Nat):Nat :=
  Nat.mod ((List.range 6).foldl (fun q i =>
    q + (if cB (eA m i) r then Nat.pow 2 i else 0)) 0) 64

def dx (R:List Nat) (T:Nat) (R' : List Nat) (G d:Nat)
    (vs:List Nat) (m:Nat) (fl:Bool):Bool :=
  vs.all R.contains &&
  R.all (fun i=>let c:=eA m i
    (Nat.blt c 2 || R'.contains (Nat.sub (Nat.div c 2) 1)) &&
    (List.range 64).all (fun r=>eM (xN i) (eB m r) == cB c r)) &&
  (List.range 64).all (fun r=>let q:=eB m r;eM d q && ((eM T q ^^ fl) == eM G r))
theorem bc {R T R' E' G d k vs m fl} (b:bo G R' E' = true) (lo:ge true R' G k)
    (h:dx R T R' G d vs m fl = true):cF true R T (d,k,vs,fl):=by
  have bp:=bP b
  simp only [dx,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,
    List.contains_eq_mem,List.mem_range,decide_eq_true_eq,beq_iff_eq,fK] at h
  obtain ⟨⟨hv,hm⟩,ht⟩:=h
  let f:aR → aR:=fun r=>⟨eB m r,Nat.mod_lt _ (by decide)⟩
  have hd (r:aR):bit (f r) (W d) = true:=(aw _ _).trans (ht r.val r.isLt).1
  have hs : ∀ a ∈ bh R,D true ((bh R').map ac) (ab f (ac a)):=by
    intro a ha
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    obtain ⟨hj,he⟩:=hm i hi
    let c:=eA m i
    change Nat.blt c 2 = true ∨ Nat.sub (Nat.div c 2) 1 ∈ R' at hj
    change ∀ r < 64,_ = cB c r at he
    cases hc:Nat.blt c 2 with
    | true =>
      refine Or.inr (Or.inl ⟨Nat.beq c 1,?_⟩)
      funext r
      change bit (f r) (W (xN i)) = Nat.beq c 1
      rw [aw]
      exact (he r.val r.isLt).trans (by simp only [cB,hc,Bool.cond_true])
    | false =>
      have hj' := hj.resolve_left (fun hbad=>by rw [hc] at hbad;cases hbad)
      let j:=Nat.sub (Nat.div c 2) 1
      have av:D true ((bh R').map ac) (ac (W (xN j))) :=
        Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj'))
      have e:ab f (ac (W (xN i))) = fun r=>bit r (W (xN j)) ^^ eM c 0:=by
        funext r
        change bit (f r) (W (xN i)) = (bit r (W (xN j)) ^^ eM c 0)
        rw [aw,aw]
        exact (he r.val r.isLt).trans (by simp only [cB,hc,Bool.cond_false,j,fK])
      rw [e]
      cases hp:eM c 0
      · simp only [Bool.xor_false]
        exact av
      · simp only [Bool.xor_true]
        exact bz rfl av
  have e:ab f (ac (W T)) = if fl then eP (ac (W G)) else ac (W G):=by
    funext r
    have hr:=(ht r.val r.isLt).2
    change bit (f r) (W T) = _
    rw [aw]
    cases fl
    · simp only [Bool.xor_false] at hr
      exact hr.trans (aw _ _).symm
    · simp only [Bool.xor_true] at hr
      change T.testBit (eB m r.val) = !(bit r (W G))
      rw [aw,← hr,Bool.not_not]
  refine ⟨⟨f,bh R',hd,hs,?_,?_⟩,hv⟩
  · rw [e]
    cases fl
    · exact bS bp.2.2.2.2.2
    · intro hc
      apply bS bp.2.2.2.2.2
      rw [← ch (ac (W G))]
      exact bO hc
  · rw [e]
    cases fl
    · exact lo
    · intro p X hp ha
      change D true X (eP (ac (W G))) at ha
      have hh:=bz rfl ha
      rw [ch] at hh
      exact lo p X hp hh
def U (b n:Nat) (ws:List Nat):List Nat:=gl b n ws
def WX (len b n:Nat) (ws:List Nat):Index Nat :=
  bx ((U b n ws).take len)
def fm (w:Nat):Nat × Nat × Nat :=
  (Nat.mod w 4,Nat.mod (Nat.div w 4) 8,Nat.mod (Nat.div w 32) 8)
def JC (base:Nat):Nat → Nat → List (Nat × List (Nat × Nat × Nat))
  | 0,_=>[]
  | fuel + 1,w =>
    let head:=Nat.mod w base
    let count:=Nat.mod head 8
    let ae:=Nat.div w base
    let gates:=(dP 256 count ae).map fm
    (Nat.div head 8,gates) :: JC base fuel (Nat.div ae (Nat.pow 256 count))
def d0 (dict:Index Nat) (cX:Nat):List Nat → List Nat → List (List Nat)
  | [],acc=>[acc.reverse]
  | x :: xs,acc =>
    if Nat.blt x cX then d0 dict cX xs ((c6 dict x).getD 0 :: acc)
    else
      let row:=acc.reverse
      row :: d0 dict cX xs ((row.take (Nat.sub x cX)).reverse)
def F (dict:Index Nat) (cX:Nat) (ws:List Nat):List (List Nat) :=
  d0 dict cX ws []
abbrev L:=co true
abbrev I := @Index.branch (List Nat)
abbrev B := @Index.leaf (List Nat)
abbrev Z:=fj true
theorem A {T k d e} (hd:L T k d) (he:L T k e):L T k (d ++ e):=d1 hd he
theorem S {T R E t n0 n1 bV M N bd cr aB PM QM cuts aL k j0 nl} {nx:Index (List Nat)}
    (hc:en true R T E t n0 n1 bV M N bd cr aB PM QM cuts aL)
    (hp:L T k j0) (hn:nl = j0.length) (hx:Index.flatten nx = j0)
    (d:List (List Nat)) (hs:List Nat)
    (h:ci true T k n0 n1 nl bV bd cr aB PM QM cuts aL t.perms nx d hs = true) :
    L T (k + 1) d :=
  dH hs hc hp hn hx h
abbrev cv:=BinaryTree (Option Nat)
abbrev V (value:Nat):cv := .node (some value) .nil .nil
abbrev J (left right:cv):cv := .node none left right
def dl:Nat → Nat → List Nat → List cv → cv
  | 0,_,_,t :: _=>t
  | 0,_,_,[] => .nil
  | fuel + 1,w,xs,ts =>
    let ae:=Nat.div w 2
    if Nat.beq (Nat.mod w 2) 0 then
      match xs with
      | x :: more=>dl fuel ae more (V x :: ts)
      | [] => .nil
    else
      match ts with
      | r :: l :: more=>dl fuel ae xs (J l r :: more)
      | _ => .nil
def K (len shape b n:Nat) (ws:List Nat):cv :=
  dl len shape (U b n ws) []
def dX:cv → Nat → Nat × Nat
  | .nil,w=>(0,w)
  | .node (some v) _ _,w=>(v,w)
  | .node none l r,w =>
    if Nat.beq (Nat.mod w 2) 0 then dX l (Nat.div w 2) else dX r (Nat.div w 2)
def dr (eO:cv) (escape b:Nat):Nat → Nat → List Nat
  | 0,_=>[]
  | fuel + 1,w =>
    if Nat.ble w 1 then [] else
      let (v,ae):=dX eO w
      if Nat.beq v escape then Nat.mod ae b :: dr eO escape b fuel (Nat.div ae b)
      else v :: dr eO escape b fuel ae
def Y (eO:cv) (escape b:Nat) (ws:List Nat):List Nat :=
  ws.flatMap (dr eO escape b 512)
abbrev O R T (ss:List an) := ∀ s ∈ ss,cF true R T s
theorem cA {R T}:O R T []:=fun _ h=>by cases h
theorem be {R T s ss} (h:cF true R T s) (hs:O R T ss) :
    O R T (s :: ss):=by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact hs x hx
theorem iI {R T a b} (ha:O R T a) (hb:O R T b) :
    O R T (a ++ b):=by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact ha x hx
  · exact hb x hx
abbrev Bp T R E:=bo T R E = true
abbrev Lo R T k:=ge true R T k
abbrev Cf R T E (t:Tabs) q p n ct :=
  en true R T E t q q (2 ^ n - 1) p n (2 ^ n) (aT n p) (2 ^ (p * n) - 1)
    (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) ct (Index.leaf [])
def ao (z:List an):Index (Nat × List (Nat × Nat × Nat)) → Index bR
  | .nil => .nil
  | .node (.inl xs) _ _=>Index.leaf (xs.map (ba true z))
  | .node (.inr k) l r=>Index.branch k (ao z l) (ao z r)
abbrev IC := @Index.branch (Nat × List (Nat × Nat × Nat))
abbrev BC := @Index.leaf (Nat × List (Nat × Nat × Nat))
theorem ag (z b):Index.flatten (ao z b) = (Index.flatten b).map (ba true z):=by
  induction b with
  | nil=>rfl
  | node tag l r hl hr =>
    cases tag with
    | inl xs=>rfl
    | inr k=>simp only [ao,Index.branch,Index.flatten,hl,hr,List.map_append]
def Wd:Index Nat:=WX 95 18446744073709551616 32 [0x75753030757530307500750075007500737350507373505070707070707070707000ff007000ff0066666666666666665555000055550000545454545454545454544444545444445050f0f05050f0f050505050505050504c4c4c4c4c4c4c4c4444cccc4444cccc444444444444444440404040404040403f3f00003f3f00003f003f003f003f003c3c3c3c3c3c3c3c33330000333300003300ff003300ff003030f0f03030f0f030303030303030303000ff003000ff002a2a2a2a2a2a2a2a2222eeee2222eeee222222222222222210101010101010100e0eeeee0e0eeeee0e0e0e0e0e0e0e0e0c0ccccc0c0ccccc0c0c0c0c0c0c0c0c0a0a0a0a0a0a0a0a,0xd0d0d0d0d0d0d0d0cfcf0000cfcf0000cccccccccccccccccccc0000cccc0000c8c8c8c8c8c8c8c8c0c0f0f0c0c0f0f0c0c0c0c0c0c0c0c0bebebebebebebebebbbbaaaabbbbaaaabbbb0000bbbb0000babafafababafafababababababababababa3030baba3030b3b3a0a0b3b3a0a0b0b0b0b0b0b0b0b0afaf0000afaf0000aeaeeeeeaeaeeeeeaeaeaeaeaeaeaeaeaaaaaaaaaaaaaaaaaaaa0000aaaa0000aa00ff00aa00ff00a2a2a2a2a2a2a2a2a0a0f0f0a0a0f0f0a0a0a0a0a0a0a0a08f8f00008f8f00008c8c8c8c8c8c8c8c8a8a8a8a8a8a8a8a8888cccc8888cccc88888888888888887f553f007f553f0077774444777744447700770077007700,0xffffffff00000000ffff0000ffff0000ff00ff00ff00ff00fefefefefefefefefe00fe00fe00fe00fcfcfcfcfcfcfcfcfcfcccccfcfcccccfc00fc00fc00fc00fafafafafafafafafafaaaaafafaaaaaf8f8f8f8f8f8f8f8f8f88888f8f88888f4f44444f4f44444f2f22222f2f22222f0f0f0f0f0f0f0f0f0f00000f0f00000eeeeeeeeeeeeeeeeeeeecccceeeecccceeeeaaaaeeeeaaaaeeee0000eeee0000ececececececececececa0a0ececa0a0eaeafafaeaeafafaeaeaeaeaeaeaeaeaeaeac0c0eaeac0c0eac0ffc0eac0ffc0e0e0e0e0e0e0e0e0ddddccccddddccccdcdcdcdcdcdcdcdcdcdc5050dcdc5050d5d5c0c0d5d5c0c0]
def ft:=0x8e8e8e8e8e8e8e8e
def gJ:List Nat:=[0,1,2]
def j9:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem hX:Bp ft gJ j9:=by decide +kernel
def ju:List an:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem hY:O gJ ft ju :=
  cA
def j8:=(BC [])
def lH:=ao ju j8
def kf:Tabs:=((Index.flatten j8).map (ba true ju),[],[],[1,2,3,7],[0,4,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kg:aV true gJ ft kf :=
  aO (aE hY (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jv:Cf gJ ft j9 kf 0 4 4 lH:=aj hX kg (ag _ _) (by decide +kernel)
def kh:=F Wd 95 ((U 128 73 [0x141ead]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kc:Lo gJ ft 4:=by
  have f3:=S jv (nx:=B []) (nl:=0) (Z ft 2) rfl rfl
  have q3:L ft 3 kh:=(f3 kh (U 2 512 []) (by decide +kernel))
  exact aq hX q3 (by decide +kernel)
def fu:=0xe8e8e8e8e8e8e8e8
def g5:List Nat:=[0,1,2]
def kL:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,1,5)]
theorem jE:Bp fu g5 kL:=by decide +kernel
def jF:List an:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ia:O g5 fu jF :=
  cA
def kK:=(BC [])
def lL:=ao jF kK
def kM:Tabs:=((Index.flatten kK).map (ba true jF),[],[],[3,5,6,7],[0,1,2,4])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kN:aV true g5 fu kM :=
  aO (aE ia (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jG:Cf g5 fu kL kM 0 4 4 lL:=aj jE kN (ag _ _) (by decide +kernel)
def kO:=F Wd 95 ((U 128 73 [0x141ead]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lK:Lo g5 fu 4:=by
  have f3:=S jG (nx:=B []) (nl:=0) (Z fu 2) rfl rfl
  have q3:L fu 3 kO:=(f3 kO (U 2 512 []) (by decide +kernel))
  exact aq jE q3 (by decide +kernel)
def eZ:=0x88e888e888e888e8
def gp:List Nat:=[0,1,2,3]
def kQ:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
theorem jH:Bp eZ gp kQ:=by decide +kernel
def kU:List an:=[(0xf0f0,4,[0,1,3],false)]
def jI:List an:=kU
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ib:O gp eZ jI :=
  (show O gp eZ kU from be (bc (m:=0x6142) hX kc (by decide +kernel)) (cA))
def kP:=(BC (JC 16 1 0x0))
def lN:=ao jI kP
def kR:Tabs:=((Index.flatten kP).map (ba true jI),[],[],[3,5,6,7,11,15],[0,1,2,4,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kS:aV true gp eZ kR :=
  aO (aE ib (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jJ:Cf gp eZ kQ kR 1 6 10 lN:=aj jH kS (ag _ _) (by decide +kernel)
def kT:=F Wd 95 ((U 128 73 [0xb941ead]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lM:Lo gp eZ 5:=by
  have f4:=S jJ (nx:=B []) (nl:=0) (Z eZ 3) rfl rfl
  have q4:L eZ 4 kT:=(f4 kT (U 2 512 [0x0]) (by decide +kernel))
  exact aq jH q4 (by decide +kernel)
def fv:=0x2e2e2e2e2e2e2e2e
def g6:List Nat:=[0,1,2]
def kW:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6)]
theorem gq:Bp fv g6 kW:=by decide +kernel
def jK:List an:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ie:O g6 fv jK :=
  cA
def kV:=(BC [])
def lO:=ao jK kV
def kX:Tabs:=((Index.flatten kV).map (ba true jK),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kY:aV true g6 fv kX :=
  aO (aE ie (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jL:Cf g6 fv kW kX 0 4 4 lO:=aj gq kY (ag _ _) (by decide +kernel)
def kZ:=F Wd 95 ((U 128 73 [0x141ead]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ic:Lo g6 fv 3:=by
  have f2:=S jL (nx:=B []) (nl:=0) (Z fv 1) rfl rfl
  have q2:L fv 2 kZ:=(f2 kZ (U 2 512 []) (by decide +kernel))
  exact aq gq q2 (by decide +kernel)
def e8:=0x2aea2aea2aea2aea
def gr:List Nat:=[0,1,2,3]
def k3:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,6,14)]
theorem jM:Bp e8 gr k3:=by decide +kernel
def k7:List an:=[(0xcccc,3,[0,2,3],false)]
def jN:List an:=k7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ig:O gr e8 jN :=
  (show O gr e8 k7 from be (bc (m:=0x6412) gq ic (by decide +kernel)) (cA))
def k0:=(BC (JC 16 1 0x0))
def lQ:=ao jN k0
def k4:Tabs:=((Index.flatten k0).map (ba true jN),[],[],[1,3,5,6,7,9,11,13],[0,2,4,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem k5:aV true gr e8 k4 :=
  aO (aE ig (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jO:Cf gr e8 k3 k4 1 8 8 lQ:=aj jM k5 (ag _ _) (by decide +kernel)
def k6:=F Wd 95 ((U 128 73 [0xb941ead]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lP:Lo gr e8 4:=by
  have f3:=S jO (nx:=B []) (nl:=0) (Z e8 2) rfl rfl
  have q3:L e8 3 k6:=(f3 k6 (U 2 512 [0x0]) (by decide +kernel))
  exact aq jM q3 (by decide +kernel)
def fw:=0x44fe44fe44fe44fe
def g7:List Nat:=[0,1,2,3]
def k9:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
theorem jP:Bp fw g7 k9:=by decide +kernel
def jQ:List an:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ii:O g7 fw jQ :=
  cA
def k8:=(BC [])
def lS:=ao jQ k8
def lb:Tabs:=((Index.flatten k8).map (ba true jQ),[],[],[1,2,3,4,5,6,7,10,14],[0,8,9,11,12,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lc:aV true g7 fw lb :=
  aO (aE ii (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jR:Cf g7 fw k9 lb 0 9 7 lS:=aj jP lc (ag _ _) (by decide +kernel)
def ld:=F Wd 95 ((U 128 73 [0xb941ead]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lR:Lo g7 fw 4:=by
  have f3:=S jR (nx:=B []) (nl:=0) (Z fw 2) rfl rfl
  have q3:L fw 3 ld:=(f3 ld (U 2 512 []) (by decide +kernel))
  exact aq jP q3 (by decide +kernel)
def fx:=0x22ea22ea22ea22ea
def g8:List Nat:=[0,1,2,3]
def lg:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,3,11)]
theorem jS:Bp fx g8 lg:=by decide +kernel
def jT:List an:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ij:O g8 fx jT :=
  cA
def lf:=(BC [])
def lU:=ao jT lf
def lh:Tabs:=((Index.flatten lf).map (ba true jT),[],[],[1,3,5,6,7,9,13],[0,2,4,8,10,11,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem li:aV true g8 fx lh :=
  aO (aE ij (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jU:Cf g8 fx lg lh 0 7 9 lU:=aj jS li (ag _ _) (by decide +kernel)
def lj:=F Wd 95 ((U 128 73 [0xb941ead]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lT:Lo g8 fx 4:=by
  have f3:=S jU (nx:=B []) (nl:=0) (Z fx 2) rfl rfl
  have q3:L fx 3 lj:=(f3 lj (U 2 512 []) (by decide +kernel))
  exact aq jS q3 (by decide +kernel)
def eF:=0x6e6e6e6e6e6e6e6e
def g9:List Nat:=[0,1,2]
def ll:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,3,7)]
theorem ik:Bp eF g9 ll:=by decide +kernel
def jV:List an:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem il:O g9 eF jV :=
  cA
def lk:=(BC [])
def lV:=ao jV lk
def ln:Tabs:=((Index.flatten lk).map (ba true jV),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lp:aV true g9 eF ln :=
  aO (aE il (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fy:Cf g9 eF ll ln 0 5 3 lV:=aj ik lp (ag _ _) (by decide +kernel)
def mc:cv:=K 15 0x7914 128 585 [0xa0a94007ab77df]
def im:=F Wd 95 ((U 64 85 [0xf6a]).take 2)
def lW:=(B im)
def io:=F Wd 95 (Y mc 111 128 [0xb5863])
def lX:=(B io)
def lq:=F Wd 95 ((U 128 73 [0x141ead]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lm:Lo g9 eF 4:=by
  have f1:=S fy (nx:=B []) (nl:=0) (Z eF 0) rfl rfl
  have q1:L eF 1 im:=(f1 im (U 2 512 []) (by decide +kernel))
  have e1:1 = im.length:=by decide +kernel
  have f2:=S fy (nx:=lW) q1 e1 rfl
  have q2:L eF 2 io:=(f2 io (U 2 512 [0x1]) (by decide +kernel))
  have e2:2 = io.length:=by decide +kernel
  have f3:=S fy (nx:=lX) q2 e2 rfl
  have q3:L eF 3 lq:=(f3 lq (U 4 256 [0xb1]) (by decide +kernel))
  exact aq ik q3 (by decide +kernel)
def eG:=0x4646464646464646
def hA:List Nat:=[0,1,2]
def ls:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem jW:Bp eG hA ls:=by decide +kernel
def jX:List an:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ip:O hA eG jX :=
  cA
def lr:=(BC [])
def lZ:=ao jX lr
def lu:Tabs:=((Index.flatten lr).map (ba true jX),[],[[]],[1,2,6],[0,3,4,5,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lv:aV true hA eG lu :=
  aO (aE ip (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fA:Cf hA eG ls lu 0 3 5 lZ:=aj jW lv (ag _ _) (by decide +kernel)
def md:cv:=K 21 0x1f2164 128 585 [0xa128a017deaddf6684a]
def iq:=F Wd 95 ((U 128 73 [0x4a5b7dea5]).take 5)
def l0:=(B iq)
def ir:=F Wd 95 (Y md 111 128 [0x1466df6d76c7])
def l3:=(B ir)
def lw:=F Wd 95 ((U 128 73 [0x141ead]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lY:Lo hA eG 4:=by
  have f1:=S fA (nx:=B []) (nl:=0) (Z eG 0) rfl rfl
  have q1:L eG 1 iq:=(f1 iq (U 2 512 []) (by decide +kernel))
  have e1:2 = iq.length:=by decide +kernel
  have f2:=S fA (nx:=l0) q1 e1 rfl
  have q2:L eG 2 ir:=(f2 ir (U 2 512 [0x2]) (by decide +kernel))
  have e2:4 = ir.length:=by decide +kernel
  have f3:=S fA (nx:=l3) q2 e2 rfl
  have q3:L eG 3 lw:=(f3 lw (U 4 256 [0x72]) (by decide +kernel))
  exact aq jW q3 (by decide +kernel)
def d4:=0x46fe46fe46fe46fe
def gt:List Nat:=[0,1,2,3]
def ly:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,3,11)]
theorem jY:Bp d4 gt ly:=by decide +kernel
def lC:List an:=[(0x3333,3,[0,2,3],false),(0xf0f,4,[0,1,3],false),(0xff00,4,[0,1,2],false)]
def jZ:List an:=lC
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem it:O gt d4 jZ :=
  (show O gt d4 lC from be (bc (m:=0x6402) gq ic (by decide +kernel)) (be (bc (m:=0x6042) ik lm (by decide +kernel)) (be (bc (m:=0x1642) jW lY (by decide +kernel)) (cA))))
def lx:=(BC (JC 32 4 0x458c008))
def l5:=ao jZ lx
def lz:Tabs:=((Index.flatten lx).map (ba true jZ),[],[[]],[1,2,3,4,5,6,7,9,10,14],[0,8,11,12,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lA:aV true gt d4 lz :=
  aO (aE it (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fB:Cf gt d4 ly lz 4 10 6 l5:=aj jY lA (ag _ _) (by decide +kernel)
def l9:cv:=K 23 0x7c9898 128 585 [0xdf8705fae1a73d5b6685c]
def iu:=F Wd 95 (Y l9 111 128 [0x131df6e9])
def l6:=(B iu)
def iv:=F Wd 95 (Y l9 111 128 [0x4cf11d27152b])
def l7:=(B iv)
def lB:=F Wd 95 ((U 128 73 [0xb941ead]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem l4:Lo gt d4 6:=by
  have f3:=S fB (nx:=B []) (nl:=0) (Z d4 2) rfl rfl
  have q3:L d4 3 iu:=(f3 iu (U 2 512 []) (by decide +kernel))
  have e3:2 = iu.length:=by decide +kernel
  have f4:=S fB (nx:=l6) q3 e3 rfl
  have q4:L d4 4 iv:=(f4 iv (U 8 170 [0x38d806d]) (by decide +kernel))
  have e4:3 = iv.length:=by decide +kernel
  have f5:=S fB (nx:=l7) q4 e4 rfl
  have q5:L d4 5 lB:=(f5 lB (U 8 170 [0x12480180492000329]) (by decide +kernel))
  exact aq jY q5 (by decide +kernel)
def dy:=0x62ea62ea62ea62ea
def ea:List Nat:=[0,1,2,3]
def iN:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,3,11)]
theorem gK:Bp dy ea iN:=by decide +kernel
def iQ:List an:=[(0xf0f0,4,[0,1,3],false)]
def gL:List an:=iQ
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gM:O ea dy gL :=
  (show O ea dy iQ from be (bc (m:=0x6142) ik lm (by decide +kernel)) (cA))
def iM:=(BC (JC 16 5 0x4614414214010))
def kj:=ao gL iM
def iO:Tabs:=((Index.flatten iM).map (ba true gL),[],[],[1,3,5,6,7,9,13,14],[0,2,4,8,10,11,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jw:aV true ea dy iO :=
  aO (aE gM (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem h6:Cf ea dy iN iO 5 8 8 kj:=aj gK jw (ag _ _) (by decide +kernel)
def iP:=F Wd 95 ((U 128 73 [0xb941ead]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ki:Lo ea dy 5:=by
  have f4:=S h6 (nx:=B []) (nl:=0) (Z dy 3) rfl rfl
  have q4:L dy 4 iP:=(f4 iP (U 8 170 [0x8c0440]) (by decide +kernel))
  exact aq gK q4 (by decide +kernel)
def dd:=0x4242424242424242
def eY:List Nat:=[0,1,2]
def iS:List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,1,5)]
theorem fP:Bp dd eY iS:=by decide +kernel
def gN:List an:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gO:O eY dd gN :=
  cA
def iR:=(BC [])
def kk:=ao gN iR
def iU:Tabs:=((Index.flatten iR).map (ba true gN),[],[[],[1]],[1,6],[0,2,3,4,5,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jx:aV true eY dd iU :=
  aO (aE gO (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem eC:Cf eY dd iS iU 0 2 6 kk:=aj fP jx (ag _ _) (by decide +kernel)
def kl:cv:=K 41 0x1cb9327c930 128 585 [0x3dbeb70d49ced7254654a120606cb901bf050]
def fQ:=F Wd 95 (Y kl 111 128 [0x13e2d9e4125635674597e7edcf83a])
def km:=(B fQ)
def fR:=F Wd 95 (Y kl 111 128 [0x1b1c94f239ab3d859ebccf4e67ba])
def kn:=(B fR)
def iV:=F Wd 95 ((U 128 73 [0x141ead]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iT:Lo eY dd 5:=by
  have f2:=S eC (nx:=B []) (nl:=0) (Z dd 1) rfl rfl
  have q2:L dd 2 fQ:=(f2 fQ (U 2 512 []) (by decide +kernel))
  have e2:8 = fQ.length:=by decide +kernel
  have f3:=S eC (nx:=km) q2 e2 rfl
  have q3:L dd 3 fR:=(f3 fR (U 16 128 [0x41d4a68b70]) (by decide +kernel))
  have e3:7 = fR.length:=by decide +kernel
  have f4:=S eC (nx:=kn) q3 e3 rfl
  have q4:L dd 4 iV:=(f4 iV (U 16 128 [0x816490ca2753]) (by decide +kernel))
  exact aq fP q4 (by decide +kernel)
def cu:=0x42fe42fe42fe42fe
def ec:List Nat:=[0,1,2,3]
def iX:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem gP:Bp cu ec iX:=by decide +kernel
def i0:List an:=[(0x5555,4,[1,2,3],false),(0x3333,3,[0,2,3],false),(0xf0f,3,[0,1,3],false),(0xff00,5,[0,1,2],false)]
def gQ:List an:=i0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gR:O ec cu gQ :=
  (show O ec cu i0 from be (bc (m:=0x6420) hX kc (by decide +kernel)) (be (bc (m:=0x6402) gq ic (by decide +kernel)) (be (bc (m:=0x6042) gq ic (by decide +kernel)) (be (bc (m:=0x1642) fP iT (by decide +kernel)) (cA)))))
def iW:=(IC 16 (BC (JC 32 16 0x4445d30a36a0d241a6147d2008f946ca2e5133823c9164872419)) (BC (JC 32 1 0x8a89a)))
def kp:=ao gQ iW
def iY:Tabs:=((Index.flatten iW).map (ba true gQ),[],[[],[1]],[1,2,3,4,5,6,7,9,14],[0,8,10,11,12,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jy:aV true ec cu iY :=
  aO (aE gR (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem de:Cf ec cu iX iY 17 9 7 kp:=aj gP jy (ag _ _) (by decide +kernel)
def jz:cv:=K 51 0x763591f9262a4 128 585 [0x2e61af7ecd6c56ed42a0e0c0e073a3ae024b039df8dead]
def lI:cv:=K 35 0x7cb06d4b0 32 819 [0x1a60a20e245272b163101ea]
def fS:=F Wd 95 ((U 128 73 [0x172cb8bf5eb12]).take 7)
def kq:=(B fS)
def fT:=F Wd 95 (Y jz 111 128 [0xfd3a975dc532b57207f6b4b20c7f45e])
def ks:=(B fT)
def fU:=F Wd 95 (Y jz 111 128 [0x799b1fdaefa5cba12cef93b7c8595f655ccd81f303e3f532be9063e603c7cdc16])
def kt:=(B fU)
def fV:=F Wd 95 (Y jz 111 128 [0x7e9df374ae6481f3018f9816])
def ku:=(B fV)
def iZ:=F Wd 95 ((U 128 73 [0xb941ead]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ko:Lo ec cu 7:=by
  have f2:=S de (nx:=B []) (nl:=0) (Z cu 1) rfl rfl
  have q2:L cu 2 fS:=(f2 fS (U 2 512 []) (by decide +kernel))
  have e2:2 = fS.length:=by decide +kernel
  have f3:=S de (nx:=kq) q2 e2 rfl
  have q3:L cu 3 fT:=(f3 fT (U 32 102 [0x8c632]) (by decide +kernel))
  have e3:7 = fT.length:=by decide +kernel
  have f4:=S de (nx:=ks) q3 e3 rfl
  have q4:L cu 4 fU:=(f4 fU (U 32 102 [0x7394ab315325494cda5dbc28f7c54abcd729a9c9]) (by decide +kernel))
  have e4:14 = fU.length:=by decide +kernel
  have f5:=S de (nx:=kt) q4 e4 rfl
  have q5:L cu 5 fV:=(f5 fV (Y lI 17 64 [0x5b4bdb5ef34f7ff3fc5df8ab9c742baa6d6ddbbfd25c7f7ba2d6ec57bc4e246d8177e54dd59cd0665d2909b9476349b97c99116b9ad7c01174de9e546c0f2b26,0x17b6f]) (by decide +kernel))
  have e5:5 = fV.length:=by decide +kernel
  have f6:=S de (nx:=ku) q5 e5 rfl
  have q6:L cu 6 iZ:=(f6 iZ (U 32 102 [0x2108421084b46b321084ba72992689]) (by decide +kernel))
  exact aq gP q6 (by decide +kernel)
def dz:=0xfeeafeeafeeafeea
def ed:List Nat:=[0,1,2,3]
def i4:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
theorem gS:Bp dz ed i4:=by decide +kernel
def i7:List an:=[(0x5555,4,[1,2,3],false)]
def gT:List an:=i7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gU:O ed dz gT :=
  (show O ed dz i7 from be (bc (m:=0x6420) jE lK (by decide +kernel)) (cA))
def i3:=(BC (JC 16 1 0x0))
def kx:=ao gT i3
def i5:Tabs:=((Index.flatten i3).map (ba true gT),[],[],[1,3,5,6,7,9,10,11,12,13,14,15],[0,2,4,8])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jA:aV true ed dz i5 :=
  aO (aE gU (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem h7:Cf ed dz i4 i5 1 12 4 kx:=aj gS jA (ag _ _) (by decide +kernel)
def i6:=F Wd 95 ((U 128 73 [0xb941ead]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kv:Lo ed dz 5:=by
  have f4:=S h7 (nx:=B []) (nl:=0) (Z dz 3) rfl rfl
  have q4:L dz 4 i6:=(f4 i6 (U 2 512 [0x0]) (by decide +kernel))
  exact aq gS q4 (by decide +kernel)
def dA:=0x4262426242624262
def ee:List Nat:=[0,1,2,3]
def i9:List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,2,6),(3,5,13)]
theorem gV:Bp dA ee i9:=by decide +kernel
def je:List an:=[(0xff00,5,[0,1,2],false)]
def gW:List an:=je
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gX:O ee dA gW :=
  (show O ee dA je from be (bc (m:=0x1642) fP iT (by decide +kernel)) (cA))
def i8:=(BC (JC 16 13 0x4714614514414314214114012312212112010))
def kA:=ao gW i8
def jc:Tabs:=((Index.flatten i8).map (ba true gW),[],[],[1,5,6,9,14],[0,2,3,4,7,8,10,11,12,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jB:aV true ee dA jc :=
  aO (aE gX (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem h8:Cf ee dA i9 jc 13 5 11 kA:=aj gV jB (ag _ _) (by decide +kernel)
def jd:=F Wd 95 ((U 128 73 [0xb941ead]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ky:Lo ee dA 6:=by
  have f5:=S h8 (nx:=B []) (nl:=0) (Z dA 4) rfl rfl
  have q5:L dA 5 jd:=(f5 jd (U 16 128 [0xcba900000087654321]) (by decide +kernel))
  exact aq gV q5 (by decide +kernel)
def cl:=0x4262feea4262feea
def dV:List Nat:=[0,1,2,3,4]
def jg:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,2,10),(4,3,19)]
theorem gY:Bp cl dV jg:=by decide +kernel
def jk:List an:=[(0x55555555,5,[1,2,3,4],false),(0x33333333,4,[0,2,3,4],false),(0xcccccccc,4,[0,2,3,4],false),(0xf0f0f0f,4,[0,1,3,4],false),(0xf0f0f0f0,6,[0,1,3,4],false),(0xff00ff,5,[0,1,2,4],false),(0xff00ff00,7,[0,1,2,4],false),(0xffff,5,[0,1,2,3],false)]
def jl:List an:=[(0xffff0000,6,[0,1,2,3],false)]
def gZ:List an:=(jk ++ jl)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem g0:O dV cl gZ :=
  (iI (show O dV cl jk from be (bc (m:=0x86420) jH lM (by decide +kernel)) (be (bc (m:=0x86402) jM lP (by decide +kernel)) (be (bc (m:=0x86412) jP lR (by decide +kernel)) (be (bc (m:=0x86042) jS lT (by decide +kernel)) (be (bc (m:=0x86142) jY l4 (by decide +kernel)) (be (bc (m:=0x80642) gK ki (by decide +kernel)) (be (bc (m:=0x81642) gP ko (by decide +kernel)) (be (bc (m:=0x8642) gS kv (by decide +kernel)) (cA))))))))) (show O dV cl jl from be (bc (m:=0x18642) gV ky (by decide +kernel)) (cA)))
def jf:=(IC 96 (IC 48 (IC 16 (BC (JC 64 16 0x46c517144c58f162c587160c7043c50b141c503123c48b121c4831)) (IC 16 (BC (JC 64 16 0x8643ca208f28247ca208b28082101af16ac5a7168c59f166c597164c51f1)) (BC (JC 128 16 0x23424440c8808591023216441063882145102251144108c0880e228819441032)))) (IC 16 (BC (JC 128 16 0x2242c106059994710b28d21651846c8860c0a3328a21651242c88509111b2892064ce848d9d911c1)) (IC 16 (BC (JC 128 16 0x8f21650a86ca051d94410c28821650a80ca051194590b285626442c8c99c8593210b223228446c8c885c9141)) (BC (JC 64 16 0x6423ca198b28f23ca0d9728b23ca0d17223e59c8f28d23ca190328923ca288f22022c8848f28a22ca09132))))) (IC 48 (IC 16 (BC (JC 128 16 0x4743651c82ca3d0d941b4b28c436486e5ad0d946a1b243828a86c9020c123328b20651644ca0115910b3b2)) (IC 16 (BC (JC 64 16 0x8f40c98218e23ca198328c20ca099b28f20ca308728560ca308b28f22ca019726843ca298b24168c9051f2)) (BC (JC 64 16 0x8441ca059a26a06298e28e40ca298f2816ac98e18e20ca198f28e22ca158f28e43ca298328c40ca09ab2)))) (IC 16 (BC (JC 128 16 0x846164cc86351d923c1874164ca863911946a2328e44848e85114a223b24647648e88c9151192241)) (IC 16 (BC (JC 128 16 0x614314ceca3d1d942b5328167650ec2ca2991133c18e4765188eca29919462232866a651e88c9910c0b232)) (BC (JC 128 14 0x11a0c723328c46650cd0ca299994722b28c45650ad0ca2195922c18c416502d0ca2185920c1))))))
def kC:=ao gZ jf
def jh:Tabs:=((Index.flatten jf).map (ba true gZ),[],[[]],[1,3,5,6,7,9,10,11,12,13,15,17,21,22,25,30],[0,2,4,8,16,18,19,20,23,24,26,27,28,29,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jC:aV true dV cl jh :=
  aO (aE g0 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem df:Cf dV cl jg jh 190 16 15 kC:=aj gY jC (ag _ _) (by decide +kernel)
def g1:cv:=K 129 0x1cf39c993c993931f26321ae4e4c56a94 128 585 [0x5da1be7281f264468b0603566c97a74484f9e3a6cd17121c25894d189420211a03830561b8f6fbc9e64acc87093241b1d6e07248352a38962b]
def kD:cv:=K 381 0x1ee6c87793264d325c3f931930bec82f9327264f264e4c9ff9327264f13279327264f932724e4c9e4c4b3549764792a4 256 512 [0x190409329e706d661408255d5b5044433b362d4a3c3a9a15a8a1887e674024372a1a0d5654514e201c6a59410f0e9635001b2317bbb9b8b5902f0111b3b1acaaa7a39f9d9b98959493918f8e8b89878583807f7a79757472716c6864636261605e575553524f48474542332e2b18bdbab7b6b2b0afadaba5a2a099928a8684817d7b787776736f6e695c5a584c3d383431b4ae8d827c6b5f46160ba99c978c492839100c22030230260a1dbc3f3ebe07654d4b292c1f1312061e05a6a42721]
def fW:=F Wd 95 (Y g1 111 128 [0xf656e95de866d7d1578d])
def kE:=(B fW)
def fX:=F Wd 95 (Y g1 111 128 [0xbd35639d1563970eb1de8da855dbba477a76c77a1295ae41691de80239730a3bd3563bd24d8ef49515aef415236bbd1b56b5cb7661b5de8db1de92b215cbd10d,0x1ed969ab5cbd14dae5e826d73a59aab5cbcc6d72c16a55cbd28dae5f168e41ba477a00255cb622f2e8a477a008e5cd368576ec1d82d23bd20477a528ef4dab6d7,0x60e6210721065e5f5a5e5b5a5e5d5a5e5e5a5e5a5ba397f5e51cb62c2397a2d8e5e0b6397bcd8e5e736572c16815dbb8bdec200ae5f16edae5bb08ab96ecc2a,0xf34fd])
def kF:=(B fX)
def eD:=F Wd 95 (Y g1 111 128 [0x195ae5e82fdae5bef71797b9179d817979eb2397a408e5e897d8e5e86b1cbd29473a128e5e94056b97b08b5ae5b2c5e5ee45e5ec2472f5090ae5e817dae5e80bd,0x35cb77472d941cb771797c8bcbcdbd2f2f5d6472f4a51cbd0950ae5e847dae5ec26d6bbc5ef611b6b96e9797b091cbd3b6397a1ac72f4251cb8397a5042aef4,0x19db5cbd08ab97a61572ddd1cb65a1ad77a6ad73072f455ae5bb8bcbd84a55cbd0b7b5cb28396ec1cba2c5e5ee45e5e61ec8e5e8451cbd2912ae5e875ae5e84fd,0x1e5e6fec72f3d6397aeb2b97b0902bbd00572f453ed72f72])
def eE:=F Wd 95 (Y g1 111 128 [0x3c8360e6afacbcb64e979737d2f2f88bcb765fa5e5fd4bcb045e5c1cb7627a5e5b11797445e5bff7472dd2f2dddca3979d7b1cb760e582d84])
def ji:=(eD ++ eE)
def kG:=(I 64 (B eD) (B eE))
def fY:=F Wd 95 (Y g1 111 128 [0x796c8bcb77472f728e5ec2572f4815cbd3b6b97a1ad72f4a55cbd09572f4a15cbd10ab97a0ad72f490])
def kH:=(B fY)
def jj:=F Wd 95 ((U 128 73 [0x5db941ead]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kB:Lo dV cl 9:=by
  have f4:=S df (nx:=B []) (nl:=0) (Z cl 3) rfl rfl
  have q4:L cl 4 fW:=(f4 fW (U 2 512 []) (by decide +kernel))
  have e4:3 = fW.length:=by decide +kernel
  have f5:=S df (nx:=kE) q4 e4 rfl
  have q5:L cl 5 fX:=(f5 fX (U 256 64 [0x334c27084a3e2227c026be218e1b1b223e223e27bf43]) (by decide +kernel))
  have e5:58 = fX.length:=by decide +kernel
  have f6:=S df (nx:=kF) q5 e5 rfl
  have q6:L cl 6 ji:=(A (f6 eD (Y kD 190 256 [0x1f03fb59a3c296dcff5aa7b5aff59f7f1247168581125badeb63fbfbf7efc9fd4cd719cfc73083ea1610df37dabeae1138586f1af8e7af978ce8e9bc10af9f54f,0xfe1c99da860e249a6b579941c82b3c992f4bc9054e1cd355fb88908ed7d1d93fbc59376aba3d631a4ddab1c89363c45238a54fbee6aba9e9ebdcf70aebfdf7f3,0x2c7ba863f6abf6abababab87127b7b4eaeaeaeaf2a7b7b65c9dfccc9386186ae0f6f6821861ab8208202b762b9f657b07e30e885bc73dbc10a58330e9bdfdf6c,0x304f6eddba32dada7b67b76cf0a6a4987504e18725a5750571b6ba5f8b4cffaeaefebe6c2e1bce88ed7ebae7e842f9f35caec552a7bdd70ca993fc8c76effeb4,0xaf1bb6b750a1426c6aa73333a8284ce73d0a0fd9f84f5a6e35a315e683b76eddb9b2dada7b76ed0f4a5b5b69cdbb76ed9e04d59382dada00c30f686187b60820,0xaacf1ef103923c0513fab8e8e42dfeed4fda555dfe2de3b1d8b766eddddc77eefeefeecce2f9dfd3891d3dd9bbf152fe6339fdaf329ecca94dfb7b746e7b13b,0x1e3b5fdc95df8ca3d3bbe2ea00f7e2bf733eed4e3b5a9bba574024ece93feff58b1ffa99afe9cffd7ece8ed0def801c91ffd4ea762c5fe4f385846e9c73d3bb,0x675e1292e2d9cceed2d2ff40fc61c4e671cecea7be6844d40f121204ee5fbbee8b3d3ddb87be7be7b3317f240662f00aaf6d771cb7439623c57efc11d9ee54,0xf8000007ff81c128a8bb0000009f68e7fe8fd1d123ec000003b468e7e8d1fd4cd007381bdff098768445c482f66ba223d726d5b8df2446941bf7a73c0fb59f74,0x7ae37c3f78b7ffbf11fefbf8e6bed6bfde7ab0c2b71cd0830313c68acad3f1818ff5656ffff3601818820565680d34d80d34df000000cf945453000000fa2a2,0x138bc4ea9a1133095dc0f7cb9dff9a4fbe57fa4ff0f0473468e7cb2a66bc0e7f00009ce8ea3ded09a4edb5c6b1b1e3c9cf9258170b0c7b9e39f9eed5671ba4bdb,0xf1982c77a9d38dffa64ffca79b0236040810205910d8db9e0c08102e702da86c6dced79cee89ce186181406c6d04104100c0861b2f632fbef2fc0fc61d4f0bc7,0x6360e9113cef1ceef76abde47055b371624229375334b073ac5030907ee5d065b3561618b14211c6c675334fd39dfb427fd98777bdb1]) (by decide +kernel)) (f6 eE (U 256 64 [0x3f190750052046463941232345414144c1402442191941cc0140243290aeae90222c32991716a4ae0808aea6220fadac0d32252519f319d5013fd449c9502424,0x1285840808842c1b1b2540402cee223c5c023b00d92c222323224e08084e1c0f0e513f3f2c375a023600d82c3f25515122232322510808511c192c3f370f4e0d,0x6201611919494922232322490808493706054bc935025b018fdee93535241e24244c354b4b222323224b08084b372c2c351c0f4a0d25351e0649042c35487613,0x25393919760375017419193c0b0a78a00808a0251b1b25025d019f3939dce6223a242422394f411944222323224a08084a370f0e4b2cef4a4a3535191c193503,0xb79ab60808b60fad0eb5b4b4b42222a69a9add192c19db9a6e0b0ab3b20808b2066d05b12c242c24b0b0226bafaf232222be2c22413c131278770808772c1b1b,0xb813b412b7]) (by decide +kernel)))
  have e6:82 = ji.length:=by decide +kernel
  have f7:=S df (nx:=kG) q6 e6 rfl
  have q7:L cl 7 fY:=(f7 fY (Y kD 190 512 [0x557d9317f10fc8cb9e849249284170987124924901616c2892492488509833c2c2fd24924be142f604ffffffaf90b90bff4923a474924a073d612c2ff47fcdff,0x1a5d75d7aab099faaa7ecafa9a69a655559a69a643b3b3364d34d32aaaab322b1e3b3b32a4d34d331a2aaaab16210c894ce92ed2ed489a63cc79a698366451d,0x1cb27dc6f4562ac5b7266ffa2e38e185cb972faf3af25cb972f33333525cb972e8d7d76b499992e5cb9769cd7d76ac69468c435e21a921a92e5ce5ce5cb97804,0x157b473c5fcee091d51b73b9055cb2cb263898b8a65965934a34662c4e093cb2cb262c62c66dd98b17e596593723163ec09fee38e19ff4df938a7154f2c8f91f2,0x1a5cb5cbaa7acaaa82caaa914cf1c71c2aaabb22f1c71c71c34e45c5ba671c71c31a2aaaab9a45c5ff1c71c2aaaafab727bae7d3a24c5cc5d77c707e0fc71c77f,0x9cd39cd34d35e31e13fd51aafa3ffcbfd2ff186186cb9cb9186186999918618663ccbcb77499999f9186186734cbcbf6ecf77cf6ff2f98350c718e71861867c4,0x7e762763ffbf73f73f7efdf8f572cfff84cfff305534d34d46c68de70d34d35a918d8e669a69ac888d1cfd8d8fcd34d37d1a3fffff7a4ffaf963963ff79437cd,0xccb76eddbfa5a5fffff8df2ddb9db9dbb76eed9ea96a97fee49fff0c9ffe0e99efdfbf75555efdfbf76acd8d87bcefdfbf75555fd8d8fefdfbf7f555555ffffa,0x6a6d981b620670ce70c30c39999167555dd1c5c5f5030c30d55566c18ff936dc9fb124223fa7cdbb76eddbb74b94b96eddbb799996eddbb76544b4b7d4f9999,0x186a13c273c30c30b3e5295a95d5384cccccc30c30ba61595bde3824d852052032755f50b95f4186186aaaa186186186d68e2e330c30c3664555555a6d4971971,0x60d1af1058b40a406228a28a16ad7fcf4bddf0b16f45145175c5ab7dc73270c71c70cff7a4ff8618618612b992ba9861861a99999986186166c2b2b997a9684,0x2b333353af5ebd6aaab54be950f95553333af5ebd6ec8aaaab55f50e95f4e28c390d8f388a28a2b4b2d86c451451a449692d50a88a2744e8a28afe2156aad83c,0x1d7af5eb5595555d7af5eb77cabaf59f59f5ebd7f19]) (by decide +kernel))
  have e7:13 = fY.length:=by decide +kernel
  have f8:=S df (nx:=kH) q7 e7 rfl
  have q8:L cl 8 jj:=(f8 jj (U 256 64 [0x80808081b231bca08080808c02323c808080808bf1b1bc7c32323c608080808c21b1bc5c1bec9c4]) (by decide +kernel))
  exact aq gY q8 (by decide +kernel)
def dg:=0x4262c2e2feeafeea
def ef:List Nat:=[0,1,2,3,4,5]
def jn:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,2,10),(4,39,55),(5,3,35)]
theorem g2:Bp dg ef jn:=by decide +kernel
def jq:List an:=[(0xffff0000ffff0000,9,[0,1,2,3,5],false)]
def g3:List an:=jq
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem g4:O ef dg g3 :=
  (show O ef dg jq from be (bc (m:=0xa18642) gY kB (by decide +kernel)) (cA))
def jm:=(IC 16 (BC (JC 16 16 0x8218118016316216116014314214114012312212112010)) (IC 16 (BC (JC 16 16 0x6a1691681871861851841671661651641471461451441831)) (BC (JC 16 9 0x8f18e18d18c18b18a18918816b1))))
def kJ:=ao g3 jm
def jo:Tabs:=((Index.flatten jm).map (ba true g3),[],[],[1,3,6,10,12,19,22,26,28,39,41,47,53,54,57,62],[0,2,4,8,18,20,24,35,36,42,43,44,45,55,61,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jD:aV true ef dg jo :=
  aO (aE g4 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem h9:Cf ef dg jn jo 41 16 16 kJ:=aj g2 jD (ag _ _) (by decide +kernel)
def lJ:cv:=K 83 0x7f264e4c9e264f264e4c8 64 682 [0x49140f38d30b289207185103081a689e69648e28607de75c6da6585d65544c0]
def jp:=F Wd 95 ((U 128 73 [0x2f5db941ead]).take 6)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kI:Lo ef dg 10:=by
  have f9:=S h9 (nx:=B []) (nl:=0) (Z dg 8) rfl rfl
  have q9:L dg 9 jp:=(f9 jp (Y lJ 41 64 [0x200acbcd308c3f5d02d375565179640a49c51841fefef9fdebc09e3fbb7ae5f3a78e1fdbb]) (by decide +kernel))
  exact aq g2 q9 (by decide +kernel)

def raw:Nat:=13663144039293452565
def wit:Circuit:=⟨[⟨.or,[2,1]⟩,⟨.and,[6,3]⟩,⟨.or,[7,1]⟩,⟨.and,[2,1]⟩,⟨.not,[9]⟩,⟨.and,[4,0]⟩,⟨.or,[7,0]⟩,⟨.or,[11,10]⟩,⟨.and,[8,5]⟩,⟨.not,[12]⟩,⟨.or,[15,14]⟩,⟨.and,[16,13]⟩],17⟩
theorem legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (iL raw) 12 :=
  ⟨wit,legal,by decide,fh legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (iL raw) t):12 ≤ t:=by
  by_contra! hlt
  exact dt (T:=raw) (Tp:=dg) (V:=12) (p0:=0) (p1:=1) (p2:=35) (p3:=39)
    (by decide +kernel) (by decide +kernel) g2 kI h hlt
end PEqualNP.Outside.V_meta_129033__k12

theorem PEqualNP.Outside.V_meta_129033__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13663144039293452565 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13663144039293452565 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129033__k12.upper, PEqualNP.Outside.V_meta_129033__k12.lower⟩
