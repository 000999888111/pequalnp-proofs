import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_129017__k12
open PEqualNP.CircuitLowerBounds
abbrev aG:=BitVec 64
abbrev aQ:=Fin 64
def zero:aG:=0
def dh:aG:=BitVec.allOnes 64
def ft (a:aG):aG := ~~~a
def bx (d:Nat) (a b:aG):aG :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def aF (a:aG):Prop:=a ≠ zero ∧ a ≠ dh
def aH (u:Bool) (d:Nat):Prop:=d < 2 ∨ (u = true ∧ d < 4)
def dm (d:Nat):Nat:=if d = 2 then 3 else if d = 3 then 2 else d
theorem aI {u d} (h:aH u d):d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3):=by
  rcases h with h | ⟨h,j⟩
  · omega
  · have:d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3:=by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem eW {u d} (h:aH u d) (a b:aG):bx d a b = bx (dm d) b a:=by
  rcases aI h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp only [bx,dm,Nat.reduceEqDiff,ite_false,ite_true,BitVec.and_comm,BitVec.or_comm]
theorem gx {u d} (h:aH u d):aH u (dm d) ∧ dm (dm d) = d:=by
  rcases aI h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨Or.inl (by decide),rfl⟩
  · exact ⟨Or.inl (by decide),rfl⟩
  · refine ⟨Or.inr ⟨hu,by decide⟩,rfl⟩
  · refine ⟨Or.inr ⟨hu,by decide⟩,rfl⟩
def Live (u:Bool) (ay:aG):Nat → Finset aG → Prop
  | 0,S=>S = {ay} ∧ aF ay
  | k + 1,S => ∃ (U:Finset aG) (a b:aG) (d:Nat),aH u d ∧ S = insert a (insert b U) ∧
      aF a ∧ aF b ∧ a ≠ b ∧
      bx d a b ∉ insert a (insert b U) ∧ Live u ay k (insert (bx d a b) U)
theorem Live.stop {u} {ay:aG} (hp:aF ay):Live u ay 0 {ay}:=⟨rfl,hp⟩
theorem Live.binary {u} {ay:aG} {k:Nat} {U:Finset aG} {a b:aG} {d:Nat} (hd:aH u d)
    (ha:aF a) (hb:aF b) (hab:a ≠ b)
    (hfresh:bx d a b ∉ insert a (insert b U)) (tail:Live u ay k (insert (bx d a b) U)) :
    Live u ay (k + 1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {ay:aG} {be : ∀ (k:Nat) (S:Finset aG),Live u ay k S → Prop}
    (stop : ∀ (hp:aF ay),be 0 {ay} (Live.stop hp))
    (binary : ∀ {k:Nat} {U:Finset aG} {a b:aG} {d:Nat} (hd:aH u d)
      (ha:aF a) (hb:aF b) (hab:a ≠ b)
      (hfresh:bx d a b ∉ insert a (insert b U)) (tail:Live u ay k (insert (bx d a b) U)),
      be k (insert (bx d a b) U) tail →
      be (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k:Nat} {S:Finset aG} (h:Live u ay k S):be k S h:=by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩:=h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩:=h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma dv {u ay k S} (h:Live u ay k S) : ∀ a ∈ S,aF a:=by
  induction h using Live.ind with
  | stop hp=>exact fun a ha=>(Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h=>ih a (Finset.mem_insert_of_mem h)⟩
private lemma gC {u ay k S} (h:Live u ay k S):S.card ≤ k + 1:=by
  induction h using Live.ind with
  | stop hp=>simp only [Finset.card_singleton,Nat.zero_add,Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu:bx d a b ∉ U:=fun hm=>hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1:=Finset.card_insert_le (a:=a) (s:=insert b U)
    have h2:=Finset.card_insert_le (a:=b) (s:=U)
    omega
def bit (i:aQ) (a:aG):Bool:=a.getLsbD i.val
private lemma aZ (i):bit i zero = false:=by simp only [bit,zero];exact Nat.zero_testBit _
private lemma bn (i):bit i dh = true:=by simp only [bit,dh,BitVec.getLsbD_allOnes,i.isLt,decide_true]
private lemma cm (i) (a:aG):bit i (ft a) = !(bit i a):=by simp only [bit,ft,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
private lemma bV (i d) (a b:aG):bit i (bx d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b):=by
  unfold bx
  split_ifs <;> simp only [bit,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
theorem aX {a b:aG} (h : ∀ i,bit i a = bit i b):a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj=>h ⟨j,hj⟩
def cr (u:Bool) (a:aG):aG:=if u && bit 0 a then ft a else a
theorem gI (a:aG):cr false a = a:=rfl
theorem i3 (a:aG):bit 0 (cr true a) = false:=by
  cases h:bit 0 a <;> simp only [cr,h,Bool.and_false,Bool.and_true,Bool.false_eq_true,ite_false,ite_true,cm,Bool.not_true]
theorem fL {u} {a:aG} (h:bit 0 a = false):cr u a = a:=by simp only [cr,h,Bool.and_false,Bool.false_eq_true,ite_false]
theorem ik (a:aG):ft (ft a) = a:=by simp only [ft,BitVec.not_not]
theorem gm (a:aG):cr true (ft a) = cr true a:=by
  cases h:bit 0 a <;> simp only [cr,cm,h,Bool.not_false,Bool.not_true,Bool.and_true,Bool.and_false,Bool.false_eq_true,ite_true,ite_false,ik]
theorem fN {a:aG} (h:aF (ft a)):aF a:=by
  refine ⟨?_,?_⟩
  · rintro rfl;exact h.2 (by decide)
  · rintro rfl;exact h.1 (by decide)
theorem fO {u} {a:aG} (h:aF (cr u a)):aF a:=by
  unfold cr at h
  split at h
  · exact fN h
  · exact h
def bR (d:Bool) (a b:aG):=if d then a ||| b else a &&& b
theorem bO (i) (d:Bool) (a b:aG):bit i (bR d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b):=by cases d <;> [simp only [bR,bit,Bool.false_eq_true,ite_false,BitVec.getLsbD_and];simp only [bR,bit,ite_true,BitVec.getLsbD_or]]
theorem gJ (d:Bool) (a b:aG) :
    ∃ e,e < 4 ∧ cr true (bR d a b) = bx e (cr true a) (cr true b):=by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply aX
    intro i
    cases d <;> cases ha:bit 0 a <;> cases hb:bit 0 b <;>
      simp only [cr,bO,ha,hb,bV,cm,Bool.and_true,Bool.and_false,
        Bool.or_false,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w:List aG) (g:Gate):aG :=
  let xs:=g.inputs.map (fun i=>w.getD i zero)
  match g.op with
  | .and=>xs.foldr (bR false) dh
  | .or=>xs.foldr (bR true) zero
  | .not=>ft (xs.headD zero)
  | _=>zero
def bL:List Gate → List aG → List aG
  | [],w=>w
  | g :: gs,w=>bL gs (w ++ [gv w g])
def aP (w:List aG) (v:aG):Prop:=v ∈ w ∨ ¬aF v
def cH (u:Bool) (w:List aG) (v:aG):Prop:=aP w (cr u v)
private lemma eX (a:aG) :
    bx 0 a dh = a ∧ bx 1 a zero = a ∧
    bx 0 a zero = zero ∧ bx 1 a dh = dh ∧
    bx 0 a a = a ∧ bx 1 a a = a ∧ bx 2 a a = zero ∧ bx 3 a a = zero ∧ bx 2 a zero = a ∧
    bx 3 zero a = a ∧ bx 2 zero a = zero ∧ bx 3 a zero = zero ∧ bx 0 zero a = zero ∧ bx 1 zero a = a ∧
    bx 0 dh a = a ∧ bx 1 dh a = dh:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply aX <;> intro i <;>
    simp only [bV,aZ,bn,Nat.reduceEqDiff,ite_false,ite_true,
      Bool.and_true,Bool.or_false,Bool.and_false,Bool.or_true,Bool.false_and,Bool.false_or,
      Bool.true_and,Bool.true_or,Bool.and_self,Bool.or_self,Bool.not_true,Bool.not_false,Bool.and_not_self,Bool.not_and_self]
private lemma ij:ft zero = dh ∧ ft dh = zero:=by decide
private lemma cN {w:List aG} {a:aG} (h:aP w a) :
    a = zero ∨ a = dh ∨ a ∈ w ∧ aF a:=by
  by_cases hz:a = zero
  · exact Or.inl hz
  by_cases ho:a = dh
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x=>x ⟨hz,ho⟩),hz,ho⟩)
def cG (u:Bool) (w:List aG) (z:aG):Prop :=
  ∃ d a b,aH u d ∧ a ∈ w ∧ b ∈ w ∧ aF a ∧ aF b ∧ a ≠ b ∧ z = bx d a b
private lemma fU {u w a b} (d:Nat) (hd:aH u d) (ha:aP w a) (hb:aP w b)
    (no:u = true → a ≠ dh ∧ b ≠ dh) :
    aP w (bx d a b) ∨ cG u w (bx d a b):=by
  have rz:aP w zero:=Or.inr (fun h=>h.1 rfl)
  have ro:aP w dh:=Or.inr (fun h=>h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩:=eX a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩:=eX b
  by_cases he:a = b
  · subst b
    left
    rcases aI hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases cN ha with rfl | rfl | ⟨ham,hap⟩
  · left
    rcases aI hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases aI hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases cN hb with rfl | rfl | ⟨hbm,hbp⟩
  · left
    rcases aI hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases aI hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d,a,b,hd,ham,hbm,hap,hbp,he,rfl⟩
theorem dB (a:aG):cr true a ≠ dh:=by
  intro h
  have:=i3 a
  rw [h,bn] at this
  exact Bool.noConfusion this
theorem ej {u w a b} (d:Bool) (ha:cH u w a) (hb:cH u w b) :
    cH u w (bR d a b) ∨ cG u w (cr u (bR d a b)):=by
  cases u
  · have e:bR d a b = bx (if d then 1 else 0) a b:=by cases d <;> rfl
    have h:=fU (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h=>Bool.noConfusion h)
    unfold cH
    simp only [gI] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩:=gJ d a b
    unfold cH
    rw [eq]
    exact fU e (Or.inr ⟨rfl,he⟩) ha hb (fun _=>⟨dB a,dB b⟩)
theorem bS {u w} {v:aG} (h:v = zero ∨ v = dh):cH u w v:=by
  refine Or.inr fun hp => ?_
  have:=fO hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma cY {u} (w:List aG) (i:Nat):cH u (w.map (cr u)) (w.getD i zero):=by
  simp only [List.getD_eq_getElem?_getD]
  cases h:w[i]? with
  | none=>exact bS (Or.inl rfl)
  | some a=>exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem io {w a} (h:cH true w a):cH true w (ft a):=by
  unfold cH
  rwa [gm]
def aT (g:Gate):Bool:=match g.op with
  | .not=>true
  | _=>false
private lemma gU (u:Bool) (w:List aG) (g:Gate)
    (h:g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono:u = false → aT g = false) :
    cH u (w.map (cr u)) (gv w g) ∨ (aT g = false ∧ cG u (w.map (cr u)) (cr u (gv w g))):=by
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩:=h
  have prim (d:Bool):cH u (w.map (cr u)) ((l.map (fun i=>w.getD i zero)).foldr (bR d) (if d then zero else dh)) ∨
      cG u (w.map (cr u)) (cr u ((l.map (fun i=>w.getD i zero)).foldr (bR d) (if d then zero else dh))):=by
    have unit (v:aG):bR d v (if d then zero else dh) = v:=by
      apply aX
      intro i
      cases d <;> [simp only [ite_false,Bool.false_eq_true,bO,bn,Bool.and_true];simp only [ite_true,bO,aZ,Bool.or_false]]
    cases l with
    | nil=>exact Or.inl (bS (by cases d <;> [exact Or.inr rfl;exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (cY w i)
      | cons j l =>
        cases l with
        | cons a l=>simp only [List.length_cons] at hl;omega
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact ej d (cY w i) (cY w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h=>⟨rfl,h⟩)
  · exact (prim true).imp id (fun h=>⟨rfl,h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil=>exact bS (Or.inr (by simp only [gv,List.map_nil,List.headD_nil,ij]))
    | cons i l=>exact io (cY w i)
private lemma ek {u ay} {w:List aG} {z:aG} {k S c} (h:Live u ay k S)
    (hz:aP w z ∨ (c = 1 ∧ cG u w z)) (sub : ∀ a ∈ S,a ∈ w ++ [z]) :
    ∃ k' S',k' ≤ k + c ∧ Live u ay k' S' ∧ ∀ a ∈ S',a ∈ w:=by
  by_cases hm:z ∈ S
  · by_cases hw:z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu:a ∈ w ∨ a = z:=List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp:=dv h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U:=S.erase (bx d a b)
        have ht:Live u ay k (insert (bx d a b) U):=(Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U,v ∈ w:=by
          intro v hv
          obtain ⟨hne,hm⟩:=Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h=>hne (List.mem_singleton.mp h))
        have hf:bx d a b ∉ insert a (insert b U):=by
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
private lemma it {u ay} (gs:List Gate) (w:List aG)
    (legal : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono:u = false → ∀ g ∈ gs,aT g = false)
    (hp:aF ay) (hout:ay ∈ (bL gs w).map (cr u)) :
    ∃ k S,k ≤ gs.countP (fun g => !aT g) ∧ Live u ay k S ∧ ∀ a ∈ S,a ∈ w.map (cr u):=by
  induction gs generalizing w with
  | nil=>exact ⟨0,{ay},Nat.zero_le _,Live.stop hp,fun a ha=>by rw [Finset.mem_singleton.mp ha];exact hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩:=ih (w ++ [gv w g]) (fun a ha=>legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha=>mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep:=gU u w g (legal g (List.mem_cons_self ..)) (fun hu=>mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : aP (w.map (cr u)) (cr u (gv w g)) ∨
        ((if aT g then 0 else 1) = 1 ∧ cG u (w.map (cr u)) (cr u (gv w g))) :=
      rep.imp id (fun h=>⟨by simp only [h.1,Bool.false_eq_true,ite_false],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩:=ek ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn:aT g <;> simp only [hn,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] at hl ⊢ <;> omega
private lemma gP (i) (w:List aG) (j:Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero):=by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none=>exact (aZ _).symm
  | some a=>rfl
private lemma i7 (i) (g:Gate) (w:List aG)
    (hg:g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j=>(w.map (bit i)).getD j false):=by
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [gv,gP]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil=>exact bn _
    | cons a l ih =>
      change bit i (bR false _ _) = (_ && _)
      rw [bO];exact congrArg (fun x=>bit i (w.getD a zero) && x) ih
  · induction l with
    | nil=>exact aZ _
    | cons a l ih =>
      change bit i (bR true _ _) = (_ || _)
      rw [bO];exact congrArg (fun x=>bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (ft zero) = !false
      rw [cm,aZ]
    | cons a l=>exact cm _ _
private lemma ez (gs:List Gate) (i) (w:List aG)
    (hg : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) :
    (bL gs w).map (bit i) =
    gs.foldl (fun (l:List Bool) g=>l ++ [g.op.eval (g.inputs.map fun j=>l.getD j false)]) (w.map (bit i)):=by
  induction gs generalizing w with
  | nil=>rfl
  | cons g gs ih =>
    change (bL gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha=>hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,i7 i g w (hg g (List.mem_cons_self ..))]
abbrev aq (R:Type):=R → Bool
def eV {R} (a:aq R):aq R:=fun r => !(a r)
def aC {R} (isOr:Bool) (a b:aq R):aq R :=
  if isOr then fun r=>a r || b r else fun r=>a r && b r
def dl {R} (d:Nat) (a b:aq R):aq R :=
  if d = 0 then aC false a b else if d = 1 then aC true a b else
    if d = 2 then aC false a (eV b) else aC false (eV a) b
def ag {R} (a:aq R):Prop := ∃ b:Bool,a = fun _=>b
noncomputable def bK {R} (a:aq R):Nat:=by
  classical exact if ag a then 1 else 0
noncomputable def dI {R} (xs:List (aq R)):Nat:=(xs.map bK).sum
def A {R} (u:Bool) (i6:List (aq R)) (v:aq R):Prop :=
  v ∈ i6 ∨ ag v ∨ (u = true ∧ eV v ∈ i6)
def dZ {R} (u:Bool) (i6 xs:List (aq R)) := ∀ a ∈ xs,A u i6 a
def Reach {R} (u:Bool) (ac:List (aq R)):Nat → List (aq R) → Prop
  | 0,b=>b = ac
  | p + 1,c => ∃ (op:Bool) (O:List (aq R)) (a b:aq R),Reach u ac p O ∧ A u O a ∧
      A u O b ∧ c = aC op a b :: O
theorem Reach.start {R u} {ac:List (aq R)}:Reach u ac 0 ac:=rfl
theorem Reach.two {R u} {ac:List (aq R)} {p O a b} (op:Bool) (h:Reach u ac p O)
    (ha:A u O a) (hb:A u O b):Reach u ac (p + 1) (aC op a b :: O) :=
  ⟨op,O,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {ac:List (aq R)} {be : ∀ p O,Reach u ac p O → Prop}
    (start:be 0 ac Reach.start)
    (two : ∀ {p O a b} (op:Bool) (h:Reach u ac p O) (ha:A u O a)
      (hb:A u O b),be p O h →
      be (p + 1) (aC op a b :: O) (Reach.two op h ha hb))
    {p O} (h:Reach u ac p O):be p O h:=by
  induction p generalizing O with
  | zero=>obtain rfl:=h;exact start
  | succ p ih=>obtain ⟨op,O,a,b,h,ha,hb,rfl⟩:=h;exact two op h ha hb (ih h)
def aE {α:Type} (nq:Bool) (x:α) (xs:List α):=if nq then x :: xs else xs
def Run {R} (u:Bool) (bu:aq R):Nat → List (aq R) → Prop
  | 0,zs=>List.Perm [bu] zs
  | s + 1,zs => ∃ (op:Nat) (ka kb:Bool) (a b:aq R) (ad:List (aq R)),aH u op ∧ (a :: b :: ad).Perm zs ∧
      Run u bu s (dl op a b :: aE ka a (aE kb b ad))
theorem Run.stop {R u} {bu:aq R}:Run u bu 0 [bu]:=List.Perm.refl _
theorem Run.perm {R u} {bu:aq R} {s:Nat} {xs zs:List (aq R)} (p:xs.Perm zs)
    (h:Run u bu s xs):Run u bu s zs:=by
  cases s with
  | zero=>exact List.Perm.trans h p
  | succ s=>obtain ⟨op,ka,kb,a,b,ad,hd,q,h⟩:=h;exact ⟨op,ka,kb,a,b,ad,hd,q.trans p,h⟩
theorem Run.two {R u} {bu:aq R} {s:Nat} {a b:aq R} {ad:List (aq R)} (op:Nat) (hd:aH u op) (ka kb:Bool)
    (h:Run u bu s (dl op a b :: aE ka a (aE kb b ad))):Run u bu (s + 1) (a :: b :: ad) :=
  ⟨op,ka,kb,a,b,ad,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {bu:aq R} {be : ∀ s ws,Run u bu s ws → Prop}
    (stop:be 0 [bu] Run.stop)
    (perm : ∀ {s xs zs} (p:List.Perm xs zs) (h:Run u bu s xs),be s xs h → be s zs (Run.perm p h))
    (two : ∀ {s a b ad} (op:Nat) (hd:aH u op) (ka kb:Bool) (h:Run u bu s (dl op a b :: aE ka a (aE kb b ad))),
      be s _ h → be (s + 1) (a :: b :: ad) (Run.two op hd ka kb h))
    {s ws} (h:Run u bu s ws):be s ws h:=by
  induction s generalizing ws with
  | zero=>exact perm h Run.stop stop
  | succ s ih=>obtain ⟨op,ka,kb,a,b,ad,hd,p,h⟩:=h;exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem cj {R} (a:aq R) (xs):dI (a :: xs) = bK a + dI xs:=by simp only [dI,List.map_cons,List.sum_cons]
theorem d9 {R} (a:aq R) (xs) (k:Bool):dI xs ≤ dI (aE k a xs):=by
  cases k;exact Nat.le_refl _;exact Nat.le_add_left ..
theorem bM {R} {a:aq R} (h:ag a):ag (eV a):=by obtain ⟨v,rfl⟩:=h;exact ⟨!v,rfl⟩
theorem ch {R} (a:aq R):eV (eV a) = a:=by funext r;simp only [eV,Bool.not_not]
theorem eY {R} (a:aq R):bK (eV a) = bK a:=by
  have:ag (eV a) ↔ ag a:=⟨fun h=>ch a ▸ bM h,bM⟩
  by_cases h:ag a
  · simp only [bK,h,this.mpr h,ite_true]
  · simp only [bK,h,show ¬ag (eV a) from fun x=>h (this.mp x),ite_false]
theorem bw {R u} {O:List (aq R)} {a} (hu:u = true) (h:A u O a):A u O (eV a):=by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(ch a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (bM h))
  · exact Or.inl h
theorem d2 {R} {a b:aq R} (op) (h:ag a) (g:ag b):ag (aC op a b):=by
  obtain ⟨v,rfl⟩:=h;obtain ⟨w,rfl⟩:=g;cases op <;> exact ⟨_,rfl⟩
theorem d3 {R u} (op) {a b:aq R} {O}
    (h:ag a ∨ ag b) (ha:A u O a) (hb:A u O b):A u O (aC op a b):=by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false,by funext x;simp only [aC,Bool.false_eq_true,ite_false,Bool.false_and]⟩)
    · simpa only [aC,Bool.false_eq_true,ite_false,Bool.true_and] using hb
    · simpa only [aC,ite_true,Bool.false_or] using hb
    · exact Or.inr (Or.inl ⟨true,by funext x;simp only [aC,ite_true,Bool.true_or]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false,by funext x;simp only [aC,Bool.false_eq_true,ite_false,Bool.and_false]⟩)
    · simpa only [aC,Bool.false_eq_true,ite_false,Bool.and_true] using ha
    · simpa only [aC,ite_true,Bool.or_false] using ha
    · exact Or.inr (Or.inl ⟨true,by funext x;simp only [aC,ite_true,Bool.or_true]⟩)
theorem bj {R u} {O v} (w:aq R) (h:A u O v):A u (w :: O) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem fv {R u} (ac:List (aq R)) {p O a b} (op) (hp:Reach u ac p O)
    (ha:A u O a) (hb:A u O b) :
    ∃ q ap,Reach u ac q ap ∧ A u ap (aC op a b) ∧
      (∀ v,A u O v → A u ap v) ∧ q + bK a + bK b ≤ p + 1 + bK (aC op a b):=by
  classical
  by_cases c:ag a ∨ ag b
  · refine ⟨p,O,hp,d3 op c ha hb,fun _ h=>h,?_⟩
    by_cases ca:ag a <;> by_cases cb:ag b
    · simp only [bK,ca,cb,d2 op ca cb,ite_true];omega
    · simp only [bK,ca,cb,ite_true,ite_false];omega
    · simp only [bK,ca,cb,ite_true,ite_false];omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬ag a:=fun h=>c (Or.inl h)
    have cb : ¬ag b:=fun h=>c (Or.inr h)
    refine ⟨p + 1,_,Reach.two op hp ha hb,Or.inl (List.mem_cons_self ..),fun _ h=>bj _ h,?_⟩
    simp only [bK,ca,cb,ite_false];omega
theorem dP {R u} {O:List (aq R)} {d a b} (hd:aH u d) (ha:A u O a) (hb:A u O b) :
    ∃ op x y,dl d a b = aC op x y ∧ A u O x ∧ A u O y ∧ bK x = bK a ∧ bK y = bK b:=by
  rcases aI hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,eV b,rfl,ha,bw hu hb,rfl,eY b⟩
  · exact ⟨false,eV a,b,rfl,bw hu ha,hb,eY a,rfl⟩
theorem eZ {R u} (ac:List (aq R)) {p O a b} (d) (hd:aH u d) (hp:Reach u ac p O)
    (ha:A u O a) (hb:A u O b) :
    ∃ q ap,Reach u ac q ap ∧ A u ap (dl d a b) ∧
      (∀ v,A u O v → A u ap v) ∧ q + bK a + bK b ≤ p + 1 + bK (dl d a b):=by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩:=dP hd ha hb
  rw [e,← cx,← cy]
  exact fv ac op hp hx hy
theorem c7 {α:Type} {k:Bool} {x a:α} {xs} (h:x ∈ aE k a xs):x = a ∨ x ∈ xs:=by
  cases k;exact Or.inr h;exact List.mem_cons.mp h
theorem dt {R u} {bu:aq R} (nc : ¬ag bu) {s ws}
    (h:Run u bu s ws) (ac:List (aq R)) {p O}
    (hp:Reach u ac p O) (hs:dZ u O ws) :
    ∃ q ap,Reach u ac q ap ∧ A u ap bu ∧ q + dI ws ≤ p + s:=by
  classical
  induction h using Run.ind generalizing p O with
  | stop=>exact ⟨p,O,hp,hs _ (List.mem_cons_self ..),by simp only [dI,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,bK,nc,ite_false];omega⟩
  | perm eq _ ih =>
    have gV:dZ u O _:=fun v hv=>hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩:=ih hp gV
    exact ⟨q,W,hW,hv,by simpa only [dI,← (eq.map bK).sum_eq] using hl⟩
  | @two s a b ad op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩:=eZ ac op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht:dZ u T (dl op a b :: aE ka a (aE kb b ad)):=by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v;apply hs
        rcases c7 hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (c7 hh))
    obtain ⟨q,W,hW,hv,hl⟩:=ih hT ht
    have dG:=d9 a (aE kb b ad) ka
    have hlen' := d9 b ad kb
    rw [cj] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [cj,cj]
    omega
def ab (a:aG):aq aQ:=fun r=>bit r a
def bJ (f:aq aQ):aG:=(BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bh (f:aq aQ) (r:aQ):bit r (bJ f) = f r:=by
  simp only [bit,bJ,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn,r.isLt,dite_true,Option.getD_some]
theorem cf (v:aG):bJ (ab v) = v:=by
  apply BitVec.eq_of_getLsbD_eq;intro j hj;exact bh (ab v) ⟨j,hj⟩
theorem d5 (f:aq aQ):ab (bJ f) = f:=by funext r;exact bh f r
theorem i4 (a:aG):ab (ft a) = eV (ab a):=by funext r;exact cm _ _
theorem gn (d:Nat) (a b:aG):ab (bx d a b) = dl d (ab a) (ab b):=by
  funext r;simp only [ab,bV,dl];split_ifs <;> rfl
theorem fb {α β:Type} (f:α → β) (d:Bool) (a:α) (l:List α) :
    (aE d a l).map f = aE d (f a) (l.map f):=by cases d <;> rfl
theorem cD {α:Type} (k:Bool) (a:α) (l:List α)
    (hn:l.Nodup) (ha:a ∉ l):(aE k a l).Nodup:=by cases k;exact hn;exact List.nodup_cons.mpr ⟨ha,hn⟩
theorem cZ (k:Bool) (a:aG) (l:List aG) :
    (aE k a l).toFinset = if k then insert a l.toFinset else l.toFinset:=by cases k;rfl;exact List.toFinset_cons ..
private lemma bX (a b:aG) (U:Finset aG) :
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
theorem e9 {u} {T:aG} {k S} (h:Live u T k S) (v:List aG)
    (hv:v.Nodup) (eqv:v.toFinset = S):Run u (ab T) k (v.map ab):=by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq:[T].Perm v:=by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv;rw [eqv];ext x;simp only [List.mem_toFinset,List.mem_singleton,Finset.mem_singleton]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let ad:=((U.erase a).erase b).toList
    let ka:=decide (a ∈ U)
    let kb:=decide (b ∈ U)
    let mid:=aE kb b ad
    let tail:=aE ka a mid
    have er:ad.toFinset = (U.erase a).erase b:=Finset.toList_toFinset _
    have ar:a ∉ ad:=fun h=>Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br:b ∉ ad:=fun h=>Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
    have hr:ad.Nodup:=Finset.nodup_toList _
    have bm:=cD kb b ad hr br
    have am:a ∉ mid:=by
      cases h:kb
      · dsimp only [mid,aE];rw [h];exact ar
      · dsimp only [mid,aE];rw [h];intro hm;exact (List.mem_cons.mp hm).elim hab ar
    have nd:=cD ka a mid bm am
    have ht:tail.toFinset = U:=by
      change (aE ka a (aE kb b ad)).toFinset = U
      rw [cZ,cZ,er]
      exact bX a b U
    have hf:bx d a b ∉ tail:=fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress:=ih (bx d a b :: tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by rw [List.toFinset_cons,ht])
    change Run _ _ _ ((bx d a b :: aE ka a (aE kb b ad)).map ab) at progress
    rw [List.map_cons,fb,fb,gn] at progress
    have perm:(a :: b :: ad).Perm v:=by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm=>(List.mem_cons.mp hm).elim hab ar,List.nodup_cons.mpr ⟨br,hr⟩⟩) hv
      rw [List.toFinset_cons,List.toFinset_cons,er,eqv]
      ext j
      simp only [Finset.mem_insert,Finset.mem_erase]
      exact ⟨fun h=>h.elim (fun ha' => Or.inl ha') (fun h=>h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h=>Or.inr (Or.inr h.2.2))),
             fun h=>h.elim (fun ha' => Or.inl ha') (fun h=>h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj=>if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb',ha',hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem gL (f:aq aQ):bJ (eV f) = ft (bJ f):=by
  rw [← cf (ft (bJ f)),i4,d5]
theorem fq (d:Bool) (f g:aq aQ):bJ (aC d f g) = bR d (bJ f) (bJ g):=by
  apply aX;intro r;rw [bh,bO,bh,bh];cases d <;> rfl
theorem cc {u} {O:List (aq aQ)} {a} (h:A u O a) :
    cH u ((O.map bJ).map (cr u)) (bJ a):=by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply bS
    cases b
    · exact Or.inl (aX fun i=>(bh _ i).trans (aZ i).symm)
    · exact Or.inr (aX fun i=>(bh _ i).trans (bn i).symm)
  · have:=gL a
    refine Or.inl ?_
    rw [← gm,← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem dX {u} {ac:List (aq aQ)} {p O}
    (h:Reach u ac p O) {T k S} (run:Live u T k S)
    (sub : ∀ a ∈ S,a ∈ (O.map bJ).map (cr u)) :
    ∃ l V,l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V,a ∈ (ac.map bJ).map (cr u):=by
  induction h using Reach.ind generalizing k S with
  | start=>exact ⟨k,S,by omega,run,sub⟩
  | @two p O a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,fq] at sub
    have rep:=ej d (cc ha) (cc hb)
    obtain ⟨k',S',hk,run',sub'⟩:=ek (c:=1) run (rep.imp id (fun h=>⟨rfl,h⟩))
      (fun a hm=>(List.mem_cons.mp (sub a hm)).elim (fun e=>List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l,V,hl,hr,hs⟩:=ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def aV (a:aG):Bool := !(bit 0 a)
theorem gl {u} {w:List aG} (h:w.all aV = true):w.map (cr u) = w:=by
  have e:w.map (cr u) = w.map id:=by
    apply List.map_congr_left
    intro a ha
    exact fL (by have hw:=List.all_eq_true.mp h a ha;simp only [aV,Bool.not_eq_true'] at hw;exact hw)
  rw [e,List.map_id]
theorem fP {u} {ac:List aG} {p O T} (hp:aF T) (nT:aV T = true) (nR:ac.all aV = true)
    (h:Reach u (ac.map ab) p O) (hit:A u O (ab T)) :
    ∃ k S,k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S,a ∈ ac:=by
  have hm:=cc hit
  rw [cf] at hm
  unfold cH at hm
  rw [fL (by simp only [aV,Bool.not_eq_true'] at nT;exact nT)] at hm
  have mem:=hm.resolve_right (fun hn=>hn hp)
  obtain ⟨l,V,hl,hr,hs⟩:=dX h (Live.stop hp) (fun a ha=>by rw [Finset.mem_singleton.mp ha];exact mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e:(ac.map ab).map bJ = ac:=by simp only [List.map_map,Function.comp_def,cf,List.map_id']
  rw [e,gl nR] at hs
  exact hs
theorem bI {u T k S} (h:Live u T k S) {r s:aQ}
    (diff:bit r T ≠ bit s T) : ∃ a ∈ S,bit r a ≠ bit s a:=by
  induction h using Live.ind with
  | stop hp=>exact ⟨_,Finset.mem_singleton_self _,diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩:=ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq:bit r a = bit s a
      · refine ⟨b,Finset.mem_insert_of_mem (Finset.mem_insert_self ..),?_⟩
        intro beq
        exact hd (by rw [bV,bV,aeq,beq])
      · exact ⟨a,Finset.mem_insert_self ..,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩
theorem df {u T k S} (h:Live u T k S) (ac:List aG) (a:aG)
    (sub : ∀ v ∈ S,v ∈ ac) (r s:aQ) (diff:bit r T ≠ bit s T)
    (isolated : ∀ v ∈ ac,v ≠ a → bit r v = bit s v):a ∈ S:=by
  obtain ⟨v,hv,hd⟩:=bI h diff
  by_cases veq:v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem cJ {u T k S} (h:Live u T k S) (none:u = false) {r s:aQ}
    (pos:bit r T = true) (negRow:bit s T = false) : ∃ a ∈ S,bit r a = true ∧ bit s a = false:=by
  induction h using Live.ind with
  | stop hp=>exact ⟨_,Finset.mem_singleton_self _,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩:=ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bV] at hp hn
      subst none
      rcases aI hd with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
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
def jh (u:Bool) (ac:List aG) (T:aG) (L:Nat):Prop :=
  ∀ p O,Reach u (ac.map ab) p O → A u O (ab T) → L ≤ p
def ae (u:Bool) (T:aG) (cap:Nat) (S:Finset aG):Prop := ∀ k,k ≤ cap → ¬Live u T k S
def di (T:aG) (ac:List aG) (a:aG):Prop :=
  ∃ r s:aQ,bit r T ≠ bit s T ∧ ∀ v ∈ ac,v ≠ a → bit r v = bit s v
theorem dn {u ac T L} (hp:aF T) (nT:aV T = true) (nR:ac.all aV = true)
    (essential : ∀ a ∈ ac,di T ac a)
    (noRun:ae u T L ac.toFinset):jh u ac T (L + 1):=by
  intro p O h ha
  obtain ⟨k,S,hk,run,hs⟩:=fP hp nT nR h ha
  have he:ac.toFinset = S:=by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩:=essential _ hm
    exact df run ac a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem bQ {v:aG} (hv:aF v) : ¬ag (ab v):=by
  rintro ⟨b,h⟩
  have hr:cH false [] v:=by
    apply bS
    cases b
    · exact Or.inl (aX fun i=>(congrFun h i).trans (aZ i).symm)
    · exact Or.inr (aX fun i=>(congrFun h i).trans (bn i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a:Nat):aG:=BitVec.ofNat 64 a
def bz:Nat:=18446744073709551615
def eS (w p:Nat):Bool:=Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem fT (w p:Nat):eS w p = w.testBit p:=by
  unfold eS
  rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
def eT (w m:Nat):Bool := !(Nat.beq (Nat.land w m) 0)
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
theorem au (r:aQ) (a:Nat):bit r (W a) = a.testBit r.val:=by
  unfold bit W;rw [BitVec.getLsbD_ofNat];simp only [r.isLt,decide_true,Bool.true_and]
theorem az (a b i:Nat):(Nat.land a b).testBit i = (a.testBit i && b.testBit i):=Nat.testBit_and ..
theorem bA (a b i:Nat):(Nat.lor a b).testBit i = (a.testBit i || b.testBit i):=Nat.testBit_or ..
theorem cA (a b i:Nat):(Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i):=Nat.testBit_xor ..
theorem i0 {a b:Nat} (h:a ≠ b):Nat.beq a b = false:=by
  cases e:Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem bZ (w p:Nat):eT w (Nat.pow 2 p) = w.testBit p:=by
  unfold eT
  cases hw:w.testBit p
  · have hz:Nat.land w (Nat.pow 2 p) = 0:=Nat.eq_of_testBit_eq fun i=>by
      rw [az,show Nat.pow 2 p = 2 ^ p from rfl,Nat.testBit_two_pow,Nat.zero_testBit]
      by_cases hi:p = i
      · subst hi;rw [hw];rfl
      · simp only [hi,decide_false,Bool.and_false]
    rw [hz];rfl
  · have hnz:Nat.land w (Nat.pow 2 p) ≠ 0:=by
      intro hz
      have htb:=congrArg (fun z=>z.testBit p) hz
      rw [az,show Nat.pow 2 p = 2 ^ p from rfl,Nat.testBit_two_pow,decide_eq_true rfl,Bool.and_true,hw,Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [i0 hnz];rfl
theorem gN (o a b:Nat):W (nb o a b) = bx o (W a) (W b):=by
  apply aX;intro r;rw [bV,au,au,au]
  by_cases h0:o = 0
  · subst h0;exact az a b _
  by_cases h1:o = 1
  · subst h1;exact bA a b _
  by_cases h2:o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [cA,az];cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb;rw [i0 h0,i0 h1,i0 h2];simp only [Bool.cond_false,h0,h1,h2,ite_false]
    rw [cA,az];cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem gQ (u:Bool) (o:Nat) (h:(u || Nat.blt o 2) = true) : ∃ e,aH u e ∧ ∀ a b,bx o a b = bx e a b:=by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _=>rfl⟩;simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h:o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _=>rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0:o ≠ 0:=by omega
      have h1:o ≠ 1:=by omega
      have h2:o ≠ 2:=by omega
      simp only [bx,h0,h1,h2,Nat.reduceEqDiff,ite_false]
theorem kh:W bz = dh:=by
  apply aX;intro r;rw [au,bn];revert r;decide +kernel
theorem ji {a b:Nat} (ha:a < 2 ^ 64) (hb:b < 2 ^ 64) (h:W a = W b):a = b:=by
  have:=congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def bf (R:List Nat):List aG:=R.map fun i=>W (xN i)
def gr (u:Bool) (R:List Nat) (T L:Nat):Prop:=jh u (bf R) (W T) L
def bk (T:Nat) (R:List Nat) (E:List (Nat × Nat × Nat)):Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (bf R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e=>decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i=>i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev kV (T:Nat) (R:List Nat):Prop :=
  T < 2 ^ 64 ∧ aV (W T) = true ∧ (bf R).Nodup ∧ (bf R).all aV = true ∧
  (∀ a ∈ bf R,di (W T) (bf R) a) ∧ aF (W T)
theorem bN {T R E} (h:bk T R E = true):kV T R:=by
  simp only [bk,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩:=h
  have ess : ∀ a ∈ bf R,di (W T) (bf R) a:=by
    intro a ha
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e,hem,rfl⟩:=List.mem_map.mp hi
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩:=he e hem
    refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,?_,?_⟩
    · rw [au,au];intro eq;simp only [eq,bne_self_eq_false,Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hv
      rw [au,au]
      have:=h4 j hj
      simp only [Bool.or_eq_true,beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT,?_,nd,?_,ess,?_⟩
  · have:bit 0 (W T) = false:=(au 0 T).trans h0;simp only [aV,this,Bool.not_false]
  · rw [List.all_eq_true];intro a ha;obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    have:bit 0 (W (xN i)) = false:=(au 0 _).trans (by have hp:=pr i hi;cases he:(xN i).testBit 0;exact he;rw [he] at hp;exact Bool.noConfusion hp)
    simp only [aV,this,Bool.not_false]
  · cases R with
    | nil=>exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r,s,hd,_⟩:=ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh;rw [hh,aZ,aZ] at hd;exact hd rfl
      · intro hh;rw [hh,bn,bn] at hd;exact hd rfl
theorem kZ {u T R E K} (hB:bk T R E = true) (h:ae u (W T) K (bf R).toFinset) :
    gr u R T (K + 1):=by
  have b:=bN hB
  exact dn b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem eo : ∀ (i:Fin 6) (q:Fin 64),(xN i.val).testBit q.val = q.val.testBit i.val:=by
  intro i;fin_cases i <;> decide +kernel
def ba (ws:List aG) (a b:aG) (d:Nat) (ka kb:Bool):List aG :=
  bx d a b :: aE ka a (aE kb b ((ws.erase a).erase b))
theorem d7 {l:List aG} (h:l.Nodup) (a:aG):(l.erase a).toFinset = l.toFinset.erase a:=by
  ext x;simp only [List.mem_toFinset,h.mem_erase_iff,Finset.mem_erase]
theorem gw {u} {T:aG} {cap:Nat} {ws:List aG} (hn:ws.Nodup) (out:T ∉ ws)
    (twoStep : ∀ a ∈ ws,∀ b ∈ ws,∀ d,aH u d → ∀ ka kb,a ≠ b → bx d a b ∉ ws →
      aF (bx d a b) → (ba ws a b d ka kb).length ≤ cap →
      ae u T (cap - 1) (ba ws a b d ka kb).toFinset) :
    ae u T cap ws.toFinset:=by
  classical
  intro k hk h
  generalize he:ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp=>exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am:a ∈ ws:=List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm:b ∈ ws:=List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh:bx d a b ∉ ws:=fun h=>hf (he ▸ List.mem_toFinset.mpr h)
    have hz:=dv tail _ (Finset.mem_insert_self _ _)
    let ka:=decide (a ∈ U)
    let kb:=decide (b ∈ U)
    let ad:=(ws.erase a).erase b
    have er:ad.toFinset = (ws.toFinset.erase a).erase b:=by
      rw [show ad = (ws.erase a).erase b by rfl,d7 (hn.erase _) b,d7 hn a]
    have her:((insert a (insert b U)).erase a).erase b = (U.erase a).erase b:=by
      ext j;simp only [Finset.mem_erase,Finset.mem_insert]
      exact ⟨fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,hj.elim (fun h=>absurd h haj) (fun h=>h.elim (fun h=>absurd h hbj) id)⟩,
             fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,Or.inr (Or.inr hj)⟩⟩
    have ke:(aE ka a (aE kb b ad)).toFinset = U:=by
      rw [cZ,cZ,er,he,her]
      exact bX a b U
    have rn:ad.Nodup:=(hn.erase _).erase _
    have ar:a ∉ ad:=fun h=>(hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br:b ∉ ad:=(hn.erase a).not_mem_erase
    have nk:=cD kb b ad rn br
    have ax:a ∉ aE kb b ad:=by cases hkb:kb;exact ar;simp only [aE,ite_true,List.mem_cons,not_or];exact ⟨hab,ar⟩
    have nd:(ba ws a b d ka kb).Nodup:=by
      refine List.nodup_cons.mpr ⟨?_,cD ka a _ nk ax⟩
      intro h;exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq:(ba ws a b d ka kb).toFinset = insert (bx d a b) U:=by
      change (bx d a b :: aE ka a (aE kb b ad)).toFinset = _;rw [List.toFinset_cons,ke]
    have sc:=gC tail
    have len:(ba ws a b d ka kb).length ≤ cap:=by rw [← List.toFinset_card_of_nodup nd,eq];omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def eO (u:Bool) (o:Nat):Bool:=u || Nat.blt o 2
def bl (b:Bool):Nat:=bif b then 1 else 0
def bC (ad:List Nat) (a b z:Nat) (ka kb:Bool):List aG:=W z :: aE ka (W a) (aE kb (W b) (ad.map W))
def mem1 (z:Nat) (l:List Nat):Bool:=l.any fun x=>Nat.beq x z
def bd (ad:List Nat) (a b z:Nat) (ka kb:Bool):List Nat :=
  z :: (bif ka then a :: (bif kb then b :: ad else ad) else bif kb then b :: ad else ad)
theorem dR (ad:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((bd ad a b z ka kb).map W).toFinset = (bC ad a b z ka kb).toFinset:=by
  ext v;cases ka <;> cases kb <;> simp only [bd,bC,aE,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,List.mem_map]
theorem fA (ad:List Nat) (a b z:Nat) (ka kb:Bool) :
    (bd ad a b z ka kb).length = (bC ad a b z ka kb).length:=by
  cases ka <;> cases kb <;> simp only [bd,bC,aE,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.length_cons,List.length_map]
theorem fB {ad:List Nat} {a b z x:Nat} {ka kb:Bool} (hx:x ∈ bd ad a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ ad:=by
  cases ka <;> cases kb <;> simp only [bd,Bool.cond_false,Bool.cond_true,List.mem_cons] at hx
  · exact hx.elim (fun h=>Or.inl h) (fun h=>Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h)))))
theorem gB {ad:List Nat} {a b z:Nat} {ka kb:Bool} (nk:(bC ad a b z ka kb).Nodup) :
    ((bd ad a b z ka kb).map W).Nodup:=by
  apply List.dedup_eq_self.mp;apply (List.dedup_sublist _).eq_of_length
  have c1:((bd ad a b z ka kb).map W).toFinset.card = (bC ad a b z ka kb).length:=by
    rw [dR,List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1;rw [c1,List.length_map,fA]
def mE:List α → Nat → Option α
  | [],_=>none
  | x :: _,0=>some x
  | _ :: xs,n + 1=>mE xs n
theorem eN : ∀ {l:List α} {n:Nat} {x:α},mE l n = some x → x ∈ l
  | [],_,_,h=>by cases h
  | _ :: _,0,_,h=>by cases h;exact List.mem_cons_self ..
  | _ :: _,_ + 1,_,h=>List.mem_cons_of_mem _ (eN h)
def ki:List Nat → Bool
  | []=>true
  | [x]=>Nat.blt x (2 ^ 64)
  | x :: y :: l=>Nat.blt x y && ki (y :: l)
theorem gO {l:List Nat} (h:ki l = true):l.Pairwise (· < ·) ∧ ∀ x ∈ l,x < 2 ^ 64:=by
  induction l with
  | nil=>exact ⟨List.Pairwise.nil,fun _ h=>by cases h⟩
  | cons x l ih =>
    cases l with
    | nil=>simp only [ki,Nat.blt_eq] at h;exact ⟨List.pairwise_singleton _ _,fun v hv=>by rw [List.mem_singleton.mp hv];exact h⟩
    | cons y l =>
      simp only [ki,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩:=ih h.2
      have hy:=List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_,i1⟩,fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
theorem gt {l:List Nat} (h:ki l = true):l.Nodup ∧ (l.map W).Nodup:=by
  obtain ⟨h1,h2⟩:=gO h
  have nd:l.Nodup:=h1.imp (fun h=>Nat.ne_of_lt h)
  refine ⟨nd,nd.map_on fun x hx y hy e=>ji (h2 x hx) (h2 y hy) e⟩
def dj (u:Bool) (T k:Nat) (Ws:List (List Nat)):Prop :=
  ∀ s ∈ Ws,ae u (W T) k (s.map W).toFinset
theorem fu (u T k):dj u T k []:=fun _ h=>by cases h
private lemma bi {z:Nat} {s:List Nat} (hnot0:W z ≠ zero) (hnot1:W z ≠ dh) (hfresh:W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z bz || mem1 z s) = false:=by
  cases h:Nat.beq z 0 || Nat.beq z bz || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0];rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf];exact kh))
    · obtain ⟨y,hy,e⟩:=List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e];exact List.mem_map_of_mem hy))
theorem aj {u R T E K W'} (hB:bk T R E = true) (hI:dj u T K W')
    (h:W'.contains (R.map xN) = true):gr u R T (K + 1):=by
  apply kZ hB
  simp only [List.contains_eq_mem,decide_eq_true_eq] at h
  have:=hI (R.map xN) h
  simpa only [bf,List.map_map,Function.comp_def] using this
def X {R S:Type} (rows:S → R) (a:aq R):aq S:=fun r=>a (rows r)
theorem d6 {R S:Type} (rows:S → R) (k:Bool) (a:aq R) (ws) :
    (aE k a ws).map (X rows) = aE k (X rows a) (ws.map (X rows)):=by cases k <;> rfl
theorem cO {R S:Type} (rows:S → R) (d) (a b:aq R) :
    X rows (dl d a b) = dl d (X rows a) (X rows b):=by unfold dl;split_ifs <;> rfl
theorem eP {R S:Type} {u} (rows:S → R) {bu s ws} (h:Run u bu s ws) :
    Run u (X rows bu) s (ws.map (X rows)):=by
  induction h using Run.ind with
  | stop=>exact Run.stop
  | perm p _ ih=>exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih=>simp only [List.map_cons,d6,cO] at ih ⊢;exact Run.two op hd ka kb ih
theorem dJ {R S:Type} {u} (rows:S → R) {bu s ws} (h:Run u bu s ws)
    (nc : ¬ag (X rows bu)) {ac:List (aq S)} {p O L}
    (hp:Reach u ac p O) (hs:dZ u O (ws.map (X rows)))
    (hl : ∀ q bs,Reach u ac q bs → A u bs (X rows bu) → L ≤ q) :
    L + dI (ws.map (X rows)) ≤ p + s:=by
  obtain ⟨q,bs,hq,ht,hle⟩:=dt nc (eP rows h) ac hp hs
  have hqle:=hl q bs hq ht
  omega
abbrev ah:=Nat × Nat × List Nat × Bool
def cB (u:Bool) (R:List Nat) (T:Nat) (s:ah):Prop :=
  (∃ (f:aQ → aQ) (ac:List aG),(∀ r,bit (f r) (W s.1) = true) ∧
    (∀ a ∈ bf R,A u (ac.map ab) (X f (ab a))) ∧
    ¬ag (X f (ab (W T))) ∧
    ∀ p O,Reach u (ac.map ab) p O → A u O (X f (ab (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1,v ∈ R
def av (u:Bool) (d:Nat) (P:List Nat) (v:Nat):Bool :=
  let m:=Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x=>Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v:Nat):Nat :=
  let m:=Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def fn (d:Nat):List Nat → Nat
  | []=>0
  | v :: l=>Nat.add (cn d v) (fn d l)
def fC (u:Bool) (P:List Nat):List (Nat × Nat × Nat) → List Nat
  | []=>P
  | c :: cs=>fC u (bif eO u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def e8 (d:Nat) (vs:List Nat):List Nat:=vs.map fun v=>Nat.land (xN v) d
abbrev RF (f:aQ → aQ) (v:Nat):aq aQ:=X f (ab (W v))
def PS (u:Bool) (f:aQ → aQ) (O:List (aq aQ)) (P:List Nat):Prop := ∀ v ∈ P,A u O (RF f v)
theorem cw (f:aQ → aQ) (v:Nat) (r:aQ):RF f v r = v.testBit (f r).val:=au _ _
theorem dM {f:aQ → aQ} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (v:Nat):RF f (Nat.land v d) = RF f v:=by
  funext r;have h:=dom r;rw [au] at h;rw [cw,cw]
  have:(Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val):=Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem eQ {f:aQ → aQ}:RF f 0 = fun _=>false:=by funext r;rw [cw];exact Nat.zero_testBit _
theorem ip {f:aQ → aQ} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true):RF f d = fun _=>true:=by funext r;exact dom r
theorem fS {f:aQ → aQ} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (m:Nat):RF f (Nat.xor d m) = eV (RF f m):=by
  funext r;have h:=dom r;rw [au] at h;change RF f (Nat.xor d m) r = !(RF f m r);rw [cw,cw]
  have:(Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)):=Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem gS {f:aQ → aQ} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (v:Nat):cn d v ≤ bK (RF f v):=by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c:ag (RF f v):=by
      rw [← dM dom v];rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,eQ];exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,ip dom];exact ⟨true,rfl⟩
    simp only [bK,c,↓reduceIte];exact Nat.le_refl 1
theorem kW {u} {f:aQ → aQ} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {O P v} (hP:PS u f O P)
    (h:av u d P v = true):A u O (RF f v):=by
  simp only [av,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true] at h
  rw [← dM dom v]
  rcases h with (h | h) | ⟨x,hx,h | ⟨hu,h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h,eQ];exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,ip dom];exact Or.inr (Or.inl ⟨true,rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h];exact hP x hx
  · have e:=hP x hx;rw [Nat.eq_of_beq_eq_true h,fS dom] at e
    have e' := bw hu e;rwa [ch] at e'
theorem il {u} {f:aQ → aQ} {ac O p P} (o a b:Nat) (ho:eO u o = true) (hr:Reach u ac p O) (hP:PS u f O P)
    (ha:A u O (RF f a)) (hb:A u O (RF f b)) :
    ∃ ap,Reach u ac (p + 1) ap ∧ PS u f ap P ∧ A u ap (RF f (nb o a b)) ∧ ∀ v,A u O v → A u ap v:=by
  obtain ⟨e,he,heq⟩:=gQ u o ho
  have hn:RF f (nb o a b) = dl e (RF f a) (RF f b):=by unfold RF;rw [gN,heq,gn,cO]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩:=dP (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv=>bj _ (hP v hv),?_,fun v hv=>bj _ hv⟩
  rw [hn,e1];exact Or.inl (List.mem_cons_self ..)
theorem fV {u} {f:aQ → aQ} {O P} (hP:PS u f O P) (i:Nat):A u O (RF f (P.getD i 0)):=by
  rw [List.getD_eq_getElem?_getD]
  cases h:P[i]? with
  | none=>exact Or.inr (Or.inl ⟨false,eQ⟩)
  | some a=>exact hP a (List.mem_of_getElem? h)
theorem gD {u} {f:aQ → aQ} {ac} (cs:List (Nat × Nat × Nat)) {O p P} (hr:Reach u ac p O)
    (hP:PS u f O P) : ∃ ap,Reach u ac (p + cs.length) ap ∧ PS u f ap (fC u P cs):=by
  induction cs generalizing O p P with
  | nil=>exact ⟨O,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ ap,Reach u ac (p + 1) ap ∧ PS u f ap (bif eO u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P):=by
      cases ho:eO u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv=>bj _ (hP v hv)⟩
      · obtain ⟨ap,h1,h2,h3,_⟩:=il c.1 _ _ ho hr hP (fV hP c.2.1) (fV hP c.2.2)
        refine ⟨ap,h1,fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv];exact h3
    obtain ⟨ap,h1,this⟩:=big
    obtain ⟨out,o1,o2⟩:=ih h1 this
    exact ⟨out,by rw [List.length_cons,show p + (cs.length + 1) = p + 1 + cs.length by omega];exact o1,o2⟩
abbrev bP:=Nat × Nat × Nat × List Nat
def cC (u:Bool) (d v:Nat):Nat :=
  let nv:=Nat.xor d v
  if u && Nat.blt nv v then nv else v
def avD (u:Bool) (d:Nat) (P:List Nat) (m:Nat):Bool :=
  P.contains (cC u d m)
def co (u:Bool) (d:Nat) (P:List Nat):List Nat → Nat → Option Nat
  | [],acc=>some acc
  | v :: vs,acc =>
    let m:=Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then co u d P vs (Nat.add acc 1)
    else if avD u d P m then co u d P vs acc
    else none
def du (d:Nat) (ka:Bool) (a:Nat):Nat:=bif ka then cn d a else 0
def ex (u:Bool) (k:Nat) (ad:List Nat) (a b z:Nat) (ka kb:Bool) (c:bP):Bool :=
  match co u c.1 c.2.2.2 ad 0 with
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
theorem cQ {u} {f:aQ → aQ} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {O P} (hP:PS u f O P) {v}
    (h:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    A u O (RF f v):=by
  have hp:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) = true ∨
      avD u d P (Nat.land v d) = true:=by
    simpa only [Bool.or_eq_true] using h
  rcases hp with hc | ha
  · exact kW dom hP (by unfold av;dsimp only;rw [hc,Bool.true_or])
  · have hm:cC u d (Nat.land v d) ∈ P:=by
      simpa only [avD,List.contains_eq_mem,decide_eq_true_eq] using ha
    have got:=hP _ hm
    rw [← dM dom v]
    unfold cC at got
    dsimp only at got
    split at got
    · rename_i hn
      rw [fS dom] at got
      simp only [Bool.and_eq_true] at hn
      have out:=bw hn.1 got
      rwa [ch] at out
    · exact got
theorem cR {u} {f:aQ → aQ} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {O P} (hP:PS u f O P) :
    ∀ (l:List Nat) (acc s0:Nat),co u d P l acc = some s0 →
      (∀ v ∈ l,A u O (RF f v)) ∧ acc + fn d l = s0
  | [],acc,s0,h=>by
    simp only [co,Option.some.injEq] at h
    exact ⟨fun _ hv=>(by cases hv),by rw [fn,Nat.add_zero];exact h⟩
  | v :: vs,acc,s0,h=>by
    unfold co at h;dsimp only at h
    cases hc:Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc,Bool.false_eq_true,↓reduceIte] at h
      cases ha:avD u d P (Nat.land v d)
      · simp only [ha,Bool.false_eq_true,↓reduceIte] at h;cases h
      · simp only [ha,↓reduceIte] at h
        obtain ⟨ih1,ih2⟩:=cR dom hP vs acc s0 h
        refine ⟨fun x hx => ?_,?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact cQ dom hP (by rw [ha,Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (fn d vs)) = s0
          rw [hc];simp only [Bool.cond_false,Nat.add_eq,Nat.zero_add];exact ih2
    · simp only [hc,↓reduceIte] at h
      obtain ⟨ih1,ih2⟩:=cR dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_,?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact cQ dom hP (by rw [hc,Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (fn d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true,Nat.add_eq] at ih2 ⊢
        omega
theorem jd {f:aQ → aQ} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (l:List Nat) :
    fn d l ≤ dI (l.map (RF f)):=by
  induction l with
  | nil=>exact Nat.le_refl 0
  | cons v l ih=>rw [List.map_cons,cj];exact Nat.add_le_add (gS dom v) ih
theorem d8 {f:aQ → aQ} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (ka:Bool) (a:Nat) (l:List (aq aQ)) :
    du d ka a + dI l ≤ dI (aE ka (RF f a) l):=by
  cases ka
  · simp only [du,aE,Bool.cond_false,Bool.false_eq_true,ite_false,Nat.zero_add,Nat.le_refl]
  · exact Nat.add_le_add_right (gS dom a) _
theorem fX (f:aQ → aQ) (ad:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((bC ad a b z ka kb).map ab).map (X f) =
      RF f z :: aE ka (RF f a) (aE kb (RF f b) (ad.map (RF f))):=by
  cases ka <;> cases kb <;> simp only [bC,aE,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.map_map,Function.comp_def,RF]
def ir (u:Bool) (_R:List Nat) (T:Nat) (c:bP):Prop :=
  ∃ (f:aQ → aQ) (ac:List aG) (O:List (aq aQ)),(∀ r,bit (f r) (W c.1) = true) ∧
    ¬ag (X f (ab (W T))) ∧ Reach u (ac.map ab) c.2.2.1 O ∧ PS u f O c.2.2.2 ∧
    ∀ p O,Reach u (ac.map ab) p O → A u O (X f (ab (W T))) → c.2.1 ≤ p
theorem gu {u R T c k ad a b o ka kb} (hc:ir u R T c) (ho:eO u o = true)
    (nd:(bC ad a b (nb o a b) ka kb).Nodup)
    (h:ex u k ad a b (nb o a b) ka kb c = true) :
    ae u (W T) k (bC ad a b (nb o a b) ka kb).toFinset:=by
  obtain ⟨f,ac,O,dom,nc,hr,hP,lo⟩:=hc
  unfold ex at h
  cases hr0:co u c.1 c.2.2.2 ad 0 with
  | none=>rw [hr0] at h;exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h;dsimp only at h
    obtain ⟨h1,hs0⟩:=cR dom hP ad 0 s0 hr0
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
        (fn c.1 ad + cn c.1 (nb o a b)) + (du c.1 ka a + du c.1 kb b):=by
      have e1:(bif cz then 1 else 0) = cn c.1 (nb o a b):=rfl
      have e2:(bif ka && ca then 1 else 0) = du c.1 ka a:=by cases ka <;> rfl
      have e3:(bif kb && cb then 1 else 0) = du c.1 kb b:=by cases kb <;> rfl
      rw [← hs0,e1,e2,e3];omega
    have key : ∃ q bank',Reach u (ac.map ab) q bank' ∧ PS u f bank' c.2.2.2 ∧ A u bank' (RF f (nb o a b)) ∧
        (∀ v,A u O v → A u bank' v) ∧
        k + q < c.2.1 + ((fn c.1 ad + cn c.1 (nb o a b)) + (du c.1 ka a + du c.1 kb b)):=by
      cases hz:cz || avD u c.1 c.2.2.2 mz
      · simp only [hz,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,Nat.blt_eq] at h
        obtain ⟨⟨ha',hb'⟩,hlt⟩:=h
        obtain ⟨ap,n1,n2,n3,n4⟩:=il o a b ho hr hP (cQ dom hP ha') (cQ dom hP hb')
        refine ⟨_,ap,n1,n2,n3,n4,?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz,↓reduceIte,Nat.blt_eq] at h
        refine ⟨_,O,hr,hP,cQ dom hP hz,fun _ h=>h,?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q,bank',r1,r2,r3,hadv,r4⟩:=key
    intro k' hk run
    have supp:dZ u bank' (((bC ad a b (nb o a b) ka kb).map ab).map (X f)):=by
      rw [fX]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ aE kb (RF f b) (ad.map (RF f)),A u bank' v:=by
        intro v hv
        cases kb
        · obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv;exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact cQ dom r2 (hkb rfl)
          · obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv;exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact cQ dom r2 (hka rfl)
        · exact kb' v hv
    have cU:=dJ f (e9 run _ nd rfl) nc r1 supp lo
    rw [fX,cj] at cU
    have m1:=d8 dom ka a (aE kb (RF f b) (ad.map (RF f)))
    have m2:=d8 dom kb b (ad.map (RF f))
    have m3:=jd dom ad
    have m4:=gS dom (nb o a b)
    omega
def aW (u:Bool) (Z:List ah) (c:Nat × List (Nat × Nat × Nat)):bP :=
  let s:=Z.getD c.1 (0,0,[],false)
  (s.1,s.2.1,c.2.length,(fC u (e8 s.1 s.2.2.1) c.2).map (cC u s.1))
theorem ey {u d} {f:aQ → aQ} {O P} (dom : ∀ r,bit (f r) (W d) = true)
    (hP:PS u f O P):PS u f O (P.map (cC u d)):=by
  intro v hv
  obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv
  unfold cC
  dsimp only
  split
  · rename_i hn
    rw [fS dom]
    simp only [Bool.and_eq_true] at hn
    exact bw hn.1 (hP x hx)
  · exact hP x hx
theorem ao {u R T} {Z:List ah} {C:List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z,cB u R T s)
    (hC:C.all (fun c=>Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (aW u Z),ir u R T c:=by
  intro c hc
  obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hc
  have hi:q.1 < Z.length:=by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm:Z.getD q.1 (0,0,[],false) ∈ Z:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi];exact List.getElem_mem hi
  obtain ⟨⟨f,ac,dom,base,nc,lo⟩,hv⟩:=hZ _ hm
  have ps:PS u f (ac.map ab) (e8 (Z.getD q.1 (0,0,[],false)).1 (Z.getD q.1 (0,0,[],false)).2.2.1):=by
    intro v hv'
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hv'
    rw [dM dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨O,b1,b2⟩:=gD q.2 (Reach.start (u:=u) (ac:=ac.map ab)) ps
  exact ⟨f,ac,O,dom,nc,by simpa only [aW,Nat.zero_add] using b1,
    by simpa only [aW] using ey dom b2,lo⟩
def bt (f:aQ → aQ) (a:aG):=bJ fun r=>bit (f r) a
theorem aY (f:aQ → aQ) (a:aG) (r:aQ):bit r (bt f a) = bit (f r) a:=bh _ _
theorem fQ (f:aQ → aQ) (d:Nat) (a b:aG):bt f (bx d a b) = bx d (bt f a) (bt f b):=by
  apply aX;intro r;simp only [aY,bV]
theorem fR (f:aQ → aQ) (onto:Function.Surjective f):Function.Injective (bt f):=by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩:=onto ⟨j,hj⟩
  have he:=congrArg (bit r) h
  change bit ⟨j,hj⟩ a = bit ⟨j,hj⟩ b
  rw [aY,aY,hr] at he
  exact he
theorem dr (f:aQ → aQ):bt f zero = zero ∧ bt f dh = dh:=by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (aY f zero ⟨j,hj⟩).trans ((aZ _).trans (aZ ⟨j,hj⟩).symm)
  · exact (aY f dh ⟨j,hj⟩).trans ((bn _).trans (bn ⟨j,hj⟩).symm)
theorem fa {u T k S} (h:Live u T k S) (f:aQ → aQ) (onto:Function.Surjective f) :
    Live u (bt f T) k (S.image (bt f)):=by
  have inj:=fR f onto
  obtain ⟨fz,fo⟩:=dr f
  have pp (v) (p:aF v):aF (bt f v) :=
    ⟨fun e=>p.1 (inj (e.trans fz.symm)),fun e=>p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp=>simp only [Finset.image_singleton];exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh:bt f (bx d a b) ∉ (insert a (insert b U)).image (bt f):=by
      intro hm;obtain ⟨v,hv,eq⟩:=Finset.mem_image.mp hm;exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,fQ] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh=>hab (inj hh)) fresh ih
def iv:Nat → Nat
  | 0=>2459565876494606882 | 1=>868082074056920076 | 2=>67555025218437360
  | 3=>280375465148160 | _=>4294901760
def iw:Nat → Nat
  | 0=>4919131752989213764 | 1=>3472328296227680304 | 2=>1080880403494997760
  | 3=>71776119077928960 | _=>281470681743360
def kX:Nat → Nat
  | 0=>11068046444225730969 | 1=>14106333703424951235 | 2=>17298308644996116495
  | 3=>18374687579166474495 | _=>18446462598732906495
def dg:Nat → Nat | 0=>1 | 1=>2 | 2=>4 | 3=>8 | _=>16
def cl (i v:Nat):Nat :=
  Nat.lor (Nat.lor (Nat.land v (kX i)) (Nat.land v (iv i) <<< dg i)) (Nat.land v (iw i) >>> dg i)
def gp (i:Nat) (r:aQ):aQ :=
  if (iv i).testBit r.val then Fin.ofNat 64 (r.val + dg i) else
    if (iw i).testBit r.val then Fin.ofNat 64 (r.val - dg i) else r
def en (i:Nat) (r:aQ):Prop :=
  ((kX i).testBit r.val = true ∧ (gp i r).val = r.val ∧ (decide (dg i ≤ r.val) && (iv i).testBit (r.val - dg i)) = false ∧ (iw i).testBit (dg i + r.val) = false) ∨
  ((kX i).testBit r.val = false ∧ dg i ≤ r.val ∧ (gp i r).val = r.val - dg i ∧ (iv i).testBit (r.val - dg i) = true ∧ (iw i).testBit (dg i + r.val) = false) ∨
  ((kX i).testBit r.val = false ∧ (gp i r).val = dg i + r.val ∧ (decide (dg i ≤ r.val) && (iv i).testBit (r.val - dg i)) = false ∧ (iw i).testBit (dg i + r.val) = true)
theorem cS : ∀ (i:Fin 5) (r:aQ),en i.val r ∧ gp i.val (gp i.val r) = r:=by
  unfold en;decide +kernel
theorem dN (i:Nat) (hi:i < 5) (v:Nat):W (cl i v) = bt (gp i) (W v):=by
  apply aX;intro r;rw [au,aY,au]
  have e:(cl i v).testBit r.val = (((v.testBit r.val && (kX i).testBit r.val) ||
      (decide (dg i ≤ r.val) && (v.testBit (r.val - dg i) && (iv i).testBit (r.val - dg i)))) ||
      (v.testBit (dg i + r.val) && (iw i).testBit (dg i + r.val))):=by
    have s1:((Nat.land v (iv i) <<< dg i).testBit r.val) =
        (decide (dg i ≤ r.val) && (Nat.land v (iv i)).testBit (r.val - dg i)):=by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (iv i))
    have s2:((Nat.land v (iw i) >>> dg i).testBit r.val) =
        (Nat.land v (iw i)).testBit (dg i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (iw i))
    unfold cl;rw [bA,bA,s1,s2,az,az,az]
  rw [e]
  rcases (cS ⟨i,hi⟩ r).1 with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩
  · change (gp i r).val = r.val at h2;rw [h2];simp only [] at h1 h3 h4;rw [h1,h4]
    cases hd:decide (dg i ≤ r.val) <;> simp only [hd,Bool.false_and,Bool.true_and] at h3 ⊢
    · simp only [Bool.and_true,Bool.and_false,Bool.or_false]
    · rw [h3];simp only [Bool.and_false,Bool.or_false,Bool.and_true]
  · change (gp i r).val = r.val - dg i at h3;rw [h3];simp only [] at h1 h2 h4 h5;rw [h1,h4,h5,decide_eq_true h2]
    simp only [Bool.and_false,Bool.and_true,Bool.true_and,Bool.false_or,Bool.or_false]
  · change (gp i r).val = dg i + r.val at h2;rw [h2];simp only [] at h1 h3 h4;rw [h1,h4]
    cases hd:decide (dg i ≤ r.val) <;> simp only [hd,Bool.false_and,Bool.true_and] at h3 ⊢
    · simp only [Bool.and_false,Bool.false_or,Bool.and_true]
    · rw [h3];simp only [Bool.and_false,Bool.false_or,Bool.and_true]
def bF (l:List Nat) (v:Nat):Nat:=l.foldl (fun v i=>cl i v) v
theorem ei : ∀ (l:List Nat) (_hl : ∀ i ∈ l,i < 5) {a b:Nat},W (bF l a) = W (bF l b) → W a = W b
  | [],_,_,_,h=>h
  | i :: l,hl,a,b,h=>by
    have hi:i < 5:=hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
    have e:W (cl i a) = W (cl i b):=ei l hl' h
    rw [dN i hi a,dN i hi b] at e
    apply aX;intro r
    have e' := congrArg (bit (gp i r)) e
    rw [aY,aY,(cS ⟨i,hi⟩ r).2] at e'
    exact e'
def fp (T:Nat) (l:List Nat):Bool:=l.all (fun i=>Nat.blt i 5) && Nat.beq (bF l T) T
theorem fM {u T k} (l:List Nat) (hT:fp T l = true) (s:List Nat)
    (h:ae u (W T) k ((s.map (bF l)).map W).toFinset):ae u (W T) k (s.map W).toFinset:=by
  simp only [fp,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hT
  have hp : ∀ (l:List Nat) (hl : ∀ i ∈ l,i < 5) (T:Nat) (s:List Nat)
      (h:ae u (W (bF l T)) k ((s.map (bF l)).map W).toFinset),
      ae u (W T) k (s.map W).toFinset:=by
    intro l
    induction l with
    | nil=>intro _ _ s hs;rw [show (s.map (bF [])) = s from List.map_id s] at hs;exact hs
    | cons i l ih =>
      intro hl T s h
      have hi:i < 5:=hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
      have hs' : ae u (W (cl i T)) k ((s.map (cl i)).map W).toFinset:=by
        apply ih hl' (cl i T) (s.map (cl i))
        have e1:(s.map (cl i)).map (bF l) = s.map (bF (i :: l)):=by rw [List.map_map];rfl
        have e2:bF l (cl i T) = bF (i :: l) T:=rfl
        rw [e1,e2];exact h
      intro k' hk run
      have onto:Function.Surjective (gp i):=fun r=>⟨gp i r,(cS ⟨i,hi⟩ r).2⟩
      have r2:=fa run (gp i) onto
      rw [← dN i hi T] at r2
      apply hs' k' hk
      have e:((s.map (cl i)).map W).toFinset = (s.map W).toFinset.image (bt (gp i)):=by
        ext v;simp only [List.mem_toFinset,List.mem_map,Finset.mem_image,exists_exists_and_eq_and,dN i hi]
      rw [e];exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2];exact h
abbrev mH:=Nat × Nat × Nat × Nat × Nat × Nat
abbrev gM:=Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def bD (q:mH):gM :=
  let ep0:=Nat.pow 2 q.1
  let en0:=Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1),ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0,Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0,Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def kY (T:Nat) (q:mH):Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  eS T q.1 && eS T q.2.2.2.1 && eS T q.2.2.2.2.2 &&
  !(eS T q.2.1) && !(eS T q.2.2.1) && !(eS T q.2.2.2.2.1)
theorem cI (x y:Nat) (h:x &&& y = 0):x + y = x ^^^ y:=by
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
theorem dO (a b:Nat):b - (a &&& b) = (a &&& b) ^^^ b:=by
  have h0:(a &&& b) &&& ((a &&& b) ^^^ b) = 0:=by
    apply Nat.eq_of_testBit_eq;intro i
    simp only [Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1:(a &&& b) ^^^ ((a &&& b) ^^^ b) = b:=by
    apply Nat.eq_of_testBit_eq;intro i
    simp only [Nat.testBit_xor,Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd:=cI (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
theorem bY {a b K:Nat} (ha:a < 2 ^ K):Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem bG (a b i:Nat):(Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)):=by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he:=dO b a
  rw [he,Nat.testBit_xor,Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem dD {K v:Nat}:Nat.sub (2 ^ K - 1) v < 2 ^ K:=by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos:0 < 2 ^ K:=Nat.two_pow_pos K
  omega
theorem es {K v:Nat} (hv:v < 2 ^ K):Nat.land (2 ^ K - 1) v = v:=by
  apply Nat.eq_of_testBit_eq;intro i
  rw [az,Nat.testBit_two_pow_sub_one]
  by_cases hi:i < K
  · simp only [hi,decide_true,Bool.true_and]
  · have hv0:v.testBit i = false:=Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi,hv0,decide_false,Bool.false_and]
theorem dE {K v:Nat} (hv:v < 2 ^ K) {i:Nat} (hi:i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i):=by
  conv_lhs=>rw [← es hv]
  rw [bG,Nat.testBit_two_pow_sub_one]
  simp only [hi,decide_true,Bool.true_and]
theorem bH {K m:Nat} (hm:m < 2 ^ K) (hne:Nat.beq m (2 ^ K - 1) = false) :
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
def aU (N:Nat):Nat → Nat
  | 0=>0
  | m + 1=>Nat.add 1 (Nat.mul (aU N m) (Nat.pow 2 N))
theorem c8 (N:Nat) : ∀ (m x:Nat),x < 2 ^ N → Nat.mul x (aU N m) < 2 ^ (m * N)
  | 0,x,_=>by simp only [aU,Nat.zero_mul,Nat.pow_zero];exact Nat.zero_lt_one
  | m + 1,x,hx=>by
    have ih:=c8 N m x hx
    change x * (1 + aU N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm x (aU N m),Nat.succ_mul,Nat.pow_add,Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1:x * aU N m + 1 ≤ 2 ^ (m * N):=ih
    calc x + aU N m * x * 2 ^ N < 2 ^ N + aU N m * x * 2 ^ N:=Nat.add_lt_add_right hx _
      _ = aU N m * x * 2 ^ N + 2 ^ N:=Nat.add_comm _ _
      _ = (x * aU N m + 1) * 2 ^ N:=by rw [Nat.mul_comm (aU N m) x,Nat.add_mul,Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N:=Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N):=Nat.mul_comm _ _
theorem c9 (N:Nat) : ∀ (m x:Nat),x < 2 ^ N → ∀ i j,i < m → j < N →
    (Nat.mul x (aU N m)).testBit (i * N + j) = x.testBit j
  | 0,_,_,i,_,hi,_=>by omega
  | m + 1,x,hx,i,j,hi,hj=>by
    have e:Nat.mul x (aU N (m + 1)) = 2 ^ N * Nat.mul x (aU N m) + x:=by
      change x * (1 + aU N m * 2 ^ N) = _
      rw [Nat.mul_add,Nat.mul_one,Nat.add_comm x,← Nat.mul_assoc,Nat.mul_comm x (aU N m)]
      rw [Nat.mul_comm (aU N m) x,Nat.mul_comm (x * aU N m) (2 ^ N)]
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
      exact c9 N m x hx i' j (by omega) hj
def bq (bT bc:Nat) (w:Nat):List Nat → Nat
  | []=>0
  | m :: ms=>Nat.lor (bif eT w m then bT else 0) (Nat.mul (bq bT bc w ms) bc)
theorem fi (N w:Nat) : ∀ P:List Nat,
    bq (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | []=>by simp only [List.map_nil,bq,List.length_nil,Nat.zero_mul,Nat.pow_zero,Nat.lt_one_iff]
  | p :: ps=>by
    have ih:=fi N w ps
    simp only [List.map_cons,bq,List.length_cons,Nat.succ_mul,bZ]
    apply Nat.or_lt_two_pow
    · have h1:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N:=by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N;exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change bq (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem fj (N w:Nat) : ∀ (P:List Nat) i j (hi:i < P.length) (_hj:j < N),
    (bq (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [],_,_,hi,_=>by simp only [List.length_nil,Nat.not_lt_zero] at hi
  | p :: ps,i,j,hi,hj=>by
    simp only [List.map_cons,bq,bA,bZ]
    have hblk:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N:=by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N;exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul,Nat.zero_add,List.getElem_cons_zero]
      have h2:(Nat.mul (bq (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false:=by
        change (bq (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show bq (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          bq (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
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
      change (bq (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show bq (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        bq (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft,Nat.succ_mul]
      have hge:i' * N + N + j ≥ N:=by omega
      rw [decide_eq_true hge,Bool.true_and]
      have gV:i' * N + N + j - N = i' * N + j:=by omega
      rw [gV]
      exact fj N w ps i' j (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hi;exact hi) hj
def aw (w:Nat):List Nat → Nat
  | []=>0
  | m :: ms=>Nat.lor (bif eT w m then 1 else 0) (Nat.mul (aw w ms) 2)
theorem cv (w:Nat) : ∀ Q:List Nat,aw w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | []=>by simp only [List.map_nil,aw,List.length_nil,Nat.pow_zero,Nat.lt_one_iff]
  | q :: qs=>by
    have ih:=cv w qs
    simp only [List.map_cons,aw,List.length_cons,Nat.pow_succ,bZ]
    change ((bif w.testBit q then 1 else 0) ||| (aw w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1:(bif w.testBit q then 1 else 0) < 2 ^ 1:=by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ];exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem dC (w:Nat) : ∀ (Q:List Nat) j (hj:j < Q.length),
    (aw w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [],_,hj=>by simp only [List.length_nil,Nat.not_lt_zero] at hj
  | q :: qs,j,hj=>by
    simp only [List.map_cons,aw,bA,bZ]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2:(Nat.mul (aw w (qs.map (Nat.pow 2))) 2).testBit 0 = false:=by
        change (aw w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show aw w (qs.map (Nat.pow 2)) * 2 = aw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm,Nat.testBit_shiftLeft]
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
      change (aw w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show aw w (qs.map (Nat.pow 2)) * 2 = aw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm,Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp,Bool.true_and,Nat.add_sub_cancel]
      exact dC w qs j' (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hj;exact hj)
theorem dS {T k:Nat} {uB:Bool} {P Q l:List Nat} {mask:Nat}
    (hP:P.all (fun p=>Nat.blt p 64 && T.testBit p) = true)
    (hQ:Q.all (fun q=>Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt:mask < 2 ^ (P.length * Q.length))
    (hne:Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi:i < P.length) (_hj:j < Q.length),∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    ae uB (W T) k (l.map W).toFinset:=by
  obtain ⟨idx,hidx,htb⟩:=bH hlt hne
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
  · obtain ⟨v,hv,hvp,hvq⟩:=cJ run rfl (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
      (by rw [au];exact hpi.2) (by rw [au];exact hqj.2)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [au] at hvp hvq
    have hwx:=hw0 x hx
    simp only [hvp,hvq,Bool.not_true,Bool.false_or] at hwx;exact Bool.noConfusion hwx
  · obtain ⟨v,hv,hne'⟩:=bI run (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
      (by rw [au,au,hpi.2,hqj.2];decide)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne';rw [au,au];exact hw0 x hx
abbrev Index (α:Type):=BinaryTree (Sum (List α) Nat)
abbrev Index.leaf (xs:List α):Index α := .node (.inl xs) .nil .nil
abbrev Index.branch (mid:Nat) (left right:Index α):Index α := .node (.inr mid) left right
def dp:Nat → Nat → List α → Index α
  | 0,_,xs=>Index.leaf xs
  | fuel + 1,n,xs =>
    if Nat.ble n 8 then Index.leaf xs else
      let mid:=Nat.div n 2
      Index.branch mid (dp fuel mid (xs.take mid)) (dp fuel (Nat.sub n mid) (xs.drop mid))
def bv (l:List α):Index α:=dp 16 l.length l
def cX:Index α → Nat → Option α
  | .nil,_=>none
  | .node (.inl xs) _ _,i=>mE xs i
  | .node (.inr mid) l r,i=>if Nat.blt i mid then cX l i else cX r (Nat.sub i mid)
def Index.flatten:Index α → List α
  | .nil=>[]
  | .node (.inl xs) _ _=>xs
  | .node (.inr _) left right=>Index.flatten left ++ Index.flatten right
theorem cK {eU:Index α} {i:Nat} {x:α} (h:cX eU i = some x) :
    x ∈ Index.flatten eU:=by
  induction eU generalizing i with
  | nil=>contradiction
  | node tag left right hl hr =>
    cases tag with
    | inl xs=>exact eN h
    | inr mid =>
      simp only [cX] at h
      split at h
      · exact List.mem_append_left _ (hl h)
      · exact List.mem_append_right _ (hr h)
abbrev Tabs:=List bP × List mH × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t:Tabs):List bP:=t.1
def Tabs.kws (t:Tabs):List mH:=t.2.1
def Tabs.perms (t:Tabs):List (List Nat):=t.2.2.1
def Tabs.mts (t:Tabs):List Nat:=t.2.2.2.1
def Tabs.xts (t:Tabs):List Nat:=t.2.2.2.2
def eA (u:Bool) (k n0 n1 nl:Nat) (cuts:Index bP) (_kwms:Index gM)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (ad:List Nat) (a b z:Nat) (ka kb:Bool) (i:Nat):Bool :=
  bif Nat.blt i n0 then (match cX cuts i with
    | some c=>ex u k ad a b z ka kb c
    | none=>false)
  else
    let d:=Nat.sub i n1
    match mE perms (Nat.div d nl),cX nx (Nat.mod d nl) with
    | some l,some s =>
      let kd:=bd ad a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w=>mem1 w s) else kd.all (fun w=>mem1 (bF l w) s))
    | _,_=>false
def aL:List (Nat × Nat × Nat × Nat) → List Nat
  | []=>[0]
  | (_,_,_,kw) :: ws=>match aL ws with | []=>[kw] | sf :: sfs=>Nat.lor kw sf :: sf :: sfs
def cV (u:Bool) (aA k rlen n0 n1 nl:Nat) (cuts:Index bP) (aK:Index gM)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (D aB:List Nat) (a b z:Nat) (ka kb:Bool) (m:Nat) (hs:List Nat):Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m aA) then some hs
  else match hs with
    | h :: hs' => if eA u k n0 n1 nl cuts aK perms nx (D ++ aB) a b z ka kb h then some hs' else none
    | []=>none
def aN (u:Bool) (aA k rlen n0 n1 nl:Nat) (cuts:Index bP) (aK:Index gM)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (a b z cL dK al kz:Nat) (D aB hs:List Nat):Option (List Nat) :=
  let m0:=Nat.lor al kz
  match cV u aA k rlen n0 n1 nl cuts aK perms nx D aB a b z true true (Nat.lor m0 (Nat.lor cL dK)) hs with
  | none=>none
  | some hs1 =>
  match cV u aA k rlen n0 n1 nl cuts aK perms nx D aB a b z true false (Nat.lor m0 cL) hs1 with
  | none=>none
  | some hs2 =>
  match cV u aA k rlen n0 n1 nl cuts aK perms nx D aB a b z false true (Nat.lor m0 dK) hs2 with
  | none=>none
  | some hs3 =>
  cV u aA k rlen n0 n1 nl cuts aK perms nx D aB a b z false false m0 hs3
def bE (u:Bool) (aA k rlen n0 n1 nl:Nat) (cuts:Index bP) (aK:Index gM)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (a ua va cL b ub vb dK al:Nat) (D aB hs:List Nat):Option (List Nat) :=
  bif u then
    let z0:=Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 bz || mem1 z0 s then some hs
      else aN true aA k rlen n0 n1 nl cuts aK perms nx a b z0 cL dK al (Nat.xor (Nat.land ua ub) (Nat.land va vb)) D aB hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 bz || mem1 z1 s then some hs1
      else aN true aA k rlen n0 n1 nl cuts aK perms nx a b z1 cL dK al (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) D aB hs1) with
    | none=>none
    | some hs2 =>
    let z2:=Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 bz || mem1 z2 s then some hs2
      else aN true aA k rlen n0 n1 nl cuts aK perms nx a b z2 cL dK al (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) D aB hs2) with
    | none=>none
    | some hs3 =>
    let z3:=Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 bz || mem1 z3 s then some hs3
    else aN true aA k rlen n0 n1 nl cuts aK perms nx a b z3 cL dK al (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) D aB hs3
  else
    let z0:=Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 bz || mem1 z0 s then some hs
      else aN false aA k rlen n0 n1 nl cuts aK perms nx a b z0 cL dK al (Nat.land (Nat.land ua ub) (Nat.lor va vb)) D aB hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 bz || mem1 z1 s then some hs1
    else aN false aA k rlen n0 n1 nl cuts aK perms nx a b z1 cL dK al (Nat.land (Nat.lor ua ub) (Nat.land va vb)) D aB hs1
def fx (u:Bool) (aA k rlen n0 n1 nl:Nat) (cuts:Index bP) (aK:Index gM)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (a ua va cL:Nat) (D:List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (b,ub,vb,dK) :: bs,_ :: aB,_ :: sfs,aO,hs =>
    let i9:=match sfs with | x :: _=>x | []=>0
    let al:=Nat.lor aO i9
    match bE u aA k rlen n0 n1 nl cuts aK perms nx s a ua va cL b ub vb dK al D aB hs with
    | none=>none
    | some hs' => fx u aA k rlen n0 n1 nl cuts aK perms nx s a ua va cL (b :: D) bs aB sfs (Nat.lor aO dK) hs'
  | _,_,_,_,hs=>some hs
def gz (u:Bool) (aA k rlen n0 n1 nl:Nat) (cuts:Index bP) (aK:Index gM)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (D:List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (a,ua,va,cL) :: as,_ :: asWs,_ :: sfs,aO,hs =>
    match fx u aA k rlen n0 n1 nl cuts aK perms nx s a ua va cL D as asWs sfs aO hs with
    | none=>none
    | some hs' => gz u aA k rlen n0 n1 nl cuts aK perms nx s (a :: D) as asWs sfs (Nat.lor aO cL) hs'
  | _,_,_,_,hs=>some hs
def k0 (u:Bool) (bT bc cp aA:Nat) (PM QM:List Nat) (w:Nat):Nat × Nat × Nat × Nat :=
  let uw:=bq bT bc w PM
  let vw:=Nat.mul (aw w QM) cp
  let vw' := bif u then vw else Nat.sub aA vw
  (w,uw,vw',bif u then Nat.xor uw vw' else Nat.land uw vw')
def jc (u:Bool) (T:Nat) (k n0 n1 nl bT bc cp aA:Nat) (PM QM:List Nat)
    (cuts:Index bP) (aK:Index gM)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s hs:List Nat):Option (List Nat) :=
  if !(ki s && !(mem1 T s)) then none
  else
    let cP:=s.map (k0 u bT bc cp aA PM QM)
    gz u aA k (s.length - 2) n0 n1 nl cuts aK perms nx s [] cP s (aL cP) 0 hs
def ci (u:Bool) (T k n0 n1 nl bT bc cp aA:Nat) (PM QM:List Nat)
    (cuts:Index bP) (aK:Index gM) (perms:List (List Nat)) (nx:Index (List Nat)) :
    List (List Nat) → List Nat → Bool
  | [],_=>true
  | s :: ss,hs =>
    match jc u T k n0 n1 nl bT bc cp aA PM QM cuts aK perms nx s hs with
    | none=>false
    | some hs' => ci u T k n0 n1 nl bT bc cp aA PM QM cuts aK perms nx ss hs'
abbrev aM (u:Bool) (R:List Nat) (T:Nat) (t:Tabs):Prop :=
  (∀ c ∈ t.cuts,ir u R T c) ∧ t.kws.all (kY T) = true ∧ t.perms.all (fp T) = true ∧
  t.mts.all (fun p=>Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n=>Nat.blt n 64 && !(T.testBit n)) = true
def d0 (T:Nat) (t:Tabs):Bool :=
  t.kws.all (kY T) && t.perms.all (fp T) &&
  t.mts.all (fun p=>Nat.blt p 64 && eS T p) &&
  t.xts.all (fun n=>Nat.blt n 64 && !(eS T n))
theorem aD {u R T t} (hc : ∀ c ∈ t.cuts,ir u R T c) (h:d0 T t = true):aM u R T t:=by
  simp only [d0,fT,Bool.and_eq_true] at h
  exact ⟨hc,h.1.1.1,h.1.1.2,h.1.2,h.2⟩
theorem fy {u R T t k ap o ad a b ja jb i} {ct:Index bP} {nx:Index (List Nat)} (ht:aM u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = ap)
    (hn : ∀ s ∈ ap,ae u (W T) k (s.map W).toFinset)
    (ho4:eO u o = true) (nk:(bC ad a b (nb o a b) ja jb).Nodup)
    (_sub : ∀ x ∈ bd ad a b (nb o a b) ja jb,x < 2 ^ 64)
    (hi:eA u k t.cuts.length (t.cuts.length + t.kws.length) ap.length ct (bv (t.kws.map bD)) t.perms nx ad a b (nb o a b) ja jb i = true) :
    ae u (W T) k (bC ad a b (nb o a b) ja jb).toFinset:=by
  unfold eA at hi
  dsimp only at hi
  cases h1:Nat.blt i t.cuts.length
  · rw [h1,Bool.cond_false] at hi
    cases hp1:mE t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) ap.length) with
    | none=>rw [hp1] at hi;exact Bool.noConfusion hi
    | some l =>
      cases hn1:cX nx (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) ap.length) with
      | none=>rw [hp1,hn1] at hi;exact Bool.noConfusion hi
      | some s =>
        rw [hp1,hn1] at hi
        dsimp only at hi
        simp only [Bool.and_eq_true] at hi
        obtain ⟨dG,hall0⟩:=hi
        have hall : ∀ x ∈ bd ad a b (nb o a b) ja jb,mem1 (bF l x) s = true:=by
          cases hel:l.isEmpty
          · rw [hel,Bool.cond_false,List.all_eq_true] at hall0;exact hall0
          · rw [hel,Bool.cond_true,List.all_eq_true] at hall0
            have hl0:l = []:=by cases l with | nil=>rfl | cons _ _=>exact False.elim (Bool.false_ne_true hel)
            subst hl0;exact hall0
        have hsym:=List.all_eq_true.mp ht.2.2.1 l (eN hp1)
        have hlt5 : ∀ j ∈ l,j < 5:=by
          simp only [fp,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hsym;exact hsym.1
        rw [← dR]
        apply fM l hsym
        have gV:(((bd ad a b (nb o a b) ja jb).map (bF l)).map W).toFinset ⊆ (s.map W).toFinset:=by
          intro v hv
          rw [List.mem_toFinset,List.mem_map] at hv
          obtain ⟨y,hy,rfl⟩:=hv
          rw [List.mem_map] at hy
          obtain ⟨x,hx,rfl⟩:=hy
          have hm:=hall x hx
          obtain ⟨y,hy,he⟩:=List.any_eq_true.mp hm
          rw [List.mem_toFinset]
          exact List.mem_map.mpr ⟨y,hy,by rw [Nat.eq_of_beq_eq_true he]⟩
        have ndp:(((bd ad a b (nb o a b) ja jb).map (bF l)).map W).Nodup:=by
          have hgen : ∀ kr:List Nat,(kr.map W).Nodup → ((kr.map (bF l)).map W).Nodup:=by
            intro kr
            induction kr with
            | nil=>intro _;exact List.nodup_nil
            | cons x xs ih =>
              intro hd
              simp only [List.map_cons,List.nodup_cons,List.mem_map] at hd ⊢
              refine ⟨?_,ih hd.2⟩
              rintro ⟨_,⟨y,hy,rfl⟩,he⟩
              exact hd.1 ⟨y,hy,ei l hlt5 he⟩
          exact hgen _ (gB nk)
        have hcard:(s.map W).toFinset.card ≤ (((bd ad a b (nb o a b) ja jb).map (bF l)).map W).toFinset.card:=by
          rw [List.toFinset_card_of_nodup ndp,List.length_map,List.length_map,Nat.eq_of_beq_eq_true dG]
          have hle:=List.toFinset_card_le (s.map W)
          rw [List.length_map] at hle
          exact hle
        rw [Finset.eq_of_subset_of_card_le gV hcard]
        exact hn s (hnx ▸ cK hn1)
  · rw [h1,Bool.cond_true] at hi
    cases hg:cX ct i with
    | none=>rw [hg] at hi;exact Bool.noConfusion hi
    | some q=>rw [hg] at hi;exact gu (ht.1 q (hct ▸ cK hg)) ho4 nk hi
def cT (u:Bool) (P Q:List Nat) (x:Nat × Nat × Nat × Nat):Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi:i < P.length) (_hj:j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def ak (u:Bool) (P Q:List Nat) (mask:Nat) (l:List Nat):Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi:i < P.length) (_hj:j < Q.length),∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true
theorem dT (u:Bool) (P Q:List Nat):ak u P Q 0 [] :=
  ⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw=>by cases hw⟩
theorem aJ {u P Q m1 m2 l1 l2} (h1:ak u P Q m1 l1) (h2:ak u P Q m2 l2) :
    ak u P Q (Nat.lor m1 m2) (l1 ++ l2):=by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1,fun i j hi hj w hw hm => ?_⟩
  rw [bA,Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem bo {u P Q x} (hx:cT u P Q x):ak u P Q x.2.2.2 [x.1]:=by
  refine ⟨hx.2.2.1,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw;subst hw
  have htb:=(hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu:u <;> simp only [hu,Bool.false_eq_true,ite_false,ite_true] at htb ⊢
  · cases hx1:x.1.testBit P[i] <;> cases hx2:x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb;exact htb))
  · cases hx1:x.1.testBit P[i] <;> cases hx2:x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb;exact htb))
theorem jf (u:Bool) (P Q:List Nat) {w:Nat} (hw:w < 2 ^ 64) :
    let vw:=Nat.mul (aw w (Q.map (Nat.pow 2))) (aU Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    cT u P Q (w,bq (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (bq (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (bq (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'):=by
  set M:=P.length;set N:=Q.length
  set uw:=bq (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw:=Nat.mul (aw w (Q.map (Nat.pow 2))) (aU N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw:uw < 2 ^ (M * N):=fi N w P
  have hvw:vw < 2 ^ (M * N):=c8 N M (aw w (Q.map (Nat.pow 2))) (cv w Q)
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
  have etu:=fj N w P i j hi hj
  have etv:vw.testBit (i * N + j) = w.testBit Q[j]:=by
    rw [c9 N M (aw w (Q.map (Nat.pow 2))) (cv w Q) i j hi hj,dC w Q j hj]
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
    rw [Bool.cond_false,az,etu,etv']
    simp only [Bool.false_eq_true,↓reduceIte]
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_true,cA,etu,etv']
    simp only [↓reduceIte]
theorem em (u:Bool) (P Q:List Nat) : ∀ (ws:List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws,cT u P Q x) →
    ak u P Q ((aL ws).headD 0) (ws.map Prod.fst)
  | [],_=>dT u P Q
  | x :: xs,hxs=>by
    have ih:=em u P Q xs (fun y hy=>hxs y (List.mem_cons_of_mem _ hy))
    have hx:=bo (hxs x (List.mem_cons_self ..))
    unfold aL
    cases hs:aL xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz:Nat.lor x.2.2.2 0 = x.2.2.2:=Nat.eq_of_testBit_eq fun i=>by rw [bA,Nat.zero_testBit,Bool.or_false]
      rw [List.headD_cons,List.map_cons,← hlz,← List.singleton_append]
      exact aJ hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons,List.singleton_append] using aJ hx ih
theorem dU {u:Bool} {P Q:List Nat} {z kz:Nat}
    (hk_lt:kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi:i < P.length) (_hj:j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    ak u P Q kz [z]:=by
  refine ⟨hk_lt,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw;subst hw
  have eb:=hz_bit i j hi hj
  rw [hm] at eb
  cases hu:u <;> simp only [hu,ite_true,ite_false,Bool.false_eq_true] at eb ⊢
  · cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at eb;exact eb))
  · cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at eb;exact eb))
theorem eB {u:Bool} {P Q:List Nat} {z uz vz:Nat}
    (hu_lt:uz < 2 ^ (P.length * Q.length)) (hv_lt:vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi:i < P.length) (_hj:j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    ak u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z]:=by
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
  · rw [az,dE hv_lt hlt_idx,eu,ev] at hm
    cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm;exact hm))
  · rw [cA,eu,ev] at hm
    cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm;exact hm))
theorem bg (ad:List Nat) (a b z:Nat) (ja jb:Bool) :
    ((ad ++ z :: aE ja a (aE jb b [])).map W).toFinset = (bC ad a b z ja jb).toFinset:=by
  ext v;cases ja <;> cases jb <;> simp only [bC,aE,Bool.false_eq_true,ite_true,ite_false,List.map_append,List.map_cons,List.map_nil,List.toFinset_append,List.toFinset_cons,List.toFinset_nil,Finset.mem_union,Finset.mem_insert,Finset.notMem_empty,or_false] <;> simp only [or_comm,or_left_comm,or_assoc]
theorem cW {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
    {ap:List (List Nat)} {ct:Index bP} {nx:Index (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {m:Nat} {D aB hs hs' : List Nat} {extra:List Nat}
    (ht:aM u R T0 t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = ap) (hn : ∀ sx ∈ ap,ae u (W T0) k (sx.map W).toFinset)
    (ho4:eO u o = true) (nk:(bC (D ++ aB) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ bd (D ++ aB) a b (nb o a b) ja jb,x < 2 ^ 64)
    (rlen_eq:s.length - 2 = (D ++ aB).length) (hfit:(D ++ aB).length + (bl ja + bl jb) ≤ k)
    (hmc:ak u t.mts t.xts m ((D ++ aB) ++ extra))
    (hefin:(((D ++ aB) ++ extra).map W).toFinset = (bC (D ++ aB) a b (nb o a b) ja jb).toFinset)
    (hbr:cV u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) ap.length ct (bv (t.kws.map bD)) t.perms nx
      D aB a b (nb o a b) ja jb m hs = some hs') :
    ae u (W T0) k (bC (D ++ aB) a b (nb o a b) ja jb).toFinset:=by
  unfold cV at hbr
  cases hc:Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc,Bool.false_eq_true,↓reduceIte] at hbr
    cases hs with
    | nil=>cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi:eA u k t.cuts.length (t.cuts.length + t.kws.length) ap.length ct (bv (t.kws.map bD)) t.perms nx (D ++ aB) a b (nb o a b) ja jb h
      · rw [hi] at hbr;cases hbr
      · exact fy ht hct hnx hn ho4 nk sub hi
  · simp only [Bool.or_eq_true,Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso;rw [Nat.blt_eq] at hsz;change k < s.length - 2 + (bl ja + bl jb) at hsz;rw [rlen_eq] at hsz;omega
    · rw [← hefin];exact dS ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem et {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
    {ap:List (List Nat)} {ct:Index bP} {nx:Index (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {cL dK al kz:Nat} {D aB hs hs' : List Nat}
    (ht:aM u R T0 t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = ap) (hn : ∀ sx ∈ ap,ae u (W T0) k (sx.map W).toFinset)
    (ndW:(s.map W).Nodup) (hlt_s : ∀ x ∈ s,x < 2 ^ 64) (ho4:aH u o)
    (hperm:(a :: b :: (D ++ aB)).Perm s)
    (hfit:(D ++ aB).length + (bl ja + bl jb) ≤ k)
    (ha_lt:a < 2 ^ 64) (hb_lt:b < 2 ^ 64)
    (hfresh:W (nb o a b) ∉ s.map W)
    (hkR:ak u t.mts t.xts al (D ++ aB))
    (hka:ak u t.mts t.xts cL [a]) (hkb:ak u t.mts t.xts dK [b])
    (hkz:ak u t.mts t.xts kz [nb o a b])
    (hchk:aN u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) ap.length ct (bv (t.kws.map bD)) t.perms nx
      a b (nb o a b) cL dK al kz D aB hs = some hs') :
    ae u (W T0) k (bC (D ++ aB) a b (nb o a b) ja jb).toFinset:=by
  have _:=R
  set z:=nb o a b
  have opk:eO u o = true:=by
    cases u
    · rcases ho4 with h | ⟨h,_⟩
      · simpa only [eO,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp:((a :: b :: (D ++ aB)).map W).Nodup:=(hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
  have nk:(bC (D ++ aB) a b z ja jb).Nodup:=by
    have n1:=cD jb (W b) _ ndp.2.2 ndp.2.1
    have n2:W a ∉ aE jb (W b) ((D ++ aB).map W):=by
      cases jb
      · exact ndp.1.2
      · simp only [aE,ite_true,List.mem_cons,not_or];exact ndp.1
    refine List.nodup_cons.mpr ⟨?_,cD ja _ _ n1 n2⟩
    intro hm;apply hfresh
    have sub:W z ∈ (a :: b :: (D ++ aB)).map W:=by
      rcases c7 hm with h | h
      · rw [h];exact List.mem_cons_self ..
      · rcases c7 h with h | h
        · rw [h];exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ bd (D ++ aB) a b z ja jb,x < 2 ^ 64:=by
    intro x hx'
    rcases fB hx' with rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ | hx'
    · have la:Nat.land a b < 2 ^ 64:=Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z,nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold aN at hchk
  dsimp only at hchk
  have rlen_eq:s.length - 2 = (D ++ aB).length:=by
    have hp:=hperm.length_eq;simp only [List.length_cons] at hp;omega
  set aA:=2 ^ (t.mts.length * t.xts.length) - 1
  set n0:=t.cuts.length
  set n1:=t.cuts.length + t.kws.length
  set nl:=ap.length
  set cuts:=ct
  set aK:=bv (t.kws.map bD)
  set m0:=Nat.lor al kz
  cases h1:cV u aA k (s.length - 2) n0 n1 nl cuts aK t.perms nx D aB a b z true true (Nat.lor m0 (Nat.lor cL dK)) hs with
  | none=>rw [h1] at hchk;cases hchk
  | some hs1 =>
    rw [h1] at hchk;dsimp only at hchk
    cases h2:cV u aA k (s.length - 2) n0 n1 nl cuts aK t.perms nx D aB a b z true false (Nat.lor m0 cL) hs1 with
    | none=>rw [h2] at hchk;cases hchk
    | some hs2 =>
      rw [h2] at hchk;dsimp only at hchk
      cases h3:cV u aA k (s.length - 2) n0 n1 nl cuts aK t.perms nx D aB a b z false true (Nat.lor m0 dK) hs2 with
      | none=>rw [h3] at hchk;cases hchk
      | some hs3 =>
        rw [h3] at hchk;dsimp only at hchk
        cases ja <;> cases jb
        · exact cW ht hct hnx hn opk nk sub rlen_eq hfit (aJ hkR hkz) (bg (D ++ aB) a b z false false) hchk
        · exact cW ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aJ (aJ hkR hkz) hkb;rwa [List.append_assoc] at h) (bg (D ++ aB) a b z false true) h3
        · exact cW ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aJ (aJ hkR hkz) hka;rwa [List.append_assoc] at h) (bg (D ++ aB) a b z true false) h2
        · exact cW ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aJ (aJ hkR hkz) (aJ hka hkb);rwa [List.append_assoc] at h) (bg (D ++ aB) a b z true true) h1
theorem fk {u:Bool} {R:List Nat} {T:Nat} {t:Tabs} {k:Nat}
    {ap:List (List Nat)} {ct:Index bP} {nx:Index (List Nat)} {s:List Nat} {a ua va cL b ub vb dK al o:Nat} {ja jb:Bool}
    {D aB hs hs_out:List Nat}
    (ht:aM u R T t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = ap) (hn : ∀ sx ∈ ap,ae u (W T) k (sx.map W).toFinset)
    (ndW:(s.map W).Nodup) (hlt_s : ∀ x ∈ s,x < 2 ^ 64) (ho4:aH u o)
    (hperm:(a :: b :: (D ++ aB)).Perm s) (hfit:(D ++ aB).length + (bl ja + bl jb) ≤ k)
    (ha:cT u t.mts t.xts (a,ua,va,cL)) (hb:cT u t.mts t.xts (b,ub,vb,dK))
    (hkR:ak u t.mts t.xts al (D ++ aB))
    (hfresh:W (nb o a b) ∉ s.map W) (hnot0:W (nb o a b) ≠ zero) (hnot1:W (nb o a b) ≠ dh)
    (hpk:bE u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) ap.length ct (bv (t.kws.map bD)) t.perms nx
      s a ua va cL b ub vb dK al D aB hs = some hs_out) :
    ae u (W T) k (bC (D ++ aB) a b (nb o a b) ja jb).toFinset:=by
  have chk1:=fun hs1 hs2 kz hkz hchk =>
    et ht hct hnx hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (bo ha) (bo hb) (kz:=kz) hkz (hs:=hs1) (hs' := hs2) hchk
  have ha_u:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).1
  have ha_v:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).2.1
  have hb_u:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).1
  have hb_v:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold bE at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true,↓reduceIte] at ha_v hb_v
    cases hr0:(if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bz || mem1 (Nat.land a b) s then some hs
        else aN false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) ap.length ct (bv (t.kws.map bD)) t.perms nx
          a b (Nat.land a b) cL dK al (Nat.land (Nat.land ua ub) (Nat.lor va vb)) D aB hs) with
    | none=>rw [hr0] at hpk;cases hpk
    | some hs1 =>
      rw [hr0] at hpk;dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf,_⟩
      · have ho01:o = 0 ∨ o = 1:=by omega
        rcases ho01 with rfl | rfl
        · have hns:=bi hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bz || mem1 (Nat.land a b) s) = false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
          have hkz:=dU (u:=false) (z:=nb 0 a b) (kz:=Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj=>by
            rw [az,az,bA,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [az,az];cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns:=bi hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bz || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
          have hkz:=dU (u:=false) (z:=nb 1 a b) (kz:=Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj=>by
            rw [az,bA,az,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [bA,bA];cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0:(if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bz || mem1 (Nat.land a b) s then some hs
        else aN true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) ap.length ct (bv (t.kws.map bD)) t.perms nx
          a b (Nat.land a b) cL dK al (Nat.xor (Nat.land ua ub) (Nat.land va vb)) D aB hs) with
    | none=>rw [hr0] at hpk;cases hpk
    | some hs1 =>
      rw [hr0] at hpk;dsimp only at hpk
      cases hr1:(if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bz || mem1 (Nat.lor a b) s then some hs1
          else aN true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) ap.length ct (bv (t.kws.map bD)) t.perms nx
            a b (Nat.lor a b) cL dK al (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) D aB hs1) with
      | none=>rw [hr1] at hpk;cases hpk
      | some hs2 =>
        rw [hr1] at hpk;dsimp only at hpk
        cases hr2:(if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) bz || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else aN true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) ap.length ct (bv (t.kws.map bD)) t.perms nx
              a b (Nat.xor a (Nat.land a b)) cL dK al (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) D aB hs2) with
        | none=>rw [hr2] at hpk;cases hpk
        | some hs3 =>
          rw [hr2] at hpk;dsimp only at hpk
          have ho03:o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3:=by rcases ho4 with h | ⟨_,h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns:=bi hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bz || mem1 (Nat.land a b) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
            have hkz:=eB (u:=true) (z:=nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj=>by
              dsimp only;rw [Nat.testBit_and,Nat.testBit_and,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [az,az];exact ⟨rfl,rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns:=bi hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bz || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr1
            have hkz:=eB (u:=true) (z:=nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj=>by
              dsimp only;rw [Nat.testBit_or,Nat.testBit_or,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [bA,bA];exact ⟨rfl,rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns:=bi hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) bz || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr2
            have hkz:=eB (u:=true) (z:=nb 2 a b) (@bY ua ub _ ha.1) (@bY va vb _ ha.2.1) (fun i j hi hj=>by
              rw [bG,bG,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [cA,az,cA,az]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns:=bi hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) bz || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
            have hkz:=eB (u:=true) (z:=nb 3 a b) (@bY ub ua _ hb.1) (@bY vb va _ hb.2.1) (fun i j hi hj=>by
              rw [bG,bG,hb_u i j hi hj,ha_u i j hi hj,hb_v i j hi hj,ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [cA,az,cA,az]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem fW {u:Bool} {aA k rlen n0 n1 nl:Nat} {cuts:Index bP} {aK:Index gM}
    {perms:List (List Nat)} {nx:Index (List Nat)} {s:List Nat} {P Q:List Nat}
    {a ua va cL:Nat} :
    ∀ (ws:List (Nat × Nat × Nat × Nat)) (wsWs D:List Nat) (aO:Nat) (hs hs_out:List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws,cT u P Q x) → ak u P Q aO D →
    fx u aA k rlen n0 n1 nl cuts aK perms nx s a ua va cL D ws wsWs (aL ws) aO hs = some hs_out →
    ∀ w ∈ ws,∃ (pW bW:List Nat) (al:Nat) (hs' hs_r:List Nat),
      (w.1 :: (pW ++ bW)).Perm (D ++ ws.map Prod.fst) ∧
      ak u P Q al (pW ++ bW) ∧
      bE u aA k rlen n0 n1 nl cuts aK perms nx s a ua va cL w.1 w.2.1 w.2.2.1 w.2.2.2 al pW bW hs' = some hs_r:=by
  intro ws
  induction ws with
  | nil=>intro _ _ _ _ _ _ _ _ _ w hw;cases hw
  | cons hd tl ih =>
    intro wsWs D aO hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil=>cases hwsWs
    | cons b0 tlWs =>
      have htlWs:tlWs = tl.map Prod.fst:=(List.cons.inj hwsWs).2
      have hhd:cT u P Q hd:=hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl,cT u P Q x:=fun x hx=>hws x (List.mem_cons_of_mem _ hx)
      have hsuf:=em u P Q tl htl
      unfold fx at hgo
      cases hst:aL tl with
      | nil =>
        have : ∀ l:List (Nat × Nat × Nat × Nat),aL l ≠ []:=fun l=>by
          cases l with | nil=>decide | cons hd tl=>unfold aL;cases aL tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq:aL (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs:=by
          unfold aL;rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov:ak u P Q sf (tl.map Prod.fst):=by simp only [hst,List.headD_cons] at hsuf;exact hsuf
        have hkR:=aJ hkP hsf_cov
        cases hpk_eq:bE u aA k rlen n0 n1 nl cuts aK perms nx s a ua va cL hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor aO sf) D tlWs hs with
        | none=>rw [hpk_eq] at hgo;cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo;dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨D,tlWs,Nat.lor aO sf,hs,hs1,?_,?_,hpk_eq⟩
            · rw [htlWs,List.map_cons];exact List.perm_middle.symm
            · rw [htlWs];exact hkR
          · have hkP' : ak u P Q (Nat.lor aO hd.2.2.2) (hd.1 :: D):=by
              have hc:=aJ (bo hhd) hkP
              rwa [show Nat.lor hd.2.2.2 aO = Nat.lor aO hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : fx u aA k rlen n0 n1 nl cuts aK perms nx s a ua va cL (hd.1 :: D) tl tlWs (aL tl) (Nat.lor aO hd.2.2.2) hs1 = some hs_out:=by
              rw [hst];exact hgo
            obtain ⟨pW,bW,al,hs',hs_r,hp',hk',hpk'⟩:=ih tlWs (hd.1 :: D) (Nat.lor aO hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW,bW,al,hs',hs_r,hp'.trans ?_,hk',hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem iu {u:Bool} {aA k rlen n0 n1 nl:Nat} {cuts:Index bP} {aK:Index gM}
    {perms:List (List Nat)} {nx:Index (List Nat)} {s:List Nat} {P Q:List Nat} :
    ∀ (ws:List (Nat × Nat × Nat × Nat)) (wsWs D:List Nat) (aO:Nat) (hs hs_out:List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws,cT u P Q x) → ak u P Q aO D →
    gz u aA k rlen n0 n1 nl cuts aK perms nx s D ws wsWs (aL ws) aO hs = some hs_out →
    ∀ x ∈ ws,∀ y ∈ ws,x.1 ≠ y.1 →
      (∃ (pW bW:List Nat) (al:Nat) (hs' hs_r:List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (D ++ ws.map Prod.fst) ∧
        ak u P Q al (pW ++ bW) ∧
        bE u aA k rlen n0 n1 nl cuts aK perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 al pW bW hs' = some hs_r) ∨
      (∃ (pW bW:List Nat) (al:Nat) (hs' hs_r:List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (D ++ ws.map Prod.fst) ∧
        ak u P Q al (pW ++ bW) ∧
        bE u aA k rlen n0 n1 nl cuts aK perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 al pW bW hs' = some hs_r):=by
  intro ws
  induction ws with
  | nil=>intro _ _ _ _ _ _ _ _ _ x hx;cases hx
  | cons hd tl ih =>
    intro wsWs D aO hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil=>cases hwsWs
    | cons a0 tlWs =>
      have htlWs:tlWs = tl.map Prod.fst:=(List.cons.inj hwsWs).2
      have hhd:cT u P Q hd:=hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl,cT u P Q z:=fun z hz=>hws z (List.mem_cons_of_mem _ hz)
      unfold gz at hgo
      cases hst:aL tl with
      | nil =>
        have : ∀ l:List (Nat × Nat × Nat × Nat),aL l ≠ []:=fun l=>by
          cases l with | nil=>decide | cons hd tl=>unfold aL;cases aL tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq:aL (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs:=by
          unfold aL;rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0:fx u aA k rlen n0 n1 nl cuts aK perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 D tl tlWs (sf :: sfs) aO hs with
        | none=>rw [hbk0] at hgo;cases hgo
        | some hs1 =>
          rw [hbk0] at hgo;dsimp only at hgo
          have hbk:fx u aA k rlen n0 n1 nl cuts aK perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 D tl tlWs (aL tl) aO hs = some hs1:=by
            rw [hst];exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW,bW,al,hs',hs_r,hp',hk',hpk'⟩:=fW tl tlWs D aO hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW,bW,al,hs',hs_r,(List.Perm.cons x.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons];exact List.perm_middle.symm
          · obtain ⟨pW,bW,al,hs',hs_r,hp',hk',hpk'⟩:=fW tl tlWs D aO hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW,bW,al,hs',hs_r,(List.Perm.cons y.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons];exact List.perm_middle.symm
          · have hkP' : ak u P Q (Nat.lor aO hd.2.2.2) (hd.1 :: D):=by
              have hc:=aJ (bo hhd) hkP
              rwa [show Nat.lor hd.2.2.2 aO = Nat.lor aO hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : gz u aA k rlen n0 n1 nl cuts aK perms nx s (hd.1 :: D) tl tlWs (aL tl) (Nat.lor aO hd.2.2.2) hs1 = some hs_out:=by rw [hst];exact hgo
            have res:=ih tlWs (hd.1 :: D) (Nat.lor aO hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm:((hd.1 :: D) ++ tl.map Prod.fst).Perm (D ++ (hd :: tl).map Prod.fst):=by
              rw [List.map_cons];exact List.perm_middle.symm
            rcases res with ⟨pW,bW,al,hs',hs_r,hp',hk',hpk'⟩ | ⟨pW,bW,al,hs',hs_r,hp',hk',hpk'⟩
            · exact Or.inl ⟨pW,bW,al,hs',hs_r,hp'.trans hm,hk',hpk'⟩
            · exact Or.inr ⟨pW,bW,al,hs',hs_r,hp'.trans hm,hk',hpk'⟩
theorem kU {u R T E t k ap s hs hs_out} {ct:Index bP} {nx:Index (List Nat)} (hB:bk T R E = true) (ht:aM u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = ap)
    (hn : ∀ sx ∈ ap,ae u (W T) k (sx.map W).toFinset)
    (h:jc u T k t.cuts.length (t.cuts.length + t.kws.length) ap.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aU t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (bv (t.kws.map bD)) t.perms nx s hs = some hs_out) :
    ae u (W T) (k + 1) (s.map W).toFinset:=by
  have b:=bN hB
  unfold jc at h
  dsimp only at h
  cases hpre:ki s && !(mem1 T s)
  · simp only [hpre,Bool.not_false,↓reduceIte] at h;cases h
  · simp only [hpre,Bool.not_true,Bool.false_eq_true,↓reduceIte] at h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at hpre
    obtain ⟨ha,hT⟩:=hpre
    obtain ⟨nd,ndW⟩:=gt ha
    have lt:=(gO ha).2
    have hTm:W T ∉ s.map W:=by
      intro hm;obtain ⟨x,hx,e⟩:=List.mem_map.mp hm
      have:=ji (lt x hx) b.1 e;subst this
      have:mem1 x s = true:=List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
      rw [hT] at this;exact Bool.noConfusion this
    let cP:=s.map (k0 u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (aU t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst:cP.map Prod.fst = s:=by
      rw [List.map_map];exact (List.map_congr_left fun _ _=>rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ cP,cT u t.mts t.xts x:=by
      intro x hx
      obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hx
      exact jf u t.mts t.xts (lt w hw)
    apply gw ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop dG
    obtain ⟨a,ham,rfl⟩:=List.mem_map.mp ha'
    obtain ⟨c,hcm,rfl⟩:=List.mem_map.mp hb'
    have hac:a ≠ c:=fun h=>hab (by rw [h])
    have ha_ex : ∃ xa ∈ cP,xa.1 = a:=by
      rw [← hfst] at ham
      obtain ⟨xa,hxa,e⟩:=List.mem_map.mp ham
      exact ⟨xa,hxa,e⟩
    have hc_ex : ∃ xc ∈ cP,xc.1 = c:=by
      rw [← hfst] at hcm
      obtain ⟨xc,hxc,e⟩:=List.mem_map.mp hcm
      exact ⟨xc,hxc,e⟩
    obtain ⟨xa,hxa,exa⟩:=ha_ex
    obtain ⟨xc,hxc,exc⟩:=hc_ex
    have hne_xc:xa.1 ≠ xc.1:=by rw [exa,exc];exact hac
    have allM_eq:Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1:=rfl
    have hgo' : gz u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) ap.length ct (bv (t.kws.map bD)) t.perms nx
        s [] cP s (aL cP) 0 hs = some hs_out:=by rw [← allM_eq];exact h
    have hpairs:=iu cP s [] 0 hs hs_out hfst.symm hwinfo (dT u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW al hs' hs_r o ja jb},
        cT u t.mts t.xts (p1,u1,v1,k1) → cT u t.mts t.xts (p2,u2,v2,k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        ak u t.mts t.xts al (pW ++ bW) →
        bE u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) ap.length ct (bv (t.kws.map bD)) t.perms nx
          s p1 u1 v1 k1 p2 u2 v2 k2 al pW bW hs' = some hs_r →
        aH u o → W (nb o p1 p2) = bx d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        ae u (W T) k (bC (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset:=by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW al hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact fk ht hct hnx hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW,bW,al,hs',hs_r,hperm,hkR,hpk⟩ | ⟨pW,bW,al,hs',hs_r,hperm,hkR,hpk⟩
    · rw [hfst,List.nil_append,exa,exc] at hperm
      rw [exa,exc] at hpk
      have rp:(((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W):=by
        have e1:=(hperm.map W).erase (W a);simp only [List.map_cons,List.erase_cons_head] at e1
        have e2:=e1.erase (W c);simp only [List.erase_cons_head] at e2;exact e2.symm
      have lenr:(((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length:=by rw [rp.length_eq,List.length_map]
      have fits:(pW ++ bW).length + (bl ka + bl kb) ≤ k:=by
        have h:=dG;unfold ba at h
        cases ka <;> cases kb <;> simp only [aE,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have r:=runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (gN d a c) fits
      have e:(ba (s.map W) (W a) (W c) d ka kb).toFinset = (bC (pW ++ bW) a c (nb d a c) ka kb).toFinset:=by
        unfold ba bC;rw [gN];ext v;cases ka <;> cases kb <;> simp only [aE,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff]
      rw [e];exact r
    · rw [hfst,List.nil_append,exa,exc] at hperm
      rw [exa,exc] at hpk
      have rp:(((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W):=by
        have e:=((List.Perm.swap _ _ _).trans hperm).map W
        have e1:=e.erase (W a);simp only [List.map_cons,List.erase_cons_head] at e1
        have e2:=e1.erase (W c);simp only [List.erase_cons_head] at e2;exact e2.symm
      have lenr:(((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length:=by rw [rp.length_eq,List.length_map]
      have fits:(pW ++ bW).length + (bl kb + bl ka) ≤ k:=by
        have h:=dG;unfold ba at h
        cases ka <;> cases kb <;> simp only [aE,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have hfl:=gx hd
      have r:=runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [gN];exact (eW hd _ _).symm) fits
      have e:(ba (s.map W) (W a) (W c) d ka kb).toFinset = (bC (pW ++ bW) c a (nb (dm d) c a) kb ka).toFinset:=by
        unfold ba bC;rw [gN,eW hd];ext v;cases ka <;> cases kb <;> simp only [aE,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff,or_left_comm]
      rw [e];exact r
theorem c6 {u R T E t k ap} {ct:Index bP} {nx:Index (List Nat)} (hB:bk T R E = true) (ht:aM u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = ap)
    (hn : ∀ sx ∈ ap,ae u (W T) k (sx.map W).toFinset) :
    ∀ (Ws:List (List Nat)) (hs:List Nat),
    ci u T k t.cuts.length (t.cuts.length + t.kws.length) ap.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aU t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (bv (t.kws.map bD)) t.perms nx Ws hs = true →
    dj u T (k + 1) Ws
  | [],_,_,_,h=>by cases h
  | s :: ss,hs,hl,st,hst=>by
    unfold ci at hl
    cases h1:jc u T k t.cuts.length (t.cuts.length + t.kws.length) ap.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aU t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        ct (bv (t.kws.map bD)) t.perms nx s hs with
    | none=>rw [h1] at hl;cases hl
    | some hs' =>
      rw [h1] at hl;dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact kU hB ht hct hnx hn h1
      · exact c6 hB ht hct hnx hn ss hs' hl st hst
def gR (t:Tabs) (n0 n1 bT M N bc cp aA:Nat) (PM QM:List Nat):Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq bc (Nat.pow 2 t.xts.length) &&
  Nat.beq bT (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq cp (aU t.xts.length t.mts.length) &&
  Nat.beq aA (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def ep (u:Bool) (R:List Nat) (T:Nat) (E:List (Nat × Nat × Nat)) (t:Tabs)
    (n0 n1 bT M N bc cp aA:Nat) (PM QM:List Nat) (cuts:Index bP) (aK:Index gM):Prop :=
  bk T R E = true ∧ aM u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  bc = Nat.pow 2 t.xts.length ∧
  bT = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  cp = aU t.xts.length t.mts.length ∧
  aA = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  Index.flatten cuts = t.cuts ∧ aK = bv (t.kws.map bD)
theorem af {u R T E t n0 n1 bT M N bc cp aA PM QM cuts} (hB:bk T R E = true) (ht:aM u R T t)
    (hf:Index.flatten cuts = t.cuts)
    (hc:gR t n0 n1 bT M N bc cp aA PM QM = true) :
    ep u R T E t n0 n1 bT M N bc cp aA PM QM cuts (bv (t.kws.map bD)):=by
  simp only [gR,Bool.and_eq_true,beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,hM⟩,hN⟩,hpow⟩,hblk⟩,hrep⟩,hall⟩,hPM⟩,hQM⟩:=hc
  exact ⟨hB,ht,Nat.eq_of_beq_eq_true h0,Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM,Nat.eq_of_beq_eq_true hN,Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk,Nat.eq_of_beq_eq_true hrep,Nat.eq_of_beq_eq_true hall,
    hPM,hQM,hf,rfl⟩
theorem dH {u R T E t k ap Wpart n0 n1 nl bT M N bc cp aA PM QM cuts aK} {nx:Index (List Nat)}
    (hs:List Nat) (hC:ep u R T E t n0 n1 bT M N bc cp aA PM QM cuts aK)
    (hI:dj u T k ap) (hnl:nl = ap.length) (hnx:(Index.flatten nx) = ap)
    (h:ci u T k n0 n1 nl bT bc cp aA PM QM cuts aK t.perms nx Wpart hs = true) :
    dj u T (k + 1) Wpart:=by
  obtain ⟨hB,ht,e0,e1,_eM,_eN,epow,eblk,erep,eall,ePM,eQM,ecuts,ekwms⟩:=hC
  subst e0 e1 epow eblk erep eall ePM eQM ekwms hnl
  exact c6 hB ht ecuts hnx hI Wpart hs h
def jj (T:Nat) (x:Fin 6 → Bool):Bool:=T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def i5 (T:Nat):Nat:=if T.testBit 0 then T ^^^ bz else T
def an:List aG:=bf [0,1,2,3,4,5]
def ce (r:aQ) (i:Fin 6):Bool:=bit r (an.getD i.val zero)
theorem je:List.ofFn (fun i:Fin 6=>an.getD i.val zero) = an:=rfl
theorem i8 (r:aQ):List.ofFn (ce r) = an.map (bit r):=by rw [← je,List.map_ofFn];rfl
theorem iq : ∀ p:Fin 64,PEqualNP.MetaComplexity.tableIndex (fun i:Fin 6=>(p:Nat).testBit i) = p:=by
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
theorem el (r:aQ) (i:Fin 6):ce r i = r.val.testBit i.val:=by
  match i with
  | ⟨0,_⟩=>exact (au r (xN 0)).trans (eo 0 r)
  | ⟨1,_⟩=>exact (au r (xN 1)).trans (eo 1 r)
  | ⟨2,_⟩=>exact (au r (xN 2)).trans (eo 2 r)
  | ⟨3,_⟩=>exact (au r (xN 3)).trans (eo 3 r)
  | ⟨4,_⟩=>exact (au r (xN 4)).trans (eo 4 r)
  | ⟨5,_⟩=>exact (au r (xN 5)).trans (eo 5 r)
theorem gK (r:aQ):PEqualNP.MetaComplexity.tableIndex (ce r) = r.val:=by
  have he:ce r = fun i:Fin 6=>r.val.testBit i.val:=funext (el r)
  rw [he];exact iq r
theorem fr (T:Nat) : ∀ r:aQ,bit r (W T) = jj T (ce r):=by
  intro r;rw [au];simp only [jj,gK]
theorem gq (C:Circuit) (h:PEqualNP.MetaComplexity.FanInTwo C) (i:Nat) (r:aQ) :
    bit r ((bL C.gates an).getD i zero) = (C.wires (List.ofFn (ce r))).getD i false:=by
  rw [← gP,ez _ _ _ (fun g hg=>(h g hg).1),i8];rfl
def go (b0 b1 b2 b3 b4 b5:Bool):aQ :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64,Nat.mod_lt _ (by decide)⟩
theorem eR (b0 b1 b2 b3 b4 b5:Bool) (i:Fin 6) :
    ce (go b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0,_⟩=>b0 | ⟨1,_⟩=>b1 | ⟨2,_⟩=>b2 | ⟨3,_⟩=>b3 | ⟨4,_⟩=>b4 | ⟨5,_⟩=>b5):=by
  rw [el]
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
theorem fm (x:Fin 6 → Bool) :
    ce (go (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x:=by
  funext i;rw [eR]
  match i with
  | ⟨0,_⟩=>rfl | ⟨1,_⟩=>rfl | ⟨2,_⟩=>rfl | ⟨3,_⟩=>rfl | ⟨4,_⟩=>rfl | ⟨5,_⟩=>rfl
theorem fs {C:Circuit} {T:Nat} (h:PEqualNP.MetaComplexity.FanInTwo C)
    (heq:((bL C.gates an).getD C.output zero == W T) = true) :
    ∀ x:Fin 6 → Bool,C.eval (List.ofFn x) = jj T x:=by
  have heq' : (bL C.gates an).getD C.output zero = W T:=eq_of_beq heq
  intro x
  rw [← fm x]
  change (C.wires (List.ofFn (ce (go (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← gq C h C.output (go (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)),heq',fr]
theorem im {T_raw:Nat} {E} (hB:bk (if T_raw.testBit 0 then T_raw ^^^ bz else T_raw) [0,1,2,3,4,5] E = true)
    (u:Bool) (C:Circuit) (legal:PEqualNP.MetaComplexity.FanInTwo C)
    (mono:u = false → ∀ g ∈ C.gates,aT g = false)
    (h0:T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x:Fin 6 → Bool,C.eval (List.ofFn x) = jj T_raw x) :
    ∃ k,k ≤ C.gates.countP (fun g => !aT g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ bz else T_raw)) k an.toFinset:=by
  let Tp:=if T_raw.testBit 0 then T_raw ^^^ bz else T_raw
  have b:=bN hB
  have goalEq:(bL C.gates an).getD C.output zero = W T_raw:=by
    apply BitVec.eq_of_getLsbD_eq;intro j hj;let r:aQ:=⟨j,hj⟩
    exact (gq C legal C.output r).trans ((computes (ce r)).trans (fr T_raw r).symm)
  have hnorm:cr u (W T_raw) = W Tp:=by
    cases hb0:T_raw.testBit 0
    · have ht:Tp = T_raw:=by simp only [Tp,hb0,Bool.false_eq_true,ite_false]
      have hbw:bit 0 (W T_raw) = false:=(au 0 T_raw).trans hb0
      rw [ht,fL hbw]
    · have hu:u = true:=h0.resolve_left (by rw [hb0];exact (fun hh=>Bool.noConfusion hh))
      subst hu
      have ht:Tp = T_raw ^^^ bz:=by simp only [Tp,hb0,ite_true]
      have hbw:bit 0 (W T_raw) = true:=(au 0 T_raw).trans hb0
      rw [ht];unfold cr;simp only [hbw,Bool.true_and,ite_true]
      apply aX;intro r;rw [cm,au,au]
      have hfr:bz.testBit r.val = true:=by have:=r.isLt;revert r;decide +kernel
      rw [Nat.testBit_xor,hfr];cases T_raw.testBit r.val <;> rfl
  have out:=cY (u:=u) (bL C.gates an) C.output
  unfold cH at out
  rw [goalEq,hnorm] at out
  obtain ⟨k,S,hk,run,sub⟩:=it (u:=u) C.gates an legal mono b.2.2.2.2.2 (out.resolve_right (fun h=>h b.2.2.2.2.2))
  unfold an at sub
  rw [gl b.2.2.2.1] at sub
  have eq:S = an.toFinset:=by
    ext a;constructor
    · exact fun h=>List.mem_toFinset.mpr (sub a h)
    · intro ha;obtain ⟨r,s,hd,iso⟩:=b.2.2.2.2.1 a (List.mem_toFinset.mp ha);exact df run an a sub r s hd iso
  exact ⟨k,hk,eq ▸ run⟩
theorem gT {u:Bool} {T L:Nat} {E} (hB:bk T [0,1,2,3,4,5] E = true) (low:gr u [0,1,2,3,4,5] T L) :
    ∀ k,k < L → ¬Live u (W T) k an.toFinset:=by
  intro k small run
  have nd:an.Nodup:=(bN hB).2.2.1
  have steps:=e9 run an nd rfl
  obtain ⟨q,O,built,hit,_⟩:=dt (bQ (bN hB).2.2.2.2.2) steps (an.map ab) Reach.start (fun _ h=>Or.inl h)
  have cU:=low q O built hit
  omega
theorem gy (g:Gate) (hg:g.op = GateOp.and ∨ g.op = GateOp.or) (a b:List Bool)
    (hle : ∀ i,a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i=>a.getD i false) = true →
    g.op.eval (g.inputs.map fun i=>b.getD i false) = true:=by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval,List.all_eq_true,List.mem_map,id_eq];rintro h1 _ ⟨i,hi,rfl⟩;exact hle i (h1 _ ⟨i,hi,rfl⟩)
  · simp only [GateOp.eval,List.any_eq_true,List.mem_map,id_eq];rintro ⟨_,⟨i,hi,rfl⟩,h1⟩;exact ⟨_,⟨i,hi,rfl⟩,hle i h1⟩
theorem bB (gs:List Gate) (hgs : ∀ g ∈ gs,g.op = GateOp.and ∨ g.op = GateOp.or)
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
      exact gy g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma ck (gs:List Gate)
    (legal : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs,aT g = false) :
    ∀ g ∈ gs,g.op = GateOp.and ∨ g.op = GateOp.or:=by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have:=hno g hg
    simp only [aT,h,Bool.true_eq_false] at this
private lemma dF (gs:List Gate) (h:gs.countP aT = 1) :
    ∃ pre g post,gs = pre ++ g :: post ∧ aT g = true ∧
      (∀ x ∈ pre,aT x = false) ∧ (∀ x ∈ post,aT x = false):=by
  induction gs with
  | nil=>simp only [List.countP_nil] at h;exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg:aT g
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
      have hz0:gs.countP aT = 0:=by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx:aT x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma cF (gs:List Gate) (a:List Bool) :
    (gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) a).length = a.length + gs.length:=by
  induction gs generalizing a with
  | nil=>exact Nat.add_zero _
  | cons g gs ih=>simp only [List.foldl_cons,ih,List.length_append,List.length_cons,List.length_nil];omega
private lemma cE (p q:Nat) (hle:p &&& q = p) :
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
private lemma dV {wa wb:List Bool} {va vb:Bool} (dG:wa.length = wb.length)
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
private lemma cd (g:Gate) (hg:g.op = GateOp.not) {wa wb:List Bool}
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
private lemma ew (gs:List Gate) :
    gs.countP aT + gs.countP (fun q => !aT q) = gs.length:=by
  induction gs with
  | nil=>exact rfl
  | cons g gs ih =>
    rw [List.countP_cons,List.countP_cons]
    cases aT g <;> simp only [Bool.false_eq_true,Bool.not_false,Bool.not_true,ite_true,ite_false,List.length_cons] <;> omega
def kg (T p0 p1 p2 p3:Nat):Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
theorem ds {T Tp V p0 p1 p2 p3:Nat} {E} (hTp:Nat.beq (i5 T) Tp = true)
    (hnm:kg T p0 p1 p2 p3 = true)
    (hB:bk Tp [0,1,2,3,4,5] E = true)
    (hf:gr true [0,1,2,3,4,5] Tp (V - 2))
    {t:Nat} (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (jj T) t) (hlt:t < V):False:=by
  classical
  have hTpEq:(if T.testBit 0 then T ^^^ bz else T) = Tp:=Nat.eq_of_beq_eq_true hTp
  have hB' : bk (if T.testBit 0 then T ^^^ bz else T) [0,1,2,3,4,5] E = true:=hTpEq.symm ▸ hB
  simp only [kg,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0,hp1⟩,hp2⟩,hp3⟩,h01'⟩,h12'⟩,h23'⟩,ht0⟩,ht1⟩,ht2⟩,ht3⟩:=hnm
  have h01:p0 &&& p1 = p0:=Nat.eq_of_beq_eq_true h01'
  have h12:p1 &&& p2 = p1:=Nat.eq_of_beq_eq_true h12'
  have h23:p2 &&& p3 = p2:=Nat.eq_of_beq_eq_true h23'
  obtain ⟨C,legal,hs,correct⟩:=h
  change C.gates.length ≤ t at hs
  have twoNots:2 ≤ C.gates.countP aT:=by
    by_contra hlt2
    have hle1:C.gates.countP aT ≤ 1:=by omega
    let x:=fun p:Nat=>List.ofFn fun i:Fin 6=>p.testBit i
    have eval_bit : ∀ (p:Nat) (hp:p < 64),C.eval (x p) = T.testBit p:=by
      intro p hp
      rw [correct];unfold jj;have:=iq ⟨p,hp⟩;simp only at this;rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP aT) with h0 | hpos
    · have hno : ∀ g ∈ C.gates,aT g = false:=fun g hg=>Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw:(C.wires (x p1)).getD C.output false = true :=
        bB C.gates (ck C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (cE p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0:C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
    · have h1:C.gates.countP aT = 1:=by omega
      obtain ⟨pre,g,post,eqg,hgnot,hpre,hpost⟩:=dF C.gates h1
      have lgpre : ∀ q ∈ pre,q.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq=>legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost : ∀ q ∈ post,q.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq=>legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop:g.op = GateOp.not:=by cases hgo:g.op <;> simp only [aT,hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
      let stepW:=fun (w:List Bool) (q:Gate)=>w ++ [q.op.eval (q.inputs.map fun j=>w.getD j false)]
      let preW:=fun p:Nat=>pre.foldl stepW (x p)
      let gval:=fun p:Nat=>g.op.eval (g.inputs.map fun j=>(preW p).getD j false)
      have wsplit : ∀ p:Nat,C.wires (x p) = post.foldl stepW (preW p ++ [gval p]):=by
        intro p;unfold Circuit.wires;rw [eqg,List.foldl_append,List.foldl_cons]
      have hpre01 : ∀ i,(preW p0).getD i false = true → (preW p1).getD i false = true :=
        bB pre (ck pre lgpre hpre) (x p0) (x p1) rfl (cE p0 p1 h01)
      have hpre12 : ∀ i,(preW p1).getD i false = true → (preW p2).getD i false = true :=
        bB pre (ck pre lgpre hpre) (x p1) (x p2) rfl (cE p1 p2 h12)
      have hpre23 : ∀ i,(preW p2).getD i false = true → (preW p3).getD i false = true :=
        bB pre (ck pre lgpre hpre) (x p2) (x p3) rfl (cE p2 p3 h23)
      have l01:(preW p0).length = (preW p1).length:=by
        dsimp only [preW,stepW];rw [cF,cF];simp only [x,List.length_ofFn]
      have l23:(preW p2).length = (preW p3).length:=by
        dsimp only [preW,stepW];rw [cF,cF];simp only [x,List.length_ofFn]
      cases hv1:gval p1
      · have hv2:gval p2 = false:=by
          by_contra hv2t
          have h2t:gval p2 = true:=by cases hq:gval p2;exact absurd (by simp only [hq]) hv2t;rfl
          have:=cd g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this;exact Bool.noConfusion this
        have hv3:gval p3 = false:=by
          by_contra hv3t
          have h3t:gval p3 = true:=by cases hq:gval p3;exact absurd (by simp only [hq]) hv3t;rfl
          have:=cd g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this;exact Bool.noConfusion this
        have hstep23:=dV l23 hpre23 (hv2.trans hv3.symm)
        have hw:(C.wires (x p3)).getD C.output false = true:=by
          rw [wsplit p3]
          apply bB post (ck post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append,List.length_cons,List.length_nil,l23]) hstep23 C.output
          rw [← wsplit p2];exact (eval_bit p2 hp2).trans ht2
        have hq0:C.eval (x p3) = false:=(eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
      · have hv0:gval p0 = true:=cd g hgop hpre01 hv1
        have hstep01:=dV l01 hpre01 (hv0.trans hv1.symm)
        have hw:(C.wires (x p1)).getD C.output false = true:=by
          rw [wsplit p1]
          apply bB post (ck post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append,List.length_cons,List.length_nil,l01]) hstep01 C.output
          rw [← wsplit p0];exact (eval_bit p0 hp0).trans ht0
        have hq0:C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
  have hsum:=ew C.gates
  have lt:C.gates.countP (fun q => !aT q) < V - 2:=by omega
  obtain ⟨k,hk,run⟩:=im hB' true C legal (fun h=>Bool.noConfusion h) (Or.inr rfl) correct
  exact gT hB hf k (by omega) (hTpEq ▸ run)
def dQ (base:Nat):Nat → Nat → List Nat
  | 0,_=>[]
  | n + 1,w=>Nat.mod w base :: dQ base n (Nat.div w base)
def gA (base mF:Nat) (mG:List Nat):List Nat :=
  mG.flatMap (dQ base mF)
def eC (m i:Nat):Nat:=Nat.mod (Nat.div m (Nat.pow 16 i)) 16
def cu (c r:Nat):Bool :=
  bif Nat.blt c 2 then Nat.beq c 1
  else eS (xN (Nat.sub (Nat.div c 2) 1)) r ^^ eS c 0
def eD (m r:Nat):Nat :=
  Nat.mod ((List.range 6).foldl (fun q i =>
    q + (if cu (eC m i) r then Nat.pow 2 i else 0)) 0) 64

def dw (R:List Nat) (T:Nat) (R' : List Nat) (G d:Nat)
    (vs:List Nat) (m:Nat) (fl:Bool):Bool :=
  vs.all R.contains &&
  R.all (fun i=>let c:=eC m i
    (Nat.blt c 2 || R'.contains (Nat.sub (Nat.div c 2) 1)) &&
    (List.range 64).all (fun r=>eS (xN i) (eD m r) == cu c r)) &&
  (List.range 64).all (fun r=>let q:=eD m r;eS d q && ((eS T q ^^ fl) == eS G r))
theorem aR {R T R' E' G d k vs m fl} (b:bk G R' E' = true) (lo:gr true R' G k)
    (h:dw R T R' G d vs m fl = true):cB true R T (d,k,vs,fl):=by
  have bp:=bN b
  simp only [dw,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,
    List.contains_eq_mem,List.mem_range,decide_eq_true_eq,beq_iff_eq,fT] at h
  obtain ⟨⟨hv,hm⟩,ht⟩:=h
  let f:aQ → aQ:=fun r=>⟨eD m r,Nat.mod_lt _ (by decide)⟩
  have hd (r:aQ):bit (f r) (W d) = true:=(au _ _).trans (ht r.val r.isLt).1
  have hs : ∀ a ∈ bf R,A true ((bf R').map ab) (X f (ab a)):=by
    intro a ha
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    obtain ⟨hj,he⟩:=hm i hi
    let c:=eC m i
    change Nat.blt c 2 = true ∨ Nat.sub (Nat.div c 2) 1 ∈ R' at hj
    change ∀ r < 64,_ = cu c r at he
    cases hc:Nat.blt c 2 with
    | true =>
      refine Or.inr (Or.inl ⟨Nat.beq c 1,?_⟩)
      funext r
      change bit (f r) (W (xN i)) = Nat.beq c 1
      rw [au]
      exact (he r.val r.isLt).trans (by simp only [cu,hc,Bool.cond_true])
    | false =>
      have hj' := hj.resolve_left (fun hbad=>by rw [hc] at hbad;cases hbad)
      let j:=Nat.sub (Nat.div c 2) 1
      have av:A true ((bf R').map ab) (ab (W (xN j))) :=
        Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj'))
      have e:X f (ab (W (xN i))) = fun r=>bit r (W (xN j)) ^^ eS c 0:=by
        funext r
        change bit (f r) (W (xN i)) = (bit r (W (xN j)) ^^ eS c 0)
        rw [au,au]
        exact (he r.val r.isLt).trans (by simp only [cu,hc,Bool.cond_false,j,fT])
      rw [e]
      cases hp:eS c 0
      · simp only [Bool.xor_false]
        exact av
      · simp only [Bool.xor_true]
        exact bw rfl av
  have e:X f (ab (W T)) = if fl then eV (ab (W G)) else ab (W G):=by
    funext r
    have hr:=(ht r.val r.isLt).2
    change bit (f r) (W T) = _
    rw [au]
    cases fl
    · simp only [Bool.xor_false] at hr
      exact hr.trans (au _ _).symm
    · simp only [Bool.xor_true] at hr
      change T.testBit (eD m r.val) = !(bit r (W G))
      rw [au,← hr,Bool.not_not]
  refine ⟨⟨f,bf R',hd,hs,?_,?_⟩,hv⟩
  · rw [e]
    cases fl
    · exact bQ bp.2.2.2.2.2
    · intro hc
      apply bQ bp.2.2.2.2.2
      rw [← ch (ab (W G))]
      exact bM hc
  · rw [e]
    cases fl
    · exact lo
    · intro p O hp ha
      change A true O (eV (ab (W G))) at ha
      have hh:=bw rfl ha
      rw [ch] at hh
      exact lo p O hp hh
def U (b n:Nat) (ws:List Nat):List Nat:=gA b n ws
def WX (len b n:Nat) (ws:List Nat):Index Nat :=
  bv ((U b n ws).take len)
def fw (w:Nat):Nat × Nat × Nat :=
  (Nat.mod w 4,Nat.mod (Nat.div w 4) 8,Nat.mod (Nat.div w 32) 8)
def JC (base:Nat):Nat → Nat → List (Nat × List (Nat × Nat × Nat))
  | 0,_=>[]
  | fuel + 1,w =>
    let head:=Nat.mod w base
    let count:=Nat.mod head 8
    let ad:=Nat.div w base
    let gates:=(dQ 256 count ad).map fw
    (Nat.div head 8,gates) :: JC base fuel (Nat.div ad (Nat.pow 256 count))
def d1 (dict:Index Nat) (cU:Nat):List Nat → List Nat → List (List Nat)
  | [],acc=>[acc.reverse]
  | x :: xs,acc =>
    if Nat.blt x cU then d1 dict cU xs ((cX dict x).getD 0 :: acc)
    else
      let row:=acc.reverse
      row :: d1 dict cU xs ((row.take (Nat.sub x cU)).reverse)
def F (dict:Index Nat) (cU:Nat) (ws:List Nat):List (List Nat) :=
  d1 dict cU ws []
abbrev L:=dj true
abbrev B := @Index.leaf (List Nat)
abbrev Z:=fu true
theorem S {T R E t n0 n1 bT M N bc cp aA PM QM cuts aK k kT nl} {nx:Index (List Nat)}
    (hc:ep true R T E t n0 n1 bT M N bc cp aA PM QM cuts aK)
    (hp:L T k kT) (hn:nl = kT.length) (hx:Index.flatten nx = kT)
    (d:List (List Nat)) (hs:List Nat)
    (h:ci true T k n0 n1 nl bT bc cp aA PM QM cuts aK t.perms nx d hs = true) :
    L T (k + 1) d :=
  dH hs hc hp hn hx h
abbrev cg:=BinaryTree (Option Nat)
abbrev V (value:Nat):cg := .node (some value) .nil .nil
abbrev J (left right:cg):cg := .node none left right
def dk:Nat → Nat → List Nat → List cg → cg
  | 0,_,_,t :: _=>t
  | 0,_,_,[] => .nil
  | fuel + 1,w,xs,ts =>
    let ad:=Nat.div w 2
    if Nat.beq (Nat.mod w 2) 0 then
      match xs with
      | x :: more=>dk fuel ad more (V x :: ts)
      | [] => .nil
    else
      match ts with
      | r :: l :: more=>dk fuel ad xs (J l r :: more)
      | _ => .nil
def K (len shape b n:Nat) (ws:List Nat):cg :=
  dk len shape (U b n ws) []
def dY:cg → Nat → Nat × Nat
  | .nil,w=>(0,w)
  | .node (some v) _ _,w=>(v,w)
  | .node none l r,w =>
    if Nat.beq (Nat.mod w 2) 0 then dY l (Nat.div w 2) else dY r (Nat.div w 2)
def dq (eU:cg) (escape b:Nat):Nat → Nat → List Nat
  | 0,_=>[]
  | fuel + 1,w =>
    if Nat.ble w 1 then [] else
      let (v,ad):=dY eU w
      if Nat.beq v escape then Nat.mod ad b :: dq eU escape b fuel (Nat.div ad b)
      else v :: dq eU escape b fuel ad
def Y (eU:cg) (escape b:Nat) (ws:List Nat):List Nat :=
  ws.flatMap (dq eU escape b 512)
abbrev H R T (ss:List ah) := ∀ s ∈ ss,cB true R T s
theorem bU {R T}:H R T []:=fun _ h=>by cases h
theorem aS {R T s ss} (h:cB true R T s) (hs:H R T ss) :
    H R T (s :: ss):=by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact hs x hx
theorem jg {R T a b} (ha:H R T a) (hb:H R T b) :
    H R T (a ++ b):=by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact ha x hx
  · exact hb x hx
abbrev Bp T R E:=bk T R E = true
abbrev Lo R T k:=gr true R T k
abbrev Cf R T E (t:Tabs) q p n ct :=
  ep true R T E t q q (2 ^ n - 1) p n (2 ^ n) (aU n p) (2 ^ (p * n) - 1)
    (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) ct (Index.leaf [])
def ai (z:List ah):Index (Nat × List (Nat × Nat × Nat)) → Index bP
  | .nil => .nil
  | .node (.inl xs) _ _=>Index.leaf (xs.map (aW true z))
  | .node (.inr k) l r=>Index.branch k (ai z l) (ai z r)
abbrev IC := @Index.branch (Nat × List (Nat × Nat × Nat))
abbrev BC := @Index.leaf (Nat × List (Nat × Nat × Nat))
theorem I (z b):Index.flatten (ai z b) = (Index.flatten b).map (aW true z):=by
  induction b with
  | nil=>rfl
  | node tag l r hl hr =>
    cases tag with
    | inl xs=>rfl
    | inr k=>simp only [ai,Index.branch,Index.flatten,hl,hr,List.map_append]
def Wd:Index Nat:=WX 42 18446744073709551616 32 [0xfac8fac8fac8fac8f8f8f8f8f8f8f8f8f0f0f0f0f0f0f0f0eeeeeeeeeeeeeeeeeee0eee0eee0eee0ecececececececece0e0e0e0e0e0e0e0dcdcdcdcdcdcdcdccf8acf8acf8acf8acececececececececcccccccccccccccc8c8c8c8c8c8c8c8c0c0c0c0c0c0c0c0af8caf8caf8caf8caaaaaaaaaaaaaaaaa8a8a8a8a8a8a8a8a2a2a2a2a2a2a2a2a0a0a0a0a0a0a0a08c8c8c8c8c8c8c8c8a8a8a8a8a8a8a8a888888888888888855445544554455445050505050505050444444444444444430303030303030302a2a2a2a2a2a2a2a22222222222222220f0c0f0c0f0c0f0c0e0e0e0e0e0e0e0e0c0c0c0c0c0c0c0c0a0a0a0a0a0a0a0a00f000f000f000f0,0xffffffff00000000fffff0f0fffff0f0ffff0000ffff0000fff0fff0fff0fff0ffccffccffccffccff50ff50ff50ff50ff44ff44ff44ff44ff00ff00ff00ff00fcfcfcfcfcfcfcfcfafafafafafafafa]
def fD:=0xd8d8d8d8d8d8d8d8
def gW:List Nat:=[0,1,2]
def k4:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4)]
theorem kj:Bp fD gW k4:=by decide +kernel
def kk:List ah:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ix:H gW fD kk :=
  bU
def k3:=(BC [])
def mJ:=ai kk k3
def k5:Tabs:=((Index.flatten k3).map (aW true kk),[],[],[3,4,6,7],[0,1,2,5])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem k6:aM true gW fD k5 :=
  aD (ao ix (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kl:Cf gW fD k4 k5 0 4 4 mJ:=af kj k6 (I _ _) (by decide +kernel)
def k7:=F Wd 42 ((U 32 102 [0x76b1]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mI:Lo gW fD 3:=by
  have f2:=S kl (nx:=B []) (nl:=0) (Z fD 1) rfl rfl
  have q2:L fD 2 k7:=(f2 k7 (U 2 512 []) (by decide +kernel))
  exact aj kj q2 (by decide +kernel)
def fE:=0xb8b8b8b8b8b8b8b8
def h7:List Nat:=[0,1,2]
def lI:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4)]
theorem kA:Bp fE h7 lI:=by decide +kernel
def kB:List ah:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iC:H h7 fE kB :=
  bU
def lH:=(BC [])
def mO:=ai kB lH
def lJ:Tabs:=((Index.flatten lH).map (aW true kB),[],[],[3,4,5,7],[0,1,2,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lK:aM true h7 fE lJ :=
  aD (ao iC (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kC:Cf h7 fE lI lJ 0 4 4 mO:=af kA lK (I _ _) (by decide +kernel)
def lL:=F Wd 42 ((U 32 102 [0x76b1]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mN:Lo h7 fE 3:=by
  have f2:=S kC (nx:=B []) (nl:=0) (Z fE 1) rfl rfl
  have q2:L fE 2 lL:=(f2 lL (U 2 512 []) (by decide +kernel))
  exact aj kA q2 (by decide +kernel)
def eI:=0x2424242424242424
def ib:List Nat:=[0,1,2]
def lP:List (Nat × Nat × Nat):=[(0,2,3),(1,0,2),(2,1,5)]
theorem iE:Bp eI ib lP:=by decide +kernel
def kE:List ah:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iF:H ib eI kE :=
  bU
def lO:=(BC [])
def mQ:=ai kE lO
def lR:Tabs:=((Index.flatten lO).map (aW true kE),[],[[],[1,0,1]],[2,5],[0,1,3,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lS:aM true ib eI lR :=
  aD (ao iF (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fF:Cf ib eI lP lR 0 2 6 mQ:=af iE lS (I _ _) (by decide +kernel)
def nr:cg:=K 41 0x1cb9327c4c8 64 682 [0x15a9171640d2c71850c180e0bab2b79d]
def iG:=F Wd 42 (Y nr 58 64 [0x46642f59e96ef665259e17efcea26])
def mR:=(B iG)
def iH:=F Wd 42 (Y nr 58 64 [0x2e1473eb3db33dc59e82cf4ccf5e])
def mS:=(B iH)
def lT:=F Wd 42 ((U 32 102 [0x76b1]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lQ:Lo ib eI 5:=by
  have f2:=S fF (nx:=B []) (nl:=0) (Z eI 1) rfl rfl
  have q2:L eI 2 iG:=(f2 iG (U 2 512 []) (by decide +kernel))
  have e2:8 = iG.length:=by decide +kernel
  have f3:=S fF (nx:=mR) q2 e2 rfl
  have q3:L eI 3 iH:=(f3 iH (U 16 128 [0x41d4a680b7]) (by decide +kernel))
  have e3:7 = iH.length:=by decide +kernel
  have f4:=S fF (nx:=mS) q3 e3 rfl
  have q4:L eI 4 lT:=(f4 lT (U 16 128 [0x91ca70648253]) (by decide +kernel))
  exact aj iE q4 (by decide +kernel)
def ff:=0xdbc8dbc8dbc8dbc8
def gE:List Nat:=[0,1,2,3]
def lV:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,0,8)]
theorem kF:Bp ff gE lV:=by decide +kernel
def lZ:List ah:=[(0xff00,5,[0,1,2],true)]
def kG:List ah:=lZ
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iI:H gE ff kG :=
  (show H gE ff lZ from aS (aR (m:=0x1642) iE lQ (by decide +kernel)) (bU))
def lU:=(BC (JC 16 13 0x4714614514414314214114012312212112010))
def mU:=ai kG lU
def lW:Tabs:=((Index.flatten lU).map (aW true kG),[],[],[3,6,7,8,9,11,12,14,15],[0,1,2,4,5,10,13])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lX:aM true gE ff lW :=
  aD (ao iI (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kH:Cf gE ff lV lW 13 9 7 mU:=af kF lX (I _ _) (by decide +kernel)
def lY:=F Wd 42 ((U 64 85 [0x89d551]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mT:Lo gE ff 6:=by
  have f5:=S kH (nx:=B []) (nl:=0) (Z ff 4) rfl rfl
  have q5:L ff 5 lY:=(f5 lY (U 16 128 [0xcba9000087654321]) (by decide +kernel))
  exact aj kF q5 (by decide +kernel)
def eJ:=0x7676767676767676
def ic:List Nat:=[0,1,2]
def l3:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem fg:Bp eJ ic l3:=by decide +kernel
def kI:List ah:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iJ:H ic eJ kI :=
  bU
def l0:=(BC [])
def mV:=ai kI l0
def l4:Tabs:=((Index.flatten l0).map (aW true kI),[],[[],[0]],[1,2,4,5,6],[0,3,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem l5:aM true ic eJ l4 :=
  aD (ao iJ (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fG:Cf ic eJ l3 l4 0 5 3 mV:=af fg l5 (I _ _) (by decide +kernel)
def ns:cg:=K 15 0x7914 64 682 [0x81d607455eaa]
def iK:=F Wd 42 ((U 32 102 [0x311]).take 2)
def mW:=(B iK)
def iL:=F Wd 42 (Y ns 58 64 [0xfc893])
def mX:=(B iL)
def l6:=F Wd 42 ((U 32 102 [0x76b1]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gF:Lo ic eJ 4:=by
  have f1:=S fG (nx:=B []) (nl:=0) (Z eJ 0) rfl rfl
  have q1:L eJ 1 iK:=(f1 iK (U 2 512 []) (by decide +kernel))
  have e1:1 = iK.length:=by decide +kernel
  have f2:=S fG (nx:=mW) q1 e1 rfl
  have q2:L eJ 2 iL:=(f2 iL (U 2 512 [0x1]) (by decide +kernel))
  have e2:2 = iL.length:=by decide +kernel
  have f3:=S fG (nx:=mX) q2 e2 rfl
  have q3:L eJ 3 l6:=(f3 l6 (U 4 256 [0x39]) (by decide +kernel))
  exact aj fg q3 (by decide +kernel)
def eK:=0x1212121212121212
def ie:List Nat:=[0,1,2]
def l8:List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,0,4)]
theorem kJ:Bp eK ie l8:=by decide +kernel
def kK:List ah:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iM:H ie eK kK :=
  bU
def l7:=(BC [])
def mZ:=ai kK l7
def l9:Tabs:=((Index.flatten l7).map (aW true kK),[],[[],[1,0,1]],[1,4],[0,2,3,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mc:aM true ie eK l9 :=
  aD (ao iM (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fH:Cf ie eK l8 l9 0 2 6 mZ:=af kJ mc (I _ _) (by decide +kernel)
def nt:cg:=K 17 0x1d264 64 682 [0x15707aa175117a]
def iN:=F Wd 42 ((U 64 85 [0x2172a1c5]).take 5)
def m5:=(B iN)
def iO:=F Wd 42 (Y nt 58 64 [0x27abbc])
def m6:=(B iO)
def md:=F Wd 42 ((U 32 102 [0x76b1]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mY:Lo ie eK 4:=by
  have f1:=S fH (nx:=B []) (nl:=0) (Z eK 0) rfl rfl
  have q1:L eK 1 iN:=(f1 iN (U 2 512 []) (by decide +kernel))
  have e1:2 = iN.length:=by decide +kernel
  have f2:=S fH (nx:=m5) q1 e1 rfl
  have q2:L eK 2 iO:=(f2 iO (U 2 512 [0x2]) (by decide +kernel))
  have e2:2 = iO.length:=by decide +kernel
  have f3:=S fH (nx:=m6) q2 e2 rfl
  have q3:L eK 3 md:=(f3 md (U 4 256 [0x93]) (by decide +kernel))
  exact aj kJ q3 (by decide +kernel)
def fh:=0x1312131213121312
def gG:List Nat:=[0,1,2,3]
def mf:List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
theorem kL:Bp fh gG mf:=by decide +kernel
def mj:List ah:=[(0x3333,4,[0,2,3],false)]
def kM:List ah:=mj
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iP:H gG fh kM :=
  (show H gG fh mj from aS (aR (m:=0x6402) fg gF (by decide +kernel)) (bU))
def me:=(BC (JC 16 5 0x4714514314110))
def m8:=ai kM me
def mg:Tabs:=((Index.flatten me).map (aW true kM),[],[],[1,4,8,9,12],[0,2,3,5,6,7,10,11,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mh:aM true gG fh mg :=
  aD (ao iP (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kN:Cf gG fh mf mg 5 5 11 m8:=af kL mh (I _ _) (by decide +kernel)
def mi:=F Wd 42 ((U 64 85 [0x89d551]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem m7:Lo gG fh 5:=by
  have f4:=S kN (nx:=B []) (nl:=0) (Z fh 3) rfl rfl
  have q4:L fh 4 mi:=(f4 mi (U 8 170 [0x23000440]) (by decide +kernel))
  exact aj kL q4 (by decide +kernel)
def eL:=0x6060606060606060
def ig:List Nat:=[0,1,2]
def ml:List (Nat × Nat × Nat):=[(0,4,5),(1,4,6),(2,1,5)]
theorem iQ:Bp eL ig ml:=by decide +kernel
def kO:List ah:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iR:H ig eL kO :=
  bU
def mk:=(BC [])
def m9:=ai kO mk
def mn:Tabs:=((Index.flatten mk).map (aW true kO),[],[[],[0]],[5,6],[0,1,2,3,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mo:aM true ig eL mn :=
  aD (ao iR (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fI:Cf ig eL ml mn 0 2 6 m9:=af iQ mo (I _ _) (by decide +kernel)
def nu:cg:=K 17 0x1d264 64 682 [0x1d4c9a9544e1fa]
def iS:=F Wd 42 ((U 64 85 [0x133aa247]).take 5)
def na:=(B iS)
def iT:=F Wd 42 (Y nu 58 64 [0x3cabf4])
def ne:=(B iT)
def mq:=F Wd 42 ((U 32 102 [0x76b1]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mm:Lo ig eL 4:=by
  have f1:=S fI (nx:=B []) (nl:=0) (Z eL 0) rfl rfl
  have q1:L eL 1 iS:=(f1 iS (U 2 512 []) (by decide +kernel))
  have e1:2 = iS.length:=by decide +kernel
  have f2:=S fI (nx:=na) q1 e1 rfl
  have q2:L eL 2 iT:=(f2 iT (U 2 512 [0x2]) (by decide +kernel))
  have e2:2 = iT.length:=by decide +kernel
  have f3:=S fI (nx:=ne) q2 e2 rfl
  have q3:L eL 3 mq:=(f3 mq (U 4 256 [0x39]) (by decide +kernel))
  exact aj iQ q3 (by decide +kernel)
def d4:=0x7360736073607360
def gH:List Nat:=[0,1,2,3]
def mt:List (Nat × Nat × Nat):=[(0,4,5),(1,4,6),(2,1,5),(3,0,8)]
theorem kP:Bp d4 gH mt:=by decide +kernel
def mx:List ah:=[(0x5555,3,[1,2,3],false),(0xf0f0,4,[0,1,3],false),(0xff,4,[0,1,2],false)]
def kQ:List ah:=mx
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iU:H gH d4 kQ :=
  (show H gH d4 mx from aS (aR (m:=0x6420) kj mI (by decide +kernel)) (aS (aR (m:=0x6142) fg gF (by decide +kernel)) (aS (aR (m:=0x642) iQ mm (by decide +kernel)) (bU))))
def mr:=(BC (JC 32 5 0x10023a51528))
def ng:=ai kQ mr
def mu:Tabs:=((Index.flatten mr).map (aW true kQ),[],[[]],[5,6,8,9,12,13,14],[0,1,2,3,4,7,10,11,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mv:aM true gH d4 mu :=
  aD (ao iU (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fJ:Cf gH d4 mt mu 5 7 9 ng:=af kP mv (I _ _) (by decide +kernel)
def nw:cg:=K 23 0x7c89c8 64 682 [0x8dc64889546ceaa95d]
def iV:=F Wd 42 ((U 64 85 [0x2376c899551]).take 7)
def nh:=(B iV)
def iW:=F Wd 42 (Y nw 58 64 [0x48e63e9a6527])
def ni:=(B iW)
def mw:=F Wd 42 ((U 64 85 [0x89d551]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nf:Lo gH d4 6:=by
  have f3:=S fJ (nx:=B []) (nl:=0) (Z d4 2) rfl rfl
  have q3:L d4 3 iV:=(f3 iV (U 2 512 []) (by decide +kernel))
  have e3:2 = iV.length:=by decide +kernel
  have f4:=S fJ (nx:=nh) q3 e3 rfl
  have q4:L d4 4 iW:=(f4 iW (U 8 170 [0x889166]) (by decide +kernel))
  have e4:3 = iW.length:=by decide +kernel
  have f5:=S fJ (nx:=ni) q4 e4 rfl
  have q5:L d4 5 mw:=(f5 mw (U 8 170 [0x927900024900000af3]) (by decide +kernel))
  exact aj kP q5 (by decide +kernel)
def eM:=0x4646464646464646
def ii:List Nat:=[0,1,2]
def mA:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem kR:Bp eM ii mA:=by decide +kernel
def kS:List ah:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iX:H ii eM kS :=
  bU
def my:=(BC [])
def nm:=ai kS my
def mB:Tabs:=((Index.flatten my).map (aW true kS),[],[[]],[1,2,6],[0,3,4,5,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mC:aM true ii eM mB :=
  aD (ao iX (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fK:Cf ii eM mA mB 0 3 5 nm:=af kR mC (I _ _) (by decide +kernel)
def ny:cg:=K 21 0x1f2164 64 682 [0xe30706a551ea175a]
def iY:=F Wd 42 ((U 64 85 [0x1a46a54c]).take 5)
def nn:=(B iY)
def iZ:=F Wd 42 (Y ny 58 64 [0x1466df6d76c7])
def np:=(B iZ)
def mD:=F Wd 42 ((U 32 102 [0x76b1]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nj:Lo ii eM 4:=by
  have f1:=S fK (nx:=B []) (nl:=0) (Z eM 0) rfl rfl
  have q1:L eM 1 iY:=(f1 iY (U 2 512 []) (by decide +kernel))
  have e1:2 = iY.length:=by decide +kernel
  have f2:=S fK (nx:=nn) q1 e1 rfl
  have q2:L eM 2 iZ:=(f2 iZ (U 2 512 [0x2]) (by decide +kernel))
  have e2:4 = iZ.length:=by decide +kernel
  have f3:=S fK (nx:=np) q2 e2 rfl
  have q3:L eM 3 mD:=(f3 mD (U 4 256 [0x72]) (by decide +kernel))
  exact aj kR q3 (by decide +kernel)
def dx:=0x4746474647464746
def ea:List Nat:=[0,1,2,3]
def jl:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
theorem gX:Bp dx ea jl:=by decide +kernel
def jo:List ah:=[(0xf0f,4,[0,1,3],false)]
def gY:List ah:=jo
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gZ:H ea dx gY :=
  (show H ea dx jo from aS (aR (m:=0x6042) fg gF (by decide +kernel)) (bU))
def jk:=(BC (JC 16 5 0x4714510431411))
def k9:=ai gY jk
def jm:Tabs:=((Index.flatten jk).map (aW true gY),[],[],[1,2,6,8,9,10,14],[0,3,4,5,7,11,12,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem km:aM true ea dx jm :=
  aD (ao gZ (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iy:Cf ea dx jl jm 5 7 9 k9:=af gX km (I _ _) (by decide +kernel)
def jn:=F Wd 42 ((U 64 85 [0x89d551]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem k8:Lo ea dx 5:=by
  have f4:=S iy (nx:=B []) (nl:=0) (Z dx 3) rfl rfl
  have q4:L dx 4 jn:=(f4 jn (U 8 170 [0x4a3488]) (by decide +kernel))
  exact aj gX q4 (by decide +kernel)
def da:=0x2828282828282828
def fc:List Nat:=[0,1,2]
def jq:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,1,5)]
theorem g0:Bp da fc jq:=by decide +kernel
def g1:List ah:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem g2:H fc da g1 :=
  bU
def jp:=(BC [])
def lc:=ai g1 jp
def jr:Tabs:=((Index.flatten jp).map (aW true g1),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kn:aM true fc da jr :=
  aD (ao g2 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem eE:Cf fc da jq jr 0 2 6 lc:=af g0 kn (I _ _) (by decide +kernel)
def fY:=F Wd 42 ((U 64 85 [0xe2ea141]).take 5)
def ld:=(B fY)
def fZ:=F Wd 42 ((U 64 85 [0x1d44ba95441]).take 7)
def lf:=(B fZ)
def js:=F Wd 42 ((U 32 102 [0x76b1]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lb:Lo fc da 4:=by
  have f1:=S eE (nx:=B []) (nl:=0) (Z da 0) rfl rfl
  have q1:L da 1 fY:=(f1 fY (U 2 512 []) (by decide +kernel))
  have e1:2 = fY.length:=by decide +kernel
  have f2:=S eE (nx:=ld) q1 e1 rfl
  have q2:L da 2 fZ:=(f2 fZ (U 2 512 [0x2]) (by decide +kernel))
  have e2:2 = fZ.length:=by decide +kernel
  have f3:=S eE (nx:=lf) q2 e2 rfl
  have q3:L da 3 js:=(f3 js (U 4 256 [0x39]) (by decide +kernel))
  exact aj g0 q3 (by decide +kernel)
def dy:=0x3f283f283f283f28
def ec:List Nat:=[0,1,2,3]
def ju:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
theorem g3:Bp dy ec ju:=by decide +kernel
def jx:List ah:=[(0xaaaa,4,[1,2,3],false)]
def g4:List ah:=jx
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem g5:H ec dy g4 :=
  (show H ec dy jx from aS (aR (m:=0x6421) fg gF (by decide +kernel)) (bU))
def jt:=(BC (JC 16 1 0x0))
def lh:=ai g4 jt
def jv:Tabs:=((Index.flatten jt).map (aW true g4),[],[],[3,5,8,9,10,11,12,13],[0,1,2,4,6,7,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ko:aM true ec dy jv :=
  aD (ao g5 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iz:Cf ec dy ju jv 1 8 8 lh:=af g3 ko (I _ _) (by decide +kernel)
def jw:=F Wd 42 ((U 64 85 [0x89d551]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lg:Lo ec dy 5:=by
  have f4:=S iz (nx:=B []) (nl:=0) (Z dy 3) rfl rfl
  have q4:L dy 4 jw:=(f4 jw (U 2 512 [0x0]) (by decide +kernel))
  exact aj g3 q4 (by decide +kernel)
def db:=0x4848484848484848
def fd:List Nat:=[0,1,2]
def jz:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,2,6)]
theorem f0:Bp db fd jz:=by decide +kernel
def g6:List ah:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem g7:H fd db g6 :=
  bU
def jy:=(BC [])
def li:=ai g6 jy
def jB:Tabs:=((Index.flatten jy).map (aW true g6),[],[[],[1,0,1]],[3,6],[0,1,2,4,5,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kp:aM true fd db jB :=
  aD (ao g7 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem eF:Cf fd db jz jB 0 2 6 li:=af f0 kp (I _ _) (by decide +kernel)
def ga:=F Wd 42 ((U 64 85 [0x132ea202]).take 5)
def lj:=(B ga)
def gb:=F Wd 42 ((U 64 85 [0x1d54ba95442]).take 7)
def lk:=(B gb)
def jC:=F Wd 42 ((U 32 102 [0x76b1]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jA:Lo fd db 4:=by
  have f1:=S eF (nx:=B []) (nl:=0) (Z db 0) rfl rfl
  have q1:L db 1 ga:=(f1 ga (U 2 512 []) (by decide +kernel))
  have e1:2 = ga.length:=by decide +kernel
  have f2:=S eF (nx:=lj) q1 e1 rfl
  have q2:L db 2 gb:=(f2 gb (U 2 512 [0x2]) (by decide +kernel))
  have e2:2 = gb.length:=by decide +kernel
  have f3:=S eF (nx:=lk) q2 e2 rfl
  have q3:L db 3 jC:=(f3 jC (U 4 256 [0x39]) (by decide +kernel))
  exact aj f0 q3 (by decide +kernel)
def cM:=0x4f484f484f484f48
def ed:List Nat:=[0,1,2,3]
def jE:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,0,8)]
theorem g8:Bp cM ed jE:=by decide +kernel
def jH:List ah:=[(0x5555,3,[1,2,3],false),(0xcccc,4,[0,2,3],false),(0xff,4,[0,1,2],false)]
def g9:List ah:=jH
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem hA:H ed cM g9 :=
  (show H ed cM jH from aS (aR (m:=0x6420) kA mN (by decide +kernel)) (aS (aR (m:=0x6412) fg gF (by decide +kernel)) (aS (aR (m:=0x642) f0 jA (by decide +kernel)) (bU))))
def jD:=(BC (JC 32 5 0x10023a51528))
def lm:=ai g9 jD
def jF:Tabs:=((Index.flatten jD).map (aW true g9),[],[[]],[3,6,8,9,10,11,14],[0,1,2,4,5,7,12,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kq:aM true ed cM jF :=
  aD (ao hA (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem eG:Cf ed cM jE jF 5 7 9 lm:=af g8 kq (I _ _) (by decide +kernel)
def mK:cg:=K 25 0x1f22788 64 682 [0x2a9a4822551509eadadd]
def gc:=F Wd 42 ((U 64 85 [0x91d56b89d511]).take 8)
def ln:=(B gc)
def gd:=F Wd 42 (Y mK 58 64 [0x5f4ce53f652e])
def lp:=(B gd)
def jG:=F Wd 42 ((U 64 85 [0x89d551]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ll:Lo ed cM 6:=by
  have f3:=S eG (nx:=B []) (nl:=0) (Z cM 2) rfl rfl
  have q3:L cM 3 gc:=(f3 gc (U 2 512 []) (by decide +kernel))
  have e3:2 = gc.length:=by decide +kernel
  have f4:=S eG (nx:=ln) q3 e3 rfl
  have q4:L cM 4 gd:=(f4 gd (U 8 170 [0x889166]) (by decide +kernel))
  have e4:3 = gd.length:=by decide +kernel
  have f5:=S eG (nx:=lp) q4 e4 rfl
  have q5:L cM 5 jG:=(f5 jG (U 8 170 [0x92790000002492bcc0000]) (by decide +kernel))
  exact aj g8 q5 (by decide +kernel)
def dc:=0x5252525252525252
def fe:List Nat:=[0,1,2]
def jJ:List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,0,4)]
theorem hD:Bp dc fe jJ:=by decide +kernel
def hF:List ah:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem hG:H fe dc hF :=
  bU
def jI:=(BC [])
def lr:=ai hF jI
def jK:Tabs:=((Index.flatten jI).map (aW true hF),[],[[]],[1,4,6],[0,2,3,5,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ks:aM true fe dc jK :=
  aD (ao hG (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem eH:Cf fe dc jJ jK 0 3 5 lr:=af hD ks (I _ _) (by decide +kernel)
def mL:cg:=K 21 0x1f2164 64 682 [0xf2c50aa751ea1795]
def ge:=F Wd 42 ((U 64 85 [0x1e46a74f]).take 5)
def ls:=(B ge)
def gf:=F Wd 42 (Y mL 58 64 [0x1466cf6d76c7])
def lu:=(B gf)
def jL:=F Wd 42 ((U 32 102 [0x76b1]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lq:Lo fe dc 4:=by
  have f1:=S eH (nx:=B []) (nl:=0) (Z dc 0) rfl rfl
  have q1:L dc 1 ge:=(f1 ge (U 2 512 []) (by decide +kernel))
  have e1:2 = ge.length:=by decide +kernel
  have f2:=S eH (nx:=ls) q1 e1 rfl
  have q2:L dc 2 gf:=(f2 gf (U 2 512 [0x2]) (by decide +kernel))
  have e2:4 = gf.length:=by decide +kernel
  have f3:=S eH (nx:=lu) q2 e2 rfl
  have q3:L dc 3 jL:=(f3 jL (U 4 256 [0x36]) (by decide +kernel))
  exact aj hD q3 (by decide +kernel)
def dz:=0x5352535253525352
def ee:List Nat:=[0,1,2,3]
def jN:List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
theorem hH:Bp dz ee jN:=by decide +kernel
def jQ:List ah:=[(0x3333,4,[0,2,3],false)]
def hJ:List ah:=jQ
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem hK:H ee dz hJ :=
  (show H ee dz jQ from aS (aR (m:=0x6402) fg gF (by decide +kernel)) (bU))
def jM:=(BC (JC 16 5 0x4714510431411))
def lw:=ai hJ jM
def jO:Tabs:=((Index.flatten jM).map (aW true hJ),[],[],[1,4,6,8,9,12,14],[0,2,3,5,7,10,11,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kt:aM true ee dz jO :=
  aD (ao hK (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iA:Cf ee dz jN jO 5 7 9 lw:=af hH kt (I _ _) (by decide +kernel)
def jP:=F Wd 42 ((U 64 85 [0x89d551]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lv:Lo ee dz 5:=by
  have f4:=S iA (nx:=B []) (nl:=0) (Z dz 3) rfl rfl
  have q4:L dz 4 jP:=(f4 jP (U 8 170 [0x8d2488]) (by decide +kernel))
  exact aj hH q4 (by decide +kernel)
def dd:=0x5248524852485248
def ef:List Nat:=[0,1,2,3]
def jS:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem hL:Bp dd ef jS:=by decide +kernel
def jV:List ah:=[(0xaaaa,4,[1,2,3],false),(0x3333,4,[0,2,3],false),(0xcccc,4,[0,2,3],false),(0xf0f,4,[0,1,3],false),(0xff,4,[0,1,2],false),(0xff00,4,[0,1,2],false)]
def hO:List ah:=jV
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem hR:H ef dd hO :=
  (show H ef dd jV from aS (aR (m:=0x6421) kJ mY (by decide +kernel)) (aS (aR (m:=0x6402) iQ mm (by decide +kernel)) (aS (aR (m:=0x6412) kR nj (by decide +kernel)) (aS (aR (m:=0x6042) g0 lb (by decide +kernel)) (aS (aR (m:=0x642) f0 jA (by decide +kernel)) (aS (aR (m:=0x1642) hD lq (by decide +kernel)) (bU)))))))
def jR:=(BC (JC 64 6 0xa20418200))
def ly:=ai hO jR
def jT:Tabs:=((Index.flatten jR).map (aW true hO),[],[[]],[3,6,9,12,14],[0,1,2,4,5,7,8,10,11,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ku:aM true ef dd jT :=
  aD (ao hR (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gg:Cf ef dd jS jT 6 5 11 ly:=af hL ku (I _ _) (by decide +kernel)
def gh:=F Wd 42 ((U 64 85 [0x22755441]).take 5)
def lz:=(B gh)
def jU:=F Wd 42 ((U 64 85 [0x89d551]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lx:Lo ef dd 7:=by
  have f5:=S gg (nx:=B []) (nl:=0) (Z dd 4) rfl rfl
  have q5:L dd 5 gh:=(f5 gh (U 8 170 [0x296c00b642]) (by decide +kernel))
  have e5:1 = gh.length:=by decide +kernel
  have f6:=S gg (nx:=lz) q5 e5 rfl
  have q6:L dd 6 jU:=(f6 jU (U 8 170 [0x8aa6596591441820c1]) (by decide +kernel))
  exact aj hL q6 (by decide +kernel)
def dA:=0xacb0acb0acb0acb0
def eg:List Nat:=[0,1,2,3]
def jX:List (Nat × Nat × Nat):=[(0,6,7),(1,4,6),(2,0,4),(3,2,10)]
theorem hS:Bp dA eg jX:=by decide +kernel
def j0:List ah:=[(0x5555,5,[1,2,3],false)]
def hU:List ah:=j0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem hV:H eg dA hU :=
  (show H eg dA j0 from aS (aR (m:=0x6420) iE lQ (by decide +kernel)) (bU))
def jW:=(BC (JC 16 13 0x4714614514414314214114012312212112010))
def lB:=ai hU jW
def jY:Tabs:=((Index.flatten jW).map (aW true hU),[],[],[4,5,7,10,11,13,15],[0,1,2,3,6,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kv:aM true eg dA jY :=
  aD (ao hV (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iB:Cf eg dA jX jY 13 7 9 lB:=af hS kv (I _ _) (by decide +kernel)
def jZ:=F Wd 42 ((U 64 85 [0x89d551]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lA:Lo eg dA 6:=by
  have f5:=S iB (nx:=B []) (nl:=0) (Z dA 4) rfl rfl
  have q5:L dA 5 jZ:=(f5 jZ (U 16 128 [0xcba98765432100000000000000]) (by decide +kernel))
  exact aj hS q5 (by decide +kernel)
def cq:=0x534f5248534f5248
def dW:List Nat:=[0,1,2,3,4]
def j2:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,0,16)]
theorem hX:Bp cq dW j2:=by decide +kernel
def j5:List ah:=[(0x55555555,6,[1,2,3,4],false),(0xaaaaaaaa,5,[1,2,3,4],false),(0x33333333,6,[0,2,3,4],false),(0xcccccccc,5,[0,2,3,4],false),(0xf0f0f0f,5,[0,1,3,4],false),(0xff00ff,6,[0,1,2,4],false),(0xff00ff00,5,[0,1,2,4],false),(0xffff,7,[0,1,2,3],false)]
def j6:List ah:=[(0xffff0000,6,[0,1,2,3],true)]
def hY:List ah:=(j5 ++ j6)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem h6:H dW cq hY :=
  (jg (show H dW cq j5 from aS (aR (m:=0x86420) kF mT (by decide +kernel)) (aS (aR (m:=0x86421) kL m7 (by decide +kernel)) (aS (aR (m:=0x86402) kP nf (by decide +kernel)) (aS (aR (m:=0x86412) gX k8 (by decide +kernel)) (aS (aR (m:=0x86042) g3 lg (by decide +kernel)) (aS (aR (m:=0x80642) g8 ll (by decide +kernel)) (aS (aR (m:=0x81642) hH lv (by decide +kernel)) (aS (aR (m:=0x8642) hL lx (by decide +kernel)) (bU))))))))) (show H dW cq j6 from aS (aR (m:=0x18642) hS lA (by decide +kernel)) (bU)))
def j1:=(IC 32 (IC 16 (BC (JC 64 16 0x68e59f966e597947e51b945e513943e50b941e503923e48b921e78)) (BC (JC 64 16 0x8b21eb0a21507a8b22ea150ba8641ea051ba80861001af96ae5a79))) (IC 16 (BC (JC 128 16 0x8065751240e8848b4b16952ca2594cb291650243060449002451242a48889101)) (IC 16 (BC (JC 128 16 0x46228c05160c5b3ba8669751a8aea2591d229945524205960a1a923228305054c41092)) (BC (JC 64 11 0x11a947462d97a8d46ea15afa6923a9950d223a60d97a4345041)))))
def lD:=ai hY j1
def j3:Tabs:=((Index.flatten j1).map (aW true hY),[],[[],[2,1,2]],[3,6,9,12,14,16,17,18,19,22,24,25,28,30],[0,1,2,4,7,8,10,11,13,15,20,21,23,26,27,29])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kx:aM true dW cq j3 :=
  aD (ao h6 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem dL:Cf dW cq j2 j3 75 14 16 lD:=af hX kx (I _ _) (by decide +kernel)
def ky:cg:=K 53 0x1d6527724e4c70 64 682 [0x2246f85ceab9dda9f6d74ae9a028910302db25a15]
def mM:cg:=K 151 0x7af9327139327e4c98c3b154c9f0c6da325564 128 585 [0x2655c3260b922334609109525e3b74bd0a0386cc8f1c34588080c1220cf9b485650bbf67043a55ad530518240a93ca0b114f2c02a3f1e3436ed18ac3b0a00a8b11eb9]
def gi:=F Wd 42 (Y ky 58 64 [0x1bfb1e5e5b72f35803bc82d7c9c86b93916572722f2])
def lE:=(B gi)
def gj:=F Wd 42 (Y ky 58 64 [0x519c499d1ba624ceb3cd7a7d1e26746e6317d790d756722eaebc8b2baf22f2ebcc62d2])
def lF:=(B gj)
def gk:=F Wd 42 (Y ky 58 64 [0x29356715e98afe8f2f318bebc8babaf22d2])
def lG:=(B gk)
def j4:=F Wd 42 ((U 64 85 [0x2789d551]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lC:Lo dW cq 9:=by
  have f5:=S dL (nx:=B []) (nl:=0) (Z cq 4) rfl rfl
  have q5:L cq 5 gi:=(f5 gi (U 128 73 [0x12b05e012a45f0a14559114c8]) (by decide +kernel))
  have e5:7 = gi.length:=by decide +kernel
  have f6:=S dL (nx:=lE) q5 e5 rfl
  have q6:L cq 6 gj:=(f6 gj (U 128 73 [0x162631ace2c54b1d3c50ac89122648952a4c901224001eee392745443c8c289962c4cfcb4285020007cf803a78f1d385841b34282193018f1d029ab162c5ca15,0x254cad62a56aa5aa2ea14a704a01a84e9d3963c5a81d470a142850a1429b0a143870cf43870a14285060c283060c12b060c2850a14083060962c58b4083060b3,0x2b122540a7aa1429522d4a850a1527549d42978edd393c74a94700030500ad62a56142a70ca542a50c93aa0ea93a74e58a96a2b4b13326ce2e2a50b130205325,0x1aa54ad540d1832629525d5ac56395a850a142853354aa4ea93a94e0050900ad629]) (by decide +kernel))
  have e6:13 = gj.length:=by decide +kernel
  have f7:=S dL (nx:=lF) q6 e6 rfl
  have q7:L cq 7 gk:=(f7 gk (Y mM 75 128 [0x2f34245dff9ad66bb1adcb7eb5ad6b5aeeb5111d888d6b5a8db1b7bb7bb75ad6a0dc1be9be9bda6e591bccd6b5a975dd669a7ec7ee20f6dfb7e9edf36dd6ef9b,0x1666eb042109999999dccfc77e10843fffffffe73bf3ffffffad6b5ad6bdad5277a92b5ad522d9c4b7ab7ab6b5ad6b5fffffff6fffffffccad6b596ad5cac2466,0x16668899ce6a167313b7ca27adfe739cc48b4ca2dd8e2b31c5ec5a451739ce7fffdabedfffffffffe10842108689043b72ca816de0421087031b6f33346db34c2,0x1382318c72318c63918c8f5ef78c918c6b146393b54b21c038c631333b99dcf6773333338c631c9aee96b6bfeb6bfebeeba45accf5dcf5e739ce6739ce733111e,0x1516abc4aeaaa129caa24ac4a5294e25294a4ef6694a6b925334af7bdefdbc443d1094a530fb383333333333b99a5294cf2bb5fe06bfdfe0882209c5053280e0,0x194b94bccc2fb8c8b95d2b8b7572775d589d2aa5]) (by decide +kernel))
  have e7:7 = gk.length:=by decide +kernel
  have f8:=S dL (nx:=lG) q7 e7 rfl
  have q8:L cq 8 j4:=(f8 j4 (U 128 73 [0x1440003b2eb1d00000003a52814a45279400000003a4ea13984e713284e693]) (by decide +kernel))
  exact aj hX q8 (by decide +kernel)
def de:=0x550f50ff550e50ec
def eh:List Nat:=[0,1,2,3,4,5]
def j8:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,2,10),(4,1,17),(5,0,32)]
theorem h8:Bp de eh j8:=by decide +kernel
def kf:List ah:=[(0x3333333333333333,9,[0,2,3,4,5],false)]
def h9:List ah:=kf
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ia:H eh de h9 :=
  (show H eh de kf from aS (aR (m:=0xa86402) hX lC (by decide +kernel)) (bU))
def j7:=(IC 16 (BC (JC 16 16 0x4012312212112018f18e18d18b18918718618518218110)) (IC 16 (BC (JC 16 16 0x661651641471461451441831801631621611601431421411)) (BC (JC 16 9 0x8c18a18816b16a1691681841671))))
def lN:=ai h9 j7
def j9:Tabs:=((Index.flatten j7).map (aW true h9),[],[],[2,3,5,6,7,12,14,17,18,19,24,26,28,30,32,33],[0,1,4,8,10,13,15,16,21,22,23,25,40,42,52,54])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kD:aM true eh de j9 :=
  aD (ao ia (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iD:Cf eh de j8 j9 41 16 16 lN:=af h8 kD (I _ _) (by decide +kernel)
def mP:cg:=K 83 0x6f24e4c9f264e4c9e4c64 64 682 [0x4081a480e89e69648e28607de75c6da6585d65544d24503ce34c2ca247185]
def kc:=F Wd 42 ((U 64 85 [0xa6789d551]).take 6)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lM:Lo eh de 10:=by
  have f9:=S iD (nx:=B []) (nl:=0) (Z de 8) rfl rfl
  have q9:L de 9 kc:=(f9 kc (Y mP 41 64 [0x484c62b5af2843308524e28c2007be94a507e7ae3b65a61bfffffffffffe9d76db5aa8ac92882f1cb0cd14ff]) (by decide +kernel))
  exact aj h8 q9 (by decide +kernel)

def raw:Nat:=6129206675448418540
def wit:Circuit:=⟨[⟨.and,[4,2]⟩,⟨.not,[0]⟩,⟨.or,[3,0]⟩,⟨.or,[4,2]⟩,⟨.or,[6,3]⟩,⟨.not,[10]⟩,⟨.or,[5,1]⟩,⟨.and,[9,8]⟩,⟨.or,[13,12]⟩,⟨.and,[13,7]⟩,⟨.and,[14,11]⟩,⟨.or,[16,15]⟩],17⟩
theorem legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (jj raw) 12 :=
  ⟨wit,legal,by decide,fs legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (jj raw) t):12 ≤ t:=by
  by_contra! hlt
  exact ds (T:=raw) (Tp:=de) (V:=12) (p0:=2) (p1:=10) (p2:=14) (p3:=15)
    (by decide +kernel) (by decide +kernel) h8 lM h hlt
end PEqualNP.Outside.V_meta_129017__k12

theorem PEqualNP.Outside.V_meta_129017__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6129206675448418540 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6129206675448418540 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129017__k12.upper, PEqualNP.Outside.V_meta_129017__k12.lower⟩
