import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_129019__k12
open PEqualNP.CircuitLowerBounds
abbrev aG:=BitVec 64
abbrev aQ:=Fin 64
def zero:aG:=0
def dg:aG:=BitVec.allOnes 64
def fr (a:aG):aG := ~~~a
def bx (d:Nat) (a b:aG):aG :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def aF (a:aG):Prop:=a ≠ zero ∧ a ≠ dg
def aH (u:Bool) (d:Nat):Prop:=d < 2 ∨ (u = true ∧ d < 4)
def dl (d:Nat):Nat:=if d = 2 then 3 else if d = 3 then 2 else d
theorem aI {u d} (h:aH u d):d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3):=by
  rcases h with h | ⟨h,j⟩
  · omega
  · have:d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3:=by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem eU {u d} (h:aH u d) (a b:aG):bx d a b = bx (dl d) b a:=by
  rcases aI h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp only [bx,dl,Nat.reduceEqDiff,ite_false,ite_true,BitVec.and_comm,BitVec.or_comm]
theorem gq {u d} (h:aH u d):aH u (dl d) ∧ dl (dl d) = d:=by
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
private lemma du {u ay k S} (h:Live u ay k S) : ∀ a ∈ S,aF a:=by
  induction h using Live.ind with
  | stop hp=>exact fun a ha=>(Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h=>ih a (Finset.mem_insert_of_mem h)⟩
private lemma gx {u ay k S} (h:Live u ay k S):S.card ≤ k + 1:=by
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
private lemma bn (i):bit i dg = true:=by simp only [bit,dg,BitVec.getLsbD_allOnes,i.isLt,decide_true]
private lemma co (i) (a:aG):bit i (fr a) = !(bit i a):=by simp only [bit,fr,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
private lemma bV (i d) (a b:aG):bit i (bx d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b):=by
  unfold bx
  split_ifs <;> simp only [bit,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
theorem aX {a b:aG} (h : ∀ i,bit i a = bit i b):a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj=>h ⟨j,hj⟩
def cr (u:Bool) (a:aG):aG:=if u && bit 0 a then fr a else a
theorem gC (a:aG):cr false a = a:=rfl
theorem i7 (a:aG):bit 0 (cr true a) = false:=by
  cases h:bit 0 a <;> simp only [cr,h,Bool.and_false,Bool.and_true,Bool.false_eq_true,ite_false,ite_true,co,Bool.not_true]
theorem fJ {u} {a:aG} (h:bit 0 a = false):cr u a = a:=by simp only [cr,h,Bool.and_false,Bool.false_eq_true,ite_false]
theorem ij (a:aG):fr (fr a) = a:=by simp only [fr,BitVec.not_not]
theorem gh (a:aG):cr true (fr a) = cr true a:=by
  cases h:bit 0 a <;> simp only [cr,co,h,Bool.not_false,Bool.not_true,Bool.and_true,Bool.and_false,Bool.false_eq_true,ite_true,ite_false,ij]
theorem fL {a:aG} (h:aF (fr a)):aF a:=by
  refine ⟨?_,?_⟩
  · rintro rfl;exact h.2 (by decide)
  · rintro rfl;exact h.1 (by decide)
theorem fM {u} {a:aG} (h:aF (cr u a)):aF a:=by
  unfold cr at h
  split at h
  · exact fL h
  · exact h
def bR (d:Bool) (a b:aG):=if d then a ||| b else a &&& b
theorem bO (i) (d:Bool) (a b:aG):bit i (bR d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b):=by cases d <;> [simp only [bR,bit,Bool.false_eq_true,ite_false,BitVec.getLsbD_and];simp only [bR,bit,ite_true,BitVec.getLsbD_or]]
theorem gD (d:Bool) (a b:aG) :
    ∃ e,e < 4 ∧ cr true (bR d a b) = bx e (cr true a) (cr true b):=by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply aX
    intro i
    cases d <;> cases ha:bit 0 a <;> cases hb:bit 0 b <;>
      simp only [cr,bO,ha,hb,bV,co,Bool.and_true,Bool.and_false,
        Bool.or_false,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w:List aG) (g:Gate):aG :=
  let xs:=g.inputs.map (fun i=>w.getD i zero)
  match g.op with
  | .and=>xs.foldr (bR false) dg
  | .or=>xs.foldr (bR true) zero
  | .not=>fr (xs.headD zero)
  | _=>zero
def bL:List Gate → List aG → List aG
  | [],w=>w
  | g :: gs,w=>bL gs (w ++ [gv w g])
def aP (w:List aG) (v:aG):Prop:=v ∈ w ∨ ¬aF v
def cI (u:Bool) (w:List aG) (v:aG):Prop:=aP w (cr u v)
private lemma eV (a:aG) :
    bx 0 a dg = a ∧ bx 1 a zero = a ∧
    bx 0 a zero = zero ∧ bx 1 a dg = dg ∧
    bx 0 a a = a ∧ bx 1 a a = a ∧ bx 2 a a = zero ∧ bx 3 a a = zero ∧ bx 2 a zero = a ∧
    bx 3 zero a = a ∧ bx 2 zero a = zero ∧ bx 3 a zero = zero ∧ bx 0 zero a = zero ∧ bx 1 zero a = a ∧
    bx 0 dg a = a ∧ bx 1 dg a = dg:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply aX <;> intro i <;>
    simp only [bV,aZ,bn,Nat.reduceEqDiff,ite_false,ite_true,
      Bool.and_true,Bool.or_false,Bool.and_false,Bool.or_true,Bool.false_and,Bool.false_or,
      Bool.true_and,Bool.true_or,Bool.and_self,Bool.or_self,Bool.not_true,Bool.not_false,Bool.and_not_self,Bool.not_and_self]
private lemma ii:fr zero = dg ∧ fr dg = zero:=by decide
private lemma cP {w:List aG} {a:aG} (h:aP w a) :
    a = zero ∨ a = dg ∨ a ∈ w ∧ aF a:=by
  by_cases hz:a = zero
  · exact Or.inl hz
  by_cases ho:a = dg
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x=>x ⟨hz,ho⟩),hz,ho⟩)
def cH (u:Bool) (w:List aG) (z:aG):Prop :=
  ∃ d a b,aH u d ∧ a ∈ w ∧ b ∈ w ∧ aF a ∧ aF b ∧ a ≠ b ∧ z = bx d a b
private lemma fS {u w a b} (d:Nat) (hd:aH u d) (ha:aP w a) (hb:aP w b)
    (no:u = true → a ≠ dg ∧ b ≠ dg) :
    aP w (bx d a b) ∨ cH u w (bx d a b):=by
  have rz:aP w zero:=Or.inr (fun h=>h.1 rfl)
  have ro:aP w dg:=Or.inr (fun h=>h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩:=eV a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩:=eV b
  by_cases he:a = b
  · subst b
    left
    rcases aI hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases cP ha with rfl | rfl | ⟨ham,hap⟩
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
  rcases cP hb with rfl | rfl | ⟨hbm,hbp⟩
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
theorem dz (a:aG):cr true a ≠ dg:=by
  intro h
  have:=i7 a
  rw [h,bn] at this
  exact Bool.noConfusion this
theorem ek {u w a b} (d:Bool) (ha:cI u w a) (hb:cI u w b) :
    cI u w (bR d a b) ∨ cH u w (cr u (bR d a b)):=by
  cases u
  · have e:bR d a b = bx (if d then 1 else 0) a b:=by cases d <;> rfl
    have h:=fS (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h=>Bool.noConfusion h)
    unfold cI
    simp only [gC] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩:=gD d a b
    unfold cI
    rw [eq]
    exact fS e (Or.inr ⟨rfl,he⟩) ha hb (fun _=>⟨dz a,dz b⟩)
theorem bS {u w} {v:aG} (h:v = zero ∨ v = dg):cI u w v:=by
  refine Or.inr fun hp => ?_
  have:=fM hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma c6 {u} (w:List aG) (i:Nat):cI u (w.map (cr u)) (w.getD i zero):=by
  simp only [List.getD_eq_getElem?_getD]
  cases h:w[i]? with
  | none=>exact bS (Or.inl rfl)
  | some a=>exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem im {w a} (h:cI true w a):cI true w (fr a):=by
  unfold cI
  rwa [gh]
def aT (g:Gate):Bool:=match g.op with
  | .not=>true
  | _=>false
private lemma gO (u:Bool) (w:List aG) (g:Gate)
    (h:g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono:u = false → aT g = false) :
    cI u (w.map (cr u)) (gv w g) ∨ (aT g = false ∧ cH u (w.map (cr u)) (cr u (gv w g))):=by
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩:=h
  have prim (d:Bool):cI u (w.map (cr u)) ((l.map (fun i=>w.getD i zero)).foldr (bR d) (if d then zero else dg)) ∨
      cH u (w.map (cr u)) (cr u ((l.map (fun i=>w.getD i zero)).foldr (bR d) (if d then zero else dg))):=by
    have unit (v:aG):bR d v (if d then zero else dg) = v:=by
      apply aX
      intro i
      cases d <;> [simp only [ite_false,Bool.false_eq_true,bO,bn,Bool.and_true];simp only [ite_true,bO,aZ,Bool.or_false]]
    cases l with
    | nil=>exact Or.inl (bS (by cases d <;> [exact Or.inr rfl;exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (c6 w i)
      | cons j l =>
        cases l with
        | cons a l=>simp only [List.length_cons] at hl;omega
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact ek d (c6 w i) (c6 w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h=>⟨rfl,h⟩)
  · exact (prim true).imp id (fun h=>⟨rfl,h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil=>exact bS (Or.inr (by simp only [gv,List.map_nil,List.headD_nil,ii]))
    | cons i l=>exact im (c6 w i)
private lemma el {u ay} {w:List aG} {z:aG} {k S c} (h:Live u ay k S)
    (hz:aP w z ∨ (c = 1 ∧ cH u w z)) (sub : ∀ a ∈ S,a ∈ w ++ [z]) :
    ∃ k' S',k' ≤ k + c ∧ Live u ay k' S' ∧ ∀ a ∈ S',a ∈ w:=by
  by_cases hm:z ∈ S
  · by_cases hw:z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu:a ∈ w ∨ a = z:=List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp:=du h z hm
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
private lemma ir {u ay} (gs:List Gate) (w:List aG)
    (legal : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono:u = false → ∀ g ∈ gs,aT g = false)
    (hp:aF ay) (hout:ay ∈ (bL gs w).map (cr u)) :
    ∃ k S,k ≤ gs.countP (fun g => !aT g) ∧ Live u ay k S ∧ ∀ a ∈ S,a ∈ w.map (cr u):=by
  induction gs generalizing w with
  | nil=>exact ⟨0,{ay},Nat.zero_le _,Live.stop hp,fun a ha=>by rw [Finset.mem_singleton.mp ha];exact hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩:=ih (w ++ [gv w g]) (fun a ha=>legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha=>mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep:=gO u w g (legal g (List.mem_cons_self ..)) (fun hu=>mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : aP (w.map (cr u)) (cr u (gv w g)) ∨
        ((if aT g then 0 else 1) = 1 ∧ cH u (w.map (cr u)) (cr u (gv w g))) :=
      rep.imp id (fun h=>⟨by simp only [h.1,Bool.false_eq_true,ite_false],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩:=el ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn:aT g <;> simp only [hn,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] at hl ⊢ <;> omega
private lemma gJ (i) (w:List aG) (j:Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero):=by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none=>exact (aZ _).symm
  | some a=>rfl
private lemma jd (i) (g:Gate) (w:List aG)
    (hg:g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j=>(w.map (bit i)).getD j false):=by
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [gv,gJ]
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
      change bit i (fr zero) = !false
      rw [co,aZ]
    | cons a l=>exact co _ _
private lemma eA (gs:List Gate) (i) (w:List aG)
    (hg : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) :
    (bL gs w).map (bit i) =
    gs.foldl (fun (l:List Bool) g=>l ++ [g.op.eval (g.inputs.map fun j=>l.getD j false)]) (w.map (bit i)):=by
  induction gs generalizing w with
  | nil=>rfl
  | cons g gs ih =>
    change (bL gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha=>hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,jd i g w (hg g (List.mem_cons_self ..))]
abbrev aq (R:Type):=R → Bool
def eT {R} (a:aq R):aq R:=fun r => !(a r)
def aD {R} (isOr:Bool) (a b:aq R):aq R :=
  if isOr then fun r=>a r || b r else fun r=>a r && b r
def dk {R} (d:Nat) (a b:aq R):aq R :=
  if d = 0 then aD false a b else if d = 1 then aD true a b else
    if d = 2 then aD false a (eT b) else aD false (eT a) b
def ai {R} (a:aq R):Prop := ∃ b:Bool,a = fun _=>b
noncomputable def bK {R} (a:aq R):Nat:=by
  classical exact if ai a then 1 else 0
noncomputable def dG {R} (xs:List (aq R)):Nat:=(xs.map bK).sum
def A {R} (u:Bool) (jc:List (aq R)) (v:aq R):Prop :=
  v ∈ jc ∨ ai v ∨ (u = true ∧ eT v ∈ jc)
def d2 {R} (u:Bool) (jc xs:List (aq R)) := ∀ a ∈ xs,A u jc a
def Reach {R} (u:Bool) (ac:List (aq R)):Nat → List (aq R) → Prop
  | 0,b=>b = ac
  | p + 1,c => ∃ (op:Bool) (O:List (aq R)) (a b:aq R),Reach u ac p O ∧ A u O a ∧
      A u O b ∧ c = aD op a b :: O
theorem Reach.start {R u} {ac:List (aq R)}:Reach u ac 0 ac:=rfl
theorem Reach.two {R u} {ac:List (aq R)} {p O a b} (op:Bool) (h:Reach u ac p O)
    (ha:A u O a) (hb:A u O b):Reach u ac (p + 1) (aD op a b :: O) :=
  ⟨op,O,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {ac:List (aq R)} {be : ∀ p O,Reach u ac p O → Prop}
    (start:be 0 ac Reach.start)
    (two : ∀ {p O a b} (op:Bool) (h:Reach u ac p O) (ha:A u O a)
      (hb:A u O b),be p O h →
      be (p + 1) (aD op a b :: O) (Reach.two op h ha hb))
    {p O} (h:Reach u ac p O):be p O h:=by
  induction p generalizing O with
  | zero=>obtain rfl:=h;exact start
  | succ p ih=>obtain ⟨op,O,a,b,h,ha,hb,rfl⟩:=h;exact two op h ha hb (ih h)
def aE {α:Type} (nz:Bool) (x:α) (xs:List α):=if nz then x :: xs else xs
def Run {R} (u:Bool) (bu:aq R):Nat → List (aq R) → Prop
  | 0,zs=>List.Perm [bu] zs
  | s + 1,zs => ∃ (op:Nat) (ka kb:Bool) (a b:aq R) (ad:List (aq R)),aH u op ∧ (a :: b :: ad).Perm zs ∧
      Run u bu s (dk op a b :: aE ka a (aE kb b ad))
theorem Run.stop {R u} {bu:aq R}:Run u bu 0 [bu]:=List.Perm.refl _
theorem Run.perm {R u} {bu:aq R} {s:Nat} {xs zs:List (aq R)} (p:xs.Perm zs)
    (h:Run u bu s xs):Run u bu s zs:=by
  cases s with
  | zero=>exact List.Perm.trans h p
  | succ s=>obtain ⟨op,ka,kb,a,b,ad,hd,q,h⟩:=h;exact ⟨op,ka,kb,a,b,ad,hd,q.trans p,h⟩
theorem Run.two {R u} {bu:aq R} {s:Nat} {a b:aq R} {ad:List (aq R)} (op:Nat) (hd:aH u op) (ka kb:Bool)
    (h:Run u bu s (dk op a b :: aE ka a (aE kb b ad))):Run u bu (s + 1) (a :: b :: ad) :=
  ⟨op,ka,kb,a,b,ad,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {bu:aq R} {be : ∀ s ws,Run u bu s ws → Prop}
    (stop:be 0 [bu] Run.stop)
    (perm : ∀ {s xs zs} (p:List.Perm xs zs) (h:Run u bu s xs),be s xs h → be s zs (Run.perm p h))
    (two : ∀ {s a b ad} (op:Nat) (hd:aH u op) (ka kb:Bool) (h:Run u bu s (dk op a b :: aE ka a (aE kb b ad))),
      be s _ h → be (s + 1) (a :: b :: ad) (Run.two op hd ka kb h))
    {s ws} (h:Run u bu s ws):be s ws h:=by
  induction s generalizing ws with
  | zero=>exact perm h Run.stop stop
  | succ s ih=>obtain ⟨op,ka,kb,a,b,ad,hd,p,h⟩:=h;exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem ck {R} (a:aq R) (xs):dG (a :: xs) = bK a + dG xs:=by simp only [dG,List.map_cons,List.sum_cons]
theorem ec {R} (a:aq R) (xs) (k:Bool):dG xs ≤ dG (aE k a xs):=by
  cases k;exact Nat.le_refl _;exact Nat.le_add_left ..
theorem bM {R} {a:aq R} (h:ai a):ai (eT a):=by obtain ⟨v,rfl⟩:=h;exact ⟨!v,rfl⟩
theorem ci {R} (a:aq R):eT (eT a) = a:=by funext r;simp only [eT,Bool.not_not]
theorem eW {R} (a:aq R):bK (eT a) = bK a:=by
  have:ai (eT a) ↔ ai a:=⟨fun h=>ci a ▸ bM h,bM⟩
  by_cases h:ai a
  · simp only [bK,h,this.mpr h,ite_true]
  · simp only [bK,h,show ¬ai (eT a) from fun x=>h (this.mp x),ite_false]
theorem bw {R u} {O:List (aq R)} {a} (hu:u = true) (h:A u O a):A u O (eT a):=by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(ci a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (bM h))
  · exact Or.inl h
theorem d5 {R} {a b:aq R} (op) (h:ai a) (g:ai b):ai (aD op a b):=by
  obtain ⟨v,rfl⟩:=h;obtain ⟨w,rfl⟩:=g;cases op <;> exact ⟨_,rfl⟩
theorem d6 {R u} (op) {a b:aq R} {O}
    (h:ai a ∨ ai b) (ha:A u O a) (hb:A u O b):A u O (aD op a b):=by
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
theorem bj {R u} {O v} (w:aq R) (h:A u O v):A u (w :: O) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem ft {R u} (ac:List (aq R)) {p O a b} (op) (hp:Reach u ac p O)
    (ha:A u O a) (hb:A u O b) :
    ∃ q ap,Reach u ac q ap ∧ A u ap (aD op a b) ∧
      (∀ v,A u O v → A u ap v) ∧ q + bK a + bK b ≤ p + 1 + bK (aD op a b):=by
  classical
  by_cases c:ai a ∨ ai b
  · refine ⟨p,O,hp,d6 op c ha hb,fun _ h=>h,?_⟩
    by_cases ca:ai a <;> by_cases cb:ai b
    · simp only [bK,ca,cb,d5 op ca cb,ite_true];omega
    · simp only [bK,ca,cb,ite_true,ite_false];omega
    · simp only [bK,ca,cb,ite_true,ite_false];omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬ai a:=fun h=>c (Or.inl h)
    have cb : ¬ai b:=fun h=>c (Or.inr h)
    refine ⟨p + 1,_,Reach.two op hp ha hb,Or.inl (List.mem_cons_self ..),fun _ h=>bj _ h,?_⟩
    simp only [bK,ca,cb,ite_false];omega
theorem dN {R u} {O:List (aq R)} {d a b} (hd:aH u d) (ha:A u O a) (hb:A u O b) :
    ∃ op x y,dk d a b = aD op x y ∧ A u O x ∧ A u O y ∧ bK x = bK a ∧ bK y = bK b:=by
  rcases aI hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,eT b,rfl,ha,bw hu hb,rfl,eW b⟩
  · exact ⟨false,eT a,b,rfl,bw hu ha,hb,eW a,rfl⟩
theorem eX {R u} (ac:List (aq R)) {p O a b} (d) (hd:aH u d) (hp:Reach u ac p O)
    (ha:A u O a) (hb:A u O b) :
    ∃ q ap,Reach u ac q ap ∧ A u ap (dk d a b) ∧
      (∀ v,A u O v → A u ap v) ∧ q + bK a + bK b ≤ p + 1 + bK (dk d a b):=by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩:=dN hd ha hb
  rw [e,← cx,← cy]
  exact ft ac op hp hx hy
theorem c9 {α:Type} {k:Bool} {x a:α} {xs} (h:x ∈ aE k a xs):x = a ∨ x ∈ xs:=by
  cases k;exact Or.inr h;exact List.mem_cons.mp h
theorem ds {R u} {bu:aq R} (nc : ¬ai bu) {s ws}
    (h:Run u bu s ws) (ac:List (aq R)) {p O}
    (hp:Reach u ac p O) (hs:d2 u O ws) :
    ∃ q ap,Reach u ac q ap ∧ A u ap bu ∧ q + dG ws ≤ p + s:=by
  classical
  induction h using Run.ind generalizing p O with
  | stop=>exact ⟨p,O,hp,hs _ (List.mem_cons_self ..),by simp only [dG,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,bK,nc,ite_false];omega⟩
  | perm eq _ ih =>
    have gP:d2 u O _:=fun v hv=>hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩:=ih hp gP
    exact ⟨q,W,hW,hv,by simpa only [dG,← (eq.map bK).sum_eq] using hl⟩
  | @two s a b ad op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩:=eX ac op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht:d2 u T (dk op a b :: aE ka a (aE kb b ad)):=by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v;apply hs
        rcases c9 hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (c9 hh))
    obtain ⟨q,W,hW,hv,hl⟩:=ih hT ht
    have dE:=ec a (aE kb b ad) ka
    have hlen' := ec b ad kb
    rw [ck] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [ck,ck]
    omega
def ab (a:aG):aq aQ:=fun r=>bit r a
def bJ (f:aq aQ):aG:=(BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bh (f:aq aQ) (r:aQ):bit r (bJ f) = f r:=by
  simp only [bit,bJ,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn,r.isLt,dite_true,Option.getD_some]
theorem cg (v:aG):bJ (ab v) = v:=by
  apply BitVec.eq_of_getLsbD_eq;intro j hj;exact bh (ab v) ⟨j,hj⟩
theorem d7 (f:aq aQ):ab (bJ f) = f:=by funext r;exact bh f r
theorem i8 (a:aG):ab (fr a) = eT (ab a):=by funext r;exact co _ _
theorem gi (d:Nat) (a b:aG):ab (bx d a b) = dk d (ab a) (ab b):=by
  funext r;simp only [ab,bV,dk];split_ifs <;> rfl
theorem e9 {α β:Type} (f:α → β) (d:Bool) (a:α) (l:List α) :
    (aE d a l).map f = aE d (f a) (l.map f):=by cases d <;> rfl
theorem cD {α:Type} (k:Bool) (a:α) (l:List α)
    (hn:l.Nodup) (ha:a ∉ l):(aE k a l).Nodup:=by cases k;exact hn;exact List.nodup_cons.mpr ⟨ha,hn⟩
theorem c7 (k:Bool) (a:aG) (l:List aG) :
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
theorem eZ {u} {T:aG} {k S} (h:Live u T k S) (v:List aG)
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
      rw [c7,c7,er]
      exact bX a b U
    have hf:bx d a b ∉ tail:=fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress:=ih (bx d a b :: tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by rw [List.toFinset_cons,ht])
    change Run _ _ _ ((bx d a b :: aE ka a (aE kb b ad)).map ab) at progress
    rw [List.map_cons,e9,e9,gi] at progress
    have perm:(a :: b :: ad).Perm v:=by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm=>(List.mem_cons.mp hm).elim hab ar,List.nodup_cons.mpr ⟨br,hr⟩⟩) hv
      rw [List.toFinset_cons,List.toFinset_cons,er,eqv]
      ext j
      simp only [Finset.mem_insert,Finset.mem_erase]
      exact ⟨fun h=>h.elim (fun ha' => Or.inl ha') (fun h=>h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h=>Or.inr (Or.inr h.2.2))),
             fun h=>h.elim (fun ha' => Or.inl ha') (fun h=>h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj=>if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb',ha',hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem gF (f:aq aQ):bJ (eT f) = fr (bJ f):=by
  rw [← cg (fr (bJ f)),i8,d7]
theorem fn (d:Bool) (f g:aq aQ):bJ (aD d f g) = bR d (bJ f) (bJ g):=by
  apply aX;intro r;rw [bh,bO,bh,bh];cases d <;> rfl
theorem cd {u} {O:List (aq aQ)} {a} (h:A u O a) :
    cI u ((O.map bJ).map (cr u)) (bJ a):=by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply bS
    cases b
    · exact Or.inl (aX fun i=>(bh _ i).trans (aZ i).symm)
    · exact Or.inr (aX fun i=>(bh _ i).trans (bn i).symm)
  · have:=gF a
    refine Or.inl ?_
    rw [← gh,← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem d0 {u} {ac:List (aq aQ)} {p O}
    (h:Reach u ac p O) {T k S} (run:Live u T k S)
    (sub : ∀ a ∈ S,a ∈ (O.map bJ).map (cr u)) :
    ∃ l V,l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V,a ∈ (ac.map bJ).map (cr u):=by
  induction h using Reach.ind generalizing k S with
  | start=>exact ⟨k,S,by omega,run,sub⟩
  | @two p O a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,fn] at sub
    have rep:=ek d (cd ha) (cd hb)
    obtain ⟨k',S',hk,run',sub'⟩:=el (c:=1) run (rep.imp id (fun h=>⟨rfl,h⟩))
      (fun a hm=>(List.mem_cons.mp (sub a hm)).elim (fun e=>List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l,V,hl,hr,hs⟩:=ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def aW (a:aG):Bool := !(bit 0 a)
theorem gg {u} {w:List aG} (h:w.all aW = true):w.map (cr u) = w:=by
  have e:w.map (cr u) = w.map id:=by
    apply List.map_congr_left
    intro a ha
    exact fJ (by have hw:=List.all_eq_true.mp h a ha;simp only [aW,Bool.not_eq_true'] at hw;exact hw)
  rw [e,List.map_id]
theorem fN {u} {ac:List aG} {p O T} (hp:aF T) (nT:aW T = true) (nR:ac.all aW = true)
    (h:Reach u (ac.map ab) p O) (hit:A u O (ab T)) :
    ∃ k S,k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S,a ∈ ac:=by
  have hm:=cd hit
  rw [cg] at hm
  unfold cI at hm
  rw [fJ (by simp only [aW,Bool.not_eq_true'] at nT;exact nT)] at hm
  have mem:=hm.resolve_right (fun hn=>hn hp)
  obtain ⟨l,V,hl,hr,hs⟩:=d0 h (Live.stop hp) (fun a ha=>by rw [Finset.mem_singleton.mp ha];exact mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e:(ac.map ab).map bJ = ac:=by simp only [List.map_map,Function.comp_def,cg,List.map_id']
  rw [e,gg nR] at hs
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
theorem de {u T k S} (h:Live u T k S) (ac:List aG) (a:aG)
    (sub : ∀ v ∈ S,v ∈ ac) (r s:aQ) (diff:bit r T ≠ bit s T)
    (isolated : ∀ v ∈ ac,v ≠ a → bit r v = bit s v):a ∈ S:=by
  obtain ⟨v,hv,hd⟩:=bI h diff
  by_cases veq:v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem cK {u T k S} (h:Live u T k S) (none:u = false) {r s:aQ}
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
def jl (u:Bool) (ac:List aG) (T:aG) (L:Nat):Prop :=
  ∀ p O,Reach u (ac.map ab) p O → A u O (ab T) → L ≤ p
def ae (u:Bool) (T:aG) (cap:Nat) (S:Finset aG):Prop := ∀ k,k ≤ cap → ¬Live u T k S
def dh (T:aG) (ac:List aG) (a:aG):Prop :=
  ∃ r s:aQ,bit r T ≠ bit s T ∧ ∀ v ∈ ac,v ≠ a → bit r v = bit s v
theorem dm {u ac T L} (hp:aF T) (nT:aW T = true) (nR:ac.all aW = true)
    (essential : ∀ a ∈ ac,dh T ac a)
    (noRun:ae u T L ac.toFinset):jl u ac T (L + 1):=by
  intro p O h ha
  obtain ⟨k,S,hk,run,hs⟩:=fN hp nT nR h ha
  have he:ac.toFinset = S:=by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩:=essential _ hm
    exact de run ac a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem bQ {v:aG} (hv:aF v) : ¬ai (ab v):=by
  rintro ⟨b,h⟩
  have hr:cI false [] v:=by
    apply bS
    cases b
    · exact Or.inl (aX fun i=>(congrFun h i).trans (aZ i).symm)
    · exact Or.inr (aX fun i=>(congrFun h i).trans (bn i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a:Nat):aG:=BitVec.ofNat 64 a
def bz:Nat:=18446744073709551615
def eQ (w p:Nat):Bool:=Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem fR (w p:Nat):eQ w p = w.testBit p:=by
  unfold eQ
  rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
def eR (w m:Nat):Bool := !(Nat.beq (Nat.land w m) 0)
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
theorem i6 {a b:Nat} (h:a ≠ b):Nat.beq a b = false:=by
  cases e:Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem cc (w p:Nat):eR w (Nat.pow 2 p) = w.testBit p:=by
  unfold eR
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
    rw [i6 hnz];rfl
theorem gH (o a b:Nat):W (nb o a b) = bx o (W a) (W b):=by
  apply aX;intro r;rw [bV,au,au,au]
  by_cases h0:o = 0
  · subst h0;exact az a b _
  by_cases h1:o = 1
  · subst h1;exact bA a b _
  by_cases h2:o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [cA,az];cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb;rw [i6 h0,i6 h1,i6 h2];simp only [Bool.cond_false,h0,h1,h2,ite_false]
    rw [cA,az];cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem gK (u:Bool) (o:Nat) (h:(u || Nat.blt o 2) = true) : ∃ e,aH u e ∧ ∀ a b,bx o a b = bx e a b:=by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _=>rfl⟩;simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h:o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _=>rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0:o ≠ 0:=by omega
      have h1:o ≠ 1:=by omega
      have h2:o ≠ 2:=by omega
      simp only [bx,h0,h1,h2,Nat.reduceEqDiff,ite_false]
theorem kn:W bz = dg:=by
  apply aX;intro r;rw [au,bn];revert r;decide +kernel
theorem jm {a b:Nat} (ha:a < 2 ^ 64) (hb:b < 2 ^ 64) (h:W a = W b):a = b:=by
  have:=congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def bf (R:List Nat):List aG:=R.map fun i=>W (xN i)
def gm (u:Bool) (R:List Nat) (T L:Nat):Prop:=jl u (bf R) (W T) L
def bk (T:Nat) (R:List Nat) (E:List (Nat × Nat × Nat)):Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (bf R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e=>decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i=>i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev k3 (T:Nat) (R:List Nat):Prop :=
  T < 2 ^ 64 ∧ aW (W T) = true ∧ (bf R).Nodup ∧ (bf R).all aW = true ∧
  (∀ a ∈ bf R,dh (W T) (bf R) a) ∧ aF (W T)
theorem bN {T R E} (h:bk T R E = true):k3 T R:=by
  simp only [bk,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩:=h
  have ess : ∀ a ∈ bf R,dh (W T) (bf R) a:=by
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
  · have:bit 0 (W T) = false:=(au 0 T).trans h0;simp only [aW,this,Bool.not_false]
  · rw [List.all_eq_true];intro a ha;obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    have:bit 0 (W (xN i)) = false:=(au 0 _).trans (by have hp:=pr i hi;cases he:(xN i).testBit 0;exact he;rw [he] at hp;exact Bool.noConfusion hp)
    simp only [aW,this,Bool.not_false]
  · cases R with
    | nil=>exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r,s,hd,_⟩:=ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh;rw [hh,aZ,aZ] at hd;exact hd rfl
      · intro hh;rw [hh,bn,bn] at hd;exact hd rfl
theorem k7 {u T R E K} (hB:bk T R E = true) (h:ae u (W T) K (bf R).toFinset) :
    gm u R T (K + 1):=by
  have b:=bN hB
  exact dm b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem ep : ∀ (i:Fin 6) (q:Fin 64),(xN i.val).testBit q.val = q.val.testBit i.val:=by
  intro i;fin_cases i <;> decide +kernel
def ba (ws:List aG) (a b:aG) (d:Nat) (ka kb:Bool):List aG :=
  bx d a b :: aE ka a (aE kb b ((ws.erase a).erase b))
theorem d9 {l:List aG} (h:l.Nodup) (a:aG):(l.erase a).toFinset = l.toFinset.erase a:=by
  ext x;simp only [List.mem_toFinset,h.mem_erase_iff,Finset.mem_erase]
theorem gp {u} {T:aG} {cap:Nat} {ws:List aG} (hn:ws.Nodup) (out:T ∉ ws)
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
    have hz:=du tail _ (Finset.mem_insert_self _ _)
    let ka:=decide (a ∈ U)
    let kb:=decide (b ∈ U)
    let ad:=(ws.erase a).erase b
    have er:ad.toFinset = (ws.toFinset.erase a).erase b:=by
      rw [show ad = (ws.erase a).erase b by rfl,d9 (hn.erase _) b,d9 hn a]
    have her:((insert a (insert b U)).erase a).erase b = (U.erase a).erase b:=by
      ext j;simp only [Finset.mem_erase,Finset.mem_insert]
      exact ⟨fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,hj.elim (fun h=>absurd h haj) (fun h=>h.elim (fun h=>absurd h hbj) id)⟩,
             fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,Or.inr (Or.inr hj)⟩⟩
    have ke:(aE ka a (aE kb b ad)).toFinset = U:=by
      rw [c7,c7,er,he,her]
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
    have sc:=gx tail
    have len:(ba ws a b d ka kb).length ≤ cap:=by rw [← List.toFinset_card_of_nodup nd,eq];omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def eM (u:Bool) (o:Nat):Bool:=u || Nat.blt o 2
def bl (b:Bool):Nat:=bif b then 1 else 0
def bC (ad:List Nat) (a b z:Nat) (ka kb:Bool):List aG:=W z :: aE ka (W a) (aE kb (W b) (ad.map W))
def mem1 (z:Nat) (l:List Nat):Bool:=l.any fun x=>Nat.beq x z
def bd (ad:List Nat) (a b z:Nat) (ka kb:Bool):List Nat :=
  z :: (bif ka then a :: (bif kb then b :: ad else ad) else bif kb then b :: ad else ad)
theorem dP (ad:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((bd ad a b z ka kb).map W).toFinset = (bC ad a b z ka kb).toFinset:=by
  ext v;cases ka <;> cases kb <;> simp only [bd,bC,aE,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,List.mem_map]
theorem fx (ad:List Nat) (a b z:Nat) (ka kb:Bool) :
    (bd ad a b z ka kb).length = (bC ad a b z ka kb).length:=by
  cases ka <;> cases kb <;> simp only [bd,bC,aE,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.length_cons,List.length_map]
theorem fy {ad:List Nat} {a b z x:Nat} {ka kb:Bool} (hx:x ∈ bd ad a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ ad:=by
  cases ka <;> cases kb <;> simp only [bd,Bool.cond_false,Bool.cond_true,List.mem_cons] at hx
  · exact hx.elim (fun h=>Or.inl h) (fun h=>Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h)))))
theorem gw {ad:List Nat} {a b z:Nat} {ka kb:Bool} (nk:(bC ad a b z ka kb).Nodup) :
    ((bd ad a b z ka kb).map W).Nodup:=by
  apply List.dedup_eq_self.mp;apply (List.dedup_sublist _).eq_of_length
  have c1:((bd ad a b z ka kb).map W).toFinset.card = (bC ad a b z ka kb).length:=by
    rw [dP,List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1;rw [c1,List.length_map,fx]
def mN:List α → Nat → Option α
  | [],_=>none
  | x :: _,0=>some x
  | _ :: xs,n + 1=>mN xs n
theorem eL : ∀ {l:List α} {n:Nat} {x:α},mN l n = some x → x ∈ l
  | [],_,_,h=>by cases h
  | _ :: _,0,_,h=>by cases h;exact List.mem_cons_self ..
  | _ :: _,_ + 1,_,h=>List.mem_cons_of_mem _ (eL h)
def ko:List Nat → Bool
  | []=>true
  | [x]=>Nat.blt x (2 ^ 64)
  | x :: y :: l=>Nat.blt x y && ko (y :: l)
theorem gI {l:List Nat} (h:ko l = true):l.Pairwise (· < ·) ∧ ∀ x ∈ l,x < 2 ^ 64:=by
  induction l with
  | nil=>exact ⟨List.Pairwise.nil,fun _ h=>by cases h⟩
  | cons x l ih =>
    cases l with
    | nil=>simp only [ko,Nat.blt_eq] at h;exact ⟨List.pairwise_singleton _ _,fun v hv=>by rw [List.mem_singleton.mp hv];exact h⟩
    | cons y l =>
      simp only [ko,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩:=ih h.2
      have hy:=List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_,i1⟩,fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
theorem gn {l:List Nat} (h:ko l = true):l.Nodup ∧ (l.map W).Nodup:=by
  obtain ⟨h1,h2⟩:=gI h
  have nd:l.Nodup:=h1.imp (fun h=>Nat.ne_of_lt h)
  refine ⟨nd,nd.map_on fun x hx y hy e=>jm (h2 x hx) (h2 y hy) e⟩
def di (u:Bool) (T k:Nat) (Ws:List (List Nat)):Prop :=
  ∀ s ∈ Ws,ae u (W T) k (s.map W).toFinset
theorem fs (u T k):di u T k []:=fun _ h=>by cases h
private lemma bi {z:Nat} {s:List Nat} (hnot0:W z ≠ zero) (hnot1:W z ≠ dg) (hfresh:W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z bz || mem1 z s) = false:=by
  cases h:Nat.beq z 0 || Nat.beq z bz || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0];rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf];exact kn))
    · obtain ⟨y,hy,e⟩:=List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e];exact List.mem_map_of_mem hy))
theorem ah {u R T E K W'} (hB:bk T R E = true) (hI:di u T K W')
    (h:W'.contains (R.map xN) = true):gm u R T (K + 1):=by
  apply k7 hB
  simp only [List.contains_eq_mem,decide_eq_true_eq] at h
  have:=hI (R.map xN) h
  simpa only [bf,List.map_map,Function.comp_def] using this
def X {R S:Type} (rows:S → R) (a:aq R):aq S:=fun r=>a (rows r)
theorem d8 {R S:Type} (rows:S → R) (k:Bool) (a:aq R) (ws) :
    (aE k a ws).map (X rows) = aE k (X rows a) (ws.map (X rows)):=by cases k <;> rfl
theorem cQ {R S:Type} (rows:S → R) (d) (a b:aq R) :
    X rows (dk d a b) = dk d (X rows a) (X rows b):=by unfold dk;split_ifs <;> rfl
theorem eN {R S:Type} {u} (rows:S → R) {bu s ws} (h:Run u bu s ws) :
    Run u (X rows bu) s (ws.map (X rows)):=by
  induction h using Run.ind with
  | stop=>exact Run.stop
  | perm p _ ih=>exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih=>simp only [List.map_cons,d8,cQ] at ih ⊢;exact Run.two op hd ka kb ih
theorem dI {R S:Type} {u} (rows:S → R) {bu s ws} (h:Run u bu s ws)
    (nc : ¬ai (X rows bu)) {ac:List (aq S)} {p O L}
    (hp:Reach u ac p O) (hs:d2 u O (ws.map (X rows)))
    (hl : ∀ q bs,Reach u ac q bs → A u bs (X rows bu) → L ≤ q) :
    L + dG (ws.map (X rows)) ≤ p + s:=by
  obtain ⟨q,bs,hq,ht,hle⟩:=ds nc (eN rows h) ac hp hs
  have hqle:=hl q bs hq ht
  omega
abbrev aj:=Nat × Nat × List Nat × Bool
def cB (u:Bool) (R:List Nat) (T:Nat) (s:aj):Prop :=
  (∃ (f:aQ → aQ) (ac:List aG),(∀ r,bit (f r) (W s.1) = true) ∧
    (∀ a ∈ bf R,A u (ac.map ab) (X f (ab a))) ∧
    ¬ai (X f (ab (W T))) ∧
    ∀ p O,Reach u (ac.map ab) p O → A u O (X f (ab (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1,v ∈ R
def av (u:Bool) (d:Nat) (P:List Nat) (v:Nat):Bool :=
  let m:=Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x=>Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v:Nat):Nat :=
  let m:=Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def fk (d:Nat):List Nat → Nat
  | []=>0
  | v :: l=>Nat.add (cn d v) (fk d l)
def fA (u:Bool) (P:List Nat):List (Nat × Nat × Nat) → List Nat
  | []=>P
  | c :: cs=>fA u (bif eM u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def eY (d:Nat) (vs:List Nat):List Nat:=vs.map fun v=>Nat.land (xN v) d
abbrev RF (f:aQ → aQ) (v:Nat):aq aQ:=X f (ab (W v))
def PS (u:Bool) (f:aQ → aQ) (O:List (aq aQ)) (P:List Nat):Prop := ∀ v ∈ P,A u O (RF f v)
theorem cw (f:aQ → aQ) (v:Nat) (r:aQ):RF f v r = v.testBit (f r).val:=au _ _
theorem dK {f:aQ → aQ} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (v:Nat):RF f (Nat.land v d) = RF f v:=by
  funext r;have h:=dom r;rw [au] at h;rw [cw,cw]
  have:(Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val):=Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem eO {f:aQ → aQ}:RF f 0 = fun _=>false:=by funext r;rw [cw];exact Nat.zero_testBit _
theorem io {f:aQ → aQ} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true):RF f d = fun _=>true:=by funext r;exact dom r
theorem fQ {f:aQ → aQ} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (m:Nat):RF f (Nat.xor d m) = eT (RF f m):=by
  funext r;have h:=dom r;rw [au] at h;change RF f (Nat.xor d m) r = !(RF f m r);rw [cw,cw]
  have:(Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)):=Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem gM {f:aQ → aQ} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (v:Nat):cn d v ≤ bK (RF f v):=by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c:ai (RF f v):=by
      rw [← dK dom v];rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,eO];exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,io dom];exact ⟨true,rfl⟩
    simp only [bK,c,↓reduceIte];exact Nat.le_refl 1
theorem k4 {u} {f:aQ → aQ} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {O P v} (hP:PS u f O P)
    (h:av u d P v = true):A u O (RF f v):=by
  simp only [av,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true] at h
  rw [← dK dom v]
  rcases h with (h | h) | ⟨x,hx,h | ⟨hu,h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h,eO];exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,io dom];exact Or.inr (Or.inl ⟨true,rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h];exact hP x hx
  · have e:=hP x hx;rw [Nat.eq_of_beq_eq_true h,fQ dom] at e
    have e' := bw hu e;rwa [ci] at e'
theorem ik {u} {f:aQ → aQ} {ac O p P} (o a b:Nat) (ho:eM u o = true) (hr:Reach u ac p O) (hP:PS u f O P)
    (ha:A u O (RF f a)) (hb:A u O (RF f b)) :
    ∃ ap,Reach u ac (p + 1) ap ∧ PS u f ap P ∧ A u ap (RF f (nb o a b)) ∧ ∀ v,A u O v → A u ap v:=by
  obtain ⟨e,he,heq⟩:=gK u o ho
  have hn:RF f (nb o a b) = dk e (RF f a) (RF f b):=by unfold RF;rw [gH,heq,gi,cQ]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩:=dN (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv=>bj _ (hP v hv),?_,fun v hv=>bj _ hv⟩
  rw [hn,e1];exact Or.inl (List.mem_cons_self ..)
theorem fT {u} {f:aQ → aQ} {O P} (hP:PS u f O P) (i:Nat):A u O (RF f (P.getD i 0)):=by
  rw [List.getD_eq_getElem?_getD]
  cases h:P[i]? with
  | none=>exact Or.inr (Or.inl ⟨false,eO⟩)
  | some a=>exact hP a (List.mem_of_getElem? h)
theorem gy {u} {f:aQ → aQ} {ac} (cs:List (Nat × Nat × Nat)) {O p P} (hr:Reach u ac p O)
    (hP:PS u f O P) : ∃ ap,Reach u ac (p + cs.length) ap ∧ PS u f ap (fA u P cs):=by
  induction cs generalizing O p P with
  | nil=>exact ⟨O,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ ap,Reach u ac (p + 1) ap ∧ PS u f ap (bif eM u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P):=by
      cases ho:eM u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv=>bj _ (hP v hv)⟩
      · obtain ⟨ap,h1,h2,h3,_⟩:=ik c.1 _ _ ho hr hP (fT hP c.2.1) (fT hP c.2.2)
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
def cp (u:Bool) (d:Nat) (P:List Nat):List Nat → Nat → Option Nat
  | [],acc=>some acc
  | v :: vs,acc =>
    let m:=Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then cp u d P vs (Nat.add acc 1)
    else if avD u d P m then cp u d P vs acc
    else none
def dt (d:Nat) (ka:Bool) (a:Nat):Nat:=bif ka then cn d a else 0
def ey (u:Bool) (k:Nat) (ad:List Nat) (a b z:Nat) (ka kb:Bool) (c:bP):Bool :=
  match cp u c.1 c.2.2.2 ad 0 with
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
theorem cS {u} {f:aQ → aQ} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {O P} (hP:PS u f O P) {v}
    (h:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    A u O (RF f v):=by
  have hp:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) = true ∨
      avD u d P (Nat.land v d) = true:=by
    simpa only [Bool.or_eq_true] using h
  rcases hp with hc | ha
  · exact k4 dom hP (by unfold av;dsimp only;rw [hc,Bool.true_or])
  · have hm:cC u d (Nat.land v d) ∈ P:=by
      simpa only [avD,List.contains_eq_mem,decide_eq_true_eq] using ha
    have got:=hP _ hm
    rw [← dK dom v]
    unfold cC at got
    dsimp only at got
    split at got
    · rename_i hn
      rw [fQ dom] at got
      simp only [Bool.and_eq_true] at hn
      have out:=bw hn.1 got
      rwa [ci] at out
    · exact got
theorem cT {u} {f:aQ → aQ} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {O P} (hP:PS u f O P) :
    ∀ (l:List Nat) (acc s0:Nat),cp u d P l acc = some s0 →
      (∀ v ∈ l,A u O (RF f v)) ∧ acc + fk d l = s0
  | [],acc,s0,h=>by
    simp only [cp,Option.some.injEq] at h
    exact ⟨fun _ hv=>(by cases hv),by rw [fk,Nat.add_zero];exact h⟩
  | v :: vs,acc,s0,h=>by
    unfold cp at h;dsimp only at h
    cases hc:Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc,Bool.false_eq_true,↓reduceIte] at h
      cases ha:avD u d P (Nat.land v d)
      · simp only [ha,Bool.false_eq_true,↓reduceIte] at h;cases h
      · simp only [ha,↓reduceIte] at h
        obtain ⟨ih1,ih2⟩:=cT dom hP vs acc s0 h
        refine ⟨fun x hx => ?_,?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact cS dom hP (by rw [ha,Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (fk d vs)) = s0
          rw [hc];simp only [Bool.cond_false,Nat.add_eq,Nat.zero_add];exact ih2
    · simp only [hc,↓reduceIte] at h
      obtain ⟨ih1,ih2⟩:=cT dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_,?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact cS dom hP (by rw [hc,Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (fk d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true,Nat.add_eq] at ih2 ⊢
        omega
theorem jh {f:aQ → aQ} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (l:List Nat) :
    fk d l ≤ dG (l.map (RF f)):=by
  induction l with
  | nil=>exact Nat.le_refl 0
  | cons v l ih=>rw [List.map_cons,ck];exact Nat.add_le_add (gM dom v) ih
theorem ea {f:aQ → aQ} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (ka:Bool) (a:Nat) (l:List (aq aQ)) :
    dt d ka a + dG l ≤ dG (aE ka (RF f a) l):=by
  cases ka
  · simp only [dt,aE,Bool.cond_false,Bool.false_eq_true,ite_false,Nat.zero_add,Nat.le_refl]
  · exact Nat.add_le_add_right (gM dom a) _
theorem fV (f:aQ → aQ) (ad:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((bC ad a b z ka kb).map ab).map (X f) =
      RF f z :: aE ka (RF f a) (aE kb (RF f b) (ad.map (RF f))):=by
  cases ka <;> cases kb <;> simp only [bC,aE,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.map_map,Function.comp_def,RF]
def iq (u:Bool) (_R:List Nat) (T:Nat) (c:bP):Prop :=
  ∃ (f:aQ → aQ) (ac:List aG) (O:List (aq aQ)),(∀ r,bit (f r) (W c.1) = true) ∧
    ¬ai (X f (ab (W T))) ∧ Reach u (ac.map ab) c.2.2.1 O ∧ PS u f O c.2.2.2 ∧
    ∀ p O,Reach u (ac.map ab) p O → A u O (X f (ab (W T))) → c.2.1 ≤ p
theorem go {u R T c k ad a b o ka kb} (hc:iq u R T c) (ho:eM u o = true)
    (nd:(bC ad a b (nb o a b) ka kb).Nodup)
    (h:ey u k ad a b (nb o a b) ka kb c = true) :
    ae u (W T) k (bC ad a b (nb o a b) ka kb).toFinset:=by
  obtain ⟨f,ac,O,dom,nc,hr,hP,lo⟩:=hc
  unfold ey at h
  cases hr0:cp u c.1 c.2.2.2 ad 0 with
  | none=>rw [hr0] at h;exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h;dsimp only at h
    obtain ⟨h1,hs0⟩:=cT dom hP ad 0 s0 hr0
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
        (fk c.1 ad + cn c.1 (nb o a b)) + (dt c.1 ka a + dt c.1 kb b):=by
      have e1:(bif cz then 1 else 0) = cn c.1 (nb o a b):=rfl
      have e2:(bif ka && ca then 1 else 0) = dt c.1 ka a:=by cases ka <;> rfl
      have e3:(bif kb && cb then 1 else 0) = dt c.1 kb b:=by cases kb <;> rfl
      rw [← hs0,e1,e2,e3];omega
    have key : ∃ q bank',Reach u (ac.map ab) q bank' ∧ PS u f bank' c.2.2.2 ∧ A u bank' (RF f (nb o a b)) ∧
        (∀ v,A u O v → A u bank' v) ∧
        k + q < c.2.1 + ((fk c.1 ad + cn c.1 (nb o a b)) + (dt c.1 ka a + dt c.1 kb b)):=by
      cases hz:cz || avD u c.1 c.2.2.2 mz
      · simp only [hz,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,Nat.blt_eq] at h
        obtain ⟨⟨ha',hb'⟩,hlt⟩:=h
        obtain ⟨ap,n1,n2,n3,n4⟩:=ik o a b ho hr hP (cS dom hP ha') (cS dom hP hb')
        refine ⟨_,ap,n1,n2,n3,n4,?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz,↓reduceIte,Nat.blt_eq] at h
        refine ⟨_,O,hr,hP,cS dom hP hz,fun _ h=>h,?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q,bank',r1,r2,r3,hadv,r4⟩:=key
    intro k' hk run
    have supp:d2 u bank' (((bC ad a b (nb o a b) ka kb).map ab).map (X f)):=by
      rw [fV]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ aE kb (RF f b) (ad.map (RF f)),A u bank' v:=by
        intro v hv
        cases kb
        · obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv;exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact cS dom r2 (hkb rfl)
          · obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv;exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact cS dom r2 (hka rfl)
        · exact kb' v hv
    have cW:=dI f (eZ run _ nd rfl) nc r1 supp lo
    rw [fV,ck] at cW
    have m1:=ea dom ka a (aE kb (RF f b) (ad.map (RF f)))
    have m2:=ea dom kb b (ad.map (RF f))
    have m3:=jh dom ad
    have m4:=gM dom (nb o a b)
    omega
def aU (u:Bool) (Z:List aj) (c:Nat × List (Nat × Nat × Nat)):bP :=
  let s:=Z.getD c.1 (0,0,[],false)
  (s.1,s.2.1,c.2.length,(fA u (eY s.1 s.2.2.1) c.2).map (cC u s.1))
theorem ez {u d} {f:aQ → aQ} {O P} (dom : ∀ r,bit (f r) (W d) = true)
    (hP:PS u f O P):PS u f O (P.map (cC u d)):=by
  intro v hv
  obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv
  unfold cC
  dsimp only
  split
  · rename_i hn
    rw [fQ dom]
    simp only [Bool.and_eq_true] at hn
    exact bw hn.1 (hP x hx)
  · exact hP x hx
theorem an {u R T} {Z:List aj} {C:List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z,cB u R T s)
    (hC:C.all (fun c=>Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (aU u Z),iq u R T c:=by
  intro c hc
  obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hc
  have hi:q.1 < Z.length:=by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm:Z.getD q.1 (0,0,[],false) ∈ Z:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi];exact List.getElem_mem hi
  obtain ⟨⟨f,ac,dom,base,nc,lo⟩,hv⟩:=hZ _ hm
  have ps:PS u f (ac.map ab) (eY (Z.getD q.1 (0,0,[],false)).1 (Z.getD q.1 (0,0,[],false)).2.2.1):=by
    intro v hv'
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hv'
    rw [dK dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨O,b1,b2⟩:=gy q.2 (Reach.start (u:=u) (ac:=ac.map ab)) ps
  exact ⟨f,ac,O,dom,nc,by simpa only [aU,Nat.zero_add] using b1,
    by simpa only [aU] using ez dom b2,lo⟩
def bt (f:aQ → aQ) (a:aG):=bJ fun r=>bit (f r) a
theorem aY (f:aQ → aQ) (a:aG) (r:aQ):bit r (bt f a) = bit (f r) a:=bh _ _
theorem fO (f:aQ → aQ) (d:Nat) (a b:aG):bt f (bx d a b) = bx d (bt f a) (bt f b):=by
  apply aX;intro r;simp only [aY,bV]
theorem fP (f:aQ → aQ) (onto:Function.Surjective f):Function.Injective (bt f):=by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩:=onto ⟨j,hj⟩
  have he:=congrArg (bit r) h
  change bit ⟨j,hj⟩ a = bit ⟨j,hj⟩ b
  rw [aY,aY,hr] at he
  exact he
theorem dq (f:aQ → aQ):bt f zero = zero ∧ bt f dg = dg:=by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (aY f zero ⟨j,hj⟩).trans ((aZ _).trans (aZ ⟨j,hj⟩).symm)
  · exact (aY f dg ⟨j,hj⟩).trans ((bn _).trans (bn ⟨j,hj⟩).symm)
theorem e8 {u T k S} (h:Live u T k S) (f:aQ → aQ) (onto:Function.Surjective f) :
    Live u (bt f T) k (S.image (bt f)):=by
  have inj:=fP f onto
  obtain ⟨fz,fo⟩:=dq f
  have pp (v) (p:aF v):aF (bt f v) :=
    ⟨fun e=>p.1 (inj (e.trans fz.symm)),fun e=>p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp=>simp only [Finset.image_singleton];exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh:bt f (bx d a b) ∉ (insert a (insert b U)).image (bt f):=by
      intro hm;obtain ⟨v,hv,eq⟩:=Finset.mem_image.mp hm;exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,fO] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh=>hab (inj hh)) fresh ih
def iu:Nat → Nat
  | 0=>2459565876494606882 | 1=>868082074056920076 | 2=>67555025218437360
  | 3=>280375465148160 | _=>4294901760
def iv:Nat → Nat
  | 0=>4919131752989213764 | 1=>3472328296227680304 | 2=>1080880403494997760
  | 3=>71776119077928960 | _=>281470681743360
def k5:Nat → Nat
  | 0=>11068046444225730969 | 1=>14106333703424951235 | 2=>17298308644996116495
  | 3=>18374687579166474495 | _=>18446462598732906495
def df:Nat → Nat | 0=>1 | 1=>2 | 2=>4 | 3=>8 | _=>16
def cm (i v:Nat):Nat :=
  Nat.lor (Nat.lor (Nat.land v (k5 i)) (Nat.land v (iu i) <<< df i)) (Nat.land v (iv i) >>> df i)
def gk (i:Nat) (r:aQ):aQ :=
  if (iu i).testBit r.val then Fin.ofNat 64 (r.val + df i) else
    if (iv i).testBit r.val then Fin.ofNat 64 (r.val - df i) else r
def eo (i:Nat) (r:aQ):Prop :=
  ((k5 i).testBit r.val = true ∧ (gk i r).val = r.val ∧ (decide (df i ≤ r.val) && (iu i).testBit (r.val - df i)) = false ∧ (iv i).testBit (df i + r.val) = false) ∨
  ((k5 i).testBit r.val = false ∧ df i ≤ r.val ∧ (gk i r).val = r.val - df i ∧ (iu i).testBit (r.val - df i) = true ∧ (iv i).testBit (df i + r.val) = false) ∨
  ((k5 i).testBit r.val = false ∧ (gk i r).val = df i + r.val ∧ (decide (df i ≤ r.val) && (iu i).testBit (r.val - df i)) = false ∧ (iv i).testBit (df i + r.val) = true)
theorem cU : ∀ (i:Fin 5) (r:aQ),eo i.val r ∧ gk i.val (gk i.val r) = r:=by
  unfold eo;decide +kernel
theorem dL (i:Nat) (hi:i < 5) (v:Nat):W (cm i v) = bt (gk i) (W v):=by
  apply aX;intro r;rw [au,aY,au]
  have e:(cm i v).testBit r.val = (((v.testBit r.val && (k5 i).testBit r.val) ||
      (decide (df i ≤ r.val) && (v.testBit (r.val - df i) && (iu i).testBit (r.val - df i)))) ||
      (v.testBit (df i + r.val) && (iv i).testBit (df i + r.val))):=by
    have s1:((Nat.land v (iu i) <<< df i).testBit r.val) =
        (decide (df i ≤ r.val) && (Nat.land v (iu i)).testBit (r.val - df i)):=by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (iu i))
    have s2:((Nat.land v (iv i) >>> df i).testBit r.val) =
        (Nat.land v (iv i)).testBit (df i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (iv i))
    unfold cm;rw [bA,bA,s1,s2,az,az,az]
  rw [e]
  rcases (cU ⟨i,hi⟩ r).1 with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩
  · change (gk i r).val = r.val at h2;rw [h2];simp only [] at h1 h3 h4;rw [h1,h4]
    cases hd:decide (df i ≤ r.val) <;> simp only [hd,Bool.false_and,Bool.true_and] at h3 ⊢
    · simp only [Bool.and_true,Bool.and_false,Bool.or_false]
    · rw [h3];simp only [Bool.and_false,Bool.or_false,Bool.and_true]
  · change (gk i r).val = r.val - df i at h3;rw [h3];simp only [] at h1 h2 h4 h5;rw [h1,h4,h5,decide_eq_true h2]
    simp only [Bool.and_false,Bool.and_true,Bool.true_and,Bool.false_or,Bool.or_false]
  · change (gk i r).val = df i + r.val at h2;rw [h2];simp only [] at h1 h3 h4;rw [h1,h4]
    cases hd:decide (df i ≤ r.val) <;> simp only [hd,Bool.false_and,Bool.true_and] at h3 ⊢
    · simp only [Bool.and_false,Bool.false_or,Bool.and_true]
    · rw [h3];simp only [Bool.and_false,Bool.false_or,Bool.and_true]
def bF (l:List Nat) (v:Nat):Nat:=l.foldl (fun v i=>cm i v) v
theorem ej : ∀ (l:List Nat) (_hl : ∀ i ∈ l,i < 5) {a b:Nat},W (bF l a) = W (bF l b) → W a = W b
  | [],_,_,_,h=>h
  | i :: l,hl,a,b,h=>by
    have hi:i < 5:=hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
    have e:W (cm i a) = W (cm i b):=ej l hl' h
    rw [dL i hi a,dL i hi b] at e
    apply aX;intro r
    have e' := congrArg (bit (gk i r)) e
    rw [aY,aY,(cU ⟨i,hi⟩ r).2] at e'
    exact e'
def fm (T:Nat) (l:List Nat):Bool:=l.all (fun i=>Nat.blt i 5) && Nat.beq (bF l T) T
theorem fK {u T k} (l:List Nat) (hT:fm T l = true) (s:List Nat)
    (h:ae u (W T) k ((s.map (bF l)).map W).toFinset):ae u (W T) k (s.map W).toFinset:=by
  simp only [fm,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hT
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
      have hs' : ae u (W (cm i T)) k ((s.map (cm i)).map W).toFinset:=by
        apply ih hl' (cm i T) (s.map (cm i))
        have e1:(s.map (cm i)).map (bF l) = s.map (bF (i :: l)):=by rw [List.map_map];rfl
        have e2:bF l (cm i T) = bF (i :: l) T:=rfl
        rw [e1,e2];exact h
      intro k' hk run
      have onto:Function.Surjective (gk i):=fun r=>⟨gk i r,(cU ⟨i,hi⟩ r).2⟩
      have r2:=e8 run (gk i) onto
      rw [← dL i hi T] at r2
      apply hs' k' hk
      have e:((s.map (cm i)).map W).toFinset = (s.map W).toFinset.image (bt (gk i)):=by
        ext v;simp only [List.mem_toFinset,List.mem_map,Finset.mem_image,exists_exists_and_eq_and,dL i hi]
      rw [e];exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2];exact h
abbrev mQ:=Nat × Nat × Nat × Nat × Nat × Nat
abbrev gG:=Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def bD (q:mQ):gG :=
  let ep0:=Nat.pow 2 q.1
  let en0:=Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1),ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0,Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0,Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def k6 (T:Nat) (q:mQ):Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  eQ T q.1 && eQ T q.2.2.2.1 && eQ T q.2.2.2.2.2 &&
  !(eQ T q.2.1) && !(eQ T q.2.2.1) && !(eQ T q.2.2.2.2.1)
theorem cJ (x y:Nat) (h:x &&& y = 0):x + y = x ^^^ y:=by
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
theorem dM (a b:Nat):b - (a &&& b) = (a &&& b) ^^^ b:=by
  have h0:(a &&& b) &&& ((a &&& b) ^^^ b) = 0:=by
    apply Nat.eq_of_testBit_eq;intro i
    simp only [Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1:(a &&& b) ^^^ ((a &&& b) ^^^ b) = b:=by
    apply Nat.eq_of_testBit_eq;intro i
    simp only [Nat.testBit_xor,Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd:=cJ (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
theorem bZ {a b K:Nat} (ha:a < 2 ^ K):Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem bG (a b i:Nat):(Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)):=by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he:=dM b a
  rw [he,Nat.testBit_xor,Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem dB {K v:Nat}:Nat.sub (2 ^ K - 1) v < 2 ^ K:=by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos:0 < 2 ^ K:=Nat.two_pow_pos K
  omega
theorem et {K v:Nat} (hv:v < 2 ^ K):Nat.land (2 ^ K - 1) v = v:=by
  apply Nat.eq_of_testBit_eq;intro i
  rw [az,Nat.testBit_two_pow_sub_one]
  by_cases hi:i < K
  · simp only [hi,decide_true,Bool.true_and]
  · have hv0:v.testBit i = false:=Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi,hv0,decide_false,Bool.false_and]
theorem dC {K v:Nat} (hv:v < 2 ^ K) {i:Nat} (hi:i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i):=by
  conv_lhs=>rw [← et hv]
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
def aV (N:Nat):Nat → Nat
  | 0=>0
  | m + 1=>Nat.add 1 (Nat.mul (aV N m) (Nat.pow 2 N))
theorem da (N:Nat) : ∀ (m x:Nat),x < 2 ^ N → Nat.mul x (aV N m) < 2 ^ (m * N)
  | 0,x,_=>by simp only [aV,Nat.zero_mul,Nat.pow_zero];exact Nat.zero_lt_one
  | m + 1,x,hx=>by
    have ih:=da N m x hx
    change x * (1 + aV N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm x (aV N m),Nat.succ_mul,Nat.pow_add,Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1:x * aV N m + 1 ≤ 2 ^ (m * N):=ih
    calc x + aV N m * x * 2 ^ N < 2 ^ N + aV N m * x * 2 ^ N:=Nat.add_lt_add_right hx _
      _ = aV N m * x * 2 ^ N + 2 ^ N:=Nat.add_comm _ _
      _ = (x * aV N m + 1) * 2 ^ N:=by rw [Nat.mul_comm (aV N m) x,Nat.add_mul,Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N:=Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N):=Nat.mul_comm _ _
theorem db (N:Nat) : ∀ (m x:Nat),x < 2 ^ N → ∀ i j,i < m → j < N →
    (Nat.mul x (aV N m)).testBit (i * N + j) = x.testBit j
  | 0,_,_,i,_,hi,_=>by omega
  | m + 1,x,hx,i,j,hi,hj=>by
    have e:Nat.mul x (aV N (m + 1)) = 2 ^ N * Nat.mul x (aV N m) + x:=by
      change x * (1 + aV N m * 2 ^ N) = _
      rw [Nat.mul_add,Nat.mul_one,Nat.add_comm x,← Nat.mul_assoc,Nat.mul_comm x (aV N m)]
      rw [Nat.mul_comm (aV N m) x,Nat.mul_comm (x * aV N m) (2 ^ N)]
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
      exact db N m x hx i' j (by omega) hj
def bq (bU bc:Nat) (w:Nat):List Nat → Nat
  | []=>0
  | m :: ms=>Nat.lor (bif eR w m then bU else 0) (Nat.mul (bq bU bc w ms) bc)
theorem fg (N w:Nat) : ∀ P:List Nat,
    bq (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | []=>by simp only [List.map_nil,bq,List.length_nil,Nat.zero_mul,Nat.pow_zero,Nat.lt_one_iff]
  | p :: ps=>by
    have ih:=fg N w ps
    simp only [List.map_cons,bq,List.length_cons,Nat.succ_mul,cc]
    apply Nat.or_lt_two_pow
    · have h1:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N:=by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N;exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change bq (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem fh (N w:Nat) : ∀ (P:List Nat) i j (hi:i < P.length) (_hj:j < N),
    (bq (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [],_,_,hi,_=>by simp only [List.length_nil,Nat.not_lt_zero] at hi
  | p :: ps,i,j,hi,hj=>by
    simp only [List.map_cons,bq,bA,cc]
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
      have gP:i' * N + N + j - N = i' * N + j:=by omega
      rw [gP]
      exact fh N w ps i' j (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hi;exact hi) hj
def aw (w:Nat):List Nat → Nat
  | []=>0
  | m :: ms=>Nat.lor (bif eR w m then 1 else 0) (Nat.mul (aw w ms) 2)
theorem cv (w:Nat) : ∀ Q:List Nat,aw w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | []=>by simp only [List.map_nil,aw,List.length_nil,Nat.pow_zero,Nat.lt_one_iff]
  | q :: qs=>by
    have ih:=cv w qs
    simp only [List.map_cons,aw,List.length_cons,Nat.pow_succ,cc]
    change ((bif w.testBit q then 1 else 0) ||| (aw w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1:(bif w.testBit q then 1 else 0) < 2 ^ 1:=by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ];exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem dA (w:Nat) : ∀ (Q:List Nat) j (hj:j < Q.length),
    (aw w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [],_,hj=>by simp only [List.length_nil,Nat.not_lt_zero] at hj
  | q :: qs,j,hj=>by
    simp only [List.map_cons,aw,bA,cc]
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
      exact dA w qs j' (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hj;exact hj)
theorem dQ {T k:Nat} {uB:Bool} {P Q l:List Nat} {mask:Nat}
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
  · obtain ⟨v,hv,hvp,hvq⟩:=cK run rfl (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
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
def dn:Nat → Nat → List α → Index α
  | 0,_,xs=>Index.leaf xs
  | fuel + 1,n,xs =>
    if Nat.ble n 8 then Index.leaf xs else
      let mid:=Nat.div n 2
      Index.branch mid (dn fuel mid (xs.take mid)) (dn fuel (Nat.sub n mid) (xs.drop mid))
def bv (l:List α):Index α:=dn 16 l.length l
def cZ:Index α → Nat → Option α
  | .nil,_=>none
  | .node (.inl xs) _ _,i=>mN xs i
  | .node (.inr mid) l r,i=>if Nat.blt i mid then cZ l i else cZ r (Nat.sub i mid)
def Index.flatten:Index α → List α
  | .nil=>[]
  | .node (.inl xs) _ _=>xs
  | .node (.inr _) left right=>Index.flatten left ++ Index.flatten right
theorem cL {eS:Index α} {i:Nat} {x:α} (h:cZ eS i = some x) :
    x ∈ Index.flatten eS:=by
  induction eS generalizing i with
  | nil=>contradiction
  | node tag left right hl hr =>
    cases tag with
    | inl xs=>exact eL h
    | inr mid =>
      simp only [cZ] at h
      split at h
      · exact List.mem_append_left _ (hl h)
      · exact List.mem_append_right _ (hr h)
abbrev Tabs:=List bP × List mQ × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t:Tabs):List bP:=t.1
def Tabs.kws (t:Tabs):List mQ:=t.2.1
def Tabs.perms (t:Tabs):List (List Nat):=t.2.2.1
def Tabs.mts (t:Tabs):List Nat:=t.2.2.2.1
def Tabs.xts (t:Tabs):List Nat:=t.2.2.2.2
def eB (u:Bool) (k n0 n1 nl:Nat) (cuts:Index bP) (_kwms:Index gG)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (ad:List Nat) (a b z:Nat) (ka kb:Bool) (i:Nat):Bool :=
  bif Nat.blt i n0 then (match cZ cuts i with
    | some c=>ey u k ad a b z ka kb c
    | none=>false)
  else
    let d:=Nat.sub i n1
    match mN perms (Nat.div d nl),cZ nx (Nat.mod d nl) with
    | some l,some s =>
      let kd:=bd ad a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w=>mem1 w s) else kd.all (fun w=>mem1 (bF l w) s))
    | _,_=>false
def aM:List (Nat × Nat × Nat × Nat) → List Nat
  | []=>[0]
  | (_,_,_,kw) :: ws=>match aM ws with | []=>[kw] | sf :: sfs=>Nat.lor kw sf :: sf :: sfs
def cX (u:Bool) (aB k rlen n0 n1 nl:Nat) (cuts:Index bP) (aK:Index gG)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (D aC:List Nat) (a b z:Nat) (ka kb:Bool) (m:Nat) (hs:List Nat):Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m aB) then some hs
  else match hs with
    | h :: hs' => if eB u k n0 n1 nl cuts aK perms nx (D ++ aC) a b z ka kb h then some hs' else none
    | []=>none
def aN (u:Bool) (aB k rlen n0 n1 nl:Nat) (cuts:Index bP) (aK:Index gG)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (a b z cM dJ al kz:Nat) (D aC hs:List Nat):Option (List Nat) :=
  let m0:=Nat.lor al kz
  match cX u aB k rlen n0 n1 nl cuts aK perms nx D aC a b z true true (Nat.lor m0 (Nat.lor cM dJ)) hs with
  | none=>none
  | some hs1 =>
  match cX u aB k rlen n0 n1 nl cuts aK perms nx D aC a b z true false (Nat.lor m0 cM) hs1 with
  | none=>none
  | some hs2 =>
  match cX u aB k rlen n0 n1 nl cuts aK perms nx D aC a b z false true (Nat.lor m0 dJ) hs2 with
  | none=>none
  | some hs3 =>
  cX u aB k rlen n0 n1 nl cuts aK perms nx D aC a b z false false m0 hs3
def bE (u:Bool) (aB k rlen n0 n1 nl:Nat) (cuts:Index bP) (aK:Index gG)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (a ua va cM b ub vb dJ al:Nat) (D aC hs:List Nat):Option (List Nat) :=
  bif u then
    let z0:=Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 bz || mem1 z0 s then some hs
      else aN true aB k rlen n0 n1 nl cuts aK perms nx a b z0 cM dJ al (Nat.xor (Nat.land ua ub) (Nat.land va vb)) D aC hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 bz || mem1 z1 s then some hs1
      else aN true aB k rlen n0 n1 nl cuts aK perms nx a b z1 cM dJ al (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) D aC hs1) with
    | none=>none
    | some hs2 =>
    let z2:=Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 bz || mem1 z2 s then some hs2
      else aN true aB k rlen n0 n1 nl cuts aK perms nx a b z2 cM dJ al (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) D aC hs2) with
    | none=>none
    | some hs3 =>
    let z3:=Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 bz || mem1 z3 s then some hs3
    else aN true aB k rlen n0 n1 nl cuts aK perms nx a b z3 cM dJ al (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) D aC hs3
  else
    let z0:=Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 bz || mem1 z0 s then some hs
      else aN false aB k rlen n0 n1 nl cuts aK perms nx a b z0 cM dJ al (Nat.land (Nat.land ua ub) (Nat.lor va vb)) D aC hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 bz || mem1 z1 s then some hs1
    else aN false aB k rlen n0 n1 nl cuts aK perms nx a b z1 cM dJ al (Nat.land (Nat.lor ua ub) (Nat.land va vb)) D aC hs1
def fv (u:Bool) (aB k rlen n0 n1 nl:Nat) (cuts:Index bP) (aK:Index gG)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (a ua va cM:Nat) (D:List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (b,ub,vb,dJ) :: bs,_ :: aC,_ :: sfs,aO,hs =>
    let jf:=match sfs with | x :: _=>x | []=>0
    let al:=Nat.lor aO jf
    match bE u aB k rlen n0 n1 nl cuts aK perms nx s a ua va cM b ub vb dJ al D aC hs with
    | none=>none
    | some hs' => fv u aB k rlen n0 n1 nl cuts aK perms nx s a ua va cM (b :: D) bs aC sfs (Nat.lor aO dJ) hs'
  | _,_,_,_,hs=>some hs
def gt (u:Bool) (aB k rlen n0 n1 nl:Nat) (cuts:Index bP) (aK:Index gG)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (D:List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (a,ua,va,cM) :: as,_ :: asWs,_ :: sfs,aO,hs =>
    match fv u aB k rlen n0 n1 nl cuts aK perms nx s a ua va cM D as asWs sfs aO hs with
    | none=>none
    | some hs' => gt u aB k rlen n0 n1 nl cuts aK perms nx s (a :: D) as asWs sfs (Nat.lor aO cM) hs'
  | _,_,_,_,hs=>some hs
def k8 (u:Bool) (bU bc cq aB:Nat) (PM QM:List Nat) (w:Nat):Nat × Nat × Nat × Nat :=
  let uw:=bq bU bc w PM
  let vw:=Nat.mul (aw w QM) cq
  let vw' := bif u then vw else Nat.sub aB vw
  (w,uw,vw',bif u then Nat.xor uw vw' else Nat.land uw vw')
def jg (u:Bool) (T:Nat) (k n0 n1 nl bU bc cq aB:Nat) (PM QM:List Nat)
    (cuts:Index bP) (aK:Index gG)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s hs:List Nat):Option (List Nat) :=
  if !(ko s && !(mem1 T s)) then none
  else
    let cR:=s.map (k8 u bU bc cq aB PM QM)
    gt u aB k (s.length - 2) n0 n1 nl cuts aK perms nx s [] cR s (aM cR) 0 hs
def cj (u:Bool) (T k n0 n1 nl bU bc cq aB:Nat) (PM QM:List Nat)
    (cuts:Index bP) (aK:Index gG) (perms:List (List Nat)) (nx:Index (List Nat)) :
    List (List Nat) → List Nat → Bool
  | [],_=>true
  | s :: ss,hs =>
    match jg u T k n0 n1 nl bU bc cq aB PM QM cuts aK perms nx s hs with
    | none=>false
    | some hs' => cj u T k n0 n1 nl bU bc cq aB PM QM cuts aK perms nx ss hs'
abbrev aL (u:Bool) (R:List Nat) (T:Nat) (t:Tabs):Prop :=
  (∀ c ∈ t.cuts,iq u R T c) ∧ t.kws.all (k6 T) = true ∧ t.perms.all (fm T) = true ∧
  t.mts.all (fun p=>Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n=>Nat.blt n 64 && !(T.testBit n)) = true
def d3 (T:Nat) (t:Tabs):Bool :=
  t.kws.all (k6 T) && t.perms.all (fm T) &&
  t.mts.all (fun p=>Nat.blt p 64 && eQ T p) &&
  t.xts.all (fun n=>Nat.blt n 64 && !(eQ T n))
theorem aA {u R T t} (hc : ∀ c ∈ t.cuts,iq u R T c) (h:d3 T t = true):aL u R T t:=by
  simp only [d3,fR,Bool.and_eq_true] at h
  exact ⟨hc,h.1.1.1,h.1.1.2,h.1.2,h.2⟩
theorem fw {u R T t k ap o ad a b ja jb i} {ct:Index bP} {nx:Index (List Nat)} (ht:aL u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = ap)
    (hn : ∀ s ∈ ap,ae u (W T) k (s.map W).toFinset)
    (ho4:eM u o = true) (nk:(bC ad a b (nb o a b) ja jb).Nodup)
    (_sub : ∀ x ∈ bd ad a b (nb o a b) ja jb,x < 2 ^ 64)
    (hi:eB u k t.cuts.length (t.cuts.length + t.kws.length) ap.length ct (bv (t.kws.map bD)) t.perms nx ad a b (nb o a b) ja jb i = true) :
    ae u (W T) k (bC ad a b (nb o a b) ja jb).toFinset:=by
  unfold eB at hi
  dsimp only at hi
  cases h1:Nat.blt i t.cuts.length
  · rw [h1,Bool.cond_false] at hi
    cases hp1:mN t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) ap.length) with
    | none=>rw [hp1] at hi;exact Bool.noConfusion hi
    | some l =>
      cases hn1:cZ nx (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) ap.length) with
      | none=>rw [hp1,hn1] at hi;exact Bool.noConfusion hi
      | some s =>
        rw [hp1,hn1] at hi
        dsimp only at hi
        simp only [Bool.and_eq_true] at hi
        obtain ⟨dE,hall0⟩:=hi
        have hall : ∀ x ∈ bd ad a b (nb o a b) ja jb,mem1 (bF l x) s = true:=by
          cases hel:l.isEmpty
          · rw [hel,Bool.cond_false,List.all_eq_true] at hall0;exact hall0
          · rw [hel,Bool.cond_true,List.all_eq_true] at hall0
            have hl0:l = []:=by cases l with | nil=>rfl | cons _ _=>exact False.elim (Bool.false_ne_true hel)
            subst hl0;exact hall0
        have hsym:=List.all_eq_true.mp ht.2.2.1 l (eL hp1)
        have hlt5 : ∀ j ∈ l,j < 5:=by
          simp only [fm,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hsym;exact hsym.1
        rw [← dP]
        apply fK l hsym
        have gP:(((bd ad a b (nb o a b) ja jb).map (bF l)).map W).toFinset ⊆ (s.map W).toFinset:=by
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
              exact hd.1 ⟨y,hy,ej l hlt5 he⟩
          exact hgen _ (gw nk)
        have hcard:(s.map W).toFinset.card ≤ (((bd ad a b (nb o a b) ja jb).map (bF l)).map W).toFinset.card:=by
          rw [List.toFinset_card_of_nodup ndp,List.length_map,List.length_map,Nat.eq_of_beq_eq_true dE]
          have hle:=List.toFinset_card_le (s.map W)
          rw [List.length_map] at hle
          exact hle
        rw [Finset.eq_of_subset_of_card_le gP hcard]
        exact hn s (hnx ▸ cL hn1)
  · rw [h1,Bool.cond_true] at hi
    cases hg:cZ ct i with
    | none=>rw [hg] at hi;exact Bool.noConfusion hi
    | some q=>rw [hg] at hi;exact go (ht.1 q (hct ▸ cL hg)) ho4 nk hi
def cV (u:Bool) (P Q:List Nat) (x:Nat × Nat × Nat × Nat):Prop :=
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
theorem dR (u:Bool) (P Q:List Nat):ak u P Q 0 [] :=
  ⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw=>by cases hw⟩
theorem aJ {u P Q m1 m2 l1 l2} (h1:ak u P Q m1 l1) (h2:ak u P Q m2 l2) :
    ak u P Q (Nat.lor m1 m2) (l1 ++ l2):=by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1,fun i j hi hj w hw hm => ?_⟩
  rw [bA,Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem bo {u P Q x} (hx:cV u P Q x):ak u P Q x.2.2.2 [x.1]:=by
  refine ⟨hx.2.2.1,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw;subst hw
  have htb:=(hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu:u <;> simp only [hu,Bool.false_eq_true,ite_false,ite_true] at htb ⊢
  · cases hx1:x.1.testBit P[i] <;> cases hx2:x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb;exact htb))
  · cases hx1:x.1.testBit P[i] <;> cases hx2:x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb;exact htb))
theorem jj (u:Bool) (P Q:List Nat) {w:Nat} (hw:w < 2 ^ 64) :
    let vw:=Nat.mul (aw w (Q.map (Nat.pow 2))) (aV Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    cV u P Q (w,bq (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (bq (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (bq (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'):=by
  set M:=P.length;set N:=Q.length
  set uw:=bq (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw:=Nat.mul (aw w (Q.map (Nat.pow 2))) (aV N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw:uw < 2 ^ (M * N):=fg N w P
  have hvw:vw < 2 ^ (M * N):=da N M (aw w (Q.map (Nat.pow 2))) (cv w Q)
  have hall:Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1:=rfl
  have hvw' : vw' < 2 ^ (M * N):=by
    cases hu:u
    · simp only [vw',hu,Bool.cond_false,hall];exact dB
    · simp only [vw',hu,Bool.cond_true];exact hvw
  have hkw:(bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N):=by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw,hvw',hkw,hw,fun i j hi hj => ?_⟩
  have etu:=fh N w P i j hi hj
  have etv:vw.testBit (i * N + j) = w.testBit Q[j]:=by
    rw [db N M (aw w (Q.map (Nat.pow 2))) (cv w Q) i j hi hj,dA w Q j hj]
  have hlt_idx:i * N + j < M * N:=by
    calc i * N + j < i * N + N:=Nat.add_lt_add_left hj _
      _ = (i + 1) * N:=by rw [Nat.succ_mul]
      _ ≤ M * N:=Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])):=by
    cases hu:u
    · simp only [vw',hu,Bool.cond_false,Bool.false_eq_true,↓reduceIte]
      rw [hall,dC hvw hlt_idx,etv]
    · simp only [vw',hu,Bool.cond_true,↓reduceIte];exact etv
  refine ⟨etu,etv',?_⟩
  cases u
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_false,az,etu,etv']
    simp only [Bool.false_eq_true,↓reduceIte]
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_true,cA,etu,etv']
    simp only [↓reduceIte]
theorem en (u:Bool) (P Q:List Nat) : ∀ (ws:List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws,cV u P Q x) →
    ak u P Q ((aM ws).headD 0) (ws.map Prod.fst)
  | [],_=>dR u P Q
  | x :: xs,hxs=>by
    have ih:=en u P Q xs (fun y hy=>hxs y (List.mem_cons_of_mem _ hy))
    have hx:=bo (hxs x (List.mem_cons_self ..))
    unfold aM
    cases hs:aM xs with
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
theorem dS {u:Bool} {P Q:List Nat} {z kz:Nat}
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
theorem eC {u:Bool} {P Q:List Nat} {z uz vz:Nat}
    (hu_lt:uz < 2 ^ (P.length * Q.length)) (hv_lt:vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi:i < P.length) (_hj:j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    ak u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z]:=by
  set K:=P.length * Q.length
  have hk_lt:(bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K:=by
    cases u
    · exact Nat.and_lt_two_pow _ dB
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw;subst hw
  obtain ⟨eu,ev⟩:=hz_bit i j hi hj
  have hlt_idx:i * Q.length + j < K:=by
    calc i * Q.length + j < i * Q.length + Q.length:=Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length:=by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length:=Nat.mul_le_mul_right Q.length hi
  cases hu:u <;> simp only [hu,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_false,ite_true] at hm ⊢
  · rw [az,dC hv_lt hlt_idx,eu,ev] at hm
    cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm;exact hm))
  · rw [cA,eu,ev] at hm
    cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm;exact hm))
theorem bg (ad:List Nat) (a b z:Nat) (ja jb:Bool) :
    ((ad ++ z :: aE ja a (aE jb b [])).map W).toFinset = (bC ad a b z ja jb).toFinset:=by
  ext v;cases ja <;> cases jb <;> simp only [bC,aE,Bool.false_eq_true,ite_true,ite_false,List.map_append,List.map_cons,List.map_nil,List.toFinset_append,List.toFinset_cons,List.toFinset_nil,Finset.mem_union,Finset.mem_insert,Finset.notMem_empty,or_false] <;> simp only [or_comm,or_left_comm,or_assoc]
theorem cY {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
    {ap:List (List Nat)} {ct:Index bP} {nx:Index (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {m:Nat} {D aC hs hs' : List Nat} {extra:List Nat}
    (ht:aL u R T0 t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = ap) (hn : ∀ sx ∈ ap,ae u (W T0) k (sx.map W).toFinset)
    (ho4:eM u o = true) (nk:(bC (D ++ aC) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ bd (D ++ aC) a b (nb o a b) ja jb,x < 2 ^ 64)
    (rlen_eq:s.length - 2 = (D ++ aC).length) (hfit:(D ++ aC).length + (bl ja + bl jb) ≤ k)
    (hmc:ak u t.mts t.xts m ((D ++ aC) ++ extra))
    (hefin:(((D ++ aC) ++ extra).map W).toFinset = (bC (D ++ aC) a b (nb o a b) ja jb).toFinset)
    (hbr:cX u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) ap.length ct (bv (t.kws.map bD)) t.perms nx
      D aC a b (nb o a b) ja jb m hs = some hs') :
    ae u (W T0) k (bC (D ++ aC) a b (nb o a b) ja jb).toFinset:=by
  unfold cX at hbr
  cases hc:Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc,Bool.false_eq_true,↓reduceIte] at hbr
    cases hs with
    | nil=>cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi:eB u k t.cuts.length (t.cuts.length + t.kws.length) ap.length ct (bv (t.kws.map bD)) t.perms nx (D ++ aC) a b (nb o a b) ja jb h
      · rw [hi] at hbr;cases hbr
      · exact fw ht hct hnx hn ho4 nk sub hi
  · simp only [Bool.or_eq_true,Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso;rw [Nat.blt_eq] at hsz;change k < s.length - 2 + (bl ja + bl jb) at hsz;rw [rlen_eq] at hsz;omega
    · rw [← hefin];exact dQ ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem ew {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
    {ap:List (List Nat)} {ct:Index bP} {nx:Index (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {cM dJ al kz:Nat} {D aC hs hs' : List Nat}
    (ht:aL u R T0 t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = ap) (hn : ∀ sx ∈ ap,ae u (W T0) k (sx.map W).toFinset)
    (ndW:(s.map W).Nodup) (hlt_s : ∀ x ∈ s,x < 2 ^ 64) (ho4:aH u o)
    (hperm:(a :: b :: (D ++ aC)).Perm s)
    (hfit:(D ++ aC).length + (bl ja + bl jb) ≤ k)
    (ha_lt:a < 2 ^ 64) (hb_lt:b < 2 ^ 64)
    (hfresh:W (nb o a b) ∉ s.map W)
    (hkR:ak u t.mts t.xts al (D ++ aC))
    (hka:ak u t.mts t.xts cM [a]) (hkb:ak u t.mts t.xts dJ [b])
    (hkz:ak u t.mts t.xts kz [nb o a b])
    (hchk:aN u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) ap.length ct (bv (t.kws.map bD)) t.perms nx
      a b (nb o a b) cM dJ al kz D aC hs = some hs') :
    ae u (W T0) k (bC (D ++ aC) a b (nb o a b) ja jb).toFinset:=by
  have _:=R
  set z:=nb o a b
  have opk:eM u o = true:=by
    cases u
    · rcases ho4 with h | ⟨h,_⟩
      · simpa only [eM,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp:((a :: b :: (D ++ aC)).map W).Nodup:=(hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
  have nk:(bC (D ++ aC) a b z ja jb).Nodup:=by
    have n1:=cD jb (W b) _ ndp.2.2 ndp.2.1
    have n2:W a ∉ aE jb (W b) ((D ++ aC).map W):=by
      cases jb
      · exact ndp.1.2
      · simp only [aE,ite_true,List.mem_cons,not_or];exact ndp.1
    refine List.nodup_cons.mpr ⟨?_,cD ja _ _ n1 n2⟩
    intro hm;apply hfresh
    have sub:W z ∈ (a :: b :: (D ++ aC)).map W:=by
      rcases c9 hm with h | h
      · rw [h];exact List.mem_cons_self ..
      · rcases c9 h with h | h
        · rw [h];exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ bd (D ++ aC) a b z ja jb,x < 2 ^ 64:=by
    intro x hx'
    rcases fy hx' with rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ | hx'
    · have la:Nat.land a b < 2 ^ 64:=Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z,nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold aN at hchk
  dsimp only at hchk
  have rlen_eq:s.length - 2 = (D ++ aC).length:=by
    have hp:=hperm.length_eq;simp only [List.length_cons] at hp;omega
  set aB:=2 ^ (t.mts.length * t.xts.length) - 1
  set n0:=t.cuts.length
  set n1:=t.cuts.length + t.kws.length
  set nl:=ap.length
  set cuts:=ct
  set aK:=bv (t.kws.map bD)
  set m0:=Nat.lor al kz
  cases h1:cX u aB k (s.length - 2) n0 n1 nl cuts aK t.perms nx D aC a b z true true (Nat.lor m0 (Nat.lor cM dJ)) hs with
  | none=>rw [h1] at hchk;cases hchk
  | some hs1 =>
    rw [h1] at hchk;dsimp only at hchk
    cases h2:cX u aB k (s.length - 2) n0 n1 nl cuts aK t.perms nx D aC a b z true false (Nat.lor m0 cM) hs1 with
    | none=>rw [h2] at hchk;cases hchk
    | some hs2 =>
      rw [h2] at hchk;dsimp only at hchk
      cases h3:cX u aB k (s.length - 2) n0 n1 nl cuts aK t.perms nx D aC a b z false true (Nat.lor m0 dJ) hs2 with
      | none=>rw [h3] at hchk;cases hchk
      | some hs3 =>
        rw [h3] at hchk;dsimp only at hchk
        cases ja <;> cases jb
        · exact cY ht hct hnx hn opk nk sub rlen_eq hfit (aJ hkR hkz) (bg (D ++ aC) a b z false false) hchk
        · exact cY ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aJ (aJ hkR hkz) hkb;rwa [List.append_assoc] at h) (bg (D ++ aC) a b z false true) h3
        · exact cY ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aJ (aJ hkR hkz) hka;rwa [List.append_assoc] at h) (bg (D ++ aC) a b z true false) h2
        · exact cY ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aJ (aJ hkR hkz) (aJ hka hkb);rwa [List.append_assoc] at h) (bg (D ++ aC) a b z true true) h1
theorem fi {u:Bool} {R:List Nat} {T:Nat} {t:Tabs} {k:Nat}
    {ap:List (List Nat)} {ct:Index bP} {nx:Index (List Nat)} {s:List Nat} {a ua va cM b ub vb dJ al o:Nat} {ja jb:Bool}
    {D aC hs hs_out:List Nat}
    (ht:aL u R T t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = ap) (hn : ∀ sx ∈ ap,ae u (W T) k (sx.map W).toFinset)
    (ndW:(s.map W).Nodup) (hlt_s : ∀ x ∈ s,x < 2 ^ 64) (ho4:aH u o)
    (hperm:(a :: b :: (D ++ aC)).Perm s) (hfit:(D ++ aC).length + (bl ja + bl jb) ≤ k)
    (ha:cV u t.mts t.xts (a,ua,va,cM)) (hb:cV u t.mts t.xts (b,ub,vb,dJ))
    (hkR:ak u t.mts t.xts al (D ++ aC))
    (hfresh:W (nb o a b) ∉ s.map W) (hnot0:W (nb o a b) ≠ zero) (hnot1:W (nb o a b) ≠ dg)
    (hpk:bE u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) ap.length ct (bv (t.kws.map bD)) t.perms nx
      s a ua va cM b ub vb dJ al D aC hs = some hs_out) :
    ae u (W T) k (bC (D ++ aC) a b (nb o a b) ja jb).toFinset:=by
  have chk1:=fun hs1 hs2 kz hkz hchk =>
    ew ht hct hnx hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (bo ha) (bo hb) (kz:=kz) hkz (hs:=hs1) (hs' := hs2) hchk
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
          a b (Nat.land a b) cM dJ al (Nat.land (Nat.land ua ub) (Nat.lor va vb)) D aC hs) with
    | none=>rw [hr0] at hpk;cases hpk
    | some hs1 =>
      rw [hr0] at hpk;dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf,_⟩
      · have ho01:o = 0 ∨ o = 1:=by omega
        rcases ho01 with rfl | rfl
        · have hns:=bi hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bz || mem1 (Nat.land a b) s) = false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
          have hkz:=dS (u:=false) (z:=nb 0 a b) (kz:=Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj=>by
            rw [az,az,bA,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [az,az];cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns:=bi hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bz || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
          have hkz:=dS (u:=false) (z:=nb 1 a b) (kz:=Nat.land (Nat.lor ua ub) (Nat.land va vb))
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
          a b (Nat.land a b) cM dJ al (Nat.xor (Nat.land ua ub) (Nat.land va vb)) D aC hs) with
    | none=>rw [hr0] at hpk;cases hpk
    | some hs1 =>
      rw [hr0] at hpk;dsimp only at hpk
      cases hr1:(if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bz || mem1 (Nat.lor a b) s then some hs1
          else aN true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) ap.length ct (bv (t.kws.map bD)) t.perms nx
            a b (Nat.lor a b) cM dJ al (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) D aC hs1) with
      | none=>rw [hr1] at hpk;cases hpk
      | some hs2 =>
        rw [hr1] at hpk;dsimp only at hpk
        cases hr2:(if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) bz || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else aN true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) ap.length ct (bv (t.kws.map bD)) t.perms nx
              a b (Nat.xor a (Nat.land a b)) cM dJ al (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) D aC hs2) with
        | none=>rw [hr2] at hpk;cases hpk
        | some hs3 =>
          rw [hr2] at hpk;dsimp only at hpk
          have ho03:o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3:=by rcases ho4 with h | ⟨_,h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns:=bi hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bz || mem1 (Nat.land a b) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
            have hkz:=eC (u:=true) (z:=nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj=>by
              dsimp only;rw [Nat.testBit_and,Nat.testBit_and,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [az,az];exact ⟨rfl,rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns:=bi hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bz || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr1
            have hkz:=eC (u:=true) (z:=nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj=>by
              dsimp only;rw [Nat.testBit_or,Nat.testBit_or,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [bA,bA];exact ⟨rfl,rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns:=bi hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) bz || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr2
            have hkz:=eC (u:=true) (z:=nb 2 a b) (@bZ ua ub _ ha.1) (@bZ va vb _ ha.2.1) (fun i j hi hj=>by
              rw [bG,bG,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [cA,az,cA,az]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns:=bi hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) bz || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
            have hkz:=eC (u:=true) (z:=nb 3 a b) (@bZ ub ua _ hb.1) (@bZ vb va _ hb.2.1) (fun i j hi hj=>by
              rw [bG,bG,hb_u i j hi hj,ha_u i j hi hj,hb_v i j hi hj,ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [cA,az,cA,az]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem fU {u:Bool} {aB k rlen n0 n1 nl:Nat} {cuts:Index bP} {aK:Index gG}
    {perms:List (List Nat)} {nx:Index (List Nat)} {s:List Nat} {P Q:List Nat}
    {a ua va cM:Nat} :
    ∀ (ws:List (Nat × Nat × Nat × Nat)) (wsWs D:List Nat) (aO:Nat) (hs hs_out:List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws,cV u P Q x) → ak u P Q aO D →
    fv u aB k rlen n0 n1 nl cuts aK perms nx s a ua va cM D ws wsWs (aM ws) aO hs = some hs_out →
    ∀ w ∈ ws,∃ (pW bW:List Nat) (al:Nat) (hs' hs_r:List Nat),
      (w.1 :: (pW ++ bW)).Perm (D ++ ws.map Prod.fst) ∧
      ak u P Q al (pW ++ bW) ∧
      bE u aB k rlen n0 n1 nl cuts aK perms nx s a ua va cM w.1 w.2.1 w.2.2.1 w.2.2.2 al pW bW hs' = some hs_r:=by
  intro ws
  induction ws with
  | nil=>intro _ _ _ _ _ _ _ _ _ w hw;cases hw
  | cons hd tl ih =>
    intro wsWs D aO hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil=>cases hwsWs
    | cons b0 tlWs =>
      have htlWs:tlWs = tl.map Prod.fst:=(List.cons.inj hwsWs).2
      have hhd:cV u P Q hd:=hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl,cV u P Q x:=fun x hx=>hws x (List.mem_cons_of_mem _ hx)
      have hsuf:=en u P Q tl htl
      unfold fv at hgo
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
        have hsf_cov:ak u P Q sf (tl.map Prod.fst):=by simp only [hst,List.headD_cons] at hsuf;exact hsuf
        have hkR:=aJ hkP hsf_cov
        cases hpk_eq:bE u aB k rlen n0 n1 nl cuts aK perms nx s a ua va cM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor aO sf) D tlWs hs with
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
            have hgo'' : fv u aB k rlen n0 n1 nl cuts aK perms nx s a ua va cM (hd.1 :: D) tl tlWs (aM tl) (Nat.lor aO hd.2.2.2) hs1 = some hs_out:=by
              rw [hst];exact hgo
            obtain ⟨pW,bW,al,hs',hs_r,hp',hk',hpk'⟩:=ih tlWs (hd.1 :: D) (Nat.lor aO hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW,bW,al,hs',hs_r,hp'.trans ?_,hk',hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem it {u:Bool} {aB k rlen n0 n1 nl:Nat} {cuts:Index bP} {aK:Index gG}
    {perms:List (List Nat)} {nx:Index (List Nat)} {s:List Nat} {P Q:List Nat} :
    ∀ (ws:List (Nat × Nat × Nat × Nat)) (wsWs D:List Nat) (aO:Nat) (hs hs_out:List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws,cV u P Q x) → ak u P Q aO D →
    gt u aB k rlen n0 n1 nl cuts aK perms nx s D ws wsWs (aM ws) aO hs = some hs_out →
    ∀ x ∈ ws,∀ y ∈ ws,x.1 ≠ y.1 →
      (∃ (pW bW:List Nat) (al:Nat) (hs' hs_r:List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (D ++ ws.map Prod.fst) ∧
        ak u P Q al (pW ++ bW) ∧
        bE u aB k rlen n0 n1 nl cuts aK perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 al pW bW hs' = some hs_r) ∨
      (∃ (pW bW:List Nat) (al:Nat) (hs' hs_r:List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (D ++ ws.map Prod.fst) ∧
        ak u P Q al (pW ++ bW) ∧
        bE u aB k rlen n0 n1 nl cuts aK perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 al pW bW hs' = some hs_r):=by
  intro ws
  induction ws with
  | nil=>intro _ _ _ _ _ _ _ _ _ x hx;cases hx
  | cons hd tl ih =>
    intro wsWs D aO hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil=>cases hwsWs
    | cons a0 tlWs =>
      have htlWs:tlWs = tl.map Prod.fst:=(List.cons.inj hwsWs).2
      have hhd:cV u P Q hd:=hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl,cV u P Q z:=fun z hz=>hws z (List.mem_cons_of_mem _ hz)
      unfold gt at hgo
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
        cases hbk0:fv u aB k rlen n0 n1 nl cuts aK perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 D tl tlWs (sf :: sfs) aO hs with
        | none=>rw [hbk0] at hgo;cases hgo
        | some hs1 =>
          rw [hbk0] at hgo;dsimp only at hgo
          have hbk:fv u aB k rlen n0 n1 nl cuts aK perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 D tl tlWs (aM tl) aO hs = some hs1:=by
            rw [hst];exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW,bW,al,hs',hs_r,hp',hk',hpk'⟩:=fU tl tlWs D aO hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW,bW,al,hs',hs_r,(List.Perm.cons x.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons];exact List.perm_middle.symm
          · obtain ⟨pW,bW,al,hs',hs_r,hp',hk',hpk'⟩:=fU tl tlWs D aO hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW,bW,al,hs',hs_r,(List.Perm.cons y.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons];exact List.perm_middle.symm
          · have hkP' : ak u P Q (Nat.lor aO hd.2.2.2) (hd.1 :: D):=by
              have hc:=aJ (bo hhd) hkP
              rwa [show Nat.lor hd.2.2.2 aO = Nat.lor aO hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : gt u aB k rlen n0 n1 nl cuts aK perms nx s (hd.1 :: D) tl tlWs (aM tl) (Nat.lor aO hd.2.2.2) hs1 = some hs_out:=by rw [hst];exact hgo
            have res:=ih tlWs (hd.1 :: D) (Nat.lor aO hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm:((hd.1 :: D) ++ tl.map Prod.fst).Perm (D ++ (hd :: tl).map Prod.fst):=by
              rw [List.map_cons];exact List.perm_middle.symm
            rcases res with ⟨pW,bW,al,hs',hs_r,hp',hk',hpk'⟩ | ⟨pW,bW,al,hs',hs_r,hp',hk',hpk'⟩
            · exact Or.inl ⟨pW,bW,al,hs',hs_r,hp'.trans hm,hk',hpk'⟩
            · exact Or.inr ⟨pW,bW,al,hs',hs_r,hp'.trans hm,hk',hpk'⟩
theorem k0 {u R T E t k ap s hs hs_out} {ct:Index bP} {nx:Index (List Nat)} (hB:bk T R E = true) (ht:aL u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = ap)
    (hn : ∀ sx ∈ ap,ae u (W T) k (sx.map W).toFinset)
    (h:jg u T k t.cuts.length (t.cuts.length + t.kws.length) ap.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aV t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (bv (t.kws.map bD)) t.perms nx s hs = some hs_out) :
    ae u (W T) (k + 1) (s.map W).toFinset:=by
  have b:=bN hB
  unfold jg at h
  dsimp only at h
  cases hpre:ko s && !(mem1 T s)
  · simp only [hpre,Bool.not_false,↓reduceIte] at h;cases h
  · simp only [hpre,Bool.not_true,Bool.false_eq_true,↓reduceIte] at h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at hpre
    obtain ⟨ha,hT⟩:=hpre
    obtain ⟨nd,ndW⟩:=gn ha
    have lt:=(gI ha).2
    have hTm:W T ∉ s.map W:=by
      intro hm;obtain ⟨x,hx,e⟩:=List.mem_map.mp hm
      have:=jm (lt x hx) b.1 e;subst this
      have:mem1 x s = true:=List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
      rw [hT] at this;exact Bool.noConfusion this
    let cR:=s.map (k8 u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (aV t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst:cR.map Prod.fst = s:=by
      rw [List.map_map];exact (List.map_congr_left fun _ _=>rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ cR,cV u t.mts t.xts x:=by
      intro x hx
      obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hx
      exact jj u t.mts t.xts (lt w hw)
    apply gp ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop dE
    obtain ⟨a,ham,rfl⟩:=List.mem_map.mp ha'
    obtain ⟨c,hcm,rfl⟩:=List.mem_map.mp hb'
    have hac:a ≠ c:=fun h=>hab (by rw [h])
    have ha_ex : ∃ xa ∈ cR,xa.1 = a:=by
      rw [← hfst] at ham
      obtain ⟨xa,hxa,e⟩:=List.mem_map.mp ham
      exact ⟨xa,hxa,e⟩
    have hc_ex : ∃ xc ∈ cR,xc.1 = c:=by
      rw [← hfst] at hcm
      obtain ⟨xc,hxc,e⟩:=List.mem_map.mp hcm
      exact ⟨xc,hxc,e⟩
    obtain ⟨xa,hxa,exa⟩:=ha_ex
    obtain ⟨xc,hxc,exc⟩:=hc_ex
    have hne_xc:xa.1 ≠ xc.1:=by rw [exa,exc];exact hac
    have allM_eq:Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1:=rfl
    have hgo' : gt u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) ap.length ct (bv (t.kws.map bD)) t.perms nx
        s [] cR s (aM cR) 0 hs = some hs_out:=by rw [← allM_eq];exact h
    have hpairs:=it cR s [] 0 hs hs_out hfst.symm hwinfo (dR u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW al hs' hs_r o ja jb},
        cV u t.mts t.xts (p1,u1,v1,k1) → cV u t.mts t.xts (p2,u2,v2,k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        ak u t.mts t.xts al (pW ++ bW) →
        bE u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) ap.length ct (bv (t.kws.map bD)) t.perms nx
          s p1 u1 v1 k1 p2 u2 v2 k2 al pW bW hs' = some hs_r →
        aH u o → W (nb o p1 p2) = bx d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        ae u (W T) k (bC (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset:=by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW al hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact fi ht hct hnx hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW,bW,al,hs',hs_r,hperm,hkR,hpk⟩ | ⟨pW,bW,al,hs',hs_r,hperm,hkR,hpk⟩
    · rw [hfst,List.nil_append,exa,exc] at hperm
      rw [exa,exc] at hpk
      have rp:(((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W):=by
        have e1:=(hperm.map W).erase (W a);simp only [List.map_cons,List.erase_cons_head] at e1
        have e2:=e1.erase (W c);simp only [List.erase_cons_head] at e2;exact e2.symm
      have lenr:(((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length:=by rw [rp.length_eq,List.length_map]
      have fits:(pW ++ bW).length + (bl ka + bl kb) ≤ k:=by
        have h:=dE;unfold ba at h
        cases ka <;> cases kb <;> simp only [aE,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have r:=runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (gH d a c) fits
      have e:(ba (s.map W) (W a) (W c) d ka kb).toFinset = (bC (pW ++ bW) a c (nb d a c) ka kb).toFinset:=by
        unfold ba bC;rw [gH];ext v;cases ka <;> cases kb <;> simp only [aE,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff]
      rw [e];exact r
    · rw [hfst,List.nil_append,exa,exc] at hperm
      rw [exa,exc] at hpk
      have rp:(((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W):=by
        have e:=((List.Perm.swap _ _ _).trans hperm).map W
        have e1:=e.erase (W a);simp only [List.map_cons,List.erase_cons_head] at e1
        have e2:=e1.erase (W c);simp only [List.erase_cons_head] at e2;exact e2.symm
      have lenr:(((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length:=by rw [rp.length_eq,List.length_map]
      have fits:(pW ++ bW).length + (bl kb + bl ka) ≤ k:=by
        have h:=dE;unfold ba at h
        cases ka <;> cases kb <;> simp only [aE,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have hfl:=gq hd
      have r:=runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [gH];exact (eU hd _ _).symm) fits
      have e:(ba (s.map W) (W a) (W c) d ka kb).toFinset = (bC (pW ++ bW) c a (nb (dl d) c a) kb ka).toFinset:=by
        unfold ba bC;rw [gH,eU hd];ext v;cases ka <;> cases kb <;> simp only [aE,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff,or_left_comm]
      rw [e];exact r
theorem c8 {u R T E t k ap} {ct:Index bP} {nx:Index (List Nat)} (hB:bk T R E = true) (ht:aL u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = ap)
    (hn : ∀ sx ∈ ap,ae u (W T) k (sx.map W).toFinset) :
    ∀ (Ws:List (List Nat)) (hs:List Nat),
    cj u T k t.cuts.length (t.cuts.length + t.kws.length) ap.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aV t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (bv (t.kws.map bD)) t.perms nx Ws hs = true →
    di u T (k + 1) Ws
  | [],_,_,_,h=>by cases h
  | s :: ss,hs,hl,st,hst=>by
    unfold cj at hl
    cases h1:jg u T k t.cuts.length (t.cuts.length + t.kws.length) ap.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aV t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        ct (bv (t.kws.map bD)) t.perms nx s hs with
    | none=>rw [h1] at hl;cases hl
    | some hs' =>
      rw [h1] at hl;dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact k0 hB ht hct hnx hn h1
      · exact c8 hB ht hct hnx hn ss hs' hl st hst
def gL (t:Tabs) (n0 n1 bU M N bc cq aB:Nat) (PM QM:List Nat):Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq bc (Nat.pow 2 t.xts.length) &&
  Nat.beq bU (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq cq (aV t.xts.length t.mts.length) &&
  Nat.beq aB (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def es (u:Bool) (R:List Nat) (T:Nat) (E:List (Nat × Nat × Nat)) (t:Tabs)
    (n0 n1 bU M N bc cq aB:Nat) (PM QM:List Nat) (cuts:Index bP) (aK:Index gG):Prop :=
  bk T R E = true ∧ aL u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  bc = Nat.pow 2 t.xts.length ∧
  bU = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  cq = aV t.xts.length t.mts.length ∧
  aB = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  Index.flatten cuts = t.cuts ∧ aK = bv (t.kws.map bD)
theorem af {u R T E t n0 n1 bU M N bc cq aB PM QM cuts} (hB:bk T R E = true) (ht:aL u R T t)
    (hf:Index.flatten cuts = t.cuts)
    (hc:gL t n0 n1 bU M N bc cq aB PM QM = true) :
    es u R T E t n0 n1 bU M N bc cq aB PM QM cuts (bv (t.kws.map bD)):=by
  simp only [gL,Bool.and_eq_true,beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,hM⟩,hN⟩,hpow⟩,hblk⟩,hrep⟩,hall⟩,hPM⟩,hQM⟩:=hc
  exact ⟨hB,ht,Nat.eq_of_beq_eq_true h0,Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM,Nat.eq_of_beq_eq_true hN,Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk,Nat.eq_of_beq_eq_true hrep,Nat.eq_of_beq_eq_true hall,
    hPM,hQM,hf,rfl⟩
theorem dF {u R T E t k ap Wpart n0 n1 nl bU M N bc cq aB PM QM cuts aK} {nx:Index (List Nat)}
    (hs:List Nat) (hC:es u R T E t n0 n1 bU M N bc cq aB PM QM cuts aK)
    (hI:di u T k ap) (hnl:nl = ap.length) (hnx:(Index.flatten nx) = ap)
    (h:cj u T k n0 n1 nl bU bc cq aB PM QM cuts aK t.perms nx Wpart hs = true) :
    di u T (k + 1) Wpart:=by
  obtain ⟨hB,ht,e0,e1,_eM,_eN,epow,eblk,erep,eall,ePM,eQM,ecuts,ekwms⟩:=hC
  subst e0 e1 epow eblk erep eall ePM eQM ekwms hnl
  exact c8 hB ht ecuts hnx hI Wpart hs h
def jn (T:Nat) (x:Fin 6 → Bool):Bool:=T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def i9 (T:Nat):Nat:=if T.testBit 0 then T ^^^ bz else T
def ao:List aG:=bf [0,1,2,3,4,5]
def cf (r:aQ) (i:Fin 6):Bool:=bit r (ao.getD i.val zero)
theorem ji:List.ofFn (fun i:Fin 6=>ao.getD i.val zero) = ao:=rfl
theorem je (r:aQ):List.ofFn (cf r) = ao.map (bit r):=by rw [← ji,List.map_ofFn];rfl
theorem ip : ∀ p:Fin 64,PEqualNP.MetaComplexity.tableIndex (fun i:Fin 6=>(p:Nat).testBit i) = p:=by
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
theorem em (r:aQ) (i:Fin 6):cf r i = r.val.testBit i.val:=by
  match i with
  | ⟨0,_⟩=>exact (au r (xN 0)).trans (ep 0 r)
  | ⟨1,_⟩=>exact (au r (xN 1)).trans (ep 1 r)
  | ⟨2,_⟩=>exact (au r (xN 2)).trans (ep 2 r)
  | ⟨3,_⟩=>exact (au r (xN 3)).trans (ep 3 r)
  | ⟨4,_⟩=>exact (au r (xN 4)).trans (ep 4 r)
  | ⟨5,_⟩=>exact (au r (xN 5)).trans (ep 5 r)
theorem gE (r:aQ):PEqualNP.MetaComplexity.tableIndex (cf r) = r.val:=by
  have he:cf r = fun i:Fin 6=>r.val.testBit i.val:=funext (em r)
  rw [he];exact ip r
theorem fp (T:Nat) : ∀ r:aQ,bit r (W T) = jn T (cf r):=by
  intro r;rw [au];simp only [jn,gE]
theorem gl (C:Circuit) (h:PEqualNP.MetaComplexity.FanInTwo C) (i:Nat) (r:aQ) :
    bit r ((bL C.gates ao).getD i zero) = (C.wires (List.ofFn (cf r))).getD i false:=by
  rw [← gJ,eA _ _ _ (fun g hg=>(h g hg).1),je];rfl
def gj (b0 b1 b2 b3 b4 b5:Bool):aQ :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64,Nat.mod_lt _ (by decide)⟩
theorem eP (b0 b1 b2 b3 b4 b5:Bool) (i:Fin 6) :
    cf (gj b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0,_⟩=>b0 | ⟨1,_⟩=>b1 | ⟨2,_⟩=>b2 | ⟨3,_⟩=>b3 | ⟨4,_⟩=>b4 | ⟨5,_⟩=>b5):=by
  rw [em]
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
theorem fj (x:Fin 6 → Bool) :
    cf (gj (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x:=by
  funext i;rw [eP]
  match i with
  | ⟨0,_⟩=>rfl | ⟨1,_⟩=>rfl | ⟨2,_⟩=>rfl | ⟨3,_⟩=>rfl | ⟨4,_⟩=>rfl | ⟨5,_⟩=>rfl
theorem fq {C:Circuit} {T:Nat} (h:PEqualNP.MetaComplexity.FanInTwo C)
    (heq:((bL C.gates ao).getD C.output zero == W T) = true) :
    ∀ x:Fin 6 → Bool,C.eval (List.ofFn x) = jn T x:=by
  have heq' : (bL C.gates ao).getD C.output zero = W T:=eq_of_beq heq
  intro x
  rw [← fj x]
  change (C.wires (List.ofFn (cf (gj (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← gl C h C.output (gj (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)),heq',fp]
theorem il {T_raw:Nat} {E} (hB:bk (if T_raw.testBit 0 then T_raw ^^^ bz else T_raw) [0,1,2,3,4,5] E = true)
    (u:Bool) (C:Circuit) (legal:PEqualNP.MetaComplexity.FanInTwo C)
    (mono:u = false → ∀ g ∈ C.gates,aT g = false)
    (h0:T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x:Fin 6 → Bool,C.eval (List.ofFn x) = jn T_raw x) :
    ∃ k,k ≤ C.gates.countP (fun g => !aT g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ bz else T_raw)) k ao.toFinset:=by
  let Tp:=if T_raw.testBit 0 then T_raw ^^^ bz else T_raw
  have b:=bN hB
  have goalEq:(bL C.gates ao).getD C.output zero = W T_raw:=by
    apply BitVec.eq_of_getLsbD_eq;intro j hj;let r:aQ:=⟨j,hj⟩
    exact (gl C legal C.output r).trans ((computes (cf r)).trans (fp T_raw r).symm)
  have hnorm:cr u (W T_raw) = W Tp:=by
    cases hb0:T_raw.testBit 0
    · have ht:Tp = T_raw:=by simp only [Tp,hb0,Bool.false_eq_true,ite_false]
      have hbw:bit 0 (W T_raw) = false:=(au 0 T_raw).trans hb0
      rw [ht,fJ hbw]
    · have hu:u = true:=h0.resolve_left (by rw [hb0];exact (fun hh=>Bool.noConfusion hh))
      subst hu
      have ht:Tp = T_raw ^^^ bz:=by simp only [Tp,hb0,ite_true]
      have hbw:bit 0 (W T_raw) = true:=(au 0 T_raw).trans hb0
      rw [ht];unfold cr;simp only [hbw,Bool.true_and,ite_true]
      apply aX;intro r;rw [co,au,au]
      have hfr:bz.testBit r.val = true:=by have:=r.isLt;revert r;decide +kernel
      rw [Nat.testBit_xor,hfr];cases T_raw.testBit r.val <;> rfl
  have out:=c6 (u:=u) (bL C.gates ao) C.output
  unfold cI at out
  rw [goalEq,hnorm] at out
  obtain ⟨k,S,hk,run,sub⟩:=ir (u:=u) C.gates ao legal mono b.2.2.2.2.2 (out.resolve_right (fun h=>h b.2.2.2.2.2))
  unfold ao at sub
  rw [gg b.2.2.2.1] at sub
  have eq:S = ao.toFinset:=by
    ext a;constructor
    · exact fun h=>List.mem_toFinset.mpr (sub a h)
    · intro ha;obtain ⟨r,s,hd,iso⟩:=b.2.2.2.2.1 a (List.mem_toFinset.mp ha);exact de run ao a sub r s hd iso
  exact ⟨k,hk,eq ▸ run⟩
theorem gN {u:Bool} {T L:Nat} {E} (hB:bk T [0,1,2,3,4,5] E = true) (low:gm u [0,1,2,3,4,5] T L) :
    ∀ k,k < L → ¬Live u (W T) k ao.toFinset:=by
  intro k small run
  have nd:ao.Nodup:=(bN hB).2.2.1
  have steps:=eZ run ao nd rfl
  obtain ⟨q,O,built,hit,_⟩:=ds (bQ (bN hB).2.2.2.2.2) steps (ao.map ab) Reach.start (fun _ h=>Or.inl h)
  have cW:=low q O built hit
  omega
theorem gr (g:Gate) (hg:g.op = GateOp.and ∨ g.op = GateOp.or) (a b:List Bool)
    (hle : ∀ i,a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i=>a.getD i false) = true →
    g.op.eval (g.inputs.map fun i=>b.getD i false) = true:=by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval,List.all_eq_true,List.mem_map,id_eq];rintro h1 _ ⟨i,hi,rfl⟩;exact hle i (h1 _ ⟨i,hi,rfl⟩)
  · simp only [GateOp.eval,List.any_eq_true,List.mem_map,id_eq];rintro ⟨_,⟨i,hi,rfl⟩,h1⟩;exact ⟨_,⟨i,hi,rfl⟩,hle i h1⟩
theorem bB (gs:List Gate) (hgs : ∀ g ∈ gs,g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b:List Bool) (dE:a.length = b.length) (hle : ∀ i,a.getD i false = true → b.getD i false = true) :
    ∀ i,(gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) a).getD i false = true →
    (gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) b).getD i false = true:=by
  induction gs generalizing a b with
  | nil=>exact fun i hi=>hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,dE]) ?_ i hi
    intro j hj
    by_cases hlt:j < a.length
    · have hltb:j < b.length:=dE ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hltb,← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq:j = a.length:=by by_contra hne;rw [List.getD_eq_default _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega)] at hj;exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)] at hj
      rw [dE,List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self,List.getElem_cons_zero] at hj ⊢
      exact gr g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma cl (gs:List Gate)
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
private lemma dD (gs:List Gate) (h:gs.countP aT = 1) :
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
private lemma cG (gs:List Gate) (a:List Bool) :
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
private lemma dT {wa wb:List Bool} {va vb:Bool} (dE:wa.length = wb.length)
    (hle : ∀ i,wa.getD i false = true → wb.getD i false = true) (hveq:va = vb) :
    ∀ i,(wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true:=by
  intro i hi
  by_cases hlt:i < wa.length
  · have hltb:i < wb.length:=dE ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hltb,← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq:i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)] at hi
      rw [dE,List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)]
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
private lemma ex (gs:List Gate) :
    gs.countP aT + gs.countP (fun q => !aT q) = gs.length:=by
  induction gs with
  | nil=>exact rfl
  | cons g gs ih =>
    rw [List.countP_cons,List.countP_cons]
    cases aT g <;> simp only [Bool.false_eq_true,Bool.not_false,Bool.not_true,ite_true,ite_false,List.length_cons] <;> omega
def km (T p0 p1 p2 p3:Nat):Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
theorem dr {T Tp V p0 p1 p2 p3:Nat} {E} (hTp:Nat.beq (i9 T) Tp = true)
    (hnm:km T p0 p1 p2 p3 = true)
    (hB:bk Tp [0,1,2,3,4,5] E = true)
    (hf:gm true [0,1,2,3,4,5] Tp (V - 2))
    {t:Nat} (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (jn T) t) (hlt:t < V):False:=by
  classical
  have hTpEq:(if T.testBit 0 then T ^^^ bz else T) = Tp:=Nat.eq_of_beq_eq_true hTp
  have hB' : bk (if T.testBit 0 then T ^^^ bz else T) [0,1,2,3,4,5] E = true:=hTpEq.symm ▸ hB
  simp only [km,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hnm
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
      rw [correct];unfold jn;have:=ip ⟨p,hp⟩;simp only at this;rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP aT) with h0 | hpos
    · have hno : ∀ g ∈ C.gates,aT g = false:=fun g hg=>Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw:(C.wires (x p1)).getD C.output false = true :=
        bB C.gates (cl C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (cE p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0:C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
    · have h1:C.gates.countP aT = 1:=by omega
      obtain ⟨pre,g,post,eqg,hgnot,hpre,hpost⟩:=dD C.gates h1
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
        bB pre (cl pre lgpre hpre) (x p0) (x p1) rfl (cE p0 p1 h01)
      have hpre12 : ∀ i,(preW p1).getD i false = true → (preW p2).getD i false = true :=
        bB pre (cl pre lgpre hpre) (x p1) (x p2) rfl (cE p1 p2 h12)
      have hpre23 : ∀ i,(preW p2).getD i false = true → (preW p3).getD i false = true :=
        bB pre (cl pre lgpre hpre) (x p2) (x p3) rfl (cE p2 p3 h23)
      have l01:(preW p0).length = (preW p1).length:=by
        dsimp only [preW,stepW];rw [cG,cG];simp only [x,List.length_ofFn]
      have l23:(preW p2).length = (preW p3).length:=by
        dsimp only [preW,stepW];rw [cG,cG];simp only [x,List.length_ofFn]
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
        have hstep23:=dT l23 hpre23 (hv2.trans hv3.symm)
        have hw:(C.wires (x p3)).getD C.output false = true:=by
          rw [wsplit p3]
          apply bB post (cl post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append,List.length_cons,List.length_nil,l23]) hstep23 C.output
          rw [← wsplit p2];exact (eval_bit p2 hp2).trans ht2
        have hq0:C.eval (x p3) = false:=(eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
      · have hv0:gval p0 = true:=ce g hgop hpre01 hv1
        have hstep01:=dT l01 hpre01 (hv0.trans hv1.symm)
        have hw:(C.wires (x p1)).getD C.output false = true:=by
          rw [wsplit p1]
          apply bB post (cl post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append,List.length_cons,List.length_nil,l01]) hstep01 C.output
          rw [← wsplit p0];exact (eval_bit p0 hp0).trans ht0
        have hq0:C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
  have hsum:=ex C.gates
  have lt:C.gates.countP (fun q => !aT q) < V - 2:=by omega
  obtain ⟨k,hk,run⟩:=il hB' true C legal (fun h=>Bool.noConfusion h) (Or.inr rfl) correct
  exact gN hB hf k (by omega) (hTpEq ▸ run)
def dO (base:Nat):Nat → Nat → List Nat
  | 0,_=>[]
  | n + 1,w=>Nat.mod w base :: dO base n (Nat.div w base)
def gu (base mO:Nat) (mP:List Nat):List Nat :=
  mP.flatMap (dO base mO)
def eD (m i:Nat):Nat:=Nat.mod (Nat.div m (Nat.pow 16 i)) 16
def cu (c r:Nat):Bool :=
  bif Nat.blt c 2 then Nat.beq c 1
  else eQ (xN (Nat.sub (Nat.div c 2) 1)) r ^^ eQ c 0
def eE (m r:Nat):Nat :=
  Nat.mod ((List.range 6).foldl (fun q i =>
    q + (if cu (eD m i) r then Nat.pow 2 i else 0)) 0) 64

def dv (R:List Nat) (T:Nat) (R' : List Nat) (G d:Nat)
    (vs:List Nat) (m:Nat) (fl:Bool):Bool :=
  vs.all R.contains &&
  R.all (fun i=>let c:=eD m i
    (Nat.blt c 2 || R'.contains (Nat.sub (Nat.div c 2) 1)) &&
    (List.range 64).all (fun r=>eQ (xN i) (eE m r) == cu c r)) &&
  (List.range 64).all (fun r=>let q:=eE m r;eQ d q && ((eQ T q ^^ fl) == eQ G r))
theorem aR {R T R' E' G d k vs m fl} (b:bk G R' E' = true) (lo:gm true R' G k)
    (h:dv R T R' G d vs m fl = true):cB true R T (d,k,vs,fl):=by
  have bp:=bN b
  simp only [dv,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,
    List.contains_eq_mem,List.mem_range,decide_eq_true_eq,beq_iff_eq,fR] at h
  obtain ⟨⟨hv,hm⟩,ht⟩:=h
  let f:aQ → aQ:=fun r=>⟨eE m r,Nat.mod_lt _ (by decide)⟩
  have hd (r:aQ):bit (f r) (W d) = true:=(au _ _).trans (ht r.val r.isLt).1
  have hs : ∀ a ∈ bf R,A true ((bf R').map ab) (X f (ab a)):=by
    intro a ha
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    obtain ⟨hj,he⟩:=hm i hi
    let c:=eD m i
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
      have e:X f (ab (W (xN i))) = fun r=>bit r (W (xN j)) ^^ eQ c 0:=by
        funext r
        change bit (f r) (W (xN i)) = (bit r (W (xN j)) ^^ eQ c 0)
        rw [au,au]
        exact (he r.val r.isLt).trans (by simp only [cu,hc,Bool.cond_false,j,fR])
      rw [e]
      cases hp:eQ c 0
      · simp only [Bool.xor_false]
        exact av
      · simp only [Bool.xor_true]
        exact bw rfl av
  have e:X f (ab (W T)) = if fl then eT (ab (W G)) else ab (W G):=by
    funext r
    have hr:=(ht r.val r.isLt).2
    change bit (f r) (W T) = _
    rw [au]
    cases fl
    · simp only [Bool.xor_false] at hr
      exact hr.trans (au _ _).symm
    · simp only [Bool.xor_true] at hr
      change T.testBit (eE m r.val) = !(bit r (W G))
      rw [au,← hr,Bool.not_not]
  refine ⟨⟨f,bf R',hd,hs,?_,?_⟩,hv⟩
  · rw [e]
    cases fl
    · exact bQ bp.2.2.2.2.2
    · intro hc
      apply bQ bp.2.2.2.2.2
      rw [← ci (ab (W G))]
      exact bM hc
  · rw [e]
    cases fl
    · exact lo
    · intro p O hp ha
      change A true O (eT (ab (W G))) at ha
      have hh:=bw rfl ha
      rw [ci] at hh
      exact lo p O hp hh
def U (b n:Nat) (ws:List Nat):List Nat:=gu b n ws
def WX (len b n:Nat) (ws:List Nat):Index Nat :=
  bv ((U b n ws).take len)
def fu (w:Nat):Nat × Nat × Nat :=
  (Nat.mod w 4,Nat.mod (Nat.div w 4) 8,Nat.mod (Nat.div w 32) 8)
def JC (base:Nat):Nat → Nat → List (Nat × List (Nat × Nat × Nat))
  | 0,_=>[]
  | fuel + 1,w =>
    let head:=Nat.mod w base
    let count:=Nat.mod head 8
    let ad:=Nat.div w base
    let gates:=(dO 256 count ad).map fu
    (Nat.div head 8,gates) :: JC base fuel (Nat.div ad (Nat.pow 256 count))
def d4 (dict:Index Nat) (cW:Nat):List Nat → List Nat → List (List Nat)
  | [],acc=>[acc.reverse]
  | x :: xs,acc =>
    if Nat.blt x cW then d4 dict cW xs ((cZ dict x).getD 0 :: acc)
    else
      let row:=acc.reverse
      row :: d4 dict cW xs ((row.take (Nat.sub x cW)).reverse)
def F (dict:Index Nat) (cW:Nat) (ws:List Nat):List (List Nat) :=
  d4 dict cW ws []
abbrev L:=di true
abbrev B := @Index.leaf (List Nat)
abbrev Z:=fs true
theorem S {T R E t n0 n1 bU M N bc cq aB PM QM cuts aK k kZ nl} {nx:Index (List Nat)}
    (hc:es true R T E t n0 n1 bU M N bc cq aB PM QM cuts aK)
    (hp:L T k kZ) (hn:nl = kZ.length) (hx:Index.flatten nx = kZ)
    (d:List (List Nat)) (hs:List Nat)
    (h:cj true T k n0 n1 nl bU bc cq aB PM QM cuts aK t.perms nx d hs = true) :
    L T (k + 1) d :=
  dF hs hc hp hn hx h
abbrev ch:=BinaryTree (Option Nat)
abbrev V (value:Nat):ch := .node (some value) .nil .nil
abbrev J (left right:ch):ch := .node none left right
def dj:Nat → Nat → List Nat → List ch → ch
  | 0,_,_,t :: _=>t
  | 0,_,_,[] => .nil
  | fuel + 1,w,xs,ts =>
    let ad:=Nat.div w 2
    if Nat.beq (Nat.mod w 2) 0 then
      match xs with
      | x :: more=>dj fuel ad more (V x :: ts)
      | [] => .nil
    else
      match ts with
      | r :: l :: more=>dj fuel ad xs (J l r :: more)
      | _ => .nil
def K (len shape b n:Nat) (ws:List Nat):ch :=
  dj len shape (U b n ws) []
def d1:ch → Nat → Nat × Nat
  | .nil,w=>(0,w)
  | .node (some v) _ _,w=>(v,w)
  | .node none l r,w =>
    if Nat.beq (Nat.mod w 2) 0 then d1 l (Nat.div w 2) else d1 r (Nat.div w 2)
def dp (eS:ch) (escape b:Nat):Nat → Nat → List Nat
  | 0,_=>[]
  | fuel + 1,w =>
    if Nat.ble w 1 then [] else
      let (v,ad):=d1 eS w
      if Nat.beq v escape then Nat.mod ad b :: dp eS escape b fuel (Nat.div ad b)
      else v :: dp eS escape b fuel ad
def Y (eS:ch) (escape b:Nat) (ws:List Nat):List Nat :=
  ws.flatMap (dp eS escape b 512)
abbrev H R T (ss:List aj) := ∀ s ∈ ss,cB true R T s
theorem bT {R T}:H R T []:=fun _ h=>by cases h
theorem aS {R T s ss} (h:cB true R T s) (hs:H R T ss) :
    H R T (s :: ss):=by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact hs x hx
theorem jk {R T a b} (ha:H R T a) (hb:H R T b) :
    H R T (a ++ b):=by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact ha x hx
  · exact hb x hx
abbrev Bp T R E:=bk T R E = true
abbrev Lo R T k:=gm true R T k
abbrev Cf R T E (t:Tabs) q p n ct :=
  es true R T E t q q (2 ^ n - 1) p n (2 ^ n) (aV n p) (2 ^ (p * n) - 1)
    (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) ct (Index.leaf [])
def ag (z:List aj):Index (Nat × List (Nat × Nat × Nat)) → Index bP
  | .nil => .nil
  | .node (.inl xs) _ _=>Index.leaf (xs.map (aU true z))
  | .node (.inr k) l r=>Index.branch k (ag z l) (ag z r)
abbrev IC := @Index.branch (Nat × List (Nat × Nat × Nat))
abbrev BC := @Index.leaf (Nat × List (Nat × Nat × Nat))
theorem I (z b):Index.flatten (ag z b) = (Index.flatten b).map (aU true z):=by
  induction b with
  | nil=>rfl
  | node tag l r hl hr =>
    cases tag with
    | inl xs=>rfl
    | inr k=>simp only [ag,Index.branch,Index.flatten,hl,hr,List.map_append]
def Wd:Index Nat:=WX 56 18446744073709551616 32 [0xc8c8fafac8c8fafac8c8c8c8c8c8c8c8c0c0c0c0c0c0c0c0babababababababab0b0b0b0b0b0b0b0aafaaafaaafaaafaaaaaaaaaaaaaaaaaaaa0aaa0aaa0aaa0aa0aaa0aaa0aaa0aa500a500a500a500a0a0a0a0a0a0a0a090909090909090908a8a8a8a8a8a8a8a8888888888888888707070707070707066666666666666665a5a5a5a5a5a5a5a505050505050505044444444444444443333000033330000323232323232323232320000323200003030303030303030222222222222222210101010101010100f0a0f0a0f0a0f0a0c0c0c0c0c0c0c0c0a0a0a0a0a0a0a0a00fa00fa00fa00fa00aa00aa00aa00aa0000fafa0000fafa0000323200003232,0xffffffff00000000ffffccccffffccccffff0000ffff0000ffaaffaaffaaffaaffa0ffa0ffa0ffa0ff5aff5aff5aff5aff50ff50ff50ff50ff0aff0aff0aff0aff00ff00ff00ff00fefeccccfefeccccfafafafafafafafafafac8c8fafac8c8fafa0000fafa0000f500f500f500f500f2f2f2f2f2f2f2f2f0f0f0f0f0f0f0f0ef00ef00ef00ef00eeeeeeeeeeeeeeeeee00ee00ee00ee00eaeaeaeaeaeaeaeae0e0e0e0e0e0e0e0dcdcdcdcdcdcdcdcccccfefeccccfefecccccccccccccccc]
def fB:=0xe4e4e4e4e4e4e4e4
def gQ:List Nat:=[0,1,2]
def lb:List (Nat × Nat × Nat):=[(0,2,3),(1,0,2),(2,1,5)]
theorem gz:Bp fB gQ lb:=by decide +kernel
def kp:List aj:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ix:H gQ fB kp :=
  bT
def k9:=(BC [])
def mR:=ag kp k9
def lc:Tabs:=((Index.flatten k9).map (aU true kp),[],[],[2,5,6,7],[0,1,3,4])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ld:aL true gQ fB lc :=
  aA (an ix (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kq:Cf gQ fB lb lc 0 4 4 mR:=af gz ld (I _ _) (by decide +kernel)
def lf:=F Wd 56 ((U 64 85 [0x28819]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iw:Lo gQ fB 3:=by
  have f2:=S kq (nx:=B []) (nl:=0) (Z fB 1) rfl rfl
  have q2:L fB 2 lf:=(f2 lf (U 2 512 []) (by decide +kernel))
  exact ah gz q2 (by decide +kernel)
def fC:=0xb8b8b8b8b8b8b8b8
def hU:List Nat:=[0,1,2]
def lJ:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4)]
theorem kE:Bp fC hU lJ:=by decide +kernel
def kF:List aj:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iF:H hU fC kF :=
  bT
def lI:=(BC [])
def mW:=ag kF lI
def lK:Tabs:=((Index.flatten lI).map (aU true kF),[],[],[3,4,5,7],[0,1,2,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lL:aL true hU fC lK :=
  aA (an iF (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kG:Cf hU fC lJ lK 0 4 4 mW:=af kE lL (I _ _) (by decide +kernel)
def lM:=F Wd 56 ((U 64 85 [0x28819]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mV:Lo hU fC 3:=by
  have f2:=S kG (nx:=B []) (nl:=0) (Z fC 1) rfl rfl
  have q2:L fC 2 lM:=(f2 lM (U 2 512 []) (by decide +kernel))
  exact ah kE q2 (by decide +kernel)
def ff:=0xfcb8fcb8fcb8fcb8
def gA:List Nat:=[0,1,2,3]
def lX:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,2,10)]
theorem kJ:Bp ff gA lX:=by decide +kernel
def l3:List aj:=[(0x5555,3,[1,2,3],false)]
def kK:List aj:=l3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iI:H gA ff kK :=
  (show H gA ff l3 from aS (aR (m:=0x6420) gz iw (by decide +kernel)) (bT))
def lW:=(BC (JC 16 1 0x0))
def m5:=ag kK lW
def lY:Tabs:=((Index.flatten lW).map (aU true kK),[],[],[3,4,5,7,10,11,12,13,14,15],[0,1,2,6,8,9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lZ:aL true gA ff lY :=
  aA (an iI (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kL:Cf gA ff lX lY 1 10 6 m5:=af kJ lZ (I _ _) (by decide +kernel)
def l0:=F Wd 56 ((U 64 85 [0xbe8819]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mZ:Lo gA ff 4:=by
  have f3:=S kL (nx:=B []) (nl:=0) (Z ff 2) rfl rfl
  have q3:L ff 3 l0:=(f3 l0 (U 2 512 [0x0]) (by decide +kernel))
  exact ah kJ q3 (by decide +kernel)
def fD:=0x7272727272727272
def h9:List Nat:=[0,1,2]
def l5:List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,0,4)]
theorem kM:Bp fD h9 l5:=by decide +kernel
def kN:List aj:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iJ:H h9 fD kN :=
  bT
def l4:=(BC [])
def m7:=ag kN l4
def l6:Tabs:=((Index.flatten l4).map (aU true kN),[],[],[1,4,5,6],[0,2,3,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem l7:aL true h9 fD l6 :=
  aA (an iJ (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kO:Cf h9 fD l5 l6 0 4 4 m7:=af kM l7 (I _ _) (by decide +kernel)
def l8:=F Wd 56 ((U 64 85 [0x28819]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem m6:Lo h9 fD 3:=by
  have f2:=S kO (nx:=B []) (nl:=0) (Z fD 1) rfl rfl
  have q2:L fD 2 l8:=(f2 l8 (U 2 512 []) (by decide +kernel))
  exact ah kM q2 (by decide +kernel)
def fE:=0x3722372237223722
def ia:List Nat:=[0,1,2,3]
def mc:List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,10,14),(3,0,8)]
theorem kP:Bp fE ia mc:=by decide +kernel
def kQ:List aj:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iK:H ia fE kQ :=
  bT
def l9:=(BC [])
def m9:=ag kQ l9
def md:Tabs:=((Index.flatten l9).map (aU true kQ),[],[],[1,5,8,9,10,12,13],[0,2,3,4,6,7,11,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem me:aL true ia fE md :=
  aA (an iK (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kR:Cf ia fE mc md 0 7 9 m9:=af kP me (I _ _) (by decide +kernel)
def mf:=F Wd 56 ((U 64 85 [0xbe8819]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem m8:Lo ia fE 4:=by
  have f3:=S kR (nx:=B []) (nl:=0) (Z fE 2) rfl rfl
  have q3:L fE 3 mf:=(f3 mf (U 2 512 []) (by decide +kernel))
  exact ah kP q3 (by decide +kernel)
def fF:=0x8e8e8e8e8e8e8e8e
def ib:List Nat:=[0,1,2]
def mh:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem iL:Bp fF ib mh:=by decide +kernel
def kS:List aj:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iM:H ib fF kS :=
  bT
def mg:=(BC [])
def na:=ag kS mg
def mj:Tabs:=((Index.flatten mg).map (aU true kS),[],[],[1,2,3,7],[0,4,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mk:aL true ib fF mj :=
  aA (an iM (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kT:Cf ib fF mh mj 0 4 4 na:=af iL mk (I _ _) (by decide +kernel)
def ml:=F Wd 56 ((U 64 85 [0x28819]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mi:Lo ib fF 4:=by
  have f3:=S kT (nx:=B []) (nl:=0) (Z fF 2) rfl rfl
  have q3:L fF 3 ml:=(f3 ml (U 2 512 []) (by decide +kernel))
  exact ah iL q3 (by decide +kernel)
def eI:=0x7e7e7e7e7e7e7e7e
def ic:List Nat:=[0,1,2]
def mn:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem iN:Bp eI ic mn:=by decide +kernel
def kU:List aj:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iO:H ic eI kU :=
  bT
def mm:=(BC [])
def ne:=ag kU mm
def mq:Tabs:=((Index.flatten mm).map (aU true kU),[],[[],[1],[0],[0,1],[1,0,1],[1,0]],[1,2,3,4,5,6],[0,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mr:aL true ic eI mq :=
  aA (an iO (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fG:Cf ic eI mn mq 0 6 2 ne:=af iN mr (I _ _) (by decide +kernel)
def nA:ch:=K 19 0x764c4 128 585 [0xcc8524c22624e1420]
def iP:=F Wd 56 (Y nA 72 64 [0xace6266d5])
def nf:=(B iP)
def iQ:=F Wd 56 (Y nA 72 64 [0x1b4e63a98e3])
def ng:=(B iQ)
def mt:=F Wd 56 ((U 64 85 [0x28819]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mo:Lo ic eI 5:=by
  have f2:=S fG (nx:=B []) (nl:=0) (Z eI 1) rfl rfl
  have q2:L eI 2 iP:=(f2 iP (U 2 512 []) (by decide +kernel))
  have e2:3 = iP.length:=by decide +kernel
  have f3:=S fG (nx:=nf) q2 e2 rfl
  have q3:L eI 3 iQ:=(f3 iQ (U 16 128 [0xa5]) (by decide +kernel))
  have e3:3 = iQ.length:=by decide +kernel
  have f4:=S fG (nx:=ng) q3 e3 rfl
  have q4:L eI 4 mt:=(f4 mt (U 16 128 [0xf6bac0549321]) (by decide +kernel))
  exact ah iN q4 (by decide +kernel)
def dH:=0x7e107e107e107e10
def gB:List Nat:=[0,1,2,3]
def mv:List (Nat × Nat × Nat):=[(0,4,5),(1,4,6),(2,0,4),(3,1,9)]
theorem kV:Bp dH gB mv:=by decide +kernel
def mA:List aj:=[(0x5555,3,[1,2,3],false),(0x3333,3,[0,2,3],false),(0xf0f0,4,[0,1,3],true),(0xff00,5,[0,1,2],false)]
def kW:List aj:=mA
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iR:H gB dH kW :=
  (show H gB dH mA from aS (aR (m:=0x6420) gz iw (by decide +kernel)) (aS (aR (m:=0x6402) gz iw (by decide +kernel)) (aS (aR (m:=0x6142) iL mi (by decide +kernel)) (aS (aR (m:=0x1642) iN mo (by decide +kernel)) (bT)))))
def mu:=(IC 16 (BC (JC 32 16 0x2120d1010e910023e5172899c21e50b281923c9164872419)) (BC (JC 32 2 0x1a88f4ca85a)))
def ni:=ag kW mu
def mw:Tabs:=((Index.flatten mu).map (aU true kW),[],[[],[0]],[4,9,10,11,12,13,14],[0,1,2,3,5,6,7,8,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mx:aL true gB dH mw :=
  aA (an iR (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem dZ:Cf gB dH mv mw 18 7 9 ni:=af kV mx (I _ _) (by decide +kernel)
def nj:ch:=K 49 0x1cf43c9932670 128 585 [0x285e4a4274a99223386ca101c1ddba2221c207224a99]
def nB:ch:=K 37 0x1c6d47c924 32 819 [0x2cf2608107b528315c38902a]
def iS:=F Wd 56 ((U 64 85 [0x2f994e25549]).take 7)
def nm:=(B iS)
def iT:=F Wd 56 (Y nj 72 64 [0x3cea1bb526eadf73eb0e7d54eed1c6a8c])
def nn:=(B iT)
def iU:=F Wd 56 (Y nj 72 64 [0x7e3d5a8bfe517dcae3eacf1e2fa3233ea933ebee7d0873ea38d04667d49073e809])
def np:=(B iU)
def iV:=F Wd 56 (Y nj 72 64 [0x2faa19f4133e87b9f4199f401])
def nq:=(B iV)
def my:=F Wd 56 ((U 64 85 [0xbe8819]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nh:Lo gB dH 7:=by
  have f2:=S dZ (nx:=B []) (nl:=0) (Z dH 1) rfl rfl
  have q2:L dH 2 iS:=(f2 iS (U 2 512 []) (by decide +kernel))
  have e2:2 = iS.length:=by decide +kernel
  have f3:=S dZ (nx:=nm) q2 e2 rfl
  have q3:L dH 3 iT:=(f3 iT (U 32 102 [0x94e52]) (by decide +kernel))
  have e3:7 = iT.length:=by decide +kernel
  have f4:=S dZ (nx:=nn) q3 e3 rfl
  have q4:L dH 4 iU:=(f4 iU (U 32 102 [0x9fb573da318b5b792df673aaba2eb3941728b307]) (by decide +kernel))
  have e4:14 = iU.length:=by decide +kernel
  have f5:=S dZ (nx:=np) q4 e4 rfl
  have q5:L dH 5 iV:=(f5 iV (Y nB 18 64 [0x61e527671885599fa888d61230bae9751c427db7612364b9cbd6f39bf5d2f53752cedccfae0001b62ca30aaa0d83c2f9ba4b6fd693797ff4dea8677edbf8f57,0x30dc37d]) (by decide +kernel))
  have e5:5 = iV.length:=by decide +kernel
  have f6:=S dZ (nx:=nq) q5 e5 rfl
  have q6:L dH 6 my:=(f6 my (U 32 102 [0x39ce739ce79b19a39ce7c3195bcad4]) (by decide +kernel))
  exact ah kV q6 (by decide +kernel)
def eJ:=0x7676767676767676
def ie:List Nat:=[0,1,2]
def mC:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem iW:Bp eJ ie mC:=by decide +kernel
def kX:List aj:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iX:H ie eJ kX :=
  bT
def mB:=(BC [])
def nr:=ag kX mB
def mE:Tabs:=((Index.flatten mB).map (aU true kX),[],[[],[0]],[1,2,4,5,6],[0,3,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mF:aL true ie eJ mE :=
  aA (an iX (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fH:Cf ie eJ mC mE 0 5 3 nr:=af iW mF (I _ _) (by decide +kernel)
def nC:ch:=K 15 0x7914 128 585 [0x5aa11093282438]
def iY:=F Wd 56 ((U 64 85 [0x899]).take 2)
def ns:=(B iY)
def iZ:=F Wd 56 (Y nC 72 64 [0xfc893])
def nt:=(B iZ)
def mG:=F Wd 56 ((U 64 85 [0x28819]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mD:Lo ie eJ 4:=by
  have f1:=S fH (nx:=B []) (nl:=0) (Z eJ 0) rfl rfl
  have q1:L eJ 1 iY:=(f1 iY (U 2 512 []) (by decide +kernel))
  have e1:1 = iY.length:=by decide +kernel
  have f2:=S fH (nx:=ns) q1 e1 rfl
  have q2:L eJ 2 iZ:=(f2 iZ (U 2 512 [0x1]) (by decide +kernel))
  have e2:2 = iZ.length:=by decide +kernel
  have f3:=S fH (nx:=nt) q2 e2 rfl
  have q3:L eJ 3 mG:=(f3 mG (U 4 256 [0x39]) (by decide +kernel))
  exact ah iW q3 (by decide +kernel)
def eK:=0x4848484848484848
def ig:List Nat:=[0,1,2]
def mI:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,2,6)]
theorem i0:Bp eK ig mI:=by decide +kernel
def kY:List aj:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem i3:H ig eK kY :=
  bT
def mH:=(BC [])
def nu:=ag kY mH
def mK:Tabs:=((Index.flatten mH).map (aU true kY),[],[[],[1,0,1]],[3,6],[0,1,2,4,5,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mL:aL true ig eK mK :=
  aA (an i3 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fI:Cf ig eK mI mK 0 2 6 nu:=af i0 mL (I _ _) (by decide +kernel)
def nD:ch:=K 17 0x1d264 128 585 [0x203a35c2832482c8]
def i4:=F Wd 56 ((U 64 85 [0x1d4b8345]).take 5)
def nw:=(B i4)
def i5:=F Wd 56 (Y nD 72 64 [0x27abf4])
def ny:=(B i5)
def mM:=F Wd 56 ((U 64 85 [0x28819]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mJ:Lo ig eK 4:=by
  have f1:=S fI (nx:=B []) (nl:=0) (Z eK 0) rfl rfl
  have q1:L eK 1 i4:=(f1 i4 (U 2 512 []) (by decide +kernel))
  have e1:2 = i4.length:=by decide +kernel
  have f2:=S fI (nx:=nw) q1 e1 rfl
  have q2:L eK 2 i5:=(f2 i5 (U 2 512 [0x2]) (by decide +kernel))
  have e2:2 = i5.length:=by decide +kernel
  have f3:=S fI (nx:=ny) q2 e2 rfl
  have q3:L eK 3 mM:=(f3 mM (U 4 256 [0x39]) (by decide +kernel))
  exact ah i0 q3 (by decide +kernel)
def dU:=0xb2b2b2b2b2b2b2b2
def fa:List Nat:=[0,1,2]
def jp:List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,0,4)]
theorem gR:Bp dU fa jp:=by decide +kernel
def gS:List aj:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gT:H fa dU gS :=
  bT
def jo:=(BC [])
def lh:=ag gS jo
def jq:Tabs:=((Index.flatten jo).map (aU true gS),[],[],[1,4,5,7],[0,2,3,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ks:aL true fa dU jq :=
  aA (an gT (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iy:Cf fa dU jp jq 0 4 4 lh:=af gR ks (I _ _) (by decide +kernel)
def jr:=F Wd 56 ((U 64 85 [0x28819]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lg:Lo fa dU 4:=by
  have f3:=S iy (nx:=B []) (nl:=0) (Z dU 2) rfl rfl
  have q3:L dU 3 jr:=(f3 jr (U 2 512 []) (by decide +kernel))
  exact ah gR q3 (by decide +kernel)
def dw:=0xa0b2a0b2a0b2a0b2
def ed:List Nat:=[0,1,2,3]
def jt:List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,1,9)]
theorem gU:Bp dw ed jt:=by decide +kernel
def jw:List aj:=[(0x3333,4,[0,2,3],false)]
def gV:List aj:=jw
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gW:H ed dw gV :=
  (show H ed dw jw from aS (aR (m:=0x6402) iL mi (by decide +kernel)) (bT))
def js:=(BC (JC 16 1 0x0))
def lj:=ag gV js
def ju:Tabs:=((Index.flatten js).map (aU true gV),[],[],[1,4,5,7,13,15],[0,2,3,6,8,9,10,11,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kt:aL true ed dw ju :=
  aA (an gW (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iz:Cf ed dw jt ju 1 6 10 lj:=af gU kt (I _ _) (by decide +kernel)
def jv:=F Wd 56 ((U 64 85 [0xbe8819]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem li:Lo ed dw 5:=by
  have f4:=S iz (nx:=B []) (nl:=0) (Z dw 3) rfl rfl
  have q4:L dw 4 jv:=(f4 jv (U 2 512 [0x0]) (by decide +kernel))
  exact ah gU q4 (by decide +kernel)
def dV:=0xd8d8d8d8d8d8d8d8
def fb:List Nat:=[0,1,2]
def jy:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4)]
theorem gX:Bp dV fb jy:=by decide +kernel
def gY:List aj:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gZ:H fb dV gY :=
  bT
def jx:=(BC [])
def ll:=ag gY jx
def jz:Tabs:=((Index.flatten jx).map (aU true gY),[],[],[3,4,6,7],[0,1,2,5])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ku:aL true fb dV jz :=
  aA (an gZ (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iA:Cf fb dV jy jz 0 4 4 ll:=af gX ku (I _ _) (by decide +kernel)
def jA:=F Wd 56 ((U 64 85 [0x28819]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lk:Lo fb dV 3:=by
  have f2:=S iA (nx:=B []) (nl:=0) (Z dV 1) rfl rfl
  have q2:L dV 2 jA:=(f2 jA (U 2 512 []) (by decide +kernel))
  exact ah gX q2 (by decide +kernel)
def dx:=0xfad8fad8fad8fad8
def ee:List Nat:=[0,1,2,3]
def jC:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem g0:Bp dx ee jC:=by decide +kernel
def jF:List aj:=[(0x3333,3,[0,2,3],false)]
def g1:List aj:=jF
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem g2:H ee dx g1 :=
  (show H ee dx jF from aS (aR (m:=0x6402) gz iw (by decide +kernel)) (bT))
def jB:=(BC (JC 16 1 0x0))
def ln:=ag g1 jB
def jD:Tabs:=((Index.flatten jB).map (aU true g1),[],[],[3,4,6,7,9,11,12,13,14,15],[0,1,2,5,8,10])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kv:aL true ee dx jD :=
  aA (an g2 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iB:Cf ee dx jC jD 1 10 6 ln:=af g0 kv (I _ _) (by decide +kernel)
def jE:=F Wd 56 ((U 64 85 [0xbe8819]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lm:Lo ee dx 4:=by
  have f3:=S iB (nx:=B []) (nl:=0) (Z dx 2) rfl rfl
  have q3:L dx 3 jE:=(f3 jE (U 2 512 [0x0]) (by decide +kernel))
  exact ah g0 q3 (by decide +kernel)
def dW:=0x7474747474747474
def fc:List Nat:=[0,1,2]
def jH:List (Nat × Nat × Nat):=[(0,2,3),(1,0,2),(2,0,4)]
theorem g3:Bp dW fc jH:=by decide +kernel
def g4:List aj:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem g5:H fc dW g4 :=
  bT
def jG:=(BC [])
def lq:=ag g4 jG
def jI:Tabs:=((Index.flatten jG).map (aU true g4),[],[],[2,4,5,6],[0,1,3,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kx:aL true fc dW jI :=
  aA (an g5 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iC:Cf fc dW jH jI 0 4 4 lq:=af g3 kx (I _ _) (by decide +kernel)
def jJ:=F Wd 56 ((U 64 85 [0x28819]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lp:Lo fc dW 3:=by
  have f2:=S iC (nx:=B []) (nl:=0) (Z dW 1) rfl rfl
  have q2:L dW 2 jJ:=(f2 jJ (U 2 512 []) (by decide +kernel))
  exact ah g3 q2 (by decide +kernel)
def dX:=0x5744574457445744
def fd:List Nat:=[0,1,2,3]
def jL:List (Nat × Nat × Nat):=[(0,2,3),(1,0,2),(2,9,13),(3,0,8)]
theorem g6:Bp dX fd jL:=by decide +kernel
def g7:List aj:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem g8:H fd dX g7 :=
  bT
def jK:=(BC [])
def ls:=ag g7 jK
def jM:Tabs:=((Index.flatten jK).map (aU true g7),[],[],[2,6,8,9,10,12,14],[0,1,3,4,5,7,11,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ky:aL true fd dX jM :=
  aA (an g8 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iD:Cf fd dX jL jM 0 7 9 ls:=af g6 ky (I _ _) (by decide +kernel)
def jN:=F Wd 56 ((U 64 85 [0xbe8819]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lr:Lo fd dX 4:=by
  have f3:=S iD (nx:=B []) (nl:=0) (Z dX 2) rfl rfl
  have q3:L dX 3 jN:=(f3 jN (U 2 512 []) (by decide +kernel))
  exact ah g6 q3 (by decide +kernel)
def dc:=0x7a7a7a7a7a7a7a7a
def fe:List Nat:=[0,1,2]
def jP:List (Nat × Nat × Nat):=[(0,0,1),(1,5,7),(2,0,4)]
theorem g9:Bp dc fe jP:=by decide +kernel
def hA:List aj:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem hD:H fe dc hA :=
  bT
def jO:=(BC [])
def lv:=ag hA jO
def jQ:Tabs:=((Index.flatten jO).map (aU true hA),[],[[],[1,0,1]],[1,3,4,5,6],[0,2,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kA:aL true fe dc jQ :=
  aA (an hD (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem eF:Cf fe dc jP jQ 0 5 3 lv:=af g9 kA (I _ _) (by decide +kernel)
def mS:ch:=K 15 0x7914 128 585 [0x404c9085066438]
def fW:=F Wd 56 ((U 64 85 [0xa13]).take 2)
def lw:=(B fW)
def fX:=F Wd 56 (Y mS 72 64 [0xb5863])
def lx:=(B fX)
def jR:=F Wd 56 ((U 64 85 [0x28819]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lu:Lo fe dc 4:=by
  have f1:=S eF (nx:=B []) (nl:=0) (Z dc 0) rfl rfl
  have q1:L dc 1 fW:=(f1 fW (U 2 512 []) (by decide +kernel))
  have e1:1 = fW.length:=by decide +kernel
  have f2:=S eF (nx:=lw) q1 e1 rfl
  have q2:L dc 2 fX:=(f2 fX (U 2 512 [0x1]) (by decide +kernel))
  have e2:2 = fX.length:=by decide +kernel
  have f3:=S eF (nx:=lx) q2 e2 rfl
  have q3:L dc 3 jR:=(f3 jR (U 4 256 [0xb1]) (by decide +kernel))
  exact ah g9 q3 (by decide +kernel)
def cN:=0x7a487a487a487a48
def ef:List Nat:=[0,1,2,3]
def jT:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem hF:Bp cN ef jT:=by decide +kernel
def jW:List aj:=[(0xaaaa,3,[1,2,3],false),(0xf0f0,3,[0,1,3],false),(0xff,4,[0,1,2],false),(0xff00,4,[0,1,2],false)]
def hG:List aj:=jW
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem hH:H ef cN hG :=
  (show H ef cN jW from aS (aR (m:=0x6421) kM m6 (by decide +kernel)) (aS (aR (m:=0x6142) g3 lp (by decide +kernel)) (aS (aR (m:=0x642) i0 mJ (by decide +kernel)) (aS (aR (m:=0x1642) g9 lu (by decide +kernel)) (bT)))))
def jS:=(BC (JC 32 7 0x1165891f480106710))
def lz:=ag hG jS
def jU:Tabs:=((Index.flatten jS).map (aU true hG),[],[[],[1,0,1]],[3,6,9,11,12,13,14],[0,1,2,4,5,7,8,10,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kB:aL true ef cN jU :=
  aA (an hH (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem eG:Cf ef cN jT jU 7 7 9 lz:=af hF kB (I _ _) (by decide +kernel)
def mT:ch:=K 19 0x764a4 128 585 [0x1015264841971217a8]
def fY:=F Wd 56 ((U 64 85 [0xbe8813]).take 4)
def lA:=(B fY)
def fZ:=F Wd 56 (Y mT 72 64 [0x31eee63d9cc7a3])
def lB:=(B fZ)
def jV:=F Wd 56 ((U 64 85 [0xbe8819]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ly:Lo ef cN 6:=by
  have f3:=S eG (nx:=B []) (nl:=0) (Z cN 2) rfl rfl
  have q3:L cN 3 fY:=(f3 fY (U 8 170 [0x5]) (by decide +kernel))
  have e3:1 = fY.length:=by decide +kernel
  have f4:=S eG (nx:=lA) q3 e3 rfl
  have q4:L cN 4 fZ:=(f4 fZ (U 16 128 [0x3201684]) (by decide +kernel))
  have e4:3 = fZ.length:=by decide +kernel
  have f5:=S eG (nx:=lB) q4 e4 rfl
  have q5:L cN 5 jV:=(f5 jV (U 16 128 [0x100a44b000034393738]) (by decide +kernel))
  exact ah hF q5 (by decide +kernel)
def cO:=0x4d484d484d484d48
def eg:List Nat:=[0,1,2,3]
def jY:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,0,8)]
theorem hJ:Bp cO eg jY:=by decide +kernel
def j1:List aj:=[(0x5555,3,[1,2,3],false),(0xcccc,4,[0,2,3],false),(0xf0f,3,[0,1,3],false),(0xff,4,[0,1,2],false),(0xff00,4,[0,1,2],true)]
def hK:List aj:=j1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem hL:H eg cO hK :=
  (show H eg cO j1 from aS (aR (m:=0x6420) kE mV (by decide +kernel)) (aS (aR (m:=0x6412) iW mD (by decide +kernel)) (aS (aR (m:=0x6042) gX lk (by decide +kernel)) (aS (aR (m:=0x642) i0 mJ (by decide +kernel)) (aS (aR (m:=0x1642) gR lg (by decide +kernel)) (bT))))))
def jX:=(BC (JC 64 5 0x10620008))
def lD:=ag hK jX
def jZ:Tabs:=((Index.flatten jX).map (aU true hK),[],[[]],[3,6,8,10,11,14],[0,1,2,4,5,7,9,12,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kC:aL true eg cO jZ :=
  aA (an hL (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem eH:Cf eg cO jY jZ 5 6 10 lD:=af hJ kC (I _ _) (by decide +kernel)
def f0:=F Wd 56 ((U 64 85 [0xbe8799]).take 4)
def lE:=(B f0)
def ga:=F Wd 56 ((U 64 85 [0x2fb68819]).take 5)
def lF:=(B ga)
def j0:=F Wd 56 ((U 64 85 [0xbe8819]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lC:Lo eg cO 6:=by
  have f3:=S eH (nx:=B []) (nl:=0) (Z cO 2) rfl rfl
  have q3:L cO 3 f0:=(f3 f0 (U 2 512 []) (by decide +kernel))
  have e3:1 = f0.length:=by decide +kernel
  have f4:=S eH (nx:=lE) q3 e3 rfl
  have q4:L cO 4 ga:=(f4 ga (U 8 170 [0x3429]) (by decide +kernel))
  have e4:1 = ga.length:=by decide +kernel
  have f5:=S eH (nx:=lF) q4 e4 rfl
  have q5:L cO 5 j0:=(f5 j0 (U 8 170 [0x6da6c000001b69b869000]) (by decide +kernel))
  exact ah hJ q5 (by decide +kernel)
def dy:=0x5f7a5f7a5f7a5f7a
def eh:List Nat:=[0,1,2,3]
def j3:List (Nat × Nat × Nat):=[(0,0,1),(1,5,7),(2,0,4),(3,0,8)]
theorem hO:Bp dy eh j3:=by decide +kernel
def j6:List aj:=[(0x3333,5,[0,2,3],false)]
def hR:List aj:=j6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem hS:H eh dy hR :=
  (show H eh dy j6 from aS (aR (m:=0x6402) iN mo (by decide +kernel)) (bT))
def j2:=(BC (JC 16 13 0x4714614514414314214114012312212112010))
def lH:=ag hR j2
def j4:Tabs:=((Index.flatten j2).map (aU true hR),[],[],[1,3,4,5,6,8,9,10,11,12,14],[0,2,7,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kD:aL true eh dy j4 :=
  aA (an hS (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iE:Cf eh dy j3 j4 13 11 5 lH:=af hO kD (I _ _) (by decide +kernel)
def mU:ch:=K 27 0x5e4c9c4 16 1024 [0xa987654321dcb]
def j5:=F Wd 56 ((U 64 85 [0xbe8819]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lG:Lo eh dy 6:=by
  have f5:=S iE (nx:=B []) (nl:=0) (Z dy 4) rfl rfl
  have q5:L dy 5 j5:=(f5 j5 (Y mU 13 16 [0x180f3bffec6d2a42e33f]) (by decide +kernel))
  exact ah hO q5 (by decide +kernel)
def bY:=0x5f7a4d485f7a4d48
def dY:List Nat:=[0,1,2,3,4]
def j8:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,0,8),(4,1,17)]
theorem hV:Bp bY dY j8:=by decide +kernel
def kf:List aj:=[(0x55555555,4,[1,2,3,4],false),(0xaaaaaaaa,4,[1,2,3,4],false),(0x33333333,7,[0,2,3,4],false),(0xcccc,4,[0,2,3],false),(0xf0f0f0f,4,[0,1,3,4],false),(0xf0f0f0f0,4,[0,1,3,4],false),(0xff00ff,6,[0,1,2,4],false),(0xff00ff00,5,[0,1,2,4],true)]
def kg:List aj:=[(0xffff,6,[0,1,2,3],false),(0xffff0000,6,[0,1,2,3],false)]
def hX:List aj:=(kf ++ kg)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem hY:H dY bY hX :=
  (jk (show H dY bY kf from aS (aR (m:=0x86420) kJ mZ (by decide +kernel)) (aS (aR (m:=0x86421) kP m8 (by decide +kernel)) (aS (aR (m:=0x86402) kV nh (by decide +kernel)) (aS (aR (m:=0x6412) iW mD (by decide +kernel)) (aS (aR (m:=0x86042) g0 lm (by decide +kernel)) (aS (aR (m:=0x86142) g6 lr (by decide +kernel)) (aS (aR (m:=0x80642) hF ly (by decide +kernel)) (aS (aR (m:=0x81642) gU li (by decide +kernel)) (bT))))))))) (show H dY bY kg from aS (aR (m:=0x8642) hJ lC (by decide +kernel)) (aS (aR (m:=0x18642) hO lG (by decide +kernel)) (bT))))
def j7:=(IC 48 (IC 16 (BC (JC 64 16 0x808089223224884812011d144450d1424505140448d1224485120450)) (IC 16 (BC (JC 128 16 0x4041648281290502120a0322320244442488084908908126020418a2024e182031)) (BC (JC 128 16 0x310e830a1d0594610928f21248325060b149628286c50589091125084c5010652020c2)))) (IC 16 (BC (JC 128 16 0x2023251c852a390a146a14a8d428512444a2888947a0b242928726310592141438316424a2084943a0ca)) (IC 16 (BC (JC 128 16 0x864325028c4a1904945b0c28541250e824a1d0c940a3928b202512404a1d00942a012804525164449864b0c1)) (BC (JC 32 4 0x8640944104a091a508872)))))
def lO:=ag hX j7
def j9:Tabs:=((Index.flatten j7).map (aU true hX),[],[[],[1,0,1]],[3,6,8,10,11,14,17,19,20,21,22,24,25,26,27,28],[0,1,2,4,5,7,9,12,13,15,16,18,23,29,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kH:aL true dY bY j9 :=
  aA (an hY (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cF:Cf dY bY j8 j9 84 16 15 lO:=af hV kH (I _ _) (by decide +kernel)
def iG:ch:=K 83 0x77c90c77498ce856c9c98 128 585 [0x17b32c3853c56e4ca870d56810121b34601193b16098ae1ee901506b15213e78d182e3033d]
def mX:ch:=K 169 0x1fb2a2cd91b23ee4c8f93193931e4991e722e1cc760 128 585 [0x159d2a084a74858060b47d09f3663904b95293c60ec9911a2c47ed99a3626cd1314265c77cf5c35648501f1d0d20d1015e3b6ed0c96a8e819480bd401229ce2c443032b4a1c8424d44b92]
def gb:=F Wd 56 ((U 64 85 [0x35cbabeceaf7d52f8ca0541]).take 15)
def lP:=(B gb)
def gc:=F Wd 56 (Y iG 72 64 [0x1236b9970bf48485236ab7e8b236ab786b3d0461bdac8daadf5cdc11fc0231ee125fd05e18bc84b014f8494bfa1476a7c2b05f2125f918765fd0ab6])
def lQ:=(B gc)
def gd:=F Wd 56 (Y iG 72 64 [0x4fdfe17e37214fe8b3f47ec359fa3fa424a7f08fd3852fed351da9b2d869979bd86b3fa42cfd3560a7e9ab92fe90bfa6a5fd878765fda6ab6])
def lR:=(B gd)
def ge:=F Wd 56 (Y iG 72 64 [0x4fd8740a7ec32053fa2cfed12c00fdfb67f6c3853f47f69a94fd8680a7f68e6b64b0039bdb2a1b0d67ec859f6cfd8776994fed87829fdb0d67ec3bbe4bfb61f6,0x4e6d7e37b167ec6035])
def lS:=(B ge)
def gf:=F Wd 56 (Y iG 72 64 [0x125be8fed86a7ec3853f61a653f61f2])
def lT:=(B gf)
def kc:=F Wd 56 ((U 64 85 [0x35be8819]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lN:Lo dY bY 9:=by
  have f3:=S cF (nx:=B []) (nl:=0) (Z bY 2) rfl rfl
  have q3:L bY 3 gb:=(f3 gb (U 2 512 []) (by decide +kernel))
  have e3:4 = gb.length:=by decide +kernel
  have f4:=S cF (nx:=lP) q3 e3 rfl
  have q4:L bY 4 gc:=(f4 gc (U 128 73 [0x2a57af56a56]) (by decide +kernel))
  have e4:23 = gc.length:=by decide +kernel
  have f5:=S cF (nx:=lQ) q4 e4 rfl
  have q5:L bY 5 gd:=(f5 gd (U 128 73 [0x18be60c5ccc60c63ce305dbc98b28b3060591256b05dc264c56bf66f1cd460c573062cd4b030619b0b15a62556bd7aa60c183158f1e3a74f6860c162bab515ac,0xf1d3060ee9]) (by decide +kernel))
  have e5:19 = gd.length:=by decide +kernel
  have f6:=S cF (nx:=lR) q5 e5 rfl
  have q6:L bY 6 ge:=(f6 ge (U 128 73 [0xc182c00106346983090c0b16fc5e3302cc0b457136fc556da5256595a62a1391256038b4c449257154c3830deb1856ad5ab56acc363062ba330a952c58a55ab,0x480660c2448612181a2c580040cc9916e9d23162c5bb78f1db944e518b74e9d3a162c81124e511244e5ca3162c5bd7cf9eba44e928b72e5cb9202c70e1a2c58b,0x2f5cb57af5a097820408c0204bab3030c17ae30b6c985a611983060c5f4662a5d000814c4488922452a54a94491183054b972a2514274e890a964804a94000c9,0x603264c99306060c3030e9e3c74e0b3070c1b183060cc66059a166111223989922058a5e02605e25cb582d5cc182e5bad1ad5cc182e5b60c2d308c15e5cbd830,0x2225468a2448890f17468952e5ca884509d3a24169830548051a2023923a70f1c3b5cf1eca74e5a307060c183060c183060cbe3060c18310214280f8bcc7f261,0x3556ad49868bcc2c58b162c58b16186660c65466274e2a5cb9510ca585a00c14f013a7004a94c0f9d3894d870c810168ca972e544478c1424588040438602112,0x3b78f1dbb78f1d92244913a74e9d3a74e9d3a74e9d3a74ede3c768891225bdd2316e9d3a74d6d98]) (by decide +kernel))
  have e6:25 = ge.length:=by decide +kernel
  have f7:=S cF (nx:=lS) q6 e6 rfl
  have q7:L bY 7 gf:=(f7 gf (Y mX 84 256 [0xd0b6be5dbb9ce73aee32d17d555722c5b9555055108421084210842109c8b16e55541554aa5eac5e42109ff2416416ff9302a04800419000b9084212e435aa,0x1ae23ee671ee6318c6b99cb45e945944972e54a26e2e89ce739ce739ce739ce4b972a513d7489c8ac9582be5d5a2f739cefd2a32a32fe96a96c881ed84178ae1,0xc7cde09af9759cbf9662c677bdefb70178ec142f6e31df8f06318c6318c6318c63760a17b70f653c399c75a2f672fe598b19318c6ffb202a02ffdab8078321,0x2155546ba4d94b18c64b515a9fcb42150ab42bfff6b32e940572074a4b56ae5a8de5d517cb9ddef7bdef7bded88b09deefbdeefbbef7bdee5ab572d45626a3c1,0x7f6c89f44ffed9b555550129b4fcfb660200001044282aaa98c6318c632ec632ec6318c6318c631b4fcfb6ab5aaa]) (by decide +kernel))
  have e7:5 = gf.length:=by decide +kernel
  have f8:=S cF (nx:=lT) q7 e7 rfl
  have q8:L bY 8 kc:=(f8 kc (U 128 73 [0xa912e44a972e548d9ba440000000000000000000000002a5cb952352c11b556bd60000000]) (by decide +kernel))
  exact ah hV q8 (by decide +kernel)
def dd:=0x55ff70a044dd4080
def ei:List Nat:=[0,1,2,3,4,5]
def ki:List (Nat × Nat × Nat):=[(0,6,7),(1,5,7),(2,3,7),(3,6,14),(4,0,16),(5,5,37)]
theorem h6:Bp dd ei ki:=by decide +kernel
def kl:List aj:=[(0xf0f0f0f0f0f0f0f0,9,[0,1,3,4,5],false)]
def h7:List aj:=kl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem h8:H ei dd h7 :=
  (show H ei dd kl from aS (aR (m:=0xa86142) hV lN (by decide +kernel)) (bT))
def kh:=(IC 16 (BC (JC 16 16 0x8016316216116014314214114012312212112018718510)) (IC 16 (BC (JC 16 16 0x6a1691681861841671661651641471461451441831821811)) (BC (JC 16 9 0x8f18e18d18c18b18a18918816b1))))
def lV:=ag h7 kh
def kj:Tabs:=((Index.flatten kh).map (aU true h7),[],[],[7,14,16,19,20,23,26,30,37,39,44,45,46,49,51,56],[0,3,5,6,10,12,15,17,21,24,27,28,36,38,47,61])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kI:aL true ei dd kj :=
  aA (an h8 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iH:Cf ei dd ki kj 41 16 16 lV:=af h6 kI (I _ _) (by decide +kernel)
def mY:ch:=K 83 0x6f264e4c9f264e4c9e264 64 682 [0x248e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2069a279a5]
def kk:=F Wd 56 ((U 64 85 [0xdf5be8819]).take 6)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lU:Lo ei dd 10:=by
  have f9:=S iH (nx:=B []) (nl:=0) (Z dd 8) rfl rfl
  have q9:L dd 9 kk:=(f9 kk (Y mY 41 64 [0x1c2200f5db4dd55945ffffffff6339a519a49c51841f9efffb8ed96986e9aa8ac92ff882f1c]) (by decide +kernel))
  exact ah h6 q9 (by decide +kernel)

def raw:Nat:=6196795445937520768
def wit:Circuit:=⟨[⟨.or,[3,0]⟩,⟨.and,[3,0]⟩,⟨.or,[4,1]⟩,⟨.not,[6]⟩,⟨.and,[8,7]⟩,⟨.and,[6,2]⟩,⟨.or,[11,4]⟩,⟨.not,[10]⟩,⟨.or,[5,1]⟩,⟨.and,[13,12]⟩,⟨.or,[14,9]⟩,⟨.and,[16,15]⟩],17⟩
theorem legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (jn raw) 12 :=
  ⟨wit,legal,by decide,fq legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (jn raw) t):12 ≤ t:=by
  by_contra! hlt
  exact dr (T:=raw) (Tp:=dd) (V:=12) (p0:=16) (p1:=17) (p2:=19) (p3:=27)
    (by decide +kernel) (by decide +kernel) h6 lU h hlt
end PEqualNP.Outside.V_meta_129019__k12

theorem PEqualNP.Outside.V_meta_129019__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6196795445937520768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6196795445937520768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129019__k12.upper, PEqualNP.Outside.V_meta_129019__k12.lower⟩
