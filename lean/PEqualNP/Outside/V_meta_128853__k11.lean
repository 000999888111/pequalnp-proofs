import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128853__k11
open PEqualNP.CircuitLowerBounds
abbrev aE:=BitVec 64
abbrev aO:=Fin 64
def zero:aE:=0
def de:aE:=BitVec.allOnes 64
def fa (a:aE):aE := ~~~a
def bx (d:Nat) (a b:aE):aE :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def aD (a:aE):Prop:=a ≠ zero ∧ a ≠ de
def aG (u:Bool) (d:Nat):Prop:=d < 2 ∨ (u = true ∧ d < 4)
def dj (d:Nat):Nat:=if d = 2 then 3 else if d = 3 then 2 else d
theorem aH {u d} (h:aG u d):d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3):=by
  rcases h with h | ⟨h,j⟩
  · omega
  · have:d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3:=by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem eK {u d} (h:aG u d) (a b:aE):bx d a b = bx (dj d) b a:=by
  rcases aH h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp only [bx,dj,Nat.reduceEqDiff,ite_false,ite_true,BitVec.and_comm,BitVec.or_comm]
theorem fZ {u d} (h:aG u d):aG u (dj d) ∧ dj (dj d) = d:=by
  rcases aH h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨Or.inl (by decide),rfl⟩
  · exact ⟨Or.inl (by decide),rfl⟩
  · refine ⟨Or.inr ⟨hu,by decide⟩,rfl⟩
  · refine ⟨Or.inr ⟨hu,by decide⟩,rfl⟩
def Live (u:Bool) (aq:aE):Nat → Finset aE → Prop
  | 0,S=>S = {aq} ∧ aD aq
  | k + 1,S => ∃ (U:Finset aE) (a b:aE) (d:Nat),aG u d ∧ S = insert a (insert b U) ∧
      aD a ∧ aD b ∧ a ≠ b ∧
      bx d a b ∉ insert a (insert b U) ∧ Live u aq k (insert (bx d a b) U)
theorem Live.stop {u} {aq:aE} (hp:aD aq):Live u aq 0 {aq}:=⟨rfl,hp⟩
theorem Live.binary {u} {aq:aE} {k:Nat} {U:Finset aE} {a b:aE} {d:Nat} (hd:aG u d)
    (ha:aD a) (hb:aD b) (hab:a ≠ b)
    (hfresh:bx d a b ∉ insert a (insert b U)) (tail:Live u aq k (insert (bx d a b) U)) :
    Live u aq (k + 1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {aq:aE} {ba : ∀ (k:Nat) (S:Finset aE),Live u aq k S → Prop}
    (stop : ∀ (hp:aD aq),ba 0 {aq} (Live.stop hp))
    (binary : ∀ {k:Nat} {U:Finset aE} {a b:aE} {d:Nat} (hd:aG u d)
      (ha:aD a) (hb:aD b) (hab:a ≠ b)
      (hfresh:bx d a b ∉ insert a (insert b U)) (tail:Live u aq k (insert (bx d a b) U)),
      ba k (insert (bx d a b) U) tail →
      ba (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k:Nat} {S:Finset aE} (h:Live u aq k S):ba k S h:=by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩:=h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩:=h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma ds {u aq k S} (h:Live u aq k S) : ∀ a ∈ S,aD a:=by
  induction h using Live.ind with
  | stop hp=>exact fun a ha=>(Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h=>ih a (Finset.mem_insert_of_mem h)⟩
private lemma gc {u aq k S} (h:Live u aq k S):S.card ≤ k + 1:=by
  induction h using Live.ind with
  | stop hp=>simp only [Finset.card_singleton,Nat.zero_add,Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu:bx d a b ∉ U:=fun hm=>hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1:=Finset.card_insert_le (a:=a) (s:=insert b U)
    have h2:=Finset.card_insert_le (a:=b) (s:=U)
    omega
def bit (i:aO) (a:aE):Bool:=a.getLsbD i.val
private lemma aW (i):bit i zero = false:=by simp only [bit,zero];exact Nat.zero_testBit _
private lemma bn (i):bit i de = true:=by simp only [bit,de,BitVec.getLsbD_allOnes,i.isLt,decide_true]
private lemma cl (i) (a:aE):bit i (fa a) = !(bit i a):=by simp only [bit,fa,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
private lemma bU (i d) (a b:aE):bit i (bx d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b):=by
  unfold bx
  split_ifs <;> simp only [bit,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
theorem aU {a b:aE} (h : ∀ i,bit i a = bit i b):a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj=>h ⟨j,hj⟩
def cp (u:Bool) (a:aE):aE:=if u && bit 0 a then fa a else a
theorem gg (a:aE):cp false a = a:=rfl
theorem il (a:aE):bit 0 (cp true a) = false:=by
  cases h:bit 0 a <;> simp only [cp,h,Bool.and_false,Bool.and_true,Bool.false_eq_true,ite_false,ite_true,cl,Bool.not_true]
theorem fu {u} {a:aE} (h:bit 0 a = false):cp u a = a:=by simp only [cp,h,Bool.and_false,Bool.false_eq_true,ite_false]
theorem gX (a:aE):fa (fa a) = a:=by simp only [fa,BitVec.not_not]
theorem fQ (a:aE):cp true (fa a) = cp true a:=by
  cases h:bit 0 a <;> simp only [cp,cl,h,Bool.not_false,Bool.not_true,Bool.and_true,Bool.and_false,Bool.false_eq_true,ite_true,ite_false,gX]
theorem fw {a:aE} (h:aD (fa a)):aD a:=by
  refine ⟨?_,?_⟩
  · rintro rfl;exact h.2 (by decide)
  · rintro rfl;exact h.1 (by decide)
theorem fx {u} {a:aE} (h:aD (cp u a)):aD a:=by
  unfold cp at h
  split at h
  · exact fw h
  · exact h
def bR (d:Bool) (a b:aE):=if d then a ||| b else a &&& b
theorem bO (i) (d:Bool) (a b:aE):bit i (bR d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b):=by cases d <;> [simp only [bR,bit,Bool.false_eq_true,ite_false,BitVec.getLsbD_and];simp only [bR,bit,ite_true,BitVec.getLsbD_or]]
theorem gh (d:Bool) (a b:aE) :
    ∃ e,e < 4 ∧ cp true (bR d a b) = bx e (cp true a) (cp true b):=by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply aU
    intro i
    cases d <;> cases ha:bit 0 a <;> cases hb:bit 0 b <;>
      simp only [cp,bO,ha,hb,bU,cl,Bool.and_true,Bool.and_false,
        Bool.or_false,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w:List aE) (g:Gate):aE :=
  let xs:=g.inputs.map (fun i=>w.getD i zero)
  match g.op with
  | .and=>xs.foldr (bR false) de
  | .or=>xs.foldr (bR true) zero
  | .not=>fa (xs.headD zero)
  | _=>zero
def bL:List Gate → List aE → List aE
  | [],w=>w
  | g :: gs,w=>bL gs (w ++ [gv w g])
def aN (w:List aE) (v:aE):Prop:=v ∈ w ∨ ¬aD v
def cF (u:Bool) (w:List aE) (v:aE):Prop:=aN w (cp u v)
private lemma eL (a:aE) :
    bx 0 a de = a ∧ bx 1 a zero = a ∧
    bx 0 a zero = zero ∧ bx 1 a de = de ∧
    bx 0 a a = a ∧ bx 1 a a = a ∧ bx 2 a a = zero ∧ bx 3 a a = zero ∧ bx 2 a zero = a ∧
    bx 3 zero a = a ∧ bx 2 zero a = zero ∧ bx 3 a zero = zero ∧ bx 0 zero a = zero ∧ bx 1 zero a = a ∧
    bx 0 de a = a ∧ bx 1 de a = de:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply aU <;> intro i <;>
    simp only [bU,aW,bn,Nat.reduceEqDiff,ite_false,ite_true,
      Bool.and_true,Bool.or_false,Bool.and_false,Bool.or_true,Bool.false_and,Bool.false_or,
      Bool.true_and,Bool.true_or,Bool.and_self,Bool.or_self,Bool.not_true,Bool.not_false,Bool.and_not_self,Bool.not_and_self]
private lemma gW:fa zero = de ∧ fa de = zero:=by decide
private lemma cM {w:List aE} {a:aE} (h:aN w a) :
    a = zero ∨ a = de ∨ a ∈ w ∧ aD a:=by
  by_cases hz:a = zero
  · exact Or.inl hz
  by_cases ho:a = de
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x=>x ⟨hz,ho⟩),hz,ho⟩)
def cE (u:Bool) (w:List aE) (z:aE):Prop :=
  ∃ d a b,aG u d ∧ a ∈ w ∧ b ∈ w ∧ aD a ∧ aD b ∧ a ≠ b ∧ z = bx d a b
private lemma fE {u w a b} (d:Nat) (hd:aG u d) (ha:aN w a) (hb:aN w b)
    (no:u = true → a ≠ de ∧ b ≠ de) :
    aN w (bx d a b) ∨ cE u w (bx d a b):=by
  have rz:aN w zero:=Or.inr (fun h=>h.1 rfl)
  have ro:aN w de:=Or.inr (fun h=>h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩:=eL a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩:=eL b
  by_cases he:a = b
  · subst b
    left
    rcases aH hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases cM ha with rfl | rfl | ⟨ham,hap⟩
  · left
    rcases aH hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases aH hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases cM hb with rfl | rfl | ⟨hbm,hbp⟩
  · left
    rcases aH hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases aH hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d,a,b,hd,ham,hbm,hap,hbp,he,rfl⟩
theorem dv (a:aE):cp true a ≠ de:=by
  intro h
  have:=il a
  rw [h,bn] at this
  exact Bool.noConfusion this
theorem d9 {u w a b} (d:Bool) (ha:cF u w a) (hb:cF u w b) :
    cF u w (bR d a b) ∨ cE u w (cp u (bR d a b)):=by
  cases u
  · have e:bR d a b = bx (if d then 1 else 0) a b:=by cases d <;> rfl
    have h:=fE (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h=>Bool.noConfusion h)
    unfold cF
    simp only [gg] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩:=gh d a b
    unfold cF
    rw [eq]
    exact fE e (Or.inr ⟨rfl,he⟩) ha hb (fun _=>⟨dv a,dv b⟩)
theorem bS {u w} {v:aE} (h:v = zero ∨ v = de):cF u w v:=by
  refine Or.inr fun hp => ?_
  have:=fx hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma cX {u} (w:List aE) (i:Nat):cF u (w.map (cp u)) (w.getD i zero):=by
  simp only [List.getD_eq_getElem?_getD]
  cases h:w[i]? with
  | none=>exact bS (Or.inl rfl)
  | some a=>exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem g0 {w a} (h:cF true w a):cF true w (fa a):=by
  unfold cF
  rwa [fQ]
def aQ (g:Gate):Bool:=match g.op with
  | .not=>true
  | _=>false
private lemma gt (u:Bool) (w:List aE) (g:Gate)
    (h:g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono:u = false → aQ g = false) :
    cF u (w.map (cp u)) (gv w g) ∨ (aQ g = false ∧ cE u (w.map (cp u)) (cp u (gv w g))):=by
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩:=h
  have prim (d:Bool):cF u (w.map (cp u)) ((l.map (fun i=>w.getD i zero)).foldr (bR d) (if d then zero else de)) ∨
      cE u (w.map (cp u)) (cp u ((l.map (fun i=>w.getD i zero)).foldr (bR d) (if d then zero else de))):=by
    have unit (v:aE):bR d v (if d then zero else de) = v:=by
      apply aU
      intro i
      cases d <;> [simp only [ite_false,Bool.false_eq_true,bO,bn,Bool.and_true];simp only [ite_true,bO,aW,Bool.or_false]]
    cases l with
    | nil=>exact Or.inl (bS (by cases d <;> [exact Or.inr rfl;exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (cX w i)
      | cons j l =>
        cases l with
        | cons a l=>simp only [List.length_cons] at hl;omega
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact d9 d (cX w i) (cX w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h=>⟨rfl,h⟩)
  · exact (prim true).imp id (fun h=>⟨rfl,h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil=>exact bS (Or.inr (by simp only [gv,List.map_nil,List.headD_nil,gW]))
    | cons i l=>exact g0 (cX w i)
private lemma ea {u aq} {w:List aE} {z:aE} {k S c} (h:Live u aq k S)
    (hz:aN w z ∨ (c = 1 ∧ cE u w z)) (sub : ∀ a ∈ S,a ∈ w ++ [z]) :
    ∃ k' S',k' ≤ k + c ∧ Live u aq k' S' ∧ ∀ a ∈ S',a ∈ w:=by
  by_cases hm:z ∈ S
  · by_cases hw:z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu:a ∈ w ∨ a = z:=List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp:=ds h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U:=S.erase (bx d a b)
        have ht:Live u aq k (insert (bx d a b) U):=(Finset.insert_erase hm).symm ▸ h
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
private lemma g4 {u aq} (gs:List Gate) (w:List aE)
    (legal : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono:u = false → ∀ g ∈ gs,aQ g = false)
    (hp:aD aq) (hout:aq ∈ (bL gs w).map (cp u)) :
    ∃ k S,k ≤ gs.countP (fun g => !aQ g) ∧ Live u aq k S ∧ ∀ a ∈ S,a ∈ w.map (cp u):=by
  induction gs generalizing w with
  | nil=>exact ⟨0,{aq},Nat.zero_le _,Live.stop hp,fun a ha=>by rw [Finset.mem_singleton.mp ha];exact hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩:=ih (w ++ [gv w g]) (fun a ha=>legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha=>mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep:=gt u w g (legal g (List.mem_cons_self ..)) (fun hu=>mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : aN (w.map (cp u)) (cp u (gv w g)) ∨
        ((if aQ g then 0 else 1) = 1 ∧ cE u (w.map (cp u)) (cp u (gv w g))) :=
      rep.imp id (fun h=>⟨by simp only [h.1,Bool.false_eq_true,ite_false],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩:=ea ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn:aQ g <;> simp only [hn,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] at hl ⊢ <;> omega
private lemma gn (i) (w:List aE) (j:Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero):=by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none=>exact (aW _).symm
  | some a=>rfl
private lemma iq (i) (g:Gate) (w:List aE)
    (hg:g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j=>(w.map (bit i)).getD j false):=by
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [gv,gn]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil=>exact bn _
    | cons a l ih =>
      change bit i (bR false _ _) = (_ && _)
      rw [bO];exact congrArg (fun x=>bit i (w.getD a zero) && x) ih
  · induction l with
    | nil=>exact aW _
    | cons a l ih =>
      change bit i (bR true _ _) = (_ || _)
      rw [bO];exact congrArg (fun x=>bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (fa zero) = !false
      rw [cl,aW]
    | cons a l=>exact cl _ _
private lemma em (gs:List Gate) (i) (w:List aE)
    (hg : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) :
    (bL gs w).map (bit i) =
    gs.foldl (fun (l:List Bool) g=>l ++ [g.op.eval (g.inputs.map fun j=>l.getD j false)]) (w.map (bit i)):=by
  induction gs generalizing w with
  | nil=>rfl
  | cons g gs ih =>
    change (bL gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha=>hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,iq i g w (hg g (List.mem_cons_self ..))]
abbrev an (R:Type):=R → Bool
def eJ {R} (a:an R):an R:=fun r => !(a r)
def aB {R} (isOr:Bool) (a b:an R):an R :=
  if isOr then fun r=>a r || b r else fun r=>a r && b r
def di {R} (d:Nat) (a b:an R):an R :=
  if d = 0 then aB false a b else if d = 1 then aB true a b else
    if d = 2 then aB false a (eJ b) else aB false (eJ a) b
def af {R} (a:an R):Prop := ∃ b:Bool,a = fun _=>b
noncomputable def bK {R} (a:an R):Nat:=by
  classical exact if af a then 1 else 0
noncomputable def dC {R} (xs:List (an R)):Nat:=(xs.map bK).sum
def A {R} (u:Bool) (ip:List (an R)) (v:an R):Prop :=
  v ∈ ip ∨ af v ∨ (u = true ∧ eJ v ∈ ip)
def dS {R} (u:Bool) (ip xs:List (an R)) := ∀ a ∈ xs,A u ip a
def Reach {R} (u:Bool) (X:List (an R)):Nat → List (an R) → Prop
  | 0,b=>b = X
  | p + 1,c => ∃ (op:Bool) (H:List (an R)) (a b:an R),Reach u X p H ∧ A u H a ∧
      A u H b ∧ c = aB op a b :: H
theorem Reach.start {R u} {X:List (an R)}:Reach u X 0 X:=rfl
theorem Reach.two {R u} {X:List (an R)} {p H a b} (op:Bool) (h:Reach u X p H)
    (ha:A u H a) (hb:A u H b):Reach u X (p + 1) (aB op a b :: H) :=
  ⟨op,H,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {X:List (an R)} {ba : ∀ p H,Reach u X p H → Prop}
    (start:ba 0 X Reach.start)
    (two : ∀ {p H a b} (op:Bool) (h:Reach u X p H) (ha:A u H a)
      (hb:A u H b),ba p H h →
      ba (p + 1) (aB op a b :: H) (Reach.two op h ha hb))
    {p H} (h:Reach u X p H):ba p H h:=by
  induction p generalizing H with
  | zero=>obtain rfl:=h;exact start
  | succ p ih=>obtain ⟨op,H,a,b,h,ha,hb,rfl⟩:=h;exact two op h ha hb (ih h)
def aC {α:Type} (lG:Bool) (x:α) (xs:List α):=if lG then x :: xs else xs
def Run {R} (u:Bool) (bu:an R):Nat → List (an R) → Prop
  | 0,zs=>List.Perm [bu] zs
  | s + 1,zs => ∃ (op:Nat) (ka kb:Bool) (a b:an R) (ac:List (an R)),aG u op ∧ (a :: b :: ac).Perm zs ∧
      Run u bu s (di op a b :: aC ka a (aC kb b ac))
theorem Run.stop {R u} {bu:an R}:Run u bu 0 [bu]:=List.Perm.refl _
theorem Run.perm {R u} {bu:an R} {s:Nat} {xs zs:List (an R)} (p:xs.Perm zs)
    (h:Run u bu s xs):Run u bu s zs:=by
  cases s with
  | zero=>exact List.Perm.trans h p
  | succ s=>obtain ⟨op,ka,kb,a,b,ac,hd,q,h⟩:=h;exact ⟨op,ka,kb,a,b,ac,hd,q.trans p,h⟩
theorem Run.two {R u} {bu:an R} {s:Nat} {a b:an R} {ac:List (an R)} (op:Nat) (hd:aG u op) (ka kb:Bool)
    (h:Run u bu s (di op a b :: aC ka a (aC kb b ac))):Run u bu (s + 1) (a :: b :: ac) :=
  ⟨op,ka,kb,a,b,ac,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {bu:an R} {ba : ∀ s ws,Run u bu s ws → Prop}
    (stop:ba 0 [bu] Run.stop)
    (perm : ∀ {s xs zs} (p:List.Perm xs zs) (h:Run u bu s xs),ba s xs h → ba s zs (Run.perm p h))
    (two : ∀ {s a b ac} (op:Nat) (hd:aG u op) (ka kb:Bool) (h:Run u bu s (di op a b :: aC ka a (aC kb b ac))),
      ba s _ h → ba (s + 1) (a :: b :: ac) (Run.two op hd ka kb h))
    {s ws} (h:Run u bu s ws):ba s ws h:=by
  induction s generalizing ws with
  | zero=>exact perm h Run.stop stop
  | succ s ih=>obtain ⟨op,ka,kb,a,b,ac,hd,p,h⟩:=h;exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem ch {R} (a:an R) (xs):dC (a :: xs) = bK a + dC xs:=by simp only [dC,List.map_cons,List.sum_cons]
theorem d2 {R} (a:an R) (xs) (k:Bool):dC xs ≤ dC (aC k a xs):=by
  cases k;exact Nat.le_refl _;exact Nat.le_add_left ..
theorem bM {R} {a:an R} (h:af a):af (eJ a):=by obtain ⟨v,rfl⟩:=h;exact ⟨!v,rfl⟩
theorem cf {R} (a:an R):eJ (eJ a) = a:=by funext r;simp only [eJ,Bool.not_not]
theorem eM {R} (a:an R):bK (eJ a) = bK a:=by
  have:af (eJ a) ↔ af a:=⟨fun h=>cf a ▸ bM h,bM⟩
  by_cases h:af a
  · simp only [bK,h,this.mpr h,ite_true]
  · simp only [bK,h,show ¬af (eJ a) from fun x=>h (this.mp x),ite_false]
theorem bw {R u} {H:List (an R)} {a} (hu:u = true) (h:A u H a):A u H (eJ a):=by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(cf a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (bM h))
  · exact Or.inl h
theorem dV {R} {a b:an R} (op) (h:af a) (g:af b):af (aB op a b):=by
  obtain ⟨v,rfl⟩:=h;obtain ⟨w,rfl⟩:=g;cases op <;> exact ⟨_,rfl⟩
theorem dW {R u} (op) {a b:an R} {H}
    (h:af a ∨ af b) (ha:A u H a) (hb:A u H b):A u H (aB op a b):=by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false,by funext x;simp only [aB,Bool.false_eq_true,ite_false,Bool.false_and]⟩)
    · simpa only [aB,Bool.false_eq_true,ite_false,Bool.true_and] using hb
    · simpa only [aB,ite_true,Bool.false_or] using hb
    · exact Or.inr (Or.inl ⟨true,by funext x;simp only [aB,ite_true,Bool.true_or]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false,by funext x;simp only [aB,Bool.false_eq_true,ite_false,Bool.and_false]⟩)
    · simpa only [aB,Bool.false_eq_true,ite_false,Bool.and_true] using ha
    · simpa only [aB,ite_true,Bool.or_false] using ha
    · exact Or.inr (Or.inl ⟨true,by funext x;simp only [aB,ite_true,Bool.or_true]⟩)
theorem bj {R u} {H v} (w:an R) (h:A u H v):A u (w :: H) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem fc {R u} (X:List (an R)) {p H a b} (op) (hp:Reach u X p H)
    (ha:A u H a) (hb:A u H b) :
    ∃ q ak,Reach u X q ak ∧ A u ak (aB op a b) ∧
      (∀ v,A u H v → A u ak v) ∧ q + bK a + bK b ≤ p + 1 + bK (aB op a b):=by
  classical
  by_cases c:af a ∨ af b
  · refine ⟨p,H,hp,dW op c ha hb,fun _ h=>h,?_⟩
    by_cases ca:af a <;> by_cases cb:af b
    · simp only [bK,ca,cb,dV op ca cb,ite_true];omega
    · simp only [bK,ca,cb,ite_true,ite_false];omega
    · simp only [bK,ca,cb,ite_true,ite_false];omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬af a:=fun h=>c (Or.inl h)
    have cb : ¬af b:=fun h=>c (Or.inr h)
    refine ⟨p + 1,_,Reach.two op hp ha hb,Or.inl (List.mem_cons_self ..),fun _ h=>bj _ h,?_⟩
    simp only [bK,ca,cb,ite_false];omega
theorem dI {R u} {H:List (an R)} {d a b} (hd:aG u d) (ha:A u H a) (hb:A u H b) :
    ∃ op x y,di d a b = aB op x y ∧ A u H x ∧ A u H y ∧ bK x = bK a ∧ bK y = bK b:=by
  rcases aH hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,eJ b,rfl,ha,bw hu hb,rfl,eM b⟩
  · exact ⟨false,eJ a,b,rfl,bw hu ha,hb,eM a,rfl⟩
theorem eN {R u} (X:List (an R)) {p H a b} (d) (hd:aG u d) (hp:Reach u X p H)
    (ha:A u H a) (hb:A u H b) :
    ∃ q ak,Reach u X q ak ∧ A u ak (di d a b) ∧
      (∀ v,A u H v → A u ak v) ∧ q + bK a + bK b ≤ p + 1 + bK (di d a b):=by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩:=dI hd ha hb
  rw [e,← cx,← cy]
  exact fc X op hp hx hy
theorem c6 {α:Type} {k:Bool} {x a:α} {xs} (h:x ∈ aC k a xs):x = a ∨ x ∈ xs:=by
  cases k;exact Or.inr h;exact List.mem_cons.mp h
theorem dq {R u} {bu:an R} (nc : ¬af bu) {s ws}
    (h:Run u bu s ws) (X:List (an R)) {p H}
    (hp:Reach u X p H) (hs:dS u H ws) :
    ∃ q ak,Reach u X q ak ∧ A u ak bu ∧ q + dC ws ≤ p + s:=by
  classical
  induction h using Run.ind generalizing p H with
  | stop=>exact ⟨p,H,hp,hs _ (List.mem_cons_self ..),by simp only [dC,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,bK,nc,ite_false];omega⟩
  | perm eq _ ih =>
    have gu:dS u H _:=fun v hv=>hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩:=ih hp gu
    exact ⟨q,W,hW,hv,by simpa only [dC,← (eq.map bK).sum_eq] using hl⟩
  | @two s a b ac op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩:=eN X op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht:dS u T (di op a b :: aC ka a (aC kb b ac)):=by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v;apply hs
        rcases c6 hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (c6 hh))
    obtain ⟨q,W,hW,hv,hl⟩:=ih hT ht
    have dA:=d2 a (aC kb b ac) ka
    have hlen' := d2 b ac kb
    rw [ch] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [ch,ch]
    omega
def O (a:aE):an aO:=fun r=>bit r a
def bJ (f:an aO):aE:=(BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bh (f:an aO) (r:aO):bit r (bJ f) = f r:=by
  simp only [bit,bJ,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn,r.isLt,dite_true,Option.getD_some]
theorem ce (v:aE):bJ (O v) = v:=by
  apply BitVec.eq_of_getLsbD_eq;intro j hj;exact bh (O v) ⟨j,hj⟩
theorem dY (f:an aO):O (bJ f) = f:=by funext r;exact bh f r
theorem im (a:aE):O (fa a) = eJ (O a):=by funext r;exact cl _ _
theorem fR (d:Nat) (a b:aE):O (bx d a b) = di d (O a) (O b):=by
  funext r;simp only [O,bU,di];split_ifs <;> rfl
theorem eR {α β:Type} (f:α → β) (d:Bool) (a:α) (l:List α) :
    (aC d a l).map f = aC d (f a) (l.map f):=by cases d <;> rfl
theorem cB {α:Type} (k:Bool) (a:α) (l:List α)
    (hn:l.Nodup) (ha:a ∉ l):(aC k a l).Nodup:=by cases k;exact hn;exact List.nodup_cons.mpr ⟨ha,hn⟩
theorem cY (k:Bool) (a:aE) (l:List aE) :
    (aC k a l).toFinset = if k then insert a l.toFinset else l.toFinset:=by cases k;rfl;exact List.toFinset_cons ..
private lemma bV (a b:aE) (U:Finset aE) :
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
theorem eP {u} {T:aE} {k S} (h:Live u T k S) (v:List aE)
    (hv:v.Nodup) (eqv:v.toFinset = S):Run u (O T) k (v.map O):=by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq:[T].Perm v:=by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv;rw [eqv];ext x;simp only [List.mem_toFinset,List.mem_singleton,Finset.mem_singleton]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let ac:=((U.erase a).erase b).toList
    let ka:=decide (a ∈ U)
    let kb:=decide (b ∈ U)
    let mid:=aC kb b ac
    let tail:=aC ka a mid
    have er:ac.toFinset = (U.erase a).erase b:=Finset.toList_toFinset _
    have ar:a ∉ ac:=fun h=>Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br:b ∉ ac:=fun h=>Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
    have hr:ac.Nodup:=Finset.nodup_toList _
    have bm:=cB kb b ac hr br
    have am:a ∉ mid:=by
      cases h:kb
      · dsimp only [mid,aC];rw [h];exact ar
      · dsimp only [mid,aC];rw [h];intro hm;exact (List.mem_cons.mp hm).elim hab ar
    have nd:=cB ka a mid bm am
    have ht:tail.toFinset = U:=by
      change (aC ka a (aC kb b ac)).toFinset = U
      rw [cY,cY,er]
      exact bV a b U
    have hf:bx d a b ∉ tail:=fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress:=ih (bx d a b :: tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by rw [List.toFinset_cons,ht])
    change Run _ _ _ ((bx d a b :: aC ka a (aC kb b ac)).map O) at progress
    rw [List.map_cons,eR,eR,fR] at progress
    have perm:(a :: b :: ac).Perm v:=by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm=>(List.mem_cons.mp hm).elim hab ar,List.nodup_cons.mpr ⟨br,hr⟩⟩) hv
      rw [List.toFinset_cons,List.toFinset_cons,er,eqv]
      ext j
      simp only [Finset.mem_insert,Finset.mem_erase]
      exact ⟨fun h=>h.elim (fun ha' => Or.inl ha') (fun h=>h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h=>Or.inr (Or.inr h.2.2))),
             fun h=>h.elim (fun ha' => Or.inl ha') (fun h=>h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj=>if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb',ha',hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem gj (f:an aO):bJ (eJ f) = fa (bJ f):=by
  rw [← ce (fa (bJ f)),im,dY]
theorem e7 (d:Bool) (f g:an aO):bJ (aB d f g) = bR d (bJ f) (bJ g):=by
  apply aU;intro r;rw [bh,bO,bh,bh];cases d <;> rfl
theorem bZ {u} {H:List (an aO)} {a} (h:A u H a) :
    cF u ((H.map bJ).map (cp u)) (bJ a):=by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply bS
    cases b
    · exact Or.inl (aU fun i=>(bh _ i).trans (aW i).symm)
    · exact Or.inr (aU fun i=>(bh _ i).trans (bn i).symm)
  · have:=gj a
    refine Or.inl ?_
    rw [← fQ,← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem dQ {u} {X:List (an aO)} {p H}
    (h:Reach u X p H) {T k S} (run:Live u T k S)
    (sub : ∀ a ∈ S,a ∈ (H.map bJ).map (cp u)) :
    ∃ l V,l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V,a ∈ (X.map bJ).map (cp u):=by
  induction h using Reach.ind generalizing k S with
  | start=>exact ⟨k,S,by omega,run,sub⟩
  | @two p H a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,e7] at sub
    have rep:=d9 d (bZ ha) (bZ hb)
    obtain ⟨k',S',hk,run',sub'⟩:=ea (c:=1) run (rep.imp id (fun h=>⟨rfl,h⟩))
      (fun a hm=>(List.mem_cons.mp (sub a hm)).elim (fun e=>List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l,V,hl,hr,hs⟩:=ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def aS (a:aE):Bool := !(bit 0 a)
theorem fP {u} {w:List aE} (h:w.all aS = true):w.map (cp u) = w:=by
  have e:w.map (cp u) = w.map id:=by
    apply List.map_congr_left
    intro a ha
    exact fu (by have hw:=List.all_eq_true.mp h a ha;simp only [aS,Bool.not_eq_true'] at hw;exact hw)
  rw [e,List.map_id]
theorem fy {u} {X:List aE} {p H T} (hp:aD T) (nT:aS T = true) (nR:X.all aS = true)
    (h:Reach u (X.map O) p H) (hit:A u H (O T)) :
    ∃ k S,k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S,a ∈ X:=by
  have hm:=bZ hit
  rw [ce] at hm
  unfold cF at hm
  rw [fu (by simp only [aS,Bool.not_eq_true'] at nT;exact nT)] at hm
  have mem:=hm.resolve_right (fun hn=>hn hp)
  obtain ⟨l,V,hl,hr,hs⟩:=dQ h (Live.stop hp) (fun a ha=>by rw [Finset.mem_singleton.mp ha];exact mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e:(X.map O).map bJ = X:=by simp only [List.map_map,Function.comp_def,ce,List.map_id']
  rw [e,fP nR] at hs
  exact hs
theorem bI {u T k S} (h:Live u T k S) {r s:aO}
    (diff:bit r T ≠ bit s T) : ∃ a ∈ S,bit r a ≠ bit s a:=by
  induction h using Live.ind with
  | stop hp=>exact ⟨_,Finset.mem_singleton_self _,diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩:=ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq:bit r a = bit s a
      · refine ⟨b,Finset.mem_insert_of_mem (Finset.mem_insert_self ..),?_⟩
        intro beq
        exact hd (by rw [bU,bU,aeq,beq])
      · exact ⟨a,Finset.mem_insert_self ..,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩
theorem dc {u T k S} (h:Live u T k S) (X:List aE) (a:aE)
    (sub : ∀ v ∈ S,v ∈ X) (r s:aO) (diff:bit r T ≠ bit s T)
    (isolated : ∀ v ∈ X,v ≠ a → bit r v = bit s v):a ∈ S:=by
  obtain ⟨v,hv,hd⟩:=bI h diff
  by_cases veq:v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem cH {u T k S} (h:Live u T k S) (none:u = false) {r s:aO}
    (pos:bit r T = true) (negRow:bit s T = false) : ∃ a ∈ S,bit r a = true ∧ bit s a = false:=by
  induction h using Live.ind with
  | stop hp=>exact ⟨_,Finset.mem_singleton_self _,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩:=ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bU] at hp hn
      subst none
      rcases aH hd with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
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
def iy (u:Bool) (X:List aE) (T:aE) (L:Nat):Prop :=
  ∀ p H,Reach u (X.map O) p H → A u H (O T) → L ≤ p
def ad (u:Bool) (T:aE) (cap:Nat) (S:Finset aE):Prop := ∀ k,k ≤ cap → ¬Live u T k S
def df (T:aE) (X:List aE) (a:aE):Prop :=
  ∃ r s:aO,bit r T ≠ bit s T ∧ ∀ v ∈ X,v ≠ a → bit r v = bit s v
theorem dk {u X T L} (hp:aD T) (nT:aS T = true) (nR:X.all aS = true)
    (essential : ∀ a ∈ X,df T X a)
    (noRun:ad u T L X.toFinset):iy u X T (L + 1):=by
  intro p H h ha
  obtain ⟨k,S,hk,run,hs⟩:=fy hp nT nR h ha
  have he:X.toFinset = S:=by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩:=essential _ hm
    exact dc run X a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem bQ {v:aE} (hv:aD v) : ¬af (O v):=by
  rintro ⟨b,h⟩
  have hr:cF false [] v:=by
    apply bS
    cases b
    · exact Or.inl (aU fun i=>(congrFun h i).trans (aW i).symm)
    · exact Or.inr (aU fun i=>(congrFun h i).trans (bn i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a:Nat):aE:=BitVec.ofNat 64 a
def bz:Nat:=18446744073709551615
def eG (w p:Nat):Bool:=Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem fD (w p:Nat):eG w p = w.testBit p:=by
  unfold eG
  rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
def eH (w m:Nat):Bool := !(Nat.beq (Nat.land w m) 0)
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
theorem ao (r:aO) (a:Nat):bit r (W a) = a.testBit r.val:=by
  unfold bit W;rw [BitVec.getLsbD_ofNat];simp only [r.isLt,decide_true,Bool.true_and]
theorem au (a b i:Nat):(Nat.land a b).testBit i = (a.testBit i && b.testBit i):=Nat.testBit_and ..
theorem bA (a b i:Nat):(Nat.lor a b).testBit i = (a.testBit i || b.testBit i):=Nat.testBit_or ..
theorem cv (a b i:Nat):(Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i):=Nat.testBit_xor ..
theorem ik {a b:Nat} (h:a ≠ b):Nat.beq a b = false:=by
  cases e:Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem bY (w p:Nat):eH w (Nat.pow 2 p) = w.testBit p:=by
  unfold eH
  cases hw:w.testBit p
  · have hz:Nat.land w (Nat.pow 2 p) = 0:=Nat.eq_of_testBit_eq fun i=>by
      rw [au,show Nat.pow 2 p = 2 ^ p from rfl,Nat.testBit_two_pow,Nat.zero_testBit]
      by_cases hi:p = i
      · subst hi;rw [hw];rfl
      · simp only [hi,decide_false,Bool.and_false]
    rw [hz];rfl
  · have hnz:Nat.land w (Nat.pow 2 p) ≠ 0:=by
      intro hz
      have htb:=congrArg (fun z=>z.testBit p) hz
      rw [au,show Nat.pow 2 p = 2 ^ p from rfl,Nat.testBit_two_pow,decide_eq_true rfl,Bool.and_true,hw,Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [ik hnz];rfl
theorem gl (o a b:Nat):W (nb o a b) = bx o (W a) (W b):=by
  apply aU;intro r;rw [bU,ao,ao,ao]
  by_cases h0:o = 0
  · subst h0;exact au a b _
  by_cases h1:o = 1
  · subst h1;exact bA a b _
  by_cases h2:o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [cv,au];cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb;rw [ik h0,ik h1,ik h2];simp only [Bool.cond_false,h0,h1,h2,ite_false]
    rw [cv,au];cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem go (u:Bool) (o:Nat) (h:(u || Nat.blt o 2) = true) : ∃ e,aG u e ∧ ∀ a b,bx o a b = bx e a b:=by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _=>rfl⟩;simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h:o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _=>rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0:o ≠ 0:=by omega
      have h1:o ≠ 1:=by omega
      have h2:o ≠ 2:=by omega
      simp only [bx,h0,h1,h2,Nat.reduceEqDiff,ite_false]
theorem i8:W bz = de:=by
  apply aU;intro r;rw [ao,bn];revert r;decide +kernel
theorem iz {a b:Nat} (ha:a < 2 ^ 64) (hb:b < 2 ^ 64) (h:W a = W b):a = b:=by
  have:=congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def bc (R:List Nat):List aE:=R.map fun i=>W (xN i)
def fV (u:Bool) (R:List Nat) (T L:Nat):Prop:=iy u (bc R) (W T) L
def bk (T:Nat) (R:List Nat) (E:List (Nat × Nat × Nat)):Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (bc R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e=>decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i=>i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev jF (T:Nat) (R:List Nat):Prop :=
  T < 2 ^ 64 ∧ aS (W T) = true ∧ (bc R).Nodup ∧ (bc R).all aS = true ∧
  (∀ a ∈ bc R,df (W T) (bc R) a) ∧ aD (W T)
theorem bN {T R E} (h:bk T R E = true):jF T R:=by
  simp only [bk,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩:=h
  have ess : ∀ a ∈ bc R,df (W T) (bc R) a:=by
    intro a ha
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e,hem,rfl⟩:=List.mem_map.mp hi
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩:=he e hem
    refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,?_,?_⟩
    · rw [ao,ao];intro eq;simp only [eq,bne_self_eq_false,Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hv
      rw [ao,ao]
      have:=h4 j hj
      simp only [Bool.or_eq_true,beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT,?_,nd,?_,ess,?_⟩
  · have:bit 0 (W T) = false:=(ao 0 T).trans h0;simp only [aS,this,Bool.not_false]
  · rw [List.all_eq_true];intro a ha;obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    have:bit 0 (W (xN i)) = false:=(ao 0 _).trans (by have hp:=pr i hi;cases he:(xN i).testBit 0;exact he;rw [he] at hp;exact Bool.noConfusion hp)
    simp only [aS,this,Bool.not_false]
  · cases R with
    | nil=>exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r,s,hd,_⟩:=ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh;rw [hh,aW,aW] at hd;exact hd rfl
      · intro hh;rw [hh,bn,bn] at hd;exact hd rfl
theorem jJ {u T R E K} (hB:bk T R E = true) (h:ad u (W T) K (bc R).toFinset) :
    fV u R T (K + 1):=by
  have b:=bN hB
  exact dk b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem ef : ∀ (i:Fin 6) (q:Fin 64),(xN i.val).testBit q.val = q.val.testBit i.val:=by
  intro i;fin_cases i <;> decide +kernel
def aX (ws:List aE) (a b:aE) (d:Nat) (ka kb:Bool):List aE :=
  bx d a b :: aC ka a (aC kb b ((ws.erase a).erase b))
theorem d0 {l:List aE} (h:l.Nodup) (a:aE):(l.erase a).toFinset = l.toFinset.erase a:=by
  ext x;simp only [List.mem_toFinset,h.mem_erase_iff,Finset.mem_erase]
theorem fY {u} {T:aE} {cap:Nat} {ws:List aE} (hn:ws.Nodup) (out:T ∉ ws)
    (twoStep : ∀ a ∈ ws,∀ b ∈ ws,∀ d,aG u d → ∀ ka kb,a ≠ b → bx d a b ∉ ws →
      aD (bx d a b) → (aX ws a b d ka kb).length ≤ cap →
      ad u T (cap - 1) (aX ws a b d ka kb).toFinset) :
    ad u T cap ws.toFinset:=by
  classical
  intro k hk h
  generalize he:ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp=>exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am:a ∈ ws:=List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm:b ∈ ws:=List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh:bx d a b ∉ ws:=fun h=>hf (he ▸ List.mem_toFinset.mpr h)
    have hz:=ds tail _ (Finset.mem_insert_self _ _)
    let ka:=decide (a ∈ U)
    let kb:=decide (b ∈ U)
    let ac:=(ws.erase a).erase b
    have er:ac.toFinset = (ws.toFinset.erase a).erase b:=by
      rw [show ac = (ws.erase a).erase b by rfl,d0 (hn.erase _) b,d0 hn a]
    have her:((insert a (insert b U)).erase a).erase b = (U.erase a).erase b:=by
      ext j;simp only [Finset.mem_erase,Finset.mem_insert]
      exact ⟨fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,hj.elim (fun h=>absurd h haj) (fun h=>h.elim (fun h=>absurd h hbj) id)⟩,
             fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,Or.inr (Or.inr hj)⟩⟩
    have ke:(aC ka a (aC kb b ac)).toFinset = U:=by
      rw [cY,cY,er,he,her]
      exact bV a b U
    have rn:ac.Nodup:=(hn.erase _).erase _
    have ar:a ∉ ac:=fun h=>(hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br:b ∉ ac:=(hn.erase a).not_mem_erase
    have nk:=cB kb b ac rn br
    have ax:a ∉ aC kb b ac:=by cases hkb:kb;exact ar;simp only [aC,ite_true,List.mem_cons,not_or];exact ⟨hab,ar⟩
    have nd:(aX ws a b d ka kb).Nodup:=by
      refine List.nodup_cons.mpr ⟨?_,cB ka a _ nk ax⟩
      intro h;exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq:(aX ws a b d ka kb).toFinset = insert (bx d a b) U:=by
      change (bx d a b :: aC ka a (aC kb b ac)).toFinset = _;rw [List.toFinset_cons,ke]
    have sc:=gc tail
    have len:(aX ws a b d ka kb).length ≤ cap:=by rw [← List.toFinset_card_of_nodup nd,eq];omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def eC (u:Bool) (o:Nat):Bool:=u || Nat.blt o 2
def bl (b:Bool):Nat:=bif b then 1 else 0
def bC (ac:List Nat) (a b z:Nat) (ka kb:Bool):List aE:=W z :: aC ka (W a) (aC kb (W b) (ac.map W))
def mem1 (z:Nat) (l:List Nat):Bool:=l.any fun x=>Nat.beq x z
def aZ (ac:List Nat) (a b z:Nat) (ka kb:Bool):List Nat :=
  z :: (bif ka then a :: (bif kb then b :: ac else ac) else bif kb then b :: ac else ac)
theorem dK (ac:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((aZ ac a b z ka kb).map W).toFinset = (bC ac a b z ka kb).toFinset:=by
  ext v;cases ka <;> cases kb <;> simp only [aZ,bC,aC,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,List.mem_map]
theorem fg (ac:List Nat) (a b z:Nat) (ka kb:Bool) :
    (aZ ac a b z ka kb).length = (bC ac a b z ka kb).length:=by
  cases ka <;> cases kb <;> simp only [aZ,bC,aC,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.length_cons,List.length_map]
theorem fh {ac:List Nat} {a b z x:Nat} {ka kb:Bool} (hx:x ∈ aZ ac a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ ac:=by
  cases ka <;> cases kb <;> simp only [aZ,Bool.cond_false,Bool.cond_true,List.mem_cons] at hx
  · exact hx.elim (fun h=>Or.inl h) (fun h=>Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h)))))
theorem gb {ac:List Nat} {a b z:Nat} {ka kb:Bool} (nk:(bC ac a b z ka kb).Nodup) :
    ((aZ ac a b z ka kb).map W).Nodup:=by
  apply List.dedup_eq_self.mp;apply (List.dedup_sublist _).eq_of_length
  have c1:((aZ ac a b z ka kb).map W).toFinset.card = (bC ac a b z ka kb).length:=by
    rw [dK,List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1;rw [c1,List.length_map,fg]
def k3:List α → Nat → Option α
  | [],_=>none
  | x :: _,0=>some x
  | _ :: xs,n + 1=>k3 xs n
theorem eB : ∀ {l:List α} {n:Nat} {x:α},k3 l n = some x → x ∈ l
  | [],_,_,h=>by cases h
  | _ :: _,0,_,h=>by cases h;exact List.mem_cons_self ..
  | _ :: _,_ + 1,_,h=>List.mem_cons_of_mem _ (eB h)
def i9:List Nat → Bool
  | []=>true
  | [x]=>Nat.blt x (2 ^ 64)
  | x :: y :: l=>Nat.blt x y && i9 (y :: l)
theorem gm {l:List Nat} (h:i9 l = true):l.Pairwise (· < ·) ∧ ∀ x ∈ l,x < 2 ^ 64:=by
  induction l with
  | nil=>exact ⟨List.Pairwise.nil,fun _ h=>by cases h⟩
  | cons x l ih =>
    cases l with
    | nil=>simp only [i9,Nat.blt_eq] at h;exact ⟨List.pairwise_singleton _ _,fun v hv=>by rw [List.mem_singleton.mp hv];exact h⟩
    | cons y l =>
      simp only [i9,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩:=ih h.2
      have hy:=List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_,i1⟩,fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
theorem fW {l:List Nat} (h:i9 l = true):l.Nodup ∧ (l.map W).Nodup:=by
  obtain ⟨h1,h2⟩:=gm h
  have nd:l.Nodup:=h1.imp (fun h=>Nat.ne_of_lt h)
  refine ⟨nd,nd.map_on fun x hx y hy e=>iz (h2 x hx) (h2 y hy) e⟩
def dg (u:Bool) (T k:Nat) (Ws:List (List Nat)):Prop :=
  ∀ s ∈ Ws,ad u (W T) k (s.map W).toFinset
theorem fb (u T k):dg u T k []:=fun _ h=>by cases h
private lemma bi {z:Nat} {s:List Nat} (hnot0:W z ≠ zero) (hnot1:W z ≠ de) (hfresh:W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z bz || mem1 z s) = false:=by
  cases h:Nat.beq z 0 || Nat.beq z bz || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0];rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf];exact i8))
    · obtain ⟨y,hy,e⟩:=List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e];exact List.mem_map_of_mem hy))
theorem aw {u R T E K W'} (hB:bk T R E = true) (hI:dg u T K W')
    (h:W'.contains (R.map xN) = true):fV u R T (K + 1):=by
  apply jJ hB
  simp only [List.contains_eq_mem,decide_eq_true_eq] at h
  have:=hI (R.map xN) h
  simpa only [bc,List.map_map,Function.comp_def] using this
def I {R S:Type} (rows:S → R) (a:an R):an S:=fun r=>a (rows r)
theorem dZ {R S:Type} (rows:S → R) (k:Bool) (a:an R) (ws) :
    (aC k a ws).map (I rows) = aC k (I rows a) (ws.map (I rows)):=by cases k <;> rfl
theorem cN {R S:Type} (rows:S → R) (d) (a b:an R) :
    I rows (di d a b) = di d (I rows a) (I rows b):=by unfold di;split_ifs <;> rfl
theorem eD {R S:Type} {u} (rows:S → R) {bu s ws} (h:Run u bu s ws) :
    Run u (I rows bu) s (ws.map (I rows)):=by
  induction h using Run.ind with
  | stop=>exact Run.stop
  | perm p _ ih=>exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih=>simp only [List.map_cons,dZ,cN] at ih ⊢;exact Run.two op hd ka kb ih
theorem dD {R S:Type} {u} (rows:S → R) {bu s ws} (h:Run u bu s ws)
    (nc : ¬af (I rows bu)) {X:List (an S)} {p H L}
    (hp:Reach u X p H) (hs:dS u H (ws.map (I rows)))
    (hl : ∀ q bs,Reach u X q bs → A u bs (I rows bu) → L ≤ q) :
    L + dC (ws.map (I rows)) ≤ p + s:=by
  obtain ⟨q,bs,hq,ht,hle⟩:=dq nc (eD rows h) X hp hs
  have hqle:=hl q bs hq ht
  omega
abbrev ay:=Nat × Nat × List Nat × Bool
def cw (u:Bool) (R:List Nat) (T:Nat) (s:ay):Prop :=
  (∃ (f:aO → aO) (X:List aE),(∀ r,bit (f r) (W s.1) = true) ∧
    (∀ a ∈ bc R,A u (X.map O) (I f (O a))) ∧
    ¬af (I f (O (W T))) ∧
    ∀ p H,Reach u (X.map O) p H → A u H (I f (O (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1,v ∈ R
def av (u:Bool) (d:Nat) (P:List Nat) (v:Nat):Bool :=
  let m:=Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x=>Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v:Nat):Nat :=
  let m:=Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def eY (d:Nat):List Nat → Nat
  | []=>0
  | v :: l=>Nat.add (cn d v) (eY d l)
def fi (u:Bool) (P:List Nat):List (Nat × Nat × Nat) → List Nat
  | []=>P
  | c :: cs=>fi u (bif eC u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def eO (d:Nat) (vs:List Nat):List Nat:=vs.map fun v=>Nat.land (xN v) d
abbrev RF (f:aO → aO) (v:Nat):an aO:=I f (O (W v))
def PS (u:Bool) (f:aO → aO) (H:List (an aO)) (P:List Nat):Prop := ∀ v ∈ P,A u H (RF f v)
theorem cu (f:aO → aO) (v:Nat) (r:aO):RF f v r = v.testBit (f r).val:=ao _ _
theorem dF {f:aO → aO} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (v:Nat):RF f (Nat.land v d) = RF f v:=by
  funext r;have h:=dom r;rw [ao] at h;rw [cu,cu]
  have:(Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val):=Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem eE {f:aO → aO}:RF f 0 = fun _=>false:=by funext r;rw [cu];exact Nat.zero_testBit _
theorem g1 {f:aO → aO} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true):RF f d = fun _=>true:=by funext r;exact dom r
theorem fC {f:aO → aO} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (m:Nat):RF f (Nat.xor d m) = eJ (RF f m):=by
  funext r;have h:=dom r;rw [ao] at h;change RF f (Nat.xor d m) r = !(RF f m r);rw [cu,cu]
  have:(Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)):=Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem gq {f:aO → aO} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (v:Nat):cn d v ≤ bK (RF f v):=by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c:af (RF f v):=by
      rw [← dF dom v];rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,eE];exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,g1 dom];exact ⟨true,rfl⟩
    simp only [bK,c,↓reduceIte];exact Nat.le_refl 1
theorem jG {u} {f:aO → aO} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {H P v} (hP:PS u f H P)
    (h:av u d P v = true):A u H (RF f v):=by
  simp only [av,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true] at h
  rw [← dF dom v]
  rcases h with (h | h) | ⟨x,hx,h | ⟨hu,h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h,eE];exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,g1 dom];exact Or.inr (Or.inl ⟨true,rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h];exact hP x hx
  · have e:=hP x hx;rw [Nat.eq_of_beq_eq_true h,fC dom] at e
    have e' := bw hu e;rwa [cf] at e'
theorem gY {u} {f:aO → aO} {X H p P} (o a b:Nat) (ho:eC u o = true) (hr:Reach u X p H) (hP:PS u f H P)
    (ha:A u H (RF f a)) (hb:A u H (RF f b)) :
    ∃ ak,Reach u X (p + 1) ak ∧ PS u f ak P ∧ A u ak (RF f (nb o a b)) ∧ ∀ v,A u H v → A u ak v:=by
  obtain ⟨e,he,heq⟩:=go u o ho
  have hn:RF f (nb o a b) = di e (RF f a) (RF f b):=by unfold RF;rw [gl,heq,fR,cN]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩:=dI (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv=>bj _ (hP v hv),?_,fun v hv=>bj _ hv⟩
  rw [hn,e1];exact Or.inl (List.mem_cons_self ..)
theorem fF {u} {f:aO → aO} {H P} (hP:PS u f H P) (i:Nat):A u H (RF f (P.getD i 0)):=by
  rw [List.getD_eq_getElem?_getD]
  cases h:P[i]? with
  | none=>exact Or.inr (Or.inl ⟨false,eE⟩)
  | some a=>exact hP a (List.mem_of_getElem? h)
theorem gd {u} {f:aO → aO} {X} (cs:List (Nat × Nat × Nat)) {H p P} (hr:Reach u X p H)
    (hP:PS u f H P) : ∃ ak,Reach u X (p + cs.length) ak ∧ PS u f ak (fi u P cs):=by
  induction cs generalizing H p P with
  | nil=>exact ⟨H,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ ak,Reach u X (p + 1) ak ∧ PS u f ak (bif eC u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P):=by
      cases ho:eC u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv=>bj _ (hP v hv)⟩
      · obtain ⟨ak,h1,h2,h3,_⟩:=gY c.1 _ _ ho hr hP (fF hP c.2.1) (fF hP c.2.2)
        refine ⟨ak,h1,fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv];exact h3
    obtain ⟨ak,h1,this⟩:=big
    obtain ⟨out,o1,o2⟩:=ih h1 this
    exact ⟨out,by rw [List.length_cons,show p + (cs.length + 1) = p + 1 + cs.length by omega];exact o1,o2⟩
abbrev bP:=Nat × Nat × Nat × List Nat
def cA (u:Bool) (d v:Nat):Nat :=
  let nv:=Nat.xor d v
  if u && Nat.blt nv v then nv else v
def avD (u:Bool) (d:Nat) (P:List Nat) (m:Nat):Bool :=
  P.contains (cA u d m)
def cm (u:Bool) (d:Nat) (P:List Nat):List Nat → Nat → Option Nat
  | [],acc=>some acc
  | v :: vs,acc =>
    let m:=Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then cm u d P vs (Nat.add acc 1)
    else if avD u d P m then cm u d P vs acc
    else none
def dr (d:Nat) (ka:Bool) (a:Nat):Nat:=bif ka then cn d a else 0
def ek (u:Bool) (k:Nat) (ac:List Nat) (a b z:Nat) (ka kb:Bool) (c:bP):Bool :=
  match cm u c.1 c.2.2.2 ac 0 with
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
theorem cP {u} {f:aO → aO} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {H P} (hP:PS u f H P) {v}
    (h:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    A u H (RF f v):=by
  have hp:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) = true ∨
      avD u d P (Nat.land v d) = true:=by
    simpa only [Bool.or_eq_true] using h
  rcases hp with hc | ha
  · exact jG dom hP (by unfold av;dsimp only;rw [hc,Bool.true_or])
  · have hm:cA u d (Nat.land v d) ∈ P:=by
      simpa only [avD,List.contains_eq_mem,decide_eq_true_eq] using ha
    have got:=hP _ hm
    rw [← dF dom v]
    unfold cA at got
    dsimp only at got
    split at got
    · rename_i hn
      rw [fC dom] at got
      simp only [Bool.and_eq_true] at hn
      have out:=bw hn.1 got
      rwa [cf] at out
    · exact got
theorem cQ {u} {f:aO → aO} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {H P} (hP:PS u f H P) :
    ∀ (l:List Nat) (acc s0:Nat),cm u d P l acc = some s0 →
      (∀ v ∈ l,A u H (RF f v)) ∧ acc + eY d l = s0
  | [],acc,s0,h=>by
    simp only [cm,Option.some.injEq] at h
    exact ⟨fun _ hv=>(by cases hv),by rw [eY,Nat.add_zero];exact h⟩
  | v :: vs,acc,s0,h=>by
    unfold cm at h;dsimp only at h
    cases hc:Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc,Bool.false_eq_true,↓reduceIte] at h
      cases ha:avD u d P (Nat.land v d)
      · simp only [ha,Bool.false_eq_true,↓reduceIte] at h;cases h
      · simp only [ha,↓reduceIte] at h
        obtain ⟨ih1,ih2⟩:=cQ dom hP vs acc s0 h
        refine ⟨fun x hx => ?_,?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact cP dom hP (by rw [ha,Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (eY d vs)) = s0
          rw [hc];simp only [Bool.cond_false,Nat.add_eq,Nat.zero_add];exact ih2
    · simp only [hc,↓reduceIte] at h
      obtain ⟨ih1,ih2⟩:=cQ dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_,?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact cP dom hP (by rw [hc,Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (eY d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true,Nat.add_eq] at ih2 ⊢
        omega
theorem iv {f:aO → aO} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (l:List Nat) :
    eY d l ≤ dC (l.map (RF f)):=by
  induction l with
  | nil=>exact Nat.le_refl 0
  | cons v l ih=>rw [List.map_cons,ch];exact Nat.add_le_add (gq dom v) ih
theorem d1 {f:aO → aO} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (ka:Bool) (a:Nat) (l:List (an aO)) :
    dr d ka a + dC l ≤ dC (aC ka (RF f a) l):=by
  cases ka
  · simp only [dr,aC,Bool.cond_false,Bool.false_eq_true,ite_false,Nat.zero_add,Nat.le_refl]
  · exact Nat.add_le_add_right (gq dom a) _
theorem fH (f:aO → aO) (ac:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((bC ac a b z ka kb).map O).map (I f) =
      RF f z :: aC ka (RF f a) (aC kb (RF f b) (ac.map (RF f))):=by
  cases ka <;> cases kb <;> simp only [bC,aC,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.map_map,Function.comp_def,RF]
def g3 (u:Bool) (_R:List Nat) (T:Nat) (c:bP):Prop :=
  ∃ (f:aO → aO) (X:List aE) (H:List (an aO)),(∀ r,bit (f r) (W c.1) = true) ∧
    ¬af (I f (O (W T))) ∧ Reach u (X.map O) c.2.2.1 H ∧ PS u f H c.2.2.2 ∧
    ∀ p H,Reach u (X.map O) p H → A u H (I f (O (W T))) → c.2.1 ≤ p
theorem fX {u R T c k ac a b o ka kb} (hc:g3 u R T c) (ho:eC u o = true)
    (nd:(bC ac a b (nb o a b) ka kb).Nodup)
    (h:ek u k ac a b (nb o a b) ka kb c = true) :
    ad u (W T) k (bC ac a b (nb o a b) ka kb).toFinset:=by
  obtain ⟨f,X,H,dom,nc,hr,hP,lo⟩:=hc
  unfold ek at h
  cases hr0:cm u c.1 c.2.2.2 ac 0 with
  | none=>rw [hr0] at h;exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h;dsimp only at h
    obtain ⟨h1,hs0⟩:=cQ dom hP ac 0 s0 hr0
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
        (eY c.1 ac + cn c.1 (nb o a b)) + (dr c.1 ka a + dr c.1 kb b):=by
      have e1:(bif cz then 1 else 0) = cn c.1 (nb o a b):=rfl
      have e2:(bif ka && ca then 1 else 0) = dr c.1 ka a:=by cases ka <;> rfl
      have e3:(bif kb && cb then 1 else 0) = dr c.1 kb b:=by cases kb <;> rfl
      rw [← hs0,e1,e2,e3];omega
    have key : ∃ q bank',Reach u (X.map O) q bank' ∧ PS u f bank' c.2.2.2 ∧ A u bank' (RF f (nb o a b)) ∧
        (∀ v,A u H v → A u bank' v) ∧
        k + q < c.2.1 + ((eY c.1 ac + cn c.1 (nb o a b)) + (dr c.1 ka a + dr c.1 kb b)):=by
      cases hz:cz || avD u c.1 c.2.2.2 mz
      · simp only [hz,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,Nat.blt_eq] at h
        obtain ⟨⟨ha',hb'⟩,hlt⟩:=h
        obtain ⟨ak,n1,n2,n3,n4⟩:=gY o a b ho hr hP (cP dom hP ha') (cP dom hP hb')
        refine ⟨_,ak,n1,n2,n3,n4,?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz,↓reduceIte,Nat.blt_eq] at h
        refine ⟨_,H,hr,hP,cP dom hP hz,fun _ h=>h,?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q,bank',r1,r2,r3,hadv,r4⟩:=key
    intro k' hk run
    have supp:dS u bank' (((bC ac a b (nb o a b) ka kb).map O).map (I f)):=by
      rw [fH]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ aC kb (RF f b) (ac.map (RF f)),A u bank' v:=by
        intro v hv
        cases kb
        · obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv;exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact cP dom r2 (hkb rfl)
          · obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv;exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact cP dom r2 (hka rfl)
        · exact kb' v hv
    have cT:=dD f (eP run _ nd rfl) nc r1 supp lo
    rw [fH,ch] at cT
    have m1:=d1 dom ka a (aC kb (RF f b) (ac.map (RF f)))
    have m2:=d1 dom kb b (ac.map (RF f))
    have m3:=iv dom ac
    have m4:=gq dom (nb o a b)
    omega
def bd (u:Bool) (Z:List ay) (c:Nat × List (Nat × Nat × Nat)):bP :=
  let s:=Z.getD c.1 (0,0,[],false)
  (s.1,s.2.1,c.2.length,(fi u (eO s.1 s.2.2.1) c.2).map (cA u s.1))
theorem el {u d} {f:aO → aO} {H P} (dom : ∀ r,bit (f r) (W d) = true)
    (hP:PS u f H P):PS u f H (P.map (cA u d)):=by
  intro v hv
  obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv
  unfold cA
  dsimp only
  split
  · rename_i hn
    rw [fC dom]
    simp only [Bool.and_eq_true] at hn
    exact bw hn.1 (hP x hx)
  · exact hP x hx
theorem aF {u R T} {Z:List ay} {C:List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z,cw u R T s)
    (hC:C.all (fun c=>Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (bd u Z),g3 u R T c:=by
  intro c hc
  obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hc
  have hi:q.1 < Z.length:=by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm:Z.getD q.1 (0,0,[],false) ∈ Z:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi];exact List.getElem_mem hi
  obtain ⟨⟨f,X,dom,base,nc,lo⟩,hv⟩:=hZ _ hm
  have ps:PS u f (X.map O) (eO (Z.getD q.1 (0,0,[],false)).1 (Z.getD q.1 (0,0,[],false)).2.2.1):=by
    intro v hv'
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hv'
    rw [dF dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨H,b1,b2⟩:=gd q.2 (Reach.start (u:=u) (X:=X.map O)) ps
  exact ⟨f,X,H,dom,nc,by simpa only [bd,Nat.zero_add] using b1,
    by simpa only [bd] using el dom b2,lo⟩
def bt (f:aO → aO) (a:aE):=bJ fun r=>bit (f r) a
theorem aV (f:aO → aO) (a:aE) (r:aO):bit r (bt f a) = bit (f r) a:=bh _ _
theorem fA (f:aO → aO) (d:Nat) (a b:aE):bt f (bx d a b) = bx d (bt f a) (bt f b):=by
  apply aU;intro r;simp only [aV,bU]
theorem fB (f:aO → aO) (onto:Function.Surjective f):Function.Injective (bt f):=by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩:=onto ⟨j,hj⟩
  have he:=congrArg (bit r) h
  change bit ⟨j,hj⟩ a = bit ⟨j,hj⟩ b
  rw [aV,aV,hr] at he
  exact he
theorem dn (f:aO → aO):bt f zero = zero ∧ bt f de = de:=by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (aV f zero ⟨j,hj⟩).trans ((aW _).trans (aW ⟨j,hj⟩).symm)
  · exact (aV f de ⟨j,hj⟩).trans ((bn _).trans (bn ⟨j,hj⟩).symm)
theorem eQ {u T k S} (h:Live u T k S) (f:aO → aO) (onto:Function.Surjective f) :
    Live u (bt f T) k (S.image (bt f)):=by
  have inj:=fB f onto
  obtain ⟨fz,fo⟩:=dn f
  have pp (v) (p:aD v):aD (bt f v) :=
    ⟨fun e=>p.1 (inj (e.trans fz.symm)),fun e=>p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp=>simp only [Finset.image_singleton];exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh:bt f (bx d a b) ∉ (insert a (insert b U)).image (bt f):=by
      intro hm;obtain ⟨v,hv,eq⟩:=Finset.mem_image.mp hm;exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,fA] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh=>hab (inj hh)) fresh ih
def g6:Nat → Nat
  | 0=>2459565876494606882 | 1=>868082074056920076 | 2=>67555025218437360
  | 3=>280375465148160 | _=>4294901760
def g7:Nat → Nat
  | 0=>4919131752989213764 | 1=>3472328296227680304 | 2=>1080880403494997760
  | 3=>71776119077928960 | _=>281470681743360
def jH:Nat → Nat
  | 0=>11068046444225730969 | 1=>14106333703424951235 | 2=>17298308644996116495
  | 3=>18374687579166474495 | _=>18446462598732906495
def dd:Nat → Nat | 0=>1 | 1=>2 | 2=>4 | 3=>8 | _=>16
def cj (i v:Nat):Nat :=
  Nat.lor (Nat.lor (Nat.land v (jH i)) (Nat.land v (g6 i) <<< dd i)) (Nat.land v (g7 i) >>> dd i)
def fT (i:Nat) (r:aO):aO :=
  if (g6 i).testBit r.val then Fin.ofNat 64 (r.val + dd i) else
    if (g7 i).testBit r.val then Fin.ofNat 64 (r.val - dd i) else r
def ee (i:Nat) (r:aO):Prop :=
  ((jH i).testBit r.val = true ∧ (fT i r).val = r.val ∧ (decide (dd i ≤ r.val) && (g6 i).testBit (r.val - dd i)) = false ∧ (g7 i).testBit (dd i + r.val) = false) ∨
  ((jH i).testBit r.val = false ∧ dd i ≤ r.val ∧ (fT i r).val = r.val - dd i ∧ (g6 i).testBit (r.val - dd i) = true ∧ (g7 i).testBit (dd i + r.val) = false) ∨
  ((jH i).testBit r.val = false ∧ (fT i r).val = dd i + r.val ∧ (decide (dd i ≤ r.val) && (g6 i).testBit (r.val - dd i)) = false ∧ (g7 i).testBit (dd i + r.val) = true)
theorem cR : ∀ (i:Fin 5) (r:aO),ee i.val r ∧ fT i.val (fT i.val r) = r:=by
  unfold ee;decide +kernel
theorem dG (i:Nat) (hi:i < 5) (v:Nat):W (cj i v) = bt (fT i) (W v):=by
  apply aU;intro r;rw [ao,aV,ao]
  have e:(cj i v).testBit r.val = (((v.testBit r.val && (jH i).testBit r.val) ||
      (decide (dd i ≤ r.val) && (v.testBit (r.val - dd i) && (g6 i).testBit (r.val - dd i)))) ||
      (v.testBit (dd i + r.val) && (g7 i).testBit (dd i + r.val))):=by
    have s1:((Nat.land v (g6 i) <<< dd i).testBit r.val) =
        (decide (dd i ≤ r.val) && (Nat.land v (g6 i)).testBit (r.val - dd i)):=by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (g6 i))
    have s2:((Nat.land v (g7 i) >>> dd i).testBit r.val) =
        (Nat.land v (g7 i)).testBit (dd i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (g7 i))
    unfold cj;rw [bA,bA,s1,s2,au,au,au]
  rw [e]
  rcases (cR ⟨i,hi⟩ r).1 with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩
  · change (fT i r).val = r.val at h2;rw [h2];simp only [] at h1 h3 h4;rw [h1,h4]
    cases hd:decide (dd i ≤ r.val) <;> simp only [hd,Bool.false_and,Bool.true_and] at h3 ⊢
    · simp only [Bool.and_true,Bool.and_false,Bool.or_false]
    · rw [h3];simp only [Bool.and_false,Bool.or_false,Bool.and_true]
  · change (fT i r).val = r.val - dd i at h3;rw [h3];simp only [] at h1 h2 h4 h5;rw [h1,h4,h5,decide_eq_true h2]
    simp only [Bool.and_false,Bool.and_true,Bool.true_and,Bool.false_or,Bool.or_false]
  · change (fT i r).val = dd i + r.val at h2;rw [h2];simp only [] at h1 h3 h4;rw [h1,h4]
    cases hd:decide (dd i ≤ r.val) <;> simp only [hd,Bool.false_and,Bool.true_and] at h3 ⊢
    · simp only [Bool.and_false,Bool.false_or,Bool.and_true]
    · rw [h3];simp only [Bool.and_false,Bool.false_or,Bool.and_true]
def bF (l:List Nat) (v:Nat):Nat:=l.foldl (fun v i=>cj i v) v
theorem d8 : ∀ (l:List Nat) (_hl : ∀ i ∈ l,i < 5) {a b:Nat},W (bF l a) = W (bF l b) → W a = W b
  | [],_,_,_,h=>h
  | i :: l,hl,a,b,h=>by
    have hi:i < 5:=hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
    have e:W (cj i a) = W (cj i b):=d8 l hl' h
    rw [dG i hi a,dG i hi b] at e
    apply aU;intro r
    have e' := congrArg (bit (fT i r)) e
    rw [aV,aV,(cR ⟨i,hi⟩ r).2] at e'
    exact e'
def eZ (T:Nat) (l:List Nat):Bool:=l.all (fun i=>Nat.blt i 5) && Nat.beq (bF l T) T
theorem fv {u T k} (l:List Nat) (hT:eZ T l = true) (s:List Nat)
    (h:ad u (W T) k ((s.map (bF l)).map W).toFinset):ad u (W T) k (s.map W).toFinset:=by
  simp only [eZ,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hT
  have hp : ∀ (l:List Nat) (hl : ∀ i ∈ l,i < 5) (T:Nat) (s:List Nat)
      (h:ad u (W (bF l T)) k ((s.map (bF l)).map W).toFinset),
      ad u (W T) k (s.map W).toFinset:=by
    intro l
    induction l with
    | nil=>intro _ _ s hs;rw [show (s.map (bF [])) = s from List.map_id s] at hs;exact hs
    | cons i l ih =>
      intro hl T s h
      have hi:i < 5:=hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
      have hs' : ad u (W (cj i T)) k ((s.map (cj i)).map W).toFinset:=by
        apply ih hl' (cj i T) (s.map (cj i))
        have e1:(s.map (cj i)).map (bF l) = s.map (bF (i :: l)):=by rw [List.map_map];rfl
        have e2:bF l (cj i T) = bF (i :: l) T:=rfl
        rw [e1,e2];exact h
      intro k' hk run
      have onto:Function.Surjective (fT i):=fun r=>⟨fT i r,(cR ⟨i,hi⟩ r).2⟩
      have r2:=eQ run (fT i) onto
      rw [← dG i hi T] at r2
      apply hs' k' hk
      have e:((s.map (cj i)).map W).toFinset = (s.map W).toFinset.image (bt (fT i)):=by
        ext v;simp only [List.mem_toFinset,List.mem_map,Finset.mem_image,exists_exists_and_eq_and,dG i hi]
      rw [e];exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2];exact h
abbrev k6:=Nat × Nat × Nat × Nat × Nat × Nat
abbrev gk:=Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def bD (q:k6):gk :=
  let ep0:=Nat.pow 2 q.1
  let en0:=Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1),ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0,Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0,Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def jI (T:Nat) (q:k6):Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  eG T q.1 && eG T q.2.2.2.1 && eG T q.2.2.2.2.2 &&
  !(eG T q.2.1) && !(eG T q.2.2.1) && !(eG T q.2.2.2.2.1)
theorem cG (x y:Nat) (h:x &&& y = 0):x + y = x ^^^ y:=by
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
theorem dH (a b:Nat):b - (a &&& b) = (a &&& b) ^^^ b:=by
  have h0:(a &&& b) &&& ((a &&& b) ^^^ b) = 0:=by
    apply Nat.eq_of_testBit_eq;intro i
    simp only [Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1:(a &&& b) ^^^ ((a &&& b) ^^^ b) = b:=by
    apply Nat.eq_of_testBit_eq;intro i
    simp only [Nat.testBit_xor,Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd:=cG (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
theorem bX {a b K:Nat} (ha:a < 2 ^ K):Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem bG (a b i:Nat):(Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)):=by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he:=dH b a
  rw [he,Nat.testBit_xor,Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem dx {K v:Nat}:Nat.sub (2 ^ K - 1) v < 2 ^ K:=by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos:0 < 2 ^ K:=Nat.two_pow_pos K
  omega
theorem eh {K v:Nat} (hv:v < 2 ^ K):Nat.land (2 ^ K - 1) v = v:=by
  apply Nat.eq_of_testBit_eq;intro i
  rw [au,Nat.testBit_two_pow_sub_one]
  by_cases hi:i < K
  · simp only [hi,decide_true,Bool.true_and]
  · have hv0:v.testBit i = false:=Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi,hv0,decide_false,Bool.false_and]
theorem dy {K v:Nat} (hv:v < 2 ^ K) {i:Nat} (hi:i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i):=by
  conv_lhs=>rw [← eh hv]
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
def aR (N:Nat):Nat → Nat
  | 0=>0
  | m + 1=>Nat.add 1 (Nat.mul (aR N m) (Nat.pow 2 N))
theorem c7 (N:Nat) : ∀ (m x:Nat),x < 2 ^ N → Nat.mul x (aR N m) < 2 ^ (m * N)
  | 0,x,_=>by simp only [aR,Nat.zero_mul,Nat.pow_zero];exact Nat.zero_lt_one
  | m + 1,x,hx=>by
    have ih:=c7 N m x hx
    change x * (1 + aR N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm x (aR N m),Nat.succ_mul,Nat.pow_add,Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1:x * aR N m + 1 ≤ 2 ^ (m * N):=ih
    calc x + aR N m * x * 2 ^ N < 2 ^ N + aR N m * x * 2 ^ N:=Nat.add_lt_add_right hx _
      _ = aR N m * x * 2 ^ N + 2 ^ N:=Nat.add_comm _ _
      _ = (x * aR N m + 1) * 2 ^ N:=by rw [Nat.mul_comm (aR N m) x,Nat.add_mul,Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N:=Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N):=Nat.mul_comm _ _
theorem c8 (N:Nat) : ∀ (m x:Nat),x < 2 ^ N → ∀ i j,i < m → j < N →
    (Nat.mul x (aR N m)).testBit (i * N + j) = x.testBit j
  | 0,_,_,i,_,hi,_=>by omega
  | m + 1,x,hx,i,j,hi,hj=>by
    have e:Nat.mul x (aR N (m + 1)) = 2 ^ N * Nat.mul x (aR N m) + x:=by
      change x * (1 + aR N m * 2 ^ N) = _
      rw [Nat.mul_add,Nat.mul_one,Nat.add_comm x,← Nat.mul_assoc,Nat.mul_comm x (aR N m)]
      rw [Nat.mul_comm (aR N m) x,Nat.mul_comm (x * aR N m) (2 ^ N)]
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
      exact c8 N m x hx i' j (by omega) hj
def bq (bT aY:Nat) (w:Nat):List Nat → Nat
  | []=>0
  | m :: ms=>Nat.lor (bif eH w m then bT else 0) (Nat.mul (bq bT aY w ms) aY)
theorem eU (N w:Nat) : ∀ P:List Nat,
    bq (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | []=>by simp only [List.map_nil,bq,List.length_nil,Nat.zero_mul,Nat.pow_zero,Nat.lt_one_iff]
  | p :: ps=>by
    have ih:=eU N w ps
    simp only [List.map_cons,bq,List.length_cons,Nat.succ_mul,bY]
    apply Nat.or_lt_two_pow
    · have h1:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N:=by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N;exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change bq (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem eV (N w:Nat) : ∀ (P:List Nat) i j (hi:i < P.length) (_hj:j < N),
    (bq (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [],_,_,hi,_=>by simp only [List.length_nil,Nat.not_lt_zero] at hi
  | p :: ps,i,j,hi,hj=>by
    simp only [List.map_cons,bq,bA,bY]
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
      have gu:i' * N + N + j - N = i' * N + j:=by omega
      rw [gu]
      exact eV N w ps i' j (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hi;exact hi) hj
def ap (w:Nat):List Nat → Nat
  | []=>0
  | m :: ms=>Nat.lor (bif eH w m then 1 else 0) (Nat.mul (ap w ms) 2)
theorem cr (w:Nat) : ∀ Q:List Nat,ap w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | []=>by simp only [List.map_nil,ap,List.length_nil,Nat.pow_zero,Nat.lt_one_iff]
  | q :: qs=>by
    have ih:=cr w qs
    simp only [List.map_cons,ap,List.length_cons,Nat.pow_succ,bY]
    change ((bif w.testBit q then 1 else 0) ||| (ap w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1:(bif w.testBit q then 1 else 0) < 2 ^ 1:=by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ];exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem dw (w:Nat) : ∀ (Q:List Nat) j (hj:j < Q.length),
    (ap w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [],_,hj=>by simp only [List.length_nil,Nat.not_lt_zero] at hj
  | q :: qs,j,hj=>by
    simp only [List.map_cons,ap,bA,bY]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2:(Nat.mul (ap w (qs.map (Nat.pow 2))) 2).testBit 0 = false:=by
        change (ap w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show ap w (qs.map (Nat.pow 2)) * 2 = ap w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm,Nat.testBit_shiftLeft]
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
      change (ap w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show ap w (qs.map (Nat.pow 2)) * 2 = ap w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm,Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp,Bool.true_and,Nat.add_sub_cancel]
      exact dw w qs j' (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hj;exact hj)
theorem dL {T k:Nat} {uB:Bool} {P Q l:List Nat} {mask:Nat}
    (hP:P.all (fun p=>Nat.blt p 64 && T.testBit p) = true)
    (hQ:Q.all (fun q=>Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt:mask < 2 ^ (P.length * Q.length))
    (hne:Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi:i < P.length) (_hj:j < Q.length),∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    ad uB (W T) k (l.map W).toFinset:=by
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
  · obtain ⟨v,hv,hvp,hvq⟩:=cH run rfl (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
      (by rw [ao];exact hpi.2) (by rw [ao];exact hqj.2)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [ao] at hvp hvq
    have hwx:=hw0 x hx
    simp only [hvp,hvq,Bool.not_true,Bool.false_or] at hwx;exact Bool.noConfusion hwx
  · obtain ⟨v,hv,hne'⟩:=bI run (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
      (by rw [ao,ao,hpi.2,hqj.2];decide)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne';rw [ao,ao];exact hw0 x hx
abbrev Index (α:Type):=BinaryTree (Sum (List α) Nat)
abbrev Index.leaf (xs:List α):Index α := .node (.inl xs) .nil .nil
abbrev Index.branch (mid:Nat) (left right:Index α):Index α := .node (.inr mid) left right
def dl:Nat → Nat → List α → Index α
  | 0,_,xs=>Index.leaf xs
  | fuel + 1,n,xs =>
    if Nat.ble n 8 then Index.leaf xs else
      let mid:=Nat.div n 2
      Index.branch mid (dl fuel mid (xs.take mid)) (dl fuel (Nat.sub n mid) (xs.drop mid))
def bv (l:List α):Index α:=dl 16 l.length l
def cW:Index α → Nat → Option α
  | .nil,_=>none
  | .node (.inl xs) _ _,i=>k3 xs i
  | .node (.inr mid) l r,i=>if Nat.blt i mid then cW l i else cW r (Nat.sub i mid)
def Index.flatten:Index α → List α
  | .nil=>[]
  | .node (.inl xs) _ _=>xs
  | .node (.inr _) left right=>Index.flatten left ++ Index.flatten right
theorem cJ {eI:Index α} {i:Nat} {x:α} (h:cW eI i = some x) :
    x ∈ Index.flatten eI:=by
  induction eI generalizing i with
  | nil=>contradiction
  | node tag left right hl hr =>
    cases tag with
    | inl xs=>exact eB h
    | inr mid =>
      simp only [cW] at h
      split at h
      · exact List.mem_append_left _ (hl h)
      · exact List.mem_append_right _ (hr h)
abbrev Tabs:=List bP × List k6 × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t:Tabs):List bP:=t.1
def Tabs.kws (t:Tabs):List k6:=t.2.1
def Tabs.perms (t:Tabs):List (List Nat):=t.2.2.1
def Tabs.mts (t:Tabs):List Nat:=t.2.2.2.1
def Tabs.xts (t:Tabs):List Nat:=t.2.2.2.2
def en (u:Bool) (k n0 n1 nl:Nat) (cuts:Index bP) (_kwms:Index gk)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (ac:List Nat) (a b z:Nat) (ka kb:Bool) (i:Nat):Bool :=
  bif Nat.blt i n0 then (match cW cuts i with
    | some c=>ek u k ac a b z ka kb c
    | none=>false)
  else
    let d:=Nat.sub i n1
    match k3 perms (Nat.div d nl),cW nx (Nat.mod d nl) with
    | some l,some s =>
      let kd:=aZ ac a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w=>mem1 w s) else kd.all (fun w=>mem1 (bF l w) s))
    | _,_=>false
def aK:List (Nat × Nat × Nat × Nat) → List Nat
  | []=>[0]
  | (_,_,_,kw) :: ws=>match aK ws with | []=>[kw] | sf :: sfs=>Nat.lor kw sf :: sf :: sfs
def cU (u:Bool) (az k rlen n0 n1 nl:Nat) (cuts:Index bP) (aJ:Index gk)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (D aA:List Nat) (a b z:Nat) (ka kb:Bool) (m:Nat) (hs:List Nat):Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m az) then some hs
  else match hs with
    | h :: hs' => if en u k n0 n1 nl cuts aJ perms nx (D ++ aA) a b z ka kb h then some hs' else none
    | []=>none
def aL (u:Bool) (az k rlen n0 n1 nl:Nat) (cuts:Index bP) (aJ:Index gk)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (a b z cK dE ah kz:Nat) (D aA hs:List Nat):Option (List Nat) :=
  let m0:=Nat.lor ah kz
  match cU u az k rlen n0 n1 nl cuts aJ perms nx D aA a b z true true (Nat.lor m0 (Nat.lor cK dE)) hs with
  | none=>none
  | some hs1 =>
  match cU u az k rlen n0 n1 nl cuts aJ perms nx D aA a b z true false (Nat.lor m0 cK) hs1 with
  | none=>none
  | some hs2 =>
  match cU u az k rlen n0 n1 nl cuts aJ perms nx D aA a b z false true (Nat.lor m0 dE) hs2 with
  | none=>none
  | some hs3 =>
  cU u az k rlen n0 n1 nl cuts aJ perms nx D aA a b z false false m0 hs3
def bE (u:Bool) (az k rlen n0 n1 nl:Nat) (cuts:Index bP) (aJ:Index gk)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (a ua va cK b ub vb dE ah:Nat) (D aA hs:List Nat):Option (List Nat) :=
  bif u then
    let z0:=Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 bz || mem1 z0 s then some hs
      else aL true az k rlen n0 n1 nl cuts aJ perms nx a b z0 cK dE ah (Nat.xor (Nat.land ua ub) (Nat.land va vb)) D aA hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 bz || mem1 z1 s then some hs1
      else aL true az k rlen n0 n1 nl cuts aJ perms nx a b z1 cK dE ah (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) D aA hs1) with
    | none=>none
    | some hs2 =>
    let z2:=Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 bz || mem1 z2 s then some hs2
      else aL true az k rlen n0 n1 nl cuts aJ perms nx a b z2 cK dE ah (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) D aA hs2) with
    | none=>none
    | some hs3 =>
    let z3:=Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 bz || mem1 z3 s then some hs3
    else aL true az k rlen n0 n1 nl cuts aJ perms nx a b z3 cK dE ah (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) D aA hs3
  else
    let z0:=Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 bz || mem1 z0 s then some hs
      else aL false az k rlen n0 n1 nl cuts aJ perms nx a b z0 cK dE ah (Nat.land (Nat.land ua ub) (Nat.lor va vb)) D aA hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 bz || mem1 z1 s then some hs1
    else aL false az k rlen n0 n1 nl cuts aJ perms nx a b z1 cK dE ah (Nat.land (Nat.lor ua ub) (Nat.land va vb)) D aA hs1
def fe (u:Bool) (az k rlen n0 n1 nl:Nat) (cuts:Index bP) (aJ:Index gk)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (a ua va cK:Nat) (D:List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (b,ub,vb,dE) :: bs,_ :: aA,_ :: sfs,aM,hs =>
    let it:=match sfs with | x :: _=>x | []=>0
    let ah:=Nat.lor aM it
    match bE u az k rlen n0 n1 nl cuts aJ perms nx s a ua va cK b ub vb dE ah D aA hs with
    | none=>none
    | some hs' => fe u az k rlen n0 n1 nl cuts aJ perms nx s a ua va cK (b :: D) bs aA sfs (Nat.lor aM dE) hs'
  | _,_,_,_,hs=>some hs
def f9 (u:Bool) (az k rlen n0 n1 nl:Nat) (cuts:Index bP) (aJ:Index gk)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (D:List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (a,ua,va,cK) :: as,_ :: asWs,_ :: sfs,aM,hs =>
    match fe u az k rlen n0 n1 nl cuts aJ perms nx s a ua va cK D as asWs sfs aM hs with
    | none=>none
    | some hs' => f9 u az k rlen n0 n1 nl cuts aJ perms nx s (a :: D) as asWs sfs (Nat.lor aM cK) hs'
  | _,_,_,_,hs=>some hs
def jK (u:Bool) (bT aY co az:Nat) (PM QM:List Nat) (w:Nat):Nat × Nat × Nat × Nat :=
  let uw:=bq bT aY w PM
  let vw:=Nat.mul (ap w QM) co
  let vw' := bif u then vw else Nat.sub az vw
  (w,uw,vw',bif u then Nat.xor uw vw' else Nat.land uw vw')
def iu (u:Bool) (T:Nat) (k n0 n1 nl bT aY co az:Nat) (PM QM:List Nat)
    (cuts:Index bP) (aJ:Index gk)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s hs:List Nat):Option (List Nat) :=
  if !(i9 s && !(mem1 T s)) then none
  else
    let cO:=s.map (jK u bT aY co az PM QM)
    f9 u az k (s.length - 2) n0 n1 nl cuts aJ perms nx s [] cO s (aK cO) 0 hs
def cg (u:Bool) (T k n0 n1 nl bT aY co az:Nat) (PM QM:List Nat)
    (cuts:Index bP) (aJ:Index gk) (perms:List (List Nat)) (nx:Index (List Nat)) :
    List (List Nat) → List Nat → Bool
  | [],_=>true
  | s :: ss,hs =>
    match iu u T k n0 n1 nl bT aY co az PM QM cuts aJ perms nx s hs with
    | none=>false
    | some hs' => cg u T k n0 n1 nl bT aY co az PM QM cuts aJ perms nx ss hs'
abbrev aT (u:Bool) (R:List Nat) (T:Nat) (t:Tabs):Prop :=
  (∀ c ∈ t.cuts,g3 u R T c) ∧ t.kws.all (jI T) = true ∧ t.perms.all (eZ T) = true ∧
  t.mts.all (fun p=>Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n=>Nat.blt n 64 && !(T.testBit n)) = true
def dT (T:Nat) (t:Tabs):Bool :=
  t.kws.all (jI T) && t.perms.all (eZ T) &&
  t.mts.all (fun p=>Nat.blt p 64 && eG T p) &&
  t.xts.all (fun n=>Nat.blt n 64 && !(eG T n))
theorem aP {u R T t} (hc : ∀ c ∈ t.cuts,g3 u R T c) (h:dT T t = true):aT u R T t:=by
  simp only [dT,fD,Bool.and_eq_true] at h
  exact ⟨hc,h.1.1.1,h.1.1.2,h.1.2,h.2⟩
theorem ff {u R T t k ak o ac a b ja jb i} {ct:Index bP} {nx:Index (List Nat)} (ht:aT u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = ak)
    (hn : ∀ s ∈ ak,ad u (W T) k (s.map W).toFinset)
    (ho4:eC u o = true) (nk:(bC ac a b (nb o a b) ja jb).Nodup)
    (_sub : ∀ x ∈ aZ ac a b (nb o a b) ja jb,x < 2 ^ 64)
    (hi:en u k t.cuts.length (t.cuts.length + t.kws.length) ak.length ct (bv (t.kws.map bD)) t.perms nx ac a b (nb o a b) ja jb i = true) :
    ad u (W T) k (bC ac a b (nb o a b) ja jb).toFinset:=by
  unfold en at hi
  dsimp only at hi
  cases h1:Nat.blt i t.cuts.length
  · rw [h1,Bool.cond_false] at hi
    cases hp1:k3 t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) ak.length) with
    | none=>rw [hp1] at hi;exact Bool.noConfusion hi
    | some l =>
      cases hn1:cW nx (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) ak.length) with
      | none=>rw [hp1,hn1] at hi;exact Bool.noConfusion hi
      | some s =>
        rw [hp1,hn1] at hi
        dsimp only at hi
        simp only [Bool.and_eq_true] at hi
        obtain ⟨dA,hall0⟩:=hi
        have hall : ∀ x ∈ aZ ac a b (nb o a b) ja jb,mem1 (bF l x) s = true:=by
          cases hel:l.isEmpty
          · rw [hel,Bool.cond_false,List.all_eq_true] at hall0;exact hall0
          · rw [hel,Bool.cond_true,List.all_eq_true] at hall0
            have hl0:l = []:=by cases l with | nil=>rfl | cons _ _=>exact False.elim (Bool.false_ne_true hel)
            subst hl0;exact hall0
        have hsym:=List.all_eq_true.mp ht.2.2.1 l (eB hp1)
        have hlt5 : ∀ j ∈ l,j < 5:=by
          simp only [eZ,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hsym;exact hsym.1
        rw [← dK]
        apply fv l hsym
        have gu:(((aZ ac a b (nb o a b) ja jb).map (bF l)).map W).toFinset ⊆ (s.map W).toFinset:=by
          intro v hv
          rw [List.mem_toFinset,List.mem_map] at hv
          obtain ⟨y,hy,rfl⟩:=hv
          rw [List.mem_map] at hy
          obtain ⟨x,hx,rfl⟩:=hy
          have hm:=hall x hx
          obtain ⟨y,hy,he⟩:=List.any_eq_true.mp hm
          rw [List.mem_toFinset]
          exact List.mem_map.mpr ⟨y,hy,by rw [Nat.eq_of_beq_eq_true he]⟩
        have ndp:(((aZ ac a b (nb o a b) ja jb).map (bF l)).map W).Nodup:=by
          have hgen : ∀ kr:List Nat,(kr.map W).Nodup → ((kr.map (bF l)).map W).Nodup:=by
            intro kr
            induction kr with
            | nil=>intro _;exact List.nodup_nil
            | cons x xs ih =>
              intro hd
              simp only [List.map_cons,List.nodup_cons,List.mem_map] at hd ⊢
              refine ⟨?_,ih hd.2⟩
              rintro ⟨_,⟨y,hy,rfl⟩,he⟩
              exact hd.1 ⟨y,hy,d8 l hlt5 he⟩
          exact hgen _ (gb nk)
        have hcard:(s.map W).toFinset.card ≤ (((aZ ac a b (nb o a b) ja jb).map (bF l)).map W).toFinset.card:=by
          rw [List.toFinset_card_of_nodup ndp,List.length_map,List.length_map,Nat.eq_of_beq_eq_true dA]
          have hle:=List.toFinset_card_le (s.map W)
          rw [List.length_map] at hle
          exact hle
        rw [Finset.eq_of_subset_of_card_le gu hcard]
        exact hn s (hnx ▸ cJ hn1)
  · rw [h1,Bool.cond_true] at hi
    cases hg:cW ct i with
    | none=>rw [hg] at hi;exact Bool.noConfusion hi
    | some q=>rw [hg] at hi;exact fX (ht.1 q (hct ▸ cJ hg)) ho4 nk hi
def cS (u:Bool) (P Q:List Nat) (x:Nat × Nat × Nat × Nat):Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi:i < P.length) (_hj:j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def ag (u:Bool) (P Q:List Nat) (mask:Nat) (l:List Nat):Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi:i < P.length) (_hj:j < Q.length),∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true
theorem dM (u:Bool) (P Q:List Nat):ag u P Q 0 [] :=
  ⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw=>by cases hw⟩
theorem aI {u P Q m1 m2 l1 l2} (h1:ag u P Q m1 l1) (h2:ag u P Q m2 l2) :
    ag u P Q (Nat.lor m1 m2) (l1 ++ l2):=by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1,fun i j hi hj w hw hm => ?_⟩
  rw [bA,Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem bo {u P Q x} (hx:cS u P Q x):ag u P Q x.2.2.2 [x.1]:=by
  refine ⟨hx.2.2.1,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw;subst hw
  have htb:=(hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu:u <;> simp only [hu,Bool.false_eq_true,ite_false,ite_true] at htb ⊢
  · cases hx1:x.1.testBit P[i] <;> cases hx2:x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb;exact htb))
  · cases hx1:x.1.testBit P[i] <;> cases hx2:x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb;exact htb))
theorem ix (u:Bool) (P Q:List Nat) {w:Nat} (hw:w < 2 ^ 64) :
    let vw:=Nat.mul (ap w (Q.map (Nat.pow 2))) (aR Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    cS u P Q (w,bq (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (bq (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (bq (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'):=by
  set M:=P.length;set N:=Q.length
  set uw:=bq (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw:=Nat.mul (ap w (Q.map (Nat.pow 2))) (aR N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw:uw < 2 ^ (M * N):=eU N w P
  have hvw:vw < 2 ^ (M * N):=c7 N M (ap w (Q.map (Nat.pow 2))) (cr w Q)
  have hall:Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1:=rfl
  have hvw' : vw' < 2 ^ (M * N):=by
    cases hu:u
    · simp only [vw',hu,Bool.cond_false,hall];exact dx
    · simp only [vw',hu,Bool.cond_true];exact hvw
  have hkw:(bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N):=by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw,hvw',hkw,hw,fun i j hi hj => ?_⟩
  have etu:=eV N w P i j hi hj
  have etv:vw.testBit (i * N + j) = w.testBit Q[j]:=by
    rw [c8 N M (ap w (Q.map (Nat.pow 2))) (cr w Q) i j hi hj,dw w Q j hj]
  have hlt_idx:i * N + j < M * N:=by
    calc i * N + j < i * N + N:=Nat.add_lt_add_left hj _
      _ = (i + 1) * N:=by rw [Nat.succ_mul]
      _ ≤ M * N:=Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])):=by
    cases hu:u
    · simp only [vw',hu,Bool.cond_false,Bool.false_eq_true,↓reduceIte]
      rw [hall,dy hvw hlt_idx,etv]
    · simp only [vw',hu,Bool.cond_true,↓reduceIte];exact etv
  refine ⟨etu,etv',?_⟩
  cases u
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_false,au,etu,etv']
    simp only [Bool.false_eq_true,↓reduceIte]
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_true,cv,etu,etv']
    simp only [↓reduceIte]
theorem ed (u:Bool) (P Q:List Nat) : ∀ (ws:List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws,cS u P Q x) →
    ag u P Q ((aK ws).headD 0) (ws.map Prod.fst)
  | [],_=>dM u P Q
  | x :: xs,hxs=>by
    have ih:=ed u P Q xs (fun y hy=>hxs y (List.mem_cons_of_mem _ hy))
    have hx:=bo (hxs x (List.mem_cons_self ..))
    unfold aK
    cases hs:aK xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz:Nat.lor x.2.2.2 0 = x.2.2.2:=Nat.eq_of_testBit_eq fun i=>by rw [bA,Nat.zero_testBit,Bool.or_false]
      rw [List.headD_cons,List.map_cons,← hlz,← List.singleton_append]
      exact aI hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons,List.singleton_append] using aI hx ih
theorem dN {u:Bool} {P Q:List Nat} {z kz:Nat}
    (hk_lt:kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi:i < P.length) (_hj:j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    ag u P Q kz [z]:=by
  refine ⟨hk_lt,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw;subst hw
  have eb:=hz_bit i j hi hj
  rw [hm] at eb
  cases hu:u <;> simp only [hu,ite_true,ite_false,Bool.false_eq_true] at eb ⊢
  · cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at eb;exact eb))
  · cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at eb;exact eb))
theorem eo {u:Bool} {P Q:List Nat} {z uz vz:Nat}
    (hu_lt:uz < 2 ^ (P.length * Q.length)) (hv_lt:vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi:i < P.length) (_hj:j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    ag u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z]:=by
  set K:=P.length * Q.length
  have hk_lt:(bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K:=by
    cases u
    · exact Nat.and_lt_two_pow _ dx
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw;subst hw
  obtain ⟨eu,ev⟩:=hz_bit i j hi hj
  have hlt_idx:i * Q.length + j < K:=by
    calc i * Q.length + j < i * Q.length + Q.length:=Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length:=by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length:=Nat.mul_le_mul_right Q.length hi
  cases hu:u <;> simp only [hu,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_false,ite_true] at hm ⊢
  · rw [au,dy hv_lt hlt_idx,eu,ev] at hm
    cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm;exact hm))
  · rw [cv,eu,ev] at hm
    cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm;exact hm))
theorem bg (ac:List Nat) (a b z:Nat) (ja jb:Bool) :
    ((ac ++ z :: aC ja a (aC jb b [])).map W).toFinset = (bC ac a b z ja jb).toFinset:=by
  ext v;cases ja <;> cases jb <;> simp only [bC,aC,Bool.false_eq_true,ite_true,ite_false,List.map_append,List.map_cons,List.map_nil,List.toFinset_append,List.toFinset_cons,List.toFinset_nil,Finset.mem_union,Finset.mem_insert,Finset.notMem_empty,or_false] <;> simp only [or_comm,or_left_comm,or_assoc]
theorem cV {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
    {ak:List (List Nat)} {ct:Index bP} {nx:Index (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {m:Nat} {D aA hs hs' : List Nat} {extra:List Nat}
    (ht:aT u R T0 t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = ak) (hn : ∀ sx ∈ ak,ad u (W T0) k (sx.map W).toFinset)
    (ho4:eC u o = true) (nk:(bC (D ++ aA) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ aZ (D ++ aA) a b (nb o a b) ja jb,x < 2 ^ 64)
    (rlen_eq:s.length - 2 = (D ++ aA).length) (hfit:(D ++ aA).length + (bl ja + bl jb) ≤ k)
    (hmc:ag u t.mts t.xts m ((D ++ aA) ++ extra))
    (hefin:(((D ++ aA) ++ extra).map W).toFinset = (bC (D ++ aA) a b (nb o a b) ja jb).toFinset)
    (hbr:cU u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) ak.length ct (bv (t.kws.map bD)) t.perms nx
      D aA a b (nb o a b) ja jb m hs = some hs') :
    ad u (W T0) k (bC (D ++ aA) a b (nb o a b) ja jb).toFinset:=by
  unfold cU at hbr
  cases hc:Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc,Bool.false_eq_true,↓reduceIte] at hbr
    cases hs with
    | nil=>cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi:en u k t.cuts.length (t.cuts.length + t.kws.length) ak.length ct (bv (t.kws.map bD)) t.perms nx (D ++ aA) a b (nb o a b) ja jb h
      · rw [hi] at hbr;cases hbr
      · exact ff ht hct hnx hn ho4 nk sub hi
  · simp only [Bool.or_eq_true,Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso;rw [Nat.blt_eq] at hsz;change k < s.length - 2 + (bl ja + bl jb) at hsz;rw [rlen_eq] at hsz;omega
    · rw [← hefin];exact dL ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem ei {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
    {ak:List (List Nat)} {ct:Index bP} {nx:Index (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {cK dE ah kz:Nat} {D aA hs hs' : List Nat}
    (ht:aT u R T0 t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = ak) (hn : ∀ sx ∈ ak,ad u (W T0) k (sx.map W).toFinset)
    (ndW:(s.map W).Nodup) (hlt_s : ∀ x ∈ s,x < 2 ^ 64) (ho4:aG u o)
    (hperm:(a :: b :: (D ++ aA)).Perm s)
    (hfit:(D ++ aA).length + (bl ja + bl jb) ≤ k)
    (ha_lt:a < 2 ^ 64) (hb_lt:b < 2 ^ 64)
    (hfresh:W (nb o a b) ∉ s.map W)
    (hkR:ag u t.mts t.xts ah (D ++ aA))
    (hka:ag u t.mts t.xts cK [a]) (hkb:ag u t.mts t.xts dE [b])
    (hkz:ag u t.mts t.xts kz [nb o a b])
    (hchk:aL u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) ak.length ct (bv (t.kws.map bD)) t.perms nx
      a b (nb o a b) cK dE ah kz D aA hs = some hs') :
    ad u (W T0) k (bC (D ++ aA) a b (nb o a b) ja jb).toFinset:=by
  have _:=R
  set z:=nb o a b
  have opk:eC u o = true:=by
    cases u
    · rcases ho4 with h | ⟨h,_⟩
      · simpa only [eC,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp:((a :: b :: (D ++ aA)).map W).Nodup:=(hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
  have nk:(bC (D ++ aA) a b z ja jb).Nodup:=by
    have n1:=cB jb (W b) _ ndp.2.2 ndp.2.1
    have n2:W a ∉ aC jb (W b) ((D ++ aA).map W):=by
      cases jb
      · exact ndp.1.2
      · simp only [aC,ite_true,List.mem_cons,not_or];exact ndp.1
    refine List.nodup_cons.mpr ⟨?_,cB ja _ _ n1 n2⟩
    intro hm;apply hfresh
    have sub:W z ∈ (a :: b :: (D ++ aA)).map W:=by
      rcases c6 hm with h | h
      · rw [h];exact List.mem_cons_self ..
      · rcases c6 h with h | h
        · rw [h];exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ aZ (D ++ aA) a b z ja jb,x < 2 ^ 64:=by
    intro x hx'
    rcases fh hx' with rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ | hx'
    · have la:Nat.land a b < 2 ^ 64:=Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z,nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold aL at hchk
  dsimp only at hchk
  have rlen_eq:s.length - 2 = (D ++ aA).length:=by
    have hp:=hperm.length_eq;simp only [List.length_cons] at hp;omega
  set az:=2 ^ (t.mts.length * t.xts.length) - 1
  set n0:=t.cuts.length
  set n1:=t.cuts.length + t.kws.length
  set nl:=ak.length
  set cuts:=ct
  set aJ:=bv (t.kws.map bD)
  set m0:=Nat.lor ah kz
  cases h1:cU u az k (s.length - 2) n0 n1 nl cuts aJ t.perms nx D aA a b z true true (Nat.lor m0 (Nat.lor cK dE)) hs with
  | none=>rw [h1] at hchk;cases hchk
  | some hs1 =>
    rw [h1] at hchk;dsimp only at hchk
    cases h2:cU u az k (s.length - 2) n0 n1 nl cuts aJ t.perms nx D aA a b z true false (Nat.lor m0 cK) hs1 with
    | none=>rw [h2] at hchk;cases hchk
    | some hs2 =>
      rw [h2] at hchk;dsimp only at hchk
      cases h3:cU u az k (s.length - 2) n0 n1 nl cuts aJ t.perms nx D aA a b z false true (Nat.lor m0 dE) hs2 with
      | none=>rw [h3] at hchk;cases hchk
      | some hs3 =>
        rw [h3] at hchk;dsimp only at hchk
        cases ja <;> cases jb
        · exact cV ht hct hnx hn opk nk sub rlen_eq hfit (aI hkR hkz) (bg (D ++ aA) a b z false false) hchk
        · exact cV ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aI (aI hkR hkz) hkb;rwa [List.append_assoc] at h) (bg (D ++ aA) a b z false true) h3
        · exact cV ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aI (aI hkR hkz) hka;rwa [List.append_assoc] at h) (bg (D ++ aA) a b z true false) h2
        · exact cV ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aI (aI hkR hkz) (aI hka hkb);rwa [List.append_assoc] at h) (bg (D ++ aA) a b z true true) h1
theorem eW {u:Bool} {R:List Nat} {T:Nat} {t:Tabs} {k:Nat}
    {ak:List (List Nat)} {ct:Index bP} {nx:Index (List Nat)} {s:List Nat} {a ua va cK b ub vb dE ah o:Nat} {ja jb:Bool}
    {D aA hs hs_out:List Nat}
    (ht:aT u R T t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = ak) (hn : ∀ sx ∈ ak,ad u (W T) k (sx.map W).toFinset)
    (ndW:(s.map W).Nodup) (hlt_s : ∀ x ∈ s,x < 2 ^ 64) (ho4:aG u o)
    (hperm:(a :: b :: (D ++ aA)).Perm s) (hfit:(D ++ aA).length + (bl ja + bl jb) ≤ k)
    (ha:cS u t.mts t.xts (a,ua,va,cK)) (hb:cS u t.mts t.xts (b,ub,vb,dE))
    (hkR:ag u t.mts t.xts ah (D ++ aA))
    (hfresh:W (nb o a b) ∉ s.map W) (hnot0:W (nb o a b) ≠ zero) (hnot1:W (nb o a b) ≠ de)
    (hpk:bE u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) ak.length ct (bv (t.kws.map bD)) t.perms nx
      s a ua va cK b ub vb dE ah D aA hs = some hs_out) :
    ad u (W T) k (bC (D ++ aA) a b (nb o a b) ja jb).toFinset:=by
  have chk1:=fun hs1 hs2 kz hkz hchk =>
    ei ht hct hnx hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (bo ha) (bo hb) (kz:=kz) hkz (hs:=hs1) (hs' := hs2) hchk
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
        else aL false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) ak.length ct (bv (t.kws.map bD)) t.perms nx
          a b (Nat.land a b) cK dE ah (Nat.land (Nat.land ua ub) (Nat.lor va vb)) D aA hs) with
    | none=>rw [hr0] at hpk;cases hpk
    | some hs1 =>
      rw [hr0] at hpk;dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf,_⟩
      · have ho01:o = 0 ∨ o = 1:=by omega
        rcases ho01 with rfl | rfl
        · have hns:=bi hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bz || mem1 (Nat.land a b) s) = false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
          have hkz:=dN (u:=false) (z:=nb 0 a b) (kz:=Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj=>by
            rw [au,au,bA,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [au,au];cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns:=bi hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bz || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
          have hkz:=dN (u:=false) (z:=nb 1 a b) (kz:=Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj=>by
            rw [au,bA,au,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [bA,bA];cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0:(if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bz || mem1 (Nat.land a b) s then some hs
        else aL true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) ak.length ct (bv (t.kws.map bD)) t.perms nx
          a b (Nat.land a b) cK dE ah (Nat.xor (Nat.land ua ub) (Nat.land va vb)) D aA hs) with
    | none=>rw [hr0] at hpk;cases hpk
    | some hs1 =>
      rw [hr0] at hpk;dsimp only at hpk
      cases hr1:(if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bz || mem1 (Nat.lor a b) s then some hs1
          else aL true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) ak.length ct (bv (t.kws.map bD)) t.perms nx
            a b (Nat.lor a b) cK dE ah (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) D aA hs1) with
      | none=>rw [hr1] at hpk;cases hpk
      | some hs2 =>
        rw [hr1] at hpk;dsimp only at hpk
        cases hr2:(if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) bz || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else aL true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) ak.length ct (bv (t.kws.map bD)) t.perms nx
              a b (Nat.xor a (Nat.land a b)) cK dE ah (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) D aA hs2) with
        | none=>rw [hr2] at hpk;cases hpk
        | some hs3 =>
          rw [hr2] at hpk;dsimp only at hpk
          have ho03:o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3:=by rcases ho4 with h | ⟨_,h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns:=bi hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bz || mem1 (Nat.land a b) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
            have hkz:=eo (u:=true) (z:=nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj=>by
              dsimp only;rw [Nat.testBit_and,Nat.testBit_and,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [au,au];exact ⟨rfl,rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns:=bi hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bz || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr1
            have hkz:=eo (u:=true) (z:=nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj=>by
              dsimp only;rw [Nat.testBit_or,Nat.testBit_or,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [bA,bA];exact ⟨rfl,rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns:=bi hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) bz || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr2
            have hkz:=eo (u:=true) (z:=nb 2 a b) (@bX ua ub _ ha.1) (@bX va vb _ ha.2.1) (fun i j hi hj=>by
              rw [bG,bG,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [cv,au,cv,au]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns:=bi hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) bz || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
            have hkz:=eo (u:=true) (z:=nb 3 a b) (@bX ub ua _ hb.1) (@bX vb va _ hb.2.1) (fun i j hi hj=>by
              rw [bG,bG,hb_u i j hi hj,ha_u i j hi hj,hb_v i j hi hj,ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [cv,au,cv,au]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem fG {u:Bool} {az k rlen n0 n1 nl:Nat} {cuts:Index bP} {aJ:Index gk}
    {perms:List (List Nat)} {nx:Index (List Nat)} {s:List Nat} {P Q:List Nat}
    {a ua va cK:Nat} :
    ∀ (ws:List (Nat × Nat × Nat × Nat)) (wsWs D:List Nat) (aM:Nat) (hs hs_out:List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws,cS u P Q x) → ag u P Q aM D →
    fe u az k rlen n0 n1 nl cuts aJ perms nx s a ua va cK D ws wsWs (aK ws) aM hs = some hs_out →
    ∀ w ∈ ws,∃ (pW bW:List Nat) (ah:Nat) (hs' hs_r:List Nat),
      (w.1 :: (pW ++ bW)).Perm (D ++ ws.map Prod.fst) ∧
      ag u P Q ah (pW ++ bW) ∧
      bE u az k rlen n0 n1 nl cuts aJ perms nx s a ua va cK w.1 w.2.1 w.2.2.1 w.2.2.2 ah pW bW hs' = some hs_r:=by
  intro ws
  induction ws with
  | nil=>intro _ _ _ _ _ _ _ _ _ w hw;cases hw
  | cons hd tl ih =>
    intro wsWs D aM hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil=>cases hwsWs
    | cons b0 tlWs =>
      have htlWs:tlWs = tl.map Prod.fst:=(List.cons.inj hwsWs).2
      have hhd:cS u P Q hd:=hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl,cS u P Q x:=fun x hx=>hws x (List.mem_cons_of_mem _ hx)
      have hsuf:=ed u P Q tl htl
      unfold fe at hgo
      cases hst:aK tl with
      | nil =>
        have : ∀ l:List (Nat × Nat × Nat × Nat),aK l ≠ []:=fun l=>by
          cases l with | nil=>decide | cons hd tl=>unfold aK;cases aK tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq:aK (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs:=by
          unfold aK;rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov:ag u P Q sf (tl.map Prod.fst):=by simp only [hst,List.headD_cons] at hsuf;exact hsuf
        have hkR:=aI hkP hsf_cov
        cases hpk_eq:bE u az k rlen n0 n1 nl cuts aJ perms nx s a ua va cK hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor aM sf) D tlWs hs with
        | none=>rw [hpk_eq] at hgo;cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo;dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨D,tlWs,Nat.lor aM sf,hs,hs1,?_,?_,hpk_eq⟩
            · rw [htlWs,List.map_cons];exact List.perm_middle.symm
            · rw [htlWs];exact hkR
          · have hkP' : ag u P Q (Nat.lor aM hd.2.2.2) (hd.1 :: D):=by
              have hc:=aI (bo hhd) hkP
              rwa [show Nat.lor hd.2.2.2 aM = Nat.lor aM hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : fe u az k rlen n0 n1 nl cuts aJ perms nx s a ua va cK (hd.1 :: D) tl tlWs (aK tl) (Nat.lor aM hd.2.2.2) hs1 = some hs_out:=by
              rw [hst];exact hgo
            obtain ⟨pW,bW,ah,hs',hs_r,hp',hk',hpk'⟩:=ih tlWs (hd.1 :: D) (Nat.lor aM hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW,bW,ah,hs',hs_r,hp'.trans ?_,hk',hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem g5 {u:Bool} {az k rlen n0 n1 nl:Nat} {cuts:Index bP} {aJ:Index gk}
    {perms:List (List Nat)} {nx:Index (List Nat)} {s:List Nat} {P Q:List Nat} :
    ∀ (ws:List (Nat × Nat × Nat × Nat)) (wsWs D:List Nat) (aM:Nat) (hs hs_out:List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws,cS u P Q x) → ag u P Q aM D →
    f9 u az k rlen n0 n1 nl cuts aJ perms nx s D ws wsWs (aK ws) aM hs = some hs_out →
    ∀ x ∈ ws,∀ y ∈ ws,x.1 ≠ y.1 →
      (∃ (pW bW:List Nat) (ah:Nat) (hs' hs_r:List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (D ++ ws.map Prod.fst) ∧
        ag u P Q ah (pW ++ bW) ∧
        bE u az k rlen n0 n1 nl cuts aJ perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 ah pW bW hs' = some hs_r) ∨
      (∃ (pW bW:List Nat) (ah:Nat) (hs' hs_r:List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (D ++ ws.map Prod.fst) ∧
        ag u P Q ah (pW ++ bW) ∧
        bE u az k rlen n0 n1 nl cuts aJ perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 ah pW bW hs' = some hs_r):=by
  intro ws
  induction ws with
  | nil=>intro _ _ _ _ _ _ _ _ _ x hx;cases hx
  | cons hd tl ih =>
    intro wsWs D aM hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil=>cases hwsWs
    | cons a0 tlWs =>
      have htlWs:tlWs = tl.map Prod.fst:=(List.cons.inj hwsWs).2
      have hhd:cS u P Q hd:=hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl,cS u P Q z:=fun z hz=>hws z (List.mem_cons_of_mem _ hz)
      unfold f9 at hgo
      cases hst:aK tl with
      | nil =>
        have : ∀ l:List (Nat × Nat × Nat × Nat),aK l ≠ []:=fun l=>by
          cases l with | nil=>decide | cons hd tl=>unfold aK;cases aK tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq:aK (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs:=by
          unfold aK;rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0:fe u az k rlen n0 n1 nl cuts aJ perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 D tl tlWs (sf :: sfs) aM hs with
        | none=>rw [hbk0] at hgo;cases hgo
        | some hs1 =>
          rw [hbk0] at hgo;dsimp only at hgo
          have hbk:fe u az k rlen n0 n1 nl cuts aJ perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 D tl tlWs (aK tl) aM hs = some hs1:=by
            rw [hst];exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW,bW,ah,hs',hs_r,hp',hk',hpk'⟩:=fG tl tlWs D aM hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW,bW,ah,hs',hs_r,(List.Perm.cons x.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons];exact List.perm_middle.symm
          · obtain ⟨pW,bW,ah,hs',hs_r,hp',hk',hpk'⟩:=fG tl tlWs D aM hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW,bW,ah,hs',hs_r,(List.Perm.cons y.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons];exact List.perm_middle.symm
          · have hkP' : ag u P Q (Nat.lor aM hd.2.2.2) (hd.1 :: D):=by
              have hc:=aI (bo hhd) hkP
              rwa [show Nat.lor hd.2.2.2 aM = Nat.lor aM hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : f9 u az k rlen n0 n1 nl cuts aJ perms nx s (hd.1 :: D) tl tlWs (aK tl) (Nat.lor aM hd.2.2.2) hs1 = some hs_out:=by rw [hst];exact hgo
            have res:=ih tlWs (hd.1 :: D) (Nat.lor aM hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm:((hd.1 :: D) ++ tl.map Prod.fst).Perm (D ++ (hd :: tl).map Prod.fst):=by
              rw [List.map_cons];exact List.perm_middle.symm
            rcases res with ⟨pW,bW,ah,hs',hs_r,hp',hk',hpk'⟩ | ⟨pW,bW,ah,hs',hs_r,hp',hk',hpk'⟩
            · exact Or.inl ⟨pW,bW,ah,hs',hs_r,hp'.trans hm,hk',hpk'⟩
            · exact Or.inr ⟨pW,bW,ah,hs',hs_r,hp'.trans hm,hk',hpk'⟩
theorem jE {u R T E t k ak s hs hs_out} {ct:Index bP} {nx:Index (List Nat)} (hB:bk T R E = true) (ht:aT u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = ak)
    (hn : ∀ sx ∈ ak,ad u (W T) k (sx.map W).toFinset)
    (h:iu u T k t.cuts.length (t.cuts.length + t.kws.length) ak.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aR t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (bv (t.kws.map bD)) t.perms nx s hs = some hs_out) :
    ad u (W T) (k + 1) (s.map W).toFinset:=by
  have b:=bN hB
  unfold iu at h
  dsimp only at h
  cases hpre:i9 s && !(mem1 T s)
  · simp only [hpre,Bool.not_false,↓reduceIte] at h;cases h
  · simp only [hpre,Bool.not_true,Bool.false_eq_true,↓reduceIte] at h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at hpre
    obtain ⟨ha,hT⟩:=hpre
    obtain ⟨nd,ndW⟩:=fW ha
    have lt:=(gm ha).2
    have hTm:W T ∉ s.map W:=by
      intro hm;obtain ⟨x,hx,e⟩:=List.mem_map.mp hm
      have:=iz (lt x hx) b.1 e;subst this
      have:mem1 x s = true:=List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
      rw [hT] at this;exact Bool.noConfusion this
    let cO:=s.map (jK u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (aR t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst:cO.map Prod.fst = s:=by
      rw [List.map_map];exact (List.map_congr_left fun _ _=>rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ cO,cS u t.mts t.xts x:=by
      intro x hx
      obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hx
      exact ix u t.mts t.xts (lt w hw)
    apply fY ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop dA
    obtain ⟨a,ham,rfl⟩:=List.mem_map.mp ha'
    obtain ⟨c,hcm,rfl⟩:=List.mem_map.mp hb'
    have hac:a ≠ c:=fun h=>hab (by rw [h])
    have ha_ex : ∃ xa ∈ cO,xa.1 = a:=by
      rw [← hfst] at ham
      obtain ⟨xa,hxa,e⟩:=List.mem_map.mp ham
      exact ⟨xa,hxa,e⟩
    have hc_ex : ∃ xc ∈ cO,xc.1 = c:=by
      rw [← hfst] at hcm
      obtain ⟨xc,hxc,e⟩:=List.mem_map.mp hcm
      exact ⟨xc,hxc,e⟩
    obtain ⟨xa,hxa,exa⟩:=ha_ex
    obtain ⟨xc,hxc,exc⟩:=hc_ex
    have hne_xc:xa.1 ≠ xc.1:=by rw [exa,exc];exact hac
    have allM_eq:Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1:=rfl
    have hgo' : f9 u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) ak.length ct (bv (t.kws.map bD)) t.perms nx
        s [] cO s (aK cO) 0 hs = some hs_out:=by rw [← allM_eq];exact h
    have hpairs:=g5 cO s [] 0 hs hs_out hfst.symm hwinfo (dM u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW ah hs' hs_r o ja jb},
        cS u t.mts t.xts (p1,u1,v1,k1) → cS u t.mts t.xts (p2,u2,v2,k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        ag u t.mts t.xts ah (pW ++ bW) →
        bE u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) ak.length ct (bv (t.kws.map bD)) t.perms nx
          s p1 u1 v1 k1 p2 u2 v2 k2 ah pW bW hs' = some hs_r →
        aG u o → W (nb o p1 p2) = bx d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        ad u (W T) k (bC (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset:=by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW ah hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact eW ht hct hnx hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW,bW,ah,hs',hs_r,hperm,hkR,hpk⟩ | ⟨pW,bW,ah,hs',hs_r,hperm,hkR,hpk⟩
    · rw [hfst,List.nil_append,exa,exc] at hperm
      rw [exa,exc] at hpk
      have rp:(((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W):=by
        have e1:=(hperm.map W).erase (W a);simp only [List.map_cons,List.erase_cons_head] at e1
        have e2:=e1.erase (W c);simp only [List.erase_cons_head] at e2;exact e2.symm
      have lenr:(((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length:=by rw [rp.length_eq,List.length_map]
      have fits:(pW ++ bW).length + (bl ka + bl kb) ≤ k:=by
        have h:=dA;unfold aX at h
        cases ka <;> cases kb <;> simp only [aC,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have r:=runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (gl d a c) fits
      have e:(aX (s.map W) (W a) (W c) d ka kb).toFinset = (bC (pW ++ bW) a c (nb d a c) ka kb).toFinset:=by
        unfold aX bC;rw [gl];ext v;cases ka <;> cases kb <;> simp only [aC,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff]
      rw [e];exact r
    · rw [hfst,List.nil_append,exa,exc] at hperm
      rw [exa,exc] at hpk
      have rp:(((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W):=by
        have e:=((List.Perm.swap _ _ _).trans hperm).map W
        have e1:=e.erase (W a);simp only [List.map_cons,List.erase_cons_head] at e1
        have e2:=e1.erase (W c);simp only [List.erase_cons_head] at e2;exact e2.symm
      have lenr:(((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length:=by rw [rp.length_eq,List.length_map]
      have fits:(pW ++ bW).length + (bl kb + bl ka) ≤ k:=by
        have h:=dA;unfold aX at h
        cases ka <;> cases kb <;> simp only [aC,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have hfl:=fZ hd
      have r:=runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [gl];exact (eK hd _ _).symm) fits
      have e:(aX (s.map W) (W a) (W c) d ka kb).toFinset = (bC (pW ++ bW) c a (nb (dj d) c a) kb ka).toFinset:=by
        unfold aX bC;rw [gl,eK hd];ext v;cases ka <;> cases kb <;> simp only [aC,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff,or_left_comm]
      rw [e];exact r
theorem cZ {u R T E t k ak} {ct:Index bP} {nx:Index (List Nat)} (hB:bk T R E = true) (ht:aT u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = ak)
    (hn : ∀ sx ∈ ak,ad u (W T) k (sx.map W).toFinset) :
    ∀ (Ws:List (List Nat)) (hs:List Nat),
    cg u T k t.cuts.length (t.cuts.length + t.kws.length) ak.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aR t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (bv (t.kws.map bD)) t.perms nx Ws hs = true →
    dg u T (k + 1) Ws
  | [],_,_,_,h=>by cases h
  | s :: ss,hs,hl,st,hst=>by
    unfold cg at hl
    cases h1:iu u T k t.cuts.length (t.cuts.length + t.kws.length) ak.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aR t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        ct (bv (t.kws.map bD)) t.perms nx s hs with
    | none=>rw [h1] at hl;cases hl
    | some hs' =>
      rw [h1] at hl;dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact jE hB ht hct hnx hn h1
      · exact cZ hB ht hct hnx hn ss hs' hl st hst
def gp (t:Tabs) (n0 n1 bT M N aY co az:Nat) (PM QM:List Nat):Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq aY (Nat.pow 2 t.xts.length) &&
  Nat.beq bT (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq co (aR t.xts.length t.mts.length) &&
  Nat.beq az (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def eg (u:Bool) (R:List Nat) (T:Nat) (E:List (Nat × Nat × Nat)) (t:Tabs)
    (n0 n1 bT M N aY co az:Nat) (PM QM:List Nat) (cuts:Index bP) (aJ:Index gk):Prop :=
  bk T R E = true ∧ aT u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  aY = Nat.pow 2 t.xts.length ∧
  bT = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  co = aR t.xts.length t.mts.length ∧
  az = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  Index.flatten cuts = t.cuts ∧ aJ = bv (t.kws.map bD)
theorem ai {u R T E t n0 n1 bT M N aY co az PM QM cuts} (hB:bk T R E = true) (ht:aT u R T t)
    (hf:Index.flatten cuts = t.cuts)
    (hc:gp t n0 n1 bT M N aY co az PM QM = true) :
    eg u R T E t n0 n1 bT M N aY co az PM QM cuts (bv (t.kws.map bD)):=by
  simp only [gp,Bool.and_eq_true,beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,hM⟩,hN⟩,hpow⟩,hblk⟩,hrep⟩,hall⟩,hPM⟩,hQM⟩:=hc
  exact ⟨hB,ht,Nat.eq_of_beq_eq_true h0,Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM,Nat.eq_of_beq_eq_true hN,Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk,Nat.eq_of_beq_eq_true hrep,Nat.eq_of_beq_eq_true hall,
    hPM,hQM,hf,rfl⟩
theorem dB {u R T E t k ak Wpart n0 n1 nl bT M N aY co az PM QM cuts aJ} {nx:Index (List Nat)}
    (hs:List Nat) (hC:eg u R T E t n0 n1 bT M N aY co az PM QM cuts aJ)
    (hI:dg u T k ak) (hnl:nl = ak.length) (hnx:(Index.flatten nx) = ak)
    (h:cg u T k n0 n1 nl bT aY co az PM QM cuts aJ t.perms nx Wpart hs = true) :
    dg u T (k + 1) Wpart:=by
  obtain ⟨hB,ht,e0,e1,_eM,_eN,epow,eblk,erep,eall,ePM,eQM,ecuts,ekwms⟩:=hC
  subst e0 e1 epow eblk erep eall ePM eQM ekwms hnl
  exact cZ hB ht ecuts hnx hI Wpart hs h
def iA (T:Nat) (x:Fin 6 → Bool):Bool:=T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def io (T:Nat):Nat:=if T.testBit 0 then T ^^^ bz else T
def aj:List aE:=bc [0,1,2,3,4,5]
def cd (r:aO) (i:Fin 6):Bool:=bit r (aj.getD i.val zero)
theorem iw:List.ofFn (fun i:Fin 6=>aj.getD i.val zero) = aj:=rfl
theorem ir (r:aO):List.ofFn (cd r) = aj.map (bit r):=by rw [← iw,List.map_ofFn];rfl
theorem g2 : ∀ p:Fin 64,PEqualNP.MetaComplexity.tableIndex (fun i:Fin 6=>(p:Nat).testBit i) = p:=by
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
theorem ec (r:aO) (i:Fin 6):cd r i = r.val.testBit i.val:=by
  match i with
  | ⟨0,_⟩=>exact (ao r (xN 0)).trans (ef 0 r)
  | ⟨1,_⟩=>exact (ao r (xN 1)).trans (ef 1 r)
  | ⟨2,_⟩=>exact (ao r (xN 2)).trans (ef 2 r)
  | ⟨3,_⟩=>exact (ao r (xN 3)).trans (ef 3 r)
  | ⟨4,_⟩=>exact (ao r (xN 4)).trans (ef 4 r)
  | ⟨5,_⟩=>exact (ao r (xN 5)).trans (ef 5 r)
theorem gi (r:aO):PEqualNP.MetaComplexity.tableIndex (cd r) = r.val:=by
  have he:cd r = fun i:Fin 6=>r.val.testBit i.val:=funext (ec r)
  rw [he];exact g2 r
theorem e8 (T:Nat) : ∀ r:aO,bit r (W T) = iA T (cd r):=by
  intro r;rw [ao];simp only [iA,gi]
theorem fU (C:Circuit) (h:PEqualNP.MetaComplexity.FanInTwo C) (i:Nat) (r:aO) :
    bit r ((bL C.gates aj).getD i zero) = (C.wires (List.ofFn (cd r))).getD i false:=by
  rw [← gn,em _ _ _ (fun g hg=>(h g hg).1),ir];rfl
def fS (b0 b1 b2 b3 b4 b5:Bool):aO :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64,Nat.mod_lt _ (by decide)⟩
theorem eF (b0 b1 b2 b3 b4 b5:Bool) (i:Fin 6) :
    cd (fS b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0,_⟩=>b0 | ⟨1,_⟩=>b1 | ⟨2,_⟩=>b2 | ⟨3,_⟩=>b3 | ⟨4,_⟩=>b4 | ⟨5,_⟩=>b5):=by
  rw [ec]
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
theorem eX (x:Fin 6 → Bool) :
    cd (fS (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x:=by
  funext i;rw [eF]
  match i with
  | ⟨0,_⟩=>rfl | ⟨1,_⟩=>rfl | ⟨2,_⟩=>rfl | ⟨3,_⟩=>rfl | ⟨4,_⟩=>rfl | ⟨5,_⟩=>rfl
theorem e9 {C:Circuit} {T:Nat} (h:PEqualNP.MetaComplexity.FanInTwo C)
    (heq:((bL C.gates aj).getD C.output zero == W T) = true) :
    ∀ x:Fin 6 → Bool,C.eval (List.ofFn x) = iA T x:=by
  have heq' : (bL C.gates aj).getD C.output zero = W T:=eq_of_beq heq
  intro x
  rw [← eX x]
  change (C.wires (List.ofFn (cd (fS (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← fU C h C.output (fS (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)),heq',e8]
theorem gZ {T_raw:Nat} {E} (hB:bk (if T_raw.testBit 0 then T_raw ^^^ bz else T_raw) [0,1,2,3,4,5] E = true)
    (u:Bool) (C:Circuit) (legal:PEqualNP.MetaComplexity.FanInTwo C)
    (mono:u = false → ∀ g ∈ C.gates,aQ g = false)
    (h0:T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x:Fin 6 → Bool,C.eval (List.ofFn x) = iA T_raw x) :
    ∃ k,k ≤ C.gates.countP (fun g => !aQ g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ bz else T_raw)) k aj.toFinset:=by
  let Tp:=if T_raw.testBit 0 then T_raw ^^^ bz else T_raw
  have b:=bN hB
  have goalEq:(bL C.gates aj).getD C.output zero = W T_raw:=by
    apply BitVec.eq_of_getLsbD_eq;intro j hj;let r:aO:=⟨j,hj⟩
    exact (fU C legal C.output r).trans ((computes (cd r)).trans (e8 T_raw r).symm)
  have hnorm:cp u (W T_raw) = W Tp:=by
    cases hb0:T_raw.testBit 0
    · have ht:Tp = T_raw:=by simp only [Tp,hb0,Bool.false_eq_true,ite_false]
      have hbw:bit 0 (W T_raw) = false:=(ao 0 T_raw).trans hb0
      rw [ht,fu hbw]
    · have hu:u = true:=h0.resolve_left (by rw [hb0];exact (fun hh=>Bool.noConfusion hh))
      subst hu
      have ht:Tp = T_raw ^^^ bz:=by simp only [Tp,hb0,ite_true]
      have hbw:bit 0 (W T_raw) = true:=(ao 0 T_raw).trans hb0
      rw [ht];unfold cp;simp only [hbw,Bool.true_and,ite_true]
      apply aU;intro r;rw [cl,ao,ao]
      have hfr:bz.testBit r.val = true:=by have:=r.isLt;revert r;decide +kernel
      rw [Nat.testBit_xor,hfr];cases T_raw.testBit r.val <;> rfl
  have out:=cX (u:=u) (bL C.gates aj) C.output
  unfold cF at out
  rw [goalEq,hnorm] at out
  obtain ⟨k,S,hk,run,sub⟩:=g4 (u:=u) C.gates aj legal mono b.2.2.2.2.2 (out.resolve_right (fun h=>h b.2.2.2.2.2))
  unfold aj at sub
  rw [fP b.2.2.2.1] at sub
  have eq:S = aj.toFinset:=by
    ext a;constructor
    · exact fun h=>List.mem_toFinset.mpr (sub a h)
    · intro ha;obtain ⟨r,s,hd,iso⟩:=b.2.2.2.2.1 a (List.mem_toFinset.mp ha);exact dc run aj a sub r s hd iso
  exact ⟨k,hk,eq ▸ run⟩
theorem gr {u:Bool} {T L:Nat} {E} (hB:bk T [0,1,2,3,4,5] E = true) (low:fV u [0,1,2,3,4,5] T L) :
    ∀ k,k < L → ¬Live u (W T) k aj.toFinset:=by
  intro k small run
  have nd:aj.Nodup:=(bN hB).2.2.1
  have steps:=eP run aj nd rfl
  obtain ⟨q,H,built,hit,_⟩:=dq (bQ (bN hB).2.2.2.2.2) steps (aj.map O) Reach.start (fun _ h=>Or.inl h)
  have cT:=low q H built hit
  omega
theorem f0 (g:Gate) (hg:g.op = GateOp.and ∨ g.op = GateOp.or) (a b:List Bool)
    (hle : ∀ i,a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i=>a.getD i false) = true →
    g.op.eval (g.inputs.map fun i=>b.getD i false) = true:=by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval,List.all_eq_true,List.mem_map,id_eq];rintro h1 _ ⟨i,hi,rfl⟩;exact hle i (h1 _ ⟨i,hi,rfl⟩)
  · simp only [GateOp.eval,List.any_eq_true,List.mem_map,id_eq];rintro ⟨_,⟨i,hi,rfl⟩,h1⟩;exact ⟨_,⟨i,hi,rfl⟩,hle i h1⟩
theorem bB (gs:List Gate) (hgs : ∀ g ∈ gs,g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b:List Bool) (dA:a.length = b.length) (hle : ∀ i,a.getD i false = true → b.getD i false = true) :
    ∀ i,(gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) a).getD i false = true →
    (gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) b).getD i false = true:=by
  induction gs generalizing a b with
  | nil=>exact fun i hi=>hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,dA]) ?_ i hi
    intro j hj
    by_cases hlt:j < a.length
    · have hltb:j < b.length:=dA ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hltb,← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq:j = a.length:=by by_contra hne;rw [List.getD_eq_default _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega)] at hj;exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)] at hj
      rw [dA,List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self,List.getElem_cons_zero] at hj ⊢
      exact f0 g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma ci (gs:List Gate)
    (legal : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs,aQ g = false) :
    ∀ g ∈ gs,g.op = GateOp.and ∨ g.op = GateOp.or:=by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have:=hno g hg
    simp only [aQ,h,Bool.true_eq_false] at this
private lemma dz (gs:List Gate) (h:gs.countP aQ = 1) :
    ∃ pre g post,gs = pre ++ g :: post ∧ aQ g = true ∧
      (∀ x ∈ pre,aQ x = false) ∧ (∀ x ∈ post,aQ x = false):=by
  induction gs with
  | nil=>simp only [List.countP_nil] at h;exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg:aQ g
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
      have hz0:gs.countP aQ = 0:=by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx:aQ x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma cD (gs:List Gate) (a:List Bool) :
    (gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) a).length = a.length + gs.length:=by
  induction gs generalizing a with
  | nil=>exact Nat.add_zero _
  | cons g gs ih=>simp only [List.foldl_cons,ih,List.length_append,List.length_cons,List.length_nil];omega
private lemma cC (p q:Nat) (hle:p &&& q = p) :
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
private lemma dO {wa wb:List Bool} {va vb:Bool} (dA:wa.length = wb.length)
    (hle : ∀ i,wa.getD i false = true → wb.getD i false = true) (hveq:va = vb) :
    ∀ i,(wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true:=by
  intro i hi
  by_cases hlt:i < wa.length
  · have hltb:i < wb.length:=dA ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hltb,← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq:i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)] at hi
      rw [dA,List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self,List.getElem_cons_zero] at hi ⊢
      exact hveq ▸ hi
    · rw [List.getD_eq_default _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega)] at hi
      exact Bool.noConfusion hi
private lemma cc (g:Gate) (hg:g.op = GateOp.not) {wa wb:List Bool}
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
private lemma ej (gs:List Gate) :
    gs.countP aQ + gs.countP (fun q => !aQ q) = gs.length:=by
  induction gs with
  | nil=>exact rfl
  | cons g gs ih =>
    rw [List.countP_cons,List.countP_cons]
    cases aQ g <;> simp only [Bool.false_eq_true,Bool.not_false,Bool.not_true,ite_true,ite_false,List.length_cons] <;> omega
def i7 (T p0 p1 p2 p3:Nat):Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
theorem dp {T Tp V p0 p1 p2 p3:Nat} {E} (hTp:Nat.beq (io T) Tp = true)
    (hnm:i7 T p0 p1 p2 p3 = true)
    (hB:bk Tp [0,1,2,3,4,5] E = true)
    (hf:fV true [0,1,2,3,4,5] Tp (V - 2))
    {t:Nat} (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (iA T) t) (hlt:t < V):False:=by
  classical
  have hTpEq:(if T.testBit 0 then T ^^^ bz else T) = Tp:=Nat.eq_of_beq_eq_true hTp
  have hB' : bk (if T.testBit 0 then T ^^^ bz else T) [0,1,2,3,4,5] E = true:=hTpEq.symm ▸ hB
  simp only [i7,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0,hp1⟩,hp2⟩,hp3⟩,h01'⟩,h12'⟩,h23'⟩,ht0⟩,ht1⟩,ht2⟩,ht3⟩:=hnm
  have h01:p0 &&& p1 = p0:=Nat.eq_of_beq_eq_true h01'
  have h12:p1 &&& p2 = p1:=Nat.eq_of_beq_eq_true h12'
  have h23:p2 &&& p3 = p2:=Nat.eq_of_beq_eq_true h23'
  obtain ⟨C,legal,hs,correct⟩:=h
  change C.gates.length ≤ t at hs
  have twoNots:2 ≤ C.gates.countP aQ:=by
    by_contra hlt2
    have hle1:C.gates.countP aQ ≤ 1:=by omega
    let x:=fun p:Nat=>List.ofFn fun i:Fin 6=>p.testBit i
    have eval_bit : ∀ (p:Nat) (hp:p < 64),C.eval (x p) = T.testBit p:=by
      intro p hp
      rw [correct];unfold iA;have:=g2 ⟨p,hp⟩;simp only at this;rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP aQ) with h0 | hpos
    · have hno : ∀ g ∈ C.gates,aQ g = false:=fun g hg=>Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw:(C.wires (x p1)).getD C.output false = true :=
        bB C.gates (ci C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (cC p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0:C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
    · have h1:C.gates.countP aQ = 1:=by omega
      obtain ⟨pre,g,post,eqg,hgnot,hpre,hpost⟩:=dz C.gates h1
      have lgpre : ∀ q ∈ pre,q.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq=>legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost : ∀ q ∈ post,q.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq=>legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop:g.op = GateOp.not:=by cases hgo:g.op <;> simp only [aQ,hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
      let stepW:=fun (w:List Bool) (q:Gate)=>w ++ [q.op.eval (q.inputs.map fun j=>w.getD j false)]
      let preW:=fun p:Nat=>pre.foldl stepW (x p)
      let gval:=fun p:Nat=>g.op.eval (g.inputs.map fun j=>(preW p).getD j false)
      have wsplit : ∀ p:Nat,C.wires (x p) = post.foldl stepW (preW p ++ [gval p]):=by
        intro p;unfold Circuit.wires;rw [eqg,List.foldl_append,List.foldl_cons]
      have hpre01 : ∀ i,(preW p0).getD i false = true → (preW p1).getD i false = true :=
        bB pre (ci pre lgpre hpre) (x p0) (x p1) rfl (cC p0 p1 h01)
      have hpre12 : ∀ i,(preW p1).getD i false = true → (preW p2).getD i false = true :=
        bB pre (ci pre lgpre hpre) (x p1) (x p2) rfl (cC p1 p2 h12)
      have hpre23 : ∀ i,(preW p2).getD i false = true → (preW p3).getD i false = true :=
        bB pre (ci pre lgpre hpre) (x p2) (x p3) rfl (cC p2 p3 h23)
      have l01:(preW p0).length = (preW p1).length:=by
        dsimp only [preW,stepW];rw [cD,cD];simp only [x,List.length_ofFn]
      have l23:(preW p2).length = (preW p3).length:=by
        dsimp only [preW,stepW];rw [cD,cD];simp only [x,List.length_ofFn]
      cases hv1:gval p1
      · have hv2:gval p2 = false:=by
          by_contra hv2t
          have h2t:gval p2 = true:=by cases hq:gval p2;exact absurd (by simp only [hq]) hv2t;rfl
          have:=cc g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this;exact Bool.noConfusion this
        have hv3:gval p3 = false:=by
          by_contra hv3t
          have h3t:gval p3 = true:=by cases hq:gval p3;exact absurd (by simp only [hq]) hv3t;rfl
          have:=cc g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this;exact Bool.noConfusion this
        have hstep23:=dO l23 hpre23 (hv2.trans hv3.symm)
        have hw:(C.wires (x p3)).getD C.output false = true:=by
          rw [wsplit p3]
          apply bB post (ci post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append,List.length_cons,List.length_nil,l23]) hstep23 C.output
          rw [← wsplit p2];exact (eval_bit p2 hp2).trans ht2
        have hq0:C.eval (x p3) = false:=(eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
      · have hv0:gval p0 = true:=cc g hgop hpre01 hv1
        have hstep01:=dO l01 hpre01 (hv0.trans hv1.symm)
        have hw:(C.wires (x p1)).getD C.output false = true:=by
          rw [wsplit p1]
          apply bB post (ci post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append,List.length_cons,List.length_nil,l01]) hstep01 C.output
          rw [← wsplit p0];exact (eval_bit p0 hp0).trans ht0
        have hq0:C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
  have hsum:=ej C.gates
  have lt:C.gates.countP (fun q => !aQ q) < V - 2:=by omega
  obtain ⟨k,hk,run⟩:=gZ hB' true C legal (fun h=>Bool.noConfusion h) (Or.inr rfl) correct
  exact gr hB hf k (by omega) (hTpEq ▸ run)
def dJ (base:Nat):Nat → Nat → List Nat
  | 0,_=>[]
  | n + 1,w=>Nat.mod w base :: dJ base n (Nat.div w base)
def ga (base k4:Nat) (k5:List Nat):List Nat :=
  k5.flatMap (dJ base k4)
def ep (m i:Nat):Nat:=Nat.mod (Nat.div m (Nat.pow 16 i)) 16
def cq (c r:Nat):Bool :=
  bif Nat.blt c 2 then Nat.beq c 1
  else eG (xN (Nat.sub (Nat.div c 2) 1)) r ^^ eG c 0
def es (m r:Nat):Nat :=
  Nat.mod ((List.range 6).foldl (fun q i =>
    q + (if cq (ep m i) r then Nat.pow 2 i else 0)) 0) 64

def dt (R:List Nat) (T:Nat) (R' : List Nat) (G d:Nat)
    (vs:List Nat) (m:Nat) (fl:Bool):Bool :=
  vs.all R.contains &&
  R.all (fun i=>let c:=ep m i
    (Nat.blt c 2 || R'.contains (Nat.sub (Nat.div c 2) 1)) &&
    (List.range 64).all (fun r=>eG (xN i) (es m r) == cq c r)) &&
  (List.range 64).all (fun r=>let q:=es m r;eG d q && ((eG T q ^^ fl) == eG G r))
theorem be {R T R' E' G d k vs m fl} (b:bk G R' E' = true) (lo:fV true R' G k)
    (h:dt R T R' G d vs m fl = true):cw true R T (d,k,vs,fl):=by
  have bp:=bN b
  simp only [dt,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,
    List.contains_eq_mem,List.mem_range,decide_eq_true_eq,beq_iff_eq,fD] at h
  obtain ⟨⟨hv,hm⟩,ht⟩:=h
  let f:aO → aO:=fun r=>⟨es m r,Nat.mod_lt _ (by decide)⟩
  have hd (r:aO):bit (f r) (W d) = true:=(ao _ _).trans (ht r.val r.isLt).1
  have hs : ∀ a ∈ bc R,A true ((bc R').map O) (I f (O a)):=by
    intro a ha
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    obtain ⟨hj,he⟩:=hm i hi
    let c:=ep m i
    change Nat.blt c 2 = true ∨ Nat.sub (Nat.div c 2) 1 ∈ R' at hj
    change ∀ r < 64,_ = cq c r at he
    cases hc:Nat.blt c 2 with
    | true =>
      refine Or.inr (Or.inl ⟨Nat.beq c 1,?_⟩)
      funext r
      change bit (f r) (W (xN i)) = Nat.beq c 1
      rw [ao]
      exact (he r.val r.isLt).trans (by simp only [cq,hc,Bool.cond_true])
    | false =>
      have hj' := hj.resolve_left (fun hbad=>by rw [hc] at hbad;cases hbad)
      let j:=Nat.sub (Nat.div c 2) 1
      have av:A true ((bc R').map O) (O (W (xN j))) :=
        Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj'))
      have e:I f (O (W (xN i))) = fun r=>bit r (W (xN j)) ^^ eG c 0:=by
        funext r
        change bit (f r) (W (xN i)) = (bit r (W (xN j)) ^^ eG c 0)
        rw [ao,ao]
        exact (he r.val r.isLt).trans (by simp only [cq,hc,Bool.cond_false,j,fD])
      rw [e]
      cases hp:eG c 0
      · simp only [Bool.xor_false]
        exact av
      · simp only [Bool.xor_true]
        exact bw rfl av
  have e:I f (O (W T)) = if fl then eJ (O (W G)) else O (W G):=by
    funext r
    have hr:=(ht r.val r.isLt).2
    change bit (f r) (W T) = _
    rw [ao]
    cases fl
    · simp only [Bool.xor_false] at hr
      exact hr.trans (ao _ _).symm
    · simp only [Bool.xor_true] at hr
      change T.testBit (es m r.val) = !(bit r (W G))
      rw [ao,← hr,Bool.not_not]
  refine ⟨⟨f,bc R',hd,hs,?_,?_⟩,hv⟩
  · rw [e]
    cases fl
    · exact bQ bp.2.2.2.2.2
    · intro hc
      apply bQ bp.2.2.2.2.2
      rw [← cf (O (W G))]
      exact bM hc
  · rw [e]
    cases fl
    · exact lo
    · intro p H hp ha
      change A true H (eJ (O (W G))) at ha
      have hh:=bw rfl ha
      rw [cf] at hh
      exact lo p H hp hh
def U (b n:Nat) (ws:List Nat):List Nat:=ga b n ws
def WX (len b n:Nat) (ws:List Nat):Index Nat :=
  bv ((U b n ws).take len)
def fd (w:Nat):Nat × Nat × Nat :=
  (Nat.mod w 4,Nat.mod (Nat.div w 4) 8,Nat.mod (Nat.div w 32) 8)
def JC (base:Nat):Nat → Nat → List (Nat × List (Nat × Nat × Nat))
  | 0,_=>[]
  | fuel + 1,w =>
    let head:=Nat.mod w base
    let count:=Nat.mod head 8
    let ac:=Nat.div w base
    let gates:=(dJ 256 count ac).map fd
    (Nat.div head 8,gates) :: JC base fuel (Nat.div ac (Nat.pow 256 count))
def dU (dict:Index Nat) (cT:Nat):List Nat → List Nat → List (List Nat)
  | [],acc=>[acc.reverse]
  | x :: xs,acc =>
    if Nat.blt x cT then dU dict cT xs ((cW dict x).getD 0 :: acc)
    else
      let row:=acc.reverse
      row :: dU dict cT xs ((row.take (Nat.sub x cT)).reverse)
def F (dict:Index Nat) (cT:Nat) (ws:List Nat):List (List Nat) :=
  dU dict cT ws []
abbrev L:=dg true
abbrev B := @Index.leaf (List Nat)
abbrev Z:=fb true
theorem S {T R E t n0 n1 bT M N aY co az PM QM cuts aJ k jD nl} {nx:Index (List Nat)}
    (hc:eg true R T E t n0 n1 bT M N aY co az PM QM cuts aJ)
    (hp:L T k jD) (hn:nl = jD.length) (hx:Index.flatten nx = jD)
    (d:List (List Nat)) (hs:List Nat)
    (h:cg true T k n0 n1 nl bT aY co az PM QM cuts aJ t.perms nx d hs = true) :
    L T (k + 1) d :=
  dB hs hc hp hn hx h
abbrev ck:=BinaryTree (Option Nat)
abbrev V (value:Nat):ck := .node (some value) .nil .nil
abbrev J (left right:ck):ck := .node none left right
def dh:Nat → Nat → List Nat → List ck → ck
  | 0,_,_,t :: _=>t
  | 0,_,_,[] => .nil
  | fuel + 1,w,xs,ts =>
    let ac:=Nat.div w 2
    if Nat.beq (Nat.mod w 2) 0 then
      match xs with
      | x :: more=>dh fuel ac more (V x :: ts)
      | [] => .nil
    else
      match ts with
      | r :: l :: more=>dh fuel ac xs (J l r :: more)
      | _ => .nil
def K (len shape b n:Nat) (ws:List Nat):ck :=
  dh len shape (U b n ws) []
def dR:ck → Nat → Nat × Nat
  | .nil,w=>(0,w)
  | .node (some v) _ _,w=>(v,w)
  | .node none l r,w =>
    if Nat.beq (Nat.mod w 2) 0 then dR l (Nat.div w 2) else dR r (Nat.div w 2)
def dm (eI:ck) (escape b:Nat):Nat → Nat → List Nat
  | 0,_=>[]
  | fuel + 1,w =>
    if Nat.ble w 1 then [] else
      let (v,ac):=dR eI w
      if Nat.beq v escape then Nat.mod ac b :: dm eI escape b fuel (Nat.div ac b)
      else v :: dm eI escape b fuel ac
def Y (eI:ck) (escape b:Nat) (ws:List Nat):List Nat :=
  ws.flatMap (dm eI escape b 512)
abbrev ab R T (ss:List ay) := ∀ s ∈ ss,cw true R T s
theorem cI {R T}:ab R T []:=fun _ h=>by cases h
theorem bf {R T s ss} (h:cw true R T s) (hs:ab R T ss) :
    ab R T (s :: ss):=by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact hs x hx
abbrev Bp T R E:=bk T R E = true
abbrev Lo R T k:=fV true R T k
abbrev Cf R T E (t:Tabs) q p n ct :=
  eg true R T E t q q (2 ^ n - 1) p n (2 ^ n) (aR n p) (2 ^ (p * n) - 1)
    (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) ct (Index.leaf [])
def al (z:List ay):Index (Nat × List (Nat × Nat × Nat)) → Index bP
  | .nil => .nil
  | .node (.inl xs) _ _=>Index.leaf (xs.map (bd true z))
  | .node (.inr k) l r=>Index.branch k (al z l) (al z r)
abbrev IC := @Index.branch (Nat × List (Nat × Nat × Nat))
abbrev BC := @Index.leaf (Nat × List (Nat × Nat × Nat))
theorem ae (z b):Index.flatten (al z b) = (Index.flatten b).map (bd true z):=by
  induction b with
  | nil=>rfl
  | node tag l r hl hr =>
    cases tag with
    | inl xs=>rfl
    | inr k=>simp only [al,Index.branch,Index.flatten,hl,hr,List.map_append]
def Wd:Index Nat:=WX 29 18446744073709551616 32 [0xffffffff00000000ffff0000ffff0000fff0fff0fff0fff0ffccffccffccffccffcc0000ffcc0000ff33ff00ff33ff00ff00ff00ff00ff00f4f4f4f4f4f4f4f4f0f0f0f0f0f0f0f0f000f000f000f000eeeeeeeeeeeeeeeee0e0e0e0e0e0e0e0dcdcdcdcdcdcdcdccccccccccccccccccc00cc00cc00cc00aafaaafaaafaaafaaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a08c8c8c8c8c8c8c8c888888888888888850505050505050504444444444444444333300003333000022222222222222220f000f000f000f000c0c0c0c0c0c0c0c0a0a0a0a0a0a0a0a00ff000000ff000000f000f000f000f0]
def et:=0x7c7c7c7c7c7c7c7c
def gw:List Nat:=[0,1,2]
def jM:List (Nat × Nat × Nat):=[(0,6,7),(1,0,2),(2,0,4)]
theorem g8:Bp et gw jM:=by decide +kernel
def jc:List ay:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem g9:ab gw et jc :=
  cI
def jL:=(BC [])
def k7:=al jc jL
def jO:Tabs:=((Index.flatten jL).map (bd true jc),[],[[],[1]],[2,3,4,5,6],[0,1,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jP:aT true gw et jO :=
  aP (aF g9 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fj:Cf gw et jM jO 0 5 3 k7:=ai g8 jP (ae _ _) (by decide +kernel)
def lH:ck:=K 15 0x7914 64 682 [0x30a24750fb5d]
def hA:=F Wd 29 ((U 32 102 [0x28a]).take 2)
def k8:=(B hA)
def hD:=F Wd 29 (Y lH 45 32 [0xb5863])
def k9:=(B hD)
def jQ:=F Wd 29 ((U 32 102 [0x51ec]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jN:Lo gw et 4:=by
  have f1:=S fj (nx:=B []) (nl:=0) (Z et 0) rfl rfl
  have q1:L et 1 hA:=(f1 hA (U 2 512 []) (by decide +kernel))
  have e1:1 = hA.length:=by decide +kernel
  have f2:=S fj (nx:=k8) q1 e1 rfl
  have q2:L et 2 hD:=(f2 hD (U 2 512 [0x1]) (by decide +kernel))
  have e2:2 = hD.length:=by decide +kernel
  have f3:=S fj (nx:=k9) q2 e2 rfl
  have q3:L et 3 jQ:=(f3 jQ (U 4 256 [0xb1]) (by decide +kernel))
  exact aw g8 q3 (by decide +kernel)
def ex:=0x5e5e5e5e5e5e5e5e
def gO:List Nat:=[0,1,2]
def j8:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem hJ:Bp ex gO j8:=by decide +kernel
def jj:List ay:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem hK:ab gO ex jj :=
  cI
def j7:=(BC [])
def lf:=al jj j7
def kc:Tabs:=((Index.flatten j7).map (bd true jj),[],[[],[1,0,1]],[1,2,3,4,6],[0,5,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kf:aT true gO ex kc :=
  aP (aF hK (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fk:Cf gO ex j8 kc 0 5 3 lf:=ai hJ kf (ae _ _) (by decide +kernel)
def lI:ck:=K 15 0x7914 64 682 [0x5523c3314b5d]
def hL:=F Wd 29 ((U 32 102 [0x2ac]).take 2)
def lg:=(B hL)
def hO:=F Wd 29 (Y lI 45 32 [0xce893])
def lh:=(B hO)
def kg:=F Wd 29 ((U 32 102 [0x51ec]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem j9:Lo gO ex 4:=by
  have f1:=S fk (nx:=B []) (nl:=0) (Z ex 0) rfl rfl
  have q1:L ex 1 hL:=(f1 hL (U 2 512 []) (by decide +kernel))
  have e1:1 = hL.length:=by decide +kernel
  have f2:=S fk (nx:=lg) q1 e1 rfl
  have q2:L ex 2 hO:=(f2 hO (U 2 512 [0x1]) (by decide +kernel))
  have e2:2 = hO.length:=by decide +kernel
  have f3:=S fk (nx:=lh) q2 e2 rfl
  have q3:L ex 3 kg:=(f3 kg (U 4 256 [0x39]) (by decide +kernel))
  exact aw hJ q3 (by decide +kernel)
def ey:=0x1e1e1e1e1e1e1e1e
def gP:List Nat:=[0,1,2]
def ki:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem hR:Bp ey gP ki:=by decide +kernel
def jk:List ay:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem hS:ab gP ey jk :=
  cI
def kh:=(BC [])
def li:=al jk kh
def kk:Tabs:=((Index.flatten kh).map (bd true jk),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kl:aT true gP ey kk :=
  aP (aF hS (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fm:Cf gP ey ki kk 0 4 4 li:=ai hR kl (ae _ _) (by decide +kernel)
def lJ:ck:=K 13 0x1b18 64 682 [0x14b4574f312]
def hU:=F Wd 29 ((U 32 102 [0x292]).take 2)
def lj:=(B hU)
def hV:=F Wd 29 (Y lJ 45 32 [0x70e23e5])
def lk:=(B hV)
def km:=F Wd 29 ((U 32 102 [0x51ec]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kj:Lo gP ey 4:=by
  have f1:=S fm (nx:=B []) (nl:=0) (Z ey 0) rfl rfl
  have q1:L ey 1 hU:=(f1 hU (U 2 512 []) (by decide +kernel))
  have e1:1 = hU.length:=by decide +kernel
  have f2:=S fm (nx:=lj) q1 e1 rfl
  have q2:L ey 2 hV:=(f2 hV (U 2 512 [0x0]) (by decide +kernel))
  have e2:3 = hV.length:=by decide +kernel
  have f3:=S fm (nx:=lk) q2 e2 rfl
  have q3:L ey 3 km:=(f3 km (U 8 170 [0x30a1]) (by decide +kernel))
  exact aw hR q3 (by decide +kernel)
def dX:=0x15fa15fa15fa15fa
def ge:List Nat:=[0,1,2,3]
def ko:List (Nat × Nat × Nat):=[(0,0,1),(1,12,14),(2,0,4),(3,0,8)]
theorem jl:Bp dX ge ko:=by decide +kernel
def kt:List ay:=[(0x5555,4,[1,2,3],false),(0x3333,4,[0,2,3],false),(0xcccc,4,[0,2,3],false)]
def jm:List ay:=kt
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem hX:ab ge dX jm :=
  (show ab ge dX kt from bf (be (m:=0x6420) g8 jN (by decide +kernel)) (bf (be (m:=0x6402) hJ j9 (by decide +kernel)) (bf (be (m:=0x6412) hR kj (by decide +kernel)) (cI))))
def kn:=(BC (JC 32 6 0x1192c28ca454c100))
def lm:=al jm kn
def kp:Tabs:=((Index.flatten kn).map (bd true jm),[],[[]],[1,3,4,5,6,7,8,10,12],[0,2,9,11,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kq:aT true ge dX kp :=
  aP (aF hX (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fn:Cf ge dX ko kp 6 9 7 lm:=ai jl kq (ae _ _) (by decide +kernel)
def lL:ck:=K 23 0x7c8e44 64 682 [0x76d7da3d334400c594]
def lK:ck:=K 13 0x1ec0 8 1365 [0x1a3a88]
def hY:=F Wd 29 ((U 32 102 [0xb51ed]).take 4)
def ln:=(B hY)
def h6:=F Wd 29 (Y lL 45 32 [0x278bc759fc335fc325])
def lp:=(B h6)
def ks:=F Wd 29 ((U 32 102 [0xb51ec]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ll:Lo ge dX 6:=by
  have f3:=S fn (nx:=B []) (nl:=0) (Z dX 2) rfl rfl
  have q3:L dX 3 hY:=(f3 hY (U 8 170 [0x4]) (by decide +kernel))
  have e3:1 = hY.length:=by decide +kernel
  have f4:=S fn (nx:=ln) q3 e3 rfl
  have q4:L dX 4 h6:=(f4 h6 (U 8 170 [0x45a255286]) (by decide +kernel))
  have e4:4 = h6.length:=by decide +kernel
  have f5:=S fn (nx:=lp) q4 e4 rfl
  have q5:L dX 5 ks:=(f5 ks (Y lK 6 16 [0x5fdbe7e3daaad550000]) (by decide +kernel))
  exact aw jl q5 (by decide +kernel)
def ez:=0x2c2c2c2c2c2c2c2c
def gQ:List Nat:=[0,1,2]
def kv:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem jn:Bp ez gQ kv:=by decide +kernel
def jo:List ay:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem h7:ab gQ ez jo :=
  cI
def ku:=(BC [])
def lr:=al jo ku
def kx:Tabs:=((Index.flatten ku).map (bd true jo),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ky:aT true gQ ez kx :=
  aP (aF h7 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fp:Cf gQ ez kv kx 0 3 5 lr:=ai jn ky (ae _ _) (by decide +kernel)
def lM:ck:=K 21 0x1f2164 64 682 [0xc2c815d50fb52450]
def h8:=F Wd 29 ((U 32 102 [0x148762f]).take 5)
def ls:=(B h8)
def h9:=F Wd 29 (Y lM 45 32 [0x1526cf6d76c7])
def lu:=(B h9)
def kA:=F Wd 29 ((U 32 102 [0x51ec]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lq:Lo gQ ez 4:=by
  have f1:=S fp (nx:=B []) (nl:=0) (Z ez 0) rfl rfl
  have q1:L ez 1 h8:=(f1 h8 (U 2 512 []) (by decide +kernel))
  have e1:2 = h8.length:=by decide +kernel
  have f2:=S fp (nx:=ls) q1 e1 rfl
  have q2:L ez 2 h9:=(f2 h9 (U 2 512 [0x1]) (by decide +kernel))
  have e2:4 = h9.length:=by decide +kernel
  have f3:=S fp (nx:=lu) q2 e2 rfl
  have q3:L ez 3 kA:=(f3 kA (U 4 256 [0x63]) (by decide +kernel))
  exact aw jn q3 (by decide +kernel)
def fq:=0x3a3a3a3a3a3a3a3a
def gR:List Nat:=[0,1,2]
def kC:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,0,4)]
theorem jp:Bp fq gR kC:=by decide +kernel
def jq:List ay:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ia:ab gR fq jq :=
  cI
def kB:=(BC [])
def lw:=al jq kB
def kD:Tabs:=((Index.flatten kB).map (bd true jq),[],[],[1,3,4,5],[0,2,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kE:aT true gR fq kD :=
  aP (aF ia (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jr:Cf gR fq kC kD 0 4 4 lw:=ai jp kE (ae _ _) (by decide +kernel)
def kF:=F Wd 29 ((U 32 102 [0x51ec]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lv:Lo gR fq 3:=by
  have f2:=S jr (nx:=B []) (nl:=0) (Z fq 1) rfl rfl
  have q2:L fq 2 kF:=(f2 kF (U 2 512 []) (by decide +kernel))
  exact aw jp q2 (by decide +kernel)
def eT:=0x3af03af03af03af0
def gf:List Nat:=[0,1,2,3]
def kH:List (Nat × Nat × Nat):=[(0,8,9),(1,12,14),(2,0,4),(3,1,9)]
theorem js:Bp eT gf kH:=by decide +kernel
def kL:List ay:=[(0xaaaa,4,[1,2,3],false)]
def jt:List ay:=kL
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ib:ab gf eT jt :=
  (show ab gf eT kL from bf (be (m:=0x6421) g8 jN (by decide +kernel)) (cI))
def kG:=(BC (JC 16 5 0x4314012312010))
def ly:=al jt kG
def kI:Tabs:=((Index.flatten kG).map (bd true jt),[],[],[4,5,6,7,9,11,12,13],[0,1,2,3,8,10,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kJ:aT true gf eT kI :=
  aP (aF ib (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ju:Cf gf eT kH kI 5 8 8 ly:=ai js kJ (ae _ _) (by decide +kernel)
def kK:=F Wd 29 ((U 32 102 [0xb51ec]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lx:Lo gf eT 5:=by
  have f4:=S ju (nx:=B []) (nl:=0) (Z eT 3) rfl rfl
  have q4:L eT 4 kK:=(f4 kK (U 8 170 [0x8d1000]) (by decide +kernel))
  exact aw js q4 (by decide +kernel)
def fr:=0x4e4e4e4e4e4e4e4e
def gS:List Nat:=[0,1,2]
def kN:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem jv:Bp fr gS kN:=by decide +kernel
def jw:List ay:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ic:ab gS fr jw :=
  cI
def kM:=(BC [])
def lA:=al jw kM
def kO:Tabs:=((Index.flatten kM).map (bd true jw),[],[],[1,2,3,6],[0,4,5,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kP:aT true gS fr kO :=
  aP (aF ic (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jx:Cf gS fr kN kO 0 4 4 lA:=ai jv kP (ae _ _) (by decide +kernel)
def kQ:=F Wd 29 ((U 32 102 [0x51ec]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lz:Lo gS fr 3:=by
  have f2:=S jx (nx:=B []) (nl:=0) (Z fr 1) rfl rfl
  have q2:L fr 2 kQ:=(f2 kQ (U 2 512 []) (by decide +kernel))
  exact aw jv q2 (by decide +kernel)
def fs:=0x10fa10fa10fa10fa
def gT:List Nat:=[0,1,2,3]
def kS:List (Nat × Nat × Nat):=[(0,0,1),(1,12,14),(2,0,4),(3,1,9)]
theorem jy:Bp fs gT kS:=by decide +kernel
def jz:List ay:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ie:ab gT fs jz :=
  cI
def kR:=(BC [])
def lC:=al jz kR
def kT:Tabs:=((Index.flatten kR).map (bd true jz),[],[],[1,3,4,5,6,7,12],[0,2,8,9,10,11,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kU:aT true gT fs kT :=
  aP (aF ie (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jA:Cf gT fs kS kT 0 7 9 lC:=ai jy kU (ae _ _) (by decide +kernel)
def kV:=F Wd 29 ((U 32 102 [0xb51ec]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lB:Lo gT fs 4:=by
  have f3:=S jA (nx:=B []) (nl:=0) (Z fs 2) rfl rfl
  have q3:L fs 3 kV:=(f3 kV (U 2 512 []) (by decide +kernel))
  exact aw jy q3 (by decide +kernel)
def eA:=0x2828282828282828
def gV:List Nat:=[0,1,2]
def kX:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,1,5)]
theorem gU:Bp eA gV kX:=by decide +kernel
def jC:List ay:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ig:ab gV eA jC :=
  cI
def kW:=(BC [])
def lD:=al jC kW
def kY:Tabs:=((Index.flatten kW).map (bd true jC),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kZ:aT true gV eA kY :=
  aP (aF ig (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ft:Cf gV eA kX kY 0 2 6 lD:=ai gU kZ (ae _ _) (by decide +kernel)
def ii:=F Wd 29 ((U 32 102 [0xb4f4a2]).take 5)
def lE:=(B ii)
def ij:=F Wd 29 ((U 32 102 [0x5189ebd82]).take 7)
def lF:=(B ij)
def k0:=F Wd 29 ((U 32 102 [0x51ec]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jB:Lo gV eA 4:=by
  have f1:=S ft (nx:=B []) (nl:=0) (Z eA 0) rfl rfl
  have q1:L eA 1 ii:=(f1 ii (U 2 512 []) (by decide +kernel))
  have e1:2 = ii.length:=by decide +kernel
  have f2:=S ft (nx:=lE) q1 e1 rfl
  have q2:L eA 2 ij:=(f2 ij (U 2 512 [0x2]) (by decide +kernel))
  have e2:2 = ij.length:=by decide +kernel
  have f3:=S ft (nx:=lF) q2 e2 rfl
  have q3:L eA 3 k0:=(f3 k0 (U 4 256 [0x39]) (by decide +kernel))
  exact aw gU q3 (by decide +kernel)
def dP:=0x7272727272727272
def eS:List Nat:=[0,1,2]
def iC:List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,0,4)]
theorem fI:Bp dP eS iC:=by decide +kernel
def gx:List ay:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gy:ab eS dP gx :=
  cI
def iB:=(BC [])
def jR:=al gx iB
def iE:Tabs:=((Index.flatten iB).map (bd true gx),[],[],[1,4,5,6],[0,2,3,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jd:aT true eS dP iE :=
  aP (aF gy (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem hF:Cf eS dP iC iE 0 4 4 jR:=ai fI jd (ae _ _) (by decide +kernel)
def iF:=F Wd 29 ((U 32 102 [0x51ec]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iD:Lo eS dP 3:=by
  have f2:=S hF (nx:=B []) (nl:=0) (Z dP 1) rfl rfl
  have q2:L dP 2 iF:=(f2 iF (U 2 512 []) (by decide +kernel))
  exact aw fI q2 (by decide +kernel)
def c9:=0x72f872f872f872f8
def d3:List Nat:=[0,1,2,3]
def iH:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem gz:Bp c9 d3 iH:=by decide +kernel
def iK:List ay:=[(0xaaaa,4,[1,2,3],false),(0xcccc,3,[0,2,3],false),(0xf0f,4,[0,1,3],false),(0xff00,3,[0,1,2],false)]
def gA:List ay:=iK
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gB:ab d3 c9 gA :=
  (show ab d3 c9 iK from bf (be (m:=0x6421) hJ j9 (by decide +kernel)) (bf (be (m:=0x6412) jv lz (by decide +kernel)) (bf (be (m:=0x6042) gU jB (by decide +kernel)) (bf (be (m:=0x1642) fI iD (by decide +kernel)) (cI)))))
def iG:=(BC (JC 32 4 0xc2200))
def jT:=al gA iG
def iI:Tabs:=((Index.flatten iG).map (bd true gA),[],[[]],[3,4,5,6,7,9,12,13,14],[0,1,2,8,10,11,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem je:aT true d3 c9 iI :=
  aP (aF gB (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fJ:Cf d3 c9 iH iI 4 9 7 jT:=ai gz je (ae _ _) (by decide +kernel)
def lb:ck:=K 9 0x154 8 1365 [0x2a3]
def fK:=F Wd 29 ((U 32 102 [0x16a3dcc]).take 5)
def jU:=(B fK)
def iJ:=F Wd 29 ((U 32 102 [0xb51ec]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jS:Lo d3 c9 6:=by
  have f4:=S fJ (nx:=B []) (nl:=0) (Z c9 3) rfl rfl
  have q4:L c9 4 fK:=(f4 fK (U 4 256 [0x2]) (by decide +kernel))
  have e4:1 = fK.length:=by decide +kernel
  have f5:=S fJ (nx:=jU) q4 e4 rfl
  have q5:L c9 5 iJ:=(f5 iJ (Y lb 4 8 [0x3550248aaffff]) (by decide +kernel))
  exact aw gz q5 (by decide +kernel)
def du:=0x2f802f802f802f8
def d4:List Nat:=[0,1,2,3]
def iM:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem gC:Bp du d4 iM:=by decide +kernel
def iP:List ay:=[(0xaaaa,4,[1,2,3],false),(0x3333,4,[0,2,3],false),(0xf0f,4,[0,1,3],false)]
def gD:List ay:=iP
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gE:ab d4 du gD :=
  (show ab d4 du iP from bf (be (m:=0x6421) hR kj (by decide +kernel)) (bf (be (m:=0x6402) jn lq (by decide +kernel)) (bf (be (m:=0x6042) gU jB (by decide +kernel)) (cI))))
def iL:=(BC (JC 32 3 0x2200))
def jW:=al gD iL
def iN:Tabs:=((Index.flatten iL).map (bd true gD),[],[],[3,4,5,6,7,9],[0,1,2,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jf:aT true d4 du iN :=
  aP (aF gE (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem hG:Cf d4 du iM iN 3 6 10 jW:=ai gC jf (ae _ _) (by decide +kernel)
def iO:=F Wd 29 ((U 32 102 [0xb51ec]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jV:Lo d4 du 6:=by
  have f5:=S hG (nx:=B []) (nl:=0) (Z du 4) rfl rfl
  have q5:L du 5 iO:=(f5 iO (U 4 256 [0x55aaa9a00100000]) (by decide +kernel))
  exact aw gC q5 (by decide +kernel)
def da:=0x722072207220722
def d5:List Nat:=[0,1,2,3]
def iR:List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,8,12),(3,0,8)]
theorem gF:Bp da d5 iR:=by decide +kernel
def iU:List ay:=[(0x3333,3,[0,2,3],false),(0xf0f,3,[0,1,3],false)]
def gG:List ay:=iU
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gH:ab d5 da gG :=
  (show ab d5 da iU from bf (be (m:=0x6402) jp lv (by decide +kernel)) (bf (be (m:=0x6042) fI iD (by decide +kernel)) (cI)))
def iQ:=(BC (JC 16 2 0x80))
def jY:=al gG iQ
def iS:Tabs:=((Index.flatten iQ).map (bd true gG),[],[[],[2,1,0,2,1,2]],[1,5,8,9,10],[0,2,3,4,6,7,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jg:aT true d5 da iS :=
  aP (aF gH (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fL:Cf d5 da iR iS 2 5 11 jY:=ai gF jg (ae _ _) (by decide +kernel)
def fM:=F Wd 29 ((U 32 102 [0xb3d84]).take 4)
def jZ:=(B fM)
def iT:=F Wd 29 ((U 32 102 [0xb51ec]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jX:Lo d5 da 5:=by
  have f3:=S fL (nx:=B []) (nl:=0) (Z da 2) rfl rfl
  have q3:L da 3 fM:=(f3 fM (U 2 512 []) (by decide +kernel))
  have e3:1 = fM.length:=by decide +kernel
  have f4:=S fL (nx:=jZ) q3 e3 rfl
  have q4:L da 4 iT:=(f4 iT (U 4 256 [0x9c]) (by decide +kernel))
  exact aw gF q4 (by decide +kernel)
def cL:=0x722ff880722ff88
def d6:List Nat:=[0,1,2,3,4]
def iW:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,24,28),(3,0,8),(4,1,17)]
theorem gI:Bp cL d6 iW:=by decide +kernel
def iZ:List ay:=[(0xaaaaaaaa,6,[1,2,3,4],false),(0x33333333,5,[0,2,3,4],false),(0xcccccccc,4,[0,2,3,4],false),(0xf0f0f0f,6,[0,1,3,4],false),(0xf0f0f0f0,6,[0,1,3,4],false),(0xf000f,4,[0,1,4],false),(0xffff0000,5,[0,1,2,3],false)]
def gJ:List ay:=iZ
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gK:ab d6 cL gJ :=
  (show ab d6 cL iZ from bf (be (m:=0x86421) jl ll (by decide +kernel)) (bf (be (m:=0x86402) js lx (by decide +kernel)) (bf (be (m:=0x86412) jy lB (by decide +kernel)) (bf (be (m:=0x86042) gz jS (by decide +kernel)) (bf (be (m:=0x86142) gC jV (by decide +kernel)) (bf (be (m:=0x60042) gU jB (by decide +kernel)) (bf (be (m:=0x18642) gF jX (by decide +kernel)) (cI))))))))
def iV:=(IC 16 (BC (JC 64 16 0x81161411592186b05a4168058c16105801430508141040)) (BC (JC 64 6 0x6b65ae167859d9a30)))
def j1:=al gJ iV
def iX:Tabs:=((Index.flatten iV).map (bd true gJ),[],[[]],[3,7,8,9,10,11,12,13,14,15,17,21,24,25,26],[0,1,2,4,5,6,16,18,19,20,23,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jh:aT true d6 cL iX :=
  aP (aF gK (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ew:Cf d6 cL iW iX 22 15 16 j1:=ai gI jh (ae _ _) (by decide +kernel)
def j2:ck:=K 25 0x1f226c8 64 682 [0x1db6165650f3185c605b]
def lc:ck:=K 45 0x1cd3647e11a4 32 819 [0x2810b56283948d18a724996ca39e1]
def fN:=F Wd 29 (Y j2 45 64 [0x9ab8a74e])
def j3:=(B fN)
def fO:=F Wd 29 (Y j2 45 32 [0x8774ef8e9d2f8e9c2])
def j4:=(B fO)
def iY:=F Wd 29 ((U 32 102 [0x1bb51ec]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem j0:Lo d6 cL 8:=by
  have f5:=S ew (nx:=B []) (nl:=0) (Z cL 4) rfl rfl
  have q5:L cL 5 fN:=(f5 fN (U 16 128 [0xfafa]) (by decide +kernel))
  have e5:2 = fN.length:=by decide +kernel
  have f6:=S ew (nx:=j3) q5 e5 rfl
  have q6:L cL 6 fO:=(f6 fO (U 32 102 [0x1b085d62731ee6298a629cc6ada36ad6b6300100421086729c96b82d6d3188b8b6cd54a4a2c0c001a1084695a55293c51052ab57d68a5b5ab48009]) (by decide +kernel))
  have e6:3 = fO.length:=by decide +kernel
  have f7:=S ew (nx:=j4) q6 e6 rfl
  have q7:L cL 7 iY:=(f7 iY (Y lc 22 32 [0x1b577731fffe3fffdeab56562abffdb6db6db6db6db]) (by decide +kernel))
  exact aw gI q7 (by decide +kernel)
def db:=0x1d0c0cd5d5c0c0
def d7:List Nat:=[0,1,2,3,4,5]
def i3:List (Nat × Nat × Nat):=[(0,16,17),(1,4,6),(2,2,6),(3,48,56),(4,0,16),(5,2,34)]
theorem gL:Bp db d7 i3:=by decide +kernel
def i6:List ay:=[(0x5555555555555555,8,[1,2,3,4,5],false)]
def gM:List ay:=i6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gN:ab d7 db gM :=
  (show ab d7 db i6 from bf (be (m:=0xa86420) gI j0 (by decide +kernel)) (cI))
def i0:=(IC 16 (BC (JC 16 16 0x2312118b18816b16818718618514714514314112212010)) (IC 16 (BC (JC 16 16 0x671661651641461441831821811801631621611601421401)) (BC (JC 16 9 0x8f18e18d18c18a18916a1691841))))
def j6:=al gM i0
def i4:Tabs:=((Index.flatten i0).map (bd true gM),[],[],[6,7,14,15,16,23,24,26,28,31,34,42,43,48,51,52],[0,2,3,4,10,11,12,17,19,21,27,29,32,54,56,58])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ji:aT true d7 db i4 :=
  aP (aF gN (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem hH:Cf d7 db i3 i4 41 16 16 j6:=ai gL ji (ae _ _) (by decide +kernel)
def ld:ck:=K 83 0x6f2639327c99393279264 64 682 [0x61440c2047a689e69648e28607de75c6da6585d65544d24503ce34c2ca248]
def i5:=F Wd 29 ((U 32 102 [0x39bb51ec]).take 6)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem j5:Lo d7 db 9:=by
  have f8:=S hH (nx:=B []) (nl:=0) (Z db 7) rfl rfl
  have q8:L db 8 i5:=(f8 i5 (Y ld 41 64 [0xb34938d288c2426300fc844200014a57ae3b65bdf6675d1ba6aa2b24a20adb7c34d72cd7531557ffffffffffffff]) (by decide +kernel))
  exact aw gL q8 (by decide +kernel)

def raw:Nat:=18438568050118246207
def wit:Circuit:=⟨[⟨.not,[0]⟩,⟨.and,[5,1]⟩,⟨.and,[2,1]⟩,⟨.or,[8,7]⟩,⟨.and,[6,4]⟩,⟨.and,[4,3]⟩,⟨.or,[10,9]⟩,⟨.or,[11,8]⟩,⟨.not,[12]⟩,⟨.and,[13,5]⟩,⟨.or,[15,14]⟩],16⟩
theorem legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (iA raw) 11 :=
  ⟨wit,legal,by decide,e9 legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (iA raw) t):11 ≤ t:=by
  by_contra! hlt
  exact dp (T:=raw) (Tp:=db) (V:=11) (p0:=0) (p1:=16) (p2:=17) (p3:=23)
    (by decide +kernel) (by decide +kernel) gL j5 h hlt
end PEqualNP.Outside.V_meta_128853__k11

theorem PEqualNP.Outside.V_meta_128853__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18438568050118246207 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18438568050118246207 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128853__k11.upper, PEqualNP.Outside.V_meta_128853__k11.lower⟩
