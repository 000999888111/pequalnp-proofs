import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_129082__k12
open PEqualNP.CircuitLowerBounds
abbrev aK:=BitVec 64
abbrev aT:=Fin 64
def zero:aK:=0
def dh:aK:=BitVec.allOnes 64
def fY (a:aK):aK := ~~~a
def bA (d:Nat) (a b:aK):aK :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def aJ (a:aK):Prop:=a ≠ zero ∧ a ≠ dh
def aL (u:Bool) (d:Nat):Prop:=d < 2 ∨ (u = true ∧ d < 4)
def dm (d:Nat):Nat:=if d = 2 then 3 else if d = 3 then 2 else d
theorem aM {u d} (h:aL u d):d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3):=by
  rcases h with h | ⟨h,j⟩
  · omega
  · have:d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3:=by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem fB {u d} (h:aL u d) (a b:aK):bA d a b = bA (dm d) b a:=by
  rcases aM h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp only [bA,dm,Nat.reduceEqDiff,ite_false,ite_true,BitVec.and_comm,BitVec.or_comm]
theorem hG {u d} (h:aL u d):aL u (dm d) ∧ dm (dm d) = d:=by
  rcases aM h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨Or.inl (by decide),rfl⟩
  · exact ⟨Or.inl (by decide),rfl⟩
  · refine ⟨Or.inr ⟨hu,by decide⟩,rfl⟩
  · refine ⟨Or.inr ⟨hu,by decide⟩,rfl⟩
def Live (u:Bool) (aC:aK):Nat → Finset aK → Prop
  | 0,S=>S = {aC} ∧ aJ aC
  | k + 1,S => ∃ (U:Finset aK) (a b:aK) (d:Nat),aL u d ∧ S = insert a (insert b U) ∧
      aJ a ∧ aJ b ∧ a ≠ b ∧
      bA d a b ∉ insert a (insert b U) ∧ Live u aC k (insert (bA d a b) U)
theorem Live.stop {u} {aC:aK} (hp:aJ aC):Live u aC 0 {aC}:=⟨rfl,hp⟩
theorem Live.binary {u} {aC:aK} {k:Nat} {U:Finset aK} {a b:aK} {d:Nat} (hd:aL u d)
    (ha:aJ a) (hb:aJ b) (hab:a ≠ b)
    (hfresh:bA d a b ∉ insert a (insert b U)) (tail:Live u aC k (insert (bA d a b) U)) :
    Live u aC (k + 1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {aC:aK} {bf : ∀ (k:Nat) (S:Finset aK),Live u aC k S → Prop}
    (stop : ∀ (hp:aJ aC),bf 0 {aC} (Live.stop hp))
    (binary : ∀ {k:Nat} {U:Finset aK} {a b:aK} {d:Nat} (hd:aL u d)
      (ha:aJ a) (hb:aJ b) (hab:a ≠ b)
      (hfresh:bA d a b ∉ insert a (insert b U)) (tail:Live u aC k (insert (bA d a b) U)),
      bf k (insert (bA d a b) U) tail →
      bf (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k:Nat} {S:Finset aK} (h:Live u aC k S):bf k S h:=by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩:=h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩:=h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma dv {u aC k S} (h:Live u aC k S) : ∀ a ∈ S,aJ a:=by
  induction h using Live.ind with
  | stop hp=>exact fun a ha=>(Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h=>ih a (Finset.mem_insert_of_mem h)⟩
private lemma hO {u aC k S} (h:Live u aC k S):S.card ≤ k + 1:=by
  induction h using Live.ind with
  | stop hp=>simp only [Finset.card_singleton,Nat.zero_add,Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu:bA d a b ∉ U:=fun hm=>hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1:=Finset.card_insert_le (a:=a) (s:=insert b U)
    have h2:=Finset.card_insert_le (a:=b) (s:=U)
    omega
def bit (i:aT) (a:aK):Bool:=a.getLsbD i.val
private lemma aZ (i):bit i zero = false:=by simp only [bit,zero];exact Nat.zero_testBit _
private lemma bq (i):bit i dh = true:=by simp only [bit,dh,BitVec.getLsbD_allOnes,i.isLt,decide_true]
private lemma co (i) (a:aK):bit i (fY a) = !(bit i a):=by simp only [bit,fY,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
private lemma bY (i d) (a b:aK):bit i (bA d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b):=by
  unfold bA
  split_ifs <;> simp only [bit,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
theorem aX {a b:aK} (h : ∀ i,bit i a = bit i b):a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj=>h ⟨j,hj⟩
def cr (u:Bool) (a:aK):aK:=if u && bit 0 a then fY a else a
theorem h6 (a:aK):cr false a = a:=rfl
theorem ku (a:aK):bit 0 (cr true a) = false:=by
  cases h:bit 0 a <;> simp only [cr,h,Bool.and_false,Bool.and_true,Bool.false_eq_true,ite_false,ite_true,co,Bool.not_true]
theorem gt {u} {a:aK} (h:bit 0 a = false):cr u a = a:=by simp only [cr,h,Bool.and_false,Bool.false_eq_true,ite_false]
theorem jx (a:aK):fY (fY a) = a:=by simp only [fY,BitVec.not_not]
theorem g4 (a:aK):cr true (fY a) = cr true a:=by
  cases h:bit 0 a <;> simp only [cr,co,h,Bool.not_false,Bool.not_true,Bool.and_true,Bool.and_false,Bool.false_eq_true,ite_true,ite_false,jx]
theorem gw {a:aK} (h:aJ (fY a)):aJ a:=by
  refine ⟨?_,?_⟩
  · rintro rfl;exact h.2 (by decide)
  · rintro rfl;exact h.1 (by decide)
theorem gx {u} {a:aK} (h:aJ (cr u a)):aJ a:=by
  unfold cr at h
  split at h
  · exact gw h
  · exact h
def bU (d:Bool) (a b:aK):=if d then a ||| b else a &&& b
theorem bR (i) (d:Bool) (a b:aK):bit i (bU d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b):=by cases d <;> [simp only [bU,bit,Bool.false_eq_true,ite_false,BitVec.getLsbD_and];simp only [bU,bit,ite_true,BitVec.getLsbD_or]]
theorem h7 (d:Bool) (a b:aK) :
    ∃ e,e < 4 ∧ cr true (bU d a b) = bA e (cr true a) (cr true b):=by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply aX
    intro i
    cases d <;> cases ha:bit 0 a <;> cases hb:bit 0 b <;>
      simp only [cr,bR,ha,hb,bY,co,Bool.and_true,Bool.and_false,
        Bool.or_false,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w:List aK) (g:Gate):aK :=
  let xs:=g.inputs.map (fun i=>w.getD i zero)
  match g.op with
  | .and=>xs.foldr (bU false) dh
  | .or=>xs.foldr (bU true) zero
  | .not=>fY (xs.headD zero)
  | _=>zero
def bO:List Gate → List aK → List aK
  | [],w=>w
  | g :: gs,w=>bO gs (w ++ [gv w g])
def aS (w:List aK) (v:aK):Prop:=v ∈ w ∨ ¬aJ v
def cJ (u:Bool) (w:List aK) (v:aK):Prop:=aS w (cr u v)
private lemma fC (a:aK) :
    bA 0 a dh = a ∧ bA 1 a zero = a ∧
    bA 0 a zero = zero ∧ bA 1 a dh = dh ∧
    bA 0 a a = a ∧ bA 1 a a = a ∧ bA 2 a a = zero ∧ bA 3 a a = zero ∧ bA 2 a zero = a ∧
    bA 3 zero a = a ∧ bA 2 zero a = zero ∧ bA 3 a zero = zero ∧ bA 0 zero a = zero ∧ bA 1 zero a = a ∧
    bA 0 dh a = a ∧ bA 1 dh a = dh:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply aX <;> intro i <;>
    simp only [bY,aZ,bq,Nat.reduceEqDiff,ite_false,ite_true,
      Bool.and_true,Bool.or_false,Bool.and_false,Bool.or_true,Bool.false_and,Bool.false_or,
      Bool.true_and,Bool.true_or,Bool.and_self,Bool.or_self,Bool.not_true,Bool.not_false,Bool.and_not_self,Bool.not_and_self]
private lemma jw:fY zero = dh ∧ fY dh = zero:=by decide
private lemma cR {w:List aK} {a:aK} (h:aS w a) :
    a = zero ∨ a = dh ∨ a ∈ w ∧ aJ a:=by
  by_cases hz:a = zero
  · exact Or.inl hz
  by_cases ho:a = dh
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x=>x ⟨hz,ho⟩),hz,ho⟩)
def cI (u:Bool) (w:List aK) (z:aK):Prop :=
  ∃ d a b,aL u d ∧ a ∈ w ∧ b ∈ w ∧ aJ a ∧ aJ b ∧ a ≠ b ∧ z = bA d a b
private lemma gD {u w a b} (d:Nat) (hd:aL u d) (ha:aS w a) (hb:aS w b)
    (no:u = true → a ≠ dh ∧ b ≠ dh) :
    aS w (bA d a b) ∨ cI u w (bA d a b):=by
  have rz:aS w zero:=Or.inr (fun h=>h.1 rfl)
  have ro:aS w dh:=Or.inr (fun h=>h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩:=fC a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩:=fC b
  by_cases he:a = b
  · subst b
    left
    rcases aM hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases cR ha with rfl | rfl | ⟨ham,hap⟩
  · left
    rcases aM hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases aM hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases cR hb with rfl | rfl | ⟨hbm,hbp⟩
  · left
    rcases aM hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases aM hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d,a,b,hd,ham,hbm,hap,hbp,he,rfl⟩
theorem dL (a:aK):cr true a ≠ dh:=by
  intro h
  have:=ku a
  rw [h,bq] at this
  exact Bool.noConfusion this
theorem eN {u w a b} (d:Bool) (ha:cJ u w a) (hb:cJ u w b) :
    cJ u w (bU d a b) ∨ cI u w (cr u (bU d a b)):=by
  cases u
  · have e:bU d a b = bA (if d then 1 else 0) a b:=by cases d <;> rfl
    have h:=gD (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h=>Bool.noConfusion h)
    unfold cJ
    simp only [h6] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩:=h7 d a b
    unfold cJ
    rw [eq]
    exact gD e (Or.inr ⟨rfl,he⟩) ha hb (fun _=>⟨dL a,dL b⟩)
theorem bV {u w} {v:aK} (h:v = zero ∨ v = dh):cJ u w v:=by
  refine Or.inr fun hp => ?_
  have:=gx hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma c8 {u} (w:List aK) (i:Nat):cJ u (w.map (cr u)) (w.getD i zero):=by
  simp only [List.getD_eq_getElem?_getD]
  cases h:w[i]? with
  | none=>exact bV (Or.inl rfl)
  | some a=>exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem jA {w a} (h:cJ true w a):cJ true w (fY a):=by
  unfold cJ
  rwa [g4]
def aU (g:Gate):Bool:=match g.op with
  | .not=>true
  | _=>false
private lemma il (u:Bool) (w:List aK) (g:Gate)
    (h:g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono:u = false → aU g = false) :
    cJ u (w.map (cr u)) (gv w g) ∨ (aU g = false ∧ cI u (w.map (cr u)) (cr u (gv w g))):=by
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩:=h
  have prim (d:Bool):cJ u (w.map (cr u)) ((l.map (fun i=>w.getD i zero)).foldr (bU d) (if d then zero else dh)) ∨
      cI u (w.map (cr u)) (cr u ((l.map (fun i=>w.getD i zero)).foldr (bU d) (if d then zero else dh))):=by
    have unit (v:aK):bU d v (if d then zero else dh) = v:=by
      apply aX
      intro i
      cases d <;> [simp only [ite_false,Bool.false_eq_true,bR,bq,Bool.and_true];simp only [ite_true,bR,aZ,Bool.or_false]]
    cases l with
    | nil=>exact Or.inl (bV (by cases d <;> [exact Or.inr rfl;exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (c8 w i)
      | cons j l =>
        cases l with
        | cons a l=>simp only [List.length_cons] at hl;omega
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact eN d (c8 w i) (c8 w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h=>⟨rfl,h⟩)
  · exact (prim true).imp id (fun h=>⟨rfl,h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil=>exact bV (Or.inr (by simp only [gv,List.map_nil,List.headD_nil,jw]))
    | cons i l=>exact jA (c8 w i)
private lemma eO {u aC} {w:List aK} {z:aK} {k S c} (h:Live u aC k S)
    (hz:aS w z ∨ (c = 1 ∧ cI u w z)) (sub : ∀ a ∈ S,a ∈ w ++ [z]) :
    ∃ k' S',k' ≤ k + c ∧ Live u aC k' S' ∧ ∀ a ∈ S',a ∈ w:=by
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
        let U:=S.erase (bA d a b)
        have ht:Live u aC k (insert (bA d a b) U):=(Finset.insert_erase hm).symm ▸ h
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
private lemma jE {u aC} (gs:List Gate) (w:List aK)
    (legal : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono:u = false → ∀ g ∈ gs,aU g = false)
    (hp:aJ aC) (hout:aC ∈ (bO gs w).map (cr u)) :
    ∃ k S,k ≤ gs.countP (fun g => !aU g) ∧ Live u aC k S ∧ ∀ a ∈ S,a ∈ w.map (cr u):=by
  induction gs generalizing w with
  | nil=>exact ⟨0,{aC},Nat.zero_le _,Live.stop hp,fun a ha=>by rw [Finset.mem_singleton.mp ha];exact hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩:=ih (w ++ [gv w g]) (fun a ha=>legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha=>mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep:=il u w g (legal g (List.mem_cons_self ..)) (fun hu=>mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : aS (w.map (cr u)) (cr u (gv w g)) ∨
        ((if aU g then 0 else 1) = 1 ∧ cI u (w.map (cr u)) (cr u (gv w g))) :=
      rep.imp id (fun h=>⟨by simp only [h.1,Bool.false_eq_true,ite_false],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩:=eO ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn:aU g <;> simp only [hn,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] at hl ⊢ <;> omega
private lemma ie (i) (w:List aK) (j:Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero):=by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none=>exact (aZ _).symm
  | some a=>rfl
private lemma kA (i) (g:Gate) (w:List aK)
    (hg:g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j=>(w.map (bit i)).getD j false):=by
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [gv,ie]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil=>exact bq _
    | cons a l ih =>
      change bit i (bU false _ _) = (_ && _)
      rw [bR];exact congrArg (fun x=>bit i (w.getD a zero) && x) ih
  · induction l with
    | nil=>exact aZ _
    | cons a l ih =>
      change bit i (bU true _ _) = (_ || _)
      rw [bR];exact congrArg (fun x=>bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (fY zero) = !false
      rw [co,aZ]
    | cons a l=>exact co _ _
private lemma eZ (gs:List Gate) (i) (w:List aK)
    (hg : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) :
    (bO gs w).map (bit i) =
    gs.foldl (fun (l:List Bool) g=>l ++ [g.op.eval (g.inputs.map fun j=>l.getD j false)]) (w.map (bit i)):=by
  induction gs generalizing w with
  | nil=>rfl
  | cons g gs ih =>
    change (bO gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha=>hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,kA i g w (hg g (List.mem_cons_self ..))]
abbrev ay (R:Type):=R → Bool
def fA {R} (a:ay R):ay R:=fun r => !(a r)
def aH {R} (isOr:Bool) (a b:ay R):ay R :=
  if isOr then fun r=>a r || b r else fun r=>a r && b r
def dl {R} (d:Nat) (a b:ay R):ay R :=
  if d = 0 then aH false a b else if d = 1 then aH true a b else
    if d = 2 then aH false a (fA b) else aH false (fA a) b
def ao {R} (a:ay R):Prop := ∃ b:Bool,a = fun _=>b
noncomputable def bN {R} (a:ay R):Nat:=by
  classical exact if ao a then 1 else 0
noncomputable def dS {R} (xs:List (ay R)):Nat:=(xs.map bN).sum
def D {R} (u:Bool) (ky:List (ay R)) (v:ay R):Prop :=
  v ∈ ky ∨ ao v ∨ (u = true ∧ fA v ∈ ky)
def ec {R} (u:Bool) (ky xs:List (ay R)) := ∀ a ∈ xs,D u ky a
def Reach {R} (u:Bool) (ah:List (ay R)):Nat → List (ay R) → Prop
  | 0,b=>b = ah
  | p + 1,c => ∃ (op:Bool) (ab:List (ay R)) (a b:ay R),Reach u ah p ab ∧ D u ab a ∧
      D u ab b ∧ c = aH op a b :: ab
theorem Reach.start {R u} {ah:List (ay R)}:Reach u ah 0 ah:=rfl
theorem Reach.two {R u} {ah:List (ay R)} {p ab a b} (op:Bool) (h:Reach u ah p ab)
    (ha:D u ab a) (hb:D u ab b):Reach u ah (p + 1) (aH op a b :: ab) :=
  ⟨op,ab,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {ah:List (ay R)} {bf : ∀ p ab,Reach u ah p ab → Prop}
    (start:bf 0 ah Reach.start)
    (two : ∀ {p ab a b} (op:Bool) (h:Reach u ah p ab) (ha:D u ab a)
      (hb:D u ab b),bf p ab h →
      bf (p + 1) (aH op a b :: ab) (Reach.two op h ha hb))
    {p ab} (h:Reach u ah p ab):bf p ab h:=by
  induction p generalizing ab with
  | zero=>obtain rfl:=h;exact start
  | succ p ih=>obtain ⟨op,ab,a,b,h,ha,hb,rfl⟩:=h;exact two op h ha hb (ih h)
def aI {α:Type} (qp:Bool) (x:α) (xs:List α):=if qp then x :: xs else xs
def Run {R} (u:Bool) (bw:ay R):Nat → List (ay R) → Prop
  | 0,zs=>List.Perm [bw] zs
  | s + 1,zs => ∃ (op:Nat) (ka kb:Bool) (a b:ay R) (aj:List (ay R)),aL u op ∧ (a :: b :: aj).Perm zs ∧
      Run u bw s (dl op a b :: aI ka a (aI kb b aj))
theorem Run.stop {R u} {bw:ay R}:Run u bw 0 [bw]:=List.Perm.refl _
theorem Run.perm {R u} {bw:ay R} {s:Nat} {xs zs:List (ay R)} (p:xs.Perm zs)
    (h:Run u bw s xs):Run u bw s zs:=by
  cases s with
  | zero=>exact List.Perm.trans h p
  | succ s=>obtain ⟨op,ka,kb,a,b,aj,hd,q,h⟩:=h;exact ⟨op,ka,kb,a,b,aj,hd,q.trans p,h⟩
theorem Run.two {R u} {bw:ay R} {s:Nat} {a b:ay R} {aj:List (ay R)} (op:Nat) (hd:aL u op) (ka kb:Bool)
    (h:Run u bw s (dl op a b :: aI ka a (aI kb b aj))):Run u bw (s + 1) (a :: b :: aj) :=
  ⟨op,ka,kb,a,b,aj,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {bw:ay R} {bf : ∀ s ws,Run u bw s ws → Prop}
    (stop:bf 0 [bw] Run.stop)
    (perm : ∀ {s xs zs} (p:List.Perm xs zs) (h:Run u bw s xs),bf s xs h → bf s zs (Run.perm p h))
    (two : ∀ {s a b aj} (op:Nat) (hd:aL u op) (ka kb:Bool) (h:Run u bw s (dl op a b :: aI ka a (aI kb b aj))),
      bf s _ h → bf (s + 1) (a :: b :: aj) (Run.two op hd ka kb h))
    {s ws} (h:Run u bw s ws):bf s ws h:=by
  induction s generalizing ws with
  | zero=>exact perm h Run.stop stop
  | succ s ih=>obtain ⟨op,ka,kb,a,b,aj,hd,p,h⟩:=h;exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem ck {R} (a:ay R) (xs):dS (a :: xs) = bN a + dS xs:=by simp only [dS,List.map_cons,List.sum_cons]
theorem eo {R} (a:ay R) (xs) (k:Bool):dS xs ≤ dS (aI k a xs):=by
  cases k;exact Nat.le_refl _;exact Nat.le_add_left ..
theorem bP {R} {a:ay R} (h:ao a):ao (fA a):=by obtain ⟨v,rfl⟩:=h;exact ⟨!v,rfl⟩
theorem ci {R} (a:ay R):fA (fA a) = a:=by funext r;simp only [fA,Bool.not_not]
theorem fD {R} (a:ay R):bN (fA a) = bN a:=by
  have:ao (fA a) ↔ ao a:=⟨fun h=>ci a ▸ bP h,bP⟩
  by_cases h:ao a
  · simp only [bN,h,this.mpr h,ite_true]
  · simp only [bN,h,show ¬ao (fA a) from fun x=>h (this.mp x),ite_false]
theorem bz {R u} {ab:List (ay R)} {a} (hu:u = true) (h:D u ab a):D u ab (fA a):=by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(ci a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (bP h))
  · exact Or.inl h
theorem ef {R} {a b:ay R} (op) (h:ao a) (g:ao b):ao (aH op a b):=by
  obtain ⟨v,rfl⟩:=h;obtain ⟨w,rfl⟩:=g;cases op <;> exact ⟨_,rfl⟩
theorem eg {R u} (op) {a b:ay R} {ab}
    (h:ao a ∨ ao b) (ha:D u ab a) (hb:D u ab b):D u ab (aH op a b):=by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false,by funext x;simp only [aH,Bool.false_eq_true,ite_false,Bool.false_and]⟩)
    · simpa only [aH,Bool.false_eq_true,ite_false,Bool.true_and] using hb
    · simpa only [aH,ite_true,Bool.false_or] using hb
    · exact Or.inr (Or.inl ⟨true,by funext x;simp only [aH,ite_true,Bool.true_or]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false,by funext x;simp only [aH,Bool.false_eq_true,ite_false,Bool.and_false]⟩)
    · simpa only [aH,Bool.false_eq_true,ite_false,Bool.and_true] using ha
    · simpa only [aH,ite_true,Bool.or_false] using ha
    · exact Or.inr (Or.inl ⟨true,by funext x;simp only [aH,ite_true,Bool.or_true]⟩)
theorem bn {R u} {ab v} (w:ay R) (h:D u ab v):D u (w :: ab) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem f0 {R u} (ah:List (ay R)) {p ab a b} (op) (hp:Reach u ah p ab)
    (ha:D u ab a) (hb:D u ab b) :
    ∃ q aw,Reach u ah q aw ∧ D u aw (aH op a b) ∧
      (∀ v,D u ab v → D u aw v) ∧ q + bN a + bN b ≤ p + 1 + bN (aH op a b):=by
  classical
  by_cases c:ao a ∨ ao b
  · refine ⟨p,ab,hp,eg op c ha hb,fun _ h=>h,?_⟩
    by_cases ca:ao a <;> by_cases cb:ao b
    · simp only [bN,ca,cb,ef op ca cb,ite_true];omega
    · simp only [bN,ca,cb,ite_true,ite_false];omega
    · simp only [bN,ca,cb,ite_true,ite_false];omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬ao a:=fun h=>c (Or.inl h)
    have cb : ¬ao b:=fun h=>c (Or.inr h)
    refine ⟨p + 1,_,Reach.two op hp ha hb,Or.inl (List.mem_cons_self ..),fun _ h=>bn _ h,?_⟩
    simp only [bN,ca,cb,ite_false];omega
theorem dZ {R u} {ab:List (ay R)} {d a b} (hd:aL u d) (ha:D u ab a) (hb:D u ab b) :
    ∃ op x y,dl d a b = aH op x y ∧ D u ab x ∧ D u ab y ∧ bN x = bN a ∧ bN y = bN b:=by
  rcases aM hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,fA b,rfl,ha,bz hu hb,rfl,fD b⟩
  · exact ⟨false,fA a,b,rfl,bz hu ha,hb,fD a,rfl⟩
theorem fE {R u} (ah:List (ay R)) {p ab a b} (d) (hd:aL u d) (hp:Reach u ah p ab)
    (ha:D u ab a) (hb:D u ab b) :
    ∃ q aw,Reach u ah q aw ∧ D u aw (dl d a b) ∧
      (∀ v,D u ab v → D u aw v) ∧ q + bN a + bN b ≤ p + 1 + bN (dl d a b):=by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩:=dZ hd ha hb
  rw [e,← cx,← cy]
  exact f0 ah op hp hx hy
theorem db {α:Type} {k:Bool} {x a:α} {xs} (h:x ∈ aI k a xs):x = a ∨ x ∈ xs:=by
  cases k;exact Or.inr h;exact List.mem_cons.mp h
theorem dt {R u} {bw:ay R} (nc : ¬ao bw) {s ws}
    (h:Run u bw s ws) (ah:List (ay R)) {p ab}
    (hp:Reach u ah p ab) (hs:ec u ab ws) :
    ∃ q aw,Reach u ah q aw ∧ D u aw bw ∧ q + dS ws ≤ p + s:=by
  classical
  induction h using Run.ind generalizing p ab with
  | stop=>exact ⟨p,ab,hp,hs _ (List.mem_cons_self ..),by simp only [dS,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,bN,nc,ite_false];omega⟩
  | perm eq _ ih =>
    have im:ec u ab _:=fun v hv=>hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩:=ih hp im
    exact ⟨q,W,hW,hv,by simpa only [dS,← (eq.map bN).sum_eq] using hl⟩
  | @two s a b aj op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩:=fE ah op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht:ec u T (dl op a b :: aI ka a (aI kb b aj)):=by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v;apply hs
        rcases db hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (db hh))
    obtain ⟨q,W,hW,hv,hl⟩:=ih hT ht
    have dQ:=eo a (aI kb b aj) ka
    have hlen' := eo b aj kb
    rw [ck] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [ck,ck]
    omega
def af (a:aK):ay aT:=fun r=>bit r a
def bM (f:ay aT):aK:=(BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bi (f:ay aT) (r:aT):bit r (bM f) = f r:=by
  simp only [bit,bM,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn,r.isLt,dite_true,Option.getD_some]
theorem ch (v:aK):bM (af v) = v:=by
  apply BitVec.eq_of_getLsbD_eq;intro j hj;exact bi (af v) ⟨j,hj⟩
theorem ek (f:ay aT):af (bM f) = f:=by funext r;exact bi f r
theorem kv (a:aK):af (fY a) = fA (af a):=by funext r;exact co _ _
theorem g5 (d:Nat) (a b:aK):af (bA d a b) = dl d (af a) (af b):=by
  funext r;simp only [af,bY,dl];split_ifs <;> rfl
theorem fI {α β:Type} (f:α → β) (d:Bool) (a:α) (l:List α) :
    (aI d a l).map f = aI d (f a) (l.map f):=by cases d <;> rfl
theorem cE {α:Type} (k:Bool) (a:α) (l:List α)
    (hn:l.Nodup) (ha:a ∉ l):(aI k a l).Nodup:=by cases k;exact hn;exact List.nodup_cons.mpr ⟨ha,hn⟩
theorem c9 (k:Bool) (a:aK) (l:List aK) :
    (aI k a l).toFinset = if k then insert a l.toFinset else l.toFinset:=by cases k;rfl;exact List.toFinset_cons ..
private lemma bZ (a b:aK) (U:Finset aK) :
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
theorem fG {u} {T:aK} {k S} (h:Live u T k S) (v:List aK)
    (hv:v.Nodup) (eqv:v.toFinset = S):Run u (af T) k (v.map af):=by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq:[T].Perm v:=by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv;rw [eqv];ext x;simp only [List.mem_toFinset,List.mem_singleton,Finset.mem_singleton]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let aj:=((U.erase a).erase b).toList
    let ka:=decide (a ∈ U)
    let kb:=decide (b ∈ U)
    let mid:=aI kb b aj
    let tail:=aI ka a mid
    have er:aj.toFinset = (U.erase a).erase b:=Finset.toList_toFinset _
    have ar:a ∉ aj:=fun h=>Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br:b ∉ aj:=fun h=>Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
    have hr:aj.Nodup:=Finset.nodup_toList _
    have bm:=cE kb b aj hr br
    have am:a ∉ mid:=by
      cases h:kb
      · dsimp only [mid,aI];rw [h];exact ar
      · dsimp only [mid,aI];rw [h];intro hm;exact (List.mem_cons.mp hm).elim hab ar
    have nd:=cE ka a mid bm am
    have ht:tail.toFinset = U:=by
      change (aI ka a (aI kb b aj)).toFinset = U
      rw [c9,c9,er]
      exact bZ a b U
    have hf:bA d a b ∉ tail:=fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress:=ih (bA d a b :: tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by rw [List.toFinset_cons,ht])
    change Run _ _ _ ((bA d a b :: aI ka a (aI kb b aj)).map af) at progress
    rw [List.map_cons,fI,fI,g5] at progress
    have perm:(a :: b :: aj).Perm v:=by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm=>(List.mem_cons.mp hm).elim hab ar,List.nodup_cons.mpr ⟨br,hr⟩⟩) hv
      rw [List.toFinset_cons,List.toFinset_cons,er,eqv]
      ext j
      simp only [Finset.mem_insert,Finset.mem_erase]
      exact ⟨fun h=>h.elim (fun ha' => Or.inl ha') (fun h=>h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h=>Or.inr (Or.inr h.2.2))),
             fun h=>h.elim (fun ha' => Or.inl ha') (fun h=>h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj=>if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb',ha',hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem h9 (f:ay aT):bM (fA f) = fY (bM f):=by
  rw [← ch (fY (bM f)),kv,ek]
theorem fV (d:Bool) (f g:ay aT):bM (aH d f g) = bU d (bM f) (bM g):=by
  apply aX;intro r;rw [bi,bR,bi,bi];cases d <;> rfl
theorem ce {u} {ab:List (ay aT)} {a} (h:D u ab a) :
    cJ u ((ab.map bM).map (cr u)) (bM a):=by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply bV
    cases b
    · exact Or.inl (aX fun i=>(bi _ i).trans (aZ i).symm)
    · exact Or.inr (aX fun i=>(bi _ i).trans (bq i).symm)
  · have:=h9 a
    refine Or.inl ?_
    rw [← g4,← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem d9 {u} {ah:List (ay aT)} {p ab}
    (h:Reach u ah p ab) {T k S} (run:Live u T k S)
    (sub : ∀ a ∈ S,a ∈ (ab.map bM).map (cr u)) :
    ∃ l V,l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V,a ∈ (ah.map bM).map (cr u):=by
  induction h using Reach.ind generalizing k S with
  | start=>exact ⟨k,S,by omega,run,sub⟩
  | @two p ab a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,fV] at sub
    have rep:=eN d (ce ha) (ce hb)
    obtain ⟨k',S',hk,run',sub'⟩:=eO (c:=1) run (rep.imp id (fun h=>⟨rfl,h⟩))
      (fun a hm=>(List.mem_cons.mp (sub a hm)).elim (fun e=>List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l,V,hl,hr,hs⟩:=ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def aW (a:aK):Bool := !(bit 0 a)
theorem g3 {u} {w:List aK} (h:w.all aW = true):w.map (cr u) = w:=by
  have e:w.map (cr u) = w.map id:=by
    apply List.map_congr_left
    intro a ha
    exact gt (by have hw:=List.all_eq_true.mp h a ha;simp only [aW,Bool.not_eq_true'] at hw;exact hw)
  rw [e,List.map_id]
theorem gy {u} {ah:List aK} {p ab T} (hp:aJ T) (nT:aW T = true) (nR:ah.all aW = true)
    (h:Reach u (ah.map af) p ab) (hit:D u ab (af T)) :
    ∃ k S,k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S,a ∈ ah:=by
  have hm:=ce hit
  rw [ch] at hm
  unfold cJ at hm
  rw [gt (by simp only [aW,Bool.not_eq_true'] at nT;exact nT)] at hm
  have mem:=hm.resolve_right (fun hn=>hn hp)
  obtain ⟨l,V,hl,hr,hs⟩:=d9 h (Live.stop hp) (fun a ha=>by rw [Finset.mem_singleton.mp ha];exact mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e:(ah.map af).map bM = ah:=by simp only [List.map_map,Function.comp_def,ch,List.map_id']
  rw [e,g3 nR] at hs
  exact hs
theorem bL {u T k S} (h:Live u T k S) {r s:aT}
    (diff:bit r T ≠ bit s T) : ∃ a ∈ S,bit r a ≠ bit s a:=by
  induction h using Live.ind with
  | stop hp=>exact ⟨_,Finset.mem_singleton_self _,diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩:=ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq:bit r a = bit s a
      · refine ⟨b,Finset.mem_insert_of_mem (Finset.mem_insert_self ..),?_⟩
        intro beq
        exact hd (by rw [bY,bY,aeq,beq])
      · exact ⟨a,Finset.mem_insert_self ..,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩
theorem df {u T k S} (h:Live u T k S) (ah:List aK) (a:aK)
    (sub : ∀ v ∈ S,v ∈ ah) (r s:aT) (diff:bit r T ≠ bit s T)
    (isolated : ∀ v ∈ ah,v ≠ a → bit r v = bit s v):a ∈ S:=by
  obtain ⟨v,hv,hd⟩:=bL h diff
  by_cases veq:v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem cL {u T k S} (h:Live u T k S) (none:u = false) {r s:aT}
    (pos:bit r T = true) (negRow:bit s T = false) : ∃ a ∈ S,bit r a = true ∧ bit s a = false:=by
  induction h using Live.ind with
  | stop hp=>exact ⟨_,Finset.mem_singleton_self _,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩:=ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bY] at hp hn
      subst none
      rcases aM hd with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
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
def kH (u:Bool) (ah:List aK) (T:aK) (L:Nat):Prop :=
  ∀ p ab,Reach u (ah.map af) p ab → D u ab (af T) → L ≤ p
def ak (u:Bool) (T:aK) (cap:Nat) (S:Finset aK):Prop := ∀ k,k ≤ cap → ¬Live u T k S
def di (T:aK) (ah:List aK) (a:aK):Prop :=
  ∃ r s:aT,bit r T ≠ bit s T ∧ ∀ v ∈ ah,v ≠ a → bit r v = bit s v
theorem dn {u ah T L} (hp:aJ T) (nT:aW T = true) (nR:ah.all aW = true)
    (essential : ∀ a ∈ ah,di T ah a)
    (noRun:ak u T L ah.toFinset):kH u ah T (L + 1):=by
  intro p ab h ha
  obtain ⟨k,S,hk,run,hs⟩:=gy hp nT nR h ha
  have he:ah.toFinset = S:=by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩:=essential _ hm
    exact df run ah a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem bT {v:aK} (hv:aJ v) : ¬ao (af v):=by
  rintro ⟨b,h⟩
  have hr:cJ false [] v:=by
    apply bV
    cases b
    · exact Or.inl (aX fun i=>(congrFun h i).trans (aZ i).symm)
    · exact Or.inr (aX fun i=>(congrFun h i).trans (bq i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a:Nat):aK:=BitVec.ofNat 64 a
def bB:Nat:=18446744073709551615
def fv (w p:Nat):Bool:=Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem gC (w p:Nat):fv w p = w.testBit p:=by
  unfold fv
  rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
def fw (w m:Nat):Bool := !(Nat.beq (Nat.land w m) 0)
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
theorem aA (r:aT) (a:Nat):bit r (W a) = a.testBit r.val:=by
  unfold bit W;rw [BitVec.getLsbD_ofNat];simp only [r.isLt,decide_true,Bool.true_and]
theorem aD (a b i:Nat):(Nat.land a b).testBit i = (a.testBit i && b.testBit i):=Nat.testBit_and ..
theorem bC (a b i:Nat):(Nat.lor a b).testBit i = (a.testBit i || b.testBit i):=Nat.testBit_or ..
theorem cB (a b i:Nat):(Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i):=Nat.testBit_xor ..
theorem kt {a b:Nat} (h:a ≠ b):Nat.beq a b = false:=by
  cases e:Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem cd (w p:Nat):fw w (Nat.pow 2 p) = w.testBit p:=by
  unfold fw
  cases hw:w.testBit p
  · have hz:Nat.land w (Nat.pow 2 p) = 0:=Nat.eq_of_testBit_eq fun i=>by
      rw [aD,show Nat.pow 2 p = 2 ^ p from rfl,Nat.testBit_two_pow,Nat.zero_testBit]
      by_cases hi:p = i
      · subst hi;rw [hw];rfl
      · simp only [hi,decide_false,Bool.and_false]
    rw [hz];rfl
  · have hnz:Nat.land w (Nat.pow 2 p) ≠ 0:=by
      intro hz
      have htb:=congrArg (fun z=>z.testBit p) hz
      rw [aD,show Nat.pow 2 p = 2 ^ p from rfl,Nat.testBit_two_pow,decide_eq_true rfl,Bool.and_true,hw,Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [kt hnz];rfl
theorem ib (o a b:Nat):W (nb o a b) = bA o (W a) (W b):=by
  apply aX;intro r;rw [bY,aA,aA,aA]
  by_cases h0:o = 0
  · subst h0;exact aD a b _
  by_cases h1:o = 1
  · subst h1;exact bC a b _
  by_cases h2:o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [cB,aD];cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb;rw [kt h0,kt h1,kt h2];simp only [Bool.cond_false,h0,h1,h2,ite_false]
    rw [cB,aD];cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem ig (u:Bool) (o:Nat) (h:(u || Nat.blt o 2) = true) : ∃ e,aL u e ∧ ∀ a b,bA o a b = bA e a b:=by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _=>rfl⟩;simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h:o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _=>rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0:o ≠ 0:=by omega
      have h1:o ≠ 1:=by omega
      have h2:o ≠ 2:=by omega
      simp only [bA,h0,h1,h2,Nat.reduceEqDiff,ite_false]
theorem mN:W bB = dh:=by
  apply aX;intro r;rw [aA,bq];revert r;decide +kernel
theorem kI {a b:Nat} (ha:a < 2 ^ 64) (hb:b < 2 ^ 64) (h:W a = W b):a = b:=by
  have:=congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def bg (R:List Nat):List aK:=R.map fun i=>W (xN i)
def g9 (u:Bool) (R:List Nat) (T L:Nat):Prop:=kH u (bg R) (W T) L
def bo (T:Nat) (R:List Nat) (E:List (Nat × Nat × Nat)):Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (bg R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e=>decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i=>i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev nG (T:Nat) (R:List Nat):Prop :=
  T < 2 ^ 64 ∧ aW (W T) = true ∧ (bg R).Nodup ∧ (bg R).all aW = true ∧
  (∀ a ∈ bg R,di (W T) (bg R) a) ∧ aJ (W T)
theorem bQ {T R E} (h:bo T R E = true):nG T R:=by
  simp only [bo,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩:=h
  have ess : ∀ a ∈ bg R,di (W T) (bg R) a:=by
    intro a ha
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e,hem,rfl⟩:=List.mem_map.mp hi
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩:=he e hem
    refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,?_,?_⟩
    · rw [aA,aA];intro eq;simp only [eq,bne_self_eq_false,Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hv
      rw [aA,aA]
      have:=h4 j hj
      simp only [Bool.or_eq_true,beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT,?_,nd,?_,ess,?_⟩
  · have:bit 0 (W T) = false:=(aA 0 T).trans h0;simp only [aW,this,Bool.not_false]
  · rw [List.all_eq_true];intro a ha;obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    have:bit 0 (W (xN i)) = false:=(aA 0 _).trans (by have hp:=pr i hi;cases he:(xN i).testBit 0;exact he;rw [he] at hp;exact Bool.noConfusion hp)
    simp only [aW,this,Bool.not_false]
  · cases R with
    | nil=>exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r,s,hd,_⟩:=ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh;rw [hh,aZ,aZ] at hd;exact hd rfl
      · intro hh;rw [hh,bq,bq] at hd;exact hd rfl
theorem nK {u T R E K} (hB:bo T R E = true) (h:ak u (W T) K (bg R).toFinset) :
    g9 u R T (K + 1):=by
  have b:=bQ hB
  exact dn b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem eS : ∀ (i:Fin 6) (q:Fin 64),(xN i.val).testBit q.val = q.val.testBit i.val:=by
  intro i;fin_cases i <;> decide +kernel
def ba (ws:List aK) (a b:aK) (d:Nat) (ka kb:Bool):List aK :=
  bA d a b :: aI ka a (aI kb b ((ws.erase a).erase b))
theorem em {l:List aK} (h:l.Nodup) (a:aK):(l.erase a).toFinset = l.toFinset.erase a:=by
  ext x;simp only [List.mem_toFinset,h.mem_erase_iff,Finset.mem_erase]
theorem hF {u} {T:aK} {cap:Nat} {ws:List aK} (hn:ws.Nodup) (out:T ∉ ws)
    (twoStep : ∀ a ∈ ws,∀ b ∈ ws,∀ d,aL u d → ∀ ka kb,a ≠ b → bA d a b ∉ ws →
      aJ (bA d a b) → (ba ws a b d ka kb).length ≤ cap →
      ak u T (cap - 1) (ba ws a b d ka kb).toFinset) :
    ak u T cap ws.toFinset:=by
  classical
  intro k hk h
  generalize he:ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp=>exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am:a ∈ ws:=List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm:b ∈ ws:=List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh:bA d a b ∉ ws:=fun h=>hf (he ▸ List.mem_toFinset.mpr h)
    have hz:=dv tail _ (Finset.mem_insert_self _ _)
    let ka:=decide (a ∈ U)
    let kb:=decide (b ∈ U)
    let aj:=(ws.erase a).erase b
    have er:aj.toFinset = (ws.toFinset.erase a).erase b:=by
      rw [show aj = (ws.erase a).erase b by rfl,em (hn.erase _) b,em hn a]
    have her:((insert a (insert b U)).erase a).erase b = (U.erase a).erase b:=by
      ext j;simp only [Finset.mem_erase,Finset.mem_insert]
      exact ⟨fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,hj.elim (fun h=>absurd h haj) (fun h=>h.elim (fun h=>absurd h hbj) id)⟩,
             fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,Or.inr (Or.inr hj)⟩⟩
    have ke:(aI ka a (aI kb b aj)).toFinset = U:=by
      rw [c9,c9,er,he,her]
      exact bZ a b U
    have rn:aj.Nodup:=(hn.erase _).erase _
    have ar:a ∉ aj:=fun h=>(hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br:b ∉ aj:=(hn.erase a).not_mem_erase
    have nk:=cE kb b aj rn br
    have ax:a ∉ aI kb b aj:=by cases hkb:kb;exact ar;simp only [aI,ite_true,List.mem_cons,not_or];exact ⟨hab,ar⟩
    have nd:(ba ws a b d ka kb).Nodup:=by
      refine List.nodup_cons.mpr ⟨?_,cE ka a _ nk ax⟩
      intro h;exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq:(ba ws a b d ka kb).toFinset = insert (bA d a b) U:=by
      change (bA d a b :: aI ka a (aI kb b aj)).toFinset = _;rw [List.toFinset_cons,ke]
    have sc:=hO tail
    have len:(ba ws a b d ka kb).length ≤ cap:=by rw [← List.toFinset_card_of_nodup nd,eq];omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def fr (u:Bool) (o:Nat):Bool:=u || Nat.blt o 2
def bl (b:Bool):Nat:=bif b then 1 else 0
def bE (aj:List Nat) (a b z:Nat) (ka kb:Bool):List aK:=W z :: aI ka (W a) (aI kb (W b) (aj.map W))
def mem1 (z:Nat) (l:List Nat):Bool:=l.any fun x=>Nat.beq x z
def be (aj:List Nat) (a b z:Nat) (ka kb:Bool):List Nat :=
  z :: (bif ka then a :: (bif kb then b :: aj else aj) else bif kb then b :: aj else aj)
theorem d1 (aj:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((be aj a b z ka kb).map W).toFinset = (bE aj a b z ka kb).toFinset:=by
  ext v;cases ka <;> cases kb <;> simp only [be,bE,aI,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,List.mem_map]
theorem gd (aj:List Nat) (a b z:Nat) (ka kb:Bool) :
    (be aj a b z ka kb).length = (bE aj a b z ka kb).length:=by
  cases ka <;> cases kb <;> simp only [be,bE,aI,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.length_cons,List.length_map]
theorem ge {aj:List Nat} {a b z x:Nat} {ka kb:Bool} (hx:x ∈ be aj a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ aj:=by
  cases ka <;> cases kb <;> simp only [be,Bool.cond_false,Bool.cond_true,List.mem_cons] at hx
  · exact hx.elim (fun h=>Or.inl h) (fun h=>Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h)))))
theorem hL {aj:List Nat} {a b z:Nat} {ka kb:Bool} (nk:(bE aj a b z ka kb).Nodup) :
    ((be aj a b z ka kb).map W).Nodup:=by
  apply List.dedup_eq_self.mp;apply (List.dedup_sublist _).eq_of_length
  have c1:((be aj a b z ka kb).map W).toFinset.card = (bE aj a b z ka kb).length:=by
    rw [d1,List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1;rw [c1,List.length_map,gd]
def pJ:List α → Nat → Option α
  | [],_=>none
  | x :: _,0=>some x
  | _ :: xs,n + 1=>pJ xs n
theorem fq : ∀ {l:List α} {n:Nat} {x:α},pJ l n = some x → x ∈ l
  | [],_,_,h=>by cases h
  | _ :: _,0,_,h=>by cases h;exact List.mem_cons_self ..
  | _ :: _,_ + 1,_,h=>List.mem_cons_of_mem _ (fq h)
def mO:List Nat → Bool
  | []=>true
  | [x]=>Nat.blt x (2 ^ 64)
  | x :: y :: l=>Nat.blt x y && mO (y :: l)
theorem ic {l:List Nat} (h:mO l = true):l.Pairwise (· < ·) ∧ ∀ x ∈ l,x < 2 ^ 64:=by
  induction l with
  | nil=>exact ⟨List.Pairwise.nil,fun _ h=>by cases h⟩
  | cons x l ih =>
    cases l with
    | nil=>simp only [mO,Nat.blt_eq] at h;exact ⟨List.pairwise_singleton _ _,fun v hv=>by rw [List.mem_singleton.mp hv];exact h⟩
    | cons y l =>
      simp only [mO,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩:=ih h.2
      have hy:=List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_,i1⟩,fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
theorem hA {l:List Nat} (h:mO l = true):l.Nodup ∧ (l.map W).Nodup:=by
  obtain ⟨h1,h2⟩:=ic h
  have nd:l.Nodup:=h1.imp (fun h=>Nat.ne_of_lt h)
  refine ⟨nd,nd.map_on fun x hx y hy e=>kI (h2 x hx) (h2 y hy) e⟩
def dj (u:Bool) (T k:Nat) (Ws:List (List Nat)):Prop :=
  ∀ s ∈ Ws,ak u (W T) k (s.map W).toFinset
theorem fZ (u T k):dj u T k []:=fun _ h=>by cases h
private lemma bj {z:Nat} {s:List Nat} (hnot0:W z ≠ zero) (hnot1:W z ≠ dh) (hfresh:W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z bB || mem1 z s) = false:=by
  cases h:Nat.beq z 0 || Nat.beq z bB || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0];rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf];exact mN))
    · obtain ⟨y,hy,e⟩:=List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e];exact List.mem_map_of_mem hy))
theorem ag {u R T E K W'} (hB:bo T R E = true) (hI:dj u T K W')
    (h:W'.contains (R.map xN) = true):g9 u R T (K + 1):=by
  apply nK hB
  simp only [List.contains_eq_mem,decide_eq_true_eq] at h
  have:=hI (R.map xN) h
  simpa only [bg,List.map_map,Function.comp_def] using this
def ad {R S:Type} (rows:S → R) (a:ay R):ay S:=fun r=>a (rows r)
theorem el {R S:Type} (rows:S → R) (k:Bool) (a:ay R) (ws) :
    (aI k a ws).map (ad rows) = aI k (ad rows a) (ws.map (ad rows)):=by cases k <;> rfl
theorem cS {R S:Type} (rows:S → R) (d) (a b:ay R) :
    ad rows (dl d a b) = dl d (ad rows a) (ad rows b):=by unfold dl;split_ifs <;> rfl
theorem fs {R S:Type} {u} (rows:S → R) {bw s ws} (h:Run u bw s ws) :
    Run u (ad rows bw) s (ws.map (ad rows)):=by
  induction h using Run.ind with
  | stop=>exact Run.stop
  | perm p _ ih=>exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih=>simp only [List.map_cons,el,cS] at ih ⊢;exact Run.two op hd ka kb ih
theorem dT {R S:Type} {u} (rows:S → R) {bw s ws} (h:Run u bw s ws)
    (nc : ¬ao (ad rows bw)) {ah:List (ay S)} {p ab L}
    (hp:Reach u ah p ab) (hs:ec u ab (ws.map (ad rows)))
    (hl : ∀ q bs,Reach u ah q bs → D u bs (ad rows bw) → L ≤ q) :
    L + dS (ws.map (ad rows)) ≤ p + s:=by
  obtain ⟨q,bs,hq,ht,hle⟩:=dt nc (fs rows h) ah hp hs
  have hqle:=hl q bs hq ht
  omega
abbrev X:=Nat × Nat × List Nat × Bool
def cC (u:Bool) (R:List Nat) (T:Nat) (s:X):Prop :=
  (∃ (f:aT → aT) (ah:List aK),(∀ r,bit (f r) (W s.1) = true) ∧
    (∀ a ∈ bg R,D u (ah.map af) (ad f (af a))) ∧
    ¬ao (ad f (af (W T))) ∧
    ∀ p ab,Reach u (ah.map af) p ab → D u ab (ad f (af (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1,v ∈ R
def av (u:Bool) (d:Nat) (P:List Nat) (v:Nat):Bool :=
  let m:=Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x=>Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v:Nat):Nat :=
  let m:=Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def fT (d:Nat):List Nat → Nat
  | []=>0
  | v :: l=>Nat.add (cn d v) (fT d l)
def gf (u:Bool) (P:List Nat):List (Nat × Nat × Nat) → List Nat
  | []=>P
  | c :: cs=>gf u (bif fr u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def fF (d:Nat) (vs:List Nat):List Nat:=vs.map fun v=>Nat.land (xN v) d
abbrev RF (f:aT → aT) (v:Nat):ay aT:=ad f (af (W v))
def PS (u:Bool) (f:aT → aT) (ab:List (ay aT)) (P:List Nat):Prop := ∀ v ∈ P,D u ab (RF f v)
theorem cA (f:aT → aT) (v:Nat) (r:aT):RF f v r = v.testBit (f r).val:=aA _ _
theorem dW {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (v:Nat):RF f (Nat.land v d) = RF f v:=by
  funext r;have h:=dom r;rw [aA] at h;rw [cA,cA]
  have:(Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val):=Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem ft {f:aT → aT}:RF f 0 = fun _=>false:=by funext r;rw [cA];exact Nat.zero_testBit _
theorem jB {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true):RF f d = fun _=>true:=by funext r;exact dom r
theorem gB {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (m:Nat):RF f (Nat.xor d m) = fA (RF f m):=by
  funext r;have h:=dom r;rw [aA] at h;change RF f (Nat.xor d m) r = !(RF f m r);rw [cA,cA]
  have:(Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)):=Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem ij {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (v:Nat):cn d v ≤ bN (RF f v):=by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c:ao (RF f v):=by
      rw [← dW dom v];rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,ft];exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,jB dom];exact ⟨true,rfl⟩
    simp only [bN,c,↓reduceIte];exact Nat.le_refl 1
theorem nH {u} {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {ab P v} (hP:PS u f ab P)
    (h:av u d P v = true):D u ab (RF f v):=by
  simp only [av,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true] at h
  rw [← dW dom v]
  rcases h with (h | h) | ⟨x,hx,h | ⟨hu,h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h,ft];exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,jB dom];exact Or.inr (Or.inl ⟨true,rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h];exact hP x hx
  · have e:=hP x hx;rw [Nat.eq_of_beq_eq_true h,gB dom] at e
    have e' := bz hu e;rwa [ci] at e'
theorem jy {u} {f:aT → aT} {ah ab p P} (o a b:Nat) (ho:fr u o = true) (hr:Reach u ah p ab) (hP:PS u f ab P)
    (ha:D u ab (RF f a)) (hb:D u ab (RF f b)) :
    ∃ aw,Reach u ah (p + 1) aw ∧ PS u f aw P ∧ D u aw (RF f (nb o a b)) ∧ ∀ v,D u ab v → D u aw v:=by
  obtain ⟨e,he,heq⟩:=ig u o ho
  have hn:RF f (nb o a b) = dl e (RF f a) (RF f b):=by unfold RF;rw [ib,heq,g5,cS]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩:=dZ (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv=>bn _ (hP v hv),?_,fun v hv=>bn _ hv⟩
  rw [hn,e1];exact Or.inl (List.mem_cons_self ..)
theorem gE {u} {f:aT → aT} {ab P} (hP:PS u f ab P) (i:Nat):D u ab (RF f (P.getD i 0)):=by
  rw [List.getD_eq_getElem?_getD]
  cases h:P[i]? with
  | none=>exact Or.inr (Or.inl ⟨false,ft⟩)
  | some a=>exact hP a (List.mem_of_getElem? h)
theorem hR {u} {f:aT → aT} {ah} (cs:List (Nat × Nat × Nat)) {ab p P} (hr:Reach u ah p ab)
    (hP:PS u f ab P) : ∃ aw,Reach u ah (p + cs.length) aw ∧ PS u f aw (gf u P cs):=by
  induction cs generalizing ab p P with
  | nil=>exact ⟨ab,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ aw,Reach u ah (p + 1) aw ∧ PS u f aw (bif fr u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P):=by
      cases ho:fr u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv=>bn _ (hP v hv)⟩
      · obtain ⟨aw,h1,h2,h3,_⟩:=jy c.1 _ _ ho hr hP (gE hP c.2.1) (gE hP c.2.2)
        refine ⟨aw,h1,fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv];exact h3
    obtain ⟨aw,h1,this⟩:=big
    obtain ⟨out,o1,o2⟩:=ih h1 this
    exact ⟨out,by rw [List.length_cons,show p + (cs.length + 1) = p + 1 + cs.length by omega];exact o1,o2⟩
abbrev bS:=Nat × Nat × Nat × List Nat
def cD (u:Bool) (d v:Nat):Nat :=
  let nv:=Nat.xor d v
  if u && Nat.blt nv v then nv else v
def avD (u:Bool) (d:Nat) (P:List Nat) (m:Nat):Bool :=
  P.contains (cD u d m)
def cp (u:Bool) (d:Nat) (P:List Nat):List Nat → Nat → Option Nat
  | [],acc=>some acc
  | v :: vs,acc =>
    let m:=Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then cp u d P vs (Nat.add acc 1)
    else if avD u d P m then cp u d P vs acc
    else none
def du (d:Nat) (ka:Bool) (a:Nat):Nat:=bif ka then cn d a else 0
def eX (u:Bool) (k:Nat) (aj:List Nat) (a b z:Nat) (ka kb:Bool) (c:bS):Bool :=
  match cp u c.1 c.2.2.2 aj 0 with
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
theorem cU {u} {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {ab P} (hP:PS u f ab P) {v}
    (h:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    D u ab (RF f v):=by
  have hp:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) = true ∨
      avD u d P (Nat.land v d) = true:=by
    simpa only [Bool.or_eq_true] using h
  rcases hp with hc | ha
  · exact nH dom hP (by unfold av;dsimp only;rw [hc,Bool.true_or])
  · have hm:cD u d (Nat.land v d) ∈ P:=by
      simpa only [avD,List.contains_eq_mem,decide_eq_true_eq] using ha
    have got:=hP _ hm
    rw [← dW dom v]
    unfold cD at got
    dsimp only at got
    split at got
    · rename_i hn
      rw [gB dom] at got
      simp only [Bool.and_eq_true] at hn
      have out:=bz hn.1 got
      rwa [ci] at out
    · exact got
theorem cV {u} {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {ab P} (hP:PS u f ab P) :
    ∀ (l:List Nat) (acc s0:Nat),cp u d P l acc = some s0 →
      (∀ v ∈ l,D u ab (RF f v)) ∧ acc + fT d l = s0
  | [],acc,s0,h=>by
    simp only [cp,Option.some.injEq] at h
    exact ⟨fun _ hv=>(by cases hv),by rw [fT,Nat.add_zero];exact h⟩
  | v :: vs,acc,s0,h=>by
    unfold cp at h;dsimp only at h
    cases hc:Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc,Bool.false_eq_true,↓reduceIte] at h
      cases ha:avD u d P (Nat.land v d)
      · simp only [ha,Bool.false_eq_true,↓reduceIte] at h;cases h
      · simp only [ha,↓reduceIte] at h
        obtain ⟨ih1,ih2⟩:=cV dom hP vs acc s0 h
        refine ⟨fun x hx => ?_,?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact cU dom hP (by rw [ha,Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (fT d vs)) = s0
          rw [hc];simp only [Bool.cond_false,Nat.add_eq,Nat.zero_add];exact ih2
    · simp only [hc,↓reduceIte] at h
      obtain ⟨ih1,ih2⟩:=cV dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_,?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact cU dom hP (by rw [hc,Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (fT d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true,Nat.add_eq] at ih2 ⊢
        omega
theorem kE {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (l:List Nat) :
    fT d l ≤ dS (l.map (RF f)):=by
  induction l with
  | nil=>exact Nat.le_refl 0
  | cons v l ih=>rw [List.map_cons,ck];exact Nat.add_le_add (ij dom v) ih
theorem en {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (ka:Bool) (a:Nat) (l:List (ay aT)) :
    du d ka a + dS l ≤ dS (aI ka (RF f a) l):=by
  cases ka
  · simp only [du,aI,Bool.cond_false,Bool.false_eq_true,ite_false,Nat.zero_add,Nat.le_refl]
  · exact Nat.add_le_add_right (ij dom a) _
theorem gG (f:aT → aT) (aj:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((bE aj a b z ka kb).map af).map (ad f) =
      RF f z :: aI ka (RF f a) (aI kb (RF f b) (aj.map (RF f))):=by
  cases ka <;> cases kb <;> simp only [bE,aI,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.map_map,Function.comp_def,RF]
def jD (u:Bool) (_R:List Nat) (T:Nat) (c:bS):Prop :=
  ∃ (f:aT → aT) (ah:List aK) (ab:List (ay aT)),(∀ r,bit (f r) (W c.1) = true) ∧
    ¬ao (ad f (af (W T))) ∧ Reach u (ah.map af) c.2.2.1 ab ∧ PS u f ab c.2.2.2 ∧
    ∀ p ab,Reach u (ah.map af) p ab → D u ab (ad f (af (W T))) → c.2.1 ≤ p
theorem hD {u R T c k aj a b o ka kb} (hc:jD u R T c) (ho:fr u o = true)
    (nd:(bE aj a b (nb o a b) ka kb).Nodup)
    (h:eX u k aj a b (nb o a b) ka kb c = true) :
    ak u (W T) k (bE aj a b (nb o a b) ka kb).toFinset:=by
  obtain ⟨f,ah,ab,dom,nc,hr,hP,lo⟩:=hc
  unfold eX at h
  cases hr0:cp u c.1 c.2.2.2 aj 0 with
  | none=>rw [hr0] at h;exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h;dsimp only at h
    obtain ⟨h1,hs0⟩:=cV dom hP aj 0 s0 hr0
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
        (fT c.1 aj + cn c.1 (nb o a b)) + (du c.1 ka a + du c.1 kb b):=by
      have e1:(bif cz then 1 else 0) = cn c.1 (nb o a b):=rfl
      have e2:(bif ka && ca then 1 else 0) = du c.1 ka a:=by cases ka <;> rfl
      have e3:(bif kb && cb then 1 else 0) = du c.1 kb b:=by cases kb <;> rfl
      rw [← hs0,e1,e2,e3];omega
    have key : ∃ q bank',Reach u (ah.map af) q bank' ∧ PS u f bank' c.2.2.2 ∧ D u bank' (RF f (nb o a b)) ∧
        (∀ v,D u ab v → D u bank' v) ∧
        k + q < c.2.1 + ((fT c.1 aj + cn c.1 (nb o a b)) + (du c.1 ka a + du c.1 kb b)):=by
      cases hz:cz || avD u c.1 c.2.2.2 mz
      · simp only [hz,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,Nat.blt_eq] at h
        obtain ⟨⟨ha',hb'⟩,hlt⟩:=h
        obtain ⟨aw,n1,n2,n3,n4⟩:=jy o a b ho hr hP (cU dom hP ha') (cU dom hP hb')
        refine ⟨_,aw,n1,n2,n3,n4,?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz,↓reduceIte,Nat.blt_eq] at h
        refine ⟨_,ab,hr,hP,cU dom hP hz,fun _ h=>h,?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q,bank',r1,r2,r3,hadv,r4⟩:=key
    intro k' hk run
    have supp:ec u bank' (((bE aj a b (nb o a b) ka kb).map af).map (ad f)):=by
      rw [gG]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ aI kb (RF f b) (aj.map (RF f)),D u bank' v:=by
        intro v hv
        cases kb
        · obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv;exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact cU dom r2 (hkb rfl)
          · obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv;exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact cU dom r2 (hka rfl)
        · exact kb' v hv
    have cY:=dT f (fG run _ nd rfl) nc r1 supp lo
    rw [gG,ck] at cY
    have m1:=en dom ka a (aI kb (RF f b) (aj.map (RF f)))
    have m2:=en dom kb b (aj.map (RF f))
    have m3:=kE dom aj
    have m4:=ij dom (nb o a b)
    omega
def aG (u:Bool) (Z:List X) (c:Nat × List (Nat × Nat × Nat)):bS :=
  let s:=Z.getD c.1 (0,0,[],false)
  (s.1,s.2.1,c.2.length,(gf u (fF s.1 s.2.2.1) c.2).map (cD u s.1))
theorem eY {u d} {f:aT → aT} {ab P} (dom : ∀ r,bit (f r) (W d) = true)
    (hP:PS u f ab P):PS u f ab (P.map (cD u d)):=by
  intro v hv
  obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv
  unfold cD
  dsimp only
  split
  · rename_i hn
    rw [gB dom]
    simp only [Bool.and_eq_true] at hn
    exact bz hn.1 (hP x hx)
  · exact hP x hx
theorem al {u R T} {Z:List X} {C:List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z,cC u R T s)
    (hC:C.all (fun c=>Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (aG u Z),jD u R T c:=by
  intro c hc
  obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hc
  have hi:q.1 < Z.length:=by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm:Z.getD q.1 (0,0,[],false) ∈ Z:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi];exact List.getElem_mem hi
  obtain ⟨⟨f,ah,dom,base,nc,lo⟩,hv⟩:=hZ _ hm
  have ps:PS u f (ah.map af) (fF (Z.getD q.1 (0,0,[],false)).1 (Z.getD q.1 (0,0,[],false)).2.2.1):=by
    intro v hv'
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hv'
    rw [dW dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨ab,b1,b2⟩:=hR q.2 (Reach.start (u:=u) (ah:=ah.map af)) ps
  exact ⟨f,ah,ab,dom,nc,by simpa only [aG,Nat.zero_add] using b1,
    by simpa only [aG] using eY dom b2,lo⟩
def bv (f:aT → aT) (a:aK):=bM fun r=>bit (f r) a
theorem aY (f:aT → aT) (a:aK) (r:aT):bit r (bv f a) = bit (f r) a:=bi _ _
theorem gz (f:aT → aT) (d:Nat) (a b:aK):bv f (bA d a b) = bA d (bv f a) (bv f b):=by
  apply aX;intro r;simp only [aY,bY]
theorem gA (f:aT → aT) (onto:Function.Surjective f):Function.Injective (bv f):=by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩:=onto ⟨j,hj⟩
  have he:=congrArg (bit r) h
  change bit ⟨j,hj⟩ a = bit ⟨j,hj⟩ b
  rw [aY,aY,hr] at he
  exact he
theorem dr (f:aT → aT):bv f zero = zero ∧ bv f dh = dh:=by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (aY f zero ⟨j,hj⟩).trans ((aZ _).trans (aZ ⟨j,hj⟩).symm)
  · exact (aY f dh ⟨j,hj⟩).trans ((bq _).trans (bq ⟨j,hj⟩).symm)
theorem fH {u T k S} (h:Live u T k S) (f:aT → aT) (onto:Function.Surjective f) :
    Live u (bv f T) k (S.image (bv f)):=by
  have inj:=gA f onto
  obtain ⟨fz,fo⟩:=dr f
  have pp (v) (p:aJ v):aJ (bv f v) :=
    ⟨fun e=>p.1 (inj (e.trans fz.symm)),fun e=>p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp=>simp only [Finset.image_singleton];exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh:bv f (bA d a b) ∉ (insert a (insert b U)).image (bv f):=by
      intro hm;obtain ⟨v,hv,eq⟩:=Finset.mem_image.mp hm;exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,gz] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh=>hab (inj hh)) fresh ih
def jG:Nat → Nat
  | 0=>2459565876494606882 | 1=>868082074056920076 | 2=>67555025218437360
  | 3=>280375465148160 | _=>4294901760
def jH:Nat → Nat
  | 0=>4919131752989213764 | 1=>3472328296227680304 | 2=>1080880403494997760
  | 3=>71776119077928960 | _=>281470681743360
def nI:Nat → Nat
  | 0=>11068046444225730969 | 1=>14106333703424951235 | 2=>17298308644996116495
  | 3=>18374687579166474495 | _=>18446462598732906495
def dg:Nat → Nat | 0=>1 | 1=>2 | 2=>4 | 3=>8 | _=>16
def cm (i v:Nat):Nat :=
  Nat.lor (Nat.lor (Nat.land v (nI i)) (Nat.land v (jG i) <<< dg i)) (Nat.land v (jH i) >>> dg i)
def g7 (i:Nat) (r:aT):aT :=
  if (jG i).testBit r.val then Fin.ofNat 64 (r.val + dg i) else
    if (jH i).testBit r.val then Fin.ofNat 64 (r.val - dg i) else r
def eR (i:Nat) (r:aT):Prop :=
  ((nI i).testBit r.val = true ∧ (g7 i r).val = r.val ∧ (decide (dg i ≤ r.val) && (jG i).testBit (r.val - dg i)) = false ∧ (jH i).testBit (dg i + r.val) = false) ∨
  ((nI i).testBit r.val = false ∧ dg i ≤ r.val ∧ (g7 i r).val = r.val - dg i ∧ (jG i).testBit (r.val - dg i) = true ∧ (jH i).testBit (dg i + r.val) = false) ∨
  ((nI i).testBit r.val = false ∧ (g7 i r).val = dg i + r.val ∧ (decide (dg i ≤ r.val) && (jG i).testBit (r.val - dg i)) = false ∧ (jH i).testBit (dg i + r.val) = true)
theorem cW : ∀ (i:Fin 5) (r:aT),eR i.val r ∧ g7 i.val (g7 i.val r) = r:=by
  unfold eR;decide +kernel
theorem dX (i:Nat) (hi:i < 5) (v:Nat):W (cm i v) = bv (g7 i) (W v):=by
  apply aX;intro r;rw [aA,aY,aA]
  have e:(cm i v).testBit r.val = (((v.testBit r.val && (nI i).testBit r.val) ||
      (decide (dg i ≤ r.val) && (v.testBit (r.val - dg i) && (jG i).testBit (r.val - dg i)))) ||
      (v.testBit (dg i + r.val) && (jH i).testBit (dg i + r.val))):=by
    have s1:((Nat.land v (jG i) <<< dg i).testBit r.val) =
        (decide (dg i ≤ r.val) && (Nat.land v (jG i)).testBit (r.val - dg i)):=by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (jG i))
    have s2:((Nat.land v (jH i) >>> dg i).testBit r.val) =
        (Nat.land v (jH i)).testBit (dg i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (jH i))
    unfold cm;rw [bC,bC,s1,s2,aD,aD,aD]
  rw [e]
  rcases (cW ⟨i,hi⟩ r).1 with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩
  · change (g7 i r).val = r.val at h2;rw [h2];simp only [] at h1 h3 h4;rw [h1,h4]
    cases hd:decide (dg i ≤ r.val) <;> simp only [hd,Bool.false_and,Bool.true_and] at h3 ⊢
    · simp only [Bool.and_true,Bool.and_false,Bool.or_false]
    · rw [h3];simp only [Bool.and_false,Bool.or_false,Bool.and_true]
  · change (g7 i r).val = r.val - dg i at h3;rw [h3];simp only [] at h1 h2 h4 h5;rw [h1,h4,h5,decide_eq_true h2]
    simp only [Bool.and_false,Bool.and_true,Bool.true_and,Bool.false_or,Bool.or_false]
  · change (g7 i r).val = dg i + r.val at h2;rw [h2];simp only [] at h1 h3 h4;rw [h1,h4]
    cases hd:decide (dg i ≤ r.val) <;> simp only [hd,Bool.false_and,Bool.true_and] at h3 ⊢
    · simp only [Bool.and_false,Bool.false_or,Bool.and_true]
    · rw [h3];simp only [Bool.and_false,Bool.false_or,Bool.and_true]
def bI (l:List Nat) (v:Nat):Nat:=l.foldl (fun v i=>cm i v) v
theorem eM : ∀ (l:List Nat) (_hl : ∀ i ∈ l,i < 5) {a b:Nat},W (bI l a) = W (bI l b) → W a = W b
  | [],_,_,_,h=>h
  | i :: l,hl,a,b,h=>by
    have hi:i < 5:=hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
    have e:W (cm i a) = W (cm i b):=eM l hl' h
    rw [dX i hi a,dX i hi b] at e
    apply aX;intro r
    have e' := congrArg (bit (g7 i r)) e
    rw [aY,aY,(cW ⟨i,hi⟩ r).2] at e'
    exact e'
def fU (T:Nat) (l:List Nat):Bool:=l.all (fun i=>Nat.blt i 5) && Nat.beq (bI l T) T
theorem gu {u T k} (l:List Nat) (hT:fU T l = true) (s:List Nat)
    (h:ak u (W T) k ((s.map (bI l)).map W).toFinset):ak u (W T) k (s.map W).toFinset:=by
  simp only [fU,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hT
  have hp : ∀ (l:List Nat) (hl : ∀ i ∈ l,i < 5) (T:Nat) (s:List Nat)
      (h:ak u (W (bI l T)) k ((s.map (bI l)).map W).toFinset),
      ak u (W T) k (s.map W).toFinset:=by
    intro l
    induction l with
    | nil=>intro _ _ s hs;rw [show (s.map (bI [])) = s from List.map_id s] at hs;exact hs
    | cons i l ih =>
      intro hl T s h
      have hi:i < 5:=hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
      have hs' : ak u (W (cm i T)) k ((s.map (cm i)).map W).toFinset:=by
        apply ih hl' (cm i T) (s.map (cm i))
        have e1:(s.map (cm i)).map (bI l) = s.map (bI (i :: l)):=by rw [List.map_map];rfl
        have e2:bI l (cm i T) = bI (i :: l) T:=rfl
        rw [e1,e2];exact h
      intro k' hk run
      have onto:Function.Surjective (g7 i):=fun r=>⟨g7 i r,(cW ⟨i,hi⟩ r).2⟩
      have r2:=fH run (g7 i) onto
      rw [← dX i hi T] at r2
      apply hs' k' hk
      have e:((s.map (cm i)).map W).toFinset = (s.map W).toFinset.image (bv (g7 i)):=by
        ext v;simp only [List.mem_toFinset,List.mem_map,Finset.mem_image,exists_exists_and_eq_and,dX i hi]
      rw [e];exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2];exact h
abbrev pM:=Nat × Nat × Nat × Nat × Nat × Nat
abbrev ia:=Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def bF (q:pM):ia :=
  let ep0:=Nat.pow 2 q.1
  let en0:=Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1),ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0,Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0,Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def nJ (T:Nat) (q:pM):Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  fv T q.1 && fv T q.2.2.2.1 && fv T q.2.2.2.2.2 &&
  !(fv T q.2.1) && !(fv T q.2.2.1) && !(fv T q.2.2.2.2.1)
theorem cK (x y:Nat) (h:x &&& y = 0):x + y = x ^^^ y:=by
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
theorem dY (a b:Nat):b - (a &&& b) = (a &&& b) ^^^ b:=by
  have h0:(a &&& b) &&& ((a &&& b) ^^^ b) = 0:=by
    apply Nat.eq_of_testBit_eq;intro i
    simp only [Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1:(a &&& b) ^^^ ((a &&& b) ^^^ b) = b:=by
    apply Nat.eq_of_testBit_eq;intro i
    simp only [Nat.testBit_xor,Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd:=cK (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
theorem cc {a b K:Nat} (ha:a < 2 ^ K):Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem bJ (a b i:Nat):(Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)):=by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he:=dY b a
  rw [he,Nat.testBit_xor,Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem dN {K v:Nat}:Nat.sub (2 ^ K - 1) v < 2 ^ K:=by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos:0 < 2 ^ K:=Nat.two_pow_pos K
  omega
theorem eU {K v:Nat} (hv:v < 2 ^ K):Nat.land (2 ^ K - 1) v = v:=by
  apply Nat.eq_of_testBit_eq;intro i
  rw [aD,Nat.testBit_two_pow_sub_one]
  by_cases hi:i < K
  · simp only [hi,decide_true,Bool.true_and]
  · have hv0:v.testBit i = false:=Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi,hv0,decide_false,Bool.false_and]
theorem dO {K v:Nat} (hv:v < 2 ^ K) {i:Nat} (hi:i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i):=by
  conv_lhs=>rw [← eU hv]
  rw [bJ,Nat.testBit_two_pow_sub_one]
  simp only [hi,decide_true,Bool.true_and]
theorem bK {K m:Nat} (hm:m < 2 ^ K) (hne:Nat.beq m (2 ^ K - 1) = false) :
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
theorem dc (N:Nat) : ∀ (m x:Nat),x < 2 ^ N → Nat.mul x (aV N m) < 2 ^ (m * N)
  | 0,x,_=>by simp only [aV,Nat.zero_mul,Nat.pow_zero];exact Nat.zero_lt_one
  | m + 1,x,hx=>by
    have ih:=dc N m x hx
    change x * (1 + aV N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm x (aV N m),Nat.succ_mul,Nat.pow_add,Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1:x * aV N m + 1 ≤ 2 ^ (m * N):=ih
    calc x + aV N m * x * 2 ^ N < 2 ^ N + aV N m * x * 2 ^ N:=Nat.add_lt_add_right hx _
      _ = aV N m * x * 2 ^ N + 2 ^ N:=Nat.add_comm _ _
      _ = (x * aV N m + 1) * 2 ^ N:=by rw [Nat.mul_comm (aV N m) x,Nat.add_mul,Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N:=Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N):=Nat.mul_comm _ _
theorem dd (N:Nat) : ∀ (m x:Nat),x < 2 ^ N → ∀ i j,i < m → j < N →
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
      exact dd N m x hx i' j (by omega) hj
def bu (bX bd:Nat) (w:Nat):List Nat → Nat
  | []=>0
  | m :: ms=>Nat.lor (bif fw w m then bX else 0) (Nat.mul (bu bX bd w ms) bd)
theorem fP (N w:Nat) : ∀ P:List Nat,
    bu (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | []=>by simp only [List.map_nil,bu,List.length_nil,Nat.zero_mul,Nat.pow_zero,Nat.lt_one_iff]
  | p :: ps=>by
    have ih:=fP N w ps
    simp only [List.map_cons,bu,List.length_cons,Nat.succ_mul,cd]
    apply Nat.or_lt_two_pow
    · have h1:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N:=by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N;exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change bu (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem fQ (N w:Nat) : ∀ (P:List Nat) i j (hi:i < P.length) (_hj:j < N),
    (bu (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [],_,_,hi,_=>by simp only [List.length_nil,Nat.not_lt_zero] at hi
  | p :: ps,i,j,hi,hj=>by
    simp only [List.map_cons,bu,bC,cd]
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
      have im:i' * N + N + j - N = i' * N + j:=by omega
      rw [im]
      exact fQ N w ps i' j (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hi;exact hi) hj
def aB (w:Nat):List Nat → Nat
  | []=>0
  | m :: ms=>Nat.lor (bif fw w m then 1 else 0) (Nat.mul (aB w ms) 2)
theorem cw (w:Nat) : ∀ Q:List Nat,aB w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | []=>by simp only [List.map_nil,aB,List.length_nil,Nat.pow_zero,Nat.lt_one_iff]
  | q :: qs=>by
    have ih:=cw w qs
    simp only [List.map_cons,aB,List.length_cons,Nat.pow_succ,cd]
    change ((bif w.testBit q then 1 else 0) ||| (aB w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1:(bif w.testBit q then 1 else 0) < 2 ^ 1:=by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ];exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem dM (w:Nat) : ∀ (Q:List Nat) j (hj:j < Q.length),
    (aB w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [],_,hj=>by simp only [List.length_nil,Nat.not_lt_zero] at hj
  | q :: qs,j,hj=>by
    simp only [List.map_cons,aB,bC,cd]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2:(Nat.mul (aB w (qs.map (Nat.pow 2))) 2).testBit 0 = false:=by
        change (aB w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show aB w (qs.map (Nat.pow 2)) * 2 = aB w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm,Nat.testBit_shiftLeft]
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
      change (aB w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show aB w (qs.map (Nat.pow 2)) * 2 = aB w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm,Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp,Bool.true_and,Nat.add_sub_cancel]
      exact dM w qs j' (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hj;exact hj)
theorem d2 {T k:Nat} {uB:Bool} {P Q l:List Nat} {mask:Nat}
    (hP:P.all (fun p=>Nat.blt p 64 && T.testBit p) = true)
    (hQ:Q.all (fun q=>Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt:mask < 2 ^ (P.length * Q.length))
    (hne:Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi:i < P.length) (_hj:j < Q.length),∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    ak uB (W T) k (l.map W).toFinset:=by
  obtain ⟨idx,hidx,htb⟩:=bK hlt hne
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
  · obtain ⟨v,hv,hvp,hvq⟩:=cL run rfl (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
      (by rw [aA];exact hpi.2) (by rw [aA];exact hqj.2)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [aA] at hvp hvq
    have hwx:=hw0 x hx
    simp only [hvp,hvq,Bool.not_true,Bool.false_or] at hwx;exact Bool.noConfusion hwx
  · obtain ⟨v,hv,hne'⟩:=bL run (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
      (by rw [aA,aA,hpi.2,hqj.2];decide)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne';rw [aA,aA];exact hw0 x hx
abbrev Index (α:Type):=BinaryTree (Sum (List α) Nat)
abbrev Index.leaf (xs:List α):Index α := .node (.inl xs) .nil .nil
abbrev Index.branch (mid:Nat) (left right:Index α):Index α := .node (.inr mid) left right
def dp:Nat → Nat → List α → Index α
  | 0,_,xs=>Index.leaf xs
  | fuel + 1,n,xs =>
    if Nat.ble n 8 then Index.leaf xs else
      let mid:=Nat.div n 2
      Index.branch mid (dp fuel mid (xs.take mid)) (dp fuel (Nat.sub n mid) (xs.drop mid))
def bx (l:List α):Index α:=dp 16 l.length l
def c7:Index α → Nat → Option α
  | .nil,_=>none
  | .node (.inl xs) _ _,i=>pJ xs i
  | .node (.inr mid) l r,i=>if Nat.blt i mid then c7 l i else c7 r (Nat.sub i mid)
def Index.flatten:Index α → List α
  | .nil=>[]
  | .node (.inl xs) _ _=>xs
  | .node (.inr _) left right=>Index.flatten left ++ Index.flatten right
theorem cM {fx:Index α} {i:Nat} {x:α} (h:c7 fx i = some x) :
    x ∈ Index.flatten fx:=by
  induction fx generalizing i with
  | nil=>contradiction
  | node tag left right hl hr =>
    cases tag with
    | inl xs=>exact fq h
    | inr mid =>
      simp only [c7] at h
      split at h
      · exact List.mem_append_left _ (hl h)
      · exact List.mem_append_right _ (hr h)
abbrev Tabs:=List bS × List pM × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t:Tabs):List bS:=t.1
def Tabs.kws (t:Tabs):List pM:=t.2.1
def Tabs.perms (t:Tabs):List (List Nat):=t.2.2.1
def Tabs.mts (t:Tabs):List Nat:=t.2.2.2.1
def Tabs.xts (t:Tabs):List Nat:=t.2.2.2.2
def e9 (u:Bool) (k n0 n1 nl:Nat) (cuts:Index bS) (_kwms:Index ia)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (aj:List Nat) (a b z:Nat) (ka kb:Bool) (i:Nat):Bool :=
  bif Nat.blt i n0 then (match c7 cuts i with
    | some c=>eX u k aj a b z ka kb c
    | none=>false)
  else
    let d:=Nat.sub i n1
    match pJ perms (Nat.div d nl),c7 nx (Nat.mod d nl) with
    | some l,some s =>
      let kd:=be aj a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w=>mem1 w s) else kd.all (fun w=>mem1 (bI l w) s))
    | _,_=>false
def aP:List (Nat × Nat × Nat × Nat) → List Nat
  | []=>[0]
  | (_,_,_,kw) :: ws=>match aP ws with | []=>[kw] | sf :: sfs=>Nat.lor kw sf :: sf :: sfs
def cZ (u:Bool) (aE k rlen n0 n1 nl:Nat) (cuts:Index bS) (aO:Index ia)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (I aF:List Nat) (a b z:Nat) (ka kb:Bool) (m:Nat) (hs:List Nat):Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m aE) then some hs
  else match hs with
    | h :: hs' => if e9 u k n0 n1 nl cuts aO perms nx (I ++ aF) a b z ka kb h then some hs' else none
    | []=>none
def aQ (u:Bool) (aE k rlen n0 n1 nl:Nat) (cuts:Index bS) (aO:Index ia)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (a b z cN dU aq kz:Nat) (I aF hs:List Nat):Option (List Nat) :=
  let m0:=Nat.lor aq kz
  match cZ u aE k rlen n0 n1 nl cuts aO perms nx I aF a b z true true (Nat.lor m0 (Nat.lor cN dU)) hs with
  | none=>none
  | some hs1 =>
  match cZ u aE k rlen n0 n1 nl cuts aO perms nx I aF a b z true false (Nat.lor m0 cN) hs1 with
  | none=>none
  | some hs2 =>
  match cZ u aE k rlen n0 n1 nl cuts aO perms nx I aF a b z false true (Nat.lor m0 dU) hs2 with
  | none=>none
  | some hs3 =>
  cZ u aE k rlen n0 n1 nl cuts aO perms nx I aF a b z false false m0 hs3
def bH (u:Bool) (aE k rlen n0 n1 nl:Nat) (cuts:Index bS) (aO:Index ia)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (a ua va cN b ub vb dU aq:Nat) (I aF hs:List Nat):Option (List Nat) :=
  bif u then
    let z0:=Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 bB || mem1 z0 s then some hs
      else aQ true aE k rlen n0 n1 nl cuts aO perms nx a b z0 cN dU aq (Nat.xor (Nat.land ua ub) (Nat.land va vb)) I aF hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 bB || mem1 z1 s then some hs1
      else aQ true aE k rlen n0 n1 nl cuts aO perms nx a b z1 cN dU aq (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) I aF hs1) with
    | none=>none
    | some hs2 =>
    let z2:=Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 bB || mem1 z2 s then some hs2
      else aQ true aE k rlen n0 n1 nl cuts aO perms nx a b z2 cN dU aq (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) I aF hs2) with
    | none=>none
    | some hs3 =>
    let z3:=Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 bB || mem1 z3 s then some hs3
    else aQ true aE k rlen n0 n1 nl cuts aO perms nx a b z3 cN dU aq (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) I aF hs3
  else
    let z0:=Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 bB || mem1 z0 s then some hs
      else aQ false aE k rlen n0 n1 nl cuts aO perms nx a b z0 cN dU aq (Nat.land (Nat.land ua ub) (Nat.lor va vb)) I aF hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 bB || mem1 z1 s then some hs1
    else aQ false aE k rlen n0 n1 nl cuts aO perms nx a b z1 cN dU aq (Nat.land (Nat.lor ua ub) (Nat.land va vb)) I aF hs1
def gb (u:Bool) (aE k rlen n0 n1 nl:Nat) (cuts:Index bS) (aO:Index ia)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (a ua va cN:Nat) (I:List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (b,ub,vb,dU) :: bs,_ :: aF,_ :: sfs,aR,hs =>
    let kC:=match sfs with | x :: _=>x | []=>0
    let aq:=Nat.lor aR kC
    match bH u aE k rlen n0 n1 nl cuts aO perms nx s a ua va cN b ub vb dU aq I aF hs with
    | none=>none
    | some hs' => gb u aE k rlen n0 n1 nl cuts aO perms nx s a ua va cN (b :: I) bs aF sfs (Nat.lor aR dU) hs'
  | _,_,_,_,hs=>some hs
def hJ (u:Bool) (aE k rlen n0 n1 nl:Nat) (cuts:Index bS) (aO:Index ia)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (I:List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (a,ua,va,cN) :: as,_ :: asWs,_ :: sfs,aR,hs =>
    match gb u aE k rlen n0 n1 nl cuts aO perms nx s a ua va cN I as asWs sfs aR hs with
    | none=>none
    | some hs' => hJ u aE k rlen n0 n1 nl cuts aO perms nx s (a :: I) as asWs sfs (Nat.lor aR cN) hs'
  | _,_,_,_,hs=>some hs
def nL (u:Bool) (bX bd cq aE:Nat) (PM QM:List Nat) (w:Nat):Nat × Nat × Nat × Nat :=
  let uw:=bu bX bd w PM
  let vw:=Nat.mul (aB w QM) cq
  let vw' := bif u then vw else Nat.sub aE vw
  (w,uw,vw',bif u then Nat.xor uw vw' else Nat.land uw vw')
def kD (u:Bool) (T:Nat) (k n0 n1 nl bX bd cq aE:Nat) (PM QM:List Nat)
    (cuts:Index bS) (aO:Index ia)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s hs:List Nat):Option (List Nat) :=
  if !(mO s && !(mem1 T s)) then none
  else
    let cT:=s.map (nL u bX bd cq aE PM QM)
    hJ u aE k (s.length - 2) n0 n1 nl cuts aO perms nx s [] cT s (aP cT) 0 hs
def cj (u:Bool) (T k n0 n1 nl bX bd cq aE:Nat) (PM QM:List Nat)
    (cuts:Index bS) (aO:Index ia) (perms:List (List Nat)) (nx:Index (List Nat)) :
    List (List Nat) → List Nat → Bool
  | [],_=>true
  | s :: ss,hs =>
    match kD u T k n0 n1 nl bX bd cq aE PM QM cuts aO perms nx s hs with
    | none=>false
    | some hs' => cj u T k n0 n1 nl bX bd cq aE PM QM cuts aO perms nx ss hs'
abbrev az (u:Bool) (R:List Nat) (T:Nat) (t:Tabs):Prop :=
  (∀ c ∈ t.cuts,jD u R T c) ∧ t.kws.all (nJ T) = true ∧ t.perms.all (fU T) = true ∧
  t.mts.all (fun p=>Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n=>Nat.blt n 64 && !(T.testBit n)) = true
def ed (T:Nat) (t:Tabs):Bool :=
  t.kws.all (nJ T) && t.perms.all (fU T) &&
  t.mts.all (fun p=>Nat.blt p 64 && fv T p) &&
  t.xts.all (fun n=>Nat.blt n 64 && !(fv T n))
theorem an {u R T t} (hc : ∀ c ∈ t.cuts,jD u R T c) (h:ed T t = true):az u R T t:=by
  simp only [ed,gC,Bool.and_eq_true] at h
  exact ⟨hc,h.1.1.1,h.1.1.2,h.1.2,h.2⟩
theorem gc {u R T t k aw o aj a b ja jb i} {ct:Index bS} {nx:Index (List Nat)} (ht:az u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = aw)
    (hn : ∀ s ∈ aw,ak u (W T) k (s.map W).toFinset)
    (ho4:fr u o = true) (nk:(bE aj a b (nb o a b) ja jb).Nodup)
    (_sub : ∀ x ∈ be aj a b (nb o a b) ja jb,x < 2 ^ 64)
    (hi:e9 u k t.cuts.length (t.cuts.length + t.kws.length) aw.length ct (bx (t.kws.map bF)) t.perms nx aj a b (nb o a b) ja jb i = true) :
    ak u (W T) k (bE aj a b (nb o a b) ja jb).toFinset:=by
  unfold e9 at hi
  dsimp only at hi
  cases h1:Nat.blt i t.cuts.length
  · rw [h1,Bool.cond_false] at hi
    cases hp1:pJ t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) aw.length) with
    | none=>rw [hp1] at hi;exact Bool.noConfusion hi
    | some l =>
      cases hn1:c7 nx (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) aw.length) with
      | none=>rw [hp1,hn1] at hi;exact Bool.noConfusion hi
      | some s =>
        rw [hp1,hn1] at hi
        dsimp only at hi
        simp only [Bool.and_eq_true] at hi
        obtain ⟨dQ,hall0⟩:=hi
        have hall : ∀ x ∈ be aj a b (nb o a b) ja jb,mem1 (bI l x) s = true:=by
          cases hel:l.isEmpty
          · rw [hel,Bool.cond_false,List.all_eq_true] at hall0;exact hall0
          · rw [hel,Bool.cond_true,List.all_eq_true] at hall0
            have hl0:l = []:=by cases l with | nil=>rfl | cons _ _=>exact False.elim (Bool.false_ne_true hel)
            subst hl0;exact hall0
        have hsym:=List.all_eq_true.mp ht.2.2.1 l (fq hp1)
        have hlt5 : ∀ j ∈ l,j < 5:=by
          simp only [fU,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hsym;exact hsym.1
        rw [← d1]
        apply gu l hsym
        have im:(((be aj a b (nb o a b) ja jb).map (bI l)).map W).toFinset ⊆ (s.map W).toFinset:=by
          intro v hv
          rw [List.mem_toFinset,List.mem_map] at hv
          obtain ⟨y,hy,rfl⟩:=hv
          rw [List.mem_map] at hy
          obtain ⟨x,hx,rfl⟩:=hy
          have hm:=hall x hx
          obtain ⟨y,hy,he⟩:=List.any_eq_true.mp hm
          rw [List.mem_toFinset]
          exact List.mem_map.mpr ⟨y,hy,by rw [Nat.eq_of_beq_eq_true he]⟩
        have ndp:(((be aj a b (nb o a b) ja jb).map (bI l)).map W).Nodup:=by
          have hgen : ∀ kr:List Nat,(kr.map W).Nodup → ((kr.map (bI l)).map W).Nodup:=by
            intro kr
            induction kr with
            | nil=>intro _;exact List.nodup_nil
            | cons x xs ih =>
              intro hd
              simp only [List.map_cons,List.nodup_cons,List.mem_map] at hd ⊢
              refine ⟨?_,ih hd.2⟩
              rintro ⟨_,⟨y,hy,rfl⟩,he⟩
              exact hd.1 ⟨y,hy,eM l hlt5 he⟩
          exact hgen _ (hL nk)
        have hcard:(s.map W).toFinset.card ≤ (((be aj a b (nb o a b) ja jb).map (bI l)).map W).toFinset.card:=by
          rw [List.toFinset_card_of_nodup ndp,List.length_map,List.length_map,Nat.eq_of_beq_eq_true dQ]
          have hle:=List.toFinset_card_le (s.map W)
          rw [List.length_map] at hle
          exact hle
        rw [Finset.eq_of_subset_of_card_le im hcard]
        exact hn s (hnx ▸ cM hn1)
  · rw [h1,Bool.cond_true] at hi
    cases hg:c7 ct i with
    | none=>rw [hg] at hi;exact Bool.noConfusion hi
    | some q=>rw [hg] at hi;exact hD (ht.1 q (hct ▸ cM hg)) ho4 nk hi
def cX (u:Bool) (P Q:List Nat) (x:Nat × Nat × Nat × Nat):Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi:i < P.length) (_hj:j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def ap (u:Bool) (P Q:List Nat) (mask:Nat) (l:List Nat):Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi:i < P.length) (_hj:j < Q.length),∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true
theorem d3 (u:Bool) (P Q:List Nat):ap u P Q 0 [] :=
  ⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw=>by cases hw⟩
theorem aN {u P Q m1 m2 l1 l2} (h1:ap u P Q m1 l1) (h2:ap u P Q m2 l2) :
    ap u P Q (Nat.lor m1 m2) (l1 ++ l2):=by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1,fun i j hi hj w hw hm => ?_⟩
  rw [bC,Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem bt {u P Q x} (hx:cX u P Q x):ap u P Q x.2.2.2 [x.1]:=by
  refine ⟨hx.2.2.1,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw;subst hw
  have htb:=(hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu:u <;> simp only [hu,Bool.false_eq_true,ite_false,ite_true] at htb ⊢
  · cases hx1:x.1.testBit P[i] <;> cases hx2:x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb;exact htb))
  · cases hx1:x.1.testBit P[i] <;> cases hx2:x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb;exact htb))
theorem kG (u:Bool) (P Q:List Nat) {w:Nat} (hw:w < 2 ^ 64) :
    let vw:=Nat.mul (aB w (Q.map (Nat.pow 2))) (aV Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    cX u P Q (w,bu (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (bu (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (bu (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'):=by
  set M:=P.length;set N:=Q.length
  set uw:=bu (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw:=Nat.mul (aB w (Q.map (Nat.pow 2))) (aV N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw:uw < 2 ^ (M * N):=fP N w P
  have hvw:vw < 2 ^ (M * N):=dc N M (aB w (Q.map (Nat.pow 2))) (cw w Q)
  have hall:Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1:=rfl
  have hvw' : vw' < 2 ^ (M * N):=by
    cases hu:u
    · simp only [vw',hu,Bool.cond_false,hall];exact dN
    · simp only [vw',hu,Bool.cond_true];exact hvw
  have hkw:(bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N):=by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw,hvw',hkw,hw,fun i j hi hj => ?_⟩
  have etu:=fQ N w P i j hi hj
  have etv:vw.testBit (i * N + j) = w.testBit Q[j]:=by
    rw [dd N M (aB w (Q.map (Nat.pow 2))) (cw w Q) i j hi hj,dM w Q j hj]
  have hlt_idx:i * N + j < M * N:=by
    calc i * N + j < i * N + N:=Nat.add_lt_add_left hj _
      _ = (i + 1) * N:=by rw [Nat.succ_mul]
      _ ≤ M * N:=Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])):=by
    cases hu:u
    · simp only [vw',hu,Bool.cond_false,Bool.false_eq_true,↓reduceIte]
      rw [hall,dO hvw hlt_idx,etv]
    · simp only [vw',hu,Bool.cond_true,↓reduceIte];exact etv
  refine ⟨etu,etv',?_⟩
  cases u
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_false,aD,etu,etv']
    simp only [Bool.false_eq_true,↓reduceIte]
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_true,cB,etu,etv']
    simp only [↓reduceIte]
theorem eQ (u:Bool) (P Q:List Nat) : ∀ (ws:List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws,cX u P Q x) →
    ap u P Q ((aP ws).headD 0) (ws.map Prod.fst)
  | [],_=>d3 u P Q
  | x :: xs,hxs=>by
    have ih:=eQ u P Q xs (fun y hy=>hxs y (List.mem_cons_of_mem _ hy))
    have hx:=bt (hxs x (List.mem_cons_self ..))
    unfold aP
    cases hs:aP xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz:Nat.lor x.2.2.2 0 = x.2.2.2:=Nat.eq_of_testBit_eq fun i=>by rw [bC,Nat.zero_testBit,Bool.or_false]
      rw [List.headD_cons,List.map_cons,← hlz,← List.singleton_append]
      exact aN hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons,List.singleton_append] using aN hx ih
theorem d4 {u:Bool} {P Q:List Nat} {z kz:Nat}
    (hk_lt:kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi:i < P.length) (_hj:j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    ap u P Q kz [z]:=by
  refine ⟨hk_lt,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw;subst hw
  have eb:=hz_bit i j hi hj
  rw [hm] at eb
  cases hu:u <;> simp only [hu,ite_true,ite_false,Bool.false_eq_true] at eb ⊢
  · cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at eb;exact eb))
  · cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at eb;exact eb))
theorem fa {u:Bool} {P Q:List Nat} {z uz vz:Nat}
    (hu_lt:uz < 2 ^ (P.length * Q.length)) (hv_lt:vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi:i < P.length) (_hj:j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    ap u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z]:=by
  set K:=P.length * Q.length
  have hk_lt:(bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K:=by
    cases u
    · exact Nat.and_lt_two_pow _ dN
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw;subst hw
  obtain ⟨eu,ev⟩:=hz_bit i j hi hj
  have hlt_idx:i * Q.length + j < K:=by
    calc i * Q.length + j < i * Q.length + Q.length:=Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length:=by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length:=Nat.mul_le_mul_right Q.length hi
  cases hu:u <;> simp only [hu,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_false,ite_true] at hm ⊢
  · rw [aD,dO hv_lt hlt_idx,eu,ev] at hm
    cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm;exact hm))
  · rw [cB,eu,ev] at hm
    cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm;exact hm))
theorem bh (aj:List Nat) (a b z:Nat) (ja jb:Bool) :
    ((aj ++ z :: aI ja a (aI jb b [])).map W).toFinset = (bE aj a b z ja jb).toFinset:=by
  ext v;cases ja <;> cases jb <;> simp only [bE,aI,Bool.false_eq_true,ite_true,ite_false,List.map_append,List.map_cons,List.map_nil,List.toFinset_append,List.toFinset_cons,List.toFinset_nil,Finset.mem_union,Finset.mem_insert,Finset.notMem_empty,or_false] <;> simp only [or_comm,or_left_comm,or_assoc]
theorem c6 {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
    {aw:List (List Nat)} {ct:Index bS} {nx:Index (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {m:Nat} {I aF hs hs' : List Nat} {extra:List Nat}
    (ht:az u R T0 t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = aw) (hn : ∀ sx ∈ aw,ak u (W T0) k (sx.map W).toFinset)
    (ho4:fr u o = true) (nk:(bE (I ++ aF) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ be (I ++ aF) a b (nb o a b) ja jb,x < 2 ^ 64)
    (rlen_eq:s.length - 2 = (I ++ aF).length) (hfit:(I ++ aF).length + (bl ja + bl jb) ≤ k)
    (hmc:ap u t.mts t.xts m ((I ++ aF) ++ extra))
    (hefin:(((I ++ aF) ++ extra).map W).toFinset = (bE (I ++ aF) a b (nb o a b) ja jb).toFinset)
    (hbr:cZ u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) aw.length ct (bx (t.kws.map bF)) t.perms nx
      I aF a b (nb o a b) ja jb m hs = some hs') :
    ak u (W T0) k (bE (I ++ aF) a b (nb o a b) ja jb).toFinset:=by
  unfold cZ at hbr
  cases hc:Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc,Bool.false_eq_true,↓reduceIte] at hbr
    cases hs with
    | nil=>cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi:e9 u k t.cuts.length (t.cuts.length + t.kws.length) aw.length ct (bx (t.kws.map bF)) t.perms nx (I ++ aF) a b (nb o a b) ja jb h
      · rw [hi] at hbr;cases hbr
      · exact gc ht hct hnx hn ho4 nk sub hi
  · simp only [Bool.or_eq_true,Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso;rw [Nat.blt_eq] at hsz;change k < s.length - 2 + (bl ja + bl jb) at hsz;rw [rlen_eq] at hsz;omega
    · rw [← hefin];exact d2 ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem eV {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
    {aw:List (List Nat)} {ct:Index bS} {nx:Index (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {cN dU aq kz:Nat} {I aF hs hs' : List Nat}
    (ht:az u R T0 t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = aw) (hn : ∀ sx ∈ aw,ak u (W T0) k (sx.map W).toFinset)
    (ndW:(s.map W).Nodup) (hlt_s : ∀ x ∈ s,x < 2 ^ 64) (ho4:aL u o)
    (hperm:(a :: b :: (I ++ aF)).Perm s)
    (hfit:(I ++ aF).length + (bl ja + bl jb) ≤ k)
    (ha_lt:a < 2 ^ 64) (hb_lt:b < 2 ^ 64)
    (hfresh:W (nb o a b) ∉ s.map W)
    (hkR:ap u t.mts t.xts aq (I ++ aF))
    (hka:ap u t.mts t.xts cN [a]) (hkb:ap u t.mts t.xts dU [b])
    (hkz:ap u t.mts t.xts kz [nb o a b])
    (hchk:aQ u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) aw.length ct (bx (t.kws.map bF)) t.perms nx
      a b (nb o a b) cN dU aq kz I aF hs = some hs') :
    ak u (W T0) k (bE (I ++ aF) a b (nb o a b) ja jb).toFinset:=by
  have _:=R
  set z:=nb o a b
  have opk:fr u o = true:=by
    cases u
    · rcases ho4 with h | ⟨h,_⟩
      · simpa only [fr,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp:((a :: b :: (I ++ aF)).map W).Nodup:=(hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
  have nk:(bE (I ++ aF) a b z ja jb).Nodup:=by
    have n1:=cE jb (W b) _ ndp.2.2 ndp.2.1
    have n2:W a ∉ aI jb (W b) ((I ++ aF).map W):=by
      cases jb
      · exact ndp.1.2
      · simp only [aI,ite_true,List.mem_cons,not_or];exact ndp.1
    refine List.nodup_cons.mpr ⟨?_,cE ja _ _ n1 n2⟩
    intro hm;apply hfresh
    have sub:W z ∈ (a :: b :: (I ++ aF)).map W:=by
      rcases db hm with h | h
      · rw [h];exact List.mem_cons_self ..
      · rcases db h with h | h
        · rw [h];exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ be (I ++ aF) a b z ja jb,x < 2 ^ 64:=by
    intro x hx'
    rcases ge hx' with rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ | hx'
    · have la:Nat.land a b < 2 ^ 64:=Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z,nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold aQ at hchk
  dsimp only at hchk
  have rlen_eq:s.length - 2 = (I ++ aF).length:=by
    have hp:=hperm.length_eq;simp only [List.length_cons] at hp;omega
  set aE:=2 ^ (t.mts.length * t.xts.length) - 1
  set n0:=t.cuts.length
  set n1:=t.cuts.length + t.kws.length
  set nl:=aw.length
  set cuts:=ct
  set aO:=bx (t.kws.map bF)
  set m0:=Nat.lor aq kz
  cases h1:cZ u aE k (s.length - 2) n0 n1 nl cuts aO t.perms nx I aF a b z true true (Nat.lor m0 (Nat.lor cN dU)) hs with
  | none=>rw [h1] at hchk;cases hchk
  | some hs1 =>
    rw [h1] at hchk;dsimp only at hchk
    cases h2:cZ u aE k (s.length - 2) n0 n1 nl cuts aO t.perms nx I aF a b z true false (Nat.lor m0 cN) hs1 with
    | none=>rw [h2] at hchk;cases hchk
    | some hs2 =>
      rw [h2] at hchk;dsimp only at hchk
      cases h3:cZ u aE k (s.length - 2) n0 n1 nl cuts aO t.perms nx I aF a b z false true (Nat.lor m0 dU) hs2 with
      | none=>rw [h3] at hchk;cases hchk
      | some hs3 =>
        rw [h3] at hchk;dsimp only at hchk
        cases ja <;> cases jb
        · exact c6 ht hct hnx hn opk nk sub rlen_eq hfit (aN hkR hkz) (bh (I ++ aF) a b z false false) hchk
        · exact c6 ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aN (aN hkR hkz) hkb;rwa [List.append_assoc] at h) (bh (I ++ aF) a b z false true) h3
        · exact c6 ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aN (aN hkR hkz) hka;rwa [List.append_assoc] at h) (bh (I ++ aF) a b z true false) h2
        · exact c6 ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aN (aN hkR hkz) (aN hka hkb);rwa [List.append_assoc] at h) (bh (I ++ aF) a b z true true) h1
theorem fR {u:Bool} {R:List Nat} {T:Nat} {t:Tabs} {k:Nat}
    {aw:List (List Nat)} {ct:Index bS} {nx:Index (List Nat)} {s:List Nat} {a ua va cN b ub vb dU aq o:Nat} {ja jb:Bool}
    {I aF hs hs_out:List Nat}
    (ht:az u R T t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = aw) (hn : ∀ sx ∈ aw,ak u (W T) k (sx.map W).toFinset)
    (ndW:(s.map W).Nodup) (hlt_s : ∀ x ∈ s,x < 2 ^ 64) (ho4:aL u o)
    (hperm:(a :: b :: (I ++ aF)).Perm s) (hfit:(I ++ aF).length + (bl ja + bl jb) ≤ k)
    (ha:cX u t.mts t.xts (a,ua,va,cN)) (hb:cX u t.mts t.xts (b,ub,vb,dU))
    (hkR:ap u t.mts t.xts aq (I ++ aF))
    (hfresh:W (nb o a b) ∉ s.map W) (hnot0:W (nb o a b) ≠ zero) (hnot1:W (nb o a b) ≠ dh)
    (hpk:bH u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) aw.length ct (bx (t.kws.map bF)) t.perms nx
      s a ua va cN b ub vb dU aq I aF hs = some hs_out) :
    ak u (W T) k (bE (I ++ aF) a b (nb o a b) ja jb).toFinset:=by
  have chk1:=fun hs1 hs2 kz hkz hchk =>
    eV ht hct hnx hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (bt ha) (bt hb) (kz:=kz) hkz (hs:=hs1) (hs' := hs2) hchk
  have ha_u:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).1
  have ha_v:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).2.1
  have hb_u:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).1
  have hb_v:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold bH at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true,↓reduceIte] at ha_v hb_v
    cases hr0:(if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bB || mem1 (Nat.land a b) s then some hs
        else aQ false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) aw.length ct (bx (t.kws.map bF)) t.perms nx
          a b (Nat.land a b) cN dU aq (Nat.land (Nat.land ua ub) (Nat.lor va vb)) I aF hs) with
    | none=>rw [hr0] at hpk;cases hpk
    | some hs1 =>
      rw [hr0] at hpk;dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf,_⟩
      · have ho01:o = 0 ∨ o = 1:=by omega
        rcases ho01 with rfl | rfl
        · have hns:=bj hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bB || mem1 (Nat.land a b) s) = false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
          have hkz:=d4 (u:=false) (z:=nb 0 a b) (kz:=Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj=>by
            rw [aD,aD,bC,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [aD,aD];cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns:=bj hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bB || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
          have hkz:=d4 (u:=false) (z:=nb 1 a b) (kz:=Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj=>by
            rw [aD,bC,aD,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [bC,bC];cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0:(if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bB || mem1 (Nat.land a b) s then some hs
        else aQ true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) aw.length ct (bx (t.kws.map bF)) t.perms nx
          a b (Nat.land a b) cN dU aq (Nat.xor (Nat.land ua ub) (Nat.land va vb)) I aF hs) with
    | none=>rw [hr0] at hpk;cases hpk
    | some hs1 =>
      rw [hr0] at hpk;dsimp only at hpk
      cases hr1:(if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bB || mem1 (Nat.lor a b) s then some hs1
          else aQ true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) aw.length ct (bx (t.kws.map bF)) t.perms nx
            a b (Nat.lor a b) cN dU aq (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) I aF hs1) with
      | none=>rw [hr1] at hpk;cases hpk
      | some hs2 =>
        rw [hr1] at hpk;dsimp only at hpk
        cases hr2:(if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) bB || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else aQ true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) aw.length ct (bx (t.kws.map bF)) t.perms nx
              a b (Nat.xor a (Nat.land a b)) cN dU aq (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) I aF hs2) with
        | none=>rw [hr2] at hpk;cases hpk
        | some hs3 =>
          rw [hr2] at hpk;dsimp only at hpk
          have ho03:o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3:=by rcases ho4 with h | ⟨_,h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns:=bj hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bB || mem1 (Nat.land a b) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
            have hkz:=fa (u:=true) (z:=nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj=>by
              dsimp only;rw [Nat.testBit_and,Nat.testBit_and,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [aD,aD];exact ⟨rfl,rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns:=bj hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bB || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr1
            have hkz:=fa (u:=true) (z:=nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj=>by
              dsimp only;rw [Nat.testBit_or,Nat.testBit_or,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [bC,bC];exact ⟨rfl,rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns:=bj hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) bB || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr2
            have hkz:=fa (u:=true) (z:=nb 2 a b) (@cc ua ub _ ha.1) (@cc va vb _ ha.2.1) (fun i j hi hj=>by
              rw [bJ,bJ,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [cB,aD,cB,aD]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns:=bj hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) bB || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
            have hkz:=fa (u:=true) (z:=nb 3 a b) (@cc ub ua _ hb.1) (@cc vb va _ hb.2.1) (fun i j hi hj=>by
              rw [bJ,bJ,hb_u i j hi hj,ha_u i j hi hj,hb_v i j hi hj,ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [cB,aD,cB,aD]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem gF {u:Bool} {aE k rlen n0 n1 nl:Nat} {cuts:Index bS} {aO:Index ia}
    {perms:List (List Nat)} {nx:Index (List Nat)} {s:List Nat} {P Q:List Nat}
    {a ua va cN:Nat} :
    ∀ (ws:List (Nat × Nat × Nat × Nat)) (wsWs I:List Nat) (aR:Nat) (hs hs_out:List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws,cX u P Q x) → ap u P Q aR I →
    gb u aE k rlen n0 n1 nl cuts aO perms nx s a ua va cN I ws wsWs (aP ws) aR hs = some hs_out →
    ∀ w ∈ ws,∃ (pW bW:List Nat) (aq:Nat) (hs' hs_r:List Nat),
      (w.1 :: (pW ++ bW)).Perm (I ++ ws.map Prod.fst) ∧
      ap u P Q aq (pW ++ bW) ∧
      bH u aE k rlen n0 n1 nl cuts aO perms nx s a ua va cN w.1 w.2.1 w.2.2.1 w.2.2.2 aq pW bW hs' = some hs_r:=by
  intro ws
  induction ws with
  | nil=>intro _ _ _ _ _ _ _ _ _ w hw;cases hw
  | cons hd tl ih =>
    intro wsWs I aR hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil=>cases hwsWs
    | cons b0 tlWs =>
      have htlWs:tlWs = tl.map Prod.fst:=(List.cons.inj hwsWs).2
      have hhd:cX u P Q hd:=hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl,cX u P Q x:=fun x hx=>hws x (List.mem_cons_of_mem _ hx)
      have hsuf:=eQ u P Q tl htl
      unfold gb at hgo
      cases hst:aP tl with
      | nil =>
        have : ∀ l:List (Nat × Nat × Nat × Nat),aP l ≠ []:=fun l=>by
          cases l with | nil=>decide | cons hd tl=>unfold aP;cases aP tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq:aP (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs:=by
          unfold aP;rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov:ap u P Q sf (tl.map Prod.fst):=by simp only [hst,List.headD_cons] at hsuf;exact hsuf
        have hkR:=aN hkP hsf_cov
        cases hpk_eq:bH u aE k rlen n0 n1 nl cuts aO perms nx s a ua va cN hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor aR sf) I tlWs hs with
        | none=>rw [hpk_eq] at hgo;cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo;dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨I,tlWs,Nat.lor aR sf,hs,hs1,?_,?_,hpk_eq⟩
            · rw [htlWs,List.map_cons];exact List.perm_middle.symm
            · rw [htlWs];exact hkR
          · have hkP' : ap u P Q (Nat.lor aR hd.2.2.2) (hd.1 :: I):=by
              have hc:=aN (bt hhd) hkP
              rwa [show Nat.lor hd.2.2.2 aR = Nat.lor aR hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : gb u aE k rlen n0 n1 nl cuts aO perms nx s a ua va cN (hd.1 :: I) tl tlWs (aP tl) (Nat.lor aR hd.2.2.2) hs1 = some hs_out:=by
              rw [hst];exact hgo
            obtain ⟨pW,bW,aq,hs',hs_r,hp',hk',hpk'⟩:=ih tlWs (hd.1 :: I) (Nat.lor aR hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW,bW,aq,hs',hs_r,hp'.trans ?_,hk',hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem jF {u:Bool} {aE k rlen n0 n1 nl:Nat} {cuts:Index bS} {aO:Index ia}
    {perms:List (List Nat)} {nx:Index (List Nat)} {s:List Nat} {P Q:List Nat} :
    ∀ (ws:List (Nat × Nat × Nat × Nat)) (wsWs I:List Nat) (aR:Nat) (hs hs_out:List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws,cX u P Q x) → ap u P Q aR I →
    hJ u aE k rlen n0 n1 nl cuts aO perms nx s I ws wsWs (aP ws) aR hs = some hs_out →
    ∀ x ∈ ws,∀ y ∈ ws,x.1 ≠ y.1 →
      (∃ (pW bW:List Nat) (aq:Nat) (hs' hs_r:List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (I ++ ws.map Prod.fst) ∧
        ap u P Q aq (pW ++ bW) ∧
        bH u aE k rlen n0 n1 nl cuts aO perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 aq pW bW hs' = some hs_r) ∨
      (∃ (pW bW:List Nat) (aq:Nat) (hs' hs_r:List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (I ++ ws.map Prod.fst) ∧
        ap u P Q aq (pW ++ bW) ∧
        bH u aE k rlen n0 n1 nl cuts aO perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 aq pW bW hs' = some hs_r):=by
  intro ws
  induction ws with
  | nil=>intro _ _ _ _ _ _ _ _ _ x hx;cases hx
  | cons hd tl ih =>
    intro wsWs I aR hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil=>cases hwsWs
    | cons a0 tlWs =>
      have htlWs:tlWs = tl.map Prod.fst:=(List.cons.inj hwsWs).2
      have hhd:cX u P Q hd:=hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl,cX u P Q z:=fun z hz=>hws z (List.mem_cons_of_mem _ hz)
      unfold hJ at hgo
      cases hst:aP tl with
      | nil =>
        have : ∀ l:List (Nat × Nat × Nat × Nat),aP l ≠ []:=fun l=>by
          cases l with | nil=>decide | cons hd tl=>unfold aP;cases aP tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq:aP (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs:=by
          unfold aP;rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0:gb u aE k rlen n0 n1 nl cuts aO perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 I tl tlWs (sf :: sfs) aR hs with
        | none=>rw [hbk0] at hgo;cases hgo
        | some hs1 =>
          rw [hbk0] at hgo;dsimp only at hgo
          have hbk:gb u aE k rlen n0 n1 nl cuts aO perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 I tl tlWs (aP tl) aR hs = some hs1:=by
            rw [hst];exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW,bW,aq,hs',hs_r,hp',hk',hpk'⟩:=gF tl tlWs I aR hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW,bW,aq,hs',hs_r,(List.Perm.cons x.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons];exact List.perm_middle.symm
          · obtain ⟨pW,bW,aq,hs',hs_r,hp',hk',hpk'⟩:=gF tl tlWs I aR hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW,bW,aq,hs',hs_r,(List.Perm.cons y.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons];exact List.perm_middle.symm
          · have hkP' : ap u P Q (Nat.lor aR hd.2.2.2) (hd.1 :: I):=by
              have hc:=aN (bt hhd) hkP
              rwa [show Nat.lor hd.2.2.2 aR = Nat.lor aR hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : hJ u aE k rlen n0 n1 nl cuts aO perms nx s (hd.1 :: I) tl tlWs (aP tl) (Nat.lor aR hd.2.2.2) hs1 = some hs_out:=by rw [hst];exact hgo
            have res:=ih tlWs (hd.1 :: I) (Nat.lor aR hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm:((hd.1 :: I) ++ tl.map Prod.fst).Perm (I ++ (hd :: tl).map Prod.fst):=by
              rw [List.map_cons];exact List.perm_middle.symm
            rcases res with ⟨pW,bW,aq,hs',hs_r,hp',hk',hpk'⟩ | ⟨pW,bW,aq,hs',hs_r,hp',hk',hpk'⟩
            · exact Or.inl ⟨pW,bW,aq,hs',hs_r,hp'.trans hm,hk',hpk'⟩
            · exact Or.inr ⟨pW,bW,aq,hs',hs_r,hp'.trans hm,hk',hpk'⟩
theorem nF {u R T E t k aw s hs hs_out} {ct:Index bS} {nx:Index (List Nat)} (hB:bo T R E = true) (ht:az u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = aw)
    (hn : ∀ sx ∈ aw,ak u (W T) k (sx.map W).toFinset)
    (h:kD u T k t.cuts.length (t.cuts.length + t.kws.length) aw.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aV t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (bx (t.kws.map bF)) t.perms nx s hs = some hs_out) :
    ak u (W T) (k + 1) (s.map W).toFinset:=by
  have b:=bQ hB
  unfold kD at h
  dsimp only at h
  cases hpre:mO s && !(mem1 T s)
  · simp only [hpre,Bool.not_false,↓reduceIte] at h;cases h
  · simp only [hpre,Bool.not_true,Bool.false_eq_true,↓reduceIte] at h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at hpre
    obtain ⟨ha,hT⟩:=hpre
    obtain ⟨nd,ndW⟩:=hA ha
    have lt:=(ic ha).2
    have hTm:W T ∉ s.map W:=by
      intro hm;obtain ⟨x,hx,e⟩:=List.mem_map.mp hm
      have:=kI (lt x hx) b.1 e;subst this
      have:mem1 x s = true:=List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
      rw [hT] at this;exact Bool.noConfusion this
    let cT:=s.map (nL u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (aV t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst:cT.map Prod.fst = s:=by
      rw [List.map_map];exact (List.map_congr_left fun _ _=>rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ cT,cX u t.mts t.xts x:=by
      intro x hx
      obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hx
      exact kG u t.mts t.xts (lt w hw)
    apply hF ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop dQ
    obtain ⟨a,ham,rfl⟩:=List.mem_map.mp ha'
    obtain ⟨c,hcm,rfl⟩:=List.mem_map.mp hb'
    have hac:a ≠ c:=fun h=>hab (by rw [h])
    have ha_ex : ∃ xa ∈ cT,xa.1 = a:=by
      rw [← hfst] at ham
      obtain ⟨xa,hxa,e⟩:=List.mem_map.mp ham
      exact ⟨xa,hxa,e⟩
    have hc_ex : ∃ xc ∈ cT,xc.1 = c:=by
      rw [← hfst] at hcm
      obtain ⟨xc,hxc,e⟩:=List.mem_map.mp hcm
      exact ⟨xc,hxc,e⟩
    obtain ⟨xa,hxa,exa⟩:=ha_ex
    obtain ⟨xc,hxc,exc⟩:=hc_ex
    have hne_xc:xa.1 ≠ xc.1:=by rw [exa,exc];exact hac
    have allM_eq:Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1:=rfl
    have hgo' : hJ u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) aw.length ct (bx (t.kws.map bF)) t.perms nx
        s [] cT s (aP cT) 0 hs = some hs_out:=by rw [← allM_eq];exact h
    have hpairs:=jF cT s [] 0 hs hs_out hfst.symm hwinfo (d3 u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW aq hs' hs_r o ja jb},
        cX u t.mts t.xts (p1,u1,v1,k1) → cX u t.mts t.xts (p2,u2,v2,k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        ap u t.mts t.xts aq (pW ++ bW) →
        bH u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) aw.length ct (bx (t.kws.map bF)) t.perms nx
          s p1 u1 v1 k1 p2 u2 v2 k2 aq pW bW hs' = some hs_r →
        aL u o → W (nb o p1 p2) = bA d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        ak u (W T) k (bE (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset:=by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW aq hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact fR ht hct hnx hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW,bW,aq,hs',hs_r,hperm,hkR,hpk⟩ | ⟨pW,bW,aq,hs',hs_r,hperm,hkR,hpk⟩
    · rw [hfst,List.nil_append,exa,exc] at hperm
      rw [exa,exc] at hpk
      have rp:(((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W):=by
        have e1:=(hperm.map W).erase (W a);simp only [List.map_cons,List.erase_cons_head] at e1
        have e2:=e1.erase (W c);simp only [List.erase_cons_head] at e2;exact e2.symm
      have lenr:(((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length:=by rw [rp.length_eq,List.length_map]
      have fits:(pW ++ bW).length + (bl ka + bl kb) ≤ k:=by
        have h:=dQ;unfold ba at h
        cases ka <;> cases kb <;> simp only [aI,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have r:=runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (ib d a c) fits
      have e:(ba (s.map W) (W a) (W c) d ka kb).toFinset = (bE (pW ++ bW) a c (nb d a c) ka kb).toFinset:=by
        unfold ba bE;rw [ib];ext v;cases ka <;> cases kb <;> simp only [aI,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff]
      rw [e];exact r
    · rw [hfst,List.nil_append,exa,exc] at hperm
      rw [exa,exc] at hpk
      have rp:(((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W):=by
        have e:=((List.Perm.swap _ _ _).trans hperm).map W
        have e1:=e.erase (W a);simp only [List.map_cons,List.erase_cons_head] at e1
        have e2:=e1.erase (W c);simp only [List.erase_cons_head] at e2;exact e2.symm
      have lenr:(((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length:=by rw [rp.length_eq,List.length_map]
      have fits:(pW ++ bW).length + (bl kb + bl ka) ≤ k:=by
        have h:=dQ;unfold ba at h
        cases ka <;> cases kb <;> simp only [aI,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have hfl:=hG hd
      have r:=runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [ib];exact (fB hd _ _).symm) fits
      have e:(ba (s.map W) (W a) (W c) d ka kb).toFinset = (bE (pW ++ bW) c a (nb (dm d) c a) kb ka).toFinset:=by
        unfold ba bE;rw [ib,fB hd];ext v;cases ka <;> cases kb <;> simp only [aI,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff,or_left_comm]
      rw [e];exact r
theorem da {u R T E t k aw} {ct:Index bS} {nx:Index (List Nat)} (hB:bo T R E = true) (ht:az u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = aw)
    (hn : ∀ sx ∈ aw,ak u (W T) k (sx.map W).toFinset) :
    ∀ (Ws:List (List Nat)) (hs:List Nat),
    cj u T k t.cuts.length (t.cuts.length + t.kws.length) aw.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aV t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (bx (t.kws.map bF)) t.perms nx Ws hs = true →
    dj u T (k + 1) Ws
  | [],_,_,_,h=>by cases h
  | s :: ss,hs,hl,st,hst=>by
    unfold cj at hl
    cases h1:kD u T k t.cuts.length (t.cuts.length + t.kws.length) aw.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aV t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        ct (bx (t.kws.map bF)) t.perms nx s hs with
    | none=>rw [h1] at hl;cases hl
    | some hs' =>
      rw [h1] at hl;dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact nF hB ht hct hnx hn h1
      · exact da hB ht hct hnx hn ss hs' hl st hst
def ii (t:Tabs) (n0 n1 bX M N bd cq aE:Nat) (PM QM:List Nat):Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq bd (Nat.pow 2 t.xts.length) &&
  Nat.beq bX (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq cq (aV t.xts.length t.mts.length) &&
  Nat.beq aE (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def eT (u:Bool) (R:List Nat) (T:Nat) (E:List (Nat × Nat × Nat)) (t:Tabs)
    (n0 n1 bX M N bd cq aE:Nat) (PM QM:List Nat) (cuts:Index bS) (aO:Index ia):Prop :=
  bo T R E = true ∧ az u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  bd = Nat.pow 2 t.xts.length ∧
  bX = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  cq = aV t.xts.length t.mts.length ∧
  aE = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  Index.flatten cuts = t.cuts ∧ aO = bx (t.kws.map bF)
theorem O {u R T E t n0 n1 bX M N bd cq aE PM QM cuts} (hB:bo T R E = true) (ht:az u R T t)
    (hf:Index.flatten cuts = t.cuts)
    (hc:ii t n0 n1 bX M N bd cq aE PM QM = true) :
    eT u R T E t n0 n1 bX M N bd cq aE PM QM cuts (bx (t.kws.map bF)):=by
  simp only [ii,Bool.and_eq_true,beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,hM⟩,hN⟩,hpow⟩,hblk⟩,hrep⟩,hall⟩,hPM⟩,hQM⟩:=hc
  exact ⟨hB,ht,Nat.eq_of_beq_eq_true h0,Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM,Nat.eq_of_beq_eq_true hN,Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk,Nat.eq_of_beq_eq_true hrep,Nat.eq_of_beq_eq_true hall,
    hPM,hQM,hf,rfl⟩
theorem dR {u R T E t k aw Wpart n0 n1 nl bX M N bd cq aE PM QM cuts aO} {nx:Index (List Nat)}
    (hs:List Nat) (hC:eT u R T E t n0 n1 bX M N bd cq aE PM QM cuts aO)
    (hI:dj u T k aw) (hnl:nl = aw.length) (hnx:(Index.flatten nx) = aw)
    (h:cj u T k n0 n1 nl bX bd cq aE PM QM cuts aO t.perms nx Wpart hs = true) :
    dj u T (k + 1) Wpart:=by
  obtain ⟨hB,ht,e0,e1,_eM,_eN,epow,eblk,erep,eall,ePM,eQM,ecuts,ekwms⟩:=hC
  subst e0 e1 epow eblk erep eall ePM eQM ekwms hnl
  exact da hB ht ecuts hnx hI Wpart hs h
def kJ (T:Nat) (x:Fin 6 → Bool):Bool:=T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def kx (T:Nat):Nat:=if T.testBit 0 then T ^^^ bB else T
def au:List aK:=bg [0,1,2,3,4,5]
def cg (r:aT) (i:Fin 6):Bool:=bit r (au.getD i.val zero)
theorem kF:List.ofFn (fun i:Fin 6=>au.getD i.val zero) = au:=rfl
theorem kB (r:aT):List.ofFn (cg r) = au.map (bit r):=by rw [← kF,List.map_ofFn];rfl
theorem jC : ∀ p:Fin 64,PEqualNP.MetaComplexity.tableIndex (fun i:Fin 6=>(p:Nat).testBit i) = p:=by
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
theorem eP (r:aT) (i:Fin 6):cg r i = r.val.testBit i.val:=by
  match i with
  | ⟨0,_⟩=>exact (aA r (xN 0)).trans (eS 0 r)
  | ⟨1,_⟩=>exact (aA r (xN 1)).trans (eS 1 r)
  | ⟨2,_⟩=>exact (aA r (xN 2)).trans (eS 2 r)
  | ⟨3,_⟩=>exact (aA r (xN 3)).trans (eS 3 r)
  | ⟨4,_⟩=>exact (aA r (xN 4)).trans (eS 4 r)
  | ⟨5,_⟩=>exact (aA r (xN 5)).trans (eS 5 r)
theorem h8 (r:aT):PEqualNP.MetaComplexity.tableIndex (cg r) = r.val:=by
  have he:cg r = fun i:Fin 6=>r.val.testBit i.val:=funext (eP r)
  rw [he];exact jC r
theorem fW (T:Nat) : ∀ r:aT,bit r (W T) = kJ T (cg r):=by
  intro r;rw [aA];simp only [kJ,h8]
theorem g8 (C:Circuit) (h:PEqualNP.MetaComplexity.FanInTwo C) (i:Nat) (r:aT) :
    bit r ((bO C.gates au).getD i zero) = (C.wires (List.ofFn (cg r))).getD i false:=by
  rw [← ie,eZ _ _ _ (fun g hg=>(h g hg).1),kB];rfl
def g6 (b0 b1 b2 b3 b4 b5:Bool):aT :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64,Nat.mod_lt _ (by decide)⟩
theorem fu (b0 b1 b2 b3 b4 b5:Bool) (i:Fin 6) :
    cg (g6 b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0,_⟩=>b0 | ⟨1,_⟩=>b1 | ⟨2,_⟩=>b2 | ⟨3,_⟩=>b3 | ⟨4,_⟩=>b4 | ⟨5,_⟩=>b5):=by
  rw [eP]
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
theorem fS (x:Fin 6 → Bool) :
    cg (g6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x:=by
  funext i;rw [fu]
  match i with
  | ⟨0,_⟩=>rfl | ⟨1,_⟩=>rfl | ⟨2,_⟩=>rfl | ⟨3,_⟩=>rfl | ⟨4,_⟩=>rfl | ⟨5,_⟩=>rfl
theorem fX {C:Circuit} {T:Nat} (h:PEqualNP.MetaComplexity.FanInTwo C)
    (heq:((bO C.gates au).getD C.output zero == W T) = true) :
    ∀ x:Fin 6 → Bool,C.eval (List.ofFn x) = kJ T x:=by
  have heq' : (bO C.gates au).getD C.output zero = W T:=eq_of_beq heq
  intro x
  rw [← fS x]
  change (C.wires (List.ofFn (cg (g6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← g8 C h C.output (g6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)),heq',fW]
theorem jz {T_raw:Nat} {E} (hB:bo (if T_raw.testBit 0 then T_raw ^^^ bB else T_raw) [0,1,2,3,4,5] E = true)
    (u:Bool) (C:Circuit) (legal:PEqualNP.MetaComplexity.FanInTwo C)
    (mono:u = false → ∀ g ∈ C.gates,aU g = false)
    (h0:T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x:Fin 6 → Bool,C.eval (List.ofFn x) = kJ T_raw x) :
    ∃ k,k ≤ C.gates.countP (fun g => !aU g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ bB else T_raw)) k au.toFinset:=by
  let Tp:=if T_raw.testBit 0 then T_raw ^^^ bB else T_raw
  have b:=bQ hB
  have goalEq:(bO C.gates au).getD C.output zero = W T_raw:=by
    apply BitVec.eq_of_getLsbD_eq;intro j hj;let r:aT:=⟨j,hj⟩
    exact (g8 C legal C.output r).trans ((computes (cg r)).trans (fW T_raw r).symm)
  have hnorm:cr u (W T_raw) = W Tp:=by
    cases hb0:T_raw.testBit 0
    · have ht:Tp = T_raw:=by simp only [Tp,hb0,Bool.false_eq_true,ite_false]
      have hbw:bit 0 (W T_raw) = false:=(aA 0 T_raw).trans hb0
      rw [ht,gt hbw]
    · have hu:u = true:=h0.resolve_left (by rw [hb0];exact (fun hh=>Bool.noConfusion hh))
      subst hu
      have ht:Tp = T_raw ^^^ bB:=by simp only [Tp,hb0,ite_true]
      have hbw:bit 0 (W T_raw) = true:=(aA 0 T_raw).trans hb0
      rw [ht];unfold cr;simp only [hbw,Bool.true_and,ite_true]
      apply aX;intro r;rw [co,aA,aA]
      have hfr:bB.testBit r.val = true:=by have:=r.isLt;revert r;decide +kernel
      rw [Nat.testBit_xor,hfr];cases T_raw.testBit r.val <;> rfl
  have out:=c8 (u:=u) (bO C.gates au) C.output
  unfold cJ at out
  rw [goalEq,hnorm] at out
  obtain ⟨k,S,hk,run,sub⟩:=jE (u:=u) C.gates au legal mono b.2.2.2.2.2 (out.resolve_right (fun h=>h b.2.2.2.2.2))
  unfold au at sub
  rw [g3 b.2.2.2.1] at sub
  have eq:S = au.toFinset:=by
    ext a;constructor
    · exact fun h=>List.mem_toFinset.mpr (sub a h)
    · intro ha;obtain ⟨r,s,hd,iso⟩:=b.2.2.2.2.1 a (List.mem_toFinset.mp ha);exact df run au a sub r s hd iso
  exact ⟨k,hk,eq ▸ run⟩
theorem ik {u:Bool} {T L:Nat} {E} (hB:bo T [0,1,2,3,4,5] E = true) (low:g9 u [0,1,2,3,4,5] T L) :
    ∀ k,k < L → ¬Live u (W T) k au.toFinset:=by
  intro k small run
  have nd:au.Nodup:=(bQ hB).2.2.1
  have steps:=fG run au nd rfl
  obtain ⟨q,ab,built,hit,_⟩:=dt (bT (bQ hB).2.2.2.2.2) steps (au.map af) Reach.start (fun _ h=>Or.inl h)
  have cY:=low q ab built hit
  omega
theorem hH (g:Gate) (hg:g.op = GateOp.and ∨ g.op = GateOp.or) (a b:List Bool)
    (hle : ∀ i,a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i=>a.getD i false) = true →
    g.op.eval (g.inputs.map fun i=>b.getD i false) = true:=by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval,List.all_eq_true,List.mem_map,id_eq];rintro h1 _ ⟨i,hi,rfl⟩;exact hle i (h1 _ ⟨i,hi,rfl⟩)
  · simp only [GateOp.eval,List.any_eq_true,List.mem_map,id_eq];rintro ⟨_,⟨i,hi,rfl⟩,h1⟩;exact ⟨_,⟨i,hi,rfl⟩,hle i h1⟩
theorem bD (gs:List Gate) (hgs : ∀ g ∈ gs,g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b:List Bool) (dQ:a.length = b.length) (hle : ∀ i,a.getD i false = true → b.getD i false = true) :
    ∀ i,(gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) a).getD i false = true →
    (gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) b).getD i false = true:=by
  induction gs generalizing a b with
  | nil=>exact fun i hi=>hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,dQ]) ?_ i hi
    intro j hj
    by_cases hlt:j < a.length
    · have hltb:j < b.length:=dQ ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hltb,← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq:j = a.length:=by by_contra hne;rw [List.getD_eq_default _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega)] at hj;exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)] at hj
      rw [dQ,List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self,List.getElem_cons_zero] at hj ⊢
      exact hH g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma cl (gs:List Gate)
    (legal : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs,aU g = false) :
    ∀ g ∈ gs,g.op = GateOp.and ∨ g.op = GateOp.or:=by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have:=hno g hg
    simp only [aU,h,Bool.true_eq_false] at this
private lemma dP (gs:List Gate) (h:gs.countP aU = 1) :
    ∃ pre g post,gs = pre ++ g :: post ∧ aU g = true ∧
      (∀ x ∈ pre,aU x = false) ∧ (∀ x ∈ post,aU x = false):=by
  induction gs with
  | nil=>simp only [List.countP_nil] at h;exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg:aU g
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
      have hz0:gs.countP aU = 0:=by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx:aU x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma cH (gs:List Gate) (a:List Bool) :
    (gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) a).length = a.length + gs.length:=by
  induction gs generalizing a with
  | nil=>exact Nat.add_zero _
  | cons g gs ih=>simp only [List.foldl_cons,ih,List.length_append,List.length_cons,List.length_nil];omega
private lemma cF (p q:Nat) (hle:p &&& q = p) :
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
private lemma d5 {wa wb:List Bool} {va vb:Bool} (dQ:wa.length = wb.length)
    (hle : ∀ i,wa.getD i false = true → wb.getD i false = true) (hveq:va = vb) :
    ∀ i,(wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true:=by
  intro i hi
  by_cases hlt:i < wa.length
  · have hltb:i < wb.length:=dQ ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hltb,← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq:i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)] at hi
      rw [dQ,List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self,List.getElem_cons_zero] at hi ⊢
      exact hveq ▸ hi
    · rw [List.getD_eq_default _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega)] at hi
      exact Bool.noConfusion hi
private lemma cf (g:Gate) (hg:g.op = GateOp.not) {wa wb:List Bool}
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
private lemma eW (gs:List Gate) :
    gs.countP aU + gs.countP (fun q => !aU q) = gs.length:=by
  induction gs with
  | nil=>exact rfl
  | cons g gs ih =>
    rw [List.countP_cons,List.countP_cons]
    cases aU g <;> simp only [Bool.false_eq_true,Bool.not_false,Bool.not_true,ite_true,ite_false,List.length_cons] <;> omega
def mM (T p0 p1 p2 p3:Nat):Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
theorem ds {T Tp V p0 p1 p2 p3:Nat} {E} (hTp:Nat.beq (kx T) Tp = true)
    (hnm:mM T p0 p1 p2 p3 = true)
    (hB:bo Tp [0,1,2,3,4,5] E = true)
    (hf:g9 true [0,1,2,3,4,5] Tp (V - 2))
    {t:Nat} (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (kJ T) t) (hlt:t < V):False:=by
  classical
  have hTpEq:(if T.testBit 0 then T ^^^ bB else T) = Tp:=Nat.eq_of_beq_eq_true hTp
  have hB' : bo (if T.testBit 0 then T ^^^ bB else T) [0,1,2,3,4,5] E = true:=hTpEq.symm ▸ hB
  simp only [mM,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0,hp1⟩,hp2⟩,hp3⟩,h01'⟩,h12'⟩,h23'⟩,ht0⟩,ht1⟩,ht2⟩,ht3⟩:=hnm
  have h01:p0 &&& p1 = p0:=Nat.eq_of_beq_eq_true h01'
  have h12:p1 &&& p2 = p1:=Nat.eq_of_beq_eq_true h12'
  have h23:p2 &&& p3 = p2:=Nat.eq_of_beq_eq_true h23'
  obtain ⟨C,legal,hs,correct⟩:=h
  change C.gates.length ≤ t at hs
  have twoNots:2 ≤ C.gates.countP aU:=by
    by_contra hlt2
    have hle1:C.gates.countP aU ≤ 1:=by omega
    let x:=fun p:Nat=>List.ofFn fun i:Fin 6=>p.testBit i
    have eval_bit : ∀ (p:Nat) (hp:p < 64),C.eval (x p) = T.testBit p:=by
      intro p hp
      rw [correct];unfold kJ;have:=jC ⟨p,hp⟩;simp only at this;rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP aU) with h0 | hpos
    · have hno : ∀ g ∈ C.gates,aU g = false:=fun g hg=>Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw:(C.wires (x p1)).getD C.output false = true :=
        bD C.gates (cl C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (cF p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0:C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
    · have h1:C.gates.countP aU = 1:=by omega
      obtain ⟨pre,g,post,eqg,hgnot,hpre,hpost⟩:=dP C.gates h1
      have lgpre : ∀ q ∈ pre,q.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq=>legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost : ∀ q ∈ post,q.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq=>legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop:g.op = GateOp.not:=by cases hgo:g.op <;> simp only [aU,hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
      let stepW:=fun (w:List Bool) (q:Gate)=>w ++ [q.op.eval (q.inputs.map fun j=>w.getD j false)]
      let preW:=fun p:Nat=>pre.foldl stepW (x p)
      let gval:=fun p:Nat=>g.op.eval (g.inputs.map fun j=>(preW p).getD j false)
      have wsplit : ∀ p:Nat,C.wires (x p) = post.foldl stepW (preW p ++ [gval p]):=by
        intro p;unfold Circuit.wires;rw [eqg,List.foldl_append,List.foldl_cons]
      have hpre01 : ∀ i,(preW p0).getD i false = true → (preW p1).getD i false = true :=
        bD pre (cl pre lgpre hpre) (x p0) (x p1) rfl (cF p0 p1 h01)
      have hpre12 : ∀ i,(preW p1).getD i false = true → (preW p2).getD i false = true :=
        bD pre (cl pre lgpre hpre) (x p1) (x p2) rfl (cF p1 p2 h12)
      have hpre23 : ∀ i,(preW p2).getD i false = true → (preW p3).getD i false = true :=
        bD pre (cl pre lgpre hpre) (x p2) (x p3) rfl (cF p2 p3 h23)
      have l01:(preW p0).length = (preW p1).length:=by
        dsimp only [preW,stepW];rw [cH,cH];simp only [x,List.length_ofFn]
      have l23:(preW p2).length = (preW p3).length:=by
        dsimp only [preW,stepW];rw [cH,cH];simp only [x,List.length_ofFn]
      cases hv1:gval p1
      · have hv2:gval p2 = false:=by
          by_contra hv2t
          have h2t:gval p2 = true:=by cases hq:gval p2;exact absurd (by simp only [hq]) hv2t;rfl
          have:=cf g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this;exact Bool.noConfusion this
        have hv3:gval p3 = false:=by
          by_contra hv3t
          have h3t:gval p3 = true:=by cases hq:gval p3;exact absurd (by simp only [hq]) hv3t;rfl
          have:=cf g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this;exact Bool.noConfusion this
        have hstep23:=d5 l23 hpre23 (hv2.trans hv3.symm)
        have hw:(C.wires (x p3)).getD C.output false = true:=by
          rw [wsplit p3]
          apply bD post (cl post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append,List.length_cons,List.length_nil,l23]) hstep23 C.output
          rw [← wsplit p2];exact (eval_bit p2 hp2).trans ht2
        have hq0:C.eval (x p3) = false:=(eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
      · have hv0:gval p0 = true:=cf g hgop hpre01 hv1
        have hstep01:=d5 l01 hpre01 (hv0.trans hv1.symm)
        have hw:(C.wires (x p1)).getD C.output false = true:=by
          rw [wsplit p1]
          apply bD post (cl post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append,List.length_cons,List.length_nil,l01]) hstep01 C.output
          rw [← wsplit p0];exact (eval_bit p0 hp0).trans ht0
        have hq0:C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
  have hsum:=eW C.gates
  have lt:C.gates.countP (fun q => !aU q) < V - 2:=by omega
  obtain ⟨k,hk,run⟩:=jz hB' true C legal (fun h=>Bool.noConfusion h) (Or.inr rfl) correct
  exact ik hB hf k (by omega) (hTpEq ▸ run)
def d0 (base:Nat):Nat → Nat → List Nat
  | 0,_=>[]
  | n + 1,w=>Nat.mod w base :: d0 base n (Nat.div w base)
def hK (base pK:Nat) (pL:List Nat):List Nat :=
  pL.flatMap (d0 base pK)
def fb (m i:Nat):Nat:=Nat.mod (Nat.div m (Nat.pow 16 i)) 16
def cu (c r:Nat):Bool :=
  bif Nat.blt c 2 then Nat.beq c 1
  else fv (xN (Nat.sub (Nat.div c 2) 1)) r ^^ fv c 0
def fc (m r:Nat):Nat :=
  Nat.mod ((List.range 6).foldl (fun q i =>
    q + (if cu (fb m i) r then Nat.pow 2 i else 0)) 0) 64

def dw (R:List Nat) (T:Nat) (R' : List Nat) (G d:Nat)
    (vs:List Nat) (m:Nat) (fl:Bool):Bool :=
  vs.all R.contains &&
  R.all (fun i=>let c:=fb m i
    (Nat.blt c 2 || R'.contains (Nat.sub (Nat.div c 2) 1)) &&
    (List.range 64).all (fun r=>fv (xN i) (fc m r) == cu c r)) &&
  (List.range 64).all (fun r=>let q:=fc m r;fv d q && ((fv T q ^^ fl) == fv G r))
theorem ac {R T R' E' G d k vs m fl} (b:bo G R' E' = true) (lo:g9 true R' G k)
    (h:dw R T R' G d vs m fl = true):cC true R T (d,k,vs,fl):=by
  have bp:=bQ b
  simp only [dw,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,
    List.contains_eq_mem,List.mem_range,decide_eq_true_eq,beq_iff_eq,gC] at h
  obtain ⟨⟨hv,hm⟩,ht⟩:=h
  let f:aT → aT:=fun r=>⟨fc m r,Nat.mod_lt _ (by decide)⟩
  have hd (r:aT):bit (f r) (W d) = true:=(aA _ _).trans (ht r.val r.isLt).1
  have hs : ∀ a ∈ bg R,D true ((bg R').map af) (ad f (af a)):=by
    intro a ha
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    obtain ⟨hj,he⟩:=hm i hi
    let c:=fb m i
    change Nat.blt c 2 = true ∨ Nat.sub (Nat.div c 2) 1 ∈ R' at hj
    change ∀ r < 64,_ = cu c r at he
    cases hc:Nat.blt c 2 with
    | true =>
      refine Or.inr (Or.inl ⟨Nat.beq c 1,?_⟩)
      funext r
      change bit (f r) (W (xN i)) = Nat.beq c 1
      rw [aA]
      exact (he r.val r.isLt).trans (by simp only [cu,hc,Bool.cond_true])
    | false =>
      have hj' := hj.resolve_left (fun hbad=>by rw [hc] at hbad;cases hbad)
      let j:=Nat.sub (Nat.div c 2) 1
      have av:D true ((bg R').map af) (af (W (xN j))) :=
        Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj'))
      have e:ad f (af (W (xN i))) = fun r=>bit r (W (xN j)) ^^ fv c 0:=by
        funext r
        change bit (f r) (W (xN i)) = (bit r (W (xN j)) ^^ fv c 0)
        rw [aA,aA]
        exact (he r.val r.isLt).trans (by simp only [cu,hc,Bool.cond_false,j,gC])
      rw [e]
      cases hp:fv c 0
      · simp only [Bool.xor_false]
        exact av
      · simp only [Bool.xor_true]
        exact bz rfl av
  have e:ad f (af (W T)) = if fl then fA (af (W G)) else af (W G):=by
    funext r
    have hr:=(ht r.val r.isLt).2
    change bit (f r) (W T) = _
    rw [aA]
    cases fl
    · simp only [Bool.xor_false] at hr
      exact hr.trans (aA _ _).symm
    · simp only [Bool.xor_true] at hr
      change T.testBit (fc m r.val) = !(bit r (W G))
      rw [aA,← hr,Bool.not_not]
  refine ⟨⟨f,bg R',hd,hs,?_,?_⟩,hv⟩
  · rw [e]
    cases fl
    · exact bT bp.2.2.2.2.2
    · intro hc
      apply bT bp.2.2.2.2.2
      rw [← ci (af (W G))]
      exact bP hc
  · rw [e]
    cases fl
    · exact lo
    · intro p ab hp ha
      change D true ab (fA (af (W G))) at ha
      have hh:=bz rfl ha
      rw [ci] at hh
      exact lo p ab hp hh
def U (b n:Nat) (ws:List Nat):List Nat:=hK b n ws
def WX (len b n:Nat) (ws:List Nat):Index Nat :=
  bx ((U b n ws).take len)
def ga (w:Nat):Nat × Nat × Nat :=
  (Nat.mod w 4,Nat.mod (Nat.div w 4) 8,Nat.mod (Nat.div w 32) 8)
def JC (base:Nat):Nat → Nat → List (Nat × List (Nat × Nat × Nat))
  | 0,_=>[]
  | fuel + 1,w =>
    let head:=Nat.mod w base
    let count:=Nat.mod head 8
    let aj:=Nat.div w base
    let gates:=(d0 256 count aj).map ga
    (Nat.div head 8,gates) :: JC base fuel (Nat.div aj (Nat.pow 256 count))
def ee (dict:Index Nat) (cY:Nat):List Nat → List Nat → List (List Nat)
  | [],acc=>[acc.reverse]
  | x :: xs,acc =>
    if Nat.blt x cY then ee dict cY xs ((c7 dict x).getD 0 :: acc)
    else
      let row:=acc.reverse
      row :: ee dict cY xs ((row.take (Nat.sub x cY)).reverse)
def F (dict:Index Nat) (cY:Nat) (ws:List Nat):List (List Nat) :=
  ee dict cY ws []
abbrev L:=dj true
abbrev B := @Index.leaf (List Nat)
abbrev Z:=fZ true
theorem S {T R E t n0 n1 bX M N bd cq aE PM QM cuts aO k nE nl} {nx:Index (List Nat)}
    (hc:eT true R T E t n0 n1 bX M N bd cq aE PM QM cuts aO)
    (hp:L T k nE) (hn:nl = nE.length) (hx:Index.flatten nx = nE)
    (d:List (List Nat)) (hs:List Nat)
    (h:cj true T k n0 n1 nl bX bd cq aE PM QM cuts aO t.perms nx d hs = true) :
    L T (k + 1) d :=
  dR hs hc hp hn hx h
abbrev bk:=BinaryTree (Option Nat)
abbrev V (value:Nat):bk := .node (some value) .nil .nil
abbrev J (left right:bk):bk := .node none left right
def dk:Nat → Nat → List Nat → List bk → bk
  | 0,_,_,t :: _=>t
  | 0,_,_,[] => .nil
  | fuel + 1,w,xs,ts =>
    let aj:=Nat.div w 2
    if Nat.beq (Nat.mod w 2) 0 then
      match xs with
      | x :: more=>dk fuel aj more (V x :: ts)
      | [] => .nil
    else
      match ts with
      | r :: l :: more=>dk fuel aj xs (J l r :: more)
      | _ => .nil
def K (len shape b n:Nat) (ws:List Nat):bk :=
  dk len shape (U b n ws) []
def ea:bk → Nat → Nat × Nat
  | .nil,w=>(0,w)
  | .node (some v) _ _,w=>(v,w)
  | .node none l r,w =>
    if Nat.beq (Nat.mod w 2) 0 then ea l (Nat.div w 2) else ea r (Nat.div w 2)
def dq (fx:bk) (escape b:Nat):Nat → Nat → List Nat
  | 0,_=>[]
  | fuel + 1,w =>
    if Nat.ble w 1 then [] else
      let (v,aj):=ea fx w
      if Nat.beq v escape then Nat.mod aj b :: dq fx escape b fuel (Nat.div aj b)
      else v :: dq fx escape b fuel aj
def Y (fx:bk) (escape b:Nat) (ws:List Nat):List Nat :=
  ws.flatMap (dq fx escape b 512)
abbrev A R T (ss:List X) := ∀ s ∈ ss,cC true R T s
theorem bc {R T}:A R T []:=fun _ h=>by cases h
theorem ae {R T s ss} (h:cC true R T s) (hs:A R T ss) :
    A R T (s :: ss):=by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact hs x hx
theorem fy {R T a b} (ha:A R T a) (hb:A R T b) :
    A R T (a ++ b):=by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact ha x hx
  · exact hb x hx
abbrev Bp T R E:=bo T R E = true
abbrev Lo R T k:=g9 true R T k
abbrev Cf R T E (t:Tabs) q p n ct :=
  eT true R T E t q q (2 ^ n - 1) p n (2 ^ n) (aV n p) (2 ^ (p * n) - 1)
    (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) ct (Index.leaf [])
def ai (z:List X):Index (Nat × List (Nat × Nat × Nat)) → Index bS
  | .nil => .nil
  | .node (.inl xs) _ _=>Index.leaf (xs.map (aG true z))
  | .node (.inr k) l r=>Index.branch k (ai z l) (ai z r)
abbrev IC := @Index.branch (Nat × List (Nat × Nat × Nat))
abbrev BC := @Index.leaf (Nat × List (Nat × Nat × Nat))
theorem H (z b):Index.flatten (ai z b) = (Index.flatten b).map (aG true z):=by
  induction b with
  | nil=>rfl
  | node tag l r hl hr =>
    cases tag with
    | inl xs=>rfl
    | inr k=>simp only [ai,Index.branch,Index.flatten,hl,hr,List.map_append]
def Wd:Index Nat:=WX 102 18446744073709551616 32 [0x555055505550555055005500ff00ff00550055005500550050505050505050503300330033003300303030303030303022aa22aa22aa22aa22222222222222220fff00000fff00000f0f0f0f000000000f0f00000f0f00000f00ff000f00ff000f000f000f000f000f0000000f0000000c0c0c0c0c0c0c0c0aaa0aaa0aaa0aaa0a0a0a0a0a0a0a0a00ff0000ffff000000fa00fa00fa00fa00f000f000f000f000cc00cc00cc00cc00aa00aaaaaaaaaa00aa00aa22aa22aa00aa00aa00aa00aa00880088888888880000ff000000ff000000f0f00000f0f00000aaaa0000aaaa000000aa0000aaaa00000000ff00ff0000000000aaaaaaaa0000000088888888,0xeeeeeeeeeeeeeeeeeeaaeeaaeeaaeeaae0e0e0e0e0e0e0e0dcdcdcdcdcdcdcdccf00cf00cf00cf00cccccccccccccccccc00cc00cc00cc00c0f0c0f0c0f0c0f0c0c0c0c0c0c0c0c0aaaaaaaaaaaaaaaaaaaaaaaa00aa00aaaaaaaaaa00000000aaaaaa00aaaa0000aaaa8800aaaa8800aaaa0000aaaa0000aaa0aaa0aaa0aaa0aa00aa00aa00aa00aa00aa0000000000a2a2a2a2a2a2a2a2a0f0a0f0a0f0a0f0a0a0a0a0a0a0a0a088ff88ff0000000088888888888888888888888800880088888888880000000088008800ff00ff008800880088008800880088000000000077ff77ff00000000777777770000000077007700ff00ff007700770077007700,0xfff0fff0fff0fff0fff0fff000000000fff0f0f0fff0f0f0ffccffccffccffccffaaffaaffaaffaaffaaff00aaaa8800ffaaff00aaaa0000ff0fff0f00000000ff0fff00ff0fff00ff00ff00ff00ff00ff00ff0088008800ff00ff0077007700ff00ff0055005500ff00ff0000000000ff00f000ff00f000ff000f00ff000f00ff000000ff000000fcfcfcfcfcfcfcfcfafafafafafafafafaaafaaafaaafaaafa00fa00fa00fa00f5f0f5f0f5f0f5f0f3f0f3f0f3f0f3f0f2f2f2f2f2f2f2f2f0ff0000f0ff0000f0f0fff0f0f0fff0f0f0f0f0f0f0f0f0f0f0f0f000000000f0f00000f0f00000f030f030f030f030f000ff00f000ff00f000f000f000f000,0xffffffff88888888ffffffff00000000ffffff00ffff0000fffff0f0fffff0f0ffff8800ffff8800ffff0000ffff0000]
def fd:=0x2828282828282828
def ip:List Nat:=[0,1,2]
def nN:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,1,5)]
theorem io:Bp fd ip nN:=by decide +kernel
def mQ:List X:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jI:A ip fd mQ :=
  bc
def nM:=(BC [])
def pN:=ai mQ nM
def nO:Tabs:=((Index.flatten nM).map (aG true mQ),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nP:az true ip fd nO :=
  an (al jI (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gg:Cf ip fd nN nO 0 2 6 pN:=O io nP (H _ _) (by decide +kernel)
def qu:bk:=K 17 0x1d264 128 585 [0x36566334574a47f6]
def jJ:=F Wd 102 ((U 128 73 [0x2b5398c0f]).take 5)
def pO:=(B jJ)
def jK:=F Wd 102 (Y qu 118 128 [0x27abbc])
def pP:=(B jK)
def nQ:=F Wd 102 ((U 128 73 [0x115d36]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mP:Lo ip fd 4:=by
  have f1:=S gg (nx:=B []) (nl:=0) (Z fd 0) rfl rfl
  have q1:L fd 1 jJ:=(f1 jJ (U 2 512 []) (by decide +kernel))
  have e1:2 = jJ.length:=by decide +kernel
  have f2:=S gg (nx:=pO) q1 e1 rfl
  have q2:L fd 2 jK:=(f2 jK (U 2 512 [0x2]) (by decide +kernel))
  have e2:2 = jK.length:=by decide +kernel
  have f3:=S gg (nx:=pP) q2 e2 rfl
  have q3:L fd 3 nQ:=(f3 nQ (U 4 256 [0x39]) (by decide +kernel))
  exact ag io q3 (by decide +kernel)
def fh:=0x2c2c2c2c2c2c2c2c
def iQ:List Nat:=[0,1,2]
def ot:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem gh:Bp fh iQ ot:=by decide +kernel
def m6:List X:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jR:A iQ fh m6 :=
  bc
def os:=(BC [])
def pT:=ai m6 os
def ou:Tabs:=((Index.flatten os).map (aG true m6),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ov:az true iQ fh ou :=
  an (al jR (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gi:Cf iQ fh ot ou 0 3 5 pT:=O gh ov (H _ _) (by decide +kernel)
def qq:bk:=K 21 0x1f2164 128 585 [0xd959c319a2baecfdebc]
def jS:=F Wd 102 (Y qq 118 128 [0xa0e2])
def pU:=(B jS)
def jT:=F Wd 102 (Y qq 118 128 [0x1526cf6d76c7])
def pV:=(B jT)
def ow:=F Wd 102 ((U 128 73 [0x115d36]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iP:Lo iQ fh 4:=by
  have f1:=S gi (nx:=B []) (nl:=0) (Z fh 0) rfl rfl
  have q1:L fh 1 jS:=(f1 jS (U 2 512 []) (by decide +kernel))
  have e1:2 = jS.length:=by decide +kernel
  have f2:=S gi (nx:=pU) q1 e1 rfl
  have q2:L fh 2 jT:=(f2 jT (U 2 512 [0x1]) (by decide +kernel))
  have e2:4 = jT.length:=by decide +kernel
  have f3:=S gi (nx:=pV) q2 e2 rfl
  have q3:L fh 3 ow:=(f3 ow (U 4 256 [0x63]) (by decide +kernel))
  exact ag gh q3 (by decide +kernel)
def eh:=0xae00ae00ae00ae0
def hU:List Nat:=[0,1,2,3]
def oP:List (Nat × Nat × Nat):=[(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
theorem hS:Bp eh hU oP:=by decide +kernel
def oT:List X:=[(0x3333,4,[0,2,3],false),(0xcccc,4,[0,2,3],false)]
def nm:List X:=oT
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem j5:A hU eh nm :=
  (show A hU eh oT from ae (ac (m:=0x6402) io mP (by decide +kernel)) (ae (ac (m:=0x6412) gh iP (by decide +kernel)) (bc)))
def oO:=(BC (JC 16 12 0x4396543a4214014092212296821a21920108))
def pZ:=ai nm oO
def oQ:Tabs:=((Index.flatten oO).map (aG true nm),[],[[]],[5,6,7,9,11],[0,1,2,3,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oR:az true hU eh oQ :=
  an (al j5 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gj:Cf hU eh oP oQ 12 5 11 pZ:=O hS oR (H _ _) (by decide +kernel)
def qr:bk:=K 57 0x1cf93272646e4c8 128 585 [0x3a8b3664b950182f58acf9d384078d1199b682633b6ad37edd6]
def qv:bk:=K 25 0x1de4990 16 1024 [0x15432ba9876c0]
def j6:=F Wd 102 (Y qr 118 128 [0x23d7c877abafe23eb49f0d23ed48fe52fe8a7e6aa])
def p4:=(B j6)
def j7:=F Wd 102 (Y qr 118 128 [0x18b20848fafa1edf88fe9a47f7523faa91fc548fe688fe4a47f5447f05])
def p5:=(B j7)
def oS:=F Wd 102 ((U 128 73 [0xad15d36]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem j4:Lo hU eh 6:=by
  have f3:=S gj (nx:=B []) (nl:=0) (Z eh 2) rfl rfl
  have q3:L eh 3 j6:=(f3 j6 (U 16 128 [0xa4]) (by decide +kernel))
  have e3:9 = j6.length:=by decide +kernel
  have f4:=S gj (nx:=p4) q3 e3 rfl
  have q4:L eh 4 j7:=(f4 j7 (U 32 102 [0x17c4206c8011840ea20e1008205c2610002c080c5081800a420]) (by decide +kernel))
  have e4:12 = j7.length:=by decide +kernel
  have f5:=S gj (nx:=p5) q4 e4 rfl
  have q5:L eh 5 oS:=(f5 oS (Y qv 12 32 [0x17ad6ed1700e8ac6ccd82e6ac9e0]) (by decide +kernel))
  exact ag hS q5 (by decide +kernel)
def fi:=0x3e3e3e3e3e3e3e3e
def jq:List Nat:=[0,1,2]
def o4:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem fN:Bp fi jq o4:=by decide +kernel
def nq:List X:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem j8:A jq fi nq :=
  bc
def o3:=(BC [])
def p6:=ai nq o3
def o5:Tabs:=((Index.flatten o3).map (aG true nq),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem o6:az true jq fi o5 :=
  an (al j8 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gk:Cf jq fi o4 o5 0 5 3 p6:=O fN o6 (H _ _) (by decide +kernel)
def qw:bk:=K 15 0x7914 128 585 [0x90fdb0f7517b66]
def j9:=F Wd 102 ((U 128 73 [0x243a]).take 2)
def p7:=(B j9)
def kc:=F Wd 102 (Y qw 118 128 [0xce893])
def p8:=(B kc)
def o7:=F Wd 102 ((U 128 73 [0x115d36]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem hV:Lo jq fi 4:=by
  have f1:=S gk (nx:=B []) (nl:=0) (Z fi 0) rfl rfl
  have q1:L fi 1 j9:=(f1 j9 (U 2 512 []) (by decide +kernel))
  have e1:1 = j9.length:=by decide +kernel
  have f2:=S gk (nx:=p7) q1 e1 rfl
  have q2:L fi 2 kc:=(f2 kc (U 2 512 [0x1]) (by decide +kernel))
  have e2:2 = kc.length:=by decide +kernel
  have f3:=S gk (nx:=p8) q2 e2 rfl
  have q3:L fi 3 o7:=(f3 o7 (U 4 256 [0x39]) (by decide +kernel))
  exact ag fN q3 (by decide +kernel)
def gl:=0x2e2e2e2e2e2e2e2e
def jr:List Nat:=[0,1,2]
def o9:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6)]
theorem ei:Bp gl jr o9:=by decide +kernel
def nr:List X:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kf:A jr gl nr :=
  bc
def o8:=(BC [])
def p9:=ai nr o8
def pc:Tabs:=((Index.flatten o8).map (aG true nr),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pd:az true jr gl pc :=
  an (al kf (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ns:Cf jr gl o9 pc 0 4 4 p9:=O ei pd (H _ _) (by decide +kernel)
def pe:=F Wd 102 ((U 128 73 [0x115d36]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fO:Lo jr gl 3:=by
  have f2:=S ns (nx:=B []) (nl:=0) (Z gl 1) rfl rfl
  have q2:L gl 2 pe:=(f2 pe (U 2 512 []) (by decide +kernel))
  exact ag ei q2 (by decide +kernel)
def fj:=0x2eea2eea2eea2eea
def hX:List Nat:=[0,1,2,3]
def pg:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
theorem nt:Bp fj hX pg:=by decide +kernel
def pk:List X:=[(0x5555,4,[1,2,3],false),(0xcccc,4,[0,2,3],false),(0xf0f0,3,[0,1,3],false),(0xff00,3,[0,1,2],false)]
def nu:List X:=pk
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kg:A hX fj nu :=
  (show A hX fj pk from ae (ac (m:=0x6420) io mP (by decide +kernel)) (ae (ac (m:=0x6412) fN hV (by decide +kernel)) (ae (ac (m:=0x6142) ei fO (by decide +kernel)) (ae (ac (m:=0x1642) ei fO (by decide +kernel)) (bc)))))
def pf:=(BC (JC 32 4 0x6208))
def qb:=ai nu pf
def ph:Tabs:=((Index.flatten pf).map (aG true nu),[],[[]],[1,3,5,6,7,9,10,11,13],[0,2,4,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pi:az true hX fj ph :=
  an (al kg (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem js:Cf hX fj pg ph 4 9 7 qb:=O nt pi (H _ _) (by decide +kernel)
def qx:bk:=K 11 0x724 128 585 [0x1d36ed02b45]
def kh:=F Wd 102 (Y qx 118 128 [0x307b])
def qc:=(B kh)
def pj:=F Wd 102 ((U 128 73 [0xad15d36]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qa:Lo hX fj 6:=by
  have f4:=S js (nx:=B []) (nl:=0) (Z fj 3) rfl rfl
  have q4:L fj 4 kh:=(f4 kh (U 2 512 [0x1]) (by decide +kernel))
  have e4:1 = kh.length:=by decide +kernel
  have f5:=S js (nx:=qc) q4 e4 rfl
  have q5:L fj 5 pj:=(f5 pj (U 8 170 [0x28c01200024069364b000]) (by decide +kernel))
  exact ag nt q5 (by decide +kernel)
def ej:=0x2efa2efa2efa2efa
def hY:List Nat:=[0,1,2,3]
def pm:List (Nat × Nat × Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem nw:Bp ej hY pm:=by decide +kernel
def pt:List X:=[(0x5555,4,[1,2,3],false),(0xcccc,4,[0,2,3],false),(0xff00,3,[0,1,2],false)]
def ny:List X:=pt
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ki:A hY ej ny :=
  (show A hY ej pt from ae (ac (m:=0x6420) gh iP (by decide +kernel)) (ae (ac (m:=0x6412) fN hV (by decide +kernel)) (ae (ac (m:=0x1642) ei fO (by decide +kernel)) (bc))))
def pl:=(BC (JC 32 4 0x4008110))
def qe:=ai ny pl
def pn:Tabs:=((Index.flatten pl).map (aG true ny),[],[[]],[1,3,4,5,6,7,9,10,11,13],[0,2,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem po:az true hY ej pn :=
  an (al ki (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gm:Cf hY ej pm pn 4 10 6 qe:=O nw po (H _ _) (by decide +kernel)
def qt:bk:=K 21 0x1d9318 128 585 [0x15bb677c4f3406ce9cc5]
def kj:=F Wd 102 (Y qt 118 128 [0x3c9ad151])
def qf:=(B kj)
def kk:=F Wd 102 (Y qt 118 128 [0x1e2e5f11de623])
def qg:=(B kk)
def pq:=F Wd 102 ((U 128 73 [0xad15d36]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qd:Lo hY ej 6:=by
  have f3:=S gm (nx:=B []) (nl:=0) (Z ej 2) rfl rfl
  have q3:L ej 3 kj:=(f3 kj (U 2 512 []) (by decide +kernel))
  have e3:2 = kj.length:=by decide +kernel
  have f4:=S gm (nx:=qf) q3 e3 rfl
  have q4:L ej 4 kk:=(f4 kk (U 8 170 [0x410161d]) (by decide +kernel))
  have e4:3 = kk.length:=by decide +kernel
  have f5:=S gm (nx:=qg) q4 e4 rfl
  have q5:L ej 5 pq:=(f5 pq (U 8 170 [0x20189029249402492249]) (by decide +kernel))
  exact ag nw q5 (by decide +kernel)
def gn:=0xafe0afe0afe0afe
def jt:List Nat:=[0,1,2,3]
def pv:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem nz:Bp gn jt pv:=by decide +kernel
def nA:List X:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kl:A jt gn nA :=
  bc
def pu:=(BC [])
def qi:=ai nA pu
def pw:Tabs:=((Index.flatten pu).map (aG true nA),[],[],[1,2,3,4,5,6,7,9,11],[0,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem px:az true jt gn pw :=
  an (al kl (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nB:Cf jt gn pv pw 0 9 7 qi:=O nz px (H _ _) (by decide +kernel)
def py:=F Wd 102 ((U 128 73 [0xad15d36]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qh:Lo jt gn 4:=by
  have f3:=S nB (nx:=B []) (nl:=0) (Z gn 2) rfl rfl
  have q3:L gn 3 py:=(f3 py (U 2 512 []) (by decide +kernel))
  exact ag nz q3 (by decide +kernel)
def fm:=0x6a6a6a6a6a6a6a6a
def ju:List Nat:=[0,1,2]
def pA:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,2,6)]
theorem fk:Bp fm ju pA:=by decide +kernel
def nC:List X:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem km:A ju fm nC :=
  bc
def pz:=(BC [])
def qj:=ai nC pz
def pB:Tabs:=((Index.flatten pz).map (aG true nC),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pC:az true ju fm pB :=
  an (al km (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gp:Cf ju fm pA pB 0 4 4 qj:=O fk pC (H _ _) (by decide +kernel)
def qy:bk:=K 15 0x7918 128 585 [0xd19a2916cdfb3a]
def kn:=F Wd 102 ((U 64 85 [0xdf6]).take 2)
def qk:=(B kn)
def ko:=F Wd 102 (Y qy 118 128 [0x9f9713])
def ql:=(B ko)
def pD:=F Wd 102 ((U 128 73 [0x115d36]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem go:Lo ju fm 4:=by
  have f1:=S gp (nx:=B []) (nl:=0) (Z fm 0) rfl rfl
  have q1:L fm 1 kn:=(f1 kn (U 2 512 []) (by decide +kernel))
  have e1:1 = kn.length:=by decide +kernel
  have f2:=S gp (nx:=qk) q1 e1 rfl
  have q2:L fm 2 ko:=(f2 ko (U 2 512 [0x0]) (by decide +kernel))
  have e2:3 = ko.length:=by decide +kernel
  have f3:=S gp (nx:=ql) q2 e2 rfl
  have q3:L fm 3 pD:=(f3 pD (U 8 170 [0x306a]) (by decide +kernel))
  exact ag fk q3 (by decide +kernel)
def fp:=0x6e6e6e6e6e6e6e6e
def jv:List Nat:=[0,1,2]
def pF:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,3,7)]
theorem fn:Bp fp jv pF:=by decide +kernel
def nD:List X:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kp:A jv fp nD :=
  bc
def pE:=(BC [])
def qm:=ai nD pE
def pG:Tabs:=((Index.flatten pE).map (aG true nD),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pH:az true jv fp pG :=
  an (al kp (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gr:Cf jv fp pF pG 0 5 3 qm:=O fn pH (H _ _) (by decide +kernel)
def qz:bk:=K 15 0x7914 128 585 [0x8ab558f74dbb66]
def kq:=F Wd 102 ((U 64 85 [0xead]).take 2)
def qn:=(B kq)
def ks:=F Wd 102 (Y qz 118 128 [0xb5863])
def qo:=(B ks)
def pI:=F Wd 102 ((U 128 73 [0x115d36]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gq:Lo jv fp 4:=by
  have f1:=S gr (nx:=B []) (nl:=0) (Z fp 0) rfl rfl
  have q1:L fp 1 kq:=(f1 kq (U 2 512 []) (by decide +kernel))
  have e1:1 = kq.length:=by decide +kernel
  have f2:=S gr (nx:=qn) q1 e1 rfl
  have q2:L fp 2 ks:=(f2 ks (U 2 512 [0x1]) (by decide +kernel))
  have e2:2 = ks.length:=by decide +kernel
  have f3:=S gr (nx:=qo) q2 e2 rfl
  have q3:L fp 3 pI:=(f3 pI (U 4 256 [0xb1]) (by decide +kernel))
  exact ag fn q3 (by decide +kernel)
def cO:=0x3cec3cec3cec3cec
def ep:List Nat:=[0,1,2,3]
def kL:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,4,12)]
theorem d6:Bp cO ep kL:=by decide +kernel
def kO:List X:=[(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0xf0f0,4,[0,1,3],false)]
def iq:List X:=kO
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ir:A ep cO iq :=
  (show A ep cO kO from ae (ac (m:=0x6420) fk go (by decide +kernel)) (ae (ac (m:=0x6421) fn gq (by decide +kernel)) (ae (ac (m:=0x6142) fN hV (by decide +kernel)) (bc))))
def kK:=(BC (JC 32 6 0x1092cc84a404c008))
def nS:=ai iq kK
def kM:Tabs:=((Index.flatten kK).map (aG true iq),[],[[]],[2,3,5,6,7,10,11,12,13],[0,1,4,8,9,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mR:az true ep cO kM :=
  an (al ir (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fe:Cf ep cO kL kM 6 9 7 nS:=O d6 mR (H _ _) (by decide +kernel)
def pR:bk:=K 23 0x7c8b24 128 585 [0xcddb3dc8ada139362eb3a]
def pQ:bk:=K 13 0x1ec0 8 1365 [0x1a3a50]
def gH:=F Wd 102 ((U 128 73 [0xad09d36]).take 4)
def nU:=(B gH)
def gI:=F Wd 102 (Y pR 118 128 [0x13ccbcc4dfccb1fcca1])
def nV:=(B gI)
def kN:=F Wd 102 ((U 128 73 [0xad15d36]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fJ:Lo ep cO 6:=by
  have f3:=S fe (nx:=B []) (nl:=0) (Z cO 2) rfl rfl
  have q3:L cO 3 gH:=(f3 gH (U 8 170 [0x4]) (by decide +kernel))
  have e3:1 = gH.length:=by decide +kernel
  have f4:=S fe (nx:=nU) q3 e3 rfl
  have q4:L cO 4 gI:=(f4 gI (U 8 170 [0x219045c88]) (by decide +kernel))
  have e4:4 = gI.length:=by decide +kernel
  have f5:=S fe (nx:=nV) q4 e4 rfl
  have q5:L cO 5 kN:=(f5 kN (Y pQ 6 16 [0xaaabfb7cfc7aa980230]) (by decide +kernel))
  exact ag d6 q5 (by decide +kernel)
def cP:=0x2ce02ce02ce02ce0
def es:List Nat:=[0,1,2,3]
def kQ:List (Nat × Nat × Nat):=[(0,4,5),(1,4,6),(2,1,5),(3,2,10)]
theorem it:Bp cP es kQ:=by decide +kernel
def kT:List X:=[(0x5555,4,[1,2,3],false),(0xaaaa,4,[2,1,3],false),(0xf0f0,3,[0,1,3],false),(0xff00,4,[0,1,2],false)]
def iu:List X:=kT
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iv:A es cP iu :=
  (show A es cP kT from ae (ac (m:=0x6420) io mP (by decide +kernel)) (ae (ac (m:=0x6241) fk go (by decide +kernel)) (ae (ac (m:=0x6142) ei fO (by decide +kernel)) (ae (ac (m:=0x1642) gh iP (by decide +kernel)) (bc)))))
def kP:=(BC (JC 32 8 0x400a0100911240102310))
def nX:=ai iu kP
def kR:Tabs:=((Index.flatten kP).map (aG true iu),[],[[]],[5,6,7,10,11,13],[0,1,2,3,4,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mS:az true es cP kR :=
  an (al iv (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ff:Cf es cP kQ kR 8 6 10 nX:=O it mS (H _ _) (by decide +kernel)
def nY:bk:=K 21 0x1e8a70 128 585 [0xe7b3b74db3e66e6ab45]
def gJ:=F Wd 102 (Y nY 118 128 [0x10ee4fea27d6])
def nZ:=(B gJ)
def gK:=F Wd 102 (Y nY 118 128 [0x8fe50fa8a1d6])
def n5:=(B gK)
def kS:=F Wd 102 ((U 128 73 [0xad15d36]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nW:Lo es cP 6:=by
  have f3:=S ff (nx:=B []) (nl:=0) (Z cP 2) rfl rfl
  have q3:L cP 3 gJ:=(f3 gJ (U 8 170 [0x1ad]) (by decide +kernel))
  have e3:3 = gJ.length:=by decide +kernel
  have f4:=S ff (nx:=nZ) q3 e3 rfl
  have q4:L cP 4 gK:=(f4 gK (U 16 128 [0x891157575557594328a123]) (by decide +kernel))
  have e4:3 = gK.length:=by decide +kernel
  have f5:=S ff (nx:=n5) q4 e4 rfl
  have q5:L cP 5 kS:=(f5 kS (U 16 128 [0x1011111a180091111220032232222]) (by decide +kernel))
  exact ag it q5 (by decide +kernel)
def d7:=0xacacacacacacacac
def fL:List Nat:=[0,1,2]
def kV:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem fK:Bp d7 fL kV:=by decide +kernel
def ix:List X:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iy:A fL d7 ix :=
  bc
def kU:=(BC [])
def n6:=ai ix kU
def kW:Tabs:=((Index.flatten kU).map (aG true ix),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mT:az true fL d7 kW :=
  an (al iy (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jL:Cf fL d7 kV kW 0 4 4 n6:=O fK mT (H _ _) (by decide +kernel)
def kX:=F Wd 102 ((U 128 73 [0x115d36]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iw:Lo fL d7 3:=by
  have f2:=S jL (nx:=B []) (nl:=0) (Z d7 1) rfl rfl
  have q2:L d7 2 kX:=(f2 kX (U 2 512 []) (by decide +kernel))
  exact ag fK q2 (by decide +kernel)
def cQ:=0x2ef02ef02ef02ef0
def et:List Nat:=[0,1,2,3]
def kZ:List (Nat × Nat × Nat):=[(0,8,9),(1,8,10),(2,0,4),(3,1,9)]
theorem gL:Bp cQ et kZ:=by decide +kernel
def k5:List X:=[(0x5555,4,[1,2,3],false),(0xaaaa,4,[2,3,1],false),(0x3333,3,[0,2,3],false),(0xff00,3,[0,1,2],false)]
def iz:List X:=k5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iA:A et cQ iz :=
  (show A et cQ k5 from ae (ac (m:=0x6420) gh iP (by decide +kernel)) (ae (ac (m:=0x4261) fn gq (by decide +kernel)) (ae (ac (m:=0x6402) fK iw (by decide +kernel)) (ae (ac (m:=0x1642) ei fO (by decide +kernel)) (bc)))))
def kY:=(BC (JC 32 10 0x10c28c96246532a18909242102310))
def n7:=ai iz kY
def k3:Tabs:=((Index.flatten kY).map (aG true iz),[],[[]],[4,5,6,7,9,10,11,13],[0,1,2,3,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mU:az true et cQ k3 :=
  an (al iA (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fg:Cf et cQ kZ k3 10 8 8 n7:=O gL mU (H _ _) (by decide +kernel)
def n8:bk:=K 31 0x7e4989a8 128 585 [0x80e4d13cf25c1bcd15d36d1da756]
def pS:bk:=K 21 0x1ce4a4 16 1024 [0x2198763540a]
def gM:=F Wd 102 (Y n8 118 128 [0x439b8778c3d1bcb])
def n9:=(B gM)
def gN:=F Wd 102 (Y n8 118 128 [0x415a2fe6e57f1968a72cca75e6538f])
def oa:=(B gN)
def k4:=F Wd 102 ((U 128 73 [0xad15d36]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem k0:Lo et cQ 6:=by
  have f3:=S fg (nx:=B []) (nl:=0) (Z cQ 2) rfl rfl
  have q3:L cQ 3 gM:=(f3 gM (U 8 170 [0xdf7]) (by decide +kernel))
  have e3:4 = gM.length:=by decide +kernel
  have f4:=S fg (nx:=n9) q3 e3 rfl
  have q4:L cQ 4 gN:=(f4 gN (U 16 128 [0x41011001100ab89098cd235]) (by decide +kernel))
  have e4:7 = gN.length:=by decide +kernel
  have f5:=S fg (nx:=oa) q4 e4 rfl
  have q5:L cQ 5 k4:=(f5 k4 (Y pS 10 32 [0x5436f1a309b896502fdb9ffff4ffe]) (by decide +kernel))
  exact ag gL q5 (by decide +kernel)
def dx:=0xaac0aac0aac0aac0
def ew:List Nat:=[0,1,2,3]
def k7:List (Nat × Nat × Nat):=[(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem gO:Bp dx ew k7:=by decide +kernel
def lc:List X:=[(0xcccc,3,[0,2,3],false)]
def iB:List X:=lc
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iC:A ew dx iB :=
  (show A ew dx lc from ae (ac (m:=0x6412) fK iw (by decide +kernel)) (bc))
def k6:=(BC (JC 16 1 0x0))
def ob:=ai iB k6
def k9:Tabs:=((Index.flatten k6).map (aG true iB),[],[],[6,7,9,11,13,15],[0,1,2,3,4,5,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mV:az true ew dx k9 :=
  an (al iC (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jM:Cf ew dx k7 k9 1 6 10 ob:=O gO mV (H _ _) (by decide +kernel)
def lb:=F Wd 102 ((U 128 73 [0xad15d36]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem k8:Lo ew dx 4:=by
  have f3:=S jM (nx:=B []) (nl:=0) (Z dx 2) rfl rfl
  have q3:L dx 3 lb:=(f3 lb (U 2 512 [0x0]) (by decide +kernel))
  exact ag gO q3 (by decide +kernel)
def dy:=0xafc0afc0afc0afc
def ex:List Nat:=[0,1,2,3]
def lf:List (Nat × Nat × Nat):=[(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem gP:Bp dy ex lf:=by decide +kernel
def lj:List X:=[(0xaaaa,4,[1,2,3],false),(0xf0f,3,[0,1,3],false)]
def iD:List X:=lj
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iE:A ex dy iD :=
  (show A ex dy lj from ae (ac (m:=0x6421) fN hV (by decide +kernel)) (ae (ac (m:=0x6042) fK iw (by decide +kernel)) (bc)))
def ld:=(BC (JC 16 4 0x42141108))
def oc:=ai iD ld
def lh:Tabs:=((Index.flatten ld).map (aG true iD),[],[],[2,3,4,5,6,7,9,11],[0,1,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mW:az true ex dy lh :=
  an (al iE (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jN:Cf ex dy lf lh 4 8 8 oc:=O gP mW (H _ _) (by decide +kernel)
def li:=F Wd 102 ((U 128 73 [0xad15d36]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lg:Lo ex dy 5:=by
  have f4:=S jN (nx:=B []) (nl:=0) (Z dy 3) rfl rfl
  have q4:L dy 4 li:=(f4 li (U 4 256 [0xe050]) (by decide +kernel))
  exact ag gP q4 (by decide +kernel)
def cv:=0xafafc000afafc00
def ey:List Nat:=[0,1,2,3,4]
def ll:List (Nat × Nat × Nat):=[(0,16,17),(1,8,10),(2,8,12),(3,2,10),(4,1,17)]
theorem iF:Bp cv ey ll:=by decide +kernel
def lp:List X:=[(0x55555555,6,[2,1,3,4],false),(0xaaaaaaaa,6,[1,4,3,2],false),(0x33333333,6,[0,2,4,3],false),(0xcccccccc,6,[0,2,3,4],false),(0xf0f0f0f,4,[0,1,3,4],false),(0xff00ff00,5,[0,1,2,4],false),(0x33330000,3,[0,2,3],false)]
def iG:List X:=lp
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iH:A ey cv iG :=
  (show A ey cv lp from ae (ac (m:=0x86240) hS j4 (by decide +kernel)) (ae (ac (m:=0x46821) d6 fJ (by decide +kernel)) (ae (ac (m:=0x68402) it nW (by decide +kernel)) (ae (ac (m:=0x86412) gL k0 (by decide +kernel)) (ae (ac (m:=0x86042) gO k8 (by decide +kernel)) (ae (ac (m:=0x81642) gP lg (by decide +kernel)) (ae (ac (m:=0x16402) ei fO (by decide +kernel)) (bc))))))))
def lk:=(IC 16 (BC (JC 64 16 0x4305a11ca64474a299da64451196825001408019d9628c20)) (IC 16 (BC (JC 32 16 0x8963123c5992c6166cb105972c21654a245912c0164cb5251f2cf1)) (BC (JC 32 15 0x35651d30ad5a6a0c0b409a22d19680a226391e514cca8a63146a3ca259f512cca))))
def oe:=ai iG lk
def lm:Tabs:=((Index.flatten lk).map (aG true iG),[],[[]],[10,11,12,13,14,15,17,19,20,21,22,23,25,27],[0,1,2,3,4,5,6,7,8,9,16,18,24,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mX:az true ey cv lm :=
  an (al iH (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem dV:Cf ey cv ll lm 47 14 18 oe:=O iF mX (H _ _) (by decide +kernel)
def oh:bk:=K 57 0x1dca27e4c9c9170 128 585 [0x608054376d59ab45cf8aed7a3427c78c509058705d362e4f469]
def og:bk:=K 95 0x774ce4c8fe264c8bc4c9f510 64 682 [0x495c4d2aa281f6da5d508e36b9a16585949e48debc52aea6875140b24f22db0c1c60c1]
def gQ:=F Wd 102 ((U 128 73 [0x4574d8b86]).take 5)
def oi:=(B gQ)
def gR:=F Wd 102 (Y oh 118 128 [0xfbd43ddc1eae0f4707bd8a38bf48ca1fa54e0f9e21c8c1ef6a367e951b1fb329fbd51b60fd2a563e7b52b])
def oj:=(B gR)
def gS:=F Wd 102 (Y oh 118 128 [0x17de87b38a3d3323d3da87e951b3f4a8c1fa54acfd2a16])
def ok:=(B gS)
def ln:=F Wd 102 ((U 128 73 [0x60ad15d36]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem od:Lo ey cv 8:=by
  have f4:=S dV (nx:=B []) (nl:=0) (Z cv 3) rfl rfl
  have q4:L cv 4 gQ:=(f4 gQ (U 2 512 []) (by decide +kernel))
  have e4:1 = gQ.length:=by decide +kernel
  have f5:=S dV (nx:=oi) q4 e4 rfl
  have q5:L cv 5 gR:=(f5 gR (U 64 85 [0x43a810430c104330306c14694c94c3259238e48e43250c1146bcc04318584c8a181f30294c9233440890c149348404c043bce30b]) (by decide +kernel))
  have e5:16 = gR.length:=by decide +kernel
  have f6:=S dV (nx:=oj) q5 e5 rfl
  have q6:L cv 6 gS:=(f6 gS (Y og 47 64 [0x489b99378ae4a7cfa1c266870abfbef95abfbb50c17f3312c2ac219fbe90c0ef50307107d9e0339d2f1016099033e81ff0c59f87e7f179ffec7e8fe67f322ff,0x1eb82c77ff3e4dc77dea7a2ffcfeebce7ff83e26704fc7ff6e2eb81bdf81f7bcf937bdce7c57451bdf637b1bdf7d91366c8ffcaf0baa999ecb828581a92ec931b,0x7f30f54ece72c0800dd0dd30ba12482ec2cc0ccc305ff2f6344cd5988a8a18d1bddbb676cedbdfcf92fefe6bcfff3baf5ceffafebf6e2]) (by decide +kernel))
  have e6:8 = gS.length:=by decide +kernel
  have f7:=S dV (nx:=ok) q6 e6 rfl
  have q7:L cv 7 ln:=(f7 ln (Y og 47 64 [0x13c14f55c96f5d9745c54cf355649248cec959248d333332673332699492]) (by decide +kernel))
  exact ag iF q7 (by decide +kernel)
def dz:=0x2888288828882888
def ez:List Nat:=[0,1,2,3]
def lr:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,9,13),(3,5,13)]
theorem gT:Bp dz ez lr:=by decide +kernel
def lw:List X:=[(0xaaaa,4,[1,2,3],false)]
def iI:List X:=lw
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iJ:A ez dz iI :=
  (show A ez dz lw from ae (ac (m:=0x6421) fk go (by decide +kernel)) (bc))
def lq:=(BC (JC 16 4 0x4714610441))
def ol:=ai iI lq
def lu:Tabs:=((Index.flatten lq).map (aG true iI),[],[],[3,7,11,13],[0,1,2,4,5,6,8,9,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mY:az true ez dz lu :=
  an (al iJ (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jO:Cf ez dz lr lu 4 4 12 ol:=O gT mY (H _ _) (by decide +kernel)
def lv:=F Wd 102 ((U 128 73 [0xad15d36]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ls:Lo ez dz 5:=by
  have f4:=S jO (nx:=B []) (nl:=0) (Z dz 3) rfl rfl
  have q4:L dz 4 lv:=(f4 lv (U 4 256 [0x380555]) (by decide +kernel))
  exact ag gT q4 (by decide +kernel)
def dA:=0x6aea6aea6aea6aea
def eA:List Nat:=[0,1,2,3]
def ly:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,7,15)]
theorem gU:Bp dA eA ly:=by decide +kernel
def lC:List X:=[(0xcccc,4,[0,2,3],false)]
def iK:List X:=lC
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iL:A eA dA iK :=
  (show A eA dA lC from ae (ac (m:=0x6412) fn gq (by decide +kernel)) (bc))
def lx:=(BC (JC 16 5 0x4614414214010))
def om:=ai iK lx
def lA:Tabs:=((Index.flatten lx).map (aG true iK),[],[],[1,3,5,6,7,9,11,13,14],[0,2,4,8,10,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mZ:az true eA dA lA :=
  an (al iL (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jP:Cf eA dA ly lA 5 9 7 om:=O gU mZ (H _ _) (by decide +kernel)
def lB:=F Wd 102 ((U 128 73 [0xad15d36]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lz:Lo eA dA 5:=by
  have f4:=S jP (nx:=B []) (nl:=0) (Z dA 3) rfl rfl
  have q4:L dA 4 lB:=(f4 lB (U 8 170 [0x118000011]) (by decide +kernel))
  exact ag gU q4 (by decide +kernel)
def dB:=0x2cec2cec2cec2cec
def eB:List Nat:=[0,1,2,3]
def lE:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
theorem iM:Bp dB eB lE:=by decide +kernel
def lH:List X:=[(0xaaaa,4,[1,2,3],false),(0xf0f0,3,[0,1,3],false)]
def iN:List X:=lH
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iO:A eB dB iN :=
  (show A eB dB lH from ae (ac (m:=0x6421) fn gq (by decide +kernel)) (ae (ac (m:=0x6142) ei fO (by decide +kernel)) (bc)))
def lD:=(BC (JC 16 4 0x42140180))
def oq:=ai iN lD
def lF:Tabs:=((Index.flatten lD).map (aG true iN),[],[],[2,3,5,6,7,10,11,13],[0,1,4,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem m5:az true eB dB lF :=
  an (al iO (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jQ:Cf eB dB lE lF 4 8 8 oq:=O iM m5 (H _ _) (by decide +kernel)
def lG:=F Wd 102 ((U 128 73 [0xad15d36]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oo:Lo eB dB 5:=by
  have f4:=S jQ (nx:=B []) (nl:=0) (Z dB 3) rfl rfl
  have q4:L dB 4 lG:=(f4 lG (U 4 256 [0x5e50]) (by decide +kernel))
  exact ag iM q4 (by decide +kernel)
def dC:=0x2ccc2ccc2ccc2ccc
def eC:List Nat:=[0,1,2,3]
def lJ:List (Nat × Nat × Nat):=[(0,12,13),(1,0,2),(2,9,13),(3,5,13)]
theorem gV:Bp dC eC lJ:=by decide +kernel
def lN:List X:=[(0xf0f0,4,[0,1,3],false)]
def iR:List X:=lN
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iS:A eC dC iR :=
  (show A eC dC lN from ae (ac (m:=0x6142) gh iP (by decide +kernel)) (bc))
def lI:=(BC (JC 16 5 0x4314012212110))
def ox:=ai iR lI
def lL:Tabs:=((Index.flatten lI).map (aG true iR),[],[],[2,3,6,7,10,11,13],[0,1,4,5,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem m7:az true eC dC lL :=
  an (al iS (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jU:Cf eC dC lJ lL 5 7 9 ox:=O gV m7 (H _ _) (by decide +kernel)
def lM:=F Wd 102 ((U 128 73 [0xad15d36]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lK:Lo eC dC 5:=by
  have f4:=S jU (nx:=B []) (nl:=0) (Z dC 3) rfl rfl
  have q4:L dC 4 lM:=(f4 lM (U 8 170 [0x23011]) (by decide +kernel))
  exact ag gV q4 (by decide +kernel)
def dD:=0x6eee6eee6eee6eee
def eD:List Nat:=[0,1,2,3]
def lP:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,11,15),(3,7,15)]
theorem iT:Bp dD eD lP:=by decide +kernel
def lS:List X:=[(0xf0f0,4,[0,1,3],false)]
def iU:List X:=lS
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iV:A eD dD iU :=
  (show A eD dD lS from ae (ac (m:=0x6142) fn gq (by decide +kernel)) (bc))
def lO:=(BC (JC 16 5 0x4614414214010))
def oz:=ai iU lO
def lQ:Tabs:=((Index.flatten lO).map (aG true iU),[],[],[1,2,3,5,6,7,9,10,11,13,14],[0,4,8,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem m8:az true eD dD lQ :=
  an (al iV (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jV:Cf eD dD lP lQ 5 11 5 oz:=O iT m8 (H _ _) (by decide +kernel)
def lR:=F Wd 102 ((U 128 73 [0xad15d36]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oy:Lo eD dD 5:=by
  have f4:=S jV (nx:=B []) (nl:=0) (Z dD 3) rfl rfl
  have q4:L dD 4 lR:=(f4 lR (U 8 170 [0x8c0440]) (by decide +kernel))
  exact ag iT q4 (by decide +kernel)
def d8:=0xacecacecacecacec
def fM:List Nat:=[0,1,2,3]
def lU:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
theorem eE:Bp d8 fM lU:=by decide +kernel
def iW:List X:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iX:A fM d8 iW :=
  bc
def lT:=(BC [])
def oA:=ai iW lT
def lV:Tabs:=((Index.flatten lT).map (aG true iW),[],[],[2,3,5,6,7,10,11,13,15],[0,1,4,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem m9:az true fM d8 lV :=
  an (al iX (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jW:Cf fM d8 lU lV 0 9 7 oA:=O eE m9 (H _ _) (by decide +kernel)
def lW:=F Wd 102 ((U 128 73 [0xad15d36]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gW:Lo fM d8 4:=by
  have f3:=S jW (nx:=B []) (nl:=0) (Z d8 2) rfl rfl
  have q3:L d8 3 lW:=(f3 lW (U 2 512 []) (by decide +kernel))
  exact ag eE q3 (by decide +kernel)
def dE:=0xaac0eac0aac0eac0
def eF:List Nat:=[0,1,2,3,4]
def lY:List (Nat × Nat × Nat):=[(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,14,30)]
theorem iY:Bp dE eF lY:=by decide +kernel
def l3:List X:=[(0xcccccccc,4,[0,2,3,4],false)]
def iZ:List X:=l3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem i0:A eF dE iZ :=
  (show A eF dE l3 from ae (ac (m:=0x86412) eE gW (by decide +kernel)) (bc))
def lX:=(BC (JC 16 1 0x0))
def oC:=ai iZ lX
def lZ:Tabs:=((Index.flatten lX).map (aG true iZ),[],[],[6,7,9,11,13,14,15,22,23,25,27,29,31],[0,1,2,3,4,5,8,10,12,16,17,18,19,20,21,24,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem na:az true eF dE lZ :=
  an (al i0 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jX:Cf eF dE lY lZ 1 13 19 oC:=O iY na (H _ _) (by decide +kernel)
def l0:=F Wd 102 ((U 128 73 [0x60ad15d36]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oB:Lo eF dE 5:=by
  have f4:=S jX (nx:=B []) (nl:=0) (Z dE 3) rfl rfl
  have q4:L dE 4 l0:=(f4 l0 (U 2 512 [0x0]) (by decide +kernel))
  exact ag iY q4 (by decide +kernel)
def dF:=0xae0e0e00ae0e0e0
def eG:List Nat:=[0,1,2,3,4]
def l5:List (Nat × Nat × Nat):=[(0,4,5),(1,4,6),(2,1,5),(3,17,25),(4,9,25)]
theorem i3:Bp dF eG l5:=by decide +kernel
def l8:List X:=[(0x22222222,4,[2,3,4],false),(0x33333333,5,[0,2,3,4],false),(0xcccccccc,5,[0,2,3,4],false),(0xff00ff00,6,[0,1,2,4],false)]
def i4:List X:=l8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem i5:A eG dF i4 :=
  (show A eG dF l8 from ae (ac (m:=0x64201) fk go (by decide +kernel)) (ae (ac (m:=0x86402) gT ls (by decide +kernel)) (ae (ac (m:=0x86412) gV lK (by decide +kernel)) (ae (ac (m:=0x81642) hS j4 (by decide +kernel)) (bc)))))
def l4:=(BC (JC 32 8 0x6bcb565a72d19c0208))
def oE:=ai i4 l4
def l6:Tabs:=((Index.flatten l4).map (aG true i4),[],[],[5,6,7,13,14,15,21,22,23,25,27],[0,1,2,3,4,8,9,10,11,12,16,17,18,19,20,24,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ne:az true eG dF l6 :=
  an (al i5 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jY:Cf eG dF l5 l6 8 11 21 oE:=O i3 ne (H _ _) (by decide +kernel)
def pX:bk:=K 17 0x19724 16 1024 [0x32765418]
def l7:=F Wd 102 ((U 128 73 [0x60ad15d36]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oD:Lo eG dF 7:=by
  have f6:=S jY (nx:=B []) (nl:=0) (Z dF 5) rfl rfl
  have q6:L dF 6 l7:=(f6 l7 (Y pX 8 8 [0x55555e328455ffff8ffeaaaaabf8f]) (by decide +kernel))
  exact ag i3 q6 (by decide +kernel)
def dG:=0x3efe3efe3efe3efe
def eH:List Nat:=[0,1,2,3]
def mc:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
theorem gX:Bp dG eH mc:=by decide +kernel
def mg:List X:=[(0x5555,4,[1,2,3],false)]
def i6:List X:=mg
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem i7:A eH dG i6 :=
  (show A eH dG mg from ae (ac (m:=0x6420) fn gq (by decide +kernel)) (bc))
def l9:=(BC (JC 16 5 0x4614414214010))
def oF:=ai i6 l9
def me:Tabs:=((Index.flatten l9).map (aG true i6),[],[],[1,2,3,4,5,6,7,9,10,11,12,13],[0,8,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nf:az true eH dG me :=
  an (al i7 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jZ:Cf eH dG mc me 5 12 4 oF:=O gX nf (H _ _) (by decide +kernel)
def mf:=F Wd 102 ((U 128 73 [0xad15d36]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem md:Lo eH dG 5:=by
  have f4:=S jZ (nx:=B []) (nl:=0) (Z dG 3) rfl rfl
  have q4:L dG 4 mf:=(f4 mf (U 8 170 [0x8d1000]) (by decide +kernel))
  exact ag gX q4 (by decide +kernel)
def dH:=0xafcfefc0afcfefc
def eI:List Nat:=[0,1,2,3,4]
def mi:List (Nat × Nat × Nat):=[(0,8,9),(1,0,2),(2,0,4),(3,1,9),(4,10,26)]
theorem i8:Bp dH eI mi:=by decide +kernel
def ml:List X:=[(0xaaaaaaaa,5,[1,2,3,4],false),(0xf0f0f0f,4,[0,1,3,4],false)]
def i9:List X:=ml
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jc:A eI dH i9 :=
  (show A eI dH ml from ae (ac (m:=0x86421) gX md (by decide +kernel)) (ae (ac (m:=0x86042) eE gW (by decide +kernel)) (bc)))
def mh:=(BC (JC 16 4 0x6a168108))
def oH:=ai i9 mh
def mj:Tabs:=((Index.flatten mh).map (aG true i9),[],[],[2,3,4,5,6,7,9,10,11,12,13,14,15,18,19,20,21,22,23,25,27],[0,1,8,16,17,24,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ng:az true eI dH mj :=
  an (al jc (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem j0:Cf eI dH mi mj 4 21 11 oH:=O i8 ng (H _ _) (by decide +kernel)
def mk:=F Wd 102 ((U 128 73 [0x60ad15d36]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oG:Lo eI dH 6:=by
  have f5:=S j0 (nx:=B []) (nl:=0) (Z dH 4) rfl rfl
  have q5:L dH 5 mk:=(f5 mk (U 4 256 [0xe050]) (by decide +kernel))
  exact ag i8 q5 (by decide +kernel)
def dI:=0x6ac06ac06ac06ac0
def eJ:List Nat:=[0,1,2,3]
def mn:List (Nat × Nat × Nat):=[(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem jd:Bp dI eJ mn:=by decide +kernel
def mr:List X:=[(0xaaaa,4,[3,1,2],false)]
def je:List X:=mr
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jf:A eJ dI je :=
  (show A eJ dI mr from ae (ac (m:=0x2641) fk go (by decide +kernel)) (bc))
def mm:=(BC (JC 16 4 0x4714614410))
def oJ:=ai je mm
def mo:Tabs:=((Index.flatten mm).map (aG true je),[],[],[6,7,9,11,13,14],[0,1,2,3,4,5,8,10,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nh:az true eJ dI mo :=
  an (al jf (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem j1:Cf eJ dI mn mo 4 6 10 oJ:=O jd nh (H _ _) (by decide +kernel)
def mq:=F Wd 102 ((U 128 73 [0xad15d36]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oI:Lo eJ dI 5:=by
  have f4:=S j1 (nx:=B []) (nl:=0) (Z dI 3) rfl rfl
  have q4:L dI 4 mq:=(f4 mq (U 4 256 [0xe5400]) (by decide +kernel))
  exact ag jd q4 (by decide +kernel)
def dJ:=0x3eee3eee3eee3eee
def eK:List Nat:=[0,1,2,3]
def mu:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
theorem jg:Bp dJ eK mu:=by decide +kernel
def mx:List X:=[(0xf0f0,4,[0,1,3],false)]
def jh:List X:=mx
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ji:A eK dJ jh :=
  (show A eK dJ mx from ae (ac (m:=0x6142) fN hV (by decide +kernel)) (bc))
def mt:=(BC (JC 16 3 0x2212110))
def oL:=ai jh mt
def mv:Tabs:=((Index.flatten mt).map (aG true jh),[],[],[1,2,3,5,6,7,9,10,11,12,13],[0,4,8,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ni:az true eK dJ mv :=
  an (al ji (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem j2:Cf eK dJ mu mv 3 11 5 oL:=O jg ni (H _ _) (by decide +kernel)
def mw:=F Wd 102 ((U 128 73 [0xad15d36]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oK:Lo eK dJ 5:=by
  have f4:=S j2 (nx:=B []) (nl:=0) (Z dJ 3) rfl rfl
  have q4:L dJ 4 mw:=(f4 mw (U 4 256 [0x9]) (by decide +kernel))
  exact ag jg q4 (by decide +kernel)
def dK:=0x3cccf8883cccf888
def eL:List Nat:=[0,1,2,3,4]
def mA:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,8,12),(3,4,12),(4,2,18)]
theorem jj:Bp dK eL mA:=by decide +kernel
def mD:List X:=[(0x55555555,5,[1,2,3,4],false),(0xaaaaaaaa,5,[1,2,3,4],false),(0xcccccccc,5,[0,4,2,3],false),(0xf0f0f0f0,6,[0,3,1,4],false),(0x55550000,4,[1,2,3],false)]
def jk:List X:=mD
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jl:A eL dK jk :=
  (show A eL dK mD from ae (ac (m:=0x86420) jd oI (by decide +kernel)) (ae (ac (m:=0x86421) gU lz (by decide +kernel)) (ae (ac (m:=0x48612) jg oK (by decide +kernel)) (ae (ac (m:=0x84162) d6 fJ (by decide +kernel)) (ae (ac (m:=0x16420) fk go (by decide +kernel)) (bc))))))
def my:=(BC (JC 64 5 0x20610200))
def oN:=ai jk my
def mB:Tabs:=((Index.flatten my).map (aG true jk),[],[],[3,7,11,12,13,14,15,18,19,22,23,26,27,28,29],[0,1,2,4,5,6,8,9,10,16,17,20,21,24,25,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nj:az true eL dK mB :=
  an (al jl (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem j3:Cf eL dK mA mB 5 15 17 oN:=O jj nj (H _ _) (by decide +kernel)
def pY:bk:=K 11 0x668 8 1365 [0x286b]
def mC:=F Wd 102 ((U 128 73 [0x60ad15d36]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oM:Lo eL dK 7:=by
  have f6:=S j3 (nx:=B []) (nl:=0) (Z dK 5) rfl rfl
  have q6:L dK 6 mC:=(f6 mC (Y pY 5 8 [0x76db6d800005555555febffffebff]) (by decide +kernel))
  exact ag jj q6 (by decide +kernel)
def bG:=0x77fa7770aaaa8800
def de:List Nat:=[0,1,2,3,4,5]
def mF:List (Nat × Nat × Nat):=[(0,10,11),(1,9,11),(2,32,36),(3,3,11),(4,1,17),(5,4,36)]
theorem jm:Bp bG de mF:=by decide +kernel
def mI:List X:=[(0xcccccccccccccccc,8,[4,2,3,5,0],false),(0xff00ff00ff00ff,5,[4,2,5,0,1],false),(0xf000f000f000f00,6,[4,5,0,1],false),(0xffff0000ffff,7,[3,2,5,0,1],false),(0xffffffff00000000,6,[4,2,3,0,1],false),(0x808080808080808,3,[4,3,5],false),(0xa0a0a0a0a0a0a0a,6,[4,3,1,5],false),(0xa0a0a0a0a0a0a0a0,6,[4,3,5,1],false)]
def mJ:List X:=[(0xa000a000a000a00,4,[4,1,5],false),(0xaaaa0000aaaa,6,[3,2,5,1],false),(0xaaaaaaaa00000000,4,[4,2,3,1],false),(0xc0c0c0c0c0c0c0c0,6,[4,3,5,0],false),(0xcc00cc00cc00cc,4,[4,2,5,0],false),(0xcccc3333cccc3333,7,[2,5,0,1,3],false),(0xcccc0000cccc,6,[3,2,5,0],false),(0xcccc0000cccc0000,6,[2,0,5,3],false)]
def mK:List X:=[(0xcccccccc00000000,5,[4,2,3,0],false),(0xf000f000f000f0,4,[4,5,0,1],false),(0xf000f000f000f000,6,[4,5,0,1],false),(0xf0f00000f0f,5,[3,5,0,1],false),(0xf0f00000f0f0,5,[3,5,0,1],false),(0xf0f00000f0f0000,5,[0,3,5,1],false),(0xf0f00000f0f00000,5,[0,5,1,3],false),(0xf0f0f0f00000000,5,[4,3,0,1],false)]
def mL:List X:=[(0xf0000000f00,4,[5,0,1],false),(0xf0000000f000000,4,[0,5,1],false),(0xff00ff00000000,4,[4,2,0,1],false),(0xffff000000000000,5,[2,0,3,1],false)]
def jn:List X:=((mI ++ mJ) ++ (mK ++ mL))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jo:A de bG jn :=
  (fy (fy (show A de bG mI from ae (ac (m:=0x82641a) iF od (by decide +kernel)) (ae (ac (m:=0x6204a8) iY oB (by decide +kernel)) (ae (ac (m:=0x421086) d6 fJ (by decide +kernel)) (ae (ac (m:=0x6024a8) i3 oD (by decide +kernel)) (ae (ac (m:=0x1264a8) i8 oG (by decide +kernel)) (ae (ac (m:=0x624011) ei fO (by decide +kernel)) (ae (ac (m:=0x824061) nt qa (by decide +kernel)) (ae (ac (m:=0x624181) nw qd (by decide +kernel)) (bc))))))))) (show A de bG mJ from ae (ac (m:=0x621041) fN hV (by decide +kernel)) (ae (ac (m:=0x602481) hS j4 (by decide +kernel)) (ae (ac (m:=0x126481) nz qh (by decide +kernel)) (ae (ac (m:=0x624118) gL k0 (by decide +kernel)) (ae (ac (m:=0x620418) gO k8 (by decide +kernel)) (ae (ac (m:=0x48a286) jj oM (by decide +kernel)) (ae (ac (m:=0x602418) hS j4 (by decide +kernel)) (ae (ac (m:=0x618214) d6 fJ (by decide +kernel)) (bc)))))))))) (fy (show A de bG mK from ae (ac (m:=0x126418) gP lg (by decide +kernel)) (ae (ac (m:=0x420186) eE gW (by decide +kernel)) (ae (ac (m:=0x421186) d6 fJ (by decide +kernel)) (ae (ac (m:=0x402086) gT ls (by decide +kernel)) (ae (ac (m:=0x402186) gV lK (by decide +kernel)) (ae (ac (m:=0x614082) gU lz (by decide +kernel)) (ae (ac (m:=0x418162) iT oy (by decide +kernel)) (ae (ac (m:=0x124086) iM oo (by decide +kernel)) (bc))))))))) (show A de bG mL from ae (ac (m:=0x201064) fk go (by decide +kernel)) (ae (ac (m:=0x411062) fn gq (by decide +kernel)) (ae (ac (m:=0x120486) eE gW (by decide +kernel)) (ae (ac (m:=0x116284) gX md (by decide +kernel)) (bc)))))))
def mE:=(IC 48 (IC 16 (BC (JC 256 16 0x8301180058a020a898c8804088d0086028)) (IC 16 (BC (JC 256 16 0x689968a168918b016439604966796759a08c1a40c930386801640146018c01)) (BC (JC 256 16 0x8068a24068926869646a3a68643a8c409a608c228c602264d98c21b268028c197881643a60a940b1)))) (IC 32 (IC 16 (BC (JC 256 16 0x8e215080694a84693a20689a6939a98c1a6081a88c1a6831683948a28c1a64598b68024141)) (BC (JC 256 16 0x40496847928c421a428c1a81443a408c1a68409268229a6a39aa8c1a866a3a4068baab8c1a6840ba68b96b39))) (IC 16 (BC (JC 256 16 0x421960212099409168800240718540924019d8605980011044a99060198801)) (BC (JC 256 16 0xc0424147914681ae4602458168196859b84391688302b06359229940b96321)))))
def oV:=ai jn mE
def mG:Tabs:=((Index.flatten mE).map (aG true jn),[],[[]],[11,15,17,19,21,23,25,27,29,31,36,37,38,40,41,42,44,45,46,49,51,52,53,54,55,56,57,58,60,61,62],[0,1,2,3,4,5,6,7,8,9,10,12,13,14,16,18,20,22,24,26,28,30,32,33,34,35,39,43,47,48,50,59,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nn:az true de bG mG :=
  an (al jo (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cG:Cf de bG mF mG 112 31 33 oV:=O jm nn (H _ _) (by decide +kernel)
def jp:bk:=K 113 0x1e6d8a89ec878f93272639327c930 128 585 [0x66c0c5100eccd3a0c37db64ad4b565b2294c5d3a33deb14e23564b8f192c3860903aed545ea9426488d087080f1d568092ba]
def np:bk:=K 225 0x1fbe4c9c993c4c9f2632a331dc856c8e3f89907e2f44c5c1cb92f24c8 128 585 [0x9b54684d93223458709d3966c962b446b463b75a5c78901ebc76a92ec6a746a033bab9fcefaa152da6ab426c018a4d632dfb3393880e0979ba7057232e4479e19c075ec8a4c66c5829385a49b0b50410940010086d53e5374931fb139bf6ebc376e05]
def gY:=F Wd 102 (Y jp 118 128 [0x6f2172f2184df672623fcb646b])
def oW:=(B gY)
def gZ:=F Wd 102 (Y jp 118 128 [0xfd2968e5f2db3295b9647d2b6d09f4adb0279f2db31fc8dca56c8d7f4adb7c7d2b72e2fe94056cb6372e72998e536b1df5cc26ca7d2b6cf1f4a61c71e56db5a8,0xd9c5cb38f9329f22b65dd498f2964f171f2db295b246fa56db13e95b644])
def oX:=(B gZ)
def g0:=F Wd 102 (Y jp 118 128 [0x3f5ca3604f73e46e52b6ccae5191afeb946df1f4adb32b9472e2feb94c4753ed8280d95ca0d0cae7cae7c9877d728d9e3e940638e3e95b663946dad47d2b6dab,0x1b38f9671f203fa7c80cafebeeae4c795cb2796c0a2e73e46c5d4f94f96d95ca3246fae51b627d2b6d2feb946c89f6167757f237295b665728e591f5ca3684])
def oY:=(B g0)
def g1:=F Wd 102 (Y jp 118 128 [0x5ca03657280f44d3d7573e573e46ca56dbeb946d2feb946c47d728db5fd728da2feb940634fa7c80ea9f5ceeae7c80c77d3e40771f4a03db2b946ca3eb946dab,0x3451fe9e577a172b9ba796c1f203fae501ed3eb9f203d1f4f901efebf901d27d])
def oZ:=(B g1)
def g2:=F Wd 102 (Y jp 118 128 [0x35c165cae7c9cae4e807f5ca03d1f4a03dfd7280e93eb946df5c81b53eb9032a7d280ee3eb9406a3eb940694])
def o0:=(B g2)
def mH:=F Wd 102 ((U 128 73 [0x3260ad15d36]).take 6)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oU:Lo de bG 10:=by
  have f4:=S cG (nx:=B []) (nl:=0) (Z bG 3) rfl rfl
  have q4:L bG 4 gY:=(f4 gY (U 64 85 [0x309d6]) (by decide +kernel))
  have e4:4 = gY.length:=by decide +kernel
  have f5:=S cG (nx:=oW) q4 e4 rfl
  have q5:L bG 5 gZ:=(f5 gZ (U 128 73 [0x78f79007a014000001e003c7f9803c59d9e00a54803d1401e44590a03e157f1e01402756a94a75000f1f42780702cef8272dc16275400f003e61e960078fc8,0x4b60c25b060c38b0967d83096590a03ec1480]) (by decide +kernel))
  have e5:28 = gZ.length:=by decide +kernel
  have f6:=S cG (nx:=oX) q5 e5 rfl
  have q6:L bG 6 g0:=(f6 g0 (Y np 112 256 [0x6ebaeb85cb7c1f077ee07cefb80f335fdbf75c2edd5d732cdcb7bbc25d062973380de6eb81ffbfafdc0ff5fe64b99affde9430dddddbabae659b96f763ae24e6,0x279482cbe9e07b490492ed420ab905ba499496ebb493c0a7e439f85e879cb94ee2ec3ff5443003a0ba8810f7711df76462647610043a44e43da658e22ee3dbbb,0x2b7dd729b1d8e811dfbec2fbf8f71838df8774c995bdf4594f82e82f63df6e02f830fa50fa9bf72493d0a40d1228215da4ca4b74b740d24f6317de841f6f2299,0xee8399659d7a2726c76fcdcc37e08533e7e047bdd345f0bc25f8017b100d5841002791fc87e47f2b90172f42fe2bbed0dbc1e76fed72fa375cfc296e832cb279,0x9e4ef00ef019dc264f2caa4a4a4149bd26f16314349b8a47c185110029c853f08dbf082ca8318e34cb35e1c1daf24242424575c9e05fc43b5e0c912791efb7e1,0x634aef4a2041a7314a3498cdd32bbd330e3e724cc30efda68be245d84df7dc28ba8ab82ed288150e37428b2925ba572557cafa5ba2be925cc92eeebbbefbbae,0x643366e43366cdfdffff366cd9b8b1fbe6fa6cdc87142dfde77137123d36f783]) (by decide +kernel))
  have e6:36 = g0.length:=by decide +kernel
  have f7:=S cG (nx:=oY) q6 e6 rfl
  have q7:L bG 7 g1:=(f7 g1 (Y np 112 256 [0xc623bcde40306e420f3b88c77957b191c7bc69a311851c6966359d28e20528e38ef3f78306e020f3c694779fbdc2512de34d1c70c7dc61471a598d33678d9a3,0xbd73ac9ba1ad0d686d082003e5f27fe7ff5b643ff07be6be7cf9f07c7390404e2739093b3a86f90450d9c7be7c1f753e7d6b3e44e49f6749f75f286fa3ee38e3,0x558c8a7fea7e1b1930c84000771015407615bc356b6f7ffdcc7fef5915a9573896f6316f556478100845557513f0daa9ace671e7b59cce3df2d3df2d6dbf6a,0xa4f43daed2412498c89151add2641049252492492d78b55cf9f3ab33ad56bd5fd557bc55b71558ac59aa5555aad5579ca117c555eaf2cbc562ab18b422ab202f,0x8ec2bfb63200638e04626ee7d36e53428ee904194b2af46103c8f7db88bf8c3e943e924fc337d46920693e8a49332dd2650c2bb492920924924af4824f6397d2,0x88311f7646677df1d137d787076bc903a1c49039471a060de860843b5f4a25ba64dbbe0f7dc08841cca59d7aa5291c621055e007e40020c5721f46087bed77da,0x1de38d5fd81d80c8092af650114348004ec2ea20041fc6304420a741502215ec607211142333bb23eec8fb8ccef13789bc4dc6f137de26fbbf0b80c58c38bd88,0xb02d7bd55fff5555ef156dc5562b142ae71db3d767ddc5aa34c96e1769480a8f18e3052924128d2abe9249251620d24946924bb8e3ec183efb89bb226dca68d1,0x2d6b5f3e01204020402dd0ac0259027d13e89f0104008a127c61e1e18c3ee1f64c64870fa30cf3d6aabce05f1552faf005554c0aab557caacd55558ad5e2d540,0x21556aaf95af4f555e71abe2aafebc7978ac556314f9116aabc09b56468ce739ae16b3f3aad33a5ae7dfffeab52ae71518ca2af6cf0bb3eee39d73ab73ab5f3e,0x15f3bcff96e717e70deb59bcdff9bfbc5cdfce34dfc5d6b5fa3fff8fde2ebf38d6f06086f378f822ad4f5aad7bd55fff5555e2d557abcb2f158aac629e02a84ac,0xa5bc8958032c2c61ac33cf0d60301969dad19613c9c8326cf3d6b3cf59a9da9ecf3d64a5294a5ad4a6c33cf0d603018276b4601290327f5afbdef7bcff8d5f17,0x179eb2de5dad6b5acf3d66ad3adab4ebb2de5f575b5ab4f225695a79391ee4b7227912b]) (by decide +kernel))
  have e7:26 = g1.length:=by decide +kernel
  have f8:=S cG (nx:=oZ) q7 e7 rfl
  have q8:L bG 8 g2:=(f8 g2 (Y np 112 256 [0x335d75d75aeb8cbae6b5ce94a5174a2e94a5262735ce679e79e39eb19d6baebaf4a5283d2735f6735ff39ae185735b57358fd9ce6b4da739ae939ae939ad9a73,0x164d9465158c5671949ad733cf3cf7213d5b9d57e717a518c711a4e6bece6bfce6a5b9a8fd9f26a9b4f935a326b464d6106735139acd6b9ad6b59eb3d739ad73,0x467bfa7cf3c734fb5a39fde7bf079e386b47ef3df81cd3e071c9ff9ffb7f6fffffffe39fe9ffff7efd35ae736ae6b9a9ea7acf935f13cd79f17e2eabf13f158b,0x6c9d7b2f4a597b2f6ffbff5abae9fbfffd4aebce7bfffd4b5b390bae3f47fff1fa1ad0272903ce61c57eae3f7bdef5296ce7a9e8e8eb4f3dcc467bf787fde1ff,0x10f8310788000000f22e02fc2f6312b75b88f0203d08e1232425297a73b279ce9d679eb5273a51ea5a89a2479cc6b0cf3c35874e3d3929a5064a392bdad6b2e9,0x1685ac00d68015ad686b79c680c60017359ae0057a3f5fdbd50147e8e595361cea865168cbbead6b6b712b71038887d115b11064848e220480381800381e201c7,0x6d6e81c0e001db5badb0dbc7c3e0b6c76dfeefeefee8efeef7f77bfbbfba39fdf9ab5bdf0b55c08ab55ab4ee2f81bc6f1a14706038ac5b2efb1ac7beac62b38c,0x9e78fdbce3385c675f3b35283b3019fb9ff3ff3fbdb771ced0dcf002fe3d5eccfdb3f5766cf4a528cccd39cc39088211addb0fdb0fd1addc7db78fb6f1f01b7d,0xd273a53fa768da23a88ea744e63f47fff1fa1ad1d03a11d4a0e8e3e733c4e70620f3fb632f398ebf6d73d703ae305e939d287d3b741466a33f45c679ce6279c7,0x165187b30d4b6c616d68a5b65185b56718b85ae0c43989e7c10e1aa76b604542ba8ba081002abf38b82db18fa25bfe73eb53ce69d3f7fffa94afdef7ad1fa9dbd,0x148180d619e786b0b5804ed68c02520649eb59ed5cd66d5b4f53cf56b57fbaec387faee7f8513fab39ad3b8d5f13a76afc5f8baa7e27e2d9474fde269d6e7558b,0xbd67ac9b25368818914a6d6b59a9da9ecf3d64ce5a94a53679eb2536b25294b5a9]) (by decide +kernel))
  have e8:12 = g2.length:=by decide +kernel
  have f9:=S cG (nx:=o0) q8 e8 rfl
  have q9:L bG 9 mH:=(f9 mH (U 128 73 [0x463918ea9c6a7a1c8ea0ee830a8cf25471518386732bec615183460d1c3460e183460d183060c2bc0af81dc9a15ee38ad42bd8a8c185468d1833a8d]) (by decide +kernel))
  exact ag jm q9 (by decide +kernel)

def raw:Nat:=8645353760474433536
def wit:Circuit:=⟨[⟨.and,[3,1]⟩,⟨.and,[6,5]⟩,⟨.or,[6,4]⟩,⟨.or,[3,2]⟩,⟨.and,[1,0]⟩,⟨.and,[8,0]⟩,⟨.and,[9,5]⟩,⟨.not,[10]⟩,⟨.and,[13,12]⟩,⟨.not,[7]⟩,⟨.and,[15,11]⟩,⟨.or,[16,14]⟩],17⟩
theorem legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (kJ raw) 12 :=
  ⟨wit,legal,by decide,fX legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (kJ raw) t):12 ≤ t:=by
  by_contra! hlt
  exact ds (T:=raw) (Tp:=bG) (V:=12) (p0:=36) (p1:=39) (p2:=55) (p3:=63)
    (by decide +kernel) (by decide +kernel) jm oU h hlt
end PEqualNP.Outside.V_meta_129082__k12

theorem PEqualNP.Outside.V_meta_129082__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8645353760474433536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8645353760474433536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129082__k12.upper, PEqualNP.Outside.V_meta_129082__k12.lower⟩
