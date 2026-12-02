import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128801__k12
open PEqualNP.CircuitLowerBounds
abbrev aI:=BitVec 64
abbrev aU:=Fin 64
def zero:aI:=0
def dm:aI:=BitVec.allOnes 64
def fy (a:aI):aI := ~~~a
def bB (d:Nat) (a b:aI):aI :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def aH (a:aI):Prop:=a ≠ zero ∧ a ≠ dm
def aJ (u:Bool) (d:Nat):Prop:=d < 2 ∨ (u = true ∧ d < 4)
def dr (d:Nat):Nat:=if d = 2 then 3 else if d = 3 then 2 else d
theorem aK {u d} (h:aJ u d):d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3):=by
  rcases h with h | ⟨h,j⟩
  · omega
  · have:d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3:=by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem fc {u d} (h:aJ u d) (a b:aI):bB d a b = bB (dr d) b a:=by
  rcases aK h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp only [bB,dr,Nat.reduceEqDiff,ite_false,ite_true,BitVec.and_comm,BitVec.or_comm]
theorem gH {u d} (h:aJ u d):aJ u (dr d) ∧ dr (dr d) = d:=by
  rcases aK h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨Or.inl (by decide),rfl⟩
  · exact ⟨Or.inl (by decide),rfl⟩
  · refine ⟨Or.inr ⟨hu,by decide⟩,rfl⟩
  · refine ⟨Or.inr ⟨hu,by decide⟩,rfl⟩
def Live (u:Bool) (aA:aI):Nat → Finset aI → Prop
  | 0,S=>S = {aA} ∧ aH aA
  | k + 1,S => ∃ (U:Finset aI) (a b:aI) (d:Nat),aJ u d ∧ S = insert a (insert b U) ∧
      aH a ∧ aH b ∧ a ≠ b ∧
      bB d a b ∉ insert a (insert b U) ∧ Live u aA k (insert (bB d a b) U)
theorem Live.stop {u} {aA:aI} (hp:aH aA):Live u aA 0 {aA}:=⟨rfl,hp⟩
theorem Live.binary {u} {aA:aI} {k:Nat} {U:Finset aI} {a b:aI} {d:Nat} (hd:aJ u d)
    (ha:aH a) (hb:aH b) (hab:a ≠ b)
    (hfresh:bB d a b ∉ insert a (insert b U)) (tail:Live u aA k (insert (bB d a b) U)) :
    Live u aA (k + 1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {aA:aI} {bg : ∀ (k:Nat) (S:Finset aI),Live u aA k S → Prop}
    (stop : ∀ (hp:aH aA),bg 0 {aA} (Live.stop hp))
    (binary : ∀ {k:Nat} {U:Finset aI} {a b:aI} {d:Nat} (hd:aJ u d)
      (ha:aH a) (hb:aH b) (hab:a ≠ b)
      (hfresh:bB d a b ∉ insert a (insert b U)) (tail:Live u aA k (insert (bB d a b) U)),
      bg k (insert (bB d a b) U) tail →
      bg (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k:Nat} {S:Finset aI} (h:Live u aA k S):bg k S h:=by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩:=h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩:=h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma dz {u aA k S} (h:Live u aA k S) : ∀ a ∈ S,aH a:=by
  induction h using Live.ind with
  | stop hp=>exact fun a ha=>(Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h=>ih a (Finset.mem_insert_of_mem h)⟩
private lemma gM {u aA k S} (h:Live u aA k S):S.card ≤ k + 1:=by
  induction h using Live.ind with
  | stop hp=>simp only [Finset.card_singleton,Nat.zero_add,Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu:bB d a b ∉ U:=fun hm=>hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1:=Finset.card_insert_le (a:=a) (s:=insert b U)
    have h2:=Finset.card_insert_le (a:=b) (s:=U)
    omega
def bit (i:aU) (a:aI):Bool:=a.getLsbD i.val
private lemma bc (i):bit i zero = false:=by simp only [bit,zero];exact Nat.zero_testBit _
private lemma bt (i):bit i dm = true:=by simp only [bit,dm,BitVec.getLsbD_allOnes,i.isLt,decide_true]
private lemma cr (i) (a:aI):bit i (fy a) = !(bit i a):=by simp only [bit,fy,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
private lemma bZ (i d) (a b:aI):bit i (bB d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b):=by
  unfold bB
  split_ifs <;> simp only [bit,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
theorem aZ {a b:aI} (h : ∀ i,bit i a = bit i b):a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj=>h ⟨j,hj⟩
def cw (u:Bool) (a:aI):aI:=if u && bit 0 a then fy a else a
theorem gR (a:aI):cw false a = a:=rfl
theorem jm (a:aI):bit 0 (cw true a) = false:=by
  cases h:bit 0 a <;> simp only [cw,h,Bool.and_false,Bool.and_true,Bool.false_eq_true,ite_false,ite_true,cr,Bool.not_true]
theorem fR {u} {a:aI} (h:bit 0 a = false):cw u a = a:=by simp only [cw,h,Bool.and_false,Bool.false_eq_true,ite_false]
theorem iz (a:aI):fy (fy a) = a:=by simp only [fy,BitVec.not_not]
theorem gy (a:aI):cw true (fy a) = cw true a:=by
  cases h:bit 0 a <;> simp only [cw,cr,h,Bool.not_false,Bool.not_true,Bool.and_true,Bool.and_false,Bool.false_eq_true,ite_true,ite_false,iz]
theorem fT {a:aI} (h:aH (fy a)):aH a:=by
  refine ⟨?_,?_⟩
  · rintro rfl;exact h.2 (by decide)
  · rintro rfl;exact h.1 (by decide)
theorem fU {u} {a:aI} (h:aH (cw u a)):aH a:=by
  unfold cw at h
  split at h
  · exact fT h
  · exact h
def bU (d:Bool) (a b:aI):=if d then a ||| b else a &&& b
theorem bR (i) (d:Bool) (a b:aI):bit i (bU d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b):=by cases d <;> [simp only [bU,bit,Bool.false_eq_true,ite_false,BitVec.getLsbD_and];simp only [bU,bit,ite_true,BitVec.getLsbD_or]]
theorem gS (d:Bool) (a b:aI) :
    ∃ e,e < 4 ∧ cw true (bU d a b) = bB e (cw true a) (cw true b):=by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply aZ
    intro i
    cases d <;> cases ha:bit 0 a <;> cases hb:bit 0 b <;>
      simp only [cw,bR,ha,hb,bZ,cr,Bool.and_true,Bool.and_false,
        Bool.or_false,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w:List aI) (g:Gate):aI :=
  let xs:=g.inputs.map (fun i=>w.getD i zero)
  match g.op with
  | .and=>xs.foldr (bU false) dm
  | .or=>xs.foldr (bU true) zero
  | .not=>fy (xs.headD zero)
  | _=>zero
def bO:List Gate → List aI → List aI
  | [],w=>w
  | g :: gs,w=>bO gs (w ++ [gv w g])
def aT (w:List aI) (v:aI):Prop:=v ∈ w ∨ ¬aH v
def cM (u:Bool) (w:List aI) (v:aI):Prop:=aT w (cw u v)
private lemma fd (a:aI) :
    bB 0 a dm = a ∧ bB 1 a zero = a ∧
    bB 0 a zero = zero ∧ bB 1 a dm = dm ∧
    bB 0 a a = a ∧ bB 1 a a = a ∧ bB 2 a a = zero ∧ bB 3 a a = zero ∧ bB 2 a zero = a ∧
    bB 3 zero a = a ∧ bB 2 zero a = zero ∧ bB 3 a zero = zero ∧ bB 0 zero a = zero ∧ bB 1 zero a = a ∧
    bB 0 dm a = a ∧ bB 1 dm a = dm:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply aZ <;> intro i <;>
    simp only [bZ,bc,bt,Nat.reduceEqDiff,ite_false,ite_true,
      Bool.and_true,Bool.or_false,Bool.and_false,Bool.or_true,Bool.false_and,Bool.false_or,
      Bool.true_and,Bool.true_or,Bool.and_self,Bool.or_self,Bool.not_true,Bool.not_false,Bool.and_not_self,Bool.not_and_self]
private lemma iy:fy zero = dm ∧ fy dm = zero:=by decide
private lemma cT {w:List aI} {a:aI} (h:aT w a) :
    a = zero ∨ a = dm ∨ a ∈ w ∧ aH a:=by
  by_cases hz:a = zero
  · exact Or.inl hz
  by_cases ho:a = dm
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x=>x ⟨hz,ho⟩),hz,ho⟩)
def cL (u:Bool) (w:List aI) (z:aI):Prop :=
  ∃ d a b,aJ u d ∧ a ∈ w ∧ b ∈ w ∧ aH a ∧ aH b ∧ a ≠ b ∧ z = bB d a b
private lemma f0 {u w a b} (d:Nat) (hd:aJ u d) (ha:aT w a) (hb:aT w b)
    (no:u = true → a ≠ dm ∧ b ≠ dm) :
    aT w (bB d a b) ∨ cL u w (bB d a b):=by
  have rz:aT w zero:=Or.inr (fun h=>h.1 rfl)
  have ro:aT w dm:=Or.inr (fun h=>h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩:=fd a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩:=fd b
  by_cases he:a = b
  · subst b
    left
    rcases aK hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases cT ha with rfl | rfl | ⟨ham,hap⟩
  · left
    rcases aK hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases aK hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases cT hb with rfl | rfl | ⟨hbm,hbp⟩
  · left
    rcases aK hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases aK hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d,a,b,hd,ham,hbm,hap,hbp,he,rfl⟩
theorem dE (a:aI):cw true a ≠ dm:=by
  intro h
  have:=jm a
  rw [h,bt] at this
  exact Bool.noConfusion this
theorem en {u w a b} (d:Bool) (ha:cM u w a) (hb:cM u w b) :
    cM u w (bU d a b) ∨ cL u w (cw u (bU d a b)):=by
  cases u
  · have e:bU d a b = bB (if d then 1 else 0) a b:=by cases d <;> rfl
    have h:=f0 (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h=>Bool.noConfusion h)
    unfold cM
    simp only [gR] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩:=gS d a b
    unfold cM
    rw [eq]
    exact f0 e (Or.inr ⟨rfl,he⟩) ha hb (fun _=>⟨dE a,dE b⟩)
theorem bV {u w} {v:aI} (h:v = zero ∨ v = dm):cM u w v:=by
  refine Or.inr fun hp => ?_
  have:=fU hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma da {u} (w:List aI) (i:Nat):cM u (w.map (cw u)) (w.getD i zero):=by
  simp only [List.getD_eq_getElem?_getD]
  cases h:w[i]? with
  | none=>exact bV (Or.inl rfl)
  | some a=>exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem iC {w a} (h:cM true w a):cM true w (fy a):=by
  unfold cM
  rwa [gy]
def aV (g:Gate):Bool:=match g.op with
  | .not=>true
  | _=>false
private lemma g3 (u:Bool) (w:List aI) (g:Gate)
    (h:g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono:u = false → aV g = false) :
    cM u (w.map (cw u)) (gv w g) ∨ (aV g = false ∧ cL u (w.map (cw u)) (cw u (gv w g))):=by
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩:=h
  have prim (d:Bool):cM u (w.map (cw u)) ((l.map (fun i=>w.getD i zero)).foldr (bU d) (if d then zero else dm)) ∨
      cL u (w.map (cw u)) (cw u ((l.map (fun i=>w.getD i zero)).foldr (bU d) (if d then zero else dm))):=by
    have unit (v:aI):bU d v (if d then zero else dm) = v:=by
      apply aZ
      intro i
      cases d <;> [simp only [ite_false,Bool.false_eq_true,bR,bt,Bool.and_true];simp only [ite_true,bR,bc,Bool.or_false]]
    cases l with
    | nil=>exact Or.inl (bV (by cases d <;> [exact Or.inr rfl;exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (da w i)
      | cons j l =>
        cases l with
        | cons a l=>simp only [List.length_cons] at hl;omega
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact en d (da w i) (da w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h=>⟨rfl,h⟩)
  · exact (prim true).imp id (fun h=>⟨rfl,h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil=>exact bV (Or.inr (by simp only [gv,List.map_nil,List.headD_nil,iy]))
    | cons i l=>exact iC (da w i)
private lemma eo {u aA} {w:List aI} {z:aI} {k S c} (h:Live u aA k S)
    (hz:aT w z ∨ (c = 1 ∧ cL u w z)) (sub : ∀ a ∈ S,a ∈ w ++ [z]) :
    ∃ k' S',k' ≤ k + c ∧ Live u aA k' S' ∧ ∀ a ∈ S',a ∈ w:=by
  by_cases hm:z ∈ S
  · by_cases hw:z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu:a ∈ w ∨ a = z:=List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp:=dz h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U:=S.erase (bB d a b)
        have ht:Live u aA k (insert (bB d a b) U):=(Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U,v ∈ w:=by
          intro v hv
          obtain ⟨hne,hm⟩:=Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h=>hne (List.mem_singleton.mp h))
        have hf:bB d a b ∉ insert a (insert b U):=by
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
private lemma iG {u aA} (gs:List Gate) (w:List aI)
    (legal : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono:u = false → ∀ g ∈ gs,aV g = false)
    (hp:aH aA) (hout:aA ∈ (bO gs w).map (cw u)) :
    ∃ k S,k ≤ gs.countP (fun g => !aV g) ∧ Live u aA k S ∧ ∀ a ∈ S,a ∈ w.map (cw u):=by
  induction gs generalizing w with
  | nil=>exact ⟨0,{aA},Nat.zero_le _,Live.stop hp,fun a ha=>by rw [Finset.mem_singleton.mp ha];exact hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩:=ih (w ++ [gv w g]) (fun a ha=>legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha=>mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep:=g3 u w g (legal g (List.mem_cons_self ..)) (fun hu=>mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : aT (w.map (cw u)) (cw u (gv w g)) ∨
        ((if aV g then 0 else 1) = 1 ∧ cL u (w.map (cw u)) (cw u (gv w g))) :=
      rep.imp id (fun h=>⟨by simp only [h.1,Bool.false_eq_true,ite_false],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩:=eo ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn:aV g <;> simp only [hn,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] at hl ⊢ <;> omega
private lemma gY (i) (w:List aI) (j:Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero):=by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none=>exact (bc _).symm
  | some a=>rfl
private lemma jq (i) (g:Gate) (w:List aI)
    (hg:g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j=>(w.map (bit i)).getD j false):=by
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [gv,gY]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil=>exact bt _
    | cons a l ih =>
      change bit i (bU false _ _) = (_ && _)
      rw [bR];exact congrArg (fun x=>bit i (w.getD a zero) && x) ih
  · induction l with
    | nil=>exact bc _
    | cons a l ih =>
      change bit i (bU true _ _) = (_ || _)
      rw [bR];exact congrArg (fun x=>bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (fy zero) = !false
      rw [cr,bc]
    | cons a l=>exact cr _ _
private lemma eD (gs:List Gate) (i) (w:List aI)
    (hg : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) :
    (bO gs w).map (bit i) =
    gs.foldl (fun (l:List Bool) g=>l ++ [g.op.eval (g.inputs.map fun j=>l.getD j false)]) (w.map (bit i)):=by
  induction gs generalizing w with
  | nil=>rfl
  | cons g gs ih =>
    change (bO gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha=>hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,jq i g w (hg g (List.mem_cons_self ..))]
abbrev aw (R:Type):=R → Bool
def fb {R} (a:aw R):aw R:=fun r => !(a r)
def aE {R} (isOr:Bool) (a b:aw R):aw R :=
  if isOr then fun r=>a r || b r else fun r=>a r && b r
def dq {R} (d:Nat) (a b:aw R):aw R :=
  if d = 0 then aE false a b else if d = 1 then aE true a b else
    if d = 2 then aE false a (fb b) else aE false (fb a) b
def ai {R} (a:aw R):Prop := ∃ b:Bool,a = fun _=>b
noncomputable def bN {R} (a:aw R):Nat:=by
  classical exact if ai a then 1 else 0
noncomputable def dL {R} (xs:List (aw R)):Nat:=(xs.map bN).sum
def D {R} (u:Bool) (jp:List (aw R)) (v:aw R):Prop :=
  v ∈ jp ∨ ai v ∨ (u = true ∧ fb v ∈ jp)
def d2 {R} (u:Bool) (jp xs:List (aw R)) := ∀ a ∈ xs,D u jp a
def Reach {R} (u:Bool) (ae:List (aw R)):Nat → List (aw R) → Prop
  | 0,b=>b = ae
  | p + 1,c => ∃ (op:Bool) (ab:List (aw R)) (a b:aw R),Reach u ae p ab ∧ D u ab a ∧
      D u ab b ∧ c = aE op a b :: ab
theorem Reach.start {R u} {ae:List (aw R)}:Reach u ae 0 ae:=rfl
theorem Reach.two {R u} {ae:List (aw R)} {p ab a b} (op:Bool) (h:Reach u ae p ab)
    (ha:D u ab a) (hb:D u ab b):Reach u ae (p + 1) (aE op a b :: ab) :=
  ⟨op,ab,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {ae:List (aw R)} {bg : ∀ p ab,Reach u ae p ab → Prop}
    (start:bg 0 ae Reach.start)
    (two : ∀ {p ab a b} (op:Bool) (h:Reach u ae p ab) (ha:D u ab a)
      (hb:D u ab b),bg p ab h →
      bg (p + 1) (aE op a b :: ab) (Reach.two op h ha hb))
    {p ab} (h:Reach u ae p ab):bg p ab h:=by
  induction p generalizing ab with
  | zero=>obtain rfl:=h;exact start
  | succ p ih=>obtain ⟨op,ab,a,b,h,ha,hb,rfl⟩:=h;exact two op h ha hb (ih h)
def aG {α:Type} (nS:Bool) (x:α) (xs:List α):=if nS then x :: xs else xs
def Run {R} (u:Bool) (bx:aw R):Nat → List (aw R) → Prop
  | 0,zs=>List.Perm [bx] zs
  | s + 1,zs => ∃ (op:Nat) (ka kb:Bool) (a b:aw R) (af:List (aw R)),aJ u op ∧ (a :: b :: af).Perm zs ∧
      Run u bx s (dq op a b :: aG ka a (aG kb b af))
theorem Run.stop {R u} {bx:aw R}:Run u bx 0 [bx]:=List.Perm.refl _
theorem Run.perm {R u} {bx:aw R} {s:Nat} {xs zs:List (aw R)} (p:xs.Perm zs)
    (h:Run u bx s xs):Run u bx s zs:=by
  cases s with
  | zero=>exact List.Perm.trans h p
  | succ s=>obtain ⟨op,ka,kb,a,b,af,hd,q,h⟩:=h;exact ⟨op,ka,kb,a,b,af,hd,q.trans p,h⟩
theorem Run.two {R u} {bx:aw R} {s:Nat} {a b:aw R} {af:List (aw R)} (op:Nat) (hd:aJ u op) (ka kb:Bool)
    (h:Run u bx s (dq op a b :: aG ka a (aG kb b af))):Run u bx (s + 1) (a :: b :: af) :=
  ⟨op,ka,kb,a,b,af,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {bx:aw R} {bg : ∀ s ws,Run u bx s ws → Prop}
    (stop:bg 0 [bx] Run.stop)
    (perm : ∀ {s xs zs} (p:List.Perm xs zs) (h:Run u bx s xs),bg s xs h → bg s zs (Run.perm p h))
    (two : ∀ {s a b af} (op:Nat) (hd:aJ u op) (ka kb:Bool) (h:Run u bx s (dq op a b :: aG ka a (aG kb b af))),
      bg s _ h → bg (s + 1) (a :: b :: af) (Run.two op hd ka kb h))
    {s ws} (h:Run u bx s ws):bg s ws h:=by
  induction s generalizing ws with
  | zero=>exact perm h Run.stop stop
  | succ s ih=>obtain ⟨op,ka,kb,a,b,af,hd,p,h⟩:=h;exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem cm {R} (a:aw R) (xs):dL (a :: xs) = bN a + dL xs:=by simp only [dL,List.map_cons,List.sum_cons]
theorem ee {R} (a:aw R) (xs) (k:Bool):dL xs ≤ dL (aG k a xs):=by
  cases k;exact Nat.le_refl _;exact Nat.le_add_left ..
theorem bP {R} {a:aw R} (h:ai a):ai (fb a):=by obtain ⟨v,rfl⟩:=h;exact ⟨!v,rfl⟩
theorem ck {R} (a:aw R):fb (fb a) = a:=by funext r;simp only [fb,Bool.not_not]
theorem fe {R} (a:aw R):bN (fb a) = bN a:=by
  have:ai (fb a) ↔ ai a:=⟨fun h=>ck a ▸ bP h,bP⟩
  by_cases h:ai a
  · simp only [bN,h,this.mpr h,ite_true]
  · simp only [bN,h,show ¬ai (fb a) from fun x=>h (this.mp x),ite_false]
theorem bA {R u} {ab:List (aw R)} {a} (hu:u = true) (h:D u ab a):D u ab (fb a):=by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(ck a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (bP h))
  · exact Or.inl h
theorem d6 {R} {a b:aw R} (op) (h:ai a) (g:ai b):ai (aE op a b):=by
  obtain ⟨v,rfl⟩:=h;obtain ⟨w,rfl⟩:=g;cases op <;> exact ⟨_,rfl⟩
theorem d7 {R u} (op) {a b:aw R} {ab}
    (h:ai a ∨ ai b) (ha:D u ab a) (hb:D u ab b):D u ab (aE op a b):=by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false,by funext x;simp only [aE,Bool.false_eq_true,ite_false,Bool.false_and]⟩)
    · simpa only [aE,Bool.false_eq_true,ite_false,Bool.true_and] using hb
    · simpa only [aE,ite_true,Bool.false_or] using hb
    · exact Or.inr (Or.inl ⟨true,by funext x;simp only [aE,ite_true,Bool.true_or]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false,by funext x;simp only [aE,Bool.false_eq_true,ite_false,Bool.and_false]⟩)
    · simpa only [aE,Bool.false_eq_true,ite_false,Bool.and_true] using ha
    · simpa only [aE,ite_true,Bool.or_false] using ha
    · exact Or.inr (Or.inl ⟨true,by funext x;simp only [aE,ite_true,Bool.or_true]⟩)
theorem bo {R u} {ab v} (w:aw R) (h:D u ab v):D u (w :: ab) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem fB {R u} (ae:List (aw R)) {p ab a b} (op) (hp:Reach u ae p ab)
    (ha:D u ab a) (hb:D u ab b) :
    ∃ q au,Reach u ae q au ∧ D u au (aE op a b) ∧
      (∀ v,D u ab v → D u au v) ∧ q + bN a + bN b ≤ p + 1 + bN (aE op a b):=by
  classical
  by_cases c:ai a ∨ ai b
  · refine ⟨p,ab,hp,d7 op c ha hb,fun _ h=>h,?_⟩
    by_cases ca:ai a <;> by_cases cb:ai b
    · simp only [bN,ca,cb,d6 op ca cb,ite_true];omega
    · simp only [bN,ca,cb,ite_true,ite_false];omega
    · simp only [bN,ca,cb,ite_true,ite_false];omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬ai a:=fun h=>c (Or.inl h)
    have cb : ¬ai b:=fun h=>c (Or.inr h)
    refine ⟨p + 1,_,Reach.two op hp ha hb,Or.inl (List.mem_cons_self ..),fun _ h=>bo _ h,?_⟩
    simp only [bN,ca,cb,ite_false];omega
theorem dS {R u} {ab:List (aw R)} {d a b} (hd:aJ u d) (ha:D u ab a) (hb:D u ab b) :
    ∃ op x y,dq d a b = aE op x y ∧ D u ab x ∧ D u ab y ∧ bN x = bN a ∧ bN y = bN b:=by
  rcases aK hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,fb b,rfl,ha,bA hu hb,rfl,fe b⟩
  · exact ⟨false,fb a,b,rfl,bA hu ha,hb,fe a,rfl⟩
theorem ff {R u} (ae:List (aw R)) {p ab a b} (d) (hd:aJ u d) (hp:Reach u ae p ab)
    (ha:D u ab a) (hb:D u ab b) :
    ∃ q au,Reach u ae q au ∧ D u au (dq d a b) ∧
      (∀ v,D u ab v → D u au v) ∧ q + bN a + bN b ≤ p + 1 + bN (dq d a b):=by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩:=dS hd ha hb
  rw [e,← cx,← cy]
  exact fB ae op hp hx hy
theorem dd {α:Type} {k:Bool} {x a:α} {xs} (h:x ∈ aG k a xs):x = a ∨ x ∈ xs:=by
  cases k;exact Or.inr h;exact List.mem_cons.mp h
theorem dx {R u} {bx:aw R} (nc : ¬ai bx) {s ws}
    (h:Run u bx s ws) (ae:List (aw R)) {p ab}
    (hp:Reach u ae p ab) (hs:d2 u ab ws) :
    ∃ q au,Reach u ae q au ∧ D u au bx ∧ q + dL ws ≤ p + s:=by
  classical
  induction h using Run.ind generalizing p ab with
  | stop=>exact ⟨p,ab,hp,hs _ (List.mem_cons_self ..),by simp only [dL,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,bN,nc,ite_false];omega⟩
  | perm eq _ ih =>
    have g4:d2 u ab _:=fun v hv=>hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩:=ih hp g4
    exact ⟨q,W,hW,hv,by simpa only [dL,← (eq.map bN).sum_eq] using hl⟩
  | @two s a b af op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩:=ff ae op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht:d2 u T (dq op a b :: aG ka a (aG kb b af)):=by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v;apply hs
        rcases dd hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (dd hh))
    obtain ⟨q,W,hW,hv,hl⟩:=ih hT ht
    have dJ:=ee a (aG kb b af) ka
    have hlen' := ee b af kb
    rw [cm] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [cm,cm]
    omega
def ad (a:aI):aw aU:=fun r=>bit r a
def bM (f:aw aU):aI:=(BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bj (f:aw aU) (r:aU):bit r (bM f) = f r:=by
  simp only [bit,bM,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn,r.isLt,dite_true,Option.getD_some]
theorem cj (v:aI):bM (ad v) = v:=by
  apply BitVec.eq_of_getLsbD_eq;intro j hj;exact bj (ad v) ⟨j,hj⟩
theorem d9 (f:aw aU):ad (bM f) = f:=by funext r;exact bj f r
theorem jn (a:aI):ad (fy a) = fb (ad a):=by funext r;exact cr _ _
theorem gz (d:Nat) (a b:aI):ad (bB d a b) = dq d (ad a) (ad b):=by
  funext r;simp only [ad,bZ,dq];split_ifs <;> rfl
theorem fj {α β:Type} (f:α → β) (d:Bool) (a:α) (l:List α) :
    (aG d a l).map f = aG d (f a) (l.map f):=by cases d <;> rfl
theorem cH {α:Type} (k:Bool) (a:α) (l:List α)
    (hn:l.Nodup) (ha:a ∉ l):(aG k a l).Nodup:=by cases k;exact hn;exact List.nodup_cons.mpr ⟨ha,hn⟩
theorem db (k:Bool) (a:aI) (l:List aI) :
    (aG k a l).toFinset = if k then insert a l.toFinset else l.toFinset:=by cases k;rfl;exact List.toFinset_cons ..
private lemma cc (a b:aI) (U:Finset aI) :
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
theorem fh {u} {T:aI} {k S} (h:Live u T k S) (v:List aI)
    (hv:v.Nodup) (eqv:v.toFinset = S):Run u (ad T) k (v.map ad):=by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq:[T].Perm v:=by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv;rw [eqv];ext x;simp only [List.mem_toFinset,List.mem_singleton,Finset.mem_singleton]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let af:=((U.erase a).erase b).toList
    let ka:=decide (a ∈ U)
    let kb:=decide (b ∈ U)
    let mid:=aG kb b af
    let tail:=aG ka a mid
    have er:af.toFinset = (U.erase a).erase b:=Finset.toList_toFinset _
    have ar:a ∉ af:=fun h=>Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br:b ∉ af:=fun h=>Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
    have hr:af.Nodup:=Finset.nodup_toList _
    have bm:=cH kb b af hr br
    have am:a ∉ mid:=by
      cases h:kb
      · dsimp only [mid,aG];rw [h];exact ar
      · dsimp only [mid,aG];rw [h];intro hm;exact (List.mem_cons.mp hm).elim hab ar
    have nd:=cH ka a mid bm am
    have ht:tail.toFinset = U:=by
      change (aG ka a (aG kb b af)).toFinset = U
      rw [db,db,er]
      exact cc a b U
    have hf:bB d a b ∉ tail:=fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress:=ih (bB d a b :: tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by rw [List.toFinset_cons,ht])
    change Run _ _ _ ((bB d a b :: aG ka a (aG kb b af)).map ad) at progress
    rw [List.map_cons,fj,fj,gz] at progress
    have perm:(a :: b :: af).Perm v:=by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm=>(List.mem_cons.mp hm).elim hab ar,List.nodup_cons.mpr ⟨br,hr⟩⟩) hv
      rw [List.toFinset_cons,List.toFinset_cons,er,eqv]
      ext j
      simp only [Finset.mem_insert,Finset.mem_erase]
      exact ⟨fun h=>h.elim (fun ha' => Or.inl ha') (fun h=>h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h=>Or.inr (Or.inr h.2.2))),
             fun h=>h.elim (fun ha' => Or.inl ha') (fun h=>h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj=>if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb',ha',hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem gU (f:aw aU):bM (fb f) = fy (bM f):=by
  rw [← cj (fy (bM f)),jn,d9]
theorem fv (d:Bool) (f g:aw aU):bM (aE d f g) = bU d (bM f) (bM g):=by
  apply aZ;intro r;rw [bj,bR,bj,bj];cases d <;> rfl
theorem cg {u} {ab:List (aw aU)} {a} (h:D u ab a) :
    cM u ((ab.map bM).map (cw u)) (bM a):=by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply bV
    cases b
    · exact Or.inl (aZ fun i=>(bj _ i).trans (bc i).symm)
    · exact Or.inr (aZ fun i=>(bj _ i).trans (bt i).symm)
  · have:=gU a
    refine Or.inl ?_
    rw [← gy,← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem d0 {u} {ae:List (aw aU)} {p ab}
    (h:Reach u ae p ab) {T k S} (run:Live u T k S)
    (sub : ∀ a ∈ S,a ∈ (ab.map bM).map (cw u)) :
    ∃ l V,l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V,a ∈ (ae.map bM).map (cw u):=by
  induction h using Reach.ind generalizing k S with
  | start=>exact ⟨k,S,by omega,run,sub⟩
  | @two p ab a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,fv] at sub
    have rep:=en d (cg ha) (cg hb)
    obtain ⟨k',S',hk,run',sub'⟩:=eo (c:=1) run (rep.imp id (fun h=>⟨rfl,h⟩))
      (fun a hm=>(List.mem_cons.mp (sub a hm)).elim (fun e=>List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l,V,hl,hr,hs⟩:=ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def aX (a:aI):Bool := !(bit 0 a)
theorem gx {u} {w:List aI} (h:w.all aX = true):w.map (cw u) = w:=by
  have e:w.map (cw u) = w.map id:=by
    apply List.map_congr_left
    intro a ha
    exact fR (by have hw:=List.all_eq_true.mp h a ha;simp only [aX,Bool.not_eq_true'] at hw;exact hw)
  rw [e,List.map_id]
theorem fV {u} {ae:List aI} {p ab T} (hp:aH T) (nT:aX T = true) (nR:ae.all aX = true)
    (h:Reach u (ae.map ad) p ab) (hit:D u ab (ad T)) :
    ∃ k S,k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S,a ∈ ae:=by
  have hm:=cg hit
  rw [cj] at hm
  unfold cM at hm
  rw [fR (by simp only [aX,Bool.not_eq_true'] at nT;exact nT)] at hm
  have mem:=hm.resolve_right (fun hn=>hn hp)
  obtain ⟨l,V,hl,hr,hs⟩:=d0 h (Live.stop hp) (fun a ha=>by rw [Finset.mem_singleton.mp ha];exact mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e:(ae.map ad).map bM = ae:=by simp only [List.map_map,Function.comp_def,cj,List.map_id']
  rw [e,gx nR] at hs
  exact hs
theorem bL {u T k S} (h:Live u T k S) {r s:aU}
    (diff:bit r T ≠ bit s T) : ∃ a ∈ S,bit r a ≠ bit s a:=by
  induction h using Live.ind with
  | stop hp=>exact ⟨_,Finset.mem_singleton_self _,diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩:=ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq:bit r a = bit s a
      · refine ⟨b,Finset.mem_insert_of_mem (Finset.mem_insert_self ..),?_⟩
        intro beq
        exact hd (by rw [bZ,bZ,aeq,beq])
      · exact ⟨a,Finset.mem_insert_self ..,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩
theorem dk {u T k S} (h:Live u T k S) (ae:List aI) (a:aI)
    (sub : ∀ v ∈ S,v ∈ ae) (r s:aU) (diff:bit r T ≠ bit s T)
    (isolated : ∀ v ∈ ae,v ≠ a → bit r v = bit s v):a ∈ S:=by
  obtain ⟨v,hv,hd⟩:=bL h diff
  by_cases veq:v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem cO {u T k S} (h:Live u T k S) (none:u = false) {r s:aU}
    (pos:bit r T = true) (negRow:bit s T = false) : ∃ a ∈ S,bit r a = true ∧ bit s a = false:=by
  induction h using Live.ind with
  | stop hp=>exact ⟨_,Finset.mem_singleton_self _,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩:=ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bZ] at hp hn
      subst none
      rcases aK hd with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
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
def jy (u:Bool) (ae:List aI) (T:aI) (L:Nat):Prop :=
  ∀ p ab,Reach u (ae.map ad) p ab → D u ab (ad T) → L ≤ p
def ag (u:Bool) (T:aI) (cap:Nat) (S:Finset aI):Prop := ∀ k,k ≤ cap → ¬Live u T k S
def dn (T:aI) (ae:List aI) (a:aI):Prop :=
  ∃ r s:aU,bit r T ≠ bit s T ∧ ∀ v ∈ ae,v ≠ a → bit r v = bit s v
theorem ds {u ae T L} (hp:aH T) (nT:aX T = true) (nR:ae.all aX = true)
    (essential : ∀ a ∈ ae,dn T ae a)
    (noRun:ag u T L ae.toFinset):jy u ae T (L + 1):=by
  intro p ab h ha
  obtain ⟨k,S,hk,run,hs⟩:=fV hp nT nR h ha
  have he:ae.toFinset = S:=by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩:=essential _ hm
    exact dk run ae a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem bT {v:aI} (hv:aH v) : ¬ai (ad v):=by
  rintro ⟨b,h⟩
  have hr:cM false [] v:=by
    apply bV
    cases b
    · exact Or.inl (aZ fun i=>(congrFun h i).trans (bc i).symm)
    · exact Or.inr (aZ fun i=>(congrFun h i).trans (bt i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a:Nat):aI:=BitVec.ofNat 64 a
def bC:Nat:=18446744073709551615
def e8 (w p:Nat):Bool:=Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem fZ (w p:Nat):e8 w p = w.testBit p:=by
  unfold e8
  rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
def e9 (w m:Nat):Bool := !(Nat.beq (Nat.land w m) 0)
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
theorem ay (r:aU) (a:Nat):bit r (W a) = a.testBit r.val:=by
  unfold bit W;rw [BitVec.getLsbD_ofNat];simp only [r.isLt,decide_true,Bool.true_and]
theorem aB (a b i:Nat):(Nat.land a b).testBit i = (a.testBit i && b.testBit i):=Nat.testBit_and ..
theorem bD (a b i:Nat):(Nat.lor a b).testBit i = (a.testBit i || b.testBit i):=Nat.testBit_or ..
theorem cE (a b i:Nat):(Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i):=Nat.testBit_xor ..
theorem jl {a b:Nat} (h:a ≠ b):Nat.beq a b = false:=by
  cases e:Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem cf (w p:Nat):e9 w (Nat.pow 2 p) = w.testBit p:=by
  unfold e9
  cases hw:w.testBit p
  · have hz:Nat.land w (Nat.pow 2 p) = 0:=Nat.eq_of_testBit_eq fun i=>by
      rw [aB,show Nat.pow 2 p = 2 ^ p from rfl,Nat.testBit_two_pow,Nat.zero_testBit]
      by_cases hi:p = i
      · subst hi;rw [hw];rfl
      · simp only [hi,decide_false,Bool.and_false]
    rw [hz];rfl
  · have hnz:Nat.land w (Nat.pow 2 p) ≠ 0:=by
      intro hz
      have htb:=congrArg (fun z=>z.testBit p) hz
      rw [aB,show Nat.pow 2 p = 2 ^ p from rfl,Nat.testBit_two_pow,decide_eq_true rfl,Bool.and_true,hw,Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [jl hnz];rfl
theorem gW (o a b:Nat):W (nb o a b) = bB o (W a) (W b):=by
  apply aZ;intro r;rw [bZ,ay,ay,ay]
  by_cases h0:o = 0
  · subst h0;exact aB a b _
  by_cases h1:o = 1
  · subst h1;exact bD a b _
  by_cases h2:o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [cE,aB];cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb;rw [jl h0,jl h1,jl h2];simp only [Bool.cond_false,h0,h1,h2,ite_false]
    rw [cE,aB];cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem gZ (u:Bool) (o:Nat) (h:(u || Nat.blt o 2) = true) : ∃ e,aJ u e ∧ ∀ a b,bB o a b = bB e a b:=by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _=>rfl⟩;simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h:o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _=>rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0:o ≠ 0:=by omega
      have h1:o ≠ 1:=by omega
      have h2:o ≠ 2:=by omega
      simp only [bB,h0,h1,h2,Nat.reduceEqDiff,ite_false]
theorem kC:W bC = dm:=by
  apply aZ;intro r;rw [ay,bt];revert r;decide +kernel
theorem jz {a b:Nat} (ha:a < 2 ^ 64) (hb:b < 2 ^ 64) (h:W a = W b):a = b:=by
  have:=congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def bh (R:List Nat):List aI:=R.map fun i=>W (xN i)
def gD (u:Bool) (R:List Nat) (T L:Nat):Prop:=jy u (bh R) (W T) L
def bq (T:Nat) (R:List Nat) (E:List (Nat × Nat × Nat)):Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (bh R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e=>decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i=>i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev ld (T:Nat) (R:List Nat):Prop :=
  T < 2 ^ 64 ∧ aX (W T) = true ∧ (bh R).Nodup ∧ (bh R).all aX = true ∧
  (∀ a ∈ bh R,dn (W T) (bh R) a) ∧ aH (W T)
theorem bQ {T R E} (h:bq T R E = true):ld T R:=by
  simp only [bq,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩:=h
  have ess : ∀ a ∈ bh R,dn (W T) (bh R) a:=by
    intro a ha
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e,hem,rfl⟩:=List.mem_map.mp hi
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩:=he e hem
    refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,?_,?_⟩
    · rw [ay,ay];intro eq;simp only [eq,bne_self_eq_false,Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hv
      rw [ay,ay]
      have:=h4 j hj
      simp only [Bool.or_eq_true,beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT,?_,nd,?_,ess,?_⟩
  · have:bit 0 (W T) = false:=(ay 0 T).trans h0;simp only [aX,this,Bool.not_false]
  · rw [List.all_eq_true];intro a ha;obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    have:bit 0 (W (xN i)) = false:=(ay 0 _).trans (by have hp:=pr i hi;cases he:(xN i).testBit 0;exact he;rw [he] at hp;exact Bool.noConfusion hp)
    simp only [aX,this,Bool.not_false]
  · cases R with
    | nil=>exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r,s,hd,_⟩:=ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh;rw [hh,bc,bc] at hd;exact hd rfl
      · intro hh;rw [hh,bt,bt] at hd;exact hd rfl
theorem li {u T R E K} (hB:bq T R E = true) (h:ag u (W T) K (bh R).toFinset) :
    gD u R T (K + 1):=by
  have b:=bQ hB
  exact ds b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem ew : ∀ (i:Fin 6) (q:Fin 64),(xN i.val).testBit q.val = q.val.testBit i.val:=by
  intro i;fin_cases i <;> decide +kernel
def bd (ws:List aI) (a b:aI) (d:Nat) (ka kb:Bool):List aI :=
  bB d a b :: aG ka a (aG kb b ((ws.erase a).erase b))
theorem ec {l:List aI} (h:l.Nodup) (a:aI):(l.erase a).toFinset = l.toFinset.erase a:=by
  ext x;simp only [List.mem_toFinset,h.mem_erase_iff,Finset.mem_erase]
theorem gG {u} {T:aI} {cap:Nat} {ws:List aI} (hn:ws.Nodup) (out:T ∉ ws)
    (twoStep : ∀ a ∈ ws,∀ b ∈ ws,∀ d,aJ u d → ∀ ka kb,a ≠ b → bB d a b ∉ ws →
      aH (bB d a b) → (bd ws a b d ka kb).length ≤ cap →
      ag u T (cap - 1) (bd ws a b d ka kb).toFinset) :
    ag u T cap ws.toFinset:=by
  classical
  intro k hk h
  generalize he:ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp=>exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am:a ∈ ws:=List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm:b ∈ ws:=List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh:bB d a b ∉ ws:=fun h=>hf (he ▸ List.mem_toFinset.mpr h)
    have hz:=dz tail _ (Finset.mem_insert_self _ _)
    let ka:=decide (a ∈ U)
    let kb:=decide (b ∈ U)
    let af:=(ws.erase a).erase b
    have er:af.toFinset = (ws.toFinset.erase a).erase b:=by
      rw [show af = (ws.erase a).erase b by rfl,ec (hn.erase _) b,ec hn a]
    have her:((insert a (insert b U)).erase a).erase b = (U.erase a).erase b:=by
      ext j;simp only [Finset.mem_erase,Finset.mem_insert]
      exact ⟨fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,hj.elim (fun h=>absurd h haj) (fun h=>h.elim (fun h=>absurd h hbj) id)⟩,
             fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,Or.inr (Or.inr hj)⟩⟩
    have ke:(aG ka a (aG kb b af)).toFinset = U:=by
      rw [db,db,er,he,her]
      exact cc a b U
    have rn:af.Nodup:=(hn.erase _).erase _
    have ar:a ∉ af:=fun h=>(hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br:b ∉ af:=(hn.erase a).not_mem_erase
    have nk:=cH kb b af rn br
    have ax:a ∉ aG kb b af:=by cases hkb:kb;exact ar;simp only [aG,ite_true,List.mem_cons,not_or];exact ⟨hab,ar⟩
    have nd:(bd ws a b d ka kb).Nodup:=by
      refine List.nodup_cons.mpr ⟨?_,cH ka a _ nk ax⟩
      intro h;exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq:(bd ws a b d ka kb).toFinset = insert (bB d a b) U:=by
      change (bB d a b :: aG ka a (aG kb b af)).toFinset = _;rw [List.toFinset_cons,ke]
    have sc:=gM tail
    have len:(bd ws a b d ka kb).length ≤ cap:=by rw [← List.toFinset_card_of_nodup nd,eq];omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def eW (u:Bool) (o:Nat):Bool:=u || Nat.blt o 2
def bl (b:Bool):Nat:=bif b then 1 else 0
def bF (af:List Nat) (a b z:Nat) (ka kb:Bool):List aI:=W z :: aG ka (W a) (aG kb (W b) (af.map W))
def mem1 (z:Nat) (l:List Nat):Bool:=l.any fun x=>Nat.beq x z
def bf (af:List Nat) (a b z:Nat) (ka kb:Bool):List Nat :=
  z :: (bif ka then a :: (bif kb then b :: af else af) else bif kb then b :: af else af)
theorem dU (af:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((bf af a b z ka kb).map W).toFinset = (bF af a b z ka kb).toFinset:=by
  ext v;cases ka <;> cases kb <;> simp only [bf,bF,aG,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,List.mem_map]
theorem fF (af:List Nat) (a b z:Nat) (ka kb:Bool) :
    (bf af a b z ka kb).length = (bF af a b z ka kb).length:=by
  cases ka <;> cases kb <;> simp only [bf,bF,aG,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.length_cons,List.length_map]
theorem fG {af:List Nat} {a b z x:Nat} {ka kb:Bool} (hx:x ∈ bf af a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ af:=by
  cases ka <;> cases kb <;> simp only [bf,Bool.cond_false,Bool.cond_true,List.mem_cons] at hx
  · exact hx.elim (fun h=>Or.inl h) (fun h=>Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h)))))
theorem gL {af:List Nat} {a b z:Nat} {ka kb:Bool} (nk:(bF af a b z ka kb).Nodup) :
    ((bf af a b z ka kb).map W).Nodup:=by
  apply List.dedup_eq_self.mp;apply (List.dedup_sublist _).eq_of_length
  have c1:((bf af a b z ka kb).map W).toFinset.card = (bF af a b z ka kb).length:=by
    rw [dU,List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1;rw [c1,List.length_map,fF]
def m7:List α → Nat → Option α
  | [],_=>none
  | x :: _,0=>some x
  | _ :: xs,n + 1=>m7 xs n
theorem eV : ∀ {l:List α} {n:Nat} {x:α},m7 l n = some x → x ∈ l
  | [],_,_,h=>by cases h
  | _ :: _,0,_,h=>by cases h;exact List.mem_cons_self ..
  | _ :: _,_ + 1,_,h=>List.mem_cons_of_mem _ (eV h)
def kD:List Nat → Bool
  | []=>true
  | [x]=>Nat.blt x (2 ^ 64)
  | x :: y :: l=>Nat.blt x y && kD (y :: l)
theorem gX {l:List Nat} (h:kD l = true):l.Pairwise (· < ·) ∧ ∀ x ∈ l,x < 2 ^ 64:=by
  induction l with
  | nil=>exact ⟨List.Pairwise.nil,fun _ h=>by cases h⟩
  | cons x l ih =>
    cases l with
    | nil=>simp only [kD,Nat.blt_eq] at h;exact ⟨List.pairwise_singleton _ _,fun v hv=>by rw [List.mem_singleton.mp hv];exact h⟩
    | cons y l =>
      simp only [kD,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩:=ih h.2
      have hy:=List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_,i1⟩,fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
theorem gE {l:List Nat} (h:kD l = true):l.Nodup ∧ (l.map W).Nodup:=by
  obtain ⟨h1,h2⟩:=gX h
  have nd:l.Nodup:=h1.imp (fun h=>Nat.ne_of_lt h)
  refine ⟨nd,nd.map_on fun x hx y hy e=>jz (h2 x hx) (h2 y hy) e⟩
def cq (u:Bool) (T k:Nat) (Ws:List (List Nat)):Prop :=
  ∀ s ∈ Ws,ag u (W T) k (s.map W).toFinset
theorem fA (u T k):cq u T k []:=fun _ h=>by cases h
theorem d5 {u T k D1 D2} (h1:cq u T k D1) (h2:cq u T k D2):cq u T k (D1 ++ D2):=by
  intro st hst;rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
private lemma bk {z:Nat} {s:List Nat} (hnot0:W z ≠ zero) (hnot1:W z ≠ dm) (hfresh:W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z bC || mem1 z s) = false:=by
  cases h:Nat.beq z 0 || Nat.beq z bC || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0];rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf];exact kC))
    · obtain ⟨y,hy,e⟩:=List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e];exact List.mem_map_of_mem hy))
theorem ak {u R T E K W'} (hB:bq T R E = true) (hI:cq u T K W')
    (h:W'.contains (R.map xN) = true):gD u R T (K + 1):=by
  apply li hB
  simp only [List.contains_eq_mem,decide_eq_true_eq] at h
  have:=hI (R.map xN) h
  simpa only [bh,List.map_map,Function.comp_def] using this
def ac {R S:Type} (rows:S → R) (a:aw R):aw S:=fun r=>a (rows r)
theorem ea {R S:Type} (rows:S → R) (k:Bool) (a:aw R) (ws) :
    (aG k a ws).map (ac rows) = aG k (ac rows a) (ws.map (ac rows)):=by cases k <;> rfl
theorem cU {R S:Type} (rows:S → R) (d) (a b:aw R) :
    ac rows (dq d a b) = dq d (ac rows a) (ac rows b):=by unfold dq;split_ifs <;> rfl
theorem eX {R S:Type} {u} (rows:S → R) {bx s ws} (h:Run u bx s ws) :
    Run u (ac rows bx) s (ws.map (ac rows)):=by
  induction h using Run.ind with
  | stop=>exact Run.stop
  | perm p _ ih=>exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih=>simp only [List.map_cons,ea,cU] at ih ⊢;exact Run.two op hd ka kb ih
theorem dM {R S:Type} {u} (rows:S → R) {bx s ws} (h:Run u bx s ws)
    (nc : ¬ai (ac rows bx)) {ae:List (aw S)} {p ab L}
    (hp:Reach u ae p ab) (hs:d2 u ab (ws.map (ac rows)))
    (hl : ∀ q bs,Reach u ae q bs → D u bs (ac rows bx) → L ≤ q) :
    L + dL (ws.map (ac rows)) ≤ p + s:=by
  obtain ⟨q,bs,hq,ht,hle⟩:=dx nc (eX rows h) ae hp hs
  have hqle:=hl q bs hq ht
  omega
abbrev al:=Nat × Nat × List Nat × Bool
def cF (u:Bool) (R:List Nat) (T:Nat) (s:al):Prop :=
  (∃ (f:aU → aU) (ae:List aI),(∀ r,bit (f r) (W s.1) = true) ∧
    (∀ a ∈ bh R,D u (ae.map ad) (ac f (ad a))) ∧
    ¬ai (ac f (ad (W T))) ∧
    ∀ p ab,Reach u (ae.map ad) p ab → D u ab (ac f (ad (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1,v ∈ R
def av (u:Bool) (d:Nat) (P:List Nat) (v:Nat):Bool :=
  let m:=Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x=>Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v:Nat):Nat :=
  let m:=Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def ft (d:Nat):List Nat → Nat
  | []=>0
  | v :: l=>Nat.add (cn d v) (ft d l)
def fH (u:Bool) (P:List Nat):List (Nat × Nat × Nat) → List Nat
  | []=>P
  | c :: cs=>fH u (bif eW u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def fg (d:Nat) (vs:List Nat):List Nat:=vs.map fun v=>Nat.land (xN v) d
abbrev RF (f:aU → aU) (v:Nat):aw aU:=ac f (ad (W v))
def PS (u:Bool) (f:aU → aU) (ab:List (aw aU)) (P:List Nat):Prop := ∀ v ∈ P,D u ab (RF f v)
theorem cD (f:aU → aU) (v:Nat) (r:aU):RF f v r = v.testBit (f r).val:=ay _ _
theorem dP {f:aU → aU} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (v:Nat):RF f (Nat.land v d) = RF f v:=by
  funext r;have h:=dom r;rw [ay] at h;rw [cD,cD]
  have:(Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val):=Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem eY {f:aU → aU}:RF f 0 = fun _=>false:=by funext r;rw [cD];exact Nat.zero_testBit _
theorem iD {f:aU → aU} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true):RF f d = fun _=>true:=by funext r;exact dom r
theorem fY {f:aU → aU} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (m:Nat):RF f (Nat.xor d m) = fb (RF f m):=by
  funext r;have h:=dom r;rw [ay] at h;change RF f (Nat.xor d m) r = !(RF f m r);rw [cD,cD]
  have:(Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)):=Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem g1 {f:aU → aU} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (v:Nat):cn d v ≤ bN (RF f v):=by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c:ai (RF f v):=by
      rw [← dP dom v];rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,eY];exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,iD dom];exact ⟨true,rfl⟩
    simp only [bN,c,↓reduceIte];exact Nat.le_refl 1
theorem lf {u} {f:aU → aU} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {ab P v} (hP:PS u f ab P)
    (h:av u d P v = true):D u ab (RF f v):=by
  simp only [av,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true] at h
  rw [← dP dom v]
  rcases h with (h | h) | ⟨x,hx,h | ⟨hu,h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h,eY];exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,iD dom];exact Or.inr (Or.inl ⟨true,rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h];exact hP x hx
  · have e:=hP x hx;rw [Nat.eq_of_beq_eq_true h,fY dom] at e
    have e' := bA hu e;rwa [ck] at e'
theorem iA {u} {f:aU → aU} {ae ab p P} (o a b:Nat) (ho:eW u o = true) (hr:Reach u ae p ab) (hP:PS u f ab P)
    (ha:D u ab (RF f a)) (hb:D u ab (RF f b)) :
    ∃ au,Reach u ae (p + 1) au ∧ PS u f au P ∧ D u au (RF f (nb o a b)) ∧ ∀ v,D u ab v → D u au v:=by
  obtain ⟨e,he,heq⟩:=gZ u o ho
  have hn:RF f (nb o a b) = dq e (RF f a) (RF f b):=by unfold RF;rw [gW,heq,gz,cU]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩:=dS (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv=>bo _ (hP v hv),?_,fun v hv=>bo _ hv⟩
  rw [hn,e1];exact Or.inl (List.mem_cons_self ..)
theorem ga {u} {f:aU → aU} {ab P} (hP:PS u f ab P) (i:Nat):D u ab (RF f (P.getD i 0)):=by
  rw [List.getD_eq_getElem?_getD]
  cases h:P[i]? with
  | none=>exact Or.inr (Or.inl ⟨false,eY⟩)
  | some a=>exact hP a (List.mem_of_getElem? h)
theorem gN {u} {f:aU → aU} {ae} (cs:List (Nat × Nat × Nat)) {ab p P} (hr:Reach u ae p ab)
    (hP:PS u f ab P) : ∃ au,Reach u ae (p + cs.length) au ∧ PS u f au (fH u P cs):=by
  induction cs generalizing ab p P with
  | nil=>exact ⟨ab,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ au,Reach u ae (p + 1) au ∧ PS u f au (bif eW u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P):=by
      cases ho:eW u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv=>bo _ (hP v hv)⟩
      · obtain ⟨au,h1,h2,h3,_⟩:=iA c.1 _ _ ho hr hP (ga hP c.2.1) (ga hP c.2.2)
        refine ⟨au,h1,fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv];exact h3
    obtain ⟨au,h1,this⟩:=big
    obtain ⟨out,o1,o2⟩:=ih h1 this
    exact ⟨out,by rw [List.length_cons,show p + (cs.length + 1) = p + 1 + cs.length by omega];exact o1,o2⟩
abbrev bS:=Nat × Nat × Nat × List Nat
def cG (u:Bool) (d v:Nat):Nat :=
  let nv:=Nat.xor d v
  if u && Nat.blt nv v then nv else v
def avD (u:Bool) (d:Nat) (P:List Nat) (m:Nat):Bool :=
  P.contains (cG u d m)
def cu (u:Bool) (d:Nat) (P:List Nat):List Nat → Nat → Option Nat
  | [],acc=>some acc
  | v :: vs,acc =>
    let m:=Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then cu u d P vs (Nat.add acc 1)
    else if avD u d P m then cu u d P vs acc
    else none
def dy (d:Nat) (ka:Bool) (a:Nat):Nat:=bif ka then cn d a else 0
def eB (u:Bool) (k:Nat) (af:List Nat) (a b z:Nat) (ka kb:Bool) (c:bS):Bool :=
  match cu u c.1 c.2.2.2 af 0 with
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
theorem cW {u} {f:aU → aU} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {ab P} (hP:PS u f ab P) {v}
    (h:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    D u ab (RF f v):=by
  have hp:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) = true ∨
      avD u d P (Nat.land v d) = true:=by
    simpa only [Bool.or_eq_true] using h
  rcases hp with hc | ha
  · exact lf dom hP (by unfold av;dsimp only;rw [hc,Bool.true_or])
  · have hm:cG u d (Nat.land v d) ∈ P:=by
      simpa only [avD,List.contains_eq_mem,decide_eq_true_eq] using ha
    have got:=hP _ hm
    rw [← dP dom v]
    unfold cG at got
    dsimp only at got
    split at got
    · rename_i hn
      rw [fY dom] at got
      simp only [Bool.and_eq_true] at hn
      have out:=bA hn.1 got
      rwa [ck] at out
    · exact got
theorem cX {u} {f:aU → aU} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {ab P} (hP:PS u f ab P) :
    ∀ (l:List Nat) (acc s0:Nat),cu u d P l acc = some s0 →
      (∀ v ∈ l,D u ab (RF f v)) ∧ acc + ft d l = s0
  | [],acc,s0,h=>by
    simp only [cu,Option.some.injEq] at h
    exact ⟨fun _ hv=>(by cases hv),by rw [ft,Nat.add_zero];exact h⟩
  | v :: vs,acc,s0,h=>by
    unfold cu at h;dsimp only at h
    cases hc:Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc,Bool.false_eq_true,↓reduceIte] at h
      cases ha:avD u d P (Nat.land v d)
      · simp only [ha,Bool.false_eq_true,↓reduceIte] at h;cases h
      · simp only [ha,↓reduceIte] at h
        obtain ⟨ih1,ih2⟩:=cX dom hP vs acc s0 h
        refine ⟨fun x hx => ?_,?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact cW dom hP (by rw [ha,Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (ft d vs)) = s0
          rw [hc];simp only [Bool.cond_false,Nat.add_eq,Nat.zero_add];exact ih2
    · simp only [hc,↓reduceIte] at h
      obtain ⟨ih1,ih2⟩:=cX dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_,?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact cW dom hP (by rw [hc,Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (ft d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true,Nat.add_eq] at ih2 ⊢
        omega
theorem ju {f:aU → aU} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (l:List Nat) :
    ft d l ≤ dL (l.map (RF f)):=by
  induction l with
  | nil=>exact Nat.le_refl 0
  | cons v l ih=>rw [List.map_cons,cm];exact Nat.add_le_add (g1 dom v) ih
theorem ed {f:aU → aU} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (ka:Bool) (a:Nat) (l:List (aw aU)) :
    dy d ka a + dL l ≤ dL (aG ka (RF f a) l):=by
  cases ka
  · simp only [dy,aG,Bool.cond_false,Bool.false_eq_true,ite_false,Nat.zero_add,Nat.le_refl]
  · exact Nat.add_le_add_right (g1 dom a) _
theorem gc (f:aU → aU) (af:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((bF af a b z ka kb).map ad).map (ac f) =
      RF f z :: aG ka (RF f a) (aG kb (RF f b) (af.map (RF f))):=by
  cases ka <;> cases kb <;> simp only [bF,aG,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.map_map,Function.comp_def,RF]
def iF (u:Bool) (_R:List Nat) (T:Nat) (c:bS):Prop :=
  ∃ (f:aU → aU) (ae:List aI) (ab:List (aw aU)),(∀ r,bit (f r) (W c.1) = true) ∧
    ¬ai (ac f (ad (W T))) ∧ Reach u (ae.map ad) c.2.2.1 ab ∧ PS u f ab c.2.2.2 ∧
    ∀ p ab,Reach u (ae.map ad) p ab → D u ab (ac f (ad (W T))) → c.2.1 ≤ p
theorem gF {u R T c k af a b o ka kb} (hc:iF u R T c) (ho:eW u o = true)
    (nd:(bF af a b (nb o a b) ka kb).Nodup)
    (h:eB u k af a b (nb o a b) ka kb c = true) :
    ag u (W T) k (bF af a b (nb o a b) ka kb).toFinset:=by
  obtain ⟨f,ae,ab,dom,nc,hr,hP,lo⟩:=hc
  unfold eB at h
  cases hr0:cu u c.1 c.2.2.2 af 0 with
  | none=>rw [hr0] at h;exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h;dsimp only at h
    obtain ⟨h1,hs0⟩:=cX dom hP af 0 s0 hr0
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
        (ft c.1 af + cn c.1 (nb o a b)) + (dy c.1 ka a + dy c.1 kb b):=by
      have e1:(bif cz then 1 else 0) = cn c.1 (nb o a b):=rfl
      have e2:(bif ka && ca then 1 else 0) = dy c.1 ka a:=by cases ka <;> rfl
      have e3:(bif kb && cb then 1 else 0) = dy c.1 kb b:=by cases kb <;> rfl
      rw [← hs0,e1,e2,e3];omega
    have key : ∃ q bank',Reach u (ae.map ad) q bank' ∧ PS u f bank' c.2.2.2 ∧ D u bank' (RF f (nb o a b)) ∧
        (∀ v,D u ab v → D u bank' v) ∧
        k + q < c.2.1 + ((ft c.1 af + cn c.1 (nb o a b)) + (dy c.1 ka a + dy c.1 kb b)):=by
      cases hz:cz || avD u c.1 c.2.2.2 mz
      · simp only [hz,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,Nat.blt_eq] at h
        obtain ⟨⟨ha',hb'⟩,hlt⟩:=h
        obtain ⟨au,n1,n2,n3,n4⟩:=iA o a b ho hr hP (cW dom hP ha') (cW dom hP hb')
        refine ⟨_,au,n1,n2,n3,n4,?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz,↓reduceIte,Nat.blt_eq] at h
        refine ⟨_,ab,hr,hP,cW dom hP hz,fun _ h=>h,?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q,bank',r1,r2,r3,hadv,r4⟩:=key
    intro k' hk run
    have supp:d2 u bank' (((bF af a b (nb o a b) ka kb).map ad).map (ac f)):=by
      rw [gc]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ aG kb (RF f b) (af.map (RF f)),D u bank' v:=by
        intro v hv
        cases kb
        · obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv;exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact cW dom r2 (hkb rfl)
          · obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv;exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact cW dom r2 (hka rfl)
        · exact kb' v hv
    have c6:=dM f (fh run _ nd rfl) nc r1 supp lo
    rw [gc,cm] at c6
    have m1:=ed dom ka a (aG kb (RF f b) (af.map (RF f)))
    have m2:=ed dom kb b (af.map (RF f))
    have m3:=ju dom af
    have m4:=g1 dom (nb o a b)
    omega
def aY (u:Bool) (Z:List al) (c:Nat × List (Nat × Nat × Nat)):bS :=
  let s:=Z.getD c.1 (0,0,[],false)
  (s.1,s.2.1,c.2.length,(fH u (fg s.1 s.2.2.1) c.2).map (cG u s.1))
theorem eC {u d} {f:aU → aU} {ab P} (dom : ∀ r,bit (f r) (W d) = true)
    (hP:PS u f ab P):PS u f ab (P.map (cG u d)):=by
  intro v hv
  obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv
  unfold cG
  dsimp only
  split
  · rename_i hn
    rw [fY dom]
    simp only [Bool.and_eq_true] at hn
    exact bA hn.1 (hP x hx)
  · exact hP x hx
theorem aq {u R T} {Z:List al} {C:List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z,cF u R T s)
    (hC:C.all (fun c=>Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (aY u Z),iF u R T c:=by
  intro c hc
  obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hc
  have hi:q.1 < Z.length:=by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm:Z.getD q.1 (0,0,[],false) ∈ Z:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi];exact List.getElem_mem hi
  obtain ⟨⟨f,ae,dom,base,nc,lo⟩,hv⟩:=hZ _ hm
  have ps:PS u f (ae.map ad) (fg (Z.getD q.1 (0,0,[],false)).1 (Z.getD q.1 (0,0,[],false)).2.2.1):=by
    intro v hv'
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hv'
    rw [dP dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨ab,b1,b2⟩:=gN q.2 (Reach.start (u:=u) (ae:=ae.map ad)) ps
  exact ⟨f,ae,ab,dom,nc,by simpa only [aY,Nat.zero_add] using b1,
    by simpa only [aY] using eC dom b2,lo⟩
def bw (f:aU → aU) (a:aI):=bM fun r=>bit (f r) a
theorem ba (f:aU → aU) (a:aI) (r:aU):bit r (bw f a) = bit (f r) a:=bj _ _
theorem fW (f:aU → aU) (d:Nat) (a b:aI):bw f (bB d a b) = bB d (bw f a) (bw f b):=by
  apply aZ;intro r;simp only [ba,bZ]
theorem fX (f:aU → aU) (onto:Function.Surjective f):Function.Injective (bw f):=by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩:=onto ⟨j,hj⟩
  have he:=congrArg (bit r) h
  change bit ⟨j,hj⟩ a = bit ⟨j,hj⟩ b
  rw [ba,ba,hr] at he
  exact he
theorem dv (f:aU → aU):bw f zero = zero ∧ bw f dm = dm:=by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (ba f zero ⟨j,hj⟩).trans ((bc _).trans (bc ⟨j,hj⟩).symm)
  · exact (ba f dm ⟨j,hj⟩).trans ((bt _).trans (bt ⟨j,hj⟩).symm)
theorem fi {u T k S} (h:Live u T k S) (f:aU → aU) (onto:Function.Surjective f) :
    Live u (bw f T) k (S.image (bw f)):=by
  have inj:=fX f onto
  obtain ⟨fz,fo⟩:=dv f
  have pp (v) (p:aH v):aH (bw f v) :=
    ⟨fun e=>p.1 (inj (e.trans fz.symm)),fun e=>p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp=>simp only [Finset.image_singleton];exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh:bw f (bB d a b) ∉ (insert a (insert b U)).image (bw f):=by
      intro hm;obtain ⟨v,hv,eq⟩:=Finset.mem_image.mp hm;exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,fW] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh=>hab (inj hh)) fresh ih
def iI:Nat → Nat
  | 0=>2459565876494606882 | 1=>868082074056920076 | 2=>67555025218437360
  | 3=>280375465148160 | _=>4294901760
def iJ:Nat → Nat
  | 0=>4919131752989213764 | 1=>3472328296227680304 | 2=>1080880403494997760
  | 3=>71776119077928960 | _=>281470681743360
def lg:Nat → Nat
  | 0=>11068046444225730969 | 1=>14106333703424951235 | 2=>17298308644996116495
  | 3=>18374687579166474495 | _=>18446462598732906495
def dl:Nat → Nat | 0=>1 | 1=>2 | 2=>4 | 3=>8 | _=>16
def cp (i v:Nat):Nat :=
  Nat.lor (Nat.lor (Nat.land v (lg i)) (Nat.land v (iI i) <<< dl i)) (Nat.land v (iJ i) >>> dl i)
def gB (i:Nat) (r:aU):aU :=
  if (iI i).testBit r.val then Fin.ofNat 64 (r.val + dl i) else
    if (iJ i).testBit r.val then Fin.ofNat 64 (r.val - dl i) else r
def et (i:Nat) (r:aU):Prop :=
  ((lg i).testBit r.val = true ∧ (gB i r).val = r.val ∧ (decide (dl i ≤ r.val) && (iI i).testBit (r.val - dl i)) = false ∧ (iJ i).testBit (dl i + r.val) = false) ∨
  ((lg i).testBit r.val = false ∧ dl i ≤ r.val ∧ (gB i r).val = r.val - dl i ∧ (iI i).testBit (r.val - dl i) = true ∧ (iJ i).testBit (dl i + r.val) = false) ∨
  ((lg i).testBit r.val = false ∧ (gB i r).val = dl i + r.val ∧ (decide (dl i ≤ r.val) && (iI i).testBit (r.val - dl i)) = false ∧ (iJ i).testBit (dl i + r.val) = true)
theorem cY : ∀ (i:Fin 5) (r:aU),et i.val r ∧ gB i.val (gB i.val r) = r:=by
  unfold et;decide +kernel
theorem dQ (i:Nat) (hi:i < 5) (v:Nat):W (cp i v) = bw (gB i) (W v):=by
  apply aZ;intro r;rw [ay,ba,ay]
  have e:(cp i v).testBit r.val = (((v.testBit r.val && (lg i).testBit r.val) ||
      (decide (dl i ≤ r.val) && (v.testBit (r.val - dl i) && (iI i).testBit (r.val - dl i)))) ||
      (v.testBit (dl i + r.val) && (iJ i).testBit (dl i + r.val))):=by
    have s1:((Nat.land v (iI i) <<< dl i).testBit r.val) =
        (decide (dl i ≤ r.val) && (Nat.land v (iI i)).testBit (r.val - dl i)):=by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (iI i))
    have s2:((Nat.land v (iJ i) >>> dl i).testBit r.val) =
        (Nat.land v (iJ i)).testBit (dl i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (iJ i))
    unfold cp;rw [bD,bD,s1,s2,aB,aB,aB]
  rw [e]
  rcases (cY ⟨i,hi⟩ r).1 with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩
  · change (gB i r).val = r.val at h2;rw [h2];simp only [] at h1 h3 h4;rw [h1,h4]
    cases hd:decide (dl i ≤ r.val) <;> simp only [hd,Bool.false_and,Bool.true_and] at h3 ⊢
    · simp only [Bool.and_true,Bool.and_false,Bool.or_false]
    · rw [h3];simp only [Bool.and_false,Bool.or_false,Bool.and_true]
  · change (gB i r).val = r.val - dl i at h3;rw [h3];simp only [] at h1 h2 h4 h5;rw [h1,h4,h5,decide_eq_true h2]
    simp only [Bool.and_false,Bool.and_true,Bool.true_and,Bool.false_or,Bool.or_false]
  · change (gB i r).val = dl i + r.val at h2;rw [h2];simp only [] at h1 h3 h4;rw [h1,h4]
    cases hd:decide (dl i ≤ r.val) <;> simp only [hd,Bool.false_and,Bool.true_and] at h3 ⊢
    · simp only [Bool.and_false,Bool.false_or,Bool.and_true]
    · rw [h3];simp only [Bool.and_false,Bool.false_or,Bool.and_true]
def bI (l:List Nat) (v:Nat):Nat:=l.foldl (fun v i=>cp i v) v
theorem em : ∀ (l:List Nat) (_hl : ∀ i ∈ l,i < 5) {a b:Nat},W (bI l a) = W (bI l b) → W a = W b
  | [],_,_,_,h=>h
  | i :: l,hl,a,b,h=>by
    have hi:i < 5:=hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
    have e:W (cp i a) = W (cp i b):=em l hl' h
    rw [dQ i hi a,dQ i hi b] at e
    apply aZ;intro r
    have e' := congrArg (bit (gB i r)) e
    rw [ba,ba,(cY ⟨i,hi⟩ r).2] at e'
    exact e'
def fu (T:Nat) (l:List Nat):Bool:=l.all (fun i=>Nat.blt i 5) && Nat.beq (bI l T) T
theorem fS {u T k} (l:List Nat) (hT:fu T l = true) (s:List Nat)
    (h:ag u (W T) k ((s.map (bI l)).map W).toFinset):ag u (W T) k (s.map W).toFinset:=by
  simp only [fu,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hT
  have hp : ∀ (l:List Nat) (hl : ∀ i ∈ l,i < 5) (T:Nat) (s:List Nat)
      (h:ag u (W (bI l T)) k ((s.map (bI l)).map W).toFinset),
      ag u (W T) k (s.map W).toFinset:=by
    intro l
    induction l with
    | nil=>intro _ _ s hs;rw [show (s.map (bI [])) = s from List.map_id s] at hs;exact hs
    | cons i l ih =>
      intro hl T s h
      have hi:i < 5:=hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
      have hs' : ag u (W (cp i T)) k ((s.map (cp i)).map W).toFinset:=by
        apply ih hl' (cp i T) (s.map (cp i))
        have e1:(s.map (cp i)).map (bI l) = s.map (bI (i :: l)):=by rw [List.map_map];rfl
        have e2:bI l (cp i T) = bI (i :: l) T:=rfl
        rw [e1,e2];exact h
      intro k' hk run
      have onto:Function.Surjective (gB i):=fun r=>⟨gB i r,(cY ⟨i,hi⟩ r).2⟩
      have r2:=fi run (gB i) onto
      rw [← dQ i hi T] at r2
      apply hs' k' hk
      have e:((s.map (cp i)).map W).toFinset = (s.map W).toFinset.image (bw (gB i)):=by
        ext v;simp only [List.mem_toFinset,List.mem_map,Finset.mem_image,exists_exists_and_eq_and,dQ i hi]
      rw [e];exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2];exact h
abbrev na:=Nat × Nat × Nat × Nat × Nat × Nat
abbrev gV:=Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def bG (q:na):gV :=
  let ep0:=Nat.pow 2 q.1
  let en0:=Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1),ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0,Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0,Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def lh (T:Nat) (q:na):Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  e8 T q.1 && e8 T q.2.2.2.1 && e8 T q.2.2.2.2.2 &&
  !(e8 T q.2.1) && !(e8 T q.2.2.1) && !(e8 T q.2.2.2.2.1)
theorem cN (x y:Nat) (h:x &&& y = 0):x + y = x ^^^ y:=by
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
theorem dR (a b:Nat):b - (a &&& b) = (a &&& b) ^^^ b:=by
  have h0:(a &&& b) &&& ((a &&& b) ^^^ b) = 0:=by
    apply Nat.eq_of_testBit_eq;intro i
    simp only [Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1:(a &&& b) ^^^ ((a &&& b) ^^^ b) = b:=by
    apply Nat.eq_of_testBit_eq;intro i
    simp only [Nat.testBit_xor,Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd:=cN (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
theorem ce {a b K:Nat} (ha:a < 2 ^ K):Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem bJ (a b i:Nat):(Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)):=by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he:=dR b a
  rw [he,Nat.testBit_xor,Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem dG {K v:Nat}:Nat.sub (2 ^ K - 1) v < 2 ^ K:=by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos:0 < 2 ^ K:=Nat.two_pow_pos K
  omega
theorem ey {K v:Nat} (hv:v < 2 ^ K):Nat.land (2 ^ K - 1) v = v:=by
  apply Nat.eq_of_testBit_eq;intro i
  rw [aB,Nat.testBit_two_pow_sub_one]
  by_cases hi:i < K
  · simp only [hi,decide_true,Bool.true_and]
  · have hv0:v.testBit i = false:=Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi,hv0,decide_false,Bool.false_and]
theorem dH {K v:Nat} (hv:v < 2 ^ K) {i:Nat} (hi:i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i):=by
  conv_lhs=>rw [← ey hv]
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
def aW (N:Nat):Nat → Nat
  | 0=>0
  | m + 1=>Nat.add 1 (Nat.mul (aW N m) (Nat.pow 2 N))
theorem de (N:Nat) : ∀ (m x:Nat),x < 2 ^ N → Nat.mul x (aW N m) < 2 ^ (m * N)
  | 0,x,_=>by simp only [aW,Nat.zero_mul,Nat.pow_zero];exact Nat.zero_lt_one
  | m + 1,x,hx=>by
    have ih:=de N m x hx
    change x * (1 + aW N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm x (aW N m),Nat.succ_mul,Nat.pow_add,Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1:x * aW N m + 1 ≤ 2 ^ (m * N):=ih
    calc x + aW N m * x * 2 ^ N < 2 ^ N + aW N m * x * 2 ^ N:=Nat.add_lt_add_right hx _
      _ = aW N m * x * 2 ^ N + 2 ^ N:=Nat.add_comm _ _
      _ = (x * aW N m + 1) * 2 ^ N:=by rw [Nat.mul_comm (aW N m) x,Nat.add_mul,Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N:=Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N):=Nat.mul_comm _ _
theorem df (N:Nat) : ∀ (m x:Nat),x < 2 ^ N → ∀ i j,i < m → j < N →
    (Nat.mul x (aW N m)).testBit (i * N + j) = x.testBit j
  | 0,_,_,i,_,hi,_=>by omega
  | m + 1,x,hx,i,j,hi,hj=>by
    have e:Nat.mul x (aW N (m + 1)) = 2 ^ N * Nat.mul x (aW N m) + x:=by
      change x * (1 + aW N m * 2 ^ N) = _
      rw [Nat.mul_add,Nat.mul_one,Nat.add_comm x,← Nat.mul_assoc,Nat.mul_comm x (aW N m)]
      rw [Nat.mul_comm (aW N m) x,Nat.mul_comm (x * aW N m) (2 ^ N)]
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
      exact df N m x hx i' j (by omega) hj
def bv (bX be:Nat) (w:Nat):List Nat → Nat
  | []=>0
  | m :: ms=>Nat.lor (bif e9 w m then bX else 0) (Nat.mul (bv bX be w ms) be)
theorem fp (N w:Nat) : ∀ P:List Nat,
    bv (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | []=>by simp only [List.map_nil,bv,List.length_nil,Nat.zero_mul,Nat.pow_zero,Nat.lt_one_iff]
  | p :: ps=>by
    have ih:=fp N w ps
    simp only [List.map_cons,bv,List.length_cons,Nat.succ_mul,cf]
    apply Nat.or_lt_two_pow
    · have h1:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N:=by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N;exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change bv (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem fq (N w:Nat) : ∀ (P:List Nat) i j (hi:i < P.length) (_hj:j < N),
    (bv (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [],_,_,hi,_=>by simp only [List.length_nil,Nat.not_lt_zero] at hi
  | p :: ps,i,j,hi,hj=>by
    simp only [List.map_cons,bv,bD,cf]
    have hblk:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N:=by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N;exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul,Nat.zero_add,List.getElem_cons_zero]
      have h2:(Nat.mul (bv (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false:=by
        change (bv (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show bv (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          bv (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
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
      change (bv (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show bv (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        bv (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft,Nat.succ_mul]
      have hge:i' * N + N + j ≥ N:=by omega
      rw [decide_eq_true hge,Bool.true_and]
      have g4:i' * N + N + j - N = i' * N + j:=by omega
      rw [g4]
      exact fq N w ps i' j (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hi;exact hi) hj
def az (w:Nat):List Nat → Nat
  | []=>0
  | m :: ms=>Nat.lor (bif e9 w m then 1 else 0) (Nat.mul (az w ms) 2)
theorem cC (w:Nat) : ∀ Q:List Nat,az w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | []=>by simp only [List.map_nil,az,List.length_nil,Nat.pow_zero,Nat.lt_one_iff]
  | q :: qs=>by
    have ih:=cC w qs
    simp only [List.map_cons,az,List.length_cons,Nat.pow_succ,cf]
    change ((bif w.testBit q then 1 else 0) ||| (az w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1:(bif w.testBit q then 1 else 0) < 2 ^ 1:=by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ];exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem dF (w:Nat) : ∀ (Q:List Nat) j (hj:j < Q.length),
    (az w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [],_,hj=>by simp only [List.length_nil,Nat.not_lt_zero] at hj
  | q :: qs,j,hj=>by
    simp only [List.map_cons,az,bD,cf]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2:(Nat.mul (az w (qs.map (Nat.pow 2))) 2).testBit 0 = false:=by
        change (az w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show az w (qs.map (Nat.pow 2)) * 2 = az w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm,Nat.testBit_shiftLeft]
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
      change (az w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show az w (qs.map (Nat.pow 2)) * 2 = az w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm,Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp,Bool.true_and,Nat.add_sub_cancel]
      exact dF w qs j' (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hj;exact hj)
theorem dV {T k:Nat} {uB:Bool} {P Q l:List Nat} {mask:Nat}
    (hP:P.all (fun p=>Nat.blt p 64 && T.testBit p) = true)
    (hQ:Q.all (fun q=>Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt:mask < 2 ^ (P.length * Q.length))
    (hne:Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi:i < P.length) (_hj:j < Q.length),∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    ag uB (W T) k (l.map W).toFinset:=by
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
  · obtain ⟨v,hv,hvp,hvq⟩:=cO run rfl (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
      (by rw [ay];exact hpi.2) (by rw [ay];exact hqj.2)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [ay] at hvp hvq
    have hwx:=hw0 x hx
    simp only [hvp,hvq,Bool.not_true,Bool.false_or] at hwx;exact Bool.noConfusion hwx
  · obtain ⟨v,hv,hne'⟩:=bL run (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
      (by rw [ay,ay,hpi.2,hqj.2];decide)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne';rw [ay,ay];exact hw0 x hx
abbrev Index (α:Type):=BinaryTree (Sum (List α) Nat)
abbrev Index.leaf (xs:List α):Index α := .node (.inl xs) .nil .nil
abbrev Index.branch (mid:Nat) (left right:Index α):Index α := .node (.inr mid) left right
def dt:Nat → Nat → List α → Index α
  | 0,_,xs=>Index.leaf xs
  | fuel + 1,n,xs =>
    if Nat.ble n 8 then Index.leaf xs else
      let mid:=Nat.div n 2
      Index.branch mid (dt fuel mid (xs.take mid)) (dt fuel (Nat.sub n mid) (xs.drop mid))
def bz (l:List α):Index α:=dt 16 l.length l
def c9:Index α → Nat → Option α
  | .nil,_=>none
  | .node (.inl xs) _ _,i=>m7 xs i
  | .node (.inr mid) l r,i=>if Nat.blt i mid then c9 l i else c9 r (Nat.sub i mid)
def Index.flatten:Index α → List α
  | .nil=>[]
  | .node (.inl xs) _ _=>xs
  | .node (.inr _) left right=>Index.flatten left ++ Index.flatten right
theorem cP {fa:Index α} {i:Nat} {x:α} (h:c9 fa i = some x) :
    x ∈ Index.flatten fa:=by
  induction fa generalizing i with
  | nil=>contradiction
  | node tag left right hl hr =>
    cases tag with
    | inl xs=>exact eV h
    | inr mid =>
      simp only [c9] at h
      split at h
      · exact List.mem_append_left _ (hl h)
      · exact List.mem_append_right _ (hr h)
abbrev Tabs:=List bS × List na × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t:Tabs):List bS:=t.1
def Tabs.kws (t:Tabs):List na:=t.2.1
def Tabs.perms (t:Tabs):List (List Nat):=t.2.2.1
def Tabs.mts (t:Tabs):List Nat:=t.2.2.2.1
def Tabs.xts (t:Tabs):List Nat:=t.2.2.2.2
def eE (u:Bool) (k n0 n1 nl:Nat) (cuts:Index bS) (_kwms:Index gV)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (af:List Nat) (a b z:Nat) (ka kb:Bool) (i:Nat):Bool :=
  bif Nat.blt i n0 then (match c9 cuts i with
    | some c=>eB u k af a b z ka kb c
    | none=>false)
  else
    let d:=Nat.sub i n1
    match m7 perms (Nat.div d nl),c9 nx (Nat.mod d nl) with
    | some l,some s =>
      let kd:=bf af a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w=>mem1 w s) else kd.all (fun w=>mem1 (bI l w) s))
    | _,_=>false
def aO:List (Nat × Nat × Nat × Nat) → List Nat
  | []=>[0]
  | (_,_,_,kw) :: ws=>match aO ws with | []=>[kw] | sf :: sfs=>Nat.lor kw sf :: sf :: sfs
def c7 (u:Bool) (aC k rlen n0 n1 nl:Nat) (cuts:Index bS) (aM:Index gV)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (H aD:List Nat) (a b z:Nat) (ka kb:Bool) (m:Nat) (hs:List Nat):Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m aC) then some hs
  else match hs with
    | h :: hs' => if eE u k n0 n1 nl cuts aM perms nx (H ++ aD) a b z ka kb h then some hs' else none
    | []=>none
def aR (u:Bool) (aC k rlen n0 n1 nl:Nat) (cuts:Index bS) (aM:Index gV)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (a b z cQ dN ao kz:Nat) (H aD hs:List Nat):Option (List Nat) :=
  let m0:=Nat.lor ao kz
  match c7 u aC k rlen n0 n1 nl cuts aM perms nx H aD a b z true true (Nat.lor m0 (Nat.lor cQ dN)) hs with
  | none=>none
  | some hs1 =>
  match c7 u aC k rlen n0 n1 nl cuts aM perms nx H aD a b z true false (Nat.lor m0 cQ) hs1 with
  | none=>none
  | some hs2 =>
  match c7 u aC k rlen n0 n1 nl cuts aM perms nx H aD a b z false true (Nat.lor m0 dN) hs2 with
  | none=>none
  | some hs3 =>
  c7 u aC k rlen n0 n1 nl cuts aM perms nx H aD a b z false false m0 hs3
def bH (u:Bool) (aC k rlen n0 n1 nl:Nat) (cuts:Index bS) (aM:Index gV)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (a ua va cQ b ub vb dN ao:Nat) (H aD hs:List Nat):Option (List Nat) :=
  bif u then
    let z0:=Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 bC || mem1 z0 s then some hs
      else aR true aC k rlen n0 n1 nl cuts aM perms nx a b z0 cQ dN ao (Nat.xor (Nat.land ua ub) (Nat.land va vb)) H aD hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 bC || mem1 z1 s then some hs1
      else aR true aC k rlen n0 n1 nl cuts aM perms nx a b z1 cQ dN ao (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) H aD hs1) with
    | none=>none
    | some hs2 =>
    let z2:=Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 bC || mem1 z2 s then some hs2
      else aR true aC k rlen n0 n1 nl cuts aM perms nx a b z2 cQ dN ao (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) H aD hs2) with
    | none=>none
    | some hs3 =>
    let z3:=Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 bC || mem1 z3 s then some hs3
    else aR true aC k rlen n0 n1 nl cuts aM perms nx a b z3 cQ dN ao (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) H aD hs3
  else
    let z0:=Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 bC || mem1 z0 s then some hs
      else aR false aC k rlen n0 n1 nl cuts aM perms nx a b z0 cQ dN ao (Nat.land (Nat.land ua ub) (Nat.lor va vb)) H aD hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 bC || mem1 z1 s then some hs1
    else aR false aC k rlen n0 n1 nl cuts aM perms nx a b z1 cQ dN ao (Nat.land (Nat.lor ua ub) (Nat.land va vb)) H aD hs1
def fD (u:Bool) (aC k rlen n0 n1 nl:Nat) (cuts:Index bS) (aM:Index gV)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (a ua va cQ:Nat) (H:List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (b,ub,vb,dN) :: bs,_ :: aD,_ :: sfs,aS,hs =>
    let js:=match sfs with | x :: _=>x | []=>0
    let ao:=Nat.lor aS js
    match bH u aC k rlen n0 n1 nl cuts aM perms nx s a ua va cQ b ub vb dN ao H aD hs with
    | none=>none
    | some hs' => fD u aC k rlen n0 n1 nl cuts aM perms nx s a ua va cQ (b :: H) bs aD sfs (Nat.lor aS dN) hs'
  | _,_,_,_,hs=>some hs
def gJ (u:Bool) (aC k rlen n0 n1 nl:Nat) (cuts:Index bS) (aM:Index gV)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (H:List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (a,ua,va,cQ) :: as,_ :: asWs,_ :: sfs,aS,hs =>
    match fD u aC k rlen n0 n1 nl cuts aM perms nx s a ua va cQ H as asWs sfs aS hs with
    | none=>none
    | some hs' => gJ u aC k rlen n0 n1 nl cuts aM perms nx s (a :: H) as asWs sfs (Nat.lor aS cQ) hs'
  | _,_,_,_,hs=>some hs
def lj (u:Bool) (bX be cv aC:Nat) (PM QM:List Nat) (w:Nat):Nat × Nat × Nat × Nat :=
  let uw:=bv bX be w PM
  let vw:=Nat.mul (az w QM) cv
  let vw' := bif u then vw else Nat.sub aC vw
  (w,uw,vw',bif u then Nat.xor uw vw' else Nat.land uw vw')
def jt (u:Bool) (T:Nat) (k n0 n1 nl bX be cv aC:Nat) (PM QM:List Nat)
    (cuts:Index bS) (aM:Index gV)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s hs:List Nat):Option (List Nat) :=
  if !(kD s && !(mem1 T s)) then none
  else
    let cV:=s.map (lj u bX be cv aC PM QM)
    gJ u aC k (s.length - 2) n0 n1 nl cuts aM perms nx s [] cV s (aO cV) 0 hs
def cl (u:Bool) (T k n0 n1 nl bX be cv aC:Nat) (PM QM:List Nat)
    (cuts:Index bS) (aM:Index gV) (perms:List (List Nat)) (nx:Index (List Nat)) :
    List (List Nat) → List Nat → Bool
  | [],_=>true
  | s :: ss,hs =>
    match jt u T k n0 n1 nl bX be cv aC PM QM cuts aM perms nx s hs with
    | none=>false
    | some hs' => cl u T k n0 n1 nl bX be cv aC PM QM cuts aM perms nx ss hs'
abbrev aQ (u:Bool) (R:List Nat) (T:Nat) (t:Tabs):Prop :=
  (∀ c ∈ t.cuts,iF u R T c) ∧ t.kws.all (lh T) = true ∧ t.perms.all (fu T) = true ∧
  t.mts.all (fun p=>Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n=>Nat.blt n 64 && !(T.testBit n)) = true
def d3 (T:Nat) (t:Tabs):Bool :=
  t.kws.all (lh T) && t.perms.all (fu T) &&
  t.mts.all (fun p=>Nat.blt p 64 && e8 T p) &&
  t.xts.all (fun n=>Nat.blt n 64 && !(e8 T n))
theorem aF {u R T t} (hc : ∀ c ∈ t.cuts,iF u R T c) (h:d3 T t = true):aQ u R T t:=by
  simp only [d3,fZ,Bool.and_eq_true] at h
  exact ⟨hc,h.1.1.1,h.1.1.2,h.1.2,h.2⟩
theorem fE {u R T t k au o af a b ja jb i} {ct:Index bS} {nx:Index (List Nat)} (ht:aQ u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = au)
    (hn : ∀ s ∈ au,ag u (W T) k (s.map W).toFinset)
    (ho4:eW u o = true) (nk:(bF af a b (nb o a b) ja jb).Nodup)
    (_sub : ∀ x ∈ bf af a b (nb o a b) ja jb,x < 2 ^ 64)
    (hi:eE u k t.cuts.length (t.cuts.length + t.kws.length) au.length ct (bz (t.kws.map bG)) t.perms nx af a b (nb o a b) ja jb i = true) :
    ag u (W T) k (bF af a b (nb o a b) ja jb).toFinset:=by
  unfold eE at hi
  dsimp only at hi
  cases h1:Nat.blt i t.cuts.length
  · rw [h1,Bool.cond_false] at hi
    cases hp1:m7 t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) au.length) with
    | none=>rw [hp1] at hi;exact Bool.noConfusion hi
    | some l =>
      cases hn1:c9 nx (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) au.length) with
      | none=>rw [hp1,hn1] at hi;exact Bool.noConfusion hi
      | some s =>
        rw [hp1,hn1] at hi
        dsimp only at hi
        simp only [Bool.and_eq_true] at hi
        obtain ⟨dJ,hall0⟩:=hi
        have hall : ∀ x ∈ bf af a b (nb o a b) ja jb,mem1 (bI l x) s = true:=by
          cases hel:l.isEmpty
          · rw [hel,Bool.cond_false,List.all_eq_true] at hall0;exact hall0
          · rw [hel,Bool.cond_true,List.all_eq_true] at hall0
            have hl0:l = []:=by cases l with | nil=>rfl | cons _ _=>exact False.elim (Bool.false_ne_true hel)
            subst hl0;exact hall0
        have hsym:=List.all_eq_true.mp ht.2.2.1 l (eV hp1)
        have hlt5 : ∀ j ∈ l,j < 5:=by
          simp only [fu,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hsym;exact hsym.1
        rw [← dU]
        apply fS l hsym
        have g4:(((bf af a b (nb o a b) ja jb).map (bI l)).map W).toFinset ⊆ (s.map W).toFinset:=by
          intro v hv
          rw [List.mem_toFinset,List.mem_map] at hv
          obtain ⟨y,hy,rfl⟩:=hv
          rw [List.mem_map] at hy
          obtain ⟨x,hx,rfl⟩:=hy
          have hm:=hall x hx
          obtain ⟨y,hy,he⟩:=List.any_eq_true.mp hm
          rw [List.mem_toFinset]
          exact List.mem_map.mpr ⟨y,hy,by rw [Nat.eq_of_beq_eq_true he]⟩
        have ndp:(((bf af a b (nb o a b) ja jb).map (bI l)).map W).Nodup:=by
          have hgen : ∀ kr:List Nat,(kr.map W).Nodup → ((kr.map (bI l)).map W).Nodup:=by
            intro kr
            induction kr with
            | nil=>intro _;exact List.nodup_nil
            | cons x xs ih =>
              intro hd
              simp only [List.map_cons,List.nodup_cons,List.mem_map] at hd ⊢
              refine ⟨?_,ih hd.2⟩
              rintro ⟨_,⟨y,hy,rfl⟩,he⟩
              exact hd.1 ⟨y,hy,em l hlt5 he⟩
          exact hgen _ (gL nk)
        have hcard:(s.map W).toFinset.card ≤ (((bf af a b (nb o a b) ja jb).map (bI l)).map W).toFinset.card:=by
          rw [List.toFinset_card_of_nodup ndp,List.length_map,List.length_map,Nat.eq_of_beq_eq_true dJ]
          have hle:=List.toFinset_card_le (s.map W)
          rw [List.length_map] at hle
          exact hle
        rw [Finset.eq_of_subset_of_card_le g4 hcard]
        exact hn s (hnx ▸ cP hn1)
  · rw [h1,Bool.cond_true] at hi
    cases hg:c9 ct i with
    | none=>rw [hg] at hi;exact Bool.noConfusion hi
    | some q=>rw [hg] at hi;exact gF (ht.1 q (hct ▸ cP hg)) ho4 nk hi
def cZ (u:Bool) (P Q:List Nat) (x:Nat × Nat × Nat × Nat):Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi:i < P.length) (_hj:j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def an (u:Bool) (P Q:List Nat) (mask:Nat) (l:List Nat):Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi:i < P.length) (_hj:j < Q.length),∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true
theorem dW (u:Bool) (P Q:List Nat):an u P Q 0 [] :=
  ⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw=>by cases hw⟩
theorem aL {u P Q m1 m2 l1 l2} (h1:an u P Q m1 l1) (h2:an u P Q m2 l2) :
    an u P Q (Nat.lor m1 m2) (l1 ++ l2):=by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1,fun i j hi hj w hw hm => ?_⟩
  rw [bD,Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem bu {u P Q x} (hx:cZ u P Q x):an u P Q x.2.2.2 [x.1]:=by
  refine ⟨hx.2.2.1,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw;subst hw
  have htb:=(hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu:u <;> simp only [hu,Bool.false_eq_true,ite_false,ite_true] at htb ⊢
  · cases hx1:x.1.testBit P[i] <;> cases hx2:x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb;exact htb))
  · cases hx1:x.1.testBit P[i] <;> cases hx2:x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb;exact htb))
theorem jw (u:Bool) (P Q:List Nat) {w:Nat} (hw:w < 2 ^ 64) :
    let vw:=Nat.mul (az w (Q.map (Nat.pow 2))) (aW Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    cZ u P Q (w,bv (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (bv (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (bv (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'):=by
  set M:=P.length;set N:=Q.length
  set uw:=bv (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw:=Nat.mul (az w (Q.map (Nat.pow 2))) (aW N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw:uw < 2 ^ (M * N):=fp N w P
  have hvw:vw < 2 ^ (M * N):=de N M (az w (Q.map (Nat.pow 2))) (cC w Q)
  have hall:Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1:=rfl
  have hvw' : vw' < 2 ^ (M * N):=by
    cases hu:u
    · simp only [vw',hu,Bool.cond_false,hall];exact dG
    · simp only [vw',hu,Bool.cond_true];exact hvw
  have hkw:(bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N):=by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw,hvw',hkw,hw,fun i j hi hj => ?_⟩
  have etu:=fq N w P i j hi hj
  have etv:vw.testBit (i * N + j) = w.testBit Q[j]:=by
    rw [df N M (az w (Q.map (Nat.pow 2))) (cC w Q) i j hi hj,dF w Q j hj]
  have hlt_idx:i * N + j < M * N:=by
    calc i * N + j < i * N + N:=Nat.add_lt_add_left hj _
      _ = (i + 1) * N:=by rw [Nat.succ_mul]
      _ ≤ M * N:=Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])):=by
    cases hu:u
    · simp only [vw',hu,Bool.cond_false,Bool.false_eq_true,↓reduceIte]
      rw [hall,dH hvw hlt_idx,etv]
    · simp only [vw',hu,Bool.cond_true,↓reduceIte];exact etv
  refine ⟨etu,etv',?_⟩
  cases u
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_false,aB,etu,etv']
    simp only [Bool.false_eq_true,↓reduceIte]
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_true,cE,etu,etv']
    simp only [↓reduceIte]
theorem es (u:Bool) (P Q:List Nat) : ∀ (ws:List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws,cZ u P Q x) →
    an u P Q ((aO ws).headD 0) (ws.map Prod.fst)
  | [],_=>dW u P Q
  | x :: xs,hxs=>by
    have ih:=es u P Q xs (fun y hy=>hxs y (List.mem_cons_of_mem _ hy))
    have hx:=bu (hxs x (List.mem_cons_self ..))
    unfold aO
    cases hs:aO xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz:Nat.lor x.2.2.2 0 = x.2.2.2:=Nat.eq_of_testBit_eq fun i=>by rw [bD,Nat.zero_testBit,Bool.or_false]
      rw [List.headD_cons,List.map_cons,← hlz,← List.singleton_append]
      exact aL hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons,List.singleton_append] using aL hx ih
theorem dX {u:Bool} {P Q:List Nat} {z kz:Nat}
    (hk_lt:kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi:i < P.length) (_hj:j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    an u P Q kz [z]:=by
  refine ⟨hk_lt,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw;subst hw
  have eb:=hz_bit i j hi hj
  rw [hm] at eb
  cases hu:u <;> simp only [hu,ite_true,ite_false,Bool.false_eq_true] at eb ⊢
  · cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at eb;exact eb))
  · cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at eb;exact eb))
theorem eF {u:Bool} {P Q:List Nat} {z uz vz:Nat}
    (hu_lt:uz < 2 ^ (P.length * Q.length)) (hv_lt:vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi:i < P.length) (_hj:j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    an u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z]:=by
  set K:=P.length * Q.length
  have hk_lt:(bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K:=by
    cases u
    · exact Nat.and_lt_two_pow _ dG
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw;subst hw
  obtain ⟨eu,ev⟩:=hz_bit i j hi hj
  have hlt_idx:i * Q.length + j < K:=by
    calc i * Q.length + j < i * Q.length + Q.length:=Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length:=by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length:=Nat.mul_le_mul_right Q.length hi
  cases hu:u <;> simp only [hu,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_false,ite_true] at hm ⊢
  · rw [aB,dH hv_lt hlt_idx,eu,ev] at hm
    cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm;exact hm))
  · rw [cE,eu,ev] at hm
    cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm;exact hm))
theorem bi (af:List Nat) (a b z:Nat) (ja jb:Bool) :
    ((af ++ z :: aG ja a (aG jb b [])).map W).toFinset = (bF af a b z ja jb).toFinset:=by
  ext v;cases ja <;> cases jb <;> simp only [bF,aG,Bool.false_eq_true,ite_true,ite_false,List.map_append,List.map_cons,List.map_nil,List.toFinset_append,List.toFinset_cons,List.toFinset_nil,Finset.mem_union,Finset.mem_insert,Finset.notMem_empty,or_false] <;> simp only [or_comm,or_left_comm,or_assoc]
theorem c8 {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
    {au:List (List Nat)} {ct:Index bS} {nx:Index (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {m:Nat} {H aD hs hs' : List Nat} {extra:List Nat}
    (ht:aQ u R T0 t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = au) (hn : ∀ sx ∈ au,ag u (W T0) k (sx.map W).toFinset)
    (ho4:eW u o = true) (nk:(bF (H ++ aD) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ bf (H ++ aD) a b (nb o a b) ja jb,x < 2 ^ 64)
    (rlen_eq:s.length - 2 = (H ++ aD).length) (hfit:(H ++ aD).length + (bl ja + bl jb) ≤ k)
    (hmc:an u t.mts t.xts m ((H ++ aD) ++ extra))
    (hefin:(((H ++ aD) ++ extra).map W).toFinset = (bF (H ++ aD) a b (nb o a b) ja jb).toFinset)
    (hbr:c7 u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) au.length ct (bz (t.kws.map bG)) t.perms nx
      H aD a b (nb o a b) ja jb m hs = some hs') :
    ag u (W T0) k (bF (H ++ aD) a b (nb o a b) ja jb).toFinset:=by
  unfold c7 at hbr
  cases hc:Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc,Bool.false_eq_true,↓reduceIte] at hbr
    cases hs with
    | nil=>cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi:eE u k t.cuts.length (t.cuts.length + t.kws.length) au.length ct (bz (t.kws.map bG)) t.perms nx (H ++ aD) a b (nb o a b) ja jb h
      · rw [hi] at hbr;cases hbr
      · exact fE ht hct hnx hn ho4 nk sub hi
  · simp only [Bool.or_eq_true,Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso;rw [Nat.blt_eq] at hsz;change k < s.length - 2 + (bl ja + bl jb) at hsz;rw [rlen_eq] at hsz;omega
    · rw [← hefin];exact dV ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem ez {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
    {au:List (List Nat)} {ct:Index bS} {nx:Index (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {cQ dN ao kz:Nat} {H aD hs hs' : List Nat}
    (ht:aQ u R T0 t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = au) (hn : ∀ sx ∈ au,ag u (W T0) k (sx.map W).toFinset)
    (ndW:(s.map W).Nodup) (hlt_s : ∀ x ∈ s,x < 2 ^ 64) (ho4:aJ u o)
    (hperm:(a :: b :: (H ++ aD)).Perm s)
    (hfit:(H ++ aD).length + (bl ja + bl jb) ≤ k)
    (ha_lt:a < 2 ^ 64) (hb_lt:b < 2 ^ 64)
    (hfresh:W (nb o a b) ∉ s.map W)
    (hkR:an u t.mts t.xts ao (H ++ aD))
    (hka:an u t.mts t.xts cQ [a]) (hkb:an u t.mts t.xts dN [b])
    (hkz:an u t.mts t.xts kz [nb o a b])
    (hchk:aR u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) au.length ct (bz (t.kws.map bG)) t.perms nx
      a b (nb o a b) cQ dN ao kz H aD hs = some hs') :
    ag u (W T0) k (bF (H ++ aD) a b (nb o a b) ja jb).toFinset:=by
  have _:=R
  set z:=nb o a b
  have opk:eW u o = true:=by
    cases u
    · rcases ho4 with h | ⟨h,_⟩
      · simpa only [eW,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp:((a :: b :: (H ++ aD)).map W).Nodup:=(hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
  have nk:(bF (H ++ aD) a b z ja jb).Nodup:=by
    have n1:=cH jb (W b) _ ndp.2.2 ndp.2.1
    have n2:W a ∉ aG jb (W b) ((H ++ aD).map W):=by
      cases jb
      · exact ndp.1.2
      · simp only [aG,ite_true,List.mem_cons,not_or];exact ndp.1
    refine List.nodup_cons.mpr ⟨?_,cH ja _ _ n1 n2⟩
    intro hm;apply hfresh
    have sub:W z ∈ (a :: b :: (H ++ aD)).map W:=by
      rcases dd hm with h | h
      · rw [h];exact List.mem_cons_self ..
      · rcases dd h with h | h
        · rw [h];exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ bf (H ++ aD) a b z ja jb,x < 2 ^ 64:=by
    intro x hx'
    rcases fG hx' with rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ | hx'
    · have la:Nat.land a b < 2 ^ 64:=Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z,nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold aR at hchk
  dsimp only at hchk
  have rlen_eq:s.length - 2 = (H ++ aD).length:=by
    have hp:=hperm.length_eq;simp only [List.length_cons] at hp;omega
  set aC:=2 ^ (t.mts.length * t.xts.length) - 1
  set n0:=t.cuts.length
  set n1:=t.cuts.length + t.kws.length
  set nl:=au.length
  set cuts:=ct
  set aM:=bz (t.kws.map bG)
  set m0:=Nat.lor ao kz
  cases h1:c7 u aC k (s.length - 2) n0 n1 nl cuts aM t.perms nx H aD a b z true true (Nat.lor m0 (Nat.lor cQ dN)) hs with
  | none=>rw [h1] at hchk;cases hchk
  | some hs1 =>
    rw [h1] at hchk;dsimp only at hchk
    cases h2:c7 u aC k (s.length - 2) n0 n1 nl cuts aM t.perms nx H aD a b z true false (Nat.lor m0 cQ) hs1 with
    | none=>rw [h2] at hchk;cases hchk
    | some hs2 =>
      rw [h2] at hchk;dsimp only at hchk
      cases h3:c7 u aC k (s.length - 2) n0 n1 nl cuts aM t.perms nx H aD a b z false true (Nat.lor m0 dN) hs2 with
      | none=>rw [h3] at hchk;cases hchk
      | some hs3 =>
        rw [h3] at hchk;dsimp only at hchk
        cases ja <;> cases jb
        · exact c8 ht hct hnx hn opk nk sub rlen_eq hfit (aL hkR hkz) (bi (H ++ aD) a b z false false) hchk
        · exact c8 ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aL (aL hkR hkz) hkb;rwa [List.append_assoc] at h) (bi (H ++ aD) a b z false true) h3
        · exact c8 ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aL (aL hkR hkz) hka;rwa [List.append_assoc] at h) (bi (H ++ aD) a b z true false) h2
        · exact c8 ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aL (aL hkR hkz) (aL hka hkb);rwa [List.append_assoc] at h) (bi (H ++ aD) a b z true true) h1
theorem fr {u:Bool} {R:List Nat} {T:Nat} {t:Tabs} {k:Nat}
    {au:List (List Nat)} {ct:Index bS} {nx:Index (List Nat)} {s:List Nat} {a ua va cQ b ub vb dN ao o:Nat} {ja jb:Bool}
    {H aD hs hs_out:List Nat}
    (ht:aQ u R T t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = au) (hn : ∀ sx ∈ au,ag u (W T) k (sx.map W).toFinset)
    (ndW:(s.map W).Nodup) (hlt_s : ∀ x ∈ s,x < 2 ^ 64) (ho4:aJ u o)
    (hperm:(a :: b :: (H ++ aD)).Perm s) (hfit:(H ++ aD).length + (bl ja + bl jb) ≤ k)
    (ha:cZ u t.mts t.xts (a,ua,va,cQ)) (hb:cZ u t.mts t.xts (b,ub,vb,dN))
    (hkR:an u t.mts t.xts ao (H ++ aD))
    (hfresh:W (nb o a b) ∉ s.map W) (hnot0:W (nb o a b) ≠ zero) (hnot1:W (nb o a b) ≠ dm)
    (hpk:bH u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) au.length ct (bz (t.kws.map bG)) t.perms nx
      s a ua va cQ b ub vb dN ao H aD hs = some hs_out) :
    ag u (W T) k (bF (H ++ aD) a b (nb o a b) ja jb).toFinset:=by
  have chk1:=fun hs1 hs2 kz hkz hchk =>
    ez ht hct hnx hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (bu ha) (bu hb) (kz:=kz) hkz (hs:=hs1) (hs' := hs2) hchk
  have ha_u:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).1
  have ha_v:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).2.1
  have hb_u:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).1
  have hb_v:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold bH at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true,↓reduceIte] at ha_v hb_v
    cases hr0:(if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bC || mem1 (Nat.land a b) s then some hs
        else aR false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) au.length ct (bz (t.kws.map bG)) t.perms nx
          a b (Nat.land a b) cQ dN ao (Nat.land (Nat.land ua ub) (Nat.lor va vb)) H aD hs) with
    | none=>rw [hr0] at hpk;cases hpk
    | some hs1 =>
      rw [hr0] at hpk;dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf,_⟩
      · have ho01:o = 0 ∨ o = 1:=by omega
        rcases ho01 with rfl | rfl
        · have hns:=bk hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bC || mem1 (Nat.land a b) s) = false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
          have hkz:=dX (u:=false) (z:=nb 0 a b) (kz:=Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj=>by
            rw [aB,aB,bD,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [aB,aB];cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns:=bk hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bC || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
          have hkz:=dX (u:=false) (z:=nb 1 a b) (kz:=Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj=>by
            rw [aB,bD,aB,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [bD,bD];cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0:(if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bC || mem1 (Nat.land a b) s then some hs
        else aR true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) au.length ct (bz (t.kws.map bG)) t.perms nx
          a b (Nat.land a b) cQ dN ao (Nat.xor (Nat.land ua ub) (Nat.land va vb)) H aD hs) with
    | none=>rw [hr0] at hpk;cases hpk
    | some hs1 =>
      rw [hr0] at hpk;dsimp only at hpk
      cases hr1:(if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bC || mem1 (Nat.lor a b) s then some hs1
          else aR true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) au.length ct (bz (t.kws.map bG)) t.perms nx
            a b (Nat.lor a b) cQ dN ao (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) H aD hs1) with
      | none=>rw [hr1] at hpk;cases hpk
      | some hs2 =>
        rw [hr1] at hpk;dsimp only at hpk
        cases hr2:(if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) bC || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else aR true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) au.length ct (bz (t.kws.map bG)) t.perms nx
              a b (Nat.xor a (Nat.land a b)) cQ dN ao (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) H aD hs2) with
        | none=>rw [hr2] at hpk;cases hpk
        | some hs3 =>
          rw [hr2] at hpk;dsimp only at hpk
          have ho03:o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3:=by rcases ho4 with h | ⟨_,h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns:=bk hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bC || mem1 (Nat.land a b) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
            have hkz:=eF (u:=true) (z:=nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj=>by
              dsimp only;rw [Nat.testBit_and,Nat.testBit_and,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [aB,aB];exact ⟨rfl,rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns:=bk hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bC || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr1
            have hkz:=eF (u:=true) (z:=nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj=>by
              dsimp only;rw [Nat.testBit_or,Nat.testBit_or,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [bD,bD];exact ⟨rfl,rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns:=bk hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) bC || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr2
            have hkz:=eF (u:=true) (z:=nb 2 a b) (@ce ua ub _ ha.1) (@ce va vb _ ha.2.1) (fun i j hi hj=>by
              rw [bJ,bJ,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [cE,aB,cE,aB]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns:=bk hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) bC || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
            have hkz:=eF (u:=true) (z:=nb 3 a b) (@ce ub ua _ hb.1) (@ce vb va _ hb.2.1) (fun i j hi hj=>by
              rw [bJ,bJ,hb_u i j hi hj,ha_u i j hi hj,hb_v i j hi hj,ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [cE,aB,cE,aB]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem gb {u:Bool} {aC k rlen n0 n1 nl:Nat} {cuts:Index bS} {aM:Index gV}
    {perms:List (List Nat)} {nx:Index (List Nat)} {s:List Nat} {P Q:List Nat}
    {a ua va cQ:Nat} :
    ∀ (ws:List (Nat × Nat × Nat × Nat)) (wsWs H:List Nat) (aS:Nat) (hs hs_out:List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws,cZ u P Q x) → an u P Q aS H →
    fD u aC k rlen n0 n1 nl cuts aM perms nx s a ua va cQ H ws wsWs (aO ws) aS hs = some hs_out →
    ∀ w ∈ ws,∃ (pW bW:List Nat) (ao:Nat) (hs' hs_r:List Nat),
      (w.1 :: (pW ++ bW)).Perm (H ++ ws.map Prod.fst) ∧
      an u P Q ao (pW ++ bW) ∧
      bH u aC k rlen n0 n1 nl cuts aM perms nx s a ua va cQ w.1 w.2.1 w.2.2.1 w.2.2.2 ao pW bW hs' = some hs_r:=by
  intro ws
  induction ws with
  | nil=>intro _ _ _ _ _ _ _ _ _ w hw;cases hw
  | cons hd tl ih =>
    intro wsWs H aS hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil=>cases hwsWs
    | cons b0 tlWs =>
      have htlWs:tlWs = tl.map Prod.fst:=(List.cons.inj hwsWs).2
      have hhd:cZ u P Q hd:=hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl,cZ u P Q x:=fun x hx=>hws x (List.mem_cons_of_mem _ hx)
      have hsuf:=es u P Q tl htl
      unfold fD at hgo
      cases hst:aO tl with
      | nil =>
        have : ∀ l:List (Nat × Nat × Nat × Nat),aO l ≠ []:=fun l=>by
          cases l with | nil=>decide | cons hd tl=>unfold aO;cases aO tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq:aO (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs:=by
          unfold aO;rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov:an u P Q sf (tl.map Prod.fst):=by simp only [hst,List.headD_cons] at hsuf;exact hsuf
        have hkR:=aL hkP hsf_cov
        cases hpk_eq:bH u aC k rlen n0 n1 nl cuts aM perms nx s a ua va cQ hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor aS sf) H tlWs hs with
        | none=>rw [hpk_eq] at hgo;cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo;dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨H,tlWs,Nat.lor aS sf,hs,hs1,?_,?_,hpk_eq⟩
            · rw [htlWs,List.map_cons];exact List.perm_middle.symm
            · rw [htlWs];exact hkR
          · have hkP' : an u P Q (Nat.lor aS hd.2.2.2) (hd.1 :: H):=by
              have hc:=aL (bu hhd) hkP
              rwa [show Nat.lor hd.2.2.2 aS = Nat.lor aS hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : fD u aC k rlen n0 n1 nl cuts aM perms nx s a ua va cQ (hd.1 :: H) tl tlWs (aO tl) (Nat.lor aS hd.2.2.2) hs1 = some hs_out:=by
              rw [hst];exact hgo
            obtain ⟨pW,bW,ao,hs',hs_r,hp',hk',hpk'⟩:=ih tlWs (hd.1 :: H) (Nat.lor aS hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW,bW,ao,hs',hs_r,hp'.trans ?_,hk',hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem iH {u:Bool} {aC k rlen n0 n1 nl:Nat} {cuts:Index bS} {aM:Index gV}
    {perms:List (List Nat)} {nx:Index (List Nat)} {s:List Nat} {P Q:List Nat} :
    ∀ (ws:List (Nat × Nat × Nat × Nat)) (wsWs H:List Nat) (aS:Nat) (hs hs_out:List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws,cZ u P Q x) → an u P Q aS H →
    gJ u aC k rlen n0 n1 nl cuts aM perms nx s H ws wsWs (aO ws) aS hs = some hs_out →
    ∀ x ∈ ws,∀ y ∈ ws,x.1 ≠ y.1 →
      (∃ (pW bW:List Nat) (ao:Nat) (hs' hs_r:List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (H ++ ws.map Prod.fst) ∧
        an u P Q ao (pW ++ bW) ∧
        bH u aC k rlen n0 n1 nl cuts aM perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 ao pW bW hs' = some hs_r) ∨
      (∃ (pW bW:List Nat) (ao:Nat) (hs' hs_r:List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (H ++ ws.map Prod.fst) ∧
        an u P Q ao (pW ++ bW) ∧
        bH u aC k rlen n0 n1 nl cuts aM perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 ao pW bW hs' = some hs_r):=by
  intro ws
  induction ws with
  | nil=>intro _ _ _ _ _ _ _ _ _ x hx;cases hx
  | cons hd tl ih =>
    intro wsWs H aS hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil=>cases hwsWs
    | cons a0 tlWs =>
      have htlWs:tlWs = tl.map Prod.fst:=(List.cons.inj hwsWs).2
      have hhd:cZ u P Q hd:=hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl,cZ u P Q z:=fun z hz=>hws z (List.mem_cons_of_mem _ hz)
      unfold gJ at hgo
      cases hst:aO tl with
      | nil =>
        have : ∀ l:List (Nat × Nat × Nat × Nat),aO l ≠ []:=fun l=>by
          cases l with | nil=>decide | cons hd tl=>unfold aO;cases aO tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq:aO (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs:=by
          unfold aO;rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0:fD u aC k rlen n0 n1 nl cuts aM perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 H tl tlWs (sf :: sfs) aS hs with
        | none=>rw [hbk0] at hgo;cases hgo
        | some hs1 =>
          rw [hbk0] at hgo;dsimp only at hgo
          have hbk:fD u aC k rlen n0 n1 nl cuts aM perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 H tl tlWs (aO tl) aS hs = some hs1:=by
            rw [hst];exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW,bW,ao,hs',hs_r,hp',hk',hpk'⟩:=gb tl tlWs H aS hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW,bW,ao,hs',hs_r,(List.Perm.cons x.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons];exact List.perm_middle.symm
          · obtain ⟨pW,bW,ao,hs',hs_r,hp',hk',hpk'⟩:=gb tl tlWs H aS hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW,bW,ao,hs',hs_r,(List.Perm.cons y.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons];exact List.perm_middle.symm
          · have hkP' : an u P Q (Nat.lor aS hd.2.2.2) (hd.1 :: H):=by
              have hc:=aL (bu hhd) hkP
              rwa [show Nat.lor hd.2.2.2 aS = Nat.lor aS hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : gJ u aC k rlen n0 n1 nl cuts aM perms nx s (hd.1 :: H) tl tlWs (aO tl) (Nat.lor aS hd.2.2.2) hs1 = some hs_out:=by rw [hst];exact hgo
            have res:=ih tlWs (hd.1 :: H) (Nat.lor aS hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm:((hd.1 :: H) ++ tl.map Prod.fst).Perm (H ++ (hd :: tl).map Prod.fst):=by
              rw [List.map_cons];exact List.perm_middle.symm
            rcases res with ⟨pW,bW,ao,hs',hs_r,hp',hk',hpk'⟩ | ⟨pW,bW,ao,hs',hs_r,hp',hk',hpk'⟩
            · exact Or.inl ⟨pW,bW,ao,hs',hs_r,hp'.trans hm,hk',hpk'⟩
            · exact Or.inr ⟨pW,bW,ao,hs',hs_r,hp'.trans hm,hk',hpk'⟩
theorem lc {u R T E t k au s hs hs_out} {ct:Index bS} {nx:Index (List Nat)} (hB:bq T R E = true) (ht:aQ u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = au)
    (hn : ∀ sx ∈ au,ag u (W T) k (sx.map W).toFinset)
    (h:jt u T k t.cuts.length (t.cuts.length + t.kws.length) au.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aW t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (bz (t.kws.map bG)) t.perms nx s hs = some hs_out) :
    ag u (W T) (k + 1) (s.map W).toFinset:=by
  have b:=bQ hB
  unfold jt at h
  dsimp only at h
  cases hpre:kD s && !(mem1 T s)
  · simp only [hpre,Bool.not_false,↓reduceIte] at h;cases h
  · simp only [hpre,Bool.not_true,Bool.false_eq_true,↓reduceIte] at h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at hpre
    obtain ⟨ha,hT⟩:=hpre
    obtain ⟨nd,ndW⟩:=gE ha
    have lt:=(gX ha).2
    have hTm:W T ∉ s.map W:=by
      intro hm;obtain ⟨x,hx,e⟩:=List.mem_map.mp hm
      have:=jz (lt x hx) b.1 e;subst this
      have:mem1 x s = true:=List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
      rw [hT] at this;exact Bool.noConfusion this
    let cV:=s.map (lj u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (aW t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst:cV.map Prod.fst = s:=by
      rw [List.map_map];exact (List.map_congr_left fun _ _=>rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ cV,cZ u t.mts t.xts x:=by
      intro x hx
      obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hx
      exact jw u t.mts t.xts (lt w hw)
    apply gG ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop dJ
    obtain ⟨a,ham,rfl⟩:=List.mem_map.mp ha'
    obtain ⟨c,hcm,rfl⟩:=List.mem_map.mp hb'
    have hac:a ≠ c:=fun h=>hab (by rw [h])
    have ha_ex : ∃ xa ∈ cV,xa.1 = a:=by
      rw [← hfst] at ham
      obtain ⟨xa,hxa,e⟩:=List.mem_map.mp ham
      exact ⟨xa,hxa,e⟩
    have hc_ex : ∃ xc ∈ cV,xc.1 = c:=by
      rw [← hfst] at hcm
      obtain ⟨xc,hxc,e⟩:=List.mem_map.mp hcm
      exact ⟨xc,hxc,e⟩
    obtain ⟨xa,hxa,exa⟩:=ha_ex
    obtain ⟨xc,hxc,exc⟩:=hc_ex
    have hne_xc:xa.1 ≠ xc.1:=by rw [exa,exc];exact hac
    have allM_eq:Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1:=rfl
    have hgo' : gJ u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) au.length ct (bz (t.kws.map bG)) t.perms nx
        s [] cV s (aO cV) 0 hs = some hs_out:=by rw [← allM_eq];exact h
    have hpairs:=iH cV s [] 0 hs hs_out hfst.symm hwinfo (dW u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW ao hs' hs_r o ja jb},
        cZ u t.mts t.xts (p1,u1,v1,k1) → cZ u t.mts t.xts (p2,u2,v2,k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        an u t.mts t.xts ao (pW ++ bW) →
        bH u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) au.length ct (bz (t.kws.map bG)) t.perms nx
          s p1 u1 v1 k1 p2 u2 v2 k2 ao pW bW hs' = some hs_r →
        aJ u o → W (nb o p1 p2) = bB d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        ag u (W T) k (bF (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset:=by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW ao hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact fr ht hct hnx hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW,bW,ao,hs',hs_r,hperm,hkR,hpk⟩ | ⟨pW,bW,ao,hs',hs_r,hperm,hkR,hpk⟩
    · rw [hfst,List.nil_append,exa,exc] at hperm
      rw [exa,exc] at hpk
      have rp:(((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W):=by
        have e1:=(hperm.map W).erase (W a);simp only [List.map_cons,List.erase_cons_head] at e1
        have e2:=e1.erase (W c);simp only [List.erase_cons_head] at e2;exact e2.symm
      have lenr:(((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length:=by rw [rp.length_eq,List.length_map]
      have fits:(pW ++ bW).length + (bl ka + bl kb) ≤ k:=by
        have h:=dJ;unfold bd at h
        cases ka <;> cases kb <;> simp only [aG,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have r:=runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (gW d a c) fits
      have e:(bd (s.map W) (W a) (W c) d ka kb).toFinset = (bF (pW ++ bW) a c (nb d a c) ka kb).toFinset:=by
        unfold bd bF;rw [gW];ext v;cases ka <;> cases kb <;> simp only [aG,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff]
      rw [e];exact r
    · rw [hfst,List.nil_append,exa,exc] at hperm
      rw [exa,exc] at hpk
      have rp:(((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W):=by
        have e:=((List.Perm.swap _ _ _).trans hperm).map W
        have e1:=e.erase (W a);simp only [List.map_cons,List.erase_cons_head] at e1
        have e2:=e1.erase (W c);simp only [List.erase_cons_head] at e2;exact e2.symm
      have lenr:(((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length:=by rw [rp.length_eq,List.length_map]
      have fits:(pW ++ bW).length + (bl kb + bl ka) ≤ k:=by
        have h:=dJ;unfold bd at h
        cases ka <;> cases kb <;> simp only [aG,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have hfl:=gH hd
      have r:=runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [gW];exact (fc hd _ _).symm) fits
      have e:(bd (s.map W) (W a) (W c) d ka kb).toFinset = (bF (pW ++ bW) c a (nb (dr d) c a) kb ka).toFinset:=by
        unfold bd bF;rw [gW,fc hd];ext v;cases ka <;> cases kb <;> simp only [aG,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff,or_left_comm]
      rw [e];exact r
theorem dc {u R T E t k au} {ct:Index bS} {nx:Index (List Nat)} (hB:bq T R E = true) (ht:aQ u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = au)
    (hn : ∀ sx ∈ au,ag u (W T) k (sx.map W).toFinset) :
    ∀ (Ws:List (List Nat)) (hs:List Nat),
    cl u T k t.cuts.length (t.cuts.length + t.kws.length) au.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aW t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (bz (t.kws.map bG)) t.perms nx Ws hs = true →
    cq u T (k + 1) Ws
  | [],_,_,_,h=>by cases h
  | s :: ss,hs,hl,st,hst=>by
    unfold cl at hl
    cases h1:jt u T k t.cuts.length (t.cuts.length + t.kws.length) au.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aW t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        ct (bz (t.kws.map bG)) t.perms nx s hs with
    | none=>rw [h1] at hl;cases hl
    | some hs' =>
      rw [h1] at hl;dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact lc hB ht hct hnx hn h1
      · exact dc hB ht hct hnx hn ss hs' hl st hst
def g0 (t:Tabs) (n0 n1 bX M N be cv aC:Nat) (PM QM:List Nat):Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq be (Nat.pow 2 t.xts.length) &&
  Nat.beq bX (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq cv (aW t.xts.length t.mts.length) &&
  Nat.beq aC (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def ex (u:Bool) (R:List Nat) (T:Nat) (E:List (Nat × Nat × Nat)) (t:Tabs)
    (n0 n1 bX M N be cv aC:Nat) (PM QM:List Nat) (cuts:Index bS) (aM:Index gV):Prop :=
  bq T R E = true ∧ aQ u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  be = Nat.pow 2 t.xts.length ∧
  bX = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  cv = aW t.xts.length t.mts.length ∧
  aC = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  Index.flatten cuts = t.cuts ∧ aM = bz (t.kws.map bG)
theorem ah {u R T E t n0 n1 bX M N be cv aC PM QM cuts} (hB:bq T R E = true) (ht:aQ u R T t)
    (hf:Index.flatten cuts = t.cuts)
    (hc:g0 t n0 n1 bX M N be cv aC PM QM = true) :
    ex u R T E t n0 n1 bX M N be cv aC PM QM cuts (bz (t.kws.map bG)):=by
  simp only [g0,Bool.and_eq_true,beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,hM⟩,hN⟩,hpow⟩,hblk⟩,hrep⟩,hall⟩,hPM⟩,hQM⟩:=hc
  exact ⟨hB,ht,Nat.eq_of_beq_eq_true h0,Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM,Nat.eq_of_beq_eq_true hN,Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk,Nat.eq_of_beq_eq_true hrep,Nat.eq_of_beq_eq_true hall,
    hPM,hQM,hf,rfl⟩
theorem dK {u R T E t k au Wpart n0 n1 nl bX M N be cv aC PM QM cuts aM} {nx:Index (List Nat)}
    (hs:List Nat) (hC:ex u R T E t n0 n1 bX M N be cv aC PM QM cuts aM)
    (hI:cq u T k au) (hnl:nl = au.length) (hnx:(Index.flatten nx) = au)
    (h:cl u T k n0 n1 nl bX be cv aC PM QM cuts aM t.perms nx Wpart hs = true) :
    cq u T (k + 1) Wpart:=by
  obtain ⟨hB,ht,e0,e1,_eM,_eN,epow,eblk,erep,eall,ePM,eQM,ecuts,ekwms⟩:=hC
  subst e0 e1 epow eblk erep eall ePM eQM ekwms hnl
  exact dc hB ht ecuts hnx hI Wpart hs h
def jA (T:Nat) (x:Fin 6 → Bool):Bool:=T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def jo (T:Nat):Nat:=if T.testBit 0 then T ^^^ bC else T
def ap:List aI:=bh [0,1,2,3,4,5]
def ci (r:aU) (i:Fin 6):Bool:=bit r (ap.getD i.val zero)
theorem jv:List.ofFn (fun i:Fin 6=>ap.getD i.val zero) = ap:=rfl
theorem jr (r:aU):List.ofFn (ci r) = ap.map (bit r):=by rw [← jv,List.map_ofFn];rfl
theorem iE : ∀ p:Fin 64,PEqualNP.MetaComplexity.tableIndex (fun i:Fin 6=>(p:Nat).testBit i) = p:=by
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
theorem ep (r:aU) (i:Fin 6):ci r i = r.val.testBit i.val:=by
  match i with
  | ⟨0,_⟩=>exact (ay r (xN 0)).trans (ew 0 r)
  | ⟨1,_⟩=>exact (ay r (xN 1)).trans (ew 1 r)
  | ⟨2,_⟩=>exact (ay r (xN 2)).trans (ew 2 r)
  | ⟨3,_⟩=>exact (ay r (xN 3)).trans (ew 3 r)
  | ⟨4,_⟩=>exact (ay r (xN 4)).trans (ew 4 r)
  | ⟨5,_⟩=>exact (ay r (xN 5)).trans (ew 5 r)
theorem gT (r:aU):PEqualNP.MetaComplexity.tableIndex (ci r) = r.val:=by
  have he:ci r = fun i:Fin 6=>r.val.testBit i.val:=funext (ep r)
  rw [he];exact iE r
theorem fw (T:Nat) : ∀ r:aU,bit r (W T) = jA T (ci r):=by
  intro r;rw [ay];simp only [jA,gT]
theorem gC (C:Circuit) (h:PEqualNP.MetaComplexity.FanInTwo C) (i:Nat) (r:aU) :
    bit r ((bO C.gates ap).getD i zero) = (C.wires (List.ofFn (ci r))).getD i false:=by
  rw [← gY,eD _ _ _ (fun g hg=>(h g hg).1),jr];rfl
def gA (b0 b1 b2 b3 b4 b5:Bool):aU :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64,Nat.mod_lt _ (by decide)⟩
theorem eZ (b0 b1 b2 b3 b4 b5:Bool) (i:Fin 6) :
    ci (gA b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0,_⟩=>b0 | ⟨1,_⟩=>b1 | ⟨2,_⟩=>b2 | ⟨3,_⟩=>b3 | ⟨4,_⟩=>b4 | ⟨5,_⟩=>b5):=by
  rw [ep]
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
theorem fs (x:Fin 6 → Bool) :
    ci (gA (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x:=by
  funext i;rw [eZ]
  match i with
  | ⟨0,_⟩=>rfl | ⟨1,_⟩=>rfl | ⟨2,_⟩=>rfl | ⟨3,_⟩=>rfl | ⟨4,_⟩=>rfl | ⟨5,_⟩=>rfl
theorem fx {C:Circuit} {T:Nat} (h:PEqualNP.MetaComplexity.FanInTwo C)
    (heq:((bO C.gates ap).getD C.output zero == W T) = true) :
    ∀ x:Fin 6 → Bool,C.eval (List.ofFn x) = jA T x:=by
  have heq' : (bO C.gates ap).getD C.output zero = W T:=eq_of_beq heq
  intro x
  rw [← fs x]
  change (C.wires (List.ofFn (ci (gA (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← gC C h C.output (gA (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)),heq',fw]
theorem iB {T_raw:Nat} {E} (hB:bq (if T_raw.testBit 0 then T_raw ^^^ bC else T_raw) [0,1,2,3,4,5] E = true)
    (u:Bool) (C:Circuit) (legal:PEqualNP.MetaComplexity.FanInTwo C)
    (mono:u = false → ∀ g ∈ C.gates,aV g = false)
    (h0:T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x:Fin 6 → Bool,C.eval (List.ofFn x) = jA T_raw x) :
    ∃ k,k ≤ C.gates.countP (fun g => !aV g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ bC else T_raw)) k ap.toFinset:=by
  let Tp:=if T_raw.testBit 0 then T_raw ^^^ bC else T_raw
  have b:=bQ hB
  have goalEq:(bO C.gates ap).getD C.output zero = W T_raw:=by
    apply BitVec.eq_of_getLsbD_eq;intro j hj;let r:aU:=⟨j,hj⟩
    exact (gC C legal C.output r).trans ((computes (ci r)).trans (fw T_raw r).symm)
  have hnorm:cw u (W T_raw) = W Tp:=by
    cases hb0:T_raw.testBit 0
    · have ht:Tp = T_raw:=by simp only [Tp,hb0,Bool.false_eq_true,ite_false]
      have hbw:bit 0 (W T_raw) = false:=(ay 0 T_raw).trans hb0
      rw [ht,fR hbw]
    · have hu:u = true:=h0.resolve_left (by rw [hb0];exact (fun hh=>Bool.noConfusion hh))
      subst hu
      have ht:Tp = T_raw ^^^ bC:=by simp only [Tp,hb0,ite_true]
      have hbw:bit 0 (W T_raw) = true:=(ay 0 T_raw).trans hb0
      rw [ht];unfold cw;simp only [hbw,Bool.true_and,ite_true]
      apply aZ;intro r;rw [cr,ay,ay]
      have hfr:bC.testBit r.val = true:=by have:=r.isLt;revert r;decide +kernel
      rw [Nat.testBit_xor,hfr];cases T_raw.testBit r.val <;> rfl
  have out:=da (u:=u) (bO C.gates ap) C.output
  unfold cM at out
  rw [goalEq,hnorm] at out
  obtain ⟨k,S,hk,run,sub⟩:=iG (u:=u) C.gates ap legal mono b.2.2.2.2.2 (out.resolve_right (fun h=>h b.2.2.2.2.2))
  unfold ap at sub
  rw [gx b.2.2.2.1] at sub
  have eq:S = ap.toFinset:=by
    ext a;constructor
    · exact fun h=>List.mem_toFinset.mpr (sub a h)
    · intro ha;obtain ⟨r,s,hd,iso⟩:=b.2.2.2.2.1 a (List.mem_toFinset.mp ha);exact dk run ap a sub r s hd iso
  exact ⟨k,hk,eq ▸ run⟩
theorem g2 {u:Bool} {T L:Nat} {E} (hB:bq T [0,1,2,3,4,5] E = true) (low:gD u [0,1,2,3,4,5] T L) :
    ∀ k,k < L → ¬Live u (W T) k ap.toFinset:=by
  intro k small run
  have nd:ap.Nodup:=(bQ hB).2.2.1
  have steps:=fh run ap nd rfl
  obtain ⟨q,ab,built,hit,_⟩:=dx (bT (bQ hB).2.2.2.2.2) steps (ap.map ad) Reach.start (fun _ h=>Or.inl h)
  have c6:=low q ab built hit
  omega
theorem gI (g:Gate) (hg:g.op = GateOp.and ∨ g.op = GateOp.or) (a b:List Bool)
    (hle : ∀ i,a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i=>a.getD i false) = true →
    g.op.eval (g.inputs.map fun i=>b.getD i false) = true:=by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval,List.all_eq_true,List.mem_map,id_eq];rintro h1 _ ⟨i,hi,rfl⟩;exact hle i (h1 _ ⟨i,hi,rfl⟩)
  · simp only [GateOp.eval,List.any_eq_true,List.mem_map,id_eq];rintro ⟨_,⟨i,hi,rfl⟩,h1⟩;exact ⟨_,⟨i,hi,rfl⟩,hle i h1⟩
theorem bE (gs:List Gate) (hgs : ∀ g ∈ gs,g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b:List Bool) (dJ:a.length = b.length) (hle : ∀ i,a.getD i false = true → b.getD i false = true) :
    ∀ i,(gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) a).getD i false = true →
    (gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) b).getD i false = true:=by
  induction gs generalizing a b with
  | nil=>exact fun i hi=>hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,dJ]) ?_ i hi
    intro j hj
    by_cases hlt:j < a.length
    · have hltb:j < b.length:=dJ ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hltb,← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq:j = a.length:=by by_contra hne;rw [List.getD_eq_default _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega)] at hj;exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)] at hj
      rw [dJ,List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self,List.getElem_cons_zero] at hj ⊢
      exact gI g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma co (gs:List Gate)
    (legal : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs,aV g = false) :
    ∀ g ∈ gs,g.op = GateOp.and ∨ g.op = GateOp.or:=by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have:=hno g hg
    simp only [aV,h,Bool.true_eq_false] at this
private lemma dI (gs:List Gate) (h:gs.countP aV = 1) :
    ∃ pre g post,gs = pre ++ g :: post ∧ aV g = true ∧
      (∀ x ∈ pre,aV x = false) ∧ (∀ x ∈ post,aV x = false):=by
  induction gs with
  | nil=>simp only [List.countP_nil] at h;exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg:aV g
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
      have hz0:gs.countP aV = 0:=by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx:aV x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma cK (gs:List Gate) (a:List Bool) :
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
private lemma dY {wa wb:List Bool} {va vb:Bool} (dJ:wa.length = wb.length)
    (hle : ∀ i,wa.getD i false = true → wb.getD i false = true) (hveq:va = vb) :
    ∀ i,(wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true:=by
  intro i hi
  by_cases hlt:i < wa.length
  · have hltb:i < wb.length:=dJ ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hltb,← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq:i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)] at hi
      rw [dJ,List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self,List.getElem_cons_zero] at hi ⊢
      exact hveq ▸ hi
    · rw [List.getD_eq_default _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega)] at hi
      exact Bool.noConfusion hi
private lemma ch (g:Gate) (hg:g.op = GateOp.not) {wa wb:List Bool}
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
private lemma eA (gs:List Gate) :
    gs.countP aV + gs.countP (fun q => !aV q) = gs.length:=by
  induction gs with
  | nil=>exact rfl
  | cons g gs ih =>
    rw [List.countP_cons,List.countP_cons]
    cases aV g <;> simp only [Bool.false_eq_true,Bool.not_false,Bool.not_true,ite_true,ite_false,List.length_cons] <;> omega
def kB (T p0 p1 p2 p3:Nat):Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
theorem dw {T Tp V p0 p1 p2 p3:Nat} {E} (hTp:Nat.beq (jo T) Tp = true)
    (hnm:kB T p0 p1 p2 p3 = true)
    (hB:bq Tp [0,1,2,3,4,5] E = true)
    (hf:gD true [0,1,2,3,4,5] Tp (V - 2))
    {t:Nat} (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (jA T) t) (hlt:t < V):False:=by
  classical
  have hTpEq:(if T.testBit 0 then T ^^^ bC else T) = Tp:=Nat.eq_of_beq_eq_true hTp
  have hB' : bq (if T.testBit 0 then T ^^^ bC else T) [0,1,2,3,4,5] E = true:=hTpEq.symm ▸ hB
  simp only [kB,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0,hp1⟩,hp2⟩,hp3⟩,h01'⟩,h12'⟩,h23'⟩,ht0⟩,ht1⟩,ht2⟩,ht3⟩:=hnm
  have h01:p0 &&& p1 = p0:=Nat.eq_of_beq_eq_true h01'
  have h12:p1 &&& p2 = p1:=Nat.eq_of_beq_eq_true h12'
  have h23:p2 &&& p3 = p2:=Nat.eq_of_beq_eq_true h23'
  obtain ⟨C,legal,hs,correct⟩:=h
  change C.gates.length ≤ t at hs
  have twoNots:2 ≤ C.gates.countP aV:=by
    by_contra hlt2
    have hle1:C.gates.countP aV ≤ 1:=by omega
    let x:=fun p:Nat=>List.ofFn fun i:Fin 6=>p.testBit i
    have eval_bit : ∀ (p:Nat) (hp:p < 64),C.eval (x p) = T.testBit p:=by
      intro p hp
      rw [correct];unfold jA;have:=iE ⟨p,hp⟩;simp only at this;rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP aV) with h0 | hpos
    · have hno : ∀ g ∈ C.gates,aV g = false:=fun g hg=>Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw:(C.wires (x p1)).getD C.output false = true :=
        bE C.gates (co C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (cI p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0:C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
    · have h1:C.gates.countP aV = 1:=by omega
      obtain ⟨pre,g,post,eqg,hgnot,hpre,hpost⟩:=dI C.gates h1
      have lgpre : ∀ q ∈ pre,q.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq=>legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost : ∀ q ∈ post,q.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq=>legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop:g.op = GateOp.not:=by cases hgo:g.op <;> simp only [aV,hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
      let stepW:=fun (w:List Bool) (q:Gate)=>w ++ [q.op.eval (q.inputs.map fun j=>w.getD j false)]
      let preW:=fun p:Nat=>pre.foldl stepW (x p)
      let gval:=fun p:Nat=>g.op.eval (g.inputs.map fun j=>(preW p).getD j false)
      have wsplit : ∀ p:Nat,C.wires (x p) = post.foldl stepW (preW p ++ [gval p]):=by
        intro p;unfold Circuit.wires;rw [eqg,List.foldl_append,List.foldl_cons]
      have hpre01 : ∀ i,(preW p0).getD i false = true → (preW p1).getD i false = true :=
        bE pre (co pre lgpre hpre) (x p0) (x p1) rfl (cI p0 p1 h01)
      have hpre12 : ∀ i,(preW p1).getD i false = true → (preW p2).getD i false = true :=
        bE pre (co pre lgpre hpre) (x p1) (x p2) rfl (cI p1 p2 h12)
      have hpre23 : ∀ i,(preW p2).getD i false = true → (preW p3).getD i false = true :=
        bE pre (co pre lgpre hpre) (x p2) (x p3) rfl (cI p2 p3 h23)
      have l01:(preW p0).length = (preW p1).length:=by
        dsimp only [preW,stepW];rw [cK,cK];simp only [x,List.length_ofFn]
      have l23:(preW p2).length = (preW p3).length:=by
        dsimp only [preW,stepW];rw [cK,cK];simp only [x,List.length_ofFn]
      cases hv1:gval p1
      · have hv2:gval p2 = false:=by
          by_contra hv2t
          have h2t:gval p2 = true:=by cases hq:gval p2;exact absurd (by simp only [hq]) hv2t;rfl
          have:=ch g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this;exact Bool.noConfusion this
        have hv3:gval p3 = false:=by
          by_contra hv3t
          have h3t:gval p3 = true:=by cases hq:gval p3;exact absurd (by simp only [hq]) hv3t;rfl
          have:=ch g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this;exact Bool.noConfusion this
        have hstep23:=dY l23 hpre23 (hv2.trans hv3.symm)
        have hw:(C.wires (x p3)).getD C.output false = true:=by
          rw [wsplit p3]
          apply bE post (co post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append,List.length_cons,List.length_nil,l23]) hstep23 C.output
          rw [← wsplit p2];exact (eval_bit p2 hp2).trans ht2
        have hq0:C.eval (x p3) = false:=(eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
      · have hv0:gval p0 = true:=ch g hgop hpre01 hv1
        have hstep01:=dY l01 hpre01 (hv0.trans hv1.symm)
        have hw:(C.wires (x p1)).getD C.output false = true:=by
          rw [wsplit p1]
          apply bE post (co post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append,List.length_cons,List.length_nil,l01]) hstep01 C.output
          rw [← wsplit p0];exact (eval_bit p0 hp0).trans ht0
        have hq0:C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
  have hsum:=eA C.gates
  have lt:C.gates.countP (fun q => !aV q) < V - 2:=by omega
  obtain ⟨k,hk,run⟩:=iB hB' true C legal (fun h=>Bool.noConfusion h) (Or.inr rfl) correct
  exact g2 hB hf k (by omega) (hTpEq ▸ run)
def dT (base:Nat):Nat → Nat → List Nat
  | 0,_=>[]
  | n + 1,w=>Nat.mod w base :: dT base n (Nat.div w base)
def gK (base m8:Nat) (m9:List Nat):List Nat :=
  m9.flatMap (dT base m8)
def eG (m i:Nat):Nat:=Nat.mod (Nat.div m (Nat.pow 16 i)) 16
def cA (c r:Nat):Bool :=
  bif Nat.blt c 2 then Nat.beq c 1
  else e8 (xN (Nat.sub (Nat.div c 2) 1)) r ^^ e8 c 0
def eH (m r:Nat):Nat :=
  Nat.mod ((List.range 6).foldl (fun q i =>
    q + (if cA (eG m i) r then Nat.pow 2 i else 0)) 0) 64

def dA (R:List Nat) (T:Nat) (R' : List Nat) (G d:Nat)
    (vs:List Nat) (m:Nat) (fl:Bool):Bool :=
  vs.all R.contains &&
  R.all (fun i=>let c:=eG m i
    (Nat.blt c 2 || R'.contains (Nat.sub (Nat.div c 2) 1)) &&
    (List.range 64).all (fun r=>e8 (xN i) (eH m r) == cA c r)) &&
  (List.range 64).all (fun r=>let q:=eH m r;e8 d q && ((e8 T q ^^ fl) == e8 G r))
theorem aN {R T R' E' G d k vs m fl} (b:bq G R' E' = true) (lo:gD true R' G k)
    (h:dA R T R' G d vs m fl = true):cF true R T (d,k,vs,fl):=by
  have bp:=bQ b
  simp only [dA,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,
    List.contains_eq_mem,List.mem_range,decide_eq_true_eq,beq_iff_eq,fZ] at h
  obtain ⟨⟨hv,hm⟩,ht⟩:=h
  let f:aU → aU:=fun r=>⟨eH m r,Nat.mod_lt _ (by decide)⟩
  have hd (r:aU):bit (f r) (W d) = true:=(ay _ _).trans (ht r.val r.isLt).1
  have hs : ∀ a ∈ bh R,D true ((bh R').map ad) (ac f (ad a)):=by
    intro a ha
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    obtain ⟨hj,he⟩:=hm i hi
    let c:=eG m i
    change Nat.blt c 2 = true ∨ Nat.sub (Nat.div c 2) 1 ∈ R' at hj
    change ∀ r < 64,_ = cA c r at he
    cases hc:Nat.blt c 2 with
    | true =>
      refine Or.inr (Or.inl ⟨Nat.beq c 1,?_⟩)
      funext r
      change bit (f r) (W (xN i)) = Nat.beq c 1
      rw [ay]
      exact (he r.val r.isLt).trans (by simp only [cA,hc,Bool.cond_true])
    | false =>
      have hj' := hj.resolve_left (fun hbad=>by rw [hc] at hbad;cases hbad)
      let j:=Nat.sub (Nat.div c 2) 1
      have av:D true ((bh R').map ad) (ad (W (xN j))) :=
        Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj'))
      have e:ac f (ad (W (xN i))) = fun r=>bit r (W (xN j)) ^^ e8 c 0:=by
        funext r
        change bit (f r) (W (xN i)) = (bit r (W (xN j)) ^^ e8 c 0)
        rw [ay,ay]
        exact (he r.val r.isLt).trans (by simp only [cA,hc,Bool.cond_false,j,fZ])
      rw [e]
      cases hp:e8 c 0
      · simp only [Bool.xor_false]
        exact av
      · simp only [Bool.xor_true]
        exact bA rfl av
  have e:ac f (ad (W T)) = if fl then fb (ad (W G)) else ad (W G):=by
    funext r
    have hr:=(ht r.val r.isLt).2
    change bit (f r) (W T) = _
    rw [ay]
    cases fl
    · simp only [Bool.xor_false] at hr
      exact hr.trans (ay _ _).symm
    · simp only [Bool.xor_true] at hr
      change T.testBit (eH m r.val) = !(bit r (W G))
      rw [ay,← hr,Bool.not_not]
  refine ⟨⟨f,bh R',hd,hs,?_,?_⟩,hv⟩
  · rw [e]
    cases fl
    · exact bT bp.2.2.2.2.2
    · intro hc
      apply bT bp.2.2.2.2.2
      rw [← ck (ad (W G))]
      exact bP hc
  · rw [e]
    cases fl
    · exact lo
    · intro p ab hp ha
      change D true ab (fb (ad (W G))) at ha
      have hh:=bA rfl ha
      rw [ck] at hh
      exact lo p ab hp hh
def U (b n:Nat) (ws:List Nat):List Nat:=gK b n ws
def WX (len b n:Nat) (ws:List Nat):Index Nat :=
  bz ((U b n ws).take len)
def fC (w:Nat):Nat × Nat × Nat :=
  (Nat.mod w 4,Nat.mod (Nat.div w 4) 8,Nat.mod (Nat.div w 32) 8)
def JC (base:Nat):Nat → Nat → List (Nat × List (Nat × Nat × Nat))
  | 0,_=>[]
  | fuel + 1,w =>
    let head:=Nat.mod w base
    let count:=Nat.mod head 8
    let af:=Nat.div w base
    let gates:=(dT 256 count af).map fC
    (Nat.div head 8,gates) :: JC base fuel (Nat.div af (Nat.pow 256 count))
def d4 (dict:Index Nat) (c6:Nat):List Nat → List Nat → List (List Nat)
  | [],acc=>[acc.reverse]
  | x :: xs,acc =>
    if Nat.blt x c6 then d4 dict c6 xs ((c9 dict x).getD 0 :: acc)
    else
      let row:=acc.reverse
      row :: d4 dict c6 xs ((row.take (Nat.sub x c6)).reverse)
def F (dict:Index Nat) (c6:Nat) (ws:List Nat):List (List Nat) :=
  d4 dict c6 ws []
abbrev L:=cq true
abbrev I := @Index.branch (List Nat)
abbrev B := @Index.leaf (List Nat)
abbrev Z:=fA true
theorem A {T k d e} (hd:L T k d) (he:L T k e):L T k (d ++ e):=d5 hd he
theorem S {T R E t n0 n1 bX M N be cv aC PM QM cuts aM k lb nl} {nx:Index (List Nat)}
    (hc:ex true R T E t n0 n1 bX M N be cv aC PM QM cuts aM)
    (hp:L T k lb) (hn:nl = lb.length) (hx:Index.flatten nx = lb)
    (d:List (List Nat)) (hs:List Nat)
    (h:cl true T k n0 n1 nl bX be cv aC PM QM cuts aM t.perms nx d hs = true) :
    L T (k + 1) d :=
  dK hs hc hp hn hx h
abbrev bn:=BinaryTree (Option Nat)
abbrev V (value:Nat):bn := .node (some value) .nil .nil
abbrev J (left right:bn):bn := .node none left right
def dp:Nat → Nat → List Nat → List bn → bn
  | 0,_,_,t :: _=>t
  | 0,_,_,[] => .nil
  | fuel + 1,w,xs,ts =>
    let af:=Nat.div w 2
    if Nat.beq (Nat.mod w 2) 0 then
      match xs with
      | x :: more=>dp fuel af more (V x :: ts)
      | [] => .nil
    else
      match ts with
      | r :: l :: more=>dp fuel af xs (J l r :: more)
      | _ => .nil
def K (len shape b n:Nat) (ws:List Nat):bn :=
  dp len shape (U b n ws) []
def d1:bn → Nat → Nat × Nat
  | .nil,w=>(0,w)
  | .node (some v) _ _,w=>(v,w)
  | .node none l r,w =>
    if Nat.beq (Nat.mod w 2) 0 then d1 l (Nat.div w 2) else d1 r (Nat.div w 2)
def du (fa:bn) (escape b:Nat):Nat → Nat → List Nat
  | 0,_=>[]
  | fuel + 1,w =>
    if Nat.ble w 1 then [] else
      let (v,af):=d1 fa w
      if Nat.beq v escape then Nat.mod af b :: du fa escape b fuel (Nat.div af b)
      else v :: du fa escape b fuel af
def Y (fa:bn) (escape b:Nat) (ws:List Nat):List Nat :=
  ws.flatMap (du fa escape b 512)
abbrev O R T (ss:List al) := ∀ s ∈ ss,cF true R T s
theorem bY {R T}:O R T []:=fun _ h=>by cases h
theorem aP {R T s ss} (h:cF true R T s) (hs:O R T ss) :
    O R T (s :: ss):=by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact hs x hx
theorem jx {R T a b} (ha:O R T a) (hb:O R T b) :
    O R T (a ++ b):=by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact ha x hx
  · exact hb x hx
abbrev Bp T R E:=bq T R E = true
abbrev Lo R T k:=gD true R T k
abbrev Cf R T E (t:Tabs) q p n ct :=
  ex true R T E t q q (2 ^ n - 1) p n (2 ^ n) (aW n p) (2 ^ (p * n) - 1)
    (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) ct (Index.leaf [])
def aj (z:List al):Index (Nat × List (Nat × Nat × Nat)) → Index bS
  | .nil => .nil
  | .node (.inl xs) _ _=>Index.leaf (xs.map (aY true z))
  | .node (.inr k) l r=>Index.branch k (aj z l) (aj z r)
abbrev IC := @Index.branch (Nat × List (Nat × Nat × Nat))
abbrev BC := @Index.leaf (Nat × List (Nat × Nat × Nat))
theorem X (z b):Index.flatten (aj z b) = (Index.flatten b).map (aY true z):=by
  induction b with
  | nil=>rfl
  | node tag l r hl hr =>
    cases tag with
    | inl xs=>rfl
    | inr k=>simp only [aj,Index.branch,Index.flatten,hl,hr,List.map_append]
def Wd:Index Nat:=WX 103 18446744073709551616 32 [0x4444444444444444444400004444000033ccff0033ccff0033cc330033cc33003330fff03330fff03322ffaa3322ffaa33223322332233223300ff003300ff0032fa32fa32fa32fa3232fafa3232fafa30303030303030302222aaaa2222aaaa22222222222222220f0c0f0c0f0c0f0c0f0c0f000f0c0f000f0a0f0a0f0a0f0a0f000f000f000f000cae00aa0cae00aa0c0c0c0c0c0c0c0c0c0c00000c0c00000a0a0a0a0a0a0a0a00fc00f000fc00f000fa00fa00fa00fa00f000f000f000f000ee00ee00ee00ee00ee00aa00ee00aa00cc00cc00cc00cc00cc000000cc000000ae00aa00ae00aa00aa00aa00aa00aa00300030003000300000cccc0000cccc,0xdcdcdcdcdcdcdcdccfcc0f00cfcc0f00ccfcccfcccfcccfccccccccccccccccccccc0000cccc0000ccc0ccc0ccc0ccc0cc88cc88cc88cc88cc880000cc880000cc00cc00cc00cc00cc000000cc000000c8c8c8c8c8c8c8c8c0ccc0ccc0ccc0ccc0c4c0c4c0c4c0c4c0c0c0c0c0c0c0c0bbb0bbb0bbb0bbb0bbaaffaabbaaffaababababababababab0b0b0b0b0b0b0b0afaaafaaafaaafaaaf00af00af00af00aeaeaaaaaeaeaaaaaafaaafaaafaaafaaaaaaaaaaaaaaaaaaa00aa00aa00aa00a2a2a2a2a2a2a2a2a0a0a0a0a0a0a0a08a8a8a8a8a8a8a8a88cc88cc88cc88cc8888888888888888550055005500550050505050505050504f444f444f444f44,0xffa0ffa0ffa0ffa0ff50ff50ff50ff50ff44ff44ff44ff44ff44ff00ff44ff00ff30ff30ff30ff30ff0cff0cff0cff0cff0cff00ff0cff00ff00ff00ff00ff00fcfcf0f0fcfcf0f0fcf0fcf0fcf0fcf0fcf0f0f0fcf0f0f0fafafafafafafafafa32fa32fa32fa32f4f4f4f4f4f4f4f4f4f4f0f0f4f4f0f0f3a2ffaaf3a2ffaaf3a2f3a2f3a2f3a2f2f2f2f2f2f2f2f2f0fcf0fcf0fcf0fcf0faf0faf0faf0faf0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0f0c0f000f0c0f000f0aaf0aaf0aaf0aaf0a0f0a0f0a0f0a0f030f030f030f030eeeeeeeeeeeeeeeeeeeeaaaaeeeeaaaaeeaaeeaaeeaaeeaaeeaaaaaaeeaaaaaae0e0e0e0e0e0e0e0ddcc5500ddcc5500,0xffffffff00000000ffff0000ffff0000fff0fff0fff0fff0ffccffccffccffccffccff00ffccff00ffc0ffc0ffc0ffc0ffaaffaaffaaffaa]
def eI:=0x2828282828282828
def g5:List Nat:=[0,1,2]
def ll:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,1,5)]
theorem iK:Bp eI g5 ll:=by decide +kernel
def kE:List al:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iL:O g5 eI kE :=
  bY
def lk:=(BC [])
def ne:=aj kE lk
def ln:Tabs:=((Index.flatten lk).map (aY true kE),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lp:aQ true g5 eI ln :=
  aF (aq iL (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fI:Cf g5 eI ll ln 0 2 6 ne:=ah iK lp (X _ _) (by decide +kernel)
def nV:bn:=K 17 0x1d264 128 585 [0x294c4f3cb788c5f7]
def iM:=F Wd 103 ((U 128 73 [0x26479c98b]).take 5)
def nf:=(B iM)
def iN:=F Wd 103 (Y nV 119 128 [0x27abbc])
def ng:=(B iN)
def lq:=F Wd 103 ((U 128 73 [0x12de29]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lm:Lo g5 eI 4:=by
  have f1:=S fI (nx:=B []) (nl:=0) (Z eI 0) rfl rfl
  have q1:L eI 1 iM:=(f1 iM (U 2 512 []) (by decide +kernel))
  have e1:2 = iM.length:=by decide +kernel
  have f2:=S fI (nx:=nf) q1 e1 rfl
  have q2:L eI 2 iN:=(f2 iN (U 2 512 [0x2]) (by decide +kernel))
  have e2:2 = iN.length:=by decide +kernel
  have f3:=S fI (nx:=ng) q2 e2 rfl
  have q3:L eI 3 lq:=(f3 lq (U 4 256 [0x39]) (by decide +kernel))
  exact ak iK q3 (by decide +kernel)
def eQ:=0x6c6c6c6c6c6c6c6c
def ik:List Nat:=[0,1,2]
def l7:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem iR:Bp eQ ik l7:=by decide +kernel
def kR:List al:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iS:O ik eQ kR :=
  bY
def l6:=(BC [])
def nq:=aj kR l6
def l9:Tabs:=((Index.flatten l6).map (aY true kR),[],[[],[1,0,1]],[2,3,5,6],[0,1,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mc:aQ true ik eQ l9 :=
  aF (aq iS (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fJ:Cf ik eQ l7 l9 0 4 4 nq:=ah iR mc (X _ _) (by decide +kernel)
def nW:bn:=K 15 0x6c98 128 585 [0x79a33cb169bba9]
def iT:=F Wd 103 ((U 64 85 [0xf26]).take 2)
def nr:=(B iT)
def iU:=F Wd 103 (Y nW 119 128 [0x3ee65c1])
def ns:=(B iU)
def md:=F Wd 103 ((U 128 73 [0x12de29]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem l8:Lo ik eQ 4:=by
  have f1:=S fJ (nx:=B []) (nl:=0) (Z eQ 0) rfl rfl
  have q1:L eQ 1 iT:=(f1 iT (U 2 512 []) (by decide +kernel))
  have e1:1 = iT.length:=by decide +kernel
  have f2:=S fJ (nx:=nr) q1 e1 rfl
  have q2:L eQ 2 iU:=(f2 iU (U 2 512 [0x0]) (by decide +kernel))
  have e2:3 = iU.length:=by decide +kernel
  have f3:=S fJ (nx:=ns) q2 e2 rfl
  have q3:L eQ 3 md:=(f3 md (U 8 170 [0x30a1]) (by decide +kernel))
  exact ak iR q3 (by decide +kernel)
def fK:=0x4e4e4e4e4e4e4e4e
def iq:List Nat:=[0,1,2]
def mh:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem ip:Bp fK iq mh:=by decide +kernel
def kU:List al:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iW:O iq fK kU :=
  bY
def mg:=(BC [])
def nw:=aj kU mg
def mi:Tabs:=((Index.flatten mg).map (aY true kU),[],[],[1,2,3,6],[0,4,5,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mj:aQ true iq fK mi :=
  aF (aq iW (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kV:Cf iq fK mh mi 0 4 4 nw:=ah ip mj (X _ _) (by decide +kernel)
def mk:=F Wd 103 ((U 128 73 [0x12de29]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kT:Lo iq fK 3:=by
  have f2:=S kV (nx:=B []) (nl:=0) (Z fK 1) rfl rfl
  have q2:L fK 2 mk:=(f2 mk (U 2 512 []) (by decide +kernel))
  exact ak ip q2 (by decide +kernel)
def eR:=0x4a4a4a4a4a4a4a4a
def ir:List Nat:=[0,1,2]
def mm:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,1,5)]
theorem iX:Bp eR ir mm:=by decide +kernel
def kW:List al:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iY:O ir eR kW :=
  bY
def ml:=(BC [])
def ny:=aj kW ml
def mo:Tabs:=((Index.flatten ml).map (aY true kW),[],[[]],[1,3,6],[0,2,4,5,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mq:aQ true ir eR mo :=
  aF (aq iY (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fL:Cf ir eR mm mo 0 3 5 ny:=ah iX mq (X _ _) (by decide +kernel)
def nX:bn:=K 23 0x7c9868 128 585 [0x82f192f3e57bcbcfa22a9]
def iZ:=F Wd 103 ((U 128 73 [0x4b5f9e0a9]).take 5)
def nz:=(B iZ)
def i0:=F Wd 103 (Y nX 119 128 [0xa54dcc9bc8b])
def nA:=(B i0)
def mr:=F Wd 103 ((U 128 73 [0x12de29]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mn:Lo ir eR 4:=by
  have f1:=S fL (nx:=B []) (nl:=0) (Z eR 0) rfl rfl
  have q1:L eR 1 iZ:=(f1 iZ (U 2 512 []) (by decide +kernel))
  have e1:2 = iZ.length:=by decide +kernel
  have f2:=S fL (nx:=nz) q1 e1 rfl
  have q2:L eR 2 i0:=(f2 i0 (U 2 512 [0x1]) (by decide +kernel))
  have e2:4 = i0.length:=by decide +kernel
  have f3:=S fL (nx:=nA) q2 e2 rfl
  have q3:L eR 3 mr:=(f3 mr (U 4 256 [0x27]) (by decide +kernel))
  exact ak iX q3 (by decide +kernel)
def d8:=0x4ae04ae04ae04ae0
def gO:List Nat:=[0,1,2,3]
def mu:List (Nat × Nat × Nat):=[(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
theorem kX:Bp d8 gO mu:=by decide +kernel
def my:List al:=[(0x3333,4,[0,2,3],false),(0xcccc,4,[0,2,3],false),(0xf0f0,3,[0,1,3],false),(0xff00,4,[0,1,2],false)]
def kY:List al:=my
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem i3:O gO d8 kY :=
  (show O gO d8 my from aP (aN (m:=0x6402) iK lm (by decide +kernel)) (aP (aN (m:=0x6412) iR l8 (by decide +kernel)) (aP (aN (m:=0x6142) ip kT (by decide +kernel)) (aP (aN (m:=0x1642) iX mn (by decide +kernel)) (bY)))))
def mt:=(BC (JC 32 9 0x188100500804809421050020))
def nC:=aj kY mt
def mv:Tabs:=((Index.flatten mt).map (aY true kY),[],[[]],[5,6,7,9,11,14],[0,1,2,3,4,8,10,12,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mw:aQ true gO d8 mv :=
  aF (aq i3 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fM:Cf gO d8 mu mv 9 6 10 nC:=ah kX mw (X _ _) (by decide +kernel)
def nU:bn:=K 19 0x75298 128 585 [0x1e28eeb14a6439ec4b]
def nY:bn:=K 19 0x786c8 16 1024 [0x1390476528]
def i4:=F Wd 103 (Y nU 119 128 [0x271dc7b9c7b1])
def nD:=(B i4)
def i5:=F Wd 103 (Y nU 119 128 [0x13dbc8f6723d1])
def nE:=(B i5)
def mx:=F Wd 103 ((U 128 73 [0xb12de29]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nB:Lo gO d8 6:=by
  have f3:=S fM (nx:=B []) (nl:=0) (Z d8 2) rfl rfl
  have q3:L d8 3 i4:=(f3 i4 (U 8 170 [0x164]) (by decide +kernel))
  have e3:3 = i4.length:=by decide +kernel
  have f4:=S fM (nx:=nD) q3 e3 rfl
  have q4:L d8 4 i5:=(f4 i5 (U 16 128 [0x419a1141414286a039b830]) (by decide +kernel))
  have e4:3 = i5.length:=by decide +kernel
  have f5:=S fM (nx:=nE) q4 e4 rfl
  have q5:L d8 5 mx:=(f5 mx (Y nY 9 16 [0x200aaeaa805b25eb54d575]) (by decide +kernel))
  exact ak kX q5 (by decide +kernel)
def fN:=0xb8b8b8b8b8b8b8b8
def it:List Nat:=[0,1,2]
def mB:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4)]
theorem i6:Bp fN it mB:=by decide +kernel
def kZ:List al:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem i7:O it fN kZ :=
  bY
def mA:=(BC [])
def nF:=aj kZ mA
def mD:Tabs:=((Index.flatten mA).map (aY true kZ),[],[],[3,4,5,7],[0,1,2,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mE:aQ true it fN mD :=
  aF (aq i7 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem k0:Cf it fN mB mD 0 4 4 nF:=ah i6 mE (X _ _) (by decide +kernel)
def mF:=F Wd 103 ((U 128 73 [0x12de29]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mC:Lo it fN 3:=by
  have f2:=S k0 (nx:=B []) (nl:=0) (Z fN 1) rfl rfl
  have q2:L fN 2 mF:=(f2 mF (U 2 512 []) (by decide +kernel))
  exact ak i6 q2 (by decide +kernel)
def eS:=0xb810b810b810b810
def gP:List Nat:=[0,1,2,3]
def mH:List (Nat × Nat × Nat):=[(0,4,5),(1,4,6),(2,0,4),(3,3,11)]
theorem k3:Bp eS gP mH:=by decide +kernel
def mL:List al:=[(0xf0f0,3,[0,1,3],true),(0xff00,3,[0,1,2],false)]
def k4:List al:=mL
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem i8:O gP eS k4 :=
  (show O gP eS mL from aP (aN (m:=0x6142) ip kT (by decide +kernel)) (aP (aN (m:=0x1642) i6 mC (by decide +kernel)) (bY)))
def mG:=(BC (JC 16 2 0x8))
def nH:=aj k4 mG
def mI:Tabs:=((Index.flatten mG).map (aY true k4),[],[[]],[4,11,12,13,15],[0,1,2,3,5,6,7,8,9,10,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mJ:aQ true gP eS mI :=
  aF (aq i8 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iu:Cf gP eS mH mI 2 5 11 nH:=ah k3 mJ (X _ _) (by decide +kernel)
def nZ:bn:=K 15 0x7924 128 585 [0xef9d415b12de29]
def i9:=F Wd 103 (Y nZ 119 128 [0x4c5bd83])
def nI:=(B i9)
def mK:=F Wd 103 ((U 128 73 [0xb12de29]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nG:Lo gP eS 5:=by
  have f3:=S iu (nx:=B []) (nl:=0) (Z eS 2) rfl rfl
  have q3:L eS 3 i9:=(f3 i9 (U 2 512 []) (by decide +kernel))
  have e3:2 = i9.length:=by decide +kernel
  have f4:=S iu (nx:=nI) q3 e3 rfl
  have q4:L eS 4 mK:=(f4 mK (U 4 256 [0x93]) (by decide +kernel))
  exact ak k3 q4 (by decide +kernel)
def fO:=0xcacacacacacacaca
def iv:List Nat:=[0,1,2]
def mN:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,1,5)]
theorem gQ:Bp fO iv mN:=by decide +kernel
def k5:List al:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jd:O iv fO k5 :=
  bY
def mM:=(BC [])
def nJ:=aj k5 mM
def mO:Tabs:=((Index.flatten mM).map (aY true k5),[],[],[1,3,6,7],[0,2,4,5])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mP:aQ true iv fO mO :=
  aF (aq jd (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem k6:Cf iv fO mN mO 0 4 4 nJ:=ah gQ mP (X _ _) (by decide +kernel)
def mQ:=F Wd 103 ((U 128 73 [0x12de29]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jc:Lo iv fO 3:=by
  have f2:=S k6 (nx:=B []) (nl:=0) (Z fO 1) rfl rfl
  have q2:L fO 2 mQ:=(f2 mQ (U 2 512 []) (by decide +kernel))
  exact ak gQ q2 (by decide +kernel)
def eT:=0x3e3e3e3e3e3e3e3e
def iw:List Nat:=[0,1,2]
def mS:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem je:Bp eT iw mS:=by decide +kernel
def k7:List al:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jf:O iw eT k7 :=
  bY
def mR:=(BC [])
def nK:=aj k7 mR
def mU:Tabs:=((Index.flatten mR).map (aY true k7),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mV:aQ true iw eT mU :=
  aF (aq jf (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fP:Cf iw eT mS mU 0 5 3 nK:=ah je mV (X _ _) (by decide +kernel)
def n5:bn:=K 15 0x7914 128 585 [0x9d1548b792fbe7]
def jg:=F Wd 103 ((U 128 73 [0x273c]).take 2)
def nL:=(B jg)
def jh:=F Wd 103 (Y n5 119 128 [0xce893])
def nM:=(B jh)
def mW:=F Wd 103 ((U 128 73 [0x12de29]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mT:Lo iw eT 4:=by
  have f1:=S fP (nx:=B []) (nl:=0) (Z eT 0) rfl rfl
  have q1:L eT 1 jg:=(f1 jg (U 2 512 []) (by decide +kernel))
  have e1:1 = jg.length:=by decide +kernel
  have f2:=S fP (nx:=nL) q1 e1 rfl
  have q2:L eT 2 jh:=(f2 jh (U 2 512 [0x1]) (by decide +kernel))
  have e2:2 = jh.length:=by decide +kernel
  have f3:=S fP (nx:=nM) q2 e2 rfl
  have q3:L eT 3 mW:=(f3 mW (U 4 256 [0x39]) (by decide +kernel))
  exact ak je q3 (by decide +kernel)
def eU:=0x1e1e1e1e1e1e1e1e
def ix:List Nat:=[0,1,2]
def mY:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem k8:Bp eU ix mY:=by decide +kernel
def k9:List al:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ji:O ix eU k9 :=
  bY
def mX:=(BC [])
def nO:=aj k9 mX
def mZ:Tabs:=((Index.flatten mX).map (aY true k9),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem m5:aQ true ix eU mZ :=
  aF (aq ji (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fQ:Cf ix eU mY mZ 0 4 4 nO:=ah k8 m5 (X _ _) (by decide +kernel)
def n6:bn:=K 13 0x1b18 128 585 [0x12fb93cef14c5]
def jj:=F Wd 103 ((U 128 73 [0x25c5]).take 2)
def nP:=(B jj)
def jk:=F Wd 103 (Y n6 119 128 [0x70e23e5])
def nQ:=(B jk)
def m6:=F Wd 103 ((U 128 73 [0x12de29]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nN:Lo ix eU 4:=by
  have f1:=S fQ (nx:=B []) (nl:=0) (Z eU 0) rfl rfl
  have q1:L eU 1 jj:=(f1 jj (U 2 512 []) (by decide +kernel))
  have e1:1 = jj.length:=by decide +kernel
  have f2:=S fQ (nx:=nP) q1 e1 rfl
  have q2:L eU 2 jk:=(f2 jk (U 2 512 [0x0]) (by decide +kernel))
  have e2:3 = jk.length:=by decide +kernel
  have f3:=S fQ (nx:=nQ) q2 e2 rfl
  have q3:L eU 3 m6:=(f3 m6 (U 8 170 [0x30a1]) (by decide +kernel))
  exact ak k8 q3 (by decide +kernel)
def dg:=0x7a7a7a7a7a7a7a7a
def fk:List Nat:=[0,1,2]
def jC:List (Nat × Nat × Nat):=[(0,0,1),(1,5,7),(2,0,4)]
theorem gd:Bp dg fk jC:=by decide +kernel
def g6:List al:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem g7:O fk dg g6 :=
  bY
def jB:=(BC [])
def lr:=aj g6 jB
def jE:Tabs:=((Index.flatten jB).map (aY true g6),[],[[],[1,0,1]],[1,3,4,5,6],[0,2,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kF:aQ true fk dg jE :=
  aF (aq g7 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem eJ:Cf fk dg jC jE 0 5 3 lr:=ah gd kF (X _ _) (by decide +kernel)
def nh:bn:=K 15 0x7914 128 585 [0x789519396a7be7]
def ge:=F Wd 103 ((U 128 73 [0x25a5]).take 2)
def ls:=(B ge)
def gf:=F Wd 103 (Y nh 119 128 [0xb5863])
def lu:=(B gf)
def jF:=F Wd 103 ((U 128 73 [0x12de29]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jD:Lo fk dg 4:=by
  have f1:=S eJ (nx:=B []) (nl:=0) (Z dg 0) rfl rfl
  have q1:L dg 1 ge:=(f1 ge (U 2 512 []) (by decide +kernel))
  have e1:1 = ge.length:=by decide +kernel
  have f2:=S eJ (nx:=ls) q1 e1 rfl
  have q2:L dg 2 gf:=(f2 gf (U 2 512 [0x1]) (by decide +kernel))
  have e2:2 = gf.length:=by decide +kernel
  have f3:=S eJ (nx:=lu) q2 e2 rfl
  have q3:L dg 3 jF:=(f3 jF (U 4 256 [0xb1]) (by decide +kernel))
  exact ak gd q3 (by decide +kernel)
def cR:=0x7fa07fa07fa07fa
def ef:List Nat:=[0,1,2,3]
def jH:List (Nat × Nat × Nat):=[(0,0,1),(1,9,11),(2,0,4),(3,0,8)]
theorem g8:Bp cR ef jH:=by decide +kernel
def jK:List al:=[(0x3333,4,[0,2,3],false),(0xcccc,4,[0,2,3],false),(0xf0f,4,[0,1,3],false)]
def g9:List al:=jK
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem hA:O ef cR g9 :=
  (show O ef cR jK from aP (aN (m:=0x6402) je mT (by decide +kernel)) (aP (aN (m:=0x6412) k8 nN (by decide +kernel)) (aP (aN (m:=0x6042) gd jD (by decide +kernel)) (bY))))
def jG:=(BC (JC 32 6 0x1082ca842410c100))
def lw:=aj g9 jG
def jI:Tabs:=((Index.flatten jG).map (aY true g9),[],[[]],[1,3,4,5,6,7,8,9,10],[0,2,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kG:aQ true ef cR jI :=
  aF (aq hA (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem eK:Cf ef cR jH jI 6 9 7 lw:=ah g8 kG (X _ _) (by decide +kernel)
def nj:bn:=K 21 0x1d4b24 128 585 [0xa73f7c12e628440ac3c]
def ni:bn:=K 13 0x1ec0 8 1365 [0x1a3a50]
def gg:=F Wd 103 ((U 128 73 [0xb131e29]).take 4)
def lx:=(B gg)
def gh:=F Wd 103 (Y nj 119 128 [0x11d4f753a6ea78dd4e1])
def ly:=(B gh)
def jJ:=F Wd 103 ((U 128 73 [0xb12de29]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lv:Lo ef cR 6:=by
  have f3:=S eK (nx:=B []) (nl:=0) (Z cR 2) rfl rfl
  have q3:L cR 3 gg:=(f3 gg (U 8 170 [0x4]) (by decide +kernel))
  have e3:1 = gg.length:=by decide +kernel
  have f4:=S eK (nx:=lx) q3 e3 rfl
  have q4:L cR 4 gh:=(f4 gh (U 8 170 [0x21900d581]) (by decide +kernel))
  have e4:4 = gh.length:=by decide +kernel
  have f5:=S eK (nx:=ly) q4 e4 rfl
  have q5:L cR 5 jJ:=(f5 jJ (Y ni 6 16 [0x155600c7f6f9f8f55530]) (by decide +kernel))
  exact ak g8 q5 (by decide +kernel)
def cS:=0xeca0eca0eca0eca
def eg:List Nat:=[0,1,2,3]
def jM:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,1,5),(3,2,10)]
theorem hD:Bp cS eg jM:=by decide +kernel
def jP:List al:=[(0x5555,4,[1,2,3],false),(0xcccc,4,[0,2,3],false),(0xff,3,[0,1,2],false)]
def hF:List al:=jP
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem hG:O eg cS hF :=
  (show O eg cS jP from aP (aN (m:=0x6420) iK lm (by decide +kernel)) (aP (aN (m:=0x6412) je mT (by decide +kernel)) (aP (aN (m:=0x642) gQ jc (by decide +kernel)) (bY))))
def jL:=(BC (JC 32 4 0x8208520))
def lA:=aj hF jL
def jN:Tabs:=((Index.flatten jL).map (aY true hF),[],[[]],[1,3,6,7,9,10,11],[0,2,4,5,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kH:aQ true eg cS jN :=
  aF (aq hG (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem eL:Cf eg cS jM jN 4 7 9 lA:=ah hD kH (X _ _) (by decide +kernel)
def lB:bn:=K 21 0x1e8e44 128 585 [0x19fbe47951d2a10a6c4b]
def gi:=F Wd 103 (Y lB 119 128 [0x1875f869])
def lC:=(B gi)
def gj:=F Wd 103 (Y lB 119 128 [0x6e8fcf0cfc325])
def lD:=(B gj)
def jO:=F Wd 103 ((U 128 73 [0xb12de29]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lz:Lo eg cS 6:=by
  have f3:=S eL (nx:=B []) (nl:=0) (Z cS 2) rfl rfl
  have q3:L cS 3 gi:=(f3 gi (U 2 512 []) (by decide +kernel))
  have e3:2 = gi.length:=by decide +kernel
  have f4:=S eL (nx:=lC) q3 e3 rfl
  have q4:L cS 4 gj:=(f4 gj (U 8 170 [0x9505]) (by decide +kernel))
  have e4:3 = gj.length:=by decide +kernel
  have f5:=S eL (nx:=lD) q4 e4 rfl
  have q5:L cS 5 jO:=(f5 jO (U 8 170 [0x72b492492480000180000]) (by decide +kernel))
  exact ak hD q5 (by decide +kernel)
def dh:=0x3636363636363636
def fm:List Nat:=[0,1,2]
def jR:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem hH:Bp dh fm jR:=by decide +kernel
def hJ:List al:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem hK:O fm dh hJ :=
  bY
def jQ:=(BC [])
def lF:=aj hJ jQ
def jS:Tabs:=((Index.flatten jQ).map (aY true hJ),[],[[],[1,0,1]],[1,2,4,5],[0,3,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kI:aQ true fm dh jS :=
  aF (aq hK (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem eM:Cf fm dh jR jS 0 4 4 lF:=ah hH kI (X _ _) (by decide +kernel)
def nm:bn:=K 13 0x1b18 128 585 [0xf3b8bcf2d4d4]
def gk:=F Wd 103 ((U 128 73 [0x2a3c]).take 2)
def lG:=(B gk)
def gl:=F Wd 103 (Y nm 119 128 [0x4c9a3b5])
def lH:=(B gl)
def jT:=F Wd 103 ((U 128 73 [0x12de29]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lE:Lo fm dh 4:=by
  have f1:=S eM (nx:=B []) (nl:=0) (Z dh 0) rfl rfl
  have q1:L dh 1 gk:=(f1 gk (U 2 512 []) (by decide +kernel))
  have e1:1 = gk.length:=by decide +kernel
  have f2:=S eM (nx:=lG) q1 e1 rfl
  have q2:L dh 2 gl:=(f2 gl (U 2 512 [0x0]) (by decide +kernel))
  have e2:3 = gl.length:=by decide +kernel
  have f3:=S eM (nx:=lH) q2 e2 rfl
  have q3:L dh 3 jT:=(f3 jT (U 8 170 [0x30a1]) (by decide +kernel))
  exact ak hH q3 (by decide +kernel)
def dB:=0x36fa36fa36fa36fa
def eh:List Nat:=[0,1,2,3]
def jV:List (Nat × Nat × Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem hL:Bp dB eh jV:=by decide +kernel
def jY:List al:=[(0x5555,4,[1,2,3],false)]
def hO:List al:=jY
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem hR:O eh dB hO :=
  (show O eh dB jY from aP (aN (m:=0x6420) iR l8 (by decide +kernel)) (bY))
def jU:=(BC (JC 16 4 0x4314214010))
def lJ:=aj hO jU
def jW:Tabs:=((Index.flatten jU).map (aY true hO),[],[],[1,3,4,5,6,7,9,10,12,13],[0,2,8,11,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kJ:aQ true eh dB jW :=
  aF (aq hR (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iO:Cf eh dB jV jW 4 10 6 lJ:=ah hL kJ (X _ _) (by decide +kernel)
def jX:=F Wd 103 ((U 128 73 [0xb12de29]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lI:Lo eh dB 5:=by
  have f4:=S iO (nx:=B []) (nl:=0) (Z dB 3) rfl rfl
  have q4:L dB 4 jX:=(f4 jX (U 4 256 [0xe5400]) (by decide +kernel))
  exact ak hL q4 (by decide +kernel)
def di:=0x6e6e6e6e6e6e6e6e
def fn:List Nat:=[0,1,2]
def j0:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,3,7)]
theorem hS:Bp di fn j0:=by decide +kernel
def hU:List al:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem hV:O fn di hU :=
  bY
def jZ:=(BC [])
def lL:=aj hU jZ
def j1:Tabs:=((Index.flatten jZ).map (aY true hU),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kK:aQ true fn di j1 :=
  aF (aq hV (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem eN:Cf fn di j0 j1 0 5 3 lL:=ah hS kK (X _ _) (by decide +kernel)
def nn:bn:=K 15 0x7914 128 585 [0x969d30b78a7be7]
def gm:=F Wd 103 ((U 64 85 [0xf27]).take 2)
def lM:=(B gm)
def gn:=F Wd 103 (Y nn 119 128 [0xb5863])
def lN:=(B gn)
def j2:=F Wd 103 ((U 128 73 [0x12de29]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lK:Lo fn di 4:=by
  have f1:=S eN (nx:=B []) (nl:=0) (Z di 0) rfl rfl
  have q1:L di 1 gm:=(f1 gm (U 2 512 []) (by decide +kernel))
  have e1:1 = gm.length:=by decide +kernel
  have f2:=S eN (nx:=lM) q1 e1 rfl
  have q2:L di 2 gn:=(f2 gn (U 2 512 [0x1]) (by decide +kernel))
  have e2:2 = gn.length:=by decide +kernel
  have f3:=S eN (nx:=lN) q2 e2 rfl
  have q3:L di 3 j2:=(f3 j2 (U 4 256 [0xb1]) (by decide +kernel))
  exact ak hS q3 (by decide +kernel)
def dC:=0x6eaa6eaa6eaa6eaa
def ei:List Nat:=[0,1,2,3]
def j4:List (Nat × Nat × Nat):=[(0,0,1),(1,8,10),(2,11,15),(3,2,10)]
theorem hX:Bp dC ei j4:=by decide +kernel
def j7:List al:=[(0xcccc,4,[0,2,3],false)]
def hY:List al:=j7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem h6:O ei dC hY :=
  (show O ei dC j7 from aP (aN (m:=0x6412) gd jD (by decide +kernel)) (bY))
def j3:=(BC (JC 16 5 0x4714412212010))
def lP:=aj hY j3
def j5:Tabs:=((Index.flatten j3).map (aY true hY),[],[],[1,3,5,7,9,10,11,13,14],[0,2,4,6,8,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kL:aQ true ei dC j5 :=
  aF (aq h6 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iP:Cf ei dC j4 j5 5 9 7 lP:=ah hX kL (X _ _) (by decide +kernel)
def j6:=F Wd 103 ((U 128 73 [0xb12de29]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lO:Lo ei dC 5:=by
  have f4:=S iP (nx:=B []) (nl:=0) (Z dC 3) rfl rfl
  have q4:L dC 4 j6:=(f4 j6 (U 8 170 [0x118000011]) (by decide +kernel))
  exact ak hX q4 (by decide +kernel)
def dD:=0xfcaafcaafcaafcaa
def ej:List Nat:=[0,1,2,3]
def j9:List (Nat × Nat × Nat):=[(0,0,1),(1,8,10),(2,8,12),(3,1,9)]
theorem h7:Bp dD ej j9:=by decide +kernel
def kg:List al:=[(0x3333,3,[0,2,3],false)]
def h8:List al:=kg
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem h9:O ej dD h8 :=
  (show O ej dD kg from aP (aN (m:=0x6402) gQ jc (by decide +kernel)) (bY))
def j8:=(BC (JC 16 1 0x0))
def lR:=aj h8 j8
def kc:Tabs:=((Index.flatten j8).map (aY true h8),[],[],[1,3,5,7,10,11,12,13,14,15],[0,2,4,6,8,9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kM:aQ true ej dD kc :=
  aF (aq h9 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iQ:Cf ej dD j9 kc 1 10 6 lR:=ah h7 kM (X _ _) (by decide +kernel)
def kf:=F Wd 103 ((U 128 73 [0xb12de29]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lQ:Lo ej dD 4:=by
  have f3:=S iQ (nx:=B []) (nl:=0) (Z dD 2) rfl rfl
  have q3:L dD 3 kf:=(f3 kf (U 2 512 [0x0]) (by decide +kernel))
  exact ak h7 q3 (by decide +kernel)
def cB:=0x306e306e306e306e
def ek:List Nat:=[0,1,2,3]
def ki:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,3,7),(3,1,9)]
theorem ia:Bp cB ek ki:=by decide +kernel
def kl:List al:=[(0x5555,4,[1,2,3],false),(0xaaaa,3,[1,2,3],true),(0x3333,3,[0,2,3],false),(0xf0f0,4,[0,1,3],false),(0xff,4,[0,1,2],false)]
def ib:List al:=kl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ic:O ek cB ib :=
  (show O ek cB kl from aP (aN (m:=0x6420) iX mn (by decide +kernel)) (aP (aN (m:=0x6421) i6 mC (by decide +kernel)) (aP (aN (m:=0x6402) gQ jc (by decide +kernel)) (aP (aN (m:=0x6142) hH lE (by decide +kernel)) (aP (aN (m:=0x642) hS lK (by decide +kernel)) (bY))))))
def kh:=(BC (JC 64 12 0x448509947050214405059408c1218800))
def lT:=aj ib kh
def kj:Tabs:=((Index.flatten kh).map (aY true ib),[],[[]],[1,2,3,5,6,12,13],[0,4,7,8,9,10,11,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kN:aQ true ek cB kj :=
  aF (aq ic (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem dO:Cf ek cB ki kj 12 7 9 lT:=ah ia kN (X _ _) (by decide +kernel)
def kO:bn:=K 75 0x7f443f264e4c7262a68 128 585 [0x22f7bfaf195cf2ef5d951a0bf7ae57212440381c36cf99101414753a196a79834d8]
def np:bn:=K 25 0x1ca6e48 16 1024 [0xc136524a987b0]
def go:=F Wd 103 (Y kO 119 128 [0x2368abab8d1f8b9c1755])
def lU:=(B go)
def gp:=F Wd 103 (Y kO 119 128 [0x37be023bd20118a433d21ee90d74873ba378c87fe18808f76cbd0f447a6abd0f46f190ffcc472d4f7bcd35af462d7349e55c7a735c727e571e8623c7a571e94d,0xd0543173d0f0ebd0f42e35ffd7df5fea32])
def lV:=(B gp)
def gq:=F Wd 103 (Y kO 119 128 [0x343cf7bf4321ffd11e865c7a5b5c7a5ab8f49ee3d255c7a72b8f25])
def lW:=(B gq)
def kk:=F Wd 103 ((U 128 73 [0xb12de29]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lS:Lo ek cB 7:=by
  have f3:=S dO (nx:=B []) (nl:=0) (Z cB 2) rfl rfl
  have q3:L cB 3 go:=(f3 go (U 16 128 [0x9]) (by decide +kernel))
  have e3:4 = go.length:=by decide +kernel
  have f4:=S dO (nx:=lU) q3 e3 rfl
  have q4:L cB 4 gp:=(f4 gp (U 16 128 [0x77666dc366660361fbf0303e2bb67787873607624343c161e2402b99869666130b]) (by decide +kernel))
  have e4:35 = gp.length:=by decide +kernel
  have f5:=S dO (nx:=lV) q4 e4 rfl
  have q5:L cB 5 gq:=(f5 gq (Y np 12 64 [0x1aed3d80d7fd329c4a14768edbed7bb6b40a8fc7f5bed84debfeba53abd99e7ef0ec5a6d9a3f37b662677b8968d8b3f8b6c61fb0b65a34da6db66f69a3bb00000,0x332e65b3edb3b6dafe66be2f27f19f4be6f276d8b6b777d28d86bae8fd8bccb1ed16300292528d0f5dda0eaf7381694a0610bbc76cc6aef0ec77af8b9e942860,0x1012f366ef6f]) (by decide +kernel))
  have e5:11 = gq.length:=by decide +kernel
  have f6:=S dO (nx:=lW) q5 e5 rfl
  have q6:L cB 6 kk:=(f6 kk (U 32 102 [0x4e1042da85e21482c05a808804080260]) (by decide +kernel))
  exact ak ia q6 (by decide +kernel)
def cd:=0x306efcaa306efcaa
def dZ:List Nat:=[0,1,2,3,4]
def kn:List (Nat × Nat × Nat):=[(0,0,1),(1,8,10),(2,8,12),(3,1,9),(4,2,18)]
theorem ie:Bp cd dZ kn:=by decide +kernel
def ks:List al:=[(0x55555555,6,[1,2,3,4],false),(0xaaaaaaaa,5,[1,2,3,4],true),(0x3333,3,[0,2,3],false),(0xcccccccc,6,[0,2,3,4],false),(0xf0f0f0f,6,[0,1,3,4],false),(0xf0f0f0f0,5,[0,1,3,4],false),(0xff00ff,5,[0,1,2,4],false),(0x55005500,3,[1,2,4],false)]
def kt:List al:=[(0xffff,4,[0,1,2,3],false),(0xffff0000,7,[0,1,2,3],false)]
def ig:List al:=(ks ++ kt)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ii:O dZ cd ig :=
  (jx (show O dZ cd ks from aP (aN (m:=0x86420) kX nB (by decide +kernel)) (aP (aN (m:=0x86421) k3 nG (by decide +kernel)) (aP (aN (m:=0x6402) gQ jc (by decide +kernel)) (aP (aN (m:=0x86412) g8 lv (by decide +kernel)) (aP (aN (m:=0x86042) hD lz (by decide +kernel)) (aP (aN (m:=0x86142) hL lI (by decide +kernel)) (aP (aN (m:=0x80642) hX lO (by decide +kernel)) (aP (aN (m:=0x61420) ip kT (by decide +kernel)) (bY))))))))) (show O dZ cd kt from aP (aN (m:=0x8642) h7 lQ (by decide +kernel)) (aP (aN (m:=0x18642) ia lS (by decide +kernel)) (bY))))
def km:=(IC 112 (IC 48 (IC 16 (BC (JC 128 16 0x47928d25164a2496392c1250e4a149419247248a490c92093218a4b0c9)) (IC 16 (BC (JC 128 16 0x8923944205408404684c006b92d525a64b4496792cd25964b249)) (BC (JC 128 16 0x21328e2609ae510451314472984791ca8d23951e412a198a541b2ca8d2194820508c9119)))) (IC 32 (IC 16 (BC (JC 128 16 0x6012c885800b231645314c92a099251021844194e22c82544904a8b23944006208e540a24a)) (BC (JC 128 16 0x220282a62186520b22a814434828504cc7a0ca8d41951e852a258a547a1ca424302d529180c0))) (IC 16 (BC (JC 128 16 0x8741348ec009811c146a04a4541350ec32a059e520b22260400480c00a348254230ca8c2394800605925301102)) (BC (JC 128 16 0x6146948cc329158652230ca4262c2d7298dae520a39a44028e05ad86534b0ca6369948a059109945b0ca))))) (IC 64 (IC 32 (IC 16 (BC (JC 128 16 0x416b3516c8c91180120b39a6761948405899a530b34a6661950cc32a1586532b0ca646194c48d29910513220aa)) (BC (JC 128 16 0x45629488c529a1865203141665482848985a654530ca896194d4c32989a6520323284413484c8891d04d20a29a))) (IC 16 (BC (JC 128 16 0x8b629510c5291508d33b14a6742348c8489998a532b14a6462950ec52a118a532212264425444c009198a52129)) (BC (JC 128 16 0x6b6394d2c729010a2a19a4352c886a90d0c331ca8e209518412a059a521996a6294d6c529a58a542a002)))) (IC 32 (IC 16 (BC (JC 128 16 0x6b32c888891191144b24a453288860511123b2228f469516cb2a3516522a18d46951e892a19aa52319)) (BC (JC 128 16 0x816834ce66259cd40b39a8146950ad52994cb1998563350ac00a158a540b222613314cd29190b3b24a))) (IC 16 (BC (JC 128 16 0x856b9502d72a051cd46234a876994d46605a8d43b49a84693510cb29a4cb419696834cac9299996542b41a)) (BC (JC 128 8 0x866b951c892a3112544b34a8469951a89291ccc722ca))))))
def lY:=aj ig km
def ko:Tabs:=((Index.flatten km).map (aY true ig),[],[[]],[1,3,5,7,10,11,12,13,14,17,18,19,21,22,28,29],[0,2,4,6,8,9,16,20,23,24,25,26,27,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kP:aQ true dZ cd ko :=
  aF (aq ii (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cJ:Cf dZ cd kn ko 232 16 15 lY:=ah ie kP (X _ _) (by decide +kernel)
def ij:bn:=K 129 0x1fcf264e4c7899127da26a726256a9964 128 585 [0x6b72f98a03a70d972c5070a0c0c0305a6abd69f11b331eef3e5b12f202317366ad389bc98e7c89018242bad181e29ee34259ab52422a746840]
def kQ:bn:=K 465 0x1ff1187fc99393279327264f9327264f264e4c9f899393279327263e4c9c92ca9b1b2723ea913c93f264e4c9e4c9c93c931ed1a6a35c989d989b0 256 512 [0x8368e17a52290e213ee8e5e4e2e0dfdbd7d3d2d1cdcac5c4c2c0b8b5afaeadaaa7a6a5a3a29f9e9c9b9896958d8c88868584827f7c7975746963554b47464544423a393835343331302d2423d9d6d4d0cfccc8c7b2b1ab9a978e877e7877726e6c6b615c532a262509b9b49d93928a81735a591a1614bab61290672e0a08e61d4f1e6417c1bea094716f2b0cbc2c4003dcda150b1c193c36066a07604ed8cbc9c6c3bfbdb7b3aca8a1998f8b807d7b76706d5e564837322827e7b05d412220a454502f5b4a4d116566015162130de3d5bb3d10cea9910f050489493b1bde1f57dd5f02003f58434c18]
def gr:=F Wd 103 ((U 128 73 [0x9721db9]).take 4)
def lZ:=(B gr)
def gt:=F Wd 103 (Y ij 119 128 [0x627c5ec641bf7b178d7ee8b47aa5dfbbeed7bc73f6563d6cf58eda27c3359177e1f74c767ee970fd0b2f5a31ae98f8fdd2e1aac766deb228251531f4563e991f,0x12a5e6ac009c45047b2a5c3599412be22efee9793ad7e7bd6d2cf5ab696])
def l0:=(B gt)
def eO:=F Wd 103 (Y ij 119 128 [0x13231fd118f01f654bd6c78a9ba9cf78aa5e20552f15ea1654c726ba63c53f74c738ccad18d74c7827eca98f217f1edaffade63d1d303552f42a98e4d54c790de,0x1aa5dfd6dfeb7ffb80dd4e7bd6ad8c4fa3a63bf17f18f102ce9916fdd31e15fb2a63d531e1df674c897ee98f02fdec7ac7866b2b71531e8cac8fab1e29ac8c7a,0xd163a985847b32a606b3f88ca2a5dfd9531dc616654c8fba6387ee98fefba63abc2cee02e3a5e655af3a842ea80bbe2fe5e3d10a6edacb5d4802ea7df8f54b86,0x12])
def eP:=F Wd 103 (Y ij 119 128 [0x132a5e68c8a097f15df1ed8adc55bcc7])
def kp:=(eO ++ eP)
def l3:=(I 64 (B eO) (B eP))
def gu:=F Wd 103 (Y ij 119 128 [0x4e32a651d914d6646519187531e28e991cc1f6654ca32a61d4bc51d322050ba63c1359d3231acca9947707f3b3703211ae98f12167f532a98f474ca1474c46de,0x4ed614caf8f6c78affadffee037539f1e8e981a8e98fe8ee030ea5eb5531d3e8e98d70a3a634c22ce990930b3f8c3a98f102cfea64735d31e0f6174c78af5995,0x9fc471fc54d19516a3a61e12ca98f6654c7f674cf7d9daf38ed2c0e3f8ae3bb87f])
def l4:=(B gu)
def gw:=F Wd 103 (Y ij 119 128 [0x132a659fdfccadc7701954c7a3a6568b3a6440b3a647359d3203ece99142ce9908d674cde])
def l5:=(B gw)
def kq:=F Wd 103 ((U 128 73 [0x65b12de29]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lX:Lo dZ cd 9:=by
  have f3:=S cJ (nx:=B []) (nl:=0) (Z cd 2) rfl rfl
  have q3:L cd 3 gr:=(f3 gr (U 128 73 [0x4c]) (by decide +kernel))
  have e3:1 = gr.length:=by decide +kernel
  have f4:=S cJ (nx:=lZ) q3 e3 rfl
  have q4:L cd 4 gt:=(f4 gt (U 256 64 [0x4c4c4c4c4ce84c4c5be84e4c4c3c7e7d4ce83b9d8b8b8b]) (by decide +kernel))
  have e4:28 = gt.length:=by decide +kernel
  have f5:=S cJ (nx:=l0) q4 e4 rfl
  have q5:L cd 5 kp:=(A (f5 eO (Y kQ 232 512 [0x3422aee04f8537517dbb9f1f6bb3b9f36e2acfbd9aee6b5eec77ac29d6e2347bd8a5d931badd8f23bac4623bacb75a62bf6d987838382759d70f716f4f072a5b,0x154704687fbc5c8d0ff7fbfcd1e1d9b3017ebb2642d643c5c9f3fdcf23c3ac1336468208d1a3470cd181b9052351910823fdef788f2305fae257b6188fc177be6,0x57ee8f777b38d641ae9d589df1dfe22b79bbc9eedfe3e6c562b75bbd1ff11085e1f08cc0c1374d3bb42a240c238641040cd17488743fbc92304dd34f869182,0x1dfb128d462cd50d1e83063528ec7803e6a842a53308733128c9e6efb7287dbe1d71294a5a5309dce513f1de4efa71fbefb7cb94a56fb294b46db10a85d1b03b,0x5faee7634e230c529418842114a5294a21085f5eaefc7fbb6c18b6d830652f5bfa2eb6b161e38e360759b0dfddb02bcd56fed7deb02b9fbbb6fb77d38ac47f74,0xc01c0817f3f89ccccc61e2efe77b3e06b93a3359041098b44974bad76119d595deef6fabeaf62630f6f0985e1a66cd9b130a8a6626dfd7c66dbe2f8bb5f04ee,0x3e8fa34e8d1a3ff8ff8dde8ffbddf1bb76c45b75beadbad589]) (by decide +kernel)) (f5 eP (U 512 56 [0x27136064e451385c8a4519cd4430c19c3067754045cff272287a3d2619498582d93100fe2d960b65b2d9c4e0643213093002d8f0b6f42c1ec003c26000da4c,0x4e]) (by decide +kernel)))
  have e5:70 = kp.length:=by decide +kernel
  have f6:=S cJ (nx:=l3) q5 e5 rfl
  have q6:L cd 6 gu:=(f6 gu (Y kQ 232 512 [0x75ad6b58b514aa53a9e94bd7af5ea295b6d4a7f17e71698af8b6a187a7a7a7a61a6196f2de62bd7af5efe63b6d9883daf518bc5a84b6fb9bbfbfbfbffbbbf7bb,0x5433de2e9ef16a14282c5dcebf16bdd6ef5bd6589ecb63d8505162c58a2377388d7af5ebcabd7ba9d7af5ebcae8776b9446e9776388f6db626b5ad6b5ad6b5a,0xb86fcaefcf97fcb9b94bcca527ecd90966c2d1cbb04bb978927d35bfe5f8ebb5bf63ef3d1ae25fab896f6f4b2e5ba1ddef5d7a78847d555ed45d631a2c76d8b1,0xf2b7f2b95ca3cf11fbf7ba5de8e51459c54c22190c4433f5a1623cf8169428145e4fe5e2ee170b5ae150e114694146ceda5599de9dd57f6b5fb05a9da893bdb6,0x2f87d38e3b5b9835a023cf3cf3deaff5f2ff4f3f788f3deceea7c17d3be1f04fc13f07ee0bddf04a210842a6ad4fa6fa6fde758847595b7b3b0db9f9688fe57d,0x4afb7f0f84ab3ee89feb57fa89fc57a289b8b5a1623ef816a17ccc1adce12edd33364f8927def30d86fa761ca5297b4d909a6e5aed692f93e49d464a6fd9f09,0x1f3ffde2e2e2e2e963a824993e256b5ac9b364ee73dcb2fb727d66cd9b30b8bbf1c71de38e859cff3916a099200742fc071e788f7f288f7f7f7f11f8f194afd7,0xca44d34d34d34d34bf9e919e4649ba69a6938e3a9a4e38e38ea69a69f1c71d98c1999c71cd38eb366cd9b366cd9b3649f7bdef59b366cbf5ecbfe16ff7e3bfc9,0xd349c71d4d34d3017a46346346791926e9a69a777bde38ef2492ff71830938ea69a69f79bef78927de249f7a98038c2467a92129ddebbb00380b8bbc16db217,0x3ccc6dfdfa36dcb9d635ac68b88bbe0f3f188cb8b07cf67b89ee9158cc1e94a1ebd5c3d2de94b9b314b514f108fa66cd9aba94cd5c5d68b8903e0baa69a69a69,0x34ac65ee5d70bdf33cf8c6db8aa479ee7a56edecdee14ed8b6201af6e1e70282a865853d095ecf4274eeb58d417a3f023e86b5a1bdc451f04262bf6870b76e6d,0xa0f234a722ffdf2f92a8ec8ec87876d645ac8b228778a83b9ec46231188bfbfbfa37f88d29110172ebbfec9438bfd90e3dcdf7da0d0ac68685fbf6dfdfd634,0x967111636e2296712d2aa55514b9852e628f321cf99f7321af9852ca252ca276eafa76ca586396f6aab314f3ca28d388a7cb9659652971a2ea4ce5c6b914163b,0x3257fa3341a042431172197d910d2843988df9dd5ccf3e522d3f213f3f91fb1b3fc5569569ebc5df873c15dad7f99834aa32a8ca52c41cb528fec3dd479ab5,0x50d9fad6b0f07c14f160fdc61aef77dc7154455358a4522b584fbd61cee3ac6b5ace572693449e4c37d186958c349a9493666b77f7512868f4183188638e6eb7,0x758d4b52d6358d09e6e229e216fbc61ee4aa53529a9a9a823ef1a6bc4f251e23cfa6a6763ca1f1ac68f13c70f27c17502d061cf541aa09e83047c62f4c99d60f,0xc55cfcc26cd4aea57504c26883944cf971317316f618e5bdaeaec6b1a76bca5f5b3f9f023f07e0f7dbc61eb2acab117c4a457c3ca0cf8c5e90983b8d6b5ad68,0xe7f5fd7f5f6211ccd6ebaad844221108b41a1e7c9f558b188f3cfa8d51ab12710c31463c61868438857a78aeddc6b1a853bb9e56f2a78c3decb813c0dc4788f,0x1264c993a18160f160a185df8b78b50cb012c48d2848b691cf99f0915f988dd761b5ebff6f6b0ecbdf6e0bb0d85adb0d857f634a76398e22b088aeab77bfacab,0xbf23ce479c8c6918d2358b162c58b162ccf3cf358b162c30ac30984c26130a9a9a9ac58b1629a9a9b54d4d4d4d4d4d629a9a9f038d96024ba87cf709c61c081,0xecd9b3def6cd9b3647df6263e98fa67933db366cd9ed8e27bde6fbc71cd4c4c683060c183060c18d2b186060c183071b7063031861818c30c303060c1befc8df,0xca52948de5294a45949f4f294a5077c6244e577bca5cbc37a3ca1f864210fcfdad7e3c91c848646e43293652f3221210846b93a20135f8927d68b766cd9b366c,0x7fedffb7ffe7fe777fff7ffd5ab56ad5ab56acf836f8375ab56ad2d8fc929036d68375ab56ad2ad294ab4a5291fca52d6da80bc01f4624efa1fae5d12b7953e8,0x40f8081f132109edd805b0264c993f2dd969bb24b89f124fbdef13953c899495c0f902f8103bb76eddbb76edc8b45a2f76eddba9f7bde45fbdeddbb76e93bee,0x93264c985050505780b783c4c99326497789f7bdef13264c9cadc9812409218d0c3192381]) (by decide +kernel))
  have e6:52 = gu.length:=by decide +kernel
  have f7:=S cJ (nx:=l4) q6 e6 rfl
  have q7:L cd 7 gw:=(f7 gw (Y kQ 232 512 [0x6fddcf7f5bfadfcb974974972e5d756bcd1e7f7376bf34753f50bf6fd6f90bfdb6db6db6db67d43add46db6db3a9f65ee875efaf74baf51b6db6c40000000000,0x1d3e69d74eba7bf7d37d37efdefe79e7107cf3ce9ab521f2a1a6dcdb9869cb972e5cb972e5bfa3f3a3972e5cbacbad6b5abf5ad6b5972e5cb7dd0f7eef7f37fa3,0x38e98f1e32af9cbb9f206f9d5feaff9e60199cdce2aedcf303b7efdfbf7efdfbf3e739ce6fdfbf7ef79befaefad6b5ad6b5af2bbf7efdef2774be9bd5de8fa7c,0x78d6adad89be6d6f1ab9e8022aa18f1e3c78f1e3c78f1f39ccf9ce63c78f1bddf1bfbefefbfe7c7fe731e3c78df7df39f2efbe1df3b871dc38e7b39cfe763c74,0x10e329adcdbc65409db5a1ad0b5a42341cb972e5cb972e5eced5bfddab72e5cb9ab9ad6b5ad6b572e5cb9000680000000054001cb9a39a3972e5f6b5b1176b5bc,0x13f83b9fd4fea7ed7c1f03f8c3bed7c0fce9d3a74e9d3a75f7d950177d9474e9d3b0073b42fd0bf42f27a1651d3a74e8003400000000000e9da1da1d3a760b0,0x3a85beabaae9fcfa853eaaaaaaaaaaaa9f95bf2baaaaaaaa0cf556aad5fad6b5ad6b5aaaa554aaaab356bce3f2bcdf8a3e6fbfc95cb7eb555554fbe7efbe7f2b,0x5060ef5416b6a830476a0f107864c9932000d00e21b0e00000000003ddcf87b9f5ad6b067ad5e6f5ad6afd7763c39e0ae7bc5e18e7d294803ba9f517786be8f,0x5b59421db2f327e4f479788421084211a741a00000001e000680034002400064c993264cd0cd0c9932d6bc1dad6bed3264c99e739c0816064c99330b73282ee7,0x1e0c372eddbb75b98166e605a02efbadcb46de34f127f25b85b859fee5862c4250942108421081b0108423e9db9b79e6b78de79f0effa24fe7c421090d72564d,0xf9f2effa36f1a7f1084245dc926ca2cf277bc9f93d5e5ebb76976976eddbb76edde557cbb76eddcf1f33e739ce72eddbb761ef76a3679d4684be637919f186,0x908421084206c042108fc77dbf9b197]) (by decide +kernel))
  have e7:12 = gw.length:=by decide +kernel
  have f8:=S cJ (nx:=l5) q7 e7 rfl
  have q8:L cd 8 kq:=(f8 kq (U 256 64 [0x202020202020202eb1bf21b02020202ef0219e919ee19ea191b02020202ede818f3f1181b18f018ec181918]) (by decide +kernel))
  exact ak ie q8 (by decide +kernel)
def dj:=0x30302e6efcfcaaaa
def el:List Nat:=[0,1,2,3,4,5]
def kv:List (Nat × Nat × Nat):=[(0,0,1),(1,16,18),(2,16,20),(3,38,46),(4,1,17),(5,2,34)]
theorem il:Bp dj el kv:=by decide +kernel
def kA:List al:=[(0xff00ff00ff00ff,9,[0,1,2,4,5],false)]
def im:List al:=kA
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem io:O el dj im :=
  (show O el dj kA from aP (aN (m:=0xa80642) ie lX (by decide +kernel)) (bY))
def ku:=(IC 16 (BC (JC 16 16 0x8016316014214012312212112018618416216110431411)) (IC 16 (BC (JC 16 16 0x6a1691681871851671661651641471461451441831821811)) (BC (JC 16 9 0x8f18e18d18c18b18a18918816b1))))
def mf:=aj im ku
def kx:Tabs:=((Index.flatten ku).map (aY true im),[],[],[1,7,9,15,18,19,20,22,26,27,28,34,38,42,52,60],[0,2,4,6,10,12,14,16,17,24,25,36,39,46,47,54])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kS:aQ true el dj kx :=
  aF (aq io (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iV:Cf el dj kv kx 41 16 16 mf:=ah il kS (X _ _) (by decide +kernel)
def nu:bn:=K 13 0x1c98 128 585 [0x19b2d896f14f7]
def nt:bn:=K 83 0x6f264e4c9f264e4c9e264 64 682 [0xa89e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c1029]
def ky:=F Wd 103 (Y nu 119 128 [0x7ba72])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem me:Lo el dj 10:=by
  have f9:=S iV (nx:=B []) (nl:=0) (Z dj 8) rfl rfl
  have q9:L dj 9 ky:=(f9 ky (Y nt 41 64 [0x1f5db4dffffffd55945e59a49fffc58c4694841f9efffb8ed96986e9aa884c60afff42328412882f1c]) (by decide +kernel))
  exact ak il q9 (by decide +kernel)

def raw:Nat:=3472326366928349866
def wit:Circuit:=⟨[⟨.or,[4,2]⟩,⟨.and,[5,1]⟩,⟨.or,[4,0]⟩,⟨.or,[8,3]⟩,⟨.and,[9,7]⟩,⟨.or,[2,1]⟩,⟨.not,[10]⟩,⟨.not,[6]⟩,⟨.and,[12,11]⟩,⟨.or,[14,13]⟩,⟨.or,[8,7]⟩,⟨.and,[16,15]⟩],17⟩
theorem legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (jA raw) 12 :=
  ⟨wit,legal,by decide,fx legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (jA raw) t):12 ≤ t:=by
  by_contra! hlt
  exact dw (T:=raw) (Tp:=dj) (V:=12) (p0:=1) (p1:=17) (p2:=19) (p3:=51)
    (by decide +kernel) (by decide +kernel) il me h hlt
end PEqualNP.Outside.V_meta_128801__k12

theorem PEqualNP.Outside.V_meta_128801__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3472326366928349866 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3472326366928349866 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128801__k12.upper, PEqualNP.Outside.V_meta_128801__k12.lower⟩
