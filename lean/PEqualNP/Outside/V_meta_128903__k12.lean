import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128903__k12
open PEqualNP.CircuitLowerBounds
abbrev aM:=BitVec 64
abbrev aV:=Fin 64
def zero:aM:=0
def dm:aM:=BitVec.allOnes 64
def f0 (a:aM):aM := ~~~a
def bB (d:Nat) (a b:aM):aM :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def aL (a:aM):Prop:=a ≠ zero ∧ a ≠ dm
def aN (u:Bool) (d:Nat):Prop:=d < 2 ∨ (u = true ∧ d < 4)
def dr (d:Nat):Nat:=if d = 2 then 3 else if d = 3 then 2 else d
theorem aO {u d} (h:aN u d):d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3):=by
  rcases h with h | ⟨h,j⟩
  · omega
  · have:d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3:=by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem fy {u d} (h:aN u d) (a b:aM):bB d a b = bB (dr d) b a:=by
  rcases aO h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp only [bB,dr,Nat.reduceEqDiff,ite_false,ite_true,BitVec.and_comm,BitVec.or_comm]
theorem hL {u d} (h:aN u d):aN u (dr d) ∧ dr (dr d) = d:=by
  rcases aO h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨Or.inl (by decide),rfl⟩
  · exact ⟨Or.inl (by decide),rfl⟩
  · refine ⟨Or.inr ⟨hu,by decide⟩,rfl⟩
  · refine ⟨Or.inr ⟨hu,by decide⟩,rfl⟩
def Live (u:Bool) (aE:aM):Nat → Finset aM → Prop
  | 0,S=>S = {aE} ∧ aL aE
  | k + 1,S => ∃ (U:Finset aM) (a b:aM) (d:Nat),aN u d ∧ S = insert a (insert b U) ∧
      aL a ∧ aL b ∧ a ≠ b ∧
      bB d a b ∉ insert a (insert b U) ∧ Live u aE k (insert (bB d a b) U)
theorem Live.stop {u} {aE:aM} (hp:aL aE):Live u aE 0 {aE}:=⟨rfl,hp⟩
theorem Live.binary {u} {aE:aM} {k:Nat} {U:Finset aM} {a b:aM} {d:Nat} (hd:aN u d)
    (ha:aL a) (hb:aL b) (hab:a ≠ b)
    (hfresh:bB d a b ∉ insert a (insert b U)) (tail:Live u aE k (insert (bB d a b) U)) :
    Live u aE (k + 1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {aE:aM} {bg : ∀ (k:Nat) (S:Finset aM),Live u aE k S → Prop}
    (stop : ∀ (hp:aL aE),bg 0 {aE} (Live.stop hp))
    (binary : ∀ {k:Nat} {U:Finset aM} {a b:aM} {d:Nat} (hd:aN u d)
      (ha:aL a) (hb:aL b) (hab:a ≠ b)
      (hfresh:bB d a b ∉ insert a (insert b U)) (tail:Live u aE k (insert (bB d a b) U)),
      bg k (insert (bB d a b) U) tail →
      bg (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k:Nat} {S:Finset aM} (h:Live u aE k S):bg k S h:=by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩:=h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩:=h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma dz {u aE k S} (h:Live u aE k S) : ∀ a ∈ S,aL a:=by
  induction h using Live.ind with
  | stop hp=>exact fun a ha=>(Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h=>ih a (Finset.mem_insert_of_mem h)⟩
private lemma hV {u aE k S} (h:Live u aE k S):S.card ≤ k + 1:=by
  induction h using Live.ind with
  | stop hp=>simp only [Finset.card_singleton,Nat.zero_add,Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu:bB d a b ∉ U:=fun hm=>hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1:=Finset.card_insert_le (a:=a) (s:=insert b U)
    have h2:=Finset.card_insert_le (a:=b) (s:=U)
    omega
def bit (i:aV) (a:aM):Bool:=a.getLsbD i.val
private lemma bc (i):bit i zero = false:=by simp only [bit,zero];exact Nat.zero_testBit _
private lemma bt (i):bit i dm = true:=by simp only [bit,dm,BitVec.getLsbD_allOnes,i.isLt,decide_true]
private lemma cr (i) (a:aM):bit i (f0 a) = !(bit i a):=by simp only [bit,f0,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
private lemma cc (i d) (a b:aM):bit i (bB d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b):=by
  unfold bB
  split_ifs <;> simp only [bit,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
theorem aZ {a b:aM} (h : ∀ i,bit i a = bit i b):a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj=>h ⟨j,hj⟩
def cw (u:Bool) (a:aM):aM:=if u && bit 0 a then f0 a else a
theorem h8 (a:aM):cw false a = a:=rfl
theorem km (a:aM):bit 0 (cw true a) = false:=by
  cases h:bit 0 a <;> simp only [cw,h,Bool.and_false,Bool.and_true,Bool.false_eq_true,ite_false,ite_true,cr,Bool.not_true]
theorem gt {u} {a:aM} (h:bit 0 a = false):cw u a = a:=by simp only [cw,h,Bool.and_false,Bool.false_eq_true,ite_false]
theorem jw (a:aM):f0 (f0 a) = a:=by simp only [f0,BitVec.not_not]
theorem g8 (a:aM):cw true (f0 a) = cw true a:=by
  cases h:bit 0 a <;> simp only [cw,cr,h,Bool.not_false,Bool.not_true,Bool.and_true,Bool.and_false,Bool.false_eq_true,ite_true,ite_false,jw]
theorem gw {a:aM} (h:aL (f0 a)):aL a:=by
  refine ⟨?_,?_⟩
  · rintro rfl;exact h.2 (by decide)
  · rintro rfl;exact h.1 (by decide)
theorem gx {u} {a:aM} (h:aL (cw u a)):aL a:=by
  unfold cw at h
  split at h
  · exact gw h
  · exact h
def bX (d:Bool) (a b:aM):=if d then a ||| b else a &&& b
theorem bT (i) (d:Bool) (a b:aM):bit i (bX d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b):=by cases d <;> [simp only [bX,bit,Bool.false_eq_true,ite_false,BitVec.getLsbD_and];simp only [bX,bit,ite_true,BitVec.getLsbD_or]]
theorem h9 (d:Bool) (a b:aM) :
    ∃ e,e < 4 ∧ cw true (bX d a b) = bB e (cw true a) (cw true b):=by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply aZ
    intro i
    cases d <;> cases ha:bit 0 a <;> cases hb:bit 0 b <;>
      simp only [cw,bT,ha,hb,cc,cr,Bool.and_true,Bool.and_false,
        Bool.or_false,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w:List aM) (g:Gate):aM :=
  let xs:=g.inputs.map (fun i=>w.getD i zero)
  match g.op with
  | .and=>xs.foldr (bX false) dm
  | .or=>xs.foldr (bX true) zero
  | .not=>f0 (xs.headD zero)
  | _=>zero
def bQ:List Gate → List aM → List aM
  | [],w=>w
  | g :: gs,w=>bQ gs (w ++ [gv w g])
def aU (w:List aM) (v:aM):Prop:=v ∈ w ∨ ¬aL v
def cM (u:Bool) (w:List aM) (v:aM):Prop:=aU w (cw u v)
private lemma fA (a:aM) :
    bB 0 a dm = a ∧ bB 1 a zero = a ∧
    bB 0 a zero = zero ∧ bB 1 a dm = dm ∧
    bB 0 a a = a ∧ bB 1 a a = a ∧ bB 2 a a = zero ∧ bB 3 a a = zero ∧ bB 2 a zero = a ∧
    bB 3 zero a = a ∧ bB 2 zero a = zero ∧ bB 3 a zero = zero ∧ bB 0 zero a = zero ∧ bB 1 zero a = a ∧
    bB 0 dm a = a ∧ bB 1 dm a = dm:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply aZ <;> intro i <;>
    simp only [cc,bc,bt,Nat.reduceEqDiff,ite_false,ite_true,
      Bool.and_true,Bool.or_false,Bool.and_false,Bool.or_true,Bool.false_and,Bool.false_or,
      Bool.true_and,Bool.true_or,Bool.and_self,Bool.or_self,Bool.not_true,Bool.not_false,Bool.and_not_self,Bool.not_and_self]
private lemma jv:f0 zero = dm ∧ f0 dm = zero:=by decide
private lemma cS {w:List aM} {a:aM} (h:aU w a) :
    a = zero ∨ a = dm ∨ a ∈ w ∧ aL a:=by
  by_cases hz:a = zero
  · exact Or.inl hz
  by_cases ho:a = dm
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x=>x ⟨hz,ho⟩),hz,ho⟩)
def cL (u:Bool) (w:List aM) (z:aM):Prop :=
  ∃ d a b,aN u d ∧ a ∈ w ∧ b ∈ w ∧ aL a ∧ aL b ∧ a ≠ b ∧ z = bB d a b
private lemma gD {u w a b} (d:Nat) (hd:aN u d) (ha:aU w a) (hb:aU w b)
    (no:u = true → a ≠ dm ∧ b ≠ dm) :
    aU w (bB d a b) ∨ cL u w (bB d a b):=by
  have rz:aU w zero:=Or.inr (fun h=>h.1 rfl)
  have ro:aU w dm:=Or.inr (fun h=>h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩:=fA a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩:=fA b
  by_cases he:a = b
  · subst b
    left
    rcases aO hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases cS ha with rfl | rfl | ⟨ham,hap⟩
  · left
    rcases aO hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases aO hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases cS hb with rfl | rfl | ⟨hbm,hbp⟩
  · left
    rcases aO hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases aO hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d,a,b,hd,ham,hbm,hap,hbp,he,rfl⟩
theorem dM (a:aM):cw true a ≠ dm:=by
  intro h
  have:=km a
  rw [h,bt] at this
  exact Bool.noConfusion this
theorem eM {u w a b} (d:Bool) (ha:cM u w a) (hb:cM u w b) :
    cM u w (bX d a b) ∨ cL u w (cw u (bX d a b)):=by
  cases u
  · have e:bX d a b = bB (if d then 1 else 0) a b:=by cases d <;> rfl
    have h:=gD (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h=>Bool.noConfusion h)
    unfold cM
    simp only [h8] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩:=h9 d a b
    unfold cM
    rw [eq]
    exact gD e (Or.inr ⟨rfl,he⟩) ha hb (fun _=>⟨dM a,dM b⟩)
theorem bY {u w} {v:aM} (h:v = zero ∨ v = dm):cM u w v:=by
  refine Or.inr fun hp => ?_
  have:=gx hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma c9 {u} (w:List aM) (i:Nat):cM u (w.map (cw u)) (w.getD i zero):=by
  simp only [List.getD_eq_getElem?_getD]
  cases h:w[i]? with
  | none=>exact bY (Or.inl rfl)
  | some a=>exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem jz {w a} (h:cM true w a):cM true w (f0 a):=by
  unfold cM
  rwa [g8]
def aW (g:Gate):Bool:=match g.op with
  | .not=>true
  | _=>false
private lemma io (u:Bool) (w:List aM) (g:Gate)
    (h:g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono:u = false → aW g = false) :
    cM u (w.map (cw u)) (gv w g) ∨ (aW g = false ∧ cL u (w.map (cw u)) (cw u (gv w g))):=by
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩:=h
  have prim (d:Bool):cM u (w.map (cw u)) ((l.map (fun i=>w.getD i zero)).foldr (bX d) (if d then zero else dm)) ∨
      cL u (w.map (cw u)) (cw u ((l.map (fun i=>w.getD i zero)).foldr (bX d) (if d then zero else dm))):=by
    have unit (v:aM):bX d v (if d then zero else dm) = v:=by
      apply aZ
      intro i
      cases d <;> [simp only [ite_false,Bool.false_eq_true,bT,bt,Bool.and_true];simp only [ite_true,bT,bc,Bool.or_false]]
    cases l with
    | nil=>exact Or.inl (bY (by cases d <;> [exact Or.inr rfl;exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (c9 w i)
      | cons j l =>
        cases l with
        | cons a l=>simp only [List.length_cons] at hl;omega
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact eM d (c9 w i) (c9 w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h=>⟨rfl,h⟩)
  · exact (prim true).imp id (fun h=>⟨rfl,h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil=>exact bY (Or.inr (by simp only [gv,List.map_nil,List.headD_nil,jv]))
    | cons i l=>exact jz (c9 w i)
private lemma eN {u aE} {w:List aM} {z:aM} {k S c} (h:Live u aE k S)
    (hz:aU w z ∨ (c = 1 ∧ cL u w z)) (sub : ∀ a ∈ S,a ∈ w ++ [z]) :
    ∃ k' S',k' ≤ k + c ∧ Live u aE k' S' ∧ ∀ a ∈ S',a ∈ w:=by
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
        have ht:Live u aE k (insert (bB d a b) U):=(Finset.insert_erase hm).symm ▸ h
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
private lemma jD {u aE} (gs:List Gate) (w:List aM)
    (legal : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono:u = false → ∀ g ∈ gs,aW g = false)
    (hp:aL aE) (hout:aE ∈ (bQ gs w).map (cw u)) :
    ∃ k S,k ≤ gs.countP (fun g => !aW g) ∧ Live u aE k S ∧ ∀ a ∈ S,a ∈ w.map (cw u):=by
  induction gs generalizing w with
  | nil=>exact ⟨0,{aE},Nat.zero_le _,Live.stop hp,fun a ha=>by rw [Finset.mem_singleton.mp ha];exact hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩:=ih (w ++ [gv w g]) (fun a ha=>legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha=>mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep:=io u w g (legal g (List.mem_cons_self ..)) (fun hu=>mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : aU (w.map (cw u)) (cw u (gv w g)) ∨
        ((if aW g then 0 else 1) = 1 ∧ cL u (w.map (cw u)) (cw u (gv w g))) :=
      rep.imp id (fun h=>⟨by simp only [h.1,Bool.false_eq_true,ite_false],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩:=eN ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn:aW g <;> simp only [hn,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] at hl ⊢ <;> omega
private lemma ii (i) (w:List aM) (j:Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero):=by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none=>exact (bc _).symm
  | some a=>rfl
private lemma kq (i) (g:Gate) (w:List aM)
    (hg:g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j=>(w.map (bit i)).getD j false):=by
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [gv,ii]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil=>exact bt _
    | cons a l ih =>
      change bit i (bX false _ _) = (_ && _)
      rw [bT];exact congrArg (fun x=>bit i (w.getD a zero) && x) ih
  · induction l with
    | nil=>exact bc _
    | cons a l ih =>
      change bit i (bX true _ _) = (_ || _)
      rw [bT];exact congrArg (fun x=>bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (f0 zero) = !false
      rw [cr,bc]
    | cons a l=>exact cr _ _
private lemma eY (gs:List Gate) (i) (w:List aM)
    (hg : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) :
    (bQ gs w).map (bit i) =
    gs.foldl (fun (l:List Bool) g=>l ++ [g.op.eval (g.inputs.map fun j=>l.getD j false)]) (w.map (bit i)):=by
  induction gs generalizing w with
  | nil=>rfl
  | cons g gs ih =>
    change (bQ gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha=>hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,kq i g w (hg g (List.mem_cons_self ..))]
abbrev aA (R:Type):=R → Bool
def fx {R} (a:aA R):aA R:=fun r => !(a r)
def aI {R} (isOr:Bool) (a b:aA R):aA R :=
  if isOr then fun r=>a r || b r else fun r=>a r && b r
def dq {R} (d:Nat) (a b:aA R):aA R :=
  if d = 0 then aI false a b else if d = 1 then aI true a b else
    if d = 2 then aI false a (fx b) else aI false (fx a) b
def ap {R} (a:aA R):Prop := ∃ b:Bool,a = fun _=>b
noncomputable def bP {R} (a:aA R):Nat:=by
  classical exact if ap a then 1 else 0
noncomputable def dT {R} (xs:List (aA R)):Nat:=(xs.map bP).sum
def H {R} (u:Bool) (kp:List (aA R)) (v:aA R):Prop :=
  v ∈ kp ∨ ap v ∨ (u = true ∧ fx v ∈ kp)
def ef {R} (u:Bool) (kp xs:List (aA R)) := ∀ a ∈ xs,H u kp a
def Reach {R} (u:Bool) (ai:List (aA R)):Nat → List (aA R) → Prop
  | 0,b=>b = ai
  | p + 1,c => ∃ (op:Bool) (ac:List (aA R)) (a b:aA R),Reach u ai p ac ∧ H u ac a ∧
      H u ac b ∧ c = aI op a b :: ac
theorem Reach.start {R u} {ai:List (aA R)}:Reach u ai 0 ai:=rfl
theorem Reach.two {R u} {ai:List (aA R)} {p ac a b} (op:Bool) (h:Reach u ai p ac)
    (ha:H u ac a) (hb:H u ac b):Reach u ai (p + 1) (aI op a b :: ac) :=
  ⟨op,ac,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {ai:List (aA R)} {bg : ∀ p ac,Reach u ai p ac → Prop}
    (start:bg 0 ai Reach.start)
    (two : ∀ {p ac a b} (op:Bool) (h:Reach u ai p ac) (ha:H u ac a)
      (hb:H u ac b),bg p ac h →
      bg (p + 1) (aI op a b :: ac) (Reach.two op h ha hb))
    {p ac} (h:Reach u ai p ac):bg p ac h:=by
  induction p generalizing ac with
  | zero=>obtain rfl:=h;exact start
  | succ p ih=>obtain ⟨op,ac,a,b,h,ha,hb,rfl⟩:=h;exact two op h ha hb (ih h)
def aJ {α:Type} (p8:Bool) (x:α) (xs:List α):=if p8 then x :: xs else xs
def Run {R} (u:Bool) (bx:aA R):Nat → List (aA R) → Prop
  | 0,zs=>List.Perm [bx] zs
  | s + 1,zs => ∃ (op:Nat) (ka kb:Bool) (a b:aA R) (al:List (aA R)),aN u op ∧ (a :: b :: al).Perm zs ∧
      Run u bx s (dq op a b :: aJ ka a (aJ kb b al))
theorem Run.stop {R u} {bx:aA R}:Run u bx 0 [bx]:=List.Perm.refl _
theorem Run.perm {R u} {bx:aA R} {s:Nat} {xs zs:List (aA R)} (p:xs.Perm zs)
    (h:Run u bx s xs):Run u bx s zs:=by
  cases s with
  | zero=>exact List.Perm.trans h p
  | succ s=>obtain ⟨op,ka,kb,a,b,al,hd,q,h⟩:=h;exact ⟨op,ka,kb,a,b,al,hd,q.trans p,h⟩
theorem Run.two {R u} {bx:aA R} {s:Nat} {a b:aA R} {al:List (aA R)} (op:Nat) (hd:aN u op) (ka kb:Bool)
    (h:Run u bx s (dq op a b :: aJ ka a (aJ kb b al))):Run u bx (s + 1) (a :: b :: al) :=
  ⟨op,ka,kb,a,b,al,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {bx:aA R} {bg : ∀ s ws,Run u bx s ws → Prop}
    (stop:bg 0 [bx] Run.stop)
    (perm : ∀ {s xs zs} (p:List.Perm xs zs) (h:Run u bx s xs),bg s xs h → bg s zs (Run.perm p h))
    (two : ∀ {s a b al} (op:Nat) (hd:aN u op) (ka kb:Bool) (h:Run u bx s (dq op a b :: aJ ka a (aJ kb b al))),
      bg s _ h → bg (s + 1) (a :: b :: al) (Run.two op hd ka kb h))
    {s ws} (h:Run u bx s ws):bg s ws h:=by
  induction s generalizing ws with
  | zero=>exact perm h Run.stop stop
  | succ s ih=>obtain ⟨op,ka,kb,a,b,al,hd,p,h⟩:=h;exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem cm {R} (a:aA R) (xs):dT (a :: xs) = bP a + dT xs:=by simp only [dT,List.map_cons,List.sum_cons]
theorem ep {R} (a:aA R) (xs) (k:Bool):dT xs ≤ dT (aJ k a xs):=by
  cases k;exact Nat.le_refl _;exact Nat.le_add_left ..
theorem bR {R} {a:aA R} (h:ap a):ap (fx a):=by obtain ⟨v,rfl⟩:=h;exact ⟨!v,rfl⟩
theorem ck {R} (a:aA R):fx (fx a) = a:=by funext r;simp only [fx,Bool.not_not]
theorem fB {R} (a:aA R):bP (fx a) = bP a:=by
  have:ap (fx a) ↔ ap a:=⟨fun h=>ck a ▸ bR h,bR⟩
  by_cases h:ap a
  · simp only [bP,h,this.mpr h,ite_true]
  · simp only [bP,h,show ¬ap (fx a) from fun x=>h (this.mp x),ite_false]
theorem bA {R u} {ac:List (aA R)} {a} (hu:u = true) (h:H u ac a):H u ac (fx a):=by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(ck a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (bR h))
  · exact Or.inl h
theorem ej {R} {a b:aA R} (op) (h:ap a) (g:ap b):ap (aI op a b):=by
  obtain ⟨v,rfl⟩:=h;obtain ⟨w,rfl⟩:=g;cases op <;> exact ⟨_,rfl⟩
theorem ek {R u} (op) {a b:aA R} {ac}
    (h:ap a ∨ ap b) (ha:H u ac a) (hb:H u ac b):H u ac (aI op a b):=by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false,by funext x;simp only [aI,Bool.false_eq_true,ite_false,Bool.false_and]⟩)
    · simpa only [aI,Bool.false_eq_true,ite_false,Bool.true_and] using hb
    · simpa only [aI,ite_true,Bool.false_or] using hb
    · exact Or.inr (Or.inl ⟨true,by funext x;simp only [aI,ite_true,Bool.true_or]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false,by funext x;simp only [aI,Bool.false_eq_true,ite_false,Bool.and_false]⟩)
    · simpa only [aI,Bool.false_eq_true,ite_false,Bool.and_true] using ha
    · simpa only [aI,ite_true,Bool.or_false] using ha
    · exact Or.inr (Or.inl ⟨true,by funext x;simp only [aI,ite_true,Bool.or_true]⟩)
theorem bo {R u} {ac v} (w:aA R) (h:H u ac v):H u (w :: ac) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem gb {R u} (ai:List (aA R)) {p ac a b} (op) (hp:Reach u ai p ac)
    (ha:H u ac a) (hb:H u ac b) :
    ∃ q az,Reach u ai q az ∧ H u az (aI op a b) ∧
      (∀ v,H u ac v → H u az v) ∧ q + bP a + bP b ≤ p + 1 + bP (aI op a b):=by
  classical
  by_cases c:ap a ∨ ap b
  · refine ⟨p,ac,hp,ek op c ha hb,fun _ h=>h,?_⟩
    by_cases ca:ap a <;> by_cases cb:ap b
    · simp only [bP,ca,cb,ej op ca cb,ite_true];omega
    · simp only [bP,ca,cb,ite_true,ite_false];omega
    · simp only [bP,ca,cb,ite_true,ite_false];omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬ap a:=fun h=>c (Or.inl h)
    have cb : ¬ap b:=fun h=>c (Or.inr h)
    refine ⟨p + 1,_,Reach.two op hp ha hb,Or.inl (List.mem_cons_self ..),fun _ h=>bo _ h,?_⟩
    simp only [bP,ca,cb,ite_false];omega
theorem d1 {R u} {ac:List (aA R)} {d a b} (hd:aN u d) (ha:H u ac a) (hb:H u ac b) :
    ∃ op x y,dq d a b = aI op x y ∧ H u ac x ∧ H u ac y ∧ bP x = bP a ∧ bP y = bP b:=by
  rcases aO hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,fx b,rfl,ha,bA hu hb,rfl,fB b⟩
  · exact ⟨false,fx a,b,rfl,bA hu ha,hb,fB a,rfl⟩
theorem fC {R u} (ai:List (aA R)) {p ac a b} (d) (hd:aN u d) (hp:Reach u ai p ac)
    (ha:H u ac a) (hb:H u ac b) :
    ∃ q az,Reach u ai q az ∧ H u az (dq d a b) ∧
      (∀ v,H u ac v → H u az v) ∧ q + bP a + bP b ≤ p + 1 + bP (dq d a b):=by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩:=d1 hd ha hb
  rw [e,← cx,← cy]
  exact gb ai op hp hx hy
theorem dc {α:Type} {k:Bool} {x a:α} {xs} (h:x ∈ aJ k a xs):x = a ∨ x ∈ xs:=by
  cases k;exact Or.inr h;exact List.mem_cons.mp h
theorem dx {R u} {bx:aA R} (nc : ¬ap bx) {s ws}
    (h:Run u bx s ws) (ai:List (aA R)) {p ac}
    (hp:Reach u ai p ac) (hs:ef u ac ws) :
    ∃ q az,Reach u ai q az ∧ H u az bx ∧ q + dT ws ≤ p + s:=by
  classical
  induction h using Run.ind generalizing p ac with
  | stop=>exact ⟨p,ac,hp,hs _ (List.mem_cons_self ..),by simp only [dT,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,bP,nc,ite_false];omega⟩
  | perm eq _ ih =>
    have ip:ef u ac _:=fun v hv=>hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩:=ih hp ip
    exact ⟨q,W,hW,hv,by simpa only [dT,← (eq.map bP).sum_eq] using hl⟩
  | @two s a b al op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩:=fC ai op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht:ef u T (dq op a b :: aJ ka a (aJ kb b al)):=by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v;apply hs
        rcases dc hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (dc hh))
    obtain ⟨q,W,hW,hv,hl⟩:=ih hT ht
    have dR:=ep a (aJ kb b al) ka
    have hlen' := ep b al kb
    rw [cm] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [cm,cm]
    omega
def ag (a:aM):aA aV:=fun r=>bit r a
def bO (f:aA aV):aM:=(BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bk (f:aA aV) (r:aV):bit r (bO f) = f r:=by
  simp only [bit,bO,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn,r.isLt,dite_true,Option.getD_some]
theorem cj (v:aM):bO (ag v) = v:=by
  apply BitVec.eq_of_getLsbD_eq;intro j hj;exact bk (ag v) ⟨j,hj⟩
theorem el (f:aA aV):ag (bO f) = f:=by funext r;exact bk f r
theorem kn (a:aM):ag (f0 a) = fx (ag a):=by funext r;exact cr _ _
theorem g9 (d:Nat) (a b:aM):ag (bB d a b) = dq d (ag a) (ag b):=by
  funext r;simp only [ag,cc,dq];split_ifs <;> rfl
theorem fG {α β:Type} (f:α → β) (d:Bool) (a:α) (l:List α) :
    (aJ d a l).map f = aJ d (f a) (l.map f):=by cases d <;> rfl
theorem cI {α:Type} (k:Bool) (a:α) (l:List α)
    (hn:l.Nodup) (ha:a ∉ l):(aJ k a l).Nodup:=by cases k;exact hn;exact List.nodup_cons.mpr ⟨ha,hn⟩
theorem da (k:Bool) (a:aM) (l:List aM) :
    (aJ k a l).toFinset = if k then insert a l.toFinset else l.toFinset:=by cases k;rfl;exact List.toFinset_cons ..
private lemma cd (a b:aM) (U:Finset aM) :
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
theorem fE {u} {T:aM} {k S} (h:Live u T k S) (v:List aM)
    (hv:v.Nodup) (eqv:v.toFinset = S):Run u (ag T) k (v.map ag):=by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq:[T].Perm v:=by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv;rw [eqv];ext x;simp only [List.mem_toFinset,List.mem_singleton,Finset.mem_singleton]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let al:=((U.erase a).erase b).toList
    let ka:=decide (a ∈ U)
    let kb:=decide (b ∈ U)
    let mid:=aJ kb b al
    let tail:=aJ ka a mid
    have er:al.toFinset = (U.erase a).erase b:=Finset.toList_toFinset _
    have ar:a ∉ al:=fun h=>Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br:b ∉ al:=fun h=>Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
    have hr:al.Nodup:=Finset.nodup_toList _
    have bm:=cI kb b al hr br
    have am:a ∉ mid:=by
      cases h:kb
      · dsimp only [mid,aJ];rw [h];exact ar
      · dsimp only [mid,aJ];rw [h];intro hm;exact (List.mem_cons.mp hm).elim hab ar
    have nd:=cI ka a mid bm am
    have ht:tail.toFinset = U:=by
      change (aJ ka a (aJ kb b al)).toFinset = U
      rw [da,da,er]
      exact cd a b U
    have hf:bB d a b ∉ tail:=fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress:=ih (bB d a b :: tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by rw [List.toFinset_cons,ht])
    change Run _ _ _ ((bB d a b :: aJ ka a (aJ kb b al)).map ag) at progress
    rw [List.map_cons,fG,fG,g9] at progress
    have perm:(a :: b :: al).Perm v:=by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm=>(List.mem_cons.mp hm).elim hab ar,List.nodup_cons.mpr ⟨br,hr⟩⟩) hv
      rw [List.toFinset_cons,List.toFinset_cons,er,eqv]
      ext j
      simp only [Finset.mem_insert,Finset.mem_erase]
      exact ⟨fun h=>h.elim (fun ha' => Or.inl ha') (fun h=>h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h=>Or.inr (Or.inr h.2.2))),
             fun h=>h.elim (fun ha' => Or.inl ha') (fun h=>h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj=>if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb',ha',hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem ib (f:aA aV):bO (fx f) = f0 (bO f):=by
  rw [← cj (f0 (bO f)),kn,el]
theorem fX (d:Bool) (f g:aA aV):bO (aI d f g) = bX d (bO f) (bO g):=by
  apply aZ;intro r;rw [bk,bT,bk,bk];cases d <;> rfl
theorem cg {u} {ac:List (aA aV)} {a} (h:H u ac a) :
    cM u ((ac.map bO).map (cw u)) (bO a):=by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply bY
    cases b
    · exact Or.inl (aZ fun i=>(bk _ i).trans (bc i).symm)
    · exact Or.inr (aZ fun i=>(bk _ i).trans (bt i).symm)
  · have:=ib a
    refine Or.inl ?_
    rw [← g8,← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem ed {u} {ai:List (aA aV)} {p ac}
    (h:Reach u ai p ac) {T k S} (run:Live u T k S)
    (sub : ∀ a ∈ S,a ∈ (ac.map bO).map (cw u)) :
    ∃ l V,l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V,a ∈ (ai.map bO).map (cw u):=by
  induction h using Reach.ind generalizing k S with
  | start=>exact ⟨k,S,by omega,run,sub⟩
  | @two p ac a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,fX] at sub
    have rep:=eM d (cg ha) (cg hb)
    obtain ⟨k',S',hk,run',sub'⟩:=eN (c:=1) run (rep.imp id (fun h=>⟨rfl,h⟩))
      (fun a hm=>(List.mem_cons.mp (sub a hm)).elim (fun e=>List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l,V,hl,hr,hs⟩:=ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def aY (a:aM):Bool := !(bit 0 a)
theorem g7 {u} {w:List aM} (h:w.all aY = true):w.map (cw u) = w:=by
  have e:w.map (cw u) = w.map id:=by
    apply List.map_congr_left
    intro a ha
    exact gt (by have hw:=List.all_eq_true.mp h a ha;simp only [aY,Bool.not_eq_true'] at hw;exact hw)
  rw [e,List.map_id]
theorem gy {u} {ai:List aM} {p ac T} (hp:aL T) (nT:aY T = true) (nR:ai.all aY = true)
    (h:Reach u (ai.map ag) p ac) (hit:H u ac (ag T)) :
    ∃ k S,k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S,a ∈ ai:=by
  have hm:=cg hit
  rw [cj] at hm
  unfold cM at hm
  rw [gt (by simp only [aY,Bool.not_eq_true'] at nT;exact nT)] at hm
  have mem:=hm.resolve_right (fun hn=>hn hp)
  obtain ⟨l,V,hl,hr,hs⟩:=ed h (Live.stop hp) (fun a ha=>by rw [Finset.mem_singleton.mp ha];exact mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e:(ai.map ag).map bO = ai:=by simp only [List.map_map,Function.comp_def,cj,List.map_id']
  rw [e,g7 nR] at hs
  exact hs
theorem bM {u T k S} (h:Live u T k S) {r s:aV}
    (diff:bit r T ≠ bit s T) : ∃ a ∈ S,bit r a ≠ bit s a:=by
  induction h using Live.ind with
  | stop hp=>exact ⟨_,Finset.mem_singleton_self _,diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩:=ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq:bit r a = bit s a
      · refine ⟨b,Finset.mem_insert_of_mem (Finset.mem_insert_self ..),?_⟩
        intro beq
        exact hd (by rw [cc,cc,aeq,beq])
      · exact ⟨a,Finset.mem_insert_self ..,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩
theorem dk {u T k S} (h:Live u T k S) (ai:List aM) (a:aM)
    (sub : ∀ v ∈ S,v ∈ ai) (r s:aV) (diff:bit r T ≠ bit s T)
    (isolated : ∀ v ∈ ai,v ≠ a → bit r v = bit s v):a ∈ S:=by
  obtain ⟨v,hv,hd⟩:=bM h diff
  by_cases veq:v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem cO {u T k S} (h:Live u T k S) (none:u = false) {r s:aV}
    (pos:bit r T = true) (negRow:bit s T = false) : ∃ a ∈ S,bit r a = true ∧ bit s a = false:=by
  induction h using Live.ind with
  | stop hp=>exact ⟨_,Finset.mem_singleton_self _,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩:=ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [cc] at hp hn
      subst none
      rcases aO hd with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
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
def kA (u:Bool) (ai:List aM) (T:aM) (L:Nat):Prop :=
  ∀ p ac,Reach u (ai.map ag) p ac → H u ac (ag T) → L ≤ p
def an (u:Bool) (T:aM) (cap:Nat) (S:Finset aM):Prop := ∀ k,k ≤ cap → ¬Live u T k S
def dn (T:aM) (ai:List aM) (a:aM):Prop :=
  ∃ r s:aV,bit r T ≠ bit s T ∧ ∀ v ∈ ai,v ≠ a → bit r v = bit s v
theorem ds {u ai T L} (hp:aL T) (nT:aY T = true) (nR:ai.all aY = true)
    (essential : ∀ a ∈ ai,dn T ai a)
    (noRun:an u T L ai.toFinset):kA u ai T (L + 1):=by
  intro p ac h ha
  obtain ⟨k,S,hk,run,hs⟩:=gy hp nT nR h ha
  have he:ai.toFinset = S:=by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩:=essential _ hm
    exact dk run ai a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem bV {v:aM} (hv:aL v) : ¬ap (ag v):=by
  rintro ⟨b,h⟩
  have hr:cM false [] v:=by
    apply bY
    cases b
    · exact Or.inl (aZ fun i=>(congrFun h i).trans (bc i).symm)
    · exact Or.inr (aZ fun i=>(congrFun h i).trans (bt i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a:Nat):aM:=BitVec.ofNat 64 a
def bC:Nat:=18446744073709551615
def ft (w p:Nat):Bool:=Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem gC (w p:Nat):ft w p = w.testBit p:=by
  unfold ft
  rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
def fu (w m:Nat):Bool := !(Nat.beq (Nat.land w m) 0)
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
theorem aB (r:aV) (a:Nat):bit r (W a) = a.testBit r.val:=by
  unfold bit W;rw [BitVec.getLsbD_ofNat];simp only [r.isLt,decide_true,Bool.true_and]
theorem aF (a b i:Nat):(Nat.land a b).testBit i = (a.testBit i && b.testBit i):=Nat.testBit_and ..
theorem bD (a b i:Nat):(Nat.lor a b).testBit i = (a.testBit i || b.testBit i):=Nat.testBit_or ..
theorem cF (a b i:Nat):(Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i):=Nat.testBit_xor ..
theorem kl {a b:Nat} (h:a ≠ b):Nat.beq a b = false:=by
  cases e:Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem cf (w p:Nat):fu w (Nat.pow 2 p) = w.testBit p:=by
  unfold fu
  cases hw:w.testBit p
  · have hz:Nat.land w (Nat.pow 2 p) = 0:=Nat.eq_of_testBit_eq fun i=>by
      rw [aF,show Nat.pow 2 p = 2 ^ p from rfl,Nat.testBit_two_pow,Nat.zero_testBit]
      by_cases hi:p = i
      · subst hi;rw [hw];rfl
      · simp only [hi,decide_false,Bool.and_false]
    rw [hz];rfl
  · have hnz:Nat.land w (Nat.pow 2 p) ≠ 0:=by
      intro hz
      have htb:=congrArg (fun z=>z.testBit p) hz
      rw [aF,show Nat.pow 2 p = 2 ^ p from rfl,Nat.testBit_two_pow,decide_eq_true rfl,Bool.and_true,hw,Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [kl hnz];rfl
theorem ie (o a b:Nat):W (nb o a b) = bB o (W a) (W b):=by
  apply aZ;intro r;rw [cc,aB,aB,aB]
  by_cases h0:o = 0
  · subst h0;exact aF a b _
  by_cases h1:o = 1
  · subst h1;exact bD a b _
  by_cases h2:o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [cF,aF];cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb;rw [kl h0,kl h1,kl h2];simp only [Bool.cond_false,h0,h1,h2,ite_false]
    rw [cF,aF];cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem ij (u:Bool) (o:Nat) (h:(u || Nat.blt o 2) = true) : ∃ e,aN u e ∧ ∀ a b,bB o a b = bB e a b:=by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _=>rfl⟩;simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h:o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _=>rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0:o ≠ 0:=by omega
      have h1:o ≠ 1:=by omega
      have h2:o ≠ 2:=by omega
      simp only [bB,h0,h1,h2,Nat.reduceEqDiff,ite_false]
theorem mC:W bC = dm:=by
  apply aZ;intro r;rw [aB,bt];revert r;decide +kernel
theorem kB {a b:Nat} (ha:a < 2 ^ 64) (hb:b < 2 ^ 64) (h:W a = W b):a = b:=by
  have:=congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def bh (R:List Nat):List aM:=R.map fun i=>W (xN i)
def hG (u:Bool) (R:List Nat) (T L:Nat):Prop:=kA u (bh R) (W T) L
def bq (T:Nat) (R:List Nat) (E:List (Nat × Nat × Nat)):Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (bh R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e=>decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i=>i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev nu (T:Nat) (R:List Nat):Prop :=
  T < 2 ^ 64 ∧ aY (W T) = true ∧ (bh R).Nodup ∧ (bh R).all aY = true ∧
  (∀ a ∈ bh R,dn (W T) (bh R) a) ∧ aL (W T)
theorem bS {T R E} (h:bq T R E = true):nu T R:=by
  simp only [bq,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩:=h
  have ess : ∀ a ∈ bh R,dn (W T) (bh R) a:=by
    intro a ha
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e,hem,rfl⟩:=List.mem_map.mp hi
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩:=he e hem
    refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,?_,?_⟩
    · rw [aB,aB];intro eq;simp only [eq,bne_self_eq_false,Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hv
      rw [aB,aB]
      have:=h4 j hj
      simp only [Bool.or_eq_true,beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT,?_,nd,?_,ess,?_⟩
  · have:bit 0 (W T) = false:=(aB 0 T).trans h0;simp only [aY,this,Bool.not_false]
  · rw [List.all_eq_true];intro a ha;obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    have:bit 0 (W (xN i)) = false:=(aB 0 _).trans (by have hp:=pr i hi;cases he:(xN i).testBit 0;exact he;rw [he] at hp;exact Bool.noConfusion hp)
    simp only [aY,this,Bool.not_false]
  · cases R with
    | nil=>exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r,s,hd,_⟩:=ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh;rw [hh,bc,bc] at hd;exact hd rfl
      · intro hh;rw [hh,bt,bt] at hd;exact hd rfl
theorem nA {u T R E K} (hB:bq T R E = true) (h:an u (W T) K (bh R).toFinset) :
    hG u R T (K + 1):=by
  have b:=bS hB
  exact ds b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem eR : ∀ (i:Fin 6) (q:Fin 64),(xN i.val).testBit q.val = q.val.testBit i.val:=by
  intro i;fin_cases i <;> decide +kernel
def bd (ws:List aM) (a b:aM) (d:Nat) (ka kb:Bool):List aM :=
  bB d a b :: aJ ka a (aJ kb b ((ws.erase a).erase b))
theorem en {l:List aM} (h:l.Nodup) (a:aM):(l.erase a).toFinset = l.toFinset.erase a:=by
  ext x;simp only [List.mem_toFinset,h.mem_erase_iff,Finset.mem_erase]
theorem hK {u} {T:aM} {cap:Nat} {ws:List aM} (hn:ws.Nodup) (out:T ∉ ws)
    (twoStep : ∀ a ∈ ws,∀ b ∈ ws,∀ d,aN u d → ∀ ka kb,a ≠ b → bB d a b ∉ ws →
      aL (bB d a b) → (bd ws a b d ka kb).length ≤ cap →
      an u T (cap - 1) (bd ws a b d ka kb).toFinset) :
    an u T cap ws.toFinset:=by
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
    let al:=(ws.erase a).erase b
    have er:al.toFinset = (ws.toFinset.erase a).erase b:=by
      rw [show al = (ws.erase a).erase b by rfl,en (hn.erase _) b,en hn a]
    have her:((insert a (insert b U)).erase a).erase b = (U.erase a).erase b:=by
      ext j;simp only [Finset.mem_erase,Finset.mem_insert]
      exact ⟨fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,hj.elim (fun h=>absurd h haj) (fun h=>h.elim (fun h=>absurd h hbj) id)⟩,
             fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,Or.inr (Or.inr hj)⟩⟩
    have ke:(aJ ka a (aJ kb b al)).toFinset = U:=by
      rw [da,da,er,he,her]
      exact cd a b U
    have rn:al.Nodup:=(hn.erase _).erase _
    have ar:a ∉ al:=fun h=>(hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br:b ∉ al:=(hn.erase a).not_mem_erase
    have nk:=cI kb b al rn br
    have ax:a ∉ aJ kb b al:=by cases hkb:kb;exact ar;simp only [aJ,ite_true,List.mem_cons,not_or];exact ⟨hab,ar⟩
    have nd:(bd ws a b d ka kb).Nodup:=by
      refine List.nodup_cons.mpr ⟨?_,cI ka a _ nk ax⟩
      intro h;exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq:(bd ws a b d ka kb).toFinset = insert (bB d a b) U:=by
      change (bB d a b :: aJ ka a (aJ kb b al)).toFinset = _;rw [List.toFinset_cons,ke]
    have sc:=hV tail
    have len:(bd ws a b d ka kb).length ≤ cap:=by rw [← List.toFinset_card_of_nodup nd,eq];omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def fp (u:Bool) (o:Nat):Bool:=u || Nat.blt o 2
def bl (b:Bool):Nat:=bif b then 1 else 0
def bF (al:List Nat) (a b z:Nat) (ka kb:Bool):List aM:=W z :: aJ ka (W a) (aJ kb (W b) (al.map W))
def mem1 (z:Nat) (l:List Nat):Bool:=l.any fun x=>Nat.beq x z
def bf (al:List Nat) (a b z:Nat) (ka kb:Bool):List Nat :=
  z :: (bif ka then a :: (bif kb then b :: al else al) else bif kb then b :: al else al)
theorem d3 (al:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((bf al a b z ka kb).map W).toFinset = (bF al a b z ka kb).toFinset:=by
  ext v;cases ka <;> cases kb <;> simp only [bf,bF,aJ,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,List.mem_map]
theorem gf (al:List Nat) (a b z:Nat) (ka kb:Bool) :
    (bf al a b z ka kb).length = (bF al a b z ka kb).length:=by
  cases ka <;> cases kb <;> simp only [bf,bF,aJ,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.length_cons,List.length_map]
theorem gg {al:List Nat} {a b z x:Nat} {ka kb:Bool} (hx:x ∈ bf al a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ al:=by
  cases ka <;> cases kb <;> simp only [bf,Bool.cond_false,Bool.cond_true,List.mem_cons] at hx
  · exact hx.elim (fun h=>Or.inl h) (fun h=>Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h)))))
theorem hU {al:List Nat} {a b z:Nat} {ka kb:Bool} (nk:(bF al a b z ka kb).Nodup) :
    ((bf al a b z ka kb).map W).Nodup:=by
  apply List.dedup_eq_self.mp;apply (List.dedup_sublist _).eq_of_length
  have c1:((bf al a b z ka kb).map W).toFinset.card = (bF al a b z ka kb).length:=by
    rw [d3,List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1;rw [c1,List.length_map,gf]
def px:List α → Nat → Option α
  | [],_=>none
  | x :: _,0=>some x
  | _ :: xs,n + 1=>px xs n
theorem fn : ∀ {l:List α} {n:Nat} {x:α},px l n = some x → x ∈ l
  | [],_,_,h=>by cases h
  | _ :: _,0,_,h=>by cases h;exact List.mem_cons_self ..
  | _ :: _,_ + 1,_,h=>List.mem_cons_of_mem _ (fn h)
def mD:List Nat → Bool
  | []=>true
  | [x]=>Nat.blt x (2 ^ 64)
  | x :: y :: l=>Nat.blt x y && mD (y :: l)
theorem ig {l:List Nat} (h:mD l = true):l.Pairwise (· < ·) ∧ ∀ x ∈ l,x < 2 ^ 64:=by
  induction l with
  | nil=>exact ⟨List.Pairwise.nil,fun _ h=>by cases h⟩
  | cons x l ih =>
    cases l with
    | nil=>simp only [mD,Nat.blt_eq] at h;exact ⟨List.pairwise_singleton _ _,fun v hv=>by rw [List.mem_singleton.mp hv];exact h⟩
    | cons y l =>
      simp only [mD,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩:=ih h.2
      have hy:=List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_,i1⟩,fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
theorem hH {l:List Nat} (h:mD l = true):l.Nodup ∧ (l.map W).Nodup:=by
  obtain ⟨h1,h2⟩:=ig h
  have nd:l.Nodup:=h1.imp (fun h=>Nat.ne_of_lt h)
  refine ⟨nd,nd.map_on fun x hx y hy e=>kB (h2 x hx) (h2 y hy) e⟩
def cq (u:Bool) (T k:Nat) (Ws:List (List Nat)):Prop :=
  ∀ s ∈ Ws,an u (W T) k (s.map W).toFinset
theorem ga (u T k):cq u T k []:=fun _ h=>by cases h
theorem ei {u T k D1 D2} (h1:cq u T k D1) (h2:cq u T k D2):cq u T k (D1 ++ D2):=by
  intro st hst;rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
private lemma bn {z:Nat} {s:List Nat} (hnot0:W z ≠ zero) (hnot1:W z ≠ dm) (hfresh:W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z bC || mem1 z s) = false:=by
  cases h:Nat.beq z 0 || Nat.beq z bC || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0];rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf];exact mC))
    · obtain ⟨y,hy,e⟩:=List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e];exact List.mem_map_of_mem hy))
theorem aj {u R T E K W'} (hB:bq T R E = true) (hI:cq u T K W')
    (h:W'.contains (R.map xN) = true):hG u R T (K + 1):=by
  apply nA hB
  simp only [List.contains_eq_mem,decide_eq_true_eq] at h
  have:=hI (R.map xN) h
  simpa only [bh,List.map_map,Function.comp_def] using this
def ad {R S:Type} (rows:S → R) (a:aA R):aA S:=fun r=>a (rows r)
theorem em {R S:Type} (rows:S → R) (k:Bool) (a:aA R) (ws) :
    (aJ k a ws).map (ad rows) = aJ k (ad rows a) (ws.map (ad rows)):=by cases k <;> rfl
theorem cT {R S:Type} (rows:S → R) (d) (a b:aA R) :
    ad rows (dq d a b) = dq d (ad rows a) (ad rows b):=by unfold dq;split_ifs <;> rfl
theorem fq {R S:Type} {u} (rows:S → R) {bx s ws} (h:Run u bx s ws) :
    Run u (ad rows bx) s (ws.map (ad rows)):=by
  induction h using Run.ind with
  | stop=>exact Run.stop
  | perm p _ ih=>exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih=>simp only [List.map_cons,em,cT] at ih ⊢;exact Run.two op hd ka kb ih
theorem dU {R S:Type} {u} (rows:S → R) {bx s ws} (h:Run u bx s ws)
    (nc : ¬ap (ad rows bx)) {ai:List (aA S)} {p ac L}
    (hp:Reach u ai p ac) (hs:ef u ac (ws.map (ad rows)))
    (hl : ∀ q bs,Reach u ai q bs → H u bs (ad rows bx) → L ≤ q) :
    L + dT (ws.map (ad rows)) ≤ p + s:=by
  obtain ⟨q,bs,hq,ht,hle⟩:=dx nc (fq rows h) ai hp hs
  have hqle:=hl q bs hq ht
  omega
abbrev ae:=Nat × Nat × List Nat × Bool
def cG (u:Bool) (R:List Nat) (T:Nat) (s:ae):Prop :=
  (∃ (f:aV → aV) (ai:List aM),(∀ r,bit (f r) (W s.1) = true) ∧
    (∀ a ∈ bh R,H u (ai.map ag) (ad f (ag a))) ∧
    ¬ap (ad f (ag (W T))) ∧
    ∀ p ac,Reach u (ai.map ag) p ac → H u ac (ad f (ag (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1,v ∈ R
def av (u:Bool) (d:Nat) (P:List Nat) (v:Nat):Bool :=
  let m:=Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x=>Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v:Nat):Nat :=
  let m:=Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def fV (d:Nat):List Nat → Nat
  | []=>0
  | v :: l=>Nat.add (cn d v) (fV d l)
def gh (u:Bool) (P:List Nat):List (Nat × Nat × Nat) → List Nat
  | []=>P
  | c :: cs=>gh u (bif fp u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def fD (d:Nat) (vs:List Nat):List Nat:=vs.map fun v=>Nat.land (xN v) d
abbrev RF (f:aV → aV) (v:Nat):aA aV:=ad f (ag (W v))
def PS (u:Bool) (f:aV → aV) (ac:List (aA aV)) (P:List Nat):Prop := ∀ v ∈ P,H u ac (RF f v)
theorem cE (f:aV → aV) (v:Nat) (r:aV):RF f v r = v.testBit (f r).val:=aB _ _
theorem dY {f:aV → aV} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (v:Nat):RF f (Nat.land v d) = RF f v:=by
  funext r;have h:=dom r;rw [aB] at h;rw [cE,cE]
  have:(Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val):=Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem fr {f:aV → aV}:RF f 0 = fun _=>false:=by funext r;rw [cE];exact Nat.zero_testBit _
theorem jA {f:aV → aV} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true):RF f d = fun _=>true:=by funext r;exact dom r
theorem gB {f:aV → aV} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (m:Nat):RF f (Nat.xor d m) = fx (RF f m):=by
  funext r;have h:=dom r;rw [aB] at h;change RF f (Nat.xor d m) r = !(RF f m r);rw [cE,cE]
  have:(Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)):=Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem il {f:aV → aV} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (v:Nat):cn d v ≤ bP (RF f v):=by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c:ap (RF f v):=by
      rw [← dY dom v];rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,fr];exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,jA dom];exact ⟨true,rfl⟩
    simp only [bP,c,↓reduceIte];exact Nat.le_refl 1
theorem nw {u} {f:aV → aV} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {ac P v} (hP:PS u f ac P)
    (h:av u d P v = true):H u ac (RF f v):=by
  simp only [av,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true] at h
  rw [← dY dom v]
  rcases h with (h | h) | ⟨x,hx,h | ⟨hu,h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h,fr];exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,jA dom];exact Or.inr (Or.inl ⟨true,rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h];exact hP x hx
  · have e:=hP x hx;rw [Nat.eq_of_beq_eq_true h,gB dom] at e
    have e' := bA hu e;rwa [ck] at e'
theorem jx {u} {f:aV → aV} {ai ac p P} (o a b:Nat) (ho:fp u o = true) (hr:Reach u ai p ac) (hP:PS u f ac P)
    (ha:H u ac (RF f a)) (hb:H u ac (RF f b)) :
    ∃ az,Reach u ai (p + 1) az ∧ PS u f az P ∧ H u az (RF f (nb o a b)) ∧ ∀ v,H u ac v → H u az v:=by
  obtain ⟨e,he,heq⟩:=ij u o ho
  have hn:RF f (nb o a b) = dq e (RF f a) (RF f b):=by unfold RF;rw [ie,heq,g9,cT]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩:=d1 (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv=>bo _ (hP v hv),?_,fun v hv=>bo _ hv⟩
  rw [hn,e1];exact Or.inl (List.mem_cons_self ..)
theorem gE {u} {f:aV → aV} {ac P} (hP:PS u f ac P) (i:Nat):H u ac (RF f (P.getD i 0)):=by
  rw [List.getD_eq_getElem?_getD]
  cases h:P[i]? with
  | none=>exact Or.inr (Or.inl ⟨false,fr⟩)
  | some a=>exact hP a (List.mem_of_getElem? h)
theorem hX {u} {f:aV → aV} {ai} (cs:List (Nat × Nat × Nat)) {ac p P} (hr:Reach u ai p ac)
    (hP:PS u f ac P) : ∃ az,Reach u ai (p + cs.length) az ∧ PS u f az (gh u P cs):=by
  induction cs generalizing ac p P with
  | nil=>exact ⟨ac,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ az,Reach u ai (p + 1) az ∧ PS u f az (bif fp u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P):=by
      cases ho:fp u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv=>bo _ (hP v hv)⟩
      · obtain ⟨az,h1,h2,h3,_⟩:=jx c.1 _ _ ho hr hP (gE hP c.2.1) (gE hP c.2.2)
        refine ⟨az,h1,fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv];exact h3
    obtain ⟨az,h1,this⟩:=big
    obtain ⟨out,o1,o2⟩:=ih h1 this
    exact ⟨out,by rw [List.length_cons,show p + (cs.length + 1) = p + 1 + cs.length by omega];exact o1,o2⟩
abbrev bU:=Nat × Nat × Nat × List Nat
def cH (u:Bool) (d v:Nat):Nat :=
  let nv:=Nat.xor d v
  if u && Nat.blt nv v then nv else v
def avD (u:Bool) (d:Nat) (P:List Nat) (m:Nat):Bool :=
  P.contains (cH u d m)
def cu (u:Bool) (d:Nat) (P:List Nat):List Nat → Nat → Option Nat
  | [],acc=>some acc
  | v :: vs,acc =>
    let m:=Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then cu u d P vs (Nat.add acc 1)
    else if avD u d P m then cu u d P vs acc
    else none
def dy (d:Nat) (ka:Bool) (a:Nat):Nat:=bif ka then cn d a else 0
def eW (u:Bool) (k:Nat) (al:List Nat) (a b z:Nat) (ka kb:Bool) (c:bU):Bool :=
  match cu u c.1 c.2.2.2 al 0 with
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
theorem cV {u} {f:aV → aV} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {ac P} (hP:PS u f ac P) {v}
    (h:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    H u ac (RF f v):=by
  have hp:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) = true ∨
      avD u d P (Nat.land v d) = true:=by
    simpa only [Bool.or_eq_true] using h
  rcases hp with hc | ha
  · exact nw dom hP (by unfold av;dsimp only;rw [hc,Bool.true_or])
  · have hm:cH u d (Nat.land v d) ∈ P:=by
      simpa only [avD,List.contains_eq_mem,decide_eq_true_eq] using ha
    have got:=hP _ hm
    rw [← dY dom v]
    unfold cH at got
    dsimp only at got
    split at got
    · rename_i hn
      rw [gB dom] at got
      simp only [Bool.and_eq_true] at hn
      have out:=bA hn.1 got
      rwa [ck] at out
    · exact got
theorem cW {u} {f:aV → aV} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {ac P} (hP:PS u f ac P) :
    ∀ (l:List Nat) (acc s0:Nat),cu u d P l acc = some s0 →
      (∀ v ∈ l,H u ac (RF f v)) ∧ acc + fV d l = s0
  | [],acc,s0,h=>by
    simp only [cu,Option.some.injEq] at h
    exact ⟨fun _ hv=>(by cases hv),by rw [fV,Nat.add_zero];exact h⟩
  | v :: vs,acc,s0,h=>by
    unfold cu at h;dsimp only at h
    cases hc:Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc,Bool.false_eq_true,↓reduceIte] at h
      cases ha:avD u d P (Nat.land v d)
      · simp only [ha,Bool.false_eq_true,↓reduceIte] at h;cases h
      · simp only [ha,↓reduceIte] at h
        obtain ⟨ih1,ih2⟩:=cW dom hP vs acc s0 h
        refine ⟨fun x hx => ?_,?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact cV dom hP (by rw [ha,Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (fV d vs)) = s0
          rw [hc];simp only [Bool.cond_false,Nat.add_eq,Nat.zero_add];exact ih2
    · simp only [hc,↓reduceIte] at h
      obtain ⟨ih1,ih2⟩:=cW dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_,?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact cV dom hP (by rw [hc,Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (fV d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true,Nat.add_eq] at ih2 ⊢
        omega
theorem kv {f:aV → aV} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (l:List Nat) :
    fV d l ≤ dT (l.map (RF f)):=by
  induction l with
  | nil=>exact Nat.le_refl 0
  | cons v l ih=>rw [List.map_cons,cm];exact Nat.add_le_add (il dom v) ih
theorem eo {f:aV → aV} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (ka:Bool) (a:Nat) (l:List (aA aV)) :
    dy d ka a + dT l ≤ dT (aJ ka (RF f a) l):=by
  cases ka
  · simp only [dy,aJ,Bool.cond_false,Bool.false_eq_true,ite_false,Nat.zero_add,Nat.le_refl]
  · exact Nat.add_le_add_right (il dom a) _
theorem gG (f:aV → aV) (al:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((bF al a b z ka kb).map ag).map (ad f) =
      RF f z :: aJ ka (RF f a) (aJ kb (RF f b) (al.map (RF f))):=by
  cases ka <;> cases kb <;> simp only [bF,aJ,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.map_map,Function.comp_def,RF]
def jC (u:Bool) (_R:List Nat) (T:Nat) (c:bU):Prop :=
  ∃ (f:aV → aV) (ai:List aM) (ac:List (aA aV)),(∀ r,bit (f r) (W c.1) = true) ∧
    ¬ap (ad f (ag (W T))) ∧ Reach u (ai.map ag) c.2.2.1 ac ∧ PS u f ac c.2.2.2 ∧
    ∀ p ac,Reach u (ai.map ag) p ac → H u ac (ad f (ag (W T))) → c.2.1 ≤ p
theorem hJ {u R T c k al a b o ka kb} (hc:jC u R T c) (ho:fp u o = true)
    (nd:(bF al a b (nb o a b) ka kb).Nodup)
    (h:eW u k al a b (nb o a b) ka kb c = true) :
    an u (W T) k (bF al a b (nb o a b) ka kb).toFinset:=by
  obtain ⟨f,ai,ac,dom,nc,hr,hP,lo⟩:=hc
  unfold eW at h
  cases hr0:cu u c.1 c.2.2.2 al 0 with
  | none=>rw [hr0] at h;exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h;dsimp only at h
    obtain ⟨h1,hs0⟩:=cW dom hP al 0 s0 hr0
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
        (fV c.1 al + cn c.1 (nb o a b)) + (dy c.1 ka a + dy c.1 kb b):=by
      have e1:(bif cz then 1 else 0) = cn c.1 (nb o a b):=rfl
      have e2:(bif ka && ca then 1 else 0) = dy c.1 ka a:=by cases ka <;> rfl
      have e3:(bif kb && cb then 1 else 0) = dy c.1 kb b:=by cases kb <;> rfl
      rw [← hs0,e1,e2,e3];omega
    have key : ∃ q bank',Reach u (ai.map ag) q bank' ∧ PS u f bank' c.2.2.2 ∧ H u bank' (RF f (nb o a b)) ∧
        (∀ v,H u ac v → H u bank' v) ∧
        k + q < c.2.1 + ((fV c.1 al + cn c.1 (nb o a b)) + (dy c.1 ka a + dy c.1 kb b)):=by
      cases hz:cz || avD u c.1 c.2.2.2 mz
      · simp only [hz,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,Nat.blt_eq] at h
        obtain ⟨⟨ha',hb'⟩,hlt⟩:=h
        obtain ⟨az,n1,n2,n3,n4⟩:=jx o a b ho hr hP (cV dom hP ha') (cV dom hP hb')
        refine ⟨_,az,n1,n2,n3,n4,?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz,↓reduceIte,Nat.blt_eq] at h
        refine ⟨_,ac,hr,hP,cV dom hP hz,fun _ h=>h,?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q,bank',r1,r2,r3,hadv,r4⟩:=key
    intro k' hk run
    have supp:ef u bank' (((bF al a b (nb o a b) ka kb).map ag).map (ad f)):=by
      rw [gG]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ aJ kb (RF f b) (al.map (RF f)),H u bank' v:=by
        intro v hv
        cases kb
        · obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv;exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact cV dom r2 (hkb rfl)
          · obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv;exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact cV dom r2 (hka rfl)
        · exact kb' v hv
    have cZ:=dU f (fE run _ nd rfl) nc r1 supp lo
    rw [gG,cm] at cZ
    have m1:=eo dom ka a (aJ kb (RF f b) (al.map (RF f)))
    have m2:=eo dom kb b (al.map (RF f))
    have m3:=kv dom al
    have m4:=il dom (nb o a b)
    omega
def aK (u:Bool) (Z:List ae) (c:Nat × List (Nat × Nat × Nat)):bU :=
  let s:=Z.getD c.1 (0,0,[],false)
  (s.1,s.2.1,c.2.length,(gh u (fD s.1 s.2.2.1) c.2).map (cH u s.1))
theorem eX {u d} {f:aV → aV} {ac P} (dom : ∀ r,bit (f r) (W d) = true)
    (hP:PS u f ac P):PS u f ac (P.map (cH u d)):=by
  intro v hv
  obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv
  unfold cH
  dsimp only
  split
  · rename_i hn
    rw [gB dom]
    simp only [Bool.and_eq_true] at hn
    exact bA hn.1 (hP x hx)
  · exact hP x hx
theorem ao {u R T} {Z:List ae} {C:List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z,cG u R T s)
    (hC:C.all (fun c=>Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (aK u Z),jC u R T c:=by
  intro c hc
  obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hc
  have hi:q.1 < Z.length:=by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm:Z.getD q.1 (0,0,[],false) ∈ Z:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi];exact List.getElem_mem hi
  obtain ⟨⟨f,ai,dom,base,nc,lo⟩,hv⟩:=hZ _ hm
  have ps:PS u f (ai.map ag) (fD (Z.getD q.1 (0,0,[],false)).1 (Z.getD q.1 (0,0,[],false)).2.2.1):=by
    intro v hv'
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hv'
    rw [dY dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨ac,b1,b2⟩:=hX q.2 (Reach.start (u:=u) (ai:=ai.map ag)) ps
  exact ⟨f,ai,ac,dom,nc,by simpa only [aK,Nat.zero_add] using b1,
    by simpa only [aK] using eX dom b2,lo⟩
def bw (f:aV → aV) (a:aM):=bO fun r=>bit (f r) a
theorem ba (f:aV → aV) (a:aM) (r:aV):bit r (bw f a) = bit (f r) a:=bk _ _
theorem gz (f:aV → aV) (d:Nat) (a b:aM):bw f (bB d a b) = bB d (bw f a) (bw f b):=by
  apply aZ;intro r;simp only [ba,cc]
theorem gA (f:aV → aV) (onto:Function.Surjective f):Function.Injective (bw f):=by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩:=onto ⟨j,hj⟩
  have he:=congrArg (bit r) h
  change bit ⟨j,hj⟩ a = bit ⟨j,hj⟩ b
  rw [ba,ba,hr] at he
  exact he
theorem dv (f:aV → aV):bw f zero = zero ∧ bw f dm = dm:=by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (ba f zero ⟨j,hj⟩).trans ((bc _).trans (bc ⟨j,hj⟩).symm)
  · exact (ba f dm ⟨j,hj⟩).trans ((bt _).trans (bt ⟨j,hj⟩).symm)
theorem fF {u T k S} (h:Live u T k S) (f:aV → aV) (onto:Function.Surjective f) :
    Live u (bw f T) k (S.image (bw f)):=by
  have inj:=gA f onto
  obtain ⟨fz,fo⟩:=dv f
  have pp (v) (p:aL v):aL (bw f v) :=
    ⟨fun e=>p.1 (inj (e.trans fz.symm)),fun e=>p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp=>simp only [Finset.image_singleton];exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh:bw f (bB d a b) ∉ (insert a (insert b U)).image (bw f):=by
      intro hm;obtain ⟨v,hv,eq⟩:=Finset.mem_image.mp hm;exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,gz] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh=>hab (inj hh)) fresh ih
def jF:Nat → Nat
  | 0=>2459565876494606882 | 1=>868082074056920076 | 2=>67555025218437360
  | 3=>280375465148160 | _=>4294901760
def jG:Nat → Nat
  | 0=>4919131752989213764 | 1=>3472328296227680304 | 2=>1080880403494997760
  | 3=>71776119077928960 | _=>281470681743360
def ny:Nat → Nat
  | 0=>11068046444225730969 | 1=>14106333703424951235 | 2=>17298308644996116495
  | 3=>18374687579166474495 | _=>18446462598732906495
def dl:Nat → Nat | 0=>1 | 1=>2 | 2=>4 | 3=>8 | _=>16
def cp (i v:Nat):Nat :=
  Nat.lor (Nat.lor (Nat.land v (ny i)) (Nat.land v (jF i) <<< dl i)) (Nat.land v (jG i) >>> dl i)
def hD (i:Nat) (r:aV):aV :=
  if (jF i).testBit r.val then Fin.ofNat 64 (r.val + dl i) else
    if (jG i).testBit r.val then Fin.ofNat 64 (r.val - dl i) else r
def eQ (i:Nat) (r:aV):Prop :=
  ((ny i).testBit r.val = true ∧ (hD i r).val = r.val ∧ (decide (dl i ≤ r.val) && (jF i).testBit (r.val - dl i)) = false ∧ (jG i).testBit (dl i + r.val) = false) ∨
  ((ny i).testBit r.val = false ∧ dl i ≤ r.val ∧ (hD i r).val = r.val - dl i ∧ (jF i).testBit (r.val - dl i) = true ∧ (jG i).testBit (dl i + r.val) = false) ∨
  ((ny i).testBit r.val = false ∧ (hD i r).val = dl i + r.val ∧ (decide (dl i ≤ r.val) && (jF i).testBit (r.val - dl i)) = false ∧ (jG i).testBit (dl i + r.val) = true)
theorem cX : ∀ (i:Fin 5) (r:aV),eQ i.val r ∧ hD i.val (hD i.val r) = r:=by
  unfold eQ;decide +kernel
theorem dZ (i:Nat) (hi:i < 5) (v:Nat):W (cp i v) = bw (hD i) (W v):=by
  apply aZ;intro r;rw [aB,ba,aB]
  have e:(cp i v).testBit r.val = (((v.testBit r.val && (ny i).testBit r.val) ||
      (decide (dl i ≤ r.val) && (v.testBit (r.val - dl i) && (jF i).testBit (r.val - dl i)))) ||
      (v.testBit (dl i + r.val) && (jG i).testBit (dl i + r.val))):=by
    have s1:((Nat.land v (jF i) <<< dl i).testBit r.val) =
        (decide (dl i ≤ r.val) && (Nat.land v (jF i)).testBit (r.val - dl i)):=by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (jF i))
    have s2:((Nat.land v (jG i) >>> dl i).testBit r.val) =
        (Nat.land v (jG i)).testBit (dl i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (jG i))
    unfold cp;rw [bD,bD,s1,s2,aF,aF,aF]
  rw [e]
  rcases (cX ⟨i,hi⟩ r).1 with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩
  · change (hD i r).val = r.val at h2;rw [h2];simp only [] at h1 h3 h4;rw [h1,h4]
    cases hd:decide (dl i ≤ r.val) <;> simp only [hd,Bool.false_and,Bool.true_and] at h3 ⊢
    · simp only [Bool.and_true,Bool.and_false,Bool.or_false]
    · rw [h3];simp only [Bool.and_false,Bool.or_false,Bool.and_true]
  · change (hD i r).val = r.val - dl i at h3;rw [h3];simp only [] at h1 h2 h4 h5;rw [h1,h4,h5,decide_eq_true h2]
    simp only [Bool.and_false,Bool.and_true,Bool.true_and,Bool.false_or,Bool.or_false]
  · change (hD i r).val = dl i + r.val at h2;rw [h2];simp only [] at h1 h3 h4;rw [h1,h4]
    cases hd:decide (dl i ≤ r.val) <;> simp only [hd,Bool.false_and,Bool.true_and] at h3 ⊢
    · simp only [Bool.and_false,Bool.false_or,Bool.and_true]
    · rw [h3];simp only [Bool.and_false,Bool.false_or,Bool.and_true]
def bI (l:List Nat) (v:Nat):Nat:=l.foldl (fun v i=>cp i v) v
theorem eL : ∀ (l:List Nat) (_hl : ∀ i ∈ l,i < 5) {a b:Nat},W (bI l a) = W (bI l b) → W a = W b
  | [],_,_,_,h=>h
  | i :: l,hl,a,b,h=>by
    have hi:i < 5:=hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
    have e:W (cp i a) = W (cp i b):=eL l hl' h
    rw [dZ i hi a,dZ i hi b] at e
    apply aZ;intro r
    have e' := congrArg (bit (hD i r)) e
    rw [ba,ba,(cX ⟨i,hi⟩ r).2] at e'
    exact e'
def fW (T:Nat) (l:List Nat):Bool:=l.all (fun i=>Nat.blt i 5) && Nat.beq (bI l T) T
theorem gu {u T k} (l:List Nat) (hT:fW T l = true) (s:List Nat)
    (h:an u (W T) k ((s.map (bI l)).map W).toFinset):an u (W T) k (s.map W).toFinset:=by
  simp only [fW,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hT
  have hp : ∀ (l:List Nat) (hl : ∀ i ∈ l,i < 5) (T:Nat) (s:List Nat)
      (h:an u (W (bI l T)) k ((s.map (bI l)).map W).toFinset),
      an u (W T) k (s.map W).toFinset:=by
    intro l
    induction l with
    | nil=>intro _ _ s hs;rw [show (s.map (bI [])) = s from List.map_id s] at hs;exact hs
    | cons i l ih =>
      intro hl T s h
      have hi:i < 5:=hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
      have hs' : an u (W (cp i T)) k ((s.map (cp i)).map W).toFinset:=by
        apply ih hl' (cp i T) (s.map (cp i))
        have e1:(s.map (cp i)).map (bI l) = s.map (bI (i :: l)):=by rw [List.map_map];rfl
        have e2:bI l (cp i T) = bI (i :: l) T:=rfl
        rw [e1,e2];exact h
      intro k' hk run
      have onto:Function.Surjective (hD i):=fun r=>⟨hD i r,(cX ⟨i,hi⟩ r).2⟩
      have r2:=fF run (hD i) onto
      rw [← dZ i hi T] at r2
      apply hs' k' hk
      have e:((s.map (cp i)).map W).toFinset = (s.map W).toFinset.image (bw (hD i)):=by
        ext v;simp only [List.mem_toFinset,List.mem_map,Finset.mem_image,exists_exists_and_eq_and,dZ i hi]
      rw [e];exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2];exact h
abbrev pA:=Nat × Nat × Nat × Nat × Nat × Nat
abbrev ic:=Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def bG (q:pA):ic :=
  let ep0:=Nat.pow 2 q.1
  let en0:=Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1),ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0,Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0,Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def nz (T:Nat) (q:pA):Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  ft T q.1 && ft T q.2.2.2.1 && ft T q.2.2.2.2.2 &&
  !(ft T q.2.1) && !(ft T q.2.2.1) && !(ft T q.2.2.2.2.1)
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
theorem d0 (a b:Nat):b - (a &&& b) = (a &&& b) ^^^ b:=by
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
  have he:=d0 b a
  rw [he,Nat.testBit_xor,Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem dO {K v:Nat}:Nat.sub (2 ^ K - 1) v < 2 ^ K:=by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos:0 < 2 ^ K:=Nat.two_pow_pos K
  omega
theorem eT {K v:Nat} (hv:v < 2 ^ K):Nat.land (2 ^ K - 1) v = v:=by
  apply Nat.eq_of_testBit_eq;intro i
  rw [aF,Nat.testBit_two_pow_sub_one]
  by_cases hi:i < K
  · simp only [hi,decide_true,Bool.true_and]
  · have hv0:v.testBit i = false:=Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi,hv0,decide_false,Bool.false_and]
theorem dP {K v:Nat} (hv:v < 2 ^ K) {i:Nat} (hi:i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i):=by
  conv_lhs=>rw [← eT hv]
  rw [bJ,Nat.testBit_two_pow_sub_one]
  simp only [hi,decide_true,Bool.true_and]
theorem bL {K m:Nat} (hm:m < 2 ^ K) (hne:Nat.beq m (2 ^ K - 1) = false) :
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
def aX (N:Nat):Nat → Nat
  | 0=>0
  | m + 1=>Nat.add 1 (Nat.mul (aX N m) (Nat.pow 2 N))
theorem dd (N:Nat) : ∀ (m x:Nat),x < 2 ^ N → Nat.mul x (aX N m) < 2 ^ (m * N)
  | 0,x,_=>by simp only [aX,Nat.zero_mul,Nat.pow_zero];exact Nat.zero_lt_one
  | m + 1,x,hx=>by
    have ih:=dd N m x hx
    change x * (1 + aX N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm x (aX N m),Nat.succ_mul,Nat.pow_add,Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1:x * aX N m + 1 ≤ 2 ^ (m * N):=ih
    calc x + aX N m * x * 2 ^ N < 2 ^ N + aX N m * x * 2 ^ N:=Nat.add_lt_add_right hx _
      _ = aX N m * x * 2 ^ N + 2 ^ N:=Nat.add_comm _ _
      _ = (x * aX N m + 1) * 2 ^ N:=by rw [Nat.mul_comm (aX N m) x,Nat.add_mul,Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N:=Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N):=Nat.mul_comm _ _
theorem de (N:Nat) : ∀ (m x:Nat),x < 2 ^ N → ∀ i j,i < m → j < N →
    (Nat.mul x (aX N m)).testBit (i * N + j) = x.testBit j
  | 0,_,_,i,_,hi,_=>by omega
  | m + 1,x,hx,i,j,hi,hj=>by
    have e:Nat.mul x (aX N (m + 1)) = 2 ^ N * Nat.mul x (aX N m) + x:=by
      change x * (1 + aX N m * 2 ^ N) = _
      rw [Nat.mul_add,Nat.mul_one,Nat.add_comm x,← Nat.mul_assoc,Nat.mul_comm x (aX N m)]
      rw [Nat.mul_comm (aX N m) x,Nat.mul_comm (x * aX N m) (2 ^ N)]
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
      exact de N m x hx i' j (by omega) hj
def bv (bZ be:Nat) (w:Nat):List Nat → Nat
  | []=>0
  | m :: ms=>Nat.lor (bif fu w m then bZ else 0) (Nat.mul (bv bZ be w ms) be)
theorem fR (N w:Nat) : ∀ P:List Nat,
    bv (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | []=>by simp only [List.map_nil,bv,List.length_nil,Nat.zero_mul,Nat.pow_zero,Nat.lt_one_iff]
  | p :: ps=>by
    have ih:=fR N w ps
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
theorem fS (N w:Nat) : ∀ (P:List Nat) i j (hi:i < P.length) (_hj:j < N),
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
      have ip:i' * N + N + j - N = i' * N + j:=by omega
      rw [ip]
      exact fS N w ps i' j (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hi;exact hi) hj
def aD (w:Nat):List Nat → Nat
  | []=>0
  | m :: ms=>Nat.lor (bif fu w m then 1 else 0) (Nat.mul (aD w ms) 2)
theorem cD (w:Nat) : ∀ Q:List Nat,aD w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | []=>by simp only [List.map_nil,aD,List.length_nil,Nat.pow_zero,Nat.lt_one_iff]
  | q :: qs=>by
    have ih:=cD w qs
    simp only [List.map_cons,aD,List.length_cons,Nat.pow_succ,cf]
    change ((bif w.testBit q then 1 else 0) ||| (aD w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1:(bif w.testBit q then 1 else 0) < 2 ^ 1:=by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ];exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem dN (w:Nat) : ∀ (Q:List Nat) j (hj:j < Q.length),
    (aD w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [],_,hj=>by simp only [List.length_nil,Nat.not_lt_zero] at hj
  | q :: qs,j,hj=>by
    simp only [List.map_cons,aD,bD,cf]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2:(Nat.mul (aD w (qs.map (Nat.pow 2))) 2).testBit 0 = false:=by
        change (aD w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show aD w (qs.map (Nat.pow 2)) * 2 = aD w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm,Nat.testBit_shiftLeft]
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
      change (aD w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show aD w (qs.map (Nat.pow 2)) * 2 = aD w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm,Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp,Bool.true_and,Nat.add_sub_cancel]
      exact dN w qs j' (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hj;exact hj)
theorem d4 {T k:Nat} {uB:Bool} {P Q l:List Nat} {mask:Nat}
    (hP:P.all (fun p=>Nat.blt p 64 && T.testBit p) = true)
    (hQ:Q.all (fun q=>Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt:mask < 2 ^ (P.length * Q.length))
    (hne:Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi:i < P.length) (_hj:j < Q.length),∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    an uB (W T) k (l.map W).toFinset:=by
  obtain ⟨idx,hidx,htb⟩:=bL hlt hne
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
      (by rw [aB];exact hpi.2) (by rw [aB];exact hqj.2)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [aB] at hvp hvq
    have hwx:=hw0 x hx
    simp only [hvp,hvq,Bool.not_true,Bool.false_or] at hwx;exact Bool.noConfusion hwx
  · obtain ⟨v,hv,hne'⟩:=bM run (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
      (by rw [aB,aB,hpi.2,hqj.2];decide)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne';rw [aB,aB];exact hw0 x hx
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
def c8:Index α → Nat → Option α
  | .nil,_=>none
  | .node (.inl xs) _ _,i=>px xs i
  | .node (.inr mid) l r,i=>if Nat.blt i mid then c8 l i else c8 r (Nat.sub i mid)
def Index.flatten:Index α → List α
  | .nil=>[]
  | .node (.inl xs) _ _=>xs
  | .node (.inr _) left right=>Index.flatten left ++ Index.flatten right
theorem cP {fv:Index α} {i:Nat} {x:α} (h:c8 fv i = some x) :
    x ∈ Index.flatten fv:=by
  induction fv generalizing i with
  | nil=>contradiction
  | node tag left right hl hr =>
    cases tag with
    | inl xs=>exact fn h
    | inr mid =>
      simp only [c8] at h
      split at h
      · exact List.mem_append_left _ (hl h)
      · exact List.mem_append_right _ (hr h)
abbrev Tabs:=List bU × List pA × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t:Tabs):List bU:=t.1
def Tabs.kws (t:Tabs):List pA:=t.2.1
def Tabs.perms (t:Tabs):List (List Nat):=t.2.2.1
def Tabs.mts (t:Tabs):List Nat:=t.2.2.2.1
def Tabs.xts (t:Tabs):List Nat:=t.2.2.2.2
def eZ (u:Bool) (k n0 n1 nl:Nat) (cuts:Index bU) (_kwms:Index ic)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (al:List Nat) (a b z:Nat) (ka kb:Bool) (i:Nat):Bool :=
  bif Nat.blt i n0 then (match c8 cuts i with
    | some c=>eW u k al a b z ka kb c
    | none=>false)
  else
    let d:=Nat.sub i n1
    match px perms (Nat.div d nl),c8 nx (Nat.mod d nl) with
    | some l,some s =>
      let kd:=bf al a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w=>mem1 w s) else kd.all (fun w=>mem1 (bI l w) s))
    | _,_=>false
def aR:List (Nat × Nat × Nat × Nat) → List Nat
  | []=>[0]
  | (_,_,_,kw) :: ws=>match aR ws with | []=>[kw] | sf :: sfs=>Nat.lor kw sf :: sf :: sfs
def c6 (u:Bool) (aG k rlen n0 n1 nl:Nat) (cuts:Index bU) (aQ:Index ic)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (X aH:List Nat) (a b z:Nat) (ka kb:Bool) (m:Nat) (hs:List Nat):Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m aG) then some hs
  else match hs with
    | h :: hs' => if eZ u k n0 n1 nl cuts aQ perms nx (X ++ aH) a b z ka kb h then some hs' else none
    | []=>none
def aS (u:Bool) (aG k rlen n0 n1 nl:Nat) (cuts:Index bU) (aQ:Index ic)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (a b z cQ dV aw kz:Nat) (X aH hs:List Nat):Option (List Nat) :=
  let m0:=Nat.lor aw kz
  match c6 u aG k rlen n0 n1 nl cuts aQ perms nx X aH a b z true true (Nat.lor m0 (Nat.lor cQ dV)) hs with
  | none=>none
  | some hs1 =>
  match c6 u aG k rlen n0 n1 nl cuts aQ perms nx X aH a b z true false (Nat.lor m0 cQ) hs1 with
  | none=>none
  | some hs2 =>
  match c6 u aG k rlen n0 n1 nl cuts aQ perms nx X aH a b z false true (Nat.lor m0 dV) hs2 with
  | none=>none
  | some hs3 =>
  c6 u aG k rlen n0 n1 nl cuts aQ perms nx X aH a b z false false m0 hs3
def bH (u:Bool) (aG k rlen n0 n1 nl:Nat) (cuts:Index bU) (aQ:Index ic)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (a ua va cQ b ub vb dV aw:Nat) (X aH hs:List Nat):Option (List Nat) :=
  bif u then
    let z0:=Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 bC || mem1 z0 s then some hs
      else aS true aG k rlen n0 n1 nl cuts aQ perms nx a b z0 cQ dV aw (Nat.xor (Nat.land ua ub) (Nat.land va vb)) X aH hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 bC || mem1 z1 s then some hs1
      else aS true aG k rlen n0 n1 nl cuts aQ perms nx a b z1 cQ dV aw (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) X aH hs1) with
    | none=>none
    | some hs2 =>
    let z2:=Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 bC || mem1 z2 s then some hs2
      else aS true aG k rlen n0 n1 nl cuts aQ perms nx a b z2 cQ dV aw (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) X aH hs2) with
    | none=>none
    | some hs3 =>
    let z3:=Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 bC || mem1 z3 s then some hs3
    else aS true aG k rlen n0 n1 nl cuts aQ perms nx a b z3 cQ dV aw (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) X aH hs3
  else
    let z0:=Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 bC || mem1 z0 s then some hs
      else aS false aG k rlen n0 n1 nl cuts aQ perms nx a b z0 cQ dV aw (Nat.land (Nat.land ua ub) (Nat.lor va vb)) X aH hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 bC || mem1 z1 s then some hs1
    else aS false aG k rlen n0 n1 nl cuts aQ perms nx a b z1 cQ dV aw (Nat.land (Nat.lor ua ub) (Nat.land va vb)) X aH hs1
def gd (u:Bool) (aG k rlen n0 n1 nl:Nat) (cuts:Index bU) (aQ:Index ic)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (a ua va cQ:Nat) (X:List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (b,ub,vb,dV) :: bs,_ :: aH,_ :: sfs,aT,hs =>
    let kt:=match sfs with | x :: _=>x | []=>0
    let aw:=Nat.lor aT kt
    match bH u aG k rlen n0 n1 nl cuts aQ perms nx s a ua va cQ b ub vb dV aw X aH hs with
    | none=>none
    | some hs' => gd u aG k rlen n0 n1 nl cuts aQ perms nx s a ua va cQ (b :: X) bs aH sfs (Nat.lor aT dV) hs'
  | _,_,_,_,hs=>some hs
def hR (u:Bool) (aG k rlen n0 n1 nl:Nat) (cuts:Index bU) (aQ:Index ic)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (X:List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (a,ua,va,cQ) :: as,_ :: asWs,_ :: sfs,aT,hs =>
    match gd u aG k rlen n0 n1 nl cuts aQ perms nx s a ua va cQ X as asWs sfs aT hs with
    | none=>none
    | some hs' => hR u aG k rlen n0 n1 nl cuts aQ perms nx s (a :: X) as asWs sfs (Nat.lor aT cQ) hs'
  | _,_,_,_,hs=>some hs
def nB (u:Bool) (bZ be cv aG:Nat) (PM QM:List Nat) (w:Nat):Nat × Nat × Nat × Nat :=
  let uw:=bv bZ be w PM
  let vw:=Nat.mul (aD w QM) cv
  let vw' := bif u then vw else Nat.sub aG vw
  (w,uw,vw',bif u then Nat.xor uw vw' else Nat.land uw vw')
def ku (u:Bool) (T:Nat) (k n0 n1 nl bZ be cv aG:Nat) (PM QM:List Nat)
    (cuts:Index bU) (aQ:Index ic)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s hs:List Nat):Option (List Nat) :=
  if !(mD s && !(mem1 T s)) then none
  else
    let cU:=s.map (nB u bZ be cv aG PM QM)
    hR u aG k (s.length - 2) n0 n1 nl cuts aQ perms nx s [] cU s (aR cU) 0 hs
def cl (u:Bool) (T k n0 n1 nl bZ be cv aG:Nat) (PM QM:List Nat)
    (cuts:Index bU) (aQ:Index ic) (perms:List (List Nat)) (nx:Index (List Nat)) :
    List (List Nat) → List Nat → Bool
  | [],_=>true
  | s :: ss,hs =>
    match ku u T k n0 n1 nl bZ be cv aG PM QM cuts aQ perms nx s hs with
    | none=>false
    | some hs' => cl u T k n0 n1 nl bZ be cv aG PM QM cuts aQ perms nx ss hs'
abbrev aC (u:Bool) (R:List Nat) (T:Nat) (t:Tabs):Prop :=
  (∀ c ∈ t.cuts,jC u R T c) ∧ t.kws.all (nz T) = true ∧ t.perms.all (fW T) = true ∧
  t.mts.all (fun p=>Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n=>Nat.blt n 64 && !(T.testBit n)) = true
def eg (T:Nat) (t:Tabs):Bool :=
  t.kws.all (nz T) && t.perms.all (fW T) &&
  t.mts.all (fun p=>Nat.blt p 64 && ft T p) &&
  t.xts.all (fun n=>Nat.blt n 64 && !(ft T n))
theorem aq {u R T t} (hc : ∀ c ∈ t.cuts,jC u R T c) (h:eg T t = true):aC u R T t:=by
  simp only [eg,gC,Bool.and_eq_true] at h
  exact ⟨hc,h.1.1.1,h.1.1.2,h.1.2,h.2⟩
theorem ge {u R T t k az o al a b ja jb i} {ct:Index bU} {nx:Index (List Nat)} (ht:aC u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = az)
    (hn : ∀ s ∈ az,an u (W T) k (s.map W).toFinset)
    (ho4:fp u o = true) (nk:(bF al a b (nb o a b) ja jb).Nodup)
    (_sub : ∀ x ∈ bf al a b (nb o a b) ja jb,x < 2 ^ 64)
    (hi:eZ u k t.cuts.length (t.cuts.length + t.kws.length) az.length ct (bz (t.kws.map bG)) t.perms nx al a b (nb o a b) ja jb i = true) :
    an u (W T) k (bF al a b (nb o a b) ja jb).toFinset:=by
  unfold eZ at hi
  dsimp only at hi
  cases h1:Nat.blt i t.cuts.length
  · rw [h1,Bool.cond_false] at hi
    cases hp1:px t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) az.length) with
    | none=>rw [hp1] at hi;exact Bool.noConfusion hi
    | some l =>
      cases hn1:c8 nx (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) az.length) with
      | none=>rw [hp1,hn1] at hi;exact Bool.noConfusion hi
      | some s =>
        rw [hp1,hn1] at hi
        dsimp only at hi
        simp only [Bool.and_eq_true] at hi
        obtain ⟨dR,hall0⟩:=hi
        have hall : ∀ x ∈ bf al a b (nb o a b) ja jb,mem1 (bI l x) s = true:=by
          cases hel:l.isEmpty
          · rw [hel,Bool.cond_false,List.all_eq_true] at hall0;exact hall0
          · rw [hel,Bool.cond_true,List.all_eq_true] at hall0
            have hl0:l = []:=by cases l with | nil=>rfl | cons _ _=>exact False.elim (Bool.false_ne_true hel)
            subst hl0;exact hall0
        have hsym:=List.all_eq_true.mp ht.2.2.1 l (fn hp1)
        have hlt5 : ∀ j ∈ l,j < 5:=by
          simp only [fW,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hsym;exact hsym.1
        rw [← d3]
        apply gu l hsym
        have ip:(((bf al a b (nb o a b) ja jb).map (bI l)).map W).toFinset ⊆ (s.map W).toFinset:=by
          intro v hv
          rw [List.mem_toFinset,List.mem_map] at hv
          obtain ⟨y,hy,rfl⟩:=hv
          rw [List.mem_map] at hy
          obtain ⟨x,hx,rfl⟩:=hy
          have hm:=hall x hx
          obtain ⟨y,hy,he⟩:=List.any_eq_true.mp hm
          rw [List.mem_toFinset]
          exact List.mem_map.mpr ⟨y,hy,by rw [Nat.eq_of_beq_eq_true he]⟩
        have ndp:(((bf al a b (nb o a b) ja jb).map (bI l)).map W).Nodup:=by
          have hgen : ∀ kr:List Nat,(kr.map W).Nodup → ((kr.map (bI l)).map W).Nodup:=by
            intro kr
            induction kr with
            | nil=>intro _;exact List.nodup_nil
            | cons x xs ih =>
              intro hd
              simp only [List.map_cons,List.nodup_cons,List.mem_map] at hd ⊢
              refine ⟨?_,ih hd.2⟩
              rintro ⟨_,⟨y,hy,rfl⟩,he⟩
              exact hd.1 ⟨y,hy,eL l hlt5 he⟩
          exact hgen _ (hU nk)
        have hcard:(s.map W).toFinset.card ≤ (((bf al a b (nb o a b) ja jb).map (bI l)).map W).toFinset.card:=by
          rw [List.toFinset_card_of_nodup ndp,List.length_map,List.length_map,Nat.eq_of_beq_eq_true dR]
          have hle:=List.toFinset_card_le (s.map W)
          rw [List.length_map] at hle
          exact hle
        rw [Finset.eq_of_subset_of_card_le ip hcard]
        exact hn s (hnx ▸ cP hn1)
  · rw [h1,Bool.cond_true] at hi
    cases hg:c8 ct i with
    | none=>rw [hg] at hi;exact Bool.noConfusion hi
    | some q=>rw [hg] at hi;exact hJ (ht.1 q (hct ▸ cP hg)) ho4 nk hi
def cY (u:Bool) (P Q:List Nat) (x:Nat × Nat × Nat × Nat):Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi:i < P.length) (_hj:j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def au (u:Bool) (P Q:List Nat) (mask:Nat) (l:List Nat):Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi:i < P.length) (_hj:j < Q.length),∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true
theorem d5 (u:Bool) (P Q:List Nat):au u P Q 0 [] :=
  ⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw=>by cases hw⟩
theorem aP {u P Q m1 m2 l1 l2} (h1:au u P Q m1 l1) (h2:au u P Q m2 l2) :
    au u P Q (Nat.lor m1 m2) (l1 ++ l2):=by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1,fun i j hi hj w hw hm => ?_⟩
  rw [bD,Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem bu {u P Q x} (hx:cY u P Q x):au u P Q x.2.2.2 [x.1]:=by
  refine ⟨hx.2.2.1,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw;subst hw
  have htb:=(hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu:u <;> simp only [hu,Bool.false_eq_true,ite_false,ite_true] at htb ⊢
  · cases hx1:x.1.testBit P[i] <;> cases hx2:x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb;exact htb))
  · cases hx1:x.1.testBit P[i] <;> cases hx2:x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb;exact htb))
theorem ky (u:Bool) (P Q:List Nat) {w:Nat} (hw:w < 2 ^ 64) :
    let vw:=Nat.mul (aD w (Q.map (Nat.pow 2))) (aX Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    cY u P Q (w,bv (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (bv (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (bv (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'):=by
  set M:=P.length;set N:=Q.length
  set uw:=bv (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw:=Nat.mul (aD w (Q.map (Nat.pow 2))) (aX N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw:uw < 2 ^ (M * N):=fR N w P
  have hvw:vw < 2 ^ (M * N):=dd N M (aD w (Q.map (Nat.pow 2))) (cD w Q)
  have hall:Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1:=rfl
  have hvw' : vw' < 2 ^ (M * N):=by
    cases hu:u
    · simp only [vw',hu,Bool.cond_false,hall];exact dO
    · simp only [vw',hu,Bool.cond_true];exact hvw
  have hkw:(bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N):=by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw,hvw',hkw,hw,fun i j hi hj => ?_⟩
  have etu:=fS N w P i j hi hj
  have etv:vw.testBit (i * N + j) = w.testBit Q[j]:=by
    rw [de N M (aD w (Q.map (Nat.pow 2))) (cD w Q) i j hi hj,dN w Q j hj]
  have hlt_idx:i * N + j < M * N:=by
    calc i * N + j < i * N + N:=Nat.add_lt_add_left hj _
      _ = (i + 1) * N:=by rw [Nat.succ_mul]
      _ ≤ M * N:=Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])):=by
    cases hu:u
    · simp only [vw',hu,Bool.cond_false,Bool.false_eq_true,↓reduceIte]
      rw [hall,dP hvw hlt_idx,etv]
    · simp only [vw',hu,Bool.cond_true,↓reduceIte];exact etv
  refine ⟨etu,etv',?_⟩
  cases u
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_false,aF,etu,etv']
    simp only [Bool.false_eq_true,↓reduceIte]
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_true,cF,etu,etv']
    simp only [↓reduceIte]
theorem eP (u:Bool) (P Q:List Nat) : ∀ (ws:List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws,cY u P Q x) →
    au u P Q ((aR ws).headD 0) (ws.map Prod.fst)
  | [],_=>d5 u P Q
  | x :: xs,hxs=>by
    have ih:=eP u P Q xs (fun y hy=>hxs y (List.mem_cons_of_mem _ hy))
    have hx:=bu (hxs x (List.mem_cons_self ..))
    unfold aR
    cases hs:aR xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz:Nat.lor x.2.2.2 0 = x.2.2.2:=Nat.eq_of_testBit_eq fun i=>by rw [bD,Nat.zero_testBit,Bool.or_false]
      rw [List.headD_cons,List.map_cons,← hlz,← List.singleton_append]
      exact aP hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons,List.singleton_append] using aP hx ih
theorem d6 {u:Bool} {P Q:List Nat} {z kz:Nat}
    (hk_lt:kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi:i < P.length) (_hj:j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    au u P Q kz [z]:=by
  refine ⟨hk_lt,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw;subst hw
  have eb:=hz_bit i j hi hj
  rw [hm] at eb
  cases hu:u <;> simp only [hu,ite_true,ite_false,Bool.false_eq_true] at eb ⊢
  · cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at eb;exact eb))
  · cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at eb;exact eb))
theorem e9 {u:Bool} {P Q:List Nat} {z uz vz:Nat}
    (hu_lt:uz < 2 ^ (P.length * Q.length)) (hv_lt:vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi:i < P.length) (_hj:j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    au u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z]:=by
  set K:=P.length * Q.length
  have hk_lt:(bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K:=by
    cases u
    · exact Nat.and_lt_two_pow _ dO
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw;subst hw
  obtain ⟨eu,ev⟩:=hz_bit i j hi hj
  have hlt_idx:i * Q.length + j < K:=by
    calc i * Q.length + j < i * Q.length + Q.length:=Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length:=by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length:=Nat.mul_le_mul_right Q.length hi
  cases hu:u <;> simp only [hu,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_false,ite_true] at hm ⊢
  · rw [aF,dP hv_lt hlt_idx,eu,ev] at hm
    cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm;exact hm))
  · rw [cF,eu,ev] at hm
    cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm;exact hm))
theorem bj (al:List Nat) (a b z:Nat) (ja jb:Bool) :
    ((al ++ z :: aJ ja a (aJ jb b [])).map W).toFinset = (bF al a b z ja jb).toFinset:=by
  ext v;cases ja <;> cases jb <;> simp only [bF,aJ,Bool.false_eq_true,ite_true,ite_false,List.map_append,List.map_cons,List.map_nil,List.toFinset_append,List.toFinset_cons,List.toFinset_nil,Finset.mem_union,Finset.mem_insert,Finset.notMem_empty,or_false] <;> simp only [or_comm,or_left_comm,or_assoc]
theorem c7 {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
    {az:List (List Nat)} {ct:Index bU} {nx:Index (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {m:Nat} {X aH hs hs' : List Nat} {extra:List Nat}
    (ht:aC u R T0 t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = az) (hn : ∀ sx ∈ az,an u (W T0) k (sx.map W).toFinset)
    (ho4:fp u o = true) (nk:(bF (X ++ aH) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ bf (X ++ aH) a b (nb o a b) ja jb,x < 2 ^ 64)
    (rlen_eq:s.length - 2 = (X ++ aH).length) (hfit:(X ++ aH).length + (bl ja + bl jb) ≤ k)
    (hmc:au u t.mts t.xts m ((X ++ aH) ++ extra))
    (hefin:(((X ++ aH) ++ extra).map W).toFinset = (bF (X ++ aH) a b (nb o a b) ja jb).toFinset)
    (hbr:c6 u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) az.length ct (bz (t.kws.map bG)) t.perms nx
      X aH a b (nb o a b) ja jb m hs = some hs') :
    an u (W T0) k (bF (X ++ aH) a b (nb o a b) ja jb).toFinset:=by
  unfold c6 at hbr
  cases hc:Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc,Bool.false_eq_true,↓reduceIte] at hbr
    cases hs with
    | nil=>cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi:eZ u k t.cuts.length (t.cuts.length + t.kws.length) az.length ct (bz (t.kws.map bG)) t.perms nx (X ++ aH) a b (nb o a b) ja jb h
      · rw [hi] at hbr;cases hbr
      · exact ge ht hct hnx hn ho4 nk sub hi
  · simp only [Bool.or_eq_true,Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso;rw [Nat.blt_eq] at hsz;change k < s.length - 2 + (bl ja + bl jb) at hsz;rw [rlen_eq] at hsz;omega
    · rw [← hefin];exact d4 ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem eU {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
    {az:List (List Nat)} {ct:Index bU} {nx:Index (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {cQ dV aw kz:Nat} {X aH hs hs' : List Nat}
    (ht:aC u R T0 t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = az) (hn : ∀ sx ∈ az,an u (W T0) k (sx.map W).toFinset)
    (ndW:(s.map W).Nodup) (hlt_s : ∀ x ∈ s,x < 2 ^ 64) (ho4:aN u o)
    (hperm:(a :: b :: (X ++ aH)).Perm s)
    (hfit:(X ++ aH).length + (bl ja + bl jb) ≤ k)
    (ha_lt:a < 2 ^ 64) (hb_lt:b < 2 ^ 64)
    (hfresh:W (nb o a b) ∉ s.map W)
    (hkR:au u t.mts t.xts aw (X ++ aH))
    (hka:au u t.mts t.xts cQ [a]) (hkb:au u t.mts t.xts dV [b])
    (hkz:au u t.mts t.xts kz [nb o a b])
    (hchk:aS u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) az.length ct (bz (t.kws.map bG)) t.perms nx
      a b (nb o a b) cQ dV aw kz X aH hs = some hs') :
    an u (W T0) k (bF (X ++ aH) a b (nb o a b) ja jb).toFinset:=by
  have _:=R
  set z:=nb o a b
  have opk:fp u o = true:=by
    cases u
    · rcases ho4 with h | ⟨h,_⟩
      · simpa only [fp,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp:((a :: b :: (X ++ aH)).map W).Nodup:=(hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
  have nk:(bF (X ++ aH) a b z ja jb).Nodup:=by
    have n1:=cI jb (W b) _ ndp.2.2 ndp.2.1
    have n2:W a ∉ aJ jb (W b) ((X ++ aH).map W):=by
      cases jb
      · exact ndp.1.2
      · simp only [aJ,ite_true,List.mem_cons,not_or];exact ndp.1
    refine List.nodup_cons.mpr ⟨?_,cI ja _ _ n1 n2⟩
    intro hm;apply hfresh
    have sub:W z ∈ (a :: b :: (X ++ aH)).map W:=by
      rcases dc hm with h | h
      · rw [h];exact List.mem_cons_self ..
      · rcases dc h with h | h
        · rw [h];exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ bf (X ++ aH) a b z ja jb,x < 2 ^ 64:=by
    intro x hx'
    rcases gg hx' with rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ | hx'
    · have la:Nat.land a b < 2 ^ 64:=Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z,nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold aS at hchk
  dsimp only at hchk
  have rlen_eq:s.length - 2 = (X ++ aH).length:=by
    have hp:=hperm.length_eq;simp only [List.length_cons] at hp;omega
  set aG:=2 ^ (t.mts.length * t.xts.length) - 1
  set n0:=t.cuts.length
  set n1:=t.cuts.length + t.kws.length
  set nl:=az.length
  set cuts:=ct
  set aQ:=bz (t.kws.map bG)
  set m0:=Nat.lor aw kz
  cases h1:c6 u aG k (s.length - 2) n0 n1 nl cuts aQ t.perms nx X aH a b z true true (Nat.lor m0 (Nat.lor cQ dV)) hs with
  | none=>rw [h1] at hchk;cases hchk
  | some hs1 =>
    rw [h1] at hchk;dsimp only at hchk
    cases h2:c6 u aG k (s.length - 2) n0 n1 nl cuts aQ t.perms nx X aH a b z true false (Nat.lor m0 cQ) hs1 with
    | none=>rw [h2] at hchk;cases hchk
    | some hs2 =>
      rw [h2] at hchk;dsimp only at hchk
      cases h3:c6 u aG k (s.length - 2) n0 n1 nl cuts aQ t.perms nx X aH a b z false true (Nat.lor m0 dV) hs2 with
      | none=>rw [h3] at hchk;cases hchk
      | some hs3 =>
        rw [h3] at hchk;dsimp only at hchk
        cases ja <;> cases jb
        · exact c7 ht hct hnx hn opk nk sub rlen_eq hfit (aP hkR hkz) (bj (X ++ aH) a b z false false) hchk
        · exact c7 ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aP (aP hkR hkz) hkb;rwa [List.append_assoc] at h) (bj (X ++ aH) a b z false true) h3
        · exact c7 ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aP (aP hkR hkz) hka;rwa [List.append_assoc] at h) (bj (X ++ aH) a b z true false) h2
        · exact c7 ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aP (aP hkR hkz) (aP hka hkb);rwa [List.append_assoc] at h) (bj (X ++ aH) a b z true true) h1
theorem fT {u:Bool} {R:List Nat} {T:Nat} {t:Tabs} {k:Nat}
    {az:List (List Nat)} {ct:Index bU} {nx:Index (List Nat)} {s:List Nat} {a ua va cQ b ub vb dV aw o:Nat} {ja jb:Bool}
    {X aH hs hs_out:List Nat}
    (ht:aC u R T t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = az) (hn : ∀ sx ∈ az,an u (W T) k (sx.map W).toFinset)
    (ndW:(s.map W).Nodup) (hlt_s : ∀ x ∈ s,x < 2 ^ 64) (ho4:aN u o)
    (hperm:(a :: b :: (X ++ aH)).Perm s) (hfit:(X ++ aH).length + (bl ja + bl jb) ≤ k)
    (ha:cY u t.mts t.xts (a,ua,va,cQ)) (hb:cY u t.mts t.xts (b,ub,vb,dV))
    (hkR:au u t.mts t.xts aw (X ++ aH))
    (hfresh:W (nb o a b) ∉ s.map W) (hnot0:W (nb o a b) ≠ zero) (hnot1:W (nb o a b) ≠ dm)
    (hpk:bH u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) az.length ct (bz (t.kws.map bG)) t.perms nx
      s a ua va cQ b ub vb dV aw X aH hs = some hs_out) :
    an u (W T) k (bF (X ++ aH) a b (nb o a b) ja jb).toFinset:=by
  have chk1:=fun hs1 hs2 kz hkz hchk =>
    eU ht hct hnx hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (bu ha) (bu hb) (kz:=kz) hkz (hs:=hs1) (hs' := hs2) hchk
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
        else aS false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) az.length ct (bz (t.kws.map bG)) t.perms nx
          a b (Nat.land a b) cQ dV aw (Nat.land (Nat.land ua ub) (Nat.lor va vb)) X aH hs) with
    | none=>rw [hr0] at hpk;cases hpk
    | some hs1 =>
      rw [hr0] at hpk;dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf,_⟩
      · have ho01:o = 0 ∨ o = 1:=by omega
        rcases ho01 with rfl | rfl
        · have hns:=bn hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bC || mem1 (Nat.land a b) s) = false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
          have hkz:=d6 (u:=false) (z:=nb 0 a b) (kz:=Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj=>by
            rw [aF,aF,bD,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [aF,aF];cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns:=bn hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bC || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
          have hkz:=d6 (u:=false) (z:=nb 1 a b) (kz:=Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj=>by
            rw [aF,bD,aF,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [bD,bD];cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0:(if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bC || mem1 (Nat.land a b) s then some hs
        else aS true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) az.length ct (bz (t.kws.map bG)) t.perms nx
          a b (Nat.land a b) cQ dV aw (Nat.xor (Nat.land ua ub) (Nat.land va vb)) X aH hs) with
    | none=>rw [hr0] at hpk;cases hpk
    | some hs1 =>
      rw [hr0] at hpk;dsimp only at hpk
      cases hr1:(if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bC || mem1 (Nat.lor a b) s then some hs1
          else aS true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) az.length ct (bz (t.kws.map bG)) t.perms nx
            a b (Nat.lor a b) cQ dV aw (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) X aH hs1) with
      | none=>rw [hr1] at hpk;cases hpk
      | some hs2 =>
        rw [hr1] at hpk;dsimp only at hpk
        cases hr2:(if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) bC || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else aS true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) az.length ct (bz (t.kws.map bG)) t.perms nx
              a b (Nat.xor a (Nat.land a b)) cQ dV aw (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) X aH hs2) with
        | none=>rw [hr2] at hpk;cases hpk
        | some hs3 =>
          rw [hr2] at hpk;dsimp only at hpk
          have ho03:o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3:=by rcases ho4 with h | ⟨_,h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns:=bn hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bC || mem1 (Nat.land a b) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
            have hkz:=e9 (u:=true) (z:=nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj=>by
              dsimp only;rw [Nat.testBit_and,Nat.testBit_and,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [aF,aF];exact ⟨rfl,rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns:=bn hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bC || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr1
            have hkz:=e9 (u:=true) (z:=nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj=>by
              dsimp only;rw [Nat.testBit_or,Nat.testBit_or,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [bD,bD];exact ⟨rfl,rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns:=bn hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) bC || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr2
            have hkz:=e9 (u:=true) (z:=nb 2 a b) (@ce ua ub _ ha.1) (@ce va vb _ ha.2.1) (fun i j hi hj=>by
              rw [bJ,bJ,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [cF,aF,cF,aF]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns:=bn hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) bC || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
            have hkz:=e9 (u:=true) (z:=nb 3 a b) (@ce ub ua _ hb.1) (@ce vb va _ hb.2.1) (fun i j hi hj=>by
              rw [bJ,bJ,hb_u i j hi hj,ha_u i j hi hj,hb_v i j hi hj,ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [cF,aF,cF,aF]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem gF {u:Bool} {aG k rlen n0 n1 nl:Nat} {cuts:Index bU} {aQ:Index ic}
    {perms:List (List Nat)} {nx:Index (List Nat)} {s:List Nat} {P Q:List Nat}
    {a ua va cQ:Nat} :
    ∀ (ws:List (Nat × Nat × Nat × Nat)) (wsWs X:List Nat) (aT:Nat) (hs hs_out:List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws,cY u P Q x) → au u P Q aT X →
    gd u aG k rlen n0 n1 nl cuts aQ perms nx s a ua va cQ X ws wsWs (aR ws) aT hs = some hs_out →
    ∀ w ∈ ws,∃ (pW bW:List Nat) (aw:Nat) (hs' hs_r:List Nat),
      (w.1 :: (pW ++ bW)).Perm (X ++ ws.map Prod.fst) ∧
      au u P Q aw (pW ++ bW) ∧
      bH u aG k rlen n0 n1 nl cuts aQ perms nx s a ua va cQ w.1 w.2.1 w.2.2.1 w.2.2.2 aw pW bW hs' = some hs_r:=by
  intro ws
  induction ws with
  | nil=>intro _ _ _ _ _ _ _ _ _ w hw;cases hw
  | cons hd tl ih =>
    intro wsWs X aT hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil=>cases hwsWs
    | cons b0 tlWs =>
      have htlWs:tlWs = tl.map Prod.fst:=(List.cons.inj hwsWs).2
      have hhd:cY u P Q hd:=hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl,cY u P Q x:=fun x hx=>hws x (List.mem_cons_of_mem _ hx)
      have hsuf:=eP u P Q tl htl
      unfold gd at hgo
      cases hst:aR tl with
      | nil =>
        have : ∀ l:List (Nat × Nat × Nat × Nat),aR l ≠ []:=fun l=>by
          cases l with | nil=>decide | cons hd tl=>unfold aR;cases aR tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq:aR (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs:=by
          unfold aR;rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov:au u P Q sf (tl.map Prod.fst):=by simp only [hst,List.headD_cons] at hsuf;exact hsuf
        have hkR:=aP hkP hsf_cov
        cases hpk_eq:bH u aG k rlen n0 n1 nl cuts aQ perms nx s a ua va cQ hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor aT sf) X tlWs hs with
        | none=>rw [hpk_eq] at hgo;cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo;dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨X,tlWs,Nat.lor aT sf,hs,hs1,?_,?_,hpk_eq⟩
            · rw [htlWs,List.map_cons];exact List.perm_middle.symm
            · rw [htlWs];exact hkR
          · have hkP' : au u P Q (Nat.lor aT hd.2.2.2) (hd.1 :: X):=by
              have hc:=aP (bu hhd) hkP
              rwa [show Nat.lor hd.2.2.2 aT = Nat.lor aT hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : gd u aG k rlen n0 n1 nl cuts aQ perms nx s a ua va cQ (hd.1 :: X) tl tlWs (aR tl) (Nat.lor aT hd.2.2.2) hs1 = some hs_out:=by
              rw [hst];exact hgo
            obtain ⟨pW,bW,aw,hs',hs_r,hp',hk',hpk'⟩:=ih tlWs (hd.1 :: X) (Nat.lor aT hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW,bW,aw,hs',hs_r,hp'.trans ?_,hk',hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem jE {u:Bool} {aG k rlen n0 n1 nl:Nat} {cuts:Index bU} {aQ:Index ic}
    {perms:List (List Nat)} {nx:Index (List Nat)} {s:List Nat} {P Q:List Nat} :
    ∀ (ws:List (Nat × Nat × Nat × Nat)) (wsWs X:List Nat) (aT:Nat) (hs hs_out:List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws,cY u P Q x) → au u P Q aT X →
    hR u aG k rlen n0 n1 nl cuts aQ perms nx s X ws wsWs (aR ws) aT hs = some hs_out →
    ∀ x ∈ ws,∀ y ∈ ws,x.1 ≠ y.1 →
      (∃ (pW bW:List Nat) (aw:Nat) (hs' hs_r:List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (X ++ ws.map Prod.fst) ∧
        au u P Q aw (pW ++ bW) ∧
        bH u aG k rlen n0 n1 nl cuts aQ perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 aw pW bW hs' = some hs_r) ∨
      (∃ (pW bW:List Nat) (aw:Nat) (hs' hs_r:List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (X ++ ws.map Prod.fst) ∧
        au u P Q aw (pW ++ bW) ∧
        bH u aG k rlen n0 n1 nl cuts aQ perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 aw pW bW hs' = some hs_r):=by
  intro ws
  induction ws with
  | nil=>intro _ _ _ _ _ _ _ _ _ x hx;cases hx
  | cons hd tl ih =>
    intro wsWs X aT hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil=>cases hwsWs
    | cons a0 tlWs =>
      have htlWs:tlWs = tl.map Prod.fst:=(List.cons.inj hwsWs).2
      have hhd:cY u P Q hd:=hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl,cY u P Q z:=fun z hz=>hws z (List.mem_cons_of_mem _ hz)
      unfold hR at hgo
      cases hst:aR tl with
      | nil =>
        have : ∀ l:List (Nat × Nat × Nat × Nat),aR l ≠ []:=fun l=>by
          cases l with | nil=>decide | cons hd tl=>unfold aR;cases aR tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq:aR (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs:=by
          unfold aR;rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0:gd u aG k rlen n0 n1 nl cuts aQ perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 X tl tlWs (sf :: sfs) aT hs with
        | none=>rw [hbk0] at hgo;cases hgo
        | some hs1 =>
          rw [hbk0] at hgo;dsimp only at hgo
          have hbk:gd u aG k rlen n0 n1 nl cuts aQ perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 X tl tlWs (aR tl) aT hs = some hs1:=by
            rw [hst];exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW,bW,aw,hs',hs_r,hp',hk',hpk'⟩:=gF tl tlWs X aT hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW,bW,aw,hs',hs_r,(List.Perm.cons x.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons];exact List.perm_middle.symm
          · obtain ⟨pW,bW,aw,hs',hs_r,hp',hk',hpk'⟩:=gF tl tlWs X aT hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW,bW,aw,hs',hs_r,(List.Perm.cons y.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons];exact List.perm_middle.symm
          · have hkP' : au u P Q (Nat.lor aT hd.2.2.2) (hd.1 :: X):=by
              have hc:=aP (bu hhd) hkP
              rwa [show Nat.lor hd.2.2.2 aT = Nat.lor aT hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : hR u aG k rlen n0 n1 nl cuts aQ perms nx s (hd.1 :: X) tl tlWs (aR tl) (Nat.lor aT hd.2.2.2) hs1 = some hs_out:=by rw [hst];exact hgo
            have res:=ih tlWs (hd.1 :: X) (Nat.lor aT hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm:((hd.1 :: X) ++ tl.map Prod.fst).Perm (X ++ (hd :: tl).map Prod.fst):=by
              rw [List.map_cons];exact List.perm_middle.symm
            rcases res with ⟨pW,bW,aw,hs',hs_r,hp',hk',hpk'⟩ | ⟨pW,bW,aw,hs',hs_r,hp',hk',hpk'⟩
            · exact Or.inl ⟨pW,bW,aw,hs',hs_r,hp'.trans hm,hk',hpk'⟩
            · exact Or.inr ⟨pW,bW,aw,hs',hs_r,hp'.trans hm,hk',hpk'⟩
theorem nt {u R T E t k az s hs hs_out} {ct:Index bU} {nx:Index (List Nat)} (hB:bq T R E = true) (ht:aC u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = az)
    (hn : ∀ sx ∈ az,an u (W T) k (sx.map W).toFinset)
    (h:ku u T k t.cuts.length (t.cuts.length + t.kws.length) az.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aX t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (bz (t.kws.map bG)) t.perms nx s hs = some hs_out) :
    an u (W T) (k + 1) (s.map W).toFinset:=by
  have b:=bS hB
  unfold ku at h
  dsimp only at h
  cases hpre:mD s && !(mem1 T s)
  · simp only [hpre,Bool.not_false,↓reduceIte] at h;cases h
  · simp only [hpre,Bool.not_true,Bool.false_eq_true,↓reduceIte] at h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at hpre
    obtain ⟨ha,hT⟩:=hpre
    obtain ⟨nd,ndW⟩:=hH ha
    have lt:=(ig ha).2
    have hTm:W T ∉ s.map W:=by
      intro hm;obtain ⟨x,hx,e⟩:=List.mem_map.mp hm
      have:=kB (lt x hx) b.1 e;subst this
      have:mem1 x s = true:=List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
      rw [hT] at this;exact Bool.noConfusion this
    let cU:=s.map (nB u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (aX t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst:cU.map Prod.fst = s:=by
      rw [List.map_map];exact (List.map_congr_left fun _ _=>rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ cU,cY u t.mts t.xts x:=by
      intro x hx
      obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hx
      exact ky u t.mts t.xts (lt w hw)
    apply hK ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop dR
    obtain ⟨a,ham,rfl⟩:=List.mem_map.mp ha'
    obtain ⟨c,hcm,rfl⟩:=List.mem_map.mp hb'
    have hac:a ≠ c:=fun h=>hab (by rw [h])
    have ha_ex : ∃ xa ∈ cU,xa.1 = a:=by
      rw [← hfst] at ham
      obtain ⟨xa,hxa,e⟩:=List.mem_map.mp ham
      exact ⟨xa,hxa,e⟩
    have hc_ex : ∃ xc ∈ cU,xc.1 = c:=by
      rw [← hfst] at hcm
      obtain ⟨xc,hxc,e⟩:=List.mem_map.mp hcm
      exact ⟨xc,hxc,e⟩
    obtain ⟨xa,hxa,exa⟩:=ha_ex
    obtain ⟨xc,hxc,exc⟩:=hc_ex
    have hne_xc:xa.1 ≠ xc.1:=by rw [exa,exc];exact hac
    have allM_eq:Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1:=rfl
    have hgo' : hR u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) az.length ct (bz (t.kws.map bG)) t.perms nx
        s [] cU s (aR cU) 0 hs = some hs_out:=by rw [← allM_eq];exact h
    have hpairs:=jE cU s [] 0 hs hs_out hfst.symm hwinfo (d5 u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW aw hs' hs_r o ja jb},
        cY u t.mts t.xts (p1,u1,v1,k1) → cY u t.mts t.xts (p2,u2,v2,k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        au u t.mts t.xts aw (pW ++ bW) →
        bH u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) az.length ct (bz (t.kws.map bG)) t.perms nx
          s p1 u1 v1 k1 p2 u2 v2 k2 aw pW bW hs' = some hs_r →
        aN u o → W (nb o p1 p2) = bB d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        an u (W T) k (bF (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset:=by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW aw hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact fT ht hct hnx hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW,bW,aw,hs',hs_r,hperm,hkR,hpk⟩ | ⟨pW,bW,aw,hs',hs_r,hperm,hkR,hpk⟩
    · rw [hfst,List.nil_append,exa,exc] at hperm
      rw [exa,exc] at hpk
      have rp:(((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W):=by
        have e1:=(hperm.map W).erase (W a);simp only [List.map_cons,List.erase_cons_head] at e1
        have e2:=e1.erase (W c);simp only [List.erase_cons_head] at e2;exact e2.symm
      have lenr:(((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length:=by rw [rp.length_eq,List.length_map]
      have fits:(pW ++ bW).length + (bl ka + bl kb) ≤ k:=by
        have h:=dR;unfold bd at h
        cases ka <;> cases kb <;> simp only [aJ,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have r:=runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (ie d a c) fits
      have e:(bd (s.map W) (W a) (W c) d ka kb).toFinset = (bF (pW ++ bW) a c (nb d a c) ka kb).toFinset:=by
        unfold bd bF;rw [ie];ext v;cases ka <;> cases kb <;> simp only [aJ,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff]
      rw [e];exact r
    · rw [hfst,List.nil_append,exa,exc] at hperm
      rw [exa,exc] at hpk
      have rp:(((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W):=by
        have e:=((List.Perm.swap _ _ _).trans hperm).map W
        have e1:=e.erase (W a);simp only [List.map_cons,List.erase_cons_head] at e1
        have e2:=e1.erase (W c);simp only [List.erase_cons_head] at e2;exact e2.symm
      have lenr:(((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length:=by rw [rp.length_eq,List.length_map]
      have fits:(pW ++ bW).length + (bl kb + bl ka) ≤ k:=by
        have h:=dR;unfold bd at h
        cases ka <;> cases kb <;> simp only [aJ,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have hfl:=hL hd
      have r:=runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [ie];exact (fy hd _ _).symm) fits
      have e:(bd (s.map W) (W a) (W c) d ka kb).toFinset = (bF (pW ++ bW) c a (nb (dr d) c a) kb ka).toFinset:=by
        unfold bd bF;rw [ie,fy hd];ext v;cases ka <;> cases kb <;> simp only [aJ,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff,or_left_comm]
      rw [e];exact r
theorem db {u R T E t k az} {ct:Index bU} {nx:Index (List Nat)} (hB:bq T R E = true) (ht:aC u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = az)
    (hn : ∀ sx ∈ az,an u (W T) k (sx.map W).toFinset) :
    ∀ (Ws:List (List Nat)) (hs:List Nat),
    cl u T k t.cuts.length (t.cuts.length + t.kws.length) az.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aX t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (bz (t.kws.map bG)) t.perms nx Ws hs = true →
    cq u T (k + 1) Ws
  | [],_,_,_,h=>by cases h
  | s :: ss,hs,hl,st,hst=>by
    unfold cl at hl
    cases h1:ku u T k t.cuts.length (t.cuts.length + t.kws.length) az.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aX t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        ct (bz (t.kws.map bG)) t.perms nx s hs with
    | none=>rw [h1] at hl;cases hl
    | some hs' =>
      rw [h1] at hl;dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact nt hB ht hct hnx hn h1
      · exact db hB ht hct hnx hn ss hs' hl st hst
def ik (t:Tabs) (n0 n1 bZ M N be cv aG:Nat) (PM QM:List Nat):Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq be (Nat.pow 2 t.xts.length) &&
  Nat.beq bZ (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq cv (aX t.xts.length t.mts.length) &&
  Nat.beq aG (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def eS (u:Bool) (R:List Nat) (T:Nat) (E:List (Nat × Nat × Nat)) (t:Tabs)
    (n0 n1 bZ M N be cv aG:Nat) (PM QM:List Nat) (cuts:Index bU) (aQ:Index ic):Prop :=
  bq T R E = true ∧ aC u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  be = Nat.pow 2 t.xts.length ∧
  bZ = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  cv = aX t.xts.length t.mts.length ∧
  aG = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  Index.flatten cuts = t.cuts ∧ aQ = bz (t.kws.map bG)
theorem ab {u R T E t n0 n1 bZ M N be cv aG PM QM cuts} (hB:bq T R E = true) (ht:aC u R T t)
    (hf:Index.flatten cuts = t.cuts)
    (hc:ik t n0 n1 bZ M N be cv aG PM QM = true) :
    eS u R T E t n0 n1 bZ M N be cv aG PM QM cuts (bz (t.kws.map bG)):=by
  simp only [ik,Bool.and_eq_true,beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,hM⟩,hN⟩,hpow⟩,hblk⟩,hrep⟩,hall⟩,hPM⟩,hQM⟩:=hc
  exact ⟨hB,ht,Nat.eq_of_beq_eq_true h0,Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM,Nat.eq_of_beq_eq_true hN,Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk,Nat.eq_of_beq_eq_true hrep,Nat.eq_of_beq_eq_true hall,
    hPM,hQM,hf,rfl⟩
theorem dS {u R T E t k az Wpart n0 n1 nl bZ M N be cv aG PM QM cuts aQ} {nx:Index (List Nat)}
    (hs:List Nat) (hC:eS u R T E t n0 n1 bZ M N be cv aG PM QM cuts aQ)
    (hI:cq u T k az) (hnl:nl = az.length) (hnx:(Index.flatten nx) = az)
    (h:cl u T k n0 n1 nl bZ be cv aG PM QM cuts aQ t.perms nx Wpart hs = true) :
    cq u T (k + 1) Wpart:=by
  obtain ⟨hB,ht,e0,e1,_eM,_eN,epow,eblk,erep,eall,ePM,eQM,ecuts,ekwms⟩:=hC
  subst e0 e1 epow eblk erep eall ePM eQM ekwms hnl
  exact db hB ht ecuts hnx hI Wpart hs h
def kC (T:Nat) (x:Fin 6 → Bool):Bool:=T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def ko (T:Nat):Nat:=if T.testBit 0 then T ^^^ bC else T
def ay:List aM:=bh [0,1,2,3,4,5]
def ci (r:aV) (i:Fin 6):Bool:=bit r (ay.getD i.val zero)
theorem kx:List.ofFn (fun i:Fin 6=>ay.getD i.val zero) = ay:=rfl
theorem ks (r:aV):List.ofFn (ci r) = ay.map (bit r):=by rw [← kx,List.map_ofFn];rfl
theorem jB : ∀ p:Fin 64,PEqualNP.MetaComplexity.tableIndex (fun i:Fin 6=>(p:Nat).testBit i) = p:=by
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
theorem eO (r:aV) (i:Fin 6):ci r i = r.val.testBit i.val:=by
  match i with
  | ⟨0,_⟩=>exact (aB r (xN 0)).trans (eR 0 r)
  | ⟨1,_⟩=>exact (aB r (xN 1)).trans (eR 1 r)
  | ⟨2,_⟩=>exact (aB r (xN 2)).trans (eR 2 r)
  | ⟨3,_⟩=>exact (aB r (xN 3)).trans (eR 3 r)
  | ⟨4,_⟩=>exact (aB r (xN 4)).trans (eR 4 r)
  | ⟨5,_⟩=>exact (aB r (xN 5)).trans (eR 5 r)
theorem ia (r:aV):PEqualNP.MetaComplexity.tableIndex (ci r) = r.val:=by
  have he:ci r = fun i:Fin 6=>r.val.testBit i.val:=funext (eO r)
  rw [he];exact jB r
theorem fY (T:Nat) : ∀ r:aV,bit r (W T) = kC T (ci r):=by
  intro r;rw [aB];simp only [kC,ia]
theorem hF (C:Circuit) (h:PEqualNP.MetaComplexity.FanInTwo C) (i:Nat) (r:aV) :
    bit r ((bQ C.gates ay).getD i zero) = (C.wires (List.ofFn (ci r))).getD i false:=by
  rw [← ii,eY _ _ _ (fun g hg=>(h g hg).1),ks];rfl
def hA (b0 b1 b2 b3 b4 b5:Bool):aV :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64,Nat.mod_lt _ (by decide)⟩
theorem fs (b0 b1 b2 b3 b4 b5:Bool) (i:Fin 6) :
    ci (hA b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0,_⟩=>b0 | ⟨1,_⟩=>b1 | ⟨2,_⟩=>b2 | ⟨3,_⟩=>b3 | ⟨4,_⟩=>b4 | ⟨5,_⟩=>b5):=by
  rw [eO]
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
theorem fU (x:Fin 6 → Bool) :
    ci (hA (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x:=by
  funext i;rw [fs]
  match i with
  | ⟨0,_⟩=>rfl | ⟨1,_⟩=>rfl | ⟨2,_⟩=>rfl | ⟨3,_⟩=>rfl | ⟨4,_⟩=>rfl | ⟨5,_⟩=>rfl
theorem fZ {C:Circuit} {T:Nat} (h:PEqualNP.MetaComplexity.FanInTwo C)
    (heq:((bQ C.gates ay).getD C.output zero == W T) = true) :
    ∀ x:Fin 6 → Bool,C.eval (List.ofFn x) = kC T x:=by
  have heq' : (bQ C.gates ay).getD C.output zero = W T:=eq_of_beq heq
  intro x
  rw [← fU x]
  change (C.wires (List.ofFn (ci (hA (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← hF C h C.output (hA (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)),heq',fY]
theorem jy {T_raw:Nat} {E} (hB:bq (if T_raw.testBit 0 then T_raw ^^^ bC else T_raw) [0,1,2,3,4,5] E = true)
    (u:Bool) (C:Circuit) (legal:PEqualNP.MetaComplexity.FanInTwo C)
    (mono:u = false → ∀ g ∈ C.gates,aW g = false)
    (h0:T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x:Fin 6 → Bool,C.eval (List.ofFn x) = kC T_raw x) :
    ∃ k,k ≤ C.gates.countP (fun g => !aW g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ bC else T_raw)) k ay.toFinset:=by
  let Tp:=if T_raw.testBit 0 then T_raw ^^^ bC else T_raw
  have b:=bS hB
  have goalEq:(bQ C.gates ay).getD C.output zero = W T_raw:=by
    apply BitVec.eq_of_getLsbD_eq;intro j hj;let r:aV:=⟨j,hj⟩
    exact (hF C legal C.output r).trans ((computes (ci r)).trans (fY T_raw r).symm)
  have hnorm:cw u (W T_raw) = W Tp:=by
    cases hb0:T_raw.testBit 0
    · have ht:Tp = T_raw:=by simp only [Tp,hb0,Bool.false_eq_true,ite_false]
      have hbw:bit 0 (W T_raw) = false:=(aB 0 T_raw).trans hb0
      rw [ht,gt hbw]
    · have hu:u = true:=h0.resolve_left (by rw [hb0];exact (fun hh=>Bool.noConfusion hh))
      subst hu
      have ht:Tp = T_raw ^^^ bC:=by simp only [Tp,hb0,ite_true]
      have hbw:bit 0 (W T_raw) = true:=(aB 0 T_raw).trans hb0
      rw [ht];unfold cw;simp only [hbw,Bool.true_and,ite_true]
      apply aZ;intro r;rw [cr,aB,aB]
      have hfr:bC.testBit r.val = true:=by have:=r.isLt;revert r;decide +kernel
      rw [Nat.testBit_xor,hfr];cases T_raw.testBit r.val <;> rfl
  have out:=c9 (u:=u) (bQ C.gates ay) C.output
  unfold cM at out
  rw [goalEq,hnorm] at out
  obtain ⟨k,S,hk,run,sub⟩:=jD (u:=u) C.gates ay legal mono b.2.2.2.2.2 (out.resolve_right (fun h=>h b.2.2.2.2.2))
  unfold ay at sub
  rw [g7 b.2.2.2.1] at sub
  have eq:S = ay.toFinset:=by
    ext a;constructor
    · exact fun h=>List.mem_toFinset.mpr (sub a h)
    · intro ha;obtain ⟨r,s,hd,iso⟩:=b.2.2.2.2.1 a (List.mem_toFinset.mp ha);exact dk run ay a sub r s hd iso
  exact ⟨k,hk,eq ▸ run⟩
theorem im {u:Bool} {T L:Nat} {E} (hB:bq T [0,1,2,3,4,5] E = true) (low:hG u [0,1,2,3,4,5] T L) :
    ∀ k,k < L → ¬Live u (W T) k ay.toFinset:=by
  intro k small run
  have nd:ay.Nodup:=(bS hB).2.2.1
  have steps:=fE run ay nd rfl
  obtain ⟨q,ac,built,hit,_⟩:=dx (bV (bS hB).2.2.2.2.2) steps (ay.map ag) Reach.start (fun _ h=>Or.inl h)
  have cZ:=low q ac built hit
  omega
theorem hO (g:Gate) (hg:g.op = GateOp.and ∨ g.op = GateOp.or) (a b:List Bool)
    (hle : ∀ i,a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i=>a.getD i false) = true →
    g.op.eval (g.inputs.map fun i=>b.getD i false) = true:=by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval,List.all_eq_true,List.mem_map,id_eq];rintro h1 _ ⟨i,hi,rfl⟩;exact hle i (h1 _ ⟨i,hi,rfl⟩)
  · simp only [GateOp.eval,List.any_eq_true,List.mem_map,id_eq];rintro ⟨_,⟨i,hi,rfl⟩,h1⟩;exact ⟨_,⟨i,hi,rfl⟩,hle i h1⟩
theorem bE (gs:List Gate) (hgs : ∀ g ∈ gs,g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b:List Bool) (dR:a.length = b.length) (hle : ∀ i,a.getD i false = true → b.getD i false = true) :
    ∀ i,(gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) a).getD i false = true →
    (gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) b).getD i false = true:=by
  induction gs generalizing a b with
  | nil=>exact fun i hi=>hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,dR]) ?_ i hi
    intro j hj
    by_cases hlt:j < a.length
    · have hltb:j < b.length:=dR ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hltb,← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq:j = a.length:=by by_contra hne;rw [List.getD_eq_default _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega)] at hj;exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)] at hj
      rw [dR,List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self,List.getElem_cons_zero] at hj ⊢
      exact hO g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma co (gs:List Gate)
    (legal : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs,aW g = false) :
    ∀ g ∈ gs,g.op = GateOp.and ∨ g.op = GateOp.or:=by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have:=hno g hg
    simp only [aW,h,Bool.true_eq_false] at this
private lemma dQ (gs:List Gate) (h:gs.countP aW = 1) :
    ∃ pre g post,gs = pre ++ g :: post ∧ aW g = true ∧
      (∀ x ∈ pre,aW x = false) ∧ (∀ x ∈ post,aW x = false):=by
  induction gs with
  | nil=>simp only [List.countP_nil] at h;exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg:aW g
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
      have hz0:gs.countP aW = 0:=by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx:aW x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma cK (gs:List Gate) (a:List Bool) :
    (gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) a).length = a.length + gs.length:=by
  induction gs generalizing a with
  | nil=>exact Nat.add_zero _
  | cons g gs ih=>simp only [List.foldl_cons,ih,List.length_append,List.length_cons,List.length_nil];omega
private lemma cJ (p q:Nat) (hle:p &&& q = p) :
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
private lemma d7 {wa wb:List Bool} {va vb:Bool} (dR:wa.length = wb.length)
    (hle : ∀ i,wa.getD i false = true → wb.getD i false = true) (hveq:va = vb) :
    ∀ i,(wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true:=by
  intro i hi
  by_cases hlt:i < wa.length
  · have hltb:i < wb.length:=dR ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hltb,← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq:i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)] at hi
      rw [dR,List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)]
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
private lemma eV (gs:List Gate) :
    gs.countP aW + gs.countP (fun q => !aW q) = gs.length:=by
  induction gs with
  | nil=>exact rfl
  | cons g gs ih =>
    rw [List.countP_cons,List.countP_cons]
    cases aW g <;> simp only [Bool.false_eq_true,Bool.not_false,Bool.not_true,ite_true,ite_false,List.length_cons] <;> omega
def mB (T p0 p1 p2 p3:Nat):Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
theorem dw {T Tp V p0 p1 p2 p3:Nat} {E} (hTp:Nat.beq (ko T) Tp = true)
    (hnm:mB T p0 p1 p2 p3 = true)
    (hB:bq Tp [0,1,2,3,4,5] E = true)
    (hf:hG true [0,1,2,3,4,5] Tp (V - 2))
    {t:Nat} (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (kC T) t) (hlt:t < V):False:=by
  classical
  have hTpEq:(if T.testBit 0 then T ^^^ bC else T) = Tp:=Nat.eq_of_beq_eq_true hTp
  have hB' : bq (if T.testBit 0 then T ^^^ bC else T) [0,1,2,3,4,5] E = true:=hTpEq.symm ▸ hB
  simp only [mB,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0,hp1⟩,hp2⟩,hp3⟩,h01'⟩,h12'⟩,h23'⟩,ht0⟩,ht1⟩,ht2⟩,ht3⟩:=hnm
  have h01:p0 &&& p1 = p0:=Nat.eq_of_beq_eq_true h01'
  have h12:p1 &&& p2 = p1:=Nat.eq_of_beq_eq_true h12'
  have h23:p2 &&& p3 = p2:=Nat.eq_of_beq_eq_true h23'
  obtain ⟨C,legal,hs,correct⟩:=h
  change C.gates.length ≤ t at hs
  have twoNots:2 ≤ C.gates.countP aW:=by
    by_contra hlt2
    have hle1:C.gates.countP aW ≤ 1:=by omega
    let x:=fun p:Nat=>List.ofFn fun i:Fin 6=>p.testBit i
    have eval_bit : ∀ (p:Nat) (hp:p < 64),C.eval (x p) = T.testBit p:=by
      intro p hp
      rw [correct];unfold kC;have:=jB ⟨p,hp⟩;simp only at this;rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP aW) with h0 | hpos
    · have hno : ∀ g ∈ C.gates,aW g = false:=fun g hg=>Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw:(C.wires (x p1)).getD C.output false = true :=
        bE C.gates (co C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (cJ p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0:C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
    · have h1:C.gates.countP aW = 1:=by omega
      obtain ⟨pre,g,post,eqg,hgnot,hpre,hpost⟩:=dQ C.gates h1
      have lgpre : ∀ q ∈ pre,q.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq=>legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost : ∀ q ∈ post,q.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq=>legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop:g.op = GateOp.not:=by cases hgo:g.op <;> simp only [aW,hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
      let stepW:=fun (w:List Bool) (q:Gate)=>w ++ [q.op.eval (q.inputs.map fun j=>w.getD j false)]
      let preW:=fun p:Nat=>pre.foldl stepW (x p)
      let gval:=fun p:Nat=>g.op.eval (g.inputs.map fun j=>(preW p).getD j false)
      have wsplit : ∀ p:Nat,C.wires (x p) = post.foldl stepW (preW p ++ [gval p]):=by
        intro p;unfold Circuit.wires;rw [eqg,List.foldl_append,List.foldl_cons]
      have hpre01 : ∀ i,(preW p0).getD i false = true → (preW p1).getD i false = true :=
        bE pre (co pre lgpre hpre) (x p0) (x p1) rfl (cJ p0 p1 h01)
      have hpre12 : ∀ i,(preW p1).getD i false = true → (preW p2).getD i false = true :=
        bE pre (co pre lgpre hpre) (x p1) (x p2) rfl (cJ p1 p2 h12)
      have hpre23 : ∀ i,(preW p2).getD i false = true → (preW p3).getD i false = true :=
        bE pre (co pre lgpre hpre) (x p2) (x p3) rfl (cJ p2 p3 h23)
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
        have hstep23:=d7 l23 hpre23 (hv2.trans hv3.symm)
        have hw:(C.wires (x p3)).getD C.output false = true:=by
          rw [wsplit p3]
          apply bE post (co post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append,List.length_cons,List.length_nil,l23]) hstep23 C.output
          rw [← wsplit p2];exact (eval_bit p2 hp2).trans ht2
        have hq0:C.eval (x p3) = false:=(eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
      · have hv0:gval p0 = true:=ch g hgop hpre01 hv1
        have hstep01:=d7 l01 hpre01 (hv0.trans hv1.symm)
        have hw:(C.wires (x p1)).getD C.output false = true:=by
          rw [wsplit p1]
          apply bE post (co post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append,List.length_cons,List.length_nil,l01]) hstep01 C.output
          rw [← wsplit p0];exact (eval_bit p0 hp0).trans ht0
        have hq0:C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
  have hsum:=eV C.gates
  have lt:C.gates.countP (fun q => !aW q) < V - 2:=by omega
  obtain ⟨k,hk,run⟩:=jy hB' true C legal (fun h=>Bool.noConfusion h) (Or.inr rfl) correct
  exact im hB hf k (by omega) (hTpEq ▸ run)
def d2 (base:Nat):Nat → Nat → List Nat
  | 0,_=>[]
  | n + 1,w=>Nat.mod w base :: d2 base n (Nat.div w base)
def hS (base py:Nat) (pz:List Nat):List Nat :=
  pz.flatMap (d2 base py)
def fa (m i:Nat):Nat:=Nat.mod (Nat.div m (Nat.pow 16 i)) 16
def cA (c r:Nat):Bool :=
  bif Nat.blt c 2 then Nat.beq c 1
  else ft (xN (Nat.sub (Nat.div c 2) 1)) r ^^ ft c 0
def fb (m r:Nat):Nat :=
  Nat.mod ((List.range 6).foldl (fun q i =>
    q + (if cA (fa m i) r then Nat.pow 2 i else 0)) 0) 64

def dA (R:List Nat) (T:Nat) (R' : List Nat) (G d:Nat)
    (vs:List Nat) (m:Nat) (fl:Bool):Bool :=
  vs.all R.contains &&
  R.all (fun i=>let c:=fa m i
    (Nat.blt c 2 || R'.contains (Nat.sub (Nat.div c 2) 1)) &&
    (List.range 64).all (fun r=>ft (xN i) (fb m r) == cA c r)) &&
  (List.range 64).all (fun r=>let q:=fb m r;ft d q && ((ft T q ^^ fl) == ft G r))
theorem af {R T R' E' G d k vs m fl} (b:bq G R' E' = true) (lo:hG true R' G k)
    (h:dA R T R' G d vs m fl = true):cG true R T (d,k,vs,fl):=by
  have bp:=bS b
  simp only [dA,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,
    List.contains_eq_mem,List.mem_range,decide_eq_true_eq,beq_iff_eq,gC] at h
  obtain ⟨⟨hv,hm⟩,ht⟩:=h
  let f:aV → aV:=fun r=>⟨fb m r,Nat.mod_lt _ (by decide)⟩
  have hd (r:aV):bit (f r) (W d) = true:=(aB _ _).trans (ht r.val r.isLt).1
  have hs : ∀ a ∈ bh R,H true ((bh R').map ag) (ad f (ag a)):=by
    intro a ha
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    obtain ⟨hj,he⟩:=hm i hi
    let c:=fa m i
    change Nat.blt c 2 = true ∨ Nat.sub (Nat.div c 2) 1 ∈ R' at hj
    change ∀ r < 64,_ = cA c r at he
    cases hc:Nat.blt c 2 with
    | true =>
      refine Or.inr (Or.inl ⟨Nat.beq c 1,?_⟩)
      funext r
      change bit (f r) (W (xN i)) = Nat.beq c 1
      rw [aB]
      exact (he r.val r.isLt).trans (by simp only [cA,hc,Bool.cond_true])
    | false =>
      have hj' := hj.resolve_left (fun hbad=>by rw [hc] at hbad;cases hbad)
      let j:=Nat.sub (Nat.div c 2) 1
      have av:H true ((bh R').map ag) (ag (W (xN j))) :=
        Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj'))
      have e:ad f (ag (W (xN i))) = fun r=>bit r (W (xN j)) ^^ ft c 0:=by
        funext r
        change bit (f r) (W (xN i)) = (bit r (W (xN j)) ^^ ft c 0)
        rw [aB,aB]
        exact (he r.val r.isLt).trans (by simp only [cA,hc,Bool.cond_false,j,gC])
      rw [e]
      cases hp:ft c 0
      · simp only [Bool.xor_false]
        exact av
      · simp only [Bool.xor_true]
        exact bA rfl av
  have e:ad f (ag (W T)) = if fl then fx (ag (W G)) else ag (W G):=by
    funext r
    have hr:=(ht r.val r.isLt).2
    change bit (f r) (W T) = _
    rw [aB]
    cases fl
    · simp only [Bool.xor_false] at hr
      exact hr.trans (aB _ _).symm
    · simp only [Bool.xor_true] at hr
      change T.testBit (fb m r.val) = !(bit r (W G))
      rw [aB,← hr,Bool.not_not]
  refine ⟨⟨f,bh R',hd,hs,?_,?_⟩,hv⟩
  · rw [e]
    cases fl
    · exact bV bp.2.2.2.2.2
    · intro hc
      apply bV bp.2.2.2.2.2
      rw [← ck (ag (W G))]
      exact bR hc
  · rw [e]
    cases fl
    · exact lo
    · intro p ac hp ha
      change H true ac (fx (ag (W G))) at ha
      have hh:=bA rfl ha
      rw [ck] at hh
      exact lo p ac hp hh
def U (b n:Nat) (ws:List Nat):List Nat:=hS b n ws
def WX (len b n:Nat) (ws:List Nat):Index Nat :=
  bz ((U b n ws).take len)
def gc (w:Nat):Nat × Nat × Nat :=
  (Nat.mod w 4,Nat.mod (Nat.div w 4) 8,Nat.mod (Nat.div w 32) 8)
def JC (base:Nat):Nat → Nat → List (Nat × List (Nat × Nat × Nat))
  | 0,_=>[]
  | fuel + 1,w =>
    let head:=Nat.mod w base
    let count:=Nat.mod head 8
    let al:=Nat.div w base
    let gates:=(d2 256 count al).map gc
    (Nat.div head 8,gates) :: JC base fuel (Nat.div al (Nat.pow 256 count))
def eh (dict:Index Nat) (cZ:Nat):List Nat → List Nat → List (List Nat)
  | [],acc=>[acc.reverse]
  | x :: xs,acc =>
    if Nat.blt x cZ then eh dict cZ xs ((c8 dict x).getD 0 :: acc)
    else
      let row:=acc.reverse
      row :: eh dict cZ xs ((row.take (Nat.sub x cZ)).reverse)
def F (dict:Index Nat) (cZ:Nat) (ws:List Nat):List (List Nat) :=
  eh dict cZ ws []
abbrev L:=cq true
abbrev I := @Index.branch (List Nat)
abbrev B := @Index.leaf (List Nat)
abbrev Z:=ga true
theorem A {T k d e} (hd:L T k d) (he:L T k e):L T k (d ++ e):=ei hd he
theorem S {T R E t n0 n1 bZ M N be cv aG PM QM cuts aQ k ns nl} {nx:Index (List Nat)}
    (hc:eS true R T E t n0 n1 bZ M N be cv aG PM QM cuts aQ)
    (hp:L T k ns) (hn:nl = ns.length) (hx:Index.flatten nx = ns)
    (d:List (List Nat)) (hs:List Nat)
    (h:cl true T k n0 n1 nl bZ be cv aG PM QM cuts aQ t.perms nx d hs = true) :
    L T (k + 1) d :=
  dS hs hc hp hn hx h
abbrev bK:=BinaryTree (Option Nat)
abbrev V (value:Nat):bK := .node (some value) .nil .nil
abbrev J (left right:bK):bK := .node none left right
def dp:Nat → Nat → List Nat → List bK → bK
  | 0,_,_,t :: _=>t
  | 0,_,_,[] => .nil
  | fuel + 1,w,xs,ts =>
    let al:=Nat.div w 2
    if Nat.beq (Nat.mod w 2) 0 then
      match xs with
      | x :: more=>dp fuel al more (V x :: ts)
      | [] => .nil
    else
      match ts with
      | r :: l :: more=>dp fuel al xs (J l r :: more)
      | _ => .nil
def K (len shape b n:Nat) (ws:List Nat):bK :=
  dp len shape (U b n ws) []
def ee:bK → Nat → Nat × Nat
  | .nil,w=>(0,w)
  | .node (some v) _ _,w=>(v,w)
  | .node none l r,w =>
    if Nat.beq (Nat.mod w 2) 0 then ee l (Nat.div w 2) else ee r (Nat.div w 2)
def du (fv:bK) (escape b:Nat):Nat → Nat → List Nat
  | 0,_=>[]
  | fuel + 1,w =>
    if Nat.ble w 1 then [] else
      let (v,al):=ee fv w
      if Nat.beq v escape then Nat.mod al b :: du fv escape b fuel (Nat.div al b)
      else v :: du fv escape b fuel al
def Y (fv:bK) (escape b:Nat) (ws:List Nat):List Nat :=
  ws.flatMap (du fv escape b 512)
abbrev D R T (ss:List ae) := ∀ s ∈ ss,cG true R T s
theorem bi {R T}:D R T []:=fun _ h=>by cases h
theorem ah {R T s ss} (h:cG true R T s) (hs:D R T ss) :
    D R T (s :: ss):=by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact hs x hx
theorem fw {R T a b} (ha:D R T a) (hb:D R T b) :
    D R T (a ++ b):=by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact ha x hx
  · exact hb x hx
abbrev Bp T R E:=bq T R E = true
abbrev Lo R T k:=hG true R T k
abbrev Cf R T E (t:Tabs) q p n ct :=
  eS true R T E t q q (2 ^ n - 1) p n (2 ^ n) (aX n p) (2 ^ (p * n) - 1)
    (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) ct (Index.leaf [])
def ak (z:List ae):Index (Nat × List (Nat × Nat × Nat)) → Index bU
  | .nil => .nil
  | .node (.inl xs) _ _=>Index.leaf (xs.map (aK true z))
  | .node (.inr k) l r=>Index.branch k (ak z l) (ak z r)
abbrev IC := @Index.branch (Nat × List (Nat × Nat × Nat))
abbrev BC := @Index.leaf (Nat × List (Nat × Nat × Nat))
theorem O (z b):Index.flatten (ak z b) = (Index.flatten b).map (aK true z):=by
  induction b with
  | nil=>rfl
  | node tag l r hl hr =>
    cases tag with
    | inl xs=>rfl
    | inr k=>simp only [ak,Index.branch,Index.flatten,hl,hr,List.map_append]
def Wd:Index Nat:=WX 86 18446744073709551616 32 [0x4c4c4c4c4c4c4c4c44444444444444443333333333003300333333333300000033330000333300003300330033003300323232323232323230303030303030302a2a2a2a2a2a2a2a22222222222222220f0fffff0c0ccccc0f0f0f000f0f0f000f0cffcc0f0cffcc0f000f000f000f000c0c0c0c0c0c0c0c0a0a0a0a0a0a0a0a00ffffff00cccccc00ff00ff00cc00cc00ff00f000ff00f000ff000000ff000000f000f000f000f000cc00cc00cc00cc00330000003300000000fff00000fff00000ffcc0000ffcc0000ff000000ff000000f0f00000f0f000000000ffff000000000000ffccffcc00000000ff00ff0000000000333300000000000000ff0000,0xff00ff00cc00cc00ff000000ff000000fcfcfcfcfcfcfcfcfafafafafafafafaf2f2f2f2f2f2f2f2f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0f0f0f000f0f0f000f0f00000f0f00000f0c0f0c0f0c0f0c0f0c00000f0c00000eeeeeeeeeeeeeeeeececececececececeaeaeaeaeaeaeaeae0e0e0e0e0e0e0e0dcdcdcdcdcdcdcdcccccccccffccffccccccccccccffcccccccccccccccccccccc00cc00cc00cc00c0c0c0c0c0c0c0c0b0b0b0b0b0b0b0b0afaaafaaafaaafaaaaaaaaaaaaaaaaaaaaaaaaaa00000000aa88aa88aa88aa88a8a8a8a8a8a8a8a8a0a0a0a0a0a0a0a088aa88aa88aa88aa888888888888888855555555000000005050505050505050,0xffffffffffccffccffffffffffcc0000ffffffffff00ff00ffffffffff000000ffffffffccccccccffffffff33003300ffffffff00000000ffffff00ffffff00fffff0f0fffff0f0ffff00f0ffff00f0ffff00ccffff00ccffff0000ffff0000ffff0000ffcc0000ffff0000ff000000ffff0000cccc0000fff0fff0fff0fff0ffccffccffccffccffccccccffccccccffcc0000ffcc0000ffaaffaaffaaffaaff00fff0ff00fff0ff00ff00ff00ff00]
def fc:=0x1a1a1a1a1a1a1a1a
def ir:List Nat:=[0,1,2]
def nD:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,0,4)]
theorem gi:Bp fc ir nD:=by decide +kernel
def mE:List ae:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jH:D ir fc mE :=
  bi
def nC:=(BC [])
def pB:=ak mE nC
def nE:Tabs:=((Index.flatten nC).map (aK true mE),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nF:aC true ir fc nE :=
  aq (ao jH (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gj:Cf ir fc nD nE 0 3 5 pB:=ab gi nF (O _ _) (by decide +kernel)
def qa:bK:=K 23 0x7c9868 128 585 [0x64b55aa3c6333aad5da28]
def jI:=F Wd 86 ((U 128 73 [0x3a6559528]).take 5)
def pC:=(B jI)
def jJ:=F Wd 86 (Y qa 102 128 [0xa54dcc9bc8b])
def pD:=(B jJ)
def nG:=F Wd 86 ((U 64 85 [0x3ab68]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iq:Lo ir fc 4:=by
  have f1:=S gj (nx:=B []) (nl:=0) (Z fc 0) rfl rfl
  have q1:L fc 1 jI:=(f1 jI (U 2 512 []) (by decide +kernel))
  have e1:2 = jI.length:=by decide +kernel
  have f2:=S gj (nx:=pC) q1 e1 rfl
  have q2:L fc 2 jJ:=(f2 jJ (U 2 512 [0x2]) (by decide +kernel))
  have e2:4 = jJ.length:=by decide +kernel
  have f3:=S gj (nx:=pD) q2 e2 rfl
  have q3:L fc 3 nG:=(f3 nG (U 4 256 [0x27]) (by decide +kernel))
  exact aj gi q3 (by decide +kernel)
def fe:=0x2c2c2c2c2c2c2c2c
def iP:List Nat:=[0,1,2]
def nX:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem mP:Bp fe iP nX:=by decide +kernel
def mQ:List ae:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jT:D iP fe mQ :=
  bi
def nW:=(BC [])
def pH:=ak mQ nW
def nY:Tabs:=((Index.flatten nW).map (aK true mQ),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nZ:aC true iP fe nY :=
  aq (ao jT (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gk:Cf iP fe nX nY 0 3 5 pH:=ab mP nZ (O _ _) (by decide +kernel)
def qb:bK:=K 21 0x1f2164 128 585 [0xa12202d59d2dccd18b0]
def jU:=F Wd 86 ((U 128 73 [0x3a61598ad]).take 5)
def pI:=(B jU)
def jV:=F Wd 86 (Y qb 102 128 [0x1526cf6d76c7])
def pJ:=(B jV)
def n5:=F Wd 86 ((U 64 85 [0x3ab68]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pG:Lo iP fe 4:=by
  have f1:=S gk (nx:=B []) (nl:=0) (Z fe 0) rfl rfl
  have q1:L fe 1 jU:=(f1 jU (U 2 512 []) (by decide +kernel))
  have e1:2 = jU.length:=by decide +kernel
  have f2:=S gk (nx:=pI) q1 e1 rfl
  have q2:L fe 2 jV:=(f2 jV (U 2 512 [0x1]) (by decide +kernel))
  have e2:4 = jV.length:=by decide +kernel
  have f3:=S gk (nx:=pJ) q2 e2 rfl
  have q3:L fe 3 n5:=(f3 n5 (U 4 256 [0x63]) (by decide +kernel))
  exact aj mP q3 (by decide +kernel)
def fi:=0x1818181818181818
def jo:List Nat:=[0,1,2]
def oI:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4)]
theorem gl:Bp fi jo oI:=by decide +kernel
def m6:List ae:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem j1:D jo fi m6 :=
  bi
def oH:=(BC [])
def pN:=ak m6 oH
def oJ:Tabs:=((Index.flatten oH).map (aK true m6),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oK:aC true jo fi oJ :=
  aq (ao j1 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gm:Cf jo fi oI oJ 0 2 6 pN:=ab gl oK (O _ _) (by decide +kernel)
def p9:bK:=K 41 0x1cb9327c4c8 128 585 [0x2daca1db354952203260b96aed1110cd61e3a]
def j2:=F Wd 86 (Y p9 102 128 [0x232ee7bbd359c9658ccb0b3fcfa3a])
def pO:=(B j2)
def j3:=F Wd 86 (Y p9 102 128 [0x11122deb3dc59e999e82cf5e67ba])
def pP:=(B j3)
def oL:=F Wd 86 ((U 64 85 [0x3ab68]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jn:Lo jo fi 5:=by
  have f2:=S gm (nx:=B []) (nl:=0) (Z fi 1) rfl rfl
  have q2:L fi 2 j2:=(f2 j2 (U 2 512 []) (by decide +kernel))
  have e2:8 = j2.length:=by decide +kernel
  have f3:=S gm (nx:=pO) q2 e2 rfl
  have q3:L fi 3 j3:=(f3 j3 (U 16 128 [0x2c39738d60]) (by decide +kernel))
  have e3:7 = j3.length:=by decide +kernel
  have f4:=S gm (nx:=pP) q3 e3 rfl
  have q4:L fi 4 oL:=(f4 oL (U 16 128 [0x27db90648153]) (by decide +kernel))
  exact aj gl q4 (by decide +kernel)
def fO:=0x7a007a007a007a0
def hY:List Nat:=[0,1,2,3]
def oN:List (Nat × Nat × Nat):=[(0,4,5),(1,9,11),(2,1,5),(3,0,8)]
theorem jp:Bp fO hY oN:=by decide +kernel
def oR:List ae:=[(0xaaaa,4,[2,1,3],false),(0xcccc,5,[0,2,3],false)]
def m8:List ae:=oR
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem j4:D hY fO m8 :=
  (show D hY fO oR from ah (af (m:=0x6241) gi iq (by decide +kernel)) (ah (af (m:=0x6412) gl jn (by decide +kernel)) (bi)))
def oM:=(BC (JC 16 6 0x47946945944980))
def pQ:=ak m8 oM
def oO:Tabs:=((Index.flatten oM).map (aK true m8),[],[],[5,7,8,9,10],[0,1,2,3,4,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oP:aC true hY fO oO :=
  aq (ao j4 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem m9:Cf hY fO oN oO 6 5 11 pQ:=ab jp oP (O _ _) (by decide +kernel)
def qc:bK:=K 13 0x1b88 8 1365 [0x5ad60]
def oQ:=F Wd 86 ((U 128 73 [0x80e96a8]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem m7:Lo hY fO 6:=by
  have f5:=S m9 (nx:=B []) (nl:=0) (Z fO 4) rfl rfl
  have q5:L fO 5 oQ:=(f5 oQ (Y qc 6 8 [0x191eb7fffffc000]) (by decide +kernel))
  exact aj jp q5 (by decide +kernel)
def go:=0xacacacacacacacac
def jr:List Nat:=[0,1,2]
def oT:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem gn:Bp go jr oT:=by decide +kernel
def na:List ae:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem j5:D jr go na :=
  bi
def oS:=(BC [])
def pR:=ak na oS
def oU:Tabs:=((Index.flatten oS).map (aK true na),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oV:aC true jr go oU :=
  aq (ao j5 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ne:Cf jr go oT oU 0 4 4 pR:=ab gn oV (O _ _) (by decide +kernel)
def oW:=F Wd 86 ((U 64 85 [0x3ab68]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jq:Lo jr go 3:=by
  have f2:=S ne (nx:=B []) (nl:=0) (Z go 1) rfl rfl
  have q2:L go 2 oW:=(f2 oW (U 2 512 []) (by decide +kernel))
  exact aj gn q2 (by decide +kernel)
def fP:=0xacccacccacccaccc
def h6:List Nat:=[0,1,2,3]
def oY:List (Nat × Nat × Nat):=[(0,12,13),(1,0,2),(2,9,13),(3,5,13)]
theorem j6:Bp fP h6 oY:=by decide +kernel
def o5:List ae:=[(0xf0f0,3,[0,1,3],false)]
def nf:List ae:=o5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem j7:D h6 fP nf :=
  (show D h6 fP o5 from ah (af (m:=0x6142) gn jq (by decide +kernel)) (bi))
def oX:=(BC (JC 16 1 0x0))
def pS:=ak nf oX
def o0:Tabs:=((Index.flatten oX).map (aK true nf),[],[],[2,3,6,7,10,11,13,15],[0,1,4,5,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem o3:aC true h6 fP o0 :=
  aq (ao j7 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ng:Cf h6 fP oY o0 1 8 8 pS:=ab j6 o3 (O _ _) (by decide +kernel)
def o4:=F Wd 86 ((U 128 73 [0x80e96a8]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oZ:Lo h6 fP 4:=by
  have f3:=S ng (nx:=B []) (nl:=0) (Z fP 2) rfl rfl
  have q3:L fP 3 o4:=(f3 o4 (U 2 512 [0x0]) (by decide +kernel))
  exact aj j6 q3 (by decide +kernel)
def fj:=0x1e1e1e1e1e1e1e1e
def js:List Nat:=[0,1,2]
def o7:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem j8:Bp fj js o7:=by decide +kernel
def nh:List ae:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem j9:D js fj nh :=
  bi
def o6:=(BC [])
def pT:=ak nh o6
def o9:Tabs:=((Index.flatten o6).map (aK true nh),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc:aC true js fj o9 :=
  aq (ao j9 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gp:Cf js fj o7 o9 0 4 4 pT:=ab j8 pc (O _ _) (by decide +kernel)
def qd:bK:=K 13 0x1b18 128 585 [0xeb316acb5434]
def kc:=F Wd 86 ((U 64 85 [0xeb4]).take 2)
def pU:=(B kc)
def kf:=F Wd 86 (Y qd 102 128 [0x70e23e5])
def pV:=(B kf)
def pd:=F Wd 86 ((U 64 85 [0x3ab68]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem o8:Lo js fj 4:=by
  have f1:=S gp (nx:=B []) (nl:=0) (Z fj 0) rfl rfl
  have q1:L fj 1 kc:=(f1 kc (U 2 512 []) (by decide +kernel))
  have e1:1 = kc.length:=by decide +kernel
  have f2:=S gp (nx:=pU) q1 e1 rfl
  have q2:L fj 2 kf:=(f2 kf (U 2 512 [0x0]) (by decide +kernel))
  have e2:3 = kf.length:=by decide +kernel
  have f3:=S gp (nx:=pV) q2 e2 rfl
  have q3:L fj 3 pd:=(f3 pd (U 8 170 [0x30a1]) (by decide +kernel))
  exact aj j8 q3 (by decide +kernel)
def gq:=0x2e2e2e2e2e2e2e2e
def jt:List Nat:=[0,1,2]
def pf:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6)]
theorem ec:Bp gq jt pf:=by decide +kernel
def ni:List ae:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kg:D jt gq ni :=
  bi
def pe:=(BC [])
def pX:=ak ni pe
def pg:Tabs:=((Index.flatten pe).map (aK true ni),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ph:aC true jt gq pg :=
  aq (ao kg (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nj:Cf jt gq pf pg 0 4 4 pX:=ab ec ph (O _ _) (by decide +kernel)
def pi:=F Wd 86 ((U 64 85 [0x3ab68]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fk:Lo jt gq 3:=by
  have f2:=S nj (nx:=B []) (nl:=0) (Z gq 1) rfl rfl
  have q2:L gq 2 pi:=(f2 pi (U 2 512 []) (by decide +kernel))
  exact aj ec q2 (by decide +kernel)
def fm:=0xbcbcbcbcbcbcbcbc
def ju:List Nat:=[0,1,2]
def pk:List (Nat × Nat × Nat):=[(0,6,7),(1,0,2),(2,0,4)]
theorem nm:Bp fm ju pk:=by decide +kernel
def nn:List ae:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kh:D ju fm nn :=
  bi
def pj:=(BC [])
def pZ:=ak nn pj
def pl:Tabs:=((Index.flatten pj).map (aK true nn),[],[[],[1]],[2,3,4,5,7],[0,1,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pm:aC true ju fm pl :=
  aq (ao kh (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gr:Cf ju fm pk pl 0 5 3 pZ:=ab nm pm (O _ _) (by decide +kernel)
def qe:bK:=K 15 0x7914 128 585 [0x5088f9e74b7356]
def ki:=F Wd 86 ((U 64 85 [0xe9f]).take 2)
def p4:=(B ki)
def kj:=F Wd 86 (Y qe 102 128 [0xb3863])
def p5:=(B kj)
def pn:=F Wd 86 ((U 64 85 [0x3ab68]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pY:Lo ju fm 4:=by
  have f1:=S gr (nx:=B []) (nl:=0) (Z fm 0) rfl rfl
  have q1:L fm 1 ki:=(f1 ki (U 2 512 []) (by decide +kernel))
  have e1:1 = ki.length:=by decide +kernel
  have f2:=S gr (nx:=p4) q1 e1 rfl
  have q2:L fm 2 kj:=(f2 kj (U 2 512 [0x1]) (by decide +kernel))
  have e2:2 = kj.length:=by decide +kernel
  have f3:=S gr (nx:=p5) q2 e2 rfl
  have q3:L fm 3 pn:=(f3 pn (U 4 256 [0xb1]) (by decide +kernel))
  exact aj nm q3 (by decide +kernel)
def fQ:=0x2fc02fc02fc02fc
def h7:List Nat:=[0,1,2,3]
def pq:List (Nat × Nat × Nat):=[(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem np:Bp fQ h7 pq:=by decide +kernel
def pw:List ae:=[(0xaaaa,4,[1,2,3],false)]
def nq:List ae:=pw
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kk:D h7 fQ nq :=
  (show D h7 fQ pw from ah (af (m:=0x6421) j8 o8 (by decide +kernel)) (bi))
def po:=(BC (JC 16 4 0x2312210211))
def p7:=ak nq po
def pt:Tabs:=((Index.flatten po).map (aK true nq),[],[],[2,3,4,5,6,7,9],[0,1,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pu:aC true h7 fQ pt :=
  aq (ao kk (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nr:Cf h7 fQ pq pt 4 7 9 p7:=ab np pu (O _ _) (by decide +kernel)
def pv:=F Wd 86 ((U 128 73 [0x80e96a8]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem p6:Lo h7 fQ 5:=by
  have f4:=S nr (nx:=B []) (nl:=0) (Z fQ 3) rfl rfl
  have q4:L fQ 4 pv:=(f4 pv (U 4 256 [0x380555]) (by decide +kernel))
  exact aj np q4 (by decide +kernel)
def dB:=0x3ca03ca03ca03ca
def es:List Nat:=[0,1,2,3]
def kE:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,1,5),(3,0,8)]
theorem gH:Bp dB es kE:=by decide +kernel
def kI:List ae:=[(0x5555,5,[1,2,3],false),(0xaaaa,3,[3,2,1],true),(0xf0f,3,[0,3,1],false),(0xff,3,[1,0,2],false)]
def it:List ae:=kI
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iu:D es dB it :=
  (show D es dB kI from ah (af (m:=0x6420) gl jn (by decide +kernel)) (ah (af (m:=0x2461) gn jq (by decide +kernel)) (ah (af (m:=0x4062) ec fk (by decide +kernel)) (ah (af (m:=0x624) gn jq (by decide +kernel)) (bi)))))
def kD:=(BC (JC 32 9 0x8a1420a08488242106208))
def nH:=ak it kD
def kG:Tabs:=((Index.flatten kD).map (aK true it),[],[],[1,3,6,7,8,9],[0,2,4,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mF:aC true es dB kG :=
  aq (ao iu (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jK:Cf es dB kE kG 9 6 10 nH:=ab gH mF (O _ _) (by decide +kernel)
def pE:bK:=K 19 0x76468 16 1024 [0x1765432980]
def kH:=F Wd 86 ((U 128 73 [0x80e96a8]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kF:Lo es dB 6:=by
  have f5:=S jK (nx:=B []) (nl:=0) (Z dB 4) rfl rfl
  have q5:L dB 5 kH:=(f5 kH (Y pE 9 16 [0xee5f6d7bcc7c54c2a711]) (by decide +kernel))
  exact aj gH q5 (by decide +kernel)
def dC:=0x2eee2eee2eee2eee
def et:List Nat:=[0,1,2,3]
def kK:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
theorem gI:Bp dC et kK:=by decide +kernel
def kO:List ae:=[(0xf0f0,3,[0,1,3],false)]
def iv:List ae:=kO
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iw:D et dC iv :=
  (show D et dC kO from ah (af (m:=0x6142) ec fk (by decide +kernel)) (bi))
def kJ:=(BC (JC 16 1 0x0))
def nI:=ak iv kJ
def kM:Tabs:=((Index.flatten kJ).map (aK true iv),[],[],[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mG:aC true et dC kM :=
  aq (ao iw (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jL:Cf et dC kK kM 1 10 6 nI:=ab gI mG (O _ _) (by decide +kernel)
def kN:=F Wd 86 ((U 128 73 [0x80e96a8]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kL:Lo et dC 4:=by
  have f3:=S jL (nx:=B []) (nl:=0) (Z dC 2) rfl rfl
  have q3:L dC 3 kN:=(f3 kN (U 2 512 [0x0]) (by decide +kernel))
  exact aj gI q3 (by decide +kernel)
def dD:=0x8af08af08af08af0
def ew:List Nat:=[0,1,2,3]
def kQ:List (Nat × Nat × Nat):=[(0,8,9),(1,13,15),(2,0,4),(3,1,9)]
theorem gJ:Bp dD ew kQ:=by decide +kernel
def kU:List ae:=[(0xaaaa,4,[1,2,3],false),(0xcccc,3,[0,2,3],false)]
def ix:List ae:=kU
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iy:D ew dD ix :=
  (show D ew dD kU from ah (af (m:=0x6421) nm pY (by decide +kernel)) (ah (af (m:=0x6412) gn jq (by decide +kernel)) (bi)))
def kP:=(BC (JC 16 4 0x40120180))
def nJ:=ak ix kP
def kS:Tabs:=((Index.flatten kP).map (aK true ix),[],[],[4,5,6,7,9,11,15],[0,1,2,3,8,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mH:aC true ew dD kS :=
  aq (ao iy (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jM:Cf ew dD kQ kS 4 7 9 nJ:=ab gJ mH (O _ _) (by decide +kernel)
def kT:=F Wd 86 ((U 128 73 [0x80e96a8]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kR:Lo ew dD 5:=by
  have f4:=S jM (nx:=B []) (nl:=0) (Z dD 3) rfl rfl
  have q4:L dD 4 kT:=(f4 kT (U 4 256 [0x7604]) (by decide +kernel))
  exact aj gJ q4 (by decide +kernel)
def df:=0x606060606060606
def fI:List Nat:=[0,1,2]
def kW:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem fH:Bp df fI kW:=by decide +kernel
def iA:List ae:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iB:D fI df iA :=
  bi
def kV:=(BC [])
def nK:=ak iA kV
def kX:Tabs:=((Index.flatten kV).map (aK true iA),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mI:aC true fI df kX :=
  aq (ao iB (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fd:Cf fI df kW kX 0 2 6 nK:=ab fH mI (O _ _) (by decide +kernel)
def gK:=F Wd 86 ((U 128 73 [0x3d7958890]).take 5)
def nL:=(B gK)
def gL:=F Wd 86 ((U 128 73 [0xf5d28ace9690]).take 7)
def nM:=(B gL)
def kY:=F Wd 86 ((U 64 85 [0x3ab68]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iz:Lo fI df 4:=by
  have f1:=S fd (nx:=B []) (nl:=0) (Z df 0) rfl rfl
  have q1:L df 1 gK:=(f1 gK (U 2 512 []) (by decide +kernel))
  have e1:2 = gK.length:=by decide +kernel
  have f2:=S fd (nx:=nL) q1 e1 rfl
  have q2:L df 2 gL:=(f2 gL (U 2 512 [0x2]) (by decide +kernel))
  have e2:2 = gL.length:=by decide +kernel
  have f3:=S fd (nx:=nM) q2 e2 rfl
  have q3:L df 3 kY:=(f3 kY (U 4 256 [0x93]) (by decide +kernel))
  exact aj fH q3 (by decide +kernel)
def dE:=0x1a001a001a001a
def ex:List Nat:=[0,1,2,3]
def k0:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
theorem gM:Bp dE ex k0:=by decide +kernel
def k6:List ae:=[(0x3333,4,[0,2,3],false)]
def iC:List ae:=k6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iD:D ex dE iC :=
  (show D ex dE k6 from ah (af (m:=0x6402) fH iz (by decide +kernel)) (bi))
def kZ:=(BC (JC 16 5 0x4614514214110))
def nN:=ak iC kZ
def k4:Tabs:=((Index.flatten kZ).map (aK true iC),[],[],[1,3,4],[0,2,5,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mJ:aC true ex dE k4 :=
  aq (ao iD (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jN:Cf ex dE k0 k4 5 3 13 nN:=ab gM mJ (O _ _) (by decide +kernel)
def k5:=F Wd 86 ((U 128 73 [0x80e96a8]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem k3:Lo ex dE 5:=by
  have f4:=S jN (nx:=B []) (nl:=0) (Z dE 3) rfl rfl
  have q4:L dE 4 k5:=(f4 k5 (U 8 170 [0x23000440]) (by decide +kernel))
  exact aj gM q4 (by decide +kernel)
def dF:=0x2c002c002c002c
def ey:List Nat:=[0,1,2,3]
def k8:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem gN:Bp dF ey k8:=by decide +kernel
def ld:List ae:=[(0xaaaa,4,[1,2,3],false)]
def iE:List ae:=ld
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iF:D ey dF iE :=
  (show D ey dF ld from ah (af (m:=0x6421) fH iz (by decide +kernel)) (bi))
def k7:=(BC (JC 16 5 0x4614514214110))
def nO:=ak iE k7
def lb:Tabs:=((Index.flatten k7).map (aK true iE),[],[],[2,3,5],[0,1,4,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mK:aC true ey dF lb :=
  aq (ao iF (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jO:Cf ey dF k8 lb 5 3 13 nO:=ab gN mK (O _ _) (by decide +kernel)
def lc:=F Wd 86 ((U 128 73 [0x80e96a8]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem k9:Lo ey dF 5:=by
  have f4:=S jO (nx:=B []) (nl:=0) (Z dF 3) rfl rfl
  have q4:L dF 4 lc:=(f4 lc (U 8 170 [0x23440000]) (by decide +kernel))
  exact aj gN q4 (by decide +kernel)
def dG:=0x18001800180018
def ez:List Nat:=[0,1,2,3]
def lg:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,3,11)]
theorem gO:Bp dG ez lg:=by decide +kernel
def lk:List ae:=[(0xff,5,[0,1,2],false)]
def iG:List ae:=lk
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iH:D ez dG iG :=
  (show D ez dG lk from ah (af (m:=0x642) gl jn (by decide +kernel)) (bi))
def lf:=(BC (JC 16 13 0x4714614514414314214114012312212112010))
def nP:=ak iG lf
def li:Tabs:=((Index.flatten lf).map (aK true iG),[],[],[3,4],[0,1,2,5,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mL:aC true ez dG li :=
  aq (ao iH (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jP:Cf ez dG lg li 13 2 14 nP:=ab gO mL (O _ _) (by decide +kernel)
def lj:=F Wd 86 ((U 128 73 [0x80e96a8]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lh:Lo ez dG 6:=by
  have f5:=S jP (nx:=B []) (nl:=0) (Z dG 4) rfl rfl
  have q5:L dG 5 lj:=(f5 lj (U 16 128 [0xcba900000087654321]) (by decide +kernel))
  exact aj gO q5 (by decide +kernel)
def dH:=0x7a0000007a0
def eA:List Nat:=[0,1,2,3,4]
def lm:List (Nat × Nat × Nat):=[(0,4,5),(1,9,11),(2,1,5),(3,0,8),(4,5,21)]
theorem iI:Bp dH eA lm:=by decide +kernel
def lq:List ae:=[(0xaaaaaaaa,5,[2,1,3,4],false),(0x33333333,5,[0,3,2,4],false),(0xffff,6,[0,1,2,3],false)]
def iJ:List ae:=lq
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iK:D eA dH iJ :=
  (show D eA dH lq from ah (af (m:=0x86241) gM k3 (by decide +kernel)) (ah (af (m:=0x84602) gN k9 (by decide +kernel)) (ah (af (m:=0x8642) jp m7 (by decide +kernel)) (bi))))
def ll:=(BC (JC 32 9 0xd716a8b4c5a22cf1458a200))
def nS:=ak iJ ll
def ln:Tabs:=((Index.flatten ll).map (aK true iJ),[],[],[5,7,8,9,10],[0,1,2,3,4,6,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mM:aC true eA dH ln :=
  aq (ao iK (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jQ:Cf eA dH lm ln 9 5 27 nS:=ab iI mM (O _ _) (by decide +kernel)
def pF:bK:=K 19 0x65c98 16 1024 [0x218765439]
def lp:=F Wd 86 ((U 128 73 [0x4a80e96a8]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nQ:Lo eA dH 7:=by
  have f6:=S jQ (nx:=B []) (nl:=0) (Z dH 5) rfl rfl
  have q6:L dH 6 lp:=(f6 lp (Y pF 9 16 [0x6aaaaab8ca115970aaaa85efffffffff]) (by decide +kernel))
  exact aj iI q6 (by decide +kernel)
def dI:=0xada0ada0ada0ada
def eB:List Nat:=[0,1,2,3]
def ls:List (Nat × Nat × Nat):=[(0,0,1),(1,5,7),(2,0,4),(3,4,12)]
theorem gP:Bp dI eB ls:=by decide +kernel
def lx:List ae:=[(0x3333,4,[0,3,2],false),(0xcccc,3,[0,2,3],false)]
def iL:List ae:=lx
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iM:D eB dI iL :=
  (show D eB dI lx from ah (af (m:=0x4602) gi iq (by decide +kernel)) (ah (af (m:=0x6412) ec fk (by decide +kernel)) (bi)))
def lr:=(BC (JC 16 4 0x47144180))
def nU:=ak iL lr
def lv:Tabs:=((Index.flatten lr).map (aK true iL),[],[],[1,3,4,6,7,9,11],[0,2,5,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mN:aC true eB dI lv :=
  aq (ao iM (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jR:Cf eB dI ls lv 4 7 9 nU:=ab gP mN (O _ _) (by decide +kernel)
def lw:=F Wd 86 ((U 128 73 [0x80e96a8]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lu:Lo eB dI 5:=by
  have f4:=S jR (nx:=B []) (nl:=0) (Z dI 3) rfl rfl
  have q4:L dI 4 lw:=(f4 lw (U 4 256 [0xe144]) (by decide +kernel))
  exact aj gP q4 (by decide +kernel)
def dJ:=0x388038803880388
def eC:List Nat:=[0,1,2,3]
def lz:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
theorem gQ:Bp dJ eC lz:=by decide +kernel
def lD:List ae:=[(0xaaaa,4,[1,2,3],false)]
def iN:List ae:=lD
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iO:D eC dJ iN :=
  (show D eC dJ lD from ah (af (m:=0x6421) gi iq (by decide +kernel)) (bi))
def ly:=(BC (JC 16 5 0x4714412312110))
def nV:=ak iN ly
def lB:Tabs:=((Index.flatten ly).map (aK true iN),[],[],[3,7,8,9],[0,1,2,4,5,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mO:aC true eC dJ lB :=
  aq (ao iO (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jS:Cf eC dJ lz lB 5 4 12 nV:=ab gQ mO (O _ _) (by decide +kernel)
def lC:=F Wd 86 ((U 128 73 [0x80e96a8]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lA:Lo eC dJ 5:=by
  have f4:=S jS (nx:=B []) (nl:=0) (Z dJ 3) rfl rfl
  have q4:L dJ 4 lC:=(f4 lC (U 8 170 [0x8d1000]) (by decide +kernel))
  exact aj gQ q4 (by decide +kernel)
def dg:=0x8b808b808b808b8
def eD:List Nat:=[0,1,2,3]
def lF:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem fJ:Bp dg eD lF:=by decide +kernel
def lI:List ae:=[(0xaaaa,3,[1,2,3],false),(0xff,3,[0,2,1],false)]
def iR:List ae:=lI
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iS:D eD dg iR :=
  (show D eD dg lI from ah (af (m:=0x6421) ec fk (by decide +kernel)) (ah (af (m:=0x462) gn jq (by decide +kernel)) (bi)))
def lE:=(BC (JC 16 2 0x80))
def n6:=ak iR lE
def lG:Tabs:=((Index.flatten lE).map (aK true iR),[],[[]],[3,4,5,7,11],[0,1,2,6,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mR:aC true eD dg lG :=
  aq (ao iS (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gR:Cf eD dg lF lG 2 5 11 n6:=ab fJ mR (O _ _) (by decide +kernel)
def pK:bK:=K 15 0x7924 128 585 [0xcd5910b80a1d2d]
def gS:=F Wd 86 (Y pK 102 128 [0x6c5bc13])
def n7:=(B gS)
def lH:=F Wd 86 ((U 128 73 [0x80e96a8]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iQ:Lo eD dg 5:=by
  have f3:=S gR (nx:=B []) (nl:=0) (Z dg 2) rfl rfl
  have q3:L dg 3 gS:=(f3 gS (U 2 512 []) (by decide +kernel))
  have e3:2 = gS.length:=by decide +kernel
  have f4:=S gR (nx:=n7) q3 e3 rfl
  have q4:L dg 4 lH:=(f4 lH (U 4 256 [0x93]) (by decide +kernel))
  exact aj fJ q4 (by decide +kernel)
def cB:=0x88b3880088b388
def eE:List Nat:=[0,1,2,3,4]
def lK:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,11,15),(3,0,8),(4,8,24)]
theorem iT:Bp cB eE lK:=by decide +kernel
def lN:List ae:=[(0xaaaaaaaa,5,[1,2,3,4],false),(0xf0f0f0f,5,[0,1,4,3],false),(0xf0f0f0f0,5,[0,1,3,4],false),(0xffff,5,[0,2,3,1],false)]
def iU:List ae:=lN
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iV:D eE cB iU :=
  (show D eE cB lN from ah (af (m:=0x86421) gP lu (by decide +kernel)) (ah (af (m:=0x68042) gQ lA (by decide +kernel)) (ah (af (m:=0x86142) fJ iQ (by decide +kernel)) (ah (af (m:=0x6482) gJ kR (by decide +kernel)) (bi)))))
def lJ:=(BC (JC 32 11 0x3545ad38821832411204b505a020))
def n9:=ak iU lJ
def lL:Tabs:=((Index.flatten lJ).map (aK true iU),[],[[]],[3,7,8,9,12,13,15,19,23],[0,1,2,4,5,6,10,11,14,16,17,18,20,21,22,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mS:aC true eE cB lL :=
  aq (ao iV (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem dW:Cf eE cB lK lL 11 9 23 n9:=ab iT mS (O _ _) (by decide +kernel)
def oa:bK:=K 35 0x779249e84 128 585 [0x1d454c8c39a14b2bc05a1b34b455a528]
def pL:bK:=K 23 0x7692c4 16 1024 [0x6241538a97b0]
def gT:=F Wd 86 ((U 64 85 [0xeac886]).take 4)
def ob:=(B gT)
def gU:=F Wd 86 (Y oa 102 128 [0x9d790a5e5da979b6a5f3652f6ad5e41b5ccc0ef2c3e417e])
def oc:=(B gU)
def gV:=F Wd 86 (Y oa 102 128 [0xcf7791cbccc2979652f22b52f20b5791e])
def od:=(B gV)
def lM:=F Wd 86 ((U 128 73 [0x4a80e96a8]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8:Lo eE cB 7:=by
  have f3:=S dW (nx:=B []) (nl:=0) (Z cB 2) rfl rfl
  have q3:L cB 3 gT:=(f3 gT (U 2 512 []) (by decide +kernel))
  have e3:1 = gT.length:=by decide +kernel
  have f4:=S dW (nx:=ob) q3 e3 rfl
  have q4:L cB 4 gU:=(f4 gU (U 16 128 [0xbbb]) (by decide +kernel))
  have e4:9 = gU.length:=by decide +kernel
  have f5:=S dW (nx:=oc) q4 e4 rfl
  have q5:L cB 5 gV:=(f5 gV (U 32 102 [0x720e6049a73418519483295f020c83001e63c40b44cc75256d524421084c0a149]) (by decide +kernel))
  have e5:6 = gV.length:=by decide +kernel
  have f6:=S dW (nx:=od) q5 e5 rfl
  have q6:L cB 6 lM:=(f6 lM (Y pL 11 32 [0xd5d6dbffbf8ffffb6d6cca13ee3ffe000000000e8]) (by decide +kernel))
  exact aj iT q6 (by decide +kernel)
def d9:=0x2e002e002e002e
def fL:List Nat:=[0,1,2,3]
def lP:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem d8:Bp d9 fL lP:=by decide +kernel
def iW:List ae:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iX:D fL d9 iW :=
  bi
def lO:=(BC [])
def oe:=ak iW lO
def lQ:Tabs:=((Index.flatten lO).map (aK true iW),[],[],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mT:aC true fL d9 lQ :=
  aq (ao iX (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jW:Cf fL d9 lP lQ 0 4 12 oe:=ab d8 mT (O _ _) (by decide +kernel)
def lR:=F Wd 86 ((U 128 73 [0x80e96a8]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fK:Lo fL d9 4:=by
  have f3:=S jW (nx:=B []) (nl:=0) (Z d9 2) rfl rfl
  have q3:L d9 3 lR:=(f3 lR (U 2 512 []) (by decide +kernel))
  exact aj d8 q3 (by decide +kernel)
def cR:=0x35a035a035a035a
def eF:List Nat:=[0,1,2,3]
def lT:List (Nat × Nat × Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
theorem iY:Bp cR eF lT:=by decide +kernel
def lW:List ae:=[(0x5555,4,[2,1,3],false),(0x3333,4,[0,3,2],false),(0xcccc,4,[0,2,3],false),(0xf0f,3,[0,3,1],false)]
def iZ:List ae:=lW
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem i0:D eF cR iZ :=
  (show D eF cR lW from ah (af (m:=0x6240) gi iq (by decide +kernel)) (ah (af (m:=0x4602) j8 o8 (by decide +kernel)) (ah (af (m:=0x6412) fH iz (by decide +kernel)) (ah (af (m:=0x4062) ec fk (by decide +kernel)) (bi)))))
def lS:=(BC (JC 32 9 0x8b1422a0c885208610a2831))
def oh:=ak iZ lS
def lU:Tabs:=((Index.flatten lS).map (aK true iZ),[],[[]],[1,3,4,6,8,9],[0,2,5,7,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mU:aC true eF cR lU :=
  aq (ao i0 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ff:Cf eF cR lT lU 9 6 10 oh:=ab iY mU (O _ _) (by decide +kernel)
def oi:bK:=K 19 0x75298 128 585 [0x16a8cca6046255a13a]
def gW:=F Wd 86 (Y oi 102 128 [0xca3ea71e471])
def oj:=(B gW)
def gX:=F Wd 86 (Y oi 102 128 [0x2a9f4d3dea7b1])
def ok:=(B gX)
def lV:=F Wd 86 ((U 128 73 [0x80e96a8]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem og:Lo eF cR 6:=by
  have f3:=S ff (nx:=B []) (nl:=0) (Z cR 2) rfl rfl
  have q3:L cR 3 gW:=(f3 gW (U 8 170 [0x175]) (by decide +kernel))
  have e3:3 = gW.length:=by decide +kernel
  have f4:=S ff (nx:=oj) q3 e3 rfl
  have q4:L cR 4 gX:=(f4 gX (U 16 128 [0x419b050055050378b9374a]) (by decide +kernel))
  have e4:3 = gX.length:=by decide +kernel
  have f5:=S ff (nx:=ok) q4 e4 rfl
  have q5:L cR 5 lV:=(f5 lV (U 16 128 [0x92a2333373273332444b4424423333]) (by decide +kernel))
  exact aj iY q5 (by decide +kernel)
def ea:=0xeefaeefaeefaeefa
def fN:List Nat:=[0,1,2,3]
def lY:List (Nat × Nat × Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem fM:Bp ea fN lY:=by decide +kernel
def i4:List ae:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem i5:D fN ea i4 :=
  bi
def lX:=(BC [])
def ol:=ak i4 lX
def lZ:Tabs:=((Index.flatten lX).map (aK true i4),[],[],[1,3,4,5,6,7,9,10,11,13,14,15],[0,2,8,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mV:aC true fN ea lZ :=
  aq (ao i5 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jX:Cf fN ea lY lZ 0 12 4 ol:=ab fM mV (O _ _) (by decide +kernel)
def l0:=F Wd 86 ((U 128 73 [0x80e96a8]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem i3:Lo fN ea 4:=by
  have f3:=S jX (nx:=B []) (nl:=0) (Z ea 2) rfl rfl
  have q3:L ea 3 l0:=(f3 l0 (U 2 512 []) (by decide +kernel))
  exact aj fM q3 (by decide +kernel)
def dh:=0x24e024e024e024e
def eH:List Nat:=[0,1,2,3]
def l4:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem eG:Bp dh eH l4:=by decide +kernel
def l7:List ae:=[(0xf0f,3,[0,1,3],false),(0xff,3,[1,0,2],false)]
def i6:List ae:=l7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem i7:D eH dh i6 :=
  (show D eH dh l7 from ah (af (m:=0x6042) ec fk (by decide +kernel)) (ah (af (m:=0x624) ec fk (by decide +kernel)) (bi)))
def l3:=(BC (JC 16 2 0x80))
def om:=ak i6 l3
def l5:Tabs:=((Index.flatten l3).map (aK true i6),[],[[],[0,2]],[1,2,3,6,9],[0,4,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mW:aC true eH dh l5 :=
  aq (ao i7 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gZ:Cf eH dh l4 l5 2 5 11 om:=ab eG mW (O _ _) (by decide +kernel)
def g0:=F Wd 86 ((U 64 85 [0xeada0a]).take 4)
def oo:=(B g0)
def l6:=F Wd 86 ((U 128 73 [0x80e96a8]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gY:Lo eH dh 5:=by
  have f3:=S gZ (nx:=B []) (nl:=0) (Z dh 2) rfl rfl
  have q3:L dh 3 g0:=(f3 g0 (U 2 512 []) (by decide +kernel))
  have e3:1 = g0.length:=by decide +kernel
  have f4:=S gZ (nx:=oo) q3 e3 rfl
  have q4:L dh 4 l6:=(f4 l6 (U 4 256 [0x9c]) (by decide +kernel))
  exact aj eG q4 (by decide +kernel)
def cC:=0x7702200077022
def eI:List Nat:=[0,1,2,3,4]
def l9:List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,8,12),(3,1,9),(4,0,16)]
theorem i8:Bp cC eI l9:=by decide +kernel
def me:List ae:=[(0x11111111,5,[2,3,4],false),(0xaaaaaaaa,4,[1,4,3,2],true),(0x33333333,6,[0,2,3,4],false),(0xcccccccc,6,[2,3,4,0],false),(0xf0f0f0f,4,[4,0,1,3],false),(0xf0f0f0f0,4,[3,0,1,4],false),(0xff00ff,5,[0,4,1,2],false),(0xffff,5,[2,3,0,1],false)]
def i9:List ae:=me
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jc:D eI cC i9 :=
  (show D eI cC me from ah (af (m:=0x64200) gl jn (by decide +kernel)) (ah (af (m:=0x46821) fM i3 (by decide +kernel)) (ah (af (m:=0x86402) gH kF (by decide +kernel)) (ah (af (m:=0x64218) gO lh (by decide +kernel)) (ah (af (m:=0x28064) d8 fK (by decide +kernel)) (ah (af (m:=0x82164) d8 fK (by decide +kernel)) (ah (af (m:=0x40862) eG gY (by decide +kernel)) (ah (af (m:=0x4286) fJ iQ (by decide +kernel)) (bi)))))))))
def l8:=(IC 16 (BC (JC 64 16 0x65459b1464489964c48412165151010e30a20608)) (BC (JC 32 10 0x20d1750ed328045d4234c9172d31420b3450b2839)))
def os:=ak i9 l8
def mc:Tabs:=((Index.flatten l8).map (aK true i9),[],[[]],[1,5,12,13,14,16,17,18],[0,2,3,4,6,7,8,9,10,11,15,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mX:aC true eI cC mc :=
  aq (ao jc (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem dX:Cf eI cC l9 mc 26 8 24 os:=ab i8 mX (O _ _) (by decide +kernel)
def ot:bK:=K 43 0x7e0d19b2724 128 585 [0x268b8cea556b61602d513b3589905c141a22d59]
def pM:bK:=K 53 0x1ef264c926f190 32 819 [0x6727b9aa41a3062ca71e889cd717b5002]
def g1:=F Wd 86 ((U 128 73 [0x4e8cb5405]).take 5)
def ou:=(B g1)
def g2:=F Wd 86 (Y ot 102 128 [0x38de091c1885d4cab3c65b9567263597ca8dfd9c9fd65f2235bc830be45])
def ov:=(B g2)
def g3:=F Wd 86 (Y ot 102 128 [0xe57f706f2f96b2f93facbe45])
def ow:=(B g3)
def md:=F Wd 86 ((U 128 73 [0x4a80e96a8]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oq:Lo eI cC 8:=by
  have f4:=S dX (nx:=B []) (nl:=0) (Z cC 3) rfl rfl
  have q4:L cC 4 g1:=(f4 g1 (U 16 128 [0xb]) (by decide +kernel))
  have e4:1 = g1.length:=by decide +kernel
  have f5:=S dX (nx:=ou) q4 e4 rfl
  have q5:L cC 5 g2:=(f5 g2 (U 32 102 [0x2d0c42bd859c0c6ed2f43]) (by decide +kernel))
  have e5:12 = g2.length:=by decide +kernel
  have f6:=S dX (nx:=ov) q5 e5 rfl
  have q6:L cC 6 g3:=(f6 g3 (Y pM 26 64 [0x3111a37a53ed7b44646d0a078dbada58e9bf6a72a469edeb86de948366db4c7dbe8a91e57f52e3a7011f5ec909408e786445b46c01b37ef9dde988c819cf0c88,0x3b5ebdb3e6034b09]) (by decide +kernel))
  have e6:5 = g3.length:=by decide +kernel
  have f7:=S dX (nx:=ow) q6 e6 rfl
  have q7:L cC 7 md:=(f7 md (U 32 102 [0xa4f10bae949be10a10948109021084a739487390e739c21084c1]) (by decide +kernel))
  exact aj i8 q7 (by decide +kernel)
def dK:=0x2a7f2a002a7f2a
def eJ:List Nat:=[0,1,2,3,4]
def mg:List (Nat × Nat × Nat):=[(0,0,1),(1,5,7),(2,3,7),(3,0,8),(4,8,24)]
theorem jd:Bp dK eJ mg:=by decide +kernel
def mj:List ae:=[(0x3030303,3,[0,3,4],false),(0xcccccccc,5,[0,3,2,4],false),(0xffff,4,[3,0,1,2],false)]
def je:List ae:=mj
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jf:D eJ dK je :=
  (show D eJ dK mj from ah (af (m:=0x64002) ec fk (by decide +kernel)) (ah (af (m:=0x84612) eG gY (by decide +kernel)) (ah (af (m:=0x2864) gI kL (by decide +kernel)) (bi))))
def mf:=(BC (JC 32 5 0xcc98212500))
def oy:=ak je mf
def mh:Tabs:=((Index.flatten mf).map (aK true je),[],[],[1,3,5,8,9,10,11,12,13,14,17,19,21],[0,2,4,6,7,15,16,18,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mY:aC true eJ dK mh :=
  aq (ao jf (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jY:Cf eJ dK mg mh 5 13 19 oy:=ab jd mY (O _ _) (by decide +kernel)
def mi:=F Wd 86 ((U 128 73 [0x4a80e96a8]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ox:Lo eJ dK 6:=by
  have f5:=S jY (nx:=B []) (nl:=0) (Z dK 4) rfl rfl
  have q5:L dK 5 mi:=(f5 mi (U 8 170 [0x118040408]) (by decide +kernel))
  exact aj jd q5 (by decide +kernel)
def dL:=0xeefafafaeefafafa
def eK:List Nat:=[0,1,2,3,4]
def ml:List (Nat × Nat × Nat):=[(0,0,1),(1,24,26),(2,0,4),(3,18,26),(4,10,26)]
theorem jg:Bp dL eK ml:=by decide +kernel
def mo:List ae:=[(0x55555555,4,[1,2,3,4],false)]
def jh:List ae:=mo
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ji:D eK dL jh :=
  (show D eK dL mo from ah (af (m:=0x86420) j6 oZ (by decide +kernel)) (bi))
def mk:=(BC (JC 16 1 0x681))
def oA:=ak jh mk
def mm:Tabs:=((Index.flatten mk).map (aK true jh),[],[],[1,3,4,5,6,7,9,11,12,13,14,15,17,19,20,21,22,23,25,26,27,29,30,31],[0,2,8,10,16,18,24,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mZ:aC true eK dL mm :=
  aq (ao ji (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jZ:Cf eK dL ml mm 1 24 8 oA:=ab jg mZ (O _ _) (by decide +kernel)
def mn:=F Wd 86 ((U 128 73 [0x4a80e96a8]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oz:Lo eK dL 5:=by
  have f4:=S jZ (nx:=B []) (nl:=0) (Z dL 3) rfl rfl
  have q4:L dL 4 mn:=(f4 mn (U 2 512 [0x0]) (by decide +kernel))
  exact aj jg q4 (by decide +kernel)
def bN:=0x10150055330c00cc
def di:List Nat:=[0,1,2,3,4,5]
def mr:List (Nat × Nat × Nat):=[(0,32,33),(1,0,2),(2,18,22),(3,2,10),(4,6,22),(5,0,32)]
theorem jj:Bp bN di mr:=by decide +kernel
def mw:List ae:=[(0xaaaaaaaaaaaaaaaa,7,[4,2,3,1,5],false),(0x3333333333333333,7,[4,3,2,5,0],false),(0xf0f0f0f0f0f0f0f0,8,[5,0,4,3,1],false),(0xff00ff00ff00ff,6,[1,2,4,5,0],false),(0xf0f00000f0f,4,[1,5,0,3],false),(0x55555555,6,[4,2,3,1],false),(0xffffffff00000000,5,[0,1,3,2,4],true),(0x1111111111111111,5,[4,2,5,3],false)]
def mx:List ae:=[(0x505050505050505,5,[4,1,5,3],false),(0xa0a0a0a0a0a0a0a,5,[4,1,3,5],false),(0x5050505050505050,6,[5,4,3,1],false),(0xa0a0a0a0a0a0a0a0,6,[3,4,1,5],false),(0x55005500550055,4,[5,1,2,4],false),(0xaaaa0000aaaa0000,5,[3,2,1,5],false),(0xaaaaaaaa,6,[4,2,3,1],false),(0x5555555500000000,4,[1,3,2,4],true)]
def my:List ae:=[(0x303030303030303,5,[4,3,0,5],false),(0x3030303030303030,5,[4,3,5,0],false),(0x3333000033330000,5,[3,2,5,0],false),(0xf0000000f,3,[1,5,0],false),(0xf000f000f000f0,5,[1,5,4,0],false),(0xf0f00000f0f0,4,[1,5,0,3],false),(0xf0f00000f0f0000,6,[1,0,3,5],false),(0xf0f00000f0f00000,4,[3,5,0,1],false)]
def mA:List ae:=[(0x5050505,4,[4,1,3],false),(0x50505050,5,[3,4,1],false),(0xf0f0f0f000000000,4,[0,1,3,4],true),(0xff000000ff0000,5,[1,5,2,0],false),(0x55550000,4,[3,2,1],false),(0xffff000000000000,4,[0,1,3,2],true)]
def jk:List ae:=((mw ++ mx) ++ (my ++ mA))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jl:D di bN jk :=
  (fw (fw (show D di bN mw from ah (af (m:=0xa26481) iI nQ (by decide +kernel)) (ah (af (m:=0x82460a) iT n8 (by decide +kernel)) (ah (af (m:=0x2681a4) i8 oq (by decide +kernel)) (ah (af (m:=0x86042a) jd ox (by decide +kernel)) (ah (af (m:=0x408026) d8 fK (by decide +kernel)) (ah (af (m:=0x26480) jp m7 (by decide +kernel)) (ah (af (m:=0x1a6842) jg oz (by decide +kernel)) (ah (af (m:=0x628400) gJ kR (by decide +kernel)) (bi))))))))) (show D di bN mx from ah (af (m:=0x628040) np p6 (by decide +kernel)) (ah (af (m:=0x826041) gN k9 (by decide +kernel)) (ah (af (m:=0x246180) gH kF (by decide +kernel)) (ah (af (m:=0x842161) gO lh (by decide +kernel)) (ah (af (m:=0x280640) gI kL (by decide +kernel)) (ah (af (m:=0x812461) gM k3 (by decide +kernel)) (ah (af (m:=0x26481) jp m7 (by decide +kernel)) (ah (af (m:=0x184620) j6 oZ (by decide +kernel)) (bi)))))))))) (fw (show D di bN my from ah (af (m:=0x824006) gQ lA (by decide +kernel)) (ah (af (m:=0x624108) fJ iQ (by decide +kernel)) (ah (af (m:=0x612408) gP lu (by decide +kernel)) (ah (af (m:=0x400026) ec fk (by decide +kernel)) (ah (af (m:=0x460128) eG gY (by decide +kernel)) (ah (af (m:=0x408126) d8 fK (by decide +kernel)) (ah (af (m:=0x816024) iY og (by decide +kernel)) (ah (af (m:=0x412186) d8 fK (by decide +kernel)) (bi))))))))) (show D di bN mA from ah (af (m:=0x26040) mP pG (by decide +kernel)) (ah (af (m:=0x42160) gl jn (by decide +kernel)) (ah (af (m:=0x186142) fM i3 (by decide +kernel)) (ah (af (m:=0x410628) eG gY (by decide +kernel)) (ah (af (m:=0x12460) gi iq (by decide +kernel)) (ah (af (m:=0x116842) fM i3 (by decide +kernel)) (bi)))))))))
def mq:=(IC 64 (IC 32 (IC 16 (BC (JC 256 16 0xa0088000286890184878b8a840602030)) (BC (JC 256 16 0xe0876952a069026039846952e8695164b1d068616891690138d85810))) (IC 16 (BC (JC 256 16 0x222920298b61528e640a615147418e0922498c312241224542452242454164a18e1964d9)) (BC (JC 256 16 0xb06902692983692a87415a80692a84415a415984692a67b16a914229402950604140202a8e441a)))) (IC 32 (IC 16 (BC (JC 256 16 0xa2441a22918d1187692ab041b1209144198d8a1298208e0a4049448e1a687966a166d9)) (BC (JC 256 16 0x20622a654982672a6a016b296a296709ab8d122381421963392081200967200aa88d12c0))) (IC 16 (BC (JC 256 16 0x694920402a40c1208943c96b71687120670a6429672944914791c8708d016229)) (BC (JC 256 10 0x82018a0142c96a71650989016281424162492071)))))
def oC:=ak jk mq
def mt:Tabs:=((Index.flatten mq).map (aK true jk),[],[[]],[2,3,6,7,18,19,24,25,28,29,32,34,36,38,48,50,52,60],[0,1,4,5,8,9,10,11,12,13,14,15,16,17,20,21,22,23,26,27,30,31,33,35,37,39,40,41,42,43,44,45,46,47,49,51,53,54,55,56,57,58,59,61,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem m5:aC true di bN mt :=
  aq (ao jl (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem dj:Cf di bN mr mt 122 18 46 oC:=ab jj m5 (O _ _) (by decide +kernel)
def jm:bK:=K 105 0x1fb1793264bc99323661d8dc894 128 585 [0x57883a9d9cd423af5c3c100a94a4c88afce9c34544870355a8c093d6c34edae5b80e90beb0deeb9260cddaa32ab28]
def j0:bK:=K 245 0x1e6d8bb22e4c8e6af264e4c9f9327264f1327833a3627e87b88b93097e1644 128 585 [0x1e80031f8d01f2aa7b73e5c24c4ddb3569d19f36535185851adb2529f3a6478b05fbc66c17ad587bcefdbaf05fbb62bd59ae5bab5495119eb7acd6a12a1c07b6a5a11420e425011774487641222f8a162e38c77f1c71264771d3868c4dd10e24101764298c6b86dd4649c313]
def g4:=F Wd 86 (Y jm 102 128 [0x17a947dda19d6859e052773a57f773ad8a8656d0fd902b4f0f53a1fb8755fdc3bb7eee40aaa86b6b43f674052fc08f2a57ef80a5f8786742a81e353d7c397762a,0x38f651f421efc9ea6f115b467a9ca67a947d561efc9ea7467a9ca6])
def oD:=(B g4)
def fg:=F Wd 86 (Y jm 102 128 [0x755fdc3c052fc0a1ed57f133c0667b55333dbb15fb9da0bf0f0e1ed57f70f6eca78773daafeee7b7693c1f15dceb401e1ea7af70e5d0fe0b2e7b762a8675a027,0x172e72eed0e5cf19c3ad073c387b42cf0272773a31f675a1f8a49cb9e333ad57f72e78cceb762a1c3a1a78724e5ce8554387b414f8716ebdc2d57b875a1f8a1e,0x75378995b46c7724c577d4e53315df528e670f69fa10e6fc98ae0aefa9bc50f9ef142b71850b518524e5cdecada3397397558737e4c570577d4f19cb9bd95b46,0x2f7e4c577])
def fh:=F Wd 86 (Y jm 102 128 [0xb87c9c3ef2c74b8f4a7dea78c8f7260f3ad0])
def mu:=(fg ++ fh)
def oE:=(I 64 (B fg) (B fh))
def g5:=F Wd 86 (Y jm 102 128 [0x5c3daafee1edd8cf02ea70f682fc09c3da1fb87b55fdc3dbb7ecf68150f0e0ae5cf6829e1dcf6849e0fc15cb9ebd9d6803c382b973da0550e1ed013c387b404f,0x616a31f4a2724e5cdecada3397394ce1e33f420524e5cdee15b8ce1d6ab0e5cdee15b8ce1d6ed07fa9c3da0e78139272e78c7dc3d7b3ad0fdc3daafee1edd8a8,0x13e2171d2a3d2b9ee49c07c9cb3e58fd47dcbc9cdf9315c15a572fa9bc4e1f3de270adc613])
def oF:=(B g5)
def g6:=F Wd 86 (Y jm 102 128 [0x13e944e49cb9bdc2b719c3ad0870f6ab0e1edda1c3da054387b40cf0e1ed087870f6803c387b424f])
def oG:=(B g6)
def mv:=F Wd 86 ((U 128 73 [0x27ca80e96a8]).take 6)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oB:Lo di bN 10:=by
  have f5:=S dj (nx:=B []) (nl:=0) (Z bN 4) rfl rfl
  have q5:L bN 5 g4:=(f5 g4 (U 64 85 [0x2769a6a492492496559a69a685145]) (by decide +kernel))
  have e5:27 = g4.length:=by decide +kernel
  have f6:=S dj (nx:=oD) q5 e5 rfl
  have q6:L bN 6 mu:=(A (f6 fg (Y j0 122 256 [0x17df7e3b735c876e015eedc4dc5615cca428eea8ef508b1b18284210f2108415a10f9f0ad0f7fc485ebf667199c1cdefdcf5fc2bd444210843c842272c452108,0x16cd8c4c5080942571899d8d8a11ac37c2febe2baea673966a89aeaf9faeb62ba98aebac17c1fcd66bac27c0fc80fc0b80f7ff9aa0abefbffbf7befbf7bf7905,0x188f8307babcf77af19998b6a88337ef3333389f35098006000006672eb5604b88f296713e72e5c47b66c62d9b366cd9b36421e79cd8cdb36387f3339587f3131,0xc6fbb6f7ff8365a33cf09c6fc17ee1fd083309616e8584b1def3d6362f5f4b6658cf73eb22bccdffcd729c2f9eba9d53333389f350e75a333aec0febaf7bd87f,0x3084210420e47ccdce38cb13e72cceb563ad58eb56ad5ab56392f83fdc47a10f3cf061e0c62d23ef49f90abcf3cf3cf3cf3ddda43dced218ef76d968bfe3c596,0x642de91f45cd1536e48cf90f45a3253fb24924622fe3fd1709fde327eeda2d1ffc7890f1e3c78f1e3c78f145a4bddb345a43e05647f8bb9c6f194cdce784210,0x1421e7982f5d631063123cf477c9fa10f492492418df92fd613e3d01ef210886f]) (by decide +kernel)) (f6 fh (Y j0 122 256 [0x191df588c715c551843c51929e43c4878a108790f6a8837962bd18b2108421087a4924333]) (by decide +kernel)))
  have e6:71 = mu.length:=by decide +kernel
  have f7:=S dj (nx:=oE) q6 e6 rfl
  have q7:L bN 7 g5:=(f7 g5 (Y j0 122 256 [0x1771df399be7bc1ddde3eae4f4f1d17a74bec9dcd077be737ef73efbdfb407dd791ebe477778e4fd7dc77d71de9f64ee683bc8eeef1faf1e3d3d87bec9dcd077,0x615b95b80fb0e14407a3b870a12544ececc2845769fffb2962e61b14230d8f6c676b1963317276b19dac739441ea3b05135a30c453d7a0acad186c50317628be,0x1925428695118f1ad55d605c533716a8728e5d7b2ea8b12f65c9725c96b25a81f82fcb65cb657878aaaaa7d5ddfae74079b9de108412eeee6e4eeee56ee71ffd1,0x1b161aeed2233db9db9709eab96562c118530b9cc37e6c65aeed0a14cf6e76e560ffc59534206a88fef61be1fca4999d92549244c9241fc27b5de3c49d9b926b,0x18057773cb1bf416988bf276bbc2fc779e58cf8af294a529530982774cd758ef1146135a92318a17fa8c88fcd889f02ef0c8c956abb113f0feabce6c58b162c58,0x1959594f979ce655ddb9950b07f2a176e76cccd081bd2aac002964414888888889aee4ab23222d938804444422be285950a1489aee17c5330a142edce0a7c14d0,0x98b6a7af95520f6760c9565499ce5b43190ff2e5b695f96da59cbf9cb39672e5cb7e72096000012c12dddb2e59427cb2db9db33204b286fce4c64ff26266793,0x4cf5ad7bded77bd99fef5457b29f2dfdea53dd48bbd298f333c829de3f572f663fb56559d9d955535f55daa99faecaaab524fcc5b18cafb6eb631ec6cda18b6,0x98c631b6636cc6319ddf62d8b4ed6ed39eeed2cefb158b4ef535d6135a511463b918c4667aea715e7b94e23ccccce6bcea9999cbf983279d4ce8cceab56a96a5,0x1340c14cc2b5dc2e4299e6173ff985bb6e0b99150b2b49e148a068053c27933c2678739339ffc98cf79318db36f099cac9fe4f279f165683e576636f7bd98c663,0x4ace5aae5d3fcbdef7b36f7bd9ecf7bdef7bdef7bdef7bdef7bdb5f3ddefddadbe83fc9c0f9d1fd17d0fcaca965a0ffc595db71a7bf729fc5850a16542ca8010,0x101008000000022326bb958222f4a18a6f55860b6e225aabf8f12975fe4148888888888888f09e133c267855656674deabd99ef0577bdef7bc384ea3ce5cafcb3,0x65fe599825825825d6ace756adc582000400700020004015a0074012e00041aeed84f2b382f3aefadfacf972dd2d3ffe74aedbb74bfb0025bc04452ca59f0000,0x28b896aebd757bdef7a8bea2e7be97cdb36d29d6069dea6bac24a4a228c77ef489defaf8c46237738bf77abf89f33aaf4cae77a9f726571baa3eb3ab3ab3400,0x1977f064182f705cbcb20bd117b20c9fa4c5aadbe9e8305e8320dcfc192a3127fe16f42e9bde79e79e8f3d23c1890b7a16f52cfbf6bf4b44545c4a8bb4f967e8b,0x32a9b9c74667535e74675ab18cc67b3d99d479d6a96a57ffac26786675ad6e3e5bfc1835555647e43f59aeeacab5667fb55def7b5daa0fa7f36cdb82f417a0c1,0x133c1df6f077a9f784206793d66b75e7203d06833c2667d383acd639c05259cf33ac2731e663319ecf666f95f299eaf5e89946b1088cf33ee133b6f92f3d66bb3,0xd8ff7bdef6bb543f59e43c4878caad42d6fe8cd757bd2ebbba61afafa416557f991de51feef1ae8cb6f78c9557bb9bbc8df77ea05bc05bb9c6f55ddc02ccdce,0x6228ca3f21e2435dfc671219de243d88a32b8f1aa951aef249dec85d816924b8f935c926e495526a9945f5bf2aa4234fc3f7df7fe335554160b2311b4fb3f816,0xbb4ef3dc92cefd1f01aeed9ad6af11e1294924aaae7ea31af5a311dc4b254a908a93ebfcc462fc4bdf9f8ede7f677b1188c0b492cbe23119f8a78a94f13b4f1d,0x145de38d8aef4c5733c1df6e4eeefabbc778708e4975f24921c8670ce11c77d5de3bf4ce423926b924dc90e6a70ce11cabff6bdf1df794baeabad7e77cf80d77a,0x5dde9da66e73b81e0ef08420ef97d5df03de3a635ba2efb78e37629999e0efb727777d5de3c4bb93922ef1cebbf374dfbbd12ce6783bedc9dddf5778e6977272,0xbba5ddcddaeee4eee3]) (by decide +kernel))
  have e7:55 = g5.length:=by decide +kernel
  have f8:=S dj (nx:=oF) q7 e7 rfl
  have q8:L bN 8 g6:=(f8 g6 (Y j0 122 256 [0x2464e7776b71b80f4bae26bbb7a67d24a4bae775b07769748c9244bb11749c4bb12ec4d4b8134be4d2e94922ed2e4bfed69725e92979bf4a5dbb4925dc192497,0xeae23118d77a8673b4fffd88a31b0776c3f2c87e539d8661208ccc330ce5dad89ebd7b95f52fb9adf5cdbd53dfb9595d3b76d819dc187686dcddcda94a5d25d,0x399da03d88a3217f36330df626733b633d88a3336334db0f5f00816c4a6673ddcd735cdcaa83f8040d4dd83436771b93cbb635af01efd86711778570ae47ef2b,0x1ec57f2c5cb45f974a88888ba5cb151009a94956fa52407a92cf5249496fa92d7d497b253b24918925999963a07b94f73d4c462300c900c46232c543fd427cc81,0xe4198df04ce67419ec45199acd553dfcaa6caa89ec1fcaea66e6b9537339cee8d0d9dcaed752492e97498bdd7dd7def40f4bbd262d7b576aba9a4a5292ed55,0x2d6b633f39e2e2bf8b96fe2cdfbf19ae1c64d9338338318c6338338366666e5ec7ff613e76bb1188ca952477d5588c4655548fd566b39cd4ed5487d76228c8cf,0x5bba15fdbfd2ffbfdbfdb6b4135ed046f80ac117e099f06c1fb6e1c386b76d6edaddb5bb6ef6ddeda0db41bcb72d6b5ad85fce657da669bf7e36653cdf8df8cd,0x2568b9c3840d07e1028b9ccef81c3b4977fbf7e03b45de1a9ffa8efaca2e680d4f7d6eaaee53cdb34bfecdb36cdb36f7bdecdb36dad6b5ad6b61bcacae63dbb,0x12ca7ad4a6577a5300a625248c466b9ae49df03ae1446266e6b8984b5517d4039cbc424a49329351e94c88a3257f25998f28598444499b23126424664b2597ef,0xebaa9efabfab2ebd7babaf5a2ce7eeaa6aeb4df57b5487d557b525294a6a9349ab556a5bcf807d33e03eaa018fb6031f6c0901f26a80f814005666624924989,0x1733b5bb83600779af68219881c3310cc42ac1d0cc543300853ffd5f36f9f7df3ebfeabdb7d07f05e8b981facd53fd37d2fd27df26a7d205349aaabeabaead65,0x17abf3377388f89f4bd7fba68fdad7b0f76c3f99d17fed5eb76df5ba2d0fedce7776adc6e9ffaaeaaeaad6b5ada76d548fd19fb57b57b56aeab9daba703b1a1b,0x5dab71ba83f56ed6e4c97c9fd3d7fbd34ad6bd87bb63fccda54b4b53e9d5b9dab703b1a1b733b5bb8360eed8686070d0a61a1d0c3430743430d0c2a9f26f7ef9,0x294be4debdf2f59e6701eeed36b5ad6a5da9481334eb76df5bedce77]) (by decide +kernel))
  have e8:12 = g6.length:=by decide +kernel
  have f9:=S dj (nx:=oG) q8 e8 rfl
  have q9:L bN 9 mv:=(f9 mv (U 256 64 [0xb7b4b0b0b7a850b7c4b4b820b63110b101110118110111011100b0e840b7e0e4b0e7d0e830e1011110e7f0c0b0c800b0c0b0c0b0c0b0c0b0c0b0c0b0c0b0c0b]) (by decide +kernel))
  exact aj jj q9 (by decide +kernel)

def raw:Nat:=17287911228663136051
def wit:Circuit:=⟨[⟨.and,[5,0]⟩,⟨.or,[1,5]⟩,⟨.not,[7]⟩,⟨.or,[3,8]⟩,⟨.or,[2,8]⟩,⟨.and,[4,10]⟩,⟨.and,[11,3]⟩,⟨.not,[12]⟩,⟨.and,[13,9]⟩,⟨.and,[11,1]⟩,⟨.or,[6,14]⟩,⟨.or,[15,16]⟩],17⟩
theorem legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (kC raw) 12 :=
  ⟨wit,legal,by decide,fZ legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (kC raw) t):12 ≤ t:=by
  by_contra! hlt
  exact dw (T:=raw) (Tp:=bN) (V:=12) (p0:=0) (p1:=24) (p2:=56) (p3:=60)
    (by decide +kernel) (by decide +kernel) jj oB h hlt
end PEqualNP.Outside.V_meta_128903__k12

theorem PEqualNP.Outside.V_meta_128903__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17287911228663136051 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17287911228663136051 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128903__k12.upper, PEqualNP.Outside.V_meta_128903__k12.lower⟩
