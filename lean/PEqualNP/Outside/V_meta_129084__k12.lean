import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_129084__k12
open PEqualNP.CircuitLowerBounds
abbrev aM:=BitVec 64
abbrev aV:=Fin 64
def zero:aM:=0
def dm:aM:=BitVec.allOnes 64
def gj (a:aM):aM := ~~~a
def bC (d:Nat) (a b:aM):aM :=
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
theorem fE {u d} (h:aN u d) (a b:aM):bC d a b = bC (dr d) b a:=by
  rcases aO h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp only [bC,dr,Nat.reduceEqDiff,ite_false,ite_true,BitVec.and_comm,BitVec.or_comm]
theorem hU {u d} (h:aN u d):aN u (dr d) ∧ dr (dr d) = d:=by
  rcases aO h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨Or.inl (by decide),rfl⟩
  · exact ⟨Or.inl (by decide),rfl⟩
  · refine ⟨Or.inr ⟨hu,by decide⟩,rfl⟩
  · refine ⟨Or.inr ⟨hu,by decide⟩,rfl⟩
def Live (u:Bool) (aE:aM):Nat → Finset aM → Prop
  | 0,S=>S = {aE} ∧ aL aE
  | k + 1,S => ∃ (U:Finset aM) (a b:aM) (d:Nat),aN u d ∧ S = insert a (insert b U) ∧
      aL a ∧ aL b ∧ a ≠ b ∧
      bC d a b ∉ insert a (insert b U) ∧ Live u aE k (insert (bC d a b) U)
theorem Live.stop {u} {aE:aM} (hp:aL aE):Live u aE 0 {aE}:=⟨rfl,hp⟩
theorem Live.binary {u} {aE:aM} {k:Nat} {U:Finset aM} {a b:aM} {d:Nat} (hd:aN u d)
    (ha:aL a) (hb:aL b) (hab:a ≠ b)
    (hfresh:bC d a b ∉ insert a (insert b U)) (tail:Live u aE k (insert (bC d a b) U)) :
    Live u aE (k + 1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {aE:aM} {bh : ∀ (k:Nat) (S:Finset aM),Live u aE k S → Prop}
    (stop : ∀ (hp:aL aE),bh 0 {aE} (Live.stop hp))
    (binary : ∀ {k:Nat} {U:Finset aM} {a b:aM} {d:Nat} (hd:aN u d)
      (ha:aL a) (hb:aL b) (hab:a ≠ b)
      (hfresh:bC d a b ∉ insert a (insert b U)) (tail:Live u aE k (insert (bC d a b) U)),
      bh k (insert (bC d a b) U) tail →
      bh (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k:Nat} {S:Finset aM} (h:Live u aE k S):bh k S h:=by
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
private lemma h7 {u aE k S} (h:Live u aE k S):S.card ≤ k + 1:=by
  induction h using Live.ind with
  | stop hp=>simp only [Finset.card_singleton,Nat.zero_add,Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu:bC d a b ∉ U:=fun hm=>hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1:=Finset.card_insert_le (a:=a) (s:=insert b U)
    have h2:=Finset.card_insert_le (a:=b) (s:=U)
    omega
def bit (i:aV) (a:aM):Bool:=a.getLsbD i.val
private lemma bd (i):bit i zero = false:=by simp only [bit,zero];exact Nat.zero_testBit _
private lemma bt (i):bit i dm = true:=by simp only [bit,dm,BitVec.getLsbD_allOnes,i.isLt,decide_true]
private lemma cr (i) (a:aM):bit i (gj a) = !(bit i a):=by simp only [bit,gj,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
private lemma cc (i d) (a b:aM):bit i (bC d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b):=by
  unfold bC
  split_ifs <;> simp only [bit,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
theorem ba {a b:aM} (h : ∀ i,bit i a = bit i b):a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj=>h ⟨j,hj⟩
def cA (u:Bool) (a:aM):aM:=if u && bit 0 a then gj a else a
theorem ik (a:aM):cA false a = a:=rfl
theorem kD (a:aM):bit 0 (cA true a) = false:=by
  cases h:bit 0 a <;> simp only [cA,h,Bool.and_false,Bool.and_true,Bool.false_eq_true,ite_false,ite_true,cr,Bool.not_true]
theorem gA {u} {a:aM} (h:bit 0 a = false):cA u a = a:=by simp only [cA,h,Bool.and_false,Bool.false_eq_true,ite_false]
theorem jO (a:aM):gj (gj a) = a:=by simp only [gj,BitVec.not_not]
theorem hF (a:aM):cA true (gj a) = cA true a:=by
  cases h:bit 0 a <;> simp only [cA,cr,h,Bool.not_false,Bool.not_true,Bool.and_true,Bool.and_false,Bool.false_eq_true,ite_true,ite_false,jO]
theorem gC {a:aM} (h:aL (gj a)):aL a:=by
  refine ⟨?_,?_⟩
  · rintro rfl;exact h.2 (by decide)
  · rintro rfl;exact h.1 (by decide)
theorem gD {u} {a:aM} (h:aL (cA u a)):aL a:=by
  unfold cA at h
  split at h
  · exact gC h
  · exact h
def bX (d:Bool) (a b:aM):=if d then a ||| b else a &&& b
theorem bT (i) (d:Bool) (a b:aM):bit i (bX d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b):=by cases d <;> [simp only [bX,bit,Bool.false_eq_true,ite_false,BitVec.getLsbD_and];simp only [bX,bit,ite_true,BitVec.getLsbD_or]]
theorem il (d:Bool) (a b:aM) :
    ∃ e,e < 4 ∧ cA true (bX d a b) = bC e (cA true a) (cA true b):=by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply ba
    intro i
    cases d <;> cases ha:bit 0 a <;> cases hb:bit 0 b <;>
      simp only [cA,bT,ha,hb,cc,cr,Bool.and_true,Bool.and_false,
        Bool.or_false,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w:List aM) (g:Gate):aM :=
  let xs:=g.inputs.map (fun i=>w.getD i zero)
  match g.op with
  | .and=>xs.foldr (bX false) dm
  | .or=>xs.foldr (bX true) zero
  | .not=>gj (xs.headD zero)
  | _=>zero
def bQ:List Gate → List aM → List aM
  | [],w=>w
  | g :: gs,w=>bQ gs (w ++ [gv w g])
def aU (w:List aM) (v:aM):Prop:=v ∈ w ∨ ¬aL v
def cM (u:Bool) (w:List aM) (v:aM):Prop:=aU w (cA u v)
private lemma fF (a:aM) :
    bC 0 a dm = a ∧ bC 1 a zero = a ∧
    bC 0 a zero = zero ∧ bC 1 a dm = dm ∧
    bC 0 a a = a ∧ bC 1 a a = a ∧ bC 2 a a = zero ∧ bC 3 a a = zero ∧ bC 2 a zero = a ∧
    bC 3 zero a = a ∧ bC 2 zero a = zero ∧ bC 3 a zero = zero ∧ bC 0 zero a = zero ∧ bC 1 zero a = a ∧
    bC 0 dm a = a ∧ bC 1 dm a = dm:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply ba <;> intro i <;>
    simp only [cc,bd,bt,Nat.reduceEqDiff,ite_false,ite_true,
      Bool.and_true,Bool.or_false,Bool.and_false,Bool.or_true,Bool.false_and,Bool.false_or,
      Bool.true_and,Bool.true_or,Bool.and_self,Bool.or_self,Bool.not_true,Bool.not_false,Bool.and_not_self,Bool.not_and_self]
private lemma jN:gj zero = dm ∧ gj dm = zero:=by decide
private lemma cU {w:List aM} {a:aM} (h:aU w a) :
    a = zero ∨ a = dm ∨ a ∈ w ∧ aL a:=by
  by_cases hz:a = zero
  · exact Or.inl hz
  by_cases ho:a = dm
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x=>x ⟨hz,ho⟩),hz,ho⟩)
def cL (u:Bool) (w:List aM) (z:aM):Prop :=
  ∃ d a b,aN u d ∧ a ∈ w ∧ b ∈ w ∧ aL a ∧ aL b ∧ a ≠ b ∧ z = bC d a b
private lemma gJ {u w a b} (d:Nat) (hd:aN u d) (ha:aU w a) (hb:aU w b)
    (no:u = true → a ≠ dm ∧ b ≠ dm) :
    aU w (bC d a b) ∨ cL u w (bC d a b):=by
  have rz:aU w zero:=Or.inr (fun h=>h.1 rfl)
  have ro:aU w dm:=Or.inr (fun h=>h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩:=fF a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩:=fF b
  by_cases he:a = b
  · subst b
    left
    rcases aO hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases cU ha with rfl | rfl | ⟨ham,hap⟩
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
  rcases cU hb with rfl | rfl | ⟨hbm,hbp⟩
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
theorem dQ (a:aM):cA true a ≠ dm:=by
  intro h
  have:=kD a
  rw [h,bt] at this
  exact Bool.noConfusion this
theorem eR {u w a b} (d:Bool) (ha:cM u w a) (hb:cM u w b) :
    cM u w (bX d a b) ∨ cL u w (cA u (bX d a b)):=by
  cases u
  · have e:bX d a b = bC (if d then 1 else 0) a b:=by cases d <;> rfl
    have h:=gJ (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h=>Bool.noConfusion h)
    unfold cM
    simp only [ik] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩:=il d a b
    unfold cM
    rw [eq]
    exact gJ e (Or.inr ⟨rfl,he⟩) ha hb (fun _=>⟨dQ a,dQ b⟩)
theorem bY {u w} {v:aM} (h:v = zero ∨ v = dm):cM u w v:=by
  refine Or.inr fun hp => ?_
  have:=gD hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma db {u} (w:List aM) (i:Nat):cM u (w.map (cA u)) (w.getD i zero):=by
  simp only [List.getD_eq_getElem?_getD]
  cases h:w[i]? with
  | none=>exact bY (Or.inl rfl)
  | some a=>exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem jR {w a} (h:cM true w a):cM true w (gj a):=by
  unfold cM
  rwa [hF]
def aW (g:Gate):Bool:=match g.op with
  | .not=>true
  | _=>false
private lemma iy (u:Bool) (w:List aM) (g:Gate)
    (h:g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono:u = false → aW g = false) :
    cM u (w.map (cA u)) (gv w g) ∨ (aW g = false ∧ cL u (w.map (cA u)) (cA u (gv w g))):=by
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩:=h
  have prim (d:Bool):cM u (w.map (cA u)) ((l.map (fun i=>w.getD i zero)).foldr (bX d) (if d then zero else dm)) ∨
      cL u (w.map (cA u)) (cA u ((l.map (fun i=>w.getD i zero)).foldr (bX d) (if d then zero else dm))):=by
    have unit (v:aM):bX d v (if d then zero else dm) = v:=by
      apply ba
      intro i
      cases d <;> [simp only [ite_false,Bool.false_eq_true,bT,bt,Bool.and_true];simp only [ite_true,bT,bd,Bool.or_false]]
    cases l with
    | nil=>exact Or.inl (bY (by cases d <;> [exact Or.inr rfl;exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (db w i)
      | cons j l =>
        cases l with
        | cons a l=>simp only [List.length_cons] at hl;omega
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact eR d (db w i) (db w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h=>⟨rfl,h⟩)
  · exact (prim true).imp id (fun h=>⟨rfl,h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil=>exact bY (Or.inr (by simp only [gv,List.map_nil,List.headD_nil,jN]))
    | cons i l=>exact jR (db w i)
private lemma eS {u aE} {w:List aM} {z:aM} {k S c} (h:Live u aE k S)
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
        let U:=S.erase (bC d a b)
        have ht:Live u aE k (insert (bC d a b) U):=(Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U,v ∈ w:=by
          intro v hv
          obtain ⟨hne,hm⟩:=Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h=>hne (List.mem_singleton.mp h))
        have hf:bC d a b ∉ insert a (insert b U):=by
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
private lemma jV {u aE} (gs:List Gate) (w:List aM)
    (legal : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono:u = false → ∀ g ∈ gs,aW g = false)
    (hp:aL aE) (hout:aE ∈ (bQ gs w).map (cA u)) :
    ∃ k S,k ≤ gs.countP (fun g => !aW g) ∧ Live u aE k S ∧ ∀ a ∈ S,a ∈ w.map (cA u):=by
  induction gs generalizing w with
  | nil=>exact ⟨0,{aE},Nat.zero_le _,Live.stop hp,fun a ha=>by rw [Finset.mem_singleton.mp ha];exact hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩:=ih (w ++ [gv w g]) (fun a ha=>legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha=>mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep:=iy u w g (legal g (List.mem_cons_self ..)) (fun hu=>mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : aU (w.map (cA u)) (cA u (gv w g)) ∨
        ((if aW g then 0 else 1) = 1 ∧ cL u (w.map (cA u)) (cA u (gv w g))) :=
      rep.imp id (fun h=>⟨by simp only [h.1,Bool.false_eq_true,ite_false],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩:=eS ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn:aW g <;> simp only [hn,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] at hl ⊢ <;> omega
private lemma it (i) (w:List aM) (j:Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero):=by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none=>exact (bd _).symm
  | some a=>rfl
private lemma kH (i) (g:Gate) (w:List aM)
    (hg:g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j=>(w.map (bit i)).getD j false):=by
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [gv,it]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil=>exact bt _
    | cons a l ih =>
      change bit i (bX false _ _) = (_ && _)
      rw [bT];exact congrArg (fun x=>bit i (w.getD a zero) && x) ih
  · induction l with
    | nil=>exact bd _
    | cons a l ih =>
      change bit i (bX true _ _) = (_ || _)
      rw [bT];exact congrArg (fun x=>bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (gj zero) = !false
      rw [cr,bd]
    | cons a l=>exact cr _ _
private lemma fc (gs:List Gate) (i) (w:List aM)
    (hg : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) :
    (bQ gs w).map (bit i) =
    gs.foldl (fun (l:List Bool) g=>l ++ [g.op.eval (g.inputs.map fun j=>l.getD j false)]) (w.map (bit i)):=by
  induction gs generalizing w with
  | nil=>rfl
  | cons g gs ih =>
    change (bQ gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha=>hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,kH i g w (hg g (List.mem_cons_self ..))]
abbrev aB (R:Type):=R → Bool
def fD {R} (a:aB R):aB R:=fun r => !(a r)
def aJ {R} (isOr:Bool) (a b:aB R):aB R :=
  if isOr then fun r=>a r || b r else fun r=>a r && b r
def dq {R} (d:Nat) (a b:aB R):aB R :=
  if d = 0 then aJ false a b else if d = 1 then aJ true a b else
    if d = 2 then aJ false a (fD b) else aJ false (fD a) b
def aq {R} (a:aB R):Prop := ∃ b:Bool,a = fun _=>b
noncomputable def bP {R} (a:aB R):Nat:=by
  classical exact if aq a then 1 else 0
noncomputable def dX {R} (xs:List (aB R)):Nat:=(xs.map bP).sum
def H {R} (u:Bool) (kG:List (aB R)) (v:aB R):Prop :=
  v ∈ kG ∨ aq v ∨ (u = true ∧ fD v ∈ kG)
def eh {R} (u:Bool) (kG xs:List (aB R)) := ∀ a ∈ xs,H u kG a
def Reach {R} (u:Bool) (ak:List (aB R)):Nat → List (aB R) → Prop
  | 0,b=>b = ak
  | p + 1,c => ∃ (op:Bool) (ad:List (aB R)) (a b:aB R),Reach u ak p ad ∧ H u ad a ∧
      H u ad b ∧ c = aJ op a b :: ad
theorem Reach.start {R u} {ak:List (aB R)}:Reach u ak 0 ak:=rfl
theorem Reach.two {R u} {ak:List (aB R)} {p ad a b} (op:Bool) (h:Reach u ak p ad)
    (ha:H u ad a) (hb:H u ad b):Reach u ak (p + 1) (aJ op a b :: ad) :=
  ⟨op,ad,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {ak:List (aB R)} {bh : ∀ p ad,Reach u ak p ad → Prop}
    (start:bh 0 ak Reach.start)
    (two : ∀ {p ad a b} (op:Bool) (h:Reach u ak p ad) (ha:H u ad a)
      (hb:H u ad b),bh p ad h →
      bh (p + 1) (aJ op a b :: ad) (Reach.two op h ha hb))
    {p ad} (h:Reach u ak p ad):bh p ad h:=by
  induction p generalizing ad with
  | zero=>obtain rfl:=h;exact start
  | succ p ih=>obtain ⟨op,ad,a,b,h,ha,hb,rfl⟩:=h;exact two op h ha hb (ih h)
def aK {α:Type} (qR:Bool) (x:α) (xs:List α):=if qR then x :: xs else xs
def Run {R} (u:Bool) (bz:aB R):Nat → List (aB R) → Prop
  | 0,zs=>List.Perm [bz] zs
  | s + 1,zs => ∃ (op:Nat) (ka kb:Bool) (a b:aB R) (an:List (aB R)),aN u op ∧ (a :: b :: an).Perm zs ∧
      Run u bz s (dq op a b :: aK ka a (aK kb b an))
theorem Run.stop {R u} {bz:aB R}:Run u bz 0 [bz]:=List.Perm.refl _
theorem Run.perm {R u} {bz:aB R} {s:Nat} {xs zs:List (aB R)} (p:xs.Perm zs)
    (h:Run u bz s xs):Run u bz s zs:=by
  cases s with
  | zero=>exact List.Perm.trans h p
  | succ s=>obtain ⟨op,ka,kb,a,b,an,hd,q,h⟩:=h;exact ⟨op,ka,kb,a,b,an,hd,q.trans p,h⟩
theorem Run.two {R u} {bz:aB R} {s:Nat} {a b:aB R} {an:List (aB R)} (op:Nat) (hd:aN u op) (ka kb:Bool)
    (h:Run u bz s (dq op a b :: aK ka a (aK kb b an))):Run u bz (s + 1) (a :: b :: an) :=
  ⟨op,ka,kb,a,b,an,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {bz:aB R} {bh : ∀ s ws,Run u bz s ws → Prop}
    (stop:bh 0 [bz] Run.stop)
    (perm : ∀ {s xs zs} (p:List.Perm xs zs) (h:Run u bz s xs),bh s xs h → bh s zs (Run.perm p h))
    (two : ∀ {s a b an} (op:Nat) (hd:aN u op) (ka kb:Bool) (h:Run u bz s (dq op a b :: aK ka a (aK kb b an))),
      bh s _ h → bh (s + 1) (a :: b :: an) (Run.two op hd ka kb h))
    {s ws} (h:Run u bz s ws):bh s ws h:=by
  induction s generalizing ws with
  | zero=>exact perm h Run.stop stop
  | succ s ih=>obtain ⟨op,ka,kb,a,b,an,hd,p,h⟩:=h;exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem cm {R} (a:aB R) (xs):dX (a :: xs) = bP a + dX xs:=by simp only [dX,List.map_cons,List.sum_cons]
theorem ew {R} (a:aB R) (xs) (k:Bool):dX xs ≤ dX (aK k a xs):=by
  cases k;exact Nat.le_refl _;exact Nat.le_add_left ..
theorem bR {R} {a:aB R} (h:aq a):aq (fD a):=by obtain ⟨v,rfl⟩:=h;exact ⟨!v,rfl⟩
theorem ck {R} (a:aB R):fD (fD a) = a:=by funext r;simp only [fD,Bool.not_not]
theorem fG {R} (a:aB R):bP (fD a) = bP a:=by
  have:aq (fD a) ↔ aq a:=⟨fun h=>ck a ▸ bR h,bR⟩
  by_cases h:aq a
  · simp only [bP,h,this.mpr h,ite_true]
  · simp only [bP,h,show ¬aq (fD a) from fun x=>h (this.mp x),ite_false]
theorem bB {R u} {ad:List (aB R)} {a} (hu:u = true) (h:H u ad a):H u ad (fD a):=by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(ck a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (bR h))
  · exact Or.inl h
theorem el {R} {a b:aB R} (op) (h:aq a) (g:aq b):aq (aJ op a b):=by
  obtain ⟨v,rfl⟩:=h;obtain ⟨w,rfl⟩:=g;cases op <;> exact ⟨_,rfl⟩
theorem em {R u} (op) {a b:aB R} {ad}
    (h:aq a ∨ aq b) (ha:H u ad a) (hb:H u ad b):H u ad (aJ op a b):=by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false,by funext x;simp only [aJ,Bool.false_eq_true,ite_false,Bool.false_and]⟩)
    · simpa only [aJ,Bool.false_eq_true,ite_false,Bool.true_and] using hb
    · simpa only [aJ,ite_true,Bool.false_or] using hb
    · exact Or.inr (Or.inl ⟨true,by funext x;simp only [aJ,ite_true,Bool.true_or]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false,by funext x;simp only [aJ,Bool.false_eq_true,ite_false,Bool.and_false]⟩)
    · simpa only [aJ,Bool.false_eq_true,ite_false,Bool.and_true] using ha
    · simpa only [aJ,ite_true,Bool.or_false] using ha
    · exact Or.inr (Or.inl ⟨true,by funext x;simp only [aJ,ite_true,Bool.or_true]⟩)
theorem bo {R u} {ad v} (w:aB R) (h:H u ad v):H u (w :: ad) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem gl {R u} (ak:List (aB R)) {p ad a b} (op) (hp:Reach u ak p ad)
    (ha:H u ad a) (hb:H u ad b) :
    ∃ q az,Reach u ak q az ∧ H u az (aJ op a b) ∧
      (∀ v,H u ad v → H u az v) ∧ q + bP a + bP b ≤ p + 1 + bP (aJ op a b):=by
  classical
  by_cases c:aq a ∨ aq b
  · refine ⟨p,ad,hp,em op c ha hb,fun _ h=>h,?_⟩
    by_cases ca:aq a <;> by_cases cb:aq b
    · simp only [bP,ca,cb,el op ca cb,ite_true];omega
    · simp only [bP,ca,cb,ite_true,ite_false];omega
    · simp only [bP,ca,cb,ite_true,ite_false];omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬aq a:=fun h=>c (Or.inl h)
    have cb : ¬aq b:=fun h=>c (Or.inr h)
    refine ⟨p + 1,_,Reach.two op hp ha hb,Or.inl (List.mem_cons_self ..),fun _ h=>bo _ h,?_⟩
    simp only [bP,ca,cb,ite_false];omega
theorem d6 {R u} {ad:List (aB R)} {d a b} (hd:aN u d) (ha:H u ad a) (hb:H u ad b) :
    ∃ op x y,dq d a b = aJ op x y ∧ H u ad x ∧ H u ad y ∧ bP x = bP a ∧ bP y = bP b:=by
  rcases aO hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,fD b,rfl,ha,bB hu hb,rfl,fG b⟩
  · exact ⟨false,fD a,b,rfl,bB hu ha,hb,fG a,rfl⟩
theorem fH {R u} (ak:List (aB R)) {p ad a b} (d) (hd:aN u d) (hp:Reach u ak p ad)
    (ha:H u ad a) (hb:H u ad b) :
    ∃ q az,Reach u ak q az ∧ H u az (dq d a b) ∧
      (∀ v,H u ad v → H u az v) ∧ q + bP a + bP b ≤ p + 1 + bP (dq d a b):=by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩:=d6 hd ha hb
  rw [e,← cx,← cy]
  exact gl ak op hp hx hy
theorem de {α:Type} {k:Bool} {x a:α} {xs} (h:x ∈ aK k a xs):x = a ∨ x ∈ xs:=by
  cases k;exact Or.inr h;exact List.mem_cons.mp h
theorem dx {R u} {bz:aB R} (nc : ¬aq bz) {s ws}
    (h:Run u bz s ws) (ak:List (aB R)) {p ad}
    (hp:Reach u ak p ad) (hs:eh u ad ws) :
    ∃ q az,Reach u ak q az ∧ H u az bz ∧ q + dX ws ≤ p + s:=by
  classical
  induction h using Run.ind generalizing p ad with
  | stop=>exact ⟨p,ad,hp,hs _ (List.mem_cons_self ..),by simp only [dX,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,bP,nc,ite_false];omega⟩
  | perm eq _ ih =>
    have iz:eh u ad _:=fun v hv=>hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩:=ih hp iz
    exact ⟨q,W,hW,hv,by simpa only [dX,← (eq.map bP).sum_eq] using hl⟩
  | @two s a b an op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩:=fH ak op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht:eh u T (dq op a b :: aK ka a (aK kb b an)):=by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v;apply hs
        rcases de hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (de hh))
    obtain ⟨q,W,hW,hv,hl⟩:=ih hT ht
    have dV:=ew a (aK kb b an) ka
    have hlen' := ew b an kb
    rw [cm] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [cm,cm]
    omega
def aj (a:aM):aB aV:=fun r=>bit r a
def bO (f:aB aV):aM:=(BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bk (f:aB aV) (r:aV):bit r (bO f) = f r:=by
  simp only [bit,bO,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn,r.isLt,dite_true,Option.getD_some]
theorem cj (v:aM):bO (aj v) = v:=by
  apply BitVec.eq_of_getLsbD_eq;intro j hj;exact bk (aj v) ⟨j,hj⟩
theorem eo (f:aB aV):aj (bO f) = f:=by funext r;exact bk f r
theorem kE (a:aM):aj (gj a) = fD (aj a):=by funext r;exact cr _ _
theorem hG (d:Nat) (a b:aM):aj (bC d a b) = dq d (aj a) (aj b):=by
  funext r;simp only [aj,cc,dq];split_ifs <;> rfl
theorem fL {α β:Type} (f:α → β) (d:Bool) (a:α) (l:List α) :
    (aK d a l).map f = aK d (f a) (l.map f):=by cases d <;> rfl
theorem cI {α:Type} (k:Bool) (a:α) (l:List α)
    (hn:l.Nodup) (ha:a ∉ l):(aK k a l).Nodup:=by cases k;exact hn;exact List.nodup_cons.mpr ⟨ha,hn⟩
theorem dc (k:Bool) (a:aM) (l:List aM) :
    (aK k a l).toFinset = if k then insert a l.toFinset else l.toFinset:=by cases k;rfl;exact List.toFinset_cons ..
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
theorem fJ {u} {T:aM} {k S} (h:Live u T k S) (v:List aM)
    (hv:v.Nodup) (eqv:v.toFinset = S):Run u (aj T) k (v.map aj):=by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq:[T].Perm v:=by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv;rw [eqv];ext x;simp only [List.mem_toFinset,List.mem_singleton,Finset.mem_singleton]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let an:=((U.erase a).erase b).toList
    let ka:=decide (a ∈ U)
    let kb:=decide (b ∈ U)
    let mid:=aK kb b an
    let tail:=aK ka a mid
    have er:an.toFinset = (U.erase a).erase b:=Finset.toList_toFinset _
    have ar:a ∉ an:=fun h=>Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br:b ∉ an:=fun h=>Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
    have hr:an.Nodup:=Finset.nodup_toList _
    have bm:=cI kb b an hr br
    have am:a ∉ mid:=by
      cases h:kb
      · dsimp only [mid,aK];rw [h];exact ar
      · dsimp only [mid,aK];rw [h];intro hm;exact (List.mem_cons.mp hm).elim hab ar
    have nd:=cI ka a mid bm am
    have ht:tail.toFinset = U:=by
      change (aK ka a (aK kb b an)).toFinset = U
      rw [dc,dc,er]
      exact cd a b U
    have hf:bC d a b ∉ tail:=fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress:=ih (bC d a b :: tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by rw [List.toFinset_cons,ht])
    change Run _ _ _ ((bC d a b :: aK ka a (aK kb b an)).map aj) at progress
    rw [List.map_cons,fL,fL,hG] at progress
    have perm:(a :: b :: an).Perm v:=by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm=>(List.mem_cons.mp hm).elim hab ar,List.nodup_cons.mpr ⟨br,hr⟩⟩) hv
      rw [List.toFinset_cons,List.toFinset_cons,er,eqv]
      ext j
      simp only [Finset.mem_insert,Finset.mem_erase]
      exact ⟨fun h=>h.elim (fun ha' => Or.inl ha') (fun h=>h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h=>Or.inr (Or.inr h.2.2))),
             fun h=>h.elim (fun ha' => Or.inl ha') (fun h=>h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj=>if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb',ha',hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem io (f:aB aV):bO (fD f) = gj (bO f):=by
  rw [← cj (gj (bO f)),kE,eo]
theorem gg (d:Bool) (f g:aB aV):bO (aJ d f g) = bX d (bO f) (bO g):=by
  apply ba;intro r;rw [bk,bT,bk,bk];cases d <;> rfl
theorem cg {u} {ad:List (aB aV)} {a} (h:H u ad a) :
    cM u ((ad.map bO).map (cA u)) (bO a):=by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply bY
    cases b
    · exact Or.inl (ba fun i=>(bk _ i).trans (bd i).symm)
    · exact Or.inr (ba fun i=>(bk _ i).trans (bt i).symm)
  · have:=io a
    refine Or.inl ?_
    rw [← hF,← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem ef {u} {ak:List (aB aV)} {p ad}
    (h:Reach u ak p ad) {T k S} (run:Live u T k S)
    (sub : ∀ a ∈ S,a ∈ (ad.map bO).map (cA u)) :
    ∃ l V,l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V,a ∈ (ak.map bO).map (cA u):=by
  induction h using Reach.ind generalizing k S with
  | start=>exact ⟨k,S,by omega,run,sub⟩
  | @two p ad a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,gg] at sub
    have rep:=eR d (cg ha) (cg hb)
    obtain ⟨k',S',hk,run',sub'⟩:=eS (c:=1) run (rep.imp id (fun h=>⟨rfl,h⟩))
      (fun a hm=>(List.mem_cons.mp (sub a hm)).elim (fun e=>List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l,V,hl,hr,hs⟩:=ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def aY (a:aM):Bool := !(bit 0 a)
theorem hD {u} {w:List aM} (h:w.all aY = true):w.map (cA u) = w:=by
  have e:w.map (cA u) = w.map id:=by
    apply List.map_congr_left
    intro a ha
    exact gA (by have hw:=List.all_eq_true.mp h a ha;simp only [aY,Bool.not_eq_true'] at hw;exact hw)
  rw [e,List.map_id]
theorem gE {u} {ak:List aM} {p ad T} (hp:aL T) (nT:aY T = true) (nR:ak.all aY = true)
    (h:Reach u (ak.map aj) p ad) (hit:H u ad (aj T)) :
    ∃ k S,k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S,a ∈ ak:=by
  have hm:=cg hit
  rw [cj] at hm
  unfold cM at hm
  rw [gA (by simp only [aY,Bool.not_eq_true'] at nT;exact nT)] at hm
  have mem:=hm.resolve_right (fun hn=>hn hp)
  obtain ⟨l,V,hl,hr,hs⟩:=ef h (Live.stop hp) (fun a ha=>by rw [Finset.mem_singleton.mp ha];exact mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e:(ak.map aj).map bO = ak:=by simp only [List.map_map,Function.comp_def,cj,List.map_id']
  rw [e,hD nR] at hs
  exact hs
theorem bN {u T k S} (h:Live u T k S) {r s:aV}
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
theorem dk {u T k S} (h:Live u T k S) (ak:List aM) (a:aM)
    (sub : ∀ v ∈ S,v ∈ ak) (r s:aV) (diff:bit r T ≠ bit s T)
    (isolated : ∀ v ∈ ak,v ≠ a → bit r v = bit s v):a ∈ S:=by
  obtain ⟨v,hv,hd⟩:=bN h diff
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
def kO (u:Bool) (ak:List aM) (T:aM) (L:Nat):Prop :=
  ∀ p ad,Reach u (ak.map aj) p ad → H u ad (aj T) → L ≤ p
def ao (u:Bool) (T:aM) (cap:Nat) (S:Finset aM):Prop := ∀ k,k ≤ cap → ¬Live u T k S
def dn (T:aM) (ak:List aM) (a:aM):Prop :=
  ∃ r s:aV,bit r T ≠ bit s T ∧ ∀ v ∈ ak,v ≠ a → bit r v = bit s v
theorem ds {u ak T L} (hp:aL T) (nT:aY T = true) (nR:ak.all aY = true)
    (essential : ∀ a ∈ ak,dn T ak a)
    (noRun:ao u T L ak.toFinset):kO u ak T (L + 1):=by
  intro p ad h ha
  obtain ⟨k,S,hk,run,hs⟩:=gE hp nT nR h ha
  have he:ak.toFinset = S:=by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩:=essential _ hm
    exact dk run ak a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem bV {v:aM} (hv:aL v) : ¬aq (aj v):=by
  rintro ⟨b,h⟩
  have hr:cM false [] v:=by
    apply bY
    cases b
    · exact Or.inl (ba fun i=>(congrFun h i).trans (bd i).symm)
    · exact Or.inr (ba fun i=>(congrFun h i).trans (bt i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a:Nat):aM:=BitVec.ofNat 64 a
def bD:Nat:=18446744073709551615
def fA (w p:Nat):Bool:=Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem gI (w p:Nat):fA w p = w.testBit p:=by
  unfold fA
  rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
def fB (w m:Nat):Bool := !(Nat.beq (Nat.land w m) 0)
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
theorem aC (r:aV) (a:Nat):bit r (W a) = a.testBit r.val:=by
  unfold bit W;rw [BitVec.getLsbD_ofNat];simp only [r.isLt,decide_true,Bool.true_and]
theorem aF (a b i:Nat):(Nat.land a b).testBit i = (a.testBit i && b.testBit i):=Nat.testBit_and ..
theorem bE (a b i:Nat):(Nat.lor a b).testBit i = (a.testBit i || b.testBit i):=Nat.testBit_or ..
theorem cF (a b i:Nat):(Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i):=Nat.testBit_xor ..
theorem kC {a b:Nat} (h:a ≠ b):Nat.beq a b = false:=by
  cases e:Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem cf (w p:Nat):fB w (Nat.pow 2 p) = w.testBit p:=by
  unfold fB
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
    rw [kC hnz];rfl
theorem iq (o a b:Nat):W (nb o a b) = bC o (W a) (W b):=by
  apply ba;intro r;rw [cc,aC,aC,aC]
  by_cases h0:o = 0
  · subst h0;exact aF a b _
  by_cases h1:o = 1
  · subst h1;exact bE a b _
  by_cases h2:o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [cF,aF];cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb;rw [kC h0,kC h1,kC h2];simp only [Bool.cond_false,h0,h1,h2,ite_false]
    rw [cF,aF];cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem iu (u:Bool) (o:Nat) (h:(u || Nat.blt o 2) = true) : ∃ e,aN u e ∧ ∀ a b,bC o a b = bC e a b:=by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _=>rfl⟩;simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h:o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _=>rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0:o ≠ 0:=by omega
      have h1:o ≠ 1:=by omega
      have h2:o ≠ 2:=by omega
      simp only [bC,h0,h1,h2,Nat.reduceEqDiff,ite_false]
theorem m9:W bD = dm:=by
  apply ba;intro r;rw [aC,bt];revert r;decide +kernel
theorem kP {a b:Nat} (ha:a < 2 ^ 64) (hb:b < 2 ^ 64) (h:W a = W b):a = b:=by
  have:=congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def bi (R:List Nat):List aM:=R.map fun i=>W (xN i)
def hL (u:Bool) (R:List Nat) (T L:Nat):Prop:=kO u (bi R) (W T) L
def bq (T:Nat) (R:List Nat) (E:List (Nat × Nat × Nat)):Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (bi R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e=>decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i=>i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev oc (T:Nat) (R:List Nat):Prop :=
  T < 2 ^ 64 ∧ aY (W T) = true ∧ (bi R).Nodup ∧ (bi R).all aY = true ∧
  (∀ a ∈ bi R,dn (W T) (bi R) a) ∧ aL (W T)
theorem bS {T R E} (h:bq T R E = true):oc T R:=by
  simp only [bq,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩:=h
  have ess : ∀ a ∈ bi R,dn (W T) (bi R) a:=by
    intro a ha
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e,hem,rfl⟩:=List.mem_map.mp hi
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩:=he e hem
    refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,?_,?_⟩
    · rw [aC,aC];intro eq;simp only [eq,bne_self_eq_false,Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hv
      rw [aC,aC]
      have:=h4 j hj
      simp only [Bool.or_eq_true,beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT,?_,nd,?_,ess,?_⟩
  · have:bit 0 (W T) = false:=(aC 0 T).trans h0;simp only [aY,this,Bool.not_false]
  · rw [List.all_eq_true];intro a ha;obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    have:bit 0 (W (xN i)) = false:=(aC 0 _).trans (by have hp:=pr i hi;cases he:(xN i).testBit 0;exact he;rw [he] at hp;exact Bool.noConfusion hp)
    simp only [aY,this,Bool.not_false]
  · cases R with
    | nil=>exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r,s,hd,_⟩:=ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh;rw [hh,bd,bd] at hd;exact hd rfl
      · intro hh;rw [hh,bt,bt] at hd;exact hd rfl
theorem oh {u T R E K} (hB:bq T R E = true) (h:ao u (W T) K (bi R).toFinset) :
    hL u R T (K + 1):=by
  have b:=bS hB
  exact ds b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem eW : ∀ (i:Fin 6) (q:Fin 64),(xN i.val).testBit q.val = q.val.testBit i.val:=by
  intro i;fin_cases i <;> decide +kernel
def be (ws:List aM) (a b:aM) (d:Nat) (ka kb:Bool):List aM :=
  bC d a b :: aK ka a (aK kb b ((ws.erase a).erase b))
theorem es {l:List aM} (h:l.Nodup) (a:aM):(l.erase a).toFinset = l.toFinset.erase a:=by
  ext x;simp only [List.mem_toFinset,h.mem_erase_iff,Finset.mem_erase]
theorem hS {u} {T:aM} {cap:Nat} {ws:List aM} (hn:ws.Nodup) (out:T ∉ ws)
    (twoStep : ∀ a ∈ ws,∀ b ∈ ws,∀ d,aN u d → ∀ ka kb,a ≠ b → bC d a b ∉ ws →
      aL (bC d a b) → (be ws a b d ka kb).length ≤ cap →
      ao u T (cap - 1) (be ws a b d ka kb).toFinset) :
    ao u T cap ws.toFinset:=by
  classical
  intro k hk h
  generalize he:ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp=>exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am:a ∈ ws:=List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm:b ∈ ws:=List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh:bC d a b ∉ ws:=fun h=>hf (he ▸ List.mem_toFinset.mpr h)
    have hz:=dz tail _ (Finset.mem_insert_self _ _)
    let ka:=decide (a ∈ U)
    let kb:=decide (b ∈ U)
    let an:=(ws.erase a).erase b
    have er:an.toFinset = (ws.toFinset.erase a).erase b:=by
      rw [show an = (ws.erase a).erase b by rfl,es (hn.erase _) b,es hn a]
    have her:((insert a (insert b U)).erase a).erase b = (U.erase a).erase b:=by
      ext j;simp only [Finset.mem_erase,Finset.mem_insert]
      exact ⟨fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,hj.elim (fun h=>absurd h haj) (fun h=>h.elim (fun h=>absurd h hbj) id)⟩,
             fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,Or.inr (Or.inr hj)⟩⟩
    have ke:(aK ka a (aK kb b an)).toFinset = U:=by
      rw [dc,dc,er,he,her]
      exact cd a b U
    have rn:an.Nodup:=(hn.erase _).erase _
    have ar:a ∉ an:=fun h=>(hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br:b ∉ an:=(hn.erase a).not_mem_erase
    have nk:=cI kb b an rn br
    have ax:a ∉ aK kb b an:=by cases hkb:kb;exact ar;simp only [aK,ite_true,List.mem_cons,not_or];exact ⟨hab,ar⟩
    have nd:(be ws a b d ka kb).Nodup:=by
      refine List.nodup_cons.mpr ⟨?_,cI ka a _ nk ax⟩
      intro h;exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq:(be ws a b d ka kb).toFinset = insert (bC d a b) U:=by
      change (bC d a b :: aK ka a (aK kb b an)).toFinset = _;rw [List.toFinset_cons,ke]
    have sc:=h7 tail
    have len:(be ws a b d ka kb).length ≤ cap:=by rw [← List.toFinset_card_of_nodup nd,eq];omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def fv (u:Bool) (o:Nat):Bool:=u || Nat.blt o 2
def bl (b:Bool):Nat:=bif b then 1 else 0
def bG (an:List Nat) (a b z:Nat) (ka kb:Bool):List aM:=W z :: aK ka (W a) (aK kb (W b) (an.map W))
def mem1 (z:Nat) (l:List Nat):Bool:=l.any fun x=>Nat.beq x z
def bg (an:List Nat) (a b z:Nat) (ka kb:Bool):List Nat :=
  z :: (bif ka then a :: (bif kb then b :: an else an) else bif kb then b :: an else an)
theorem d8 (an:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((bg an a b z ka kb).map W).toFinset = (bG an a b z ka kb).toFinset:=by
  ext v;cases ka <;> cases kb <;> simp only [bg,bG,aK,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,List.mem_map]
theorem gp (an:List Nat) (a b z:Nat) (ka kb:Bool) :
    (bg an a b z ka kb).length = (bG an a b z ka kb).length:=by
  cases ka <;> cases kb <;> simp only [bg,bG,aK,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.length_cons,List.length_map]
theorem gq {an:List Nat} {a b z x:Nat} {ka kb:Bool} (hx:x ∈ bg an a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ an:=by
  cases ka <;> cases kb <;> simp only [bg,Bool.cond_false,Bool.cond_true,List.mem_cons] at hx
  · exact hx.elim (fun h=>Or.inl h) (fun h=>Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h)))))
theorem h6 {an:List Nat} {a b z:Nat} {ka kb:Bool} (nk:(bG an a b z ka kb).Nodup) :
    ((bg an a b z ka kb).map W).Nodup:=by
  apply List.dedup_eq_self.mp;apply (List.dedup_sublist _).eq_of_length
  have c1:((bg an a b z ka kb).map W).toFinset.card = (bG an a b z ka kb).length:=by
    rw [d8,List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1;rw [c1,List.length_map,gp]
def qn:List α → Nat → Option α
  | [],_=>none
  | x :: _,0=>some x
  | _ :: xs,n + 1=>qn xs n
theorem fu : ∀ {l:List α} {n:Nat} {x:α},qn l n = some x → x ∈ l
  | [],_,_,h=>by cases h
  | _ :: _,0,_,h=>by cases h;exact List.mem_cons_self ..
  | _ :: _,_ + 1,_,h=>List.mem_cons_of_mem _ (fu h)
def na:List Nat → Bool
  | []=>true
  | [x]=>Nat.blt x (2 ^ 64)
  | x :: y :: l=>Nat.blt x y && na (y :: l)
theorem ir {l:List Nat} (h:na l = true):l.Pairwise (· < ·) ∧ ∀ x ∈ l,x < 2 ^ 64:=by
  induction l with
  | nil=>exact ⟨List.Pairwise.nil,fun _ h=>by cases h⟩
  | cons x l ih =>
    cases l with
    | nil=>simp only [na,Nat.blt_eq] at h;exact ⟨List.pairwise_singleton _ _,fun v hv=>by rw [List.mem_singleton.mp hv];exact h⟩
    | cons y l =>
      simp only [na,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩:=ih h.2
      have hy:=List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_,i1⟩,fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
theorem hO {l:List Nat} (h:na l = true):l.Nodup ∧ (l.map W).Nodup:=by
  obtain ⟨h1,h2⟩:=ir h
  have nd:l.Nodup:=h1.imp (fun h=>Nat.ne_of_lt h)
  refine ⟨nd,nd.map_on fun x hx y hy e=>kP (h2 x hx) (h2 y hy) e⟩
def cq (u:Bool) (T k:Nat) (Ws:List (List Nat)):Prop :=
  ∀ s ∈ Ws,ao u (W T) k (s.map W).toFinset
theorem gk (u T k):cq u T k []:=fun _ h=>by cases h
theorem ek {u T k D1 D2} (h1:cq u T k D1) (h2:cq u T k D2):cq u T k (D1 ++ D2):=by
  intro st hst;rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
private lemma bn {z:Nat} {s:List Nat} (hnot0:W z ≠ zero) (hnot1:W z ≠ dm) (hfresh:W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z bD || mem1 z s) = false:=by
  cases h:Nat.beq z 0 || Nat.beq z bD || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0];rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf];exact m9))
    · obtain ⟨y,hy,e⟩:=List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e];exact List.mem_map_of_mem hy))
theorem af {u R T E K W'} (hB:bq T R E = true) (hI:cq u T K W')
    (h:W'.contains (R.map xN) = true):hL u R T (K + 1):=by
  apply oh hB
  simp only [List.contains_eq_mem,decide_eq_true_eq] at h
  have:=hI (R.map xN) h
  simpa only [bi,List.map_map,Function.comp_def] using this
def ae {R S:Type} (rows:S → R) (a:aB R):aB S:=fun r=>a (rows r)
theorem ep {R S:Type} (rows:S → R) (k:Bool) (a:aB R) (ws) :
    (aK k a ws).map (ae rows) = aK k (ae rows a) (ws.map (ae rows)):=by cases k <;> rfl
theorem cV {R S:Type} (rows:S → R) (d) (a b:aB R) :
    ae rows (dq d a b) = dq d (ae rows a) (ae rows b):=by unfold dq;split_ifs <;> rfl
theorem fw {R S:Type} {u} (rows:S → R) {bz s ws} (h:Run u bz s ws) :
    Run u (ae rows bz) s (ws.map (ae rows)):=by
  induction h using Run.ind with
  | stop=>exact Run.stop
  | perm p _ ih=>exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih=>simp only [List.map_cons,ep,cV] at ih ⊢;exact Run.two op hd ka kb ih
theorem dZ {R S:Type} {u} (rows:S → R) {bz s ws} (h:Run u bz s ws)
    (nc : ¬aq (ae rows bz)) {ak:List (aB S)} {p ad L}
    (hp:Reach u ak p ad) (hs:eh u ad (ws.map (ae rows)))
    (hl : ∀ q bs,Reach u ak q bs → H u bs (ae rows bz) → L ≤ q) :
    L + dX (ws.map (ae rows)) ≤ p + s:=by
  obtain ⟨q,bs,hq,ht,hle⟩:=dx nc (fw rows h) ak hp hs
  have hqle:=hl q bs hq ht
  omega
abbrev ac:=Nat × Nat × List Nat × Bool
def cG (u:Bool) (R:List Nat) (T:Nat) (s:ac):Prop :=
  (∃ (f:aV → aV) (ak:List aM),(∀ r,bit (f r) (W s.1) = true) ∧
    (∀ a ∈ bi R,H u (ak.map aj) (ae f (aj a))) ∧
    ¬aq (ae f (aj (W T))) ∧
    ∀ p ad,Reach u (ak.map aj) p ad → H u ad (ae f (aj (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1,v ∈ R
def av (u:Bool) (d:Nat) (P:List Nat) (v:Nat):Bool :=
  let m:=Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x=>Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v:Nat):Nat :=
  let m:=Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def ge (d:Nat):List Nat → Nat
  | []=>0
  | v :: l=>Nat.add (cn d v) (ge d l)
def gr (u:Bool) (P:List Nat):List (Nat × Nat × Nat) → List Nat
  | []=>P
  | c :: cs=>gr u (bif fv u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def fI (d:Nat) (vs:List Nat):List Nat:=vs.map fun v=>Nat.land (xN v) d
abbrev RF (f:aV → aV) (v:Nat):aB aV:=ae f (aj (W v))
def PS (u:Bool) (f:aV → aV) (ad:List (aB aV)) (P:List Nat):Prop := ∀ v ∈ P,H u ad (RF f v)
theorem cE (f:aV → aV) (v:Nat) (r:aV):RF f v r = v.testBit (f r).val:=aC _ _
theorem d2 {f:aV → aV} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (v:Nat):RF f (Nat.land v d) = RF f v:=by
  funext r;have h:=dom r;rw [aC] at h;rw [cE,cE]
  have:(Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val):=Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem fx {f:aV → aV}:RF f 0 = fun _=>false:=by funext r;rw [cE];exact Nat.zero_testBit _
theorem jS {f:aV → aV} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true):RF f d = fun _=>true:=by funext r;exact dom r
theorem gH {f:aV → aV} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (m:Nat):RF f (Nat.xor d m) = fD (RF f m):=by
  funext r;have h:=dom r;rw [aC] at h;change RF f (Nat.xor d m) r = !(RF f m r);rw [cE,cE]
  have:(Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)):=Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem iw {f:aV → aV} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (v:Nat):cn d v ≤ bP (RF f v):=by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c:aq (RF f v):=by
      rw [← d2 dom v];rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,fx];exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,jS dom];exact ⟨true,rfl⟩
    simp only [bP,c,↓reduceIte];exact Nat.le_refl 1
theorem od {u} {f:aV → aV} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {ad P v} (hP:PS u f ad P)
    (h:av u d P v = true):H u ad (RF f v):=by
  simp only [av,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true] at h
  rw [← d2 dom v]
  rcases h with (h | h) | ⟨x,hx,h | ⟨hu,h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h,fx];exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,jS dom];exact Or.inr (Or.inl ⟨true,rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h];exact hP x hx
  · have e:=hP x hx;rw [Nat.eq_of_beq_eq_true h,gH dom] at e
    have e' := bB hu e;rwa [ck] at e'
theorem jP {u} {f:aV → aV} {ak ad p P} (o a b:Nat) (ho:fv u o = true) (hr:Reach u ak p ad) (hP:PS u f ad P)
    (ha:H u ad (RF f a)) (hb:H u ad (RF f b)) :
    ∃ az,Reach u ak (p + 1) az ∧ PS u f az P ∧ H u az (RF f (nb o a b)) ∧ ∀ v,H u ad v → H u az v:=by
  obtain ⟨e,he,heq⟩:=iu u o ho
  have hn:RF f (nb o a b) = dq e (RF f a) (RF f b):=by unfold RF;rw [iq,heq,hG,cV]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩:=d6 (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv=>bo _ (hP v hv),?_,fun v hv=>bo _ hv⟩
  rw [hn,e1];exact Or.inl (List.mem_cons_self ..)
theorem gK {u} {f:aV → aV} {ad P} (hP:PS u f ad P) (i:Nat):H u ad (RF f (P.getD i 0)):=by
  rw [List.getD_eq_getElem?_getD]
  cases h:P[i]? with
  | none=>exact Or.inr (Or.inl ⟨false,fx⟩)
  | some a=>exact hP a (List.mem_of_getElem? h)
theorem h8 {u} {f:aV → aV} {ak} (cs:List (Nat × Nat × Nat)) {ad p P} (hr:Reach u ak p ad)
    (hP:PS u f ad P) : ∃ az,Reach u ak (p + cs.length) az ∧ PS u f az (gr u P cs):=by
  induction cs generalizing ad p P with
  | nil=>exact ⟨ad,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ az,Reach u ak (p + 1) az ∧ PS u f az (bif fv u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P):=by
      cases ho:fv u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv=>bo _ (hP v hv)⟩
      · obtain ⟨az,h1,h2,h3,_⟩:=jP c.1 _ _ ho hr hP (gK hP c.2.1) (gK hP c.2.2)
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
def fa (u:Bool) (k:Nat) (an:List Nat) (a b z:Nat) (ka kb:Bool) (c:bU):Bool :=
  match cu u c.1 c.2.2.2 an 0 with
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
theorem cX {u} {f:aV → aV} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {ad P} (hP:PS u f ad P) {v}
    (h:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    H u ad (RF f v):=by
  have hp:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) = true ∨
      avD u d P (Nat.land v d) = true:=by
    simpa only [Bool.or_eq_true] using h
  rcases hp with hc | ha
  · exact od dom hP (by unfold av;dsimp only;rw [hc,Bool.true_or])
  · have hm:cH u d (Nat.land v d) ∈ P:=by
      simpa only [avD,List.contains_eq_mem,decide_eq_true_eq] using ha
    have got:=hP _ hm
    rw [← d2 dom v]
    unfold cH at got
    dsimp only at got
    split at got
    · rename_i hn
      rw [gH dom] at got
      simp only [Bool.and_eq_true] at hn
      have out:=bB hn.1 got
      rwa [ck] at out
    · exact got
theorem cY {u} {f:aV → aV} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {ad P} (hP:PS u f ad P) :
    ∀ (l:List Nat) (acc s0:Nat),cu u d P l acc = some s0 →
      (∀ v ∈ l,H u ad (RF f v)) ∧ acc + ge d l = s0
  | [],acc,s0,h=>by
    simp only [cu,Option.some.injEq] at h
    exact ⟨fun _ hv=>(by cases hv),by rw [ge,Nat.add_zero];exact h⟩
  | v :: vs,acc,s0,h=>by
    unfold cu at h;dsimp only at h
    cases hc:Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc,Bool.false_eq_true,↓reduceIte] at h
      cases ha:avD u d P (Nat.land v d)
      · simp only [ha,Bool.false_eq_true,↓reduceIte] at h;cases h
      · simp only [ha,↓reduceIte] at h
        obtain ⟨ih1,ih2⟩:=cY dom hP vs acc s0 h
        refine ⟨fun x hx => ?_,?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact cX dom hP (by rw [ha,Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (ge d vs)) = s0
          rw [hc];simp only [Bool.cond_false,Nat.add_eq,Nat.zero_add];exact ih2
    · simp only [hc,↓reduceIte] at h
      obtain ⟨ih1,ih2⟩:=cY dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_,?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact cX dom hP (by rw [hc,Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (ge d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true,Nat.add_eq] at ih2 ⊢
        omega
theorem kL {f:aV → aV} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (l:List Nat) :
    ge d l ≤ dX (l.map (RF f)):=by
  induction l with
  | nil=>exact Nat.le_refl 0
  | cons v l ih=>rw [List.map_cons,cm];exact Nat.add_le_add (iw dom v) ih
theorem et {f:aV → aV} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (ka:Bool) (a:Nat) (l:List (aB aV)) :
    dy d ka a + dX l ≤ dX (aK ka (RF f a) l):=by
  cases ka
  · simp only [dy,aK,Bool.cond_false,Bool.false_eq_true,ite_false,Nat.zero_add,Nat.le_refl]
  · exact Nat.add_le_add_right (iw dom a) _
theorem gM (f:aV → aV) (an:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((bG an a b z ka kb).map aj).map (ae f) =
      RF f z :: aK ka (RF f a) (aK kb (RF f b) (an.map (RF f))):=by
  cases ka <;> cases kb <;> simp only [bG,aK,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.map_map,Function.comp_def,RF]
def jU (u:Bool) (_R:List Nat) (T:Nat) (c:bU):Prop :=
  ∃ (f:aV → aV) (ak:List aM) (ad:List (aB aV)),(∀ r,bit (f r) (W c.1) = true) ∧
    ¬aq (ae f (aj (W T))) ∧ Reach u (ak.map aj) c.2.2.1 ad ∧ PS u f ad c.2.2.2 ∧
    ∀ p ad,Reach u (ak.map aj) p ad → H u ad (ae f (aj (W T))) → c.2.1 ≤ p
theorem hR {u R T c k an a b o ka kb} (hc:jU u R T c) (ho:fv u o = true)
    (nd:(bG an a b (nb o a b) ka kb).Nodup)
    (h:fa u k an a b (nb o a b) ka kb c = true) :
    ao u (W T) k (bG an a b (nb o a b) ka kb).toFinset:=by
  obtain ⟨f,ak,ad,dom,nc,hr,hP,lo⟩:=hc
  unfold fa at h
  cases hr0:cu u c.1 c.2.2.2 an 0 with
  | none=>rw [hr0] at h;exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h;dsimp only at h
    obtain ⟨h1,hs0⟩:=cY dom hP an 0 s0 hr0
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
        (ge c.1 an + cn c.1 (nb o a b)) + (dy c.1 ka a + dy c.1 kb b):=by
      have e1:(bif cz then 1 else 0) = cn c.1 (nb o a b):=rfl
      have e2:(bif ka && ca then 1 else 0) = dy c.1 ka a:=by cases ka <;> rfl
      have e3:(bif kb && cb then 1 else 0) = dy c.1 kb b:=by cases kb <;> rfl
      rw [← hs0,e1,e2,e3];omega
    have key : ∃ q bank',Reach u (ak.map aj) q bank' ∧ PS u f bank' c.2.2.2 ∧ H u bank' (RF f (nb o a b)) ∧
        (∀ v,H u ad v → H u bank' v) ∧
        k + q < c.2.1 + ((ge c.1 an + cn c.1 (nb o a b)) + (dy c.1 ka a + dy c.1 kb b)):=by
      cases hz:cz || avD u c.1 c.2.2.2 mz
      · simp only [hz,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,Nat.blt_eq] at h
        obtain ⟨⟨ha',hb'⟩,hlt⟩:=h
        obtain ⟨az,n1,n2,n3,n4⟩:=jP o a b ho hr hP (cX dom hP ha') (cX dom hP hb')
        refine ⟨_,az,n1,n2,n3,n4,?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz,↓reduceIte,Nat.blt_eq] at h
        refine ⟨_,ad,hr,hP,cX dom hP hz,fun _ h=>h,?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q,bank',r1,r2,r3,hadv,r4⟩:=key
    intro k' hk run
    have supp:eh u bank' (((bG an a b (nb o a b) ka kb).map aj).map (ae f)):=by
      rw [gM]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ aK kb (RF f b) (an.map (RF f)),H u bank' v:=by
        intro v hv
        cases kb
        · obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv;exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact cX dom r2 (hkb rfl)
          · obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv;exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact cX dom r2 (hka rfl)
        · exact kb' v hv
    have c7:=dZ f (fJ run _ nd rfl) nc r1 supp lo
    rw [gM,cm] at c7
    have m1:=et dom ka a (aK kb (RF f b) (an.map (RF f)))
    have m2:=et dom kb b (an.map (RF f))
    have m3:=kL dom an
    have m4:=iw dom (nb o a b)
    omega
def aG (u:Bool) (Z:List ac) (c:Nat × List (Nat × Nat × Nat)):bU :=
  let s:=Z.getD c.1 (0,0,[],false)
  (s.1,s.2.1,c.2.length,(gr u (fI s.1 s.2.2.1) c.2).map (cH u s.1))
theorem fb {u d} {f:aV → aV} {ad P} (dom : ∀ r,bit (f r) (W d) = true)
    (hP:PS u f ad P):PS u f ad (P.map (cH u d)):=by
  intro v hv
  obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv
  unfold cH
  dsimp only
  split
  · rename_i hn
    rw [gH dom]
    simp only [Bool.and_eq_true] at hn
    exact bB hn.1 (hP x hx)
  · exact hP x hx
theorem al {u R T} {Z:List ac} {C:List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z,cG u R T s)
    (hC:C.all (fun c=>Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (aG u Z),jU u R T c:=by
  intro c hc
  obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hc
  have hi:q.1 < Z.length:=by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm:Z.getD q.1 (0,0,[],false) ∈ Z:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi];exact List.getElem_mem hi
  obtain ⟨⟨f,ak,dom,base,nc,lo⟩,hv⟩:=hZ _ hm
  have ps:PS u f (ak.map aj) (fI (Z.getD q.1 (0,0,[],false)).1 (Z.getD q.1 (0,0,[],false)).2.2.1):=by
    intro v hv'
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hv'
    rw [d2 dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨ad,b1,b2⟩:=h8 q.2 (Reach.start (u:=u) (ak:=ak.map aj)) ps
  exact ⟨f,ak,ad,dom,nc,by simpa only [aG,Nat.zero_add] using b1,
    by simpa only [aG] using fb dom b2,lo⟩
def bx (f:aV → aV) (a:aM):=bO fun r=>bit (f r) a
theorem bc (f:aV → aV) (a:aM) (r:aV):bit r (bx f a) = bit (f r) a:=bk _ _
theorem gF (f:aV → aV) (d:Nat) (a b:aM):bx f (bC d a b) = bC d (bx f a) (bx f b):=by
  apply ba;intro r;simp only [bc,cc]
theorem gG (f:aV → aV) (onto:Function.Surjective f):Function.Injective (bx f):=by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩:=onto ⟨j,hj⟩
  have he:=congrArg (bit r) h
  change bit ⟨j,hj⟩ a = bit ⟨j,hj⟩ b
  rw [bc,bc,hr] at he
  exact he
theorem dv (f:aV → aV):bx f zero = zero ∧ bx f dm = dm:=by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bc f zero ⟨j,hj⟩).trans ((bd _).trans (bd ⟨j,hj⟩).symm)
  · exact (bc f dm ⟨j,hj⟩).trans ((bt _).trans (bt ⟨j,hj⟩).symm)
theorem fK {u T k S} (h:Live u T k S) (f:aV → aV) (onto:Function.Surjective f) :
    Live u (bx f T) k (S.image (bx f)):=by
  have inj:=gG f onto
  obtain ⟨fz,fo⟩:=dv f
  have pp (v) (p:aL v):aL (bx f v) :=
    ⟨fun e=>p.1 (inj (e.trans fz.symm)),fun e=>p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp=>simp only [Finset.image_singleton];exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh:bx f (bC d a b) ∉ (insert a (insert b U)).image (bx f):=by
      intro hm;obtain ⟨v,hv,eq⟩:=Finset.mem_image.mp hm;exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,gF] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh=>hab (inj hh)) fresh ih
def jX:Nat → Nat
  | 0=>2459565876494606882 | 1=>868082074056920076 | 2=>67555025218437360
  | 3=>280375465148160 | _=>4294901760
def jY:Nat → Nat
  | 0=>4919131752989213764 | 1=>3472328296227680304 | 2=>1080880403494997760
  | 3=>71776119077928960 | _=>281470681743360
def oe:Nat → Nat
  | 0=>11068046444225730969 | 1=>14106333703424951235 | 2=>17298308644996116495
  | 3=>18374687579166474495 | _=>18446462598732906495
def dl:Nat → Nat | 0=>1 | 1=>2 | 2=>4 | 3=>8 | _=>16
def cp (i v:Nat):Nat :=
  Nat.lor (Nat.lor (Nat.land v (oe i)) (Nat.land v (jX i) <<< dl i)) (Nat.land v (jY i) >>> dl i)
def hJ (i:Nat) (r:aV):aV :=
  if (jX i).testBit r.val then Fin.ofNat 64 (r.val + dl i) else
    if (jY i).testBit r.val then Fin.ofNat 64 (r.val - dl i) else r
def eV (i:Nat) (r:aV):Prop :=
  ((oe i).testBit r.val = true ∧ (hJ i r).val = r.val ∧ (decide (dl i ≤ r.val) && (jX i).testBit (r.val - dl i)) = false ∧ (jY i).testBit (dl i + r.val) = false) ∨
  ((oe i).testBit r.val = false ∧ dl i ≤ r.val ∧ (hJ i r).val = r.val - dl i ∧ (jX i).testBit (r.val - dl i) = true ∧ (jY i).testBit (dl i + r.val) = false) ∨
  ((oe i).testBit r.val = false ∧ (hJ i r).val = dl i + r.val ∧ (decide (dl i ≤ r.val) && (jX i).testBit (r.val - dl i)) = false ∧ (jY i).testBit (dl i + r.val) = true)
theorem cZ : ∀ (i:Fin 5) (r:aV),eV i.val r ∧ hJ i.val (hJ i.val r) = r:=by
  unfold eV;decide +kernel
theorem d3 (i:Nat) (hi:i < 5) (v:Nat):W (cp i v) = bx (hJ i) (W v):=by
  apply ba;intro r;rw [aC,bc,aC]
  have e:(cp i v).testBit r.val = (((v.testBit r.val && (oe i).testBit r.val) ||
      (decide (dl i ≤ r.val) && (v.testBit (r.val - dl i) && (jX i).testBit (r.val - dl i)))) ||
      (v.testBit (dl i + r.val) && (jY i).testBit (dl i + r.val))):=by
    have s1:((Nat.land v (jX i) <<< dl i).testBit r.val) =
        (decide (dl i ≤ r.val) && (Nat.land v (jX i)).testBit (r.val - dl i)):=by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (jX i))
    have s2:((Nat.land v (jY i) >>> dl i).testBit r.val) =
        (Nat.land v (jY i)).testBit (dl i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (jY i))
    unfold cp;rw [bE,bE,s1,s2,aF,aF,aF]
  rw [e]
  rcases (cZ ⟨i,hi⟩ r).1 with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩
  · change (hJ i r).val = r.val at h2;rw [h2];simp only [] at h1 h3 h4;rw [h1,h4]
    cases hd:decide (dl i ≤ r.val) <;> simp only [hd,Bool.false_and,Bool.true_and] at h3 ⊢
    · simp only [Bool.and_true,Bool.and_false,Bool.or_false]
    · rw [h3];simp only [Bool.and_false,Bool.or_false,Bool.and_true]
  · change (hJ i r).val = r.val - dl i at h3;rw [h3];simp only [] at h1 h2 h4 h5;rw [h1,h4,h5,decide_eq_true h2]
    simp only [Bool.and_false,Bool.and_true,Bool.true_and,Bool.false_or,Bool.or_false]
  · change (hJ i r).val = dl i + r.val at h2;rw [h2];simp only [] at h1 h3 h4;rw [h1,h4]
    cases hd:decide (dl i ≤ r.val) <;> simp only [hd,Bool.false_and,Bool.true_and] at h3 ⊢
    · simp only [Bool.and_false,Bool.false_or,Bool.and_true]
    · rw [h3];simp only [Bool.and_false,Bool.false_or,Bool.and_true]
def bJ (l:List Nat) (v:Nat):Nat:=l.foldl (fun v i=>cp i v) v
theorem eQ : ∀ (l:List Nat) (_hl : ∀ i ∈ l,i < 5) {a b:Nat},W (bJ l a) = W (bJ l b) → W a = W b
  | [],_,_,_,h=>h
  | i :: l,hl,a,b,h=>by
    have hi:i < 5:=hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
    have e:W (cp i a) = W (cp i b):=eQ l hl' h
    rw [d3 i hi a,d3 i hi b] at e
    apply ba;intro r
    have e' := congrArg (bit (hJ i r)) e
    rw [bc,bc,(cZ ⟨i,hi⟩ r).2] at e'
    exact e'
def gf (T:Nat) (l:List Nat):Bool:=l.all (fun i=>Nat.blt i 5) && Nat.beq (bJ l T) T
theorem gB {u T k} (l:List Nat) (hT:gf T l = true) (s:List Nat)
    (h:ao u (W T) k ((s.map (bJ l)).map W).toFinset):ao u (W T) k (s.map W).toFinset:=by
  simp only [gf,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hT
  have hp : ∀ (l:List Nat) (hl : ∀ i ∈ l,i < 5) (T:Nat) (s:List Nat)
      (h:ao u (W (bJ l T)) k ((s.map (bJ l)).map W).toFinset),
      ao u (W T) k (s.map W).toFinset:=by
    intro l
    induction l with
    | nil=>intro _ _ s hs;rw [show (s.map (bJ [])) = s from List.map_id s] at hs;exact hs
    | cons i l ih =>
      intro hl T s h
      have hi:i < 5:=hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
      have hs' : ao u (W (cp i T)) k ((s.map (cp i)).map W).toFinset:=by
        apply ih hl' (cp i T) (s.map (cp i))
        have e1:(s.map (cp i)).map (bJ l) = s.map (bJ (i :: l)):=by rw [List.map_map];rfl
        have e2:bJ l (cp i T) = bJ (i :: l) T:=rfl
        rw [e1,e2];exact h
      intro k' hk run
      have onto:Function.Surjective (hJ i):=fun r=>⟨hJ i r,(cZ ⟨i,hi⟩ r).2⟩
      have r2:=fK run (hJ i) onto
      rw [← d3 i hi T] at r2
      apply hs' k' hk
      have e:((s.map (cp i)).map W).toFinset = (s.map W).toFinset.image (bx (hJ i)):=by
        ext v;simp only [List.mem_toFinset,List.mem_map,Finset.mem_image,exists_exists_and_eq_and,d3 i hi]
      rw [e];exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2];exact h
abbrev qq:=Nat × Nat × Nat × Nat × Nat × Nat
abbrev ip:=Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def bH (q:qq):ip :=
  let ep0:=Nat.pow 2 q.1
  let en0:=Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1),ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0,Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0,Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def og (T:Nat) (q:qq):Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  fA T q.1 && fA T q.2.2.2.1 && fA T q.2.2.2.2.2 &&
  !(fA T q.2.1) && !(fA T q.2.2.1) && !(fA T q.2.2.2.2.1)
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
theorem d5 (a b:Nat):b - (a &&& b) = (a &&& b) ^^^ b:=by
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
theorem bK (a b i:Nat):(Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)):=by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he:=d5 b a
  rw [he,Nat.testBit_xor,Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem dS {K v:Nat}:Nat.sub (2 ^ K - 1) v < 2 ^ K:=by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos:0 < 2 ^ K:=Nat.two_pow_pos K
  omega
theorem eY {K v:Nat} (hv:v < 2 ^ K):Nat.land (2 ^ K - 1) v = v:=by
  apply Nat.eq_of_testBit_eq;intro i
  rw [aF,Nat.testBit_two_pow_sub_one]
  by_cases hi:i < K
  · simp only [hi,decide_true,Bool.true_and]
  · have hv0:v.testBit i = false:=Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi,hv0,decide_false,Bool.false_and]
theorem dT {K v:Nat} (hv:v < 2 ^ K) {i:Nat} (hi:i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i):=by
  conv_lhs=>rw [← eY hv]
  rw [bK,Nat.testBit_two_pow_sub_one]
  simp only [hi,decide_true,Bool.true_and]
theorem bM {K m:Nat} (hm:m < 2 ^ K) (hne:Nat.beq m (2 ^ K - 1) = false) :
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
theorem df (N:Nat) : ∀ (m x:Nat),x < 2 ^ N → Nat.mul x (aX N m) < 2 ^ (m * N)
  | 0,x,_=>by simp only [aX,Nat.zero_mul,Nat.pow_zero];exact Nat.zero_lt_one
  | m + 1,x,hx=>by
    have ih:=df N m x hx
    change x * (1 + aX N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm x (aX N m),Nat.succ_mul,Nat.pow_add,Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1:x * aX N m + 1 ≤ 2 ^ (m * N):=ih
    calc x + aX N m * x * 2 ^ N < 2 ^ N + aX N m * x * 2 ^ N:=Nat.add_lt_add_right hx _
      _ = aX N m * x * 2 ^ N + 2 ^ N:=Nat.add_comm _ _
      _ = (x * aX N m + 1) * 2 ^ N:=by rw [Nat.mul_comm (aX N m) x,Nat.add_mul,Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N:=Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N):=Nat.mul_comm _ _
theorem dg (N:Nat) : ∀ (m x:Nat),x < 2 ^ N → ∀ i j,i < m → j < N →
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
      exact dg N m x hx i' j (by omega) hj
def bw (bZ bf:Nat) (w:Nat):List Nat → Nat
  | []=>0
  | m :: ms=>Nat.lor (bif fB w m then bZ else 0) (Nat.mul (bw bZ bf w ms) bf)
theorem ga (N w:Nat) : ∀ P:List Nat,
    bw (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | []=>by simp only [List.map_nil,bw,List.length_nil,Nat.zero_mul,Nat.pow_zero,Nat.lt_one_iff]
  | p :: ps=>by
    have ih:=ga N w ps
    simp only [List.map_cons,bw,List.length_cons,Nat.succ_mul,cf]
    apply Nat.or_lt_two_pow
    · have h1:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N:=by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N;exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change bw (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem gb (N w:Nat) : ∀ (P:List Nat) i j (hi:i < P.length) (_hj:j < N),
    (bw (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [],_,_,hi,_=>by simp only [List.length_nil,Nat.not_lt_zero] at hi
  | p :: ps,i,j,hi,hj=>by
    simp only [List.map_cons,bw,bE,cf]
    have hblk:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N:=by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N;exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul,Nat.zero_add,List.getElem_cons_zero]
      have h2:(Nat.mul (bw (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false:=by
        change (bw (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show bw (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          bw (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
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
      change (bw (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show bw (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        bw (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft,Nat.succ_mul]
      have hge:i' * N + N + j ≥ N:=by omega
      rw [decide_eq_true hge,Bool.true_and]
      have iz:i' * N + N + j - N = i' * N + j:=by omega
      rw [iz]
      exact gb N w ps i' j (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hi;exact hi) hj
def aD (w:Nat):List Nat → Nat
  | []=>0
  | m :: ms=>Nat.lor (bif fB w m then 1 else 0) (Nat.mul (aD w ms) 2)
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
theorem dR (w:Nat) : ∀ (Q:List Nat) j (hj:j < Q.length),
    (aD w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [],_,hj=>by simp only [List.length_nil,Nat.not_lt_zero] at hj
  | q :: qs,j,hj=>by
    simp only [List.map_cons,aD,bE,cf]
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
      exact dR w qs j' (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hj;exact hj)
theorem d9 {T k:Nat} {uB:Bool} {P Q l:List Nat} {mask:Nat}
    (hP:P.all (fun p=>Nat.blt p 64 && T.testBit p) = true)
    (hQ:Q.all (fun q=>Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt:mask < 2 ^ (P.length * Q.length))
    (hne:Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi:i < P.length) (_hj:j < Q.length),∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    ao uB (W T) k (l.map W).toFinset:=by
  obtain ⟨idx,hidx,htb⟩:=bM hlt hne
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
      (by rw [aC];exact hpi.2) (by rw [aC];exact hqj.2)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [aC] at hvp hvq
    have hwx:=hw0 x hx
    simp only [hvp,hvq,Bool.not_true,Bool.false_or] at hwx;exact Bool.noConfusion hwx
  · obtain ⟨v,hv,hne'⟩:=bN run (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
      (by rw [aC,aC,hpi.2,hqj.2];decide)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne';rw [aC,aC];exact hw0 x hx
abbrev Index (α:Type):=BinaryTree (Sum (List α) Nat)
abbrev Index.leaf (xs:List α):Index α := .node (.inl xs) .nil .nil
abbrev Index.branch (mid:Nat) (left right:Index α):Index α := .node (.inr mid) left right
def dt:Nat → Nat → List α → Index α
  | 0,_,xs=>Index.leaf xs
  | fuel + 1,n,xs =>
    if Nat.ble n 8 then Index.leaf xs else
      let mid:=Nat.div n 2
      Index.branch mid (dt fuel mid (xs.take mid)) (dt fuel (Nat.sub n mid) (xs.drop mid))
def bA (l:List α):Index α:=dt 16 l.length l
def da:Index α → Nat → Option α
  | .nil,_=>none
  | .node (.inl xs) _ _,i=>qn xs i
  | .node (.inr mid) l r,i=>if Nat.blt i mid then da l i else da r (Nat.sub i mid)
def Index.flatten:Index α → List α
  | .nil=>[]
  | .node (.inl xs) _ _=>xs
  | .node (.inr _) left right=>Index.flatten left ++ Index.flatten right
theorem cP {fC:Index α} {i:Nat} {x:α} (h:da fC i = some x) :
    x ∈ Index.flatten fC:=by
  induction fC generalizing i with
  | nil=>contradiction
  | node tag left right hl hr =>
    cases tag with
    | inl xs=>exact fu h
    | inr mid =>
      simp only [da] at h
      split at h
      · exact List.mem_append_left _ (hl h)
      · exact List.mem_append_right _ (hr h)
abbrev Tabs:=List bU × List qq × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t:Tabs):List bU:=t.1
def Tabs.kws (t:Tabs):List qq:=t.2.1
def Tabs.perms (t:Tabs):List (List Nat):=t.2.2.1
def Tabs.mts (t:Tabs):List Nat:=t.2.2.2.1
def Tabs.xts (t:Tabs):List Nat:=t.2.2.2.2
def fd (u:Bool) (k n0 n1 nl:Nat) (cuts:Index bU) (_kwms:Index ip)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (an:List Nat) (a b z:Nat) (ka kb:Bool) (i:Nat):Bool :=
  bif Nat.blt i n0 then (match da cuts i with
    | some c=>fa u k an a b z ka kb c
    | none=>false)
  else
    let d:=Nat.sub i n1
    match qn perms (Nat.div d nl),da nx (Nat.mod d nl) with
    | some l,some s =>
      let kd:=bg an a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w=>mem1 w s) else kd.all (fun w=>mem1 (bJ l w) s))
    | _,_=>false
def aR:List (Nat × Nat × Nat × Nat) → List Nat
  | []=>[0]
  | (_,_,_,kw) :: ws=>match aR ws with | []=>[kw] | sf :: sfs=>Nat.lor kw sf :: sf :: sfs
def c8 (u:Bool) (aH k rlen n0 n1 nl:Nat) (cuts:Index bU) (aQ:Index ip)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (X aI:List Nat) (a b z:Nat) (ka kb:Bool) (m:Nat) (hs:List Nat):Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m aH) then some hs
  else match hs with
    | h :: hs' => if fd u k n0 n1 nl cuts aQ perms nx (X ++ aI) a b z ka kb h then some hs' else none
    | []=>none
def aS (u:Bool) (aH k rlen n0 n1 nl:Nat) (cuts:Index bU) (aQ:Index ip)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (a b z cQ d0 aw kz:Nat) (X aI hs:List Nat):Option (List Nat) :=
  let m0:=Nat.lor aw kz
  match c8 u aH k rlen n0 n1 nl cuts aQ perms nx X aI a b z true true (Nat.lor m0 (Nat.lor cQ d0)) hs with
  | none=>none
  | some hs1 =>
  match c8 u aH k rlen n0 n1 nl cuts aQ perms nx X aI a b z true false (Nat.lor m0 cQ) hs1 with
  | none=>none
  | some hs2 =>
  match c8 u aH k rlen n0 n1 nl cuts aQ perms nx X aI a b z false true (Nat.lor m0 d0) hs2 with
  | none=>none
  | some hs3 =>
  c8 u aH k rlen n0 n1 nl cuts aQ perms nx X aI a b z false false m0 hs3
def bI (u:Bool) (aH k rlen n0 n1 nl:Nat) (cuts:Index bU) (aQ:Index ip)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (a ua va cQ b ub vb d0 aw:Nat) (X aI hs:List Nat):Option (List Nat) :=
  bif u then
    let z0:=Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 bD || mem1 z0 s then some hs
      else aS true aH k rlen n0 n1 nl cuts aQ perms nx a b z0 cQ d0 aw (Nat.xor (Nat.land ua ub) (Nat.land va vb)) X aI hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 bD || mem1 z1 s then some hs1
      else aS true aH k rlen n0 n1 nl cuts aQ perms nx a b z1 cQ d0 aw (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) X aI hs1) with
    | none=>none
    | some hs2 =>
    let z2:=Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 bD || mem1 z2 s then some hs2
      else aS true aH k rlen n0 n1 nl cuts aQ perms nx a b z2 cQ d0 aw (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) X aI hs2) with
    | none=>none
    | some hs3 =>
    let z3:=Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 bD || mem1 z3 s then some hs3
    else aS true aH k rlen n0 n1 nl cuts aQ perms nx a b z3 cQ d0 aw (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) X aI hs3
  else
    let z0:=Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 bD || mem1 z0 s then some hs
      else aS false aH k rlen n0 n1 nl cuts aQ perms nx a b z0 cQ d0 aw (Nat.land (Nat.land ua ub) (Nat.lor va vb)) X aI hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 bD || mem1 z1 s then some hs1
    else aS false aH k rlen n0 n1 nl cuts aQ perms nx a b z1 cQ d0 aw (Nat.land (Nat.lor ua ub) (Nat.land va vb)) X aI hs1
def gn (u:Bool) (aH k rlen n0 n1 nl:Nat) (cuts:Index bU) (aQ:Index ip)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (a ua va cQ:Nat) (X:List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (b,ub,vb,d0) :: bs,_ :: aI,_ :: sfs,aT,hs =>
    let kJ:=match sfs with | x :: _=>x | []=>0
    let aw:=Nat.lor aT kJ
    match bI u aH k rlen n0 n1 nl cuts aQ perms nx s a ua va cQ b ub vb d0 aw X aI hs with
    | none=>none
    | some hs' => gn u aH k rlen n0 n1 nl cuts aQ perms nx s a ua va cQ (b :: X) bs aI sfs (Nat.lor aT d0) hs'
  | _,_,_,_,hs=>some hs
def hX (u:Bool) (aH k rlen n0 n1 nl:Nat) (cuts:Index bU) (aQ:Index ip)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (X:List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (a,ua,va,cQ) :: as,_ :: asWs,_ :: sfs,aT,hs =>
    match gn u aH k rlen n0 n1 nl cuts aQ perms nx s a ua va cQ X as asWs sfs aT hs with
    | none=>none
    | some hs' => hX u aH k rlen n0 n1 nl cuts aQ perms nx s (a :: X) as asWs sfs (Nat.lor aT cQ) hs'
  | _,_,_,_,hs=>some hs
def oi (u:Bool) (bZ bf cw aH:Nat) (PM QM:List Nat) (w:Nat):Nat × Nat × Nat × Nat :=
  let uw:=bw bZ bf w PM
  let vw:=Nat.mul (aD w QM) cw
  let vw' := bif u then vw else Nat.sub aH vw
  (w,uw,vw',bif u then Nat.xor uw vw' else Nat.land uw vw')
def kK (u:Bool) (T:Nat) (k n0 n1 nl bZ bf cw aH:Nat) (PM QM:List Nat)
    (cuts:Index bU) (aQ:Index ip)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s hs:List Nat):Option (List Nat) :=
  if !(na s && !(mem1 T s)) then none
  else
    let cW:=s.map (oi u bZ bf cw aH PM QM)
    hX u aH k (s.length - 2) n0 n1 nl cuts aQ perms nx s [] cW s (aR cW) 0 hs
def cl (u:Bool) (T k n0 n1 nl bZ bf cw aH:Nat) (PM QM:List Nat)
    (cuts:Index bU) (aQ:Index ip) (perms:List (List Nat)) (nx:Index (List Nat)) :
    List (List Nat) → List Nat → Bool
  | [],_=>true
  | s :: ss,hs =>
    match kK u T k n0 n1 nl bZ bf cw aH PM QM cuts aQ perms nx s hs with
    | none=>false
    | some hs' => cl u T k n0 n1 nl bZ bf cw aH PM QM cuts aQ perms nx ss hs'
abbrev aA (u:Bool) (R:List Nat) (T:Nat) (t:Tabs):Prop :=
  (∀ c ∈ t.cuts,jU u R T c) ∧ t.kws.all (og T) = true ∧ t.perms.all (gf T) = true ∧
  t.mts.all (fun p=>Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n=>Nat.blt n 64 && !(T.testBit n)) = true
def ei (T:Nat) (t:Tabs):Bool :=
  t.kws.all (og T) && t.perms.all (gf T) &&
  t.mts.all (fun p=>Nat.blt p 64 && fA T p) &&
  t.xts.all (fun n=>Nat.blt n 64 && !(fA T n))
theorem ap {u R T t} (hc : ∀ c ∈ t.cuts,jU u R T c) (h:ei T t = true):aA u R T t:=by
  simp only [ei,gI,Bool.and_eq_true] at h
  exact ⟨hc,h.1.1.1,h.1.1.2,h.1.2,h.2⟩
theorem go {u R T t k az o an a b ja jb i} {ct:Index bU} {nx:Index (List Nat)} (ht:aA u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = az)
    (hn : ∀ s ∈ az,ao u (W T) k (s.map W).toFinset)
    (ho4:fv u o = true) (nk:(bG an a b (nb o a b) ja jb).Nodup)
    (_sub : ∀ x ∈ bg an a b (nb o a b) ja jb,x < 2 ^ 64)
    (hi:fd u k t.cuts.length (t.cuts.length + t.kws.length) az.length ct (bA (t.kws.map bH)) t.perms nx an a b (nb o a b) ja jb i = true) :
    ao u (W T) k (bG an a b (nb o a b) ja jb).toFinset:=by
  unfold fd at hi
  dsimp only at hi
  cases h1:Nat.blt i t.cuts.length
  · rw [h1,Bool.cond_false] at hi
    cases hp1:qn t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) az.length) with
    | none=>rw [hp1] at hi;exact Bool.noConfusion hi
    | some l =>
      cases hn1:da nx (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) az.length) with
      | none=>rw [hp1,hn1] at hi;exact Bool.noConfusion hi
      | some s =>
        rw [hp1,hn1] at hi
        dsimp only at hi
        simp only [Bool.and_eq_true] at hi
        obtain ⟨dV,hall0⟩:=hi
        have hall : ∀ x ∈ bg an a b (nb o a b) ja jb,mem1 (bJ l x) s = true:=by
          cases hel:l.isEmpty
          · rw [hel,Bool.cond_false,List.all_eq_true] at hall0;exact hall0
          · rw [hel,Bool.cond_true,List.all_eq_true] at hall0
            have hl0:l = []:=by cases l with | nil=>rfl | cons _ _=>exact False.elim (Bool.false_ne_true hel)
            subst hl0;exact hall0
        have hsym:=List.all_eq_true.mp ht.2.2.1 l (fu hp1)
        have hlt5 : ∀ j ∈ l,j < 5:=by
          simp only [gf,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hsym;exact hsym.1
        rw [← d8]
        apply gB l hsym
        have iz:(((bg an a b (nb o a b) ja jb).map (bJ l)).map W).toFinset ⊆ (s.map W).toFinset:=by
          intro v hv
          rw [List.mem_toFinset,List.mem_map] at hv
          obtain ⟨y,hy,rfl⟩:=hv
          rw [List.mem_map] at hy
          obtain ⟨x,hx,rfl⟩:=hy
          have hm:=hall x hx
          obtain ⟨y,hy,he⟩:=List.any_eq_true.mp hm
          rw [List.mem_toFinset]
          exact List.mem_map.mpr ⟨y,hy,by rw [Nat.eq_of_beq_eq_true he]⟩
        have ndp:(((bg an a b (nb o a b) ja jb).map (bJ l)).map W).Nodup:=by
          have hgen : ∀ kr:List Nat,(kr.map W).Nodup → ((kr.map (bJ l)).map W).Nodup:=by
            intro kr
            induction kr with
            | nil=>intro _;exact List.nodup_nil
            | cons x xs ih =>
              intro hd
              simp only [List.map_cons,List.nodup_cons,List.mem_map] at hd ⊢
              refine ⟨?_,ih hd.2⟩
              rintro ⟨_,⟨y,hy,rfl⟩,he⟩
              exact hd.1 ⟨y,hy,eQ l hlt5 he⟩
          exact hgen _ (h6 nk)
        have hcard:(s.map W).toFinset.card ≤ (((bg an a b (nb o a b) ja jb).map (bJ l)).map W).toFinset.card:=by
          rw [List.toFinset_card_of_nodup ndp,List.length_map,List.length_map,Nat.eq_of_beq_eq_true dV]
          have hle:=List.toFinset_card_le (s.map W)
          rw [List.length_map] at hle
          exact hle
        rw [Finset.eq_of_subset_of_card_le iz hcard]
        exact hn s (hnx ▸ cP hn1)
  · rw [h1,Bool.cond_true] at hi
    cases hg:da ct i with
    | none=>rw [hg] at hi;exact Bool.noConfusion hi
    | some q=>rw [hg] at hi;exact hR (ht.1 q (hct ▸ cP hg)) ho4 nk hi
def c6 (u:Bool) (P Q:List Nat) (x:Nat × Nat × Nat × Nat):Prop :=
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
theorem ea (u:Bool) (P Q:List Nat):au u P Q 0 [] :=
  ⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw=>by cases hw⟩
theorem aP {u P Q m1 m2 l1 l2} (h1:au u P Q m1 l1) (h2:au u P Q m2 l2) :
    au u P Q (Nat.lor m1 m2) (l1 ++ l2):=by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1,fun i j hi hj w hw hm => ?_⟩
  rw [bE,Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem bu {u P Q x} (hx:c6 u P Q x):au u P Q x.2.2.2 [x.1]:=by
  refine ⟨hx.2.2.1,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw;subst hw
  have htb:=(hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu:u <;> simp only [hu,Bool.false_eq_true,ite_false,ite_true] at htb ⊢
  · cases hx1:x.1.testBit P[i] <;> cases hx2:x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb;exact htb))
  · cases hx1:x.1.testBit P[i] <;> cases hx2:x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb;exact htb))
theorem kN (u:Bool) (P Q:List Nat) {w:Nat} (hw:w < 2 ^ 64) :
    let vw:=Nat.mul (aD w (Q.map (Nat.pow 2))) (aX Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    c6 u P Q (w,bw (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (bw (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (bw (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'):=by
  set M:=P.length;set N:=Q.length
  set uw:=bw (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw:=Nat.mul (aD w (Q.map (Nat.pow 2))) (aX N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw:uw < 2 ^ (M * N):=ga N w P
  have hvw:vw < 2 ^ (M * N):=df N M (aD w (Q.map (Nat.pow 2))) (cD w Q)
  have hall:Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1:=rfl
  have hvw' : vw' < 2 ^ (M * N):=by
    cases hu:u
    · simp only [vw',hu,Bool.cond_false,hall];exact dS
    · simp only [vw',hu,Bool.cond_true];exact hvw
  have hkw:(bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N):=by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw,hvw',hkw,hw,fun i j hi hj => ?_⟩
  have etu:=gb N w P i j hi hj
  have etv:vw.testBit (i * N + j) = w.testBit Q[j]:=by
    rw [dg N M (aD w (Q.map (Nat.pow 2))) (cD w Q) i j hi hj,dR w Q j hj]
  have hlt_idx:i * N + j < M * N:=by
    calc i * N + j < i * N + N:=Nat.add_lt_add_left hj _
      _ = (i + 1) * N:=by rw [Nat.succ_mul]
      _ ≤ M * N:=Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])):=by
    cases hu:u
    · simp only [vw',hu,Bool.cond_false,Bool.false_eq_true,↓reduceIte]
      rw [hall,dT hvw hlt_idx,etv]
    · simp only [vw',hu,Bool.cond_true,↓reduceIte];exact etv
  refine ⟨etu,etv',?_⟩
  cases u
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_false,aF,etu,etv']
    simp only [Bool.false_eq_true,↓reduceIte]
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_true,cF,etu,etv']
    simp only [↓reduceIte]
theorem eU (u:Bool) (P Q:List Nat) : ∀ (ws:List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws,c6 u P Q x) →
    au u P Q ((aR ws).headD 0) (ws.map Prod.fst)
  | [],_=>ea u P Q
  | x :: xs,hxs=>by
    have ih:=eU u P Q xs (fun y hy=>hxs y (List.mem_cons_of_mem _ hy))
    have hx:=bu (hxs x (List.mem_cons_self ..))
    unfold aR
    cases hs:aR xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz:Nat.lor x.2.2.2 0 = x.2.2.2:=Nat.eq_of_testBit_eq fun i=>by rw [bE,Nat.zero_testBit,Bool.or_false]
      rw [List.headD_cons,List.map_cons,← hlz,← List.singleton_append]
      exact aP hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons,List.singleton_append] using aP hx ih
theorem ec {u:Bool} {P Q:List Nat} {z kz:Nat}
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
theorem fe {u:Bool} {P Q:List Nat} {z uz vz:Nat}
    (hu_lt:uz < 2 ^ (P.length * Q.length)) (hv_lt:vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi:i < P.length) (_hj:j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    au u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z]:=by
  set K:=P.length * Q.length
  have hk_lt:(bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K:=by
    cases u
    · exact Nat.and_lt_two_pow _ dS
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw;subst hw
  obtain ⟨eu,ev⟩:=hz_bit i j hi hj
  have hlt_idx:i * Q.length + j < K:=by
    calc i * Q.length + j < i * Q.length + Q.length:=Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length:=by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length:=Nat.mul_le_mul_right Q.length hi
  cases hu:u <;> simp only [hu,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_false,ite_true] at hm ⊢
  · rw [aF,dT hv_lt hlt_idx,eu,ev] at hm
    cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm;exact hm))
  · rw [cF,eu,ev] at hm
    cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm;exact hm))
theorem bj (an:List Nat) (a b z:Nat) (ja jb:Bool) :
    ((an ++ z :: aK ja a (aK jb b [])).map W).toFinset = (bG an a b z ja jb).toFinset:=by
  ext v;cases ja <;> cases jb <;> simp only [bG,aK,Bool.false_eq_true,ite_true,ite_false,List.map_append,List.map_cons,List.map_nil,List.toFinset_append,List.toFinset_cons,List.toFinset_nil,Finset.mem_union,Finset.mem_insert,Finset.notMem_empty,or_false] <;> simp only [or_comm,or_left_comm,or_assoc]
theorem c9 {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
    {az:List (List Nat)} {ct:Index bU} {nx:Index (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {m:Nat} {X aI hs hs' : List Nat} {extra:List Nat}
    (ht:aA u R T0 t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = az) (hn : ∀ sx ∈ az,ao u (W T0) k (sx.map W).toFinset)
    (ho4:fv u o = true) (nk:(bG (X ++ aI) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ bg (X ++ aI) a b (nb o a b) ja jb,x < 2 ^ 64)
    (rlen_eq:s.length - 2 = (X ++ aI).length) (hfit:(X ++ aI).length + (bl ja + bl jb) ≤ k)
    (hmc:au u t.mts t.xts m ((X ++ aI) ++ extra))
    (hefin:(((X ++ aI) ++ extra).map W).toFinset = (bG (X ++ aI) a b (nb o a b) ja jb).toFinset)
    (hbr:c8 u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) az.length ct (bA (t.kws.map bH)) t.perms nx
      X aI a b (nb o a b) ja jb m hs = some hs') :
    ao u (W T0) k (bG (X ++ aI) a b (nb o a b) ja jb).toFinset:=by
  unfold c8 at hbr
  cases hc:Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc,Bool.false_eq_true,↓reduceIte] at hbr
    cases hs with
    | nil=>cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi:fd u k t.cuts.length (t.cuts.length + t.kws.length) az.length ct (bA (t.kws.map bH)) t.perms nx (X ++ aI) a b (nb o a b) ja jb h
      · rw [hi] at hbr;cases hbr
      · exact go ht hct hnx hn ho4 nk sub hi
  · simp only [Bool.or_eq_true,Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso;rw [Nat.blt_eq] at hsz;change k < s.length - 2 + (bl ja + bl jb) at hsz;rw [rlen_eq] at hsz;omega
    · rw [← hefin];exact d9 ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem eZ {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
    {az:List (List Nat)} {ct:Index bU} {nx:Index (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {cQ d0 aw kz:Nat} {X aI hs hs' : List Nat}
    (ht:aA u R T0 t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = az) (hn : ∀ sx ∈ az,ao u (W T0) k (sx.map W).toFinset)
    (ndW:(s.map W).Nodup) (hlt_s : ∀ x ∈ s,x < 2 ^ 64) (ho4:aN u o)
    (hperm:(a :: b :: (X ++ aI)).Perm s)
    (hfit:(X ++ aI).length + (bl ja + bl jb) ≤ k)
    (ha_lt:a < 2 ^ 64) (hb_lt:b < 2 ^ 64)
    (hfresh:W (nb o a b) ∉ s.map W)
    (hkR:au u t.mts t.xts aw (X ++ aI))
    (hka:au u t.mts t.xts cQ [a]) (hkb:au u t.mts t.xts d0 [b])
    (hkz:au u t.mts t.xts kz [nb o a b])
    (hchk:aS u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) az.length ct (bA (t.kws.map bH)) t.perms nx
      a b (nb o a b) cQ d0 aw kz X aI hs = some hs') :
    ao u (W T0) k (bG (X ++ aI) a b (nb o a b) ja jb).toFinset:=by
  have _:=R
  set z:=nb o a b
  have opk:fv u o = true:=by
    cases u
    · rcases ho4 with h | ⟨h,_⟩
      · simpa only [fv,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp:((a :: b :: (X ++ aI)).map W).Nodup:=(hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
  have nk:(bG (X ++ aI) a b z ja jb).Nodup:=by
    have n1:=cI jb (W b) _ ndp.2.2 ndp.2.1
    have n2:W a ∉ aK jb (W b) ((X ++ aI).map W):=by
      cases jb
      · exact ndp.1.2
      · simp only [aK,ite_true,List.mem_cons,not_or];exact ndp.1
    refine List.nodup_cons.mpr ⟨?_,cI ja _ _ n1 n2⟩
    intro hm;apply hfresh
    have sub:W z ∈ (a :: b :: (X ++ aI)).map W:=by
      rcases de hm with h | h
      · rw [h];exact List.mem_cons_self ..
      · rcases de h with h | h
        · rw [h];exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ bg (X ++ aI) a b z ja jb,x < 2 ^ 64:=by
    intro x hx'
    rcases gq hx' with rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ | hx'
    · have la:Nat.land a b < 2 ^ 64:=Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z,nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold aS at hchk
  dsimp only at hchk
  have rlen_eq:s.length - 2 = (X ++ aI).length:=by
    have hp:=hperm.length_eq;simp only [List.length_cons] at hp;omega
  set aH:=2 ^ (t.mts.length * t.xts.length) - 1
  set n0:=t.cuts.length
  set n1:=t.cuts.length + t.kws.length
  set nl:=az.length
  set cuts:=ct
  set aQ:=bA (t.kws.map bH)
  set m0:=Nat.lor aw kz
  cases h1:c8 u aH k (s.length - 2) n0 n1 nl cuts aQ t.perms nx X aI a b z true true (Nat.lor m0 (Nat.lor cQ d0)) hs with
  | none=>rw [h1] at hchk;cases hchk
  | some hs1 =>
    rw [h1] at hchk;dsimp only at hchk
    cases h2:c8 u aH k (s.length - 2) n0 n1 nl cuts aQ t.perms nx X aI a b z true false (Nat.lor m0 cQ) hs1 with
    | none=>rw [h2] at hchk;cases hchk
    | some hs2 =>
      rw [h2] at hchk;dsimp only at hchk
      cases h3:c8 u aH k (s.length - 2) n0 n1 nl cuts aQ t.perms nx X aI a b z false true (Nat.lor m0 d0) hs2 with
      | none=>rw [h3] at hchk;cases hchk
      | some hs3 =>
        rw [h3] at hchk;dsimp only at hchk
        cases ja <;> cases jb
        · exact c9 ht hct hnx hn opk nk sub rlen_eq hfit (aP hkR hkz) (bj (X ++ aI) a b z false false) hchk
        · exact c9 ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aP (aP hkR hkz) hkb;rwa [List.append_assoc] at h) (bj (X ++ aI) a b z false true) h3
        · exact c9 ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aP (aP hkR hkz) hka;rwa [List.append_assoc] at h) (bj (X ++ aI) a b z true false) h2
        · exact c9 ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aP (aP hkR hkz) (aP hka hkb);rwa [List.append_assoc] at h) (bj (X ++ aI) a b z true true) h1
theorem gc {u:Bool} {R:List Nat} {T:Nat} {t:Tabs} {k:Nat}
    {az:List (List Nat)} {ct:Index bU} {nx:Index (List Nat)} {s:List Nat} {a ua va cQ b ub vb d0 aw o:Nat} {ja jb:Bool}
    {X aI hs hs_out:List Nat}
    (ht:aA u R T t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = az) (hn : ∀ sx ∈ az,ao u (W T) k (sx.map W).toFinset)
    (ndW:(s.map W).Nodup) (hlt_s : ∀ x ∈ s,x < 2 ^ 64) (ho4:aN u o)
    (hperm:(a :: b :: (X ++ aI)).Perm s) (hfit:(X ++ aI).length + (bl ja + bl jb) ≤ k)
    (ha:c6 u t.mts t.xts (a,ua,va,cQ)) (hb:c6 u t.mts t.xts (b,ub,vb,d0))
    (hkR:au u t.mts t.xts aw (X ++ aI))
    (hfresh:W (nb o a b) ∉ s.map W) (hnot0:W (nb o a b) ≠ zero) (hnot1:W (nb o a b) ≠ dm)
    (hpk:bI u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) az.length ct (bA (t.kws.map bH)) t.perms nx
      s a ua va cQ b ub vb d0 aw X aI hs = some hs_out) :
    ao u (W T) k (bG (X ++ aI) a b (nb o a b) ja jb).toFinset:=by
  have chk1:=fun hs1 hs2 kz hkz hchk =>
    eZ ht hct hnx hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (bu ha) (bu hb) (kz:=kz) hkz (hs:=hs1) (hs' := hs2) hchk
  have ha_u:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).1
  have ha_v:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).2.1
  have hb_u:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).1
  have hb_v:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold bI at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true,↓reduceIte] at ha_v hb_v
    cases hr0:(if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bD || mem1 (Nat.land a b) s then some hs
        else aS false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) az.length ct (bA (t.kws.map bH)) t.perms nx
          a b (Nat.land a b) cQ d0 aw (Nat.land (Nat.land ua ub) (Nat.lor va vb)) X aI hs) with
    | none=>rw [hr0] at hpk;cases hpk
    | some hs1 =>
      rw [hr0] at hpk;dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf,_⟩
      · have ho01:o = 0 ∨ o = 1:=by omega
        rcases ho01 with rfl | rfl
        · have hns:=bn hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bD || mem1 (Nat.land a b) s) = false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
          have hkz:=ec (u:=false) (z:=nb 0 a b) (kz:=Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj=>by
            rw [aF,aF,bE,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [aF,aF];cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns:=bn hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bD || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
          have hkz:=ec (u:=false) (z:=nb 1 a b) (kz:=Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj=>by
            rw [aF,bE,aF,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [bE,bE];cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0:(if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bD || mem1 (Nat.land a b) s then some hs
        else aS true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) az.length ct (bA (t.kws.map bH)) t.perms nx
          a b (Nat.land a b) cQ d0 aw (Nat.xor (Nat.land ua ub) (Nat.land va vb)) X aI hs) with
    | none=>rw [hr0] at hpk;cases hpk
    | some hs1 =>
      rw [hr0] at hpk;dsimp only at hpk
      cases hr1:(if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bD || mem1 (Nat.lor a b) s then some hs1
          else aS true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) az.length ct (bA (t.kws.map bH)) t.perms nx
            a b (Nat.lor a b) cQ d0 aw (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) X aI hs1) with
      | none=>rw [hr1] at hpk;cases hpk
      | some hs2 =>
        rw [hr1] at hpk;dsimp only at hpk
        cases hr2:(if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) bD || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else aS true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) az.length ct (bA (t.kws.map bH)) t.perms nx
              a b (Nat.xor a (Nat.land a b)) cQ d0 aw (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) X aI hs2) with
        | none=>rw [hr2] at hpk;cases hpk
        | some hs3 =>
          rw [hr2] at hpk;dsimp only at hpk
          have ho03:o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3:=by rcases ho4 with h | ⟨_,h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns:=bn hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bD || mem1 (Nat.land a b) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
            have hkz:=fe (u:=true) (z:=nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj=>by
              dsimp only;rw [Nat.testBit_and,Nat.testBit_and,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [aF,aF];exact ⟨rfl,rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns:=bn hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bD || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr1
            have hkz:=fe (u:=true) (z:=nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj=>by
              dsimp only;rw [Nat.testBit_or,Nat.testBit_or,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [bE,bE];exact ⟨rfl,rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns:=bn hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) bD || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr2
            have hkz:=fe (u:=true) (z:=nb 2 a b) (@ce ua ub _ ha.1) (@ce va vb _ ha.2.1) (fun i j hi hj=>by
              rw [bK,bK,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [cF,aF,cF,aF]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns:=bn hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) bD || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
            have hkz:=fe (u:=true) (z:=nb 3 a b) (@ce ub ua _ hb.1) (@ce vb va _ hb.2.1) (fun i j hi hj=>by
              rw [bK,bK,hb_u i j hi hj,ha_u i j hi hj,hb_v i j hi hj,ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [cF,aF,cF,aF]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem gL {u:Bool} {aH k rlen n0 n1 nl:Nat} {cuts:Index bU} {aQ:Index ip}
    {perms:List (List Nat)} {nx:Index (List Nat)} {s:List Nat} {P Q:List Nat}
    {a ua va cQ:Nat} :
    ∀ (ws:List (Nat × Nat × Nat × Nat)) (wsWs X:List Nat) (aT:Nat) (hs hs_out:List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws,c6 u P Q x) → au u P Q aT X →
    gn u aH k rlen n0 n1 nl cuts aQ perms nx s a ua va cQ X ws wsWs (aR ws) aT hs = some hs_out →
    ∀ w ∈ ws,∃ (pW bW:List Nat) (aw:Nat) (hs' hs_r:List Nat),
      (w.1 :: (pW ++ bW)).Perm (X ++ ws.map Prod.fst) ∧
      au u P Q aw (pW ++ bW) ∧
      bI u aH k rlen n0 n1 nl cuts aQ perms nx s a ua va cQ w.1 w.2.1 w.2.2.1 w.2.2.2 aw pW bW hs' = some hs_r:=by
  intro ws
  induction ws with
  | nil=>intro _ _ _ _ _ _ _ _ _ w hw;cases hw
  | cons hd tl ih =>
    intro wsWs X aT hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil=>cases hwsWs
    | cons b0 tlWs =>
      have htlWs:tlWs = tl.map Prod.fst:=(List.cons.inj hwsWs).2
      have hhd:c6 u P Q hd:=hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl,c6 u P Q x:=fun x hx=>hws x (List.mem_cons_of_mem _ hx)
      have hsuf:=eU u P Q tl htl
      unfold gn at hgo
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
        cases hpk_eq:bI u aH k rlen n0 n1 nl cuts aQ perms nx s a ua va cQ hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor aT sf) X tlWs hs with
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
            have hgo'' : gn u aH k rlen n0 n1 nl cuts aQ perms nx s a ua va cQ (hd.1 :: X) tl tlWs (aR tl) (Nat.lor aT hd.2.2.2) hs1 = some hs_out:=by
              rw [hst];exact hgo
            obtain ⟨pW,bW,aw,hs',hs_r,hp',hk',hpk'⟩:=ih tlWs (hd.1 :: X) (Nat.lor aT hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW,bW,aw,hs',hs_r,hp'.trans ?_,hk',hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem jW {u:Bool} {aH k rlen n0 n1 nl:Nat} {cuts:Index bU} {aQ:Index ip}
    {perms:List (List Nat)} {nx:Index (List Nat)} {s:List Nat} {P Q:List Nat} :
    ∀ (ws:List (Nat × Nat × Nat × Nat)) (wsWs X:List Nat) (aT:Nat) (hs hs_out:List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws,c6 u P Q x) → au u P Q aT X →
    hX u aH k rlen n0 n1 nl cuts aQ perms nx s X ws wsWs (aR ws) aT hs = some hs_out →
    ∀ x ∈ ws,∀ y ∈ ws,x.1 ≠ y.1 →
      (∃ (pW bW:List Nat) (aw:Nat) (hs' hs_r:List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (X ++ ws.map Prod.fst) ∧
        au u P Q aw (pW ++ bW) ∧
        bI u aH k rlen n0 n1 nl cuts aQ perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 aw pW bW hs' = some hs_r) ∨
      (∃ (pW bW:List Nat) (aw:Nat) (hs' hs_r:List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (X ++ ws.map Prod.fst) ∧
        au u P Q aw (pW ++ bW) ∧
        bI u aH k rlen n0 n1 nl cuts aQ perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 aw pW bW hs' = some hs_r):=by
  intro ws
  induction ws with
  | nil=>intro _ _ _ _ _ _ _ _ _ x hx;cases hx
  | cons hd tl ih =>
    intro wsWs X aT hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil=>cases hwsWs
    | cons a0 tlWs =>
      have htlWs:tlWs = tl.map Prod.fst:=(List.cons.inj hwsWs).2
      have hhd:c6 u P Q hd:=hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl,c6 u P Q z:=fun z hz=>hws z (List.mem_cons_of_mem _ hz)
      unfold hX at hgo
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
        cases hbk0:gn u aH k rlen n0 n1 nl cuts aQ perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 X tl tlWs (sf :: sfs) aT hs with
        | none=>rw [hbk0] at hgo;cases hgo
        | some hs1 =>
          rw [hbk0] at hgo;dsimp only at hgo
          have hbk:gn u aH k rlen n0 n1 nl cuts aQ perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 X tl tlWs (aR tl) aT hs = some hs1:=by
            rw [hst];exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW,bW,aw,hs',hs_r,hp',hk',hpk'⟩:=gL tl tlWs X aT hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW,bW,aw,hs',hs_r,(List.Perm.cons x.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons];exact List.perm_middle.symm
          · obtain ⟨pW,bW,aw,hs',hs_r,hp',hk',hpk'⟩:=gL tl tlWs X aT hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW,bW,aw,hs',hs_r,(List.Perm.cons y.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons];exact List.perm_middle.symm
          · have hkP' : au u P Q (Nat.lor aT hd.2.2.2) (hd.1 :: X):=by
              have hc:=aP (bu hhd) hkP
              rwa [show Nat.lor hd.2.2.2 aT = Nat.lor aT hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : hX u aH k rlen n0 n1 nl cuts aQ perms nx s (hd.1 :: X) tl tlWs (aR tl) (Nat.lor aT hd.2.2.2) hs1 = some hs_out:=by rw [hst];exact hgo
            have res:=ih tlWs (hd.1 :: X) (Nat.lor aT hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm:((hd.1 :: X) ++ tl.map Prod.fst).Perm (X ++ (hd :: tl).map Prod.fst):=by
              rw [List.map_cons];exact List.perm_middle.symm
            rcases res with ⟨pW,bW,aw,hs',hs_r,hp',hk',hpk'⟩ | ⟨pW,bW,aw,hs',hs_r,hp',hk',hpk'⟩
            · exact Or.inl ⟨pW,bW,aw,hs',hs_r,hp'.trans hm,hk',hpk'⟩
            · exact Or.inr ⟨pW,bW,aw,hs',hs_r,hp'.trans hm,hk',hpk'⟩
theorem ob {u R T E t k az s hs hs_out} {ct:Index bU} {nx:Index (List Nat)} (hB:bq T R E = true) (ht:aA u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = az)
    (hn : ∀ sx ∈ az,ao u (W T) k (sx.map W).toFinset)
    (h:kK u T k t.cuts.length (t.cuts.length + t.kws.length) az.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aX t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (bA (t.kws.map bH)) t.perms nx s hs = some hs_out) :
    ao u (W T) (k + 1) (s.map W).toFinset:=by
  have b:=bS hB
  unfold kK at h
  dsimp only at h
  cases hpre:na s && !(mem1 T s)
  · simp only [hpre,Bool.not_false,↓reduceIte] at h;cases h
  · simp only [hpre,Bool.not_true,Bool.false_eq_true,↓reduceIte] at h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at hpre
    obtain ⟨ha,hT⟩:=hpre
    obtain ⟨nd,ndW⟩:=hO ha
    have lt:=(ir ha).2
    have hTm:W T ∉ s.map W:=by
      intro hm;obtain ⟨x,hx,e⟩:=List.mem_map.mp hm
      have:=kP (lt x hx) b.1 e;subst this
      have:mem1 x s = true:=List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
      rw [hT] at this;exact Bool.noConfusion this
    let cW:=s.map (oi u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (aX t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst:cW.map Prod.fst = s:=by
      rw [List.map_map];exact (List.map_congr_left fun _ _=>rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ cW,c6 u t.mts t.xts x:=by
      intro x hx
      obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hx
      exact kN u t.mts t.xts (lt w hw)
    apply hS ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop dV
    obtain ⟨a,ham,rfl⟩:=List.mem_map.mp ha'
    obtain ⟨c,hcm,rfl⟩:=List.mem_map.mp hb'
    have hac:a ≠ c:=fun h=>hab (by rw [h])
    have ha_ex : ∃ xa ∈ cW,xa.1 = a:=by
      rw [← hfst] at ham
      obtain ⟨xa,hxa,e⟩:=List.mem_map.mp ham
      exact ⟨xa,hxa,e⟩
    have hc_ex : ∃ xc ∈ cW,xc.1 = c:=by
      rw [← hfst] at hcm
      obtain ⟨xc,hxc,e⟩:=List.mem_map.mp hcm
      exact ⟨xc,hxc,e⟩
    obtain ⟨xa,hxa,exa⟩:=ha_ex
    obtain ⟨xc,hxc,exc⟩:=hc_ex
    have hne_xc:xa.1 ≠ xc.1:=by rw [exa,exc];exact hac
    have allM_eq:Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1:=rfl
    have hgo' : hX u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) az.length ct (bA (t.kws.map bH)) t.perms nx
        s [] cW s (aR cW) 0 hs = some hs_out:=by rw [← allM_eq];exact h
    have hpairs:=jW cW s [] 0 hs hs_out hfst.symm hwinfo (ea u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW aw hs' hs_r o ja jb},
        c6 u t.mts t.xts (p1,u1,v1,k1) → c6 u t.mts t.xts (p2,u2,v2,k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        au u t.mts t.xts aw (pW ++ bW) →
        bI u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) az.length ct (bA (t.kws.map bH)) t.perms nx
          s p1 u1 v1 k1 p2 u2 v2 k2 aw pW bW hs' = some hs_r →
        aN u o → W (nb o p1 p2) = bC d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        ao u (W T) k (bG (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset:=by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW aw hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact gc ht hct hnx hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW,bW,aw,hs',hs_r,hperm,hkR,hpk⟩ | ⟨pW,bW,aw,hs',hs_r,hperm,hkR,hpk⟩
    · rw [hfst,List.nil_append,exa,exc] at hperm
      rw [exa,exc] at hpk
      have rp:(((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W):=by
        have e1:=(hperm.map W).erase (W a);simp only [List.map_cons,List.erase_cons_head] at e1
        have e2:=e1.erase (W c);simp only [List.erase_cons_head] at e2;exact e2.symm
      have lenr:(((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length:=by rw [rp.length_eq,List.length_map]
      have fits:(pW ++ bW).length + (bl ka + bl kb) ≤ k:=by
        have h:=dV;unfold be at h
        cases ka <;> cases kb <;> simp only [aK,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have r:=runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (iq d a c) fits
      have e:(be (s.map W) (W a) (W c) d ka kb).toFinset = (bG (pW ++ bW) a c (nb d a c) ka kb).toFinset:=by
        unfold be bG;rw [iq];ext v;cases ka <;> cases kb <;> simp only [aK,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff]
      rw [e];exact r
    · rw [hfst,List.nil_append,exa,exc] at hperm
      rw [exa,exc] at hpk
      have rp:(((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W):=by
        have e:=((List.Perm.swap _ _ _).trans hperm).map W
        have e1:=e.erase (W a);simp only [List.map_cons,List.erase_cons_head] at e1
        have e2:=e1.erase (W c);simp only [List.erase_cons_head] at e2;exact e2.symm
      have lenr:(((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length:=by rw [rp.length_eq,List.length_map]
      have fits:(pW ++ bW).length + (bl kb + bl ka) ≤ k:=by
        have h:=dV;unfold be at h
        cases ka <;> cases kb <;> simp only [aK,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have hfl:=hU hd
      have r:=runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [iq];exact (fE hd _ _).symm) fits
      have e:(be (s.map W) (W a) (W c) d ka kb).toFinset = (bG (pW ++ bW) c a (nb (dr d) c a) kb ka).toFinset:=by
        unfold be bG;rw [iq,fE hd];ext v;cases ka <;> cases kb <;> simp only [aK,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff,or_left_comm]
      rw [e];exact r
theorem dd {u R T E t k az} {ct:Index bU} {nx:Index (List Nat)} (hB:bq T R E = true) (ht:aA u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = az)
    (hn : ∀ sx ∈ az,ao u (W T) k (sx.map W).toFinset) :
    ∀ (Ws:List (List Nat)) (hs:List Nat),
    cl u T k t.cuts.length (t.cuts.length + t.kws.length) az.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aX t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (bA (t.kws.map bH)) t.perms nx Ws hs = true →
    cq u T (k + 1) Ws
  | [],_,_,_,h=>by cases h
  | s :: ss,hs,hl,st,hst=>by
    unfold cl at hl
    cases h1:kK u T k t.cuts.length (t.cuts.length + t.kws.length) az.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aX t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        ct (bA (t.kws.map bH)) t.perms nx s hs with
    | none=>rw [h1] at hl;cases hl
    | some hs' =>
      rw [h1] at hl;dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact ob hB ht hct hnx hn h1
      · exact dd hB ht hct hnx hn ss hs' hl st hst
def iv (t:Tabs) (n0 n1 bZ M N bf cw aH:Nat) (PM QM:List Nat):Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq bf (Nat.pow 2 t.xts.length) &&
  Nat.beq bZ (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq cw (aX t.xts.length t.mts.length) &&
  Nat.beq aH (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def eX (u:Bool) (R:List Nat) (T:Nat) (E:List (Nat × Nat × Nat)) (t:Tabs)
    (n0 n1 bZ M N bf cw aH:Nat) (PM QM:List Nat) (cuts:Index bU) (aQ:Index ip):Prop :=
  bq T R E = true ∧ aA u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  bf = Nat.pow 2 t.xts.length ∧
  bZ = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  cw = aX t.xts.length t.mts.length ∧
  aH = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  Index.flatten cuts = t.cuts ∧ aQ = bA (t.kws.map bH)
theorem ab {u R T E t n0 n1 bZ M N bf cw aH PM QM cuts} (hB:bq T R E = true) (ht:aA u R T t)
    (hf:Index.flatten cuts = t.cuts)
    (hc:iv t n0 n1 bZ M N bf cw aH PM QM = true) :
    eX u R T E t n0 n1 bZ M N bf cw aH PM QM cuts (bA (t.kws.map bH)):=by
  simp only [iv,Bool.and_eq_true,beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,hM⟩,hN⟩,hpow⟩,hblk⟩,hrep⟩,hall⟩,hPM⟩,hQM⟩:=hc
  exact ⟨hB,ht,Nat.eq_of_beq_eq_true h0,Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM,Nat.eq_of_beq_eq_true hN,Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk,Nat.eq_of_beq_eq_true hrep,Nat.eq_of_beq_eq_true hall,
    hPM,hQM,hf,rfl⟩
theorem dW {u R T E t k az Wpart n0 n1 nl bZ M N bf cw aH PM QM cuts aQ} {nx:Index (List Nat)}
    (hs:List Nat) (hC:eX u R T E t n0 n1 bZ M N bf cw aH PM QM cuts aQ)
    (hI:cq u T k az) (hnl:nl = az.length) (hnx:(Index.flatten nx) = az)
    (h:cl u T k n0 n1 nl bZ bf cw aH PM QM cuts aQ t.perms nx Wpart hs = true) :
    cq u T (k + 1) Wpart:=by
  obtain ⟨hB,ht,e0,e1,_eM,_eN,epow,eblk,erep,eall,ePM,eQM,ecuts,ekwms⟩:=hC
  subst e0 e1 epow eblk erep eall ePM eQM ekwms hnl
  exact dd hB ht ecuts hnx hI Wpart hs h
def kQ (T:Nat) (x:Fin 6 → Bool):Bool:=T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def kF (T:Nat):Nat:=if T.testBit 0 then T ^^^ bD else T
def ay:List aM:=bi [0,1,2,3,4,5]
def ci (r:aV) (i:Fin 6):Bool:=bit r (ay.getD i.val zero)
theorem kM:List.ofFn (fun i:Fin 6=>ay.getD i.val zero) = ay:=rfl
theorem kI (r:aV):List.ofFn (ci r) = ay.map (bit r):=by rw [← kM,List.map_ofFn];rfl
theorem jT : ∀ p:Fin 64,PEqualNP.MetaComplexity.tableIndex (fun i:Fin 6=>(p:Nat).testBit i) = p:=by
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
theorem eT (r:aV) (i:Fin 6):ci r i = r.val.testBit i.val:=by
  match i with
  | ⟨0,_⟩=>exact (aC r (xN 0)).trans (eW 0 r)
  | ⟨1,_⟩=>exact (aC r (xN 1)).trans (eW 1 r)
  | ⟨2,_⟩=>exact (aC r (xN 2)).trans (eW 2 r)
  | ⟨3,_⟩=>exact (aC r (xN 3)).trans (eW 3 r)
  | ⟨4,_⟩=>exact (aC r (xN 4)).trans (eW 4 r)
  | ⟨5,_⟩=>exact (aC r (xN 5)).trans (eW 5 r)
theorem im (r:aV):PEqualNP.MetaComplexity.tableIndex (ci r) = r.val:=by
  have he:ci r = fun i:Fin 6=>r.val.testBit i.val:=funext (eT r)
  rw [he];exact jT r
theorem gh (T:Nat) : ∀ r:aV,bit r (W T) = kQ T (ci r):=by
  intro r;rw [aC];simp only [kQ,im]
theorem hK (C:Circuit) (h:PEqualNP.MetaComplexity.FanInTwo C) (i:Nat) (r:aV) :
    bit r ((bQ C.gates ay).getD i zero) = (C.wires (List.ofFn (ci r))).getD i false:=by
  rw [← it,fc _ _ _ (fun g hg=>(h g hg).1),kI];rfl
def hH (b0 b1 b2 b3 b4 b5:Bool):aV :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64,Nat.mod_lt _ (by decide)⟩
theorem fy (b0 b1 b2 b3 b4 b5:Bool) (i:Fin 6) :
    ci (hH b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0,_⟩=>b0 | ⟨1,_⟩=>b1 | ⟨2,_⟩=>b2 | ⟨3,_⟩=>b3 | ⟨4,_⟩=>b4 | ⟨5,_⟩=>b5):=by
  rw [eT]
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
theorem gd (x:Fin 6 → Bool) :
    ci (hH (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x:=by
  funext i;rw [fy]
  match i with
  | ⟨0,_⟩=>rfl | ⟨1,_⟩=>rfl | ⟨2,_⟩=>rfl | ⟨3,_⟩=>rfl | ⟨4,_⟩=>rfl | ⟨5,_⟩=>rfl
theorem gi {C:Circuit} {T:Nat} (h:PEqualNP.MetaComplexity.FanInTwo C)
    (heq:((bQ C.gates ay).getD C.output zero == W T) = true) :
    ∀ x:Fin 6 → Bool,C.eval (List.ofFn x) = kQ T x:=by
  have heq' : (bQ C.gates ay).getD C.output zero = W T:=eq_of_beq heq
  intro x
  rw [← gd x]
  change (C.wires (List.ofFn (ci (hH (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← hK C h C.output (hH (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)),heq',gh]
theorem jQ {T_raw:Nat} {E} (hB:bq (if T_raw.testBit 0 then T_raw ^^^ bD else T_raw) [0,1,2,3,4,5] E = true)
    (u:Bool) (C:Circuit) (legal:PEqualNP.MetaComplexity.FanInTwo C)
    (mono:u = false → ∀ g ∈ C.gates,aW g = false)
    (h0:T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x:Fin 6 → Bool,C.eval (List.ofFn x) = kQ T_raw x) :
    ∃ k,k ≤ C.gates.countP (fun g => !aW g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ bD else T_raw)) k ay.toFinset:=by
  let Tp:=if T_raw.testBit 0 then T_raw ^^^ bD else T_raw
  have b:=bS hB
  have goalEq:(bQ C.gates ay).getD C.output zero = W T_raw:=by
    apply BitVec.eq_of_getLsbD_eq;intro j hj;let r:aV:=⟨j,hj⟩
    exact (hK C legal C.output r).trans ((computes (ci r)).trans (gh T_raw r).symm)
  have hnorm:cA u (W T_raw) = W Tp:=by
    cases hb0:T_raw.testBit 0
    · have ht:Tp = T_raw:=by simp only [Tp,hb0,Bool.false_eq_true,ite_false]
      have hbw:bit 0 (W T_raw) = false:=(aC 0 T_raw).trans hb0
      rw [ht,gA hbw]
    · have hu:u = true:=h0.resolve_left (by rw [hb0];exact (fun hh=>Bool.noConfusion hh))
      subst hu
      have ht:Tp = T_raw ^^^ bD:=by simp only [Tp,hb0,ite_true]
      have hbw:bit 0 (W T_raw) = true:=(aC 0 T_raw).trans hb0
      rw [ht];unfold cA;simp only [hbw,Bool.true_and,ite_true]
      apply ba;intro r;rw [cr,aC,aC]
      have hfr:bD.testBit r.val = true:=by have:=r.isLt;revert r;decide +kernel
      rw [Nat.testBit_xor,hfr];cases T_raw.testBit r.val <;> rfl
  have out:=db (u:=u) (bQ C.gates ay) C.output
  unfold cM at out
  rw [goalEq,hnorm] at out
  obtain ⟨k,S,hk,run,sub⟩:=jV (u:=u) C.gates ay legal mono b.2.2.2.2.2 (out.resolve_right (fun h=>h b.2.2.2.2.2))
  unfold ay at sub
  rw [hD b.2.2.2.1] at sub
  have eq:S = ay.toFinset:=by
    ext a;constructor
    · exact fun h=>List.mem_toFinset.mpr (sub a h)
    · intro ha;obtain ⟨r,s,hd,iso⟩:=b.2.2.2.2.1 a (List.mem_toFinset.mp ha);exact dk run ay a sub r s hd iso
  exact ⟨k,hk,eq ▸ run⟩
theorem ix {u:Bool} {T L:Nat} {E} (hB:bq T [0,1,2,3,4,5] E = true) (low:hL u [0,1,2,3,4,5] T L) :
    ∀ k,k < L → ¬Live u (W T) k ay.toFinset:=by
  intro k small run
  have nd:ay.Nodup:=(bS hB).2.2.1
  have steps:=fJ run ay nd rfl
  obtain ⟨q,ad,built,hit,_⟩:=dx (bV (bS hB).2.2.2.2.2) steps (ay.map aj) Reach.start (fun _ h=>Or.inl h)
  have c7:=low q ad built hit
  omega
theorem hV (g:Gate) (hg:g.op = GateOp.and ∨ g.op = GateOp.or) (a b:List Bool)
    (hle : ∀ i,a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i=>a.getD i false) = true →
    g.op.eval (g.inputs.map fun i=>b.getD i false) = true:=by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval,List.all_eq_true,List.mem_map,id_eq];rintro h1 _ ⟨i,hi,rfl⟩;exact hle i (h1 _ ⟨i,hi,rfl⟩)
  · simp only [GateOp.eval,List.any_eq_true,List.mem_map,id_eq];rintro ⟨_,⟨i,hi,rfl⟩,h1⟩;exact ⟨_,⟨i,hi,rfl⟩,hle i h1⟩
theorem bF (gs:List Gate) (hgs : ∀ g ∈ gs,g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b:List Bool) (dV:a.length = b.length) (hle : ∀ i,a.getD i false = true → b.getD i false = true) :
    ∀ i,(gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) a).getD i false = true →
    (gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) b).getD i false = true:=by
  induction gs generalizing a b with
  | nil=>exact fun i hi=>hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,dV]) ?_ i hi
    intro j hj
    by_cases hlt:j < a.length
    · have hltb:j < b.length:=dV ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hltb,← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq:j = a.length:=by by_contra hne;rw [List.getD_eq_default _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega)] at hj;exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)] at hj
      rw [dV,List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self,List.getElem_cons_zero] at hj ⊢
      exact hV g (hgs g (List.mem_cons_self ..)) a b hle hj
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
private lemma dU (gs:List Gate) (h:gs.countP aW = 1) :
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
private lemma ed {wa wb:List Bool} {va vb:Bool} (dV:wa.length = wb.length)
    (hle : ∀ i,wa.getD i false = true → wb.getD i false = true) (hveq:va = vb) :
    ∀ i,(wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true:=by
  intro i hi
  by_cases hlt:i < wa.length
  · have hltb:i < wb.length:=dV ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hltb,← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq:i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)] at hi
      rw [dV,List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)]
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
private lemma e9 (gs:List Gate) :
    gs.countP aW + gs.countP (fun q => !aW q) = gs.length:=by
  induction gs with
  | nil=>exact rfl
  | cons g gs ih =>
    rw [List.countP_cons,List.countP_cons]
    cases aW g <;> simp only [Bool.false_eq_true,Bool.not_false,Bool.not_true,ite_true,ite_false,List.length_cons] <;> omega
def m8 (T p0 p1 p2 p3:Nat):Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
theorem dw {T Tp V p0 p1 p2 p3:Nat} {E} (hTp:Nat.beq (kF T) Tp = true)
    (hnm:m8 T p0 p1 p2 p3 = true)
    (hB:bq Tp [0,1,2,3,4,5] E = true)
    (hf:hL true [0,1,2,3,4,5] Tp (V - 2))
    {t:Nat} (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (kQ T) t) (hlt:t < V):False:=by
  classical
  have hTpEq:(if T.testBit 0 then T ^^^ bD else T) = Tp:=Nat.eq_of_beq_eq_true hTp
  have hB' : bq (if T.testBit 0 then T ^^^ bD else T) [0,1,2,3,4,5] E = true:=hTpEq.symm ▸ hB
  simp only [m8,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hnm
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
      rw [correct];unfold kQ;have:=jT ⟨p,hp⟩;simp only at this;rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP aW) with h0 | hpos
    · have hno : ∀ g ∈ C.gates,aW g = false:=fun g hg=>Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw:(C.wires (x p1)).getD C.output false = true :=
        bF C.gates (co C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (cJ p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0:C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
    · have h1:C.gates.countP aW = 1:=by omega
      obtain ⟨pre,g,post,eqg,hgnot,hpre,hpost⟩:=dU C.gates h1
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
        bF pre (co pre lgpre hpre) (x p0) (x p1) rfl (cJ p0 p1 h01)
      have hpre12 : ∀ i,(preW p1).getD i false = true → (preW p2).getD i false = true :=
        bF pre (co pre lgpre hpre) (x p1) (x p2) rfl (cJ p1 p2 h12)
      have hpre23 : ∀ i,(preW p2).getD i false = true → (preW p3).getD i false = true :=
        bF pre (co pre lgpre hpre) (x p2) (x p3) rfl (cJ p2 p3 h23)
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
        have hstep23:=ed l23 hpre23 (hv2.trans hv3.symm)
        have hw:(C.wires (x p3)).getD C.output false = true:=by
          rw [wsplit p3]
          apply bF post (co post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append,List.length_cons,List.length_nil,l23]) hstep23 C.output
          rw [← wsplit p2];exact (eval_bit p2 hp2).trans ht2
        have hq0:C.eval (x p3) = false:=(eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
      · have hv0:gval p0 = true:=ch g hgop hpre01 hv1
        have hstep01:=ed l01 hpre01 (hv0.trans hv1.symm)
        have hw:(C.wires (x p1)).getD C.output false = true:=by
          rw [wsplit p1]
          apply bF post (co post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append,List.length_cons,List.length_nil,l01]) hstep01 C.output
          rw [← wsplit p0];exact (eval_bit p0 hp0).trans ht0
        have hq0:C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
  have hsum:=e9 C.gates
  have lt:C.gates.countP (fun q => !aW q) < V - 2:=by omega
  obtain ⟨k,hk,run⟩:=jQ hB' true C legal (fun h=>Bool.noConfusion h) (Or.inr rfl) correct
  exact ix hB hf k (by omega) (hTpEq ▸ run)
def d7 (base:Nat):Nat → Nat → List Nat
  | 0,_=>[]
  | n + 1,w=>Nat.mod w base :: d7 base n (Nat.div w base)
def hY (base qo:Nat) (qp:List Nat):List Nat :=
  qp.flatMap (d7 base qo)
def ff (m i:Nat):Nat:=Nat.mod (Nat.div m (Nat.pow 16 i)) 16
def cB (c r:Nat):Bool :=
  bif Nat.blt c 2 then Nat.beq c 1
  else fA (xN (Nat.sub (Nat.div c 2) 1)) r ^^ fA c 0
def fg (m r:Nat):Nat :=
  Nat.mod ((List.range 6).foldl (fun q i =>
    q + (if cB (ff m i) r then Nat.pow 2 i else 0)) 0) 64

def dA (R:List Nat) (T:Nat) (R' : List Nat) (G d:Nat)
    (vs:List Nat) (m:Nat) (fl:Bool):Bool :=
  vs.all R.contains &&
  R.all (fun i=>let c:=ff m i
    (Nat.blt c 2 || R'.contains (Nat.sub (Nat.div c 2) 1)) &&
    (List.range 64).all (fun r=>fA (xN i) (fg m r) == cB c r)) &&
  (List.range 64).all (fun r=>let q:=fg m r;fA d q && ((fA T q ^^ fl) == fA G r))
theorem ag {R T R' E' G d k vs m fl} (b:bq G R' E' = true) (lo:hL true R' G k)
    (h:dA R T R' G d vs m fl = true):cG true R T (d,k,vs,fl):=by
  have bp:=bS b
  simp only [dA,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,
    List.contains_eq_mem,List.mem_range,decide_eq_true_eq,beq_iff_eq,gI] at h
  obtain ⟨⟨hv,hm⟩,ht⟩:=h
  let f:aV → aV:=fun r=>⟨fg m r,Nat.mod_lt _ (by decide)⟩
  have hd (r:aV):bit (f r) (W d) = true:=(aC _ _).trans (ht r.val r.isLt).1
  have hs : ∀ a ∈ bi R,H true ((bi R').map aj) (ae f (aj a)):=by
    intro a ha
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    obtain ⟨hj,he⟩:=hm i hi
    let c:=ff m i
    change Nat.blt c 2 = true ∨ Nat.sub (Nat.div c 2) 1 ∈ R' at hj
    change ∀ r < 64,_ = cB c r at he
    cases hc:Nat.blt c 2 with
    | true =>
      refine Or.inr (Or.inl ⟨Nat.beq c 1,?_⟩)
      funext r
      change bit (f r) (W (xN i)) = Nat.beq c 1
      rw [aC]
      exact (he r.val r.isLt).trans (by simp only [cB,hc,Bool.cond_true])
    | false =>
      have hj' := hj.resolve_left (fun hbad=>by rw [hc] at hbad;cases hbad)
      let j:=Nat.sub (Nat.div c 2) 1
      have av:H true ((bi R').map aj) (aj (W (xN j))) :=
        Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj'))
      have e:ae f (aj (W (xN i))) = fun r=>bit r (W (xN j)) ^^ fA c 0:=by
        funext r
        change bit (f r) (W (xN i)) = (bit r (W (xN j)) ^^ fA c 0)
        rw [aC,aC]
        exact (he r.val r.isLt).trans (by simp only [cB,hc,Bool.cond_false,j,gI])
      rw [e]
      cases hp:fA c 0
      · simp only [Bool.xor_false]
        exact av
      · simp only [Bool.xor_true]
        exact bB rfl av
  have e:ae f (aj (W T)) = if fl then fD (aj (W G)) else aj (W G):=by
    funext r
    have hr:=(ht r.val r.isLt).2
    change bit (f r) (W T) = _
    rw [aC]
    cases fl
    · simp only [Bool.xor_false] at hr
      exact hr.trans (aC _ _).symm
    · simp only [Bool.xor_true] at hr
      change T.testBit (fg m r.val) = !(bit r (W G))
      rw [aC,← hr,Bool.not_not]
  refine ⟨⟨f,bi R',hd,hs,?_,?_⟩,hv⟩
  · rw [e]
    cases fl
    · exact bV bp.2.2.2.2.2
    · intro hc
      apply bV bp.2.2.2.2.2
      rw [← ck (aj (W G))]
      exact bR hc
  · rw [e]
    cases fl
    · exact lo
    · intro p ad hp ha
      change H true ad (fD (aj (W G))) at ha
      have hh:=bB rfl ha
      rw [ck] at hh
      exact lo p ad hp hh
def U (b n:Nat) (ws:List Nat):List Nat:=hY b n ws
def WX (len b n:Nat) (ws:List Nat):Index Nat :=
  bA ((U b n ws).take len)
def gm (w:Nat):Nat × Nat × Nat :=
  (Nat.mod w 4,Nat.mod (Nat.div w 4) 8,Nat.mod (Nat.div w 32) 8)
def JC (base:Nat):Nat → Nat → List (Nat × List (Nat × Nat × Nat))
  | 0,_=>[]
  | fuel + 1,w =>
    let head:=Nat.mod w base
    let count:=Nat.mod head 8
    let an:=Nat.div w base
    let gates:=(d7 256 count an).map gm
    (Nat.div head 8,gates) :: JC base fuel (Nat.div an (Nat.pow 256 count))
def ej (dict:Index Nat) (c7:Nat):List Nat → List Nat → List (List Nat)
  | [],acc=>[acc.reverse]
  | x :: xs,acc =>
    if Nat.blt x c7 then ej dict c7 xs ((da dict x).getD 0 :: acc)
    else
      let row:=acc.reverse
      row :: ej dict c7 xs ((row.take (Nat.sub x c7)).reverse)
def F (dict:Index Nat) (c7:Nat) (ws:List Nat):List (List Nat) :=
  ej dict c7 ws []
abbrev L:=cq true
abbrev I := @Index.branch (List Nat)
abbrev B := @Index.leaf (List Nat)
abbrev Z:=gk true
theorem A {T k d e} (hd:L T k d) (he:L T k e):L T k (d ++ e):=ek hd he
theorem S {T R E t n0 n1 bZ M N bf cw aH PM QM cuts aQ k oa nl} {nx:Index (List Nat)}
    (hc:eX true R T E t n0 n1 bZ M N bf cw aH PM QM cuts aQ)
    (hp:L T k oa) (hn:nl = oa.length) (hx:Index.flatten nx = oa)
    (d:List (List Nat)) (hs:List Nat)
    (h:cl true T k n0 n1 nl bZ bf cw aH PM QM cuts aQ t.perms nx d hs = true) :
    L T (k + 1) d :=
  dW hs hc hp hn hx h
abbrev bL:=BinaryTree (Option Nat)
abbrev V (value:Nat):bL := .node (some value) .nil .nil
abbrev J (left right:bL):bL := .node none left right
def dp:Nat → Nat → List Nat → List bL → bL
  | 0,_,_,t :: _=>t
  | 0,_,_,[] => .nil
  | fuel + 1,w,xs,ts =>
    let an:=Nat.div w 2
    if Nat.beq (Nat.mod w 2) 0 then
      match xs with
      | x :: more=>dp fuel an more (V x :: ts)
      | [] => .nil
    else
      match ts with
      | r :: l :: more=>dp fuel an xs (J l r :: more)
      | _ => .nil
def K (len shape b n:Nat) (ws:List Nat):bL :=
  dp len shape (U b n ws) []
def eg:bL → Nat → Nat × Nat
  | .nil,w=>(0,w)
  | .node (some v) _ _,w=>(v,w)
  | .node none l r,w =>
    if Nat.beq (Nat.mod w 2) 0 then eg l (Nat.div w 2) else eg r (Nat.div w 2)
def du (fC:bL) (escape b:Nat):Nat → Nat → List Nat
  | 0,_=>[]
  | fuel + 1,w =>
    if Nat.ble w 1 then [] else
      let (v,an):=eg fC w
      if Nat.beq v escape then Nat.mod an b :: du fC escape b fuel (Nat.div an b)
      else v :: du fC escape b fuel an
def Y (fC:bL) (escape b:Nat) (ws:List Nat):List Nat :=
  ws.flatMap (du fC escape b 512)
abbrev D R T (ss:List ac) := ∀ s ∈ ss,cG true R T s
theorem aZ {R T}:D R T []:=fun _ h=>by cases h
theorem ah {R T s ss} (h:cG true R T s) (hs:D R T ss) :
    D R T (s :: ss):=by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact hs x hx
theorem d4 {R T a b} (ha:D R T a) (hb:D R T b) :
    D R T (a ++ b):=by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact ha x hx
  · exact hb x hx
abbrev Bp T R E:=bq T R E = true
abbrev Lo R T k:=hL true R T k
abbrev Cf R T E (t:Tabs) q p n ct :=
  eX true R T E t q q (2 ^ n - 1) p n (2 ^ n) (aX n p) (2 ^ (p * n) - 1)
    (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) ct (Index.leaf [])
def ai (z:List ac):Index (Nat × List (Nat × Nat × Nat)) → Index bU
  | .nil => .nil
  | .node (.inl xs) _ _=>Index.leaf (xs.map (aG true z))
  | .node (.inr k) l r=>Index.branch k (ai z l) (ai z r)
abbrev IC := @Index.branch (Nat × List (Nat × Nat × Nat))
abbrev BC := @Index.leaf (Nat × List (Nat × Nat × Nat))
theorem O (z b):Index.flatten (ai z b) = (Index.flatten b).map (aG true z):=by
  induction b with
  | nil=>rfl
  | node tag l r hl hr =>
    cases tag with
    | inl xs=>rfl
    | inr k=>simp only [ai,Index.branch,Index.flatten,hl,hr,List.map_append]
def Wd:Index Nat:=WX 91 18446744073709551616 32 [0x8888aaaa8888aaaa888888888888888888880000888800007777000077770000727272727272727270707070707070705555000055dd00cc5555000055550000550055005500550050f050f050f050f0505050505050505050005000500050004444cccc4444cccc444444444444444433330000333300003232fafa3232fafa30303030303030302a2a2a2a2a2a2a2a2222aaaa2222aaaa22222222222222220f0f00000f0f00000f000f000f000f000c0ccccc0c0ccccc0c0c0c0c0c0c0c0c0c0c00000c0c00000aaa0aaa0aaa0aaa0a0aaaaa0a0aaaaa0a0a0a0a0a0a0a0a0808cccc0808cccc00f000f000f000f000000000cccccccc0000000000cc00cc,0xf000f000f000f000eeeeeeeeeeeeeeeeeeeecccceeeecccceeeeaaaaeeeeaaaaeaeaeaeaeaeaeaeae0e0e0e0e0e0e0e0dddd0000dddd0000dcdcdcdcdcdcdcdcd0d0d0d0d0d0d0d0ccccccccccccccccccccccccccc0cc00cccccccccc00cc00cccc0000cccc0000cc40cc40cc40cc40cc00cc00cc00cc00c8c8c8c8c8c8c8c8c4c4c4c4c4c4c4c4c444c444c444c444c0c0c0c0c0c0c0c0babababababababab0b0b0b0b0b0b0b0af00af00af00af00aaaaaaaaaaaaaaaaaaaa0000aaaa0000aa88aa88aa88aa88aa00aa00aa00aa00a2a2a2a2a2a2a2a2a0f0a0f0a0f0a0f0a0a0a0a0a0a0a0a0a000a000a000a0008c8c8c8c8c8c8c8c8a8a8a8a8a8a8a8a,0xfffffffffff3ff00ffffffffff77ff00ffffffffff00ff00fffffffff3f30000ffffffff77770000ffffffff00000000ffff0000ffff0000fff0fff0fff0fff0ffccffccffccffccff50ff50ff50ff50ff00ff00ff00ff00fcfcfcfcfcfcfcfcfcfcf0f0fcfcf0f0fcfc0000fcfc0000fafafafafafafafafafafafafa32fa32faaafaaafaaafaaaf8f88888f8f88888f5f50000f5fd00ccf5f50000f5f50000f3f30000f3ff00ccf3f30000f3f30000f2f2fafaf2f2fafaf2f2f2f2f2f2f2f2f2f22222f2f22222f0f0f0f0f0f0f0f0f0f00000f0f00000]
def gt:=0xacacacacacacacac
def iA:List Nat:=[0,1,2]
def ok:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem fM:Bp gt iA ok:=by decide +kernel
def ne:List ac:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jZ:D iA gt ne :=
  aZ
def oj:=(BC [])
def qr:=ai ne oj
def ol:Tabs:=((Index.flatten oj).map (aG true ne),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem om:aA true iA gt ol :=
  ap (al jZ (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nf:Cf iA gt ok ol 0 4 4 qr:=ab fM om (O _ _) (by decide +kernel)
def oo:=F Wd 91 ((U 128 73 [0x105b29]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem h9:Lo iA gt 3:=by
  have f2:=S nf (nx:=B []) (nl:=0) (Z gt 1) rfl rfl
  have q2:L gt 2 oo:=(f2 oo (U 2 512 []) (by decide +kernel))
  exact af fM q2 (by decide +kernel)
def gu:=0xacecacecacecacec
def i0:List Nat:=[0,1,2,3]
def oL:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
theorem iZ:Bp gu i0 oL:=by decide +kernel
def nu:List ac:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem j7:D i0 gu nu :=
  aZ
def oK:=(BC [])
def qv:=ai nu oK
def oM:Tabs:=((Index.flatten oK).map (aG true nu),[],[],[2,3,5,6,7,10,11,13,15],[0,1,4,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oN:aA true i0 gu oM :=
  ap (al j7 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nw:Cf i0 gu oL oM 0 9 7 qv:=ab iZ oN (O _ _) (by decide +kernel)
def oO:=F Wd 91 ((U 128 73 [0xa105b29]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nt:Lo i0 gu 4:=by
  have f3:=S nw (nx:=B []) (nl:=0) (Z gu 2) rfl rfl
  have q3:L gu 3 oO:=(f3 oO (U 2 512 []) (by decide +kernel))
  exact af iZ q3 (by decide +kernel)
def fV:=0xaaaeccccaaaecccc
def ia:List Nat:=[0,1,2,3,4]
def pk:List (Nat × Nat × Nat):=[(0,16,17),(1,0,2),(2,18,22),(3,18,26),(4,1,17)]
theorem nI:Bp fV ia pk:=by decide +kernel
def po:List ac:=[(0xf0f0f0f,4,[0,1,4,3],false)]
def nJ:List ac:=po
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kj:D ia fV nJ :=
  (show D ia fV po from ah (ag (m:=0x68042) iZ nt (by decide +kernel)) (aZ))
def pj:=(BC (JC 16 1 0x0))
def qD:=ai nJ pj
def pl:Tabs:=((Index.flatten pj).map (aG true nJ),[],[],[2,3,6,7,10,11,14,15,17,18,19,21,23,25,27,29,31],[0,1,4,5,8,9,12,13,16,20,22,24,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pm:aA true ia fV pl :=
  ap (al kj (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nK:Cf ia fV pk pl 1 17 15 qD:=ab nI pm (O _ _) (by decide +kernel)
def pn:=F Wd 91 ((U 128 73 [0x54a105b29]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qC:Lo ia fV 5:=by
  have f4:=S nK (nx:=B []) (nl:=0) (Z fV 3) rfl rfl
  have q4:L fV 4 pn:=(f4 pn (U 2 512 [0x0]) (by decide +kernel))
  exact af nI q4 (by decide +kernel)
def gx:=0x2e2e2e2e2e2e2e2e
def jI:List Nat:=[0,1,2]
def pF:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6)]
theorem fW:Bp gx jI pF:=by decide +kernel
def nO:List ac:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem km:D jI gx nO :=
  aZ
def pE:=(BC [])
def qF:=ai nO pE
def pG:Tabs:=((Index.flatten pE).map (aG true nO),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pH:aA true jI gx pG :=
  ap (al km (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nP:Cf jI gx pF pG 0 4 4 qF:=ab fW pH (O _ _) (by decide +kernel)
def pI:=F Wd 91 ((U 128 73 [0x105b29]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ib:Lo jI gx 3:=by
  have f2:=S nP (nx:=B []) (nl:=0) (Z gx 1) rfl rfl
  have q2:L gx 2 pI:=(f2 pI (U 2 512 []) (by decide +kernel))
  exact af fW q2 (by decide +kernel)
def fX:=0x3aa03aa03aa03aa
def ic:List Nat:=[0,1,2,3]
def pK:List (Nat × Nat × Nat):=[(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
theorem jJ:Bp fX ic pK:=by decide +kernel
def pO:List ac:=[(0x3333,3,[0,3,2],false)]
def nS:List ac:=pO
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kn:D ic fX nS :=
  (show D ic fX pO from ah (ag (m:=0x4602) fW ib (by decide +kernel)) (aZ))
def pJ:=(BC (JC 16 1 0x0))
def qG:=ai nS pJ
def pL:Tabs:=((Index.flatten pJ).map (aG true nS),[],[],[1,3,5,7,8,9],[0,2,4,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pM:aA true ic fX pL :=
  ap (al kn (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nU:Cf ic fX pK pL 1 6 10 qG:=ab jJ pM (O _ _) (by decide +kernel)
def pN:=F Wd 91 ((U 128 73 [0xa105b29]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nQ:Lo ic fX 4:=by
  have f3:=S nU (nx:=B []) (nl:=0) (Z fX 2) rfl rfl
  have q3:L fX 3 pN:=(f3 pN (U 2 512 [0x0]) (by decide +kernel))
  exact af jJ q3 (by decide +kernel)
def fs:=0x1a1a1a1a1a1a1a1a
def jK:List Nat:=[0,1,2]
def pQ:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,0,4)]
theorem ie:Bp fs jK pQ:=by decide +kernel
def nV:List ac:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kp:D jK fs nV :=
  aZ
def pP:=(BC [])
def qH:=ai nV pP
def pR:Tabs:=((Index.flatten pP).map (aG true nV),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pS:aA true jK fs pR :=
  ap (al kp (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gy:Cf jK fs pQ pR 0 3 5 qH:=ab ie pS (O _ _) (by decide +kernel)
def qS:bL:=K 23 0x7c9868 128 585 [0x76d96ab243f5c1b771f29]
def kq:=F Wd 91 ((U 128 73 [0x41776d5a9]).take 5)
def qI:=(B kq)
def ks:=F Wd 91 (Y qS 107 128 [0xa54dcc9bc8b])
def qJ:=(B ks)
def pT:=F Wd 91 ((U 128 73 [0x105b29]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ko:Lo jK fs 4:=by
  have f1:=S gy (nx:=B []) (nl:=0) (Z fs 0) rfl rfl
  have q1:L fs 1 kq:=(f1 kq (U 2 512 []) (by decide +kernel))
  have e1:2 = kq.length:=by decide +kernel
  have f2:=S gy (nx:=qI) q1 e1 rfl
  have q2:L fs 2 ks:=(f2 ks (U 2 512 [0x2]) (by decide +kernel))
  have e2:4 = ks.length:=by decide +kernel
  have f3:=S gy (nx:=qJ) q2 e2 rfl
  have q3:L fs 3 pT:=(f3 pT (U 4 256 [0x27]) (by decide +kernel))
  exact af ie q3 (by decide +kernel)
def fY:=0x1aa01aa01aa01aa
def ig:List Nat:=[0,1,2,3]
def pV:List (Nat × Nat × Nat):=[(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
theorem kt:Bp fY ig pV:=by decide +kernel
def p5:List ac:=[(0x3333,4,[0,2,3],false)]
def nW:List ac:=p5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ku:D ig fY nW :=
  (show D ig fY p5 from ah (ag (m:=0x6402) ie ko (by decide +kernel)) (aZ))
def pU:=(BC (JC 16 5 0x4714412312110))
def qK:=ai nW pU
def pY:Tabs:=((Index.flatten pU).map (aG true nW),[],[],[1,3,5,7,8],[0,2,4,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pZ:aA true ig fY pY :=
  ap (al ku (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nX:Cf ig fY pV pY 5 5 11 qK:=ab kt pZ (O _ _) (by decide +kernel)
def p4:=F Wd 91 ((U 128 73 [0xa105b29]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pX:Lo ig fY 5:=by
  have f4:=S nX (nx:=B []) (nl:=0) (Z fY 3) rfl rfl
  have q4:L fY 4 p4:=(f4 p4 (U 8 170 [0x4600000440]) (by decide +kernel))
  exact af kt q4 (by decide +kernel)
def ft:=0x6e6e6e6e6e6e6e6e
def jL:List Nat:=[0,1,2]
def p7:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,3,7)]
theorem dY:Bp ft jL p7:=by decide +kernel
def nY:List ac:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kv:D jL ft nY :=
  aZ
def p6:=(BC [])
def qL:=ai nY p6
def p8:Tabs:=((Index.flatten p6).map (aG true nY),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem p9:aA true jL ft p8 :=
  ap (al kv (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gz:Cf jL ft p7 p8 0 5 3 qL:=ab dY p9 (O _ _) (by decide +kernel)
def qT:bL:=K 15 0x7914 128 585 [0x82951846ca75db]
def kx:=F Wd 91 ((U 64 85 [0xda5]).take 2)
def qM:=(B kx)
def ky:=F Wd 91 (Y qT 107 128 [0xb5863])
def qN:=(B ky)
def qa:=F Wd 91 ((U 128 73 [0x105b29]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem en:Lo jL ft 4:=by
  have f1:=S gz (nx:=B []) (nl:=0) (Z ft 0) rfl rfl
  have q1:L ft 1 kx:=(f1 kx (U 2 512 []) (by decide +kernel))
  have e1:1 = kx.length:=by decide +kernel
  have f2:=S gz (nx:=qM) q1 e1 rfl
  have q2:L ft 2 ky:=(f2 ky (U 2 512 [0x1]) (by decide +kernel))
  have e2:2 = ky.length:=by decide +kernel
  have f3:=S gz (nx:=qN) q2 e2 rfl
  have q3:L ft 3 qa:=(f3 qa (U 4 256 [0xb1]) (by decide +kernel))
  exact af dY q3 (by decide +kernel)
def fZ:=0x7aa07aa07aa07aa
def ii:List Nat:=[0,1,2,3]
def qc:List (Nat × Nat × Nat):=[(0,0,1),(1,9,11),(2,8,12),(3,0,8)]
theorem jM:Bp fZ ii qc:=by decide +kernel
def qg:List ac:=[(0x3333,3,[0,3,2],false),(0xf0f,4,[0,3,1],false)]
def n5:List ac:=qg
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kA:D ii fZ n5 :=
  (show D ii fZ qg from ah (ag (m:=0x4602) fW ib (by decide +kernel)) (ah (ag (m:=0x4062) dY en (by decide +kernel)) (aZ)))
def qb:=(BC (JC 16 4 0x46984290))
def qO:=ai n5 qb
def qd:Tabs:=((Index.flatten qb).map (aG true n5),[],[],[1,3,5,7,8,9,10],[0,2,4,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qe:aA true ii fZ qd :=
  ap (al kA (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6:Cf ii fZ qc qd 4 7 9 qO:=ab jM qe (O _ _) (by decide +kernel)
def qf:=F Wd 91 ((U 128 73 [0xa105b29]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nZ:Lo ii fZ 5:=by
  have f4:=S n6 (nx:=B []) (nl:=0) (Z fZ 3) rfl rfl
  have q4:L fZ 4 qf:=(f4 qf (U 4 256 [0xac24]) (by decide +kernel))
  exact af jM q4 (by decide +kernel)
def f0:=0x7aaaa0007aaaa
def ij:List Nat:=[0,1,2,3,4]
def qi:List (Nat × Nat × Nat):=[(0,0,1),(1,17,19),(2,16,20),(3,16,24),(4,0,16)]
theorem n7:Bp f0 ij qi:=by decide +kernel
def qm:List ac:=[(0x33333333,4,[0,2,3,4],false),(0xf0f0f0f,5,[0,1,3,4],false)]
def n8:List ac:=qm
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kB:D ij f0 n8 :=
  (show D ij f0 qm from ah (ag (m:=0x86402) jJ nQ (by decide +kernel)) (ah (ag (m:=0x86042) jM nZ (by decide +kernel)) (aZ)))
def qh:=(BC (JC 16 7 0x6b968967945982290))
def qQ:=ai n8 qh
def qj:Tabs:=((Index.flatten qh).map (aG true n8),[],[],[1,3,5,7,9,11,13,15,16,17,18],[0,2,4,6,8,10,12,14,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qk:aA true ij f0 qj :=
  ap (al kB (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9:Cf ij f0 qi qj 7 11 21 qQ:=ab n7 qk (O _ _) (by decide +kernel)
def ql:=F Wd 91 ((U 128 73 [0x54a105b29]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qP:Lo ij f0 6:=by
  have f5:=S n9 (nx:=B []) (nl:=0) (Z f0 4) rfl rfl
  have q5:L f0 5 ql:=(f5 ql (U 8 170 [0x6a92492803088]) (by decide +kernel))
  exact af n7 q5 (by decide +kernel)
def dB:=0xaafcaafcaafcaafc
def ex:List Nat:=[0,1,2,3]
def kS:List (Nat × Nat × Nat):=[(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem gN:Bp dB ex kS:=by decide +kernel
def kW:List ac:=[(0x3333,3,[0,2,3],false)]
def iB:List ac:=kW
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iC:D ex dB iB :=
  (show D ex dB kW from ah (ag (m:=0x6402) fM h9 (by decide +kernel)) (aZ))
def kR:=(BC (JC 16 1 0x0))
def oq:=ai iB kR
def kU:Tabs:=((Index.flatten kR).map (aG true iB),[],[],[2,3,4,5,6,7,9,11,13,15],[0,1,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ng:aA true ex dB kU :=
  ap (al iC (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem j0:Cf ex dB kS kU 1 10 6 oq:=ab gN ng (O _ _) (by decide +kernel)
def kV:=F Wd 91 ((U 128 73 [0xa105b29]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kT:Lo ex dB 4:=by
  have f3:=S j0 (nx:=B []) (nl:=0) (Z dB 2) rfl rfl
  have q3:L dB 3 kV:=(f3 kV (U 2 512 [0x0]) (by decide +kernel))
  exact af gN q3 (by decide +kernel)
def dC:=0xa8c8a8c8a8c8a8c8
def ey:List Nat:=[0,1,2,3]
def kY:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,5,13)]
theorem gO:Bp dC ey kY:=by decide +kernel
def k4:List ac:=[(0xf0f0,3,[0,1,3],false)]
def iD:List ac:=k4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iE:D ey dC iD :=
  (show D ey dC k4 from ah (ag (m:=0x6142) fM h9 (by decide +kernel)) (aZ))
def kX:=(BC (JC 16 1 0x0))
def os:=ai iD kX
def k0:Tabs:=((Index.flatten kX).map (aG true iD),[],[],[3,6,7,11,13,15],[0,1,2,4,5,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nh:aA true ey dC k0 :=
  ap (al iE (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem j1:Cf ey dC kY k0 1 6 10 os:=ab gO nh (O _ _) (by decide +kernel)
def k3:=F Wd 91 ((U 128 73 [0xa105b29]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kZ:Lo ey dC 5:=by
  have f4:=S j1 (nx:=B []) (nl:=0) (Z dC 3) rfl rfl
  have q4:L dC 4 k3:=(f4 k3 (U 2 512 [0x0]) (by decide +kernel))
  exact af gO q4 (by decide +kernel)
def dD:=0xaaa8eee0aaa8eee0
def ez:List Nat:=[0,1,2,3,4]
def k6:List (Nat × Nat × Nat):=[(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,3,19)]
theorem iF:Bp dD ez k6:=by decide +kernel
def k9:List ac:=[(0xcccccccc,4,[0,2,3,4],false),(0xf0f0f0f,5,[0,3,1,4],false)]
def iG:List ac:=k9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iH:D ez dD iG :=
  (show D ez dD k9 from ah (ag (m:=0x86412) gN kT (by decide +kernel)) (ah (ag (m:=0x84062) gO kZ (by decide +kernel)) (aZ)))
def k5:=(BC (JC 16 2 0x80))
def ou:=ai iG k5
def k7:Tabs:=((Index.flatten k5).map (aG true iG),[],[],[5,6,7,9,10,11,13,14,15,19,21,23,25,27,29,31],[0,1,2,3,4,8,12,16,17,18,20,22,24,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ni:aA true ez dD k7 :=
  ap (al iH (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem j2:Cf ez dD k6 k7 2 16 16 ou:=ab iF ni (O _ _) (by decide +kernel)
def k8:=F Wd 91 ((U 128 73 [0x54a105b29]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ot:Lo ez dD 6:=by
  have f5:=S j2 (nx:=B []) (nl:=0) (Z dD 4) rfl rfl
  have q5:L dD 5 k8:=(f5 k8 (U 2 512 [0x7c]) (by decide +kernel))
  exact af iF q5 (by decide +kernel)
def dE:=0x1ff01ff01ff01ff0
def eA:List Nat:=[0,1,2,3]
def lc:List (Nat × Nat × Nat):=[(0,12,13),(1,12,14),(2,0,4),(3,0,8)]
theorem gP:Bp dE eA lc:=by decide +kernel
def lh:List ac:=[(0x5555,4,[2,3,1],false)]
def iI:List ac:=lh
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iJ:D eA dE iI :=
  (show D eA dE lh from ah (ag (m:=0x4260) dY en (by decide +kernel)) (aZ))
def lb:=(BC (JC 16 5 0x4614414214010))
def ov:=ai iI lb
def lf:Tabs:=((Index.flatten lb).map (aG true iI),[],[],[4,5,6,7,8,9,10,11,12],[0,1,2,3,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nj:aA true eA dE lf :=
  ap (al iJ (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem j3:Cf eA dE lc lf 5 9 7 ov:=ab gP nj (O _ _) (by decide +kernel)
def lg:=F Wd 91 ((U 128 73 [0xa105b29]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ld:Lo eA dE 5:=by
  have f4:=S j3 (nx:=B []) (nl:=0) (Z dE 3) rfl rfl
  have q4:L dE 4 lg:=(f4 lg (U 8 170 [0x4688000000]) (by decide +kernel))
  exact af gP q4 (by decide +kernel)
def dh:=0x2c2c2c2c2c2c2c2c
def fO:List Nat:=[0,1,2]
def lj:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem fN:Bp dh fO lj:=by decide +kernel
def iL:List ac:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iM:D fO dh iL :=
  aZ
def li:=(BC [])
def ow:=ai iL li
def lk:Tabs:=((Index.flatten li).map (aG true iL),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nm:aA true fO dh lk :=
  ap (al iM (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fh:Cf fO dh lj lk 0 3 5 ow:=ab fN nm (O _ _) (by decide +kernel)
def qt:bL:=K 21 0x1f2164 128 585 [0xa5195196e0b6d6f9d38]
def gQ:=F Wd 91 ((U 128 73 [0x41716dd36]).take 5)
def ox:=(B gQ)
def gR:=F Wd 91 (Y qt 107 128 [0x1526cf6d76c7])
def oy:=(B gR)
def ll:=F Wd 91 ((U 128 73 [0x105b29]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iK:Lo fO dh 4:=by
  have f1:=S fh (nx:=B []) (nl:=0) (Z dh 0) rfl rfl
  have q1:L dh 1 gQ:=(f1 gQ (U 2 512 []) (by decide +kernel))
  have e1:2 = gQ.length:=by decide +kernel
  have f2:=S fh (nx:=ox) q1 e1 rfl
  have q2:L dh 2 gR:=(f2 gR (U 2 512 [0x1]) (by decide +kernel))
  have e2:4 = gR.length:=by decide +kernel
  have f3:=S fh (nx:=oy) q2 e2 rfl
  have q3:L dh 3 ll:=(f3 ll (U 4 256 [0x63]) (by decide +kernel))
  exact af fN q3 (by decide +kernel)
def dF:=0x2cec2cec2cec2cec
def eB:List Nat:=[0,1,2,3]
def ln:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
theorem fP:Bp dF eB ln:=by decide +kernel
def lr:List ac:=[(0xaaaa,4,[1,2,3],false),(0xf0f0,3,[0,1,3],false)]
def iO:List ac:=lr
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iP:D eB dF iO :=
  (show D eB dF lr from ah (ag (m:=0x6421) dY en (by decide +kernel)) (ah (ag (m:=0x6142) fW ib (by decide +kernel)) (aZ)))
def lm:=(BC (JC 16 4 0x42140180))
def oz:=ai iO lm
def lp:Tabs:=((Index.flatten lm).map (aG true iO),[],[],[2,3,5,6,7,10,11,13],[0,1,4,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nn:aA true eB dF lp :=
  ap (al iP (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem j4:Cf eB dF ln lp 4 8 8 oz:=ab fP nn (O _ _) (by decide +kernel)
def lq:=F Wd 91 ((U 128 73 [0xa105b29]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iN:Lo eB dF 5:=by
  have f4:=S j4 (nx:=B []) (nl:=0) (Z dF 3) rfl rfl
  have q4:L dF 4 lq:=(f4 lq (U 4 256 [0x5e50]) (by decide +kernel))
  exact af fP q4 (by decide +kernel)
def dG:=0x3aaff0003aaff00
def eC:List Nat:=[0,1,2,3,4]
def lu:List (Nat × Nat × Nat):=[(0,16,17),(1,24,26),(2,24,28),(3,0,8),(4,1,17)]
theorem iQ:Bp dG eC lu:=by decide +kernel
def lx:List ac:=[(0x33333333,5,[0,3,4,2],false),(0xffff0000,4,[0,1,2,3],false)]
def iR:List ac:=lx
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iS:D eC dG iR :=
  (show D eC dG lx from ah (ag (m:=0x64802) fP iN (by decide +kernel)) (ah (ag (m:=0x18642) jJ nQ (by decide +kernel)) (aZ)))
def ls:=(BC (JC 16 6 0x66164108221211))
def oB:=ai iR ls
def lv:Tabs:=((Index.flatten ls).map (aG true iR),[],[],[8,9,10,11,12,13,14,15,17,19,21,23,24,25],[0,1,2,3,4,5,6,7,16,18,20,22,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem np:aA true eC dG lv :=
  ap (al iS (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem j5:Cf eC dG lu lv 6 14 18 oB:=ab iQ np (O _ _) (by decide +kernel)
def lw:=F Wd 91 ((U 128 73 [0x54a105b29]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oA:Lo eC dG 6:=by
  have f5:=S j5 (nx:=B []) (nl:=0) (Z dG 4) rfl rfl
  have q5:L dG 5 lw:=(f5 lw (U 8 170 [0x25624db6db488]) (by decide +kernel))
  exact af iQ q5 (by decide +kernel)
def dH:=0x1aba1aba1aba1aba
def eD:List Nat:=[0,1,2,3]
def lz:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,0,4),(3,5,13)]
theorem gS:Bp dH eD lz:=by decide +kernel
def lD:List ac:=[(0x3333,4,[0,2,3],false),(0xf0f0,3,[3,1,0],true)]
def iT:List ac:=lD
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iU:D eD dH iT :=
  (show D eD dH lD from ah (ag (m:=0x6402) dY en (by decide +kernel)) (ah (ag (m:=0x2146) fM h9 (by decide +kernel)) (aZ)))
def ly:=(BC (JC 16 4 0x84214010))
def oC:=ai iT ly
def lB:Tabs:=((Index.flatten ly).map (aG true iT),[],[],[1,3,4,5,7,9,11,12],[0,2,6,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nq:aA true eD dH lB :=
  ap (al iU (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem j6:Cf eD dH lz lB 4 8 8 oC:=ab gS nq (O _ _) (by decide +kernel)
def lC:=F Wd 91 ((U 128 73 [0xa105b29]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lA:Lo eD dH 5:=by
  have f4:=S j6 (nx:=B []) (nl:=0) (Z dH 3) rfl rfl
  have q4:L dH 4 lC:=(f4 lC (U 4 256 [0xff90]) (by decide +kernel))
  exact af gS q4 (by decide +kernel)
def di:=0x7e7e7e7e7e7e7e7e
def fQ:List Nat:=[0,1,2]
def lF:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem gT:Bp di fQ lF:=by decide +kernel
def iV:List ac:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iW:D fQ di iV :=
  aZ
def lE:=(BC [])
def oD:=ai iV lE
def lH:Tabs:=((Index.flatten lE).map (aG true iV),[],[[],[1],[0],[0,1],[1,0,1],[1,0]],[1,2,3,4,5,6],[0,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nr:aA true fQ di lH :=
  ap (al iW (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fi:Cf fQ di lF lH 0 6 2 oD:=ab gT nr (O _ _) (by decide +kernel)
def oE:bL:=K 19 0x764c4 128 585 [0x14eb868023e3d6e0b6]
def gU:=F Wd 91 (Y oE 107 128 [0xace6266d5])
def oF:=(B gU)
def gV:=F Wd 91 (Y oE 107 128 [0x1b4e63a98e3])
def oG:=(B gV)
def lI:=F Wd 91 ((U 128 73 [0x105b29]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lG:Lo fQ di 5:=by
  have f2:=S fi (nx:=B []) (nl:=0) (Z di 1) rfl rfl
  have q2:L di 2 gU:=(f2 gU (U 2 512 []) (by decide +kernel))
  have e2:3 = gU.length:=by decide +kernel
  have f3:=S fi (nx:=oF) q2 e2 rfl
  have q3:L di 3 gV:=(f3 gV (U 16 128 [0xa5]) (by decide +kernel))
  have e3:3 = gV.length:=by decide +kernel
  have f4:=S fi (nx:=oG) q3 e3 rfl
  have q4:L di 4 lI:=(f4 lI (U 16 128 [0xf6bac0549321]) (by decide +kernel))
  exact af gT q4 (by decide +kernel)
def dj:=0x3e3e3e3e3e3e3e3e
def fR:List Nat:=[0,1,2]
def lK:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem eE:Bp dj fR lK:=by decide +kernel
def iX:List ac:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iY:D fR dj iX :=
  aZ
def lJ:=(BC [])
def oH:=ai iX lJ
def lL:Tabs:=((Index.flatten lJ).map (aG true iX),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ns:aA true fR dj lL :=
  ap (al iY (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fj:Cf fR dj lK lL 0 5 3 oH:=ab eE ns (O _ _) (by decide +kernel)
def qu:bL:=K 15 0x7914 128 585 [0x86f94846d075db]
def gX:=F Wd 91 ((U 128 73 [0x21b6]).take 2)
def oI:=(B gX)
def gY:=F Wd 91 (Y qu 107 128 [0xce893])
def oJ:=(B gY)
def lM:=F Wd 91 ((U 128 73 [0x105b29]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gW:Lo fR dj 4:=by
  have f1:=S fj (nx:=B []) (nl:=0) (Z dj 0) rfl rfl
  have q1:L dj 1 gX:=(f1 gX (U 2 512 []) (by decide +kernel))
  have e1:1 = gX.length:=by decide +kernel
  have f2:=S fj (nx:=oI) q1 e1 rfl
  have q2:L dj 2 gY:=(f2 gY (U 2 512 [0x1]) (by decide +kernel))
  have e2:2 = gY.length:=by decide +kernel
  have f3:=S fj (nx:=oJ) q2 e2 rfl
  have q3:L dj 3 lM:=(f3 lM (U 4 256 [0x39]) (by decide +kernel))
  exact af eE q3 (by decide +kernel)
def dI:=0x1ffa1ffa1ffa1ffa
def eF:List Nat:=[0,1,2,3]
def lO:List (Nat × Nat × Nat):=[(0,0,1),(1,12,14),(2,0,4),(3,0,8)]
theorem fS:Bp dI eF lO:=by decide +kernel
def lR:List ac:=[(0x5555,4,[2,3,1],false),(0x3333,5,[0,2,3],false),(0xcccc,4,[0,2,3],false)]
def i4:List ac:=lR
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem i5:D eF dI i4 :=
  (show D eF dI lR from ah (ag (m:=0x4260) dY en (by decide +kernel)) (ah (ag (m:=0x6402) gT lG (by decide +kernel)) (ah (ag (m:=0x6412) eE gW (by decide +kernel)) (aZ))))
def lN:=(BC (JC 32 7 0x23a51928a9444a200))
def oP:=ai i4 lN
def lP:Tabs:=((Index.flatten lN).map (aG true i4),[],[],[1,3,4,5,6,7,8,9,10,11,12],[0,2,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ny:aA true eF dI lP :=
  ap (al i5 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem j8:Cf eF dI lO lP 7 11 5 oP:=ab fS ny (O _ _) (by decide +kernel)
def qw:bL:=K 15 0x6e48 8 1365 [0x3ac6b8]
def lQ:=F Wd 91 ((U 128 73 [0xa105b29]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem i3:Lo eF dI 6:=by
  have f5:=S j8 (nx:=B []) (nl:=0) (Z dI 4) rfl rfl
  have q5:L dI 5 lQ:=(f5 lQ (Y qw 7 8 [0x7ada97fe7ff9c000]) (by decide +kernel))
  exact af fS q5 (by decide +kernel)
def cC:=0x6eea6eea6eea6eea
def eG:List Nat:=[0,1,2,3]
def lT:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
theorem i6:Bp cC eG lT:=by decide +kernel
def lW:List ac:=[(0xcccc,5,[0,2,3],false),(0xf0f0,4,[0,1,3],false),(0xff00,4,[0,1,2],false)]
def i7:List ac:=lW
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem i8:D eG cC i7 :=
  (show D eG cC lW from ah (ag (m:=0x6412) gT lG (by decide +kernel)) (ah (ag (m:=0x6142) dY en (by decide +kernel)) (ah (ag (m:=0x1642) dY en (by decide +kernel)) (aZ))))
def lS:=(BC (JC 32 11 0x220599094cc8624249185012811200c008))
def oR:=ai i7 lS
def lU:Tabs:=((Index.flatten lS).map (aG true i7),[],[[],[2]],[1,3,5,6,7,9,10,11,13,14],[0,2,4,8,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nz:aA true eG cC lU :=
  ap (al i8 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem d1:Cf eG cC lT lU 11 10 6 oR:=ab i6 nz (O _ _) (by decide +kernel)
def oS:bL:=K 43 0x726e4c9e498 128 585 [0x284152dadddb9465325ca92222c5035e7e8f595]
def qx:bL:=K 23 0x7646e0 16 1024 [0x163a5027984b]
def gZ:=F Wd 91 ((U 128 73 [0x5082b94db82c9495]).take 9)
def oT:=(B gZ)
def g0:=F Wd 91 (Y oS 107 128 [0x1e53377a76685bb37cdd9ae6a9d390f4cc55ae6e03766d9bb34c])
def oU:=(B g0)
def g1:=F Wd 91 (Y oS 107 128 [0x1ec86eecdc6ecd0])
def oV:=(B g1)
def lV:=F Wd 91 ((U 128 73 [0xa105b29]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oQ:Lo eG cC 7:=by
  have f3:=S d1 (nx:=B []) (nl:=0) (Z cC 2) rfl rfl
  have q3:L cC 3 gZ:=(f3 gZ (U 16 128 [0x94]) (by decide +kernel))
  have e3:2 = gZ.length:=by decide +kernel
  have f4:=S d1 (nx:=oT) q3 e3 rfl
  have q4:L cC 4 g0:=(f4 g0 (U 16 128 [0x488855b542274054702c1]) (by decide +kernel))
  have e4:11 = g0.length:=by decide +kernel
  have f5:=S d1 (nx:=oU) q4 e4 rfl
  have q5:L cC 5 g1:=(f5 g1 (Y qx 11 32 [0xb955769b3f3f3d19e2c1654904ad6ada2bc3690b45feb55e6f6ed569f3c38db4060b4dffb5]) (by decide +kernel))
  have e5:3 = g1.length:=by decide +kernel
  have f6:=S d1 (nx:=oV) q5 e5 rfl
  have q6:L cC 6 lV:=(f6 lV (U 16 128 [0x20d112211110011e22fb00c1111]) (by decide +kernel))
  exact af i6 q6 (by decide +kernel)
def cR:=0xab80ab80ab80ab8
def eH:List Nat:=[0,1,2,3]
def lY:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem fT:Bp cR eH lY:=by decide +kernel
def l3:List ac:=[(0xaaaa,4,[1,2,3],false),(0x3333,4,[0,2,3],false),(0xff,3,[0,2,1],false)]
def jc:List ac:=l3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jd:D eH cR jc :=
  (show D eH cR l3 from ah (ag (m:=0x6421) eE gW (by decide +kernel)) (ah (ag (m:=0x6402) fN iK (by decide +kernel)) (ah (ag (m:=0x462) fM h9 (by decide +kernel)) (aZ))))
def lX:=(BC (JC 32 4 0x410a010))
def oW:=ai jc lX
def lZ:Tabs:=((Index.flatten lX).map (aG true jc),[],[[]],[3,4,5,7,9,11],[0,1,2,6,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nA:aA true eH cR lZ :=
  ap (al jd (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fk:Cf eH cR lY lZ 4 6 10 oW:=ab fT nA (O _ _) (by decide +kernel)
def oX:bL:=K 21 0x1d9318 128 585 [0x1435dca69ed825349b41]
def g2:=F Wd 91 (Y oX 107 128 [0x3b83dc15])
def oY:=(B g2)
def g3:=F Wd 91 (Y oX 107 128 [0x1dc5cf88ef115])
def oZ:=(B g3)
def l0:=F Wd 91 ((U 128 73 [0xa105b29]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem i9:Lo eH cR 6:=by
  have f3:=S fk (nx:=B []) (nl:=0) (Z cR 2) rfl rfl
  have q3:L cR 3 g2:=(f3 g2 (U 2 512 []) (by decide +kernel))
  have e3:2 = g2.length:=by decide +kernel
  have f4:=S fk (nx:=oY) q3 e3 rfl
  have q4:L cR 4 g3:=(f4 g3 (U 8 170 [0x2103ac4]) (by decide +kernel))
  have e4:3 = g3.length:=by decide +kernel
  have f5:=S fk (nx:=oZ) q4 e4 rfl
  have q5:L cR 5 l0:=(f5 l0 (U 8 170 [0x4a02590492048249249]) (by decide +kernel))
  exact af fT q5 (by decide +kernel)
def dJ:=0x1ffffaa01ffffaa
def eI:List Nat:=[0,1,2,3,4]
def l5:List (Nat × Nat × Nat):=[(0,0,1),(1,24,26),(2,24,28),(3,0,8),(4,0,16)]
theorem je:Bp dJ eI l5:=by decide +kernel
def l8:List ac:=[(0x33333333,6,[0,2,3,4],false)]
def jf:List ac:=l8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jg:D eI dJ jf :=
  (show D eI dJ l8 from ah (ag (m:=0x86402) fS i3 (by decide +kernel)) (aZ))
def l4:=(IC 16 (BC (JC 16 16 0x6216116014314214114012212016716414714412312110)) (BC (JC 16 9 0x6b16a1691681661651461451631)))
def o3:=ai jf l4
def l6:Tabs:=((Index.flatten l4).map (aG true jf),[],[],[1,3,5,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24],[0,2,4,6,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nB:aA true eI dJ l6 :=
  ap (al jg (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem j9:Cf eI dJ l5 l6 25 21 11 o3:=ab je nB (O _ _) (by decide +kernel)
def qy:bL:=K 51 0x7e4c9c993c4c8 32 819 [0x317b56939460f7358b525073148310720]
def l7:=F Wd 91 ((U 128 73 [0x54a105b29]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem o0:Lo eI dJ 7:=by
  have f6:=S j9 (nx:=B []) (nl:=0) (Z dJ 5) rfl rfl
  have q6:L dJ 6 l7:=(f6 l7 (Y qy 25 32 [0xfefde7b5bbaf5a94b38f9c800003b6eb2f34e30d29f631740]) (by decide +kernel))
  exact af je q6 (by decide +kernel)
def dK:=0x788078807880788
def eJ:List Nat:=[0,1,2,3]
def mc:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
theorem jh:Bp dK eJ mc:=by decide +kernel
def mf:List ac:=[(0xaaaa,4,[1,2,3],false)]
def ji:List ac:=mf
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jj:D eJ dK ji :=
  (show D eJ dK mf from ah (ag (m:=0x6421) ie ko (by decide +kernel)) (aZ))
def l9:=(BC (JC 16 3 0x4714410))
def o5:=ai ji l9
def md:Tabs:=((Index.flatten l9).map (aG true ji),[],[],[3,7,8,9,10],[0,1,2,4,5,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nC:aA true eJ dK md :=
  ap (al jj (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kc:Cf eJ dK mc md 3 5 11 o5:=ab jh nC (O _ _) (by decide +kernel)
def me:=F Wd 91 ((U 128 73 [0xa105b29]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem o4:Lo eJ dK 5:=by
  have f4:=S kc (nx:=B []) (nl:=0) (Z dK 3) rfl rfl
  have q4:L dK 4 me:=(f4 me (U 4 256 [0x2400]) (by decide +kernel))
  exact af jh q4 (by decide +kernel)
def dL:=0x7888800078888
def eK:List Nat:=[0,1,2,3,4]
def mh:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,16,20),(3,16,24),(4,0,16)]
theorem jk:Bp dL eK mh:=by decide +kernel
def mk:List ac:=[(0xf0f0f0f,5,[0,1,3,4],false)]
def jl:List ac:=mk
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jm:D eK dL jl :=
  (show D eK dL mk from ah (ag (m:=0x86042) jh o4 (by decide +kernel)) (aZ))
def mg:=(BC (JC 16 6 0x6b16812312210201))
def o7:=ai jl mg
def mi:Tabs:=((Index.flatten mg).map (aG true jl),[],[],[3,7,11,15,16,17,18],[0,1,2,4,5,6,8,9,10,12,13,14,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nD:aA true eK dL mi :=
  ap (al jm (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kf:Cf eK dL mh mi 6 7 25 o7:=ab jk nD (O _ _) (by decide +kernel)
def mj:=F Wd 91 ((U 128 73 [0x54a105b29]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem o6:Lo eK dL 6:=by
  have f5:=S kf (nx:=B []) (nl:=0) (Z dL 4) rfl rfl
  have q5:L dL 5 mj:=(f5 mj (U 8 170 [0x2c24924b400]) (by decide +kernel))
  exact af jk q5 (by decide +kernel)
def ee:=0xe8e8e8e8e8e8e8e8
def fU:List Nat:=[0,1,2]
def mm:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,1,5)]
theorem g4:Bp ee fU mm:=by decide +kernel
def jn:List ac:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jo:D fU ee jn :=
  aZ
def ml:=(BC [])
def o8:=ai jn ml
def mo:Tabs:=((Index.flatten ml).map (aG true jn),[],[],[3,5,6,7],[0,1,2,4])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nE:aA true fU ee mo :=
  ap (al jo (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kg:Cf fU ee mm mo 0 4 4 o8:=ab g4 nE (O _ _) (by decide +kernel)
def mq:=F Wd 91 ((U 128 73 [0x105b29]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mn:Lo fU ee 4:=by
  have f3:=S kg (nx:=B []) (nl:=0) (Z ee 2) rfl rfl
  have q3:L ee 3 mq:=(f3 mq (U 2 512 []) (by decide +kernel))
  exact af g4 q3 (by decide +kernel)
def cS:=0x17aa17aa17aa17aa
def eL:List Nat:=[0,1,2,3]
def mt:List (Nat × Nat × Nat):=[(0,0,1),(1,9,11),(2,9,13),(3,0,8)]
theorem jp:Bp cS eL mt:=by decide +kernel
def mw:List ac:=[(0x3333,4,[0,3,2],false),(0xcccc,4,[0,2,3],false),(0xf0f,4,[0,3,1],false),(0xf0f0,4,[0,1,3],false),(0xff00,4,[0,1,2],true)]
def jq:List ac:=mw
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jr:D eL cS jq :=
  (show D eL cS mw from ah (ag (m:=0x4602) dY en (by decide +kernel)) (ah (ag (m:=0x6412) ie ko (by decide +kernel)) (ah (ag (m:=0x4062) dY en (by decide +kernel)) (ah (ag (m:=0x6142) ie ko (by decide +kernel)) (ah (ag (m:=0x1642) g4 mn (by decide +kernel)) (aZ))))))
def mr:=(BC (JC 64 9 0x11c9460511944458210020))
def pc:=ai jq mr
def mu:Tabs:=((Index.flatten mr).map (aG true jq),[],[[],[1]],[1,3,5,7,8,9,10,12],[0,2,4,6,11,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nF:aA true eL cS mu :=
  ap (al jr (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fm:Cf eL cS mt mu 9 8 8 pc:=ab jp nF (O _ _) (by decide +kernel)
def qA:bL:=K 19 0x72c70 128 585 [0x28416cc45262faeda9]
def qz:bL:=K 19 0x78d28 16 1024 [0x4912873650]
def g5:=F Wd 91 ((U 128 73 [0x416ca5317]).take 5)
def pd:=(B g5)
def g6:=F Wd 91 (Y qA 107 128 [0x3de45dd05774e5e89])
def pe:=(B g6)
def mv:=F Wd 91 ((U 128 73 [0xa105b29]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem o9:Lo eL cS 7:=by
  have f4:=S fm (nx:=B []) (nl:=0) (Z cS 3) rfl rfl
  have q4:L cS 4 g5:=(f4 g5 (U 2 512 [0x0]) (by decide +kernel))
  have e4:1 = g5.length:=by decide +kernel
  have f5:=S fm (nx:=pd) q4 e4 rfl
  have q5:L cS 5 g6:=(f5 g6 (Y qz 9 16 [0x8066db00c6216db097097dffd732c012e97dffd732c000b5a95a2d6a5ffff]) (by decide +kernel))
  have e5:4 = g6.length:=by decide +kernel
  have f6:=S fm (nx:=pe) q5 e5 rfl
  have q6:L cS 6 mv:=(f6 mv (U 32 102 [0x49000809a300181104615000b1108208c61]) (by decide +kernel))
  exact af jp q6 (by decide +kernel)
def dM:=0xeee8eee8eee8eee8
def eM:List Nat:=[0,1,2,3]
def my:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem js:Bp dM eM my:=by decide +kernel
def mC:List ac:=[(0xf0f,4,[0,1,3],false)]
def jt:List ac:=mC
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ju:D eM dM jt :=
  (show D eM dM mC from ah (ag (m:=0x6042) g4 mn (by decide +kernel)) (aZ))
def mx:=(BC (JC 16 1 0x0))
def pg:=ai jt mx
def mA:Tabs:=((Index.flatten mx).map (aG true jt),[],[],[3,5,6,7,9,10,11,13,14,15],[0,1,2,4,8,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nG:aA true eM dM mA :=
  ap (al ju (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kh:Cf eM dM my mA 1 10 6 pg:=ab js nG (O _ _) (by decide +kernel)
def mB:=F Wd 91 ((U 128 73 [0xa105b29]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pf:Lo eM dM 5:=by
  have f4:=S kh (nx:=B []) (nl:=0) (Z dM 3) rfl rfl
  have q4:L dM 4 mB:=(f4 mB (U 2 512 [0x0]) (by decide +kernel))
  exact af js q4 (by decide +kernel)
def dN:=0x11ff0f0011ff0f0
def eN:List Nat:=[0,1,2,3,4]
def mE:List (Nat × Nat × Nat):=[(0,20,21),(1,20,22),(2,0,4),(3,17,25),(4,0,16)]
theorem jv:Bp dN eN mE:=by decide +kernel
def mH:List ac:=[(0x55555555,7,[2,1,3,4],false),(0xff00ff,5,[0,1,2,4],false),(0xff00ff00,5,[2,0,1,4],false),(0xffff0000,5,[2,3,0,1],true)]
def jw:List ac:=mH
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jx:D eN dN jw :=
  (show D eN dN mH from ah (ag (m:=0x86240) jp o9 (by decide +kernel)) (ah (ag (m:=0x80642) gP ld (by decide +kernel)) (ah (ag (m:=0x81264) kt pX (by decide +kernel)) (ah (ag (m:=0x14286) js pf (by decide +kernel)) (aZ)))))
def mD:=(BC (JC 32 14 0x1ac2d01630b0059c2c81411048c2421200c018))
def pi:=ai jw mD
def mF:Tabs:=((Index.flatten mD).map (aG true jw),[],[],[4,5,6,7,12,13,14,15,16,17,18,19,20,24],[0,1,2,3,8,9,10,11,21,22,23,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nH:aA true eN dN mF :=
  ap (al jx (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ki:Cf eN dN mE mF 14 14 18 pi:=ab jv nH (O _ _) (by decide +kernel)
def qB:bL:=K 29 0x1a6c9c98 16 1024 [0x10728edcba65439]
def mG:=F Wd 91 ((U 128 73 [0x54a105b29]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ph:Lo eN dN 8:=by
  have f7:=S ki (nx:=B []) (nl:=0) (Z dN 6) rfl rfl
  have q7:L dN 7 mG:=(f7 mG (Y qB 14 16 [0x65ad11e5ac3b100b75a3b1a1308fb7cec7ffffff]) (by decide +kernel))
  exact af jv q7 (by decide +kernel)
def dO:=0x1afa1afa1afa1afa
def eO:List Nat:=[0,1,2,3]
def mJ:List (Nat × Nat × Nat):=[(0,0,1),(1,12,14),(2,0,4),(3,5,13)]
theorem jy:Bp dO eO mJ:=by decide +kernel
def mM:List ac:=[(0x3333,4,[0,2,3],false),(0xcccc,3,[0,2,3],false)]
def jz:List ac:=mM
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jA:D eO dO jz :=
  (show D eO dO mM from ah (ag (m:=0x6402) dY en (by decide +kernel)) (ah (ag (m:=0x6412) fW ib (by decide +kernel)) (aZ)))
def mI:=(BC (JC 16 4 0x46144108))
def pt:=ai jz mI
def mK:Tabs:=((Index.flatten mI).map (aG true jz),[],[],[1,3,4,5,6,7,9,11,12],[0,2,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nL:aA true eO dO mK :=
  ap (al jA (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kk:Cf eO dO mJ mK 4 9 7 pt:=ab jy nL (O _ _) (by decide +kernel)
def mL:=F Wd 91 ((U 128 73 [0xa105b29]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pq:Lo eO dO 5:=by
  have f4:=S kk (nx:=B []) (nl:=0) (Z dO 3) rfl rfl
  have q4:L dO 4 mL:=(f4 mL (U 4 256 [0xe114]) (by decide +kernel))
  exact af jy q4 (by decide +kernel)
def dP:=0x1aaffaa01aaffaa
def eP:List Nat:=[0,1,2,3,4]
def mO:List (Nat × Nat × Nat):=[(0,0,1),(1,24,26),(2,24,28),(3,0,8),(4,9,25)]
theorem jB:Bp dP eP mO:=by decide +kernel
def mR:List ac:=[(0x33333333,5,[0,2,3,4],false),(0xc0c0c0c,3,[0,3,4],false),(0x30303030,3,[0,3,4],false)]
def jC:List ac:=mR
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jD:D eP dP jC :=
  (show D eP dP mR from ah (ag (m:=0x86402) jy pq (by decide +kernel)) (ah (ag (m:=0x64012) fW ib (by decide +kernel)) (ah (ag (m:=0x64102) fW ib (by decide +kernel)) (aZ))))
def mN:=(BC (JC 32 5 0xd416808208))
def pv:=ai jC mN
def mP:Tabs:=((Index.flatten mN).map (aG true jC),[],[],[1,3,5,7,8,9,10,11,12,13,14,15,17,19,21,23,24],[0,2,4,6,16,18,20,22,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nM:aA true eP dP mP :=
  ap (al jD (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kl:Cf eP dP mO mP 5 17 15 pv:=ab jB nM (O _ _) (by decide +kernel)
def qE:bL:=K 11 0x6c8 8 1365 [0xd8d0]
def mQ:=F Wd 91 ((U 128 73 [0x54a105b29]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pu:Lo eP dP 6:=by
  have f5:=S kl (nx:=B []) (nl:=0) (Z dP 4) rfl rfl
  have q5:L dP 5 mQ:=(f5 mQ (Y qE 5 8 [0x56766c11e]) (by decide +kernel))
  exact af jB q5 (by decide +kernel)
def bv:=0x76760404767e04cc
def cT:List Nat:=[0,1,2,3,4,5]
def mT:List (Nat × Nat × Nat):=[(0,10,11),(1,0,2),(2,10,14),(3,3,11),(4,1,17),(5,3,35)]
theorem jE:Bp bv cT mT:=by decide +kernel
def mY:List ac:=[(0x5555555555555555,5,[4,1,3,5,2],false),(0xaaaaaaaaaaaaaaaa,6,[4,2,3,5,1],false),(0xcccccccccccccccc,6,[0,2,3,5,4],true),(0xf0f0f0f0f0f0f0f,6,[4,3,5,1,0],false),(0xff00ff00,6,[4,2,1,0],false),(0xffff0000ffff0000,7,[2,3,5,0,1],false),(0xff00ff00000000,6,[4,2,1,0],false),(0x9999999999999999,6,[2,4,3,5,0],false)]
def mZ:List ac:=[(0xa0a0a0a0a0a0a0a,4,[4,3,5,1],false),(0xa0a0a0a0a0a0a0a0,5,[4,3,5,1],false),(0x55005500550055,4,[4,1,2,5],false),(0xaa00aa00aa00aa,5,[4,2,5,1],false),(0x55005500,3,[4,1,2],false),(0xaaaa5555aaaa5555,8,[3,5,0,2,1],false),(0x55555555,4,[4,1,2,3],false),(0xaaaaaaaa,5,[4,2,3,1],false)]
def m5:List ac:=[(0x55005500000000,3,[4,1,2],false),(0xc0c0c0c0c0c0c0c0,4,[0,3,5,4],true),(0xcccccccc,5,[0,3,2,4],true),(0xf000f000f000f,5,[4,1,0,5],false),(0xf000f000f000f0,5,[4,5,1,0],false),(0xf000f00,4,[4,1,0],false),(0xf0f00f0ff0f00f0f,6,[2,3,5,1,0],false),(0xf0f00000f0f0000,5,[3,5,0,1],false)]
def m6:List ac:=[(0xf0f0f0f,5,[4,1,0,3],false),(0xf0f0f0f0,5,[4,3,1,0],false),(0xf000f00000000,4,[4,1,0],false),(0xff000000ff0000,6,[2,5,0,1],false),(0xff000000,4,[2,0,1],false),(0xff00ff,7,[1,4,0,2],false),(0xff00ff0000000000,6,[4,2,1,0],false),(0xffff0000,6,[2,3,0,1],false)]
def m7:List ac:=[(0xff000000000000,4,[2,0,1],false)]
def jF:List ac:=((mY ++ mZ) ++ (m5 ++ (m6 ++ m7)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jG:D cT bv jF :=
  (d4 (d4 (show D cT bv mY from ah (ag (m:=0x826a40) nI qC (by decide +kernel)) (ah (ag (m:=0x8264a1) n7 qP (by decide +kernel)) (ah (ag (m:=0x8a6412) iF ot (by decide +kernel)) (ah (ag (m:=0x62408a) iQ oA (by decide +kernel)) (ah (ag (m:=0x21468) fT i9 (by decide +kernel)) (ah (ag (m:=0x6142a8) je o0 (by decide +kernel)) (ah (ag (m:=0x120468) fT i9 (by decide +kernel)) (ah (ag (m:=0x8462aa) jk o6 (by decide +kernel)) (aZ))))))))) (show D cT bv mZ from ah (ag (m:=0x624081) jJ nQ (by decide +kernel)) (ah (ag (m:=0x624181) kt pX (by decide +kernel)) (ah (ag (m:=0x820640) iZ nt (by decide +kernel)) (ah (ag (m:=0x620481) jM nZ (by decide +kernel)) (ah (ag (m:=0x21640) fM h9 (by decide +kernel)) (ah (ag (m:=0x4628a6) jv ph (by decide +kernel)) (ah (ag (m:=0x28640) iZ nt (by decide +kernel)) (ah (ag (m:=0x26481) jM nZ (by decide +kernel)) (aZ)))))))))) (d4 (show D cT bv m5 from ah (ag (m:=0x120640) fM h9 (by decide +kernel)) (ah (ag (m:=0x684112) gN kT (by decide +kernel)) (ah (ag (m:=0x84612) gO kZ (by decide +kernel)) (ah (ag (m:=0x820046) fP iN (by decide +kernel)) (ah (ag (m:=0x420168) gS lA (by decide +kernel)) (ah (ag (m:=0x21046) fN iK (by decide +kernel)) (ah (ag (m:=0x62428a) jB pu (by decide +kernel)) (ah (ag (m:=0x412086) gP ld (by decide +kernel)) (aZ))))))))) (d4 (show D cT bv m6 from ah (ag (m:=0x28046) fP iN (by decide +kernel)) (ah (ag (m:=0x24168) gS lA (by decide +kernel)) (ah (ag (m:=0x120046) fN iK (by decide +kernel)) (ah (ag (m:=0x410286) fS i3 (by decide +kernel)) (ah (ag (m:=0x11264) eE gW (by decide +kernel)) (ah (ag (m:=0x40826) i6 oQ (by decide +kernel)) (ah (ag (m:=0x121468) fT i9 (by decide +kernel)) (ah (ag (m:=0x14286) fS i3 (by decide +kernel)) (aZ))))))))) (show D cT bv m7 from ah (ag (m:=0x110264) eE gW (by decide +kernel)) (aZ)))))
def mS:=(IC 96 (IC 48 (IC 16 (BC (JC 256 16 0x840e945298b298078286058400069097088506901)) (IC 16 (BC (JC 256 16 0x8820ea8c452a45418f452a8c298f29e04589c098f8e8d8481810)) (BC (JC 512 16 0xae450d59348291101d4d2114524a28648620d51069458c1543203aac1a054d0f980343663111b4f0)))) (IC 16 (BC (JC 256 16 0xa038870941e92169458d2a3068208d296b4988876a6b198f098e454ab2452a)) (IC 16 (BC (JC 256 16 0x6af96ad98e29826ada21b9d0a28e2ab8a88d43ea816ada87690a693969870ac8a18e2a)) (BC (JC 256 16 0x458f2a8769b2216ab0690a42e96a216b598c09904442ea44e98d452a458e2a8e452a43e964e9))))) (IC 48 (IC 16 (BC (JC 256 16 0x647964598c6945612a6944ea62452a20792059612940d140a96444ea622968e945602a6029)) (IC 16 (BC (JC 256 16 0xb2622a6ae945632a6329446aea866aea43f943d969e96964ea6531652120e967d988216a218c6a)) (BC (JC 256 16 0x61d9812960e945802a802940c1409960f1b0452a8244ea6bf96bd96be945622a826bea8e42da)))) (IC 16 (BC (JC 256 16 0x22c122a98662ea45832a229983454a63f9832945621a62198c23dab0432a63d961e945812a61f9)) (IC 16 (BC (JC 256 16 0x8e21ba45822a82298a62daae822a8962daad822a62e96462ea62451a89214a21a141498247f247a122d1)) (BC (JC 256 14 0x45b166e9b08264ea8a64ea23e980452a8a20ea218a6a8a696bb167b98829ae45b2))))))
def px:=ai jF mS
def mU:Tabs:=((Index.flatten mS).map (aG true jF),[],[[],[4,3,4]],[2,3,6,7,10,17,18,19,20,21,22,25,26,28,29,30,34,42,49,50,52,53,54,57,58,60,61,62],[0,1,4,5,8,9,11,12,13,14,15,16,23,24,27,31,32,33,35,36,37,38,39,40,41,43,44,45,46,47,48,51,55,56,59,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nN:aA true cT bv mU :=
  ap (al jG (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cv:Cf cT bv mT mU 190 28 36 px:=ab jE nN (O _ _) (by decide +kernel)
def gw:bL:=K 129 0x1ff472647c9939320df247926899f2914 128 585 [0x9af3894d972624384f9edd78e5bac468501b345480f1c1c2838142a295e7c5e0262199d22340c7601005ad762ac16d7e29c5a3141eb772f4c]
def jH:bL:=K 381 0x1eed0ab72644f4bf9327264f264e4c9f1327264f9327139323fc99389c607dd07e4985f89939327231d785d1297e4c60 256 512 [0x213419d65482a01173f27b7b6b5b4b3b2b1b03706be07191509aba9a79594928d888683817c7b7a7675706f6d6b625c5a58565449464440342d251fbcbab8afadaca39a8a8785807f7d79746a60524f4c453c3626aea6a58c89848278777169186664635e5d53504e433ea19c9873680e3993320d081d032e51354a4b0f33312f1a9f9e9b970c160a21bdaaa8a291908e8b7e6e67613a24201e995f5b57302b0405122c3d291b23721cbbb9a4a08f111447006c4d423b382259552896100b]
def g7:=F Wd 91 ((U 128 73 [0xb130e09]).take 4)
def py:=(B g7)
def g8:=F Wd 91 (Y gw 107 128 [0x17202c230579943cc9a85d46dfe5003d340b127a25b12407ab88f230c8549603205c0fcedb9ff])
def pz:=(B g8)
def g9:=F Wd 91 (Y gw 107 128 [0x65e4ff65496084bccb605b81f97b4c817db7225ed1cffa4bcae44bcad71525e5a17a3a5f8ceaf32d860cac8796dc87918602c3cb6d61e575f7958ff0f2ba6b45,0x7256259e89752407a897a02e7a2589797d6c49c7ad7aa4ba5cfcb01ea271eac3125832f2a4b067c5c07a8b215e84e3d3f392bb7125e460de92c195aa4bcb6af4,0x16dfc25d7f022fc22b790969fe512cbf84bc])
def pA:=(B g9)
def fn:=F Wd 91 (Y gw 107 128 [0x5be56b8a82df2d0bd1bd2fc7842bbccb61b832b21be5b721be5b6b0df2bafb7cac7f86f95d3532a3064fbc95d8796d90f2d321e5aff0f2dbac3cb4d61e5b8b45,0xcbcb72f49793f2f257605be4ff654978f5a3882dc1097f05de65b02df69902df68e7fd259e9f9792ba6a92f25752f49796c5e92f257625e5644bc8c816f95c81,0x20ca25e4fcbc95df2a0b706512fe560adf405f1e9f17c95d89796997105be460de92f2d33af416e0ca25e5b12f2db2d525e4aec4bcac7f49c7ad72a0b7cb6af4,0x117c7ad7aa4b0405bd2e7c5b80f512f1e9f9792afcbca73625e80be3d58620b7])
def fp:=F Wd 91 (Y gw 107 128 [0x1bbd40b72fe12cfff92c1f05de684bdf7a5625e80b73d12c4bcbeb12c0a73525833e2e03d40b7c89605be5f589c7c25e0fd6d892f2d5bd25e512f2d9bd25e5af5,0x65e477a4bcfdf97dfc05bd7f0974b09f92fe5fe75bfdbbc80b74ff3f2c07bf2f3defcb])
def mV:=(fn ++ fp)
def pB:=(I 64 (B fn) (B fp))
def fq:=F Wd 91 (Y gw 107 128 [0xc05b9e9f16f92ba6a82df25752f416f96c5e92f27c5be4aec0b7cac816f9198a8dc193edf25761be5b6437cb4c86f96bfc37cb6eb0df2d3586f96e29951e5b45,0x2675e92f2d6bd05be5b02df2db2d525e4f8b7c95d816f958fe92f405f1eb5ca92f2d2bd05be5b97a0b7c9f16f92bb65497a02df1eb47125e5b75416f96ffd25e,0x22df07eb6c49796ede82df2d5bd05be502df2d9bd05be5af5416e0ca25e80b7c7a7c5be4abe2df29cd816f958620b7c9f16f92bbe5416f96c0b7cb4cb882df2d,0x22df3def8b7bbd44bf82dcfff82dc1a02df7de95816f912c0b7cbeb02dc109794e6a0b706512f405f1f0])
def fr:=F Wd 91 (Y gw 107 128 [0x22df23bd05be7efcb9e1602dfbf84b0405bd2c04ea2dde67c5b8212f1efcbd1fad])
def mW:=(fq ++ fr)
def pC:=(I 64 (B fq) (B fr))
def hA:=F Wd 91 (Y gw 107 128 [0x45be3df16fa3f502df25605be539a82df2db105be5bb7a0b7cb4c416f96b5e82df2d7f416f96b9505be5a57a0b7cb47105be5b75416f969aa0b7cb7151be5a65,0xcb80b79e1602dc19f])
def pD:=(B hA)
def mX:=F Wd 91 ((U 128 73 [0x2ad4a105b29]).take 6)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pw:Lo cT bv 10:=by
  have f3:=S cv (nx:=B []) (nl:=0) (Z bv 2) rfl rfl
  have q3:L bv 3 g7:=(f3 g7 (U 2 512 []) (by decide +kernel))
  have e3:1 = g7.length:=by decide +kernel
  have f4:=S cv (nx:=py) q3 e3 rfl
  have q4:L bv 4 g8:=(f4 g8 (U 256 64 [0x65646408bebebebe]) (by decide +kernel))
  have e4:11 = g8.length:=by decide +kernel
  have f5:=S cv (nx:=pz) q4 e4 rfl
  have q5:L bv 5 g9:=(f5 g9 (U 256 64 [0x6ac355c31808c0c218182b18c2c20b08bf2108bec20000001d001d18c008189e9dc0bfc0be1dbebf1d08140008c8089531189ec79e18189e3065c50821c1082f,0x18470818181818182ec51818180818189e9aa59e9ec6a59ea5a59a140818002b00009750c31d1d64651d1d1d1d1d65c41dc31d]) (by decide +kernel))
  have e5:45 = g9.length:=by decide +kernel
  have f6:=S cv (nx:=pA) q5 e5 rfl
  have q6:L bv 6 mV:=(A (f6 fn (Y jH 190 256 [0x644841d55555f65bd955555552bde5d4d55baa9d4d55116f8d5555f6557db14f18d5418195555552bde5115445488afb2552aaab8e6a0caaaaaaa954aaa55295,0x29bd9553826aa94a529a4d4a5294a52fb3ed8469554aaa70cd20c9bd9553de4aad894a5294a6cc03ef5f9aaaa553be7bc0ddebd957bc94aaab3686966f7bbc9,0xa83032aef9df2aa22aaaaaaaf7b10d7bcaaa955ea351156eaa552a2283032df1d8ab7b2adec0c0d80767793de4dd06a4dbb7520c9062dd29064a710efcd3de,0x39470311031ba70b110b110bc4651e49e4183e24ce0bb8e6021817718c1bcd5e4e37f9bdf8a6bcc18bcaf30670df7636ff38860bb8660fa6e098300efcff6be3,0x15d6af0bc04d6b4cb3a5f422237c6baf21b22aba9e5e43e838a4c306062206060606061718818818188815181818114e73460622324e13110cc2a37ce22178855,0xa72cd67cdd551d0c731c681e7183d225a6cf2ab3c88afa079679a625d4889904b4dd6b3cd95551551118118cf3832ec76db669e71e61de59daebaa897cd555,0xaad955556caaab6555555555d48d555de35d23b2b5518188818181818185c6206206062212d075f31a270984c1c6c0c2e311a5886606222a0f07b94c744fede,0x96a994442e52a86750ca2221574cf04fb9ac330d927a671122532299511551888118888542e01e898b98cc0b22237e7ccd115555d8294cab510ccd52ad96cb6,0x7ff9fb4697a6c6d1a613011a06163864444399aa7c30764f60d29c1f58f0cda3707d5388ca3d9392468d4dd4eb9c9102aa2a5518118d73f8111b58c09cc3d83,0x188555555d93da35d43181811dd3dc302738f60d729cd3b36cf70e15ac6c8e863a4e215aa6c8c2a161454616307db348335510b1162c26221988d2a221988db3,0x3bc7eaaaae6398a955dc3]) (by decide +kernel)) (f6 fp (Y jH 190 256 [0x460462535293ca2a2a2a2a2256c1165354f0aa88c0c0c0c0c0c0c0c26c1818181818181818181818181818181888c1f78d3660f10b0a984c0468181858185888,0x37fe40696edcdf01ddf9e13e03df3d0888896efe74225b88f118888888ed9888e84542a551653b054470c88d2e2082095cdc4dc4d115511112910f32c9e15581,0x11881df3118818181111f669e155511551115113c222a3030a56c360a659529494e8788ff0188c43366ab84f478454f1a3031a67b46dcb73c46035b9bbbbbbbbb,0x153c2aa23030303030303031ca7c2153d77b965ccd231181aa23b47c864610303578cd55556ea556491559581a30a222ae13111818e33e03551151515151111,0x1e63f81f3a48467c882cb222223f1a9151111239aaa3c67a06223c47f80888c0c0ee1c894c9102aa3658aa2cab3103031de6c58d4a4f28a8a8a8a8895b04558d,0x75a5b2e956da55d4f2769e6b7924add3753ce722aaad956ca2a38c75bacf2bc86aba8eb5ad0c0c6b486219d070621976bb21871a0cbb1c64305345379cfe0446,0x1b1545956747b5a1818e9392411ba91188111111c734e6aa8e41a8c40c0c088ee9d6f5b9dba0ced5baad956cb235646ae299d96b7add73cd646aaaaeb5ad6b5a,0x54545454544116c115e329e1d2aae22a150a85422222a2a98d4a499aa95d2eb4bad2d895b2c598d5b155553098bc22f08c66c2c779bc216c891299155554546c,0x178c79e31e]) (by decide +kernel)))
  have e6:96 = mV.length:=by decide +kernel
  have f7:=S cv (nx:=pB) q6 e6 rfl
  have q7:L bv 7 mW:=(A (f7 fq (Y jH 190 512 [0x7cde0783fffd9c7e6de0f07ffffff83d7c690241f7de007b00c18184b0181988622fcec137c830330cc45f1b14c4609d96308ee83035d12e8976492403dd03dd,0xfffffff9bdffb783e33ffffffc1e39f601c62646467c7f0241ffd7bd8c7fffffe6f7f9bccc3669ff9b1b7f83d79fffff078e7d7e6bcaf2f2bcaf7fc7f01dff,0x1f07f819460360000007edfe01c83fd84690241f7c000000020c8340e039639fff83c07e4726c3900e4e00fdbfc72007fb04ce0431c0e02cd98861c8e40741907,0x107edfffb1b1b320d01c807204c36621c6264646441cecc03601b7f91e6800036001966c7300e4000001fb7f81927fe000186690241f7c00000800de37a19a0f,0x1b222b27d9979117911508bcd8dbfcfc9f9ff039c3fe301febc70fffffffffff1cb2cfc73ffe0ff6299c178e07021bd7bfd33c1e0f9bcd8dbd08c631a1fe08c8c,0x1150af1a181691c483a8ba3a88c98ea191d429430931d4583a85d786a1dfd959594f3b4cfe9eec1f267b2b2226819115a4e2821911508a79da47f4fff7ced132,0x1f869db7f4f6b19bfc34c635cf3b54fe9c1f267b2b222b2b2b2b2b2b2b2a591591595911426a53d194545454557c695e8dd1961355a862aa23031a181699c2ea,0x3ad6b5ad6b5a5d74abe957526b4b775a58c1c5cf5ad2b2ceb5a5d69575d75a52ab5a55966c1c75a94ffa517a3ff88b7ff39e6799ce5b6f29cbbbb6b9b18e4c74,0x31d65e8e3cff8f222d7746e9b64db47f260178137d1f9c6d9dbfff3dd4889f675affeeecaeca791279b8cabaafa55d5b06baafcc45b8d71967956b9af62e9575,0xddbe59450c99659674aba9e5df1975f4abaeac03baae9ae9aacab2ba553cbad6b5ad6b5a5d74abe95747b5a53dad2aebafad29e5d29e5d2eb4a556b4ab2cdc3,0xaf956f1ad895b2c55f2b62aaaa6130a8542a163bca94a5b22492c4dd803ddb1364448ec661938db22226bd8ba88e1eac55e14a55cd90de3f813a5b27f1d33fd6,0x33b88fe9ffef9ecac88acacacacacacaca96456456564453cee13fa707c99df026f997c5f13e0565394e54b22e7915a56444e0328391bc40ed7ca536f2a56de5,0x1fff7e9fa8d3ca34f28a8a8a8a8822d822a8d53cbd8abaae2220882a344f08888a8d9208baeb881eeaebae27975c595d715d71d2eb0037f9ae2a18e9a9715c67,0x2aa69b76e9a6b2cb2c9e553d62ad92496597540f76cbb62b3632bae974abab2cabf8ec52aacb176db6721ddb6c60606061e61fffffe61ffe61fffffffffffc30,0x15285952857150e8542b95294a1731b20e506df3b585a576dfbeb94e6f6ed8e7349cfdbbffff75aee11746b99659654f29e56595721b2b65d5b2c6596595b1955,0x122f800f9d6fdce94cf7ff6445764e73222717b0d4330d4368743a1d0d8c13a1aca1a86b186619cc63ad08a854a150b94d43a1508f7952942a548a50dd5284f0,0x111041046e688788690d3c3a5d75c4542a150a9750a85422a1508a50dd5284f2942ca942ba86026a50d8a50a94343686ba0c93686b24c934f63da527435a06e93,0xa52cc771b28d23331da72a35c089a26f139be48c04c03bcfe22f675c137534f39effeddff65764ec3222f813a5c56ba8c888bfc869e21a7975c74b8e9715d7,0xbdcfcbefecbca79dec7f4ecc7a983e4cee22f2243c88ad22e3888ad229e7799fd383e4ce4f43f8be26614e53959791ec444f232583b4cf6b001705c1e0691970,0x15429ec70a691c3f0d50a55916295226ec5d4c90f03761b30c846799c2eea3d46b4bc294ab2c87c9fc09d2da341ea6fa3273b8edbe59468c9f064e769db64e2,0x129cacbcacbc88bdf5f8737bfffeb0587ff83fdf469f22ffffffff789bd0fdd6765657783a52b9d252b9d60fa7c9d8c234a572b9b307c1df0766b4f734c261cc,0x889f5a7bffbb2b2b2b2b2b2b2b2b2b29e77f9fd383e4cf6565656565656565656565656565656565656564453cefe3fa7663f4c1f2676611797fc5f1330aca7,0x2bc7bec04e6f7945e997a6991351344f44f7dbbffbbf800f8dedb4de74a67bff2bb2bb2f800f96f969e0071d64ce99d33fd7f7f7f73dfdfcbc0f8ff7ff37cde7,0x1bbbe5dbaddff76c08c1f2677111ec44519293cb8a45715c441129d668878a31463c2bae230303030a15e17508c0c692bc692bc6975e34baf0a50e975e34baf1a,0x54a66195294d338839aa1ca6a853d8e244dd8ba99214a52e7b51ad2f0e83739d916408de670cb30c3586c0cd93586ddddddff964d2dd86f2eee0c77777776f53,0x8fbec1ce6f5ceb6d739ce7001cb831d46b4a48996734acfd7414f86f76ebf36564e937a1b294b3a4a4f6996750336760c334a761b06596593dad1ed82613b08,0x6feefeecdeeefecacb869ee1a794544f28aae2a208b3cd11786a9e5c5755ec511571baab89e55c5955c575c74ba888220f0d13cb88c20c44545ee6a17118a857,0xa603fe6fbfedf584f753ffecff65f776e829ddd95943c3c24f6f0fffff77f5fdfdfdcf7f77776457043bb22b2b268cd1a106ecd68d77776cd37bbbfffffbbffb,0x15cf32cb3dcddbbdcb2cb2c9e6a1c38cf398ecb1f06a81ae13701aa186f33791c3cefcde1c69876d585deee33bb587ddbd0e18656b0f7d859cdefc28fffffffe,0x3f1fefa66f9bce227d69effeecacacacacacacacacac9965967b93d74f32cb2cd8c43bb77b9ee6c6596596593cd73b0f49dcddbb76ec9dcb3632b9ed358f50f3,0x47c8f9891ec68f9f800f88a74a67bffb43637fd01f376fda456564de50f800f96f969e2271d64ce99d33fd7f7f7f73dfdfcbc0]) (by decide +kernel)) (f7 fr (Y jH 190 512 [0x11150b54c542b88b78c5f27918637230c6a8a8a8a8a840f754a50c92294a1654a13c14a1d0a85715b2c5b2c5c8cb60aa8aac5150a8542a1111528542a5b14a,0x377765656fa365965911715d715d75c595d79045d75c40f7575d71d2ebaeb88825dbb3e44721b2cb2cb22d835d75c5716e1af62eb88dd11059646066cae23133,0x674e537537539fcc3cc3efed9a7c378f3f0d3969a73f4fbe739cb2b2e71b96e6266035b9bbb6dbbbbbbb0e682feeefe353776bc037fc46e6e146dd3bbb831d46,0x3e61e61e61ecc3dbfedeedf2c387f87db7b6cfcc3fffeedce5db6dce6db9ce73861fcf30e7ff2edc30f3764e5398b9f0c9ca73b61e76d37dc301301153fbffd,0x632609b8366faed3017645ecf7775377777776ce304dff971e0db679fd9159595ddbece1eed0fb68c1ede1e1f6db7bb6de2c7b7bb43eda1eec70fb6f30f30f30,0x152943248a52859654a509e078294a83474a3a5158998ab42ac5311506a0d5fc161c762a85430b351d2ac20c4542a50a860e6a528542a15d42a1517e1ab06e0d,0x1b045b2c5d8cb62ebaaeba55ec5d6b5ad6b5a56b4aa5d697555f4aba0300c8d9ac6033e003eff9d299fffefed058dfe801976fdbc37e72cacbf013f041aa103dd,0x7efe73f9c9d3f3fc803f6ff7a337d09d04fc3cffffff17c5e617985394e5e6179379f30bd02d8c26c65e6e940f775ad2c926b5a5675a58d9e95755d5755f5a55,0x334d34defbefb1d39bdf7df7df7dfbfbfbfbfbfbf5e9be69bdf9be6fe27bfefb7cffa5dbadd6eb75badd77777f6ef800fa1fe879e387b7874ce99d33fc0f]) (by decide +kernel)))
  have e7:75 = mW.length:=by decide +kernel
  have f8:=S cv (nx:=pC) q7 e7 rfl
  have q8:L bv 8 hA:=(f8 hA (Y jH 190 512 [0x26cbd18bcbd1881b1b314e32234884918bcc034178fc9b1b310e3249231797e6c635e611a0830cd30d8d932317c72672992264918bc98bc9874e9d21930864c,0x41fb7fbcb9bec939e1469f879effeecacb9656c832b2b2a3add742e595b1cca6be16dee62819df0adbe17b7c287bf49ceb7b1df090be15285186c6d18c1336,0xc7e739c5b9c5b94fe7d39ffc9a3f3f6fc9be047013e739f6dbce73fd5b9f0fcf7f9cfa53f9c77bb9cff800fa1fe879d947b7874ce99d33fd7f7f7f73dfdfcbf3,0x15b9fdf9eff39e6ffcf37fe7f38ef7739f1f861e63c3c787599e7b78787593958795be9f4e7d3d9c74fa7d3d807b7fdbc7f1e7d9a7f0b387f875a887f3e9f1f9c,0x947b6d8fde3f759a2677bf75ad5ad5be9f4b0ca539f4a7d3e9ec133be763fdbf6fc30fbff75bf9fe6ff1f9c8fce738b738b729fcfa73ff9347e79de4df4a53d,0x287def87a13a09f427fffff8be27138a729c9c5e4de5ce77a0476643e4c2ce5310fa627e9a1695af8205dfd427ba407ba84fe93f0e887f0a0e7c43e84e77ae50,0x1fb40ecd4a52f398f4a52cde94bb694befed294b03ad4a52e94be53dda6ec3a5bae106ea5d2fe003eb7beb7a7699dbd6f2674ce99fe07fdef87b48e74fcff200f,0x50efefd3f9fcfa7db6fbacd077b9043e3c78f1d659659ae71d6596596596fbfbfbfbfbfbf5e8ff1e3faa6f9bf88b7acb510fa7d2ee3dc7b54db37b5ad6bbbbb,0xdb6db6f9df3bf6dbed83b7fbff7f40ef9d3b6db6dbe85be877fefdffffce9d3a76db6db7bf7efdcdffcdd0ff40ecc74e9dfce4ea0766fb50b7bfbdfbf7f03f7,0x13d9b67ec34fdf7df6f9cbb75b9d6eb6d1badd6ebe5baedbcb9ceb73a673ae673af7073aed73afd73afd73ae96ebe5bad72e739d76db6dbdfbf7eed933bdfbf7,0x36eb75badd475badd76eb74ce75cce759bb9d76b9d7eb9d7eb9d7475bb8dceb41ceb73ae69a69bdf7df5b8737befbefbefb35cd7cbe5fb7edccc239a69a640f6,0x12b598e432f67ba5767f4a8e03e173942739c820534d34defbefadf39bdf7df7df7da52e6a5f2974a5d297ed2e65e9a69a637bf37e4dfd13df7df6f94a52edd6e,0x15ca674ce99fe003ee3338e839d299fe619800b9f9066331ce73c38d295cce8738e63f8be258389ce5329ca72731cc9d46e27390241ce9be4c24cfa62711b84ed,0xdcf69bf978008ff1bdc6dc69bce2252b4f74a5d959595959593ae85475d9594df50a3fd42e5285ca50bd9e84b4f4273af94a172942e50be003e5cfcb99dd26b9,0x1b4ad73a729c9cc832799b89b46e27394ca6f8e91dfa62739decfdcbbcfe950df85ce509bc6dd34090781b90cadb4be003e5be5a7779c75933a674cff582e974,0xd8c6b37b5ad6a5dbd4eeefedcc6eb6b1dbae97f001f77fbbcef233bdd33a674cff001f72db78f13b674a67f9886001dfadb6db67879a53de737e70dfe2f89ce,0x5f06e43719c78f1e3acb2cb3d0e3acb2cb2cb2df7f66ff7f4bfbfbf5e8ff1e3f8c6f37f116f596a5d3e887cdf4b8ff4b37fa5dbf4bf7e96b7d2e94be53ee3dc7,0x1b6db7bc40fbf7efdcdd9a681bcc74e9d3a7663b6a16fbdfbf7efdfdef437e330f8fa3a1bdb6da74e9d3b6db6dbdfbf7ee6ec937c99bb6cd041ce6e58354da86e,0x1bf426f9a6fe8df43d0f7fdf6ffedc87dbadd6eb75badd7776e75badde839d6db6dbdfbf7eefb33bdfbf7b6db6d3a74e9db6db6defdfbf73ac533a74e9d42db6d,0x1b6d6b5a977003bb75b2cedd74bb691dba0e69a69bdf7df5fc737befbefbefbf7f7f7f7f7f6ebce66739d6766739d76b9d7b839d607f5ce75f7f5ce75f2dd74,0x15965a974ba52976d294ba59d9a94a5e731e94a5f294efed294b03ad4a52e94b8ebd1e3c78ed83b6db6db561165965ad9c74a52e96d03a214a5dc7b8f76db6f13,0x3f7f003bff6fdfb772fd8c737cd37d46f7c9fc44fdff7d43dd6eb7b9fdf3fdea776eb73add6f3375badce75badd7475bafedd46e8f1e3c75965967f9c7596596,0x3cfa21f1f9c8fce738b738b3b9cf77f394ffa73ff934d34defbefb0439bdf7df7df7d75e73339ceb3b339cebb6d739d7b86e0e73ac0feb9cebefeb9df35cdf7c,0x331a3c3c7875a0c7b78787580c5a632d37e73b7e739e766e47e7dbce7c14f9ef81e1f9ce7f7f78b7d3e9f4fa7d3e9ce7fa1b7fdbc7f98de87a10ff0eb529f4f,0x1664664924924689b2cbfce45f1c92492364d965f66d73679c18de872492487832cbc8dbe6ca3821bbcdb86d337f1ba4e3ac6]) (by decide +kernel))
  have e8:19 = hA.length:=by decide +kernel
  have f9:=S cv (nx:=pD) q8 e8 rfl
  have q9:L bv 9 mX:=(f9 mX (U 256 64 [0x151413d0141414131309091315141415c10909cd1314141315be14141415c40909cb13d114141413c3c0cfca15141415380909c913141413c6bfcec8c5c2ccc7,0x915091514]) (by decide +kernel))
  exact af jE q9 (by decide +kernel)

def raw:Nat:=9910729512767847219
def wit:Circuit:=⟨[⟨.not,[1]⟩,⟨.or,[5,3]⟩,⟨.or,[2,0]⟩,⟨.and,[8,7]⟩,⟨.and,[8,4]⟩,⟨.and,[4,2]⟩,⟨.or,[9,6]⟩,⟨.and,[1,0]⟩,⟨.not,[10]⟩,⟨.or,[14,13]⟩,⟨.or,[12,11]⟩,⟨.and,[16,15]⟩],17⟩
theorem legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (kQ raw) 12 :=
  ⟨wit,legal,by decide,gi legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (kQ raw) t):12 ≤ t:=by
  by_contra! hlt
  exact dw (T:=raw) (Tp:=bv) (V:=12) (p0:=0) (p1:=2) (p2:=14) (p3:=30)
    (by decide +kernel) (by decide +kernel) jE pw h hlt
end PEqualNP.Outside.V_meta_129084__k12

theorem PEqualNP.Outside.V_meta_129084__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9910729512767847219 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9910729512767847219 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129084__k12.upper, PEqualNP.Outside.V_meta_129084__k12.lower⟩
