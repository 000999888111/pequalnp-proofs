import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_129099__k12
open PEqualNP.CircuitLowerBounds
abbrev aM:=BitVec 64
abbrev aV:=Fin 64
def zero:aM:=0
def ds:aM:=BitVec.allOnes 64
def gl (a:aM):aM := ~~~a
def bC (d:Nat) (a b:aM):aM :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def aL (a:aM):Prop:=a ≠ zero ∧ a ≠ ds
def aN (u:Bool) (d:Nat):Prop:=d < 2 ∨ (u = true ∧ d < 4)
def dw (d:Nat):Nat:=if d = 2 then 3 else if d = 3 then 2 else d
theorem aO {u d} (h:aN u d):d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3):=by
  rcases h with h | ⟨h,j⟩
  · omega
  · have:d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3:=by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem fI {u d} (h:aN u d) (a b:aM):bC d a b = bC (dw d) b a:=by
  rcases aO h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp only [bC,dw,Nat.reduceEqDiff,ite_false,ite_true,BitVec.and_comm,BitVec.or_comm]
theorem io {u d} (h:aN u d):aN u (dw d) ∧ dw (dw d) = d:=by
  rcases aO h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨Or.inl (by decide),rfl⟩
  · exact ⟨Or.inl (by decide),rfl⟩
  · refine ⟨Or.inr ⟨hu,by decide⟩,rfl⟩
  · refine ⟨Or.inr ⟨hu,by decide⟩,rfl⟩
def Live (u:Bool) (aF:aM):Nat → Finset aM → Prop
  | 0,S=>S = {aF} ∧ aL aF
  | k + 1,S => ∃ (U:Finset aM) (a b:aM) (d:Nat),aN u d ∧ S = insert a (insert b U) ∧
      aL a ∧ aL b ∧ a ≠ b ∧
      bC d a b ∉ insert a (insert b U) ∧ Live u aF k (insert (bC d a b) U)
theorem Live.stop {u} {aF:aM} (hp:aL aF):Live u aF 0 {aF}:=⟨rfl,hp⟩
theorem Live.binary {u} {aF:aM} {k:Nat} {U:Finset aM} {a b:aM} {d:Nat} (hd:aN u d)
    (ha:aL a) (hb:aL b) (hab:a ≠ b)
    (hfresh:bC d a b ∉ insert a (insert b U)) (tail:Live u aF k (insert (bC d a b) U)) :
    Live u aF (k + 1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {aF:aM} {bh : ∀ (k:Nat) (S:Finset aM),Live u aF k S → Prop}
    (stop : ∀ (hp:aL aF),bh 0 {aF} (Live.stop hp))
    (binary : ∀ {k:Nat} {U:Finset aM} {a b:aM} {d:Nat} (hd:aN u d)
      (ha:aL a) (hb:aL b) (hab:a ≠ b)
      (hfresh:bC d a b ∉ insert a (insert b U)) (tail:Live u aF k (insert (bC d a b) U)),
      bh k (insert (bC d a b) U) tail →
      bh (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k:Nat} {S:Finset aM} (h:Live u aF k S):bh k S h:=by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩:=h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩:=h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma dE {u aF k S} (h:Live u aF k S) : ∀ a ∈ S,aL a:=by
  induction h using Live.ind with
  | stop hp=>exact fun a ha=>(Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h=>ih a (Finset.mem_insert_of_mem h)⟩
private lemma iu {u aF k S} (h:Live u aF k S):S.card ≤ k + 1:=by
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
private lemma bt (i):bit i ds = true:=by simp only [bit,ds,BitVec.getLsbD_allOnes,i.isLt,decide_true]
private lemma cu (i) (a:aM):bit i (gl a) = !(bit i a):=by simp only [bit,gl,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
private lemma cc (i d) (a b:aM):bit i (bC d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b):=by
  unfold bC
  split_ifs <;> simp only [bit,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
theorem ba {a b:aM} (h : ∀ i,bit i a = bit i b):a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj=>h ⟨j,hj⟩
def cB (u:Bool) (a:aM):aM:=if u && bit 0 a then gl a else a
theorem iD (a:aM):cB false a = a:=rfl
theorem kY (a:aM):bit 0 (cB true a) = false:=by
  cases h:bit 0 a <;> simp only [cB,h,Bool.and_false,Bool.and_true,Bool.false_eq_true,ite_false,ite_true,cu,Bool.not_true]
theorem gF {u} {a:aM} (h:bit 0 a = false):cB u a = a:=by simp only [cB,h,Bool.and_false,Bool.false_eq_true,ite_false]
theorem j6 (a:aM):gl (gl a) = a:=by simp only [gl,BitVec.not_not]
theorem ib (a:aM):cB true (gl a) = cB true a:=by
  cases h:bit 0 a <;> simp only [cB,cu,h,Bool.not_false,Bool.not_true,Bool.and_true,Bool.and_false,Bool.false_eq_true,ite_true,ite_false,j6]
theorem gH {a:aM} (h:aL (gl a)):aL a:=by
  refine ⟨?_,?_⟩
  · rintro rfl;exact h.2 (by decide)
  · rintro rfl;exact h.1 (by decide)
theorem gI {u} {a:aM} (h:aL (cB u a)):aL a:=by
  unfold cB at h
  split at h
  · exact gH h
  · exact h
def bX (d:Bool) (a b:aM):=if d then a ||| b else a &&& b
theorem bT (i) (d:Bool) (a b:aM):bit i (bX d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b):=by cases d <;> [simp only [bX,bit,Bool.false_eq_true,ite_false,BitVec.getLsbD_and];simp only [bX,bit,ite_true,BitVec.getLsbD_or]]
theorem iE (d:Bool) (a b:aM) :
    ∃ e,e < 4 ∧ cB true (bX d a b) = bC e (cB true a) (cB true b):=by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply ba
    intro i
    cases d <;> cases ha:bit 0 a <;> cases hb:bit 0 b <;>
      simp only [cB,bT,ha,hb,cc,cu,Bool.and_true,Bool.and_false,
        Bool.or_false,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w:List aM) (g:Gate):aM :=
  let xs:=g.inputs.map (fun i=>w.getD i zero)
  match g.op with
  | .and=>xs.foldr (bX false) ds
  | .or=>xs.foldr (bX true) zero
  | .not=>gl (xs.headD zero)
  | _=>zero
def bQ:List Gate → List aM → List aM
  | [],w=>w
  | g :: gs,w=>bQ gs (w ++ [gv w g])
def aU (w:List aM) (v:aM):Prop:=v ∈ w ∨ ¬aL v
def cO (u:Bool) (w:List aM) (v:aM):Prop:=aU w (cB u v)
private lemma fJ (a:aM) :
    bC 0 a ds = a ∧ bC 1 a zero = a ∧
    bC 0 a zero = zero ∧ bC 1 a ds = ds ∧
    bC 0 a a = a ∧ bC 1 a a = a ∧ bC 2 a a = zero ∧ bC 3 a a = zero ∧ bC 2 a zero = a ∧
    bC 3 zero a = a ∧ bC 2 zero a = zero ∧ bC 3 a zero = zero ∧ bC 0 zero a = zero ∧ bC 1 zero a = a ∧
    bC 0 ds a = a ∧ bC 1 ds a = ds:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply ba <;> intro i <;>
    simp only [cc,bd,bt,Nat.reduceEqDiff,ite_false,ite_true,
      Bool.and_true,Bool.or_false,Bool.and_false,Bool.or_true,Bool.false_and,Bool.false_or,
      Bool.true_and,Bool.true_or,Bool.and_self,Bool.or_self,Bool.not_true,Bool.not_false,Bool.and_not_self,Bool.not_and_self]
private lemma j5:gl zero = ds ∧ gl ds = zero:=by decide
private lemma cW {w:List aM} {a:aM} (h:aU w a) :
    a = zero ∨ a = ds ∨ a ∈ w ∧ aL a:=by
  by_cases hz:a = zero
  · exact Or.inl hz
  by_cases ho:a = ds
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x=>x ⟨hz,ho⟩),hz,ho⟩)
def cN (u:Bool) (w:List aM) (z:aM):Prop :=
  ∃ d a b,aN u d ∧ a ∈ w ∧ b ∈ w ∧ aL a ∧ aL b ∧ a ≠ b ∧ z = bC d a b
private lemma gO {u w a b} (d:Nat) (hd:aN u d) (ha:aU w a) (hb:aU w b)
    (no:u = true → a ≠ ds ∧ b ≠ ds) :
    aU w (bC d a b) ∨ cN u w (bC d a b):=by
  have rz:aU w zero:=Or.inr (fun h=>h.1 rfl)
  have ro:aU w ds:=Or.inr (fun h=>h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩:=fJ a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩:=fJ b
  by_cases he:a = b
  · subst b
    left
    rcases aO hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases cW ha with rfl | rfl | ⟨ham,hap⟩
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
  rcases cW hb with rfl | rfl | ⟨hbm,hbp⟩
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
theorem dT (a:aM):cB true a ≠ ds:=by
  intro h
  have:=kY a
  rw [h,bt] at this
  exact Bool.noConfusion this
theorem eU {u w a b} (d:Bool) (ha:cO u w a) (hb:cO u w b) :
    cO u w (bX d a b) ∨ cN u w (cB u (bX d a b)):=by
  cases u
  · have e:bX d a b = bC (if d then 1 else 0) a b:=by cases d <;> rfl
    have h:=gO (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h=>Bool.noConfusion h)
    unfold cO
    simp only [iD] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩:=iE d a b
    unfold cO
    rw [eq]
    exact gO e (Or.inr ⟨rfl,he⟩) ha hb (fun _=>⟨dT a,dT b⟩)
theorem bY {u w} {v:aM} (h:v = zero ∨ v = ds):cO u w v:=by
  refine Or.inr fun hp => ?_
  have:=gI hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma dd {u} (w:List aM) (i:Nat):cO u (w.map (cB u)) (w.getD i zero):=by
  simp only [List.getD_eq_getElem?_getD]
  cases h:w[i]? with
  | none=>exact bY (Or.inl rfl)
  | some a=>exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem j9 {w a} (h:cO true w a):cO true w (gl a):=by
  unfold cO
  rwa [ib]
def aW (g:Gate):Bool:=match g.op with
  | .not=>true
  | _=>false
private lemma iP (u:Bool) (w:List aM) (g:Gate)
    (h:g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono:u = false → aW g = false) :
    cO u (w.map (cB u)) (gv w g) ∨ (aW g = false ∧ cN u (w.map (cB u)) (cB u (gv w g))):=by
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩:=h
  have prim (d:Bool):cO u (w.map (cB u)) ((l.map (fun i=>w.getD i zero)).foldr (bX d) (if d then zero else ds)) ∨
      cN u (w.map (cB u)) (cB u ((l.map (fun i=>w.getD i zero)).foldr (bX d) (if d then zero else ds))):=by
    have unit (v:aM):bX d v (if d then zero else ds) = v:=by
      apply ba
      intro i
      cases d <;> [simp only [ite_false,Bool.false_eq_true,bT,bt,Bool.and_true];simp only [ite_true,bT,bd,Bool.or_false]]
    cases l with
    | nil=>exact Or.inl (bY (by cases d <;> [exact Or.inr rfl;exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (dd w i)
      | cons j l =>
        cases l with
        | cons a l=>simp only [List.length_cons] at hl;omega
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact eU d (dd w i) (dd w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h=>⟨rfl,h⟩)
  · exact (prim true).imp id (fun h=>⟨rfl,h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil=>exact bY (Or.inr (by simp only [gv,List.map_nil,List.headD_nil,j5]))
    | cons i l=>exact j9 (dd w i)
private lemma eV {u aF} {w:List aM} {z:aM} {k S c} (h:Live u aF k S)
    (hz:aU w z ∨ (c = 1 ∧ cN u w z)) (sub : ∀ a ∈ S,a ∈ w ++ [z]) :
    ∃ k' S',k' ≤ k + c ∧ Live u aF k' S' ∧ ∀ a ∈ S',a ∈ w:=by
  by_cases hm:z ∈ S
  · by_cases hw:z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu:a ∈ w ∨ a = z:=List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp:=dE h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U:=S.erase (bC d a b)
        have ht:Live u aF k (insert (bC d a b) U):=(Finset.insert_erase hm).symm ▸ h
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
private lemma kh {u aF} (gs:List Gate) (w:List aM)
    (legal : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono:u = false → ∀ g ∈ gs,aW g = false)
    (hp:aL aF) (hout:aF ∈ (bQ gs w).map (cB u)) :
    ∃ k S,k ≤ gs.countP (fun g => !aW g) ∧ Live u aF k S ∧ ∀ a ∈ S,a ∈ w.map (cB u):=by
  induction gs generalizing w with
  | nil=>exact ⟨0,{aF},Nat.zero_le _,Live.stop hp,fun a ha=>by rw [Finset.mem_singleton.mp ha];exact hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩:=ih (w ++ [gv w g]) (fun a ha=>legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha=>mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep:=iP u w g (legal g (List.mem_cons_self ..)) (fun hu=>mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : aU (w.map (cB u)) (cB u (gv w g)) ∨
        ((if aW g then 0 else 1) = 1 ∧ cN u (w.map (cB u)) (cB u (gv w g))) :=
      rep.imp id (fun h=>⟨by simp only [h.1,Bool.false_eq_true,ite_false],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩:=eV ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn:aW g <;> simp only [hn,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] at hl ⊢ <;> omega
private lemma iK (i) (w:List aM) (j:Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero):=by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none=>exact (bd _).symm
  | some a=>rfl
private lemma k4 (i) (g:Gate) (w:List aM)
    (hg:g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j=>(w.map (bit i)).getD j false):=by
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [gv,iK]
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
      change bit i (gl zero) = !false
      rw [cu,bd]
    | cons a l=>exact cu _ _
private lemma ff (gs:List Gate) (i) (w:List aM)
    (hg : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) :
    (bQ gs w).map (bit i) =
    gs.foldl (fun (l:List Bool) g=>l ++ [g.op.eval (g.inputs.map fun j=>l.getD j false)]) (w.map (bit i)):=by
  induction gs generalizing w with
  | nil=>rfl
  | cons g gs ih =>
    change (bQ gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha=>hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,k4 i g w (hg g (List.mem_cons_self ..))]
abbrev aB (R:Type):=R → Bool
def fH {R} (a:aB R):aB R:=fun r => !(a r)
def aJ {R} (isOr:Bool) (a b:aB R):aB R :=
  if isOr then fun r=>a r || b r else fun r=>a r && b r
def dv {R} (d:Nat) (a b:aB R):aB R :=
  if d = 0 then aJ false a b else if d = 1 then aJ true a b else
    if d = 2 then aJ false a (fH b) else aJ false (fH a) b
def aq {R} (a:aB R):Prop := ∃ b:Bool,a = fun _=>b
noncomputable def bP {R} (a:aB R):Nat:=by
  classical exact if aq a then 1 else 0
noncomputable def d0 {R} (xs:List (aB R)):Nat:=(xs.map bP).sum
def O {R} (u:Bool) (k3:List (aB R)) (v:aB R):Prop :=
  v ∈ k3 ∨ aq v ∨ (u = true ∧ fH v ∈ k3)
def el {R} (u:Bool) (k3 xs:List (aB R)) := ∀ a ∈ xs,O u k3 a
def Reach {R} (u:Bool) (ak:List (aB R)):Nat → List (aB R) → Prop
  | 0,b=>b = ak
  | p + 1,c => ∃ (op:Bool) (ag:List (aB R)) (a b:aB R),Reach u ak p ag ∧ O u ag a ∧
      O u ag b ∧ c = aJ op a b :: ag
theorem Reach.start {R u} {ak:List (aB R)}:Reach u ak 0 ak:=rfl
theorem Reach.two {R u} {ak:List (aB R)} {p ag a b} (op:Bool) (h:Reach u ak p ag)
    (ha:O u ag a) (hb:O u ag b):Reach u ak (p + 1) (aJ op a b :: ag) :=
  ⟨op,ag,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {ak:List (aB R)} {bh : ∀ p ag,Reach u ak p ag → Prop}
    (start:bh 0 ak Reach.start)
    (two : ∀ {p ag a b} (op:Bool) (h:Reach u ak p ag) (ha:O u ag a)
      (hb:O u ag b),bh p ag h →
      bh (p + 1) (aJ op a b :: ag) (Reach.two op h ha hb))
    {p ag} (h:Reach u ak p ag):bh p ag h:=by
  induction p generalizing ag with
  | zero=>obtain rfl:=h;exact start
  | succ p ih=>obtain ⟨op,ag,a,b,h,ha,hb,rfl⟩:=h;exact two op h ha hb (ih h)
def aK {α:Type} (rI:Bool) (x:α) (xs:List α):=if rI then x :: xs else xs
def Run {R} (u:Bool) (bz:aB R):Nat → List (aB R) → Prop
  | 0,zs=>List.Perm [bz] zs
  | s + 1,zs => ∃ (op:Nat) (ka kb:Bool) (a b:aB R) (an:List (aB R)),aN u op ∧ (a :: b :: an).Perm zs ∧
      Run u bz s (dv op a b :: aK ka a (aK kb b an))
theorem Run.stop {R u} {bz:aB R}:Run u bz 0 [bz]:=List.Perm.refl _
theorem Run.perm {R u} {bz:aB R} {s:Nat} {xs zs:List (aB R)} (p:xs.Perm zs)
    (h:Run u bz s xs):Run u bz s zs:=by
  cases s with
  | zero=>exact List.Perm.trans h p
  | succ s=>obtain ⟨op,ka,kb,a,b,an,hd,q,h⟩:=h;exact ⟨op,ka,kb,a,b,an,hd,q.trans p,h⟩
theorem Run.two {R u} {bz:aB R} {s:Nat} {a b:aB R} {an:List (aB R)} (op:Nat) (hd:aN u op) (ka kb:Bool)
    (h:Run u bz s (dv op a b :: aK ka a (aK kb b an))):Run u bz (s + 1) (a :: b :: an) :=
  ⟨op,ka,kb,a,b,an,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {bz:aB R} {bh : ∀ s ws,Run u bz s ws → Prop}
    (stop:bh 0 [bz] Run.stop)
    (perm : ∀ {s xs zs} (p:List.Perm xs zs) (h:Run u bz s xs),bh s xs h → bh s zs (Run.perm p h))
    (two : ∀ {s a b an} (op:Nat) (hd:aN u op) (ka kb:Bool) (h:Run u bz s (dv op a b :: aK ka a (aK kb b an))),
      bh s _ h → bh (s + 1) (a :: b :: an) (Run.two op hd ka kb h))
    {s ws} (h:Run u bz s ws):bh s ws h:=by
  induction s generalizing ws with
  | zero=>exact perm h Run.stop stop
  | succ s ih=>obtain ⟨op,ka,kb,a,b,an,hd,p,h⟩:=h;exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem co {R} (a:aB R) (xs):d0 (a :: xs) = bP a + d0 xs:=by simp only [d0,List.map_cons,List.sum_cons]
theorem ez {R} (a:aB R) (xs) (k:Bool):d0 xs ≤ d0 (aK k a xs):=by
  cases k;exact Nat.le_refl _;exact Nat.le_add_left ..
theorem bR {R} {a:aB R} (h:aq a):aq (fH a):=by obtain ⟨v,rfl⟩:=h;exact ⟨!v,rfl⟩
theorem cl {R} (a:aB R):fH (fH a) = a:=by funext r;simp only [fH,Bool.not_not]
theorem fK {R} (a:aB R):bP (fH a) = bP a:=by
  have:aq (fH a) ↔ aq a:=⟨fun h=>cl a ▸ bR h,bR⟩
  by_cases h:aq a
  · simp only [bP,h,this.mpr h,ite_true]
  · simp only [bP,h,show ¬aq (fH a) from fun x=>h (this.mp x),ite_false]
theorem bB {R u} {ag:List (aB R)} {a} (hu:u = true) (h:O u ag a):O u ag (fH a):=by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(cl a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (bR h))
  · exact Or.inl h
theorem ep {R} {a b:aB R} (op) (h:aq a) (g:aq b):aq (aJ op a b):=by
  obtain ⟨v,rfl⟩:=h;obtain ⟨w,rfl⟩:=g;cases op <;> exact ⟨_,rfl⟩
theorem es {R u} (op) {a b:aB R} {ag}
    (h:aq a ∨ aq b) (ha:O u ag a) (hb:O u ag b):O u ag (aJ op a b):=by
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
theorem bo {R u} {ag v} (w:aB R) (h:O u ag v):O u (w :: ag) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem gn {R u} (ak:List (aB R)) {p ag a b} (op) (hp:Reach u ak p ag)
    (ha:O u ag a) (hb:O u ag b) :
    ∃ q aA,Reach u ak q aA ∧ O u aA (aJ op a b) ∧
      (∀ v,O u ag v → O u aA v) ∧ q + bP a + bP b ≤ p + 1 + bP (aJ op a b):=by
  classical
  by_cases c:aq a ∨ aq b
  · refine ⟨p,ag,hp,es op c ha hb,fun _ h=>h,?_⟩
    by_cases ca:aq a <;> by_cases cb:aq b
    · simp only [bP,ca,cb,ep op ca cb,ite_true];omega
    · simp only [bP,ca,cb,ite_true,ite_false];omega
    · simp only [bP,ca,cb,ite_true,ite_false];omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬aq a:=fun h=>c (Or.inl h)
    have cb : ¬aq b:=fun h=>c (Or.inr h)
    refine ⟨p + 1,_,Reach.two op hp ha hb,Or.inl (List.mem_cons_self ..),fun _ h=>bo _ h,?_⟩
    simp only [bP,ca,cb,ite_false];omega
theorem d6 {R u} {ag:List (aB R)} {d a b} (hd:aN u d) (ha:O u ag a) (hb:O u ag b) :
    ∃ op x y,dv d a b = aJ op x y ∧ O u ag x ∧ O u ag y ∧ bP x = bP a ∧ bP y = bP b:=by
  rcases aO hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,fH b,rfl,ha,bB hu hb,rfl,fK b⟩
  · exact ⟨false,fH a,b,rfl,bB hu ha,hb,fK a,rfl⟩
theorem fL {R u} (ak:List (aB R)) {p ag a b} (d) (hd:aN u d) (hp:Reach u ak p ag)
    (ha:O u ag a) (hb:O u ag b) :
    ∃ q aA,Reach u ak q aA ∧ O u aA (dv d a b) ∧
      (∀ v,O u ag v → O u aA v) ∧ q + bP a + bP b ≤ p + 1 + bP (dv d a b):=by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩:=d6 hd ha hb
  rw [e,← cx,← cy]
  exact gn ak op hp hx hy
theorem dg {α:Type} {k:Bool} {x a:α} {xs} (h:x ∈ aK k a xs):x = a ∨ x ∈ xs:=by
  cases k;exact Or.inr h;exact List.mem_cons.mp h
theorem dC {R u} {bz:aB R} (nc : ¬aq bz) {s ws}
    (h:Run u bz s ws) (ak:List (aB R)) {p ag}
    (hp:Reach u ak p ag) (hs:el u ag ws) :
    ∃ q aA,Reach u ak q aA ∧ O u aA bz ∧ q + d0 ws ≤ p + s:=by
  classical
  induction h using Run.ind generalizing p ag with
  | stop=>exact ⟨p,ag,hp,hs _ (List.mem_cons_self ..),by simp only [d0,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,bP,nc,ite_false];omega⟩
  | perm eq _ ih =>
    have iQ:el u ag _:=fun v hv=>hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩:=ih hp iQ
    exact ⟨q,W,hW,hv,by simpa only [d0,← (eq.map bP).sum_eq] using hl⟩
  | @two s a b an op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩:=fL ak op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht:el u T (dv op a b :: aK ka a (aK kb b an)):=by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v;apply hs
        rcases dg hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (dg hh))
    obtain ⟨q,W,hW,hv,hl⟩:=ih hT ht
    have dY:=ez a (aK kb b an) ka
    have hlen' := ez b an kb
    rw [co] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [co,co]
    omega
def aj (a:aM):aB aV:=fun r=>bit r a
def bO (f:aB aV):aM:=(BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bk (f:aB aV) (r:aV):bit r (bO f) = f r:=by
  simp only [bit,bO,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn,r.isLt,dite_true,Option.getD_some]
theorem ck (v:aM):bO (aj v) = v:=by
  apply BitVec.eq_of_getLsbD_eq;intro j hj;exact bk (aj v) ⟨j,hj⟩
theorem et (f:aB aV):aj (bO f) = f:=by funext r;exact bk f r
theorem kZ (a:aM):aj (gl a) = fH (aj a):=by funext r;exact cu _ _
theorem ic (d:Nat) (a b:aM):aj (bC d a b) = dv d (aj a) (aj b):=by
  funext r;simp only [aj,cc,dv];split_ifs <;> rfl
theorem fP {α β:Type} (f:α → β) (d:Bool) (a:α) (l:List α) :
    (aK d a l).map f = aK d (f a) (l.map f):=by cases d <;> rfl
theorem cJ {α:Type} (k:Bool) (a:α) (l:List α)
    (hn:l.Nodup) (ha:a ∉ l):(aK k a l).Nodup:=by cases k;exact hn;exact List.nodup_cons.mpr ⟨ha,hn⟩
theorem de (k:Bool) (a:aM) (l:List aM) :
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
theorem fN {u} {T:aM} {k S} (h:Live u T k S) (v:List aM)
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
    have bm:=cJ kb b an hr br
    have am:a ∉ mid:=by
      cases h:kb
      · dsimp only [mid,aK];rw [h];exact ar
      · dsimp only [mid,aK];rw [h];intro hm;exact (List.mem_cons.mp hm).elim hab ar
    have nd:=cJ ka a mid bm am
    have ht:tail.toFinset = U:=by
      change (aK ka a (aK kb b an)).toFinset = U
      rw [de,de,er]
      exact cd a b U
    have hf:bC d a b ∉ tail:=fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress:=ih (bC d a b :: tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by rw [List.toFinset_cons,ht])
    change Run _ _ _ ((bC d a b :: aK ka a (aK kb b an)).map aj) at progress
    rw [List.map_cons,fP,fP,ic] at progress
    have perm:(a :: b :: an).Perm v:=by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm=>(List.mem_cons.mp hm).elim hab ar,List.nodup_cons.mpr ⟨br,hr⟩⟩) hv
      rw [List.toFinset_cons,List.toFinset_cons,er,eqv]
      ext j
      simp only [Finset.mem_insert,Finset.mem_erase]
      exact ⟨fun h=>h.elim (fun ha' => Or.inl ha') (fun h=>h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h=>Or.inr (Or.inr h.2.2))),
             fun h=>h.elim (fun ha' => Or.inl ha') (fun h=>h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj=>if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb',ha',hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem iG (f:aB aV):bO (fH f) = gl (bO f):=by
  rw [← ck (gl (bO f)),kZ,et]
theorem gi (d:Bool) (f g:aB aV):bO (aJ d f g) = bX d (bO f) (bO g):=by
  apply ba;intro r;rw [bk,bT,bk,bk];cases d <;> rfl
theorem ch {u} {ag:List (aB aV)} {a} (h:O u ag a) :
    cO u ((ag.map bO).map (cB u)) (bO a):=by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply bY
    cases b
    · exact Or.inl (ba fun i=>(bk _ i).trans (bd i).symm)
    · exact Or.inr (ba fun i=>(bk _ i).trans (bt i).symm)
  · have:=iG a
    refine Or.inl ?_
    rw [← ib,← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem ej {u} {ak:List (aB aV)} {p ag}
    (h:Reach u ak p ag) {T k S} (run:Live u T k S)
    (sub : ∀ a ∈ S,a ∈ (ag.map bO).map (cB u)) :
    ∃ l V,l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V,a ∈ (ak.map bO).map (cB u):=by
  induction h using Reach.ind generalizing k S with
  | start=>exact ⟨k,S,by omega,run,sub⟩
  | @two p ag a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,gi] at sub
    have rep:=eU d (ch ha) (ch hb)
    obtain ⟨k',S',hk,run',sub'⟩:=eV (c:=1) run (rep.imp id (fun h=>⟨rfl,h⟩))
      (fun a hm=>(List.mem_cons.mp (sub a hm)).elim (fun e=>List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l,V,hl,hr,hs⟩:=ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def aY (a:aM):Bool := !(bit 0 a)
theorem ia {u} {w:List aM} (h:w.all aY = true):w.map (cB u) = w:=by
  have e:w.map (cB u) = w.map id:=by
    apply List.map_congr_left
    intro a ha
    exact gF (by have hw:=List.all_eq_true.mp h a ha;simp only [aY,Bool.not_eq_true'] at hw;exact hw)
  rw [e,List.map_id]
theorem gJ {u} {ak:List aM} {p ag T} (hp:aL T) (nT:aY T = true) (nR:ak.all aY = true)
    (h:Reach u (ak.map aj) p ag) (hit:O u ag (aj T)) :
    ∃ k S,k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S,a ∈ ak:=by
  have hm:=ch hit
  rw [ck] at hm
  unfold cO at hm
  rw [gF (by simp only [aY,Bool.not_eq_true'] at nT;exact nT)] at hm
  have mem:=hm.resolve_right (fun hn=>hn hp)
  obtain ⟨l,V,hl,hr,hs⟩:=ej h (Live.stop hp) (fun a ha=>by rw [Finset.mem_singleton.mp ha];exact mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e:(ak.map aj).map bO = ak:=by simp only [List.map_map,Function.comp_def,ck,List.map_id']
  rw [e,ia nR] at hs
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
theorem dp {u T k S} (h:Live u T k S) (ak:List aM) (a:aM)
    (sub : ∀ v ∈ S,v ∈ ak) (r s:aV) (diff:bit r T ≠ bit s T)
    (isolated : ∀ v ∈ ak,v ≠ a → bit r v = bit s v):a ∈ S:=by
  obtain ⟨v,hv,hd⟩:=bN h diff
  by_cases veq:v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem cQ {u T k S} (h:Live u T k S) (none:u = false) {r s:aV}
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
def lc (u:Bool) (ak:List aM) (T:aM) (L:Nat):Prop :=
  ∀ p ag,Reach u (ak.map aj) p ag → O u ag (aj T) → L ≤ p
def ao (u:Bool) (T:aM) (cap:Nat) (S:Finset aM):Prop := ∀ k,k ≤ cap → ¬Live u T k S
def dt (T:aM) (ak:List aM) (a:aM):Prop :=
  ∃ r s:aV,bit r T ≠ bit s T ∧ ∀ v ∈ ak,v ≠ a → bit r v = bit s v
theorem dx {u ak T L} (hp:aL T) (nT:aY T = true) (nR:ak.all aY = true)
    (essential : ∀ a ∈ ak,dt T ak a)
    (noRun:ao u T L ak.toFinset):lc u ak T (L + 1):=by
  intro p ag h ha
  obtain ⟨k,S,hk,run,hs⟩:=gJ hp nT nR h ha
  have he:ak.toFinset = S:=by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩:=essential _ hm
    exact dp run ak a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem bV {v:aM} (hv:aL v) : ¬aq (aj v):=by
  rintro ⟨b,h⟩
  have hr:cO false [] v:=by
    apply bY
    cases b
    · exact Or.inl (ba fun i=>(congrFun h i).trans (bd i).symm)
    · exact Or.inr (ba fun i=>(congrFun h i).trans (bt i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a:Nat):aM:=BitVec.ofNat 64 a
def bD:Nat:=18446744073709551615
def fE (w p:Nat):Bool:=Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem gN (w p:Nat):fE w p = w.testBit p:=by
  unfold fE
  rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
def fF (w m:Nat):Bool := !(Nat.beq (Nat.land w m) 0)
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
theorem aG (a b i:Nat):(Nat.land a b).testBit i = (a.testBit i && b.testBit i):=Nat.testBit_and ..
theorem bE (a b i:Nat):(Nat.lor a b).testBit i = (a.testBit i || b.testBit i):=Nat.testBit_or ..
theorem cG (a b i:Nat):(Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i):=Nat.testBit_xor ..
theorem kX {a b:Nat} (h:a ≠ b):Nat.beq a b = false:=by
  cases e:Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem cg (w p:Nat):fF w (Nat.pow 2 p) = w.testBit p:=by
  unfold fF
  cases hw:w.testBit p
  · have hz:Nat.land w (Nat.pow 2 p) = 0:=Nat.eq_of_testBit_eq fun i=>by
      rw [aG,show Nat.pow 2 p = 2 ^ p from rfl,Nat.testBit_two_pow,Nat.zero_testBit]
      by_cases hi:p = i
      · subst hi;rw [hw];rfl
      · simp only [hi,decide_false,Bool.and_false]
    rw [hz];rfl
  · have hnz:Nat.land w (Nat.pow 2 p) ≠ 0:=by
      intro hz
      have htb:=congrArg (fun z=>z.testBit p) hz
      rw [aG,show Nat.pow 2 p = 2 ^ p from rfl,Nat.testBit_two_pow,decide_eq_true rfl,Bool.and_true,hw,Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [kX hnz];rfl
theorem iI (o a b:Nat):W (nb o a b) = bC o (W a) (W b):=by
  apply ba;intro r;rw [cc,aC,aC,aC]
  by_cases h0:o = 0
  · subst h0;exact aG a b _
  by_cases h1:o = 1
  · subst h1;exact bE a b _
  by_cases h2:o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [cG,aG];cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb;rw [kX h0,kX h1,kX h2];simp only [Bool.cond_false,h0,h1,h2,ite_false]
    rw [cG,aG];cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem iL (u:Bool) (o:Nat) (h:(u || Nat.blt o 2) = true) : ∃ e,aN u e ∧ ∀ a b,bC o a b = bC e a b:=by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _=>rfl⟩;simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h:o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _=>rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0:o ≠ 0:=by omega
      have h1:o ≠ 1:=by omega
      have h2:o ≠ 2:=by omega
      simp only [bC,h0,h1,h2,Nat.reduceEqDiff,ite_false]
theorem nL:W bD = ds:=by
  apply ba;intro r;rw [aC,bt];revert r;decide +kernel
theorem ld {a b:Nat} (ha:a < 2 ^ 64) (hb:b < 2 ^ 64) (h:W a = W b):a = b:=by
  have:=congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def bi (R:List Nat):List aM:=R.map fun i=>W (xN i)
def ij (u:Bool) (R:List Nat) (T L:Nat):Prop:=lc u (bi R) (W T) L
def bq (T:Nat) (R:List Nat) (E:List (Nat × Nat × Nat)):Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (bi R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e=>decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i=>i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev oM (T:Nat) (R:List Nat):Prop :=
  T < 2 ^ 64 ∧ aY (W T) = true ∧ (bi R).Nodup ∧ (bi R).all aY = true ∧
  (∀ a ∈ bi R,dt (W T) (bi R) a) ∧ aL (W T)
theorem bS {T R E} (h:bq T R E = true):oM T R:=by
  simp only [bq,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩:=h
  have ess : ∀ a ∈ bi R,dt (W T) (bi R) a:=by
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
theorem oQ {u T R E K} (hB:bq T R E = true) (h:ao u (W T) K (bi R).toFinset) :
    ij u R T (K + 1):=by
  have b:=bS hB
  exact dx b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem eZ : ∀ (i:Fin 6) (q:Fin 64),(xN i.val).testBit q.val = q.val.testBit i.val:=by
  intro i;fin_cases i <;> decide +kernel
def be (ws:List aM) (a b:aM) (d:Nat) (ka kb:Bool):List aM :=
  bC d a b :: aK ka a (aK kb b ((ws.erase a).erase b))
theorem ex {l:List aM} (h:l.Nodup) (a:aM):(l.erase a).toFinset = l.toFinset.erase a:=by
  ext x;simp only [List.mem_toFinset,h.mem_erase_iff,Finset.mem_erase]
theorem im {u} {T:aM} {cap:Nat} {ws:List aM} (hn:ws.Nodup) (out:T ∉ ws)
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
    have hz:=dE tail _ (Finset.mem_insert_self _ _)
    let ka:=decide (a ∈ U)
    let kb:=decide (b ∈ U)
    let an:=(ws.erase a).erase b
    have er:an.toFinset = (ws.toFinset.erase a).erase b:=by
      rw [show an = (ws.erase a).erase b by rfl,ex (hn.erase _) b,ex hn a]
    have her:((insert a (insert b U)).erase a).erase b = (U.erase a).erase b:=by
      ext j;simp only [Finset.mem_erase,Finset.mem_insert]
      exact ⟨fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,hj.elim (fun h=>absurd h haj) (fun h=>h.elim (fun h=>absurd h hbj) id)⟩,
             fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,Or.inr (Or.inr hj)⟩⟩
    have ke:(aK ka a (aK kb b an)).toFinset = U:=by
      rw [de,de,er,he,her]
      exact cd a b U
    have rn:an.Nodup:=(hn.erase _).erase _
    have ar:a ∉ an:=fun h=>(hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br:b ∉ an:=(hn.erase a).not_mem_erase
    have nk:=cJ kb b an rn br
    have ax:a ∉ aK kb b an:=by cases hkb:kb;exact ar;simp only [aK,ite_true,List.mem_cons,not_or];exact ⟨hab,ar⟩
    have nd:(be ws a b d ka kb).Nodup:=by
      refine List.nodup_cons.mpr ⟨?_,cJ ka a _ nk ax⟩
      intro h;exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq:(be ws a b d ka kb).toFinset = insert (bC d a b) U:=by
      change (bC d a b :: aK ka a (aK kb b an)).toFinset = _;rw [List.toFinset_cons,ke]
    have sc:=iu tail
    have len:(be ws a b d ka kb).length ≤ cap:=by rw [← List.toFinset_card_of_nodup nd,eq];omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def fA (u:Bool) (o:Nat):Bool:=u || Nat.blt o 2
def bl (b:Bool):Nat:=bif b then 1 else 0
def bG (an:List Nat) (a b z:Nat) (ka kb:Bool):List aM:=W z :: aK ka (W a) (aK kb (W b) (an.map W))
def mem1 (z:Nat) (l:List Nat):Bool:=l.any fun x=>Nat.beq x z
def bg (an:List Nat) (a b z:Nat) (ka kb:Bool):List Nat :=
  z :: (bif ka then a :: (bif kb then b :: an else an) else bif kb then b :: an else an)
theorem d8 (an:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((bg an a b z ka kb).map W).toFinset = (bG an a b z ka kb).toFinset:=by
  ext v;cases ka <;> cases kb <;> simp only [bg,bG,aK,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,List.mem_map]
theorem gr (an:List Nat) (a b z:Nat) (ka kb:Bool) :
    (bg an a b z ka kb).length = (bG an a b z ka kb).length:=by
  cases ka <;> cases kb <;> simp only [bg,bG,aK,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.length_cons,List.length_map]
theorem gt {an:List Nat} {a b z x:Nat} {ka kb:Bool} (hx:x ∈ bg an a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ an:=by
  cases ka <;> cases kb <;> simp only [bg,Bool.cond_false,Bool.cond_true,List.mem_cons] at hx
  · exact hx.elim (fun h=>Or.inl h) (fun h=>Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h)))))
theorem it {an:List Nat} {a b z:Nat} {ka kb:Bool} (nk:(bG an a b z ka kb).Nodup) :
    ((bg an a b z ka kb).map W).Nodup:=by
  apply List.dedup_eq_self.mp;apply (List.dedup_sublist _).eq_of_length
  have c1:((bg an a b z ka kb).map W).toFinset.card = (bG an a b z ka kb).length:=by
    rw [d8,List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1;rw [c1,List.length_map,gr]
def rc:List α → Nat → Option α
  | [],_=>none
  | x :: _,0=>some x
  | _ :: xs,n + 1=>rc xs n
theorem fy : ∀ {l:List α} {n:Nat} {x:α},rc l n = some x → x ∈ l
  | [],_,_,h=>by cases h
  | _ :: _,0,_,h=>by cases h;exact List.mem_cons_self ..
  | _ :: _,_ + 1,_,h=>List.mem_cons_of_mem _ (fy h)
def nM:List Nat → Bool
  | []=>true
  | [x]=>Nat.blt x (2 ^ 64)
  | x :: y :: l=>Nat.blt x y && nM (y :: l)
theorem iJ {l:List Nat} (h:nM l = true):l.Pairwise (· < ·) ∧ ∀ x ∈ l,x < 2 ^ 64:=by
  induction l with
  | nil=>exact ⟨List.Pairwise.nil,fun _ h=>by cases h⟩
  | cons x l ih =>
    cases l with
    | nil=>simp only [nM,Nat.blt_eq] at h;exact ⟨List.pairwise_singleton _ _,fun v hv=>by rw [List.mem_singleton.mp hv];exact h⟩
    | cons y l =>
      simp only [nM,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩:=ih h.2
      have hy:=List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_,i1⟩,fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
theorem ik {l:List Nat} (h:nM l = true):l.Nodup ∧ (l.map W).Nodup:=by
  obtain ⟨h1,h2⟩:=iJ h
  have nd:l.Nodup:=h1.imp (fun h=>Nat.ne_of_lt h)
  refine ⟨nd,nd.map_on fun x hx y hy e=>ld (h2 x hx) (h2 y hy) e⟩
def cr (u:Bool) (T k:Nat) (Ws:List (List Nat)):Prop :=
  ∀ s ∈ Ws,ao u (W T) k (s.map W).toFinset
theorem gm (u T k):cr u T k []:=fun _ h=>by cases h
theorem eo {u T k D1 D2} (h1:cr u T k D1) (h2:cr u T k D2):cr u T k (D1 ++ D2):=by
  intro st hst;rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
private lemma bn {z:Nat} {s:List Nat} (hnot0:W z ≠ zero) (hnot1:W z ≠ ds) (hfresh:W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z bD || mem1 z s) = false:=by
  cases h:Nat.beq z 0 || Nat.beq z bD || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0];rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf];exact nL))
    · obtain ⟨y,hy,e⟩:=List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e];exact List.mem_map_of_mem hy))
theorem af {u R T E K W'} (hB:bq T R E = true) (hI:cr u T K W')
    (h:W'.contains (R.map xN) = true):ij u R T (K + 1):=by
  apply oQ hB
  simp only [List.contains_eq_mem,decide_eq_true_eq] at h
  have:=hI (R.map xN) h
  simpa only [bi,List.map_map,Function.comp_def] using this
def ai {R S:Type} (rows:S → R) (a:aB R):aB S:=fun r=>a (rows r)
theorem ew {R S:Type} (rows:S → R) (k:Bool) (a:aB R) (ws) :
    (aK k a ws).map (ai rows) = aK k (ai rows a) (ws.map (ai rows)):=by cases k <;> rfl
theorem cX {R S:Type} (rows:S → R) (d) (a b:aB R) :
    ai rows (dv d a b) = dv d (ai rows a) (ai rows b):=by unfold dv;split_ifs <;> rfl
theorem fB {R S:Type} {u} (rows:S → R) {bz s ws} (h:Run u bz s ws) :
    Run u (ai rows bz) s (ws.map (ai rows)):=by
  induction h using Run.ind with
  | stop=>exact Run.stop
  | perm p _ ih=>exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih=>simp only [List.map_cons,ew,cX] at ih ⊢;exact Run.two op hd ka kb ih
theorem d1 {R S:Type} {u} (rows:S → R) {bz s ws} (h:Run u bz s ws)
    (nc : ¬aq (ai rows bz)) {ak:List (aB S)} {p ag L}
    (hp:Reach u ak p ag) (hs:el u ag (ws.map (ai rows)))
    (hl : ∀ q bs,Reach u ak q bs → O u bs (ai rows bz) → L ≤ q) :
    L + d0 (ws.map (ai rows)) ≤ p + s:=by
  obtain ⟨q,bs,hq,ht,hle⟩:=dC nc (fB rows h) ak hp hs
  have hqle:=hl q bs hq ht
  omega
abbrev ac:=Nat × Nat × List Nat × Bool
def cH (u:Bool) (R:List Nat) (T:Nat) (s:ac):Prop :=
  (∃ (f:aV → aV) (ak:List aM),(∀ r,bit (f r) (W s.1) = true) ∧
    (∀ a ∈ bi R,O u (ak.map aj) (ai f (aj a))) ∧
    ¬aq (ai f (aj (W T))) ∧
    ∀ p ag,Reach u (ak.map aj) p ag → O u ag (ai f (aj (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1,v ∈ R
def av (u:Bool) (d:Nat) (P:List Nat) (v:Nat):Bool :=
  let m:=Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x=>Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v:Nat):Nat :=
  let m:=Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def gg (d:Nat):List Nat → Nat
  | []=>0
  | v :: l=>Nat.add (cn d v) (gg d l)
def gu (u:Bool) (P:List Nat):List (Nat × Nat × Nat) → List Nat
  | []=>P
  | c :: cs=>gu u (bif fA u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def fM (d:Nat) (vs:List Nat):List Nat:=vs.map fun v=>Nat.land (xN v) d
abbrev RF (f:aV → aV) (v:Nat):aB aV:=ai f (aj (W v))
def PS (u:Bool) (f:aV → aV) (ag:List (aB aV)) (P:List Nat):Prop := ∀ v ∈ P,O u ag (RF f v)
theorem cF (f:aV → aV) (v:Nat) (r:aV):RF f v r = v.testBit (f r).val:=aC _ _
theorem d3 {f:aV → aV} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (v:Nat):RF f (Nat.land v d) = RF f v:=by
  funext r;have h:=dom r;rw [aC] at h;rw [cF,cF]
  have:(Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val):=Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem fC {f:aV → aV}:RF f 0 = fun _=>false:=by funext r;rw [cF];exact Nat.zero_testBit _
theorem kc {f:aV → aV} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true):RF f d = fun _=>true:=by funext r;exact dom r
theorem gM {f:aV → aV} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (m:Nat):RF f (Nat.xor d m) = fH (RF f m):=by
  funext r;have h:=dom r;rw [aC] at h;change RF f (Nat.xor d m) r = !(RF f m r);rw [cF,cF]
  have:(Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)):=Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem iN {f:aV → aV} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (v:Nat):cn d v ≤ bP (RF f v):=by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c:aq (RF f v):=by
      rw [← d3 dom v];rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,fC];exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,kc dom];exact ⟨true,rfl⟩
    simp only [bP,c,↓reduceIte];exact Nat.le_refl 1
theorem oN {u} {f:aV → aV} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {ag P v} (hP:PS u f ag P)
    (h:av u d P v = true):O u ag (RF f v):=by
  simp only [av,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true] at h
  rw [← d3 dom v]
  rcases h with (h | h) | ⟨x,hx,h | ⟨hu,h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h,fC];exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,kc dom];exact Or.inr (Or.inl ⟨true,rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h];exact hP x hx
  · have e:=hP x hx;rw [Nat.eq_of_beq_eq_true h,gM dom] at e
    have e' := bB hu e;rwa [cl] at e'
theorem j7 {u} {f:aV → aV} {ak ag p P} (o a b:Nat) (ho:fA u o = true) (hr:Reach u ak p ag) (hP:PS u f ag P)
    (ha:O u ag (RF f a)) (hb:O u ag (RF f b)) :
    ∃ aA,Reach u ak (p + 1) aA ∧ PS u f aA P ∧ O u aA (RF f (nb o a b)) ∧ ∀ v,O u ag v → O u aA v:=by
  obtain ⟨e,he,heq⟩:=iL u o ho
  have hn:RF f (nb o a b) = dv e (RF f a) (RF f b):=by unfold RF;rw [iI,heq,ic,cX]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩:=d6 (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv=>bo _ (hP v hv),?_,fun v hv=>bo _ hv⟩
  rw [hn,e1];exact Or.inl (List.mem_cons_self ..)
theorem gP {u} {f:aV → aV} {ag P} (hP:PS u f ag P) (i:Nat):O u ag (RF f (P.getD i 0)):=by
  rw [List.getD_eq_getElem?_getD]
  cases h:P[i]? with
  | none=>exact Or.inr (Or.inl ⟨false,fC⟩)
  | some a=>exact hP a (List.mem_of_getElem? h)
theorem iv {u} {f:aV → aV} {ak} (cs:List (Nat × Nat × Nat)) {ag p P} (hr:Reach u ak p ag)
    (hP:PS u f ag P) : ∃ aA,Reach u ak (p + cs.length) aA ∧ PS u f aA (gu u P cs):=by
  induction cs generalizing ag p P with
  | nil=>exact ⟨ag,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ aA,Reach u ak (p + 1) aA ∧ PS u f aA (bif fA u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P):=by
      cases ho:fA u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv=>bo _ (hP v hv)⟩
      · obtain ⟨aA,h1,h2,h3,_⟩:=j7 c.1 _ _ ho hr hP (gP hP c.2.1) (gP hP c.2.2)
        refine ⟨aA,h1,fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv];exact h3
    obtain ⟨aA,h1,this⟩:=big
    obtain ⟨out,o1,o2⟩:=ih h1 this
    exact ⟨out,by rw [List.length_cons,show p + (cs.length + 1) = p + 1 + cs.length by omega];exact o1,o2⟩
abbrev bU:=Nat × Nat × Nat × List Nat
def cI (u:Bool) (d v:Nat):Nat :=
  let nv:=Nat.xor d v
  if u && Nat.blt nv v then nv else v
def avD (u:Bool) (d:Nat) (P:List Nat) (m:Nat):Bool :=
  P.contains (cI u d m)
def cv (u:Bool) (d:Nat) (P:List Nat):List Nat → Nat → Option Nat
  | [],acc=>some acc
  | v :: vs,acc =>
    let m:=Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then cv u d P vs (Nat.add acc 1)
    else if avD u d P m then cv u d P vs acc
    else none
def dD (d:Nat) (ka:Bool) (a:Nat):Nat:=bif ka then cn d a else 0
def fd (u:Bool) (k:Nat) (an:List Nat) (a b z:Nat) (ka kb:Bool) (c:bU):Bool :=
  match cv u c.1 c.2.2.2 an 0 with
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
theorem cZ {u} {f:aV → aV} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {ag P} (hP:PS u f ag P) {v}
    (h:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    O u ag (RF f v):=by
  have hp:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) = true ∨
      avD u d P (Nat.land v d) = true:=by
    simpa only [Bool.or_eq_true] using h
  rcases hp with hc | ha
  · exact oN dom hP (by unfold av;dsimp only;rw [hc,Bool.true_or])
  · have hm:cI u d (Nat.land v d) ∈ P:=by
      simpa only [avD,List.contains_eq_mem,decide_eq_true_eq] using ha
    have got:=hP _ hm
    rw [← d3 dom v]
    unfold cI at got
    dsimp only at got
    split at got
    · rename_i hn
      rw [gM dom] at got
      simp only [Bool.and_eq_true] at hn
      have out:=bB hn.1 got
      rwa [cl] at out
    · exact got
theorem c6 {u} {f:aV → aV} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {ag P} (hP:PS u f ag P) :
    ∀ (l:List Nat) (acc s0:Nat),cv u d P l acc = some s0 →
      (∀ v ∈ l,O u ag (RF f v)) ∧ acc + gg d l = s0
  | [],acc,s0,h=>by
    simp only [cv,Option.some.injEq] at h
    exact ⟨fun _ hv=>(by cases hv),by rw [gg,Nat.add_zero];exact h⟩
  | v :: vs,acc,s0,h=>by
    unfold cv at h;dsimp only at h
    cases hc:Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc,Bool.false_eq_true,↓reduceIte] at h
      cases ha:avD u d P (Nat.land v d)
      · simp only [ha,Bool.false_eq_true,↓reduceIte] at h;cases h
      · simp only [ha,↓reduceIte] at h
        obtain ⟨ih1,ih2⟩:=c6 dom hP vs acc s0 h
        refine ⟨fun x hx => ?_,?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact cZ dom hP (by rw [ha,Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (gg d vs)) = s0
          rw [hc];simp only [Bool.cond_false,Nat.add_eq,Nat.zero_add];exact ih2
    · simp only [hc,↓reduceIte] at h
      obtain ⟨ih1,ih2⟩:=c6 dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_,?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact cZ dom hP (by rw [hc,Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (gg d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true,Nat.add_eq] at ih2 ⊢
        omega
theorem k8 {f:aV → aV} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (l:List Nat) :
    gg d l ≤ d0 (l.map (RF f)):=by
  induction l with
  | nil=>exact Nat.le_refl 0
  | cons v l ih=>rw [List.map_cons,co];exact Nat.add_le_add (iN dom v) ih
theorem ey {f:aV → aV} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (ka:Bool) (a:Nat) (l:List (aB aV)) :
    dD d ka a + d0 l ≤ d0 (aK ka (RF f a) l):=by
  cases ka
  · simp only [dD,aK,Bool.cond_false,Bool.false_eq_true,ite_false,Nat.zero_add,Nat.le_refl]
  · exact Nat.add_le_add_right (iN dom a) _
theorem gR (f:aV → aV) (an:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((bG an a b z ka kb).map aj).map (ai f) =
      RF f z :: aK ka (RF f a) (aK kb (RF f b) (an.map (RF f))):=by
  cases ka <;> cases kb <;> simp only [bG,aK,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.map_map,Function.comp_def,RF]
def kg (u:Bool) (_R:List Nat) (T:Nat) (c:bU):Prop :=
  ∃ (f:aV → aV) (ak:List aM) (ag:List (aB aV)),(∀ r,bit (f r) (W c.1) = true) ∧
    ¬aq (ai f (aj (W T))) ∧ Reach u (ak.map aj) c.2.2.1 ag ∧ PS u f ag c.2.2.2 ∧
    ∀ p ag,Reach u (ak.map aj) p ag → O u ag (ai f (aj (W T))) → c.2.1 ≤ p
theorem il {u R T c k an a b o ka kb} (hc:kg u R T c) (ho:fA u o = true)
    (nd:(bG an a b (nb o a b) ka kb).Nodup)
    (h:fd u k an a b (nb o a b) ka kb c = true) :
    ao u (W T) k (bG an a b (nb o a b) ka kb).toFinset:=by
  obtain ⟨f,ak,ag,dom,nc,hr,hP,lo⟩:=hc
  unfold fd at h
  cases hr0:cv u c.1 c.2.2.2 an 0 with
  | none=>rw [hr0] at h;exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h;dsimp only at h
    obtain ⟨h1,hs0⟩:=c6 dom hP an 0 s0 hr0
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
        (gg c.1 an + cn c.1 (nb o a b)) + (dD c.1 ka a + dD c.1 kb b):=by
      have e1:(bif cz then 1 else 0) = cn c.1 (nb o a b):=rfl
      have e2:(bif ka && ca then 1 else 0) = dD c.1 ka a:=by cases ka <;> rfl
      have e3:(bif kb && cb then 1 else 0) = dD c.1 kb b:=by cases kb <;> rfl
      rw [← hs0,e1,e2,e3];omega
    have key : ∃ q bank',Reach u (ak.map aj) q bank' ∧ PS u f bank' c.2.2.2 ∧ O u bank' (RF f (nb o a b)) ∧
        (∀ v,O u ag v → O u bank' v) ∧
        k + q < c.2.1 + ((gg c.1 an + cn c.1 (nb o a b)) + (dD c.1 ka a + dD c.1 kb b)):=by
      cases hz:cz || avD u c.1 c.2.2.2 mz
      · simp only [hz,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,Nat.blt_eq] at h
        obtain ⟨⟨ha',hb'⟩,hlt⟩:=h
        obtain ⟨aA,n1,n2,n3,n4⟩:=j7 o a b ho hr hP (cZ dom hP ha') (cZ dom hP hb')
        refine ⟨_,aA,n1,n2,n3,n4,?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz,↓reduceIte,Nat.blt_eq] at h
        refine ⟨_,ag,hr,hP,cZ dom hP hz,fun _ h=>h,?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q,bank',r1,r2,r3,hadv,r4⟩:=key
    intro k' hk run
    have supp:el u bank' (((bG an a b (nb o a b) ka kb).map aj).map (ai f)):=by
      rw [gR]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ aK kb (RF f b) (an.map (RF f)),O u bank' v:=by
        intro v hv
        cases kb
        · obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv;exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact cZ dom r2 (hkb rfl)
          · obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv;exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact cZ dom r2 (hka rfl)
        · exact kb' v hv
    have c9:=d1 f (fN run _ nd rfl) nc r1 supp lo
    rw [gR,co] at c9
    have m1:=ey dom ka a (aK kb (RF f b) (an.map (RF f)))
    have m2:=ey dom kb b (an.map (RF f))
    have m3:=k8 dom an
    have m4:=iN dom (nb o a b)
    omega
def aD (u:Bool) (Z:List ac) (c:Nat × List (Nat × Nat × Nat)):bU :=
  let s:=Z.getD c.1 (0,0,[],false)
  (s.1,s.2.1,c.2.length,(gu u (fM s.1 s.2.2.1) c.2).map (cI u s.1))
theorem fe {u d} {f:aV → aV} {ag P} (dom : ∀ r,bit (f r) (W d) = true)
    (hP:PS u f ag P):PS u f ag (P.map (cI u d)):=by
  intro v hv
  obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv
  unfold cI
  dsimp only
  split
  · rename_i hn
    rw [gM dom]
    simp only [Bool.and_eq_true] at hn
    exact bB hn.1 (hP x hx)
  · exact hP x hx
theorem al {u R T} {Z:List ac} {C:List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z,cH u R T s)
    (hC:C.all (fun c=>Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (aD u Z),kg u R T c:=by
  intro c hc
  obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hc
  have hi:q.1 < Z.length:=by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm:Z.getD q.1 (0,0,[],false) ∈ Z:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi];exact List.getElem_mem hi
  obtain ⟨⟨f,ak,dom,base,nc,lo⟩,hv⟩:=hZ _ hm
  have ps:PS u f (ak.map aj) (fM (Z.getD q.1 (0,0,[],false)).1 (Z.getD q.1 (0,0,[],false)).2.2.1):=by
    intro v hv'
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hv'
    rw [d3 dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨ag,b1,b2⟩:=iv q.2 (Reach.start (u:=u) (ak:=ak.map aj)) ps
  exact ⟨f,ak,ag,dom,nc,by simpa only [aD,Nat.zero_add] using b1,
    by simpa only [aD] using fe dom b2,lo⟩
def bx (f:aV → aV) (a:aM):=bO fun r=>bit (f r) a
theorem bc (f:aV → aV) (a:aM) (r:aV):bit r (bx f a) = bit (f r) a:=bk _ _
theorem gK (f:aV → aV) (d:Nat) (a b:aM):bx f (bC d a b) = bC d (bx f a) (bx f b):=by
  apply ba;intro r;simp only [bc,cc]
theorem gL (f:aV → aV) (onto:Function.Surjective f):Function.Injective (bx f):=by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩:=onto ⟨j,hj⟩
  have he:=congrArg (bit r) h
  change bit ⟨j,hj⟩ a = bit ⟨j,hj⟩ b
  rw [bc,bc,hr] at he
  exact he
theorem dA (f:aV → aV):bx f zero = zero ∧ bx f ds = ds:=by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bc f zero ⟨j,hj⟩).trans ((bd _).trans (bd ⟨j,hj⟩).symm)
  · exact (bc f ds ⟨j,hj⟩).trans ((bt _).trans (bt ⟨j,hj⟩).symm)
theorem fO {u T k S} (h:Live u T k S) (f:aV → aV) (onto:Function.Surjective f) :
    Live u (bx f T) k (S.image (bx f)):=by
  have inj:=gL f onto
  obtain ⟨fz,fo⟩:=dA f
  have pp (v) (p:aL v):aL (bx f v) :=
    ⟨fun e=>p.1 (inj (e.trans fz.symm)),fun e=>p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp=>simp only [Finset.image_singleton];exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh:bx f (bC d a b) ∉ (insert a (insert b U)).image (bx f):=by
      intro hm;obtain ⟨v,hv,eq⟩:=Finset.mem_image.mp hm;exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,gK] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh=>hab (inj hh)) fresh ih
def kj:Nat → Nat
  | 0=>2459565876494606882 | 1=>868082074056920076 | 2=>67555025218437360
  | 3=>280375465148160 | _=>4294901760
def kk:Nat → Nat
  | 0=>4919131752989213764 | 1=>3472328296227680304 | 2=>1080880403494997760
  | 3=>71776119077928960 | _=>281470681743360
def oO:Nat → Nat
  | 0=>11068046444225730969 | 1=>14106333703424951235 | 2=>17298308644996116495
  | 3=>18374687579166474495 | _=>18446462598732906495
def dq:Nat → Nat | 0=>1 | 1=>2 | 2=>4 | 3=>8 | _=>16
def cq (i v:Nat):Nat :=
  Nat.lor (Nat.lor (Nat.land v (oO i)) (Nat.land v (kj i) <<< dq i)) (Nat.land v (kk i) >>> dq i)
def ig (i:Nat) (r:aV):aV :=
  if (kj i).testBit r.val then Fin.ofNat 64 (r.val + dq i) else
    if (kk i).testBit r.val then Fin.ofNat 64 (r.val - dq i) else r
def eY (i:Nat) (r:aV):Prop :=
  ((oO i).testBit r.val = true ∧ (ig i r).val = r.val ∧ (decide (dq i ≤ r.val) && (kj i).testBit (r.val - dq i)) = false ∧ (kk i).testBit (dq i + r.val) = false) ∨
  ((oO i).testBit r.val = false ∧ dq i ≤ r.val ∧ (ig i r).val = r.val - dq i ∧ (kj i).testBit (r.val - dq i) = true ∧ (kk i).testBit (dq i + r.val) = false) ∨
  ((oO i).testBit r.val = false ∧ (ig i r).val = dq i + r.val ∧ (decide (dq i ≤ r.val) && (kj i).testBit (r.val - dq i)) = false ∧ (kk i).testBit (dq i + r.val) = true)
theorem c7 : ∀ (i:Fin 5) (r:aV),eY i.val r ∧ ig i.val (ig i.val r) = r:=by
  unfold eY;decide +kernel
theorem d4 (i:Nat) (hi:i < 5) (v:Nat):W (cq i v) = bx (ig i) (W v):=by
  apply ba;intro r;rw [aC,bc,aC]
  have e:(cq i v).testBit r.val = (((v.testBit r.val && (oO i).testBit r.val) ||
      (decide (dq i ≤ r.val) && (v.testBit (r.val - dq i) && (kj i).testBit (r.val - dq i)))) ||
      (v.testBit (dq i + r.val) && (kk i).testBit (dq i + r.val))):=by
    have s1:((Nat.land v (kj i) <<< dq i).testBit r.val) =
        (decide (dq i ≤ r.val) && (Nat.land v (kj i)).testBit (r.val - dq i)):=by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (kj i))
    have s2:((Nat.land v (kk i) >>> dq i).testBit r.val) =
        (Nat.land v (kk i)).testBit (dq i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (kk i))
    unfold cq;rw [bE,bE,s1,s2,aG,aG,aG]
  rw [e]
  rcases (c7 ⟨i,hi⟩ r).1 with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩
  · change (ig i r).val = r.val at h2;rw [h2];simp only [] at h1 h3 h4;rw [h1,h4]
    cases hd:decide (dq i ≤ r.val) <;> simp only [hd,Bool.false_and,Bool.true_and] at h3 ⊢
    · simp only [Bool.and_true,Bool.and_false,Bool.or_false]
    · rw [h3];simp only [Bool.and_false,Bool.or_false,Bool.and_true]
  · change (ig i r).val = r.val - dq i at h3;rw [h3];simp only [] at h1 h2 h4 h5;rw [h1,h4,h5,decide_eq_true h2]
    simp only [Bool.and_false,Bool.and_true,Bool.true_and,Bool.false_or,Bool.or_false]
  · change (ig i r).val = dq i + r.val at h2;rw [h2];simp only [] at h1 h3 h4;rw [h1,h4]
    cases hd:decide (dq i ≤ r.val) <;> simp only [hd,Bool.false_and,Bool.true_and] at h3 ⊢
    · simp only [Bool.and_false,Bool.false_or,Bool.and_true]
    · rw [h3];simp only [Bool.and_false,Bool.false_or,Bool.and_true]
def bJ (l:List Nat) (v:Nat):Nat:=l.foldl (fun v i=>cq i v) v
theorem eT : ∀ (l:List Nat) (_hl : ∀ i ∈ l,i < 5) {a b:Nat},W (bJ l a) = W (bJ l b) → W a = W b
  | [],_,_,_,h=>h
  | i :: l,hl,a,b,h=>by
    have hi:i < 5:=hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
    have e:W (cq i a) = W (cq i b):=eT l hl' h
    rw [d4 i hi a,d4 i hi b] at e
    apply ba;intro r
    have e' := congrArg (bit (ig i r)) e
    rw [bc,bc,(c7 ⟨i,hi⟩ r).2] at e'
    exact e'
def gh (T:Nat) (l:List Nat):Bool:=l.all (fun i=>Nat.blt i 5) && Nat.beq (bJ l T) T
theorem gG {u T k} (l:List Nat) (hT:gh T l = true) (s:List Nat)
    (h:ao u (W T) k ((s.map (bJ l)).map W).toFinset):ao u (W T) k (s.map W).toFinset:=by
  simp only [gh,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hT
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
      have hs' : ao u (W (cq i T)) k ((s.map (cq i)).map W).toFinset:=by
        apply ih hl' (cq i T) (s.map (cq i))
        have e1:(s.map (cq i)).map (bJ l) = s.map (bJ (i :: l)):=by rw [List.map_map];rfl
        have e2:bJ l (cq i T) = bJ (i :: l) T:=rfl
        rw [e1,e2];exact h
      intro k' hk run
      have onto:Function.Surjective (ig i):=fun r=>⟨ig i r,(c7 ⟨i,hi⟩ r).2⟩
      have r2:=fO run (ig i) onto
      rw [← d4 i hi T] at r2
      apply hs' k' hk
      have e:((s.map (cq i)).map W).toFinset = (s.map W).toFinset.image (bx (ig i)):=by
        ext v;simp only [List.mem_toFinset,List.mem_map,Finset.mem_image,exists_exists_and_eq_and,d4 i hi]
      rw [e];exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2];exact h
abbrev rf:=Nat × Nat × Nat × Nat × Nat × Nat
abbrev iH:=Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def bH (q:rf):iH :=
  let ep0:=Nat.pow 2 q.1
  let en0:=Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1),ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0,Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0,Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def oP (T:Nat) (q:rf):Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  fE T q.1 && fE T q.2.2.2.1 && fE T q.2.2.2.2.2 &&
  !(fE T q.2.1) && !(fE T q.2.2.1) && !(fE T q.2.2.2.2.1)
theorem cP (x y:Nat) (h:x &&& y = 0):x + y = x ^^^ y:=by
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
  have hadd:=cP (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
theorem cf {a b K:Nat} (ha:a < 2 ^ K):Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem bK (a b i:Nat):(Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)):=by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he:=d5 b a
  rw [he,Nat.testBit_xor,Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem dV {K v:Nat}:Nat.sub (2 ^ K - 1) v < 2 ^ K:=by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos:0 < 2 ^ K:=Nat.two_pow_pos K
  omega
theorem fa {K v:Nat} (hv:v < 2 ^ K):Nat.land (2 ^ K - 1) v = v:=by
  apply Nat.eq_of_testBit_eq;intro i
  rw [aG,Nat.testBit_two_pow_sub_one]
  by_cases hi:i < K
  · simp only [hi,decide_true,Bool.true_and]
  · have hv0:v.testBit i = false:=Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi,hv0,decide_false,Bool.false_and]
theorem dW {K v:Nat} (hv:v < 2 ^ K) {i:Nat} (hi:i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i):=by
  conv_lhs=>rw [← fa hv]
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
theorem dh (N:Nat) : ∀ (m x:Nat),x < 2 ^ N → Nat.mul x (aX N m) < 2 ^ (m * N)
  | 0,x,_=>by simp only [aX,Nat.zero_mul,Nat.pow_zero];exact Nat.zero_lt_one
  | m + 1,x,hx=>by
    have ih:=dh N m x hx
    change x * (1 + aX N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm x (aX N m),Nat.succ_mul,Nat.pow_add,Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1:x * aX N m + 1 ≤ 2 ^ (m * N):=ih
    calc x + aX N m * x * 2 ^ N < 2 ^ N + aX N m * x * 2 ^ N:=Nat.add_lt_add_right hx _
      _ = aX N m * x * 2 ^ N + 2 ^ N:=Nat.add_comm _ _
      _ = (x * aX N m + 1) * 2 ^ N:=by rw [Nat.mul_comm (aX N m) x,Nat.add_mul,Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N:=Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N):=Nat.mul_comm _ _
theorem di (N:Nat) : ∀ (m x:Nat),x < 2 ^ N → ∀ i j,i < m → j < N →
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
      exact di N m x hx i' j (by omega) hj
def bw (bZ bf:Nat) (w:Nat):List Nat → Nat
  | []=>0
  | m :: ms=>Nat.lor (bif fF w m then bZ else 0) (Nat.mul (bw bZ bf w ms) bf)
theorem gc (N w:Nat) : ∀ P:List Nat,
    bw (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | []=>by simp only [List.map_nil,bw,List.length_nil,Nat.zero_mul,Nat.pow_zero,Nat.lt_one_iff]
  | p :: ps=>by
    have ih:=gc N w ps
    simp only [List.map_cons,bw,List.length_cons,Nat.succ_mul,cg]
    apply Nat.or_lt_two_pow
    · have h1:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N:=by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N;exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change bw (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem gd (N w:Nat) : ∀ (P:List Nat) i j (hi:i < P.length) (_hj:j < N),
    (bw (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [],_,_,hi,_=>by simp only [List.length_nil,Nat.not_lt_zero] at hi
  | p :: ps,i,j,hi,hj=>by
    simp only [List.map_cons,bw,bE,cg]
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
      have iQ:i' * N + N + j - N = i' * N + j:=by omega
      rw [iQ]
      exact gd N w ps i' j (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hi;exact hi) hj
def aE (w:Nat):List Nat → Nat
  | []=>0
  | m :: ms=>Nat.lor (bif fF w m then 1 else 0) (Nat.mul (aE w ms) 2)
theorem cE (w:Nat) : ∀ Q:List Nat,aE w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | []=>by simp only [List.map_nil,aE,List.length_nil,Nat.pow_zero,Nat.lt_one_iff]
  | q :: qs=>by
    have ih:=cE w qs
    simp only [List.map_cons,aE,List.length_cons,Nat.pow_succ,cg]
    change ((bif w.testBit q then 1 else 0) ||| (aE w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1:(bif w.testBit q then 1 else 0) < 2 ^ 1:=by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ];exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem dU (w:Nat) : ∀ (Q:List Nat) j (hj:j < Q.length),
    (aE w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [],_,hj=>by simp only [List.length_nil,Nat.not_lt_zero] at hj
  | q :: qs,j,hj=>by
    simp only [List.map_cons,aE,bE,cg]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2:(Nat.mul (aE w (qs.map (Nat.pow 2))) 2).testBit 0 = false:=by
        change (aE w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show aE w (qs.map (Nat.pow 2)) * 2 = aE w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm,Nat.testBit_shiftLeft]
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
      change (aE w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show aE w (qs.map (Nat.pow 2)) * 2 = aE w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm,Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp,Bool.true_and,Nat.add_sub_cancel]
      exact dU w qs j' (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hj;exact hj)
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
  · obtain ⟨v,hv,hvp,hvq⟩:=cQ run rfl (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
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
def dy:Nat → Nat → List α → Index α
  | 0,_,xs=>Index.leaf xs
  | fuel + 1,n,xs =>
    if Nat.ble n 8 then Index.leaf xs else
      let mid:=Nat.div n 2
      Index.branch mid (dy fuel mid (xs.take mid)) (dy fuel (Nat.sub n mid) (xs.drop mid))
def bA (l:List α):Index α:=dy 16 l.length l
def dc:Index α → Nat → Option α
  | .nil,_=>none
  | .node (.inl xs) _ _,i=>rc xs i
  | .node (.inr mid) l r,i=>if Nat.blt i mid then dc l i else dc r (Nat.sub i mid)
def Index.flatten:Index α → List α
  | .nil=>[]
  | .node (.inl xs) _ _=>xs
  | .node (.inr _) left right=>Index.flatten left ++ Index.flatten right
theorem cR {fG:Index α} {i:Nat} {x:α} (h:dc fG i = some x) :
    x ∈ Index.flatten fG:=by
  induction fG generalizing i with
  | nil=>contradiction
  | node tag left right hl hr =>
    cases tag with
    | inl xs=>exact fy h
    | inr mid =>
      simp only [dc] at h
      split at h
      · exact List.mem_append_left _ (hl h)
      · exact List.mem_append_right _ (hr h)
abbrev Tabs:=List bU × List rf × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t:Tabs):List bU:=t.1
def Tabs.kws (t:Tabs):List rf:=t.2.1
def Tabs.perms (t:Tabs):List (List Nat):=t.2.2.1
def Tabs.mts (t:Tabs):List Nat:=t.2.2.2.1
def Tabs.xts (t:Tabs):List Nat:=t.2.2.2.2
def fg (u:Bool) (k n0 n1 nl:Nat) (cuts:Index bU) (_kwms:Index iH)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (an:List Nat) (a b z:Nat) (ka kb:Bool) (i:Nat):Bool :=
  bif Nat.blt i n0 then (match dc cuts i with
    | some c=>fd u k an a b z ka kb c
    | none=>false)
  else
    let d:=Nat.sub i n1
    match rc perms (Nat.div d nl),dc nx (Nat.mod d nl) with
    | some l,some s =>
      let kd:=bg an a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w=>mem1 w s) else kd.all (fun w=>mem1 (bJ l w) s))
    | _,_=>false
def aR:List (Nat × Nat × Nat × Nat) → List Nat
  | []=>[0]
  | (_,_,_,kw) :: ws=>match aR ws with | []=>[kw] | sf :: sfs=>Nat.lor kw sf :: sf :: sfs
def da (u:Bool) (aH k rlen n0 n1 nl:Nat) (cuts:Index bU) (aQ:Index iH)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (X aI:List Nat) (a b z:Nat) (ka kb:Bool) (m:Nat) (hs:List Nat):Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m aH) then some hs
  else match hs with
    | h :: hs' => if fg u k n0 n1 nl cuts aQ perms nx (X ++ aI) a b z ka kb h then some hs' else none
    | []=>none
def aS (u:Bool) (aH k rlen n0 n1 nl:Nat) (cuts:Index bU) (aQ:Index iH)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (a b z cS d2 aw kz:Nat) (X aI hs:List Nat):Option (List Nat) :=
  let m0:=Nat.lor aw kz
  match da u aH k rlen n0 n1 nl cuts aQ perms nx X aI a b z true true (Nat.lor m0 (Nat.lor cS d2)) hs with
  | none=>none
  | some hs1 =>
  match da u aH k rlen n0 n1 nl cuts aQ perms nx X aI a b z true false (Nat.lor m0 cS) hs1 with
  | none=>none
  | some hs2 =>
  match da u aH k rlen n0 n1 nl cuts aQ perms nx X aI a b z false true (Nat.lor m0 d2) hs2 with
  | none=>none
  | some hs3 =>
  da u aH k rlen n0 n1 nl cuts aQ perms nx X aI a b z false false m0 hs3
def bI (u:Bool) (aH k rlen n0 n1 nl:Nat) (cuts:Index bU) (aQ:Index iH)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (a ua va cS b ub vb d2 aw:Nat) (X aI hs:List Nat):Option (List Nat) :=
  bif u then
    let z0:=Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 bD || mem1 z0 s then some hs
      else aS true aH k rlen n0 n1 nl cuts aQ perms nx a b z0 cS d2 aw (Nat.xor (Nat.land ua ub) (Nat.land va vb)) X aI hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 bD || mem1 z1 s then some hs1
      else aS true aH k rlen n0 n1 nl cuts aQ perms nx a b z1 cS d2 aw (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) X aI hs1) with
    | none=>none
    | some hs2 =>
    let z2:=Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 bD || mem1 z2 s then some hs2
      else aS true aH k rlen n0 n1 nl cuts aQ perms nx a b z2 cS d2 aw (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) X aI hs2) with
    | none=>none
    | some hs3 =>
    let z3:=Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 bD || mem1 z3 s then some hs3
    else aS true aH k rlen n0 n1 nl cuts aQ perms nx a b z3 cS d2 aw (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) X aI hs3
  else
    let z0:=Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 bD || mem1 z0 s then some hs
      else aS false aH k rlen n0 n1 nl cuts aQ perms nx a b z0 cS d2 aw (Nat.land (Nat.land ua ub) (Nat.lor va vb)) X aI hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 bD || mem1 z1 s then some hs1
    else aS false aH k rlen n0 n1 nl cuts aQ perms nx a b z1 cS d2 aw (Nat.land (Nat.lor ua ub) (Nat.land va vb)) X aI hs1
def gp (u:Bool) (aH k rlen n0 n1 nl:Nat) (cuts:Index bU) (aQ:Index iH)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (a ua va cS:Nat) (X:List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (b,ub,vb,d2) :: bs,_ :: aI,_ :: sfs,aT,hs =>
    let k6:=match sfs with | x :: _=>x | []=>0
    let aw:=Nat.lor aT k6
    match bI u aH k rlen n0 n1 nl cuts aQ perms nx s a ua va cS b ub vb d2 aw X aI hs with
    | none=>none
    | some hs' => gp u aH k rlen n0 n1 nl cuts aQ perms nx s a ua va cS (b :: X) bs aI sfs (Nat.lor aT d2) hs'
  | _,_,_,_,hs=>some hs
def iq (u:Bool) (aH k rlen n0 n1 nl:Nat) (cuts:Index bU) (aQ:Index iH)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (X:List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (a,ua,va,cS) :: as,_ :: asWs,_ :: sfs,aT,hs =>
    match gp u aH k rlen n0 n1 nl cuts aQ perms nx s a ua va cS X as asWs sfs aT hs with
    | none=>none
    | some hs' => iq u aH k rlen n0 n1 nl cuts aQ perms nx s (a :: X) as asWs sfs (Nat.lor aT cS) hs'
  | _,_,_,_,hs=>some hs
def oR (u:Bool) (bZ bf cA aH:Nat) (PM QM:List Nat) (w:Nat):Nat × Nat × Nat × Nat :=
  let uw:=bw bZ bf w PM
  let vw:=Nat.mul (aE w QM) cA
  let vw' := bif u then vw else Nat.sub aH vw
  (w,uw,vw',bif u then Nat.xor uw vw' else Nat.land uw vw')
def k7 (u:Bool) (T:Nat) (k n0 n1 nl bZ bf cA aH:Nat) (PM QM:List Nat)
    (cuts:Index bU) (aQ:Index iH)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s hs:List Nat):Option (List Nat) :=
  if !(nM s && !(mem1 T s)) then none
  else
    let cY:=s.map (oR u bZ bf cA aH PM QM)
    iq u aH k (s.length - 2) n0 n1 nl cuts aQ perms nx s [] cY s (aR cY) 0 hs
def cm (u:Bool) (T k n0 n1 nl bZ bf cA aH:Nat) (PM QM:List Nat)
    (cuts:Index bU) (aQ:Index iH) (perms:List (List Nat)) (nx:Index (List Nat)) :
    List (List Nat) → List Nat → Bool
  | [],_=>true
  | s :: ss,hs =>
    match k7 u T k n0 n1 nl bZ bf cA aH PM QM cuts aQ perms nx s hs with
    | none=>false
    | some hs' => cm u T k n0 n1 nl bZ bf cA aH PM QM cuts aQ perms nx ss hs'
abbrev ay (u:Bool) (R:List Nat) (T:Nat) (t:Tabs):Prop :=
  (∀ c ∈ t.cuts,kg u R T c) ∧ t.kws.all (oP T) = true ∧ t.perms.all (gh T) = true ∧
  t.mts.all (fun p=>Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n=>Nat.blt n 64 && !(T.testBit n)) = true
def em (T:Nat) (t:Tabs):Bool :=
  t.kws.all (oP T) && t.perms.all (gh T) &&
  t.mts.all (fun p=>Nat.blt p 64 && fE T p) &&
  t.xts.all (fun n=>Nat.blt n 64 && !(fE T n))
theorem ap {u R T t} (hc : ∀ c ∈ t.cuts,kg u R T c) (h:em T t = true):ay u R T t:=by
  simp only [em,gN,Bool.and_eq_true] at h
  exact ⟨hc,h.1.1.1,h.1.1.2,h.1.2,h.2⟩
theorem gq {u R T t k aA o an a b ja jb i} {ct:Index bU} {nx:Index (List Nat)} (ht:ay u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = aA)
    (hn : ∀ s ∈ aA,ao u (W T) k (s.map W).toFinset)
    (ho4:fA u o = true) (nk:(bG an a b (nb o a b) ja jb).Nodup)
    (_sub : ∀ x ∈ bg an a b (nb o a b) ja jb,x < 2 ^ 64)
    (hi:fg u k t.cuts.length (t.cuts.length + t.kws.length) aA.length ct (bA (t.kws.map bH)) t.perms nx an a b (nb o a b) ja jb i = true) :
    ao u (W T) k (bG an a b (nb o a b) ja jb).toFinset:=by
  unfold fg at hi
  dsimp only at hi
  cases h1:Nat.blt i t.cuts.length
  · rw [h1,Bool.cond_false] at hi
    cases hp1:rc t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) aA.length) with
    | none=>rw [hp1] at hi;exact Bool.noConfusion hi
    | some l =>
      cases hn1:dc nx (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) aA.length) with
      | none=>rw [hp1,hn1] at hi;exact Bool.noConfusion hi
      | some s =>
        rw [hp1,hn1] at hi
        dsimp only at hi
        simp only [Bool.and_eq_true] at hi
        obtain ⟨dY,hall0⟩:=hi
        have hall : ∀ x ∈ bg an a b (nb o a b) ja jb,mem1 (bJ l x) s = true:=by
          cases hel:l.isEmpty
          · rw [hel,Bool.cond_false,List.all_eq_true] at hall0;exact hall0
          · rw [hel,Bool.cond_true,List.all_eq_true] at hall0
            have hl0:l = []:=by cases l with | nil=>rfl | cons _ _=>exact False.elim (Bool.false_ne_true hel)
            subst hl0;exact hall0
        have hsym:=List.all_eq_true.mp ht.2.2.1 l (fy hp1)
        have hlt5 : ∀ j ∈ l,j < 5:=by
          simp only [gh,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hsym;exact hsym.1
        rw [← d8]
        apply gG l hsym
        have iQ:(((bg an a b (nb o a b) ja jb).map (bJ l)).map W).toFinset ⊆ (s.map W).toFinset:=by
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
              exact hd.1 ⟨y,hy,eT l hlt5 he⟩
          exact hgen _ (it nk)
        have hcard:(s.map W).toFinset.card ≤ (((bg an a b (nb o a b) ja jb).map (bJ l)).map W).toFinset.card:=by
          rw [List.toFinset_card_of_nodup ndp,List.length_map,List.length_map,Nat.eq_of_beq_eq_true dY]
          have hle:=List.toFinset_card_le (s.map W)
          rw [List.length_map] at hle
          exact hle
        rw [Finset.eq_of_subset_of_card_le iQ hcard]
        exact hn s (hnx ▸ cR hn1)
  · rw [h1,Bool.cond_true] at hi
    cases hg:dc ct i with
    | none=>rw [hg] at hi;exact Bool.noConfusion hi
    | some q=>rw [hg] at hi;exact il (ht.1 q (hct ▸ cR hg)) ho4 nk hi
def c8 (u:Bool) (P Q:List Nat) (x:Nat × Nat × Nat × Nat):Prop :=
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
theorem bu {u P Q x} (hx:c8 u P Q x):au u P Q x.2.2.2 [x.1]:=by
  refine ⟨hx.2.2.1,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw;subst hw
  have htb:=(hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu:u <;> simp only [hu,Bool.false_eq_true,ite_false,ite_true] at htb ⊢
  · cases hx1:x.1.testBit P[i] <;> cases hx2:x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb;exact htb))
  · cases hx1:x.1.testBit P[i] <;> cases hx2:x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb;exact htb))
theorem lb (u:Bool) (P Q:List Nat) {w:Nat} (hw:w < 2 ^ 64) :
    let vw:=Nat.mul (aE w (Q.map (Nat.pow 2))) (aX Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    c8 u P Q (w,bw (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (bw (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (bw (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'):=by
  set M:=P.length;set N:=Q.length
  set uw:=bw (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw:=Nat.mul (aE w (Q.map (Nat.pow 2))) (aX N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw:uw < 2 ^ (M * N):=gc N w P
  have hvw:vw < 2 ^ (M * N):=dh N M (aE w (Q.map (Nat.pow 2))) (cE w Q)
  have hall:Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1:=rfl
  have hvw' : vw' < 2 ^ (M * N):=by
    cases hu:u
    · simp only [vw',hu,Bool.cond_false,hall];exact dV
    · simp only [vw',hu,Bool.cond_true];exact hvw
  have hkw:(bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N):=by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw,hvw',hkw,hw,fun i j hi hj => ?_⟩
  have etu:=gd N w P i j hi hj
  have etv:vw.testBit (i * N + j) = w.testBit Q[j]:=by
    rw [di N M (aE w (Q.map (Nat.pow 2))) (cE w Q) i j hi hj,dU w Q j hj]
  have hlt_idx:i * N + j < M * N:=by
    calc i * N + j < i * N + N:=Nat.add_lt_add_left hj _
      _ = (i + 1) * N:=by rw [Nat.succ_mul]
      _ ≤ M * N:=Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])):=by
    cases hu:u
    · simp only [vw',hu,Bool.cond_false,Bool.false_eq_true,↓reduceIte]
      rw [hall,dW hvw hlt_idx,etv]
    · simp only [vw',hu,Bool.cond_true,↓reduceIte];exact etv
  refine ⟨etu,etv',?_⟩
  cases u
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_false,aG,etu,etv']
    simp only [Bool.false_eq_true,↓reduceIte]
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_true,cG,etu,etv']
    simp only [↓reduceIte]
theorem eX (u:Bool) (P Q:List Nat) : ∀ (ws:List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws,c8 u P Q x) →
    au u P Q ((aR ws).headD 0) (ws.map Prod.fst)
  | [],_=>ea u P Q
  | x :: xs,hxs=>by
    have ih:=eX u P Q xs (fun y hy=>hxs y (List.mem_cons_of_mem _ hy))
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
theorem fh {u:Bool} {P Q:List Nat} {z uz vz:Nat}
    (hu_lt:uz < 2 ^ (P.length * Q.length)) (hv_lt:vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi:i < P.length) (_hj:j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    au u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z]:=by
  set K:=P.length * Q.length
  have hk_lt:(bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K:=by
    cases u
    · exact Nat.and_lt_two_pow _ dV
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw;subst hw
  obtain ⟨eu,ev⟩:=hz_bit i j hi hj
  have hlt_idx:i * Q.length + j < K:=by
    calc i * Q.length + j < i * Q.length + Q.length:=Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length:=by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length:=Nat.mul_le_mul_right Q.length hi
  cases hu:u <;> simp only [hu,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_false,ite_true] at hm ⊢
  · rw [aG,dW hv_lt hlt_idx,eu,ev] at hm
    cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm;exact hm))
  · rw [cG,eu,ev] at hm
    cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm;exact hm))
theorem bj (an:List Nat) (a b z:Nat) (ja jb:Bool) :
    ((an ++ z :: aK ja a (aK jb b [])).map W).toFinset = (bG an a b z ja jb).toFinset:=by
  ext v;cases ja <;> cases jb <;> simp only [bG,aK,Bool.false_eq_true,ite_true,ite_false,List.map_append,List.map_cons,List.map_nil,List.toFinset_append,List.toFinset_cons,List.toFinset_nil,Finset.mem_union,Finset.mem_insert,Finset.notMem_empty,or_false] <;> simp only [or_comm,or_left_comm,or_assoc]
theorem db {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
    {aA:List (List Nat)} {ct:Index bU} {nx:Index (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {m:Nat} {X aI hs hs' : List Nat} {extra:List Nat}
    (ht:ay u R T0 t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = aA) (hn : ∀ sx ∈ aA,ao u (W T0) k (sx.map W).toFinset)
    (ho4:fA u o = true) (nk:(bG (X ++ aI) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ bg (X ++ aI) a b (nb o a b) ja jb,x < 2 ^ 64)
    (rlen_eq:s.length - 2 = (X ++ aI).length) (hfit:(X ++ aI).length + (bl ja + bl jb) ≤ k)
    (hmc:au u t.mts t.xts m ((X ++ aI) ++ extra))
    (hefin:(((X ++ aI) ++ extra).map W).toFinset = (bG (X ++ aI) a b (nb o a b) ja jb).toFinset)
    (hbr:da u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) aA.length ct (bA (t.kws.map bH)) t.perms nx
      X aI a b (nb o a b) ja jb m hs = some hs') :
    ao u (W T0) k (bG (X ++ aI) a b (nb o a b) ja jb).toFinset:=by
  unfold da at hbr
  cases hc:Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc,Bool.false_eq_true,↓reduceIte] at hbr
    cases hs with
    | nil=>cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi:fg u k t.cuts.length (t.cuts.length + t.kws.length) aA.length ct (bA (t.kws.map bH)) t.perms nx (X ++ aI) a b (nb o a b) ja jb h
      · rw [hi] at hbr;cases hbr
      · exact gq ht hct hnx hn ho4 nk sub hi
  · simp only [Bool.or_eq_true,Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso;rw [Nat.blt_eq] at hsz;change k < s.length - 2 + (bl ja + bl jb) at hsz;rw [rlen_eq] at hsz;omega
    · rw [← hefin];exact d9 ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem fb {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
    {aA:List (List Nat)} {ct:Index bU} {nx:Index (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {cS d2 aw kz:Nat} {X aI hs hs' : List Nat}
    (ht:ay u R T0 t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = aA) (hn : ∀ sx ∈ aA,ao u (W T0) k (sx.map W).toFinset)
    (ndW:(s.map W).Nodup) (hlt_s : ∀ x ∈ s,x < 2 ^ 64) (ho4:aN u o)
    (hperm:(a :: b :: (X ++ aI)).Perm s)
    (hfit:(X ++ aI).length + (bl ja + bl jb) ≤ k)
    (ha_lt:a < 2 ^ 64) (hb_lt:b < 2 ^ 64)
    (hfresh:W (nb o a b) ∉ s.map W)
    (hkR:au u t.mts t.xts aw (X ++ aI))
    (hka:au u t.mts t.xts cS [a]) (hkb:au u t.mts t.xts d2 [b])
    (hkz:au u t.mts t.xts kz [nb o a b])
    (hchk:aS u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) aA.length ct (bA (t.kws.map bH)) t.perms nx
      a b (nb o a b) cS d2 aw kz X aI hs = some hs') :
    ao u (W T0) k (bG (X ++ aI) a b (nb o a b) ja jb).toFinset:=by
  have _:=R
  set z:=nb o a b
  have opk:fA u o = true:=by
    cases u
    · rcases ho4 with h | ⟨h,_⟩
      · simpa only [fA,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp:((a :: b :: (X ++ aI)).map W).Nodup:=(hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
  have nk:(bG (X ++ aI) a b z ja jb).Nodup:=by
    have n1:=cJ jb (W b) _ ndp.2.2 ndp.2.1
    have n2:W a ∉ aK jb (W b) ((X ++ aI).map W):=by
      cases jb
      · exact ndp.1.2
      · simp only [aK,ite_true,List.mem_cons,not_or];exact ndp.1
    refine List.nodup_cons.mpr ⟨?_,cJ ja _ _ n1 n2⟩
    intro hm;apply hfresh
    have sub:W z ∈ (a :: b :: (X ++ aI)).map W:=by
      rcases dg hm with h | h
      · rw [h];exact List.mem_cons_self ..
      · rcases dg h with h | h
        · rw [h];exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ bg (X ++ aI) a b z ja jb,x < 2 ^ 64:=by
    intro x hx'
    rcases gt hx' with rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ | hx'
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
  set nl:=aA.length
  set cuts:=ct
  set aQ:=bA (t.kws.map bH)
  set m0:=Nat.lor aw kz
  cases h1:da u aH k (s.length - 2) n0 n1 nl cuts aQ t.perms nx X aI a b z true true (Nat.lor m0 (Nat.lor cS d2)) hs with
  | none=>rw [h1] at hchk;cases hchk
  | some hs1 =>
    rw [h1] at hchk;dsimp only at hchk
    cases h2:da u aH k (s.length - 2) n0 n1 nl cuts aQ t.perms nx X aI a b z true false (Nat.lor m0 cS) hs1 with
    | none=>rw [h2] at hchk;cases hchk
    | some hs2 =>
      rw [h2] at hchk;dsimp only at hchk
      cases h3:da u aH k (s.length - 2) n0 n1 nl cuts aQ t.perms nx X aI a b z false true (Nat.lor m0 d2) hs2 with
      | none=>rw [h3] at hchk;cases hchk
      | some hs3 =>
        rw [h3] at hchk;dsimp only at hchk
        cases ja <;> cases jb
        · exact db ht hct hnx hn opk nk sub rlen_eq hfit (aP hkR hkz) (bj (X ++ aI) a b z false false) hchk
        · exact db ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aP (aP hkR hkz) hkb;rwa [List.append_assoc] at h) (bj (X ++ aI) a b z false true) h3
        · exact db ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aP (aP hkR hkz) hka;rwa [List.append_assoc] at h) (bj (X ++ aI) a b z true false) h2
        · exact db ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aP (aP hkR hkz) (aP hka hkb);rwa [List.append_assoc] at h) (bj (X ++ aI) a b z true true) h1
theorem ge {u:Bool} {R:List Nat} {T:Nat} {t:Tabs} {k:Nat}
    {aA:List (List Nat)} {ct:Index bU} {nx:Index (List Nat)} {s:List Nat} {a ua va cS b ub vb d2 aw o:Nat} {ja jb:Bool}
    {X aI hs hs_out:List Nat}
    (ht:ay u R T t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = aA) (hn : ∀ sx ∈ aA,ao u (W T) k (sx.map W).toFinset)
    (ndW:(s.map W).Nodup) (hlt_s : ∀ x ∈ s,x < 2 ^ 64) (ho4:aN u o)
    (hperm:(a :: b :: (X ++ aI)).Perm s) (hfit:(X ++ aI).length + (bl ja + bl jb) ≤ k)
    (ha:c8 u t.mts t.xts (a,ua,va,cS)) (hb:c8 u t.mts t.xts (b,ub,vb,d2))
    (hkR:au u t.mts t.xts aw (X ++ aI))
    (hfresh:W (nb o a b) ∉ s.map W) (hnot0:W (nb o a b) ≠ zero) (hnot1:W (nb o a b) ≠ ds)
    (hpk:bI u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) aA.length ct (bA (t.kws.map bH)) t.perms nx
      s a ua va cS b ub vb d2 aw X aI hs = some hs_out) :
    ao u (W T) k (bG (X ++ aI) a b (nb o a b) ja jb).toFinset:=by
  have chk1:=fun hs1 hs2 kz hkz hchk =>
    fb ht hct hnx hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (bu ha) (bu hb) (kz:=kz) hkz (hs:=hs1) (hs' := hs2) hchk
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
          t.cuts.length (t.cuts.length + t.kws.length) aA.length ct (bA (t.kws.map bH)) t.perms nx
          a b (Nat.land a b) cS d2 aw (Nat.land (Nat.land ua ub) (Nat.lor va vb)) X aI hs) with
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
            rw [aG,aG,bE,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [aG,aG];cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns:=bn hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bD || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
          have hkz:=ec (u:=false) (z:=nb 1 a b) (kz:=Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj=>by
            rw [aG,bE,aG,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [bE,bE];cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0:(if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bD || mem1 (Nat.land a b) s then some hs
        else aS true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) aA.length ct (bA (t.kws.map bH)) t.perms nx
          a b (Nat.land a b) cS d2 aw (Nat.xor (Nat.land ua ub) (Nat.land va vb)) X aI hs) with
    | none=>rw [hr0] at hpk;cases hpk
    | some hs1 =>
      rw [hr0] at hpk;dsimp only at hpk
      cases hr1:(if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bD || mem1 (Nat.lor a b) s then some hs1
          else aS true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) aA.length ct (bA (t.kws.map bH)) t.perms nx
            a b (Nat.lor a b) cS d2 aw (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) X aI hs1) with
      | none=>rw [hr1] at hpk;cases hpk
      | some hs2 =>
        rw [hr1] at hpk;dsimp only at hpk
        cases hr2:(if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) bD || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else aS true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) aA.length ct (bA (t.kws.map bH)) t.perms nx
              a b (Nat.xor a (Nat.land a b)) cS d2 aw (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) X aI hs2) with
        | none=>rw [hr2] at hpk;cases hpk
        | some hs3 =>
          rw [hr2] at hpk;dsimp only at hpk
          have ho03:o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3:=by rcases ho4 with h | ⟨_,h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns:=bn hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bD || mem1 (Nat.land a b) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
            have hkz:=fh (u:=true) (z:=nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj=>by
              dsimp only;rw [Nat.testBit_and,Nat.testBit_and,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [aG,aG];exact ⟨rfl,rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns:=bn hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bD || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr1
            have hkz:=fh (u:=true) (z:=nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj=>by
              dsimp only;rw [Nat.testBit_or,Nat.testBit_or,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [bE,bE];exact ⟨rfl,rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns:=bn hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) bD || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr2
            have hkz:=fh (u:=true) (z:=nb 2 a b) (@cf ua ub _ ha.1) (@cf va vb _ ha.2.1) (fun i j hi hj=>by
              rw [bK,bK,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [cG,aG,cG,aG]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns:=bn hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) bD || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
            have hkz:=fh (u:=true) (z:=nb 3 a b) (@cf ub ua _ hb.1) (@cf vb va _ hb.2.1) (fun i j hi hj=>by
              rw [bK,bK,hb_u i j hi hj,ha_u i j hi hj,hb_v i j hi hj,ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [cG,aG,cG,aG]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem gQ {u:Bool} {aH k rlen n0 n1 nl:Nat} {cuts:Index bU} {aQ:Index iH}
    {perms:List (List Nat)} {nx:Index (List Nat)} {s:List Nat} {P Q:List Nat}
    {a ua va cS:Nat} :
    ∀ (ws:List (Nat × Nat × Nat × Nat)) (wsWs X:List Nat) (aT:Nat) (hs hs_out:List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws,c8 u P Q x) → au u P Q aT X →
    gp u aH k rlen n0 n1 nl cuts aQ perms nx s a ua va cS X ws wsWs (aR ws) aT hs = some hs_out →
    ∀ w ∈ ws,∃ (pW bW:List Nat) (aw:Nat) (hs' hs_r:List Nat),
      (w.1 :: (pW ++ bW)).Perm (X ++ ws.map Prod.fst) ∧
      au u P Q aw (pW ++ bW) ∧
      bI u aH k rlen n0 n1 nl cuts aQ perms nx s a ua va cS w.1 w.2.1 w.2.2.1 w.2.2.2 aw pW bW hs' = some hs_r:=by
  intro ws
  induction ws with
  | nil=>intro _ _ _ _ _ _ _ _ _ w hw;cases hw
  | cons hd tl ih =>
    intro wsWs X aT hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil=>cases hwsWs
    | cons b0 tlWs =>
      have htlWs:tlWs = tl.map Prod.fst:=(List.cons.inj hwsWs).2
      have hhd:c8 u P Q hd:=hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl,c8 u P Q x:=fun x hx=>hws x (List.mem_cons_of_mem _ hx)
      have hsuf:=eX u P Q tl htl
      unfold gp at hgo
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
        cases hpk_eq:bI u aH k rlen n0 n1 nl cuts aQ perms nx s a ua va cS hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor aT sf) X tlWs hs with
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
            have hgo'' : gp u aH k rlen n0 n1 nl cuts aQ perms nx s a ua va cS (hd.1 :: X) tl tlWs (aR tl) (Nat.lor aT hd.2.2.2) hs1 = some hs_out:=by
              rw [hst];exact hgo
            obtain ⟨pW,bW,aw,hs',hs_r,hp',hk',hpk'⟩:=ih tlWs (hd.1 :: X) (Nat.lor aT hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW,bW,aw,hs',hs_r,hp'.trans ?_,hk',hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem ki {u:Bool} {aH k rlen n0 n1 nl:Nat} {cuts:Index bU} {aQ:Index iH}
    {perms:List (List Nat)} {nx:Index (List Nat)} {s:List Nat} {P Q:List Nat} :
    ∀ (ws:List (Nat × Nat × Nat × Nat)) (wsWs X:List Nat) (aT:Nat) (hs hs_out:List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws,c8 u P Q x) → au u P Q aT X →
    iq u aH k rlen n0 n1 nl cuts aQ perms nx s X ws wsWs (aR ws) aT hs = some hs_out →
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
      have hhd:c8 u P Q hd:=hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl,c8 u P Q z:=fun z hz=>hws z (List.mem_cons_of_mem _ hz)
      unfold iq at hgo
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
        cases hbk0:gp u aH k rlen n0 n1 nl cuts aQ perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 X tl tlWs (sf :: sfs) aT hs with
        | none=>rw [hbk0] at hgo;cases hgo
        | some hs1 =>
          rw [hbk0] at hgo;dsimp only at hgo
          have hbk:gp u aH k rlen n0 n1 nl cuts aQ perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 X tl tlWs (aR tl) aT hs = some hs1:=by
            rw [hst];exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW,bW,aw,hs',hs_r,hp',hk',hpk'⟩:=gQ tl tlWs X aT hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW,bW,aw,hs',hs_r,(List.Perm.cons x.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons];exact List.perm_middle.symm
          · obtain ⟨pW,bW,aw,hs',hs_r,hp',hk',hpk'⟩:=gQ tl tlWs X aT hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW,bW,aw,hs',hs_r,(List.Perm.cons y.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons];exact List.perm_middle.symm
          · have hkP' : au u P Q (Nat.lor aT hd.2.2.2) (hd.1 :: X):=by
              have hc:=aP (bu hhd) hkP
              rwa [show Nat.lor hd.2.2.2 aT = Nat.lor aT hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : iq u aH k rlen n0 n1 nl cuts aQ perms nx s (hd.1 :: X) tl tlWs (aR tl) (Nat.lor aT hd.2.2.2) hs1 = some hs_out:=by rw [hst];exact hgo
            have res:=ih tlWs (hd.1 :: X) (Nat.lor aT hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm:((hd.1 :: X) ++ tl.map Prod.fst).Perm (X ++ (hd :: tl).map Prod.fst):=by
              rw [List.map_cons];exact List.perm_middle.symm
            rcases res with ⟨pW,bW,aw,hs',hs_r,hp',hk',hpk'⟩ | ⟨pW,bW,aw,hs',hs_r,hp',hk',hpk'⟩
            · exact Or.inl ⟨pW,bW,aw,hs',hs_r,hp'.trans hm,hk',hpk'⟩
            · exact Or.inr ⟨pW,bW,aw,hs',hs_r,hp'.trans hm,hk',hpk'⟩
theorem oL {u R T E t k aA s hs hs_out} {ct:Index bU} {nx:Index (List Nat)} (hB:bq T R E = true) (ht:ay u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = aA)
    (hn : ∀ sx ∈ aA,ao u (W T) k (sx.map W).toFinset)
    (h:k7 u T k t.cuts.length (t.cuts.length + t.kws.length) aA.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aX t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (bA (t.kws.map bH)) t.perms nx s hs = some hs_out) :
    ao u (W T) (k + 1) (s.map W).toFinset:=by
  have b:=bS hB
  unfold k7 at h
  dsimp only at h
  cases hpre:nM s && !(mem1 T s)
  · simp only [hpre,Bool.not_false,↓reduceIte] at h;cases h
  · simp only [hpre,Bool.not_true,Bool.false_eq_true,↓reduceIte] at h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at hpre
    obtain ⟨ha,hT⟩:=hpre
    obtain ⟨nd,ndW⟩:=ik ha
    have lt:=(iJ ha).2
    have hTm:W T ∉ s.map W:=by
      intro hm;obtain ⟨x,hx,e⟩:=List.mem_map.mp hm
      have:=ld (lt x hx) b.1 e;subst this
      have:mem1 x s = true:=List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
      rw [hT] at this;exact Bool.noConfusion this
    let cY:=s.map (oR u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (aX t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst:cY.map Prod.fst = s:=by
      rw [List.map_map];exact (List.map_congr_left fun _ _=>rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ cY,c8 u t.mts t.xts x:=by
      intro x hx
      obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hx
      exact lb u t.mts t.xts (lt w hw)
    apply im ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop dY
    obtain ⟨a,ham,rfl⟩:=List.mem_map.mp ha'
    obtain ⟨c,hcm,rfl⟩:=List.mem_map.mp hb'
    have hac:a ≠ c:=fun h=>hab (by rw [h])
    have ha_ex : ∃ xa ∈ cY,xa.1 = a:=by
      rw [← hfst] at ham
      obtain ⟨xa,hxa,e⟩:=List.mem_map.mp ham
      exact ⟨xa,hxa,e⟩
    have hc_ex : ∃ xc ∈ cY,xc.1 = c:=by
      rw [← hfst] at hcm
      obtain ⟨xc,hxc,e⟩:=List.mem_map.mp hcm
      exact ⟨xc,hxc,e⟩
    obtain ⟨xa,hxa,exa⟩:=ha_ex
    obtain ⟨xc,hxc,exc⟩:=hc_ex
    have hne_xc:xa.1 ≠ xc.1:=by rw [exa,exc];exact hac
    have allM_eq:Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1:=rfl
    have hgo' : iq u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) aA.length ct (bA (t.kws.map bH)) t.perms nx
        s [] cY s (aR cY) 0 hs = some hs_out:=by rw [← allM_eq];exact h
    have hpairs:=ki cY s [] 0 hs hs_out hfst.symm hwinfo (ea u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW aw hs' hs_r o ja jb},
        c8 u t.mts t.xts (p1,u1,v1,k1) → c8 u t.mts t.xts (p2,u2,v2,k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        au u t.mts t.xts aw (pW ++ bW) →
        bI u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) aA.length ct (bA (t.kws.map bH)) t.perms nx
          s p1 u1 v1 k1 p2 u2 v2 k2 aw pW bW hs' = some hs_r →
        aN u o → W (nb o p1 p2) = bC d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        ao u (W T) k (bG (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset:=by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW aw hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact ge ht hct hnx hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW,bW,aw,hs',hs_r,hperm,hkR,hpk⟩ | ⟨pW,bW,aw,hs',hs_r,hperm,hkR,hpk⟩
    · rw [hfst,List.nil_append,exa,exc] at hperm
      rw [exa,exc] at hpk
      have rp:(((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W):=by
        have e1:=(hperm.map W).erase (W a);simp only [List.map_cons,List.erase_cons_head] at e1
        have e2:=e1.erase (W c);simp only [List.erase_cons_head] at e2;exact e2.symm
      have lenr:(((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length:=by rw [rp.length_eq,List.length_map]
      have fits:(pW ++ bW).length + (bl ka + bl kb) ≤ k:=by
        have h:=dY;unfold be at h
        cases ka <;> cases kb <;> simp only [aK,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have r:=runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (iI d a c) fits
      have e:(be (s.map W) (W a) (W c) d ka kb).toFinset = (bG (pW ++ bW) a c (nb d a c) ka kb).toFinset:=by
        unfold be bG;rw [iI];ext v;cases ka <;> cases kb <;> simp only [aK,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff]
      rw [e];exact r
    · rw [hfst,List.nil_append,exa,exc] at hperm
      rw [exa,exc] at hpk
      have rp:(((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W):=by
        have e:=((List.Perm.swap _ _ _).trans hperm).map W
        have e1:=e.erase (W a);simp only [List.map_cons,List.erase_cons_head] at e1
        have e2:=e1.erase (W c);simp only [List.erase_cons_head] at e2;exact e2.symm
      have lenr:(((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length:=by rw [rp.length_eq,List.length_map]
      have fits:(pW ++ bW).length + (bl kb + bl ka) ≤ k:=by
        have h:=dY;unfold be at h
        cases ka <;> cases kb <;> simp only [aK,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have hfl:=io hd
      have r:=runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [iI];exact (fI hd _ _).symm) fits
      have e:(be (s.map W) (W a) (W c) d ka kb).toFinset = (bG (pW ++ bW) c a (nb (dw d) c a) kb ka).toFinset:=by
        unfold be bG;rw [iI,fI hd];ext v;cases ka <;> cases kb <;> simp only [aK,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff,or_left_comm]
      rw [e];exact r
theorem df {u R T E t k aA} {ct:Index bU} {nx:Index (List Nat)} (hB:bq T R E = true) (ht:ay u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = aA)
    (hn : ∀ sx ∈ aA,ao u (W T) k (sx.map W).toFinset) :
    ∀ (Ws:List (List Nat)) (hs:List Nat),
    cm u T k t.cuts.length (t.cuts.length + t.kws.length) aA.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aX t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (bA (t.kws.map bH)) t.perms nx Ws hs = true →
    cr u T (k + 1) Ws
  | [],_,_,_,h=>by cases h
  | s :: ss,hs,hl,st,hst=>by
    unfold cm at hl
    cases h1:k7 u T k t.cuts.length (t.cuts.length + t.kws.length) aA.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aX t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        ct (bA (t.kws.map bH)) t.perms nx s hs with
    | none=>rw [h1] at hl;cases hl
    | some hs' =>
      rw [h1] at hl;dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact oL hB ht hct hnx hn h1
      · exact df hB ht hct hnx hn ss hs' hl st hst
def iM (t:Tabs) (n0 n1 bZ M N bf cA aH:Nat) (PM QM:List Nat):Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq bf (Nat.pow 2 t.xts.length) &&
  Nat.beq bZ (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq cA (aX t.xts.length t.mts.length) &&
  Nat.beq aH (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def e9 (u:Bool) (R:List Nat) (T:Nat) (E:List (Nat × Nat × Nat)) (t:Tabs)
    (n0 n1 bZ M N bf cA aH:Nat) (PM QM:List Nat) (cuts:Index bU) (aQ:Index iH):Prop :=
  bq T R E = true ∧ ay u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  bf = Nat.pow 2 t.xts.length ∧
  bZ = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  cA = aX t.xts.length t.mts.length ∧
  aH = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  Index.flatten cuts = t.cuts ∧ aQ = bA (t.kws.map bH)
theorem ab {u R T E t n0 n1 bZ M N bf cA aH PM QM cuts} (hB:bq T R E = true) (ht:ay u R T t)
    (hf:Index.flatten cuts = t.cuts)
    (hc:iM t n0 n1 bZ M N bf cA aH PM QM = true) :
    e9 u R T E t n0 n1 bZ M N bf cA aH PM QM cuts (bA (t.kws.map bH)):=by
  simp only [iM,Bool.and_eq_true,beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,hM⟩,hN⟩,hpow⟩,hblk⟩,hrep⟩,hall⟩,hPM⟩,hQM⟩:=hc
  exact ⟨hB,ht,Nat.eq_of_beq_eq_true h0,Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM,Nat.eq_of_beq_eq_true hN,Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk,Nat.eq_of_beq_eq_true hrep,Nat.eq_of_beq_eq_true hall,
    hPM,hQM,hf,rfl⟩
theorem dZ {u R T E t k aA Wpart n0 n1 nl bZ M N bf cA aH PM QM cuts aQ} {nx:Index (List Nat)}
    (hs:List Nat) (hC:e9 u R T E t n0 n1 bZ M N bf cA aH PM QM cuts aQ)
    (hI:cr u T k aA) (hnl:nl = aA.length) (hnx:(Index.flatten nx) = aA)
    (h:cm u T k n0 n1 nl bZ bf cA aH PM QM cuts aQ t.perms nx Wpart hs = true) :
    cr u T (k + 1) Wpart:=by
  obtain ⟨hB,ht,e0,e1,_eM,_eN,epow,eblk,erep,eall,ePM,eQM,ecuts,ekwms⟩:=hC
  subst e0 e1 epow eblk erep eall ePM eQM ekwms hnl
  exact df hB ht ecuts hnx hI Wpart hs h
def lf (T:Nat) (x:Fin 6 → Bool):Bool:=T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def k0 (T:Nat):Nat:=if T.testBit 0 then T ^^^ bD else T
def az:List aM:=bi [0,1,2,3,4,5]
def cj (r:aV) (i:Fin 6):Bool:=bit r (az.getD i.val zero)
theorem k9:List.ofFn (fun i:Fin 6=>az.getD i.val zero) = az:=rfl
theorem k5 (r:aV):List.ofFn (cj r) = az.map (bit r):=by rw [← k9,List.map_ofFn];rfl
theorem kf : ∀ p:Fin 64,PEqualNP.MetaComplexity.tableIndex (fun i:Fin 6=>(p:Nat).testBit i) = p:=by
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
theorem eW (r:aV) (i:Fin 6):cj r i = r.val.testBit i.val:=by
  match i with
  | ⟨0,_⟩=>exact (aC r (xN 0)).trans (eZ 0 r)
  | ⟨1,_⟩=>exact (aC r (xN 1)).trans (eZ 1 r)
  | ⟨2,_⟩=>exact (aC r (xN 2)).trans (eZ 2 r)
  | ⟨3,_⟩=>exact (aC r (xN 3)).trans (eZ 3 r)
  | ⟨4,_⟩=>exact (aC r (xN 4)).trans (eZ 4 r)
  | ⟨5,_⟩=>exact (aC r (xN 5)).trans (eZ 5 r)
theorem iF (r:aV):PEqualNP.MetaComplexity.tableIndex (cj r) = r.val:=by
  have he:cj r = fun i:Fin 6=>r.val.testBit i.val:=funext (eW r)
  rw [he];exact kf r
theorem gj (T:Nat) : ∀ r:aV,bit r (W T) = lf T (cj r):=by
  intro r;rw [aC];simp only [lf,iF]
theorem ii (C:Circuit) (h:PEqualNP.MetaComplexity.FanInTwo C) (i:Nat) (r:aV) :
    bit r ((bQ C.gates az).getD i zero) = (C.wires (List.ofFn (cj r))).getD i false:=by
  rw [← iK,ff _ _ _ (fun g hg=>(h g hg).1),k5];rfl
def ie (b0 b1 b2 b3 b4 b5:Bool):aV :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64,Nat.mod_lt _ (by decide)⟩
theorem fD (b0 b1 b2 b3 b4 b5:Bool) (i:Fin 6) :
    cj (ie b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0,_⟩=>b0 | ⟨1,_⟩=>b1 | ⟨2,_⟩=>b2 | ⟨3,_⟩=>b3 | ⟨4,_⟩=>b4 | ⟨5,_⟩=>b5):=by
  rw [eW]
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
theorem gf (x:Fin 6 → Bool) :
    cj (ie (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x:=by
  funext i;rw [fD]
  match i with
  | ⟨0,_⟩=>rfl | ⟨1,_⟩=>rfl | ⟨2,_⟩=>rfl | ⟨3,_⟩=>rfl | ⟨4,_⟩=>rfl | ⟨5,_⟩=>rfl
theorem gk {C:Circuit} {T:Nat} (h:PEqualNP.MetaComplexity.FanInTwo C)
    (heq:((bQ C.gates az).getD C.output zero == W T) = true) :
    ∀ x:Fin 6 → Bool,C.eval (List.ofFn x) = lf T x:=by
  have heq' : (bQ C.gates az).getD C.output zero = W T:=eq_of_beq heq
  intro x
  rw [← gf x]
  change (C.wires (List.ofFn (cj (ie (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← ii C h C.output (ie (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)),heq',gj]
theorem j8 {T_raw:Nat} {E} (hB:bq (if T_raw.testBit 0 then T_raw ^^^ bD else T_raw) [0,1,2,3,4,5] E = true)
    (u:Bool) (C:Circuit) (legal:PEqualNP.MetaComplexity.FanInTwo C)
    (mono:u = false → ∀ g ∈ C.gates,aW g = false)
    (h0:T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x:Fin 6 → Bool,C.eval (List.ofFn x) = lf T_raw x) :
    ∃ k,k ≤ C.gates.countP (fun g => !aW g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ bD else T_raw)) k az.toFinset:=by
  let Tp:=if T_raw.testBit 0 then T_raw ^^^ bD else T_raw
  have b:=bS hB
  have goalEq:(bQ C.gates az).getD C.output zero = W T_raw:=by
    apply BitVec.eq_of_getLsbD_eq;intro j hj;let r:aV:=⟨j,hj⟩
    exact (ii C legal C.output r).trans ((computes (cj r)).trans (gj T_raw r).symm)
  have hnorm:cB u (W T_raw) = W Tp:=by
    cases hb0:T_raw.testBit 0
    · have ht:Tp = T_raw:=by simp only [Tp,hb0,Bool.false_eq_true,ite_false]
      have hbw:bit 0 (W T_raw) = false:=(aC 0 T_raw).trans hb0
      rw [ht,gF hbw]
    · have hu:u = true:=h0.resolve_left (by rw [hb0];exact (fun hh=>Bool.noConfusion hh))
      subst hu
      have ht:Tp = T_raw ^^^ bD:=by simp only [Tp,hb0,ite_true]
      have hbw:bit 0 (W T_raw) = true:=(aC 0 T_raw).trans hb0
      rw [ht];unfold cB;simp only [hbw,Bool.true_and,ite_true]
      apply ba;intro r;rw [cu,aC,aC]
      have hfr:bD.testBit r.val = true:=by have:=r.isLt;revert r;decide +kernel
      rw [Nat.testBit_xor,hfr];cases T_raw.testBit r.val <;> rfl
  have out:=dd (u:=u) (bQ C.gates az) C.output
  unfold cO at out
  rw [goalEq,hnorm] at out
  obtain ⟨k,S,hk,run,sub⟩:=kh (u:=u) C.gates az legal mono b.2.2.2.2.2 (out.resolve_right (fun h=>h b.2.2.2.2.2))
  unfold az at sub
  rw [ia b.2.2.2.1] at sub
  have eq:S = az.toFinset:=by
    ext a;constructor
    · exact fun h=>List.mem_toFinset.mpr (sub a h)
    · intro ha;obtain ⟨r,s,hd,iso⟩:=b.2.2.2.2.1 a (List.mem_toFinset.mp ha);exact dp run az a sub r s hd iso
  exact ⟨k,hk,eq ▸ run⟩
theorem iO {u:Bool} {T L:Nat} {E} (hB:bq T [0,1,2,3,4,5] E = true) (low:ij u [0,1,2,3,4,5] T L) :
    ∀ k,k < L → ¬Live u (W T) k az.toFinset:=by
  intro k small run
  have nd:az.Nodup:=(bS hB).2.2.1
  have steps:=fN run az nd rfl
  obtain ⟨q,ag,built,hit,_⟩:=dC (bV (bS hB).2.2.2.2.2) steps (az.map aj) Reach.start (fun _ h=>Or.inl h)
  have c9:=low q ag built hit
  omega
theorem ip (g:Gate) (hg:g.op = GateOp.and ∨ g.op = GateOp.or) (a b:List Bool)
    (hle : ∀ i,a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i=>a.getD i false) = true →
    g.op.eval (g.inputs.map fun i=>b.getD i false) = true:=by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval,List.all_eq_true,List.mem_map,id_eq];rintro h1 _ ⟨i,hi,rfl⟩;exact hle i (h1 _ ⟨i,hi,rfl⟩)
  · simp only [GateOp.eval,List.any_eq_true,List.mem_map,id_eq];rintro ⟨_,⟨i,hi,rfl⟩,h1⟩;exact ⟨_,⟨i,hi,rfl⟩,hle i h1⟩
theorem bF (gs:List Gate) (hgs : ∀ g ∈ gs,g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b:List Bool) (dY:a.length = b.length) (hle : ∀ i,a.getD i false = true → b.getD i false = true) :
    ∀ i,(gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) a).getD i false = true →
    (gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) b).getD i false = true:=by
  induction gs generalizing a b with
  | nil=>exact fun i hi=>hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,dY]) ?_ i hi
    intro j hj
    by_cases hlt:j < a.length
    · have hltb:j < b.length:=dY ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hltb,← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq:j = a.length:=by by_contra hne;rw [List.getD_eq_default _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega)] at hj;exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)] at hj
      rw [dY,List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self,List.getElem_cons_zero] at hj ⊢
      exact ip g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma cp (gs:List Gate)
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
private lemma dX (gs:List Gate) (h:gs.countP aW = 1) :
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
private lemma cM (gs:List Gate) (a:List Bool) :
    (gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) a).length = a.length + gs.length:=by
  induction gs generalizing a with
  | nil=>exact Nat.add_zero _
  | cons g gs ih=>simp only [List.foldl_cons,ih,List.length_append,List.length_cons,List.length_nil];omega
private lemma cK (p q:Nat) (hle:p &&& q = p) :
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
private lemma ed {wa wb:List Bool} {va vb:Bool} (dY:wa.length = wb.length)
    (hle : ∀ i,wa.getD i false = true → wb.getD i false = true) (hveq:va = vb) :
    ∀ i,(wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true:=by
  intro i hi
  by_cases hlt:i < wa.length
  · have hltb:i < wb.length:=dY ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hltb,← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq:i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)] at hi
      rw [dY,List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self,List.getElem_cons_zero] at hi ⊢
      exact hveq ▸ hi
    · rw [List.getD_eq_default _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega)] at hi
      exact Bool.noConfusion hi
private lemma ci (g:Gate) (hg:g.op = GateOp.not) {wa wb:List Bool}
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
private lemma fc (gs:List Gate) :
    gs.countP aW + gs.countP (fun q => !aW q) = gs.length:=by
  induction gs with
  | nil=>exact rfl
  | cons g gs ih =>
    rw [List.countP_cons,List.countP_cons]
    cases aW g <;> simp only [Bool.false_eq_true,Bool.not_false,Bool.not_true,ite_true,ite_false,List.length_cons] <;> omega
def nK (T p0 p1 p2 p3:Nat):Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
theorem dB {T Tp V p0 p1 p2 p3:Nat} {E} (hTp:Nat.beq (k0 T) Tp = true)
    (hnm:nK T p0 p1 p2 p3 = true)
    (hB:bq Tp [0,1,2,3,4,5] E = true)
    (hf:ij true [0,1,2,3,4,5] Tp (V - 2))
    {t:Nat} (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (lf T) t) (hlt:t < V):False:=by
  classical
  have hTpEq:(if T.testBit 0 then T ^^^ bD else T) = Tp:=Nat.eq_of_beq_eq_true hTp
  have hB' : bq (if T.testBit 0 then T ^^^ bD else T) [0,1,2,3,4,5] E = true:=hTpEq.symm ▸ hB
  simp only [nK,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hnm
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
      rw [correct];unfold lf;have:=kf ⟨p,hp⟩;simp only at this;rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP aW) with h0 | hpos
    · have hno : ∀ g ∈ C.gates,aW g = false:=fun g hg=>Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw:(C.wires (x p1)).getD C.output false = true :=
        bF C.gates (cp C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (cK p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0:C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
    · have h1:C.gates.countP aW = 1:=by omega
      obtain ⟨pre,g,post,eqg,hgnot,hpre,hpost⟩:=dX C.gates h1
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
        bF pre (cp pre lgpre hpre) (x p0) (x p1) rfl (cK p0 p1 h01)
      have hpre12 : ∀ i,(preW p1).getD i false = true → (preW p2).getD i false = true :=
        bF pre (cp pre lgpre hpre) (x p1) (x p2) rfl (cK p1 p2 h12)
      have hpre23 : ∀ i,(preW p2).getD i false = true → (preW p3).getD i false = true :=
        bF pre (cp pre lgpre hpre) (x p2) (x p3) rfl (cK p2 p3 h23)
      have l01:(preW p0).length = (preW p1).length:=by
        dsimp only [preW,stepW];rw [cM,cM];simp only [x,List.length_ofFn]
      have l23:(preW p2).length = (preW p3).length:=by
        dsimp only [preW,stepW];rw [cM,cM];simp only [x,List.length_ofFn]
      cases hv1:gval p1
      · have hv2:gval p2 = false:=by
          by_contra hv2t
          have h2t:gval p2 = true:=by cases hq:gval p2;exact absurd (by simp only [hq]) hv2t;rfl
          have:=ci g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this;exact Bool.noConfusion this
        have hv3:gval p3 = false:=by
          by_contra hv3t
          have h3t:gval p3 = true:=by cases hq:gval p3;exact absurd (by simp only [hq]) hv3t;rfl
          have:=ci g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this;exact Bool.noConfusion this
        have hstep23:=ed l23 hpre23 (hv2.trans hv3.symm)
        have hw:(C.wires (x p3)).getD C.output false = true:=by
          rw [wsplit p3]
          apply bF post (cp post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append,List.length_cons,List.length_nil,l23]) hstep23 C.output
          rw [← wsplit p2];exact (eval_bit p2 hp2).trans ht2
        have hq0:C.eval (x p3) = false:=(eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
      · have hv0:gval p0 = true:=ci g hgop hpre01 hv1
        have hstep01:=ed l01 hpre01 (hv0.trans hv1.symm)
        have hw:(C.wires (x p1)).getD C.output false = true:=by
          rw [wsplit p1]
          apply bF post (cp post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append,List.length_cons,List.length_nil,l01]) hstep01 C.output
          rw [← wsplit p0];exact (eval_bit p0 hp0).trans ht0
        have hq0:C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
  have hsum:=fc C.gates
  have lt:C.gates.countP (fun q => !aW q) < V - 2:=by omega
  obtain ⟨k,hk,run⟩:=j8 hB' true C legal (fun h=>Bool.noConfusion h) (Or.inr rfl) correct
  exact iO hB hf k (by omega) (hTpEq ▸ run)
def d7 (base:Nat):Nat → Nat → List Nat
  | 0,_=>[]
  | n + 1,w=>Nat.mod w base :: d7 base n (Nat.div w base)
def ir (base rd:Nat) (re:List Nat):List Nat :=
  re.flatMap (d7 base rd)
def fi (m i:Nat):Nat:=Nat.mod (Nat.div m (Nat.pow 16 i)) 16
def cC (c r:Nat):Bool :=
  bif Nat.blt c 2 then Nat.beq c 1
  else fE (xN (Nat.sub (Nat.div c 2) 1)) r ^^ fE c 0
def fj (m r:Nat):Nat :=
  Nat.mod ((List.range 6).foldl (fun q i =>
    q + (if cC (fi m i) r then Nat.pow 2 i else 0)) 0) 64

def dF (R:List Nat) (T:Nat) (R' : List Nat) (G d:Nat)
    (vs:List Nat) (m:Nat) (fl:Bool):Bool :=
  vs.all R.contains &&
  R.all (fun i=>let c:=fi m i
    (Nat.blt c 2 || R'.contains (Nat.sub (Nat.div c 2) 1)) &&
    (List.range 64).all (fun r=>fE (xN i) (fj m r) == cC c r)) &&
  (List.range 64).all (fun r=>let q:=fj m r;fE d q && ((fE T q ^^ fl) == fE G r))
theorem ad {R T R' E' G d k vs m fl} (b:bq G R' E' = true) (lo:ij true R' G k)
    (h:dF R T R' G d vs m fl = true):cH true R T (d,k,vs,fl):=by
  have bp:=bS b
  simp only [dF,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,
    List.contains_eq_mem,List.mem_range,decide_eq_true_eq,beq_iff_eq,gN] at h
  obtain ⟨⟨hv,hm⟩,ht⟩:=h
  let f:aV → aV:=fun r=>⟨fj m r,Nat.mod_lt _ (by decide)⟩
  have hd (r:aV):bit (f r) (W d) = true:=(aC _ _).trans (ht r.val r.isLt).1
  have hs : ∀ a ∈ bi R,O true ((bi R').map aj) (ai f (aj a)):=by
    intro a ha
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    obtain ⟨hj,he⟩:=hm i hi
    let c:=fi m i
    change Nat.blt c 2 = true ∨ Nat.sub (Nat.div c 2) 1 ∈ R' at hj
    change ∀ r < 64,_ = cC c r at he
    cases hc:Nat.blt c 2 with
    | true =>
      refine Or.inr (Or.inl ⟨Nat.beq c 1,?_⟩)
      funext r
      change bit (f r) (W (xN i)) = Nat.beq c 1
      rw [aC]
      exact (he r.val r.isLt).trans (by simp only [cC,hc,Bool.cond_true])
    | false =>
      have hj' := hj.resolve_left (fun hbad=>by rw [hc] at hbad;cases hbad)
      let j:=Nat.sub (Nat.div c 2) 1
      have av:O true ((bi R').map aj) (aj (W (xN j))) :=
        Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj'))
      have e:ai f (aj (W (xN i))) = fun r=>bit r (W (xN j)) ^^ fE c 0:=by
        funext r
        change bit (f r) (W (xN i)) = (bit r (W (xN j)) ^^ fE c 0)
        rw [aC,aC]
        exact (he r.val r.isLt).trans (by simp only [cC,hc,Bool.cond_false,j,gN])
      rw [e]
      cases hp:fE c 0
      · simp only [Bool.xor_false]
        exact av
      · simp only [Bool.xor_true]
        exact bB rfl av
  have e:ai f (aj (W T)) = if fl then fH (aj (W G)) else aj (W G):=by
    funext r
    have hr:=(ht r.val r.isLt).2
    change bit (f r) (W T) = _
    rw [aC]
    cases fl
    · simp only [Bool.xor_false] at hr
      exact hr.trans (aC _ _).symm
    · simp only [Bool.xor_true] at hr
      change T.testBit (fj m r.val) = !(bit r (W G))
      rw [aC,← hr,Bool.not_not]
  refine ⟨⟨f,bi R',hd,hs,?_,?_⟩,hv⟩
  · rw [e]
    cases fl
    · exact bV bp.2.2.2.2.2
    · intro hc
      apply bV bp.2.2.2.2.2
      rw [← cl (aj (W G))]
      exact bR hc
  · rw [e]
    cases fl
    · exact lo
    · intro p ag hp ha
      change O true ag (fH (aj (W G))) at ha
      have hh:=bB rfl ha
      rw [cl] at hh
      exact lo p ag hp hh
def U (b n:Nat) (ws:List Nat):List Nat:=ir b n ws
def WX (len b n:Nat) (ws:List Nat):Index Nat :=
  bA ((U b n ws).take len)
def go (w:Nat):Nat × Nat × Nat :=
  (Nat.mod w 4,Nat.mod (Nat.div w 4) 8,Nat.mod (Nat.div w 32) 8)
def JC (base:Nat):Nat → Nat → List (Nat × List (Nat × Nat × Nat))
  | 0,_=>[]
  | fuel + 1,w =>
    let head:=Nat.mod w base
    let count:=Nat.mod head 8
    let an:=Nat.div w base
    let gates:=(d7 256 count an).map go
    (Nat.div head 8,gates) :: JC base fuel (Nat.div an (Nat.pow 256 count))
def en (dict:Index Nat) (c9:Nat):List Nat → List Nat → List (List Nat)
  | [],acc=>[acc.reverse]
  | x :: xs,acc =>
    if Nat.blt x c9 then en dict c9 xs ((dc dict x).getD 0 :: acc)
    else
      let row:=acc.reverse
      row :: en dict c9 xs ((row.take (Nat.sub x c9)).reverse)
def F (dict:Index Nat) (c9:Nat) (ws:List Nat):List (List Nat) :=
  en dict c9 ws []
abbrev L:=cr true
abbrev I := @Index.branch (List Nat)
abbrev B := @Index.leaf (List Nat)
abbrev Z:=gm true
theorem A {T k d e} (hd:L T k d) (he:L T k e):L T k (d ++ e):=eo hd he
theorem S {T R E t n0 n1 bZ M N bf cA aH PM QM cuts aQ k oK nl} {nx:Index (List Nat)}
    (hc:e9 true R T E t n0 n1 bZ M N bf cA aH PM QM cuts aQ)
    (hp:L T k oK) (hn:nl = oK.length) (hx:Index.flatten nx = oK)
    (d:List (List Nat)) (hs:List Nat)
    (h:cm true T k n0 n1 nl bZ bf cA aH PM QM cuts aQ t.perms nx d hs = true) :
    L T (k + 1) d :=
  dZ hs hc hp hn hx h
abbrev bL:=BinaryTree (Option Nat)
abbrev V (value:Nat):bL := .node (some value) .nil .nil
abbrev J (left right:bL):bL := .node none left right
def du:Nat → Nat → List Nat → List bL → bL
  | 0,_,_,t :: _=>t
  | 0,_,_,[] => .nil
  | fuel + 1,w,xs,ts =>
    let an:=Nat.div w 2
    if Nat.beq (Nat.mod w 2) 0 then
      match xs with
      | x :: more=>du fuel an more (V x :: ts)
      | [] => .nil
    else
      match ts with
      | r :: l :: more=>du fuel an xs (J l r :: more)
      | _ => .nil
def K (len shape b n:Nat) (ws:List Nat):bL :=
  du len shape (U b n ws) []
def ek:bL → Nat → Nat × Nat
  | .nil,w=>(0,w)
  | .node (some v) _ _,w=>(v,w)
  | .node none l r,w =>
    if Nat.beq (Nat.mod w 2) 0 then ek l (Nat.div w 2) else ek r (Nat.div w 2)
def dz (fG:bL) (escape b:Nat):Nat → Nat → List Nat
  | 0,_=>[]
  | fuel + 1,w =>
    if Nat.ble w 1 then [] else
      let (v,an):=ek fG w
      if Nat.beq v escape then Nat.mod an b :: dz fG escape b fuel (Nat.div an b)
      else v :: dz fG escape b fuel an
def Y (fG:bL) (escape b:Nat) (ws:List Nat):List Nat :=
  ws.flatMap (dz fG escape b 512)
abbrev D R T (ss:List ac) := ∀ s ∈ ss,cH true R T s
theorem aZ {R T}:D R T []:=fun _ h=>by cases h
theorem ae {R T s ss} (h:cH true R T s) (hs:D R T ss) :
    D R T (s :: ss):=by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact hs x hx
theorem dr {R T a b} (ha:D R T a) (hb:D R T b) :
    D R T (a ++ b):=by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact ha x hx
  · exact hb x hx
abbrev Bp T R E:=bq T R E = true
abbrev Lo R T k:=ij true R T k
abbrev Cf R T E (t:Tabs) q p n ct :=
  e9 true R T E t q q (2 ^ n - 1) p n (2 ^ n) (aX n p) (2 ^ (p * n) - 1)
    (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) ct (Index.leaf [])
def ah (z:List ac):Index (Nat × List (Nat × Nat × Nat)) → Index bU
  | .nil => .nil
  | .node (.inl xs) _ _=>Index.leaf (xs.map (aD true z))
  | .node (.inr k) l r=>Index.branch k (ah z l) (ah z r)
abbrev IC := @Index.branch (Nat × List (Nat × Nat × Nat))
abbrev BC := @Index.leaf (Nat × List (Nat × Nat × Nat))
theorem H (z b):Index.flatten (ah z b) = (Index.flatten b).map (aD true z):=by
  induction b with
  | nil=>rfl
  | node tag l r hl hr =>
    cases tag with
    | inl xs=>rfl
    | inr k=>simp only [ah,Index.branch,Index.flatten,hl,hr,List.map_append]
def Wd:Index Nat:=WX 137 18446744073709551616 32 [0x1f1f1f1f1f1f00000f0f0f0f0f0f0c0c0f0f0f0f0f0f0a0a0f0f0f0f0f0f00000f0f0a0a0f0f0a0a0f0f00000f0f00000f0c0f0c0f0c0f0c0f000f000f000f000e0e0e0e0e0eeeee0e0e0e0e0e0e0e0e0e000e000e00ee000c0e0c0e0c0eccee0c0c0c0c0c0c0c0c0a0a0a0a0a0a0a0a0808080808080808040e040e040e44ee020202020202020200ff00ff00ff00aa00ff00aa00ff00aa00ee00ee00ee00ee00aa00aa00aaccee00aa00aa00aa00aa000e000e000e00ee0000ff000000ff000000eeee0000eeee0000aaaa0000aaaa00000000ffff000000000000eeeeeeee00000000cccccccc000000000000eeee000000000000ccee000000000000cccc,0xafaaafaaafaaafaaaf0faa00af0faa00aeaeaeaeaeaeaeaeaaaaaaaaeeeeeeeeaaaaaaaaaaaaeeeeaaaaaaaaaaaaaaaaaaaaaaaaaaaa8888aaaaaaaaaaaa0000aaaa8888aaaa8888aa00aa00aa00aa00a8a8a8a8a8a8a8a8a2a2a2a2a2a2a2a2a0a0a0a0a0a0a0a08a8a8a8a8a8a8a8a888888888888888880808080808080805555555555554444555555555555000055005500550055005050505050505050444444444444cccc44444444444444443f0f33003f0f33003c3c3c3c3c3c3c3c3333333333332222333333333333002233333333333300003333222233332222330033003300330030303030303030302a2a2a2a2a2a2a2a2222222222222222,0xf0f0fafaf0f0fafaf0f0f0f0f0f0f0f0f0f0f0f0f0f0c0c0f0f0f0f0f0f0a0a0f0f0f0f0f0f00000f0f00000f0f00000eeeeeeeeeeeeeeeeeeeeeeeeeeeecccceeeeeeeeeeeeaaaaeeeeeeeeeeee2222eeeeeeeeeeee0000ee00ee00ee00ee00ececececececececeaeaeaeaeaeaeaeae0e0e0e0e0e0eeeee0e0e0e0e0e0e0e0ddddddddddddccccd0d0d0d0d0d0d0d0cceecceecceecceecccceeeecccceeeecccccccccccccccccccccccccccc8888cccccccccccc0000cccc4444cccc4444cc44cc44cc44cc44cc00cc00cc00cc00c0c0c0c0c0c0c0c0bcbcbcbcbcbcbcbcbbbbbbbbbbbbaaaabbbbbbbbbbbb8888bbaabbaabbaabbaab0b0b0b0b0b0b0b0,0xffffffff00000000ffffeeeeffffeeeeffffccccffffccccffffaaaaffffaaaaffffaa00ffffaa00ffff8888ffff8888ffff3300ffff3300ffff2222ffff2222ffff0000ffff0000fff0fff0fff0fff0fff0ff00fff0ff00fff0fcf0fff0fcf0fff0ccc0fff0ccc0fff0aaa0fff0aaa0fff05550fff05550fff03330fff03330ffddffddffddccccffccffccffccffccffaaffaaffaaffaaff55ff55ff55ff44ff55ff55ff55ff00ff55ff55ff550000ff00ff00ff00ff00ff00cc00ff00cc00ff00aa00ff00aa00ff005500ff005500fefefefefefefefefcfcfcfcfcfcfcfcfafafafafafafafaf8f8f8f8f8f8f8f8f2f2f2f2f2f2f2f2f1f1f1f1f1f10000,0xffffffffffffeeeeffffffffffffccccffffffffffffcc44ffffffffffffaaaaffffffffffff4444ffffffffffff00aaffffffffffff0000ffffffffccccccccffffffffaaaaaaaa]
def fm:=0x6e6e6e6e6e6e6e6e
def iR:List Nat:=[0,1,2]
def oT:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,3,7)]
theorem fk:Bp fm iR oT:=by decide +kernel
def nN:List ac:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kl:D iR fm nN :=
  aZ
def oS:=(BC [])
def rg:=ah nN oS
def oU:Tabs:=((Index.flatten oS).map (aD true nN),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oV:ay true iR fm oU :=
  ap (al kl (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gx:Cf iR fm oT oU 0 5 3 rg:=ab fk oV (H _ _) (by decide +kernel)
def rK:bL:=K 15 0x7914 256 512 [0x5e3433124b3a9989]
def km:=F Wd 137 ((U 128 73 [0x25b4]).take 2)
def rh:=(B km)
def kn:=F Wd 137 (Y rK 153 256 [0xb5863])
def ri:=(B kn)
def oW:=F Wd 137 ((U 128 73 [0x17a5ba]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gw:Lo iR fm 4:=by
  have f1:=S gx (nx:=B []) (nl:=0) (Z fm 0) rfl rfl
  have q1:L fm 1 km:=(f1 km (U 2 512 []) (by decide +kernel))
  have e1:1 = km.length:=by decide +kernel
  have f2:=S gx (nx:=rh) q1 e1 rfl
  have q2:L fm 2 kn:=(f2 kn (U 2 512 [0x1]) (by decide +kernel))
  have e2:2 = kn.length:=by decide +kernel
  have f3:=S gx (nx:=ri) q2 e2 rfl
  have q3:L fm 3 oW:=(f3 oW (U 4 256 [0xb1]) (by decide +kernel))
  exact af fk q3 (by decide +kernel)
def fr:=0x1e1e1e1e1e1e1e1e
def jk:List Nat:=[0,1,2]
def pu:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem fU:Bp fr jk pu:=by decide +kernel
def n6:List ac:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kv:D jk fr n6 :=
  aZ
def pt:=(BC [])
def rl:=ah n6 pt
def pv:Tabs:=((Index.flatten pt).map (aD true n6),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pw:ay true jk fr pv :=
  ap (al kv (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gy:Cf jk fr pu pv 0 4 4 rl:=ab fU pw (H _ _) (by decide +kernel)
def rL:bL:=K 13 0x1b18 256 512 [0x5e9920894b3a59]
def kx:=F Wd 137 ((U 128 73 [0x2f59]).take 2)
def rm:=(B kx)
def ky:=F Wd 137 (Y rL 153 256 [0x70e23e5])
def rq:=(B ky)
def px:=F Wd 137 ((U 128 73 [0x17a5ba]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iw:Lo jk fr 4:=by
  have f1:=S gy (nx:=B []) (nl:=0) (Z fr 0) rfl rfl
  have q1:L fr 1 kx:=(f1 kx (U 2 512 []) (by decide +kernel))
  have e1:1 = kx.length:=by decide +kernel
  have f2:=S gy (nx:=rm) q1 e1 rfl
  have q2:L fr 2 ky:=(f2 ky (U 2 512 [0x0]) (by decide +kernel))
  have e2:3 = ky.length:=by decide +kernel
  have f3:=S gy (nx:=rq) q2 e2 rfl
  have q3:L fr 3 px:=(f3 px (U 8 170 [0x30a1]) (by decide +kernel))
  exact af fU q3 (by decide +kernel)
def fX:=0x1efe1efe1efe1efe
def ix:List Nat:=[0,1,2,3]
def pZ:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,5,13)]
theorem gz:Bp fX ix pZ:=by decide +kernel
def p7:List ac:=[(0x5555,4,[1,2,3],false)]
def oi:List ac:=p7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kI:D ix fX oi :=
  (show D ix fX p7 from ae (ad (m:=0x6420) fk gw (by decide +kernel)) (aZ))
def pY:=(BC (JC 16 3 0x4614410))
def rs:=ah oi pY
def p4:Tabs:=((Index.flatten pY).map (aD true oi),[],[],[1,2,3,4,5,6,7,9,10,11,12],[0,8,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem p5:ay true ix fX p4 :=
  ap (al kI (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oj:Cf ix fX pZ p4 3 11 5 rs:=ab gz p5 (H _ _) (by decide +kernel)
def p6:=F Wd 137 ((U 128 73 [0xd37a5ba]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jK:Lo ix fX 5:=by
  have f4:=S oj (nx:=B []) (nl:=0) (Z fX 3) rfl rfl
  have q4:L fX 4 p6:=(f4 p6 (U 4 256 [0x2400]) (by decide +kernel))
  exact af gz q4 (by decide +kernel)
def gA:=0xacacacacacacacac
def jZ:List Nat:=[0,1,2]
def qq:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem ot:Bp gA jZ qq:=by decide +kernel
def ou:List ac:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kM:D jZ gA ou :=
  aZ
def qp:=(BC [])
def rx:=ah ou qp
def qr:Tabs:=((Index.flatten qp).map (aD true ou),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qt:ay true jZ gA qr :=
  ap (al kM (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ov:Cf jZ gA qq qr 0 4 4 rx:=ab ot qt (H _ _) (by decide +kernel)
def qu:=F Wd 137 ((U 128 73 [0x17a5ba]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem rv:Lo jZ gA 3:=by
  have f2:=S ov (nx:=B []) (nl:=0) (Z gA 1) rfl rfl
  have q2:L gA 2 qu:=(f2 qu (U 2 512 []) (by decide +kernel))
  exact af ot q2 (by decide +kernel)
def f0:=0xaaacaaacaaacaaac
def iz:List Nat:=[0,1,2,3]
def qw:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem j0:Bp f0 iz qw:=by decide +kernel
def qA:List ac:=[(0xf0f,3,[0,1,3],false)]
def ox:List ac:=qA
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kN:D iz f0 ox :=
  (show D iz f0 qA from ae (ad (m:=0x6042) ot rv (by decide +kernel)) (aZ))
def qv:=(BC (JC 16 1 0x0))
def ry:=ah ox qv
def qx:Tabs:=((Index.flatten qv).map (aD true ox),[],[],[2,3,5,7,9,11,13,15],[0,1,4,6,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qy:ay true iz f0 qx :=
  ap (al kN (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oy:Cf iz f0 qw qx 1 8 8 ry:=ab j0 qy (H _ _) (by decide +kernel)
def qz:=F Wd 137 ((U 128 73 [0xd37a5ba]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ow:Lo iz f0 4:=by
  have f3:=S oy (nx:=B []) (nl:=0) (Z f0 2) rfl rfl
  have q3:L f0 3 qz:=(f3 qz (U 2 512 [0x0]) (by decide +kernel))
  exact af j0 q3 (by decide +kernel)
def gB:=0xeefaeefaeefaeefa
def j1:List Nat:=[0,1,2,3]
def qC:List (Nat × Nat × Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem kO:Bp gB j1 qC:=by decide +kernel
def oz:List ac:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kP:D j1 gB oz :=
  aZ
def qB:=(BC [])
def rA:=ah oz qB
def qE:Tabs:=((Index.flatten qB).map (aD true oz),[],[],[1,3,4,5,6,7,9,10,11,13,14,15],[0,2,8,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qF:ay true j1 gB qE :=
  ap (al kP (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oA:Cf j1 gB qC qE 0 12 4 rA:=ab kO qF (H _ _) (by decide +kernel)
def qG:=F Wd 137 ((U 128 73 [0xd37a5ba]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qD:Lo j1 gB 4:=by
  have f3:=S oA (nx:=B []) (nl:=0) (Z gB 2) rfl rfl
  have q3:L gB 3 qG:=(f3 qG (U 2 512 []) (by decide +kernel))
  exact af kO q3 (by decide +kernel)
def ga:=0xeeeeeefaeeeeeefa
def iA:List Nat:=[0,1,2,3,4]
def qI:List (Nat × Nat × Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,2,10),(4,2,18)]
theorem oB:Bp ga iA qI:=by decide +kernel
def qM:List ac:=[(0x55555555,4,[1,2,3,4],false)]
def oC:List ac:=qM
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kQ:D iA ga oC :=
  (show D iA ga qM from ae (ad (m:=0x86420) j0 ow (by decide +kernel)) (aZ))
def qH:=(BC (JC 16 1 0x691))
def rC:=ah oC qH
def qJ:Tabs:=((Index.flatten qH).map (aD true oC),[],[],[1,3,4,5,6,7,9,10,11,13,14,15,17,18,19,21,22,23,25,26,27,29,30,31],[0,2,8,12,16,20,24,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qK:ay true iA ga qJ :=
  ap (al kQ (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oD:Cf iA ga qI qJ 1 24 8 rC:=ab oB qK (H _ _) (by decide +kernel)
def rM:bL:=K 11 0x724 256 512 [0x695e4b3a9977]
def qL:=F Wd 137 (Y rM 153 128 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem rB:Lo iA ga 5:=by
  have f4:=S oD (nx:=B []) (nl:=0) (Z ga 3) rfl rfl
  have q4:L ga 4 qL:=(f4 qL (U 2 512 [0x0]) (by decide +kernel))
  exact af oB q4 (by decide +kernel)
def gD:=0x2e2e2e2e2e2e2e2e
def j2:List Nat:=[0,1,2]
def qO:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6)]
theorem fw:Bp gD j2 qO:=by decide +kernel
def oE:List ac:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kR:D j2 gD oE :=
  aZ
def qN:=(BC [])
def rD:=ah oE qN
def qP:Tabs:=((Index.flatten qN).map (aD true oE),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qQ:ay true j2 gD qP :=
  ap (al kR (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oF:Cf j2 gD qO qP 0 4 4 rD:=ab fw qQ (H _ _) (by decide +kernel)
def qR:=F Wd 137 ((U 128 73 [0x17a5ba]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gC:Lo j2 gD 3:=by
  have f2:=S oF (nx:=B []) (nl:=0) (Z gD 1) rfl rfl
  have q2:L gD 2 qR:=(f2 qR (U 2 512 []) (by decide +kernel))
  exact af fw q2 (by decide +kernel)
def fx:=0x1a1a1a1a1a1a1a1a
def j3:List Nat:=[0,1,2]
def qT:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,0,4)]
theorem iB:Bp fx j3 qT:=by decide +kernel
def oG:List ac:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kT:D j3 fx oG :=
  aZ
def qS:=(BC [])
def rE:=ah oG qS
def qU:Tabs:=((Index.flatten qS).map (aD true oG),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qV:ay true j3 fx qU :=
  ap (al kT (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gE:Cf j3 fx qT qU 0 3 5 rE:=ab iB qV (H _ _) (by decide +kernel)
def rJ:bL:=K 23 0x7c9868 256 512 [0x524b45402a22995e898a593a]
def kU:=F Wd 137 (Y rJ 153 256 [0x2ff1c])
def rF:=(B kU)
def kV:=F Wd 137 (Y rJ 153 256 [0xa54dcc9bc8b])
def rG:=(B kV)
def qW:=F Wd 137 ((U 128 73 [0x17a5ba]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kS:Lo j3 fx 4:=by
  have f1:=S gE (nx:=B []) (nl:=0) (Z fx 0) rfl rfl
  have q1:L fx 1 kU:=(f1 kU (U 2 512 []) (by decide +kernel))
  have e1:2 = kU.length:=by decide +kernel
  have f2:=S gE (nx:=rF) q1 e1 rfl
  have q2:L fx 2 kV:=(f2 kV (U 2 512 [0x2]) (by decide +kernel))
  have e2:4 = kV.length:=by decide +kernel
  have f3:=S gE (nx:=rG) q2 e2 rfl
  have q3:L fx 3 qW:=(f3 qW (U 4 256 [0x27]) (by decide +kernel))
  exact af iB q3 (by decide +kernel)
def gb:=0x7aa07aa07aa07aa
def iC:List Nat:=[0,1,2,3]
def qY:List (Nat × Nat × Nat):=[(0,0,1),(1,9,11),(2,8,12),(3,0,8)]
theorem j4:Bp gb iC qY:=by decide +kernel
def rb:List ac:=[(0x3333,3,[0,3,2],false),(0xf0f,4,[0,3,1],false)]
def oI:List ac:=rb
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kW:D iC gb oI :=
  (show D iC gb rb from ae (ad (m:=0x4602) fw gC (by decide +kernel)) (ae (ad (m:=0x4062) fk gw (by decide +kernel)) (aZ)))
def qX:=(BC (JC 16 4 0x46984290))
def rH:=ah oI qX
def qZ:Tabs:=((Index.flatten qX).map (aD true oI),[],[],[1,3,5,7,8,9,10],[0,2,4,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem q0:ay true iC gb qZ :=
  ap (al kW (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oJ:Cf iC gb qY qZ 4 7 9 rH:=ab j4 q0 (H _ _) (by decide +kernel)
def ra:=F Wd 137 ((U 128 73 [0xd37a5ba]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oH:Lo iC gb 5:=by
  have f4:=S oJ (nx:=B []) (nl:=0) (Z gb 3) rfl rfl
  have q4:L gb 4 ra:=(f4 ra (U 4 256 [0xac24]) (by decide +kernel))
  exact af j4 q4 (by decide +kernel)
def dG:=0xefe0efe0efe0efe
def eB:List Nat:=[0,1,2,3]
def lh:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem eA:Bp dG eB lh:=by decide +kernel
def lk:List ac:=[(0x5555,3,[1,2,3],false)]
def iS:List ac:=lk
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iT:D eB dG iS :=
  (show D eB dG lk from ae (ad (m:=0x6420) fw gC (by decide +kernel)) (aZ))
def lg:=(BC (JC 16 1 0x0))
def oX:=ah iS lg
def li:Tabs:=((Index.flatten lg).map (aD true iS),[],[],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nO:ay true eB dG li :=
  ap (al iT (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ko:Cf eB dG lh li 1 10 6 oX:=ab eA nO (H _ _) (by decide +kernel)
def lj:=F Wd 137 ((U 128 73 [0xd37a5ba]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gS:Lo eB dG 4:=by
  have f3:=S ko (nx:=B []) (nl:=0) (Z dG 2) rfl rfl
  have q3:L dG 3 lj:=(f3 lj (U 2 512 [0x0]) (by decide +kernel))
  exact af eA q3 (by decide +kernel)
def dH:=0x1ee01ee01ee01ee
def eC:List Nat:=[0,1,2,3]
def lm:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
theorem iU:Bp dH eC lm:=by decide +kernel
def lq:List ac:=[(0x5555,4,[1,2,3],false)]
def iV:List ac:=lq
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iW:D eC dH iV :=
  (show D eC dH lq from ae (ad (m:=0x6420) iB kS (by decide +kernel)) (aZ))
def ll:=(BC (JC 16 5 0x4714412312110))
def oZ:=ah iV ll
def ln:Tabs:=((Index.flatten ll).map (aD true iV),[],[],[1,2,3,5,6,7,8],[0,4,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nP:ay true eC dH ln :=
  ap (al iW (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kp:Cf eC dH lm ln 5 7 9 oZ:=ab iU nP (H _ _) (by decide +kernel)
def lp:=F Wd 137 ((U 128 73 [0xd37a5ba]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oY:Lo eC dH 5:=by
  have f4:=S kp (nx:=B []) (nl:=0) (Z dH 3) rfl rfl
  have q4:L dH 4 lp:=(f4 lp (U 8 170 [0x11a200000]) (by decide +kernel))
  exact af iU q4 (by decide +kernel)
def dI:=0x1feeee001feeee
def eD:List Nat:=[0,1,2,3,4]
def ls:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,17,21),(3,16,24),(4,0,16)]
theorem iX:Bp dI eD ls:=by decide +kernel
def lw:List ac:=[(0x55555555,5,[1,2,3,4],false),(0xf0f0f0f,4,[0,1,4,3],false)]
def iY:List ac:=lw
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iZ:D eD dI iY :=
  (show D eD dI lw from ae (ad (m:=0x86420) j4 oH (by decide +kernel)) (ae (ad (m:=0x68042) eA gS (by decide +kernel)) (aZ)))
def lr:=(BC (JC 16 6 0x6b168167184510))
def o3:=ah iY lr
def lu:Tabs:=((Index.flatten lr).map (aD true iY),[],[],[1,2,3,5,6,7,9,10,11,13,14,15,16,17,18,19,20],[0,4,8,12,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nQ:ay true eD dI lu :=
  ap (al iZ (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kq:Cf eD dI ls lu 6 17 15 o3:=ab iX nQ (H _ _) (by decide +kernel)
def lv:=F Wd 137 ((U 128 73 [0x77d37a5ba]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem o0:Lo eD dI 6:=by
  have f5:=S kq (nx:=B []) (nl:=0) (Z dI 4) rfl rfl
  have q5:L dI 5 lv:=(f5 lv (U 8 170 [0x163488000]) (by decide +kernel))
  exact af iX q5 (by decide +kernel)
def ee:=0xeacaeacaeacaeaca
def fQ:List Nat:=[0,1,2,3]
def ly:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
theorem gT:Bp ee fQ ly:=by decide +kernel
def i0:List ac:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem i3:D fQ ee i0 :=
  aZ
def lx:=(BC [])
def o4:=ah i0 lx
def lA:Tabs:=((Index.flatten lx).map (aD true i0),[],[],[1,3,6,7,9,11,13,14,15],[0,2,4,5,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nS:ay true fQ ee lA :=
  ap (al i3 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ks:Cf fQ ee ly lA 0 9 7 o4:=ab gT nS (H _ _) (by decide +kernel)
def lB:=F Wd 137 ((U 128 73 [0xd37a5ba]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lz:Lo fQ ee 4:=by
  have f3:=S ks (nx:=B []) (nl:=0) (Z ee 2) rfl rfl
  have q3:L ee 3 lB:=(f3 lB (U 2 512 []) (by decide +kernel))
  exact af gT q3 (by decide +kernel)
def dj:=0xbebebebebebebebe
def fR:List Nat:=[0,1,2]
def lD:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem gU:Bp dj fR lD:=by decide +kernel
def i4:List ac:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem i5:D fR dj i4 :=
  aZ
def lC:=(BC [])
def o5:=ah i4 lC
def lF:Tabs:=((Index.flatten lC).map (aD true i4),[],[[],[1]],[1,2,3,4,5,7],[0,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nU:ay true fR dj lF :=
  ap (al i5 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fn:Cf fR dj lD lF 0 6 2 o5:=ab gU nU (H _ _) (by decide +kernel)
def rj:bL:=K 13 0x1c94 256 512 [0x635e4b2a3a9989]
def gV:=F Wd 137 ((U 128 73 [0x31aa]).take 2)
def o6:=(B gV)
def gW:=F Wd 137 (Y rj 153 256 [0xfb071])
def o7:=(B gW)
def lG:=F Wd 137 ((U 128 73 [0x17a5ba]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lE:Lo fR dj 4:=by
  have f1:=S fn (nx:=B []) (nl:=0) (Z dj 0) rfl rfl
  have q1:L dj 1 gV:=(f1 gV (U 2 512 []) (by decide +kernel))
  have e1:1 = gV.length:=by decide +kernel
  have f2:=S fn (nx:=o6) q1 e1 rfl
  have q2:L dj 2 gW:=(f2 gW (U 2 512 [0x0]) (by decide +kernel))
  have e2:2 = gW.length:=by decide +kernel
  have f3:=S fn (nx:=o7) q2 e2 rfl
  have q3:L dj 3 lG:=(f3 lG (U 4 256 [0x93]) (by decide +kernel))
  exact af gU q3 (by decide +kernel)
def cT:=0xbee0bee0bee0bee
def eE:List Nat:=[0,1,2,3]
def lI:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
theorem gX:Bp cT eE lI:=by decide +kernel
def lM:List ac:=[(0x5555,4,[1,2,3],false),(0x3333,3,[0,3,2],false),(0xf0f,4,[0,1,3],false)]
def i6:List ac:=lM
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem i7:D eE cT i6 :=
  (show D eE cT lM from ae (ad (m:=0x6420) iB kS (by decide +kernel)) (ae (ad (m:=0x4602) fw gC (by decide +kernel)) (ae (ad (m:=0x6042) gU lE (by decide +kernel)) (aZ))))
def lH:=(BC (JC 32 5 0x10470a20500))
def o8:=ah i6 lH
def lK:Tabs:=((Index.flatten lH).map (aD true i6),[],[[]],[1,2,3,5,6,7,8,9,11],[0,4,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nV:ay true eE cT lK :=
  ap (al i7 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fp:Cf eE cT lI lK 5 9 7 o8:=ab gX nV (H _ _) (by decide +kernel)
def o9:bL:=K 21 0x1e8e44 256 512 [0x89996e3a412319185e694b]
def gY:=F Wd 137 (Y o9 153 256 [0x189df875])
def pc:=(B gY)
def gZ:=F Wd 137 (Y o9 153 256 [0x4f11fc46df865])
def pd:=(B gZ)
def lL:=F Wd 137 ((U 128 73 [0xd37a5ba]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lJ:Lo eE cT 6:=by
  have f3:=S fp (nx:=B []) (nl:=0) (Z cT 2) rfl rfl
  have q3:L cT 3 gY:=(f3 gY (U 2 512 []) (by decide +kernel))
  have e3:2 = gY.length:=by decide +kernel
  have f4:=S fp (nx:=pc) q3 e3 rfl
  have q4:L cT 4 gZ:=(f4 gZ (U 8 170 [0xb066d4]) (by decide +kernel))
  have e4:3 = gZ.length:=by decide +kernel
  have f5:=S fp (nx:=pd) q4 e4 rfl
  have q5:L cT 5 lL:=(f5 lL (U 8 170 [0xb24931e61840000001001]) (by decide +kernel))
  exact af gX q5 (by decide +kernel)
def dJ:=0xeffeeffeeffeeffe
def eF:List Nat:=[0,1,2,3]
def lO:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem i8:Bp dJ eF lO:=by decide +kernel
def lR:List ac:=[(0x5555,4,[1,2,3],false)]
def i9:List ac:=lR
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jc:D eF dJ i9 :=
  (show D eF dJ lR from ae (ad (m:=0x6420) gU lE (by decide +kernel)) (aZ))
def lN:=(BC (JC 16 5 0x4314112312110))
def pf:=ah i9 lN
def lP:Tabs:=((Index.flatten lN).map (aD true i9),[],[],[1,2,3,4,5,6,7,8,9,10,11,13,14,15],[0,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nW:ay true eF dJ lP :=
  ap (al jc (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kt:Cf eF dJ lO lP 5 14 2 pf:=ab i8 nW (H _ _) (by decide +kernel)
def lQ:=F Wd 137 ((U 128 73 [0xd37a5ba]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pe:Lo eF dJ 5:=by
  have f4:=S kt (nx:=B []) (nl:=0) (Z dJ 3) rfl rfl
  have q4:L dJ 4 lQ:=(f4 lQ (U 8 170 [0x4688000000]) (by decide +kernel))
  exact af i8 q4 (by decide +kernel)
def cD:=0x1616161616161616
def fS:List Nat:=[0,1,2]
def lT:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem jd:Bp cD fS lT:=by decide +kernel
def je:List ac:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jf:D fS cD je :=
  aZ
def lS:=(BC [])
def ph:=ah je lS
def lU:Tabs:=((Index.flatten lS).map (aD true je),[],[[],[1],[0],[0,1],[1,0,1],[1,0]],[1,2,4],[0,3,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nX:ay true fS cD lU :=
  ap (al jf (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem dk:Cf fS cD lT lU 0 3 5 ph:=ab jd nX (H _ _) (by decide +kernel)
def nY:bL:=K 63 0x7694ad19b9327898 256 512 [0x5e5952456431214b8a12996563893a8b4e443d3332302c20160f8c5335281162]
def g0:=F Wd 137 ((U 256 64 [0x645289443a892821]).take 8)
def pi:=(B g0)
def g1:=F Wd 137 (Y nY 153 256 [0x19877a75e0d133ae419eac1a46067dc7a7970b586f666587bd13d2e3bed0])
def pj:=(B g1)
def g2:=F Wd 137 (Y nY 153 256 [0x330e0308fcfbcf5d9f6a2dea237ab26fb9fbc031ea8f7a926f67d2e7d41ef578df7642c7aa7d2935449f4263bd486f538])
def pk:=(B g2)
def g3:=F Wd 137 (Y nY 153 256 [0x7eeadea8f7ab1])
def pl:=(B g3)
def lV:=F Wd 137 ((U 128 73 [0x17a5ba]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pg:Lo fS cD 6:=by
  have f1:=S dk (nx:=B []) (nl:=0) (Z cD 0) rfl rfl
  have q1:L cD 1 g0:=(f1 g0 (U 2 512 []) (by decide +kernel))
  have e1:3 = g0.length:=by decide +kernel
  have f2:=S dk (nx:=pi) q1 e1 rfl
  have q2:L cD 2 g1:=(f2 g1 (U 16 128 [0xe82e8e00287ed]) (by decide +kernel))
  have e2:17 = g1.length:=by decide +kernel
  have f3:=S dk (nx:=pj) q2 e2 rfl
  have q3:L cD 3 g2:=(f3 g2 (U 128 73 [0x62c1441a93a704f881a28d8c3b16447014e8899724fdb1321a9311206484c101bf002cc82322d401241000c]) (by decide +kernel))
  have e3:25 = g2.length:=by decide +kernel
  have f4:=S dk (nx:=pk) q3 e3 rfl
  have q4:L cD 4 g3:=(f4 g3 (U 128 73 [0xc820b7672c4f9e0f8e8d0a27c8411f3ce90823f7eddc04bf81c3284f3c773830c101075c1ae008a05304]) (by decide +kernel))
  have e4:3 = g3.length:=by decide +kernel
  have f5:=S dk (nx:=pl) q4 e4 rfl
  have q5:L cD 5 lV:=(f5 lV (U 16 128 [0xf6bac0549321]) (by decide +kernel))
  exact af jd q5 (by decide +kernel)
def dK:=0x11e011e011e011e
def eG:List Nat:=[0,1,2,3]
def lX:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem g4:Bp dK eG lX:=by decide +kernel
def l3:List ac:=[(0x5555,6,[1,2,3],false),(0xf0f,4,[0,1,3],false),(0xff,4,[0,1,2],false)]
def jg:List ac:=l3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jh:D eG dK jg :=
  (show D eG dK l3 from ae (ad (m:=0x6420) jd pg (by decide +kernel)) (ae (ad (m:=0x6042) fU iw (by decide +kernel)) (ae (ad (m:=0x642) fU iw (by decide +kernel)) (aZ))))
def lW:=(BC (JC 32 8 0x450a105042441210c100))
def pm:=ah jg lW
def lZ:Tabs:=((Index.flatten lW).map (aD true jg),[],[],[1,2,3,4,8],[0,5,6,7,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nZ:ay true eG dK lZ :=
  ap (al jh (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ku:Cf eG dK lX lZ 8 5 11 pm:=ab g4 nZ (H _ _) (by decide +kernel)
def l0:=F Wd 137 ((U 128 73 [0xd37a5ba]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lY:Lo eG dK 7:=by
  have f6:=S ku (nx:=B []) (nl:=0) (Z dK 5) rfl rfl
  have q6:L dK 6 l0:=(f6 l0 (U 8 170 [0x23cad518ca011008000000]) (by decide +kernel))
  exact af g4 q6 (by decide +kernel)
def dl:=0x606060606060606
def fT:List Nat:=[0,1,2]
def l5:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem eH:Bp dl fT l5:=by decide +kernel
def ji:List ac:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jj:D fT dl ji :=
  aZ
def l4:=(BC [])
def pn:=ah ji l4
def l6:Tabs:=((Index.flatten l4).map (aD true ji),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5:ay true fT dl l6 :=
  ap (al jj (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fq:Cf fT dl l5 l6 0 2 6 pn:=ab eH n5 (H _ _) (by decide +kernel)
def rk:bL:=K 17 0x1d264 256 512 [0x5e631389644b3a1299]
def g6:=F Wd 137 ((U 256 64 [0x6463891312]).take 5)
def po:=(B g6)
def g7:=F Wd 137 (Y rk 153 256 [0x27abf4])
def pq:=(B g7)
def l7:=F Wd 137 ((U 128 73 [0x17a5ba]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem g5:Lo fT dl 4:=by
  have f1:=S fq (nx:=B []) (nl:=0) (Z dl 0) rfl rfl
  have q1:L dl 1 g6:=(f1 g6 (U 2 512 []) (by decide +kernel))
  have e1:2 = g6.length:=by decide +kernel
  have f2:=S fq (nx:=po) q1 e1 rfl
  have q2:L dl 2 g7:=(f2 g7 (U 2 512 [0x2]) (by decide +kernel))
  have e2:2 = g7.length:=by decide +kernel
  have f3:=S fq (nx:=pq) q2 e2 rfl
  have q3:L dl 3 l7:=(f3 l7 (U 4 256 [0x93]) (by decide +kernel))
  exact af eH q3 (by decide +kernel)
def dL:=0x1e001e001e001e
def eI:List Nat:=[0,1,2,3]
def l9:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
theorem g8:Bp dL eI l9:=by decide +kernel
def mf:List ac:=[(0x5555,4,[1,2,3],false)]
def jl:List ac:=mf
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jm:D eI dL jl :=
  (show D eI dL mf from ae (ad (m:=0x6420) eH g5 (by decide +kernel)) (aZ))
def l8:=(BC (JC 16 5 0x4614514214110))
def py:=ah jl l8
def md:Tabs:=((Index.flatten l8).map (aD true jl),[],[],[1,2,3,4],[0,5,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7:ay true eI dL md :=
  ap (al jm (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kA:Cf eI dL l9 md 5 4 12 py:=ab g8 n7 (H _ _) (by decide +kernel)
def me:=F Wd 137 ((U 128 73 [0xd37a5ba]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mc:Lo eI dL 5:=by
  have f4:=S kA (nx:=B []) (nl:=0) (Z dL 3) rfl rfl
  have q4:L dL 4 me:=(f4 me (U 8 170 [0x11a200000]) (by decide +kernel))
  exact af g8 q4 (by decide +kernel)
def dM:=0x6e006e006e006e
def eK:List Nat:=[0,1,2,3]
def mh:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,3,7),(3,1,9)]
theorem eJ:Bp dM eK mh:=by decide +kernel
def mk:List ac:=[(0xff,4,[0,1,2],false)]
def jn:List ac:=mk
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jo:D eK dM jn :=
  (show D eK dM mk from ae (ad (m:=0x642) fk gw (by decide +kernel)) (aZ))
def mg:=(BC (JC 16 5 0x4614410421401))
def pz:=ah jn mg
def mi:Tabs:=((Index.flatten mg).map (aD true jn),[],[],[1,2,3,5,6],[0,4,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8:ay true eK dM mi :=
  ap (al jo (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kB:Cf eK dM mh mi 5 5 11 pz:=ab eJ n8 (H _ _) (by decide +kernel)
def mj:=F Wd 137 ((U 128 73 [0xd37a5ba]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem g9:Lo eK dM 5:=by
  have f4:=S kB (nx:=B []) (nl:=0) (Z dM 3) rfl rfl
  have q4:L dM 4 mj:=(f4 mj (U 8 170 [0x124a3488]) (by decide +kernel))
  exact af eJ q4 (by decide +kernel)
def dN:=0x1efe00001efe
def eL:List Nat:=[0,1,2,3,4]
def mm:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,5,13),(4,1,17)]
theorem jp:Bp dN eL mm:=by decide +kernel
def mq:List ac:=[(0x55555555,5,[1,2,3,4],false)]
def jq:List ac:=mq
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jr:D eL dN jq :=
  (show D eL dN mq from ae (ad (m:=0x86420) eJ g9 (by decide +kernel)) (aZ))
def ml:=(BC (JC 16 9 0x6a16916616514614416216110))
def pB:=ah jq ml
def mn:Tabs:=((Index.flatten ml).map (aD true jq),[],[],[1,2,3,4,5,6,7,9,10,11,12],[0,8,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9:ay true eL dN mn :=
  ap (al jr (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kC:Cf eL dN mm mn 9 11 21 pB:=ab jp n9 (H _ _) (by decide +kernel)
def mo:=F Wd 137 ((U 128 73 [0x77d37a5ba]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pA:Lo eL dN 6:=by
  have f5:=S kC (nx:=B []) (nl:=0) (Z dN 4) rfl rfl
  have q5:L dN 5 mo:=(f5 mo (U 16 128 [0x876543210000000]) (by decide +kernel))
  exact af jp q5 (by decide +kernel)
def eg:=0xeac8eac8eac8eac8
def fW:List Nat:=[0,1,2,3]
def mt:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem ef:Bp eg fW mt:=by decide +kernel
def js:List ac:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jt:D fW eg js :=
  aZ
def mr:=(BC [])
def pC:=ah js mr
def mu:Tabs:=((Index.flatten mr).map (aD true js),[],[],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oa:ay true fW eg mu :=
  ap (al jt (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kD:Cf fW eg mt mu 0 8 8 pC:=ab ef oa (H _ _) (by decide +kernel)
def mv:=F Wd 137 ((U 128 73 [0xd37a5ba]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fV:Lo fW eg 4:=by
  have f3:=S kD (nx:=B []) (nl:=0) (Z eg 2) rfl rfl
  have q3:L eg 3 mv:=(f3 mv (U 2 512 []) (by decide +kernel))
  exact af ef q3 (by decide +kernel)
def dO:=0x1fe01fe01fe01fe
def eM:List Nat:=[0,1,2,3]
def mx:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem ju:Bp dO eM mx:=by decide +kernel
def mB:List ac:=[(0x5555,4,[1,2,3],false)]
def jv:List ac:=mB
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jw:D eM dO jv :=
  (show D eM dO mB from ae (ad (m:=0x6420) fU iw (by decide +kernel)) (aZ))
def mw:=(BC (JC 16 4 0x2312212110))
def pE:=ah jv mw
def my:Tabs:=((Index.flatten mw).map (aD true jv),[],[],[1,2,3,4,5,6,7,8],[0,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ob:ay true eM dO my :=
  ap (al jw (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kE:Cf eM dO mx my 4 8 8 pE:=ab ju ob (H _ _) (by decide +kernel)
def mA:=F Wd 137 ((U 128 73 [0xd37a5ba]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pD:Lo eM dO 5:=by
  have f4:=S kE (nx:=B []) (nl:=0) (Z dO 3) rfl rfl
  have q4:L dO 4 mA:=(f4 mA (U 4 256 [0x39500000]) (by decide +kernel))
  exact af ju q4 (by decide +kernel)
def dP:=0x3aa03aa03aa03aa
def eN:List Nat:=[0,1,2,3]
def mD:List (Nat × Nat × Nat):=[(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
theorem hA:Bp dP eN mD:=by decide +kernel
def mH:List ac:=[(0x3333,3,[0,3,2],false)]
def jx:List ac:=mH
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jy:D eN dP jx :=
  (show D eN dP mH from ae (ad (m:=0x4602) fw gC (by decide +kernel)) (aZ))
def mC:=(BC (JC 16 1 0x0))
def pF:=ah jx mC
def mF:Tabs:=((Index.flatten mC).map (aD true jx),[],[],[1,3,5,7,8,9],[0,2,4,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oc:ay true eN dP mF :=
  ap (al jy (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kF:Cf eN dP mD mF 1 6 10 pF:=ab hA oc (H _ _) (by decide +kernel)
def mG:=F Wd 137 ((U 128 73 [0xd37a5ba]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mE:Lo eN dP 4:=by
  have f3:=S kF (nx:=B []) (nl:=0) (Z dP 2) rfl rfl
  have q3:L dP 3 mG:=(f3 mG (U 2 512 [0x0]) (by decide +kernel))
  exact af hA q3 (by decide +kernel)
def dm:=0x6fe06fe06fe06fe
def eO:List Nat:=[0,1,2,3]
def mJ:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,3,11)]
theorem jz:Bp dm eO mJ:=by decide +kernel
def mM:List ac:=[(0x5555,3,[1,2,3],false),(0x3333,3,[0,2,3],false),(0xf0f,4,[0,1,3],false),(0xff00,4,[0,1,2],false)]
def jA:List ac:=mM
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jB:D eO dm jA :=
  (show D eO dm mM from ae (ad (m:=0x6420) fw gC (by decide +kernel)) (ae (ad (m:=0x6402) fw gC (by decide +kernel)) (ae (ad (m:=0x6042) fk gw (by decide +kernel)) (ae (ad (m:=0x1642) eH g5 (by decide +kernel)) (aZ)))))
def mI:=(BC (JC 32 4 0xc2010))
def pH:=ah jA mI
def mK:Tabs:=((Index.flatten mI).map (aD true jA),[],[[]],[1,2,3,4,5,6,7,9,10],[0,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem od:ay true eO dm mK :=
  ap (al jB (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem hD:Cf eO dm mJ mK 4 9 7 pH:=ab jz od (H _ _) (by decide +kernel)
def hF:=F Wd 137 ((U 128 73 [0x69bd665ba]).take 5)
def pI:=(B hF)
def mL:=F Wd 137 ((U 128 73 [0xd37a5ba]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pG:Lo eO dm 6:=by
  have f4:=S hD (nx:=B []) (nl:=0) (Z dm 3) rfl rfl
  have q4:L dm 4 hF:=(f4 hF (U 2 512 [0x1]) (by decide +kernel))
  have e4:1 = hF.length:=by decide +kernel
  have f5:=S hD (nx:=pI) q4 e4 rfl
  have q5:L dm 5 mL:=(f5 mL (U 8 170 [0x69a010099640201461]) (by decide +kernel))
  exact af jz q5 (by decide +kernel)
def ce:=0xf66ee000f66ee
def eh:List Nat:=[0,1,2,3,4]
def mO:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,16,20),(3,3,11),(4,0,16)]
theorem hG:Bp ce eh mO:=by decide +kernel
def mS:List ac:=[(0x55555555,4,[1,2,3,4],false),(0xaaaaaaaa,4,[3,4,2,1],true),(0x33333333,4,[0,2,3,4],false),(0xcccccccc,4,[3,4,2,0],true),(0xf0f0f0f,6,[0,1,4,3],false),(0xf0f0f0f0,5,[0,1,3,4],false),(0xff00ff,4,[0,1,4,2],false),(0xf000f00,4,[0,1,4],false)]
def mT:List ac:=[(0xf0f,4,[0,1,3],false)]
def jC:List ac:=(mS ++ mT)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jD:D eh ce jC :=
  (dr (show D eh ce mS from ae (ad (m:=0x86420) hA mE (by decide +kernel)) (ae (ad (m:=0x42681) ef fV (by decide +kernel)) (ae (ad (m:=0x86402) hA mE (by decide +kernel)) (ae (ad (m:=0x42618) ef fV (by decide +kernel)) (ae (ad (m:=0x68042) jz pG (by decide +kernel)) (ae (ad (m:=0x86142) eJ g9 (by decide +kernel)) (ae (ad (m:=0x60842) eA gS (by decide +kernel)) (ae (ad (m:=0x61042) eH g5 (by decide +kernel)) (aZ))))))))) (show D eh ce mT from ae (ad (m:=0x6042) fk gw (by decide +kernel)) (aZ)))
def mN:=(IC 16 (BC (JC 128 16 0x81124088858b8694281190a2a1424282854302060008)) (IC 16 (BC (JC 128 16 0x41424482e59d0b021452280a5894b2a96153188289020912121424084848112281)) (BC (JC 128 10 0x1ad0b4a96a5284e50a0c7a0a28c4544cca5120a2b9))))
def pJ:=ah jC mN
def mQ:Tabs:=((Index.flatten mN).map (aD true jC),[],[[],[0]],[1,2,3,5,6,7,9,10,13,14,16,17,18,19],[0,4,8,11,12,15,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oe:ay true eh ce mQ :=
  ap (al jD (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cL:Cf eh ce mO mQ 42 14 18 pJ:=ab hG oe (H _ _) (by decide +kernel)
def kG:bL:=K 97 0x1ef9327264f1322f21ea2b168 256 512 [0x5e99787574737271665f5a4c483e372a291b0d797068462d240877697b3623208b897d318e678a3a5907068c4b7c7a1a76]
def pK:bL:=K 85 0x1f8de4993893ad1586db20 64 682 [0x191c20dc38b2645944d24656e079714029868da463089e398f05086889f75512a]
def hH:=F Wd 137 ((U 128 73 [0x1ebad9]).take 3)
def pL:=(B hH)
def hJ:=F Wd 137 (Y kG 153 256 [0x68ad790fbc837a9ed0d17dadc462])
def pM:=(B hJ)
def hK:=F Wd 137 (Y kG 153 256 [0x11f3dbd6f304f99dc9dbde6fb796096b709d3d8ceccbd0e182584a37985391616570bb282e2c77c87163be1917657102efdcd651188700139bd4b3df8cc263a2,0x343bf2])
def pN:=(B hK)
def hL:=F Wd 137 (Y kG 153 256 [0x132387679c5d94a67653967655ccecab2ceca3240e1fc738b0940e2efcac42c2a5deba7142746fe977e4977eaf19df857677e63b30b299df88ecefc8bb3bf2ca2,0x1f30ade6179d27f6c30a9f33a89ccf39eee84c77a58594a1f3bf4971c3be977e51bcefa584a722efc9bcefa5859570e1df90e3877e591c3bf198594cefc47])
def pO:=(B hL)
def hO:=F Wd 137 (Y kG 153 256 [0x1f3becc2a70efa5df94a177e539177e55c2efcab22efca322eca205df940e2efc677e522])
def pP:=(B hO)
def mR:=F Wd 137 ((U 128 73 [0x77d37a5ba]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mP:Lo eh ce 8:=by
  have f2:=S cL (nx:=B []) (nl:=0) (Z ce 1) rfl rfl
  have q2:L ce 2 hH:=(f2 hH (U 2 512 []) (by decide +kernel))
  have e2:1 = hH.length:=by decide +kernel
  have f3:=S cL (nx:=pL) q2 e2 rfl
  have q3:L ce 3 hJ:=(f3 hJ (U 64 85 [0xa95]) (by decide +kernel))
  have e3:5 = hJ.length:=by decide +kernel
  have f4:=S cL (nx:=pM) q3 e3 rfl
  have q4:L ce 4 hK:=(f4 hK (U 64 85 [0x36ead882186d5ad41e6ec55056d42aaabab1431]) (by decide +kernel))
  have e4:23 = hK.length:=by decide +kernel
  have f5:=S cL (nx:=pN) q4 e4 rfl
  have q5:L ce 5 hL:=(f5 hL (Y pK 42 128 [0x267cf57e7e738f1eaf1e3e29249d5162933b3eb4b879af3b7befc93fbe48554075a2c3fd6bf7c2fe487dfe3333952d0f6cfffb2a1ffd69ad502f5a7ff2ac7ff,0x1a94d1b0d07d5b8343b63350bc25b734a823534dcd3634eccdd33eb5a6005c2ed05e1e805371e3686b4c81a1d89a2a9fe6649871a1c3c75c16066db81816cc3e7,0x1882aad7e5b6936a77c136ca4a76a3f53d3bdfa91515e9247ead49d15f12db6e83525a476e1df5d8f03d52bebaefdcf402fbbbd597ddde78a2b9114514646c43]) (by decide +kernel))
  have e5:44 = hL.length:=by decide +kernel
  have f6:=S cL (nx:=pO) q5 e5 rfl
  have q6:L ce 6 hO:=(f6 hO (Y pK 42 256 [0x6c8b77bf7c678924feffefbffbef9a9fbe4924950142970ffffbe34cc26460b9f7f1a1fe2f31818bef96849c661d8b0c173fbfc5663131e2d5ddeed77b6f9fb6,0x4f1c997cba00ae3f2087e6df6c72718b57775e3db124924927456ad012492cc56a78328721e87676eeeeeb77777777777776488893488dc2c5249b5c88bbd22b,0x4891c2cd5a120c946c5b24872898f77bb5dedbe7ed8ec8bc5d10dd14ce26c8c6f8e50316aeeebc7b63a05444b03cb77ee54210d63cbd3c7efbf7af7ddbdef7e3,0x49b0401304436a9d4cd3432b3b33e9f48d1aa43ccf724ccccc38e38e69418731a6821b887a25d2e9819b064ea64767d5d1ef7536310cd24333c8c6f8a23c3d7,0x17bd50530925a8b5ef96536cb6cb2db2caaa5b2b78f7a584924b709d3a412db6cb77766c9b855a95f6cb08b22a8fc1bbbb2ad6ae611350b4811483777655ad51c,0x15f0d72c827]) (by decide +kernel))
  have e6:12 = hO.length:=by decide +kernel
  have f7:=S cL (nx:=pP) q6 e6 rfl
  have q7:L ce 7 mR:=(f7 mR (U 128 73 [0x1eb060f5a14505142828a14d028a1eddb357e3d78c18f45050a287ab550598f7630631141428a74b9930]) (by decide +kernel))
  exact af hG q7 (by decide +kernel)
def cU:=0x35a035a035a035a
def eP:List Nat:=[0,1,2,3]
def mV:List (Nat × Nat × Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
theorem jE:Bp cU eP mV:=by decide +kernel
def mY:List ac:=[(0x5555,4,[2,1,3],false),(0x3333,4,[0,3,2],false),(0xcccc,4,[0,2,3],false),(0xf0f,3,[0,3,1],false)]
def jF:List ac:=mY
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jG:D eP cU jF :=
  (show D eP cU mY from ae (ad (m:=0x6240) iB kS (by decide +kernel)) (ae (ad (m:=0x4602) fU iw (by decide +kernel)) (ae (ad (m:=0x6412) eH g5 (by decide +kernel)) (ae (ad (m:=0x4062) fw gC (by decide +kernel)) (aZ)))))
def mU:=(BC (JC 32 9 0x8b1422a0c885208610a2831))
def pR:=ah jF mU
def mW:Tabs:=((Index.flatten mU).map (aD true jF),[],[[]],[1,3,4,6,8,9],[0,2,5,7,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem og:ay true eP cU mW :=
  ap (al jG (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fs:Cf eP cU mV mW 9 6 10 pR:=ab jE og (H _ _) (by decide +kernel)
def pS:bL:=K 19 0x75298 256 512 [0x4b3a993f697618896d5e]
def hR:=F Wd 137 (Y pS 153 256 [0xca3ea71e471])
def pT:=(B hR)
def hS:=F Wd 137 (Y pS 153 256 [0x2a9f4d3dea7b1])
def pU:=(B hS)
def mX:=F Wd 137 ((U 128 73 [0xd37a5ba]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pQ:Lo eP cU 6:=by
  have f3:=S fs (nx:=B []) (nl:=0) (Z cU 2) rfl rfl
  have q3:L cU 3 hR:=(f3 hR (U 8 170 [0x175]) (by decide +kernel))
  have e3:3 = hR.length:=by decide +kernel
  have f4:=S fs (nx:=pT) q3 e3 rfl
  have q4:L cU 4 hS:=(f4 hS (U 16 128 [0x419b050055050378b9374a]) (by decide +kernel))
  have e4:3 = hS.length:=by decide +kernel
  have f5:=S fs (nx:=pU) q4 e4 rfl
  have q5:L cU 5 mX:=(f5 mX (U 16 128 [0x92a2333373273332444b4424423333]) (by decide +kernel))
  exact af jE q5 (by decide +kernel)
def dQ:=0x355fc000355fc
def eQ:List Nat:=[0,1,2,3,4]
def m5:List (Nat × Nat × Nat):=[(0,8,9),(1,0,2),(2,0,4),(3,0,8),(4,0,16)]
theorem jH:Bp dQ eQ m5:=by decide +kernel
def m8:List ac:=[(0x55555555,5,[1,2,3,4],false),(0xaaaaaaaa,5,[1,2,4,3],false),(0x33333333,6,[2,0,4,3],false),(0x550055,4,[1,2,4],false),(0xffff,4,[1,2,3,0],false)]
def jI:List ac:=m8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jJ:D eQ dQ jI :=
  (show D eQ dQ m8 from ae (ad (m:=0x86420) ju pD (by decide +kernel)) (ae (ad (m:=0x68421) g8 mc (by decide +kernel)) (ae (ad (m:=0x68204) jE pQ (by decide +kernel)) (ae (ad (m:=0x60420) fU iw (by decide +kernel)) (ae (ad (m:=0x6428) eA gS (by decide +kernel)) (aZ))))))
def mZ:=(BC (JC 64 7 0x109141458400808))
def pX:=ah jI mZ
def m6:Tabs:=((Index.flatten mZ).map (aD true jI),[],[],[2,3,4,5,6,7,8,10,12,14,16,17],[0,1,9,11,13,15,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oh:ay true eQ dQ m6 :=
  ap (al jJ (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kH:Cf eQ dQ m5 m6 7 12 20 pX:=ab jH oh (H _ _) (by decide +kernel)
def rr:bL:=K 15 0x66c8 8 1365 [0x10afab]
def m7:=F Wd 137 ((U 128 73 [0x77d37a5ba]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pV:Lo eQ dQ 7:=by
  have f6:=S kH (nx:=B []) (nl:=0) (Z dQ 5) rfl rfl
  have q6:L dQ 6 m7:=(f6 m7 (Y rr 7 8 [0x72ed216555c195540000daff7febffff]) (by decide +kernel))
  exact af jH q6 (by decide +kernel)
def ei:=0xe8e8e8e8e8e8e8e8
def fY:List Nat:=[0,1,2]
def na:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,1,5)]
theorem hU:Bp ei fY na:=by decide +kernel
def jL:List ac:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jM:D fY ei jL :=
  aZ
def m9:=(BC [])
def p8:=ah jL m9
def nf:Tabs:=((Index.flatten m9).map (aD true jL),[],[],[3,5,6,7],[0,1,2,4])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ok:ay true fY ei nf :=
  ap (al jM (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kJ:Cf fY ei na nf 0 4 4 p8:=ab hU ok (H _ _) (by decide +kernel)
def ng:=F Wd 137 ((U 128 73 [0x17a5ba]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ne:Lo fY ei 4:=by
  have f3:=S kJ (nx:=B []) (nl:=0) (Z ei 2) rfl rfl
  have q3:L ei 3 ng:=(f3 ng (U 2 512 []) (by decide +kernel))
  exact af hU q3 (by decide +kernel)
def dn:=0x3e3e3e3e3e3e3e3e
def fZ:List Nat:=[0,1,2]
def ni:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem jN:Bp dn fZ ni:=by decide +kernel
def jO:List ac:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jP:D fZ dn jO :=
  aZ
def nh:=(BC [])
def qa:=ah jO nh
def nj:Tabs:=((Index.flatten nh).map (aD true jO),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ol:ay true fZ dn nj :=
  ap (al jP (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ft:Cf fZ dn ni nj 0 5 3 qa:=ab jN ol (H _ _) (by decide +kernel)
def rt:bL:=K 15 0x7914 256 512 [0x61593a124b5e9989]
def hV:=F Wd 137 ((U 128 73 [0x30cb]).take 2)
def qb:=(B hV)
def hX:=F Wd 137 (Y rt 153 256 [0xce893])
def qc:=(B hX)
def nm:=F Wd 137 ((U 128 73 [0x17a5ba]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem p9:Lo fZ dn 4:=by
  have f1:=S ft (nx:=B []) (nl:=0) (Z dn 0) rfl rfl
  have q1:L dn 1 hV:=(f1 hV (U 2 512 []) (by decide +kernel))
  have e1:1 = hV.length:=by decide +kernel
  have f2:=S ft (nx:=qb) q1 e1 rfl
  have q2:L dn 2 hX:=(f2 hX (U 2 512 [0x1]) (by decide +kernel))
  have e2:2 = hX.length:=by decide +kernel
  have f3:=S ft (nx:=qc) q2 e2 rfl
  have q3:L dn 3 nm:=(f3 nm (U 4 256 [0x39]) (by decide +kernel))
  exact af jN q3 (by decide +kernel)
def dR:=0xffe0ffe0ffe0ffe
def eR:List Nat:=[0,1,2,3]
def np:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem jQ:Bp dR eR np:=by decide +kernel
def ns:List ac:=[(0x5555,4,[1,2,3],false)]
def jR:List ac:=ns
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jS:D eR dR jR :=
  (show D eR dR ns from ae (ad (m:=0x6420) jN p9 (by decide +kernel)) (aZ))
def nn:=(BC (JC 16 5 0x4214112212110))
def qe:=ah jR nn
def nq:Tabs:=((Index.flatten nn).map (aD true jR),[],[],[1,2,3,4,5,6,7,8,9,10,11],[0,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem om:ay true eR dR nq :=
  ap (al jS (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kK:Cf eR dR np nq 5 11 5 qe:=ab jQ om (H _ _) (by decide +kernel)
def nr:=F Wd 137 ((U 128 73 [0xd37a5ba]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qd:Lo eR dR 5:=by
  have f4:=S kK (nx:=B []) (nl:=0) (Z dR 3) rfl rfl
  have q4:L dR 4 nr:=(f4 nr (U 8 170 [0x4688000000]) (by decide +kernel))
  exact af jQ q4 (by decide +kernel)
def dS:=0x1f1fee001f1fee
def eS:List Nat:=[0,1,2,3,4]
def nu:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,9,13),(3,0,8),(4,0,16)]
theorem jT:Bp dS eS nu:=by decide +kernel
def nz:List ac:=[(0x22222222,4,[2,3,4],true),(0x44444444,4,[2,3,4],true),(0xf0f0f0f,5,[0,1,3,4],false),(0xf0f0f0f0,7,[0,1,3,4],false),(0xff00ff,5,[0,1,4,2],false),(0xffff,5,[0,1,3,2],false)]
def jU:List ac:=nz
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jV:D eS dS jU :=
  (show D eS dS nz from ae (ad (m:=0x64201) hU ne (by decide +kernel)) (ae (ad (m:=0x64210) hU ne (by decide +kernel)) (ae (ad (m:=0x86042) jQ qd (by decide +kernel)) (ae (ad (m:=0x86142) g4 lY (by decide +kernel)) (ae (ad (m:=0x60842) gz jK (by decide +kernel)) (ae (ad (m:=0x6842) gz jK (by decide +kernel)) (aZ)))))))
def nt:=(BC (JC 64 10 0x696506082364899a2021640))
def qg:=ah jU nt
def nw:Tabs:=((Index.flatten nt).map (aD true jU),[],[],[1,2,3,5,6,7,8,9,10,11,12,16,17,18,19,20],[0,4,13,14,15,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oo:ay true eS dS nw :=
  ap (al jV (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kL:Cf eS dS nu nw 10 16 16 qg:=ab jT oo (H _ _) (by decide +kernel)
def ru:bL:=K 21 0x1d86c8 16 1024 [0x287103a9546]
def ny:=F Wd 137 ((U 128 73 [0x77d37a5ba]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qf:Lo eS dS 8:=by
  have f7:=S kL (nx:=B []) (nl:=0) (Z dS 6) rfl rfl
  have q7:L dS 7 ny:=(f7 ny (Y ru 10 16 [0x1dd5f6d7bed7f26e9c470ee3d124893335]) (by decide +kernel))
  exact af jT q7 (by decide +kernel)
def bv:=0x151f151f151f4466
def cV:List Nat:=[0,1,2,3,4,5]
def nB:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,17,21),(3,1,9),(4,0,16),(5,0,32)]
theorem jW:Bp bv cV nB:=by decide +kernel
def nF:List ac:=[(0x55005500550055,5,[4,5,1,2],false),(0xaaaaaaaaaaaaaaaa,5,[3,2,1,4,5],true),(0x3333333333333333,6,[4,5,2,3,0],false),(0xff00ff00ff00ff00,6,[4,5,1,2,0],false),(0xffff0000,4,[0,2,1,3],true),(0xffff00000000,4,[0,2,1,3],true),(0x50005000500050,4,[4,5,1],false),(0xaa00aa00aa00aa,4,[2,1,4,5],true)]
def nG:List ac:=[(0x5500550055005500,5,[4,5,1,2],false),(0xaaaa5555aaaa5555,8,[1,5,3,2,0],false),(0x5500000055,4,[1,5,2],false),(0xaaaa0000aaaa,4,[3,2,1,5],true),(0xaaaaaaaa55555555,8,[1,4,3,2,0],false),(0x550055,4,[1,4,2],false),(0xaaaaaaaa,4,[3,2,1,4],true),(0xc3c3c3c3c3c3c3c3,7,[3,4,5,0,1],false)]
def nH:List ac:=[(0x303030303030303,4,[4,5,0,3],false),(0x3030303030303030,5,[4,5,3,0],false),(0xcc33cc33cc33cc33,8,[4,5,2,0,1],false),(0x33003300330033,5,[4,5,0,2],false),(0xcc00cc00cc00cc,4,[2,0,4,5],true),(0x333300003333,5,[5,2,3,0],false),(0xcccc0000cccc,4,[0,2,5,3],true),(0x33333333,5,[4,2,3,0],false)]
def nI:List ac:=[(0xcccccccc,4,[0,2,4,3],true),(0xf000f000f000f,5,[4,5,0,1],false),(0xf000f000f000f0,7,[4,5,0,1],false),(0xf000f000f000f000,5,[4,5,1,0],false),(0xf0f00000f0f,6,[5,1,3,0],false),(0xf0f0f0f,6,[4,1,3,0],false),(0xff000000ff00,5,[1,5,2,0],false),(0xff00ff00,5,[1,4,2,0],false)]
def nJ:List ac:=[(0xf0f,4,[1,3,0],false),(0xffff000000000000,4,[0,2,1,3],true)]
def jX:List ac:=((nF ++ nG) ++ (nH ++ (nI ++ nJ)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jY:D cV bv jX :=
  (dr (dr (show D cV bv nF from ae (ad (m:=0x420860) gz jK (by decide +kernel)) (ae (ad (m:=0xa82461) oB rB (by decide +kernel)) (ae (ad (m:=0x42860a) iX o0 (by decide +kernel)) (ae (ad (m:=0x42186a) jp pA (by decide +kernel)) (ae (ad (m:=0x18462) ef fV (by decide +kernel)) (ae (ad (m:=0x108462) ef fV (by decide +kernel)) (ae (ad (m:=0x420160) fU iw (by decide +kernel)) (ae (ad (m:=0x860241) j0 ow (by decide +kernel)) (aZ))))))))) (show D cV bv nG from ae (ad (m:=0x421860) gz jK (by decide +kernel)) (ae (ad (m:=0x4a682a) hG mP (by decide +kernel)) (ae (ad (m:=0x400620) fk gw (by decide +kernel)) (ae (ad (m:=0x802461) kO qD (by decide +kernel)) (ae (ad (m:=0xa4682a) hG mP (by decide +kernel)) (ae (ad (m:=0x40620) fk gw (by decide +kernel)) (ae (ad (m:=0x82461) kO qD (by decide +kernel)) (ae (ad (m:=0x642aa8) jH pV (by decide +kernel)) (aZ)))))))))) (dr (show D cV bv nH from ae (ad (m:=0x428006) eA gS (by decide +kernel)) (ae (ad (m:=0x426108) iU oY (by decide +kernel)) (ae (ad (m:=0x42a6a8) jT qf (by decide +kernel)) (ae (ad (m:=0x420806) gz jK (by decide +kernel)) (ae (ad (m:=0x860214) j0 ow (by decide +kernel)) (ae (ad (m:=0x206408) j4 oH (by decide +kernel)) (ae (ad (m:=0x608412) gT lz (by decide +kernel)) (ae (ad (m:=0x26408) j4 oH (by decide +kernel)) (aZ))))))))) (dr (show D cV bv nI from ae (ad (m:=0x68412) gT lz (by decide +kernel)) (ae (ad (m:=0x420086) i8 pe (by decide +kernel)) (ae (ad (m:=0x420186) g4 lY (by decide +kernel)) (ae (ad (m:=0x421168) g8 mc (by decide +kernel)) (ae (ad (m:=0x206048) gX lJ (by decide +kernel)) (ae (ad (m:=0x26048) gX lJ (by decide +kernel)) (ae (ad (m:=0x401628) eJ g9 (by decide +kernel)) (ae (ad (m:=0x41628) eJ g9 (by decide +kernel)) (aZ))))))))) (show D cV bv nJ from ae (ad (m:=0x4026) iB kS (by decide +kernel)) (ae (ad (m:=0x118462) ef fV (by decide +kernel)) (aZ))))))
def nA:=(IC 64 (IC 32 (IC 16 (BC (JC 256 16 0x8869d110e0b8a828183800a080211120088d09)) (BC (JC 512 16 0x8f08a62ac842558421a8c210140214924219214490a04840242d1741a0a0d0))) (IC 16 (BC (JC 512 16 0x8c214d10b6485ad14d646e28c210910c48691e0242d6e2218f0910a65a472d86b44b5b84e058)) (BC (JC 256 16 0xf8f0782169d221c921689a2168428b65e265e923e1891965e169a1c0402131)))) (IC 32 (IC 16 (BC (JC 256 16 0x228922412201221168e121688a8865e26921d28c21428f2102458d7a21e12141b04579af211a)) (BC (JC 256 16 0x8c112161d245637a8d21d263798f21126bb96ba9a82192218a1a219190ac854a67e1221922d1))) (IC 16 (BC (JC 512 16 0x6270b0b8581c30ac0e221656930b44c048214169428661044d9892169224062c85a4d6e9)) (BC (JC 256 4 0x8f21d222e18562e28b61e2)))))
def qi:=ah jX nA
def nC:Tabs:=((Index.flatten nA).map (aD true jX),[],[[],[4]],[1,2,5,6,10,14,16,17,18,19,20,24,26,28,32,33,34,35,36,40,42,44,48,49,50,51,52,56,58,60],[0,3,4,7,8,9,11,12,13,15,21,22,23,25,27,29,30,31,37,38,39,41,43,45,46,47,53,54,55,57,59,61,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oq:ay true cV bv nC :=
  ap (al jY (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cw:Cf cV bv nB nC 116 30 34 qi:=ab jW oq (H _ _) (by decide +kernel)
def iy:bL:=K 129 0x1e6e0b79327264f9318cd1d3c25b93270 256 512 [0x5e3a8a8f4d859969827f8683817e7c6c584f4a493c3b362e251e1c160e0d0b058455397d5d2f00041050898c592a0c8d875b8b4b775c544731201f030227170a8e]
def os:bL:=K 233 0x1f5d098ff2680f8f9207da89e88ab8766f264e4c89af93272639326e2a8 128 585 [0x331a4f9513e890164a0414d90f1c0ee778927300c010683e5406c777c77e6c4f47c731e454b4291b965858102cd151810f6e48a45434c8f5ead3a33e6c582fd49f31dba72d72974219770c36ebd6ab4e84e97262b765b765da519eaf56a0a5a85118c132b3887]
def hY:=F Wd 137 ((U 256 64 [0x824b3a10]).take 4)
def qj:=(B hY)
def h6:=F Wd 137 (Y iy 153 256 [0x7ab447dd8f8961d63b0152fac748dd8ec1d75947d8f7a5a31947ddc3147770daca21dd88413bb10fc7763b0dd8e285a1d63b0092f8d80b8fb38e9011d40bbac1,0x155b5226a25eeaa70c7])
def qk:=(B h6)
def fu:=F Wd 137 (Y iy 153 256 [0x557e28ed40bf10ed57ed651fd6efc7e1bbf1c98b43afb45a9818fbbf1f13ba71de3bbf1dd6efc74023afc74004bea7230a9980beef99dd6ef9ad7daed651d0c1,0xd3d18ef1ebd16b282bf392fbbf1f85c7acad646b5fd1b5031dd75f8fb1e55f30957dac5e9018d6ab797f655c36501581d3656b235af8a6d64d704abf6b2950fb,0xcdaa9fa117ba728497ea7863a8f53c36a728e87954f08954e4feba9f45a9ca3f0ea668e91d4e3a104f538fc074be556a91333ee9c743ba71f87c7a9da99a3b0e,0x2627215fd168])
def fv:=F Wd 137 (Y iy 153 256 [0x554e46dd3f32b17b5554fc7])
def nD:=(fu ++ fv)
def ql:=(I 64 (B fu) (B fv))
def h7:=F Wd 137 (Y iy 153 256 [0x35aa45a5505b48159c355a8bfb595af9ad7dae0afc648afca87ddf8e89ddf8feb77e3c250ea7f1e83d4fccfbbf1d088ea7f6a7e68e11d4fcc2a728fbbf1d0c1,0x310cbdd3f949dd3f8497e553f8ea3d4e51ca395d74fe3a1ea7ee565f2a9f8a9ca3fae57d74fe3f0ea728f91cac17e3dc7afc738f5fb5f35b38031dd7280ac0e9,0xaab5489f9b74fe53bad65da20b018d6a9a4fc4aa7844ae9f40940574e42a7230a9fca454fd5cb153f3688a99808a9f8a66d5d3f9c9dd3f])
def qm:=(B h7)
def h8:=F Wd 137 (Y iy 153 256 [0x63e47671f1ce3d9c7db38f34775d5aa0b90648e3ed9c79ad9c7b5c1671f2a1f79c7c7f48764fcd1f79f8e82c7b383f8f41ece0fcc2a7f1f79c7c74223a9fc7c1,0xd6a916aea5a575aba0b6905802c0aeb579064d383f15390a82f5dce0fcc2ce0cc066e9fc64ef383f9497ea7f1ce0bea7f1ca3a9fc744f53f8feba9fc784f53f,0x1c91c1f9b6a02b])
def qn:=(B h8)
def h9:=F Wd 137 (Y iy 153 256 [0x1ad505c8324419d4e0fc59c1f9a3f6707f1ca3b383f8febb383f8f91d9c7c743b27f1d63d9c1fc788])
def qo:=(B h9)
def nE:=F Wd 137 ((U 128 73 [0x3ff7d37a5ba]).take 6)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qh:Lo cV bv 10:=by
  have f3:=S cw (nx:=B []) (nl:=0) (Z bv 2) rfl rfl
  have q3:L bv 3 hY:=(f3 hY (U 2 512 []) (by decide +kernel))
  have e3:1 = hY.length:=by decide +kernel
  have f4:=S cw (nx:=qj) q3 e3 rfl
  have q4:L bv 4 h6:=(f4 h6 (U 128 73 [0xb74]) (by decide +kernel))
  have e4:22 = h6.length:=by decide +kernel
  have f5:=S cw (nx:=qk) q4 e4 rfl
  have q5:L bv 5 nD:=(A (f5 fu (U 256 64 [0x7c1b46624079222f007822152980307e007b7d157a7c00251533297f48494a75331617164b4a761734382d222d222d25164745743a39742a2c2b2a2c185d1c81,0x82861633331a161702020000022e1c701b1c402d1c381b1c82381b2d3833338338743300002d81252515292826182928152d228000152d227f0000152d7d7e2d,0x21616167f2f4a4933331c1b7e337d33877c021b1c1d1a02751a833b17177b332e461a458909887a4640798517177784]) (by decide +kernel)) (f5 fv (U 256 64 [0x171b1a442a162e87]) (by decide +kernel)))
  have e5:67 = nD.length:=by decide +kernel
  have f6:=S cw (nx:=ql) q5 e5 rfl
  have q6:L bv 6 h7:=(f6 h7 (Y os 116 256 [0x1b516d34ce7399ccce731ba0a10779133c0c999c8de33881cce664ec04cf3a0827af5e9e7af5d87a0ea3042cf67a3cf3d7b41e7af5ebda557aebbd0dcb0efa1d0,0x1f9efb5cf3d3cf484a557aeef7d033f9aabd8bf0aaecdd391cce943339fce954d55f06005f45fc7ef3437db4791319dc561e9764ef02ec2b0e7ffdadd82f35ad,0xedfd5d820409e827af5e8f3c7988f6054ab5ffedddba949089354ed244912449a4893554d32410c42109764e4210846fda2f11a421e14c04f4f3d213a0b3042c,0xbddbbbe8410b0f440bd89105b931d9ed9edbddef6bb5df437bdef7bd82054aaab54a3d4f2bd58b1555ded775e5d9e8317b082b4f555412c90a9e53caf55577b5,0x63055ec5412d0795478f57619515a55557aab177bdaee88a1dbd0ec16e83dbd8fa36ea3283b7576bbdef6ebbbdef7b7bbdecf027af413d04f4f3d3cf5ebd5a5,0x1b90bc3bba016e83dbdbd911def6bb5dbbbdef7b777bdd145009d063c410f1e3c782331c2647991e660c4cc609905bd1a3bc3c7ef0f1fbd103bd143bcd2303276,0xaaaad2bc85def6bbdbb46cf6f63f74511a3023bdbd5daef7bdef7b776eef7b23df66c5f479e620f3604daf71ed9696af7dbbb75b7dffdda81f7abddafed7f6cc,0x2aabf5a5def6ab7bcb892e425eeb5bd7b47b1e620f0f9011fed1e2081027a09e81004428c30ad2d438d420ca8edddbb123283ffad50a79547a8f3b470c10aabd,0x54d696969696b666eedddbbb776ed6d55ddd07a83d34347defdefdefdead2d2d2d2fd5eedddbbb776eeffbfd6d55dddfb322af82b302b41e559713f55dc7ebf5,0x2733441de4c9cea742d0ab3c2bf20ce6c5567055554d69767b55a28339d1a011982a28a28535a5a5a5a5ad99bbb776eedddbb5b55777450663e80466da86d436,0x139cc639d9899cf81939ce46f1ce739ce73bc9e6c7f4c3542aa7a21a9133821faa9ccffbfff67fd0eaa755f9114326c99326688399327318c9cc833264cef6f19,0x153ad14ebf555aaaaa50f431e8f47aaaaaaaaaa3d51da769dad3b5a739ce769da739f646c8a560d2ac6aa1056588b4cd6b68dffcec9ce73d589cd939e0c508399,0x55ddaad6d568a75fa9cd5554eaa76af133871fab7e764e739932739cc98cce64fbc739ce739cc9e9c6b84d6187f5fb41fb68c6b44d61476aabf5a535adaabbb5,0x554ea637cceb7ffecf4f9fe6f810558b1fafd4eab382b28755f98c6329ab55ddaad6d568a75fa9d4cabf555a648535395ddaad6d568a75fa9d554eab4b01535a,0x3ff9bfc47ff5f535aaffea8653532bbb55adaad28ab23ab4df553a995566d68aaaa755981b219f1351e4fedfabf8a9965c76ab7eed6a05e68b4781fef6bf5555,0x1331db266666386bd4a3cbc98ccc666877a6477b032fe9e845e6805e64779791b61364d979793266306fd797939ce64e64c653336fffd9e94ffe207ffcdf37fff,0xfd4e78576ab5e5dece8ac233aa1553aaaa9aaa99ef199931d0e87450503b3ccccea0a15a26664cd1e3ed5636c2673a27bc678199364cec6c236130985522667,0x1a2ac414e66bf55555574cf743a19c8ce6766267f999ccea6b4ab242b14d4dd5daad2ecce8b4558829d7eaaaa67f33fd0e867f503f9999fea15c2675e3203fac1,0x6f5faf98dc418dc47eabff37cdffffff3b1be6e22aaabf5555faaaaaffe9ddbbba28a28351b75dd98c636dd777451450b4b4aeed6b6b4b4b4b4a6eaed5697745,0x7edfffffa51b61ffebffffcc6ffffffa8287ffffd4a8ffed6ffffa4179b9937afdef7bde52bdeffbdef7]) (by decide +kernel))
  have e6:61 = h7.length:=by decide +kernel
  have f7:=S cw (nx:=qm) q6 e6 rfl
  have q7:L bv 7 h8:=(f7 h8 (Y os 116 256 [0x1ac0027ac33594a19ba89e87a1ccd6b4da769da7a1ce769cc66658e82b162c587a50ed3b5d85a7f669e14d6b4d643ad6b4e5469da7851a769b5a7a6b4e705ad3,0xac58b161e943b4ed7a169e496a7d92d4d35a975ad4d0ed4d0ed4b5a7a6b533a2d6a5b36791bb36227a793313c844f59e4ce15d93ee9edaf989f989e42616b4f,0x5292256b2116b499a40922489224d2449ad69211e849c3321084bb311084210975fcbc13097908b129594a253cf3d0f4399a94b4ed3b4f439ced399293eac791,0x6f7b9265efd25cd269bdc8b32f108daec41eda5e6d725c97ff6ffedffdbffa433fe24bc67cbc67b633fe33cefbfdc167efbebcbd76d76d7bdef733eff5d297b1,0x41980cc0278000581604f0000000017bbe892e425ee9eb5ac8b22eebbaf31798b4f5ad6002c1beac06949dfe33ef73bfdbdc645265ef295c84e91d22ffedef7,0x1cc5ac78f59097baf0b5ad69ebe12c0002c1f7d022b3f01640407c0b810b30001e8405959fbe05658160002b00000013c000366cfe3766c9f764f6c405d817036,0x1bb618dd9785e2f57a2512815815be77e77e77e74ef88da1448d9b440e18b64f4fccb9198daf7ba7dd3c7b65e178bdc158159b7d75d7bc1092eb22c8bbaeeb42,0xb6a1b5eaf5f5eae75eaf7abd5eaf5f3bf3bf5dd77ef9dbd0ed0eb677e74efaaf7211649f7df5fe25d081660fcc1e3c7d03e859a07d1f024f8514f596d0c2dbe,0x23e88311ef82e831630023e8a07bf0d450d0faa29f46a086a105d89176876875fc5d811770c2967efb0a07d03c7d171ff5147d704da1c5b7d7b616d102dbeb8f,0x1b8974fbaf727dc9eb22c8bbaeebc2f0bb969e0ac0202b02e0ac0ac0b817600b5d605ef1a24bac8b22eebbad0b316b8c13f56425eebb96b5aee5e1600016bc28,0x1afb5adf8fe38f159f8ccc60c3b99dcc60c3b99dd09b213659166b35dd785e1785e0c600c0677056056056056c016bac0f89f5e38567efae442cc25d0b32e44f,0x177eefebf2b3e9fa5221ff637e8c6fcf09abf5faf9da9445248688fd57fedfb7fffffedfb6aaabf5555faaaa6d36bed69aabf08557ebeefddfd7e555fa557dfd,0x5aad399ad5ab16b570a6edaab21d6edab43b56876ab5a77f5aa6f9be6a59f4359ffb3e9f335a6fb5bffffff6fda6318df7c1afb5f6befecfa52cf6ffed6b5b5f,0x2fc3b5791b5a5a5a5aaaac28db756b45d36e9656cd168692b4c65a013356bc65d9bd9ba50f49513ecfb36d69e585a7db4fb1bb39ce75a5a57d1daacdad29db4d,0x9da769da739ce7aaaaaaaaaa3d51da76b5b4d335a7841ad3d35a775ad3d0ed3d0ed3b5a7a6b766cdecd9b31ad931ad9decd9b318c6decd9bb64c6b64d5465aa5,0x295ad6b896baaaa3184831848aaaa318c6aaaa120c6122aaa8d55555555555555546aaaa769daaa955552aaa5c5b55555c348354daaaaaaaaa50f49a13d1e8ed,0x4f43b5ad399ad69da739ce7335b4d69dd6b4f43b4f43b4ed69cc63196400ac58b161e9439dad3b4f4da316b4f7bce892eb4acd66b4aeb016bc016b72b89772e2,0xde96eb7bdef7bddb725eee5e566b31a5269334fc7612beee340b248bde84497591645dd775c60816bdf40b72b72425ee002ee5ad6b5ae25ac58b165287a18f4,0xef67f67f7f6fdb55f5a5a5821dadfbb5a5a6b55ab5f6d3497bef66efd79bbcd2f7333712b70277aa135e26f7f9dbdceabdf0a5ef295f8d0bdb8ddb5e37fdf66c,0x6469914c26c20c70c30c25294a54648694668766f66efda3cd2945e77b366ccaf02ee3582a6a21a58e1763476eae14feee20b851fda51652a1179fbb0b6c07ed,0x99d78ceb2c0b5e16034a4dcadcad725c572d712d6b5ad6b5acd666754266b3acb02d78581cadcad7842e25dcb5ad66c30361294a5294a46751a7136186184a52,0x149f1535e53e252a989f92ea5272693b1894a68949f5230625a094b5230625294dccd6ea9bdccccccfd8cee3303937267841c47724cd377166bc428ddcb966b3,0x26696819b526693b999dd4d537ba4d277a52949649f129f649f1297529a4fc62529a25259230625294c466919f4b43974a69230626187d338d049a4f094a527d,0x4ca6a75738aa76d4edad2d2d2d1996333374ce92669c0e86723919a4cd27c3336a4cd2d0e5cce92669871f6e340ccfa6667f1ba6671d6c3499a703a19c8e4669,0x2d3199dce51d509d73f103f7c5f7f2a50ee37f5e3f6965a3af29c7b0cf71e273bba575703ab7a9923394a874968a71dbd9b36633e1c7356a855bcdecd9b9725c,0x3582ad9f13199b7b366d84763b308c6532d19aa962876b5edad2d2d2d16369fb1f0fe33fbbfa374ebe5f686729529103a1f39ffa9f37ccf8de73ffffff2fb7fc,0x1506cc0cc8d1d609d4d898ccdf8b1f6f6f6fa8528a12c2dfd80fdb547203222eee95d5c2bd5bd9b0f61ef0af50ed25a2caa064c2af18ce98585bd9b37263282d5,0x1e5d7bd78a48bdd7bae4df175d374def7bde52bdef75ef7bddad377f46e9d7cc67fc3da94881d0e5523250f6a19d38a87d429f31be6fb4ccd6fffffa87dbf]) (by decide +kernel))
  have e7:43 = h8.length:=by decide +kernel
  have f8:=S cw (nx:=qn) q7 e7 rfl
  have q8:L bv 8 h9:=(f8 h9 (Y os 116 256 [0x37de9be24c43137c57c4e628a2be22c949648c189e13a8f0b85c2e144e5cc57c57bb8df116bd3c4de9e26f4e2fbd35afbd2e62bd2e62bd37df162fbd31837de9,0x7ef8e2dc2dc3b9f725c970b1c7d2c73c8fdf0c83a4748ee1cf43cc39f297dcfb92e4b9ce738770ee713c4bb096e253c24a784918312e52989310c4b989cc45af,0xc08c00fc843d0965087a17cb2ea3542b3f500bf8fc3d09087ace0fb8fb07607e10b0f6387e1c2cd659adf56fab215642acf8359f46b7cfce0b2cfc58b4a458e,0x1bafbafbafbafbaebaebafbafc6318c6318bb18c62ec6318bf17e2ebef2d8c5c7dc62ee63171d8c5d8bab5d5aec5d2c62e738c5dbee2ebefbe90565e47e821ac1,0x3c202f0b8afc5f7aef88b12f59625ebe5ef5f2f7afe71782f5b2656bc17adcc57adcc57aefbe2df6f59c58ee4309f4e3b98bb1762ec5ce4fae4b3939cf2ec62e,0x6f8b17df156bef89cc57c4e62be2bef8b17dfc272f1025b9cb901200b82400489c92f139b82290012f88b5e4bdf172fb82f8a42f04514512c8b22eebbadec40b,0x38bafc5fce7391425b9ce6318c6318c3989cc4e62731622c457c57c57c57c57c57c51451458c6318c6318c6318c458c457c57df7e2f2d7df116bef8b97df172f,0xde4c57cbe170835a0c41597f38df41842fe5cefae5cae528e17923b8df923712f4437cf0dd70485d21702ebeebf18b964591775dd6fc205efa05e178bef5deb,0x2bbf9733b82424012e4b8b22cf9c5f1783e62eb380b380bc2f0bc2f14a247a1bc88dd8c80c78dc809005c120023cb925de5cdc1212002cb78125f0acb138ba31,0x1f9d32e93972772fba786ebcb2ce3941596338ce39a1c1138cf183300c38513ab030bacbf93b0090b9c8180c60c3727496e5671d733b8242400630619c75eb931,0x13e1cd8e10f0cefbccee1875aec1d63c5dc33b8c60c372e7083727ce3933e5df39b8c65c7ce5dcbaf3e5f7dd75d74aebeee5e63061f39839313c73867cb9fc7e,0x149df7c718d79ca89dfce79f132e29e1c9258f084cb24ee7dc9725c31b07282783b9e6726585271c927d3c1133ea4e801fbec0e91d23b87478f0b1f0e544f87c,0x1e42074d09d2e1d023f7d81d23a4770e901e738658b1f3cb48e52e1c8b70eb7d83ac783be3393f24e35949f4d64cfa9f9339948dc9ca52948e499264724c8e472,0x1c25123084e0c58e10438618612c309440c30c88c50f3e52f8ef8e9730fb0fa5cc25294a52e4a5294b877df1c6e4c8f25ca11e4d8f25c3b9f725c970c74c09d2,0x38618618612c2486584b09438ba0ce8c68e186184b0]) (by decide +kernel))
  have e8:12 = h9.length:=by decide +kernel
  have f9:=S cw (nx:=qo) q8 e8 rfl
  have q9:L bv 9 nE:=(f9 nE (U 256 64 [0xc7f8a7e7d0c131010130c10100c130c130c0c0c0c0c100c100c137488130c807c0c101010100c10100c136987130c687b0c1076101010100c10100c78777a79,0x811375]) (by decide +kernel))
  exact af jW q9 (by decide +kernel)

def raw:Nat:=16924785651392494489
def wit:Circuit:=⟨[⟨.and,[3,0]⟩,⟨.or,[1,0]⟩,⟨.and,[7,2]⟩,⟨.or,[5,4]⟩,⟨.not,[9]⟩,⟨.and,[1,0]⟩,⟨.or,[11,9]⟩,⟨.not,[7]⟩,⟨.or,[13,12]⟩,⟨.or,[10,8]⟩,⟨.and,[15,14]⟩,⟨.or,[16,6]⟩],17⟩
theorem legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (lf raw) 12 :=
  ⟨wit,legal,by decide,gk legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (lf raw) t):12 ≤ t:=by
  by_contra! hlt
  exact dB (T:=raw) (Tp:=bv) (V:=12) (p0:=0) (p1:=1) (p2:=3) (p3:=19)
    (by decide +kernel) (by decide +kernel) jW qh h hlt
end PEqualNP.Outside.V_meta_129099__k12

theorem PEqualNP.Outside.V_meta_129099__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16924785651392494489 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16924785651392494489 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129099__k12.upper, PEqualNP.Outside.V_meta_129099__k12.lower⟩
